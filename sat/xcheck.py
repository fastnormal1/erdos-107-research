# Soundness cross-check of the owner formulation. Take REAL signotopes (models of a fbound3 dump, chronological encoding),
# map them to states / owner order / triple colours, fix those as unit clauses in an own2 dump and solve.
# Must be SAT for every model (otherwise own2 forbids a genuine configuration = bug).
# usage: python xcheck.py fb3.cnf own2.cnf n_models [drop_points]
import sys, json, subprocess, random
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
fb, ow, NM = sys.argv[1], sys.argv[2], int(sys.argv[3]); DROP = int(sys.argv[4]) if len(sys.argv) > 4 else 0
omap = {tuple(map(int, k.split(','))): v for k, v in json.load(open(fb + '.omap.json')).items()}
NP = max(k[2] for k in omap) + 1
J = json.load(open(ow + '.own.json')); ST = [tuple(s) for s in J['ST']]; K = J['K']
Bv = {(i, j): v for i, j, v in J['B']}; CH = {tuple(t[:3]): t[3] for t in J['CH']}; Av = J['A']
R = len(ST[0]); idx = {s: i for i, s in enumerate(ST)}
fbt = open(fb).read(); hdr, fbody = fbt.split('\n', 1); fnv, fnc = map(int, hdr.split()[2:4])
owt = open(ow).read(); h2, obody = owt.split('\n', 1); onv, onc = map(int, h2.split()[2:4])
block = []
for m in range(NM):
    open('xc_fb.cnf', 'w').write(f'p cnf {fnv} {fnc + len(block)}\n' + fbody + ''.join(' '.join(map(str, c)) + ' 0\n' for c in block))
    r = subprocess.run([CAD, '-q', '--seed=%d' % m, 'xc_fb.cnf'], capture_output=True, text=True)
    if r.returncode != 10: print('fb3 not SAT', r.returncode); break
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v '): val.update(int(x) for x in line[2:].split())
    o = {t: (v in val) for t, v in omap.items()}           # True = cap turn
    block.append([-v if v in val else v for v in omap.values()])
    pts = sorted(random.Random(m).sample(range(NP), NP - DROP))
    n = len(pts); cup = {}; cap = {}
    for j in range(n):
        for i in range(j):
            cu = ca = 1
            for h in range(i):
                if o[pts[h], pts[i], pts[j]]: ca = max(ca, cap[h, i] + 1)
                else: cu = max(cu, cup[h, i] + 1)
            cup[i, j], cap[i, j] = cu, ca
    state = []
    for v in range(n):
        labs = [(cup[u, v], cap[u, v]) for u in range(v)]
        h = tuple(max([s for r_, s in labs if r_ >= row + 1], default=0) for row in range(R))
        state.append(idx[h])
    assert len(set(state)) == n, 'states not injective'
    units = [Av[s] for s in state] + [-Av[s] for s in range(K) if s not in state]
    for a in range(n):
        for b in range(a + 1, n):
            x, y = state[a], state[b]
            units.append(Bv[x, y] if x < y else -Bv[y, x])
            for c in range(b + 1, n):
                T = tuple(sorted((x, y, state[c])))
                units.append(-CH[T] if o[pts[a], pts[b], pts[c]] else CH[T])   # chi = 1 means cup
    open('xc_ow.cnf', 'w').write(f'p cnf {onv} {onc + len(units)}\n' + obody + ''.join(f'{u} 0\n' for u in units))
    r2 = subprocess.run([CAD, '-q', 'xc_ow.cnf'], capture_output=True, text=True).returncode
    print(f'model {m}: {n} points, own2 with fixed A/B/chi -> {"SAT (ok)" if r2 == 10 else "UNSAT  <-- BUG" if r2 == 20 else r2}', flush=True)
