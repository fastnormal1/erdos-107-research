# Erdos-Tuza-Valtr case (A,B;n) = (6,5;7) in the SIGNOTOPE model: is there a 26-point signotope with no 6-cup, no 5-cap
# and no convex 7-gon?  ETV says max = 25 (true for real points: Schroeder).  Reduction (iterated composition rule 10,
# gon(X+Y) = max(gX, gY, capX + cupY)):  T0 (1 pt) + A + T4 (5-cap) + T5 (1 pt) with |A| = 26 would be a 33-point
# signotope without a 7-gon, i.e. a counterexample to ES(7) for signotopes.  So this is a smaller lottery for the same prize.
# Encoding: no 6-cup / no 5-cap via consecutive triples; with cap <= 4 and cup <= 5 a 7-gon is exactly a 4-cap and a 5-cup
# with the same endpoints p < q.
# usage: python etv.py direct M seed                  (solve M points from scratch)
#        python etv.py lns base_or_SAMPLE r trials seed [timeout]   (drop r points of a 25-point set, add r+1)
import sys, itertools, subprocess, os, random, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
CUPMAX, CAPMAX = 5, 4                    # no 6-cup, no 5-cap
def encode(M):
    V = {t: i + 1 for i, t in enumerate(itertools.combinations(range(M), 3))}; nv = len(V); cls = []
    for q in itertools.combinations(range(M), 4):
        a, b, c, d = q; xs = (V[a, b, c], V[a, b, d], V[a, c, d], V[b, c, d])
        for pt in itertools.product((0, 1), repeat=4):
            if pt not in ALLOWED: cls.append([-v if s else v for v, s in zip(xs, pt)])
    for K in itertools.combinations(range(M), CUPMAX + 1): cls.append([V[K[i], K[i + 1], K[i + 2]] for i in range(CUPMAX - 1)])
    for K in itertools.combinations(range(M), CAPMAX + 1): cls.append([-V[K[i], K[i + 1], K[i + 2]] for i in range(CAPMAX - 1)])
    for p in range(M):
        for q in range(p + 3, M):
            nv += 1; cap = nv; nv += 1; cup = nv
            for x, y in itertools.combinations(range(p + 1, q), 2): cls.append([-V[p, x, y], -V[x, y, q], cap])
            for u, v, w in itertools.combinations(range(p + 1, q), 3): cls.append([V[p, u, v], V[u, v, w], V[v, w, q], cup])
            cls.append([-cap, -cup])
    return V, nv, cls
def solve(V, nv, cls, units, f, timeout=None, seed=0):
    with open(f, 'w') as fo:
        fo.write(f'p cnf {nv} {len(cls) + len(units)}\n'); fo.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
        fo.write(''.join(f'{u} 0\n' for u in units))
    try: r = subprocess.run([CAD, '-q', f'--seed={seed}', f], capture_output=True, text=True, timeout=timeout).stdout
    except subprocess.TimeoutExpired: return 'T', None
    finally:
        try: os.remove(f)
        except OSError: pass
    if 'UNSATISFIABLE' in r: return 'U', None
    val = set()
    for line in r.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return 'S', ''.join('1' if V[t] in val else '0' for t in sorted(V))
def check(bits, M):                      # independent: axioms, longest cup/cap, largest convex subset (4-point test)
    T = list(itertools.combinations(range(M), 3)); o = dict(zip(T, map(int, bits))); cv = {}
    for q in itertools.combinations(range(M), 4):
        a, b, c, d = q; pt = (o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d])
        if pt not in ALLOWED: return f'AXIOM FAILS {q}'
        cv[q] = pt[0] == pt[1] and pt[2] == pt[3]
    def longest(val):
        L = {}; best = 2
        for q in range(M):
            for p in range(q):
                L[p, q] = max([2] + [L[r, p] + 1 for r in range(p) if o[r, p, q] == val]); best = max(best, L[p, q])
        return best
    best = [0]
    def ext(S, j):
        best[0] = max(best[0], len(S))
        for q in range(j, M):
            if all(cv[Q + (q,)] for Q in itertools.combinations(S, 3)): ext(S + (q,), q + 1)
    for t in T: ext(t, t[2] + 1)
    return f'axioms OK, longest cup {longest(0)}, longest cap {longest(1)}, largest convex {best[0]}'
MODE = sys.argv[1]; tmp = f'etv_{os.getpid()}.cnf'
if MODE == 'direct':
    M, seed = int(sys.argv[2]), int(sys.argv[3]); t0 = time.time(); V, nv, cls = encode(M)
    print(f'direct M={M}: {nv} vars, {len(cls)} clauses', flush=True)
    res, bits = solve(V, nv, cls, [], tmp, seed=seed)
    print(f'M={M}: {res} ({time.time() - t0:.0f}s)', flush=True)
    if bits:
        out = f'../gdpart/etv657_{M}_{seed}.txt'; open(out, 'w').write(bits); print(out, check(bits, M), flush=True)
    sys.exit()
BASE, r, TRIALS, seed = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
TO = int(sys.argv[6]) if len(sys.argv) > 6 else 600; random.seed(seed); N = 25; M = N + 1
log = open(f'../etv_lns_{r}_{seed}.log', 'a')
def say(x): print(x, flush=True); log.write(x + '\n'); log.flush()
V25, nv25, cls25 = encode(N); V, nv, cls = encode(M)
def sample():                             # a random 25-point (6,5;7) signotope: SAT with random fixed triples
    T = sorted(V25)
    while True:
        units = [V25[t] * random.choice((1, -1)) for t in random.sample(T, 25)]
        res, bits = solve(V25, nv25, cls25, units, tmp, timeout=120, seed=random.randrange(10 ** 6))
        if res == 'S': return bits
base = open(BASE).read().strip() if BASE != 'SAMPLE' else None
st = {'U': 0, 'S': 0, 'T': 0}
for tr in range(TRIALS):
    if base is None or (BASE == 'SAMPLE' and tr % 20 == 0): cur = sample(); say(f'new base sampled at trial {tr}')
    else: cur = cur if BASE == 'SAMPLE' else base
    o = dict(zip(sorted(V25), map(int, cur))); t0 = time.time()
    if tr % 2 == 0: drop = sorted(random.sample(range(N), r))
    else: s0 = random.randrange(N - r + 1); drop = list(range(s0, s0 + r))
    keep = [i for i in range(N) if i not in drop]
    newpos = sorted(random.sample(range(M), r + 1)); oldpos = [p for p in range(M) if p not in newpos]
    lab = dict(zip(keep, oldpos)); units = []
    for t in itertools.combinations(keep, 3):
        u = tuple(lab[i] for i in t); units.append(V[u] if o[t] else -V[u])
    res, bits = solve(V, nv, cls, units, tmp, timeout=TO, seed=tr)
    st[res] += 1
    if bits:
        out = f'../gdpart/etv657_FOUND_{M}_{seed}_{tr}.txt'; open(out, 'w').write(bits)
        say(f'!!! trial {tr}: 26-point (6,5;7) signotope -> {out}; check: {check(bits, M)}')
    say(f'trial {tr} drop {drop} newpos {newpos}: {res} ({time.time() - t0:.0f}s) {st}')
