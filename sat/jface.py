# Interface facts of the J2 blocks.  BLOCK=L: left block (C1, C2, Oa5, Ob5) plus one point z after e2;
# BLOCK=R: right block (X, Ox1..Ox3) plus one point w before x1.  For every ordered pair of role slots (s, t) with
# pos(s) < pos(t) we ask which orientation of (s, t, z) [resp. (w, s, t)] is possible.  A fact "never U" / "never D"
# that survives every N up to the MIN bound (22 + 1 resp. 18 + 1) holds for every counterexample of J2.
# usage: python jface.py L|R N1 N2   (env FACTS, DROP passed to j2.py)   -> prints surviving facts per N and their intersection
import sys, os, subprocess, pickle, itertools
BL, N1, N2 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
PY = sys.executable
TMPD = os.environ.get('TMPDIR', '.')
surv_all = None
for N in range(N1, N2 + 1):
    pk = os.path.join(TMPD, f'jface_{os.getpid()}.pkl')
    env = dict(os.environ, BLOCK=BL, EXT='1', DUMP=pk)
    subprocess.run([PY, 'j2.py', str(N)], env=env, check=True)
    V, cl, P, N_ = pickle.load(open(pk, 'rb')); os.remove(pk)
    nv = [len(V)]
    def new():
        nv[0] += 1; return nv[0]
    ext = N - 1 if BL == 'L' else 0
    slots = sorted(P)
    cand = {}                                    # (s, t, val) -> literal meaning "s before t and orientation == val"
    extra = []
    for s, t in itertools.permutations(slots, 2):
        for val in (1, 0):
            ys = []
            for p in range(N):
                if p == ext: continue
                for q in range(p + 1, N):
                    if q == ext: continue
                    trip = (p, q, ext) if BL == 'L' else (ext, p, q)
                    o = V[('c',) + trip]
                    y = new(); ys.append(y)
                    extra += [[-y, P[s][p]], [-y, P[t][q]], [-y, o if val else -o]]
            u = new(); extra.append([-u] + ys); cand[(s, t, val)] = u
    alive = set(cand)                            # facts "this combination never happens" not yet refuted
    TMP = os.path.join(TMPD, f'jface_{os.getpid()}.cnf')
    calls = 0
    while alive:
        cls = cl + extra + [[cand[k] for k in alive]]
        with open(TMP, 'w') as f:
            f.write(f'p cnf {nv[0]} {len(cls)}\n'); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
        p = subprocess.run([CAD, '-q', TMP], capture_output=True, text=True, timeout=280); calls += 1
        if p.returncode != 10: break
        m = {int(x) for ln in p.stdout.splitlines() if ln.startswith('v ') for x in ln[2:].split() if int(x) > 0}
        # a candidate is refuted when some witness pair realises it in the model
        newalive = set()
        for k in alive:
            s, t, val = k
            ps = next(x for x in range(N) if P[s][x] in m); pt = next(x for x in range(N) if P[t][x] in m)
            if ps < pt:
                trip = (ps, pt, ext) if BL == 'L' else (ext, ps, pt)
                if (V[('c',) + trip] in m) == bool(val): continue      # realised -> refuted
            newalive.add(k)
        alive = newalive
    os.remove(TMP) if os.path.exists(TMP) else None
    # facts: (s, t, val) never happens.  Drop trivial ones where s is never before t (both values impossible).
    facts = {k for k in alive}
    pairs_never_before = {(s, t) for s, t in itertools.permutations(slots, 2) if (s, t, 0) in facts and (s, t, 1) in facts}
    real = {(s, t, 1 - val) for (s, t, val) in facts if (s, t) not in pairs_never_before}   # forced orientation when s < t
    print(f'N={N}: {calls} calls, {len(real)} forced orientations, {len(pairs_never_before)} ordered pairs never in this order', flush=True)
    surv_all = real if surv_all is None else surv_all & real
nm = lambda s: f'{s[0]}{s[1]}'
print('forced for every N:', len(surv_all))
for s, t, val in sorted(surv_all):
    print(f'  {nm(s)} < {nm(t)}:', ('(%s,%s,z)' if BL == 'L' else '(w,%s,%s)') % (nm(s), nm(t)), 'cup' if val else 'cap')
