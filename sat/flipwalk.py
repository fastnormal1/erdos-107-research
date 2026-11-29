# Random walk on n-gon-free signotopes by single triple flips (keeps the 4-point axiom and n-gon-freeness),
# starting from a real point set; every TEST accepted flips the D(n) partition is checked by SAT.
# A failure = signotope with no convex n-gon and no D(n) partition -> D(n) is false (abstractly).
# usage: python flipwalk.py points.txt n steps test_every seed
import sys, random, itertools, subprocess, os
from fractions import Fraction as Fr
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, n, STEPS, TEST, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
DRIFT = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0   # prob. of choosing a triple still equal to the start
random.seed(SEED)
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
pts = sorted(tuple(Fr(v) for v in l.split()) for l in open(F) if l.strip()); N = len(pts)
def orient(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
o = {t: int(orient(*(pts[i] for i in t)) > 0) for t in itertools.combinations(range(N), 3)}
def quad_ok(q):
    a, b, c, d = q; return (o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]) in ALLOWED
def convex(q):
    a, b, c, d = q; return o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
def gon_through(t):                       # is there a convex n-gon containing the triple t?
    others = [p for p in range(N) if p not in t]
    def ext(T, start):
        if len(T) == n: return True
        for j in range(start, len(others)):
            q = others[j]; U = tuple(sorted(T + (q,)))
            if all(convex(Q) for Q in itertools.combinations(U, 4) if q in Q) and ext(U, j + 1): return True
        return False
    return ext(tuple(sorted(t)), 0)
def dpartition():
    X = lambda p, i: p * (n - 1) + i + 1
    cls = [[X(p, i) for i in range(n - 1)] for p in range(N)]
    cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(n - 1), 2)]
    def chains(cap, L):
        out = []
        def dfs(ch):
            if len(ch) == L: out.append(ch); return
            for q in range(ch[-1] + 1, N):
                if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
        for p in range(N): dfs([p])
        return out
    for i in range(n - 1):
        for K in chains(0, n - i): cls.append([-X(p, i) for p in K])
        for K in chains(1, i + 2): cls.append([-X(p, i) for p in K])
    f = f'fw_{SEED}.cnf'; open(f, 'w').write(f'p cnf {N * (n - 1)} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
    return 'UNSATISFIABLE' not in r.stdout
T = list(o); acc = tested = 0; seen = set(); o0 = dict(o)
def flippable(t):
    o[t] ^= 1; a, b, c = t
    r = all(quad_ok(tuple(sorted((a, b, c, d)))) for d in range(N) if d not in t); o[t] ^= 1; return r
FL = [t for t in T if flippable(t)]; print(f'{N} points, {len(FL)} flippable triples at start', flush=True)
for step in range(STEPS):
    if not FL: print('no flippable triple'); break
    away = [x for x in FL if o[x] == o0[x]]
    t = random.choice(away if away and random.random() < DRIFT else FL); o[t] ^= 1; ok = True
    if ok: ok = not gon_through(t)              # the old set is n-gon-free, so a new n-gon must contain t
    if not ok: o[t] ^= 1; continue
    acc += 1
    FL = [x for x in T if flippable(x)]
    if acc % TEST == 0:
        key = ''.join(str(o[x]) for x in T)
        if key in seen: continue
        seen.add(key); tested += 1
        if not dpartition():
            open(f'fw_ce_{n}_{SEED}.txt', 'w').write(key)
            print(f'step {step} acc {acc}: D({n}) FAILS on this {N}-point {n}-gon-free signotope -> saved', flush=True); break
        if tested % 10 == 0:
            dist = sum(o[x] != int(orient(*(pts[i] for i in x)) > 0) for x in T)
            print(f'step {step} acc {acc} tested {tested} all have D({n}); flipped triples vs start {dist}', flush=True)
print(f'done: {STEPS} steps, {acc} accepted flips, {tested} distinct sets tested')
