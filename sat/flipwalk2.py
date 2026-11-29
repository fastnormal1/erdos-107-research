# Random walk by single triple flips (4-point axiom kept, no convex n-gon kept) that STAYS INSIDE the region of
# signotopes WITHOUT a D(n) partition (a flip that creates a D(n) partition is undone).  D'(n) can only fail there,
# so every accepted set is tested for a D'(n) partition.  Start = a known D(n) counterexample (bits).
# usage: python flipwalk2.py bits N n steps seed
import sys, random, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, N, n, STEPS, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
STAY = int(sys.argv[6]) if len(sys.argv) > 6 else 1   # 0 = free walk (no D test), only D' tested
random.seed(SEED); K_ = n - 1
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
T = list(itertools.combinations(range(N), 3))
o = {t: int(c) for t, c in zip(T, open(F).read().strip())}; o0 = dict(o)
def quad_ok(q):
    a, b, c, d = q; return (o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]) in ALLOWED
def convex(q):
    a, b, c, d = q; return o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
def gon_through(t):
    others = [p for p in range(N) if p not in t]
    def ext(S, start):
        if len(S) == n: return True
        for j in range(start, len(others)):
            q = others[j]; U = tuple(sorted(S + (q,)))
            if all(convex(Q) for Q in itertools.combinations(U, 4) if q in Q) and ext(U, j + 1): return True
        return False
    return ext(tuple(sorted(t)), 0)
def chains(cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
def has_partition(swaps):
    X = lambda p, i: p * K_ + i + 1; W = lambda i: N * K_ + i + 1
    cls = [[X(p, i) for i in range(K_)] for p in range(N)]
    cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(K_), 2)]
    if not swaps: cls += [[-W(i)] for i in range(K_)]
    cc = {L: (chains(0, L), chains(1, L)) for L in range(2, n + 1)}
    for i in range(K_):
        for w in ((0, 1) if swaps else (0,)):
            cu, ca = (i + 2, n - i) if w else (n - i, i + 2); g = [W(i)] if w == 0 else [-W(i)]
            for K in cc[cu][0]: cls.append(g + [-X(p, i) for p in K])
            for K in cc[ca][1]: cls.append(g + [-X(p, i) for p in K])
    f = f'fw2_{SEED}_{os.getpid()}.cnf'
    open(f, 'w').write(f'p cnf {N * K_ + K_} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
    return 'UNSATISFIABLE' not in r.stdout
if STAY: assert not has_partition(False), 'start set has a D(n) partition'
assert has_partition(True), "start set already has no D'(n) partition"
def flippable(t):
    o[t] ^= 1; a, b, c = t
    r = all(quad_ok(tuple(sorted((a, b, c, d)))) for d in range(N) if d not in t); o[t] ^= 1; return r
FL = [t for t in T if flippable(t)]; print(f'{N} points n={n}: {len(FL)} flippable triples at start', flush=True)
acc = rejD = rejG = 0; seen = set()
for step in range(STEPS):
    t = random.choice(FL); o[t] ^= 1
    if gon_through(t): o[t] ^= 1; rejG += 1; continue
    if STAY and has_partition(False): o[t] ^= 1; rejD += 1; continue      # left the D-failing region
    acc += 1; FL = [x for x in T if flippable(x)]
    key = ''.join(str(o[x]) for x in T)
    if key in seen: continue
    seen.add(key)
    if not has_partition(True):
        out = f'../gdpart/fw2_Dprime_ce_{n}_{N}_{SEED}_{STAY}.txt'; open(out, 'w').write(key)
        print(f"step {step}: NO D'({n}) partition on this {N}-point {n}-gon-free signotope -> {out}", flush=True); break
    if len(seen) % 20 == 0:
        dist = sum(o[x] != o0[x] for x in T)
        print(f"step {step}: {len(seen)} distinct D-failing sets, all have D'; rejected gon {rejG} D-ok {rejD}; dist {dist}", flush=True)
print(f'done: {STEPS} steps, {len(seen)} distinct D-failing sets tested')
