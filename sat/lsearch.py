# Local search (Metropolis on single triple flips) over 16-point signotopes with no 4-cup and no 7-gon,
# starting from a given set (e.g. CE16, which has only 2 good 10-subsets), minimizing
#   mode p0 : number of good T (10-subsets without a 5-cap)          -> 0 = D'(7) fails for X (+)_00 anything
#   mode np1: number of good T whose complement R contains a 3-cup    -> 0 = "A-type" (not P1)
#   mode x2 : number of good T whose R contains a 5-cap or splits into two 3-cups -> 0 = "B-type" (not E, not P2)
# usage: python lsearch.py bits N mode steps seed [temp]
import sys, random, itertools, math
import numpy as np
F, N, MODE, STEPS, SEED = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
TEMP = float(sys.argv[6]) if len(sys.argv) > 6 else 0.5; random.seed(SEED); n = 7
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
T3 = list(itertools.combinations(range(N), 3)); o = dict(zip(T3, map(int, open(F).read().strip())))
RS = list(itertools.combinations(range(N), N - 10)); RM = np.array([sum(1 << p for p in R) for R in RS], dtype=np.int64)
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
def cup4_through(t):
    for d in range(N):
        if d in t: continue
        K = tuple(sorted(t + (d,)))
        if all(o[u] == 0 for u in itertools.combinations(K, 3)): return True
    return False
def chains(L, val):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(sum(1 << p for p in ch)); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == val: dfs(ch + [q])
    for p in range(N): dfs([p])
    return np.array(out, dtype=np.int64)
CUP3 = [sum(1 << p for p in t) for t in T3]
def score():
    c5 = chains(5, 1)
    good = np.all((RM[:, None] & c5[None, :]) != 0, axis=1) if len(c5) else np.ones(len(RM), bool)
    idx = np.nonzero(good)[0]
    if MODE == 'p0': return len(idx)
    bad = 0
    cups3 = [m for m, t in zip(CUP3, T3) if o[t] == 0]
    for i in idx:
        R = RS[i]; Rm = int(RM[i])
        if MODE == 'np1':
            if any((m & Rm) == m for m in cups3): bad += 1
        else:
            if any((int(c) & Rm) == int(c) for c in c5): bad += 1; continue
            a = R[0]
            for U in itertools.combinations(R[1:], 2):
                V = tuple(x for x in R if x != a and x not in U)
                if o[(a,) + U] == 0 and o[V] == 0: bad += 1; break
    return bad
cur = score(); best = cur; print(f'start {MODE} score {cur}', flush=True)
for step in range(STEPS):
    t = random.choice(T3); o[t] ^= 1; a, b, c = t
    if not all(quad_ok(tuple(sorted((a, b, c, d)))) for d in range(N) if d not in t) or cup4_through(t) or gon_through(t):
        o[t] ^= 1; continue
    s = score()
    if s <= cur or random.random() < math.exp((cur - s) / TEMP): cur = s
    else: o[t] ^= 1; continue
    if cur < best:
        best = cur; print(f'step {step}: {MODE} score {cur}', flush=True)
    if cur == 0:
        out = f'../gdpart/ls_{MODE}_{SEED}.txt'; open(out, 'w').write(''.join(str(o[x]) for x in T3))
        print(f'FOUND {MODE} score 0 at step {step} -> {out}', flush=True); break
print(f'done: best {best}')
