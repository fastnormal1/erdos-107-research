# REAL version of lsearch.py: Metropolis over real 16-point sets (x-sorted, general position, exact orientations via
# Fractions of the float coordinates) with no 4-cup and no convex 7-gon, minimizing the same scores:
#   np1: good T (10-subset without a 5-cap) whose complement contains a 3-cup   -> 0 = real X1 (not P1)
#   x2 : good T whose complement contains a 5-cap or splits into two 3-cups     -> 0 = real X2 (not E, not P2)
#   p0 : good T at all
# Start: ETV-type set (classes P(4,5), P(3,6), P(2,7) = 10 + 5 + 1) or a points file.
# usage: python rlsearch.py mode steps seed [start|ETV] [temp]
import sys, random, itertools, math, os
from fractions import Fraction as Fr
import numpy as np
MODE, STEPS, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); START = sys.argv[4] if len(sys.argv) > 4 else 'ETV'
TEMP = float(sys.argv[5]) if len(sys.argv) > 5 else 0.5; random.seed(SEED); m = 7
def det(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def sig(pts): return {t: int(det(*(pts[i] for i in t)) > 0) for t in itertools.combinations(range(len(pts)), 3)}
def longest(o, N, cap):
    best = min(N, 2); L = {}
    for q in range(N):
        for p in range(q):
            L[p, q] = max([2] + [L[r, p] + 1 for r in range(p) if o[r, p, q] == cap]); best = max(best, L[p, q])
    return best
def maxgon(o, N):
    best = min(N, 2)
    for p in range(N):
        cu, ca = {}, {}
        for q in range(p + 1, N): cu[p, q] = ca[p, q] = 2
        for r in range(p + 1, N):
            for q in range(r + 1, N):
                c1 = [cu[s, r] + 1 for s in range(p, r) if (s, r) in cu and o[s, r, q] == 0]
                c2 = [ca[s, r] + 1 for s in range(p, r) if (s, r) in ca and o[s, r, q] == 1]
                if c1: cu[r, q] = max(cu.get((r, q), 0), max(c1))
                if c2: ca[r, q] = max(ca.get((r, q), 0), max(c2))
        for q in range(p + 1, N):
            best = max(best, max(cu[r, q] for r in range(p, q) if (r, q) in cu) + max(ca[r, q] for r in range(p, q) if (r, q) in ca) - 2)
    return best
def P(cu, ca):
    if cu <= 1 or ca <= 1: return []
    if cu == 2 or ca == 2: return [(Fr(0), Fr(0))]
    for L, R in ((P(cu, ca - 1), P(cu - 1, ca)), (P(cu - 1, ca), P(cu, ca - 1))):
        for h in (1, -1):
            pts = [(x / 10, y / 10) for x, y in L] + [(Fr(1, 2) + x / 10, h + y / 10) for x, y in R]
            pts = [(x, y / 4) for x, y in pts]
            o = sig(pts)
            if longest(o, len(pts), 0) < cu and longest(o, len(pts), 1) < ca: return pts
    raise SystemExit('P failed')
def valid(o, N): return longest(o, N, 0) < 4 and maxgon(o, N) < m
if START == 'ETV':
    I = [3, 4, 5]; found = None
    for sg in itertools.product((1, -1), repeat=2):
        for bend in (Fr(1, 3), Fr(-1, 3)):
            pts, cy = [], Fr(0)
            for j, i in enumerate(I):
                cy = cy + (sg[j - 1] * 1000 if j else 0) + bend * j
                pts += [(j + x / 10 ** 7, cy + y / 10 ** 7) for x, y in P(m - i, i + 2)]
            pts.sort()
            if valid(sig(pts), len(pts)): found = pts; break
        if found: break
    pts = [(float(x), float(y)) for x, y in found]
else: pts = sorted(tuple(map(float, l.split())) for l in open(START) if l.strip())
N = len(pts); T3 = list(itertools.combinations(range(N), 3)); EX = lambda Q: [(Fr(x), Fr(y)) for x, y in Q]
def orient(Q):
    E = EX(Q); d = {t: det(*(E[i] for i in t)) for t in T3}
    if any(v == 0 for v in d.values()): return None
    return {t: int(v > 0) for t, v in d.items()}
o = orient(pts); assert o and valid(o, N), 'bad start'
RS = list(itertools.combinations(range(N), N - 10)); RM = np.array([sum(1 << p for p in R) for R in RS], dtype=np.int64)
def chains(o, L, val):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(sum(1 << p for p in ch)); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == val: dfs(ch + [q])
    for p in range(N): dfs([p])
    return np.array(out, dtype=np.int64)
def score(o):
    c5 = chains(o, 5, 1)
    good = np.all((RM[:, None] & c5[None, :]) != 0, axis=1) if len(c5) else np.ones(len(RM), bool)
    idx = np.nonzero(good)[0]
    if MODE == 'p0': return len(idx)
    bad = 0; cups3 = [sum(1 << p for p in t) for t in T3 if o[t] == 0]
    for i in idx:
        R = RS[i]; Rm = int(RM[i])
        if MODE == 'np1':
            if any((c & Rm) == c for c in cups3): bad += 1
        else:
            if any((int(c) & Rm) == int(c) for c in c5): bad += 1; continue
            a = R[0]
            for U in itertools.combinations(R[1:], 2):
                V = tuple(x for x in R if x != a and x not in U)
                if o[(a,) + U] == 0 and o[V] == 0: bad += 1; break
    return bad
cur = score(o); best = cur; print(f'{N} real points, start {MODE} score {cur}', flush=True); acc = 0
for step in range(STEPS):
    k = random.randrange(N); q = list(pts)
    dmin = min(math.dist(pts[k], pts[j]) for j in range(N) if j != k)
    s = dmin * 10 ** random.uniform(-4, 0.7)
    q[k] = (pts[k][0] + random.gauss(0, s), pts[k][1] + random.gauss(0, s))
    if (k > 0 and q[k][0] <= q[k - 1][0]) or (k < N - 1 and q[k][0] >= q[k + 1][0]): continue
    o2 = orient(q)
    if o2 is None or o2 == o or not valid(o2, N): continue
    s2 = score(o2)
    if s2 <= cur or random.random() < math.exp((cur - s2) / TEMP):
        pts, o, cur = q, o2, s2; acc += 1
        if cur < best:
            best = cur; print(f'step {step}: {MODE} score {cur} (acc {acc})', flush=True)
        if cur == 0:
            out = f'../gdpart/rls_{MODE}_{SEED}.pts'; open(out, 'w').write(''.join(f'{x!r} {y!r}\n' for x, y in pts))
            print(f'FOUND real {MODE} score 0 at step {step} -> {out}', flush=True); break
    if step % 2000 == 0: print(f'step {step}: cur {cur} best {best} acc {acc}', flush=True)
print(f'done: best {best}')
