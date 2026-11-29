# Baek-Balko (SoCG 2025, Def. 13/17, Cor. 15, Thm 19) x-blow-up of the set M: 2^(k-2) REAL points without a convex
# k-gon, a new construction whose clusters do not have the D(k) class sizes.  Exact Fraction coordinates.
# Then: verify no convex k-gon, and test whether a D(k) partition exists (inner SAT as in dpart.py).
# usage: python bbconstruct.py k x
import sys, itertools, subprocess, os
from fractions import Fraction as Fr
from math import comb
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
k, X = int(sys.argv[1]), int(sys.argv[2]); m = k - 2 * X
def orient(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def P(a, u):                              # Erdos-Szekeres set: no a-cap, no u-cup, flat (all slopes in (-1,1)), width <= 1
    if a <= 1 or u <= 1: return []
    if a == 2 or u == 2: return [(Fr(0), Fr(0))]
    L, R = P(a, u - 1), P(a - 1, u)       # L left of and deep below R
    pts = [(x / 10, y / 10) for x, y in L] + [(Fr(1, 2) + x / 10, Fr(1) + y / 10) for x, y in R]
    return [(x, y / 4) for x, y in pts]   # flatten: slopes of L-R pairs ~ 2/(1/2) -> /4 keeps |slope| < 1
def sig(pts):                             # signotope (dict) of x-sorted pts; asserts general position
    pts = sorted(pts); assert len({p[0] for p in pts}) == len(pts)
    o = {}
    for t in itertools.combinations(range(len(pts)), 3):
        v = orient(*(pts[i] for i in t)); assert v != 0; o[t] = 1 if v > 0 else 0
    return pts, o
def maxgon(o, N):                         # size of largest convex subset (cup+cap with common ends)
    best = min(N, 2)
    for p in range(N):
        cu, ca = {}, {}
        for q in range(p + 1, N):
            cu[p, q] = ca[p, q] = 2
        for r in range(p + 1, N):
            for q in range(r + 1, N):
                c1 = [cu[s, r] + 1 for s in range(p, r) if (s, r) in cu and o[s, r, q] == 0]
                c2 = [ca[s, r] + 1 for s in range(p, r) if (s, r) in ca and o[s, r, q] == 1]
                if c1: cu[r, q] = max(cu.get((r, q), 0), max(c1))
                if c2: ca[r, q] = max(ca.get((r, q), 0), max(c2))
        for q in range(p + 1, N):
            bc = max(cu[r, q] for r in range(p, q) if (r, q) in cu); bk = max(ca[r, q] for r in range(p, q) if (r, q) in ca)
            best = max(best, bc + bk - 2)
    return best
# ---- base points of M (Definition 17), placed on two steep convex curves meeting near x = 0
mm = m; base_l, base_r = [], []
for i in range(1, mm):
    t = Fr(i - 1)
    base_l.append((Fr(-mm) + t, Fr(10) ** (i - 1) - 1))
    base_r.append((Fr(mm) - t, Fr(10) ** (i - 1) - 1 + Fr(1, 1000) * (Fr(10) ** (i - 1))))
Mpts = []
for i in range(1, mm):                    # cluster C_l_i = P(m-i+1, i),  C_r_i = P(m-i, i+1), tiny and flat
    for (cx, cy), cl, sg in ((base_l[i - 1], P(mm - i + 1, i), 1), (base_r[i - 1], P(mm - i, i + 1), -1)):
        Mpts += [(cx + sg * x / 10 ** 4, cy + y / 10 ** 6) for x, y in cl]      # right clusters mirrored
Mpts, oM = sig(Mpts); NM = len(Mpts)
print(f'M: {NM} points (expect {2 ** (m - 2)}), largest convex subset {maxgon(oM, NM)} (must be < {m})')
# ---- s_i: largest left-gon (p_i rightmost) for left points, right-gon (p_i leftmost) for right points
Lth = NM // 2                             # left points = P' (the left half by x)
def gon_end(o, N, q, right):              # largest convex subset with q as rightmost (right=False) / leftmost point
    best = 1
    for p in range(N):
        a, b = (p, q) if not right else (q, p)
        if a >= b: continue
        # longest cup/cap from a to b
        def chain(cap):
            E = {(a, j): 2 for j in range(a + 1, b + 1)}
            for r in range(a + 1, b):
                for j in range(r + 1, b + 1):
                    c = [E[s, r] + 1 for s in range(a, r) if (s, r) in E and o[s, r, j] == cap]
                    if c: E[r, j] = max(E.get((r, j), 0), max(c))
            return max(E[r, b] for r in range(a, b) if (r, b) in E)
        best = max(best, chain(0) + chain(1) - 2)
    return best
s = [gon_end(oM, NM, i, i >= Lth) for i in range(NM)]
xs = [X if i < Lth else k - 1 - X - s[i] for i in range(NM)]
ys = [k - 1 - X - s[i] if i < Lth else X for i in range(NM)]
print('s_i =', s); print('x_i =', xs); print('y_i =', ys)
assert all(v >= 0 for v in xs + ys)
# ---- (X,Y)-blow-up (Definition 13): clusters rotated clockwise by pi/2 and almost vertical
def Pk(a, u, kk):                         # an ETV-extremal set: here only needed with a cup/cap bound 3 (a cup or cap)
    return P(a, u)
pts = []
for i, (cx, cy) in enumerate(Mpts):
    if i == 0: cl = Pk(k, xs[0] + 2, k)
    elif i == NM - 1: cl = Pk(ys[-1] + 2, k, k)
    else: cl = P(ys[i] + 2, xs[i] + 2)
    pts += [(cx + y / 10 ** 30, cy + (-x) / 10 ** 12) for x, y in cl]   # (x,y) -> (y,-x): clockwise rotation, squashed
pts, o = sig(pts); N = len(pts)
g = maxgon(o, N)
print(f'blow-up: {N} points (expect {2 ** (k - 2)}), largest convex subset {g} (must be < {k})')
if g >= k: sys.exit('construction has a k-gon - fix it')
# ---- D(k) partition: inner SAT
n = k; Xv = lambda p, i: p * (n - 1) + i + 1
cls = [[Xv(p, i) for i in range(n - 1)] for p in range(N)]
cls += [[-Xv(p, i), -Xv(p, j)] for p in range(N) for i, j in itertools.combinations(range(n - 1), 2)]
def chains(cap, L):                       # all L-chains (consecutive triples = all triples for signotopes)
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(tuple(ch)); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
for i in range(n - 1):
    for K in chains(0, n - i): cls.append([-Xv(p, i) for p in K])
    for K in chains(1, i + 2): cls.append([-Xv(p, i) for p in K])
f = 'bbinner.cnf'; open(f, 'w').write(f'p cnf {N * (n - 1)} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
if 'UNSATISFIABLE' in r.stdout: print(f'D({k}) FAILS on this {N}-point set  ->  D(n) is FALSE (realizable counterexample)')
else:
    v = {int(t) for l in r.stdout.splitlines() if l.startswith('v') for t in l.split()[1:] if int(t) > 0}
    phi = [next(i for i in range(n - 1) if Xv(p, i) in v) for p in range(N)]
    print(f'D({k}) partition exists:', ''.join(map(str, phi)), 'class sizes', [phi.count(i) for i in range(n - 1)])
open(f'bb_{k}_{X}_points.txt', 'w').write('\n'.join(f'{x} {y}' for x, y in pts))
