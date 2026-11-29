# Tries to realize an abstract signotope (orientation bits over sorted triples) by real points sorted by x,
# inserting points left to right: the new point's constraints sign det(pa, pb, p) are linear in p, so its
# feasible region is a convex polygon (half-plane clipping); sample inside it, randomized DFS with backtracking.
# A found realization is re-checked EXACTLY (floats -> Fractions) and its splits are re-checked geometrically:
# convex position = no point inside a triangle of three others (no signotope formula used).
# usage: python realize.py N bitsfile [budget] [out.txt]
import sys, itertools, random, math
from fractions import Fraction as F
N = int(sys.argv[1]); bits = open(sys.argv[2]).read().strip()
BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else 200000; OUT = sys.argv[4] if len(sys.argv) > 4 else None
T = list(itertools.combinations(range(N), 3)); o = {t: 1 if bits[i] == '1' else -1 for i, t in enumerate(T)}
det = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
def clip(poly, f):                       # keep f(v) > 0 part of a convex polygon, f affine
    out = []
    for i in range(len(poly)):
        u, v = poly[i], poly[(i + 1) % len(poly)]; fu, fv = f(u), f(v)
        if fu > 0: out.append(u)
        if (fu > 0) != (fv > 0):
            t = fu / (fu - fv); out.append((u[0] + t * (v[0] - u[0]), u[1] + t * (v[1] - u[1])))
    return out
def chi(a, b, c):                        # orientation of the labelled triple (a, b, c) in the target
    s = tuple(sorted((a, b, c))); p = sum(1 for i, j in ((0, 1), (0, 2), (1, 2)) if (a, b, c)[i] > (a, b, c)[j])
    return o[s] * (-1) ** p
def region(P, k, box):                   # P: dict label -> point; no x-order constraint (checked geometrically)
    cx = sum(p[0] for p in P.values()) / len(P); cy = sum(p[1] for p in P.values()) / len(P)
    span = max(1e-12, max(max(abs(p[0] - cx), abs(p[1] - cy)) for p in P.values())); W = span * box
    poly = [(cx - W, cy - W), (cx + W, cy - W), (cx + W, cy + W), (cx - W, cy + W)]
    for a, b in itertools.combinations(sorted(P), 2):
        s, pa, pb = chi(a, b, k), P[a], P[b]
        poly = clip(poly, lambda v, s=s, pa=pa, pb=pb: s * det(pa, pb, v))
        if len(poly) < 3: return None
    return poly
def sample(poly):
    w = [random.random() ** 3 for _ in poly]; sw = sum(w)
    cx = sum(p[0] for p in poly) / len(poly); cy = sum(p[1] for p in poly) / len(poly)
    x = sum(wi * p[0] for wi, p in zip(w, poly)) / sw; y = sum(wi * p[1] for wi, p in zip(w, poly)) / sw
    lam = random.random()
    return (lam * cx + (1 - lam) * x, lam * cy + (1 - lam) * y)
nodes = 0; maxd = 0; deep = []
def dfs(P, order):
    global nodes, maxd
    maxd = max(maxd, len(P))
    if len(P) >= maxd - 1:
        deep.append(dict(P))
        if len(deep) > 2000: deep.sort(key=len, reverse=True); del deep[400:]
    if len(P) == N: return P
    k = order[len(P)]
    for _ in range(6):
        nodes += 1
        if nodes > BUDGET: return None
        poly = region(P, k, 10 ** random.uniform(0, 6))
        if poly is None: return None
        p = sample(poly); fp = (F(p[0]), F(p[1]))
        if any(chi(a, b, k) * det((F(P[a][0]), F(P[a][1])), (F(P[b][0]), F(P[b][1])), fp) <= 0
               for a, b in itertools.combinations(sorted(P), 2)): continue      # exact side check
        r = dfs({**P, k: p}, order)
        if r: return r
    return None
sol = None
while nodes < BUDGET and sol is None:
    order = list(range(N)); random.shuffle(order)
    a0, a1, a2 = order[:3]
    P0 = {a0: (0.0, 0.0), a1: (1.0, 0.0), a2: (random.uniform(-2, 2), float(chi(a0, a1, a2)))}
    sol = dfs(P0, order)
def polish(P, tries=3):                  # finish a deep partial placement by hinge-loss minimization (scipy)
    import numpy as np
    from scipy.optimize import minimize
    A, Bv, Cv = (np.array([t[i] for t in T]) for i in range(3)); S = np.array([o[t] for t in T], float)
    for _ in range(tries):
        X = np.array([P[i] if i in P else (0.0, 0.0) for i in range(N)], float)
        c = X[[i for i in P]].mean(0); sp = np.abs(X[[i for i in P]] - c).max()
        for i in range(N):
            if i not in P: X[i] = c + sp * np.random.uniform(-3, 3, 2)
        X = (X - c) / sp
        def loss(z):
            Y = z.reshape(N, 2); u = Y[Bv] - Y[A]; v = Y[Cv] - Y[A]
            q = S * (u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0]) / (np.hypot(*u.T) * np.hypot(*v.T) + 1e-300)
            return float((np.maximum(0, 1e-5 - q) ** 2).sum())
        r = minimize(loss, X.ravel(), method='L-BFGS-B', options={'maxiter': 20000, 'maxfun': 10 ** 7})
        Y = r.x.reshape(N, 2); QQ = [(F(float(x)), F(float(y))) for x, y in Y]
        if all(det(QQ[a], QQ[b], QQ[c]) * o[a, b, c] > 0 for a, b, c in T): return [tuple(map(float, p)) for p in Y]
    return None
deep13 = [P for P in deep if len(P) >= N - 3]
if sol is None and deep13:
    deep13.sort(key=len, reverse=True); print(f"polishing {len(deep13)} partial placements", flush=True)
    for P in deep13:
        sol = polish(P)
        if sol: print('polish succeeded from a partial of', len(P), 'points'); break
if sol is None:
    print(f"no realization found within {BUDGET} nodes, deepest {maxd} points")
    if OUT and deep:                     # keep the deepest partial placements for anneal.py
        deep.sort(key=len, reverse=True)
        with open(OUT + '.partial', 'w') as fo:
            for P in deep[:50]: fo.write(' '.join(f'{i}:{x!r},{y!r}' for i, (x, y) in sorted(P.items())) + '\n')
    sys.exit(1)
if isinstance(sol, dict): sol = [sol[i] for i in range(N)]
Q = [(F(x), F(y)) for x, y in sol]
bad = [t for t in T if (det(Q[t[0]], Q[t[1]], Q[t[2]]) > 0) != (o[t] > 0) or det(Q[t[0]], Q[t[1]], Q[t[2]]) == 0]
print('exact orientation mismatches:', len(bad))
sg = {t: det(Q[t[0]], Q[t[1]], Q[t[2]]) > 0 for t in T}
def ori(a, b, c):
    s = sorted((a, b, c)); v = sg[tuple(s)]
    par = sum(1 for i in range(3) for j in range(i + 1, 3) if (a, b, c)[i] > (a, b, c)[j]) % 2
    return v != bool(par)
def inside(p, a, b, c):                  # p strictly inside triangle abc (general position)
    return ori(a, b, p) == ori(b, c, p) == ori(c, a, p)
def convex(S):
    return not any(inside(p, *tri) for tri in itertools.combinations(S, 3) for p in S if p not in tri)
hexes = sum(1 for S in itertools.combinations(range(N), 6) if convex(S))
pent = [sum(1 << i for i in S) for S in itertools.combinations(range(N), 5) if convex(S)]
full = (1 << N) - 1
good = sum(1 for A in range(1, 1 << N, 2) if not any(m & A == m or m & (full ^ A) == m for m in pent))
print(f'geometric: convex hexagons {hexes}, convex pentagons {len(pent)}, good splits {good}')
if OUT:
    with open(OUT, 'w') as fo: fo.write('\n'.join(f'{x!r} {y!r}' for x, y in sol) + '\n')
print('REALIZED COUNTEREXAMPLE' if not bad and hexes == 0 and good == 0 else 'realization check failed')
