# Guided realization of a target signotope that is CLOSE to a real point set (the guide, labels = x order):
# insert points one by one (those in no flipped triple first), each into its exact feasible convex region
# (half-plane clipping, as in realize.py), trying first the guide position, then the region point nearest
# to it (pulled inside), then random samples; DFS with backtracking. Each placed point is checked EXACTLY.
# usage: python guided.py targetbits.txt guide_points.txt [budget] [out.txt]
import sys, itertools, random
from fractions import Fraction as F
bits = open(sys.argv[1]).read().strip(); G = [tuple(map(float, l.split())) for l in open(sys.argv[2]) if l.strip()]
N = len(G); BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else 20000; OUT = sys.argv[4] if len(sys.argv) > 4 else None
T = list(itertools.combinations(range(N), 3)); o = {t: 1 if bits[i] == '1' else -1 for i, t in enumerate(T)}
det = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
ref = {t: 1 if det(*(G[i] for i in t)) > 0 else -1 for t in T}
flipped = [t for t in T if o[t] != ref[t]]; nfl = [sum(i in t for t in flipped) for i in range(N)]
print(f'{len(flipped)} flipped triples; per point {nfl}', flush=True)
def chi(a, b, c):
    s = tuple(sorted((a, b, c))); p = sum(1 for i, j in ((0, 1), (0, 2), (1, 2)) if (a, b, c)[i] > (a, b, c)[j])
    return o[s] * (-1) ** p
def clip(poly, f):
    out = []
    for i in range(len(poly)):
        u, v = poly[i], poly[(i + 1) % len(poly)]; fu, fv = f(u), f(v)
        if fu > 0: out.append(u)
        if (fu > 0) != (fv > 0):
            t = fu / (fu - fv); out.append((u[0] + t * (v[0] - u[0]), u[1] + t * (v[1] - u[1])))
    return out
span = max(max(p[0] for p in G) - min(p[0] for p in G), max(p[1] for p in G) - min(p[1] for p in G))
cx0, cy0 = sum(p[0] for p in G) / N, sum(p[1] for p in G) / N
def region(P, k, W):
    poly = [(cx0 - W, cy0 - W), (cx0 + W, cy0 - W), (cx0 + W, cy0 + W), (cx0 - W, cy0 + W)]
    for a, b in itertools.combinations(sorted(P), 2):
        s, pa, pb = chi(a, b, k), P[a], P[b]
        poly = clip(poly, lambda v, s=s, pa=pa, pb=pb: s * det(pa, pb, v))
        if len(poly) < 3: return None
    return poly
def nearest(poly, g):
    best, bd = None, 1e300
    for i in range(len(poly)):
        u, v = poly[i], poly[(i + 1) % len(poly)]; dx, dy = v[0] - u[0], v[1] - u[1]; L = dx * dx + dy * dy
        t = 0 if L == 0 else max(0, min(1, ((g[0] - u[0]) * dx + (g[1] - u[1]) * dy) / L))
        q = (u[0] + t * dx, u[1] + t * dy); d = (q[0] - g[0]) ** 2 + (q[1] - g[1]) ** 2
        if d < bd: best, bd = q, d
    return best
def candidates(poly, g):
    c = (sum(p[0] for p in poly) / len(poly), sum(p[1] for p in poly) / len(poly))
    out = [g]; q = nearest(poly, g)
    for e in (1e-9, 1e-6, 1e-3, 1e-1, 0.5):
        out.append((c[0] + (1 - e) * (q[0] - c[0]), c[1] + (1 - e) * (q[1] - c[1])))
    for _ in range(4):
        w = [random.random() ** 3 for _ in poly]; sw = sum(w); lam = random.random()
        x = sum(wi * p[0] for wi, p in zip(w, poly)) / sw; y = sum(wi * p[1] for wi, p in zip(w, poly)) / sw
        out.append((lam * c[0] + (1 - lam) * x, lam * c[1] + (1 - lam) * y))
    return out
def ok(P, k, p):
    fp = (F(p[0]), F(p[1]))
    return all(chi(a, b, k) * det((F(P[a][0]), F(P[a][1])), (F(P[b][0]), F(P[b][1])), fp) > 0
               for a, b in itertools.combinations(sorted(P), 2))
nodes = 0; maxd = 0
def dfs(P, order):
    global nodes, maxd
    maxd = max(maxd, len(P))
    if len(P) == N: return P
    k = order[len(P)]
    if len(P) < 2: return dfs({**P, k: G[k]}, order)
    poly = region(P, k, 50 * span)
    if poly is None: return None
    for p in candidates(poly, G[k]):
        nodes += 1
        if nodes > BUDGET: return None
        if ok(P, k, p):
            r = dfs({**P, k: p}, order)
            if r: return r
    return None
sol = None; tries = 0
while sol is None and nodes < BUDGET:
    order = sorted(range(N), key=lambda i: (nfl[i] + (random.random() * 2 if tries else 0), i)); tries += 1
    sol = dfs({}, order)
if sol is None: print(f'no realization within {BUDGET} nodes ({tries} orders), deepest {maxd}'); sys.exit(1)
X = [sol[i] for i in range(N)]
moved = sum(1 for i in range(N) if X[i] != G[i]); print(f'REALIZED target ({moved} points moved from the guide)')
if OUT:
    with open(OUT, 'w') as fo: fo.write(''.join(f'{x!r} {y!r}\n' for x, y in X))
    print('wrote', OUT, '-> verify with verify_points.py')
