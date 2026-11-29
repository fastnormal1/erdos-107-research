# Geometric search for a REAL counterexample to half-deletion (h = 6): 16 points in the plane, no convex hexagon,
# and no split 8/8 in which both halves avoid convex pentagons.  Simulated annealing on coordinates,
# cost = 1000 * #convex hexagons + #good splits.  Convexity from point orientations (no point in a triangle
# of three others), so no sorting assumption.  Starts from partial realizations (realize.py *.partial).
# usage: python anneal.py partialfile steps seed out.txt
import sys, itertools, math, random
import numpy as np
N = 16
part, STEPS, SEED, OUT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
HW = float(sys.argv[5]) if len(sys.argv) > 5 else 1000   # weight of one convex hexagon in the cost
random.seed(SEED); np.random.seed(SEED)
T = np.array(list(itertools.combinations(range(N), 3)))
tix = {tuple(t): i for i, t in enumerate(T.tolist())}
Q4 = list(itertools.combinations(range(N), 4))
q4t = np.array([[tix[a, b, c], tix[a, b, d], tix[a, c, d], tix[b, c, d]] for a, b, c, d in Q4])
def conv_table():                        # 16 sign patterns of (abc, abd, acd, bcd) -> convex position?
    tab = np.zeros(16, bool)
    for m in range(16):
        val = dict(zip([(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)], [1 if m >> k & 1 else -1 for k in range(4)]))
        def chi(a, b, c):
            s = tuple(sorted((a, b, c))); p = sum(1 for i, j in ((0, 1), (0, 2), (1, 2)) if (a, b, c)[i] > (a, b, c)[j])
            return val[s] * (-1) ** p
        tab[m] = not any(chi(q, r, p) == chi(r, s, p) == chi(s, q, p) for p in range(4)
                         for q, r, s in itertools.combinations([i for i in range(4) if i != p], 3))
    return tab
TAB = conv_table()
q4ix = {q: i for i, q in enumerate(Q4)}
H6 = np.array([[q4ix[q] for q in itertools.combinations(S, 4)] for S in itertools.combinations(range(N), 6)])
S5 = list(itertools.combinations(range(N), 5))
P5 = np.array([[q4ix[q] for q in itertools.combinations(S, 4)] for S in S5])
M5 = np.array([sum(1 << i for i in S) for S in S5], np.int64)
SPL = np.array([1 | sum(1 << i for i in r) for r in itertools.combinations(range(1, N), 7)], np.int64)
FULL = (1 << N) - 1
def evaluate(X):
    u = X[T[:, 1]] - X[T[:, 0]]; v = X[T[:, 2]] - X[T[:, 0]]
    d = u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0]
    if np.any(d == 0): return 10 ** 9, 0, 0
    b = (d > 0).astype(np.int64)
    c4 = TAB[(b[q4t] << np.arange(4)).sum(1)]
    nh = int(c4[H6].all(1).sum())
    pm = M5[c4[P5].all(1)]
    A = SPL[None, :]; P = pm[:, None]
    bad = ((P & A) == P) | ((P & (FULL ^ A)) == P)
    ng = int((~bad.any(0)).sum()) if len(pm) else len(SPL)
    return HW * nh + ng, nh, ng
START = None
if part.endswith('.npy.txt') or part.endswith('best.txt'): START = np.loadtxt(part)
lines = [] if START is not None else [l.split() for l in open(part) if l.strip()]
starts = []
for l in lines:
    P = {int(k): tuple(map(float, v.split(','))) for k, v in (x.split(':') for x in l)}
    starts.append(P)
P = starts[SEED % len(starts)] if starts else {i: tuple(START[i]) for i in range(N)}
pts = np.array(list(P.values())); c = pts.mean(0); sp = np.abs(pts - c).max()
X = np.array([(np.array(P[i]) - c) / sp if i in P else np.random.uniform(-1.5, 1.5, 2) for i in range(N)])
for i in range(N):                      # missing points: best of many random positions at many scales
    if i in P: continue
    cands = []
    for _ in range(1500):
        Y = X.copy(); Y[i] = np.random.normal(0, 1, 2) * 10 ** random.uniform(-2, 2); cands.append((evaluate(Y)[0], Y))
    X = min(cands, key=lambda z: z[0])[1]
cost, nh, ng = evaluate(X); best = (cost, X.copy()); Tm = 3.0
print(f'start: hexagons {nh} good splits {ng}', flush=True)
for step in range(STEPS):
    i = random.randrange(N); Y = X.copy()
    dist = np.sort(np.hypot(*(X - X[i]).T))[1]
    Y[i] = X[i] + np.random.normal(0, 1, 2) * dist * 10 ** random.uniform(-3, 0.5)
    c2, h2, g2 = evaluate(Y)
    if c2 <= cost or random.random() < math.exp((cost - c2) / Tm):
        X, cost, nh, ng = Y, c2, h2, g2
        if cost < best[0]: best = (cost, X.copy())
    Tm = max(0.05, Tm * 0.9997)
    if step % 2000 == 0: print(f'step {step} cost {cost} (hex {nh}, good {ng}) best {best[0]}', flush=True)
    if best[0] == 0: break
np.savetxt(OUT, best[1], fmt='%.17g')
print('best cost', best[0], '-> REAL COUNTEREXAMPLE CANDIDATE (verify exactly)' if best[0] == 0 else '')
