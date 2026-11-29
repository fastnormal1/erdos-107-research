# Coordinate descent with exhaustive big moves: take point j out of a real 16-point set, try it in EVERY cell of
# the arrangement of the lines through the other 15 points, keep the best (ties: random, to drift on plateaus).
# cost = HW * #convex hexagons + #good 8/8 splits (anneal.py's evaluate).  Goal: cost 0.
# usage: python descent.py start.txt out.txt sweeps seed [HW]
import sys, itertools, random
import numpy as np
args = sys.argv[1:]
sys.argv = sys.argv[:1] + ['-', '0', '0', '-', args[4] if len(args) > 4 else '1000']
exec(open(__file__.replace('descent.py', 'anneal.py'), encoding='utf8').read().split('START = None')[0])
START, OUT, SWEEPS, SEED = args[0], args[1], int(args[2]), int(args[3]); random.seed(SEED); np.random.seed(SEED)
def cells(pts):                          # one sample point in (almost) every cell of the line arrangement
    L = list(itertools.combinations(range(len(pts)), 2))
    A = np.array([[-(pts[b][1] - pts[a][1]), pts[b][0] - pts[a][0]] for a, b in L]); B = (A * pts[[a for a, _ in L]]).sum(1)
    V = []
    for k1, k2 in itertools.combinations(range(len(L)), 2):
        M = A[[k1, k2]]
        if abs(M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]) < 1e-14: continue
        V.append(np.linalg.solve(M, B[[k1, k2]]))
    V = np.array(V); cand = {}
    for eps in (1e-10, 1e-7, 1e-4, 1e-2):
        for d in ((1, 0.37), (-1, -0.37), (0.29, 1), (-0.29, -1), (0.7, -0.7), (-0.7, 0.7)):
            Y = V + eps * np.array(d) * (1 + np.abs(V).max(1, keepdims=True))
            S = np.sign(Y @ A.T - B)
            for y, s in zip(Y, S):
                if 0 not in s: cand.setdefault(s.tobytes(), y)
    return list(cand.values())
X = np.loadtxt(START); X = (X - X.mean(0)) / np.abs(X - X.mean(0)).max()
cur = evaluate(X); print('start', cur, flush=True)
for sw in range(SWEEPS):
    order = list(range(N)); random.shuffle(order); improved = False
    for j in order:
        others = [i for i in range(N) if i != j]
        best, ties = cur[0], []
        for y in cells(X[others]):
            Y = X.copy(); Y[j] = y; c = evaluate(Y)
            if c[0] < best: best, ties = c[0], [(Y, c)]
            elif c[0] == best: ties.append((Y, c))
        if ties:
            Y, c = random.choice(ties)
            if c[0] < cur[0]: improved = True
            X, cur = (Y - Y.mean(0)) / np.abs(Y - Y.mean(0)).max(), c
        print(f'sweep {sw} point {j}: cost {cur[0]} (hex {cur[1]}, good {cur[2]})', flush=True)
        np.savetxt(OUT, X, fmt='%.17g')
        if cur[0] == 0: print('COST 0 -> verify with verify_points.py'); sys.exit(0)
    if not improved: print(f'sweep {sw}: no strict improvement (plateau moves only)', flush=True)
