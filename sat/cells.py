# Exhaustive last-point search: for each 15-point partial realization (realize.py *.partial), put the 16th point
# into EVERY cell of the arrangement of the 105 lines through point pairs (one sample per cell, found next to
# every vertex of the arrangement), and evaluate  1000 * #convex hexagons + #good 8/8 splits.
# Cost 0 = a real 16-point set with no convex hexagon whose every 8/8 split has a convex pentagon in one half.
# usage: python cells.py partialfile out.txt [first] [count]
import sys, itertools
import numpy as np
sys.argv, args = sys.argv[:1] + ['-', '0', '0', '-'], sys.argv[1:]
exec(open(__file__.replace('cells.py', 'anneal.py'), encoding='utf8').read().split('START = None')[0])
part, OUT = args[0], args[1]; first = int(args[2]) if len(args) > 2 else 0; count = int(args[3]) if len(args) > 3 else 10 ** 9
rows = [l.split() for l in open(part) if l.strip()][first:first + count]
best_all = (10 ** 18, None)
for r, l in enumerate(rows):
    P = {int(k): tuple(map(float, v.split(','))) for k, v in (x.split(':') for x in l)}
    miss = [i for i in range(N) if i not in P]; assert len(miss) == 1; j = miss[0]
    pts = np.array([P[i] for i in sorted(P)]); c = pts.mean(0); sc = np.abs(pts - c).max(); pts = (pts - c) / sc
    L = [(pts[a], pts[b]) for a, b in itertools.combinations(range(len(pts)), 2)]
    A = np.array([[-(q[1] - p[1]), q[0] - p[0]] for p, q in L]); B = np.array([A[k] @ L[k][0] for k in range(len(L))])
    V = []
    for k1, k2 in itertools.combinations(range(len(L)), 2):
        M = A[[k1, k2]]
        if abs(np.linalg.det(M)) < 1e-14: continue
        V.append(np.linalg.solve(M, B[[k1, k2]]))
    V = np.array(V); cand = {}
    for eps in (1e-10, 1e-7, 1e-4, 1e-2):
        for dx, dy in ((1, 0.37), (-1, -0.37), (0.29, 1), (-0.29, -1), (0.7, -0.7), (-0.7, 0.7)):
            Y = V + eps * np.array([dx, dy]) * (1 + np.abs(V).max(1, keepdims=True))
            S = np.sign(Y @ A.T - B)
            for y, s in zip(Y, S):
                if 0 in s: continue
                cand.setdefault(s.tobytes(), y)
    base = np.array([pts[sorted(P).index(i)] if i in P else (0.0, 0.0) for i in range(N)])
    bc = (10 ** 18, None)
    for y in cand.values():
        X = base.copy(); X[j] = y; cst = evaluate(X)
        if cst[0] < bc[0]: bc = (cst[0], X, cst)
    print(f'partial {first + r}: missing {j}, {len(cand)} cells, best cost {bc[0]} (hex {bc[2][1]}, good {bc[2][2]})', flush=True)
    if bc[0] < best_all[0]: best_all = bc[:2]; np.savetxt(OUT, bc[1], fmt='%.17g')
    if bc[0] == 0: print('REAL COUNTEREXAMPLE CANDIDATE -> verify exactly'); break
print('overall best', best_all[0])
