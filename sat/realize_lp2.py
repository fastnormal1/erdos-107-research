# Soft alternating LP: minimise total violation sum(slack) s.t. sign*det + slack >= eps (det bilinear in x, y).
# usage: python realize_lp2.py bits.txt N rounds seeds
import sys, itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
f, N, R, S = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
bits = list(map(int, open(f).read().split())); T = list(itertools.combinations(range(N), 3)); M = len(T)
sg = np.array([1.0 if b else -1.0 for b in bits]); EPS = 1e-3
def lp(coef, extra_rows, bounds):
    # variables: N coords + M slacks; rows: -(s*lin) - slack <= -EPS
    A = lil_matrix((M + len(extra_rows), N + M)); b = np.full(M + len(extra_rows), -EPS)
    for r, (i, j, k) in enumerate(T):
        ci, cj, ck = coef(i, j, k); s = sg[r]
        A[r, i] = -s * ci; A[r, j] = -s * cj; A[r, k] = -s * ck; A[r, N + r] = -1
    for q, (i, i2) in enumerate(extra_rows): A[M + q, i] = 1; A[M + q, i2] = -1
    res = linprog(np.r_[np.zeros(N), np.ones(M)], A_ub=A.tocsr(), b_ub=b, bounds=bounds + [(0, None)] * M, method='highs')
    return res.x[:N], res.fun
def wrong(x, y):
    return int(sum(1 for q, (i, j, k) in enumerate(T) if sg[q] * ((x[j]-x[i])*(y[k]-y[i]) - (y[j]-y[i])*(x[k]-x[i])) <= 0))
best = 10 ** 9
for seed in range(S):
    rng = np.random.default_rng(seed); x = np.sort(rng.random(N)) * N
    for r in range(R):
        y, v1 = lp(lambda i, j, k: (x[k]-x[j], x[i]-x[k], x[j]-x[i]), [], [(-N * N, N * N)] * N)
        x, v2 = lp(lambda i, j, k: (y[j]-y[k], y[k]-y[i], y[i]-y[j]), [(i, i + 1) for i in range(N - 1)], [(0, N)] * N)
        w = wrong(x, y); best = min(best, w)
        if w == 0: np.savetxt(f + '.pts', np.c_[x, y], fmt='%.17g'); print(f'REALIZED seed {seed} round {r}'); sys.exit()
    print(f'seed {seed}: violation {v2:.3g}, wrong {w}', flush=True)
print('not realized, best wrong', best, 'of', M)
