# Realizability attempt by alternating LPs: det is bilinear, so for fixed x it is linear in y and vice versa.
# maximise t s.t. s_ijk * det_ijk >= t, |coords| <= 1, x increasing.   usage: python realize_lp.py bits.txt N rounds seeds
import sys, itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
f, N, R, S = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
bits = list(map(int, open(f).read().split())); T = list(itertools.combinations(range(N), 3))
sg = [1.0 if b else -1.0 for b in bits]
def solve_y(x):
    # det = (xj-xi)(yk-yi) - (yj-yi)(xk-xi) = yi*(xj-xk) ... linear: yi*(xk-xj) + yj*(xi-xk) + yk*(xj-xi)
    A = lil_matrix((len(T), N + 1))
    for r, (i, j, k) in enumerate(T):
        s = sg[r]; A[r, i] = -s * (x[k] - x[j]); A[r, j] = -s * (x[i] - x[k]); A[r, k] = -s * (x[j] - x[i]); A[r, N] = 1
    res = linprog(np.r_[np.zeros(N), -1], A_ub=A.tocsr(), b_ub=np.zeros(len(T)), bounds=[(-1, 1)] * N + [(None, 1)], method='highs')
    return res.x[:N], res.x[N]
def solve_x(y):
    # det linear in x: xi*(yj-yk) + xj*(yk-yi) + xk*(yi-yj)
    A = lil_matrix((len(T) + N - 1, N + 1)); b = np.zeros(len(T) + N - 1)
    for r, (i, j, k) in enumerate(T):
        s = sg[r]; A[r, i] = -s * (y[j] - y[k]); A[r, j] = -s * (y[k] - y[i]); A[r, k] = -s * (y[i] - y[j]); A[r, N] = 1
    for i in range(N - 1): A[len(T) + i, i] = 1; A[len(T) + i, i + 1] = -1; b[len(T) + i] = -1e-4   # x_{i+1} >= x_i + 1e-4
    res = linprog(np.r_[np.zeros(N), -1], A_ub=A.tocsr(), b_ub=b, bounds=[(0, 1)] * N + [(None, 1)], method='highs')
    return res.x[:N], res.x[N]
for seed in range(S):
    rng = np.random.default_rng(seed)
    x = np.sort(rng.random(N)) if seed else np.linspace(0, 1, N)
    for r in range(R):
        y, t1 = solve_y(x); x, t2 = solve_x(y)
        if t2 > 1e-12:
            pts = np.c_[x, y]; bad = sum(1 for q, (i, j, k) in enumerate(T)
                if sg[q] * ((x[j]-x[i])*(y[k]-y[i]) - (y[j]-y[i])*(x[k]-x[i])) <= 0)
            print(f'seed {seed} round {r}: margin {t2:.3e}, wrong {bad}', flush=True)
            if bad == 0: np.savetxt(f + '.pts', pts, fmt='%.17g'); print('REALIZED'); sys.exit()
    print(f'seed {seed}: last margins {t1:.3e} {t2:.3e}', flush=True)
print('not realized')
