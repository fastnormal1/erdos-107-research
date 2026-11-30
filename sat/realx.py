# Realize a signotope (bits of sorted triples, 1 = cup = counterclockwise) by points: random increasing abscissae, then an
# LP in the ordinates; then alternate (fix y, LP in x with the order kept).  Writes points on success.
# usage: python realx.py N bits out.txt seconds
import sys, itertools, time, numpy as np
from scipy.optimize import linprog
N, f, out, lim = int(sys.argv[1]), sys.argv[2], sys.argv[3], float(sys.argv[4])
b = ''.join(open(f).read().split()); T = list(itertools.combinations(range(N), 3)); s = np.array([1 if b[i] == '1' else -1 for i in range(len(T))])
def lp_y(x):
    A = np.zeros((len(T), N))
    for r, (i, j, k) in enumerate(T): A[r, i] = x[k] - x[j]; A[r, j] = -(x[k] - x[i]); A[r, k] = x[j] - x[i]
    res = linprog(np.zeros(N), A_ub=-(s[:, None] * A), b_ub=-np.ones(len(T)), bounds=(None, None), method='highs')
    return res.x if res.status == 0 else None
def lp_x(y):   # det = x_i (y_j - y_k) + x_j (y_k - y_i) + x_k (y_i - y_j); order x_{i+1} - x_i >= 1
    A = np.zeros((len(T), N))
    for r, (i, j, k) in enumerate(T): A[r, i] = y[j] - y[k]; A[r, j] = y[k] - y[i]; A[r, k] = y[i] - y[j]
    O = np.zeros((N - 1, N))
    for i in range(N - 1): O[i, i] = 1; O[i, i + 1] = -1
    res = linprog(np.zeros(N), A_ub=np.vstack([-(s[:, None] * A), O]), b_ub=np.concatenate([-np.ones(len(T)), -np.ones(N - 1)]), bounds=(None, None), method='highs')
    return res.x if res.status == 0 else None
rng = np.random.default_rng(1); t0 = time.time(); n = 0
while time.time() - t0 < lim:
    n += 1; mode = n % 3
    x = np.cumsum(rng.exponential(1, N)) if mode == 0 else (np.sort(rng.random(N)) * 100 if mode == 1 else np.cumsum(rng.random(N) ** 3 + 0.01))
    y = lp_y(x)
    if y is not None:
        open(out, 'w').write(''.join(f'{float(x[i])!r} {float(y[i])!r}\n' for i in range(N))); print(f'realized after {n} tries ({time.time()-t0:.0f}s)'); break
else: print(f'not realized in {n} random abscissa vectors ({lim:.0f}s)')
