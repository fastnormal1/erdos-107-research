# Try to realize a cup/cap triple colouring (sorted by x) by real points: numeric search (Adam on hinge losses).
# usage: python realize.py bits.txt N restarts
import sys, itertools, numpy as np
f, N, R = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
bits = list(map(int, open(f).read().split())); T = np.array(sorted(itertools.combinations(range(N), 3)))
s = np.array([1.0 if b else -1.0 for b in bits])            # +1 cup (ccw), -1 cap
I, J, K = T[:, 0], T[:, 1], T[:, 2]
best = None
for r in range(R):
    rng = np.random.default_rng(r)
    u = rng.normal(0, 1, N); y = rng.normal(0, 1, N)       # x = cumsum(exp(u))
    params = [u, y]; m = [np.zeros(N), np.zeros(N)]; v = [np.zeros(N), np.zeros(N)]
    for it in range(1, 6001):
        x = np.cumsum(np.exp(u)); x = x / x[-1]; ys = y / (np.abs(y).max() + 1e-9)
        d = (x[J] - x[I]) * (ys[K] - ys[I]) - (ys[J] - ys[I]) * (x[K] - x[I])
        marg = s * d; viol = marg < 1e-3
        nbad = int((marg <= 0).sum())
        if nbad == 0:
            print(f'restart {r} it {it}: REALIZED (all {len(s)} orientations correct, min margin {marg.min():.2e})')
            np.savetxt(f + '.pts', np.c_[x, ys]); sys.exit()
        # gradient of sum over violated of (1e-3 - marg) w.r.t. x, ys (finite form)
        gx = np.zeros(N); gy = np.zeros(N); w = -s * viol
        dx_ji, dy_ki, dy_ji, dx_ki = x[J] - x[I], ys[K] - ys[I], ys[J] - ys[I], x[K] - x[I]
        np.add.at(gx, J, w * dy_ki); np.add.at(gx, I, -w * dy_ki); np.add.at(gy, K, w * dx_ji); np.add.at(gy, I, -w * dx_ji)
        np.add.at(gy, J, -w * dx_ki); np.add.at(gy, I, w * dx_ki); np.add.at(gx, K, -w * dy_ji); np.add.at(gx, I, w * dy_ji)
        # chain rule for x = cumsum(exp(u)) / total (ignore normalisation), ys ~ y
        gu = np.exp(u) * np.cumsum(gx[::-1])[::-1]
        for p_, g_, k_ in ((u, gu, 0), (y, gy, 1)):
            m[k_] = 0.9 * m[k_] + 0.1 * g_; v[k_] = 0.999 * v[k_] + 0.001 * g_ * g_
            p_ -= 0.01 * (m[k_] / (1 - 0.9 ** it)) / (np.sqrt(v[k_] / (1 - 0.999 ** it)) + 1e-12)
    if best is None or nbad < best: best = nbad
    print(f'restart {r}: {nbad} wrong orientations left', flush=True)
print('not realized; best', best)
