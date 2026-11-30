# CEGAR for a REAL transfer counterexample with fixed abscissae: xfer.py (ALL=1) gives a signotope, the LP in the
# ordinates decides realizability for these x, a Farkas support (<= N+1 triples) is blocked, repeat.
# usage: python xferlp.py N XMODE seconds      XMODE = lin | sq | rnd<seed>
import sys, os, itertools, subprocess, time, numpy as np
from scipy.optimize import linprog
N, XM, lim = int(sys.argv[1]), sys.argv[2], float(sys.argv[3])
PY = sys.executable; D = os.path.dirname(os.path.abspath(__file__))
x = np.arange(N, dtype=float) if XM == 'lin' else (np.arange(N, dtype=float) ** 2 if XM == 'sq' else np.cumsum(np.random.default_rng(int(XM[3:])).exponential(1, N)))
T = list(itertools.combinations(range(N), 3)); A = np.zeros((len(T), N))
for r, (i, j, k) in enumerate(T): A[r, i] = x[k] - x[j]; A[r, j] = -(x[k] - x[i]); A[r, k] = x[j] - x[i]
BL = os.path.join(D, f'xferlp_N{N}_{XM}_blocks.txt'); MOD = os.path.join(os.environ.get('TMPDIR', D), f'xferlp_{os.getpid()}.txt')
t0 = time.time(); it = 0
while time.time() - t0 < lim:
    it += 1; rest = max(30, int(lim - (time.time() - t0)))
    p = subprocess.run([PY, os.path.join(D, 'xfer.py'), str(N), str(rest), 'AB'], capture_output=True, text=True,
                       env=dict(os.environ, ALL='1', EXTRA=BL, OUT=MOD), cwd=D)
    line = [l for l in p.stdout.splitlines() if l.startswith('N=')]
    if not line or 'SAT' not in line[0] or 'UNSAT' in line[0]: print('iteration', it, line[0] if line else p.stdout[-300:] + p.stderr[-300:]); break
    b = ''.join(open(MOD).read().split()); s = np.array([1 if b[i] == '1' else -1 for i in range(len(T))])
    res = linprog(np.zeros(N), A_ub=-(s[:, None] * A), b_ub=-np.ones(len(T)), bounds=(None, None), method='highs')
    if res.status == 0:
        out = os.path.join(D, f'xferlp_N{N}_REAL_{XM}.txt'); y = res.x
        open(out, 'w').write(''.join(f'{float(x[i])!r} {float(y[i])!r}\n' for i in range(N))); print('REALIZED', out, f'after {it} iterations'); break
    M = (s[:, None] * A).T; Aeq = np.vstack([M, np.ones((1, len(T)))]); beq = np.zeros(N + 1); beq[-1] = 1
    r2 = linprog(np.ones(len(T)), A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs-ds')
    sup = [i for i in range(len(T)) if r2.x[i] > 1e-9]
    with open(BL, 'a') as f: f.write(' '.join(f'{T[i][0]},{T[i][1]},{T[i][2]}:{b[i]}' for i in sup) + '\n')
    if it % 10 == 0: print(f'iteration {it}: blocked {len(sup)} triples ({time.time()-t0:.0f}s)', flush=True)
else: print(f'time out after {it} iterations')
