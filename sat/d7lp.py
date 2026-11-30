# Search for a REAL tau=5 D7 point set with fixed abscissae: SAT proposes a tau>=5 signotope (d7cegar2.py); with x fixed,
# realizing it is an LP in y (orientation is linear in y).  Feasible => coordinates (checked exactly).  Infeasible => a
# basic Farkas solution has <= N+1 triples; shrink it and block that sign pattern (valid only for THIS x vector).
# usage: python d7lp.py N SECONDS XMODE      XMODE: lin (x_i = i) | sq (x_i = i^2) | rnd<seed>
import sys, os, time, random, subprocess, itertools
import numpy as np
from scipy.optimize import linprog
N, LIM, XM = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
D = os.path.dirname(os.path.abspath(__file__)); t0 = time.time()
if XM == 'lin': xs = [float(i) for i in range(N)]
elif XM == 'sq': xs = [float(i * i) for i in range(N)]
else:
    r = random.Random(int(XM[3:])); xs = list(np.cumsum([0.2 + r.random() for _ in range(N)]))
BL = os.path.join(D, f'd7lp_N{N}_{XM}_blocks.txt')
T = list(itertools.combinations(range(N), 3))
def row(i, j, k):
    a = np.zeros(N); a[i] = xs[k] - xs[j]; a[j] = -(xs[k] - xs[i]); a[k] = xs[j] - xs[i]; return a
A = np.array([row(*t) for t in T])
def realize(sg, idx):
    # s_t * a_t . y >= 1  <=>  -s_t a_t . y <= -1
    M = -(sg[idx, None] * A[idx]); res = linprog(np.zeros(N), A_ub=M, b_ub=-np.ones(len(idx)), bounds=(None, None), method='highs')
    return res.x if res.status == 0 else None
def farkas(sg, idx):
    # lambda >= 0, sum lambda_t s_t a_t = 0, sum lambda = 1  (exists <=> infeasible)
    M = (sg[idx, None] * A[idx]).T; Aeq = np.vstack([M, np.ones((1, len(idx)))]); beq = np.zeros(N + 1); beq[-1] = 1
    res = linprog(np.ones(len(idx)), A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs-ds')
    return None if res.status != 0 else [idx[i] for i in range(len(idx)) if res.x[i] > 1e-9]
def shrink(sg, sup):
    sup = list(sup)
    for t in list(sup):
        rest = [u for u in sup if u != t]
        if realize(sg, np.array(rest)) is None: sup = rest
    return sup
k = 0
while time.time() - t0 < LIM:
    out = os.path.join(D, f'd7lp_N{N}_cand.txt')
    if os.path.exists(out): os.remove(out)
    extra = os.path.join(D, f'd7lp_N{N}_{XM}_extra.txt')
    with open(extra, 'w') as f:
        for fn in (BL, os.path.join(D, f'd7real_N{N}_blocks.txt')):
            if os.path.exists(fn): f.write(open(fn).read())
    env = dict(os.environ, EXTRA=extra, OUT=out, HITS=os.path.join(D, f'd7hits_N{N}.txt'))
    try: r = subprocess.run([sys.executable, '-X', 'utf8', os.path.join(D, 'd7cegar2.py'), str(N), '5', '400'], cwd=D, env=env,
                            capture_output=True, text=True, timeout=max(30, LIM - (time.time() - t0)))
    except subprocess.TimeoutExpired: print('cegar timeout', flush=True); break
    last = [l for l in r.stdout.splitlines() if l.startswith('N=')]
    print(f'{time.time()-t0:.0f}s', last[-1][:120] if last else (r.stdout[-200:] + r.stderr[-300:]), flush=True)
    if not os.path.exists(out): break
    bits = ''.join(open(out).read().split()); sg = np.array([1.0 if b == '1' else -1.0 for b in bits])
    y = realize(sg, np.arange(len(T)))
    if y is not None:
        fn = os.path.join(D, f'd7lp_N{N}_REAL_{int(time.time())}.txt')
        open(fn, 'w').write(''.join(f'{xs[i]!r} {y[i]!r}\n' for i in range(N))); print('REALIZED with fixed x:', fn, flush=True); break
    sup = farkas(sg, np.arange(len(T))); sup = shrink(sg, sup)
    with open(BL, 'a') as f: f.write(' '.join(f'{a},{b},{c}:{bits[t]}' for t in sup for a, b, c in [T[t]]) + '\n')
    k += 1; print(f'  blocked {len(sup)} triples on points {sorted(set(p for t in sup for p in T[t]))}', flush=True)
print(f'done: {k} blocks this run, {time.time()-t0:.0f}s', flush=True)
