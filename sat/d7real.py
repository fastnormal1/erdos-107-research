# Realizability CEGAR for tau = 5 in D7 signotopes: find a tau>=5 signotope (d7cegar2.py), find a small subset with a
# BFP non-realizability certificate, block that subset's sign pattern (EXTRA file), repeat.  A model with no certificate
# found is kept as a candidate for a realization attempt.   usage: python d7real.py N SECONDS [blockfile]
import sys, os, time, random, subprocess, itertools
from bfp import chi_of, bfp
N, LIM = int(sys.argv[1]), float(sys.argv[2]); BL = sys.argv[3] if len(sys.argv) > 3 else f'd7real_N{N}_blocks.txt'
D = os.path.dirname(os.path.abspath(__file__)); t0 = time.time(); k = 0
def core(chi, lim=90):
    rng = random.Random(len(open(BL).read()) if os.path.exists(BL) else 0); ts = time.time()
    for size in (10, 11, 12, 13, 14):
        for _ in range(400):
            if time.time() - ts > lim: return None
            S = sorted(rng.sample(range(N), size)); nr, used, msg = bfp(N, chi, S)
            if nr:
                S = sorted(used)
                for p in list(S):
                    T = [q for q in S if q != p]; nr2, u2, _ = bfp(N, chi, T)
                    if nr2: S = sorted(u2)
                return S
    return None
while time.time() - t0 < LIM:
    out = os.path.join(D, f'd7real_N{N}_cand.txt')
    if os.path.exists(out): os.replace(out, os.path.join(D, f'd7real_N{N}_w{int(time.time())}.txt'))
    env = dict(os.environ, EXTRA=os.path.join(D, BL), OUT=out)
    try: r = subprocess.run([sys.executable, '-X', 'utf8', os.path.join(D, 'd7cegar2.py'), str(N), '5', '400'], cwd=D, env=env,
                            capture_output=True, text=True, timeout=max(30, LIM - (time.time() - t0)))
    except subprocess.TimeoutExpired: print('cegar timeout', flush=True); break
    last = [l for l in r.stdout.splitlines() if l.startswith('N=')]
    print(f'{time.time()-t0:.0f}s', last[-1] if last else r.stdout[-300:] + r.stderr[-300:], flush=True)
    if not os.path.exists(out): break
    chi = chi_of(N, ''.join(open(out).read().split())); C = core(chi)
    if C is None:
        os.replace(out, os.path.join(D, f'd7real_N{N}_nocert_{int(time.time())}.txt')); print('NO CERTIFICATE FOUND: candidate kept', flush=True); break
    with open(os.path.join(D, BL), 'a') as f:
        f.write(' '.join(f'{a},{b},{c}:{1 if chi[a, b, c] == 1 else 0}' for a, b, c in itertools.combinations(C, 3)) + '\n')
    k += 1; print(f'  blocked core {C} ({len(C)} points)', flush=True)
print(f'done: {k} cores blocked this run, {time.time()-t0:.0f}s', flush=True)
