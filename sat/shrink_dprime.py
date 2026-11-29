# Shrink an abstract D'(m) counterexample: greedily delete points while the subset still has NO D'(m) partition
# (checked by verify_dprime.py ... card, which LRAT-verifies each UNSAT).  Saves each smaller counterexample.
# usage: python shrink_dprime.py bits N m workers
import sys, itertools, subprocess, os, random
from concurrent.futures import ThreadPoolExecutor
PY = sys.executable
F, N, m, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
T = list(itertools.combinations(range(N), 3)); o = dict(zip(T, open(F).read().strip()))
cur = list(range(N)); base = os.path.splitext(os.path.basename(F))[0]
def sub(P):
    return ''.join(o[tuple(P[i] for i in t)] for t in itertools.combinations(range(len(P)), 3))
def test(P, tag):
    f = f'shr_{os.getpid()}_{tag}.bits'; open(f, 'w').write(sub(P))
    r = subprocess.run([PY, '-X', 'utf8', 'verify_dprime.py', f, str(len(P)), str(m), 'card'], capture_output=True, text=True).stdout
    os.remove(f); return "NO D'" in r, r
while True:
    cands = [[p for p in cur if p != q] for q in cur]; random.shuffle(cands)
    with ThreadPoolExecutor(W) as ex: res = list(ex.map(lambda a: (a[1], test(a[1], a[0])), enumerate(cands)))
    good = [P for P, (no, _) in res if no]
    print(f'{len(cur)} points: {len(good)} of {len(cands)} one-point deletions still have no D\'({m})', flush=True)
    if not good: print(f'minimal (no single deletion keeps it): {len(cur)} points'); break
    cur = good[0]; out = f'../gdpart/{base}_shr{len(cur)}.txt'; open(out, 'w').write(sub(cur))
    print(f'  -> {out} (kept points {cur})', flush=True)
