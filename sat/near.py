# Nearest abstract counterexample to a REAL reference set: the halfsplit.py CEGAR (hexagon-free + no good 8/8
# split) plus "at most K orientation flips away from the reference" (sequential counter), K growing.
# A counterexample close to a realizable signotope is the best bet for a realization (then guided.py).
# usage: python near.py ref_points.txt workdir [many_per_K] [Kmax]
import sys, os, itertools, time
from fractions import Fraction as F
REF, WD = sys.argv[1], sys.argv[2]
MANYK = int(sys.argv[3]) if len(sys.argv) > 3 else 5; KMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 80
pts = sorted((tuple(F(v) for v in l.split()) for l in open(REF) if l.strip()))     # labels = x order
os.makedirs(WD, exist_ok=True)
with open(os.path.join(WD, 'ref_sorted.txt'), 'w') as fo:
    fo.write(''.join(f'{float(x)!r} {float(y)!r}\n' for x, y in pts))
sys.argv = [sys.argv[0], str(len(pts)), WD]
src = open(__file__.replace('near.py', 'halfsplit.py'), encoding='utf8').read().split('t0 = time.time()')[0]
exec(src)
det = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
ref = {t: det(pts[t[0]], pts[t[1]], pts[t[2]]) > 0 for t in O}
refbits = ''.join('1' if ref[t] else '0' for t in sorted(O)); open(os.path.join(WD, 'ref_bits.txt'), 'w').write(refbits)
flip = [-O[t] if ref[t] else O[t] for t in sorted(O)]          # true  <=>  triple t flipped
def atmost(lits, K):                     # Sinz sequential counter
    n = len(lits); s = [[new() for _ in range(K)] for _ in range(n)]; cl = []
    for i, x in enumerate(lits):
        cl.append([-x, s[i][0]])
        if i > 0:
            for j in range(K): cl.append([-s[i - 1][j], s[i][j]])
            for j in range(1, K): cl.append([-x, -s[i - 1][j - 1], s[i][j]])
            cl.append([-x, -s[i - 1][K - 1]])
    return cl
def solve_with(card):
    f = os.path.join(WD, 'n.cnf'); cls = base + extra + card
    with open(f, 'w') as fo:
        fo.write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
    if 'UNSATISFIABLE' in r.stdout: return None
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return val
t0 = time.time(); K = 1; nce = 0
while K <= KMAX:
    card = atmost(flip, K); got = 0
    while True:
        val = solve_with(card)
        if val is None: print(f'K={K}: no counterexample within {K} flips ({len(splits)} splits, {time.time()-t0:.0f}s)', flush=True); break
        gs, npent = good_splits(val, 30)
        if gs:
            for A in gs:
                splits.append(A); extra.append([p5(S) for S in mono([i for i in range(N) if A >> i & 1])])
            continue
        bits = ''.join('1' if O[t] in val else '0' for t in sorted(O)); d = sum(a != b for a, b in zip(bits, refbits))
        nce += 1; got += 1; fn = os.path.join(WD, f'near_{nce}.txt'); open(fn, 'w').write(bits)
        print(f'K={K}: COUNTEREXAMPLE {fn} at distance {d}, {npent} pentagons ({time.time()-t0:.0f}s)', flush=True)
        extra.append([-O[t] if O[t] in val else O[t] for t in O])
        if nce >= MANYK: break
    if nce >= MANYK: break
    K = K + 1 if K < 8 else K * 3 // 2
