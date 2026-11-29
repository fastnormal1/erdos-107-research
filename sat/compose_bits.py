# S = A (+)_r B on bits: A = points 0..NA-1, B = NA..NA+NB-1, o(a,a',b) = r[0], o(a,b,b') = r[1].
# usage: python compose_bits.py A.bits NA B.bits NB out.bits [r=00]
import sys, itertools
fa, NA, fb, NB, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5]; r = sys.argv[6] if len(sys.argv) > 6 else '00'
oa = dict(zip(itertools.combinations(range(NA), 3), open(fa).read().strip())); ob = dict(zip(itertools.combinations(range(NB), 3), open(fb).read().strip()))
s = []
for t in itertools.combinations(range(NA + NB), 3):
    k = sum(x >= NA for x in t)
    s.append(oa[t] if k == 0 else ob[tuple(x - NA for x in t)] if k == 3 else r[k - 1])
open(out, 'w').write(''.join(s)); print(f'{out}: {NA + NB} points, rule {r}')
