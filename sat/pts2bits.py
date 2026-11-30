# Point file (x y per line) -> bits of sorted triples (1 = cup) after sorting by x, exact rational orientation.
# usage: python pts2bits.py points.txt out_bits.txt
import sys, itertools
from fractions import Fraction as F
P = sorted((F(a), F(b)) for a, b in (l.split() for l in open(sys.argv[1]) if l.strip()))
assert len({p[0] for p in P}) == len(P), 'equal x'
bits = []
for i, j, k in itertools.combinations(range(len(P)), 3):
    d = (P[j][0] - P[i][0]) * (P[k][1] - P[i][1]) - (P[j][1] - P[i][1]) * (P[k][0] - P[i][0])
    assert d != 0, 'collinear'; bits.append('1' if d > 0 else '0')
open(sys.argv[2], 'w').write(' '.join(bits) + '\n'); print(len(P), 'points')
