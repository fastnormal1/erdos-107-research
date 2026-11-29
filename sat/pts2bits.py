# exact orientation bits (sorted by x) of a real point set; usage: python pts2bits.py points out.bits
import sys, itertools
from fractions import Fraction as F
pts = sorted(tuple(F(v) for v in l.split()) for l in open(sys.argv[1]) if l.strip()); N = len(pts)
assert len({p[0] for p in pts}) == N
det = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
d = [det(*(pts[i] for i in t)) for t in itertools.combinations(range(N), 3)]; assert all(d)
open(sys.argv[2], 'w').write(''.join('1' if v > 0 else '0' for v in d)); print(N, 'points ->', sys.argv[2])
