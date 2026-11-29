# Exact check of a candidate real counterexample: coordinates (floats read as exact rationals, or integers),
# general position, number of convex hexagons, and ALL 2-colourings for a monochromatic convex pentagon.
# Convex position = no point strictly inside a triangle of three others (exact integer/rational arithmetic).
# usage: python verify_points.py points.txt        (one "x y" per line)
import sys, itertools
from fractions import Fraction as F
P = [tuple(F(v) for v in l.split()) for l in open(sys.argv[1]) if l.strip()]
N = len(P)
det = lambda a, b, c: (P[b][0] - P[a][0]) * (P[c][1] - P[a][1]) - (P[b][1] - P[a][1]) * (P[c][0] - P[a][0])
D = {t: det(*t) for t in itertools.combinations(range(N), 3)}
assert all(v != 0 for v in D.values()), 'three collinear points'
def ori(a, b, c):
    s = tuple(sorted((a, b, c))); p = sum(1 for i, j in ((0, 1), (0, 2), (1, 2)) if (a, b, c)[i] > (a, b, c)[j])
    return (D[s] > 0) != bool(p % 2)
c4 = {q: not any(ori(x, y, p) == ori(y, z, p) == ori(z, x, p)
                 for p in q for x, y, z in itertools.combinations([v for v in q if v != p], 3))
      for q in itertools.combinations(range(N), 4)}
cvx = lambda S: all(c4[q] for q in itertools.combinations(S, 4))
hexes = [S for S in itertools.combinations(range(N), 6) if cvx(S)]
pent = [sum(1 << i for i in S) for S in itertools.combinations(range(N), 5) if cvx(S)]
full = (1 << N) - 1
good = [A for A in range(1, 1 << N, 2) if not any(m & A == m or m & (full ^ A) == m for m in pent)]
print(f'{N} points, convex hexagons {len(hexes)} {hexes[:3]}, convex pentagons {len(pent)}, good splits {len(good)}')
print('REAL COUNTEREXAMPLE TO HALF-DELETION (h=6)' if N == 16 and not hexes and not good else 'not a counterexample')
