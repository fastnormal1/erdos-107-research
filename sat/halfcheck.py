# Independent check of a half-split counterexample (orientation bit string, triples in lexicographic order):
#  (a) signotope axioms on every 4 points, (b) no convex hexagon,
#  (c) EVERY 2-colouring of the points has a monochromatic convex pentagon (all 2^(N-1) splits, no size shortcut).
# usage: python halfcheck.py N bits
import sys, itertools
N, bits = int(sys.argv[1]), sys.argv[2].strip()
T = list(itertools.combinations(range(N), 3)); assert len(bits) == len(T)
o = {t: bits[i] == '1' for i, t in enumerate(T)}
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
conv4 = {}
for a, b, c, d in itertools.combinations(range(N), 4):
    x, y, z, w = o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]
    assert (x, y, z, w) in ALLOWED, ('not a signotope', a, b, c, d)
    conv4[a, b, c, d] = x == y and z == w
cvx = lambda S: all(conv4[q] for q in itertools.combinations(S, 4))
hexes = [S for S in itertools.combinations(range(N), 6) if cvx(S)]
print('convex hexagons:', len(hexes))
pent = [sum(1 << i for i in S) for S in itertools.combinations(range(N), 5) if cvx(S)]
print('convex pentagons:', len(pent))
full = (1 << N) - 1; good = 0
for A in range(1, 1 << N, 2):                    # point 0 in part A
    B = full ^ A
    if not any(m & A == m or m & B == m for m in pent): good += 1
print('splits with no monochromatic convex pentagon:', good, 'of', 1 << (N - 1))
print('COUNTEREXAMPLE CONFIRMED' if not hexes and good == 0 else 'not a counterexample')
