# Independent check of a REAL point set (exact rationals): general position, distinct x, NO convex n-gon by pure
# geometry (a subset is in convex position iff no point lies inside a triangle of three others), then its orientation
# bits (sorted by x) go to verify_dpart.py (CNF from the definition + LRAT proof checked) for the D(n) partition.
# usage: python verify_real.py points.txt n
import sys, itertools, subprocess, os
from fractions import Fraction as F
pts = sorted(tuple(F(v) for v in l.split()) for l in open(sys.argv[1]) if l.strip()); n = int(sys.argv[2]); N = len(pts)
det = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
assert len({p[0] for p in pts}) == N, 'equal x'
assert all(det(*(pts[i] for i in t)) != 0 for t in itertools.combinations(range(N), 3)), 'collinear triple'
sg = lambda a, b, c: det(pts[a], pts[b], pts[c]) > 0
def inside(p, a, b, c): return sg(a, b, p) == sg(b, c, p) == sg(c, a, p)
# convex position of a set = every 4-subset in convex position (Caratheodory); 4-subset convex = no point in triangle
conv4 = {Q: not any(inside(p, *[x for x in Q if x != p]) for p in Q) for Q in itertools.combinations(range(N), 4)}
def largest():
    best = 3
    def ext(S, start):
        nonlocal best; best = max(best, len(S))
        for q in range(start, N):
            if all(conv4[tuple(sorted(Q + (q,)))] for Q in itertools.combinations(S, 3)): ext(S + (q,), q + 1)
    for t in itertools.combinations(range(N), 3): ext(t, t[2] + 1)
    return best
g = largest()
print(f'{N} real points, general position, distinct x; largest subset in convex position: {g}  (need < {n})')
bits = ''.join('1' if sg(*t) else '0' for t in itertools.combinations(range(N), 3))
bf = f'vr_{os.getpid()}.bits'; open(bf, 'w').write(bits)
r = subprocess.run([sys.executable, '-X', 'utf8', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_dpart.py'), bf, str(N), str(n)],
                   capture_output=True, text=True); os.remove(bf); print(r.stdout.strip())
