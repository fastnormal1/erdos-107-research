# Anchored staircase test: labels relative to the leftmost point 0, c/d = 0 when no cup/cap from 0 ends with edge pq.
# A(q) = down-closure of {(c(p,q), d(p,q))}.  Check  A(r) not subset of A(q)  for all q < r  (all n-gon-free sets),
# and count the distinct staircases used.  usage: python stair.py n N0 N1 x
import sys, itertools
src = open(__file__.replace('stair.py', 'rulesearch.py'), encoding='utf8').read().split('clauses, vecs')[0]
exec(src)
def lab(o, N, cap):
    E = {(0, q): 2 for q in range(1, N)}
    for p in range(1, N):
        for q in range(p + 1, N):
            E[p, q] = max([E[r, p] + 1 for r in range(p) if E[r, p] > 0 and o[r, p, q] == cap] + [0])
    return E
for N in range(N0, N1 + 1):
    sets = enum(N); bad = 0; shapes = set(); worst = None
    for o in sets:
        c, d = lab(o, N, 0), lab(o, N, 1)
        A = [None] + [frozenset((x, y) for p in range(q) for x in range(c[p, q] + 1) for y in range(d[p, q] + 1)) for q in range(1, N)]
        for q in range(1, N):
            shapes.add(A[q])
            for r in range(q + 1, N):
                if A[r] <= A[q]: bad += 1; worst = worst or (o, q, r); break
    print(f'N={N}: {len(sets)} sets, violations of A(r)<=A(q): {bad}, distinct staircases {len(shapes)}', flush=True)
