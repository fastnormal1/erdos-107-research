# Anchored rule for D(n): X(q) = longest cup from the LEFTMOST point 0 to q, Y(q) = longest cap from 0 to q.
#   rule A: class(q) = X(q)-1, class(0) = 0        rule B: class(q) = n-1-Y(q), class(0) = n-2
#   rule M: class(q) = X(q)-1 if X+Y = n+1 else ... (both A and B tried per point = any choice in [X-1, n-1-Y])
# Motivation: staircase (Moshkovitz-Shapira) counting anchored at point 0 gives exactly C(n-2,i) per class.
# usage: python anchor.py n N0 N1
import sys, itertools
src = open(__file__.replace('anchor.py', 'rulesearch.py'), encoding='utf8').read().split('clauses, vecs')[0]
exec(src)
def anchored(o, N, cap):
    E = {}
    for q in range(1, N): E[0, q] = 2
    for p in range(1, N):
        for q in range(p + 1, N):
            ext = [E[r, p] + 1 for r in range(p) if (r, p) in E and o[r, p, q] == cap]
            if ext: E[p, q] = max(ext)
    return [0] + [max(E[p, q] for p in range(q) if (p, q) in E) for q in range(1, N)]
def valid(o, N, cls):
    for k in range(2, n + 1):
        for K in itertools.combinations(range(N), k):
            cs = {cls[p] for p in K}
            if len(cs) != 1: continue
            i = cs.pop(); tr = [o[t] for t in itertools.combinations(K, 3)]
            if (not any(tr) and k == n - i) or (all(tr) and k == i + 2): return False
    return True
def flex(o, N, X, Y):                      # is there a valid choice class(q) in [X-1, n-1-Y] (point 0 free)?
    rng = [range(n - 1)] + [range(X[q] - 1, n - Y[q]) for q in range(1, N)]
    for cls in itertools.product(*rng):
        if valid(o, N, cls): return True
    return False
for N in range(N0, N1 + 1):
    sets = enum(N); A = B = F = 0
    for o in sets:
        X, Y = anchored(o, N, 0), anchored(o, N, 1)
        assert all(X[q] + Y[q] <= n + 1 for q in range(1, N))
        A += valid(o, N, [0] + [X[q] - 1 for q in range(1, N)])
        B += valid(o, N, [n - 2] + [n - 1 - Y[q] for q in range(1, N)])
        if N <= 7: F += flex(o, N, X, Y)
    print(f'N={N}: {len(sets)} sets; rule A ok {A}, rule B ok {B}, flexible-window ok {F if N <= 7 else "-"}', flush=True)
