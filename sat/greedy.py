# Greedy first-fit rules for D(n) on all n-gon-free signotopes with N0..N1 points (enumerated as in rulesearch.py).
# Points left to right; each goes to the first class (in a given class order) where it closes no forbidden chain.
# usage: python greedy.py n N0 N1
import sys, itertools
src = open(__file__.replace('greedy.py', 'rulesearch.py'), encoding='utf8').read().split('clauses, vecs')[0]
exec(src)
def chains_end(o, M, p, k, cap):          # is there a k-chain inside M (sorted, all < p) ending at p ?
    if k <= 1: return True
    if k == 2: return len(M) >= 1
    for K in itertools.combinations(M, k - 1):
        if all(o[t] == cap for t in itertools.combinations(K + (p,), 3)): return True
    return False
def greedy(o, N, order):
    cls = {i: [] for i in range(n - 1)}
    for p in range(N):
        for i in order:
            if not chains_end(o, cls[i], p, n - i, 0) and not chains_end(o, cls[i], p, i + 2, 1):
                cls[i].append(p); break
        else: return False
    return True
orders = {'asc': list(range(n - 1)), 'desc': list(range(n - 2, -1, -1))}
mid = sorted(range(n - 1), key=lambda i: (abs(i - (n - 2) / 2), i)); orders['mid'] = mid; orders['mid_r'] = sorted(range(n - 1), key=lambda i: (abs(i - (n - 2) / 2), -i))
for N in range(N0, N1 + 1):
    sets = enum(N)
    res = {k: sum(greedy(o, N, v) for o in sets) for k, v in orders.items()}
    print(f'N={N}: {len(sets)} sets; greedy successes {res}', flush=True)
