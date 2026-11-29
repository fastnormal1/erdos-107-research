# Is there always a D(n) partition whose classes are x-INTERVALS (in some order of the classes)?
# usage: python intervals.py n N0 N1
import sys, itertools
src = open(__file__.replace('intervals.py', 'rulesearch.py'), encoding='utf8').read().split('clauses, vecs')[0]
exec(src)
def longest(o, j, k, cap):                 # longest cap/cup inside points j..k
    E, best = {}, min(k - j + 1, 2)
    for p in range(j, k + 1):
        for q in range(j, p):
            E[q, p] = 1 + max([E[r, q] for r in range(j, q) if o[r, q, p] == cap] + [1]); best = max(best, E[q, p])
    return best
def interval_partition(o, N, fixed=None):
    ok = {}
    for j in range(N):
        for k in range(j, N):
            cu, ca = longest(o, j, k, 0), longest(o, j, k, 1)
            for c in range(n - 1): ok[j, k, c] = cu < n - c and ca < c + 2
    reach = {(0, frozenset())}                 # (next point, used classes)
    for start in range(N):
        for (s, used) in [x for x in reach if x[0] == start]:
            for c in range(n - 1):
                if c in used or (fixed and used and c != max(used) + 1 and fixed == 'asc'): continue
                for k in range(start, N):
                    if not ok[start, k, c]: break
                    reach.add((k + 1, used | {c}))
    return any(s == N for s, _ in reach)
for N in range(N0, N1 + 1):
    sets = enum(N)
    print(f'N={N}: {len(sets)} sets; interval partition exists for {sum(interval_partition(o, N) for o in sets)}', flush=True)
