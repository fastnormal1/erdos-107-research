import sys, itertools
import os; __file__ = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), 'intervals.py'); src = open(__file__, encoding='utf8').read().split('for N in range(N0')[0]
exec(src)
def greedy_order(o, N, perm):              # greedy longest-prefix cut with a fixed class order
    s = 0
    for c in perm:
        k = s
        while k < N and longest(o, s, k, 0) < n - c and longest(o, s, k, 1) < c + 2: k += 1
        s = k
    return s == N
perms = list(itertools.permutations(range(n - 1)))
for N in range(N0, N1 + 1):
    sets = enum(N)
    good = [p for p in perms if all(greedy_order(o, N, p) for o in sets)]
    best = max(perms, key=lambda p: sum(greedy_order(o, N, p) for o in sets))
    print(f'N={N}: perms working for ALL sets: {good}; best {best}: {sum(greedy_order(o, N, best) for o in sets)}/{len(sets)}', flush=True)
