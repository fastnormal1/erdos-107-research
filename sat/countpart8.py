# number of D(5) partitions (point + point + cup<=3 + cap<=3, classes 0,3,1,2) of every 5-gon-free signotope on N points
import sys, itertools
from collections import Counter
N0_, N1_ = map(int, sys.argv[1:3])
sys.argv = [sys.argv[0], '5', '5', '5', '1', '1']
exec(open(__file__.replace('countpart8.py', 'grule.py'), encoding='utf8').read().split('def stats')[0])
for N in range(N0_, N1_ + 1):
    sets = enum(N); dist = Counter()
    for o in sets:
        cnt = 0                                  # N=8: sizes forced (1,3,3,1): x | y | 3-cup | 3-cap
        for x, y in itertools.permutations(range(N), 2):
            R = [p for p in range(N) if p not in (x, y)]
            for K in itertools.combinations(R, 3):
                L = [p for p in R if p not in K]
                if o[K] == 0 and o[tuple(L)] == 1: cnt += 1
        dist[cnt] += 1
    print(f'N={N}: {len(sets)} sets; #partitions -> #sets: {sorted(dist.items())}', flush=True)
