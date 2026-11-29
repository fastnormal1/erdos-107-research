# number of D(5) partitions (point + point + cup<=3 + cap<=3, classes 0,3,1,2) of every 5-gon-free signotope on N points
import sys, itertools
from collections import Counter
N0_, N1_ = map(int, sys.argv[1:3])
sys.argv = [sys.argv[0], '5', '5', '5', '1', '1']
exec(open(__file__.replace('countpart.py', 'grule.py'), encoding='utf8').read().split('def stats')[0])
for N in range(N0_, N1_ + 1):
    sets = enum(N); dist = Counter()
    for o in sets:
        cnt = 0
        for phi in itertools.product(range(4), repeat=N):
            c = [[p for p in range(N) if phi[p] == i] for i in range(4)]
            if len(c[0]) > 1 or len(c[3]) > 1 or len(c[1]) > 3 or len(c[2]) > 3: continue
            if all(o[t] == 0 for t in itertools.combinations(c[1], 3)) and all(o[t] == 1 for t in itertools.combinations(c[2], 3)): cnt += 1
        dist[cnt] += 1
    print(f'N={N}: {len(sets)} sets; #partitions -> #sets: {sorted(dist.items())}', flush=True)
