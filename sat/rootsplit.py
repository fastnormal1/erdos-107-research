# Root split test for D(n)=GD(n,n;n): S = A u B with A no (n-t)-cup (classes >= t), B no (t+1)-cap (classes < t), 1<=t<=n-2
# usage: python rootsplit.py n N0 N1
import sys, itertools
n0, N0_, N1_ = map(int, sys.argv[1:4])
sys.argv = [sys.argv[0], str(n0), str(n0), str(n0), '1', '1']
exec(open(__file__.replace('rootsplit.py', 'grule.py'), encoding='utf8').read().split('def stats')[0])
def longest(o, P, cap):
    best, E = min(len(P), 1), {}
    for j, p in enumerate(P):
        for i in range(j):
            q = P[i]; E[q, p] = 1 + max([E[r, q] for r in P[:i] if o[r, q, p] == cap] + [1]); best = max(best, E[q, p])
    return best
for N in range(N0_, N1_ + 1):
    sets = enum(N); bad = 0; ex = None
    for o in sets:
        ok = False
        for mask in range(1 << N):
            Bs = [p for p in range(N) if mask >> p & 1]; As = [p for p in range(N) if not mask >> p & 1]
            ca, cb = longest(o, As, 0), longest(o, Bs, 1)
            if any(ca < n - t and cb < t + 1 for t in range(1, n - 1)): ok = True; break
        if not ok: bad += 1; ex = ex or ''.join(str(o[t]) for t in sorted(o))
    print(f'D({n}) N={N}: {len(sets)} sets, {bad} without any root split', flush=True)
    if ex: open(f'../peel/rootsplit_ce_{n}_{N}.txt', 'w').write(ex)
