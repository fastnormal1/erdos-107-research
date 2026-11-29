# Independent brute-force check of a baek5.py witness (all-triples semantics, no SAT).
# usage: python baekcheck.py bits.txt n     prints: signotope?, 4-cap?, n-cup?, max number of mutually interweaved
# laced (n-1)-cups.  Counterexample to Baek's Conjecture 5 for k iff max < k = N - C(n-1,2).
import sys, itertools
from math import comb
bits = open(sys.argv[1]).read().strip(); n = int(sys.argv[2])
N = next(m for m in range(3, 60) if comb(m, 3) == len(bits))
T = list(itertools.combinations(range(N), 3)); chi = dict(zip(T, map(int, bits)))
sig = all(len([i for i in range(3) if s[i] != s[i + 1]]) <= 1
          for a, b, c, d in itertools.combinations(range(N), 4)
          for s in [[chi[a, b, c], chi[a, b, d], chi[a, c, d], chi[b, c, d]]])
cup = lambda S: all(chi[t] for t in itertools.combinations(S, 3))
cap = lambda S: not any(chi[t] for t in itertools.combinations(S, 3))
has4cap = any(cap(S) for S in itertools.combinations(range(N), 4))
hasncup = any(cup(S) for S in itertools.combinations(range(N), n))
endL = [1] * N; stL = [1] * N
for s in range(2, n):
    for S in itertools.combinations(range(N), s):
        if cup(S): endL[S[-1]] = max(endL[S[-1]], s); stL[S[0]] = max(stL[S[0]], s)
laced = sorted({(S[0], S[-1]) for S in itertools.combinations(range(N), n - 1)
                if cup(S) and endL[S[0]] + stL[S[-1]] >= n - 1})
best = []
def dfs(ch):
    global best
    if len(ch) > len(best): best = ch
    for p, r in laced:
        if ch and not (p > ch[-1][0] and r > ch[-1][1] and p <= ch[0][1]): continue
        dfs(ch + [(p, r)])
dfs([])
k = N - comb(n - 1, 2)
print(f'N={N} n={n} k={k} signotope={sig} 4-cap={has4cap} {n}-cup={hasncup} laced={len(laced)} '
      f'max_interweaved={len(best)} {best} -> {"COUNTEREXAMPLE" if sig and not has4cap and not hasncup and len(best) < k else "not a counterexample"}')
