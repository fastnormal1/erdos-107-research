# Independent brute-force check of a set-theoretic witness (bit string over the triples of [N] in lexicographic order,
# 1 = cup/blue, 0 = cap/red).  Enumerates EVERY monotone red and blue path explicitly (DFS over vertex sequences),
# then reports: longest cup / cap, weak m-gons for each m (cap of p + cup of q vertices, same endpoints, p + q = m + 2),
# strong m-gons (interiors disjoint), and whether the colouring is a signotope.
# usage: python weakverify.py witness.txt n a b      (claims: no a-cap, no b-cup, no weak n-gon)
import sys, itertools
from math import comb
bits_s = open(sys.argv[1]).read().strip(); n, a, b = map(int, sys.argv[2:5])
N = next(m for m in range(3, 200) if comb(m, 3) == len(bits_s))
col = dict(zip(itertools.combinations(range(N), 3), (c == '1' for c in bits_s)))
paths = {True: [], False: []}                       # all monotone paths with >= 2 vertices
def dfs(c, seq):
    paths[c].append(tuple(seq))
    for w in range(seq[-1] + 1, N):
        if len(seq) < 2 or col[seq[-2], seq[-1], w] == c: dfs(c, seq + [w])
for c in (True, False):
    for x, y in itertools.combinations(range(N), 2): dfs(c, [x, y])
longest = {c: max(map(len, paths[c])) for c in (True, False)}
print(f'N={N}: {len(paths[True])} cups, {len(paths[False])} caps; longest cup {longest[True]}, longest cap {longest[False]}')
print(f'claim no {a}-cap: {longest[False] < a}; claim no {b}-cup: {longest[True] < b}')
by = {c: {} for c in (True, False)}
for c in (True, False):
    for P in paths[c]: by[c].setdefault((P[0], P[-1], len(P)), []).append(P)
for m in range(n, longest[True] + longest[False] - 1):
    weak = strong = 0
    for (x, y, p), caps in by[False].items():
        cups = by[True].get((x, y, m + 2 - p))
        if not cups: continue
        weak += 1
        if any(not (set(C[1:-1]) & set(U[1:-1])) for C in caps for U in cups): strong += 1
    print(f'  {m}-gons: weak (endpoint pairs with some cap+cup) {weak}, of them strong {strong}')
sig = all(sum(s[i] != s[i + 1] for i in range(3)) <= 1 for s in
          ([col[A, B, C], col[A, B, D], col[A, C, D], col[B, C, D]] for A, B, C, D in itertools.combinations(range(N), 4)))
etv = sum(comb(n - 2, i) for i in range(max(0, n - b), a - 1))
print(f'signotope: {sig};  ETV / Baek Conj. 4 value for ({n},{a},{b}) = {etv}, witness size {N}')
