# Flags of a 16-point signotope X (no 4-cup, no 7-gon) that decide D'(7) for tight compositions A (+)_00 B:
#   good T = 10-subset without a 5-cap (= a full type-3 class), R = complement (6 points)
#   P0: some good T;  E: some R contains a 5-cap (E(7,3) partition 1+5+10);  P1: some R contains a 3-cup;
#   P2: some R splits into two 3-cups.
#   D'(A (+)_00 B) <=> P2_A or P2_B or (P1_A and P1_B) or (E_A and E_B)   (given P0 for both; without P0_A: fails)
# usage: python flags.py bits N [rev]
import sys, itertools
F, N = sys.argv[1], int(sys.argv[2]); REV = len(sys.argv) > 3
T3 = list(itertools.combinations(range(N), 3)); raw = dict(zip(T3, map(int, open(F).read().strip())))
o = {(i, j, k): raw[N - 1 - k, N - 1 - j, N - 1 - i] for i, j, k in T3} if REV else raw
def caps(L, P):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(frozenset(ch)); return
        for q in P:
            if q > ch[-1] and (len(ch) < 2 or o[ch[-2], ch[-1], q]): dfs(ch + [q])
    for p in P: dfs([p])
    return out
assert not any(all(o[t] == 0 for t in itertools.combinations(K, 3)) for K in itertools.combinations(range(N), 4)), '4-cup'
C5 = caps(5, range(N))
good = [R for R in itertools.combinations(range(N), 6) if all(c & set(R) for c in C5)]   # R hits every 5-cap
def cup3(U): return o[tuple(sorted(U))] == 0
E = any(any(len(c) == 5 and c <= set(R) for c in C5) for R in good)
P1 = any(any(cup3(U) for U in itertools.combinations(R, 3)) for R in good)
def split2(R):
    a = R[0]
    for U in itertools.combinations(R[1:], 2):
        V = [x for x in R if x != a and x not in U]
        if cup3((a,) + U) and cup3(V): return True
    return False
P2 = any(split2(R) for R in good)
print(f'{F}{" (reversed)" if REV else ""}: {len(C5)} 5-caps, {len(good)} good 10-subsets; P0={bool(good)} E={E} P1={P1} P2={P2}')
