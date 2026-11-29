# Interval-module decomposition of a signotope (bits over sorted triples).
# K = [i..j] is a module if (1) for every outside p, o(p,k,k') is the same for all k<k' in K, and
# (2) for every outside p<q, o(p,q,k) is the same for all k in K.  Then S is realizable iff
# K is realizable and S' = S with K shrunk to {i, j} is realizable (shrink segment ij, put a flattened copy of K on it).
# Recursively split; prints the prime pieces (realizability of all of them => S realizable; pieces <= 8 points always are).
# usage: python modules.py bits.txt N
import sys, itertools
F, N = sys.argv[1], int(sys.argv[2])
o0 = {t: int(c) for t, c in zip(itertools.combinations(range(N), 3), open(F).read().strip())}
def is_module(o, P, K):
    ks = set(K); out = [p for p in P if p not in ks]
    for p in out:
        if len({o[tuple(sorted((p, k, l)))] for k, l in itertools.combinations(K, 2)}) > 1: return False
    for p, q in itertools.combinations(out, 2):
        if len({o[tuple(sorted((p, q, k)))] for k in K}) > 1: return False
    return True
def split(P, depth=0):                    # P: sorted list of labels (sub-signotope of o0)
    best = None
    for L in range(len(P) - 1, 2, -1):        # largest proper interval module first
        for s in range(len(P) - L + 1):
            K = P[s:s + L]
            if is_module(o0, P, K): best = K; break
        if best: break
    pad = '  ' * depth
    if not best: print(f'{pad}PRIME piece of {len(P)} points: {P}'); return [P]
    rest = [p for p in P if p not in best[1:-1]]
    print(f'{pad}{len(P)} points: module {best[0]}..{best[-1]} ({len(best)}), quotient keeps {len(rest)}')
    return split(best, depth + 1) + split(rest, depth + 1)
pieces = split(list(range(N)))
print('prime piece sizes:', sorted(len(p) for p in pieces), '-> max', max(len(p) for p in pieces))
