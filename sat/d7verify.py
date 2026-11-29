# Verify a saved D7 witness (bits of sorted triples, 1 = cup): D7 axioms, signotope axioms, tau(6-cups).
# usage: python d7verify.py file N
import sys, itertools
from etvsplit import chains
from d7hit import tau
f, N = sys.argv[1], int(sys.argv[2])
bits = list(map(int, open(f).read().split())); tri = sorted(itertools.combinations(range(N), 3)); cup = dict(zip(tri, bits))
def nchg(a, b, c, d):
    s = [cup[b, c, d], cup[a, c, d], cup[a, b, d], cup[a, b, c]]
    return sum(x != y for x, y in zip(s, s[1:]))
sig = sum(1 for q in itertools.combinations(range(N), 4) if nchg(*q) > 1)
ce = lambda L: {(c[0], c[-1]) for c in chains(N, cup, 1, L)}; de = lambda L: {(c[0], c[-1]) for c in chains(N, cup, 0, L)}
ok = not chains(N, cup, 0, 5) and not chains(N, cup, 1, 7) and not (ce(6) & de(3)) and not (ce(5) & de(4))
junc = {c[-1] for c in chains(N, cup, 1, 5)} & {c[0] for c in chains(N, cup, 0, 4)}
c6 = chains(N, cup, 1, 6)
print(f, 'D7 axioms', ok, 'junction violations', len(junc), 'non-signotope 4-tuples', sig, 'tau6', tau(N, c6, 8),
      'E', sorted({c[-1] for c in c6}), 'L', sorted({c[0] for c in c6}))
