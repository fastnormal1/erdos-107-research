# Exact check of a transfer-lemma model: from the bits compute p(x), U, L, G, H, R, the 6-cup endpoints E of R, and for
# each endpoint e whether H u {e} has a 6-cup (printed).  usage: python xfercheck.py N bitsfile
import sys, itertools
N = int(sys.argv[1]); b = ''.join(open(sys.argv[2]).read().split())
T = list(itertools.combinations(range(N), 3)); cup = {t: b[i] == '1' for i, t in enumerate(T)}
def less(x, z, y):
    if z > x and y > x: return cup[(x, z, y)] if z < y else not cup[(x, y, z)]
    if z > x and y < x: return not cup[(y, x, z)]
    if z < x and y > x: return cup[(z, x, y)]
    return (not cup[(y, z, x)]) if y < z else cup[(z, y, x)]
p = {}
for x in range(N):
    cand = [z for z in range(N) if z != x and all(less(x, z, y) for y in range(N) if y not in (x, z))]
    assert len(cand) == 1, (x, cand); p[x] = cand[0]
U = [x for x in range(N) if p[x] > x]; L = [x for x in range(N) if p[x] < x]
def chains(P, k, col):
    P = sorted(P); out = []
    def ext(ch):
        if len(ch) == k: out.append(tuple(ch)); return
        for q in P:
            if q > ch[-1] and (len(ch) < 2 or cup[(ch[-2], ch[-1], q)] == col): ext(ch + [q])
    for s0 in P: ext([s0])
    return out
assert not chains(range(N), 6, False) and not chains(range(N), 7, True), 'has a 6-cap or 7-cup'
e5U = {c[-1] for c in chains(U, 5, True)}; s4U = {c[0] for c in chains(U, 4, False)}
G = sorted(set(U) & e5U & s4U); R = sorted(set(U) - set(G)); H = sorted(set(L) | set(G))
E = sorted({c[-1] for c in chains(R, 6, True)})
print('U', U, '\nL', L, '\nG', G, '\nR', R, '\nE(R)', E, '| 6-cups in H:', len(chains(H, 6, True)))
for e in (R if len(sys.argv) > 3 else E):
    bad = [c for c in chains(sorted(H + [e]), 6, True) if e in c]
    print(f'  e={e}: {len(bad)} six-cups in H+e' + (f', e.g. {bad[0]}' if bad else ' -> transfer OK'))
# H -> R moves: h moves when R + h has no 5-cap and no junction point (ends a 5-cup and starts a 4-cap inside R + h)
def hmove(h):
    Q = sorted(R + [h])
    if chains(Q, 5, False): return '5-cap'
    if {c[-1] for c in chains(Q, 5, True)} & {c[0] for c in chains(Q, 4, False)}: return 'junction'
    return None
hm = {h: hmove(h) for h in H}
rm = {x: bool([c for c in chains(sorted(H + [x]), 6, True) if x in c]) for x in R}
print('H->R movable:', [h for h in H if hm[h] is None], '| R->H movable:', [x for x in R if not rm[x]])
