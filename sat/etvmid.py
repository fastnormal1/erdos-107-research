# Two-level classical ES split of an ETV-maximal set (no (A+1)-cup, no (B+1)-cap, no A-cup + B-cap with common ends).
# Level 1 splits S by enders/starters of maximal chains; level 2 splits each side again (chains computed INSIDE the side).
# Classically: 4 pieces of types f(A-1,B+1), f(A,B), f(A,B), f(A+1,B-1).  Conjecture: the two f(A,B) pieces together
# still contain no A-cup and no B-cap  =>  |S| <= f(A-1,B+1) + f(A,B) + f(A+1,B-1) = ETV value.
# usage: python etvmid.py a b Nlo Nhi models seed       (a = forbidden cup size = A+1, b = forbidden cap size = B+1)
import sys, itertools, random
from etvsplit import gen_cnf, solve

def chains_in(P, cup, col, L):
    P = sorted(P)
    if L == 1: return [[v] for v in P]
    cur = [[i, j] for i, j in itertools.combinations(P, 2)]
    for _ in range(L - 2):
        cur = [c + [w] for c in cur for w in P if w > c[-1] and cup[c[-2], c[-1], w] == col]
    return cur

def maxlen(P, cup, col):
    L = 1
    while chains_in(P, cup, col, L + 1): L += 1
    return L

def split(P, cup, how):
    # how = (col, 'end'|'start'): returns the set of enders/starters of maximum-length col-chains inside P, and that length
    col, side = how; L = maxlen(P, cup, col)
    if L < 2: return set(P) if True else set(), L
    ch = chains_in(P, cup, col, L)
    return {c[-1] if side == 'end' else c[0] for c in ch}, L

if __name__ == '__main__':
    a, b, Nlo, Nhi, M, seed = map(int, sys.argv[1:7]); A, B = a - 1, b - 1
    rnd = random.Random(seed); cache = {}; fails = {}; got = 0
    HOW = [(1, 'end'), (1, 'start'), (0, 'end'), (0, 'start')]
    for m in range(M):
        N = rnd.randint(Nlo, Nhi)
        if N not in cache: cache[N] = gen_cnf(N, a, b)
        base, nv, V = cache[N]; tri = list(itertools.combinations(range(N), 3))
        for _ in range(30):
            fix = rnd.sample(tri, int(len(tri) * rnd.choice([0, 0.05, 0.1, 0.2, 0.3])))
            units = [[V[('c',) + t] if rnd.random() < 0.5 else -V[('c',) + t]] for t in fix]
            val = solve(base + units, nv, rnd.randrange(10 ** 6))
            if val is not None: break
        else: continue
        got += 1
        cup = {t: (1 if V[('c',) + t] in val else 0) for t in tri}
        S = set(range(N))
        for h1 in HOW:
            X, L1 = split(S, cup, h1)
            if L1 < (A if h1[0] == 1 else B):      # no maximal chain of that colour: level 1 is trivial, skip
                continue
            # side containing the max-chain enders lost a (other colour) cap/cup; the rest lost this colour
            for h2a in HOW:
                for h2b in HOW:
                    pcs = []
                    for side, h2 in ((X, h2a), (S - X, h2b)):
                        Y, _ = split(side, cup, h2); pcs += [side - Y, Y]
                    key = f'L1={h1} L2X={h2a} L2rest={h2b}'
                    ml = [(maxlen(Z, cup, 1), maxlen(Z, cup, 0)) for Z in pcs]
                    ok = False
                    for p in itertools.permutations(range(4)):
                        Z1, Z2 = pcs[p[0]] | pcs[p[1]], None
                        if ml[p[2]][0] <= A - 2 and ml[p[3]][1] <= B - 2 and maxlen(Z1, cup, 1) <= A - 1 and maxlen(Z1, cup, 0) <= B - 1:
                            ok = True; break
                    fails[key] = fails.get(key, 0) + (not ok)
    print(f'({a},{b}) models {got}')
    for k in sorted(fails, key=lambda k: fails[k])[:10]: print('  ', k, 'failed', fails[k])
