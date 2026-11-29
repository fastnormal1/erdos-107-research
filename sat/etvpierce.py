# Piercing claim (implies the ETV maximal layer by the classical split):
#   in S (no a-cup, no b-cap, no (a-1)-cup + (b-1)-cap gon) there is K with no (b-2)-cap meeting every (a-1)-cup.
#   Then S\K has no (a-1)-cup and no b-cap -> classical split into f(a-2,b) + f(a-1,b-1); K <= f(a,b-2).  Sum = g(a,b).
# For b = 5 the set K is a cup.  Also tests candidate constructions of K.
# usage: python etvpierce.py a b Nlo Nhi models seed
import sys, itertools, random
from etvsplit import gen_cnf, solve, chains

def pierce(N, cup, a, b, extra=()):
    cl = [[v + 1 for v in c] for c in chains(N, cup, 1, a - 1)]
    cl += [[-(v + 1) for v in c] for c in chains(N, cup, 0, b - 2)] if b - 2 >= 3 else []
    if b - 2 == 2: cl += [[-(u + 1), -(v + 1)] for u, v in itertools.combinations(range(N), 2)]
    cl += [list(e) for e in extra]
    if not cl: return set()
    val = solve(cl, N)
    return None if val is None else {v for v in range(N) if v + 1 in val}

if __name__ == '__main__':
    a, b, Nlo, Nhi, M, seed = map(int, sys.argv[1:7])
    rnd = random.Random(seed); cache = {}; got = 0; ok = 0; inE = 0; full = 0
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
        K = pierce(N, cup, a, b)
        if K is None:
            cup2 = {t: 1 - c for t, c in cup.items()}
            K3 = pierce(N, cup2, b, a)
            print('  NO cup piercing set, N =', N, ' cap piercing (dual):', K3 is not None); continue
        ok += 1
        E = {c[-1] for c in chains(N, cup, 1, a - 1)}
        # can K be chosen inside the enders E?
        K2 = pierce(N, cup, a, b, extra=[[-(v + 1)] for v in range(N) if v not in E])
        inE += K2 is not None
    print(f'({a},{b}) models {got}: piercing set exists {ok}, exists inside enders {inE}')
