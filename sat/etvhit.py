# Weaker piercing claim: the (a-1)-cups of S can be hit by f(a,b-2) = C(a+b-6, a-2) points (no structure needed).
# Then S\K has no (a-1)-cup, so |S\K| <= f(a-1,b) and |S| <= f(a-1,b) + f(a,b-2) = g(a,b).
# usage: python etvhit.py a b Nlo Nhi models seed
import sys, itertools, random
from math import comb
from etvsplit import gen_cnf, solve, chains

def atmost(xs, k, nv):
    # sequential counter: sum xs <= k ; returns clauses, new nv
    cl = []; n = len(xs)
    s = [[0] * (k + 1) for _ in range(n)]
    for i in range(n):
        for j in range(1, k + 1): nv += 1; s[i][j] = nv
    for i in range(n):
        x = xs[i]
        cl.append([-x, s[i][1]])
        if i > 0:
            for j in range(1, k + 1): cl.append([-s[i - 1][j], s[i][j]])
            for j in range(2, k + 1): cl.append([-x, -s[i - 1][j - 1], s[i][j]])
            cl.append([-x, -s[i - 1][k]])
    return cl, nv

def hit(N, cup, L, k):
    cs = chains(N, cup, 1, L)
    if not cs: return set()
    cl = [[v + 1 for v in c] for c in cs]
    c2, nv = atmost([v + 1 for v in range(N)], k, N)
    val = solve(cl + c2, nv)
    return None if val is None else {v for v in range(N) if v + 1 in val}

if __name__ == '__main__':
    a, b, Nlo, Nhi, M, seed = map(int, sys.argv[1:7]); k = comb(a + b - 6, a - 2)
    rnd = random.Random(seed); cache = {}; got = 0; ok = 0; dual = 0; either = 0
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
        h1 = hit(N, cup, a - 1, k) is not None
        cup2 = {t: 1 - c for t, c in cup.items()}
        h2 = hit(N, cup2, b - 1, comb(a + b - 6, b - 2)) is not None
        ok += h1; dual += h2; either += h1 or h2
        if not (h1 and h2): print('  N', N, 'cup-hit', h1, 'cap-hit', h2)
    print(f'({a},{b}) k={k}: models {got}, (a-1)-cups hit by k points {ok}, dual {dual}, either {either}')
