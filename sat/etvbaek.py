# Generalising Baek's split (arXiv 2206.04260, Thm 5.10) to the ETV maximal layer, arbitrary 2-colourings of triples.
# Convention here: no a-cup, no b-cap, no (a-1)-cup + (b-1)-cap with common endpoints.
# Slope label s(x,y) = (longest cap starting with x,y) - 1 in 1..b-2;  s(xy) <= s(yz) => xyz cup.
# alpha_i(p) = longest cup ending at p whose last edge has label <= i (i = 1..b-2), 1 if none.
# Candidate split: Delta = leftmost (or rightmost) point of every class of a projection sigma of the alpha-vector.
#   Part C ("cupless"): no (a-1)-cup and no (a-2)-cup + (b-1)-cap gon.   Part K ("capless"): no (b-1)-cap and no
#   (a-1)-cup + (b-2)-cap gon.   Baek (b = 4): Delta = leftmost of each alpha_2 row is K, the rest is C.
# usage: python etvbaek.py a b Nlo Nhi models seed
import sys, itertools, random
from etvsplit import gen_cnf, solve, chains

def stats(N, cup, b):
    L = {}
    for i in range(N - 1, -1, -1):
        for j in range(N - 1, i, -1):
            L[i, j] = max([2] + [1 + L[j, k] for k in range(j + 1, N) if not cup[i, j, k]])
    s = {e: L[e] - 1 for e in L}
    CE = {}
    for j in range(N):
        for i in range(j):
            CE[i, j] = max([2] + [1 + CE[w, i] for w in range(i) if cup[w, i, j]])
    alpha = [tuple(max([1] + [CE[x, p] for x in range(p) if s[x, p] <= t]) for t in range(1, b - 1)) for p in range(N)]
    return s, alpha

def bad_parts(N, cup, a, b, K):
    # K = set of points of the capless part; returns list of violated conditions
    C = set(range(N)) - K; out = []
    inside = lambda ch, P: all(v in P for v in ch)
    if any(inside(c, C) for c in chains(N, cup, 1, a - 1)): out.append('C has (a-1)-cup')
    if any(inside(c, K) for c in chains(N, cup, 0, b - 1)): out.append('K has (b-1)-cap')
    def gon(P, la, lb):
        e1 = {(c[0], c[-1]) for c in chains(N, cup, 1, la) if inside(c, P)}
        e0 = {(c[0], c[-1]) for c in chains(N, cup, 0, lb) if inside(c, P)}
        return bool(e1 & e0)
    if a - 2 >= 2 and gon(C, a - 2, b - 1): out.append('C has gon')
    if b - 2 >= 2 and gon(K, a - 1, b - 2): out.append('K has gon')
    return out

if __name__ == '__main__':
    a, b, Nlo, Nhi, M, seed = map(int, sys.argv[1:7])
    rnd = random.Random(seed); cache = {}; tally = {}; inj = 0; got = 0
    m_ = b - 2
    projs = {}
    for r in range(1, m_ + 1):
        for keep in itertools.combinations(range(m_), r): projs['keep' + ''.join(str(t + 1) for t in keep)] = keep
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
        s, alpha = stats(N, cup, b)
        inj += len(set(alpha)) == N
        for nm, keep in projs.items():
            cls = {}
            for p in range(N): cls.setdefault(tuple(alpha[p][t] for t in keep), []).append(p)
            for side in ('left', 'right'):
                D = {min(v) if side == 'left' else max(v) for v in cls.values()}
                for role in ('D=K', 'D=C'):
                    K = D if role == 'D=K' else set(range(N)) - D
                    key = f'{nm} {side} {role}'
                    tally[key] = tally.get(key, 0) + (len(bad_parts(N, cup, a, b, K)) > 0)
    print(f'({a},{b}) models {got}, alpha injective in {inj}')
    for k in sorted(tally, key=lambda k: tally[k])[:8]: print('  ', k, 'failed in', tally[k])
