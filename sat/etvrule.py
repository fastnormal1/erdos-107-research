# Search a LOCAL rule for the 3-part split of ETV-maximal sets (arbitrary 2-colourings):
#   P1: no (A-1)-cup,  P2: no A-cup and no B-cap,  P3: no (B-1)-cap     (A = a-1, B = b-1)
# The part of v may depend only on key(v) = (longest cup ending at v, longest cap ending, longest cup starting, cap starting).
# A table key -> part that works for every sampled model is found by SAT (or shown impossible for these features).
# usage: python etvrule.py a b Nlo Nhi models seed [feat]      feat: 4 (default) | 2e (end only) | 2s (start only) | 4g
import sys, itertools, random, json
from etvsplit import gen_cnf, solve, chains

def feats(N, cup, A, B, mode):
    ce = [1] * N; de = [1] * N; cs = [1] * N; ds = [1] * N
    for col, L, e, s in ((1, A, ce, cs), (0, B, de, ds)):
        for l in range(2, L + 1):
            for c in chains(N, cup, col, l): e[c[-1]] = max(e[c[-1]], l); s[c[0]] = max(s[c[0]], l)
    if mode in ('F', 'G', 'FG'):
        ce2 = {}; de2 = {}; cs2 = {}; ds2 = {}
        for j in range(N):
            for i in range(j):
                ce2[i, j] = max([2] + [1 + ce2[w, i] for w in range(i) if cup[w, i, j]])
                de2[i, j] = max([2] + [1 + de2[w, i] for w in range(i) if not cup[w, i, j]])
        for i in range(N - 1, -1, -1):
            for j in range(N - 1, i, -1):
                cs2[i, j] = max([2] + [1 + cs2[j, k] for k in range(j + 1, N) if cup[i, j, k]])
                ds2[i, j] = max([2] + [1 + ds2[j, k] for k in range(j + 1, N) if not cup[i, j, k]])
        def st(labs):
            return tuple(max([s_ - 1 for r_, s_ in labs if r_ - 1 >= row + 1], default=0) for row in range(A - 1))
        Fv = [st([(ce2[u, v], de2[u, v]) for u in range(v)]) for v in range(N)]
        Gv = [st([(cs2[v, w], ds2[v, w]) for w in range(v + 1, N)]) for v in range(N)]
        if mode == 'F': return Fv
        if mode == 'G': return Gv
        return list(zip(Fv, Gv))
    if mode == '2e': return [(ce[v], de[v]) for v in range(N)]
    if mode == '2s': return [(cs[v], ds[v]) for v in range(N)]
    if mode == '4g':
        # add: v starts an (A-1)-cup + B-cap gon / ends one / starts an A-cup + (B-1)-cap gon / ends one
        def g(LA, LB):
            c1 = {(c[0], c[-1]) for c in chains(N, cup, 1, LA)}; c0 = {(c[0], c[-1]) for c in chains(N, cup, 0, LB)}
            return c1 & c0
        g1, g2 = g(A - 1, B), g(A, B - 1)
        return [(ce[v], de[v], cs[v], ds[v], any(e[0] == v for e in g1), any(e[1] == v for e in g1),
                 any(e[0] == v for e in g2), any(e[1] == v for e in g2)) for v in range(N)]
    return [(ce[v], de[v], cs[v], ds[v]) for v in range(N)]

if __name__ == '__main__':
    a, b, Nlo, Nhi, M, seed = map(int, sys.argv[1:7]); mode = sys.argv[7] if len(sys.argv) > 7 else '4'
    A, B = a - 1, b - 1; rnd = random.Random(seed); cache = {}
    keys = {}; cls = []
    def kv(k, i):
        if k not in keys: keys[k] = len(keys)
        return 3 * keys[k] + i + 1
    got = 0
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
        K = feats(N, cup, A, B, mode)
        for part, col, L in ((0, 1, A - 1), (1, 1, A), (1, 0, B), (2, 0, B - 1)):
            for c in chains(N, cup, col, L):
                cl = sorted({-kv(K[v], part) for v in c})
                cls.append(cl)
    for k in keys:
        x = [kv(k, i) for i in range(3)]; cls.append(x); cls += [[-x[i], -x[j]] for i, j in ((0, 1), (0, 2), (1, 2))]
    cls = [list(c) for c in {tuple(c) for c in cls}]
    val = solve(cls, 3 * len(keys))
    print(f'({a},{b}) models {got}, keys {len(keys)}, clauses {len(cls)}: table', 'EXISTS' if val else 'IMPOSSIBLE')
    if val:
        tab = {k: [i for i in range(3) if kv(k, i) in val][0] + 1 for k in keys}
        for k in sorted(tab): print(' ', k, '->P%d' % tab[k])
