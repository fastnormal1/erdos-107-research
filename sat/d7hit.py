# D7 class (arbitrary 2-colourings of triples): no 5-cap, no 7-cup, no 6-cup+3-cap and no 5-cup+4-cap with common ends,
# junction: no point ends a 5-cup and starts a 4-cap.   After removing a set K meeting all 4-caps the rest is in
# Baek's class P(7,4,7) (no 4-cap, no 7-cup, no 6-cup+3-cap gon) => |rest| <= 16, so D7 <= tau(4-caps) + 16.
# Reports tau(4-caps), tau(6-cups), |F| (starters of 4-caps), |E5| (enders of 5-cups), 4-cups inside F.
# usage: python d7hit.py Nlo Nhi models seed
import sys, itertools, random
from etvsplit import solve, chains
from etvhit import atmost

def gen_d7(N):
    V = {}
    def var(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    cl = []; chi = lambda i, j, k: var('c', i, j, k)
    for col, L in ((1, 6), (0, 4)):
        for p in range(N):
            for j in range(p + 1, N): var('S', col, 2, p, p, j)
            for k in range(3, L + 2):
                for i in range(p + 1, N):
                    for j in range(i + 1, N):
                        for h in range(p, i):
                            if ('S', col, k - 1, p, h, i) not in V: continue
                            lit = chi(h, i, j) if col else -chi(h, i, j)
                            if k == L + 1: cl.append([-V['S', col, k - 1, p, h, i], -lit])
                            else: cl.append([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
    for p in range(N):
        for j in range(p + 1, N): cl.append([V['S', 1, 2, p, p, j]]); cl.append([V['S', 0, 2, p, p, j]])
    ends = {}; st = {}; en = {}
    for k_, v_ in V.items():
        if k_[0] == 'S':
            ends.setdefault((k_[1], k_[2], k_[3], k_[5]), []).append(v_)
            st.setdefault((k_[1], k_[2], k_[3]), []).append(v_); en.setdefault((k_[1], k_[2], k_[5]), []).append(v_)
    for p in range(N):
        for q in range(p + 1, N):
            for lc, ld in ((6, 3), (5, 4)):
                for x in ends.get((1, lc, p, q), []):
                    for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
    for v in range(N):
        for x in en.get((1, 5, v), []):
            for y in st.get((0, 4, v), []): cl.append([-x, -y])
    return cl, len(V), V

def tau(N, cs, kmax):
    if not cs: return 0
    for k in range(0, kmax + 1):
        c2, nv = atmost([v + 1 for v in range(N)], k, N) if k > 0 else ([[-(v + 1)] for v in range(N)], N)
        if solve([[v + 1 for v in c] for c in cs] + c2, nv) is not None: return k
    return kmax + 1

if __name__ == '__main__':
    Nlo, Nhi, M, seed = map(int, sys.argv[1:5]); rnd = random.Random(seed); cache = {}; rows = []
    for m in range(M):
        N = rnd.randint(Nlo, Nhi)
        if N not in cache: cache[N] = gen_d7(N)
        base, nv, V = cache[N]; tri = list(itertools.combinations(range(N), 3))
        for _ in range(30):
            fix = rnd.sample(tri, int(len(tri) * rnd.choice([0, 0.02, 0.05, 0.1])))
            units = [[V[('c',) + t] if rnd.random() < 0.5 else -V[('c',) + t]] for t in fix]
            val = solve(base + units, nv, rnd.randrange(10 ** 6))
            if val is not None: break
        else: continue
        cup = {t: (1 if V[('c',) + t] in val else 0) for t in tri}
        c4 = chains(N, cup, 0, 4); c6 = chains(N, cup, 1, 6); c5 = chains(N, cup, 1, 5)
        F = {c[0] for c in c4}; E5 = {c[-1] for c in c5}
        F4 = sum(1 for c in chains(N, cup, 1, 4) if all(v in F for v in c))
        t4 = tau(N, c4, 16); t6 = tau(N, c6, 8)
        print(f'N={N} tau4cap={t4} tau6cup={t6} |F|={len(F)} |E5|={len(E5)} 4cupsInF={F4}', flush=True)
