# D7 models with many 6-cup right endpoints forced (|E| >= kE); report tau(6-cups).  Schroeder Thm 4.3: tau <= 5.
# If tau <= 4 always, D7 <= M7(5;6) + 4 = 29 and ES(7) <= 80.
# usage: python d7tau6.py Nlo Nhi models seed kE
import sys, itertools, random
from etvsplit import solve, chains
from etvhit import atmost
from d7hit import gen_d7, tau

if __name__ == '__main__':
    Nlo, Nhi, M, seed, kE = map(int, sys.argv[1:6]); rnd = random.Random(seed); cache = {}; hist = {}
    for m in range(M):
        N = rnd.randint(Nlo, Nhi)
        if N not in cache:
            cl, nv, V = gen_d7(N)
            for a_, b_, c_, d_ in itertools.combinations(range(N), 4):     # signotope axioms
                seq = [V[('c', b_, c_, d_)], V[('c', a_, c_, d_)], V[('c', a_, b_, d_)], V[('c', a_, b_, c_)]]
                for p_, q_, r_ in itertools.combinations(range(4), 3):
                    cl.append([-seq[p_], seq[q_], -seq[r_]]); cl.append([seq[p_], -seq[q_], seq[r_]])
            # W[k,i,j] -> a real k-cup ending with i,j exists (backward implications, sound for "exists")
            W = {}
            for i in range(N):
                for j in range(i + 1, N): nv += 1; W[2, i, j] = nv
            for k in range(3, 7):
                for j in range(N):
                    for l in range(j + 1, N):
                        nv += 1; W[k, j, l] = nv; ors = []
                        for i in range(j):
                            nv += 1; z = nv; ors.append(z)
                            cl += [[-z, W[k - 1, i, j]], [-z, V[('c', i, j, l)]]]
                        cl.append([-W[k, j, l]] + ors)
            ev = []
            for v in range(N):
                nv += 1; ev.append(nv); cl.append([-nv] + [W[6, j, v] for j in range(v)])
            # at least kE of ev true  <=>  at most N-kE of -ev true
            c2, nv2 = atmost([-x for x in ev], N - kE, nv)
            cache[N] = (cl + c2, nv2, V)
        base, nv, V = cache[N]; tri = list(itertools.combinations(range(N), 3))
        for _ in range(30):
            fix = rnd.sample(tri, int(len(tri) * rnd.choice([0, 0.02, 0.05, 0.1])))
            units = [[V[('c',) + t] if rnd.random() < 0.5 else -V[('c',) + t]] for t in fix]
            val = solve(base + units, nv, rnd.randrange(10 ** 6))
            if val is not None: break
        else:
            print('N', N, 'no model'); continue
        cup = {t: (1 if V[('c',) + t] in val else 0) for t in tri}
        c6 = chains(N, cup, 1, 6); E = sorted({c[-1] for c in c6})
        t6 = tau(N, c6, 8); hist[t6] = hist.get(t6, 0) + 1
        L = sorted({c[0] for c in c6})
        rr = {}
        for v in range(N):
            if all(cup[v, y, z] for y, z in itertools.combinations(range(v + 1, N), 2)): rr[v] = 1
        st = {e: sorted({c[0] for c in c6 if c[-1] == e}) for e in E}
        sec = {e: sorted({c[1] for c in c6 if c[-1] == e}) for e in E}
        lab = lambda v: ('E%d' % (E.index(v) + 1)) if v in E else ('r%d' % v if v in rr else str(v))
        print(f'N={N} |E|={len(E)} |L|={len(L)} tau6={t6} E={E}', ' | '.join(f'{lab(e)}<-' + ','.join(lab(x) for x in st[e]) for e in E), flush=True)
    print('tau histogram', hist)
