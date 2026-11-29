# tau(6-cups) >= t  =>  (Konig, all 6-cups start before they end) there are t 6-cups with pairwise distinct starts
# and pairwise distinct ends.  Search such a "t-matching" in D7 sets (SIGNO=1 signotopes by default).
# UNSAT => tau <= t-1 for D7 sets of N points.     usage: python d7match.py N t
import sys, itertools, os
from etvsplit import solve, chains
from etvhit import atmost
from d7hit import gen_d7, tau
N, t = int(sys.argv[1]), int(sys.argv[2])
cl, nv, V = gen_d7(N)
if os.environ.get('SIGNO', '1') == '1':
    for a_, b_, c_, d_ in itertools.combinations(range(N), 4):
        seq = [V[('c', b_, c_, d_)], V[('c', a_, c_, d_)], V[('c', a_, b_, d_)], V[('c', a_, b_, c_)]]
        for p_, q_, r_ in itertools.combinations(range(4), 3):
            cl.append([-seq[p_], seq[q_], -seq[r_]]); cl.append([seq[p_], -seq[q_], seq[r_]])
def new():
    global nv; nv += 1; return nv
X = {}
for s in range(N - 5):
    F = {}
    for l in range(s + 1, N): F[2, s, l] = None
    for k in range(3, 7):
        for j, l in itertools.combinations(range(s + 1, N), 2):
            if (k - 1, s if k == 3 else None, j) == (2, s, j): pass
            ors = []
            prev = [(s, j)] if k == 3 else [(i, j) for i in range(s + 1, j) if (k - 1, i, j) in F]
            for i, jj in prev:
                z = new(); ors.append(z); cl.append([-z, V[('c', i, j, l)]])
                if F[k - 1, i, j] is not None: cl.append([-z, F[k - 1, i, j]])
            if ors: F[k, j, l] = new(); cl.append([-F[k, j, l]] + ors)
    for e in range(s + 5, N):
        w = [F[6, j, e] for j in range(s + 1, e) if (6, j, e) in F]
        if w: X[s, e] = new(); cl.append([-X[s, e]] + w)
M = {}
for (s, e), x in X.items(): M[s, e] = new(); cl.append([-M[s, e], x])
for s in range(N):
    xs = [M[k] for k in M if k[0] == s]
    cl += [[-a, -b] for a, b in itertools.combinations(xs, 2)]
for e in range(N):
    xs = [M[k] for k in M if k[1] == e]
    cl += [[-a, -b] for a, b in itertools.combinations(xs, 2)]
c2, nv = atmost([-m for m in M.values()], len(M) - t, nv); cl += c2
val = solve(cl, nv)
if val is None: print(f'N={N}: no {t}-matching of 6-cups (UNSAT) => tau <= {t - 1}'); sys.exit()
cup = {x: (1 if V[('c',) + x] in val else 0) for x in itertools.combinations(range(N), 3)}
c6 = chains(N, cup, 1, 6); E = sorted({c[-1] for c in c6})
print(f'N={N}: {t}-matching FOUND, tau={tau(N, c6, 8)}', {e: sorted({c[0] for c in c6 if c[-1] == e}) for e in E})
open(f'd7match{t}_N{N}.txt', 'w').write(' '.join(str(cup[x]) for x in sorted(cup)) + '\n')
