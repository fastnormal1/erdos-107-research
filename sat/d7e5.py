# D7 <= 29  <=>  no D7 set of 30 points has >= 5 six-cup endpoints (with <= 4 endpoints, deleting them leaves a set with
# no 6-cup, 5-cap or heptagon, at most B = 25 points).  Endpoints are right roots (Schroeder Lemma 4.1), and with >= 5 of
# them every point after e4 except the first is an endpoint, so the last point is one.
# usage: python d7e5.py N [K=5]      (signotopes; SAT => model written to d7e5_N<N>.txt)
import sys, itertools, os, time
from etvsplit import solve
from etvhit import atmost
from d7hit import gen_d7
N = int(sys.argv[1]); K = int(sys.argv[2]) if len(sys.argv) > 2 else 5
cl, nv, V = gen_d7(N)
for a_, b_, c_, d_ in itertools.combinations(range(N), 4):
    seq = [V[('c', b_, c_, d_)], V[('c', a_, c_, d_)], V[('c', a_, b_, d_)], V[('c', a_, b_, c_)]]
    for p_, q_, r_ in itertools.combinations(range(4), 3):
        cl.append([-seq[p_], seq[q_], -seq[r_]]); cl.append([seq[p_], -seq[q_], seq[r_]])
def new():
    global nv; nv += 1; return nv
# G[k, j, l]: some k-cup ends with j, l (existence direction: G => witness chain)
G = {}
for j, l in itertools.combinations(range(N), 2): G[2, j, l] = None
for k in range(3, 7):
    for j, l in itertools.combinations(range(N), 2):
        ors = []
        for i in range(j):
            if (k - 1, i, j) not in G: continue
            z = new(); ors.append(z); cl.append([-z, V[('c', i, j, l)]])
            if G[k - 1, i, j] is not None: cl.append([-z, G[k - 1, i, j]])
        if ors: G[k, j, l] = new(); cl.append([-G[k, j, l]] + ors)
Y = {}
for e in range(5, N):
    w = [G[6, j, e] for j in range(e) if (6, j, e) in G]
    if w:
        Y[e] = new(); cl.append([-Y[e]] + w)
        for x, y in itertools.combinations(range(e + 1, N), 2): cl.append([-Y[e], V[('c', e, x, y)]])   # right root
c2, nv = atmost([-y for y in Y.values()], len(Y) - K, nv); cl += c2
if K >= 5: cl.append([Y[N - 1]])
t0 = time.time(); val = solve(cl, nv)
print(f'N={N}: {"UNSAT" if val is None else "SAT"} ({time.time() - t0:.0f} s, {nv} vars, {len(cl)} clauses)', flush=True)
if val is not None:
    print('endpoints', [e for e in Y if Y[e] in val])
    open(f'd7e5_N{N}.txt', 'w').write(' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(range(N), 3)) + '\n')
