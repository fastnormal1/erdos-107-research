# CEGAR search for a D7 set (arbitrary 2-colouring of triples) whose 6-cups CANNOT be hit by t-1 points.
# Each round: solve, compute a hitting set T of size <= t-1 in the model, add "some 6-cup avoids T" (sound: necessary).
# UNSAT  => no D7 set of exactly N points has tau(6-cups) >= t.   Model with tau >= t => printed.
# usage: python d7cegar.py N t maxrounds
import sys, itertools, time
from etvsplit import solve, chains
from etvhit import atmost
from d7hit import gen_d7

def min_hit(N, cs, kmax):
    for k in range(1, kmax + 1):
        c2, nv = atmost([v + 1 for v in range(N)], k, N)
        val = solve([[v + 1 for v in c] for c in cs] + c2, nv)
        if val is not None: return {v for v in range(N) if v + 1 in val}
    return None

N, t, R = map(int, sys.argv[1:4]); t0 = time.time()
cl, nv, V = gen_d7(N); extra = []
import os
if os.environ.get('SIGNO') == '1':      # signotope (pseudo-configuration) axioms: monotone signs on every 4-tuple
    for a_, b_, c_, d_ in itertools.combinations(range(N), 4):
        seq = [V[('c', b_, c_, d_)], V[('c', a_, c_, d_)], V[('c', a_, b_, d_)], V[('c', a_, b_, c_)]]
        for p_, q_, r_ in itertools.combinations(range(4), 3):
            cl.append([-seq[p_], seq[q_], -seq[r_]]); cl.append([seq[p_], -seq[q_], seq[r_]])
def avoid(T):
    # clauses: a real 6-cup inside S\T exists (backward-implication witnesses)
    global nv
    P = [v for v in range(N) if v not in T]; W = {}; out = []
    for i, j in itertools.combinations(P, 2): W[2, i, j] = None          # always true
    for k in range(3, 7):
        for j, l in itertools.combinations(P, 2):
            ors = []
            for i in P:
                if i >= j: break
                if (k - 1, i, j) not in W: continue
                nv += 1; z = nv; ors.append(z); out.append([-z, V[('c', i, j, l)]])
                if W[k - 1, i, j] is not None: out.append([-z, W[k - 1, i, j]])
            if ors: nv += 1; W[k, j, l] = nv; out.append([-nv] + ors)
    out.append([W[6, j, l] for (k, j, l) in W if k == 6])
    return out
for r in range(R):
    val = solve(cl + extra, nv, r)
    if val is None:
        print(f'N={N} t={t}: UNSAT after {r} rounds, {time.time() - t0:.0f} s  => tau(6-cups) <= {t - 1} for all D7 sets of {N} points'); break
    cup = {x: (1 if V[('c',) + x] in val else 0) for x in itertools.combinations(range(N), 3)}
    c6 = chains(N, cup, 1, 6); T = min_hit(N, c6, t - 1)
    if T is None:
        E = sorted({c[-1] for c in c6}); L = sorted({c[0] for c in c6})
        print(f'N={N}: FOUND tau >= {t} after {r} rounds; E={E} L={L} #6cups={len(c6)}')
        open(f'd7tau{t}_N{N}_s{os.environ.get("SIGNO", "0")}.txt', 'w').write(' '.join(str(cup[x]) for x in sorted(cup)) + '\n'); break
    extra += avoid(T)
    if r % 10 == 0: print(f'  round {r}: hit by {sorted(T)}  ({time.time() - t0:.0f} s)', flush=True)
