# Targeted lemma test in D7 sets (optionally signotopes, SIGNO=1):
#   LEMMA A: if x < y both start 6-cups, then y is a right root (starts no 3-cap).
#   => at most one non-root start + the first right root => 6-cups hit by 2 points => D7 <= 27.
# Encodes a counterexample: some y that starts a real 6-cup, starts a real 3-cap, and some x < y starts a real 6-cup.
# usage: python d7lemma.py N [mode]     mode A (default)
import sys, itertools, os
from etvsplit import solve, chains
from d7hit import gen_d7
N = int(sys.argv[1]); mode = sys.argv[2] if len(sys.argv) > 2 else 'A'
cl, nv, V = gen_d7(N)
if os.environ.get('SIGNO', '1') == '1':
    for a_, b_, c_, d_ in itertools.combinations(range(N), 4):
        seq = [V[('c', b_, c_, d_)], V[('c', a_, c_, d_)], V[('c', a_, b_, d_)], V[('c', a_, b_, c_)]]
        for p_, q_, r_ in itertools.combinations(range(4), 3):
            cl.append([-seq[p_], seq[q_], -seq[r_]]); cl.append([seq[p_], -seq[q_], seq[r_]])
def new():
    global nv; nv += 1; return nv
# B[k,i,j] -> a real k-cup STARTING with i,j exists (built from the right)
B = {}
for i, j in itertools.combinations(range(N), 2): B[2, i, j] = None
for k in range(3, 7):
    for i, j in itertools.combinations(range(N), 2):
        ors = []
        for l in range(j + 1, N):
            if (k - 1, j, l) not in B: continue
            z = new(); ors.append(z); cl.append([-z, V[("c", i, j, l)]])
            if B[k - 1, j, l] is not None: cl.append([-z, B[k - 1, j, l]])
        if ors: B[k, i, j] = new(); cl.append([-B[k, i, j]] + ors)
st6 = []
for v in range(N):
    s = new(); st6.append(s); cl.append([-s] + [B[6, v, j] for j in range(v + 1, N) if (6, v, j) in B])
# W[k,i,j] -> a real k-cup ENDING with i,j exists (built from the left)
W = {}
for i, j in itertools.combinations(range(N), 2): W[2, i, j] = None
for k in range(3, 7):
    for j, l in itertools.combinations(range(N), 2):
        ors = []
        for i in range(j):
            if (k - 1, i, j) not in W: continue
            z = new(); ors.append(z); cl.append([-z, V[('c', i, j, l)]])
            if W[k - 1, i, j] is not None: cl.append([-z, W[k - 1, i, j]])
        if ors: W[k, j, l] = new(); cl.append([-W[k, j, l]] + ors)
en6 = []
for v in range(N):
    s_ = new(); en6.append(s_); cl.append([-s_] + [W[6, j, v] for j in range(v) if (6, j, v) in W])
from etvhit import atmost
kE, kL = int(os.environ.get('KE', '5')), int(os.environ.get('KL', '3'))
c2, nv = atmost([-x for x in en6], N - kE, nv); cl += c2
c2, nv = atmost([-x for x in st6], N - kL, nv); cl += c2
val = solve(cl, nv)
if val is None: print(f'N={N} KE={kE} KL={kL}: UNSAT (|E|>={kE} forces |L|<{kL})'); sys.exit()
cup = {t: (1 if V[('c',) + t] in val else 0) for t in itertools.combinations(range(N), 3)}
c6 = chains(N, cup, 1, 6); L = sorted({c[0] for c in c6})
roots = [v for v in range(N) if all(cup[v, a, b] for a, b in itertools.combinations(range(v + 1, N), 2))]
print(f'N={N} COUNTEREXAMPLE: L={L} roots={roots} E={sorted({c[-1] for c in c6})}')
open(f'd7lemmaB_N{N}.txt', 'w').write(' '.join(str(cup[t]) for t in sorted(cup)) + '\n')
