# Q_k(N): a D7 signotope on N points with right roots p_1 < ... < p_k such that every 6-cup ends at some p_i, a 6-cup
# ends at p_k, and (k = 2) every 6-cup ending at p_2 starts at p_1 (Schroeder Lemma 4.2 with p_1 = e1, p_2 = e2).
# If Q_1(26) and Q_2(26) are UNSAT, then with Schroeder Thm 5.2 (26 points force a 5-cap, 6-cup or heptagon):
#   |E| = 5: S minus {e2..e5} is a Q_1 set or has no 6-cup  => <= 25 points => |S| <= 29
#   |E| = 6: S minus {e3..e6} is a Q_2 or Q_1 set or has no 6-cup => <= 25 => |S| <= 29     (|E| <= 4: delete E)
# L42=0 drops the Lemma 4.2 condition (|E| = 5 case: S minus {e3,e4,e5} is a Q_2 set without it; |E| = 6: S minus
# {e4,e5,e6} is a Q_3 set with it).  Q_2(27) without and Q_3(27) with UNSAT would give D7 <= 26 + 3 = 29.
# usage: python d7q.py N k
import sys, itertools, time, os
from etvsplit import solve
from etvhit import atmost
from d7hit import gen_d7
N, K = int(sys.argv[1]), int(sys.argv[2])
cl, nv, V = gen_d7(N)
for a_, b_, c_, d_ in itertools.combinations(range(N), 4):
    seq = [V[('c', b_, c_, d_)], V[('c', a_, c_, d_)], V[('c', a_, b_, d_)], V[('c', a_, b_, c_)]]
    for p_, q_, r_ in itertools.combinations(range(4), 3):
        cl.append([-seq[p_], seq[q_], -seq[r_]]); cl.append([seq[p_], -seq[q_], seq[r_]])
def new():
    global nv; nv += 1; return nv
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
six = {}                                  # six[q] = forward chain variables of 6-cups ending at q, with their start
for key, v in V.items():
    if key[0] == 'S' and key[1] == 1 and key[2] == 6: six.setdefault(key[5], []).append((key[3], v))
sel = [[new() for _ in range(N)] for _ in range(K)]          # sel[i][p]: p_i = p
for i in range(K):
    cl.append(sel[i]); cl += [[-a, -b] for a, b in itertools.combinations(sel[i], 2)]
for i in range(K - 1):                                        # p_1 < p_2
    for p in range(N):
        for q in range(p + 1): cl.append([-sel[i][p], -sel[i + 1][q]])
for q in range(N):
    for i in range(K):
        for x, y in itertools.combinations(range(q + 1, N), 2): cl.append([-sel[i][q], V[('c', q, x, y)]])
    for s, v in six.get(q, []):
        cl.append([sel[i][q] for i in range(K)] + [-v])       # 6-cups end only at the p_i
        if K >= 2 and os.environ.get('L42', '1') == '1':
            for p in range(N):
                if p != s: cl.append([-sel[1][q], -sel[0][p], -v])   # 6-cups ending at p_2 start at p_1
    w = [G[6, j, q] for j in range(q) if (6, j, q) in G]
    cl.append([-sel[K - 1][q]] + w)                           # a 6-cup ends at p_k
# POS=1: positions forced by Erdos-Szekeres counts (valid in the reductions above): every point after p_k ... the
# points after p_i other than p_{i+1..k} have no (k+3-i)-cup (prefix p_1..p_i makes a 6-cup ending outside the p's) and no
# 5-cap, so there are at most C(k+3-i+1, k+1-i) of them: K=2: after p2 <= 10, after p1 <= 20 (+1); K=3: after p3 <= 4,
# after p2 <= 10 (+1), after p1 <= 20 (+2).
if os.environ.get('POS') == '1':
    from math import comb
    for i in range(K):
        c = 6 - (i + 1)                                   # cups of length c after p_{i+1} would complete a 6-cup
        lim = comb(c + 5 - 4, c - 2) + (K - 1 - i)        # no c-cup, no 5-cap  +  the later p's
        for q in range(N):
            if N - 1 - q > lim: cl.append([-sel[i][q]])
t0 = time.time(); val = solve(cl, nv)
print(f'Q_{K}({N}): {"UNSAT" if val is None else "SAT"} ({time.time() - t0:.0f} s, {nv} vars, {len(cl)} clauses)', flush=True)
if val is not None:
    print('p =', [[p for p in range(N) if sel[i][p] in val][0] for i in range(K)])
    open(f'd7q{K}_N{N}.txt', 'w').write(' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(range(N), 3)) + '\n')
