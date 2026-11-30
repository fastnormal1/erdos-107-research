# tau(6-cups) >= t  =>  (Konig, all 6-cups start before they end) there are t 6-cups with pairwise distinct starts
# and pairwise distinct ends.  Search such a "t-matching" in D7 sets (SIGNO=1 signotopes by default).
# UNSAT => tau <= t-1 for D7 sets of N points.     usage: python d7match.py N t
import sys, itertools, os
from etvsplit import solve, chains
from etvhit import atmost
from d7hit import gen_d7, tau
N, t, R = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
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
import time
t0 = time.time(); extra = []
# EXTRA=file: one clause per line, items i,j,k:v = "triple (i,j,k) is not v" (blocks a non-realizable core)
if os.environ.get('EXTRA') and os.path.exists(os.environ['EXTRA']):
    for line in open(os.environ['EXTRA']):
        it = [x.split(':') for x in line.split()]
        if it: extra.append([(-1 if v == '1' else 1) * V[('c',) + tuple(map(int, ijk.split(',')))] for ijk, v in it])
def min_hit(cs, kmax):
    for k in range(1, kmax + 1):
        c2_, nv_ = atmost([v + 1 for v in range(N)], k, N)
        val_ = solve([[v + 1 for v in c] for c in cs] + c2_, nv_)
        if val_ is not None: return {v for v in range(N) if v + 1 in val_}
    return None
def avoid(T):
    out = []; P = [v for v in range(N) if v not in T]; W = {}
    for i, j in itertools.combinations(P, 2): W[2, i, j] = None
    for k in range(3, 7):
        for j, l in itertools.combinations(P, 2):
            ors = []
            for i in P:
                if i >= j: break
                if (k - 1, i, j) not in W: continue
                z = new(); ors.append(z); out.append([-z, V[('c', i, j, l)]])
                if W[k - 1, i, j] is not None: out.append([-z, W[k - 1, i, j]])
            if ors: W[k, j, l] = new(); out.append([-W[k, j, l]] + ors)
    out.append([W[6, j, l] for (k, j, l) in W if k == 6])
    return out
# HITS=file: hitting sets found earlier (one per line) are blocked again, and new ones are appended, so runs resume
HF = os.environ.get('HITS')
if HF and os.path.exists(HF):
    for line in open(HF):
        if line.strip(): extra += avoid({int(x) for x in line.split()})
DL = time.time() + float(os.environ.get('DEADLINE', 1e9))
for r in range(R):
    if time.time() > DL: print(f'N={N}: deadline after {r} rounds', flush=True); break
    val = solve(cl + extra, nv, r)
    if val is None:
        print(f'N={N}: UNSAT after {r} rounds ({time.time() - t0:.0f} s) => tau(6-cups) <= {t - 1} for signotope D7 sets of {N} points', flush=True); break
    cup = {x: (1 if V[('c',) + x] in val else 0) for x in itertools.combinations(range(N), 3)}
    c6 = chains(N, cup, 1, 6); T = min_hit(c6, t - 1)
    if T is None:
        assert tau(N, c6, 8) >= t
        E = sorted({c[-1] for c in c6})
        print(f'N={N}: FOUND tau >= {t} after {r} rounds', {e: sorted({c[0] for c in c6 if c[-1] == e}) for e in E}, flush=True)
        open(os.environ.get('OUT', f'd7tau{t}_N{N}_sig.txt'), 'w').write(' '.join(str(cup[x]) for x in sorted(cup)) + chr(10)); break
    extra += avoid(T)
    if HF: open(HF, 'a').write(' '.join(map(str, sorted(T))) + chr(10))
    if r % 20 == 0: print(f'  round {r}: hit by {sorted(T)} ({time.time() - t0:.0f} s)', flush=True)
