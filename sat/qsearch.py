# Key sub-question for D'(7) on tight compositions S = A (+)_00 B (16 + 16 points, cup A, cup B <= 3):
# every full D'(7) partition of S needs a 10-point type-3 class inside A (cup <= 3, cap <= 4).  So a 16-point A with
# no 4-cup, no 7-gon and NO 10-point subset without a 5-cap gives a D'(7) counterexample A (+)_00 B for every B.
# CEGAR:  exists X (N pts, no (c+1)-cup, no n-gon)  forall T (|T| = s)  T contains an L-cap.
# usage: python qsearch.py N n c s L [multi]        (workdir ../gdpart/q_N_n_c_s_L, resumable)
import sys, os, itertools, subprocess, time
import numpy as np
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
N, n, C, S, L = map(int, sys.argv[1:6]); MULTI = int(sys.argv[6]) if len(sys.argv) > 6 else 8
MODE = sys.argv[7] if len(sys.argv) > 7 else 'p0'   # np1: every good T must have a complement without a 3-cup
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gdpart', f'q_{N}_{n}_{C}_{S}_{L}' + ('' if MODE == 'p0' else '_' + MODE)); os.makedirs(WD, exist_ok=True)
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
nv = 0
def new():
    global nv; nv += 1; return nv
O = {t: new() for t in itertools.combinations(range(N), 3)}; base = []
C4 = {}
for q in itertools.combinations(range(N), 4):
    a, b, c, d = q; x, y, z, w = O[a, b, c], O[a, b, d], O[a, c, d], O[b, c, d]; k = C4[q] = new()
    for pt in itertools.product((0, 1), repeat=4):
        if pt not in ALLOWED: base.append([-v if s else v for v, s in zip((x, y, z, w), pt)])
    base += [[-k, -x, y], [-k, x, -y], [-k, -z, w], [-k, z, -w]]
    for s1, s2 in itertools.product((0, 1), repeat=2): base.append([-x if s1 else x, -y if s1 else y, -z if s2 else z, -w if s2 else w, k])
for Q in itertools.combinations(range(N), n): base.append([-C4[q] for q in itertools.combinations(Q, 4)])   # no n-gon
for K in itertools.combinations(range(N), C + 1): base.append([O[t] for t in itertools.combinations(K, 3)])   # no (C+1)-cup
CAPV = {}
def capvar(K):
    if K not in CAPV:
        v = CAPV[K] = new(); base.extend([[-v, O[t]] for t in itertools.combinations(K, 3)])
    return CAPV[K]
extra = []
ONEV = {}
def allone(R):                              # aux -> every triple of R is 1 (R has no 3-cup)
    if R not in ONEV:
        v = ONEV[R] = new(); base.extend([[-v, O[t]] for t in itertools.combinations(R, 3)])
    return ONEV[R]
def block(T):
    cl = [capvar(K) for K in itertools.combinations(T, L)]
    if MODE == 'np1': cl.append(allone(tuple(p for p in range(N) if p not in T)))
    extra.append(cl)
def cadical(cls, f):
    with open(f, 'w') as fo: fo.write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
    if 'UNSATISFIABLE' in r.stdout: return None
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return val
COMPL = np.array([sum(1 << p for p in R) for R in itertools.combinations(range(N), N - S)], dtype=np.int64)
def good_sets(val):                         # all T of size S without an L-cap  (complement hits every L-cap)
    o = {t: (O[t] in val) for t in O}
    caps = []
    def dfs(ch):
        if len(ch) == L: caps.append(sum(1 << p for p in ch)); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q]: dfs(ch + [q])
    for p in range(N): dfs([p])
    if not caps: return [tuple(range(S))]
    cm = np.array(caps, dtype=np.int64)
    ok = np.all((COMPL[:, None] & cm[None, :]) != 0, axis=1)
    full = (1 << N) - 1
    res = [tuple(p for p in range(N) if (full ^ int(m)) >> p & 1) for m in COMPL[ok]]
    if MODE == 'np1':
        res = [T for T in res if any(not o[t] for t in itertools.combinations([p for p in range(N) if p not in T], 3))]
    return res
t0 = time.time(); log = open(os.path.join(WD, 'log.txt'), 'a')
def say(s): print(s, flush=True); log.write(s + '\n'); log.flush()
say(f'N={N}: no {C + 1}-cup, no {n}-gon; is there always a {S}-subset without a {L}-cap' + (' whose complement has a 3-cup?' if MODE == 'np1' else '?'))
PF = os.path.join(WD, 'sets.txt')
if os.path.exists(PF):
    for l in open(PF):
        if l.strip(): block(tuple(map(int, l.split())))
for it in range(10 ** 6):
    val = cadical(base + extra, os.path.join(WD, 'outer.cnf'))
    if val is None: say(f'YES: every such {N}-point signotope has a {S}-subset without a {L}-cap (UNSAT after {it} its, {time.time()-t0:.0f}s)'); break
    G = good_sets(val)
    if not G:
        open(os.path.join(WD, 'ce.txt'), 'w').write(''.join('1' if O[t] in val else '0' for t in itertools.combinations(range(N), 3)))
        say(f'NO: found a {N}-point signotope (no {C + 1}-cup, no {n}-gon) where every {S}-subset has a {L}-cap -> ce.txt ({it} its)'); break
    step = max(1, len(G) // MULTI); pick = G[::step][:MULTI]
    with open(PF, 'a') as fo:
        for T in pick: block(T); fo.write(' '.join(map(str, T)) + '\n')
    if it % 20 == 0: say(f'it {it}: {len(G)} good subsets in last X, {len(extra)} blocks, {time.time()-t0:.0f}s')
