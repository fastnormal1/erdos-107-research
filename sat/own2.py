# OWNER (state) formulation, v2 of own.py: streaming clause writer, pruned path flags, optional relaxations.
# Points = their incoming states (Schroeder lemma 5.1: d(u,v) in F(v)\F(u), states injective, inclusion forces order).
# Variables: A (state occupied), B (owner order), L (label of each ordered active pair inside the state difference),
# chi (triple colour, 1 = cup), growth + reverse-attainment witnesses (labels are exact), corner attainment,
# signotope packets along every admissible chronology (guarded by activity), path flags for common-endpoint gons.
# Relaxations (drop constraints) stay SOUND for UNSAT: PK=0 drops the signotope packets.
# usage: python own2.py a b N timeout [JUNC=k,l] [PK=0] [DUMP=file] [PROOF=file]
#   a = forbidden cup size, b = forbidden cap size, no 7-gon (i-cup + j-cap with common endpoints, i+j >= 9)
import sys, os, itertools, subprocess, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
A_, B_, N, TO = map(int, sys.argv[1:5]); opt = dict(x.split('=') for x in sys.argv[5:])
R, S = A_ - 2, B_ - 2
def downsets():
    def rec(i, mx):
        if i == R: yield (); return
        for h in range(mx, -1, -1):
            for rest in rec(i + 1, h): yield (h,) + rest
    return list(rec(0, S))
ST = downsets(); K = len(ST)
CE = [{(r + 1, c) for r in range(R) for c in range(1, h[r] + 1)} for h in ST]
SUB = [[CE[i] <= CE[j] for j in range(K)] for i in range(K)]
DIFF = {(i, j): sorted(CE[j] - CE[i]) for i in range(K) for j in range(K) if i != j}
tag = f'{A_}_{B_}_{N}_{os.getpid()}'
body = open(f'../fbound/own2_{tag}.body', 'w'); ncl = 0; nv = 0
def add(c):
    global ncl
    body.write(' '.join(map(str, c)) + ' 0\n'); ncl += 1
def new():
    global nv
    nv += 1; return nv
Av = [new() for _ in range(K)]
Bv = {(i, j): new() for i, j in itertools.combinations(range(K), 2)}
def od(i, j): return Bv[i, j] if i < j else -Bv[j, i]
for i in range(K):
    for j in range(K):
        if i != j and SUB[i][j]: add([od(i, j)])
for i, j, k in itertools.combinations(range(K), 3):
    add([-od(i, j), -od(j, k), -od(k, i)]); add([-od(i, k), -od(k, j), -od(j, i)])
L = {}; RG = {}; SG = {}
for (i, j), D in DIFF.items():
    if not D:
        add([-Av[i], -Av[j], -od(i, j)]); continue
    for z in D: L[i, j, z] = new()
    h = new(); ls = [L[i, j, z] for z in D]
    add([-Av[i], -Av[j], -od(i, j), h]); add([-h] + ls)
    for x in ls: add([-x, h])
    add([-h, Av[i]]); add([-h, Av[j]]); add([-h, od(i, j)])
    for x, y in itertools.combinations(ls, 2): add([-x, -y])
    RG[i, j, 1] = SG[i, j, 1] = h
    for t in range(2, R + 1):
        zs = [L[i, j, z] for z in D if z[0] >= t]
        if not zs: continue
        g = new(); RG[i, j, t] = g; add([-g] + zs)
        for x in zs: add([-x, g])
    for t in range(2, S + 1):
        zs = [L[i, j, z] for z in D if z[1] >= t]
        if not zs: continue
        g = new(); SG[i, j, t] = g; add([-g] + zs)
        for x in zs: add([-x, g])
for j in range(K):
    h = ST[j]
    for r in range(R):
        if h[r] >= 1 and (r == R - 1 or h[r + 1] < h[r]):
            z = (r + 1, h[r])
            add([-Av[j]] + [L[i, j, z] for i in range(K) if (i, j, z) in L])
CH = {T: new() for T in itertools.combinations(range(K), 3)}
def chi(x, y, w): return CH[tuple(sorted((x, y, w)))]
def ok3(x, y, w): return not (SUB[y][x] or SUB[w][y] or SUB[w][x])
nW = 0
for x, y, w in itertools.permutations(range(K), 3):
    if not ok3(x, y, w): continue
    c = chi(x, y, w)
    for t in range(1, R + 1):
        if (x, y, t) in RG: add([-c, -RG[x, y, t], -od(y, w), -Av[w]] + ([RG[y, w, t + 1]] if (y, w, t + 1) in RG else []))
    for t in range(1, S + 1):
        if (x, y, t) in SG: add([c, -SG[x, y, t], -od(y, w), -Av[w]] + ([SG[y, w, t + 1]] if (y, w, t + 1) in SG else []))
for (y, w) in DIFF:
    for G, t_max, sgn in ((RG, R, 1), (SG, S, -1)):
        for t in range(2, t_max + 1):
            if (y, w, t) not in G: continue
            ws = []
            for x in range(K):
                if x in (y, w) or (x, y, t - 1) not in G or not ok3(x, y, w): continue
                v = new(); nW += 1; ws.append(v); add([-v, sgn * chi(x, y, w)]); add([-v, G[x, y, t - 1]])
            add([-G[y, w, t]] + ws)
npk = 0
if opt.get('PK', '1') != '0':
    PKT = opt.get('PKT', '1') == '1'          # aux guard per packet (one-directional, sound): halves the literal count
    for Q in itertools.combinations(range(K), 4):
        act = None
        for a, b, c, d in itertools.permutations(Q):
            if SUB[b][a] or SUB[c][a] or SUB[d][a] or SUB[c][b] or SUB[d][b] or SUB[d][c]: continue
            e = [chi(a, b, c), chi(a, b, d), chi(a, c, d), chi(b, c, d)]
            if PKT:
                if act is None: act = new(); add([-Av[x] for x in Q] + [act])
                T = new(); add([-od(a, b), -od(b, c), -od(c, d), -act, T]); g = [-T]
            else: g = [-od(a, b), -od(b, c), -od(c, d), -Av[a], -Av[b], -Av[c], -Av[d]]
            for p_, q_, r_ in itertools.combinations(range(4), 3):
                add(g + [-e[p_], e[q_], -e[r_]]); add(g + [e[p_], -e[q_], e[r_]])
            npk += 1
# ---- path flags P[col,k,p,x,q]: an active col-chain with k vertices starting at p whose last two vertices are x,q
GS = int(opt.get("GON", "9")); need = [(i, j) for i in range(3, A_) for j in range(3, B_) if i + j >= GS]
need = [(i, j) for i, j in need if not any((i2, j2) != (i, j) and i2 <= i and j2 <= j for i2, j2 in need)]
kmax = {1: max([i for i, j in need], default=2), 0: max([j for i, j in need], default=2)}
if 'JUNC' in opt: kmax[0] = max(kmax[0], int(opt['JUNC'].split(',')[1]))
P = {}
for col in (1, 0):
    G = RG if col else SG
    for k in range(3, kmax[col] + 1):
        if k == 3:
            for p_, x, q in itertools.permutations(range(K), 3):
                if not ok3(p_, x, q) or (x, q, 2) not in G: continue
                v = new(); P[col, 3, p_, x, q] = v
                add([-Av[p_], -Av[x], -Av[q], -od(p_, x), -od(x, q), -chi(p_, x, q) if col else chi(p_, x, q), v])
                add([-v, G[x, q, 2]])
        else:
            prev = [(p_, w, x) for (c_, k_, p_, w, x) in P if c_ == col and k_ == k - 1]
            for p_, w, x in prev:
                for q in range(K):
                    if q in (p_, w, x) or (x, q, k - 1) not in G or SUB[q][x] or SUB[q][p_] or SUB[q][w]: continue
                    if (col, k, p_, x, q) not in P:
                        v = new(); P[col, k, p_, x, q] = v; add([-v, G[x, q, k - 1]])
                    cc = -chi(w, x, q) if col else chi(w, x, q)
                    add([-P[col, k - 1, p_, w, x], cc, -od(x, q), -Av[q], P[col, k, p_, x, q]])
E = {}
for (col, k, p_, x, q), v in P.items():
    if (col, k, p_, q) not in E: E[col, k, p_, q] = new()
    add([-v, E[col, k, p_, q]])
for i, j in need:
    for p_, q in itertools.permutations(range(K), 2):
        if (1, i, p_, q) in E and (0, j, p_, q) in E: add([-E[1, i, p_, q], -E[0, j, p_, q]])
if 'JUNC' in opt:                                        # no owner ends a k1-cup and starts a k2-cap
    k1, k2 = map(int, opt['JUNC'].split(','))
    for y in range(K):
        ends = [RG[x, y, k1 - 1] for x in range(K) if (x, y, k1 - 1) in RG]
        if not ends: continue
        st = [E[0, k2, y, q] for q in range(K) if (0, k2, y, q) in E]
        if not st: continue
        e_ = new()
        for x in ends: add([-x, e_])
        for s_ in st: add([-e_, -s_])
def atmost(lits, kk):                                     # sequential counter: at most kk of lits true
    if kk >= len(lits): return
    if kk == 0:
        for l in lits: add([-l])
        return
    s = [[new() for _ in range(kk)] for _ in lits]
    for j, x in enumerate(lits):
        add([-x, s[j][0]])
        if j:
            add([-s[j - 1][0], s[j][0]])
            for c in range(1, kk): add([-x, -s[j - 1][c - 1], s[j][c]]); add([-s[j - 1][c], s[j][c]])
            add([-x, -s[j - 1][kk - 1]])
        else:
            for c in range(1, kk): add([-s[j][c]])
# ---- CARDS: implied state-class cardinalities (row r of a state = cup coordinate r+1, h[r] = cap extent)
#  d7 (a=7,b=5,JUNC 5,4):  ends-5-cup (h[3]>=1) <= F(7,4)=16 (junction: those points start no 4-cap);
#                          not-ends-6-cup (h[4]=0) <= M7(5;6)=25; not-ends-4-cap (h[0]<=2) <= F(7,4)=16;
#                          Schroeder lemma 4.1: ends of 6-cups start no 3-cap, hence form a cup: <= 6 of them.
#  c7 (a=6,b=6):           not-ends-5-cap (h[0]<=3) <= 25, not-ends-5-cup (h[3]=0) <= 25  (M7(5;6) = 25 both ways)
ncard = []
if opt.get('CARDS') == 'd7':
    assert (A_, B_) == (7, 5)
    for pred, bd in ((lambda h: h[3] >= 1, 16), (lambda h: h[4] == 0, 25), (lambda h: h[0] <= 2, 16), (lambda h: h[4] >= 1, 6)):
        atmost([Av[s] for s in range(K) if pred(ST[s])], bd); ncard.append(bd)
    for (col, k_, p_, x, q), v in P.items():
        if col == 0 and k_ == 3 and ST[p_][4] >= 1: add([-v])
if opt.get('CARDS') in ('c7', 'c7x'):
    assert (A_, B_) == (6, 6)
    for pred, bd in ((lambda h: h[0] <= 3, 25), (lambda h: h[3] == 0, 25)):
        atmost([Av[s] for s in range(K) if pred(ST[s])], bd); ncard.append(bd)
# c7x adds (Schroeder lemma 5.3 / 5.4, all necessary for sets with no 6-cup, 6-cap, heptagon):
#   enders of 5-cups (h[3]>=1) and of 5-caps (h[0]=4) each <= 25 (junction: they contain no 5-chain of the other colour);
#   a 5-cap ender starts no 5-cup, a 5-cup ender starts no 5-cap (junction: one orientation gives a 6-chain);
#   starters of 5-cups / 5-caps each <= 25 (no 5-chain of the other colour inside);
#   lemma 5.4(i): <= 13 points end and start 5-cups; same for 5-caps (colour exchange);
#   lemma 5.4(iii): N0 = ends neither 5-chain, N2 = ends both: min(|N0|, |N2|) <= 16.
if opt.get('CARDS') == 'c7x':
    for pred, bd in ((lambda h: h[3] >= 1, 25), (lambda h: h[0] == 4, 25)):
        atmost([Av[s] for s in range(K) if pred(ST[s])], bd); ncard.append(bd)
    for (col, k_, p_, q), v in E.items():
        if k_ == 5 and ((col == 1 and ST[p_][0] == 4) or (col == 0 and ST[p_][3] >= 1)): add([-v])
    for col, endp in ((1, lambda h: h[3] >= 1), (0, lambda h: h[0] == 4)):
        st_ = {}
        for (c_, k_, p_, q), v in E.items():
            if c_ == col and k_ == 5:
                if p_ not in st_: st_[p_] = new()
                add([-v, st_[p_]])
        atmost(list(st_.values()), 25); ncard.append(25)
        atmost([st_[p_] for p_ in st_ if endp(ST[p_])], 13); ncard.append(13)
    z = new()
    for sel, pred in ((z, lambda h: h[0] <= 3 and h[3] == 0), (-z, lambda h: h[0] == 4 and h[3] >= 1)):
        lits = [Av[s] for s in range(K) if pred(ST[s])]          # guarded at-most-16 (overflow clauses carry the selector)
        sc = [[new() for _ in range(16)] for _ in lits]
        for j, x in enumerate(lits):
            add([-x, sc[j][0]])
            if j:
                add([-sc[j - 1][0], sc[j][0]])
                for c in range(1, 16): add([-x, -sc[j - 1][c - 1], sc[j][c]]); add([-sc[j - 1][c], sc[j][c]])
                add([-sel, -x, -sc[j - 1][15]])
        ncard.append(16)
# ---- SYMT=1 (only a == b, no JUNC, CARDS none/c7/c7x): colour exchange maps every configuration to one whose states are
#      transposed; all constraints are invariant, so keep only configurations with A <=lex A o transpose.
if opt.get('SYMT') == '1':
    assert A_ == B_ and 'JUNC' not in opt
    sig = [ST.index(tuple(sum(1 for r in range(R) if ST[s][r] >= c) for c in range(1, S + 1))) for s in range(K)]
    e = new(); add([e])
    for s in range(K):
        a_, b_ = Av[s], Av[sig[s]]
        if sig[s] == s: continue
        add([-e, -a_, b_]); e2 = new(); add([-e, a_, b_, e2]); add([-e, -a_, -b_, e2]); e = e2
inact = [-a for a in Av]; k = K - N
if k < 0: add([])
elif k == 0:
    for l in inact: add([-l])
else:
    s_ = {}
    for j in range(K):
        for c in range(1, k + 1): s_[j, c] = new()
    for j, x in enumerate(inact):
        add([-x, s_[j, 1]])
        if j: add([-s_[j - 1, 1], s_[j, 1]])
        for c in range(2, k + 1):
            if j: add([-x, -s_[j - 1, c - 1], s_[j, c]]); add([-s_[j - 1, c], s_[j, c]])
            else: add([-s_[j, c]])
        if j: add([-x, -s_[j - 1, k]])
body.close()
f = opt.get('DUMP', f'../fbound/own2_{tag}.cnf')
with open(f, 'w') as fh:
    fh.write(f'p cnf {nv} {ncl}\n')
    with open(f'../fbound/own2_{tag}.body') as b_:
        while True:
            chunk = b_.read(1 << 24)
            if not chunk: break
            fh.write(chunk)
os.remove(f'../fbound/own2_{tag}.body')
flags = ''.join(f',{k_}={v_}' for k_, v_ in opt.items() if k_ not in ('DUMP', 'PROOF'))
info = f'K={K}, {nv} vars, {ncl} clauses, {nW} witnesses, {npk} packets, {len(P)} path flags, need={need}'
print(info, flush=True)
if 'DUMP' in opt:
    import json
    json.dump({'K': K, 'ST': ST, 'A': Av, 'B': [[i, j, v] for (i, j), v in Bv.items()], 'CH': [list(T) + [v] for T, v in CH.items()]}, open(f + '.own.json', 'w')); sys.exit(0)
t = time.time()
cmd = [CAD, '-q'] + (['--lrat=true', '--binary=false', f, opt['PROOF']] if 'PROOF' in opt else [f])
try:
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=TO).returncode
    res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
except subprocess.TimeoutExpired: res = 'TIMEOUT'
if 'PROOF' not in opt or res != 'UNSAT': os.remove(f)
line = f'[owner2{flags}] F({A_},{B_}) at N={N}: {res} ({time.time() - t:.0f}s, {info})'
print(line, flush=True); open('../fbound/results.txt', 'a').write(line + '\n')
