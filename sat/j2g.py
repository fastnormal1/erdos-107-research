# Lemma J2 with every role named explicitly (no pivot, no counting).
# S: signotope on N points with no convex 7-gon and no 6-cap.  Chosen inside S:
#   C1 = (a1..a5, e1), C2 = (b1..b5, e2): 6-cups, e1 < e2;  X = (x1 < x2 < x3), all after e2;
#   R = C1 u C2 u X;  out-cups (s, o1..o5) with all o_i outside R for s in SRC (default a5, b5, x1, x2, x3).
# WLOG (deleting points keeps every hypothesis): every point of S is in R or on one of the chosen out-cups (MIN=0 turns it off).
# UNSAT = Lemma J2 holds at this N.   usage: python j2.py N [seconds]    env SRC=a5,b5,x1,x2,x3  NOCAP6=1  MIN=0  OUT=file
# further env: FACTS=1 (redundant proved clauses), DROP=45 (omit 4-cup + 5-cap gons), ZONE=cap:c42+c33m,gon54:endR (forbid a
# structure only where it crosses x1), BLOCK=L|R (one block alone; EXT=1 adds one outside point), RIGID=1|2 (minimality swaps),
# FXL=file (unverified interface facts, experiments only), C1LEN/C2LEN/OLEN/LITE (shortened chains), CADOPT, DUMP=file.pkl
import sys, os, itertools, subprocess, time
N = int(sys.argv[1]); LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 280
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
V = {}; cl = []
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
def new(): return var('aux', len(V))
c = lambda i, j, k: var('c', i, j, k)
R3 = range(N)
for t in itertools.combinations(R3, 3): c(*t)
for a, b, cc, d in itertools.combinations(R3, 4):
    s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
    for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
LIMS = {1: 6, 0: 6 if os.environ.get('NOCAP6') == '1' else 5}
DROP = os.environ.get('DROP', '').split(',')
ZONE = dict(kv.split(':') for kv in os.environ.get('ZONE', '').split(',') if kv)   # ZONE=cap:endR,cup:any,gon:cross  (ban only where the zone fits; rt = at or after x1)
rt = lambda x: var('rt', x)
def zl(kind, p, j):
    z = ZONE.get(kind, 'any')
    return {'any': [], 'endR': [-rt(j)], 'startL': [rt(p)], 'cross': [rt(p), -rt(j)], 'R': [-rt(p)], 'L': [rt(j)]}[z]
for col in (1, 0):
    Lm = LIMS[col]
    for p in R3:
        for j in range(p + 1, N): var('S', col, 2, p, p, j)
        for k in range(3, Lm + 2):
            for i in range(p + 1, N):
                for j in range(i + 1, N):
                    for h in range(p, i):
                        if ('S', col, k - 1, p, h, i) not in V: continue
                        lit = c(h, i, j) if col else -c(h, i, j)
                        if k == Lm + 1:
                            zc = ZONE.get('cap', 'any') if not col else 'any'
                            if zc == 'xf':      # only 6-caps whose last two points are (x_k, first point of Ox_k)
                                cl.append([-V['S', col, k - 1, p, h, i], -lit, -var('xf', i, j)]); continue
                            if zc == 'xf+c33m':
                                cl.append([-V['S', col, k - 1, p, h, i], -lit, -var('xf', i, j)])
                                cl.append([-V['S', col, k - 1, p, h, i], -lit, rt(p), -rt(h)]); continue
                            if zc in ('c51', 'c42', 'c33m', 'c51+c42', 'c42+c33m', 'c51+c33m'):   # crossing 6-caps by split: #5 left #6 right / #4 left #5 right / #1 left #4 right
                                parts = zc.split('+')
                                for pt in parts:
                                    cl.append([-V['S', col, k - 1, p, h, i], -lit] + {'c51': [rt(i), -rt(j)], 'c42': [rt(h), -rt(i)], 'c33m': [rt(p), -rt(h)]}[pt])
                            else: cl.append([-V['S', col, k - 1, p, h, i], -lit] + zl('cup' if col else 'cap', p, j))
                        else: cl.append([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
for p in R3:
    for j in range(p + 1, N): cl.append([V['S', 1, 2, p, p, j]]); cl.append([V['S', 0, 2, p, p, j]])
ends = {}
for k_, v_ in list(V.items()):
    if k_[0] == 'S': ends.setdefault((k_[1], k_[2], k_[3], k_[5]), []).append(v_)
for p in R3:
    for q in range(p + 1, N):
        for lc in range(3, 7):
            ld = 9 - lc
            if not (3 <= ld <= LIMS[0]) or f'{lc}{ld}' in DROP: continue   # DROP=54,45: omit these convex 7-gons (weaker hypothesis)
            for x in ends.get((1, lc, p, q), []):
                for y in ends.get((0, ld, p, q), []): cl.append([-x, -y] + zl(f'gon{lc}{ld}' if f'gon{lc}{ld}' in ZONE else 'gon', p, q))
# named points
P = {}
def slot(name, k):
    lits = [var('P', name, k, x) for x in R3]; P[name, k] = lits
    cl.append(lits)
    for x, y in itertools.combinations(R3, 2): cl.append([-lits[x], -lits[y]])
    return lits
def increasing(s1, s2):                          # point of slot s1 < point of slot s2
    for x in R3:
        for y in range(0, x + 1): cl.append([-P[s1][x], -P[s2][y]])
def cuptriple(s1, s2, s3):                       # consecutive triple of a cup
    for x, y, z in itertools.combinations(R3, 3): cl.append([-P[s1][x], -P[s2][y], -P[s3][z], c(x, y, z)])
BLOCK = os.environ.get('BLOCK', '')               # L: only C1, C2, Oa5, Ob5 (the points before x1);  R: only X, Ox1..Ox3 (x1 and after)
NAMES_C = [] if BLOCK == 'R' else ['C1', 'C2']
CL = {'C1': int(os.environ.get('C1LEN', '6')), 'C2': int(os.environ.get('C2LEN', '6'))}   # cup lengths (6 = Lemma J2)
for nm in NAMES_C:
    for k in range(7 - CL[nm], 7): slot(nm, k)
    for k in range(7 - CL[nm], 6): increasing((nm, k), (nm, k + 1))
    for k in range(7 - CL[nm], 5): cuptriple((nm, k), (nm, k + 1), (nm, k + 2))
if BLOCK != 'L':
    for k in range(1, 4): slot('X', k)
    increasing(('X', 1), ('X', 2)); increasing(('X', 2), ('X', 3))
if BLOCK != 'R': increasing(('C1', 6), ('C2', 6))
if not BLOCK: increasing(('C2', 6), ('X', 1))
if ZONE:
    cl += [[-rt(0), P['X', 1][0]], [rt(0), -P['X', 1][0]]]
    for x in range(1, N): cl += [[-rt(x), rt(x - 1), P['X', 1][x]], [rt(x), -rt(x - 1)], [rt(x), -P['X', 1][x]]]
EXT = os.environ.get('EXT') == '1'                     # one extra point outside the block: z = N-1 after e2 (L) or w = 0 before x1 (R)
if BLOCK == 'R': cl.append([P['X', 1][1 if EXT else 0]])            # x1 is the first point of the right block
if BLOCK == 'L': cl.append([P['C2', 6][N - 2 if EXT else N - 1]])  # e2 is the last point of the left block (F4)
r = {}
for x in R3:
    on = [P[nm, k][x] for nm in NAMES_C for k in range(7 - CL[nm], 7)] + ([P['X', k][x] for k in range(1, 4)] if BLOCK != 'L' else [])
    r[x] = var('r', x); cl.append([-r[x]] + on)
    for l in on: cl.append([r[x], -l])
GEN = os.environ.get('GEN') == '1'               # GEN=1 (with PM=1): general case G != empty.  Labels TR (true R), GL (G), UU = TR or GL (U)
if GEN:
    TR = {x: var('TR', x) for x in R3}; GL = {x: var('GL', x) for x in R3}; UU = {x: var('UU', x) for x in R3}
    for x in R3:
        cl.append([-r[x], TR[x]]); cl.append([-GL[x], -TR[x]])
        cl += [[-UU[x], TR[x], GL[x]], [UU[x], -TR[x]], [UU[x], -GL[x]]]
else:
    TR = r
SRCMAP = {'a5': ('C1', 5), 'b5': ('C2', 5), 'x1': ('X', 1), 'x2': ('X', 2), 'x3': ('X', 3), 'e1': ('C1', 6), 'e2': ('C2', 6)}
SRC = os.environ.get('SRC', {'L': 'a5,b5', 'R': 'x1,x2,x3'}.get(BLOCK, 'a5,b5,x1,x2,x3')).split(',')
OL = {kv.split(':')[0]: int(kv.split(':')[1]) for kv in os.environ.get('OLEN', '').split(',') if kv}   # OLEN=x3:5,a5:5
onout = {x: [] for x in R3}
PM = os.environ.get('PM') == '1'                  # PM=1: each source s starts OR ends a 6-cup whose other points avoid R (sel_s: out / in)
def g_increasing(s1, s2, g):
    for x in R3:
        for y in range(0, x + 1): cl.append([-P[s1][x], -P[s2][y], g])
def g_cuptriple(s1, s2, s3, g):
    for x, y, z in itertools.combinations(R3, 3): cl.append([-P[s1][x], -P[s2][y], -P[s3][z], c(x, y, z), g])
for s in SRC:
    o = 'O' + s; ol = OL.get(s, 6)                # out-cup length (6 = Lemma J2)
    if PM:
        sel = var('sel', s)
        for k in range(1, 6): slot(o, k); slot('I' + s, k)
        for seq, g, sg in (([SRCMAP[s]] + [(o, k) for k in range(1, 6)], -sel, 1), ([('I' + s, k) for k in range(1, 6)] + [SRCMAP[s]], sel, 0)):
            for i in range(5): g_increasing(seq[i], seq[i + 1], g)
            for i in range(4): g_cuptriple(seq[i], seq[i + 1], seq[i + 2], g)
            for sl in seq:
                if sl == SRCMAP[s]: continue
                for x in R3:
                    cl.append([-P[sl][x], -TR[x], g])
                    t = new(); cl.append([-t, P[sl][x]]); cl.append([-t, sel if sg else -sel]); onout[x].append(t)
        if GEN:                                  # type A: the first point g of the in-cup is a junction of U (5-cup in U ends at g, 4-cap in U starts at g)
            gs = ('I' + s, 1)
            for x in R3: cl.append([-P[gs][x], sel, GL[x]])
            ws = [('W' + s, k) for k in range(1, 5)]; vs = [('V' + s, k) for k in range(1, 4)]
            if os.environ.get('NOW') == '1': ws = vs = []   # NOW=1: g is only labelled G, no junction witnesses (weaker hypothesis)
            if os.environ.get('NOWC') == '1': ws = []       # NOWC=1: drop the 5-cup witness;  NOWK=1: drop the 4-cap witness
            if os.environ.get('NOWK') == '1': vs = []
            for sl in ws + vs: slot(*sl)
            cseq = ws + [gs]; kseq = [gs] + vs
            for i in range(len(cseq) - 1): g_increasing(cseq[i], cseq[i + 1], sel)
            for i in range(len(cseq) - 2): g_cuptriple(cseq[i], cseq[i + 1], cseq[i + 2], sel)
            for i in range(len(kseq) - 1): g_increasing(kseq[i], kseq[i + 1], sel)
            for i in range(len(kseq) - 2):
                for x, y, z in itertools.combinations(R3, 3): cl.append([-P[kseq[i]][x], -P[kseq[i + 1]][y], -P[kseq[i + 2]][z], -c(x, y, z), sel])
            for sl in ws + vs:
                for x in R3:
                    cl.append([-P[sl][x], sel, TR[x] if os.environ.get('WR') == '1' else UU[x]])   # WR=1: witnesses in R (g cannot move into R)
                    t = new(); cl.append([-t, P[sl][x]]); cl.append([-t, -sel]); onout[x].append(t)
        if os.environ.get('PMFORCE'): cl.append([sel] if os.environ['PMFORCE'] == 'out' else [-sel])
        if s in os.environ.get('FORCEA', '').split(','): cl.append([-sel])     # FORCEA=x3,a5: these sources fail by type A
        if s in os.environ.get('FORCEB', '').split(','): cl.append([sel])      # FORCEB=...: these fail by type B
        continue
    for k in range(1, ol): slot(o, k)
    seq = [SRCMAP[s]] + [(o, k) for k in range(1, ol)]
    for i in range(ol - 1): increasing(seq[i], seq[i + 1])
    for i in range(ol - 2): cuptriple(seq[i], seq[i + 1], seq[i + 2])
    for k in range(1, ol):
        for x in R3: cl.append([-P[o, k][x], -r[x]]); onout[x].append(P[o, k][x])
if os.environ.get('MIN', '1') == '1':
    for x in R3:
        if EXT and x == (N - 1 if BLOCK == 'L' else 0): continue
        cl.append([r[x]] + onout[x])
if os.environ.get('LITE') == '1':                # J2-lite: C1, C2 shortened (C1LEN, C2LEN < 6); impose what the full 6-cups give
    for nm, (src, o) in (('C1', ('a5', 'Oa5')), ('C2', ('b5', 'Ob5'))):
        for p in R3:                             # F0: (pen, end, z) is a cap for every z after end
            for q in range(p + 1, N):
                for z in range(q + 1, N): cl.append([-P[nm, 5][p], -P[nm, 6][q], -c(p, q, z)])
        if src in SRC: increasing((o, 5), (nm, 6))   # F4: the out-cup of the penultimate point ends before the end
if os.environ.get('FACTS') == '1':               # redundant consequences (each follows from the clauses above), to help the solver
    def first_last(seq):                         # every 6-cup chain given by slot list seq
        return seq[0], seq[-1]
    chains = [[('C1', k) for k in range(1, 7)], [('C2', k) for k in range(1, 7)]] if CL['C1'] == 6 and CL['C2'] == 6 and NAMES_C else []
    for s in SRC:
        if OL.get(s, 6) == 6 and not PM: chains.append([SRCMAP[s]] + [('O' + s, k) for k in range(1, 6)])
    for ch in chains:
        f_, l_ = first_last(ch); pen = ch[-2]
        for p in R3:                             # F0: (pen, last, z) is a cap for every z after last (no 7-cup)
            for q in range(p + 1, N):
                for z in range(q + 1, N): cl.append([-P[pen][p], -P[l_][q], -c(p, q, z)])
        sec = ch[1]
        for p in R3:                             # extension: (w, first, second) is a cap for every w before first (no 7-cup)
            for q in range(p + 1, N):
                for w in range(p): cl.append([-P[f_][p], -P[sec][q], -c(w, p, q)])
        for p in R3:                             # chord: a point y strictly between first and last with (first, y, last) a cap lies on the chain
            for q in range(p + 2, N):
                for y in range(p + 1, q): cl.append([-P[f_][p], -P[l_][q], c(p, y, q)] + [P[sl][y] for sl in ch[1:-1]])
    for s, (src, cup) in {'a5': ('a5', ('C1', 6)), 'b5': ('b5', ('C2', 6))}.items():   # F4: the out-cup of a5 (b5) ends before e1 (e2)
        if not PM and s in SRC and OL.get(s, 6) == 6 and CL['C1'] == 6 and CL['C2'] == 6: increasing(('O' + s, 5), cup)
if ZONE.get('cap', '').startswith('xf'):
    for kx in (1, 2, 3):
        if 'x%d' % kx in SRC:
            for i_, j_ in itertools.combinations(R3, 2): cl.append([-P['X', kx][i_], -P['Ox%d' % kx, 1][j_], var('xf', i_, j_)])
if os.environ.get('Z') == '1':                   # (Z): no point of R ends a 5-cup inside R and starts a 4-cap inside R
    CR = {}
    for a_, b_ in itertools.combinations(R3, 2):
        CR[2, a_, b_] = new(); cl.append([-r[a_], -r[b_], CR[2, a_, b_]])
    for k in range(3, 6):
        for a_, b_ in itertools.combinations(R3, 2):
            CR[k, a_, b_] = new()
            for z_ in range(a_): cl.append([-CR[k - 1, z_, a_], -c(z_, a_, b_), -r[b_], CR[k, a_, b_]])
    KS = {}
    for a_, b_ in itertools.combinations(R3, 2):
        KS[2, a_, b_] = new(); cl.append([-r[a_], -r[b_], KS[2, a_, b_]])
    for k in range(3, 5):
        for a_, b_ in itertools.combinations(R3, 2):
            KS[k, a_, b_] = new()
            for z_ in range(b_ + 1, N): cl.append([-KS[k - 1, b_, z_], c(a_, b_, z_), -r[a_], KS[k, a_, b_]])
    for x in R3:
        for j in range(x):
            for j2 in range(x + 1, N): cl.append([-CR[5, j, x], -KS[4, x, j2]])
    for nm in NAMES_C:                            # Fact 1 (Schroeder L4.1): (e, z, w) is a cup for z < w in R after an end e
        for e_, z_, w_ in itertools.combinations(R3, 3):   # (else (pen, e, z, w) is a 4-cap in R from pen, which ends a 5-cup in R)
            cl.append([-P[nm, 6][e_], -r[z_], -r[w_], c(e_, z_, w_)])
if GEN:                                          # no point of R is a junction of U;  Fact 1 with z, w in U
    CU = {}; KU = {}
    for a_, b_ in itertools.combinations(R3, 2):
        CU[2, a_, b_] = new(); cl.append([-UU[a_], -UU[b_], CU[2, a_, b_]])
        KU[2, a_, b_] = new(); cl.append([-UU[a_], -UU[b_], KU[2, a_, b_]])
    for k in range(3, 6):
        for a_, b_ in itertools.combinations(R3, 2):
            CU[k, a_, b_] = new()
            for z_ in range(a_): cl.append([-CU[k - 1, z_, a_], -c(z_, a_, b_), -UU[b_], CU[k, a_, b_]])
    for k in range(3, 5):
        for a_, b_ in itertools.combinations(R3, 2):
            KU[k, a_, b_] = new()
            for z_ in range(b_ + 1, N): cl.append([-KU[k - 1, b_, z_], c(a_, b_, z_), -UU[a_], KU[k, a_, b_]])
    for x in R3:
        for j in range(x):
            for j2 in range(x + 1, N): cl.append([-TR[x], -CU[5, j, x], -KU[4, x, j2]])
    for nm in NAMES_C:
        for e_, z_, w_ in itertools.combinations(R3, 3): cl.append([-P[nm, 6][e_], -UU[z_], -UU[w_], c(e_, z_, w_)])
    if os.environ.get('HNC') == '1':              # H = S \ R has no 6-cup
        HC = {}
        for a_, b_ in itertools.combinations(R3, 2):
            HC[2, a_, b_] = new(); cl.append([TR[a_], TR[b_], HC[2, a_, b_]])
        for k in range(3, 7):
            for a_, b_ in itertools.combinations(R3, 2):
                HC[k, a_, b_] = new()
                for z_ in range(a_): cl.append([-HC[k - 1, z_, a_], -c(z_, a_, b_), TR[b_], HC[k, a_, b_]])
        for a_, b_ in itertools.combinations(R3, 2): cl.append([-HC[6, a_, b_]])
if GEN and os.environ.get('SCH', '1') == '1':     # Schroeder's structure: no 6-cup starts in L, none ends in G, one starting in G ends in R
    CF = {}; CFL = {}; CFG = {}                   # k-cup ending with (a, b): any start / start in L / start in G
    for a_, b_ in itertools.combinations(R3, 2):
        CFL[2, a_, b_] = new(); cl.append([TR[a_], GL[a_], CFL[2, a_, b_]])
        CFG[2, a_, b_] = new(); cl.append([-GL[a_], CFG[2, a_, b_]])
    for k in range(3, 7):
        for a_, b_ in itertools.combinations(R3, 2):
            CF[k, a_, b_] = new(); CFL[k, a_, b_] = new(); CFG[k, a_, b_] = new()
            for z_ in range(a_):
                cl.append([-c(z_, a_, b_), CF[k, a_, b_]] + ([-CF[k - 1, z_, a_]] if k > 3 else []))
                cl.append([-CFL[k - 1, z_, a_], -c(z_, a_, b_), CFL[k, a_, b_]])
                cl.append([-CFG[k - 1, z_, a_], -c(z_, a_, b_), CFG[k, a_, b_]])
    for a_, b_ in itertools.combinations(R3, 2):
        cl.append([-CFL[6, a_, b_]]); cl.append([-CF[6, a_, b_], -GL[b_]]); cl.append([-CFG[6, a_, b_], TR[b_]])
    KF = {}                                       # a 5-cap never ends in U
    for k in range(3, 6):
        for a_, b_ in itertools.combinations(R3, 2):
            KF[k, a_, b_] = new()
            for z_ in range(a_): cl.append([c(z_, a_, b_), KF[k, a_, b_]] + ([-KF[k - 1, z_, a_]] if k > 3 else []))
    for a_, b_ in itertools.combinations(R3, 2): cl.append([-KF[5, a_, b_], -UU[b_]])
    for s_ in SRC:                                 # type B ends in L: (x, h, h, h, h, l)
        for x in R3: cl.append([-V['sel', s_], -P['O' + s_, 5][x], -GL[x]])
for s_ in [t for t in os.environ.get('AONLY', '').split(',') if t]:   # AONLY=a5: s has NO type-B out-cup at all (hereditary):
    T = {}                                        # T[k, a, b]: a k-cup starting at s, all later points not in R, ending with (a, b)
    for a_, b_ in itertools.combinations(R3, 2):
        T[2, a_, b_] = new(); cl.append([-P[SRCMAP[s_]][a_], TR[b_], T[2, a_, b_]])
    for k in range(3, 7):
        for a_, b_ in itertools.combinations(R3, 2):
            T[k, a_, b_] = new()
            for z_ in range(a_): cl.append([-T[k - 1, z_, a_], -c(z_, a_, b_), TR[b_], T[k, a_, b_]])
    for a_, b_ in itertools.combinations(R3, 2): cl.append([-T[6, a_, b_], TR[b_], GL[b_]])   # the end would be in L
RIG = int(os.environ.get('RIGID', '0'))
if RIG:                                           # minimal counterexample: a point covered by one out-cup only cannot be swapped for another point
    for s_ in SRC:                                # (otherwise the swapped system misses it and deleting it gives a smaller counterexample)
        if OL.get(s_, 6) != 6: continue
        seq = [SRCMAP[s_]] + [('O' + s_, k) for k in range(1, 6)]
        mine = lambda k, p: [P[seq[j]][p] for j in range(1, 6)]
        def cov_else(p): return [l for l in onout[p] if l not in mine(0, p)]
        E = {y: new() for y in R3}                # E[y]: (o3, o4, y) is a cup with y after o4  -> y could end the cup instead of o5
        for a2, a1, y in itertools.combinations(R3, 3):
            cl.append([-P[seq[3]][a2], -P[seq[4]][a1], -c(a2, a1, y), E[y]])
        for p in R3:
            for y in R3:
                if y != p: cl.append([-P[seq[5]][p], -E[y], r[y]] + cov_else(p))
        if RIG >= 2:                              # o1 swapped for y: (s, y, o2) and (y, o2, o3) cups, s < y < o2
            F = {y: new() for y in R3}; G = {y: new() for y in R3}
            for a0, y, b in itertools.combinations(R3, 3):
                cl.append([-P[seq[0]][a0], -P[seq[2]][b], -c(a0, y, b), F[y]])
            for y, b, b2 in itertools.combinations(R3, 3):
                cl.append([-P[seq[2]][b], -P[seq[3]][b2], -c(y, b, b2), G[y]])
            for p in R3:
                for y in R3:
                    if y != p: cl.append([-P[seq[1]][p], -F[y], -G[y], r[y]] + cov_else(p))
if os.environ.get('FXL'):                         # interface facts of the left block: (s, t, z) has orientation val for s < t < z, z after e2
    aft = {z: var('aft', z) for z in R3}
    cl.append([-aft[0]])
    for z in range(1, N):
        cl += [[-aft[z], aft[z - 1], P['C2', 6][z - 1]], [aft[z], -aft[z - 1]], [aft[z], -P['C2', 6][z - 1]]]
    for ln in open(os.environ['FXL']):
        if not ln.strip() or ln.startswith('#'): continue
        s1, s2, val = ln.split(); s1 = (s1[:-1], int(s1[-1])); s2 = (s2[:-1], int(s2[-1])); val = int(val)
        if s1 not in P or s2 not in P: continue
        for p, q, z in itertools.combinations(R3, 3):
            cl.append([-P[s1][p], -P[s2][q], -aft[z], c(p, q, z) if val else -c(p, q, z)])
if os.environ.get('DUMP'):
    import pickle; pickle.dump((V, cl, P, N), open(os.environ['DUMP'], 'wb')); sys.exit(0)
nv = len(V)
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'j2_{os.getpid()}.cnf')
with open(TMP, 'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n'); f.write(''.join(' '.join(map(str, cc)) + ' 0\n' for cc in cl))
mb = os.path.getsize(TMP) / 1e6
t0 = time.time()
try:
    p = subprocess.run([CAD, '-q'] + os.environ.get('CADOPT', '').split() + [TMP], capture_output=True, text=True, timeout=LIM); rc = p.returncode
except subprocess.TimeoutExpired:
    p = None; rc = -1
os.remove(TMP)
res = {10: 'SAT', 20: 'UNSAT'}.get(rc, f'UNKNOWN ({LIM}s)')
line = f'J2 N={N} SRC={",".join(SRC)} NOCAP6={os.environ.get("NOCAP6", "0")} MIN={os.environ.get("MIN", "1")} C1LEN={CL["C1"]} C2LEN={CL["C2"]} OLEN={os.environ.get("OLEN", "-")} FACTS={os.environ.get("FACTS", "0")} LITE={os.environ.get("LITE", "0")} DROP={os.environ.get("DROP", "-")} RIGID={RIG} PM={os.environ.get("PM", "0")} GEN={os.environ.get("GEN", "0")} HNC={os.environ.get("HNC", "0")} SCH={os.environ.get("SCH", "1")} NOW={os.environ.get("NOW", "0")} Z={os.environ.get("Z", "0")} ZONE={os.environ.get("ZONE", "-")} BLOCK={BLOCK or "-"}: {res} ({time.time() - t0:.0f} s, {nv} vars, {mb:.0f} MB)'
if rc == 10:
    val = {int(x) for ln in p.stdout.splitlines() if ln.startswith('v ') for x in ln[2:].split() if int(x) > 0}
    pt = lambda nm, k: next(x for x in R3 if P[nm, k][x] in val) if (nm, k) in P else '-'
    ks = lambda nm: range(7 - CL[nm], 7) if nm in ('C1', 'C2') else range(1, 4) if nm == 'X' else range(1, OL.get(nm[1:], 6))
    line += '  ' + ' '.join(f'{nm}=' + ','.join(str(pt(nm, k)) for k in ks(nm)) for nm in NAMES_C + (['X'] if BLOCK != 'L' else []) + ['O' + s for s in SRC]) + ('  sel=' + ''.join('1' if V['sel', s_] in val else '0' for s_ in SRC) if os.environ.get('PM') == '1' else '')
    if GEN:
        line += '\n  TR=' + ','.join(str(x) for x in R3 if TR[x] in val) + '  GL=' + ','.join(str(x) for x in R3 if GL[x] in val)
        for s_ in SRC:
            if V['sel', s_] in val: line += f'\n  {s_}: B out=' + ','.join(str(pt('O' + s_, k)) for k in range(1, 6))
            else: line += f'\n  {s_}: A in=' + ','.join(str(pt('I' + s_, k)) for k in range(1, 6)) + ('' if os.environ.get('NOW') == '1' else '  W=' + ','.join(str(pt('W' + s_, k)) for k in range(1, 5)) + '  V=' + ','.join(str(pt('V' + s_, k)) for k in range(1, 4)))
    if os.environ.get('OUT'):
        open(os.environ['OUT'], 'w').write(' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(R3, 3)) + '\n')
print(line, flush=True)
