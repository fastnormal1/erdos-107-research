# fbound3 = fbound2 + Erdos-Szekeres STATE INJECTIVITY: state(q) = down-set {(i,j): some edge (p,q) ends an i-cup and a
# j-cap}; p < q => (c(p,q), k(p,q)) lies in state(q) but not in state(p), so states are distinct; at most one point per
# state (the universe has C(a+b-4, a-2) down-sets of the (a-2) x (b-2) grid).  Flags via env: NOCARD=1 drops label cards.
# F(a,b) upper bounds by SAT with IMPLIED LABEL-CLASS CARDINALITIES (the "card trick" generalized).
# Base CNF = fmax.py (signotope, no a-cup, no b-cap, no i-cup/j-cap with common ends and i+j >= 9, SYM=2).
# Exact labels (Tseitin, both directions) for 4 families: longest cup/cap ending/starting at each point.
# For the family "cup ending" with classes E_k = {q : some k-cup ends at q}:
#   (i)  S \ E_k has no k-cup                       => |S \ E_k| <= G(k, b)
#   (ii) L_k = E_k \ E_(k+1) has no (k+1)-cup and no (b-1)-cap (the junction argument: the cup ending at the first
#        cap point extends to the second one, or the cap extends)  => |L_k| <= G(k+1, b-1)
# caps: roles of a and b swap; "starting" families follow by the mirror x -> -x (cups stay cups).
# G = proven upper bounds for smaller cases: pure Erdos-Szekeres C(a+b-4, a-2) when the pair rule is void (a+b <= 10),
# F(4,7) = F(7,4) = 16 (SAT here: N=17 UNSAT), and optional extra values given on the command line (e.g. 5,6=25).
# usage: python fbound2.py a b N timeout [x,y=v ...]      (x,y=v also sets y,x=v)
import sys, os, subprocess, time, itertools, math
os.environ['SYM'] = '0' if os.environ.get('JUNC') else '2'   # mirror symmetry does NOT preserve the junction rule
A_, B_, N, TO = map(int, sys.argv[1:5]); EXTRA = sys.argv[5:]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fmax.py'), encoding='utf8').read()
sys.argv = sys.argv[:1]; exec(src.split("if len(sys.argv)>1 and sys.argv[1]=='--dump'")[0])
G = {(4, 7): 16, (7, 4): 16}
for e in EXTRA:
    xy, v = e.split('='); x, y = map(int, xy.split(',')); G[x, y] = G[y, x] = int(v)
def g(a, b):
    if a <= 2 or b <= 2: return 1
    if (a, b) in G: return G[a, b]
    if a + b <= 10: return math.comb(a + b - 4, a - 2)
    return None                                   # unknown: no constraint
V, cl = cnf(N, A_, B_, 9); nv = len(V)
def new():
    global nv
    nv += 1; return nv
o = lambda x, y, z: V[('o', x, y, z)]
def family(cap, start):
    # chain DP; returns E[k][q] (var or True/False) for k = 1..lim where lim = longest allowed chain length
    lim = (B_ if cap else A_) - 1
    turn = (lambda x, y, z: o(x, y, z)) if cap else (lambda x, y, z: -o(x, y, z))
    C = {}                                        # C[k, u, v]: a k-chain ending with edge (u,v) (or starting, if start)
    for u, v in itertools.combinations(range(N), 2): C[2, u, v] = True
    for k in range(3, lim + 1):
        for u, v in itertools.combinations(range(N), 2):
            ws = range(u) if not start else range(v + 1, N)
            terms = []
            for w in ws:
                prev = C[k - 1, w, u] if not start else C[k - 1, v, w]
                t = turn(w, u, v) if not start else turn(u, v, w)
                if prev is False: continue
                if prev is True: terms.append(t); continue
                a = new(); terms.append(a)
                cl.append([-a, prev]); cl.append([-a, t]); cl.append([a, -prev, -t])
            if not terms: C[k, u, v] = False; continue
            c = new(); C[k, u, v] = c
            cl.append([-c] + terms)
            for t in terms: cl.append([c, -t])
    E = {1: [True] * N}
    for k in range(2, lim + 1):
        E[k] = []
        for q in range(N):
            terms = [C[k, x, q] for x in range(q)] if not start else [C[k, q, y] for y in range(q + 1, N)]
            terms = [t for t in terms if t is not False]
            if any(t is True for t in terms): E[k].append(True); continue
            if not terms: E[k].append(False); continue
            e = new(); E[k].append(e); cl.append([-e] + terms)
            for t in terms: cl.append([e, -t])
    E[lim + 1] = [False] * N
    for k in range(3, lim + 1):                   # monotone: a k-chain contains a (k-1)-chain on the same edge
        for u, v in itertools.combinations(range(N), 2):
            x, y = C[k, u, v], C[k - 1, u, v]
            if x is not False and x is not True and y is not True and y is not False: cl.append([-x, y])
    return E, lim, C
def atmost(lits, k):                              # lits: var ints or True/False
    fixed = sum(1 for l in lits if l is True); lits = [l for l in lits if l is not True and l is not False]; k -= fixed
    if k < 0: cl.append([]); return
    if k >= len(lits): return
    if k == 0:
        for l in lits: cl.append([-l])
        return
    s = {}
    for j in range(len(lits)):
        for c in range(1, k + 1): s[j, c] = new()
    for j, x in enumerate(lits):
        cl.append([-x, s[j, 1]])
        if j: cl.append([-s[j - 1, 1], s[j, 1]])
        for c in range(2, k + 1):
            if j: cl.append([-x, -s[j - 1, c - 1], s[j, c]]); cl.append([-s[j - 1, c], s[j, c]])
            else: cl.append([-s[j, c]])
        if j: cl.append([-x, -s[j - 1, k]])
def AND(x, y):                                   # literal for x and not-y style combos handled by caller
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    a = new(); cl.append([-a, x]); cl.append([-a, y]); cl.append([a, -x, -y]); return a
def NOT(x): return (not x) if isinstance(x, bool) else -x
ncons = 0; CH = {}; EE = {}
NOCARD = os.environ.get('NOCARD') == '1'
for cap in (False, True):
    for start in (False, True):
        E, lim, Cc = family(cap, start)
        if not start: CH[cap] = Cc
        EE[cap, start] = E
        if NOCARD: continue
        for k in range(2, lim + 1):               # (i)
            bd = g(A_, k) if cap else g(k, B_)
            if bd is not None and bd < N: atmost([NOT(e) for e in E[k]], bd); ncons += 1
        for k in range(1, lim + 1):               # (ii)
            bd = g(A_ - 1, k + 1) if cap else g(k + 1, B_ - 1)
            if bd is not None and bd < N: atmost([AND(E[k][q], NOT(E[k + 1][q])) for q in range(N)], bd); ncons += 1

# ---- Schroeder's residual class D_n: env JUNC="k,l" forbids a point that ends a k-cup and starts an l-cap ----
JUNC = os.environ.get('JUNC')
if JUNC:
    k1, k2 = map(int, JUNC.split(','))
    for q in range(N):
        x, y = EE[False, False][k1][q], EE[True, True][k2][q]
        if x is False or y is False: continue
        c = [l for l in (NOT(x), NOT(y)) if l is not False]
        cl.append([l for l in c if l is not True] if True not in c else None)
    cl = [c for c in cl if c is not None]
    print(f'junction constraint: no point ends a {k1}-cup and starts a {k2}-cap', flush=True)
    if os.environ.get('JCARD') == '1':        # ends of k1-cups contain no k2-cap; starts of k2-caps contain no k1-cup
        b1, b2 = g(A_, k2), g(k1, B_)
        if b1 is not None and b1 < N: atmost(EE[False, False][k1], b1)
        if b2 is not None and b2 < N: atmost(EE[True, True][k2], b2)
        print(f'junction cards: |ends of {k1}-cups| <= {b1}, |starts of {k2}-caps| <= {b2}', flush=True)
    if os.environ.get('L41') == '1':          # Schroeder lemma 4.1 (combinatorial): an endpoint of an (a-1)-cup starts
        top = EE[False, False][A_ - 1]          # no 3-cap; hence these endpoints form a cup, so there are at most a-1 of them
        for q in range(N):
            x, y = top[q], EE[True, True][3][q]
            if x is False or y is False: continue
            cl.append([l for l in (NOT(x), NOT(y)) if not isinstance(l, bool)])
        atmost(top, A_ - 1)
        print(f'lemma 4.1: ends of {A_ - 1}-cups start no 3-cap, at most {A_ - 1} of them', flush=True)
# ---- env P54=1 (only a = b = 6): Schroeder lemma 5.4 (i)-(iii), Lean-certified for PLANAR sets (real-point use only) ----
def lit_of(x):
    if isinstance(x, bool):
        v = new(); cl.append([v] if x else [-v]); return v
    return x
def counter(lits, k):                              # s[j, c] is forced true when at least c of lits[0..j] are true
    s_ = {}
    for j, x in enumerate(lits):
        for c in range(1, k + 1):
            s_[j, c] = new()
            if c == 1: cl.append([-x, s_[j, 1]])
            if j:
                cl.append([-s_[j - 1, c], s_[j, c]])
                if c > 1: cl.append([-x, -s_[j - 1, c - 1], s_[j, c]])
    return s_
if os.environ.get('P54') == '1':
    assert A_ == 6 and B_ == 6
    ce, cs, ke = EE[False, False][5], EE[False, True][5], EE[True, False][5]
    atmost([AND(ce[q], cs[q]) for q in range(N)], 13)                                   # (i) through-cup points
    N0 = [lit_of(AND(NOT(ce[q]), NOT(ke[q]))) for q in range(N)]                         # ending neither 5-chain
    N2 = [lit_of(AND(ce[q], ke[q])) for q in range(N)]                                   # ending both
    z = new()
    for lits, guard in ((N0, -z), (N2, z)):                                              # (iii) min(|N0|,|N2|) <= 16
        s_ = counter(lits, 17)
        cl.append([-guard, -s_[N - 1, 17]])
    s_ = counter(N0, 19)                                                                 # (ii) N0 has no 5-cup/5-cap;
    for q in range(1, N):                                                                # its prefix ending at a 5-cup
        x = cs[q]                                                                        # starter has <= 19 points
        if x is False: continue
        c = [-N0[q], -s_[q - 1, 19]] + ([] if x is True else [-x])
        cl.append(c)
    print('lemma 5.4 (i)-(iii) added', flush=True)
# ---- state injectivity ----
I, J = A_ - 2, B_ - 2                              # cup values 2..a-1 -> rows 1..I, cap values 2..b-1 -> cols 1..J
D = {}
for q in range(N):
    for i in range(1, I + 1):
        for j in range(1, J + 1):
            terms = []
            for p in range(q):
                x, y = CH[False][i + 1, p, q], CH[True][j + 1, p, q]
                t = AND(x, y)
                if t is True: terms = True; break
                if t is not False: terms.append(t)
            if terms is True: D[q, i, j] = True; continue
            if not terms: D[q, i, j] = False; continue
            d = new(); D[q, i, j] = d; cl.append([-d] + terms)
            for t in terms: cl.append([d, -t])
def downsets(I, J):                                # non-increasing row lengths h_1 >= ... >= h_I, 0 <= h <= J
    def rec(i, mx):
        if i == I: yield (); return
        for h in range(mx, -1, -1):
            for rest in rec(i + 1, h): yield (h,) + rest
    return list(rec(0, J))
ST = downsets(I, J)
def lit(q, i, j, val):
    d = D[q, i, j]
    if isinstance(d, bool): return None if d == val else False
    return d if val else -d
XS = {s_: [] for s_ in ST}; XQ = {}
for q in range(N):
    for s_ in ST:
        conds = []; ok = True
        for i in range(1, I + 1):                  # corner cells inside and minimal cells outside determine the down-set
            h = s_[i - 1]
            if h >= 1 and (i == I or s_[i] < h): conds.append((i, h, True))
            if h < J and (i == 1 or s_[i - 2] > h): conds.append((i, h + 1, False))
        ls = []
        for i, j, val in conds:
            l = lit(q, i, j, val)
            if l is False: ok = False; break
            if l is not None: ls.append(l)
        if not ok: continue
        if not ls: XS[s_].append(True); XQ[q, s_] = True; continue
        x = new(); XS[s_].append(x); XQ[q, s_] = x
        for l in ls: cl.append([-x, l])
        cl.append([x] + [-l for l in ls])
for s_ in ST: atmost(XS[s_], 1); ncons += 1
# ---- env CHRON=1: Schroeder lemma 5.1 at the state level. For p < q the label d(p,q) lies in F(q) \ F(p), so F(q) is never
#      a subset of F(p): an earlier point cannot own a state containing the state of a later point. Also: every point owns
#      exactly one state (redundant at-least-one clause).
if os.environ.get('CHRON') == '1':
    sub = [(a_, b_) for a_ in ST for b_ in ST if all(x <= y for x, y in zip(b_, a_))]   # S_b subset of S_a (or equal)
    nch = 0
    for q in range(N):
        lits = [XQ[q, s_] for s_ in ST if (q, s_) in XQ]
        if True not in lits: cl.append([l for l in lits if l is not False])
    for p_, q in itertools.combinations(range(N), 2):
        for a_, b_ in sub:
            x, y = XQ.get((p_, a_), False), XQ.get((q, b_), False)
            if x is False or y is False: continue
            c = [l for l in (NOT(x), NOT(y)) if not isinstance(l, bool)]
            cl.append(c); nch += 1
    print(f'chronology clauses: {nch}', flush=True)
# ---- env DIFF=1: Schroeder lemma 5.1 explicitly: for u < v the exact pair label d(u,v) is NOT in state(u) ----
if os.environ.get('DIFF') == '1':
    nd = 0
    for u, v in itertools.combinations(range(N), 2):
        for i in range(1, I + 1):
            for j in range(1, J + 1):
                du = D[u, i, j]
                if du is False: continue
                lits = []; ok = True
                for x, want in ((CH[False].get((i + 1, u, v)), True), (CH[False].get((i + 2, u, v), False), False),
                                (CH[True].get((j + 1, u, v)), True), (CH[True].get((j + 2, u, v), False), False)):
                    if isinstance(x, bool):
                        if x != want: ok = False; break
                        continue
                    lits.append(-x if want else x)
                if not ok: continue
                if du is True: cl.append(lits)
                else: cl.append(lits + [-du])
                nd += 1
    print(f'difference clauses: {nd}', flush=True)
print(f'states: {len(ST)} down-sets of {I}x{J}, N={N}', flush=True)
f = f'../fbound/fb3_{A_}_{B_}_{N}_{os.getpid()}.cnf'
cl = [c for c in cl if c is not None]
open(f, 'w').write(f'p cnf {nv} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
if os.environ.get('DUMP'):                         # write the CNF + o-variable map and stop (for cube-and-conquer)
    import json
    os.replace(f, os.environ['DUMP'])
    json.dump({f'{x},{y},{z}': V[('o', x, y, z)] for x, y, z in itertools.combinations(range(N), 3)},
              open(os.environ['DUMP'] + '.omap.json', 'w'))
    json.dump({'ST': [list(x) for x in ST], 'XQ': [[q_, list(s_), (v if v is not True else 0)] for (q_, s_), v in XQ.items()]},
              open(os.environ['DUMP'] + '.xq.json', 'w'))
    print('dumped', os.environ['DUMP'], nv, len(cl), flush=True); sys.exit(0)
t = time.time()
try:
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).returncode
    res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
except subprocess.TimeoutExpired: res = 'TIMEOUT'
os.remove(f)
line = f'[states{"" if not NOCARD else ",nocard"}{",junc" + JUNC if JUNC else ""}{",diff" if os.environ.get('DIFF') == '1' else ""}{",L41" if os.environ.get('L41') == '1' else ""}{",jcard" if os.environ.get('JCARD') == '1' else ""}{",P54" if os.environ.get('P54') == '1' else ""}{",chron" if os.environ.get('CHRON') == '1' else ""}] F({A_},{B_}) at N={N}: {res} ({time.time() - t:.0f}s, {nv} vars {len(cl)} cls, {ncons} card cons, extra {EXTRA})'
print(line, flush=True); open('../fbound/results.txt', 'a').write(line + '\n')
