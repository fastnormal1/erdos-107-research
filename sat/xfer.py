# Transfer lemma test (joint compatibility in Schroeder's Thm 3.2).  S avoids a 6-cap and a convex heptagon.
# p(x) = neighbour of x on the least-slope line through x;  U = {p(x) > x},  L = {p(x) < x}.
# G = points of U that end a 5-cup inside U and start a 4-cap inside U;  H = L u G (no 6-cup, |H| <= C7);  R = U \ G (D7).
# Claim tested: if e = max R ends a 6-cup inside R, then H u {e} still has no 6-cup.  Then |S| <= C7 + D7 - 1 whenever
# R has >= 5 six-cup endpoints (move e to H; R \ {e} keeps a 4-point transversal), so ES(7) <= 80.
# In S every 6-cup starts in U and ends outside G, and a 6-cup from G ends in R (Lemma 3.1), so the claim fails only by
#   (A) a 6-cup (g, h, h, h, h, e) with g in G, h in H, or  (B) a 6-cup (e, h, h, h, h, l) with h in H, l in L.
# usage: python xfer.py N [seconds] [mode]   mode: AB (default), A, B;  E5=1 also asks R for >= 5 six-cup endpoints
# SAT => counterexample signotope written to xfer_N<N>.txt (bits of sorted triples, 1 = cup) and checked exactly.
import sys, os, itertools, subprocess, time
N = int(sys.argv[1]); LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 280; MODE = sys.argv[3] if len(sys.argv) > 3 else 'AB'
E5 = os.environ.get('E5') == '1'
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
V = {}; cl = []
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
def new(): return var('aux', len(V))
c = lambda i, j, k: var('c', i, j, k)
R3 = range(N)
# signotope axioms
for a, b, cc, d in itertools.combinations(R3, 4):
    s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
    for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
# no 7-cup, no 6-cap, no heptagon (cup+cap with common endpoints, 6+3, 5+4, 4+5 vertices): forward chain vars
for col, Lm in ((1, 6), (0, 5)):
    for p in R3:
        for j in range(p + 1, N): var('S', col, 2, p, p, j)
        for k in range(3, Lm + 2):
            for i in range(p + 1, N):
                for j in range(i + 1, N):
                    for h in range(p, i):
                        if ('S', col, k - 1, p, h, i) not in V: continue
                        lit = c(h, i, j) if col else -c(h, i, j)
                        if k == Lm + 1: cl.append([-V['S', col, k - 1, p, h, i], -lit])
                        else: cl.append([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
for p in R3:
    for j in range(p + 1, N): cl.append([V['S', 1, 2, p, p, j]]); cl.append([V['S', 0, 2, p, p, j]])
ends = {}
for k_, v_ in list(V.items()):
    if k_[0] == 'S': ends.setdefault((k_[1], k_[2], k_[3], k_[5]), []).append(v_)
for p in R3:
    for q in range(p + 1, N):
        for lc, ld in ((6, 3), (5, 4), (4, 5)):
            for x in ends.get((1, lc, p, q), []):
                for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
# slope order at x:  less(x, z, y) = slope of line xz < slope of line xy
def less(x, z, y):
    if z > x and y > x: return c(x, z, y) if z < y else -c(x, y, z)
    if z > x and y < x: return -c(y, x, z)
    if z < x and y > x: return c(z, x, y)
    return -c(y, z, x) if y < z else c(z, y, x)
u = {x: var('u', x) for x in R3}
for x in R3:
    W = {z: var('w', x, z) for z in R3 if z != x}
    cl.append(list(W.values()))
    for z1, z2 in itertools.combinations(W, 2): cl.append([-W[z1], -W[z2]])
    for z in W:
        for y in W:
            if y != z: cl.append([-W[z], less(x, z, y)])
        cl.append([-W[z], u[x]] if z > x else [-W[z], -u[x]])
    cl.append([-u[x]] + [W[z] for z in W if z > x])
def AND(*lits):
    t = new(); cl.append([t] + [-l for l in lits])
    for l in lits: cl.append([-t, l])
    return t
def OR(lits):
    t = new(); cl.append([-t] + list(lits))
    for l in lits: cl.append([t, -l])
    return t
# exact: A[k][j,l] = some k-cup inside U ends with (j,l);  Cs[k][i,j] = some k-cap inside U starts with (i,j)
A = {(2, j, l): AND(u[j], u[l]) for j, l in itertools.combinations(R3, 2)}
for k in range(3, 6):
    for j, l in itertools.combinations(R3, 2):
        ts = [AND(A[k - 1, i, j], c(i, j, l)) for i in range(j)]
        A[k, j, l] = AND(u[l], OR(ts)) if ts else None
        if A[k, j, l] is None: A[k, j, l] = AND(u[l], -u[l])
Cs = {(2, i, j): AND(u[i], u[j]) for i, j in itertools.combinations(R3, 2)}
for k in range(3, 5):
    for i, j in itertools.combinations(R3, 2):
        ts = [AND(-c(i, j, l), Cs[k - 1, j, l]) for l in range(j + 1, N)]
        Cs[k, i, j] = AND(u[i], OR(ts)) if ts else AND(u[i], -u[i])
g = {}; r = {}
for x in R3:
    e5 = [A[5, j, x] for j in range(x)]; s4 = [Cs[4, x, j] for j in range(x + 1, N)]
    g[x] = AND(u[x], OR(e5), OR(s4)) if e5 and s4 else AND(u[x], -u[x])
    r[x] = AND(u[x], -g[x])
h = {x: -r[x] for x in R3}
# e = max R
m = {x: AND(r[x], *[-r[y] for y in range(x + 1, N)]) if x < N - 1 else r[x] for x in R3}
# existence chains (one direction: variable => witness)
def chain_end(name, first, mid, k_len):          # k-cup ending with (j,l): first point in `first`, interior in `mid`
    Y = {}
    for j, l in itertools.combinations(R3, 2):
        y = var(name, 2, j, l); cl.append([-y, first[j]]); Y[2, j, l] = y
    for k in range(3, k_len + 1):
        for j, l in itertools.combinations(R3, 2):
            y = var(name, k, j, l); ors = []
            for i in range(j):
                t = new(); ors.append(t); cl.append([-t, Y[k - 1, i, j]]); cl.append([-t, c(i, j, l)])
            cl.append([-y, mid[j]]); cl.append([-y] + ors) if ors else cl.append([-y]); Y[k, j, l] = y
    return Y
true_ = new(); cl.append([true_])
YR = chain_end('YR', r, r, 6)                     # 6-cup inside R (last point checked separately)
YA = chain_end('YA', g, h, 6)                     # case A: first in G, interior in H
# case B: k-cup starting with (i,j), points after i in H, last point in L
Bv = {}
for i, j in itertools.combinations(R3, 2):
    y = var('YB', 2, i, j); cl.append([-y, -u[j]]); Bv[2, i, j] = y
for k in range(3, 7):
    for i, j in itertools.combinations(R3, 2):
        y = var('YB', k, i, j); ors = []
        for l in range(j + 1, N):
            t = new(); ors.append(t); cl.append([-t, Bv[k - 1, j, l]]); cl.append([-t, c(i, j, l)])
        cl.append([-y, h[j]]); cl.append([-y] + ors) if ors else cl.append([-y]); Bv[k, i, j] = y
pick = []
for x in R3:
    endR = [YR[6, j, x] for j in range(x)]
    fa = [YA[6, j, x] for j in range(x)] if 'A' in MODE else []
    fb = [Bv[6, x, j] for j in range(x + 1, N)] if 'B' in MODE else []
    if not endR or not (fa or fb): continue
    t = new(); pick.append(t)
    cl.append([-t, m[x]]); cl.append([-t] + endR); cl.append([-t] + fa + fb)

ALL = os.environ.get('ALL') == '1'
if ALL:
    ER = {(2, j, l): AND(r[j], r[l]) for j, l in itertools.combinations(R3, 2)}
    for k in range(3, 7):
        for j, l in itertools.combinations(R3, 2):
            ts = [AND(ER[k - 1, i, j], c(i, j, l)) for i in range(j)]
            ER[k, j, l] = AND(r[l], OR(ts)) if ts else AND(r[l], -r[l])
    endx = {x: OR([ER[6, j, x] for j in range(x)]) if x >= 5 else AND(true_, -true_) for x in R3}
    for x in R3:
        fa = [YA[6, j, x] for j in range(x)]; fb = [Bv[6, x, j] for j in range(x + 1, N)]
        cl.append([-endx[x]] + fa + fb)
    from etvhit import atmost
    ev = [endx[x] for x in R3]
    c2, nv2 = atmost([-t for t in ev], len(ev) - 5, len(V)); cl += c2
    for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
    if os.environ.get('E6') != '1':
        c2, nv2 = atmost(ev, 5, len(V)); cl += c2
        for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
    pick = [true_]
def gchain(name, M, col, k_len, anchor):   # existential k-chains, points satisfy M except the free end
    Y = {}
    for a, b in itertools.combinations(R3, 2):
        y = var(name, 2, a, b); cl.append([-y, M(a) if anchor == 'end' else M(b)]); Y[2, a, b] = y
    for k in range(3, k_len + 1):
        for a, b in itertools.combinations(R3, 2):
            y = var(name, k, a, b); ors = []
            rng = range(a) if anchor == 'end' else range(b + 1, N)
            for z in rng:
                t = new(); ors.append(t)
                if anchor == 'end':
                    cl.append([-t, Y[k - 1, z, a]]); lit = c(z, a, b)
                else:
                    cl.append([-t, Y[k - 1, b, z]]); lit = c(a, b, z)
                cl.append([-t, lit if col else -lit])
            cl.append([-y, M(a) if anchor == 'end' else M(b)]); cl.append([-y] + ors) if ors else cl.append([-y]); Y[k, a, b] = y
    return Y
ALLR = os.environ.get('ALLR') == '1'
if ALLR:   # strengthened transfer: EVERY point of R fails (H + x has a 6-cup), and |R| >= RMIN
    if os.environ.get('RSIDE') in ('E', 'Epred', 'roles'):   # only the six-cup endpoints of R (and the R point before min E) must fail
        ER = {(2, j, l): AND(r[j], r[l]) for j, l in itertools.combinations(R3, 2)}
        for k in range(3, 7):
            for j, l in itertools.combinations(R3, 2):
                ts = [AND(ER[k - 1, i, j], c(i, j, l)) for i in range(j)]
                ER[k, j, l] = AND(r[l], OR(ts)) if ts else AND(r[l], -r[l])
        endE = {x: OR([ER[6, j, x] for j in range(x)]) if x >= 5 else -true_ for x in R3}
        if os.environ.get('RSIDE') == 'roles':   # RROLES = comma list of pred, e1..e6, emax: only these must fail
            minE = {x: AND(endE[x], *[-endE[y] for y in range(x)]) for x in R3}
            roles = os.environ['RROLES'].split(',')
            sel = {x: [] for x in R3}
            if 'pred' in roles:
                for x in R3: sel[x].append(AND(r[x], OR([AND(minE[y], *[-r[z] for z in range(x + 1, y)]) for y in range(x + 1, N)] or [-true_])))
            if 'emax' in roles:
                for x in R3: sel[x].append(AND(endE[x], *[-endE[y] for y in range(x + 1, N)]))
            prev = {0: true_}; cnt = {}
            for x in R3:   # cnt[x][j] = at least j endpoints among points < x
                cnt[x] = dict(prev); cur = {0: true_}
                for j in range(1, x + 2):
                    a = prev.get(j); b = prev.get(j - 1)
                    cur[j] = OR([a] if a is not None else [] + []) if False else OR(([a] if a is not None else []) + [AND(b, endE[x])])
                prev = cur
            for i in range(1, 7):
                if f'e{i}' in roles:
                    for x in R3:
                        lo = cnt[x].get(i - 1, -true_); hi = cnt[x].get(i, -true_)
                        sel[x].append(AND(endE[x], lo, -hi))
            endE = {x: OR(sel[x] or [-true_]) for x in R3}
        if os.environ.get('RSIDE') == 'Epred':
            minE = {x: AND(endE[x], *[-endE[y] for y in range(x)]) for x in R3}
            pred = {x: AND(r[x], OR([AND(minE[y], *[-r[z] for z in range(x + 1, y)]) for y in range(x + 1, N)] or [-true_])) for x in R3}
            endE = {x: OR([endE[x], pred[x]]) for x in R3}
    for x in R3:
        fa = [YA[6, j, x] for j in range(x)]; fb = [Bv[6, x, j] for j in range(x + 1, N)]
        RS = os.environ.get('RSIDE', 'all')
        if RS == 'first' and x != 0: continue
        if os.environ.get('RSET') and x not in [int(z) for z in os.environ['RSET'].split(',')]: continue
        if os.environ.get('RGEN') == '1':   # general failure: some 6-cup inside H + x (H itself has none)
            Mx = lambda y, x=x: true_ if y == x else h[y]
            CX = gchain(('rx', x), Mx, 1, 6, 'end'); fa = []; fb = []
            for j, l in itertools.combinations(R3, 2):
                t = new(); fa.append(t); cl.append([-t, CX[6, j, l]]); cl.append([-t, Mx(l)])
        cl.append(([-m[x]] if RS == 'max' else [-endE[x]] if RS in ('E', 'Epred', 'roles') else [-r[x]]) + fa + fb + ([var('ex', x)] if os.environ.get('EXC') else []))
    from etvhit import atmost
    rv = [r[x] for x in R3]
    c2, nv2 = atmost([-t for t in rv], len(rv) - int(os.environ.get('RMIN', '1')), len(V)); cl += c2
    for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
    pick = [true_]
if os.environ.get('BOTH') == '1':   # also every h in H fails to move to R: R + h has a 5-cap or a junction point
    def gchain(name, M, col, k_len, anchor):   # existential k-chains, points satisfy M except the free end
        Y = {}
        for a, b in itertools.combinations(R3, 2):
            y = var(name, 2, a, b); cl.append([-y, M(a) if anchor == 'end' else M(b)]); Y[2, a, b] = y
        for k in range(3, k_len + 1):
            for a, b in itertools.combinations(R3, 2):
                y = var(name, k, a, b); ors = []
                rng = range(a) if anchor == 'end' else range(b + 1, N)
                for z in rng:
                    t = new(); ors.append(t)
                    if anchor == 'end':
                        cl.append([-t, Y[k - 1, z, a]]); lit = c(z, a, b)
                    else:
                        cl.append([-t, Y[k - 1, b, z]]); lit = c(a, b, z)
                    cl.append([-t, lit if col else -lit])
                cl.append([-y, M(a) if anchor == 'end' else M(b)]); cl.append([-y] + ors) if ors else cl.append([-y]); Y[k, a, b] = y
        return Y
    HS = os.environ.get('HSET', 'all')
    for h0 in (R3 if HS == 'all' else [N - 1 if x == 'last' else int(x) for x in HS.split(',')]):
        M = lambda y, h0=h0: true_ if y == h0 else r[y]
        CP = gchain(('cp', h0), M, 0, 5, 'end'); CU = gchain(('cu', h0), M, 1, 5, 'end'); CS = gchain(('cs', h0), M, 0, 4, 'start')
        wit = []
        for j, l in itertools.combinations(R3, 2):
            if (5, j, l) in CP: t = new(); wit.append(t); cl.append([-t, CP[5, j, l]]); cl.append([-t, M(l)])
        for v in R3:
            e5 = [CU[5, j, v] for j in range(v)]; s4 = [CS[4, v, l] for l in range(v + 1, N)]
            if e5 and s4:
                t = new(); wit.append(t); cl.append([-t, M(v)]); cl.append([-t] + e5); cl.append([-t] + s4)
        cl.append([u[h0] if os.environ.get('HKIND') == 'L' else r[h0]] + wit + ([var('ex', h0)] if os.environ.get('EXC') else []))
    if os.environ.get('HMIN'):
        from etvhit import atmost
        hv = [r[x] for x in R3]
        c2, nv2 = atmost(hv, len(hv) - int(os.environ['HMIN']), len(V)); cl += c2
        for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
if os.environ.get('EXC'):   # at most EXC exceptions (points allowed to move)
    from etvhit import atmost
    exv = [var('ex', x) for x in R3]
    c2, nv2 = atmost(exv, int(os.environ['EXC']), len(V)); cl += c2
    for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
if os.environ.get('GZERO') == '1':
    for x in R3: cl.append([-g[x]])
if os.environ.get('MAXR'): cl.append([m[int(os.environ['MAXR'])]])   # cube: position of max R
for it in filter(None, os.environ.get('GFIX', '').split(',')):   # cube: point:1 = in G, point:0 = not in G
    a, b = it.split(':'); cl.append([g[int(a)] if b == '1' else -g[int(a)]])
for it in filter(None, os.environ.get('UFIX', '').split(',')):   # cube: point:1 = in U, point:0 = in L
    a, b = it.split(':'); cl.append([u[int(a)] if b == '1' else -u[int(a)]])
if os.environ.get('NOPICK') != '1': cl.append(pick)   # NOPICK=1: any valid S (no failure asked)
if E5:   # R has >= 5 six-cup endpoints: endpoint vars q_x => x in R and some 6-cup inside R ends at x
    q = []
    for x in R3:
        endR = [YR[6, j, x] for j in range(x)]
        if endR: t = new(); q.append(t); cl.append([-t, r[x]]); cl.append([-t] + endR)
    from etvhit import atmost
    c2, nv2 = atmost([-t for t in q], len(q) - int(os.environ.get('E5K', '5')), len(V)); cl += c2
    for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
XF = os.environ.get('EXTRA')
if XF and os.path.exists(XF):
    for line in open(XF):
        it = line.split()
        if it: cl.append([(-1 if v == '1' else 1) * c(*map(int, t.split(','))) for t, v in (z.split(':') for z in it)])
nv = len(V)
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'xfer_{os.getpid()}.cnf')
with open(TMP, 'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n'); f.write(''.join(' '.join(map(str, cc)) + ' 0\n' for cc in cl))
t0 = time.time()
try:
    p = subprocess.run([CAD, '-q'] + os.environ.get('CADOPT', '').split() + [TMP], capture_output=True, text=True, timeout=LIM); rc = p.returncode
except subprocess.TimeoutExpired:
    p = None; rc = -1
os.remove(TMP)
res = {10: 'SAT', 20: 'UNSAT'}.get(rc, f'UNKNOWN (exit {rc}, limit {LIM}s)')
print(f'N={N} mode={MODE} E5={int(E5)}: {res} ({time.time() - t0:.0f} s, {nv} vars, {len(cl)} clauses)', flush=True)
if rc == 10:
    val = set()
    for line in p.stdout.splitlines():
        if line.startswith('v '): val.update(int(x) for x in line[2:].split())
    bits = ' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(R3, 3))
    open(os.environ.get('OUT', f'xfer_N{N}.txt'), 'w').write(bits + '\n')
    print('written', f'xfer_N{N}.txt; U =', [x for x in R3 if u[x] in val], 'G =', [x for x in R3 if g[x] in val])
