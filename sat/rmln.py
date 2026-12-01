# R-Move Lemma for general n (Schroeder's partition with n in place of 7).
# S: signotope on N points with no (n-1)-cap and no convex n-gon.  p(x) = least-slope neighbour, U = {p(x) > x},
# G = points of U ending an (n-2)-cup in U and starting an (n-3)-cap in U, H = L u G, R = U \ G.
# Asks for S in which EVERY x in R fails (H + x has an (n-1)-cup) while R has >= K endpoints of (n-1)-cups inside R.
# UNSAT = the n-analogue of RML holds at this N and K.   GZERO=1 forces G = empty.
# usage: python rmln.py n N K [seconds]
import sys, os, itertools, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from etvhit import atmost
n, N, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); LIM = int(sys.argv[4]) if len(sys.argv) > 4 else 280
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
LIMS = {1: n - 1, 0: n - 1 if os.environ.get('NOCAP6') == '1' else n - 2}   # longest allowed cup / cap in S (NOCAP6: allow (n-1)-caps)
DROP = os.environ.get('DROP', '').split(',')     # DROP=cup7,cap7,63,54,45: omit these kinds of convex 7-gon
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
                            if ('cup7' if col else 'cap7') not in DROP: cl.append([-V['S', col, k - 1, p, h, i], -lit])
                        else: cl.append([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
for p in R3:
    for j in range(p + 1, N): cl.append([V['S', 1, 2, p, p, j]]); cl.append([V['S', 0, 2, p, p, j]])
ends = {}
for k_, v_ in list(V.items()):
    if k_[0] == 'S': ends.setdefault((k_[1], k_[2], k_[3], k_[5]), []).append(v_)
for p in R3:                                     # convex n-gon = lc-cup + ld-cap on the same two ends
    for q in range(p + 1, N):
        for lc in range(3, n):
            ld = n + 2 - lc
            if not (3 <= ld <= LIMS[0]) or f'{lc}{ld}' in DROP: continue   # NOCAP6: (n-1)-caps allowed, so the (3, n-1) polygon must be forbidden too
            for x in ends.get((1, lc, p, q), []):
                for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
true_ = new(); cl.append([true_])
def AND(*lits):
    t = new(); cl.append([t] + [-l for l in lits])
    for l in lits: cl.append([-t, l])
    return t
def OR(lits):
    t = new(); cl.append([-t] + list(lits))
    for l in lits: cl.append([t, -l])
    return t
def less(x, z, y):
    if z > x and y > x: return c(x, z, y) if z < y else -c(x, y, z)
    if z > x and y < x: return -c(y, x, z)
    if z < x and y > x: return c(z, x, y)
    return -c(y, z, x) if y < z else c(z, y, x)
u = {x: var('u', x) for x in R3}
PURE = os.environ.get('PURE') == '1'      # PURE=1: no least-slope geometry; U = R arbitrary, H = rest has no (n-1)-cup
for x in ([] if PURE else R3):
    W = {z: var('w', x, z) for z in R3 if z != x}
    cl.append(list(W.values()))
    for z1, z2 in itertools.combinations(W, 2): cl.append([-W[z1], -W[z2]])
    for z in W:
        for y in W:
            if y != z: cl.append([-W[z], less(x, z, y)])
        cl.append([-W[z], u[x]] if z > x else [-W[z], -u[x]])
A = {(2, j, l): AND(u[j], u[l]) for j, l in itertools.combinations(R3, 2)}
for k in range(3, n - 1):                        # cups inside U ending at l, up to length n-2
    for j, l in itertools.combinations(R3, 2):
        ts = [AND(A[k - 1, i, j], c(i, j, l)) for i in range(j)]
        A[k, j, l] = AND(u[l], OR(ts)) if ts else AND(u[l], -u[l])
Cs = {(2, i, j): AND(u[i], u[j]) for i, j in itertools.combinations(R3, 2)}
for k in range(3, n - 2):                        # caps inside U starting at i, up to length n-3
    for i, j in itertools.combinations(R3, 2):
        ts = [AND(-c(i, j, l), Cs[k - 1, j, l]) for l in range(j + 1, N)]
        Cs[k, i, j] = AND(u[i], OR(ts)) if ts else AND(u[i], -u[i])
g = {}; r = {}
for x in R3:
    e5 = [A[n - 2, j, x] for j in range(x)]; s4 = [Cs[n - 3, x, j] for j in range(x + 1, N)]
    g[x] = AND(u[x], OR(e5), OR(s4)) if e5 and s4 else AND(u[x], -u[x])
    GEN = os.environ.get('GEN') == '1'           # GEN=1 (with PURE): G = junction points of U, R = U \ G, failures of type A or B
    if os.environ.get('GZERO') == '1' or (PURE and not GEN and os.environ.get('NOZ') != '1'): cl.append([-g[x]])
    r[x] = u[x] if (PURE and not GEN) else AND(u[x], -g[x])
h = {x: -r[x] for x in R3}
def gchain(name, M, k_len, col=1):               # cups (caps if col = 0) ending at b whose points all satisfy M
    Y = {}
    for a, b in itertools.combinations(R3, 2):
        y = var(name, 2, a, b); cl.append([-y, M(a)]); Y[2, a, b] = y
    for k in range(3, k_len + 1):
        for a, b in itertools.combinations(R3, 2):
            y = var(name, k, a, b); ors = []
            for z in range(a):
                t = new(); ors.append(t); cl.append([-t, Y[k - 1, z, a]]); cl.append([-t, c(z, a, b) if col else -c(z, a, b)])
            cl.append([-y, M(a)]); cl.append([-y] + ors) if ors else cl.append([-y]); Y[k, a, b] = y
    return Y
if PURE:                                         # H has no (n-1)-cup (unless NOH=1); CAP=1: R has no (n-2)-cap
    YH = gchain('hh', lambda y: h[y], n - 1)
    for j, l in itertools.combinations(R3, 2):
        if os.environ.get('NOH') != '1': cl.append([-YH[n - 1, j, l], -h[l]])
    if os.environ.get('CAP') == '1':
        YC = gchain('rc', lambda y: r[y], n - 2, 0)
        for j, l in itertools.combinations(R3, 2): cl.append([-YC[n - 2, j, l], -r[l]])
FW = {}; TQ = {}
TYPEB = os.environ.get('TYPEB') == '1'          # TYPEB=1: x must be the FIRST point of its (n-1)-cup into H
for x in (R3 if TYPEB else []):
    F = {}
    HO = (lambda y: true_) if os.environ.get('ANYOUT') == '1' else (lambda y: h[y])   # ANYOUT=1: out-cup may use R points
    for b in range(x + 1, N): F[2, x, b] = AND(HO(b))
    for k in range(3, n):
        for a in range(x + 1, N):
            for b in range(a + 1, N):
                ts = [AND(F[k - 1, z, a], c(z, a, b)) for z in range(x, a) if (k - 1, z, a) in F]
                if ts: F[k, a, b] = AND(HO(b), OR(ts))
    wA = []
    if GEN:                                      # type A: (g, h, ..., h, x) with g in G
        T = {}
        for a in range(x):
            for b in range(a + 1, x + 1): T[2, a, b] = g[a]
        for k in range(3, n):
            for a in range(x):
                for b in range(a + 1, x + 1):
                    if k == n - 1 and b != x: continue
                    ts = [AND(T[k - 1, z, a], c(z, a, b)) for z in range(a) if (k - 1, z, a) in T]
                    if ts: T[k, a, b] = AND(h[a], OR(ts))
        wA = [v for (k, a, b), v in T.items() if k == n - 1 and b == x]
    lead = var('ex', x) if os.environ.get('BE') == '1' else r[x]   # BE=1: only endpoints of (n-1)-cups in R must fail
    if os.environ.get('BAFTER') == '1' or os.environ.get('BROLE') == '1' or os.environ.get('BSET'): FW[x] = [v for (k, a, b), v in F.items() if k == n - 1] + wA   # B only for x >= a counted endpoint
    else: cl.append([-lead] + [v for (k, a, b), v in F.items() if k == n - 1] + wA)
for x in ([] if TYPEB else R3):                  # every x in R fails: H + x has an (n-1)-cup
    Mx = lambda y, x=x: true_ if y == x else h[y]
    CX = gchain(('rx', x), Mx, n - 1); wit = []
    for j, l in itertools.combinations(R3, 2):
        t = new(); wit.append(t); cl.append([-t, CX[n - 1, j, l]]); cl.append([-t, Mx(l)])
    cl.append([-r[x]] + wit)
YR = gchain('yr', lambda y: r[y], n - 1); q = []
for x in R3:
    e_ = [YR[n - 1, j, x] for j in range(x)]
    if e_:
        t = new(); q.append(t); TQ[x] = t; cl.append([-t, r[x]]); cl.append([-t] + e_)
        if os.environ.get('BE') == '1': cl.append([var('ex', x), -t])
        if os.environ.get('D1') == '1':          # Fact 1: counted endpoint x sees every later R-pair as a cup
            for z, w in itertools.combinations(range(x + 1, N), 2): cl.append([-t, -r[z], -r[w], c(x, z, w)])
if os.environ.get('BMIN1') == '1':               # B for every counted endpoint, and for the penultimate point of SOME 6-cup into min E
    BX = {x: OR(w_) for x, w_ in FW.items()}
    for x in FW:
        if x in TQ: cl.append([-TQ[x], BX[x]])
    for e, t in TQ.items():
        alts = [AND(YR[n - 1, x, e], BX[x]) for x in range(e) if x in BX]
        cl.append([-t] + [TQ[e2] for e2 in TQ if e2 < e] + alts)
    FW = {}
for x, w_ in ([] if os.environ.get('BSET') else FW.items()):
    if os.environ.get('BROLE') == '1':           # B only for counted endpoints and penultimate points of 6-cups ending there
        if x in TQ and os.environ.get('NOEB') != '1': cl.append([-TQ[x]] + w_)   # NOEB=1: drop B for endpoints
        for e, t in TQ.items():
            if e <= x: continue
            if os.environ.get('BMIN') == '1':     # only penultimates of 6-cups ending at the least counted endpoint
                cl.append([-YR[n - 1, x, e], -t] + [TQ[e2] for e2 in TQ if e2 < e] + w_)
            else: cl.append([-YR[n - 1, x, e], -t] + w_)
        if os.environ.get('BAFTER') == '1':      # BROLE + BAFTER: also every R point after a counted endpoint
            for e, t in TQ.items():
                if e <= x: cl.append([-r[x], -t] + w_)
        continue
    for e, t in TQ.items():
        if e <= x: cl.append([-r[x], -t] + w_)
if os.environ.get('AFTER'):                      # pivot: >= K counted endpoints at or before the pivot, >= AFTER points of R after it
    m_ = int(os.environ['AFTER']); piv = {p_: new() for p_ in R3}; cl.append(list(piv.values()))
    for p1_, p2_ in itertools.combinations(R3, 2): cl.append([-piv[p1_], -piv[p2_]])
    for e, t in TQ.items(): cl.append([-t] + [piv[p_] for p_ in R3 if p_ >= e])
    sx = [AND(r[x], OR([piv[p_] for p_ in range(x)])) for x in range(1, N)]
    c3, nv3 = atmost([-v for v in sx], len(sx) - m_, len(V)); cl.extend(c3)
    for i in range(len(V) + 1, nv3 + 1): V[('cnt3', i)] = i
if os.environ.get('BSET'):                       # BSET=pen,end,aft,mid,pre (needs AFTER): which roles must satisfy B
    BS = os.environ['BSET'].split(','); sxd = dict(zip(range(1, N), sx))
    for x, w_ in FW.items():
        if 'end' in BS and x in TQ: cl.append([-TQ[x]] + w_)
        if 'aft' in BS and x in sxd: cl.append([-sxd[x]] + w_)
        if 'pen' in BS:
            for e, t in TQ.items():
                if e > x: cl.append([-YR[n - 1, x, e], -t] + w_)
        if 'mid' in BS:
            for e, t in TQ.items():
                if e < x: cl.append([-r[x], -t] + [piv[p_] for p_ in range(x)] + w_)
        if 'pre' in BS:                          # every R point before the last counted endpoint
            for e, t in TQ.items():
                if e > x: cl.append([-r[x], -t] + w_)
if K > 0:
    c2, nv2 = atmost([-t for t in q], len(q) - K, len(V)); cl.extend(c2)
    for i in range(len(V) + 1, nv2 + 1): V[('cnt', i)] = i
nv = len(V)
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'rmln_{os.getpid()}.cnf')
with open(TMP, 'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n'); f.write(''.join(' '.join(map(str, cc)) + ' 0\n' for cc in cl))
t0 = time.time()
try:
    p = subprocess.run([CAD, '-q'] + os.environ.get('CADOPT', '').split() + [TMP], capture_output=True, text=True, timeout=LIM); rc = p.returncode
except subprocess.TimeoutExpired:
    p = None; rc = -1
os.remove(TMP)
res = {10: 'SAT', 20: 'UNSAT'}.get(rc, f'UNKNOWN ({LIM}s)')
line = f'n={n} N={N} K={K} GZERO={os.environ.get("GZERO", "0")} PURE={os.environ.get("PURE", "0")} CAP={os.environ.get("CAP", "0")} TYPEB={os.environ.get("TYPEB", "0")} NOZ={os.environ.get("NOZ", "0")} NOH={os.environ.get("NOH", "0")} NOCAP6={os.environ.get("NOCAP6", "0")} GEN={os.environ.get("GEN", "0")} ANYOUT={os.environ.get("ANYOUT", "0")} BE={os.environ.get("BE", "0")} D1={os.environ.get("D1", "0")} BAFTER={os.environ.get("BAFTER", "0")} BROLE={os.environ.get("BROLE", "0")} BMIN={os.environ.get("BMIN", "0")} BMIN1={os.environ.get("BMIN1", "0")} AFTER={os.environ.get("AFTER", "-")} DROP={os.environ.get("DROP", "-")} BSET={os.environ.get("BSET", "-")}: {res} ({time.time() - t0:.0f} s, {nv} vars)'
if rc == 10:
    val = set()
    for ln in p.stdout.splitlines():
        if ln.startswith('v '): val.update(int(x) for x in ln[2:].split())
    pos = lambda l: (l in val) if l > 0 else (-l not in val)
    line += f'  R={[x for x in R3 if pos(r[x])]} G={[x for x in R3 if pos(g[x])]} E={[x for x, t in zip([x for x in R3 if any(True for j in range(x))], q) if pos(t)]}'
    if os.environ.get('AFTER'): line += f' piv={[p_ for p_ in R3 if pos(piv[p_])]} sx={[x for x, v in zip(range(1, N), sx) if pos(v)]}'
    if os.environ.get('OUT'):
        open(os.environ['OUT'], 'w').write(' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(R3, 3)) + '\n')
print(line, flush=True)
