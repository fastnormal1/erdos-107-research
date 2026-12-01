# Group-MUS for a fixed U/L pattern in the R-Move Lemma (n = 7, G = empty).
# PAT = string of R/L per point (R = U, G = empty), E = indices that must end a 6-cup inside R.
# Hypothesis groups:  gon7 (no convex 7-gon), cap6 (no 6-cap), P:x (x's label agrees with its least-slope neighbour),
# Z:x (x in U does not end a 5-cup in U and start a 4-cap in U, i.e. G = empty at x), F:x (x in R fails: H + x has a
# 6-cup), E:e (e ends a 6-cup in R).  Signotope axioms are hard.  Deletion-based: drop a group if the rest stays UNSAT.
# usage: PAT=RRRRRLLLLLRRRRRLLLLL E=10,11,12,13,14 python rmlmus.py [per_call_seconds]
import sys, os, itertools, subprocess, time
PAT = os.environ['PAT']; N = len(PAT); EP = [int(x) for x in os.environ['E'].split(',')]
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 90
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
V = {}; CL = []; GR = None
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
def new(): return var('aux', len(V))
def add(cl): CL.append((cl, GR))
c = lambda i, j, k: var('c', i, j, k)
R3 = range(N); inR = {x: PAT[x] == 'R' for x in R3}
for t in itertools.combinations(R3, 3): c(*t)
for a, b, cc, d in itertools.combinations(R3, 4):
    s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
    for p, q, r in itertools.combinations(range(4), 3): add([-s[p], s[q], -s[r]]); add([s[p], -s[q], s[r]])
for col, Lm in ((1, 6), (0, 5)):
    for p in R3:
        for j in range(p + 1, N): var('S', col, 2, p, p, j)
        for k in range(3, Lm + 2):
            for i in range(p + 1, N):
                for j in range(i + 1, N):
                    for h in range(p, i):
                        if ('S', col, k - 1, p, h, i) not in V: continue
                        lit = c(h, i, j) if col else -c(h, i, j)
                        if k == Lm + 1: GR = 'gon7' if col else 'cap6'; add([-V['S', col, k - 1, p, h, i], -lit]); GR = None
                        else: add([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
for p in R3:
    for j in range(p + 1, N): add([V['S', 1, 2, p, p, j]]); add([V['S', 0, 2, p, p, j]])
ends = {}
for k_, v_ in list(V.items()):
    if k_[0] == 'S': ends.setdefault((k_[1], k_[2], k_[3], k_[5]), []).append(v_)
GR = 'gon7'
for p in R3:
    for q in range(p + 1, N):
        for lc, ld in ((6, 3), (5, 4), (4, 5)):
            for x in ends.get((1, lc, p, q), []):
                for y in ends.get((0, ld, p, q), []): add([-x, -y])
GR = None
true_ = new(); add([true_])
def AND(*lits):
    t = new(); add([t] + [-l for l in lits])
    for l in lits: add([-t, l])
    return t
def OR(lits):
    t = new(); add([-t] + list(lits))
    for l in lits: add([t, -l])
    return t
def less(x, z, y):
    if z > x and y > x: return c(x, z, y) if z < y else -c(x, y, z)
    if z > x and y < x: return -c(y, x, z)
    if z < x and y > x: return c(z, x, y)
    return -c(y, z, x) if y < z else c(z, y, x)
u = {x: true_ if inR[x] else -true_ for x in R3}
for x in ([] if os.environ.get('NOP') == '1' else R3):   # P:x  least-slope neighbour on the side given by the label
    GR = f'P:{x}'
    W = {z: var('w', x, z) for z in R3 if z != x}
    add(list(W.values()))
    for z1, z2 in itertools.combinations(W, 2): add([-W[z1], -W[z2]])
    for z in W:
        for y in W:
            if y != z: add([-W[z], less(x, z, y)])
        add([-W[z], u[x]] if z > x else [-W[z], -u[x]])
    GR = None
A = {(2, j, l): AND(u[j], u[l]) for j, l in itertools.combinations(R3, 2)}
for k in range(3, 6):
    for j, l in itertools.combinations(R3, 2):
        ts = [AND(A[k - 1, i, j], c(i, j, l)) for i in range(j)]
        A[k, j, l] = AND(u[l], OR(ts)) if ts else AND(u[l], -u[l])
Cs = {(2, i, j): AND(u[i], u[j]) for i, j in itertools.combinations(R3, 2)}
for k in range(3, 5):
    for i, j in itertools.combinations(R3, 2):
        ts = [AND(-c(i, j, l), Cs[k - 1, j, l]) for l in range(j + 1, N)]
        Cs[k, i, j] = AND(u[i], OR(ts)) if ts else AND(u[i], -u[i])
for x in R3:
    if not inR[x]: continue
    e5 = [A[5, j, x] for j in range(x)]; s4 = [Cs[4, x, j] for j in range(x + 1, N)]
    if e5 and s4 and os.environ.get('NOZ') != '1': GR = f'Z:{x}'; add([-OR(e5), -OR(s4)]); GR = None   # NOZ=1: no (Z) groups
r = {x: true_ if inR[x] else -true_ for x in R3}; h = {x: -r[x] for x in R3}
def gchain(name, M, k_len):
    Y = {}
    for a, b in itertools.combinations(R3, 2):
        y = var(name, 2, a, b); add([-y, M(a)]); Y[2, a, b] = y
    for k in range(3, k_len + 1):
        for a, b in itertools.combinations(R3, 2):
            y = var(name, k, a, b); ors = []
            for z in range(a):
                t = new(); ors.append(t); add([-t, Y[k - 1, z, a]]); add([-t, c(z, a, b)])
            add([-y, M(a)]); add([-y] + ors) if ors else add([-y]); Y[k, a, b] = y
    return Y
TYPEB = os.environ.get('TYPEB') == '1'          # failure = x is the first point of a 6-cup into H
ANY = os.environ.get('ANYOUT') == '1'           # with TYPEB: the 6-cup may use any points of S
hh = (lambda y: true_) if ANY else (lambda y: h[y])
for x in (R3 if TYPEB else []):
    if not inR[x]: continue
    F = {}
    for b in range(x + 1, N): F[2, x, b] = hh(b)
    for k in range(3, 7):
        for a in range(x + 1, N):
            for b in range(a + 1, N):
                ts = [AND(F[k - 1, z, a], c(z, a, b)) for z in range(x, a) if (k - 1, z, a) in F]
                if ts: F[k, a, b] = AND(hh(b), OR(ts))
    GR = f'F:{x}'; add([v for (k, a, b), v in F.items() if k == 6]); GR = None
for x in ([] if TYPEB else R3):
    if not inR[x]: continue
    Mx = lambda y, x=x: true_ if y == x else h[y]
    CX = gchain(('rx', x), Mx, 6); wit = []
    for j, l in itertools.combinations(R3, 2):
        t = new(); wit.append(t); add([-t, CX[6, j, l]]); add([-t, Mx(l)])
    GR = f'F:{x}'; add(wit); GR = None
YR = gchain('yr', lambda y: r[y], 6)
for e in EP:
    GR = f'E:{e}'; add([YR[6, j, e] for j in range(e)]); GR = None
groups = sorted({g for _, g in CL if g}, key=lambda g: (['gon7', 'cap6', 'P', 'Z', 'F', 'E'].index(g.split(':')[0]), int(g.split(':')[1]) if ':' in g else 0))
sel = {g: var('sel', g) for g in groups}
nv = len(V)
body = ''.join(' '.join(map(str, cl + ([-sel[g]] if g else []))) + ' 0\n' for cl, g in CL)
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'rmlmus_{os.getpid()}.cnf')
def solve(active):
    with open(TMP, 'w') as f:
        f.write(f'p cnf {nv} {len(CL) + len(groups)}\n'); f.write(body)
        f.write(''.join((f'{sel[g]} 0\n' if g in active else f'-{sel[g]} 0\n') for g in groups))
    try: rc = subprocess.run([CAD, '-q', TMP], capture_output=True, text=True, timeout=LIM).returncode
    except subprocess.TimeoutExpired: rc = -1
    return rc
t0 = time.time(); act = set(groups)
rc = solve(act); print(f'PAT={PAT} E={EP}: all groups -> {rc} ({time.time() - t0:.0f} s)', flush=True)
if rc == 20:
    for g in groups:
        t1 = time.time(); rc = solve(act - {g})
        if rc == 20: act.discard(g)
        print(f'  drop {g}: {"UNSAT -> dropped" if rc == 20 else "SAT -> needed" if rc == 10 else "timeout -> kept"} ({time.time() - t1:.0f} s)', flush=True)
    print('MUS:', sorted(act, key=groups.index), f'({time.time() - t0:.0f} s)')
os.remove(TMP) if os.path.exists(TMP) else None
