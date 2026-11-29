# Complete abstract search for a D'(n) (or D(n)) counterexample of the form S = A (+)_00 B:
#   A: NA points, no (cA+1)-cup, no n-gon;  B: NB points, no (cB+1)-cup, no n-gon;  cA + cB <= n-1  =>  S has no n-gon
#   (with rule 00 cups concatenate, crossing caps have 2 points, crossing convex polygons are cups).
# CEGAR: outer SAT over (A, B), inner SAT finds a D'(n) partition of S, its blocking clause uses S-chains.
# usage: python comp2.py n NA cA NB cB [mode=dprime|d] [multi]      workdir ../gdpart/comp2_...
import sys, os, itertools, subprocess, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
n, NA, cA, NB, cB = map(int, sys.argv[1:6]); MODE = sys.argv[6] if len(sys.argv) > 6 else 'dprime'
MULTI = int(sys.argv[7]) if len(sys.argv) > 7 else 4; N = NA + NB; K_ = n - 1
RULE = sys.argv[8] if len(sys.argv) > 8 else '00'   # '00': A cup<=cA, B cup<=cB;  '10': A CAP<=cA (A deep below B), B cup<=cB
assert cA + cB <= n - 1   # crossing polygons: 00 -> cupA+cupB, 10 -> capA+cupB
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gdpart', f'comp2_{MODE}_{n}_{NA}_{cA}_{NB}_{cB}' + ('' if RULE == '00' else '_r' + RULE)); os.makedirs(WD, exist_ok=True)
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
nv = 0
def new():
    global nv; nv += 1; return nv
base = []; FALSE = new(); base.append([-FALSE])
O = {}
for lo, M, c, capb in ((0, NA, cA, RULE == '10'), (NA, NB, cB, False)):   # each part: signotope, no n-gon, no (c+1)-cup (or cap)
    P = range(lo, lo + M)
    for t in itertools.combinations(P, 3): O[t] = new()
    C4 = {}
    for q in itertools.combinations(P, 4):
        a, b, cc, d = q; x, y, z, w = O[a, b, cc], O[a, b, d], O[a, cc, d], O[b, cc, d]; k = C4[q] = new()
        for pt in itertools.product((0, 1), repeat=4):
            if pt not in ALLOWED: base.append([-v if s else v for v, s in zip((x, y, z, w), pt)])
        base += [[-k, -x, y], [-k, x, -y], [-k, -z, w], [-k, z, -w]]
        for s1, s2 in itertools.product((0, 1), repeat=2): base.append([-x if s1 else x, -y if s1 else y, -z if s2 else z, -w if s2 else w, k])
    for S in itertools.combinations(P, n): base.append([-C4[q] for q in itertools.combinations(S, 4)])
    for K in itertools.combinations(P, c + 1): base.append([(-O[t] if capb else O[t]) for t in itertools.combinations(K, 3)])
TRUE = new(); base.append([TRUE])
for t in itertools.combinations(range(N), 3):
    if t not in O:                                      # crossing triples: rule
        k = sum(x >= NA for x in t); O[t] = TRUE if RULE[k - 1] == '1' else FALSE
CC = {}
def chainvar(K, cap):
    key = (K, cap)
    if key not in CC:
        v = CC[key] = new(); lits = [O[t] if cap else -O[t] for t in itertools.combinations(K, 3)]
        base.extend([[-v, l] for l in lits]); base.append([v] + [-l for l in lits])
    return CC[key]
def possible(K, cap):                                    # can K be a cup/cap of S at all?
    ka = sum(1 for p in K if p < NA); kb = len(K) - ka
    if ka == 0 or kb == 0 or len(K) <= 2: return True
    if RULE == '00': return (not cap) and ka <= cA and kb <= cB
    return (kb == 1 and ka <= cA) if cap else (ka == 1 and kb <= cB)      # 10: caps = capA + 1 pt, cups = 1 pt + cupB
extra = []
def cadical(cls, nvars, f):
    with open(f, 'w') as fo: fo.write(f'p cnf {nvars} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
    if 'UNSATISFIABLE' in r.stdout: return None
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return val
def forbidden(i, w): return (i + 2, n - i) if w else (n - i, i + 2)
SW = (0, 1) if MODE == 'dprime' else (0,)
def chains(o, cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
def partition(val):
    o = {t: (v == TRUE or (v != FALSE and v in val)) for t, v in O.items()}
    X = lambda p, i: p * K_ + i + 1; W = lambda i: N * K_ + i + 1
    cls = [[X(p, i) for i in range(K_)] for p in range(N)]
    cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(K_), 2)]
    if MODE != 'dprime': cls += [[-W(i)] for i in range(K_)]
    for i in range(K_):
        for w in (0, 1):
            cu, ca = forbidden(i, w); g = [W(i)] if w == 0 else [-W(i)]
            for K in chains(o, False, cu): cls.append(g + [-X(p, i) for p in K])
            for K in chains(o, True, ca): cls.append(g + [-X(p, i) for p in K])
    out = []
    for _ in range(MULTI):
        v = cadical(cls, N * K_ + K_, os.path.join(WD, 'inner.cnf'))
        if v is None: break
        phi = [next(i for i in range(K_) if X(p, i) in v) for p in range(N)]; ws = [int(W(i) in v) for i in range(K_)]
        out.append((phi, ws)); cls.append([-X(p, phi[p]) for p in range(N)] + [(-W(i) if ws[i] else W(i)) for i in range(K_)])
    return out or None
def block(phi, ws):
    lits = []
    for i in range(K_):
        M = [p for p in range(N) if phi[p] == i]; cu, ca = forbidden(i, ws[i])
        lits += [chainvar(K, False) for K in itertools.combinations(M, cu) if possible(K, False)]
        lits += [chainvar(K, True) for K in itertools.combinations(M, ca) if possible(K, True)]
    extra.append(lits)
t0 = time.time(); log = open(os.path.join(WD, 'log.txt'), 'a')
def say(s): print(s, flush=True); log.write(s + '\n'); log.flush()
say(f"{MODE} n={n}: A {NA} pts cup<={cA}, B {NB} pts cup<={cB}, rule 00, N={N}")
PF = os.path.join(WD, 'parts.txt')
if os.path.exists(PF):
    for l in open(PF):
        if l.strip(): a, b = l.split(); block([int(c) for c in a], [int(c) for c in b])
for it in range(10 ** 6):
    val = cadical(base + extra, nv, os.path.join(WD, 'outer.cnf'))
    if val is None: say(f"N={N}: HOLDS for all such compositions (UNSAT after {it} its, {time.time()-t0:.0f}s)"); break
    res = partition(val)
    if res is None:
        o = {t: (v == TRUE or (v != FALSE and v in val)) for t, v in O.items()}
        open(os.path.join(WD, 'ce.txt'), 'w').write(''.join('1' if o[t] else '0' for t in itertools.combinations(range(N), 3)))
        say(f"N={N}: COUNTEREXAMPLE at it {it}, bits saved"); break
    with open(PF, 'a') as fo:
        for phi, ws in res: block(phi, ws); fo.write(''.join(map(str, phi)) + ' ' + ''.join(map(str, ws)) + chr(10))
    if it % 20 == 0: say(f'it {it} vars {nv} clauses {len(base) + len(extra)} {time.time()-t0:.0f}s')
