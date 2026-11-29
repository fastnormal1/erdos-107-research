# Decomposition hypothesis D(n): every x-sorted point set with no convex n-gon splits into classes C_0..C_{n-2}
# where C_i has no (n-i)-cup and no (i+2)-cap.  By the Erdős–Szekeres cup-cap theorem |C_i| <= C(n-2, i), so D(n)
# gives |S| <= 2^(n-2), i.e. the full conjecture.  (cup = all triples o=0, cap = all triples o=1; the hypothesis
# is symmetric under cup<->cap with i -> n-2-i, so the convention does not matter.)
# CEGAR for  ∃ signotope X (no convex n-gon)  ∀ partitions φ  (some class has a forbidden cup/cap):
#   outer cadical finds X defeating all partitions found so far; inner cadical finds a partition for X.
# usage: python dpart.py n N workdir [maxiter] [partitions_per_iter]   (partitions are saved/resumed in workdir/parts.txt)
import sys, os, itertools, subprocess, time
from math import comb
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
n, N, WD = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; MAXIT = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
MULTI = int(sys.argv[5]) if len(sys.argv) > 5 else 1
os.makedirs(WD, exist_ok=True)
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
nv = 0
def new():
    global nv; nv += 1; return nv
O = {t: new() for t in itertools.combinations(range(N), 3)}
C4 = {q: new() for q in itertools.combinations(range(N), 4)}
base = []
for (a, b, c, d), k in C4.items():
    x, y, z, w = O[a, b, c], O[a, b, d], O[a, c, d], O[b, c, d]
    for pt in itertools.product((0, 1), repeat=4):
        if pt not in ALLOWED: base.append([-v if s else v for v, s in zip((x, y, z, w), pt)])
    base += [[-k, -x, y], [-k, x, -y], [-k, -z, w], [-k, z, -w]]
    for s1, s2 in itertools.product((0, 1), repeat=2):
        base.append([-x if s1 else x, -y if s1 else y, -z if s2 else z, -w if s2 else w, k])
for S in itertools.combinations(range(N), n): base.append([-C4[q] for q in itertools.combinations(S, 4)])
CC = {}
def chainvar(K, cap):                    # var <-> K is a cap (all o=1) / cup (all o=0)
    key = (K, cap)
    if key not in CC:
        v = CC[key] = new(); lits = [O[t] if cap else -O[t] for t in itertools.combinations(K, 3)]
        base.extend([[-v, l] for l in lits]); base.append([v] + [-l for l in lits])
    return CC[key]
extra = []
def cadical(cls, nvars, f):
    with open(f, 'w') as fo: fo.write(f'p cnf {nvars} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
    if 'UNSATISFIABLE' in r.stdout: return None
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return val
def forbidden(i): return (n - i, i + 2)      # (cup length, cap length) forbidden in class i
def partition(val):                      # inner SAT: a valid partition of X, or None
    o = {t: (O[t] in val) for t in O}
    X = lambda p, i: p * (n - 1) + i + 1
    cls = [[X(p, i) for i in range(n - 1)] for p in range(N)]
    cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(n - 1), 2)]
    for k in range(2, n + 1):
        for K in itertools.combinations(range(N), k):
            tr = [o[t] for t in itertools.combinations(K, 3)]
            cup, cap = not any(tr), all(tr)
            for i in range(n - 1):
                cu, ca = forbidden(i)
                if (cup and k == cu) or (cap and k == ca): cls.append([-X(p, i) for p in K])
    out = []
    for _ in range(MULTI):
        v = cadical(cls, N * (n - 1), os.path.join(WD, 'inner.cnf'))
        if v is None: break
        phi = [next(i for i in range(n - 1) if X(p, i) in v) for p in range(N)]; out.append(phi)
        cls.append([-X(p, phi[p]) for p in range(N)])
    return out or None
def block(phi):                          # outer: some class of phi contains a forbidden cup/cap
    lits = []
    for i in range(n - 1):
        M = [p for p in range(N) if phi[p] == i]; cu, ca = forbidden(i)
        lits += [chainvar(K, False) for K in itertools.combinations(M, cu)] if cu >= 2 else []
        lits += [chainvar(K, True) for K in itertools.combinations(M, ca)] if ca >= 2 else []
    extra.append(lits)
t0 = time.time(); log = open(os.path.join(WD, f'dlog{n}_{N}.txt'), 'a')
def say(m): print(m, flush=True); log.write(m + '\n'); log.flush()
say(f'D({n}) on N={N}: class bounds {[comb(n - 2, i) for i in range(n - 1)]}, sum {2 ** (n - 2)}')
PF = os.path.join(WD, 'parts.txt')
if os.path.exists(PF):
    old = [l.strip() for l in open(PF) if l.strip()]
    for l in old: block([int(c) for c in l])
    say(f'resumed {len(old)} partitions')
for it in range(MAXIT):
    val = cadical(base + extra, nv, os.path.join(WD, 'outer.cnf'))
    if val is None: say(f'N={N}: UNSAT after {it} partitions -> D({n}) holds for all {N}-point signotopes ({time.time()-t0:.0f}s)'); break
    phis = partition(val)
    if phis is None:
        bits = ''.join('1' if O[t] in val else '0' for t in sorted(O))
        open(os.path.join(WD, f'dce{n}_{N}.txt'), 'w').write(bits)
        say(f'N={N}: COUNTEREXAMPLE to D({n}) at iteration {it}: signotope without valid partition, bits saved'); break
    with open(os.path.join(WD, 'parts.txt'), 'a') as fo:
        for phi in phis: block(phi); fo.write(''.join(map(str, phi)) + chr(10))
    if it % 20 == 0: say(f'it {it} vars {nv} {time.time()-t0:.0f}s')
