# Half-deletion hypothesis, case h = 6 (abstract signotopes, orientation col on N ordered points):
#   every N-point configuration with no convex hexagon splits into two parts with no convex pentagon.
# Convex k-gon = k points whose every 4 points a<b<c<d satisfy col abc = col abd and col acd = col bcd.
# CEGAR for  ∃ X hexagon-free  ∀ split  (some part has a convex pentagon):
#   keep a list of splits; ask cadical for X beating all of them; if X has a good split, add it (and more).
# usage: python halfsplit.py N workdir [maxiter]
import sys, os, itertools, subprocess, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
N = int(sys.argv[1]); wd = sys.argv[2]; MAXIT = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
MANY = int(sys.argv[4]) if len(sys.argv) > 4 else 1   # keep going: block each counterexample, collect MANY
found = 0
os.makedirs(wd, exist_ok=True)
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
nv = 0
def new():
    global nv; nv += 1; return nv
O = {t: new() for t in itertools.combinations(range(N), 3)}
Q4 = list(itertools.combinations(range(N), 4)); C4 = {q: new() for q in Q4}
base = []
for a, b, c, d in Q4:
    x, y, z, w = O[a, b, c], O[a, b, d], O[a, c, d], O[b, c, d]
    for pt in itertools.product((0, 1), repeat=4):
        if pt not in ALLOWED:
            base.append([-v if s else v for v, s in zip((x, y, z, w), pt)])
    k = C4[a, b, c, d]
    base += [[-k, -x, y], [-k, x, -y], [-k, -z, w], [-k, z, -w]]
    for s1, s2 in itertools.product((0, 1), repeat=2):
        base.append([-x if s1 else x, -y if s1 else y, -z if s2 else z, -w if s2 else w, k])
for S in itertools.combinations(range(N), 6):
    base.append([-C4[q] for q in itertools.combinations(S, 4)])
P5 = {}
def p5(S):
    if S not in P5:
        v = P5[S] = new()
        for q in itertools.combinations(S, 4): base.append([-v, C4[q]])
    return P5[S]
splits, extra = [], []
def mono(A):
    B = [i for i in range(N) if i not in A]
    return [S for part in (A, B) for S in itertools.combinations(part, 5)]
def solve():
    f = os.path.join(wd, 'x.cnf'); cls = base + extra
    with open(f, 'w') as fo:
        fo.write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
    if 'UNSATISFIABLE' in r.stdout: return None
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return val
def good_splits(val, limit):
    conv = [sum(1 << i for i in S) for S in itertools.combinations(range(N), 5)
            if all(C4[q] in val for q in itertools.combinations(S, 4))]
    full = (1 << N) - 1; out = []
    for k in range(max(1, N - 8), min(8, N - 1) + 1):   # part with point 0 has size k (parts <= 8: f(5) = 9)
        for rest in itertools.combinations(range(1, N), k - 1):
            A = 1 | sum(1 << i for i in rest); B = full ^ A
            if not any(m & A == m or m & B == m for m in conv):
                out.append(A)
                if len(out) >= limit: return out, len(conv)
    return out, len(conv)
t0 = time.time(); log = open(os.path.join(wd, f'log{N}.txt'), 'a')
for it in range(MAXIT):
    val = solve()
    if val is None:
        msg = f'N={N}: UNSAT after {it} iterations, {len(splits)} splits -> hypothesis holds for N={N}'
        print(msg); log.write(msg + '\n'); break
    gs, npent = good_splits(val, 30)
    if not gs:
        orient = ''.join('1' if O[t] in val else '0' for t in sorted(O))
        msg = f'N={N}: COUNTEREXAMPLE at iteration {it}, {npent} convex pentagons, orientations {orient}'
        print(msg, flush=True); log.write(msg + '\n'); log.flush(); found += 1
        open(os.path.join(wd, f'ce{N}_{found}.txt'), 'w').write(orient)
        if found >= MANY: break
        extra.append([-O[t] if O[t] in val else O[t] for t in O]); continue
    for A in gs:
        splits.append(A)
        extra.append([p5(S) for S in mono([i for i in range(N) if A >> i & 1])])
    if it % 10 == 0:
        msg = f'it {it} splits {len(splits)} pentagons {npent} vars {nv} {time.time() - t0:.0f}s'
        print(msg, flush=True); log.write(msg + '\n'); log.flush()
