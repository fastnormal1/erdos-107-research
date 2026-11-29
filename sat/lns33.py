# Large-neighbourhood probe for a signotope counterexample to ES(n) (n=7: 33 points without a convex 7-gon):
# take an N-point signotope without an n-gon, DROP r of its points, keep the rest fixed, and ask SAT for r+1 NEW
# points (at chosen x-positions) so that the (N+1)-point signotope still has no n-gon.  Unknowns = all triples through
# a new point.  New n-gons = j new points + a convex (n-j)-subset of the kept points, one clause each.
# usage: python lns33.py n bits r trials seed [timeout_s]
import sys, itertools, subprocess, os, time, math, random
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
n, F, r, TRIALS, SEED = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
TO = int(sys.argv[6]) if len(sys.argv) > 6 else 600; random.seed(SEED)
s = open(F).read().strip(); N = 3
while math.comb(N, 3) < len(s): N += 1
o = dict(zip(itertools.combinations(range(N), 3), map(int, s))); M = N + 1
CONV = {}
for q in itertools.combinations(range(N), 4):
    a, b, c, d = q; CONV[q] = o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
def convex_subsets(P, k):              # convex k-subsets of the point list P (old labels, sorted)
    if k <= 3: return list(itertools.combinations(P, k))
    out = []
    def ext(S, j):
        if len(S) == k: out.append(S); return
        for i in range(j, len(P)):
            q = P[i]
            if all(CONV[Q + (q,)] for Q in itertools.combinations(S, 3)): ext(S + (q,), i + 1)
    for t in itertools.combinations(range(len(P)), 3): ext(tuple(P[i] for i in t), t[2] + 1)
    return out
def check(bits, M):                    # independent check: axioms + largest convex subset
    T = list(itertools.combinations(range(M), 3)); oo = dict(zip(T, map(int, bits))); cv = {}
    for q in itertools.combinations(range(M), 4):
        a, b, c, d = q; pt = (oo[a, b, c], oo[a, b, d], oo[a, c, d], oo[b, c, d])
        if pt not in ALLOWED: return f'axiom fails {q}'
        cv[q] = pt[0] == pt[1] and pt[2] == pt[3]
    best = [0]
    def ext(S, j):
        best[0] = max(best[0], len(S))
        for q in range(j, M):
            if all(cv[Q + (q,)] for Q in itertools.combinations(S, 3)): ext(S + (q,), q + 1)
    for t in T: ext(t, t[2] + 1)
    return f'axioms OK, largest convex subset {best[0]}'
log = open(f'../lns33_{n}_{os.path.basename(F)}_{r}_{SEED}.log', 'a')
def say(x): print(x, flush=True); log.write(x + '\n'); log.flush()
say(f'{F}: N={N}, drop {r}, add {r + 1}, {TRIALS} trials, seed {SEED}')
stats = {'U': 0, 'S': 0, 'T': 0}
for tr in range(TRIALS):
    t0 = time.time(); mode = tr % 3
    if mode == 0: drop = sorted(random.sample(range(N), r))                     # random points
    elif mode == 1: st = random.randrange(N - r + 1); drop = list(range(st, st + r))   # consecutive in x-order
    else:                                                                        # a convex-ish cluster: start + nearest by index
        c = random.randrange(N); drop = sorted(sorted(range(N), key=lambda i: (abs(i - c), random.random()))[:r])
    keep = [i for i in range(N) if i not in drop]
    newpos = sorted(random.sample(range(M), r + 1)) if mode == 0 else sorted(set(random.sample(range(M), r + 1)))
    if mode != 0:                                                                # new points near the dropped ones
        lo = max(0, min(drop) - 1); hi = min(M - 1, max(drop) + 2)
        pool = list(range(lo, hi + 1)); newpos = sorted(random.sample(pool, r + 1)) if len(pool) >= r + 1 else newpos
    oldpos = [p for p in range(M) if p not in newpos]; lab = dict(zip(keep, oldpos)); inv = {v: k for k, v in lab.items()}
    NEW = set(newpos); nv = 0; V = {}
    for t in itertools.combinations(range(M), 3):
        if NEW & set(t): nv += 1; V[t] = nv
    def val(t): return V[t] if t in V else bool(o[tuple(inv[x] for x in t)])
    cls = []
    def add(c):
        out = []
        for l, sg in c:
            if isinstance(l, bool):
                if l == sg: return
            else: out.append(l if sg else -l)
        cls.append(out)
    K = {}
    for q in itertools.combinations(range(M), 4):
        if not (NEW & set(q)): continue
        a, b, c_, d = q; x, y, z, w = val((a, b, c_)), val((a, b, d)), val((a, c_, d)), val((b, c_, d))
        for pt in itertools.product((0, 1), repeat=4):
            if pt not in ALLOWED: add([(v, not sg) for v, sg in zip((x, y, z, w), pt)])
        nv += 1; K[q] = nv
        for s1, s2 in itertools.product((0, 1), repeat=2): add([(x, not s1), (y, not s1), (z, not s2), (w, not s2), (K[q], True)])
    ngon = 0
    for j in range(1, min(r + 1, n) + 1):
        if n - j > len(keep): continue
        CS = convex_subsets(keep, n - j)
        for J in itertools.combinations(newpos, j):
            for S in CS:
                Sn = sorted([lab[i] for i in S] + list(J)); ngon += 1
                cls.append([-K[q] for q in itertools.combinations(Sn, 4) if NEW & set(q)])
    cnf = f'lns_{os.getpid()}.cnf'
    open(cnf, 'w').write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    try:
        rr = subprocess.run([CAD, '-q', cnf], capture_output=True, text=True, timeout=TO); out = rr.stdout
    except subprocess.TimeoutExpired: out = 'TIMEOUT'
    os.remove(cnf)
    if 'UNSATISFIABLE' in out: res = 'U'
    elif 'TIMEOUT' in out: res = 'T'
    else:
        res = 'S'; vv = set()
        for line in out.splitlines():
            if line.startswith('v'): vv.update(int(x) for x in line.split()[1:] if int(x) > 0)
        bits = ''.join(str(int(V[t] in vv)) if t in V else str(int(val(t))) for t in itertools.combinations(range(M), 3))
        fo = f'../gdpart/lns33_FOUND_{n}_{M}_{SEED}_{tr}.txt'; open(fo, 'w').write(bits)
        say(f'!!! trial {tr}: SAT -> {fo}; check: {check(bits, M)}')
    stats[res] += 1
    say(f'trial {tr} mode {mode} drop {drop} newpos {newpos}: {res} ({nv} vars, {len(cls)} cls, {ngon} gon cls, {time.time()-t0:.0f}s)  {stats}')
