# Extremal sets for M7(5;6): x-ordered signotopes on N points with no 5-cap, no 6-cup and no convex 7-gon
# (Schroeder: maximum 25).  Enumerates solutions with blocking clauses to see how rigid the 25-point sets are.
# usage: python m756.py N [max_solutions] [seconds_total]   -> count (capped) and a canonical summary per solution
import sys, os, itertools, subprocess, time
N = int(sys.argv[1]); CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 50; TOT = int(sys.argv[3]) if len(sys.argv) > 3 else 240
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
V = {}; cl = []
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
c = lambda i, j, k: var('c', i, j, k)
R3 = range(N)
for t in itertools.combinations(R3, 3): c(*t)
for a, b, cc, d in itertools.combinations(R3, 4):
    s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
    for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
# chains: S[col,k,p,i,j] = some k-chain (cup if col) from p ending with (i, j)
for col, Lm in ((1, 5), (0, 4)):          # longest allowed: 5-cup, 4-cap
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
for p in R3:                               # 5-cup and 4-cap with the same ends = convex 7-gon
    for q in range(p + 1, N):
        for x in ends.get((1, 5, p, q), []):
            for y in ends.get((0, 4, p, q), []): cl.append([-x, -y])
T = list(itertools.combinations(R3, 3))
LAB = os.environ.get('LABELS') == '1'
if LAB:
    def new(): return var('aux', len(V))
    def exact(col, kmax, anchor):
        X = {}
        for i, j in itertools.combinations(R3, 2): X[2, i, j] = None   # always true
        for k in range(3, kmax + 1):
            for i, j in itertools.combinations(R3, 2):
                y = var('X', col, anchor, k, i, j); ws = []
                rng = range(i) if anchor == 'end' else range(j + 1, N)
                for z in rng:
                    prev = X[k - 1, z, i] if anchor == 'end' else X[k - 1, j, z]
                    lit = (c(z, i, j) if anchor == 'end' else c(i, j, z)) * (1 if col else -1)
                    w = new(); ws.append(w)
                    cl.append([-w, lit]); cl.append([-y, *ws] if False else [w, -lit] + ([-prev] if prev else []))
                    if prev: cl.append([-w, prev])
                cl.append([-y] + ws) if ws else cl.append([-y])
                for w in ws: cl.append([y, -w])
                X[k, i, j] = y
        return X
    GE = {}
    for name, col, kmax, anchor in (('ce', 1, 5, 'end'), ('ae', 0, 4, 'end'), ('cs', 1, 5, 'start'), ('as', 0, 4, 'start')):
        X = exact(col, kmax, anchor)
        for p in R3:
            for k in range(3, kmax + 1):
                lits = [X[k, i, p] for i in range(p)] if anchor == 'end' else [X[k, p, j] for j in range(p + 1, N)]
                g = new(); GE[name, p, k] = g
                cl.append([-g] + lits) if lits else cl.append([-g])
                for l in lits: cl.append([g, -l])
nv = len(V)
if os.environ.get('NOMIRROR') == '1':      # break the mirror symmetry x -> -x lexicographically on the first triple
    pass
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'm756_{os.getpid()}.cnf')
sols = []; t0 = time.time(); status = 'complete'
while len(sols) < CAP:
    left = TOT - (time.time() - t0)
    if left < 5: status = 'time'; break
    with open(TMP, 'w') as f:
        f.write(f'p cnf {nv} {len(cl)}\n'); f.write(''.join(' '.join(map(str, x)) + ' 0\n' for x in cl))
    try:
        p = subprocess.run([CAD, '-q', TMP], capture_output=True, text=True, timeout=left)
    except subprocess.TimeoutExpired:
        status = 'time'; break
    if p.returncode == 20: break
    val = set()
    for line in p.stdout.splitlines():
        if line.startswith('v '): val.update(int(x) for x in line[2:].split())
    bits = tuple(c(*t) in val for t in T); sols.append(bits)
    if LAB:
        blk = []
        for name, kmax in (('ce', 5), ('ae', 4), ('cs', 5), ('as', 4)):
            for q in R3:
                v = max([k for k in range(3, kmax + 1) if GE[name, q, k] in val] or [2])
                if v >= 3: blk.append(-GE[name, q, v])
                if v + 1 <= kmax: blk.append(GE[name, q, v + 1])
        cl.append(blk)
    else:
        cl.append([-c(*t) if b else c(*t) for t, b in zip(T, bits)])
os.remove(TMP) if os.path.exists(TMP) else None
if len(sols) >= CAP: status = 'cap'
print(f'N={N}: {len(sols)} solutions ({status}, {time.time() - t0:.0f} s)')
out = os.environ.get('OUT')
if out:
    with open(out, 'w') as f:
        for s in sols: f.write(''.join('1' if b else '0' for b in s) + '\n')
