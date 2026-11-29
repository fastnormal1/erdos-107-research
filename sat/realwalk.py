# Random walk on REAL point sets (exact orientation of float coordinates via Fractions) that keeps
# no a-cup, no b-cap (code convention: cup = all triples 0, cap = all triples 1) and no convex m-gon, x-order fixed.
# Every new order type is tested for a GD(a,b;m) partition (classes I = [max(0,m-a), min(m-2,b-2)]) by CaDiCaL.
# A failure = REAL counterexample to GD(a,b;m); its points are saved (exact floats).
# Optional target bits file: moves that increase the Hamming distance to the target are accepted only with prob. P_UP.
# usage: python realwalk.py a b m steps seed [start_points|ETV] [target_bits] [P_UP]
import sys, random, itertools, subprocess, os, math
from fractions import Fraction as Fr
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
A, B, m, STEPS, SEED = map(int, sys.argv[1:6]); START = sys.argv[6] if len(sys.argv) > 6 else 'ETV'
TGT = sys.argv[7] if len(sys.argv) > 7 and sys.argv[7] != '-' else None; P_UP = float(sys.argv[8]) if len(sys.argv) > 8 else 1.0
random.seed(SEED); I = list(range(max(0, m - A), min(m - 2, B - 2) + 1))
def det(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def P(cu, ca):                            # flat ES set (exact) with no code-cu-cup and no code-ca-cap
    if cu <= 1 or ca <= 1: return []
    if cu == 2 or ca == 2: return [(Fr(0), Fr(0))]
    for L, R in ((P(cu, ca - 1), P(cu - 1, ca)), (P(cu - 1, ca), P(cu, ca - 1))):
        for h in (1, -1):
            pts = [(x / 10, y / 10) for x, y in L] + [(Fr(1, 2) + x / 10, h + y / 10) for x, y in R]
            pts = [(x, y / 4) for x, y in pts]
            if longest(sig(pts), len(pts), 0) < cu and longest(sig(pts), len(pts), 1) < ca: return pts
    raise SystemExit(f'P({cu},{ca}) failed')
def sig(pts):
    return {t: int(det(*(pts[i] for i in t)) > 0) for t in itertools.combinations(range(len(pts)), 3)}
def longest(o, N, cap):                   # longest chain with all consecutive triples == cap
    best = min(N, 2); L = {}
    for q in range(N):
        for p in range(q):
            L[p, q] = max([2] + [L[r, p] + 1 for r in range(p) if o[r, p, q] == cap]); best = max(best, L[p, q])
    return best
def maxgon(o, N):
    best = min(N, 2)
    for p in range(N):
        cu, ca = {}, {}
        for q in range(p + 1, N): cu[p, q] = ca[p, q] = 2
        for r in range(p + 1, N):
            for q in range(r + 1, N):
                c1 = [cu[s, r] + 1 for s in range(p, r) if (s, r) in cu and o[s, r, q] == 0]
                c2 = [ca[s, r] + 1 for s in range(p, r) if (s, r) in ca and o[s, r, q] == 1]
                if c1: cu[r, q] = max(cu.get((r, q), 0), max(c1))
                if c2: ca[r, q] = max(ca.get((r, q), 0), max(c2))
        for q in range(p + 1, N):
            best = max(best, max(cu[r, q] for r in range(p, q) if (r, q) in cu) + max(ca[r, q] for r in range(p, q) if (r, q) in ca) - 2)
    return best
def valid(o, N): return longest(o, N, 0) < A and longest(o, N, 1) < B and maxgon(o, N) < m
if START == 'ETV':                         # classes C_i = P(m-i, i+2), tiny and flat, each next one far right and up/down
    found = None
    for sg in itertools.product((1, -1), repeat=max(0, len(I) - 1)):
        for bend in (Fr(1, 3), Fr(-1, 3)):
            pts, cy = [], Fr(0)
            for j, i in enumerate(I):
                cy = cy + (sg[j - 1] * 1000 if j else 0) + bend * j
                pts += [(j + x / 10 ** 7, cy + y / 10 ** 7) for x, y in P(m - i, i + 2)]
            pts.sort()
            if valid(sig(pts), len(pts)): found = pts; break
        if found: break
    assert found, 'no valid ETV start'; pts = [(float(x), float(y)) for x, y in found]
else:
    pts = sorted(tuple(map(float, l.split())) for l in open(START) if l.strip())
N = len(pts); T = list(itertools.combinations(range(N), 3)); FP = lambda p: (Fr(p[0]), Fr(p[1]))
EX = [FP(p) for p in pts]; o = {t: int(det(*(EX[i] for i in t)) > 0) for t in T}
assert all(det(*(EX[i] for i in t)) != 0 for t in T) and valid(o, N), 'start set invalid'
tgt = {t: int(c) for t, c in zip(T, open(TGT).read().strip())} if TGT else None
dist = lambda: sum(o[t] != tgt[t] for t in T) if tgt else 0
def chains(cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
def gdpart():
    X = lambda p, j: p * len(I) + j + 1
    cls = [[X(p, j) for j in range(len(I))] for p in range(N)]
    cls += [[-X(p, j), -X(p, h)] for p in range(N) for j, h in itertools.combinations(range(len(I)), 2)]
    for j, i in enumerate(I):
        for K in chains(0, m - i): cls.append([-X(p, j) for p in K])
        for K in chains(1, i + 2): cls.append([-X(p, j) for p in K])
    f = f'rw_{os.getpid()}.cnf'; open(f, 'w').write(f'p cnf {N * len(I)} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
    return 'UNSATISFIABLE' not in r.stdout
tag = f'{A}_{B}_{m}_{N}_{SEED}'; seen = set(); tested = acc = 0; d0 = dist(); best = d0
print(f'GD({A},{B};{m}) real walk, N={N}, classes {I}, start dist to target {d0}', flush=True)
for step in range(STEPS):
    i = random.randrange(N)
    nn = min(math.dist(pts[i], pts[j]) for j in range(N) if j != i)
    r = nn * 10 ** random.uniform(-7, 0.5); a = random.uniform(0, 2 * math.pi)
    q = (pts[i][0] + r * math.cos(a), pts[i][1] + r * math.sin(a))
    if (i > 0 and q[0] <= pts[i - 1][0]) or (i < N - 1 and q[0] >= pts[i + 1][0]): continue
    fq = FP(q); new = {}
    for t in T:
        if i in t:
            v = det(*(fq if k == i else EX[k] for k in t))
            if v == 0: new = None; break
            if int(v > 0) != o[t]: new[t] = int(v > 0)
    if new is None: continue
    if not new: pts[i], EX[i] = q, fq; continue          # same order type: free move
    old = {t: o[t] for t in new}; o.update(new)
    if not valid(o, N): o.update(old); continue
    if tgt:
        dd = sum(o[t] != tgt[t] for t in new) - sum(old[t] != tgt[t] for t in new)
        if dd > 0 and random.random() > P_UP: o.update(old); continue
    pts[i], EX[i] = q, fq; acc += 1
    key = ''.join(str(o[t]) for t in T)
    if key in seen: continue
    seen.add(key); tested += 1
    if not gdpart():
        open(f'../gdpart/real_ce_{tag}.txt', 'w').write('\n'.join(f'{x!r} {y!r}' for x, y in pts) + '\n')
        print(f'step {step}: REAL GD({A},{B};{m}) COUNTEREXAMPLE, points saved to ../gdpart/real_ce_{tag}.txt', flush=True); break
    if tgt: best = min(best, dist())
    if tested % 200 == 0: print(f'step {step} acc {acc} tested {tested} all GD ok; dist {dist()} best {best}', flush=True)
print(f'done {STEPS} steps, {acc} order-type changes, {tested} distinct tested')
