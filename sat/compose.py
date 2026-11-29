# Compose two signotopes A (points 0..|A|-1) and B (next points) "A left of and far below/above B":
#   o(a,a',b) = s1, o(a,b,b') = s2 for a,a' in A, b,b' in B. Check axioms, longest cup/cap, convex size, D(m) partition.
# usage: python compose.py bitsA NA bitsB NB m [out_bits]     (bitsB may be 'comp:file' = all bits flipped, 'rev:file' = mirror)
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
def load(spec, N):
    mode, f = spec.split(':', 1) if ':' in spec else ('', spec)
    bits = open(f).read().strip(); T = list(itertools.combinations(range(N), 3)); o = {t: int(c) for t, c in zip(T, bits)}
    if 'comp' in mode: o = {t: 1 - v for t, v in o.items()}
    if 'rev' in mode: o = {(N - 1 - z, N - 1 - y, N - 1 - x): v for (x, y, z), v in o.items()}
    return o
oA, NA = load(sys.argv[1], int(sys.argv[2])), int(sys.argv[2]); oB, NB = load(sys.argv[3], int(sys.argv[4])), int(sys.argv[4])
m = int(sys.argv[5]); OUT = sys.argv[6] if len(sys.argv) > 6 else None; N = NA + NB
def chains(o, cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
def maxgon_(o, N):                         # size of largest convex subset (cup+cap with common ends)
    best = min(N, 2)
    for p in range(N):
        cu, ca = {}, {}
        for q in range(p + 1, N):
            cu[p, q] = ca[p, q] = 2
        for r in range(p + 1, N):
            for q in range(r + 1, N):
                c1 = [cu[s, r] + 1 for s in range(p, r) if (s, r) in cu and o[s, r, q] == 0]
                c2 = [ca[s, r] + 1 for s in range(p, r) if (s, r) in ca and o[s, r, q] == 1]
                if c1: cu[r, q] = max(cu.get((r, q), 0), max(c1))
                if c2: ca[r, q] = max(ca.get((r, q), 0), max(c2))
        for q in range(p + 1, N):
            bc = max(cu[r, q] for r in range(p, q) if (r, q) in cu); bk = max(ca[r, q] for r in range(p, q) if (r, q) in ca)
            best = max(best, bc + bk - 2)
    return best
def maxgon(o): return maxgon_(o, N)
def dpart(o):
    X = lambda p, i: p * (m - 1) + i + 1
    cls = [[X(p, i) for i in range(m - 1)] for p in range(N)]
    cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(m - 1), 2)]
    for i in range(m - 1):
        for K in chains(o, 0, m - i): cls.append([-X(p, i) for p in K])
        for K in chains(o, 1, i + 2): cls.append([-X(p, i) for p in K])
    f = f'comp_{os.getpid()}.cnf'; open(f, 'w').write(f'p cnf {N * (m - 1)} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
    if 'UNSATISFIABLE' in r.stdout: return None
    v = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    return ''.join(str(next(i for i in range(m - 1) if X(p, i) in v)) for p in range(N))
RULES = [tuple(map(int, r)) for r in os.environ.get('RULES', '10,01,00,11').split(',')]
for s1, s2 in RULES:
    o = {}
    for t in itertools.combinations(range(N), 3):
        k = sum(x >= NA for x in t)
        o[t] = oA[t] if k == 0 else oB[tuple(x - NA for x in t)] if k == 3 else (s1 if k == 1 else s2)
    ax = all((o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]) in ALLOWED for a, b, c, d in itertools.combinations(range(N), 4))
    if not ax: print(f'({s1},{s2}): not a signotope'); continue
    cu = max(L for L in range(2, N + 1) if chains(o, 0, L)); ca = max(L for L in range(2, N + 1) if chains(o, 1, L))
    g = maxgon(o)
    print(f'({s1},{s2}): N={N} cup {cu} cap {ca} largest convex {g}', end='  ', flush=True)
    if g >= m: print('has an m-gon'); continue
    d = dpart(o); print('D partition:', d, flush=True)
    if d is None:
        bf = f'cmp_{os.getpid()}.bits'; open(bf, 'w').write(''.join(str(o[t]) for t in itertools.combinations(range(N), 3)))
        r = subprocess.run([sys.executable, '-X', 'utf8', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dprime_check.py'), bf, str(N), str(m)], capture_output=True, text=True)
        os.remove(bf); print("   D' check:", r.stdout.strip(), flush=True)
    if d is None and OUT: open(OUT, 'w').write(''.join(str(o[t]) for t in itertools.combinations(range(N), 3))); print('  -> D(m) COUNTEREXAMPLE saved', OUT)
