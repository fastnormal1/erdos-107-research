# Independent check of a saved signotope (bits over sorted triples): axioms, longest cup/cap, largest convex subset,
# GD(a,b;m) partition existence, D(m) partition existence.   usage: python checkce.py bits.txt N a b m
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, N, A, B, m = sys.argv[1], *map(int, sys.argv[2:6])
bits = open(F).read().strip(); T = list(itertools.combinations(range(N), 3)); assert len(bits) == len(T)
o = {t: int(c) for t, c in zip(T, bits)}
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
ax = all((o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]) in ALLOWED for a, b, c, d in itertools.combinations(range(N), 4))
def chains(cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
def longest(cap): return max(L for L in range(1, N + 1) if L <= 2 or chains(cap, L)) if True else 0
def longest(cap):
    L = 2
    while chains(cap, L + 1): L += 1
    return L
def convex(q):
    a, b, c, d = q; return o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
def maxgon():
    best = 3
    def ext(S, start):
        nonlocal best; best = max(best, len(S))
        for q in range(start, N):
            if all(convex(Q) for Q in itertools.combinations(S + (q,), 4) if q in Q): ext(S + (q,), q + 1)
    for t in T: ext(t, t[2] + 1)
    return best
def part(I):
    X = lambda p, j: p * len(I) + j + 1
    cls = [[X(p, j) for j in range(len(I))] for p in range(N)]
    cls += [[-X(p, j), -X(p, h)] for p in range(N) for j, h in itertools.combinations(range(len(I)), 2)]
    for j, i in enumerate(I):
        for K in chains(0, m - i): cls.append([-X(p, j) for p in K])
        for K in chains(1, i + 2): cls.append([-X(p, j) for p in K])
    f = 'chk.cnf'; open(f, 'w').write(f'p cnf {N * len(I)} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
    if 'UNSATISFIABLE' in r.stdout: return None
    v = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    return ''.join(str(I[next(j for j in range(len(I)) if X(p, j) in v)]) for p in range(N))
print(f'N={N}: signotope axioms {ax}; longest cup {longest(0)} (<{A}), cap {longest(1)} (<{B}), largest convex {maxgon()} (<{m})')
print('GD partition:', part(list(range(max(0, m - A), min(m - 2, B - 2) + 1))))
print(f'D({m}) partition:', part(list(range(m - 1))))
