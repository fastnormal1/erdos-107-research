# Does a given signotope (bits) have a D'(n) partition (each class normal or swapped)?  usage: python dprime_check.py bits N n
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, N, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); K_ = n - 1
o = {t: int(c) for t, c in zip(itertools.combinations(range(N), 3), open(F).read().strip())}
def chains(cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
X = lambda p, i: p * K_ + i + 1; W = lambda i: N * K_ + i + 1
cls = [[X(p, i) for i in range(K_)] for p in range(N)]
cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(K_), 2)]
for i in range(K_):
    for w in (0, 1):
        cu, ca = (i + 2, n - i) if w else (n - i, i + 2); g = [W(i)] if w == 0 else [-W(i)]
        for K in chains(0, cu): cls.append(g + [-X(p, i) for p in K])
        for K in chains(1, ca): cls.append(g + [-X(p, i) for p in K])
f = f'dpc_{os.getpid()}.cnf'; open(f, 'w').write(f'p cnf {N * K_ + K_} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
if 'UNSATISFIABLE' in r.stdout: print(f"NO D'({n}) partition")
else:
    v = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    print(f"D'({n}) partition:", ''.join(str(next(i for i in range(K_) if X(p, i) in v)) for p in range(N)), 'swaps', ''.join(str(int(W(i) in v)) for i in range(K_)))
