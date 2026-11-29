# Real X2 hunt inside other real constructions: enumerate (by SAT with blocking) the 16-point subsets without a 4-cup of
# an N-point set without a 7-gon (bits from REAL points), and compute the D'(7) flags of each subset:
#   good T = 10-subset without 5-cap; E: some complement R has a 5-cap; P1: some R has a 3-cup; P2: some R = two 3-cups.
# X2 = P0 and not E and not P2.  usage: python sub16flags.py bits N [limit]
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, N = sys.argv[1], int(sys.argv[2]); LIM = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
T3 = list(itertools.combinations(range(N), 3)); o = dict(zip(T3, map(int, open(F).read().strip())))
cups4 = [K for K in itertools.combinations(range(N), 4) if all(o[t] == 0 for t in itertools.combinations(K, 3))]
def flags(P):
    P = list(P); idx = {p: i for i, p in enumerate(P)}
    def caps(L, Q):
        out = []
        def dfs(ch):
            if len(ch) == L: out.append(frozenset(ch)); return
            for q in Q:
                if q > ch[-1] and (len(ch) < 2 or o[ch[-2], ch[-1], q]): dfs(ch + [q])
        for p in Q: dfs([p])
        return out
    C5 = caps(5, P); good = [R for R in itertools.combinations(P, 6) if all(c & set(R) for c in C5)]
    cup3 = lambda U: o[tuple(sorted(U))] == 0
    E = any(any(c <= set(R) for c in C5) for R in good)
    P1 = any(any(cup3(U) for U in itertools.combinations(R, 3)) for R in good)
    def split2(R):
        a = R[0]
        for U in itertools.combinations(R[1:], 2):
            V = [x for x in R if x != a and x not in U]
            if cup3((a,) + U) and cup3(V): return True
        return False
    P2 = any(split2(R) for R in good)
    return len(C5), len(good), E, P1, P2
# SAT: choose exactly 16 points, no 4-cup among them
xs = list(range(1, N + 1)); cls = [[-(a + 1), -(b + 1), -(c + 1), -(d + 1)] for a, b, c, d in cups4]
nv = N
def atmost(lits, k):
    global nv
    s = {}
    for j in range(len(lits)):
        for c in range(1, k + 1): nv += 1; s[j, c] = nv
    for j, x in enumerate(lits):
        cls.append([-x, s[j, 1]])
        if j: cls.append([-s[j - 1, 1], s[j, 1]])
        for c in range(2, k + 1):
            if j: cls.append([-x, -s[j - 1, c - 1], s[j, c]]); cls.append([-s[j - 1, c], s[j, c]])
            else: cls.append([-s[j, c]])
        if j: cls.append([-x, -s[j - 1, k]])
atmost(xs, 16); atmost([-x for x in xs], N - 16)
seen = 0; stats = {}
while seen < LIM:
    f = f'sub16_{os.getpid()}.cnf'; open(f, 'w').write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True).stdout; os.remove(f)
    if 'UNSATISFIABLE' in r: break
    val = set()
    for line in r.splitlines():
        if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    P = [p for p in range(N) if p + 1 in val]; cls.append([-(p + 1) for p in P]); seen += 1
    fl = flags(P); key = (fl[2], fl[3], fl[4]); stats[key] = stats.get(key, 0) + 1
    if not fl[2] and not fl[4] and fl[1] > 0: print(f'!!! real X2 candidate: subset {P} flags {fl}', flush=True)
    if seen % 50 == 0 or seen < 4: print(f'{seen}: {P} 5caps {fl[0]} good {fl[1]} E={fl[2]} P1={fl[3]} P2={fl[4]}', flush=True)
print(f'{F}: {seen} subsets of 16 without 4-cup; (E,P1,P2) counts: {stats}')
