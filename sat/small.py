# Largest x-ordered signotope with no (cup+1)-cup, no (cap+1)-cap, no convex n-gon and optionally no junction point
# (a point ending a ja-cup and starting a jb-cap).  Used for the n = 6 analogues of Schroeder's C_n, D_n, Q_n.
# usage: python small.py n maxcup maxcap [ja jb] [Nmax]      (maxcup/maxcap = longest allowed; 99 = unrestricted)
import sys, os, itertools, subprocess, time
n, MC, MA = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
JA, JB = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 0)
NMAX = int(sys.argv[6]) if len(sys.argv) > 6 else 40
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
def solve(N):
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
    lim = {1: min(MC, n - 1), 0: min(MA, n - 1)}      # an n-cup or n-cap is itself an n-gon
    for col in (1, 0):
        Lm = lim[col]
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
    for p in R3:                                     # k-cup + l-cap with the same ends, k + l = n + 2
        for q in range(p + 1, N):
            for lc in range(3, n):
                ld = n + 2 - lc
                if ld < 3 or lc > lim[1] or ld > lim[0]: continue
                for x in ends.get((1, lc, p, q), []):
                    for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
    if JA:                                           # no junction: ending a JA-cup and starting a JB-cap
        for v in R3:
            ce = [x for (col, k, p, q), xs in ends.items() if col == 1 and k == JA and q == v for x in xs]
            # JB-cap starting at v: forward chain vars anchored at p = v
            cs = [x for (col, k, p, q), xs in ends.items() if col == 0 and k == JB and p == v for x in xs]
            for a in ce:
                for b in cs: cl.append([-a, -b])
    TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'small_{os.getpid()}.cnf')
    with open(TMP, 'w') as f:
        f.write(f'p cnf {len(V)} {len(cl)}\n'); f.write(''.join(' '.join(map(str, x)) + ' 0\n' for x in cl))
    p = subprocess.run([CAD, '-q', TMP], capture_output=True, text=True, timeout=250); os.remove(TMP)
    return p.returncode
t0 = time.time(); N = 4
while N <= NMAX:
    rc = solve(N)
    if rc != 10: print(f'n={n} cup<={MC} cap<={MA} junction={JA},{JB}: max = {N - 1} ({"UNSAT" if rc == 20 else "?"} at {N}, {time.time() - t0:.0f} s)'); break
    N += 1
