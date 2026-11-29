# Search for a LOCAL rule for D(n): class(p) = g(stats(p)), where stats(p) are chain lengths at p.
# 1) enumerate all n-gon-free signotopes on N = Nmin..Nmax points (backtracking, plain Python)
# 2) SAT for g: for every set, the induced partition must be valid (class i: no (n-i)-cup, no (i+2)-cap)
# usage: python rulesearch.py n Nmin Nmax statset      statset: e4 = (cup-end, cap-end, cup-start, cap-start)
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
n, N0, N1, ST = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
def enum(N):
    out, o = [], {}
    order = [(a, b, d) for d in range(2, N) for a, b in itertools.combinations(range(d), 2)]
    def convex(q):
        a, b, c, d = q; return o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
    def rec(k):
        if k == len(order): out.append(dict(o)); return
        a, b, d = order[k]
        for v in (0, 1):
            o[a, b, d] = v; ok = True
            for x in range(a):                       # quad (x,a,b,d) complete now
                if (o[x, a, b], o[x, a, d], o[x, b, d], v) not in ALLOWED: ok = False; break
            if ok and (k + 1 == len(order) or order[k + 1][2] != d):   # point d finished: n-gons ending at d
                for S in itertools.combinations(range(d), n - 1):
                    if all(convex(q) for q in itertools.combinations(S + (d,), 4)): ok = False; break
            if ok: rec(k + 1)
        del o[a, b, d]
    rec(0); return out
def stats(o, N):
    res = []
    for cap in (0, 1):
        E = {}                                       # longest chain with last two q<p
        for p in range(N):
            for q in range(p):
                E[q, p] = 1 + max([E[r, q] for r in range(q) if o[r, q, p] == cap] + [1])
        S = {}                                       # longest chain with first two p<q
        for p in reversed(range(N)):
            for q in range(p + 1, N):
                S[p, q] = 1 + max([S[q, r] for r in range(q + 1, N) if o[p, q, r] == cap] + [1])
        res.append(([max([E[q, p] for q in range(p)] + [1]) for p in range(N)],
                    [max([S[p, q] for q in range(p + 1, N)] + [1]) for p in range(N)]))
    (cue, cus), (cae, cas) = res
    return [(cue[p], cae[p], cus[p], cas[p]) for p in range(N)]
clauses, vecs = set(), {}
nsets = 0
for N in range(N0, N1 + 1):
    sets = enum(N); nsets += len(sets); print(f'N={N}: {len(sets)} {n}-gon-free signotopes', flush=True)
    for o in sets:
        st = stats(o, N)
        for k in range(2, n + 1):
            for K in itertools.combinations(range(N), k):
                tr = [o[t] for t in itertools.combinations(K, 3)]
                cup, cap = not any(tr), all(tr)
                for i in range(n - 1):
                    if (cup and k == n - i) or (cap and k == i + 2):
                        clauses.add((i, frozenset(st[p] for p in K)))
V = sorted({v for _, f in clauses for v in f}); idx = {v: j for j, v in enumerate(V)}
Y = lambda v, i: idx[v] * (n - 1) + i + 1
cnf = [[Y(v, i) for i in range(n - 1)] for v in V] + [[-Y(v, i), -Y(v, j)] for v in V for i, j in itertools.combinations(range(n - 1), 2)]
cnf += [[-Y(v, i) for v in f] for i, f in clauses]
f = 'rule.cnf'; open(f, 'w').write(f'p cnf {len(V) * (n - 1)} {len(cnf)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cnf))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
print(f'{nsets} sets, {len(V)} stat vectors, {len(clauses)} constraints')
if 'UNSATISFIABLE' in r.stdout: print('NO local rule with these stats'); sys.exit()
val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
print('RULE FOUND  (cup-end, cap-end, cup-start, cap-start) -> class')
for v in V: print(v, '->', next(i for i in range(n - 1) if Y(v, i) in val))
