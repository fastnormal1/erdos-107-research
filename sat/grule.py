# Local rule search for GD(a,b;m): class(p) = g(stats(p)) for all signotopes with no a-cup, no b-cap, no m-gon.
# stats e4 = (cup-end, cap-end, cup-start, cap-start) as in rulesearch.py; e6 adds (cup-end+cap-start, cap-end+cup-start)
# usage: python grule.py a b m Nmin Nmax [e4]
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
A, B, n, N0, N1 = map(int, sys.argv[1:6]); ST = sys.argv[6] if len(sys.argv) > 6 else 'e4'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
I = list(range(max(0, n - A), min(n - 2, B - 2) + 1))
def enum(N):
    out, o, E = [], {}, {}
    order = [(a, b, d) for d in range(2, N) for a, b in itertools.combinations(range(d), 2)]
    def convex(q):
        a, b, c, d = q; return o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
    def finish(d):                                   # all triples ending at d set: prune a-cup, b-cap, n-gon
        for cap, lim in ((0, A), (1, B)):
            for q in range(d):
                v = 1 + max([E[cap, r, q] for r in range(q) if o[r, q, d] == cap] + [1])
                if v >= lim: return False
                E[cap, q, d] = v
        for S in itertools.combinations(range(d), n - 1):
            if all(convex(q) for q in itertools.combinations(S + (d,), 4)): return False
        return True
    def rec(k):
        if k == len(order): out.append(dict(o)); return
        a, b, d = order[k]
        for v in (0, 1):
            o[a, b, d] = v; ok = all((o[x, a, b], o[x, a, d], o[x, b, d], v) in ALLOWED for x in range(a))
            if ok and (k + 1 == len(order) or order[k + 1][2] != d): ok = finish(d)
            if ok: rec(k + 1)
        del o[a, b, d]
    for q in range(1, N):
        for cap in (0, 1): E[cap, 0, q] = 2
    if N >= 2: E[0, 0, 1] = E[1, 0, 1] = 2
    for d in range(1, N):
        for cap in (0, 1): E[cap, 0, d] = 2
    rec(0); return out
def stats(o, N):
    res = []
    for cap in (0, 1):
        E, S = {}, {}
        for p in range(N):
            for q in range(p): E[q, p] = 1 + max([E[r, q] for r in range(q) if o[r, q, p] == cap] + [1])
        for p in reversed(range(N)):
            for q in range(p + 1, N): S[p, q] = 1 + max([S[q, r] for r in range(q + 1, N) if o[p, q, r] == cap] + [1])
        res.append(([max([E[q, p] for q in range(p)] + [1]) for p in range(N)], [max([S[p, q] for q in range(p + 1, N)] + [1]) for p in range(N)]))
    (cue, cus), (cae, cas) = res
    return [(cue[p], cae[p], cus[p], cas[p]) for p in range(N)]
def delta(o, N):                         # Baek: label s(e) = longest cap starting with e, minus 1;
    C = {}                                # Delta_i(p) = longest cup ending at p with last edge of label i (1 if none)
    for p in reversed(range(N)):
        for q in range(p + 1, N): C[p, q] = 1 + max([C[q, r] for r in range(q + 1, N) if o[p, q, r] == 1] + [1])
    U = {}
    for p in range(N):
        for q in range(p): U[q, p] = 1 + max([U[r, q] for r in range(q) if o[r, q, p] == 0] + [1])
    L = max(C.values(), default=2) - 1
    D = [[1] * (n - 2) for _ in range(N)]
    for (q, p), v in U.items(): D[p][C[q, p] - 2] = max(D[p][C[q, p] - 2], v)
    return [tuple(d) for d in D]
def mirror(o, N): return {(N - 1 - z, N - 1 - y, N - 1 - x): v for (x, y, z), v in o.items()}
STATS = {'e4': lambda o, N: stats(o, N),
         'd': lambda o, N: delta(o, N),
         'dd': lambda o, N: [u + v for u, v in zip(delta(o, N), delta(mirror(o, N), N)[::-1])],
         'de4': lambda o, N: [u + v for u, v in zip(delta(o, N), stats(o, N))]}
clauses, nsets = set(), 0
for N in range(N0, N1 + 1):
    sets = enum(N); nsets += len(sets); print(f'N={N}: {len(sets)} signotopes (no {A}-cup, no {B}-cap, no {n}-gon)', flush=True)
    for o in sets:
        st = STATS[ST](o, N)
        for i in I:
            for k, cap in ((n - i, 0), (i + 2, 1)):
                if k < 2: continue
                for K in itertools.combinations(range(N), k):
                    if all(o[t] == cap for t in itertools.combinations(K, 3)): clauses.add((i, frozenset(st[p] for p in K)))
V = sorted({v for _, f in clauses for v in f}); idx = {v: j for j, v in enumerate(V)}
L = len(I); Y = lambda v, i: idx[v] * L + I.index(i) + 1
cnf = [[Y(v, i) for i in I] for v in V] + [[-Y(v, i), -Y(v, j)] for v in V for i, j in itertools.combinations(I, 2)]
cnf += [[-Y(v, i) for v in f] for i, f in clauses]
f = 'grule.cnf'; open(f, 'w').write(f'p cnf {len(V) * L} {len(cnf)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cnf))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
print(f'{nsets} sets, {len(V)} stat vectors, {len(clauses)} constraints, classes {I}')
if 'UNSATISFIABLE' in r.stdout: print('NO local rule with these stats'); sys.exit()
val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
print('RULE FOUND  (cup-end, cap-end, cup-start, cap-start) -> class')
for v in V: print(v, '->', next(i for i in I if Y(v, i) in val))
