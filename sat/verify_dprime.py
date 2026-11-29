# Conservative, independent check that a signotope has NO D'(m) partition, plus its basic properties.
#  1) every 4-tuple satisfies the signotope axiom; 2) largest subset in convex position (exhaustive, 4-point test);
#  3) CNF from the DEFINITION (forbidden subsets via itertools.combinations: all triples cup / all cap) with swap
#     variables W_i (class i normal: no (m-i)-cup, no (i+2)-cap; swapped: no (i+2)-cup, no (m-i)-cap),
#     CaDiCaL LRAT proof, checked by the RUP checker below.
# usage: python verify_dprime.py bits.txt N m
import sys, itertools, subprocess, os, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, N, m = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); t0 = time.time()
T = list(itertools.combinations(range(N), 3)); o = dict(zip(T, map(int, open(F).read().strip()))); assert len(o) == len(T)
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
conv = {}
for q in itertools.combinations(range(N), 4):
    a, b, c, d = q; pt = (o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]); assert pt in ALLOWED, f'axiom fails at {q}'
    conv[q] = pt[0] == pt[1] and pt[2] == pt[3]
best = [0]
def ext(S, start):
    best[0] = max(best[0], len(S))
    for q in range(start, N):
        if all(conv[Q + (q,)] for Q in itertools.combinations(S, 3)): ext(S + (q,), q + 1)
for t in T: ext(t, t[2] + 1)
print(f'{N} points: signotope axioms OK; largest subset in convex position = {best[0]} (need < {m})', flush=True)
K_ = m - 1; X = lambda p, i: p * K_ + i + 1; W = lambda i: N * K_ + i + 1
cls = [[X(p, i) for i in range(K_)] for p in range(N)]
cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(K_), 2)]
forb = {}                                     # (L, cap) -> list of forbidden subsets
for L in range(2, m + 1):
    for cap in (0, 1):
        forb[L, cap] = [K for K in itertools.combinations(range(N), L) if L < 3 or all(o[t] == cap for t in itertools.combinations(K, 3))]
for i in range(K_):
    for w in (0, 1):
        cu, ca = (i + 2, m - i) if w else (m - i, i + 2); g = [W(i)] if w == 0 else [-W(i)]
        for K in forb[cu, 0]: cls.append(g + [-X(p, i) for p in K])
        for K in forb[ca, 1]: cls.append(g + [-X(p, i) for p in K])
CARD = len(sys.argv) > 4 and sys.argv[4] == 'card'   # add |C_i| = C(m-2,i): implied by the ES cups-caps theorem
nvar = N * K_ + K_
if CARD:                                     # (|C_i| <= C(m-2,i) by Erdos-Szekeres cups/caps; sum of bounds = N => equality)
    import math
    def atmost(xs, k):
        global nvar
        s = {}
        for j in range(len(xs)):
            for c in range(1, k + 1): nvar += 1; s[j, c] = nvar
        for j, x in enumerate(xs):
            cls.append([-x, s[j, 1]])
            if j: cls.append([-s[j - 1, 1], s[j, 1]])
            for c in range(2, k + 1):
                if j: cls.append([-x, -s[j - 1, c - 1], s[j, c]]); cls.append([-s[j - 1, c], s[j, c]])
                else: cls.append([-s[j, c]])
            if j: cls.append([-x, -s[j - 1, k]])
    SLACK = sum(math.comb(m - 2, i) for i in range(K_)) - N   # sum |C_i| = N and |C_i| <= b_i  =>  |C_i| >= b_i - SLACK
    for i in range(K_):
        k = math.comb(m - 2, i); xs = [X(p, i) for p in range(N)]
        atmost(xs, k)
        if k - SLACK > 0: atmost([-x for x in xs], N - (k - SLACK))
    print(f'cardinality constraints added ({nvar} vars)', flush=True)
cnf, prf = f'vdp_{os.getpid()}.cnf', f'vdp_{os.getpid()}.lrat'
open(cnf, 'w').write(f'p cnf {nvar} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', cnf, prf], capture_output=True, text=True)
print('cadical:', r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.returncode, f'({len(cls)} clauses, {time.time()-t0:.0f}s)', flush=True)
if 'UNSATISFIABLE' not in r.stdout: os.remove(cnf); os.remove(prf); sys.exit()
db = {k + 1: c for k, c in enumerate(cls)}; ok_empty = False; nl = 0
for line in open(prf):
    tok = line.split()
    if not tok: continue
    if tok[1] == 'd':
        for c in tok[2:-1]: db.pop(int(c), None)
        continue
    cid = int(tok[0]); z = tok.index('0', 1); lem = [int(x) for x in tok[1:z]]; hints = [int(x) for x in tok[z + 1:-1]]
    assert all(h > 0 for h in hints), 'RAT steps not supported'
    val = {-l for l in lem}; ok = False
    for h in hints:
        un = [l for l in db[h] if -l not in val]
        if not un: ok = True; break
        assert len(un) == 1 and un[0] not in val, f'hint {h} not unit in lemma {cid}'
        val.add(un[0])
    assert ok, f'lemma {cid}: no conflict'
    db[cid] = lem; nl += 1
    if not lem: ok_empty = True
os.remove(cnf); os.remove(prf)
print(f"LRAT proof checked: {nl} lemmas, empty clause: {ok_empty}  ->  NO D'({m}) partition ({time.time()-t0:.0f}s)" if ok_empty else 'proof incomplete')
