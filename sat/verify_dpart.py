# Conservative, independent check that a signotope has NO D(m) partition.
# Forbidden chains are taken by the DEFINITION (all triples of the subset cup / cap), via itertools.combinations,
# the CNF is solved by CaDiCaL with an LRAT proof, and the proof is checked by the RUP checker below.
# usage: python verify_dpart.py bits.txt N m
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
F, N, m = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
T = list(itertools.combinations(range(N), 3)); o = dict(zip(T, map(int, open(F).read().strip())))
X = lambda p, i: p * (m - 1) + i + 1
cls = [[X(p, i) for i in range(m - 1)] for p in range(N)]
cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(m - 1), 2)]
for i in range(m - 1):
    for L, cap in ((m - i, 0), (i + 2, 1)):
        for K in itertools.combinations(range(N), L):
            if L < 3 or all(o[t] == cap for t in itertools.combinations(K, 3)): cls.append([-X(p, i) for p in K])
cnf, prf = f'vd_{os.getpid()}.cnf', f'vd_{os.getpid()}.lrat'
open(cnf, 'w').write(f'p cnf {N * (m - 1)} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', cnf, prf], capture_output=True, text=True)
print('cadical:', r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.returncode, f'({len(cls)} clauses)')
if 'UNSATISFIABLE' not in r.stdout: sys.exit()
db = {k + 1: c for k, c in enumerate(cls)}; ok_empty = False; nl = 0
for line in open(prf):
    tok = line.split()
    if not tok: continue
    if tok[1] == 'd':
        for c in tok[2:-1]: db.pop(int(c), None)
        continue
    cid = int(tok[0]); z = tok.index('0', 1); lem = [int(x) for x in tok[1:z]]; hints = [int(x) for x in tok[z + 1:-1]]
    assert all(h > 0 for h in hints), 'RAT steps not supported'
    val = {-l for l in lem}; ok = False                   # assume the negation of the lemma
    for h in hints:
        un = [l for l in db[h] if -l not in val]
        if not un: ok = True; break                       # clause falsified -> conflict
        assert len(un) == 1 and un[0] not in val, f'hint {h} not unit in lemma {cid}'
        val.add(un[0])
    assert ok, f'lemma {cid}: no conflict'
    db[cid] = lem; nl += 1
    if not lem: ok_empty = True
os.remove(cnf); os.remove(prf)
print(f'LRAT proof checked: {nl} lemmas, empty clause derived: {ok_empty}  ->  NO D({m}) partition' if ok_empty else 'proof incomplete')
