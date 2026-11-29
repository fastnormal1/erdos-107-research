# Independent certificate for a finished CEGAR run "D'(n) HOLDS for all N-point signotopes":
#   F = signotope axioms  +  no convex n-gon  +  for every recorded partition (phi, swaps): "phi is NOT valid"
# is built here from the definitions (own encoding, one-directional aux vars), solved by CaDiCaL with an LRAT proof,
# and the proof is checked by the RUP checker below.  F UNSAT  =>  every N-point signotope without a convex n-gon
# has one of the recorded partitions as a valid D'(n) partition (each class: no forbidden cup and no forbidden cap).
# usage: python verify_cegar.py n N parts.txt [d]      (d = partitions without swaps, i.e. D(n))
import sys, itertools, subprocess, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
n, N, PF = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; ONLY_D = len(sys.argv) > 4 and sys.argv[4] == 'd'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
nv = 0
def new():
    global nv; nv += 1; return nv
o = {t: new() for t in itertools.combinations(range(N), 3)}
lit = lambda v, val: v if val else -v              # literal "v has value val"
cls = []
for q in itertools.combinations(range(N), 4):         # 4-point signotope axiom
    a, b, c, d = q; vs = (o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d])
    for pt in itertools.product((0, 1), repeat=4):
        if pt not in ALLOWED: cls.append([lit(v, 1 - s) for v, s in zip(vs, pt)])
nc = {}
for q in itertools.combinations(range(N), 4):         # nc_q -> q is not in convex position (abc!=abd or acd!=bcd)
    a, b, c, d = q; x, y, z, w = o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]; v = nc[q] = new()
    for s1, s2 in itertools.product((0, 1), repeat=2):
        cls.append([-v, lit(x, 1 - s1), lit(y, 1 - s1), lit(z, 1 - s2), lit(w, 1 - s2)])
for S in itertools.combinations(range(N), n):         # no convex n-gon: some 4-subset is not convex
    cls.append([nc[q] for q in itertools.combinations(S, 4)])
ch = {}
def chain(K, cap):                                    # aux -> every triple of K is a cap (1) / cup (0)
    if (K, cap) not in ch:
        v = ch[K, cap] = new(); cls.extend([[-v, lit(o[t], cap)] for t in itertools.combinations(K, 3)])
    return ch[K, cap]
np_ = triv = 0
for line in open(PF):
    if not line.strip(): continue
    a, b = line.split(); phi = [int(c) for c in a]; ws = [int(c) for c in b]; assert len(phi) == N
    if ONLY_D and any(ws): continue
    clause = []; trivial = False
    for i in range(n - 1):
        M = [p for p in range(N) if phi[p] == i]
        cu, ca = (i + 2, n - i) if ws[i] else (n - i, i + 2)
        for L, cap in ((cu, 0), (ca, 1)):
            if L <= 2 and len(M) >= L: trivial = True
            if L >= 3: clause += [chain(K, cap) for K in itertools.combinations(M, L)]
    np_ += 1
    if trivial: triv += 1; continue                  # phi invalid for every signotope: clause is a tautology, skip
    cls.append(clause)
print(f"n={n} N={N}: {np_} recorded partitions ({triv} trivially invalid), {nv} vars, {len(cls)} clauses", flush=True)
cnf, prf = f'vc_{os.getpid()}.cnf', f'vc_{os.getpid()}.lrat'
open(cnf, 'w').write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', cnf, prf], capture_output=True, text=True)
print('cadical:', r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.returncode, flush=True)
if 'UNSATISFIABLE' not in r.stdout: os.remove(cnf); sys.exit()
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
print(f"LRAT proof checked: {nl} lemmas, empty clause: {ok_empty}  ->  every {N}-point signotope without a convex {n}-gon "
      f"has a {'D' if ONLY_D else chr(68) + chr(39)}({n}) partition" if ok_empty else 'proof incomplete')
