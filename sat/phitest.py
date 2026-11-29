# Test a CANONICAL partition rule for D(n) on all signotopes with no convex n-gon (plain SAT, no CEGAR):
#   rule 'capend': class(p) = (length of the longest cap ending at p) - 1.  Then class i has no (i+2)-cap
#   automatically; the SAT looks for a signotope where some class i contains an (n-i)-cup.
#   UNSAT  =>  the rule proves D(n) for N points.   (By mirror symmetries the cup/start variants are equivalent.)
# usage: python phitest.py n N rule workdir
import sys, os, itertools, subprocess
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
n, N, RULE, WD = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]; os.makedirs(WD, exist_ok=True)
src = open(__file__.replace('phitest.py', 'dpart.py'), encoding='utf8').read().split('CC = {}')[0]
sys.argv = [sys.argv[0], str(n), str(N), WD]; exec(src)
# K[j][q,p]: some j-cap has last two points q < p (cap = consecutive triples o=1; for signotopes = all triples)
K = {2: {(q, p): None for q, p in itertools.combinations(range(N), 2)}}
for j in range(3, n + 1):
    K[j] = {}
    for q, p in itertools.combinations(range(N), 2):
        v = new(); K[j][q, p] = v; ors = []
        for r in range(q):
            prev = K[j - 1][r, q]
            w = new(); ors.append(w)                      # w <-> prev ∧ o(r,q,p)
            if prev is None: base += [[-w, O[r, q, p]], [w, -O[r, q, p]]]
            else: base += [[-w, prev], [-w, O[r, q, p]], [w, -prev, -O[r, q, p]]]
        base.append([-v] + ors); base += [[v, -w] for w in ors]
A = {}                                   # A[j][p] <-> some j-cap ends at p  (j >= 2)
for j in range(2, n + 1):
    A[j] = {}
    for p in range(N):
        qs = [K[j][q, p] for q in range(p)]
        if j == 2: A[j][p] = None if p > 0 else False   # None = constant true
        elif not qs: A[j][p] = False
        else:
            v = new(); A[j][p] = v; base.append([-v] + qs); base += [[v, -x] for x in qs]
def lit_has(j, p):                       # literal "longest cap ending at p >= j", or True/False
    if j <= 1: return True
    return True if A[j][p] is None else A[j][p]
def in_class(p, i):                      # list of literals whose conjunction says class(p) == i
    lo, hi = lit_has(i + 1, p), lit_has(i + 2, p)
    if lo is False or hi is True: return None
    out = []
    if lo is not True: out.append(lo)
    if hi is not False: out.append(-hi)
    return out
viol = []
for i in range(n - 1):
    k = n - i
    for S in itertools.combinations(range(N), k):
        conj = [-O[t] for t in itertools.combinations(S, 3)]          # S is a cup
        ok = True
        for p in S:
            c = in_class(p, i)
            if c is None: ok = False; break
            conj += c
        if not ok: continue
        v = new(); viol.append(v); base += [[-v, l] for l in conj]
base.append(viol)
f = os.path.join(WD, f'phi_{RULE}_{n}_{N}.cnf')
with open(f, 'w') as fo: fo.write(f'p cnf {nv} {len(base)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in base))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
if 'UNSATISFIABLE' in r.stdout: print(f'n={n} N={N} rule {RULE}: UNSAT -> the rule gives a valid partition for every {N}-point signotope')
else:
    val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    bits = ''.join('1' if O[t] in val else '0' for t in sorted(O))
    open(os.path.join(WD, f'phice_{RULE}_{n}_{N}.txt'), 'w').write(bits)
    print(f'n={n} N={N} rule {RULE}: SAT -> rule FAILS on some signotope (bits saved)')
