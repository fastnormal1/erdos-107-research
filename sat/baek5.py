# Baek (Erdos-Tuza-Valtr paper), Conjecture 5: every 4-cap-free, n-cup-free configuration of size C(n-1,2)+k
# contains k mutually interweaved laced (n-1)-cups.  Interweaved (Def 4.4): cups p..r and q..s with p < q <= r < s.
# Laced (Def 4.5): an (n-1)-cup from p to q such that some cup ending at p and some cup starting at q have sizes
# summing to n-1.  Here: search a SIGNOTOPE counterexample with one SAT call (no CEGAR needed).
# Implications are one-directional (cup/laced indicators are forced TRUE when the structure exists), so SAT gives a
# genuine counterexample (re-check with baekcheck.py) and UNSAT means none exists among signotopes of that size.
# usage: python baek5.py n k [timeout_s]      writes baek/ce_n{n}_k{k}.txt on SAT
import sys, itertools, subprocess, os, time
from math import comb
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
n, k = int(sys.argv[1]), int(sys.argv[2]); TO = int(sys.argv[3]) if len(sys.argv) > 3 else 600
N = comb(n - 1, 2) + k; KF = int(os.environ.get("KF", k))   # KF: forbid KF interweaved (sanity tests)
V = {}; cl = []
def var(*key):
    if key not in V: V[key] = len(V) + 1
    return V[key]
T = list(itertools.combinations(range(N), 3))
for t in T: var('x', *t)
x = lambda a, b, c: V[('x', a, b, c)]
for a, b, c, d in itertools.combinations(range(N), 4):           # signotope: monotone on every 4-set
    s = [x(a, b, c), x(a, b, d), x(a, c, d), x(b, c, d)]
    for i, j, l in itertools.combinations(range(4), 3):
        cl.append([-s[i], s[j], -s[l]]); cl.append([s[i], -s[j], s[l]])
    cl.append([s[0], s[3]])                                       # no 4-cap (consecutive triples abc, bcd)
for S in itertools.combinations(range(N), n):                     # no n-cup
    cl.append([-x(S[i], S[i + 1], S[i + 2]) for i in range(n - 2)])
L = n - 1
TRUE = var('T'); cl.append([TRUE])
def E(a, b, l): return TRUE if l == 2 else var('E', a, b, l)     # l-cup ending with points a,b
def St(a, b, l): return TRUE if l == 2 else var('S', a, b, l)    # l-cup starting with points a,b
for l in range(2, L):
    for a, b, c in T:
        cl.append([-E(a, b, l), -x(a, b, c), E(b, c, l + 1)])
        cl.append([-St(b, c, l), -x(a, b, c), St(a, b, l + 1)])
def EG(p, s):                                                     # some cup of size >= s ends at p
    return TRUE if s == 1 else var('EG', p, s)
def SG(q, s):
    return TRUE if s == 1 else var('SG', q, s)
for l in range(2, L):
    for a, b in itertools.combinations(range(N), 2):
        cl.append([-E(a, b, l), EG(b, l)]); cl.append([-St(a, b, l), SG(a, l)])
for l in range(3, L):                                             # monotone in size
    for p in range(N): cl.append([-EG(p, l), EG(p, l - 1)]); cl.append([-SG(p, l), SG(p, l - 1)])
def P(p, a, b, l): return TRUE if l == 2 else var('P', p, a, b, l)   # l-cup from p whose last two points are a,b
for p in range(N):
    for l in range(2, L):
        for a, b, c in T:
            if a < p or (l == 2 and a != p): continue
            if l > 2 and a == p: continue
            cl.append([-P(p, a, b, l), -x(a, b, c), P(p, b, c, l + 1)])
Lc = {}
for p, q in itertools.combinations(range(N), 2):
    if q - p < L - 1: continue
    z = var('L', p, q); Lc[p, q] = z
    for a in range(p + (L > 2), q):
        if L == 2 and a != p: continue
        if L > 2 and a == p: continue
        for s in range(1, L):
            cl.append([-P(p, a, q, L), -EG(p, s), -SG(q, L - s), z])
cnt = 0
pairs = sorted(Lc)
def rec(chosen):
    global cnt
    if len(chosen) == KF:
        cl.append([-Lc[pq] for pq in chosen]); cnt += 1; return
    for pq in pairs:
        if chosen:
            lp, lr = chosen[-1]; fp, fr = chosen[0]
            if not (pq[0] > lp and pq[1] > lr and pq[0] <= fr): continue
        rec(chosen + [pq])
rec([])
tmp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'baek', f'b_{n}_{k}.cnf')
os.makedirs(os.path.dirname(tmp), exist_ok=True)
with open(tmp, 'w') as f:
    f.write(f'p cnf {len(V)} {len(cl)}\n'); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
t0 = time.time()
try:
    CHK = os.environ.get('LRATCHECK')                             # path to compiled lratcheck.c => certify UNSAT
    proof = tmp[:-4] + '.lrat'
    r = subprocess.run([CAD, '-q'] + (['--lrat=true', '--binary=false', tmp, proof] if CHK else [tmp]),
                       capture_output=True, text=True, timeout=TO)
    rc = r.returncode
except subprocess.TimeoutExpired:
    rc = None
dt = time.time() - t0
cert = ''
if rc == 20 and CHK:
    c = subprocess.run([CHK, tmp, proof], capture_output=True, text=True)
    cert = ' | lratcheck: ' + (c.stdout.strip().splitlines() or ['?'])[-1]
if CHK and os.path.exists(proof): os.remove(proof)
print(f'n={n} k={k} N={N} vars={len(V)} clauses={len(cl)} forbid={cnt} ->',
      {10: 'SAT (counterexample)', 20: 'UNSAT (holds for signotopes)', None: 'TIMEOUT'}.get(rc, rc), f'{dt:.1f}s' + cert)
if rc == 10:
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v '): val.update(int(v) for v in line[2:].split())
    bits = ''.join('1' if x(*t) in val else '0' for t in T)
    out = os.path.join(os.path.dirname(tmp), f'ce_n{n}_k{k}.txt')
    open(out, 'w').write(bits + '\n'); print('witness ->', out)
os.remove(tmp)
