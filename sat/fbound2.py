# F(a,b) upper bounds by SAT with IMPLIED LABEL-CLASS CARDINALITIES (the "card trick" generalized).
# Base CNF = fmax.py (signotope, no a-cup, no b-cap, no i-cup/j-cap with common ends and i+j >= 9, SYM=2).
# Exact labels (Tseitin, both directions) for 4 families: longest cup/cap ending/starting at each point.
# For the family "cup ending" with classes E_k = {q : some k-cup ends at q}:
#   (i)  S \ E_k has no k-cup                       => |S \ E_k| <= G(k, b)
#   (ii) L_k = E_k \ E_(k+1) has no (k+1)-cup and no (b-1)-cap (the junction argument: the cup ending at the first
#        cap point extends to the second one, or the cap extends)  => |L_k| <= G(k+1, b-1)
# caps: roles of a and b swap; "starting" families follow by the mirror x -> -x (cups stay cups).
# G = proven upper bounds for smaller cases: pure Erdos-Szekeres C(a+b-4, a-2) when the pair rule is void (a+b <= 10),
# F(4,7) = F(7,4) = 16 (SAT here: N=17 UNSAT), and optional extra values given on the command line (e.g. 5,6=25).
# usage: python fbound2.py a b N timeout [x,y=v ...]      (x,y=v also sets y,x=v)
import sys, os, subprocess, time, itertools, math
os.environ['SYM'] = '2'
A_, B_, N, TO = map(int, sys.argv[1:5]); EXTRA = sys.argv[5:]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fmax.py'), encoding='utf8').read()
sys.argv = sys.argv[:1]; exec(src.split("if len(sys.argv)>1 and sys.argv[1]=='--dump'")[0])
G = {(4, 7): 16, (7, 4): 16}
for e in EXTRA:
    xy, v = e.split('='); x, y = map(int, xy.split(',')); G[x, y] = G[y, x] = int(v)
def g(a, b):
    if a <= 2 or b <= 2: return 1
    if (a, b) in G: return G[a, b]
    if a + b <= 10: return math.comb(a + b - 4, a - 2)
    return None                                   # unknown: no constraint
V, cl = cnf(N, A_, B_, 9); nv = len(V)
def new():
    global nv
    nv += 1; return nv
o = lambda x, y, z: V[('o', x, y, z)]
def family(cap, start):
    # chain DP; returns E[k][q] (var or True/False) for k = 1..lim where lim = longest allowed chain length
    lim = (B_ if cap else A_) - 1
    turn = (lambda x, y, z: o(x, y, z)) if cap else (lambda x, y, z: -o(x, y, z))
    C = {}                                        # C[k, u, v]: a k-chain ending with edge (u,v) (or starting, if start)
    for u, v in itertools.combinations(range(N), 2): C[2, u, v] = True
    for k in range(3, lim + 1):
        for u, v in itertools.combinations(range(N), 2):
            ws = range(u) if not start else range(v + 1, N)
            terms = []
            for w in ws:
                prev = C[k - 1, w, u] if not start else C[k - 1, v, w]
                t = turn(w, u, v) if not start else turn(u, v, w)
                if prev is False: continue
                if prev is True: terms.append(t); continue
                a = new(); terms.append(a)
                cl.append([-a, prev]); cl.append([-a, t]); cl.append([a, -prev, -t])
            if not terms: C[k, u, v] = False; continue
            c = new(); C[k, u, v] = c
            cl.append([-c] + terms)
            for t in terms: cl.append([c, -t])
    E = {1: [True] * N}
    for k in range(2, lim + 1):
        E[k] = []
        for q in range(N):
            terms = [C[k, x, q] for x in range(q)] if not start else [C[k, q, y] for y in range(q + 1, N)]
            terms = [t for t in terms if t is not False]
            if any(t is True for t in terms): E[k].append(True); continue
            if not terms: E[k].append(False); continue
            e = new(); E[k].append(e); cl.append([-e] + terms)
            for t in terms: cl.append([e, -t])
    E[lim + 1] = [False] * N
    return E, lim
def atmost(lits, k):                              # lits: var ints or True/False
    fixed = sum(1 for l in lits if l is True); lits = [l for l in lits if l is not True and l is not False]; k -= fixed
    if k < 0: cl.append([]); return
    if k >= len(lits): return
    if k == 0:
        for l in lits: cl.append([-l])
        return
    s = {}
    for j in range(len(lits)):
        for c in range(1, k + 1): s[j, c] = new()
    for j, x in enumerate(lits):
        cl.append([-x, s[j, 1]])
        if j: cl.append([-s[j - 1, 1], s[j, 1]])
        for c in range(2, k + 1):
            if j: cl.append([-x, -s[j - 1, c - 1], s[j, c]]); cl.append([-s[j - 1, c], s[j, c]])
            else: cl.append([-s[j, c]])
        if j: cl.append([-x, -s[j - 1, k]])
def AND(x, y):                                   # literal for x and not-y style combos handled by caller
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    a = new(); cl.append([-a, x]); cl.append([-a, y]); cl.append([a, -x, -y]); return a
def NOT(x): return (not x) if isinstance(x, bool) else -x
ncons = 0
for cap in (False, True):
    for start in (False, True):
        E, lim = family(cap, start)
        for k in range(2, lim + 1):               # (i)
            bd = g(A_, k) if cap else g(k, B_)
            if bd is not None and bd < N: atmost([NOT(e) for e in E[k]], bd); ncons += 1
        for k in range(1, lim + 1):               # (ii)
            bd = g(A_ - 1, k + 1) if cap else g(k + 1, B_ - 1)
            if bd is not None and bd < N: atmost([AND(E[k][q], NOT(E[k + 1][q])) for q in range(N)], bd); ncons += 1
f = f'../fbound/fb2_{A_}_{B_}_{N}_{os.getpid()}.cnf'
cl = [c for c in cl if c is not None]
open(f, 'w').write(f'p cnf {nv} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
t = time.time()
try:
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).returncode
    res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
except subprocess.TimeoutExpired: res = 'TIMEOUT'
os.remove(f)
line = f'[labels] F({A_},{B_}) at N={N}: {res} ({time.time() - t:.0f}s, {nv} vars {len(cl)} cls, {ncons} card cons, extra {EXTRA})'
print(line, flush=True); open('../fbound/results.txt', 'a').write(line + '\n')
