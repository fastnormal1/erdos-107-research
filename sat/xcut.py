# x-cut Pascal conjecture XC(a,b;m), a+b >= m+2: every S with no a-cup, no b-cap, no convex m-gon has a vertical cut
# S = L | R with  L in G(a,b-1;m-1), R in G(a-1,b;m-1)   (orientation LR)  or swapped (RL), or either (any).
# Matches F(a,b;m) = F(a,b-1;m-1) + F(a-1,b;m-1), so XC for all (a,b,m) => formula F => Erdos-Szekeres.
# Plain SAT (a counterexample S where every cut has a forbidden structure on one side).  UNSAT => XC holds for N.
# usage: python xcut.py m a b N [LR|RL|any]
import sys, os, itertools, subprocess, time
m, a, b, N = map(int, sys.argv[1:5]); OR_ = sys.argv[5] if len(sys.argv) > 5 else 'any'; ARGS = (m, a, b, N)
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'xcut'); os.makedirs(WD, exist_ok=True)
src = open(__file__.replace('xcut.py', 'dpart.py'), encoding='utf8').read().split('def forbidden')[0]
sys.argv = [sys.argv[0], str(m), str(N), WD]; exec(src)
m, a, b, N = ARGS; t0 = time.time()
for K in itertools.combinations(range(N), a): base.append([O[t] for t in itertools.combinations(K, 3)])
for K in itertools.combinations(range(N), b): base.append([-O[t] for t in itertools.combinations(K, 3)])
PV = {}
def polyvar(K):                          # var -> K is in convex position
    if K not in PV:
        v = PV[K] = new(); base.extend([[-v, C4[q]] for q in itertools.combinations(K, 4)])
    return PV[K]
def bad(I, aa, bb, mm):                  # literals: some forbidden structure inside the index set I
    lits = []
    for k, f in ((aa, lambda K: chainvar(K, False)), (bb, lambda K: chainvar(K, True)), (mm, polyvar)):
        lim = 3 if f is polyvar else 2               # every triple is convex, every pair is a cup and a cap
        if k <= lim:
            if len(I) >= k: return None              # trivially bad
            continue
        lits += [f(K) for K in itertools.combinations(I, k)]
    return lits
for k in range(N + 1):
    L, R = tuple(range(k)), tuple(range(k, N)); cl = []; trivial = False; possible = False
    for o in (['LR', 'RL'] if OR_ == 'any' else [OR_]):
        p1, p2 = ((a, b - 1, m - 1), (a - 1, b, m - 1)) if o == 'LR' else ((a - 1, b, m - 1), (a, b - 1, m - 1))
        x, y = bad(L, *p1), bad(R, *p2)
        if x is None or y is None: continue           # this orientation is impossible at this cut
        cl += x + y; possible = True
        if not x and not y: trivial = True            # this cut works for every S
    if trivial: cl = None
    if cl is None: print(f'XC({a},{b};{m}) {OR_} N={N}: HOLDS trivially (cut {k})'); sys.exit()
    if possible: base.append(cl)
f = os.path.join(WD, f'xc_{m}_{a}_{b}_{N}_{OR_}.cnf')
with open(f, 'w') as fo: fo.write(f'p cnf {nv} {len(base)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in base))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
if 'UNSATISFIABLE' in r.stdout: print(f'XC({a},{b};{m}) {OR_} N={N}: HOLDS ({time.time()-t0:.0f}s)')
else:
    val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    open(os.path.join(WD, f'xcce_{m}_{a}_{b}_{N}_{OR_}.txt'), 'w').write(''.join('1' if O[t] in val else '0' for t in sorted(O)))
    print(f'XC({a},{b};{m}) {OR_} N={N}: FAILS ({time.time()-t0:.0f}s)')
