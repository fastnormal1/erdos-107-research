# Peeling lemma P(a,b;m)  (a+b >= m+3): every point set S with no a-cup, no b-cap and no convex m-gon has a subset A
# with no (m+2-a)-cap such that S \ A has no (a-1)-cup.   (|A| <= C(m-2,a-2) by the cup-cap theorem.)
# Iterating P from a down to a+b = m+2 splits S into classes i = m-a..b-2 (class i: no (m-i)-cup, no (i+2)-cap), so
#   P for all a,b  =>  F(a,b;m) = sum_{j=m-b}^{a-2} C(m-2,j)  and, at a=b=m, the Erdos-Szekeres conjecture.
# CEGAR  ∃S ∀A: outer finds S defeating all A's found so far, inner finds a valid A for S.
# usage: python peel.py m a b N [maxiter] [multi]    -> HOLDS (UNSAT) / FAILS (counterexample saved in ../peel/)
import sys, os, itertools, time
m, a, b, N = map(int, sys.argv[1:5]); MODE = sys.argv[5] if len(sys.argv) > 5 else 'cup'
MAXI, MUL = 100000, 10; ARGS = (m, a, b, N, MAXI, MUL)
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'peel', f'{m}_{a}_{b}_{N}_{MODE}'); os.makedirs(WD, exist_ok=True)
src = open(__file__.replace('peel.py', 'dpart.py'), encoding='utf8').read().split('def forbidden')[0]
sys.argv = [sys.argv[0], str(m), str(N), WD]; exec(src)    # signotope + no convex m-gon + chainvar + cadical
m, a, b, N, MAXI, MUL = ARGS
for K in itertools.combinations(range(N), a): base.append([O[t] for t in itertools.combinations(K, 3)])   # no a-cup
for K in itertools.combinations(range(N), b): base.append([-O[t] for t in itertools.combinations(K, 3)])  # no b-cap
LA, LR, LB = m + 2 - a, a - 1, m + 2 - b   # A: no LA-cap; rest: no LR-cup (both: B no LB-cup, rest no (b-1)-cap)
BOTH = MODE == 'both'; Z = lambda p: N + p + 1
def inner(val):
    o = {t: (O[t] in val) for t in O}; cls = []
    for K in itertools.combinations(range(N), LA):
        if all(o[t] for t in itertools.combinations(K, 3)): cls.append([-(p + 1) for p in K])
    for K in itertools.combinations(range(N), LR):
        if not any(o[t] for t in itertools.combinations(K, 3)): cls.append([p + 1 for p in K] + ([Z(p) for p in K] if BOTH else []))
    if BOTH:
        cls += [[-(p + 1), -Z(p)] for p in range(N)]
        for K in itertools.combinations(range(N), LB):
            if not any(o[t] for t in itertools.combinations(K, 3)): cls.append([-Z(p) for p in K])
        for K in itertools.combinations(range(N), b - 1):
            if all(o[t] for t in itertools.combinations(K, 3)): cls.append([p + 1 for p in K] + [Z(p) for p in K])
    out = []
    for _ in range(MUL):
        v = cadical(cls or [[1, -1]], 2 * N, os.path.join(WD, 'inner.cnf'))
        if v is None: break
        A = [p for p in range(N) if p + 1 in v]; B = [p for p in range(N) if BOTH and Z(p) in v]; out.append((A, B))
        cls.append([-(p + 1) if p in A else p + 1 for p in range(N)] + [-Z(p) if p in B else Z(p) for p in range(N) if BOTH])
    return out
def block(AB):
    A, B = AB; R = [p for p in range(N) if p not in A and p not in B]
    extra.append([chainvar(K, True) for K in itertools.combinations(A, LA)] +
                 [chainvar(K, False) for K in itertools.combinations(B, LB)] +
                 [chainvar(K, False) for K in itertools.combinations(R, LR)] +
                 ([chainvar(K, True) for K in itertools.combinations(R, b - 1)] if BOTH else []))
t0 = time.time()
for it in range(MAXI):
    val = cadical(base + extra, nv, os.path.join(WD, 'outer.cnf'))
    if val is None: print(f'P({a},{b};{m}) {MODE} N={N}: HOLDS ({it} its, {time.time()-t0:.0f}s)', flush=True); break
    As = inner(val)
    if not As:
        open(os.path.join(WD, 'ce.txt'), 'w').write(''.join('1' if O[t] in val else '0' for t in sorted(O)))
        print(f'P({a},{b};{m}) {MODE} N={N}: FAILS at it {it} (counterexample saved)', flush=True); break
    for A in As: block(A)
