# Generalized decomposition GD(a,b;m): every x-sorted signotope with no a-cup, no b-cap and no convex m-gon splits
# into classes C_i, i in I = [max(0,m-a), min(m-2,b-2)], C_i with no (m-i)-cup and no (i+2)-cap.
# => |S| <= sum_{i in I} C(m-2,i) = Erdos-Tuza-Valtr bound.  GD(inf,inf;n) = D(n).  CEGAR as in dpart.py.
# usage: python gdpart.py a b m N [maxiter] [multi]   (workdir ../gdpart/a_b_m_N, resumable via parts.txt)
import sys, os, itertools, time
a_, b_, m_, N_ = map(int, sys.argv[1:5]); MAXIT_ = int(sys.argv[5]) if len(sys.argv) > 5 else 100000
MULTI_ = int(sys.argv[6]) if len(sys.argv) > 6 else 4
FORCE_ = sys.argv[7] if len(sys.argv) > 7 and sys.argv[7] != '-' else ''
COMP_ = sys.argv[8] if len(sys.argv) > 8 and sys.argv[8] != '-' else ''
MOD_ = sys.argv[9] if len(sys.argv) > 9 else ''    # 's:L[,s:L]': intervals [s, s+L-1] forced to be modules (=> realizable from small pieces)   # 'NA:s1s2': S = A (first NA points) + B, o(a,a',b)=s1, o(a,b,b')=s2   # 'L': point 0 in lowest class, 'R': point N-1 in top class, 'LR' both
WD_ = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gdpart', f'{a_}_{b_}_{m_}_{N_}{FORCE_}' + (f'_c{COMP_.replace(":", "_")}' if COMP_ else '') + (f'_m{MOD_.replace(":", "_").replace(",", "-")}' if MOD_ else ''))
src = open(__file__.replace('gdpart.py', 'dpart.py'), encoding='utf8').read().split('def forbidden')[0]
sys.argv = [sys.argv[0], str(m_), str(N_), WD_, str(MAXIT_), str(MULTI_)]; exec(src)
A, B, n, N, WD, MAXIT, MULTI, FORCE = a_, b_, m_, N_, WD_, MAXIT_, MULTI_, FORCE_
from math import comb
for K in itertools.combinations(range(N), A): base.append([O[t] for t in itertools.combinations(K, 3)])
for K in itertools.combinations(range(N), B): base.append([-O[t] for t in itertools.combinations(K, 3)])
I = list(range(max(0, n - A), min(n - 2, B - 2) + 1))
if COMP_:
    NA_, s12 = COMP_.split(':'); NA_ = int(NA_)
    for t in O:
        k = sum(x >= NA_ for x in t)
        if k in (1, 2): base.append([O[t]] if s12[k - 1] == '1' else [-O[t]])
def eq(x, y): base.extend([[-x, y], [x, -y]])
for spec in (MOD_.split(',') if MOD_ else []):
    s0, L0 = map(int, spec.split(':')); K = list(range(s0, s0 + L0)); out = [p for p in range(N) if p not in K]
    for p in out:
        ref = O[tuple(sorted((p, K[0], K[1])))]
        for k, l in itertools.combinations(K, 2): eq(O[tuple(sorted((p, k, l)))], ref)
    for p, q in itertools.combinations(out, 2):
        for k in K[1:]: eq(O[tuple(sorted((p, q, k)))], O[tuple(sorted((p, q, K[0])))])
def forbidden(i): return (n - i, i + 2)
def chains(o, cap, L):                   # all L-chains (signotope: consecutive triples decide)
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
def partition(val):
    o = {t: (O[t] in val) for t in O}
    X = lambda p, j: p * len(I) + j + 1
    cls = [[X(p, j) for j in range(len(I))] for p in range(N)]
    cls += [[-X(p, j), -X(p, h)] for p in range(N) for j, h in itertools.combinations(range(len(I)), 2)]
    for j, i in enumerate(I):
        cu, ca = forbidden(i)
        for K in chains(o, False, cu): cls.append([-X(p, j) for p in K])
        for K in chains(o, True, ca): cls.append([-X(p, j) for p in K])
    if 'L' in FORCE: cls.append([X(0, 0)])
    if 'R' in FORCE: cls.append([X(N - 1, len(I) - 1)])
    out = []
    for _ in range(MULTI):
        v = cadical(cls, N * len(I), os.path.join(WD, 'inner.cnf'))
        if v is None: break
        phi = [I[next(j for j in range(len(I)) if X(p, j) in v)] for p in range(N)]; out.append(phi)
        cls.append([-X(p, I.index(phi[p])) for p in range(N)])
    return out or None
def block(phi):
    lits = []
    for i in I:
        M = [p for p in range(N) if phi[p] == i]; cu, ca = forbidden(i)
        lits += [chainvar(K, False) for K in itertools.combinations(M, cu)] if cu >= 2 else []
        lits += [chainvar(K, True) for K in itertools.combinations(M, ca)] if ca >= 2 else []
    extra.append(lits)
t0 = time.time(); log = open(os.path.join(WD, 'log.txt'), 'a')
def say(s): print(s, flush=True); log.write(s + '\n'); log.flush()
say(f'GD({A},{B};{n}){FORCE} N={N}: classes {I}, bounds {[comb(n - 2, i) for i in I]}, sum {sum(comb(n - 2, i) for i in I)}')
PF = os.path.join(WD, 'parts.txt')
if os.path.exists(PF):
    old = [l.strip() for l in open(PF) if l.strip()]
    for l in old: block([int(c) for c in l])
for it in range(MAXIT):
    val = cadical(base + extra, nv, os.path.join(WD, 'outer.cnf'))
    if val is None: say(f'N={N}: HOLDS (UNSAT after {it} its, {time.time()-t0:.0f}s)'); break
    phis = partition(val)
    if phis is None:
        open(os.path.join(WD, 'ce.txt'), 'w').write(''.join('1' if O[t] in val else '0' for t in sorted(O)))
        say(f'N={N}: COUNTEREXAMPLE at it {it}, bits saved'); break
    with open(PF, 'a') as fo:
        for phi in phis: block(phi); fo.write(''.join(map(str, phi)) + chr(10))
    if it % 50 == 0: say(f'it {it} vars {nv} {time.time()-t0:.0f}s')
