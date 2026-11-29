# Relaxed decomposition D'(n): classes C_0..C_{n-2}, class i either NORMAL (no (n-i)-cup, no (i+2)-cap) or
# SWAPPED (no (i+2)-cup, no (n-i)-cap).  Either way |C_i| <= C(n-2,i), so D'(n) still gives |S| <= 2^(n-2).
# The real 16-point D(6) counterexample (A + B composed with rule (0,0)) satisfies D'(6): B's classes are reflected.
# CEGAR as in dpart.py.  usage: python dprime.py n N [maxiter] [multi]   (workdir ../gdpart/dprime_n_N, resumable)
import sys, os, itertools, time
n_, N_ = int(sys.argv[1]), int(sys.argv[2]); MAXIT_ = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
MULTI_ = int(sys.argv[4]) if len(sys.argv) > 4 else 4
COMP_ = sys.argv[5] if len(sys.argv) > 5 and sys.argv[5] != '-' else ''   # 'NA:s1s2' composition structure
MOD_ = sys.argv[6] if len(sys.argv) > 6 else ''                          # 's:L,...' forced interval modules
WD_ = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gdpart', f'dprime_{n_}_{N_}'
                   + (f'_c{COMP_.replace(":", "_")}' if COMP_ else '') + (f'_m{MOD_.replace(":", "_").replace(",", "-")}' if MOD_ else ''))
src = open(__file__.replace('dprime.py', 'dpart.py'), encoding='utf8').read().split('def forbidden')[0]
sys.argv = [sys.argv[0], str(n_), str(N_), WD_, str(MAXIT_), str(MULTI_)]; exec(src)
n, N, WD, MAXIT, MULTI = n_, N_, WD_, MAXIT_, MULTI_
if COMP_:
    NA_, s12 = COMP_.split(':'); NA_ = int(NA_)
    for t in O:
        k = sum(x >= NA_ for x in t)
        if k in (1, 2): base.append([O[t]] if s12[k - 1] == '1' else [-O[t]])
def eq(x, y): base.extend([[-x, y], [x, -y]])
for spec in (MOD_.split(',') if MOD_ else []):
    s0, L0 = map(int, spec.split(':')); KK = list(range(s0, s0 + L0)); out_ = [p for p in range(N) if p not in KK]
    for p in out_:
        ref = O[tuple(sorted((p, KK[0], KK[1])))]
        for k, l in itertools.combinations(KK, 2): eq(O[tuple(sorted((p, k, l)))], ref)
    for p, q in itertools.combinations(out_, 2):
        for k in KK[1:]: eq(O[tuple(sorted((p, q, k)))], O[tuple(sorted((p, q, KK[0])))])
def forbidden(i, w): return (i + 2, n - i) if w else (n - i, i + 2)       # (cup length, cap length)
def chains(o, cap, L):
    out = []
    def dfs(ch):
        if len(ch) == L: out.append(ch); return
        for q in range(ch[-1] + 1, N):
            if len(ch) < 2 or o[ch[-2], ch[-1], q] == cap: dfs(ch + [q])
    for p in range(N): dfs([p])
    return out
K_ = n - 1
def partition(val):
    o = {t: (O[t] in val) for t in O}
    X = lambda p, i: p * K_ + i + 1; W = lambda i: N * K_ + i + 1
    cls = [[X(p, i) for i in range(K_)] for p in range(N)]
    cls += [[-X(p, i), -X(p, j)] for p in range(N) for i, j in itertools.combinations(range(K_), 2)]
    for i in range(K_):
        for w in (0, 1):
            cu, ca = forbidden(i, w); g = [W(i)] if w == 0 else [-W(i)]
            for K in chains(o, False, cu): cls.append(g + [-X(p, i) for p in K])
            for K in chains(o, True, ca): cls.append(g + [-X(p, i) for p in K])
    out = []
    for _ in range(MULTI):
        v = cadical(cls, N * K_ + K_, os.path.join(WD, 'inner.cnf'))
        if v is None: break
        phi = [next(i for i in range(K_) if X(p, i) in v) for p in range(N)]; ws = [int(W(i) in v) for i in range(K_)]
        out.append((phi, ws)); cls.append([-X(p, phi[p]) for p in range(N)] + [(-W(i) if ws[i] else W(i)) for i in range(K_)])
    return out or None
def block(phi, ws):
    lits = []
    for i in range(K_):
        M = [p for p in range(N) if phi[p] == i]; cu, ca = forbidden(i, ws[i])
        lits += [chainvar(K, False) for K in itertools.combinations(M, cu)]
        lits += [chainvar(K, True) for K in itertools.combinations(M, ca)]
    extra.append(lits)
t0 = time.time(); log = open(os.path.join(WD, 'log.txt'), 'a')
def say(s): print(s, flush=True); log.write(s + '\n'); log.flush()
say(f"D'({n}) N={N}")
PF = os.path.join(WD, 'parts.txt')
if os.path.exists(PF):
    for l in open(PF):
        if l.strip(): a, b = l.split(); block([int(c) for c in a], [int(c) for c in b])
for it in range(MAXIT):
    val = cadical(base + extra, nv, os.path.join(WD, 'outer.cnf'))
    if val is None: say(f"N={N}: D'({n}) HOLDS (UNSAT after {it} its, {time.time()-t0:.0f}s)"); break
    res = partition(val)
    if res is None:
        open(os.path.join(WD, 'ce.txt'), 'w').write(''.join('1' if O[t] in val else '0' for t in sorted(O)))
        say(f"N={N}: D'({n}) COUNTEREXAMPLE at it {it}, bits saved"); break
    with open(PF, 'a') as fo:
        for phi, ws in res: block(phi, ws); fo.write(''.join(map(str, phi)) + ' ' + ''.join(map(str, ws)) + chr(10))
    if it % 50 == 0: say(f'it {it} vars {nv} {time.time()-t0:.0f}s')
