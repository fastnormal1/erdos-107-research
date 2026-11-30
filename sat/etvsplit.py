# ETV maximal case (n = a+b-4) for ARBITRARY 2-colourings of triples: no a-cup, no b-cap, and no (a-1)-cup and (b-1)-cap
# with the same endpoints p < q.  ETV value g(a,b) = C(a+b-4, a-2) - C(a+b-6, a-3), satisfies g(a,b) = g(a-1,b) + g(a,b-1).
# Question: does every such set split as X + Y with X of type (a-1,b) and Y of type (a,b-1)?  (=> theorem by induction)
# usage: python etvsplit.py a b N models [seed]      generate models, test split existence and candidate rules
import sys, itertools, subprocess, random, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
TMP = os.path.join(os.environ.get('TEMP', '.'), 'etvsplit_%d.cnf' % os.getpid())

def solve(cls, nv, seed=0):
    with open(TMP, 'w') as f:
        f.write(f'p cnf {nv} {len(cls)}\n'); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    to = float(os.environ['SOLVE_TIMEOUT']) if os.environ.get('SOLVE_TIMEOUT') else None
    try: r = subprocess.run([CAD, '-q', f'--seed={seed}', TMP], capture_output=True, text=True, timeout=to)
    except subprocess.TimeoutExpired: raise RuntimeError(f'cadical: no answer within {to} s')
    # 20 = UNSAT; anything else (killed solver, timeout) must not be read as UNSAT
    if r.returncode == 20: return None
    if r.returncode != 10: raise RuntimeError(f'cadical exit {r.returncode}: no answer')
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v '): val.update(int(x) for x in line[2:].split())
    return val

def gen_cnf(N, a, b):
    V = {}
    def var(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    cl = []
    chi = lambda i, j, k: var('c', i, j, k)          # true = cup
    # S[col,k,p,i,j]: chain of colour col (1 cup / 0 cap) with k points, start p, last two i<j (forward implications)
    for col, L in ((1, a - 1), (0, b - 1)):
        for p in range(N):
            for j in range(p + 1, N):
                var('S', col, 2, p, p, j)
            for k in range(3, L + 2):
                for i in range(p + 1, N):
                    for j in range(i + 1, N):
                        for h in range(p, i):
                            if ('S', col, k - 1, p, h, i) not in V: continue
                            lit = chi(h, i, j) if col else -chi(h, i, j)
                            if k == L + 1: cl.append([-V['S', col, k - 1, p, h, i], -lit])      # forbidden length
                            else: cl.append([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
    for p in range(N):
        for j in range(p + 1, N): cl.append([V['S', 1, 2, p, p, j]]); cl.append([V['S', 0, 2, p, p, j]])
    ends = {}
    for k_, v_ in V.items():
        if k_[0] == 'S' and ((k_[1] == 1 and k_[2] == a - 1) or (k_[1] == 0 and k_[2] == b - 1)):
            ends.setdefault((k_[1], k_[3], k_[5]), []).append(v_)
    for p in range(N):
        for q in range(p + 1, N):
            for x in ends.get((1, p, q), []):
                for y in ends.get((0, p, q), []): cl.append([-x, -y])
    return cl, len(V), V

def chains(N, cup, col, L):
    # all chains of colour col with exactly L points (lists)
    if L == 1: return [[v] for v in range(N)]
    cur = [[i, j] for i in range(N) for j in range(i + 1, N)]
    for _ in range(L - 2):
        cur = [c + [w] for c in cur for w in range(c[-1] + 1, N) if cup[c[-2], c[-1], w] == col]
    return cur

def analyse(N, a, b, cup):
    A, B = a - 1, b - 1
    cupsA = chains(N, cup, 1, A); capsB = chains(N, cup, 0, B)
    cupsA1 = chains(N, cup, 1, A - 1); capsB1 = chains(N, cup, 0, B - 1)
    assert not chains(N, cup, 1, A + 1) and not chains(N, cup, 0, B + 1)
    by = lambda L: {(c[0], c[-1]) for c in L}
    def grp(L):
        d = {}
        for c in L: d.setdefault((c[0], c[-1]), []).append(c)
        return d
    gA, gB, gA1, gB1 = grp(cupsA), grp(capsB), grp(cupsA1), grp(capsB1)
    assert not (set(gA) & set(gB)), 'gon present'
    # constraints on y_v (true = Y): X-forbidden sets must contain a Y point; Y-forbidden sets must contain an X point
    needY = [set(c) for c in cupsA] + [set(c) | set(d) for e in gA1 if e in gB for c in gA1[e] for d in gB[e]]
    needX = [set(c) for c in capsB] + [set(c) | set(d) for e in gA if e in gB1 for c in gA[e] for d in gB1[e]]
    cls = [[v + 1 for v in s] for s in needY] + [[-(v + 1) for v in s] for s in needX]
    val = solve(cls, N)
    # local features
    c_end = [1] * N; d_end = [1] * N; c_st = [1] * N; d_st = [1] * N
    for col, L, arr_e, arr_s in ((1, A, c_end, c_st), (0, B, d_end, d_st)):
        for l in range(2, L + 1):
            for c in chains(N, cup, col, l):
                arr_e[c[-1]] = max(arr_e[c[-1]], l); arr_s[c[0]] = max(arr_s[c[0]], l)
    A1, B1 = A - 1, B - 1
    def gonset(LA, LB):
        gc, gd = grp(chains(N, cup, 1, LA)), grp(chains(N, cup, 0, LB))
        return [e for e in gc if e in gd]
    g1 = gonset(A - 1, B); g2 = gonset(A, B - 1)
    F = {
        'Ecup': [c_end[v] == A for v in range(N)], 'Scup': [c_st[v] == A for v in range(N)],
        'Ecap': [d_end[v] == B for v in range(N)], 'Scap': [d_st[v] == B for v in range(N)],
        'Ecup-': [c_end[v] >= A - 1 for v in range(N)], 'Scup-': [c_st[v] >= A - 1 for v in range(N)],
        'Ecap-': [d_end[v] >= B - 1 for v in range(N)], 'Scap-': [d_st[v] >= B - 1 for v in range(N)],
        'g1s': [any(e[0] == v for e in g1) for v in range(N)], 'g1e': [any(e[1] == v for e in g1) for v in range(N)],
        'g2s': [any(e[0] == v for e in g2) for v in range(N)], 'g2e': [any(e[1] == v for e in g2) for v in range(N)],
    }
    rules = {}
    names = list(F)
    for x in names:
        rules[x] = F[x]; rules['!' + x] = [not t for t in F[x]]
    for x, y in itertools.combinations(names, 2):
        rules[x + '|' + y] = [s1 or s2 for s1, s2 in zip(F[x], F[y])]
        rules[x + '&' + y] = [s1 and s2 for s1, s2 in zip(F[x], F[y])]
    for x, y in itertools.permutations(names, 2):
        rules[x + '&!' + y] = [s1 and not s2 for s1, s2 in zip(F[x], F[y])]
        rules[x + '|!' + y] = [s1 or not s2 for s1, s2 in zip(F[x], F[y])]
    rr = {}
    # 3-part test: P1 no (A-1)-cup, P2 no A-cup & no B-cap, P3 no (B-1)-cap  (=> |S| <= f(a-2,b)+f(a-1,b-1)+f(a,b-2) = g)
    xv = lambda v, i: 3 * v + i + 1
    c3 = [[xv(v, 0), xv(v, 1), xv(v, 2)] for v in range(N)] + [[-xv(v, i), -xv(v, j)] for v in range(N) for i, j in ((0, 1), (0, 2), (1, 2))]
    c3 += [[-xv(v, 0) for v in c] for c in chains(N, cup, 1, A - 1)] + [[-xv(v, 1) for v in c] for c in cupsA]
    c3 += [[-xv(v, 1) for v in c] for c in capsB] + [[-xv(v, 2) for v in c] for c in chains(N, cup, 0, B - 1)]
    rr['@3part'] = 0 if solve(c3, 3 * N) is not None else 1
    for nm, f in F.items():
        for mode in ('Y>=', 'Y<='):
            un = [[v + 1] for v in range(N) if f[v]] if mode == 'Y>=' else [[-(v + 1)] for v in range(N) if not f[v]]
            rr['@' + mode + nm] = 0 if solve(cls + un, N) is not None else 1
    for nm, y in rules.items():
        bad = sum(1 for s in needY if not any(y[v] for v in s)) + sum(1 for s in needX if all(y[v] for v in s))
        rr[nm] = bad
    return (val is not None), rr, (c_end, d_end, c_st, d_st), (needY, needX), val

if __name__ == '__main__':
    a, b, Nlo, Nhi, M = map(int, sys.argv[1:6]); seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    rnd = random.Random(seed); tot = {}; nsplit = [0, 0]; cache = {}
    for m in range(M):
        N = rnd.randint(Nlo, Nhi)
        if N not in cache: cache[N] = gen_cnf(N, a, b)
        base, nv, V = cache[N]
        tri = list(itertools.combinations(range(N), 3))
        for _ in range(30):
            fix = rnd.sample(tri, int(len(tri) * rnd.choice([0, 0.05, 0.1, 0.2, 0.3])))
            units = [[V[('c',) + t] if rnd.random() < 0.5 else -V[('c',) + t]] for t in fix]
            val = solve(base + units, nv, rnd.randrange(10 ** 6))
            if val is not None: break
        else: continue
        cup = {t: (1 if V[('c',) + t] in val else 0) for t in tri}
        ok, rr, feats, _, _ = analyse(N, a, b, cup)
        nsplit[ok] += 1
        for k_, v_ in rr.items(): tot[k_] = tot.get(k_, 0) + (v_ > 0)
    print(f'(a,b)=({a},{b}) N in [{Nlo},{Nhi}]: models {sum(nsplit)}, split exists {nsplit[1]}, NO split {nsplit[0]}')
    print('containment tests (models where NO split satisfies it):', sorted((k_, tot.get(k_, 0)) for k_ in tot if k_.startswith('@')))
    good = sorted((k_ for k_ in tot if not k_.startswith('@')), key=lambda k_: tot[k_])[:12]
    print('best rules (number of models violated):', [(k_, tot[k_]) for k_ in good])
