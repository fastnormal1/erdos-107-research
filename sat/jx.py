# Right half of Lemma J2: which orientation patterns can L points w_1 < ... < w_L (L = 1 or 2) have towards x1 < x2 < x3,
# when S has no convex 7-gon and no 6-cap, and each x_i is the first point of a 6-cup avoiding {x1, x2, x3}?
# Points: w's = 0..L-1, x1 = L (every other point lies after x1).  WLOG (deleting points keeps the hypotheses) every point
# is a w, an x or on one of the three out-cups, so S has at most L + 3 + 15 points and the scan over N is exhaustive.
# Pattern = orientation of every triple with at least one w and at least one x, plus (x1, x2, x3); projected all-SAT.
# usage: python jx.py L Nmax [seconds per call]   -> writes jx_L{L}.txt (one allowed pattern per line, triples listed first)
import sys, os, itertools, subprocess, time
L = int(sys.argv[1]); NMAX = int(sys.argv[2]); LIM = int(sys.argv[3]) if len(sys.argv) > 3 else 280
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'jx_{os.getpid()}.cnf')
def build(N):
    V = {}; cl = []
    def var(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    c = lambda i, j, k: var('c', i, j, k)
    R3 = range(N)
    for t in itertools.combinations(R3, 3): c(*t)
    for a, b, cc, d in itertools.combinations(R3, 4):
        s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
        for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
    LIMS = {1: 6, 0: 5}
    for col in (1, 0):
        Lm = LIMS[col]
        for p in R3:
            for j in range(p + 1, N): var('S', col, 2, p, p, j)
            for k in range(3, Lm + 2):
                for i in range(p + 1, N):
                    for j in range(i + 1, N):
                        for h in range(p, i):
                            if ('S', col, k - 1, p, h, i) not in V: continue
                            lit = c(h, i, j) if col else -c(h, i, j)
                            if k == Lm + 1: cl.append([-V['S', col, k - 1, p, h, i], -lit])
                            else: cl.append([-V['S', col, k - 1, p, h, i], -lit, var('S', col, k, p, i, j)])
    for p in R3:
        for j in range(p + 1, N): cl.append([V['S', 1, 2, p, p, j]]); cl.append([V['S', 0, 2, p, p, j]])
    ends = {}
    for k_, v_ in list(V.items()):
        if k_[0] == 'S': ends.setdefault((k_[1], k_[2], k_[3], k_[5]), []).append(v_)
    for p in R3:
        for q in range(p + 1, N):
            for lc in range(3, 7):
                ld = 9 - lc
                if not (3 <= ld <= LIMS[0]): continue
                for x in ends.get((1, lc, p, q), []):
                    for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
    P = {}
    def slot(name, k, rng):
        lits = {x: var('P', name, k, x) for x in rng}; P[name, k] = lits
        cl.append(list(lits.values()))
        for x, y in itertools.combinations(rng, 2): cl.append([-lits[x], -lits[y]])
    def increasing(s1, s2):
        for x in P[s1]:
            for y in P[s2]:
                if y <= x: cl.append([-P[s1][x], -P[s2][y]])
    def cuptriple(s1, s2, s3):
        for x in P[s1]:
            for y in P[s2]:
                for z in P[s3]:
                    if x < y < z: cl.append([-P[s1][x], -P[s2][y], -P[s3][z], c(x, y, z)])
    xs = range(L, N)
    slot('X', 1, [L]); slot('X', 2, xs); slot('X', 3, xs)
    increasing(('X', 1), ('X', 2)); increasing(('X', 2), ('X', 3))
    isx = {x: var('isx', x) for x in xs}
    for x in xs:
        on = [P['X', k][x] for k in (1, 2, 3) if x in P['X', k]]
        cl.append([-isx[x]] + on)
        for l in on: cl.append([isx[x], -l])
    onout = {x: [] for x in xs}
    for s in (1, 2, 3):
        o = f'O{s}'
        for k in range(1, 6): slot(o, k, xs)
        seq = [('X', s)] + [(o, k) for k in range(1, 6)]
        for i in range(5): increasing(seq[i], seq[i + 1])
        for i in range(4): cuptriple(seq[i], seq[i + 1], seq[i + 2])
        for k in range(1, 6):
            for x in xs: cl.append([-P[o, k][x], -isx[x]]); onout[x].append(P[o, k][x])
    for x in xs: cl.append([isx[x]] + onout[x])          # MIN
    return V, cl, P
# projected variables: triples among {w's} u {x1, x2, x3} that contain a w and an x, plus (x1, x2, x3).
# The x2, x3 positions vary with the model, so the pattern is read off the model and blocked by slot literals.
names = [f'w{i}' for i in range(L)] + ['x1', 'x2', 'x3']
trip = [t for t in itertools.combinations(range(L + 3), 3) if any(i < L for i in t) and any(i >= L for i in t)] + [(L, L + 1, L + 2)]
found = {}
t0 = time.time()
for N in range(L + 3 + 5, NMAX + 1):
    V, cl, P = build(N)
    xpos = lambda m: [L] + [next(x for x in P['X', k] if P['X', k][x] in m) for k in (2, 3)]
    # orientation of a named triple under concrete positions: c(i, j, k) for the sorted positions
    extra = []
    for pat in found:                                    # block patterns already known, for every placement of x2, x3
        for p2 in range(L + 1, N):
            for p3 in range(p2 + 1, N):
                pos = list(range(L)) + [L, p2, p3]
                cls = [-P['X', 2][p2], -P['X', 3][p3]]
                for t, b in zip(trip, pat):
                    v = V['c', pos[t[0]], pos[t[1]], pos[t[2]]]; cls.append(-v if b == '1' else v)
                extra.append(cls)
    while True:
        with open(TMP, 'w') as f:
            f.write(f'p cnf {len(V)} {len(cl) + len(extra)}\n')
            f.write(''.join(' '.join(map(str, cc)) + ' 0\n' for cc in cl + extra))
        p = subprocess.run([CAD, '-q', TMP], capture_output=True, text=True, timeout=LIM)
        if p.returncode != 10: break
        m = {int(x) for ln in p.stdout.splitlines() if ln.startswith('v') for x in ln.split()[1:] if int(x) > 0}
        pos = list(range(L)) + xpos(m)
        pat = ''.join('1' if V['c', pos[t[0]], pos[t[1]], pos[t[2]]] in m else '0' for t in trip)
        found[pat] = N
        for p2 in range(L + 1, N):
            for p3 in range(p2 + 1, N):
                pp = list(range(L)) + [L, p2, p3]
                cls = [-P['X', 2][p2], -P['X', 3][p3]]
                for t, b in zip(trip, pat):
                    v = V['c', pp[t[0]], pp[t[1]], pp[t[2]]]; cls.append(-v if b == '1' else v)
                extra.append(cls)
    print(f'N={N}: {"UNSAT" if p.returncode == 20 else "TIMEOUT"} after blocking, {len(found)} patterns so far ({time.time() - t0:.0f} s)', flush=True)
    if p.returncode != 20: print('INCOMPLETE'); break
os.remove(TMP) if os.path.exists(TMP) else None
with open(f'jx_L{L}.txt', 'w') as f:
    f.write('# ' + ' '.join(''.join(names[i] for i in t) for t in trip) + '\n')
    for pat, N in sorted(found.items()): f.write(f'{pat} {N}\n')
print(len(found), 'patterns:', ' '.join(sorted(found)))
