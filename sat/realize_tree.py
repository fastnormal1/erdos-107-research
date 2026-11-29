# Exact realization of a signotope by its interval-module tree (see modules.py):
#   realize(S) = realize(S' = S with module K shrunk to its endpoints) + a tiny flattened affine copy of realize(K)
#   placed at K[0] along the direction K[0] -> K[-1].  Prime pieces of 3 points are trivial, larger ones via realize.py.
# All coordinates are Fractions; the final set is checked EXACTLY against the target orientation of every triple.
# usage: python realize_tree.py bits.txt N out_points.txt
import sys, itertools, subprocess, os
from fractions import Fraction as F
BITS, N, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3]
PY = sys.executable; HERE = os.path.dirname(os.path.abspath(__file__))
o0 = {t: int(c) for t, c in zip(itertools.combinations(range(N), 3), open(BITS).read().strip())}
det = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def ok(P, labels):                        # exact check of all triples among labels (sorted by label)
    return all((det(P[a], P[b], P[c]) > 0) == (o0[a, b, c] == 1) and det(P[a], P[b], P[c]) != 0
               for a, b, c in itertools.combinations(labels, 3)) and all(P[a][0] < P[b][0] for a, b in zip(labels, labels[1:]))
def is_module(P, K):
    ks = set(K); out = [p for p in P if p not in ks]
    for p in out:
        if len({o0[tuple(sorted((p, k, l)))] for k, l in itertools.combinations(K, 2)}) > 1: return False
    for p, q in itertools.combinations(out, 2):
        if len({o0[tuple(sorted((p, q, k)))] for k in K}) > 1: return False
    return True
def prime(labels):                        # realize a prime piece
    n = len(labels)
    if n <= 2: return {l: (F(i), F(0)) for i, l in enumerate(labels)}
    if n == 3:
        a, b, c = labels; return {a: (F(0), F(0)), b: (F(1), F(1 if o0[a, b, c] == 0 else -1)), c: (F(2), F(0))}
    sub = ''.join(str(o0[tuple(labels[i] for i in t)]) for t in itertools.combinations(range(n), 3))
    bf, pf = os.path.join(HERE, f'rt_{os.getpid()}.bits'), os.path.join(HERE, f'rt_{os.getpid()}.pts')
    open(bf, 'w').write(sub)
    for tr in range(20):
        subprocess.run([PY, '-X', 'utf8', os.path.join(HERE, 'realize.py'), str(n), bf, '400000', pf], capture_output=True, env={**os.environ, 'REALIZE_XORDER': '1'})
        if os.path.exists(pf):
            pts = [tuple(F(v) for v in l.split()) for l in open(pf) if l.strip()]; os.remove(pf)
            P = dict(zip(labels, pts))
            if ok(P, labels): os.remove(bf); return P
    raise SystemExit(f'prime piece {labels} not realized')
def realize(labels, depth=0):
    for L in range(len(labels) - 1, 2, -1):
        for s in range(len(labels) - L + 1):
            K = labels[s:s + L]
            if is_module(labels, K): break
        else: continue
        break
    else:
        P = prime(labels); print('  ' * depth + f'prime {len(labels)}: realized', flush=True); return P
    rest = [p for p in labels if p not in K[1:-1]]
    print('  ' * depth + f'{len(labels)}: module {K[0]}..{K[-1]}', flush=True)
    PQ, PK = realize(rest, depth + 1), realize(K, depth + 1)
    c = PQ[K[0]]; d = (PQ[K[-1]][0] - c[0], PQ[K[-1]][1] - c[1]); dp = (-d[1], d[0])
    r0 = PK[K[0]]; span = max(abs(PK[k][i] - r0[i]) for k in K for i in (0, 1)) or F(1)
    for e in range(1, 60):
        eps, dl = F(1, 10 ** e) / span, F(1, 10 ** e)
        P = dict(PQ)
        for k in K:
            X, Y = PK[k][0] - r0[0], PK[k][1] - r0[1]
            P[k] = (c[0] + eps * (X * d[0] + dl * Y * dp[0]), c[1] + eps * (X * d[1] + dl * Y * dp[1]))
        if ok(P, labels): return P
    raise SystemExit(f'substitution failed for module {K}')
P = realize(list(range(N)))
assert ok(P, list(range(N)))
open(OUT, 'w').write('\n'.join(f'{P[i][0]} {P[i][1]}' for i in range(N)) + '\n')
print(f'REALIZED all {N} points exactly -> {OUT}')
