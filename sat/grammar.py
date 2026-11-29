# Random "composition-grammar" point sets: S -> point | A (+)_r B, r in {10, 01, 00, 11}
#   (r = (o(a,a',b), o(a,b,b')) for a,a' in A left, b,b' in B right; all four rules are realizable when A, B are).
# Longest cup/cap and largest convex polygon follow from the parts:
#   00: cup=cA+cB, cap=max(dA,dB,2), gon=max(gA,gB,cA+cB)     11: mirror (caps add)
#   10 (A deep below B): cup=max(cA,1+cB), cap=max(dB,dA+1), gon=max(gA,gB,dA+cB)     01: mirror
# Samples extremal sets (max size with cup<=c, cap<=d, no n-gon) and tests D(n) and D'(n) by SAT.
# usage: python grammar.py n samples seed [near]   (near = prob. of taking a non-optimal split)
import sys, random, itertools, subprocess, os
from functools import lru_cache
n, SAMPLES, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); NEAR = float(sys.argv[4]) if len(sys.argv) > 4 else 0.0
random.seed(SEED); g = n - 1; HERE = os.path.dirname(os.path.abspath(__file__)); PY = sys.executable
def options(c, d):                         # (rule, (cA,dA), (cB,dB)) with all resulting bounds respected
    out = []
    for cA in range(1, c):                 # 00: cups add; crossing caps have 2 points => needs d >= 2
        cB = min(c, g) - cA
        if cB >= 1 and d >= 2: out.append(('00', (cA, d), (cB, d)))
    for dA in range(1, d):                 # 11: caps add; needs c >= 2
        dB = min(d, g) - dA
        if dB >= 1 and c >= 2: out.append(('11', (c, dA), (c, dB)))
    for dA in range(1, d):                 # 10: A cap <= dA <= d-1, B cup <= min(c-1, g-dA)
        cB = min(c - 1, g - dA)
        if cB >= 1: out.append(('10', (c, dA), (cB, d)))
    for cA in range(1, c):                 # 01: A cup <= cA <= c-1, B cap <= min(d-1, g-cA)
        dB = min(d - 1, g - cA)
        if dB >= 1: out.append(('01', (cA, d), (c, dB)))
    return out
@lru_cache(None)
def F(c, d):
    if c < 1 or d < 1: return 0
    best = 1
    for r, a, b in options(c, d):
        if F(*a) and F(*b): best = max(best, F(*a) + F(*b))
    return best
def sample(c, d):                          # returns (N, o, cup, cap, gon)
    opts = [(r, a, b) for r, a, b in options(c, d) if F(*a) and F(*b)]
    good = [x for x in opts if F(*x[1]) + F(*x[2]) == F(c, d)]
    if F(c, d) == 1 or not opts: return (1, {}, 1, 1, 1)
    r, a, b = random.choice(opts if (random.random() < NEAR and opts) else good)
    A, B = sample(*a), sample(*b)
    NA, oA, cA, dA, gA = A; NB, oB, cB, dB, gB = B; N = NA + NB; s1, s2 = int(r[0]), int(r[1])
    o = {}
    for t in itertools.combinations(range(N), 3):
        k = sum(x >= NA for x in t)
        o[t] = oA[t] if k == 0 else oB[tuple(x - NA for x in t)] if k == 3 else (s1 if k == 1 else s2)
    if r == '00': cu, ca, go = cA + cB, max(dA, dB, 2), max(gA, gB, cA + cB)
    elif r == '11': cu, ca, go = max(cA, cB, 2), dA + dB, max(gA, gB, dA + dB)
    elif r == '10': cu, ca, go = max(cA, 1 + cB), max(dB, dA + 1), max(gA, gB, dA + cB)
    else: cu, ca, go = max(cB, cA + 1), max(dA, 1 + dB), max(gA, gB, cA + dB)
    return (N, o, cu, ca, go)
def check(script, o, N):
    bf = os.path.join(HERE, f'gr_{os.getpid()}.bits'); open(bf, 'w').write(''.join(str(o[t]) for t in itertools.combinations(range(N), 3)))
    r = subprocess.run([PY, '-X', 'utf8', os.path.join(HERE, script), bf, str(N), str(n)] + ([str(n)] * 0), capture_output=True, text=True)
    os.remove(bf); return r.stdout.strip()
print(f'n={n}: grammar max size F({g},{g}) = {F(g, g)} (2^(n-2) = {2 ** (n - 2)})', flush=True)
stats = {}; seen = set()
for it in range(SAMPLES):
    N, o, cu, ca, go = sample(g, g)
    key = ''.join(str(o[t]) for t in itertools.combinations(range(N), 3))
    if key in seen: continue
    seen.add(key)
    dp = check('dprime_check.py', o, N)
    hasD = None
    if dp.startswith('NO'):
        bf = f'../gdpart/grammar_Dprime_ce_{n}_{SEED}_{it}.txt'; open(bf, 'w').write(key)
        print(f"sample {it}: N={N} gon {go}: NO D'({n}) partition -> saved {bf}", flush=True)
    elif not dp.startswith("D'"): print('unexpected:', dp[:200], flush=True); continue
    else:
        part = dp.split()[2]; sw = dp.split()[4]
        stats[sw] = stats.get(sw, 0) + 1
    if len(seen) % 20 == 0: print(f'{len(seen)} distinct sets (N={N}), all with D\': swap patterns {dict(sorted(stats.items()))}', flush=True)
print(f'done: {len(seen)} distinct sets; swap patterns {dict(sorted(stats.items()))}')
