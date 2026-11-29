# Direct, independent encoding of Baek's SET-THEORETIC ETV (Conjecture 4, weak gons) for small cases.
# A configuration = any red/blue colouring of the triples of [N] (blue = cup, red = cap; no geometry).
# k-cup / k-cap = blue / red monotone path v1<...<vk (all consecutive triples blue / red).
# weak n-gon = a red p-path and a blue q-path with the same two end vertices, p + q = n + 2 (interiors may overlap).
# Asks: is there a colouring of N points with no a-cap, no b-cup and no weak n-gon?   (ETV value: sum_{i=n-b}^{a-2} C(n-2,i))
# Path indicators are forced TRUE when a path exists (one-directional), so SAT = genuine colouring, UNSAT = none exists.
# usage: python etvdirect.py n a b N [timeout_s]
import sys, itertools, subprocess, os, time
from math import comb
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'

def build(n, a, b, N, gon=True):
    V = {}; cl = []
    def var(*k):
        if k not in V: V[k] = len(V) + 1
        return V[k]
    T = list(itertools.combinations(range(N), 3))
    for t in T: var('x', *t)
    TRUE = var('T'); cl.append([TRUE])
    def col(c, u, v, w): return V[('x', u, v, w)] if c == 'B' else -V[('x', u, v, w)]
    def P(c, x, u, v, l): return TRUE if l == 2 else var(c, x, u, v, l)   # c-path of l vertices from x, last two u,v
    X = {}
    for c, L in (('B', b), ('R', a)):
        for x in range(N):
            for l in range(2, L):
                for u, v, w in T:
                    if u < x or (l == 2 and u != x) or (l > 2 and u == x): continue
                    cl.append([-P(c, x, u, v, l), -col(c, u, v, w), P(c, x, v, w, l + 1)])
        for x, y in itertools.combinations(range(N), 2):
            for l in range(2, L + 1):
                if l == 2: X[c, x, y, 2] = TRUE; continue
                if y - x < l - 1: continue
                z = var(c + 'X', x, y, l); X[c, x, y, l] = z
                for u in range(x + 1, y): cl.append([-P(c, x, u, y, l), z])
    for x, y in itertools.combinations(range(N), 2):
        if ('B', x, y, b) in X: cl.append([-X['B', x, y, b]])                # no b-cup
        if ('R', x, y, a) in X: cl.append([-X['R', x, y, a]])                # no a-cap
        if not gon: continue
        for p in range(2, a):
            q = n + 2 - p
            if 2 <= q < b and ('R', x, y, p) in X and ('B', x, y, q) in X:
                cl.append([-X['R', x, y, p], -X['B', x, y, q]])               # no weak (p,q)-gon
    return V, cl, T

def weak_gons(bits, N, n, a, b):
    """brute force: list of (x,y,p,q) with a red p-path and a blue q-path from x to y, p+q = n+2 (bits[t]=True: blue)"""
    out = []
    for c, L in ((True, b), (False, a)):
        pass
    lens = {}
    for c in (True, False):
        Pp = {}
        for x in range(N):
            for v in range(x + 1, N): Pp[x, x, v] = {2}
        for u, v, w in itertools.combinations(range(N), 3):
            if bits[u, v, w] != c: continue
            for x in range(u + 1):
                if (x, u, v) in Pp: Pp.setdefault((x, v, w), set()).update(l + 1 for l in Pp[x, u, v])
        for (x, u, y), ls in Pp.items(): lens.setdefault((c, x, y), set()).update(ls)
    for x, y in itertools.combinations(range(N), 2):
        for p in lens.get((False, x, y), ()):
            if n + 2 - p in lens.get((True, x, y), ()): out.append((x, y, p, n + 2 - p))
    return out

def longest(bits, N):
    res = {}
    for c in (True, False):
        L = {}
        for u, v in itertools.combinations(range(N), 2):
            L[u, v] = 2 + 0
        for v in range(N):
            for u in range(v):
                L[u, v] = max([2] + [L[w, u] + 1 for w in range(u) if bits[w, u, v] == c])
        res[c] = max(L.values())
    return res

if __name__ == '__main__':
    n, a, b, N = map(int, sys.argv[1:5]); TO = int(sys.argv[5]) if len(sys.argv) > 5 else 240
    V, cl, T = build(n, a, b, N)
    tmp = os.path.join(os.path.dirname(os.path.abspath(__file__)), f'etvd_{n}_{a}_{b}_{N}_{os.getpid()}.cnf')
    with open(tmp, 'w') as f:
        f.write(f'p cnf {len(V)} {len(cl)}\n'); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    t0 = time.time()
    try: r = subprocess.run([CAD, '-q', tmp], capture_output=True, text=True, timeout=TO); rc = r.returncode
    except subprocess.TimeoutExpired: rc = None
    os.remove(tmp)
    etv = sum(comb(n - 2, i) for i in range(max(0, n - b), a - 1))
    print(f'weak set-theoretic ({n},{a},{b}) N={N} [ETV value {etv}] vars={len(V)} clauses={len(cl)} ->',
          {10: 'SAT', 20: 'UNSAT', None: 'TIMEOUT'}.get(rc, rc), f'{time.time() - t0:.1f}s', flush=True)
    if rc == 10:                                                         # save + brute-force re-check the witness
        val = set()
        for line in r.stdout.splitlines():
            if line.startswith('v '): val.update(int(v) for v in line[2:].split())
        bits = {t: V[('x',) + t] in val for t in T}
        lc = longest(bits, N)
        g = weak_gons(bits, N, n, a, b)
        print(f'  re-check: longest cup {lc[True]}, longest cap {lc[False]}, weak {n}-gons {len(g)}')
        os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'etv_ce'), exist_ok=True)
        out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'etv_ce', f'w_{n}_{a}_{b}_{N}.txt')
        open(out, 'w').write(''.join('1' if bits[t] else '0' for t in T) + chr(10)); print('  witness ->', out)
