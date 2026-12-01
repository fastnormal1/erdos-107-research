# Move Lemma with the mirrored partition.  S avoids a 6-cap and a convex heptagon (signotope on N points).
# Partition P (Schroeder Thm 3.2): p(x) = least-slope neighbour, U = {p(x) > x}, L = {p(x) < x}, G = points of U ending a
# 5-cup in U and starting a 4-cap in U, H = L u G (no 6-cup), R = U \ G (no 5-cap, no junction).
# Partition P' = the same construction on the mirror image x -> -x (cups stay cups, order reversed), so R' has no 5-cap
# and no reversed junction (starts a 5-cup and ends a 4-cap); |R'| <= D7 by symmetry.
# If |S| = C7 + D7 then |H| = |H'| = C7 and |R| = |R'| = D7, and no single move is valid in either partition.
# Options:  SIDES = which failure families to impose, any of  R (every x in R fails: H + x has a 6-cup),
#           H (every h in H fails: R + h has a 5-cap or a junction), r, h = the same for P'.  Default RHrh.
#           EQ=1  |R| = |R'|;   E5=1  both R and R' have >= 5 six-cup endpoints.
# usage: python mirror.py N [seconds]   -> SAT / UNSAT (+ model bits in OUT)
import sys, os, itertools, subprocess, time
N = int(sys.argv[1]); LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 280
SIDES = os.environ.get('SIDES', 'RHrh'); CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
V = {}; cl = []
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
def new(): return var('aux', len(V))
c = lambda i, j, k: var('c', i, j, k)
R3 = range(N)
for a, b, cc, d in itertools.combinations(R3, 4):
    s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
    for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
for col, Lm in ((1, 6), (0, 5)):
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
        for lc, ld in ((6, 3), (5, 4), (4, 5)):
            for x in ends.get((1, lc, p, q), []):
                for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
true_ = new(); cl.append([true_])
def AND(*lits):
    t = new(); cl.append([t] + [-l for l in lits])
    for l in lits: cl.append([-t, l])
    return t
def OR(lits):
    t = new(); cl.append([-t] + list(lits))
    for l in lits: cl.append([t, -l])
    return t

def build(tag, C):
    """Partition of the signotope whose cup literal of i < j < k is C(i, j, k); adds the failure clauses."""
    def less(x, z, y):
        if z > x and y > x: return C(x, z, y) if z < y else -C(x, y, z)
        if z > x and y < x: return -C(y, x, z)
        if z < x and y > x: return C(z, x, y)
        return -C(y, z, x) if y < z else C(z, y, x)
    u = {x: var(tag, 'u', x) for x in R3}
    for x in R3:
        W = {z: var(tag, 'w', x, z) for z in R3 if z != x}
        cl.append(list(W.values()))
        for z1, z2 in itertools.combinations(W, 2): cl.append([-W[z1], -W[z2]])
        for z in W:
            for y in W:
                if y != z: cl.append([-W[z], less(x, z, y)])
            cl.append([-W[z], u[x]] if z > x else [-W[z], -u[x]])
    A = {(2, j, l): AND(u[j], u[l]) for j, l in itertools.combinations(R3, 2)}
    for k in range(3, 6):
        for j, l in itertools.combinations(R3, 2):
            ts = [AND(A[k - 1, i, j], C(i, j, l)) for i in range(j)]
            A[k, j, l] = AND(u[l], OR(ts)) if ts else AND(u[l], -u[l])
    Cs = {(2, i, j): AND(u[i], u[j]) for i, j in itertools.combinations(R3, 2)}
    for k in range(3, 5):
        for i, j in itertools.combinations(R3, 2):
            ts = [AND(-C(i, j, l), Cs[k - 1, j, l]) for l in range(j + 1, N)]
            Cs[k, i, j] = AND(u[i], OR(ts)) if ts else AND(u[i], -u[i])
    g = {}; r = {}
    for x in R3:
        e5 = [A[5, j, x] for j in range(x)]; s4 = [Cs[4, x, j] for j in range(x + 1, N)]
        g[x] = AND(u[x], OR(e5), OR(s4)) if e5 and s4 else AND(u[x], -u[x])
        r[x] = AND(u[x], -g[x])
    h = {x: -r[x] for x in R3}
    def gchain(name, M, col, k_len, anchor):
        Y = {}
        for a, b in itertools.combinations(R3, 2):
            y = var(tag, name, 2, a, b); cl.append([-y, M(a) if anchor == 'end' else M(b)]); Y[2, a, b] = y
        for k in range(3, k_len + 1):
            for a, b in itertools.combinations(R3, 2):
                y = var(tag, name, k, a, b); ors = []
                for z in (range(a) if anchor == 'end' else range(b + 1, N)):
                    t = new(); ors.append(t)
                    if anchor == 'end': cl.append([-t, Y[k - 1, z, a]]); lit = C(z, a, b)
                    else: cl.append([-t, Y[k - 1, b, z]]); lit = C(a, b, z)
                    cl.append([-t, lit if col else -lit])
                cl.append([-y, M(a) if anchor == 'end' else M(b)]); cl.append([-y] + ors) if ors else cl.append([-y]); Y[k, a, b] = y
        return Y
    big = tag == 'P'
    if ('R' if big else 'r') in SIDES:          # every x in R: H + x has a 6-cup (it contains x)
        for x in R3:
            Mx = lambda y, x=x: true_ if y == x else h[y]
            CX = gchain(('rx', x), Mx, 1, 6, 'end'); wit = []
            for j, l in itertools.combinations(R3, 2):
                t = new(); wit.append(t); cl.append([-t, CX[6, j, l]]); cl.append([-t, Mx(l)])
            cl.append([-r[x]] + wit)
    if ('H' if big else 'h') in SIDES:          # every h in H: R + h has a 5-cap or a junction point
        for h0 in R3:
            M = lambda y, h0=h0: true_ if y == h0 else r[y]
            CP = gchain(('cp', h0), M, 0, 5, 'end'); CU = gchain(('cu', h0), M, 1, 5, 'end'); CS = gchain(('cs', h0), M, 0, 4, 'start')
            wit = []
            for j, l in itertools.combinations(R3, 2):
                t = new(); wit.append(t); cl.append([-t, CP[5, j, l]]); cl.append([-t, M(l)])
            for v in R3:
                e5 = [CU[5, j, v] for j in range(v)]; s4 = [CS[4, v, l] for l in range(v + 1, N)]
                if e5 and s4: t = new(); wit.append(t); cl.append([-t, M(v)]); cl.append([-t] + e5); cl.append([-t] + s4)
            cl.append([r[h0]] + wit)
    if os.environ.get('E5') == '1':             # >= 5 six-cup endpoints inside R
        YR = gchain('yr', lambda y: r[y], 1, 6, 'end'); q = []
        for x in R3:
            ends_ = [YR[6, j, x] for j in range(x)]
            if ends_: t = new(); q.append(t); cl.append([-t, r[x]]); cl.append([-t] + ends_)
        from etvhit import atmost
        c2, nv2 = atmost([-t for t in q], len(q) - 5, len(V)); cl.extend(c2)
        for i in range(len(V) + 1, nv2 + 1): V[('cnt', tag, i)] = i
    return u, g, r
uP, gP, rP = build('P', c)
mir = lambda i, j, k: c(N - 1 - k, N - 1 - j, N - 1 - i)
uQ, gQ, rQ = build('Q', mir)                   # labels of Q are mirrored: Q-point i is S-point N-1-i
if os.environ.get('EQ') == '1':                # |R| = |R'| via two unary counters
    def counter(lits, tag):
        prev = {0: true_}
        for i, x in enumerate(lits):
            cur = {0: true_}
            for j in range(1, i + 2):
                t = var('cntr', tag, i, j)
                a = prev.get(j); b = prev.get(j - 1)
                # t <-> a or (b and x)
                if a is not None: cl.append([t, -a])
                cl.append([t, -b, -x])
                cl.append([-t] + ([a] if a is not None else []) + [b])
                cl.append([-t] + ([a] if a is not None else []) + [x])
                cur[j] = t
            prev = cur
        return prev
    cp = counter([rP[x] for x in R3], 'P'); cq = counter([rQ[x] for x in R3], 'Q')
    for j in range(1, N + 1): cl.append([-cp[j], cq[j]]); cl.append([cp[j], -cq[j]])
nv = len(V)
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'mirror_{os.getpid()}.cnf')
with open(TMP, 'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n'); f.write(''.join(' '.join(map(str, cc)) + ' 0\n' for cc in cl))
mb = os.path.getsize(TMP) / 1e6
t0 = time.time()
try:
    p = subprocess.run([CAD, '-q'] + os.environ.get('CADOPT', '').split() + [TMP], capture_output=True, text=True, timeout=LIM); rc = p.returncode
except subprocess.TimeoutExpired:
    p = None; rc = -1
os.remove(TMP)
res = {10: 'SAT', 20: 'UNSAT'}.get(rc, f'UNKNOWN (limit {LIM}s)')
print(f'N={N} SIDES={SIDES} EQ={os.environ.get("EQ", "0")} E5={os.environ.get("E5", "0")}: {res} ({time.time() - t0:.0f} s, {nv} vars, {len(cl)} clauses, {mb:.0f} MB)', flush=True)
if rc == 10:
    val = set()
    for line in p.stdout.splitlines():
        if line.startswith('v '): val.update(int(x) for x in line[2:].split())
    bits = ' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(R3, 3))
    open(os.environ.get('OUT', f'mirror_N{N}.txt'), 'w').write(bits + '\n')
    print(' R =', [x for x in R3 if rP[x] in val], " R' =", sorted(N - 1 - x for x in R3 if rQ[x] in val))
