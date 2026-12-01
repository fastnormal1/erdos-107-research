# Lemma EA (general G): an endpoint of a 6-cup in R never fails by type A.
# S: signotope, no convex 7-gon, no 6-cap; labels R / G / L with Schroeder's Thm 3.2 facts (as in gzero.py).
# D = (d1..d5, e) a 6-cup in R;  A = (g, h1..h4, e) a 6-cup with g in G and h1..h4 not in R;  g a junction of U:
# a 5-cup (w1..w4, g) and a 4-cap (g, v1, v2, v3) in U (WR=1: in R).  Every point is named (MIN), so at most 18 points.
# UNSAT for all N <= 18 = Lemma EA.   usage: python ea.py N [sec]   env WR=1, NOW=1 / NOV=1 (drop a witness), DROP=45, PROOF=path
import sys, os, itertools, subprocess, time
N = int(sys.argv[1]); LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 280
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
V = {}; cl = []
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
def new(): return var('aux', len(V))
c = lambda i, j, k: var('c', i, j, k)
R3 = range(N)
for t in itertools.combinations(R3, 3): c(*t)
for a, b, cc, d in itertools.combinations(R3, 4):
    s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
    for p, q, r_ in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r_]]); cl.append([s[p], -s[q], s[r_]])
LIMS = {1: 6, 0: 5}
DROP = os.environ.get('DROP', '').split(',')
for col in (1, 0):                               # S[col, k, p, h, i]: k-cup (col 1) / k-cap (col 0) from p ending (h, i)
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
            if not (3 <= ld <= LIMS[0]) or f'{lc}{ld}' in DROP: continue
            for x in ends.get((1, lc, p, q), []):
                for y in ends.get((0, ld, p, q), []): cl.append([-x, -y])
P = {}
def slot(name, k):
    lits = [var('P', name, k, x) for x in R3]; P[name, k] = lits
    cl.append(lits)
    for x, y in itertools.combinations(R3, 2): cl.append([-lits[x], -lits[y]])
def increasing(s1, s2, g=()):
    for x in R3:
        for y in range(0, x + 1): cl.append([-P[s1][x], -P[s2][y]] + list(g))
def triple(s1, s2, s3, cup, g=()):
    for x, y, z in itertools.combinations(R3, 3): cl.append([-P[s1][x], -P[s2][y], -P[s3][z], c(x, y, z) if cup else -c(x, y, z)] + list(g))
# labels
r = {x: var('r', x) for x in R3}; gl = {x: var('gl', x) for x in R3}; u = {x: var('u', x) for x in R3}
for x in R3: cl.append([-gl[x], -r[x]]); cl += [[-u[x], r[x], gl[x]], [u[x], -r[x]], [u[x], -gl[x]]]
NW = [] if os.environ.get('NOW') == '1' else [('W', k) for k in range(1, 5)]
NV = [] if os.environ.get('NOV') == '1' else [('V', k) for k in range(1, 4)]
ND = [('D', k) for k in range(1, 6)] + [('e', 0)]; NA = [('A', 0)] + [('H', k) for k in range(1, 5)] + [('e', 0)]
for sl in NW + NV + ND + NA[:-1]: slot(*sl)
for seq, cup in ((ND, True), (NA, True), (NW + [('A', 0)], True), ([('A', 0)] + NV, False)):
    for i in range(len(seq) - 1): increasing(seq[i], seq[i + 1])
    for i in range(len(seq) - 2): triple(seq[i], seq[i + 1], seq[i + 2], cup)
WR = os.environ.get('WR') == '1'
for x in R3:
    cl.append([-P['A', 0][x], gl[x]])
    for sl in ND: cl.append([-P[sl][x], r[x]])
    for k in range(1, 5): cl.append([-P['H', k][x], -r[x]])
    for sl in NW + NV: cl.append([-P[sl][x], r[x] if WR else u[x]])
if os.environ.get('MIN', '1') == '1':
    for x in R3: cl.append([P[sl][x] for sl in NW + NV + ND + NA[:-1]])
# Schroeder facts
CR = {}; KS = {}
for a_, b_ in itertools.combinations(R3, 2):
    CR[2, a_, b_] = new(); cl.append([-u[a_], -u[b_], CR[2, a_, b_]])
    KS[2, a_, b_] = new(); cl.append([-u[a_], -u[b_], KS[2, a_, b_]])
for k in range(3, 6):
    for a_, b_ in itertools.combinations(R3, 2):
        CR[k, a_, b_] = new()
        for z_ in range(a_): cl.append([-CR[k - 1, z_, a_], -c(z_, a_, b_), -u[b_], CR[k, a_, b_]])
for k in range(3, 5):
    for a_, b_ in itertools.combinations(R3, 2):
        KS[k, a_, b_] = new()
        for z_ in range(b_ + 1, N): cl.append([-KS[k - 1, b_, z_], c(a_, b_, z_), -u[a_], KS[k, a_, b_]])
for x in R3:
    for j in range(x):
        for j2 in range(x + 1, N): cl.append([-r[x], -CR[5, j, x], -KS[4, x, j2]])
KF = {}; CB = {}; CE = {}; DG = {}
for a_, b_ in itertools.combinations(R3, 2):
    DG[2, a_, b_] = new(); cl.append([-gl[a_], DG[2, a_, b_]])
for k in range(3, 7):
    for a_, b_ in itertools.combinations(R3, 2):
        CB[k, a_, b_] = new(); CE[k, a_, b_] = new(); DG[k, a_, b_] = new()
        if k <= 5: KF[k, a_, b_] = new()
        for z_ in range(b_ + 1, N): cl.append([-c(a_, b_, z_), CB[k, a_, b_]] + ([-CB[k - 1, b_, z_]] if k > 3 else []))
        for z_ in range(a_):
            cl.append([-c(z_, a_, b_), CE[k, a_, b_]] + ([-CE[k - 1, z_, a_]] if k > 3 else []))
            cl.append([-DG[k - 1, z_, a_], -c(z_, a_, b_), DG[k, a_, b_]])
            if k <= 5: cl.append([c(z_, a_, b_), KF[k, a_, b_]] + ([-KF[k - 1, z_, a_]] if k > 3 else []))
for a_, b_ in itertools.combinations(R3, 2):
    cl.append([-KF[5, a_, b_], -u[b_]]); cl.append([-CB[6, a_, b_], u[a_]])
    cl.append([-CE[6, a_, b_], -gl[b_]]); cl.append([-DG[6, a_, b_], r[b_]])
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'ea_{os.getpid()}.cnf')
with open(TMP, 'w') as f:
    f.write(f'p cnf {len(V)} {len(cl)}\n'); f.write(''.join(' '.join(map(str, x)) + ' 0\n' for x in cl))
mb = os.path.getsize(TMP) / 1e6; t0 = time.time()
PRF = os.environ.get('PROOF')
if PRF: import shutil; shutil.copy(TMP, PRF + '.cnf')
try:
    p = subprocess.run([CAD, '-q', TMP] + (['--lrat', '--binary=false', PRF + '.lrat'] if PRF else []), capture_output=True, text=True, timeout=LIM); rc = p.returncode
except subprocess.TimeoutExpired:
    p = None; rc = -1
os.remove(TMP)
res = {10: 'SAT', 20: 'UNSAT'}.get(rc, f'UNKNOWN ({LIM}s)')
line = f'EA N={N} WR={os.environ.get("WR", "0")} NOW={os.environ.get("NOW", "0")} NOV={os.environ.get("NOV", "0")} DROP={os.environ.get("DROP", "-")}: {res} ({time.time() - t0:.0f} s, {len(V)} vars, {mb:.0f} MB)'
if rc == 10:
    val = {int(x) for ln in p.stdout.splitlines() if ln.startswith('v ') for x in ln[2:].split() if int(x) > 0}
    pt = lambda sl: next(x for x in R3 if P[sl][x] in val)
    line += '\n  R=' + ','.join(str(x) for x in R3 if r[x] in val) + '  G=' + ','.join(str(x) for x in R3 if gl[x] in val)
    line += '  ' + ' '.join(f'{n}{k}:{pt((n, k))}' for n, k in NW + NV + ND + NA[:-1])
print(line, flush=True)
