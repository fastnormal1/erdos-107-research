# Lemma J2 with every role named explicitly (no pivot, no counting).
# S: signotope on N points with no convex 7-gon and no 6-cap.  Chosen inside S:
#   C1 = (a1..a5, e1), C2 = (b1..b5, e2): 6-cups, e1 < e2;  X = (x1 < x2 < x3), all after e2;
#   R = C1 u C2 u X;  out-cups (s, o1..o5) with all o_i outside R for s in SRC (default a5, b5, x1, x2, x3).
# WLOG (deleting points keeps every hypothesis): every point of S is in R or on one of the chosen out-cups (MIN=0 turns it off).
# UNSAT = Lemma J2 holds at this N.   usage: python j2.py N [seconds]    env SRC=a5,b5,x1,x2,x3  NOCAP6=1  MIN=0  OUT=file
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
    for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
LIMS = {1: 6, 0: 6 if os.environ.get('NOCAP6') == '1' else 5}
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
# named points
P = {}
def slot(name, k):
    lits = [var('P', name, k, x) for x in R3]; P[name, k] = lits
    cl.append(lits)
    for x, y in itertools.combinations(R3, 2): cl.append([-lits[x], -lits[y]])
    return lits
def increasing(s1, s2):                          # point of slot s1 < point of slot s2
    for x in R3:
        for y in range(0, x + 1): cl.append([-P[s1][x], -P[s2][y]])
def cuptriple(s1, s2, s3):                       # consecutive triple of a cup
    for x, y, z in itertools.combinations(R3, 3): cl.append([-P[s1][x], -P[s2][y], -P[s3][z], c(x, y, z)])
CL = {'C1': int(os.environ.get('C1LEN', '6')), 'C2': int(os.environ.get('C2LEN', '6'))}   # cup lengths (6 = Lemma J2)
for nm in ('C1', 'C2'):
    for k in range(7 - CL[nm], 7): slot(nm, k)
    for k in range(7 - CL[nm], 6): increasing((nm, k), (nm, k + 1))
    for k in range(7 - CL[nm], 5): cuptriple((nm, k), (nm, k + 1), (nm, k + 2))
for k in range(1, 4): slot('X', k)
increasing(('C1', 6), ('C2', 6)); increasing(('C2', 6), ('X', 1)); increasing(('X', 1), ('X', 2)); increasing(('X', 2), ('X', 3))
r = {}
for x in R3:
    on = [P[nm, k][x] for nm in ('C1', 'C2') for k in range(7 - CL[nm], 7)] + [P['X', k][x] for k in range(1, 4)]
    r[x] = var('r', x); cl.append([-r[x]] + on)
    for l in on: cl.append([r[x], -l])
SRCMAP = {'a5': ('C1', 5), 'b5': ('C2', 5), 'x1': ('X', 1), 'x2': ('X', 2), 'x3': ('X', 3), 'e1': ('C1', 6), 'e2': ('C2', 6)}
SRC = os.environ.get('SRC', 'a5,b5,x1,x2,x3').split(',')
OL = {kv.split(':')[0]: int(kv.split(':')[1]) for kv in os.environ.get('OLEN', '').split(',') if kv}   # OLEN=x3:5,a5:5
onout = {x: [] for x in R3}
for s in SRC:
    o = 'O' + s; ol = OL.get(s, 6)                # out-cup length (6 = Lemma J2)
    for k in range(1, ol): slot(o, k)
    seq = [SRCMAP[s]] + [(o, k) for k in range(1, ol)]
    for i in range(ol - 1): increasing(seq[i], seq[i + 1])
    for i in range(ol - 2): cuptriple(seq[i], seq[i + 1], seq[i + 2])
    for k in range(1, ol):
        for x in R3: cl.append([-P[o, k][x], -r[x]]); onout[x].append(P[o, k][x])
if os.environ.get('MIN', '1') == '1':
    for x in R3: cl.append([r[x]] + onout[x])
if os.environ.get('LITE') == '1':                # J2-lite: C1, C2 shortened (C1LEN, C2LEN < 6); impose what the full 6-cups give
    for nm, (src, o) in (('C1', ('a5', 'Oa5')), ('C2', ('b5', 'Ob5'))):
        for p in R3:                             # F0: (pen, end, z) is a cap for every z after end
            for q in range(p + 1, N):
                for z in range(q + 1, N): cl.append([-P[nm, 5][p], -P[nm, 6][q], -c(p, q, z)])
        if src in SRC: increasing((o, 5), (nm, 6))   # F4: the out-cup of the penultimate point ends before the end
if os.environ.get('FACTS') == '1':               # redundant consequences (each follows from the clauses above), to help the solver
    def first_last(seq):                         # every 6-cup chain given by slot list seq
        return seq[0], seq[-1]
    chains = [[('C1', k) for k in range(1, 7)], [('C2', k) for k in range(1, 7)]] if CL['C1'] == 6 and CL['C2'] == 6 else []
    for s in SRC:
        if OL.get(s, 6) == 6: chains.append([SRCMAP[s]] + [('O' + s, k) for k in range(1, 6)])
    for ch in chains:
        f_, l_ = first_last(ch); pen = ch[-2]
        for p in R3:                             # F0: (pen, last, z) is a cap for every z after last (no 7-cup)
            for q in range(p + 1, N):
                for z in range(q + 1, N): cl.append([-P[pen][p], -P[l_][q], -c(p, q, z)])
        sec = ch[1]
        for p in R3:                             # extension: (w, first, second) is a cap for every w before first (no 7-cup)
            for q in range(p + 1, N):
                for w in range(p): cl.append([-P[f_][p], -P[sec][q], -c(w, p, q)])
        for p in R3:                             # chord: a point y strictly between first and last with (first, y, last) a cap lies on the chain
            for q in range(p + 2, N):
                for y in range(p + 1, q): cl.append([-P[f_][p], -P[l_][q], c(p, y, q)] + [P[sl][y] for sl in ch[1:-1]])
    for s, (src, cup) in {'a5': ('a5', ('C1', 6)), 'b5': ('b5', ('C2', 6))}.items():   # F4: the out-cup of a5 (b5) ends before e1 (e2)
        if s in SRC and OL.get(s, 6) == 6 and CL['C1'] == 6 and CL['C2'] == 6: increasing(('O' + s, 5), cup)
nv = len(V)
TMP = os.path.join(os.environ.get('TMPDIR', '.'), f'j2_{os.getpid()}.cnf')
with open(TMP, 'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n'); f.write(''.join(' '.join(map(str, cc)) + ' 0\n' for cc in cl))
mb = os.path.getsize(TMP) / 1e6
t0 = time.time()
try:
    p = subprocess.run([CAD, '-q', TMP], capture_output=True, text=True, timeout=LIM); rc = p.returncode
except subprocess.TimeoutExpired:
    p = None; rc = -1
os.remove(TMP)
res = {10: 'SAT', 20: 'UNSAT'}.get(rc, f'UNKNOWN ({LIM}s)')
line = f'J2 N={N} SRC={",".join(SRC)} NOCAP6={os.environ.get("NOCAP6", "0")} MIN={os.environ.get("MIN", "1")} C1LEN={CL["C1"]} C2LEN={CL["C2"]} OLEN={os.environ.get("OLEN", "-")} FACTS={os.environ.get("FACTS", "0")} LITE={os.environ.get("LITE", "0")}: {res} ({time.time() - t0:.0f} s, {nv} vars, {mb:.0f} MB)'
if rc == 10:
    val = {int(x) for ln in p.stdout.splitlines() if ln.startswith('v ') for x in ln[2:].split() if int(x) > 0}
    pt = lambda nm, k: next(x for x in R3 if P[nm, k][x] in val)
    ks = lambda nm: range(7 - CL[nm], 7) if nm in ('C1', 'C2') else range(1, 4) if nm == 'X' else range(1, OL.get(nm[1:], 6))
    line += '  ' + ' '.join(f'{nm}=' + ','.join(str(pt(nm, k)) for k in ks(nm)) for nm in ['C1', 'C2', 'X'] + ['O' + s for s in SRC])
    if os.environ.get('OUT'):
        open(os.environ['OUT'], 'w').write(' '.join('1' if V[('c',) + t] in val else '0' for t in itertools.combinations(R3, 3)) + '\n')
print(line, flush=True)
