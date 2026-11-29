# Left to Solve leaves under Erdos107.erdos_107.R1.H1.R1.H2.R1.H2 (16-point signotope, conclusion cupCap6 /
# joined: some 5-cup, 6-cap, (4,4)-gon or (3,5)-gon).  CNF of  packet + case units + NOT conclusion, solved with CaDiCaL
# (LRAT), then backward-trimmed: prints the number of lemmas a kernel RUP certificate would need.
# usage: python leaf16.py CASE           CASE in: D1 D3 D4 J1 J2 (DevinWatson R1.H1/H3/H4, jojo259 R1.H2.R1.H1/H2),
#                                        K1..K4 (jojo259 R2.H2.R1.H1..H4, + no 5-cup, no 6-cap as hypotheses)
import sys, itertools, subprocess, os, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
case = sys.argv[1]; N = 16
V = {}; cl = []
def var(*k):
    if k not in V: V[k] = len(V) + 1
    return V[k]
T = list(itertools.combinations(range(N), 3))
for t in T: var('g', *t)
g = lambda a, b, c: V[('g', a, b, c)]
for a, b, c, d in itertools.combinations(range(N), 4):           # packet = jojo259's stripes
    x, y, z, w = g(a, b, c), g(a, b, d), g(a, c, d), g(b, c, d)
    for p, q, r in ((x, y, z), (x, y, w), (x, z, w), (y, z, w)): cl += [[-p, q, -r], [p, -q, r]]
for a, b, c, d, e in itertools.combinations(range(N), 5): cl.append([-g(a, b, c), -g(b, c, d), -g(c, d, e)])   # no 5-cup
for S in itertools.combinations(range(N), 6): cl.append([g(S[i], S[i + 1], S[i + 2]) for i in range(4)])     # no 6-cap
for a, b in itertools.combinations(range(N), 2):                   # no (4,4)- and no (3,5)-gon via one-way aux
    U4, A4, A5 = var('U4', a, b), var('A4', a, b), var('A5', a, b)
    for x, y in itertools.combinations(range(a + 1, b), 2):
        cl.append([-g(a, x, y), -g(x, y, b), U4]); cl.append([g(a, x, y), g(x, y, b), A4])
    for u, v, w in itertools.combinations(range(a + 1, b), 3):
        cl.append([g(a, u, v), g(u, v, w), g(v, w, b), A5])
    cl.append([-U4, -A4])
    for x in range(a + 1, b): cl.append([-g(a, x, b), -A5])
units = {'D1': [-g(6, 7, 8), -g(7, 8, 9)], 'D3': [g(6, 7, 8), g(6, 7, 9), -g(7, 8, 9)],
         'D4': [g(6, 7, 8), -g(6, 7, 9), -g(7, 8, 9)],
         'J1': [g(6, 7, 8), g(7, 8, 9), -g(0, 1, 2), -g(1, 2, 3), -g(2, 3, 4)],
         'K1': [-g(6, 7, 8), -g(7, 8, 9)], 'K2': [g(6, 7, 8), g(7, 8, 9)]}
if case.startswith('J2'):
    cl += [[g(6, 7, 8)], [g(7, 8, 9)], [g(0, 1, 2), g(1, 2, 3), g(2, 3, 4)], [g(11, 12, 13), g(12, 13, 14), g(13, 14, 15)]]
    if len(case) > 2:
        bits = case[3:]; cl += [[g(i, i+1, i+2) if bits[i] == '1' else -g(i, i+1, i+2)] for i in range(3)]
elif case in ('K3', 'K4'):                                          # g678 != g789, and g679 = / != g689
    p, q, r, s = g(6, 7, 8), g(7, 8, 9), g(6, 7, 9), g(6, 8, 9)
    cl += [[p, q], [-p, -q]] + ([[-r, s], [r, -s]] if case == 'K3' else [[r, s], [-r, -s]])
else:
    cl += [[u] for u in units[case]]
if case.startswith('K'):                                             # K-leaves also assume a 5-cap exists (unused)
    pass
d = os.path.dirname(os.path.abspath(__file__)); f = os.path.join(d, 'leaf', f'l_{case}.cnf'); os.makedirs(os.path.dirname(f), exist_ok=True)
with open(f, 'w') as o: o.write(f'p cnf {len(V)} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
t0 = time.time()
r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', f, f[:-4] + '.lrat'], capture_output=True, text=True, timeout=280)
dt = time.time() - t0
if r.returncode != 20: print(case, 'NOT UNSAT', r.returncode, f'{dt:.1f}s'); sys.exit()
steps = {}; empty = None
for line in open(f[:-4] + '.lrat'):
    p_ = line.split()
    if len(p_) > 1 and p_[1] == 'd': continue
    cid = int(p_[0]); z = p_.index('0', 1); lits = p_[1:z]; hints = [int(h) for h in p_[z + 1:-1]]
    steps[cid] = hints
    if not lits: empty = cid
need = set(); stack = [empty]
while stack:
    c = stack.pop()
    if c in need or c not in steps: continue
    need.add(c); stack += steps[c]
hint_total = sum(len(steps[c]) for c in need)
print(f'{case}: UNSAT {dt:.1f}s, vars {len(V)}, clauses {len(cl)}, lemmas {len(steps)} -> needed {len(need)}, hints {hint_total}')
os.remove(f[:-4] + '.lrat')
