# Explore case splits of the J2 leaf  Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
# (16 labels, packet, h678 = h789 = true, labels 0..4 not a negative chain, 11..15 not a negative chain -> cupCap6).
# Same direct clause set as leafcert.py (no aux variables), so the trimmed LRAT size = certificate rows.
# usage: python leafx.py SPEC [SPEC ...]      SPEC = comma list of literals  a.b.c (true) / -a.b.c (false),
#        or '+' joined clauses:  "5.6.7|8.9.10" means the clause (h567 or h8910); "base" = no extra constraint.
# Runs CaDiCaL at idle priority (leaves the machine to other programs).
import sys, itertools, subprocess, os, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
N = 16
C = itertools.combinations
VAR = {t: i + 1 for i, t in enumerate(C(range(N), 3))}
g = lambda a, b, c: VAR[(a, b, c)]

def base():
    cl = []
    for a, b, c, d in C(range(N), 4):
        x, y, z, w = g(a, b, c), g(a, b, d), g(a, c, d), g(b, c, d)
        for p, q, r in ((x, y, z), (x, y, w), (x, z, w), (y, z, w)): cl += [[-p, q, -r], [p, -q, r]]
    for a, b, c, d, e in C(range(N), 5): cl.append([-g(a, b, c), -g(b, c, d), -g(c, d, e)])
    for S in C(range(N), 6): cl.append([g(S[i], S[i + 1], S[i + 2]) for i in range(4)])
    for a, b in C(range(N), 2):
        I = range(a + 1, b)
        for x, y in C(I, 2):
            for u, v in C(I, 2):
                if (x, y) != (u, v): cl.append([-g(a, x, y), -g(x, y, b), g(a, u, v), g(u, v, b)])
        for x in I:
            for u, v, w in C(I, 3): cl.append([-g(a, x, b), g(a, u, v), g(u, v, w), g(v, w, b)])
    cl += [[g(6, 7, 8)], [g(7, 8, 9)], [g(0, 1, 2), g(1, 2, 3), g(2, 3, 4)], [g(11, 12, 13), g(12, 13, 14), g(13, 14, 15)]]
    return cl

def parse(spec):
    if spec == 'base': return []
    out = []
    for clause in spec.split(','):
        lits = []
        for t in clause.split('|'):
            s = -1 if t.startswith('-') else 1
            a, b, c = map(int, t.lstrip('-').split('.'))
            lits.append(s * g(a, b, c))
        out.append(lits)
    return out

def measure(extra, tag='x', timeout=300):
    cl = base() + extra
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'leaf'); os.makedirs(d, exist_ok=True)
    f = os.path.join(d, f'x_{os.getpid()}_{tag}.cnf')
    with open(f, 'w') as o: o.write(f'p cnf {len(VAR)} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    t0 = time.time()
    try:
        r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', f, f[:-4] + '.lrat'], capture_output=True,
                           text=True, timeout=timeout, creationflags=0x40)
    except subprocess.TimeoutExpired:
        os.remove(f); return None, None, time.time() - t0
    dt = time.time() - t0
    if r.returncode != 20:
        os.remove(f); return 'SAT' if r.returncode == 10 else r.returncode, None, dt
    steps = {}; empty = None
    for line in open(f[:-4] + '.lrat'):
        p = line.split()
        if len(p) > 1 and p[1] == 'd': continue
        cid = int(p[0]); z = p.index('0', 1)
        steps[cid] = [int(h) for h in p[z + 1:-1]]
        if z == 1: empty = cid
    need = set(); st = [empty]
    while st:
        c = st.pop()
        if c in need or c not in steps: continue
        need.add(c); st += steps[c]
    os.remove(f); os.remove(f[:-4] + '.lrat')
    return len(need), sum(len(steps[c]) for c in need), dt

if __name__ == '__main__':
    for spec in sys.argv[1:]:
        n, h, dt = measure(parse(spec), 'm')
        print(f'{spec:40s} lemmas {n}  hints {h}  {dt:.1f}s', flush=True)
