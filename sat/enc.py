# Leaf CNF = fmax.py (N=16, cup<6, cap<5, pairs i+j>=8, SYM=2 lex) with the sparse numbering of lean/Sem.lean.
# Writes formula.cnf and formula.cnf.codes (one clause code per clause, same order); every clause is checked
# against a Python mirror of HX.gen, so the Lean decoder reproduces exactly these literal sets.
# usage: python enc.py out.cnf [cube]     cube = comma list of s-index:bit, e.g. 5:0,6:0,7:0,8:1
import itertools, sys
N = 16
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
vO = lambda p, q, r: 1 + 256 * p + 16 * q + r
vC = lambda f, p, x, q: 4097 + 4096 * f + 256 * p + 16 * x + q
vE = lambda f, p, q: 32769 + 256 * f + 16 * p + q
vQ = lambda i: 34561 + i
L = lambda v, neg: -v if neg else v                      # DIMACS literal; neg=True is the Lean bit b=true
def code(fam, *a):
    c = 0
    for x in reversed(a): c = 16 * c + x
    return fam + 16 * c
cube = [(int(a), int(b)) for a, b in (x.split(':') for x in sys.argv[2].split(','))] if len(sys.argv) > 2 else []
cl = []
for p, q, r, t in itertools.combinations(range(N), 4):
    for pt in itertools.product((0, 1), repeat=4):
        if pt not in ALLOWED:
            pat = pt[0] + 2 * pt[1] + 4 * pt[2] + 8 * pt[3]
            cl.append(([L(vO(p, q, r), pt[0]), L(vO(p, q, t), pt[1]), L(vO(p, r, t), pt[2]), L(vO(q, r, t), pt[3])],
                       code(1, p, q, r, t, pat)))
for f0, b, lim in ((0, False, 6), (4, True, 5)):
    for p, q, r in itertools.combinations(range(N), 3):
        cl.append(([L(vO(p, q, r), b), vC(f0, p, q, r)], code(2, f0, p, q, r)))
    for p, x, q, r in itertools.combinations(range(N), 4):
        for k in range(3, lim):
            f = f0 + k - 3
            cl.append(([-vC(f, p, x, q), L(vO(x, q, r), b), vC(f + 1, p, q, r)], code(3, f, p, x, q, r)))
    for p, x, q in itertools.combinations(range(N), 3):
        cl.append(([-vC(f0 + lim - 3, p, x, q)], code(4, f0 + lim - 3, p, x, q)))
        for k in range(3, lim):
            f = f0 + k - 3
            cl.append(([-vC(f, p, x, q), vE(f, p, q)], code(5, f, p, x, q)))
for p, q in itertools.combinations(range(N), 2):
    for i in range(2, 6):
        for j in range(2, 5):
            if i + j >= 8:
                cl.append(([-vE(i - 3, p, q), -vE(j + 1, p, q)], code(6, i - 3, j + 1, p, q)))
s = [vO(i, i + 1, i + 2) for i in range(N - 2)]
for idx in range(7):
    x, y = s[6 - idx], s[7 + idx]; pre = [] if idx == 0 else [-vQ(idx - 1)]
    cl.append((pre + [-x, y], code(7, idx, 0)))
    if idx < 6:
        cl.append((pre + [-x, vQ(idx)], code(7, idx, 1)))
        cl.append((pre + [y, vQ(idx)], code(7, idx, 2)))
for i, (si, bit) in enumerate(cube):
    cl.append(([L(vO(si, si + 1, si + 2), not bit)], 8 + 16 * i))

# ---- mirror of HX.gen (returns the set of Lean literal codes 2v+b, or None for the tautology 3) ----
lit = lambda v, b: 2 * v + (1 if b else 0)
fb = lambda f: f >= 4
def gen(c):
    fam, d = c % 16, c // 16; a = [d // 16 ** k % 16 for k in range(5)]
    if fam == 1:
        p, q, r, t, pat = a
        if p < q < r < t < 16 and pat < 16 and (11892 >> pat) & 1:
            bt = lambda i: bool(pat >> i & 1)
            return {lit(vO(p, q, r), bt(0)), lit(vO(p, q, t), bt(1)), lit(vO(p, r, t), bt(2)), lit(vO(q, r, t), bt(3))}
    elif fam == 2:
        f, p, q, r = a[:4]
        if f in (0, 4) and p < q < r < 16: return {lit(vO(p, q, r), fb(f)), lit(vC(f, p, q, r), False)}
    elif fam == 3:
        f, p, x, q, r = a
        if f in (0, 1, 2, 4, 5) and p < x < q < r < 16:
            return {lit(vC(f, p, x, q), True), lit(vO(x, q, r), fb(f)), lit(vC(f + 1, p, q, r), False)}
    elif fam == 4:
        f, p, x, q = a[:4]
        if f in (3, 6) and p < x < q < 16: return {lit(vC(f, p, x, q), True)}
    elif fam == 5:
        f, p, x, q = a[:4]
        if f in (0, 1, 2, 4, 5) and p < x < q < 16: return {lit(vC(f, p, x, q), True), lit(vE(f, p, q), False)}
    elif fam == 6:
        fi, fj, p, q = a[:4]
        if ((fi, fj) == (1, 5) or (fi == 2 and fj in (4, 5))) and p < q < 16:
            return {lit(vE(fi, p, q), True), lit(vE(fj, p, q), True)}
    elif fam == 7:
        idx, kind = a[:2]
        if idx < 7 and (kind == 0 or (idx < 6 and kind in (1, 2))):
            sx, sy = vO(6 - idx, 7 - idx, 8 - idx), vO(7 + idx, 8 + idx, 9 + idx)
            pre = set() if idx == 0 else {lit(vQ(idx - 1), True)}
            body = [{lit(sx, True), lit(sy, False)}, {lit(sx, True), lit(vQ(idx), False)},
                    {lit(sy, False), lit(vQ(idx), False)}][kind]
            return pre | body
    elif fam == 8:
        if d < len(cube) and cube[d][0] < 14:
            si, bit = cube[d]; return {lit(vO(si, si + 1, si + 2), not bit)}
    return None
for lits, c in cl:
    assert gen(c) == {2 * abs(l) + (l < 0) for l in lits}, (lits, c)
nv = vQ(5)
with open(sys.argv[1], 'w') as fo:
    fo.write(f'p cnf {nv} {len(cl)}\n' + ''.join(' '.join(map(str, l)) + ' 0\n' for l, _ in cl))
with open(sys.argv[1] + '.codes', 'w') as fo:
    fo.write(''.join(f'{c}\n' for _, c in cl))
print(f'{len(cl)} clauses, {nv} vars, cube {cube} -> {sys.argv[1]}')
