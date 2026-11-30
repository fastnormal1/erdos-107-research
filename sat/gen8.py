# v8 certificate for a case of the J2 leaf (or any case of the 16-label packet problem).
# Only references are stored; derived clauses are linear resolvents computed by the Lean checker
# (leaf8_core.lean).  This script mirrors the checker exactly and refuses to write a file it would reject.
# usage: python gen8.py out.lean PINS [--test] [--import MODULE] [--tail FILE]
#   PINS = ';'-separated clauses, each ','-separated literals a.b.c / -a.b.c, e.g. "6.7.8;7.8.9;0.1.2,1.2.3,2.3.4"
import sys, itertools, subprocess, os, time
sys.set_int_max_str_digits(0)
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
N = 16
D = os.path.dirname(os.path.abspath(__file__))
turn = lambda a, b, c: 256 * a + 16 * b + c
C = itertools.combinations

def code(tag, *p):
    c = tag
    for k, x in enumerate(p): c |= x << (4 + 4 * k)
    return c

def stripe(x, y, z): return [[(x, False), (y, True), (z, False)], [(x, True), (y, False), (z, True)]]
def quads(a, b, c, d):
    x, y, z, w = turn(a, b, c), turn(a, b, d), turn(a, c, d), turn(b, c, d)
    return stripe(x, y, z) + stripe(x, y, w) + stripe(x, z, w) + stripe(y, z, w)

def premises(pins):
    prem = []
    for k, g in enumerate(pins): prem.append((16 * k + 15, g))
    for a, b, c, d in C(range(N), 4):
        for t, cl in enumerate(quads(a, b, c, d)): prem.append((code(t, a, b, c, d), cl))
    for a, b, c, d, e in C(range(N), 5):
        prem.append((code(8, a, b, c, d, e), [(turn(a, b, c), False), (turn(b, c, d), False), (turn(c, d, e), False)]))
    for S in C(range(N), 6):
        prem.append((code(9, *S), [(turn(S[i], S[i + 1], S[i + 2]), True) for i in range(4)]))
    for a, b in C(range(N), 2):
        I = range(a + 1, b)
        for x, y in C(I, 2):
            for u, v in C(I, 2):
                if (x, y) != (u, v):
                    prem.append((code(10, a, x, y, b, u, v),
                                 [(turn(a, x, y), False), (turn(x, y, b), False), (turn(a, u, v), True), (turn(u, v, b), True)]))
        for x in I:
            for u, v, w in C(I, 3):
                prem.append((code(11, a, x, b, u, v, w),
                             [(turn(a, x, b), False), (turn(a, u, v), True), (turn(u, v, w), True), (turn(v, w, b), True)]))
    return prem

def parse_pins(spec):
    pins = []
    for cl in spec.split(';'):
        lits = []
        for t in cl.split(','):
            a, b, c = map(int, t.lstrip('-').split('.'))
            lits.append((turn(a, b, c), not t.startswith('-')))
        pins.append(lits)
    return pins

# ---- exact mirror of leaf8_core.lean ------------------------------------------------------------------------
TAUT = (1, 1)
def mask(cl):
    p = q = 0
    for v, s in cl:
        if s: p |= 1 << v
        else: q |= 1 << v
    return (p, q)
def low(c): return c ^ (c & (c - 1))
def single(c, x): return (x & (x - 1)) == 0 and x != 0 and (c & x) == x
def drop(a, x): return a ^ (a & x)
def resolve(a, b):
    ap, aq = a; bp, bq = b
    c1 = ap & bq
    if c1 == 0:
        c2 = aq & bp
        if c2 == 0: return a
        x = low(c2)
        return (drop(bp, x) | ap, bq | drop(aq, x)) if single(c2, x) else TAUT
    x = low(c1)
    return (drop(ap, x) | bp, aq | drop(bq, x)) if single(c1, x) else TAUT

def varint(v):                                   # list of 6-bit groups, low first
    out = []
    while True:
        g = v & 31; v >>= 5
        if v: out.append(g | 32)
        else: out.append(g); return out

def solve(pins, tag='g8'):
    prem = premises(pins)
    VAR = {turn(*t): i + 1 for i, t in enumerate(C(range(N), 3))}
    lit = lambda l: VAR[l[0]] if l[1] else -VAR[l[0]]
    f = os.path.join(D, 'leaf', f'{tag}_{os.getpid()}.cnf')
    with open(f, 'w') as o:
        o.write(f'p cnf {len(VAR)} {len(prem)}\n' + ''.join(' '.join(str(lit(l)) for l in cl) + ' 0\n' for _, cl in prem))
    t0 = time.time()
    r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', f, f[:-4] + '.lrat'], capture_output=True,
                       text=True, creationflags=0x40)
    assert r.returncode == 20, ('not UNSAT', r.returncode)
    steps = {}; empty = None
    for line in open(f[:-4] + '.lrat'):
        p_ = line.split()
        if len(p_) > 1 and p_[1] == 'd': continue
        cid = int(p_[0]); z = p_.index('0', 1)
        steps[cid] = [int(h) for h in p_[z + 1:-1]]
        if z == 1: empty = cid; break
    os.remove(f); os.remove(f[:-4] + '.lrat')
    need = set(); st = [empty]
    while st:
        c = st.pop()
        if c in need or c not in steps: continue
        need.add(c); st += steps[c]
    order = sorted(need)
    print(f'cadical {time.time() - t0:.1f}s  lemmas {len(order)}  hints {sum(len(steps[c]) for c in order)}', flush=True)
    return prem, steps, order

def build(pins, tag='g8'):
    prem, steps, order = solve(pins, tag)
    # stream + exact simulation
    dbidx = {}; db = []; toks = []      # toks: ('v', value) or ('c', 28-bit code)
    last = TAUT
    for c in order:
        acc = None
        for h in reversed(steps[c]):
            if h <= len(prem):
                if h not in dbidx:
                    cd = prem[h - 1][0]; m = mask(prem[h - 1][1])
                    toks.append(('v', 1)); toks.append(('c', cd))
                    dbidx[h] = len(db); db.append(m); cl = m
                else:
                    toks.append(('v', len(db) - dbidx[h] + 1)); cl = db[dbidx[h]]
            else:
                toks.append(('v', len(db) - dbidx[h] + 1)); cl = db[dbidx[h]]
            acc = cl if acc is None else resolve(acc, cl)
            if acc[0] & acc[1]: acc = TAUT
        toks.append(('v', 0))
        dbidx[c] = len(db); db.append(acc); last = acc
    assert last == (0, 0), 'final clause not empty'
    assert len(db) < 262144
    return toks, len(order), len(db)

def blocks(toks, B=4000):
    out = []; cur = 0; n = 0; ntok = 0
    def flush():
        nonlocal cur, n
        out.append(cur | (1 << n)); cur = 0; n = 0
    i = 0
    while i < len(toks):
        kind, v = toks[i]
        if kind == 'v' and v == 1:                    # keep a new premise and its code together
            bits = [(g, 6) for g in varint(1)] + [(toks[i + 1][1], 28)]; i += 2
        else:
            bits = [(g, 6) for g in varint(v)]; i += 1
        w = sum(k for _, k in bits)
        if n + w > B: flush()
        for val, k in bits: cur |= val << n; n += k
        ntok += 1
    if n: flush()
    return out, ntok

def tree(lo, hi, leaf):
    if hi - lo == 1: return leaf(lo)
    m = (lo + hi) // 2
    return f'(cond (Nat.blt j {m}) {tree(lo, m, leaf)} {tree(m, hi, leaf)})'

def pins_lean(pins):
    return '[' + ','.join('[' + ','.join(f'({v},{"true" if s else "false"})' for v, s in cl) + ']' for cl in pins) + ']'

if __name__ == '__main__':
    # python gen8.py OUT.lean --conds SPEC --target NAME --import MODULE   (a leaf of J2; see tail8.py)
    # python gen8.py OUT.lean PINS --test                                   (core-only test)
    import tail8
    out = sys.argv[1]
    if '--base' in sys.argv: tail8.BASE = tail8.parse(sys.argv[sys.argv.index('--base') + 1])
    test = '--test' in sys.argv
    imp = sys.argv[sys.argv.index('--import') + 1] if '--import' in sys.argv else ''
    if '--conds' in sys.argv:
        conds = tail8.parse(sys.argv[sys.argv.index('--conds') + 1])
        pins = [cl for cl, _ in tail8.pins(conds)]
    else:
        pins = parse_pins(sys.argv[2])
    toks, nl, ndb = build(pins)
    bl, ntok = blocks(toks)
    tail = '' if test else tail8.tail(sys.argv[sys.argv.index('--target') + 1], conds, len(bl))
    head = open(os.path.join(D, 'leaf8_head.lean'), encoding='utf-8').read()
    head = head.replace('IMPORT', f'import {imp}' if imp else '').replace('PINS', pins_lean(pins))
    data = ['\nnamespace CC8\n\n',
            f'def blk (j : Nat) : Nat :=\n  {tree(0, len(bl), lambda j: hex(bl[j]))}\n\n',
            f'theorem ok : empty (outer blk {len(bl)} 700 {len(bl) + 1} 0 start).last = true := by decide +kernel\n\n',
            'end CC8\n']
    txt = head + ''.join(data) + ('' if test else tail)
    open(out, 'w', encoding='utf-8', newline='\n').write(txt)
    print(f'tokens {ntok}  blocks {len(bl)}  db {ndb}  lean bytes {len(txt.encode())}')
