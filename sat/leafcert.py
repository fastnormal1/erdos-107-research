# Lean resolution certificate for the Left to Solve leaf
#   Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1  (16-point signotope, h678 = h789 = true, 0..4 a 5-cap  ->  cupCap6)
# Premises are decoded from 28-bit codes (tag + six points) by a Lean function whose soundness is proved once;
# CaDiCaL's LRAT proof is trimmed and turned into linear resolution chains (reverse hint order), simulated here exactly
# as the Lean checker evaluates them, and written out as `decide +kernel` rows.
# usage: python leafcert.py out.lean
import sys, itertools, subprocess, os, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
N = 16
turn = lambda a, b, c: 256 * a + 16 * b + c
GUARD = [[(turn(6, 7, 8), True)], [(turn(7, 8, 9), True)], [(turn(0, 1, 2), False)], [(turn(1, 2, 3), False)],
         [(turn(2, 3, 4), False)]]
C = itertools.combinations

def code(tag, *p):
    c = tag
    for k, x in enumerate(p): c |= x << (4 + 4 * k)
    return c

def stripe(x, y, z): return [[(x, False), (y, True), (z, False)], [(x, True), (y, False), (z, True)]]
def quads(a, b, c, d):
    x, y, z, w = turn(a, b, c), turn(a, b, d), turn(a, c, d), turn(b, c, d)
    return stripe(x, y, z) + stripe(x, y, w) + stripe(x, z, w) + stripe(y, z, w)

prem = []                                                   # (code, clause)
for k, g in enumerate(GUARD): prem.append((16 * k + 15, g))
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
norm = lambda cl: sorted(set(cl), key=lambda l: (l[0], l[1]))
VAR = {turn(*t): i + 1 for i, t in enumerate(C(range(N), 3))}
lit = lambda l: VAR[l[0]] if l[1] else -VAR[l[0]]
d = os.path.dirname(os.path.abspath(__file__)); f = os.path.join(d, 'leaf', 'cert_J1.cnf')
with open(f, 'w') as o:
    o.write(f'p cnf {len(VAR)} {len(prem)}\n' + ''.join(' '.join(str(lit(l)) for l in cl) + ' 0\n' for _, cl in prem))
t0 = time.time()
r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', f, f[:-4] + '.lrat'], capture_output=True, text=True)
print('cadical rc', r.returncode, f'{time.time() - t0:.1f}s, premises {len(prem)}')
assert r.returncode == 20
INV = {v: k for k, v in VAR.items()}
steps = {}; empty = None
for line in open(f[:-4] + '.lrat'):
    p_ = line.split()
    if len(p_) > 1 and p_[1] == 'd': continue
    cid = int(p_[0]); z = p_.index('0', 1)
    lits = [(INV[abs(int(x))], int(x) > 0) for x in p_[1:z]]
    steps[cid] = (lits, [int(h) for h in p_[z + 1:-1]])
    if not lits: empty = cid; break
need = set(); stack = [empty]
while stack:
    c = stack.pop()
    if c in need or c not in steps: continue
    need.add(c); stack += steps[c][1]
order = sorted(need)
assert all(h > 0 for c in order for h in steps[c][1]), 'RAT hint'
# --- exact mirror of the Lean checker -------------------------------------------------------------------------
def resolve(a, b):
    bs = set(b)
    p = next((l for l in a if (l[0], not l[1]) in bs), None)
    if p is None: return a
    return norm([l for l in a if l != p] + [l for l in b if l != (p[0], not p[1])])
used = []; uidx = {}                                         # premise index (1-based CNF clause id) -> input slot
def ref_input(cid):
    if cid not in uidx: uidx[cid] = len(used); used.append(cid)
    return ('in', uidx[cid])
rows = []; sidx = {}; clause_of = {}
for c in order:
    lits, hints = steps[c]
    chain = list(reversed(hints))
    refs = []; cur = None
    for h in chain:
        if h in sidx: rf = ('sv', sidx[h]); cl = rows[sidx[h]][1]
        else: rf = ref_input(h); cl = norm(prem[h - 1][1])
        refs.append(rf)
        cur = cl if cur is None else resolve(cur, cl)
    assert set(cur) <= set(lits), (c, cur, lits)
    sidx[c] = len(rows); rows.append((refs, cur))
assert rows[-1][1] == [], 'no empty clause'
base = len(used)
maxlen = max(len(cl) for _, cl in rows); maxch = max(len(rf) for rf, _ in rows)
print(f'rows {len(rows)}, inputs {base}, max clause {maxlen}, max chain {maxch}')
assert maxlen <= 60 and maxch < 1000
def pack_clause(cl):
    v = 0
    for k, (x, b) in enumerate(cl): v |= ((x + 1) * 2 + (1 if b else 0)) << (14 * k)
    return v
def pack_refs(refs):
    v = 0; sh = 0
    for kind, i in refs:
        j = i if kind == 'in' else base + i
        if j <= 4094: v |= (j + 1) << sh; sh += 12
        else: v |= (j - 4094) << (sh + 12); sh += 24
    return v
# ---- Lean output --------------------------------------------------------------------------------------------
def tree(lo, hi, leaf):                                      # balanced if-tree over block numbers j in [lo, hi)
    if hi - lo == 1: return leaf(lo)
    m = (lo + hi) // 2
    return f'(if j < {m} then {tree(lo, m, leaf)} else {tree(m, hi, leaf)})'
IB = 48
icodes = [prem[cid - 1][0] for cid in used]
iblocks = [sum(cv << (32 * k) for k, cv in enumerate(icodes[s:s + IB])) for s in range(0, base, IB)]
SB = 32
svals = [pack_clause(cl) for _, cl in rows]
sblocks = [svals[s:s + SB] for s in range(0, len(svals), SB)]
SEC = 24
tpl = open(os.path.join(d, 'leafcert_head.lean'), encoding='utf-8').read()
out = [tpl]
out.append('namespace CupCapCert\n')
out.append('def inputCode (i : Nat) : Nat :=\n  let j := i / %d\n  let block := %s\n  (block >>> (i %% %d * 32)) %% 4294967296\n'
           % (IB, tree(0, len(iblocks), lambda j: hex(iblocks[j])), IB))
out.append('def saved (i : Nat) : Nat :=\n  let j := i / %d\n  (%s)[i %% %d]?.getD 0\n'
           % (SB, tree(0, len(sblocks), lambda j: '[' + ','.join(hex(x) for x in sblocks[j]) + ']'), SB))
out.append('def readInput (i : Nat) : Mask := mask (premise (inputCode i))\n')
secs = []
for s in range(0, len(rows), SEC):
    e = min(s + SEC, len(rows)); secs.append(s)
    out.append(f'set_option maxRecDepth 20000 in\nset_option maxHeartbeats 4000000 in\n'
               f'theorem section{s} {{v : Nat → Bool}} (hp : ∀ i, Sat v (readInput i))\n'
               f'    (h : ∀ i < {s}, Sat v (unpack (saved i))) :\n    ∀ i < {e}, Sat v (unpack (saved i)) := by\n')
    for i in range(s, e):
        out.append(f'  have h := advance (base := {base}) (i := {i}) hp h {hex(pack_refs(rows[i][0]))} (by decide +kernel)\n')
    out.append('  exact h\n')
out.append('theorem contradiction {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i)) : False := by\n'
           '  have h : ∀ i < 0, Sat v (unpack (saved i)) := by intro i hi; omega\n')
for s in secs: out.append(f'  have h := section{s} hp h\n')
out.append(f'  have last := h {len(rows) - 1} (by decide)\n  change Sat v [] at last\n  simp [Sat] at last\n\nend CupCapCert\n')
out.append(open(os.path.join(d, 'leafcert_tail.lean'), encoding='utf-8').read())
txt = ''.join(out)
open(sys.argv[1], 'w', encoding='utf-8', newline='\n').write(txt)
print('lean bytes', len(txt.encode()))
os.remove(f[:-4] + '.lrat')
