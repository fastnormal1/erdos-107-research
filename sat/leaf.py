# Builds a self-contained leaf file: proven checker + semantics + LRAT certificate of one cube, ending in
#   leaf_core : packet g → LEX g → (cube holds) → M6 g ∨ A5 g        (core Lean)
#   leaf      : … → apex → Hex g                                     (with --mathlib)
# Originals are stored packed with their clause code from enc.py; the kernel checks mk(clause) = HX.gen CUBE code.
# usage: python leaf.py cube.cnf trimmed.lrat out.lean CUBE [D] [--mathlib]     CUBE like 5:0,6:0,7:0,8:1
import sys, os
from collections import Counter
sys.set_int_max_str_digits(0)
args = [a for a in sys.argv[1:] if not a.startswith('--')]; MATHLIB = '--mathlib' in sys.argv
MOD = next((a[6:] for a in sys.argv if a.startswith('--mod=')), None)  # import HXCore, namespace Leaf_<MOD>
cnf, lrat, out, cubes = args[:4]; D = int(args[4]) if len(args) > 4 else 4; C = 2 ** D
cube = [(int(a), int(b)) for a, b in (x.split(':') for x in cubes.split(','))]
LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
B = 69134
cls = []
for line in open(cnf):
    if line[0] in 'pc': continue
    cls.append([int(x) for x in line.split()[:-1]])
codes = [int(x) for x in open(cnf + '.codes')]
m = len(cls); assert len(codes) == m
ren = {i + 1: i + 1 for i in range(m)}; hints = [[] for _ in cls]
for line in open(lrat):
    t = line.split()
    if len(t) < 2 or t[1] == 'd': continue
    z = t.index('0', 1)
    ren[int(t[0])] = len(cls) + 1
    cls.append([int(x) for x in t[1:z]])
    hints.append([ren[abs(int(h))] for h in t[z + 1:-1]])
M = len(cls); L = M - m
assert cls[-1] == [], 'last lemma must be the empty clause'
chunk = [0] * (M + 1)
for r in range(m + 1, M + 1): chunk[r] = (r - m - 1) * C // L
first = {}
for r in range(m + 1, M + 1):
    for h in hints[r - 1]:
        if h <= m and h not in first: first[h] = chunk[r]
for r in range(1, m + 1): chunk[r] = first.get(r, 0)
freq = Counter(h for hs in hints for h in hs)
members = [[] for _ in range(C)]
for r in range(1, M + 1):
    if r > m or r in first: members[chunk[r]].append(r)
key = {}
for ch in range(C):
    members[ch].sort(key=lambda r: -freq[r])
    for i, r in enumerate(members[ch]): key[r] = ((i + 1) << D) | ch
code = lambda l: 2 * abs(l) + (l < 0)
assert max(code(l) for c in cls for l in c) < B
LB = (B - 1).bit_length(); FL = max(len(c) for c in cls) + 1; FH = max(len(h) for h in hints) + 1
HB = max(key.values()).bit_length()
EV = sum(1 << (2 * i + 1) for i in range(B // 2))
DUM = 1 << LB
def pack(xs, w):
    n = 0
    for x in reversed(xs): n = (n << w) | x
    return n
def build(lst, a, b):
    k = a + b
    if k > len(lst): return 'T.e'
    r = lst[k - 1]; pc = pack([code(l) for l in cls[r - 1]], LB)
    hv = codes[r - 1] if r <= m else pack([key[x] for x in hints[r - 1]], HB)
    return f'(T.n {r} {pc} {hv}\n {build(lst, 2 * a, b)} {build(lst, 2 * a, a + b)})'
def top(d, b):
    if d == D: return f's{b}'
    return f'(T.n 0 {DUM} 0 {top(d + 1, b)} {top(d + 1, b + (1 << d))})'
def proof(d, b):
    if d == D: return f'ok_s{b}'
    return f'(chk_intro dum {proof(d + 1, b)} {proof(d + 1, b + (1 << d))})'
src = lambda f: open(os.path.join(LEAN, f), encoding='utf8').read()
CUBE = '[' + ', '.join(f'({s}, {"true" if v else "false"})' for s, v in cube) + ']'
with open(out, 'w', encoding='utf8') as g:
    if MATHLIB: g.write('import Mathlib\n')
    if MOD: g.write('import HXCore\n')
    g.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option synthInstance.maxSize 1000000\n'
            'set_option synthInstance.maxHeartbeats 0\n')
    if MOD:
        g.write(f'\nnamespace Leaf_{MOD}\nopen LC\n')
    else:
        for f in ('Checker.lean', 'Base.lean', 'Geo.lean', 'Sem.lean'): g.write(src(f) + '\n')
        g.write('\nnamespace Leaf\nopen LC\n')
    g.write(f'def CUBE : List (Nat × Bool) := {CUBE}\n')
    g.write(f'def Pp : P := {{ gen := HX.gen CUBE, m := {m}, LB := {LB}, FL := {FL}, HB := {HB}, EV := {EV} }}\n')
    g.write(f'theorem hEV : Pp.EV = oddMask ({B} / 2) := by decide +kernel\n')
    for ch in range(C):
        g.write(f'noncomputable def s{ch} : T :=\n{build(members[ch], 1, 0)}\n')
    g.write(f'noncomputable def db : T :=\n{top(0, 0)}\n')
    g.write(f'theorem dum : nodeOK Pp db {FH} 0 {DUM} 0 = true := by decide +kernel\n')
    for ch in range(C):
        g.write(f'theorem ok_s{ch} : chk Pp {FH} db s{ch} = true := by decide +kernel\n')
    g.write(f'theorem ok_db : chk Pp {FH} db db = true :=\n  {proof(0, 0)}\n')
    g.write(f'theorem ok_empty : cmask Pp db {key[M]} = 0 := by decide +kernel\n')
    g.write(f'theorem final (τ : Nat → Bool) (hgen : ∀ c, MTrue {B} τ (Pp.gen c)) : False :=\n'
            f'  unsat Pp {B} (by decide) hEV τ hgen {FH} db ok_db {key[M]} ok_empty\n')
    g.write('theorem leaf_core (g : HX.C) (hp : HX.packet g) (hl : HX.LEX g) (hc : ∀ t ∈ CUBE, HX.sv g t.1 = t.2) :\n'
            '    HX.M6 g ∨ HX.A5 g :=\n'
            '  Classical.byContradiction fun h =>\n'
            '    final (HX.tau g) (HX.sem g hp hl CUBE hc (fun e => h (Or.inl e)) (fun e => h (Or.inr e)))\n')
    if MATHLIB:
        g.write('end Leaf\n' + src('HexGeom.lean') + '\nnamespace Leaf\n')
        g.write('theorem leaf (g : HX.C) (hp : HX.packet g) (hap : ∀ b c : Fin 17, 0 < b → b < c → g 0 b c = true)\n'
                '    (hl : HX.LEX g) (hc : ∀ t ∈ CUBE, HX.sv g t.1 = t.2) : HX.Hex g :=\n'
                '  (leaf_core g hp hl hc).elim (HX.m6_hex g) (HX.a5_hex g hap)\n')
    g.write(f'end Leaf_{MOD}\n' if MOD else 'end Leaf\n')
sizes = [len(x) for x in members]
print(f'm={m} lemmas={L} hints={sum(map(len, hints))} chunks={C} max/min chunk={max(sizes)}/{min(sizes)} LB={LB} HB={HB} -> {out}')
