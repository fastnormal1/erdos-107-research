# v7: proven-sound checker (lean/Checker.lean) + rank-contiguous chunks + end-to-end `final : False` theorem.
# Originals are stored packed; their hint field holds the code that `gen` must map to the same mask.
# Here gen is a test decoder (code = packed clause); the real leaf replaces it by the semantic encoder.
# usage: python lean_bench7.py formula.cnf trimmed.lrat out.lean [D]
import sys, os
from collections import Counter
sys.set_int_max_str_digits(0)
cnf, lrat, out = sys.argv[1:4]; D = int(sys.argv[4]) if len(sys.argv) > 4 else 4; C = 2 ** D
CHK = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Checker.lean')
cls = []
for line in open(cnf):
    if line[0] in 'pc': continue
    cls.append([int(x) for x in line.split()[:-1]])
m = len(cls); ren = {i + 1: i + 1 for i in range(m)}; hints = [[] for _ in cls]
for line in open(lrat):
    t = line.split()
    if len(t) < 2 or t[1] == 'd': continue
    z = t.index('0', 1)
    ren[int(t[0])] = len(cls) + 1
    cls.append([int(x) for x in t[1:z]])
    hints.append([ren[abs(int(h))] for h in t[z + 1:-1]])
M = len(cls); L = M - m
assert cls[-1] == [], 'last lemma must be the empty clause'
# chunk of each rank: lemmas contiguous by rank, originals with their first user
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
    if r > m or r in first: members[chunk[r]].append(r)   # unreferenced originals are never looked up
key = {}
for ch in range(C):
    members[ch].sort(key=lambda r: -freq[r])
    for i, r in enumerate(members[ch]): key[r] = ((i + 1) << D) | ch
code = lambda l: 2 * abs(l) + (l < 0)
VMAX = max((code(l) for c in cls for l in c), default=2)
B = 2 * (VMAX // 2 + 1); HALF = B // 2
LB = VMAX.bit_length(); FL = max(len(c) for c in cls) + 1; FH = max(len(h) for h in hints) + 1
HB = max(key.values()).bit_length()
EV = sum(1 << (2 * i + 1) for i in range(HALF))
DUM = 1 << LB                      # packed [0, 1]: the tautology x0 ∨ ¬x0, mask 3 = gen 0
def pack(xs, w):
    n = 0
    for x in reversed(xs): n = (n << w) | x
    return n
def build(lst, a, b):
    k = a + b
    if k > len(lst): return 'T.e'
    r = lst[k - 1]; pc = pack([code(l) for l in cls[r - 1]], LB)
    hv = pc if r <= m else pack([key[x] for x in hints[r - 1]], HB)
    return f'(T.n {r} {pc} {hv}\n {build(lst, 2 * a, b)} {build(lst, 2 * a, a + b)})'
def top(d, b):
    if d == D: return f's{b}'
    return f'(T.n 0 {DUM} 0 {top(d + 1, b)} {top(d + 1, b + (1 << d))})'
def proof(d, b):
    if d == D: return f'ok_s{b}'
    return f'(chk_intro dum {proof(d + 1, b)} {proof(d + 1, b + (1 << d))})'
with open(out, 'w', encoding='utf8') as g:
    g.write('set_option profiler true\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
    g.write(open(CHK, encoding='utf8').read())
    g.write('\nopen LC\n')
    g.write(f'def G (c : Nat) : Nat := cond (Nat.beq c 0) 3 (mk {LB} {FL} c 0)\n')
    g.write(f'def Pp : P := {{ gen := G, m := {m}, LB := {LB}, FL := {FL}, HB := {HB}, EV := {EV} }}\n')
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
sizes = [len(x) for x in members]
print(f'm={m} lemmas={L} chunks={C} max/min chunk={max(sizes)}/{min(sizes)} B={B} LB={LB} HB={HB} -> {out}')
