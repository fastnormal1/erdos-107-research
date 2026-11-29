# v3 kernel LRAT checker benchmark: frequency-ordered trie keys, rank field for acyclicity,
# fused decode+scan on packed Nats, no intermediate lists. Order of checking is irrelevant:
# every lemma of rank r must be RUP from clauses of rank < r (strong induction on rank).
# usage: python lean_bench3.py formula.cnf trimmed.lrat out.lean
import sys
from collections import Counter
cnf, lrat, out = sys.argv[1:4]
cls = []
for line in open(cnf):
    if line[0] in 'pc': continue
    cls.append([int(x) for x in line.split()[:-1]])
m = len(cls); ren = {i + 1: i + 1 for i in range(m)}; hints = [[] for _ in cls]
for line in open(lrat):
    t = line.split(); z = t.index('0', 1)
    ren[int(t[0])] = len(cls) + 1
    cls.append([int(x) for x in t[1:z]])
    hints.append([ren[abs(int(h))] for h in t[z + 1:-1]])
M = len(cls)                                   # ranks 1..M (rank = proof order)
freq = Counter(h for hs in hints for h in hs)
byfreq = sorted(range(1, M + 1), key=lambda r: -freq[r])
key = {r: k + 1 for k, r in enumerate(byfreq)}  # rank -> trie key
node = {k: r for r, k in key.items()}
LB, HB = 14, 20
code = lambda l: 2 * abs(l) + (l < 0) + 1       # stored literal value v = bit index + 1  (>= 3)
def pack(xs, bits):
    n = 0
    for x in reversed(xs): n = (n << bits) | x
    return n
assert max(code(l) for c in cls for l in c) < 2 ** LB and M < 2 ** HB
FL = max(len(c) for c in cls) + 1; FH = max(len(h) for h in hints) + 1
def build(a, b):
    k = a + b
    if k > M: return 'T.e'
    r = node[k]; c, h = cls[r - 1], hints[r - 1]
    return (f'(T.n (nat_lit {r}) (nat_lit {pack([code(l) for l in c], LB)}) (nat_lit {pack([key[x] for x in h], HB)})\n'
            f' {build(2 * a, b)} {build(2 * a, a + b)})')
LM, HM = 2 ** LB - 1, 2 ** HB - 1
hdr = f'''set_option profiler true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
inductive T where
  | e : T
  | n : Nat → Nat → Nat → T → T → T
def T.find : T → Nat → T
  | .e, _ => .e
  | t@(.n _ _ _ l r), k => cond (Nat.beq k 1) t
      (cond (Nat.beq (Nat.land k 1) 0) (l.find (Nat.shiftRight k 1)) (r.find (Nat.shiftRight k 1)))
-- Af has bit v set iff the literal stored as v is false. Result: 0 conflict, 1 two or more, v+1 unique.
def scan (Af : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | f + 1, n, r => cond (Nat.beq n 0) r
      (cond (Nat.beq (Nat.land (Nat.shiftRight Af (Nat.land n {LM})) 1) 1) (scan Af f (Nat.shiftRight n {LB}) r)
        (cond (Nat.beq r 0) (scan Af f (Nat.shiftRight n {LB}) (Nat.succ (Nat.land n {LM}))) 1))
-- stored value v = 2*var + sign + 1; its negation is ((v - 1) xor 1) + 1
def rup (t : T) (rj : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, hs, Af => cond (Nat.beq hs 0) false
      (match t.find (Nat.land hs {HM}) with
       | .e => false
       | .n r c _ _ _ => cond (Nat.blt r rj)
          (match scan Af {FL} c 0 with
           | 0 => true
           | 1 => false
           | v + 1 => rup t rj f (Nat.shiftRight hs {HB})
                (Nat.lor Af (Nat.shiftLeft 1 (Nat.succ (Nat.xor (Nat.pred v) 1)))))
          false)
def neg0 : Nat → Nat → Nat → Nat
  | 0, _, A => A
  | f + 1, n, A => cond (Nat.beq n 0) A (neg0 f (Nat.shiftRight n {LB}) (Nat.lor A (Nat.shiftLeft 1 (Nat.land n {LM}))))
def chk (db : T) : T → Bool
  | .e => true
  | .n r c h l rt => cond (cond (Nat.ble r {m}) true (rup db r {FH} h (neg0 {FL} c 0)))
      (cond (chk db l) (chk db rt) false) false
'''
with open(out, 'w') as g:
    g.write(hdr)
    g.write('def db : T :=\n' + build(1, 0) + '\n')
    g.write(f'theorem ok : (chk db db && (match db.find {key[M]} with | .n r c _ _ _ => Nat.beq c 0 && Nat.blt {m} r | .e => false)) = true := by decide +kernel\n')
print(f'm={m} lemmas={M - m} FL={FL} FH={FH} -> {out}')
