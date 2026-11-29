# Emit a core-Lean file that kernel-checks a trimmed LRAT proof (speed benchmark, no soundness proof yet).
# usage: python lean_bench.py formula.cnf trimmed.lrat out.lean
# Clause ids are renumbered: originals 1..m, used lemmas m+1..M. Data live in a static trie keyed by id.
import sys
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
M = len(cls)
code = lambda l: 2 * abs(l) + (l < 0)            # literal -> bit index
def pack(xs, bits):
    n = 0
    for x in reversed(xs): n = (n << bits) | (x + 1)
    return n
LB, HB = 14, 21
assert max(code(l) for c in cls for l in c) + 1 < 2 ** LB and M + 1 < 2 ** HB
def build(a, b):
    k = a + b
    if k > M: return 'T.e'
    c, h = cls[k - 1], hints[k - 1]
    return (f'(T.n (nat_lit {pack([code(l) for l in c], LB)}) (nat_lit {pack([x - 1 for x in h], HB)})\n'
            f' {build(2 * a, b)} {build(2 * a, a + b)})')
hdr = f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
inductive T where
  | e : T
  | n : Nat → Nat → T → T → T
def T.get : T → Nat → Nat × Nat
  | .e, _ => (0, 0)
  | .n c h l r, k => if k == 1 then (c, h) else if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)
def dec (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n == 0 then [] else (n % B - 1) :: dec B f (n / B)
def rup (t : T) (j : Nat) (A : Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
    if h < j then
      match (dec {2**LB} 64 (t.get h).1).filter (fun x => !(A.testBit (x ^^^ 1))) with
      | [] => true
      | [u] => rup t j (A ||| (1 <<< u)) hs
      | _ => false
    else false
def neg0 : List Nat → Nat → Nat
  | [], A => A
  | x :: xs, A => neg0 xs (A ||| (1 <<< (x ^^^ 1)))
def run (t : T) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, j =>
    let ch := t.get j
    rup t j (neg0 (dec {2**LB} 64 ch.1) 0) (dec {2**HB} 256 ch.2 |>.map (· + 1)) && run t f (j + 1)
'''
with open(out, 'w') as g:
    g.write(hdr)
    g.write('def db : T :=\n' + build(1, 0) + '\n')
    g.write(f'theorem ok : (run db {M - m} {m + 1} && (db.get {M}).1 == 0) = true := by decide +kernel\n')
print(f'm={m} lemmas={M - m} -> {out}')
