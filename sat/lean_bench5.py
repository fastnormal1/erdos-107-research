# v5 (packed hints, canonical keys via match k+1) kernel LRAT checker benchmark: bit-parallel RUP on clause bitmasks, hint keys as literal list
# elements so that `cmask db k` / `crank db k` are canonical closed terms the kernel whnf cache can reuse.
# usage: python lean_bench4.py formula.cnf trimmed.lrat out.lean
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
M = len(cls)
freq = Counter(h for hs in hints for h in hs)
byfreq = sorted(range(1, M + 1), key=lambda r: -freq[r])
key = {r: k + 1 for k, r in enumerate(byfreq)}
node = {k: r for r, k in key.items()}
LB = 14
code = lambda l: 2 * abs(l) + (l < 0) + 1       # stored v; v odd = positive literal, partner v+1
def pack(xs):
    n = 0
    for x in reversed(xs): n = (n << LB) | x
    return n
VMAX = max(code(l) for c in cls for l in c); assert VMAX < 2 ** LB
EV = sum(1 << v for v in range(2, VMAX + 2, 2))   # even stored positions (negative literals)
FL = max(len(c) for c in cls) + 1; FH = max(len(h) for h in hints) + 1; HB = 20; HM = 2 ** HB - 1
assert M < 2 ** HB
def packH(xs):
    n = 0
    for x in reversed(xs): n = (n << HB) | x
    return n
def build(a, b):
    k = a + b
    if k > M: return 'T.e'
    r = node[k]; c, h = cls[r - 1], hints[r - 1]
    hl = f'(nat_lit {packH([key[x] for x in h])})'
    return (f'(T.n (nat_lit {r}) (nat_lit {pack([code(l) for l in c])}) {hl}\n'
            f' {build(2 * a, b)} {build(2 * a, a + b)})')
LM = 2 ** LB - 1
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
def mk : Nat → Nat → Nat → Nat
  | 0, _, A => A
  | f + 1, n, A => cond (Nat.beq n 0) A (mk f (Nat.shiftRight n {LB}) (Nat.lor A (Nat.shiftLeft 1 (Nat.land n {LM}))))
def cmask (t : T) (k : Nat) : Nat := match t.find k with
  | .n _ c _ _ _ => mk {FL} c 0
  | .e => 0
def crank (t : T) (k : Nat) : Nat := match t.find k with
  | .n r _ _ _ _ => r
  | .e => 0
def EV : Nat := nat_lit {EV}
-- Af: bit v set iff stored literal v is false.  R = non-false part of the hint clause.
def step (Af R : Nat) : Nat :=
  Nat.lor Af (cond (Nat.beq (Nat.land R EV) 0) (Nat.shiftLeft R 1) (Nat.shiftRight R 1))
def rup (t : T) (rj : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, hs, Af => match Nat.land hs {HM} with
    | 0 => false
    | k + 1 => cond (Nat.blt (crank t (k + 1)) rj)
      (cond (Nat.beq (Nat.sub (cmask t (k + 1)) (Nat.land (cmask t (k + 1)) Af)) 0) true
        (cond (Nat.beq (Nat.land (Nat.sub (cmask t (k + 1)) (Nat.land (cmask t (k + 1)) Af))
                        (Nat.pred (Nat.sub (cmask t (k + 1)) (Nat.land (cmask t (k + 1)) Af)))) 0)
          (rup t rj f (Nat.shiftRight hs {HB}) (step Af (Nat.sub (cmask t (k + 1)) (Nat.land (cmask t (k + 1)) Af))))
          false))
      false
def chk (db : T) : T → Bool
  | .e => true
  | .n r c h l rt => cond (cond (Nat.ble r {m}) true (rup db r {FH} h (mk {FL} c 0)))
      (cond (chk db l) (chk db rt) false) false
'''
with open(out, 'w') as g:
    g.write(hdr)
    g.write('def db : T :=\n' + build(1, 0) + '\n')
    g.write(f'theorem ok : (chk db db && Nat.beq (cmask db {key[M]}) 0 && Nat.blt {m} (crank db {key[M]})) = true := by decide +kernel\n')
print(f'm={m} lemmas={M - m} FL={FL} -> {out}')
