import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# The left negative five-chain case

We assume a packet table on sixteen labels with `h 6 7 8 = h 7 8 9 = true` whose
first five labels form a negative chain, and that the table has no cup-cap witness.
These assumptions give a set of clauses over the variables `turn a b c` (the value
`h a b c`):
* the packet stripes,
* no positive five-chain,
* no negative six-chain,
* no (4,4) witness,
* no (3,5) witness,
* the five fixed values.

Every clause is named by a 28-bit code (a tag and up to six labels). It is rebuilt
by `premise`, and `premise_sat` proves it once for all codes. The empty clause then
follows by linear resolution. Each certificate row names an initial clause, the
clauses it is resolved with, and the clause that results. The kernel checks every
row by evaluation.

The resolution core (`literalOrder` through `advance`) follows the hinted checker
in the sibling proofs of `R2.H1.R1.*` in this repository.
-/

namespace CupCapCert

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,true)],[(18,false)],[(291,false)],[(564,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! Resolution core. -/

abbrev Mask := Clause

def literalOrder (a b : Lit) : Bool :=
  if a.1 = b.1 then !a.2 || b.2 else a.1 < b.1

def insertLit (l : Lit) : Clause → Clause
  | [] => [l]
  | r :: rs =>
    if l = r then r :: rs
    else if literalOrder l r then l :: r :: rs else r :: insertLit l rs

theorem mem_insertLit (x l : Lit) (ls : Clause) :
    x ∈ insertLit l ls ↔ x = l ∨ x ∈ ls := by
  induction ls with
  | nil => simp [insertLit]
  | cons r rs ih =>
    by_cases he : l = r
    · subst r
      simp [insertLit]
    · by_cases ho : literalOrder l r = true
      · simp [insertLit, he, ho]
      · simp [insertLit, he, ho, ih, or_left_comm]

def join (a b : Clause) : Clause := a.foldr insertLit b

theorem mem_join (x : Lit) (a b : Clause) : x ∈ join a b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp [join]
  | cons y ys ih =>
    change x ∈ insertLit y (join ys b) ↔ _
    simp [mem_insertLit, ih, or_assoc]

def mask (clause : Clause) : Mask := join clause []

def tautology : Mask := [(0,false),(0,true)]

theorem tautology_sat (v : Nat → Bool) : Sat v tautology := by
  refine ⟨(0,v 0), ?_, rfl⟩
  cases hv : v 0 <;> simp [tautology]

theorem mask_sound (v) (clause : Clause) : Sat v clause → Sat v (mask clause) := by
  rintro ⟨l, hl, hv⟩
  exact ⟨l, (mem_join _ _ _).mpr (Or.inl hl), hv⟩

def resolve (a b : Mask) : Mask :=
  match a.find? (fun l => b.contains (flip l)) with
  | none => a
  | some p => join (a.filter (· != p)) (b.filter (· != flip p))

theorem resolve_sound {v a b} (ha : Sat v a) (hb : Sat v b) :
    Sat v (resolve a b) := by
  unfold resolve
  split
  · exact ha
  next pivot _ =>
    have drop {clause : Clause} (h : Sat v clause) (p : Lit) (hn : ¬Holds v p) :
        Sat v (clause.filter (· != p)) := by
      obtain ⟨l, hm, hv⟩ := h
      refine ⟨l, List.mem_filter.mpr ⟨hm, ?_⟩, hv⟩
      exact bne_iff_ne.mpr (fun he => hn (he ▸ hv))
    have kept : Sat v (List.filter (· != pivot) a) ∨ Sat v (List.filter (· != flip pivot) b) := by
      by_cases h : Holds v pivot
      · right
        apply drop hb
        rcases pivot with ⟨i, t⟩
        cases t <;> simp_all [Holds, flip]
      · exact Or.inl (drop ha _ h)
    rcases kept with ⟨l, hl, hv⟩ | ⟨l, hl, hv⟩
    · exact ⟨l, (mem_join _ _ _).mpr (Or.inl hl), hv⟩
    · exact ⟨l, (mem_join _ _ _).mpr (Or.inr hl), hv⟩

def unpackLits : Nat → Nat → Mask
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then [] else
      let literal := code % 16384
      (literal / 2 - 1, literal % 2 == 1) :: unpackLits fuel (code / 16384)

def unpack (code : Nat) : Mask := unpackLits 64 code

def lookup (premise : Nat → Mask) (saved : Nat → Nat) (base i j : Nat) : Mask :=
  if j < base then premise j
  else if j - base < i then unpack (saved (j - base))
  else tautology

theorem lookup_sat {v premise saved base i}
    (hp : ∀ j, Sat v (premise j)) (prev : ∀ j < i, Sat v (unpack (saved j))) (j : Nat) :
    Sat v (lookup premise saved base i j) := by
  unfold lookup
  split
  · exact hp _
  · split
    · exact prev _ (by assumption)
    · exact tautology_sat _

def unpackRef (code : Nat) : Nat × Nat :=
  let low := code % 4096
  if low = 0 then (4094 + (code / 4096) % 4096, code / 16777216)
  else (low - 1, code / 4096)

def chain (read : Nat → Mask) : Nat → Nat → Mask → Mask
  | 0, _, a => a
  | n+1, code, a =>
    if code = 0 then a
    else
      let (i, rest) := unpackRef code
      chain read n rest (resolve a (read i))

theorem chain_sat {v read} (hr : ∀ i, Sat v (read i)) (fuel code : Nat)
    {a} (ha : Sat v a) : Sat v (chain read fuel code a) := by
  induction fuel generalizing code a with
  | zero => exact ha
  | succ n ih =>
    simp only [chain]
    split
    · exact ha
    · exact ih _ (resolve_sound ha (hr _))

def deriveRow (read : Nat → Mask) (code : Nat) : Mask :=
  let (i, rest) := unpackRef code
  chain read 1024 rest (read i)

theorem derive_sat {v read} (hr : ∀ i, Sat v (read i)) (code : Nat) :
    Sat v (deriveRow read code) := chain_sat hr _ _ (hr _)

theorem advance {v premise saved base i}
    (hp : ∀ j, Sat v (premise j))
    (prev : ∀ j < i, Sat v (unpack (saved j)))
    (row : Nat) (ok : decide (deriveRow (lookup premise saved base i) row = unpack (saved i)) = true) :
    ∀ j < i + 1, Sat v (unpack (saved j)) := by
  intro j hj
  by_cases h : j < i
  · exact prev j h
  have e : j = i := by omega
  subst j
  have hr := derive_sat (lookup_sat hp prev (base := base)) row
  rwa [of_decide_eq_true ok] at hr

end CupCapCert

