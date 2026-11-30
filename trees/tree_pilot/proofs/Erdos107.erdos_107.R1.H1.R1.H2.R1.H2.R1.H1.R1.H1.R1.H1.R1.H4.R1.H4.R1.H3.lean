import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,false)],[(837,false)],[(292,false),(566,false)],[(292,false)],[(1110,true)]]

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

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10a400fedb50400a200fedb10401003f72c4100210007d4803b72d01001ec03b72c4100e00edca404007700edba30400bf00fcba40400bd00fcba20403003fb654100a00fed9104020000013c100edc940401c03fae541001b403f6e541001ac19803b6e541001a419003b6e4c10019c036ea4410018003b6e1c1002a0032ea18100298032ea081002d0032a610100288032e9d8100280032e9d01001f8032e9c8101200edb650404003b6d8c101300db96704044036e594100500e98650400c02a61841002b42940261d941002ac28c0261d8c10000001fc100edb5704010036e554100000023c100db953040079009875704007c008765004006000cba4204006e00a9842040071009874704006f009874504006d009874304044025d9001001d003595081001c803595001001c002995101001b802995081001b002595081001a802595001001a0021951010019818001d9510100191e0076542040000005f04032e8c81014009873704068021d8cc101500765360401802550d41004009543304000000bf0402150c410000000fc100a9822040100261c9c100000007c100987250401001d949810000000bc10076524040000000f04021d84c10000003bc100654160401801d084c1004006421104000000df0401508441008009321504018018c8541004005321504000000af0400c840c1 0x40269984210904026796421090402650f8e5421090402630f6954210904026a22754321090401630fedca80401610fedc8804013f0edca880401f20fcba880402200fca9880401058403aea441002161007ec7ac32ea6201004d03fb71e01004c83b729e01007943f2e9e01004b83b721e010078432ea1e01006fc32ea1a01006f43f2e9601004983fb71201004903b729201006dc3f2e9201004803b721201006cc32ea1201003f03b71d201006bc32e9d201006b432e99201006ac32e952010069832dd520100690329d5201006882e5d520100680321d5201005f82a1d5201006fc3f995201006f436d95201006ec32d95201006e436995201006dc32995201006d436595201006cc32595201006c42e595201006bc2a595201006b436195201006ac32195201006a42e1952010069c2a195201006945fc35d952010068c5f431d95201006845ec2dd95201005fc5e429d95201002a03b728e01004ec32ea0e01002903b71ce01004dc32e9ce01004d432e98e01004cc32e90e01004c432ea0a01001e83b71ca01004b432e9ca01004ac32e98a01004a432e90a010059c5841d950a01004fc1d94ca01003f81d90ca010048432e9c601002165004f84e01d950601004d81d94c601004e84d01d950201004c81d94c201004c01d948201003bc1d908201004b01d94420101b00fedc4040) (cond (Nat.blt j 3) 0x100ddf69d0864100dd6e9d0864100dccd8661d0864100dc7b590864100dbfad90864100db6e990864100dafe590864100da7a590864100d9cac66190864100d947e3f950864100d8c7dbf550864100d847d3b550864100cfc7cae950864100cf47c3e550864100cec7bba550864100ce47b26150864100d80aaf6e4c864100cfae9cc864100cf3a5cc864100ce8bfe61cc864100ce2e98c864100cdbe58c864100cd09d6618c864100ccbf94c864100cc3b54c864100cbbe54c864100cb3a54c864100cab654c864100ca2614c864100c9a5d4c864100c93994c864100c8b594c864100c82d94c864100bfa594c864100bf3290c864100beaa10c864100be2610c864100bdadd0c864100bd29d0c864100bca5d0c864100bc2590c864100bb8aafd50c864100bb0aa7950c864100ba8a9f550c864100ba0a96550c8641008c48b3fb6e4241008bc8abb6e58241002a3aea582410078ffae54241008a4893b6e5424100287b6a54241006efb6594241005bc7fbb6d50241005b46dfb6550241005ac7ff6e550241007f47e3b6e4c241007dbb6d4c241006bfb654c241009c661d4c241007ae6194c241004cbf9508241007c47b3b6e44241001a7b6a44241001a3aea442410079bb6d8424100793b6d44241005f7b6544241006ee61944241005e7b64c4241006de618c4241008c7950c4241 0x101286ea1d8e4100fe3fb6d4e4100fecfdbb6e54e4100de372e54e41009c7b6a54e4100fc3b6e14e4100ea7b65d4e41011afe61d4e4100fabb6d94e4100e8fb6594e4100f87e6194e4100fa4f93b6e50e4100f8bb6e10e4100f83b6dd0e4100de7b65d0e41010efe61d0e41010e7a61d0e4100ee3b6d90e4100dc7b6590e4100da372590e4100eb7a6190e4100ed4ec3fb6e4641008b8ebbb6ea464100ec4eb3b6e5864100cbb72e586410089fb6a586410089baea5864100ac3729d8641010a6ea1d864100e83fb6d464100dfbb6e9464100cdffb65464100dfcdebb6e5464100bf372e54641007d7b6a54641007d3aea5464100dcbb6e1464100dc3b6dd464100ca7b65d464100db3b6d9464100bbb72d9464100c8fb65946410079aea59464100cffe619464100cf7a619464100beffb64c64100beffae4c64100d84cf3b6e4c641006e7b6a4c64100ce3b6d8c64100aeb72d8c64100bbfb658c64100ccbb6d4c64100bafb654c64100eb661d4c64100c9e6194c64100c966190c64100e9fa61c8641009cbae948641009c3fa548641009baea148641009b2e9d48641009a8df661d48641009a3b59486410099ae994864100993a594864100988bc66194864100e977290864100e8cab7b650864100e87ae10864100dfeea10864100df7e610864100defa610864100de771d08641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40475652931b0405b8842931b0405b6742931b0405b4642931b0405b2465542931b0405b0429651a04057c879531a0405ac428751a0405aa428651a0405b1328651a0405a6428631a0405a4428531a0405ab432761b0405a9432751b040571437651a04056f57c427651a04056d5a3327651a040578427631a040576427531a04057d432651b040071753960b04006e851960b04006d751960b04053a872950b04056a421950b0403fb542930b0404b0865910b040062853910b040060852910b0403f3542910b040531327650a04052f217650a04053a421650b040561321650b0405363e9421530b0404fa432510b0403e5425310a0402ff47ffedba990404a247dfedb9690402fb47bedba969040479edba8690403a1477fedb7690403a1475edba769040087b00091e4010cdc00cbc002ea5cc1011ad1cd1bbb6e5da41013cd1b3b6e1da41013c772a1da41013bfaea1da41013b5397fa61da41013ad38cfffb661da41013a538519f6e61da4101195183fb6e564100af90fbb6ea5641010f3fb6e1641010ebb6ea1641010e3fb6d9641010dbb6e9964100fbffb659641010dd0cbb6e5964100ed372e5964100ab7b6a5964100ab3aea59641010abb6e19641010b50a3fb6e4e410109bfb6d8e41010a5093b6e58e4100e9b72e58e4100a83aea58e4100cab729d8e4100ca3ae9d8e41 0x1007b71f61528101b9f2b59528101b972359528101b8f1f59528101b869f595281007d29ee612810079aa2e5d281006fe9ee1528101ae6a2d9528101ade9ed9528101ad61e99528101acdaa21e595281018b189f6e794ec10178365f94ec1016fb65b94ec1016f365394ec1006f313660e81014a69dae4ec1011eea56e4ec101a821daa4ec1019da1d658ec1019f19d21da54ec1017ba19654ec1019c21d254ec1017aa19254ec1006ab2b660a81019aa1e54ca81019a21e50ca81019ad0dd94a81013c69dae46c1014be94ae46c1019ca90ae46c1019c210ae46c1019b990ae46c1019b13fd50ae46c1019ce8cae46c1019c54cae46c10199a90ad46c10199210aa46c101989d0aa46c10198190aa46c1018f93c550aa46c101995ccaa46c10198d8caa46c1019850caa46c1018d90aa54681018d10aa14681018c90a9d4681018c10a994681018b90a9cc681018b10a94c681017e21d6586c1017da1ce586c10049214e586c10048dd4e586c1012f4485d4a586c10188210a586c1017f9d0a586c1018960ca586c10188dcca586c1018854ca586c1017fd0ca586c1014fa196546c1017821ce546c1016fa1ca546c1014e218a546c1017b210a546c1017a9d0a546c1017a190a546c1017be0ca546c1017b5cca546c1017ad0ca546c1016ba1d64c6c1014a21964c6c1016aa1ca4c6c1) (cond (Nat.blt j 7) 0x12ac1220a964380404ab2a20a87438050909ee12594e810a8432804072300ed965051b18c5ae8b8ce802a0842010a96528060a594681849652a044ef72a58641ed65109042a1082010a874280479d09d44281016f76ebfa6c101cefb6fe62c100bdb2ff6628100bd32bf6628101cd76eba62c101ce36e7f9ac101cc7b6fe5ac1018d7b5fe5ac1018e6e9fe5ac1018cf1ffb5a81018d69ff6da81018cf29fb5ac1018c769fadac101c8f6e3a5ac1018adc876dfa5ac1018af29fa5ac1018a6e9fa5ac1018875fae9a810189729f6dac101dfb21f6dac101df2a1f6dac1019df2e365ac1017f729f65ac101ddb21f65ac101dd2a1f65ac1017cf1f6e9a81017c71f6e1a81017ce9f6e1a81017b71f6a1a8101daaa1f25ac101cadda21f2e9a81017ae9f2e5a8101d92a1ee5ac101b836e7f96c1009a765ff96c101adfb6fe56c101ae9ad76e7b56c1018db2e3b56c101ac76dbb56c1019ab65bb56c101ab76eba56c101aaf6e3a56c101aa76dba56c10198b65ba56c101aa9a976e7996c10189f2e3656c1018972e7596c10188f2e3596c101bf261fd52c1019ef6eb952c1019f99e76e7952c1019df6e3952c1019d76df952c1018bb65f952c101bc261f952c1019bf6db952c1018a365b952c101bd72b99528101bceeb995281017af2e7552c1017a72e3552c10179f2db552c1007fb2b661281 0x15640fda54804600eda55055806a4306507e6cd39c00a8740050454ac7993f5c3bf3d24d47365e12be591d401872091bf13100cb96504ef528cbb803aa49991ddc3fb69e010feda880460fca828043f2a12010fca878046e04a83c8edd1ec4d8ba14dea2e50a8117f00e8cb66a77063737b6900fca728043f29ce013d3fc02a1d0811ab3c6e4eca9ee592812c5ea9ee50a81a7b943a053b403659141ca8d96b0427245af2ac1118c037a6bf6611ab0fcb9880445bfa7b954a05188f98a8c7ac2a190a01018b18e4713528adc824b47c3007717623003f29d0163b0fca748053c43f1d0a011a362e698a18d5691491beca060121ca8ed6b071f6552810fcb8680403f2e1016b32afc86d95b051cc3f219201864b93b0407376264829437e24fc00ed6550407356244028d7f02e4eb1098d819cd8f43fb5520159721e06a2b82be2e24614756a41b20672e423017b594c64116bca7d65b043f290a01225002b0ae90e42d10859a4b653a0458c3290ca01002c45e535a243a3ba00d965505be4ae1bcdb996fc2a1cca015ac52a23f1afca7d53b0429cc42010a74318050c5942c15e23c4bc07355ed6f50feca28043fb292010feca78043fb2a2011aa4a313613a3f30a632d00d965704f00ed9550539729f552c1ca8d54b0402a109812bb594c24157d1521681a0dca9659050a029d0ca0153d))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x11a900cb964042902cdcd9d0800d8e18d0d1ed4ec0cb943804cd004223f12097ab27b4a008b5ba0c6e419804e946d32c2740ab00fc1ea5d9457a75f4062cc02e551415b7360a8cb95a046dd491d2a14e817c2cdd0a778a899cc03fc3eb00cb9840432e152012690086533051951ac32e5520170ce574fe012b509cbb08c03e80060d1aa8fb9c85ff82f819884ae436428cb9fe6b04025d84c12bd23f73122d3bb07500a8744043a83d83f6e92010a03630b036ffe65319047a329f996c10ad2b100ef9fdc2dda940372a04172910186600d8542057fd5fc036a15c10a47c5fc49c48c1901b01e95a0607b01c999fcf8dfc5b0a51e60bb61dd03902e50ca01581ac2e55a81dc1a41a81e402a1c8810c18a84634753ddc1153922a48026108415b24684d20f1019ecefc1a1dc1fb5aa81b71f65928172b2c3cd51fb269ee1928106f3fd2f0324392b53ae1d2e4ec106da7b953a06196e4ec10743208055e5da05e94ca442c10fdb648058d499001ef23142c0675762ff1754e40fdb868041cc07f446c56606600eb402a5d081060a9bd52d01f1f774721ee59281639203f6e1e012bf0e54380ba1a90cb8428058ac38365bf96c100eb5ef418c1d84982e12bccb003ac7bc081881d51c82acc9405e35e71ae3ab7b95028869130e00fdba7805b591f0b8c03b16657a077e6a067866b6403f6e981 0x402e608813730ca842804ab8ac95d53dcf885f5d2594e810ca82180421d0ca010f96ac26501cbc18a3062851cde981cc03f2a0c11a5511c09a8fed6a043fea3f6da81dca86190772a18e4143f064f419250a50e5102905b45e41b0f9cfb4fc45bd5c15b1691eccb845d8fccd8c313127b239136a4b853a04016c133275134011ac18e72ac07d2260be258843d49a0072646a06a311a01985f41878735062b1eddebd290b063d002e59101a8b964a042e590e0100b9540043fad5201062b44062fc30ef0bc17a56d5e523e4f516f6e10b80a83ec0c743280405eb463061cc4b0188006291e9debc446016d1cf84856a1ab17fa5946410018a4060cafdb8a05eb11fdbed0fd0f5b061b418bd3d62067f04f30ac1b8cafe98a05dfe964390579469802e1d0810fdb7480406f643a061a99d19b03f04e4329d0e011220038467e967267023116d0af12f2750807e866f23016c0ae6715bf061a432dd0a01148f54d8edc329cca01a7b643a0400a01680aa07e0770018760098647059ad9a58f59948d88a889832d90e0100b8434045903f6dce012290a500b8730045ba9ee10e815f60fa73280404216432e192010cb86380479d28802194c417b65ff2a27b863f6331fa0cb843804042d4214c60cb87280432e1d201556ac5186b870ca742805cec700ff5af508540cb97480520cb964806a32e5a81) (cond (Nat.blt j 11) 0x418b44ea07632080431cc82016f1c7d863a040062fc86b3c7d864a0405ff00eba8505ee1f9c6a870a60bc67c676842910b076ffa6281c7db84a0431d08201019ad9a41864ba8e96b04000ba65505ff4197a013b45898dc774321d02014713ab3ef74a520a07ae9946417725b474a652a041834652910b04032e54cb14ac02ea54415e2eba6539061ea59281279421061e4ff5a80321cca016bbba6e54b061e990e8187a642a0402990881643951b04321c8601061b9ca90c681ba4e53b04057c4ec4b51ed37d7e54e47e93791f55ac27ddbafe5b05ec99fd9d472ae08742080418693a342a510a07fa544241012c9de5e981a432a152017885764e64af4ea37706185efdeb5f8cdcc9dd9ea1ea55281008742404321d0a012602324eb5b953974a653a05ca994681062087210805db805d3ac8c9800fdba4044a48fc32a1ce010ca87480432a1ca011330fda87804032a1d016776350ac0791372ea40183e144f83cd9b4fd8a26e5bb061bcda74b93b05fa43d2996e46c1a65b93b05ca018390f301bbd5e53f48f82c50e0ef0ca19f4036a19410ca72080699354ec1a7b642a047537140060f8025501416633ec00951010498d6c1c803b32bf6da81a64b93b04cb432990a0101ae9ad84bc9bd5b84a8edc04a5062a5f89f80af91b018bb53b07b0fdba88051e83f6e12010fdb8280402e61081 0x7f94c4241d86e53b043063c08c5fb4e815902e590a0100193b61942410a8632805588000ca7410432623f61601800638c1fdfd831d0c6010e602e1b952c12cbe82802f83060cd4f8192afe9530904fcc028d4a42c0570060fc18b900ba9630418330b6c8dba7a0418a56e0068f818791e3067b01830060fdee99917a0c8c025940c1842950b042a54ca017270fb763182a590a0136d1fe1782220648761b952c1060a41d884201111ef1f618a81014b51fc31c84201125c7d842a053c761394ec126a02ea3952c179bf4bd80064981bc7fdfb91d51e49c03fc06ed06a060c03667635702064949bc1b819dafc6a1e06d6f7062c0ab0053b0096513058cda6656eb501a1ffc5062c07c41b82a83b7a5944241eba8519050a1442810019e3060a8280af81adfec02a194c15977e866647b2bf0650fe21bc82a190e01060cad864a0440639c18bd3ff0f90a77b667a42a530a05492e97a4ec120054476d0f62213b2ba4e93b0481948401e90730638aeba55281140254c4814fe00e953507fa4c4241019bbfa54c641067a8eb018e24f841172148052a00a965105417e0669dfe81c0ab9b00a95140402a545817af5fd00a651207ae944241a8b954a04e061dfae194641ed86519058c12f5194aa4024c40c13839c942a650a053bc18b1662664bae964a0419be070642910b041d0c42011b5663)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x5cf81abc063dc9841a6a065bd5581979062f4dc43f848018e522427b2325c3dc1f980ab5002e99441eba65090448449ae9ba56c1066c4197e7e74682073e8731e9851090418a47a40a40a1db8fe5b076dbf96c162b851a071f6d8a8100a0f00018a4062ccda427621842e90700608000ef0db84380468dfc8016f0db84280422e57fc56b68084b953a06e1394ec13707b3016e818a9066881b0187e12106d063c5cb01aaa063948bc1a38061f018ab1253d3bd3addd9ec85a819c1d5607127267426e016e418aa12033e0659818e4061f41b0193c00a9732043a83b018b107700dba7204036a1c010fed8780402a1cc817a42637622291ec063f42fc18eb72606a9003b6e80100eba630403b699c1068bc19a1066e42a41cc19794a2123065882881c8188586b954a04cdc6b43772ffa628176b1003ad66c7ec0659405ad061f88881a2b73b065d4513d47e063d8186f1c03fa55412252602640765390c183a4e51f5cad964a045b89d99845d00061b0187b269145b49d59805cc0061852f8194183700c74240499c0061d9d8ce991e0a98196f6418691370d4d0ab840f2060d45c32b65528127100aa01bcea08e405a4760063b47e41a22061d610e546c115f2ad4c1820ae54681060c7db82a05de4de819361f9629ed8653904bf418f101cecdf818e806184187006a9d5a8a20ed89fc193d 0x13c19b906e7e026a068a90cd8969ee14a810002a10d813310ca430804573066800a87350578032a10e01008743004006aa819777b00819a94a536c3632795bd001a8eb88ad6f13990dd482814e71750638000699c1a656394803ae54c1a4b953a0456770664223ec3aa065c8196c2e623e7e75be1b02edcafeb8a0419ab06057b008651304181dadcd69d6e4ec11f05e1060e1de819eb001a7f066811f0d8f72a58e41ca9db6b054f002618cc110196b3631a94abca8d95b056f02a14ca0152b018b18d6a1ee56c117b1be0875328056a14a9d956aaa16d8ec1001a3500ed953059f8df6e9fa56c17735803a595c100a7526041ab5065c8196242ec8d954a04186e6f0066dc19ad52500a7420053d10e9d4a815ad4fb0c84328042a1d4a0162a064a6129d4e8184a752a056bd3f4321082010eb5eeba5e63b07f98c42410018ed1681633a112e0638019a90649c3fae9e010ae064c9d95006aa418b9060f5f855a930849818f446016b1304ba1331310628c4d0016137f487068aae1fa56c110e8036e1d201b86e95b050f0196a063c04a005f413d37b3803a6154100e965504498036ea101360120123065904af61ba56c10fa0c029d0cc11627355e00e50e00be0668939800669de3757c1806cf1f6e92810f87a97350f30e3d64e93b042f71f590a811320a9017b018bb5ea062c04cc1fc1923) (cond (Nat.blt j 15) 0x10a406406306dc41b6f06cf81b3c063c17f5ce802a59141391d81a647e146042c23410d06b8c032ea44100ca96404888ad419ee233060e419ea2282b047206980898be49b8be8f064bd4f80065ec7d87c50bdf063b01a615f97be231065b01b38473429065b86f02bc2801801b6d73606ce8b43d061b8186c3780a43208040329510100ca744040329d18100ca644053a13911b08250b1633932f00ca844072bfa56814c837ad90c64117628067e0a6597c1ed4196306cbd1a908019b406c069acde819721ed1e84260638c1a38228065946cc1dd706d91cb41b3100b9645050cc18640098540056453892f87e919b6e3e56c12ec2610bec7db64a05090d84e3313272c8b6a12e4ec11c1920531a43b91b054bb1f6d52810843108048876ffa568116c22d93a4ec1017941b376371762e5068f01d4c4201068a81827ba65319044066dc05e27a706cd0021908815230609018f6cafeb6a04b8019b4068987b80062c81a275bf7a433406cc419e33282bd5230689418f42bf001a79066a0fb819802a1d18132a273501b697fca72b91b0479018f13215819e00757e7271068c50e98b09001938069e01a76064c0193d1b81b33f117e0710620feba88043fae92010614403aa54c1064acc8032a552010e316533e15039400a742404029d09816a407342f7f44f53f93b71bd063a8197f3222fa (cond (Nat.blt j 16) 0x528cc06ae4a0618047622b542a062084320804485aa14e1e432060952e8c9d44281063e9056d0019f026806ca46cc1a6a0b963280612a58e810609c196f3786e80fd6a46a2063dc19f5d394ec1264c8d742a060a90c6814006fb06ac1a9192ac7393740b963180418f256701be419bb47806dd403f6d94106cd819bc7a00698c1a617e27684355f9008742605b0d46a24cf855006531704fd9ea1b849a4601bd5bd019b747477d06981efd7d01bfb0075320042a5cca01763064ec19b77756a26be26631b89cc6582c10881d13e052501ca58c681829631a072365ca810c82108040ed63109043bf29f58ec1ba4e63b056f01a7a0029d082010e95eac8d974a0406e506a9429d4c60166f0703ae0a9742804fc803594d41005410107f58c42410a7410805d258c68100197f066856e8e993c8e9c2ec2f4042f27f237223067bd72e1ba7e65b04298ea5981999efc7c8218be41a243f800e9c6c8dba4a042dc0069bca061f82f419a92241ff43d065e8197c06bf10c50bc1a21067ac28c500c8746049e82d48c8af0186563c66222e46a066f81b50a87bba594c64184a653a04006be019fd06bd87ed0e48ec0329d0815cbf0da88b9ea5cb51a07d97b002594cc1061b86d88e81a70ba7e54b044d019ed9394ec146306033a00197b065f82d019a01fb1f64341e1061c41971065cc19c02a55181 0x5106eb419af060b5ba1bb9bc8026184c1061b018a0244f5af5b94025d44c16fa664060f44ed9c09299b16e0b34ca1842813419f0001a277b74e44bc7ed5ac3426ee10187d001b6e7647665d38dfb01aaf47266736b1315ab46d069f4aed8ed6f5bbd0b58fd5dd0b94cf2a3596c113443163266c06bd04ac006db1d89d91cfc1a2455385fa81aad4705a929994da772a582414b87e746a069a01a60767a87b65b04ab4bc04d5af5ad58f50a5bcc4d14bd9a6a2e54e810ca83280598d6bc310c8201532610b04ca14428106796a16d86c1011a8021d088173e2e8001b61067e52d91801a28062fd5b803f595413fc063d10cd0e01c31d354ec1c74d63b04192e07506ba5c8cff40733068881b3b067d52c8186f190a47067dcbd850e6107941a7c4e6515060edeec19a33ac381abc006532205bec4c1addad4192a3b907a3e92e58e8151654194006ce9cc1cbc0329d0c12f206eac19f14a6601b374ae061ac032a5d0142400eca73050d819f1065cdfc5dad1a98b18b867b3071615b81a4806ad8025d4d417ae6bb3b30656f725bec1884c1b063d75e63b060a9cc681c8d752a05d01c9dca01abd2b942e06618499ab54f418d0dc182a4bf1c1920595cc072672712c2ea2a206d955e819f827326e4ac06cbc19e9067ac036ea08106abc1a2d0bc3ad06fb81ba200eba730403b69dc1069))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10053202054e4c8281423068cc1a31066cc19b1065fccc01c7400f985504f1224702b906af419aa06698206acc458acc0061cd3a1353a0019f463b4693a0001c29069d721f656c1064a83fb612011fb58584da63a042b019f063787d954a04321d0e0101ea0be032a18e0100a8651076a194641da6e95b050b8072d72b3783ab32f3213f401e8c1cab00953130418b80668818e806698fcc1a280dcadca4dd8ea4cb5214bfc1b3b56b56936712852b6374680c8642804006ad4c068ca196e46c10a0528373566a7b853a0402a4063065d48013064b0bd41bb442d06aa41aa5069801bbc101b33681ab1a75b63b05ca119818e1ca9d65b041aef2324307f6062f01824168001c2f1c1bb9064ac1c23463720061fc19292f206ec50a81aa606ad018ed071ac1a3d069e864a906b9818a30669cfd53e90bc9cafed8a041aad36c06bb401d8c801278068a4196fc4d863a05c07773ba75b91b05cc819fb001c2a778068e019242ed0076422041bb3064941bfd43d065bf2a354ec1071e9be41878423069fc1a7367767d37b1c353f563065e928e9ed94e8110006480ba41ba86f70096515041abc450801a7c3bd09281c89690f63e43f06c884e4006aa599c014c40c106e462460668002a0c8201459c96f8076906ed9dac1a73068b81a6b7e277200a87470402a1d0c14fd060e0adcbe84ac021d0c81 0x14734be3f900ca732046801ba74f40741ee06c941aea00dba42045b488e12a54e8100da840041d4c88295f98489ef82b41aa7001b7d060807061801af506b7a97a73f4427212c9984eac1bb94c1af30c600ba861056a10bd7992e019e700183e4b0062e9fec1934669009631305db92d8187942d67a16e4b30763108041bbc3722a15b3001b787fb009865104183a7a14214ac7a33ee3a506ecc18b6341ae057d06f993d41aeda7b963a0402590c41062981aed7f50633a107537546706ebca4b10699818f04282ae33d7334ae2fe3a236e631950b056b819f1156b0ce81ba233d00c872405ef44b329b94ec182a631a04006b991fcdb72bfb5a81725d64e53b04329c86012264a32ae7a9001ab506b881cb2069941b52cc006dadfb81be37773e27753f537906e9c02e9d14162e06b881b22601a33062bc18377ff0608da919f8dd8da9298e8819b372e9fe56c15a700dcb53072b6d528187cb54a052e41ae2171c8db54a04bb87a0c4374ae06ea14c6e42c184db53a06936d4e810eda42807b6be62c10da864806a1ae56c106db3b7eea28100a8421043b610a010040db864804d981978001b3806ac06063a43061f53c9d339cadb86a041aff001aee6fe063bc698694306ab01a7fdc8651905606dbc18fe4277655613bf062e17e4006cd1edc1933060cc806df41c3100ba76504014c8001) (cond (Nat.blt j 20) 0x48dc025948c10fe97480419bd001b3f062f01bb906e8c18ea069b149c03e59541474116b9fd01ab3064bc1bac00ba913043e1946e42c172a57f26f001bff062a91c419fa06506efc1b3f7f1065d1480f8d7fc1b7306dfc8ddfdc19ac0eca7480419bb06cbc99840054321041a7a069a03210c20122d001be306dec8cd1b5fcc19a806cb098dfb41970067d81841bbb06ced3f0efd7ad3bdaf488418a65fb06dbdaedfc418e20b151206ff4f3e59653109041baadca6319046268427530a0509cc4281653910b041ae7a73b91b04084a632a05bf58ca442c1dca91090407deb1f993d1188006dcc1b2f06ad01970759464c2c17a477c1a946056d1a523d0019aa0a50753208041bfd087520805ac488c18a4065b01ba177f00183606bec1b36068ec1a37760073d88c95948d41ba20698c68cecc806aed2983eccf313698e81068a0006ec01b241af5233c7b91b10e819e31a306be41b34381ba806da019a506ca0183007eb9ca73a04029d4d414257be1602818390e833012e4ba1c1c7300dba6104193612c00feb6507b699464117746e068e01a3cda7e65b059901b7a148b43bc3ccc532960b04006bc41b2c06da85d96981a37feb6519045d95dc8ab1369ce81205dc3bd1e8e9c1aaf0019b83a10b0ca8db6b04006bdc1b3b0608c19a21c193473506ae01b018fe073a5a8c02ea54c1076 0x50f51f1bc418e853a0b006590253e43a001cf5063d41bf25c1b7c06290b281c3e101cfa06bd4197f062e59901afb36d7e606de81a6906a8c182e47b5a74ae4323fd071818f81aa1082a800708c1cf4063d01bf136c060b52b567e547a431070fc2bc193406db14e019626293eb7e133c06dec3c508d0ed0bd0c0eb140b40b0a87b54b04fa01c303eb0b00b2061b06ec00708418f206fbc81c1c3b06ee419f6075d83bd4f51d07d12ac7c0182b066b989c1b6a06ba8196673113042273f060941be71f21a40c1aa24f247812e1a5069e9a5e50db653804006ba12a41829598f578fb6be5ac106f803b69d2015a9f6d4e811a0473001bb31ef064a018fa5371ee4a51ea62106d901960063a09ac182b0c45bf06ef40070c81cfb063ac1be806ec81ba4116070d01c361ee0649c18f96205361ed4a406ea0182406426a50182a064ffe594c641653b91b056f01bba00187b00ca843041876069fc1d3a0819af0638db91f06db01a733ef630001bf5073981cf6063981be3201b6d0e33ac2c752a3f5531073ac1ae6065c18d4cb8cf9ecdeddebc1a74071891b00321090106c9508802e944c1070bc9d90ae10e946c13fe1fc00c874504de8ff81bff06dbc1fb29b54ec10a03b61a93b9060e80073801b63063801bbd0097637041ba60678d1851e097f8337065a41b52fc1c11949c4b06985bf01aab)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x157343667206f981bf21285c1aa3060b819f32aa061a82065fc5a50ec18c4070801c741bd71de00070e538c1bf1063f01a6c0b7070c41bb10618c19e657243567106f956060b419f22a9061a5cc41867075fd9848b049c1bbd06e895958fc8a0af0306d88187f2e0081aea26b0a5070842801e41fc0071c88a54b02b8684f882a01aaf010e01808a00070d81d6f4e0061800194c4411c18f8069a02cc1c2d06eb419e256e43166d06f8419e42345a816622806fb41a2a1233ec062d419be067c8bc002e98cc106ff08bc2441d69069bd7e01b7d63a22022306b941cc7982812ac1e4aec187a07606cf41e0006e9c1c331418f64bd069982c41c2b06eac183d067815b10bd9ac1bbf06788484fa81a7a0b222b0a94328041bea0096437042f06e01d664a80a21b4065d97d4583e59442411b4001ba30748018b34b9060e42b81ba706f9c1d6206ffc1bfd4eb26d1745e22a12a20629d4e0025d8cc106ddc1fc183c069fd3fc19ed7bc136137074bca9c183e7b4067cd4c6582c100d9755044887a8fbc1b9ea80062bc18b0076d82a41c2306e8c18ab074841b260669818e067b067b85a81ba106dd01ab6111f92d41831060d5f9c29cdd03ea5d201062d45901bfa423074aea7fb5a81072d869c06e86f0a74b53b05f84243547e060ccdc019b006fc41cee001a370a406ff81b7e0718801d0c801 0x11ea1e6019c9cf97e36dbf56c106ae00081cb006fc8ab14d41a7b7363f6531065cc19295a977806eec19b306f678001caf076a01abc066d019b2119dc1cef06ef81bba6a5066e1ac43b6a1e017aca8db54a040063c81c7013e072b01864068a51f01da306ae429d8e01abb322076e019a106da41b6b06ecc1db600a8544041c2706f9cd2bf2e473712646f6bb00ba841055852992d8706fb0032a1c0146a57c27706fa4bc1c9ca081b76066c8fc95849f81ca727f5bb070d43fc07a67a4643b91b0449d1e0fd1ca10c6816a80fccafe96a04f88ea81bbf321322001ca4474a87b94b05cc51a729b656c1072821f29928147253906f841b6e77d7a377b26ec8db64a041bba2e76a212812212a001c6306edc1c7b0639c3883841c3b06fec1a38074801bf906eec4c52d93b41a76201fc1b2a771061a401d0c8c1061981afb06baca801a3d00975150419e617006ac81dbb0097611041b6906694329cc20147c5f206ea001d4c08143a070bb236dd2810a01773fb22e2a707a013981866069bc2e81c3406ed01bf43818ff067a55d50e19d01be8081bfe28764186c060c0ab019f5001baf070ecd063f93941a6e0b9070cc1bb30619419e857443767306f9c19ea1293f206a882e88cca06fcc22c3987881d704b20ac1be06c9019a007416a1bf001c3a063f53901a6d0b8070c81bb20619019e7) (cond (Nat.blt j 24) 0x5d2e54e8106d943edc89aa9d36d4e810ed7428040064e41caf066881af4063ac256a36f6e367b072dc1a72001c7e064e01cae0689440c1ca263287b653a05a8caf18d42c098c00688c1c7c875b91b041cf77fb074801ba600b6513043d41a311f30e117b6342b9873b91b048fd8c40064c9bc81c780669c19ff06e8c9071f194ee42c10e200b6535041928060118c6e42c1064acba09da1d6e4ec1066fc1ae967036400192d6ed065a819a20638d9acc067b99bdb8cd5a7728631a041caca86b93b040074a81cf7064a81ca00096535041c6f064bc0372dcc106594197d674065fc2e3e594c241063fd727e58c4241062f1cad8c68152366300cb72205d2d8c68187b954a0419e3072e89c5991ad89bc36e1ca0157b07a728651a040063ecae099a1d6d8ec1066bc1ab966033401308193a063f509d7841c73074f818c196606fc1aa40452073801cf306fac192f6231c28402590d4109dad6fd6e01e41d6c072f419ae0019260649d4b018018ac067f419a1078060f8fac025d4cc13bc072ec32a5d201071c018b01aaca9ed6b057b400648c1bf4063f8b06f941929477074ac1ced5fd06f9c7d819756a267a66c00ca871048624181e26062ac8a0980af019aa066a00194c8c1066cc1c6c7621e12ee072a81de90c18ec062c1884bd721f596c10029c8420122e001d2506efd9f003f65941 0x10f613e6e90739c0066a5206f9de801c694dca01a75064a02a5d0e0100a7434041e257a406ee4f071ad5d1484da21e9d0e81341bec069a819e4062c418a90629c1ced5b236000cb967042a0806aadf981d2e074920e9d0a81141971087320804320c8201062a72365ce81001daa6ff201c646a9064cdabd9a9ed60a9d46811272b300197c065f868c1bbc775070f81925063ddca5946812ab2602b0739651a06a2e50e812af074909c8006ee1df41ce353a06a88192700196c066d41ce2008071ac308007112d001cf1065d81973185bc1ce7073a41e28071a41b41c7d074b46fd7adec5ee46a08b16b98981a3062a4e36205262f3325062fc18ab063b59901b2e06aa81a6c33e6e34f1a85b93b0578d4e018f2081c667ac4a3060981bf95e4074a93c98f81cb81a2001bb8068d04a01823a85b91b050e832908201001971075901a01d280d79889d6a58841a2b6f0070cc1a31066841826628a7cb54a041b341a472900196f262066671081c3122422b6ee6e6074907d4ab48dd4818f9cc00065b19c01941c7506ec81a2e066d819617e1072ddc8419aa0729dbb41d65071bc3b41de87fd3291a9141b7a401c2c06cc81c46ec481c9da8dab436d4ca016f6072a802d94dc15b90f0072fd5081afa063dcdd5200a959f0193a5b641e4c0074f4193d072cc196358197a068a81cff0608c553b))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x51810f8183a7e607a06f8d2dc1ae94f03b46a7075981ca3067813e13e41be9081ce443f4fa4f2001ab27272720db86380404c1dab072fc19ed681c22070b01c2e070c81cb0381db8065f41ee24a9201c340688019e31ea4a219f8d4f9c941ce90db8548053b2146e42c13af46a43f0db8628048bc1920381ae1075f0ef58aa14681016072e98543067ec7941978065c01c21070b41cab26053a77a53e314f5caa54681301abe120001cb851868196e065c01c2706ffc57e419f8002ea50c1070a81cac3ed66e076d94bd1ed4e14983073854da1ea50e8106b841926001da14555d3290070901bfc0cb743805f80036e9c0166a065a41ca83e9076c94ad1dd4d0182b068981cb57690065215041eb5065c01dab7ba070941ca300ba875058a10b50b8247e43b6a1071c01921063f51c81a11e8a950f8038b076a54cc18f206adc1c6fa6b954a043d832990e01004078f00101e7800407a9c01819bb630006066e908c01819b900a97220401c1caa007073840181d38005075840101d6c003077b00081ded001d636459c1bf206fc02667067804841c726ad01806fac1bf1071bc7076981d2c072c01c75071c44b81e6706ef41de3069bc19bf06688186600a743604183976100a732604192c6b20b07a007f6e20a00db873805cd41b7c3fd0a7320804197808193807f4751e900197d073cc1bee 0x41afe1f1064841d6d063ac1aa60600b5068bc1ca2078f41f36474696e81a7606db81de3075adfb41925063fd90ea46c1074d036d8ca01560c8dba6a04480bb54bc1daa2b90065316059214c68165a531a06196a4ec106b8508729764ec1074c5dac3903b294a010675a2ca8e93b0402e14d4165a831a04d001f01d20078901a2e07b441af11e4063d01d60063c01a794c1a22071d41dfd07ca4021d0cc106b921d2a4ec1764074a00372e0c10603b3ebaf98b04c4635a900a6513043b002ea19c1074e1ec1e8296e1868106be818eb074cc390021944410e2077bdd32e0e810b6063855d4fe614ee46c1067da0c6e42c165a931a041cb764a831a072a364ec1001b41b019ff067d41d6b0aa069a81ae207ab15cc9919bc1d756b656f5b20ae065fc6986941d3f761001dbc077841cf02c1b01ac1b81ae11b4063801e0d84014840c1067cc1d694b2069a002ea4cc10718d6c95bd5a15b821d0420174a963a05eb15c1d2a4c68157806cb01d3f56dca6d93b05ca98c68109ce41d370be17e0bf067a4017c0e7067a00081daf001881ce6063070e41c2d2040c1ab70689c1b86a87c419e4062f15941d4021d0d01001801901982181c33070ad17f0481c37072e4fe99ec1de353c4a826a060f158d2e41aef01707aa018c195f68181e141c32070a907ef4401d90d81070941c2f070d41cec6a262b) (cond (Nat.blt j 28) 0x1650b018e906eb0056e6375a442c069801cff003c43dc1e610f3712ac1e745ed4f072c00eda65053c13c5cd01c3307aac1d7606ffc19e8074d51bc021945415a30a50085311040218c4415aa781a71576da6e93b07597a4ec10a7c7d652a054ec00e90ef078f82a02f51501d6f4a3079b179418235fa07a91cb418e566406e993a13a53a81c2c07dd80210c5c15aa12e46c12c1def074b0bf15ecef018235a400fdb8504363e57f062b1690cb4506300d85350400e30e4077b01dbc5ea74a863a041bbc0699ff60c4241074af1d360ec1ca6d83b0431d0420174a631a0400e30bc069bc1f02f42c5c8418b9477079816e52f1be01d63726da8e96b056f8cd31f6a128106ef80214c801632071ed78000bf074f41dc2e41e02c48844473079d1bf418b5634078f16d52e12e52e81d3f06ed1d0ea46c1843b91b058bd2b15d5ee55ac1dbd001d42ec1d02b82d41a6806cac3cc3881adb6b9381ef5062c01d6417a0758862fd56f17c140210c4c1f98431906a0ee46c177d2aa2e8076edbf16d4cac3d8cb8007176e465062a05fc1a7f002d82c01a630700662418ab175074f41d3f06c9818fb0bd0ee06ab81caa0065314046076e1be56caa16e42c10f000851000419e00ca8108057caa2d4c6813e606ae50fc9e000aa0c1da306c801aea2e07752a5002a5bcc4a17bc19ba001d2d0670a8068ece 0x538c1eac625528764076895c41e235a206ee02068b41a2962c62e001dab12e0e60e71271280734e207aad89149dd8c1e225a106edc036a58c11c1db50778c1da056f077cc1dad061841dbb06fc01bf25bc663064ce1d6a4ec12be0d2e4ae0ef47fd8e01ce7077f819202a327662b27d74a632a04012a101db206f4be07a9d88148dcfc1d7d56c00c87440723699281063f0aa001271211231220e01200bf06c0769d2ec1ea45fd060ed4801ebc075e83d5d95bf148d48418fd52206ef95e99f01bac201f7b7bd4b43b400874310402190cc100875310402a19101063cd6bc18e7c8d864a05d941bb507dc81d6f071d41a2000ed86505ce87a01be46371e0074d1bfd6c01e6543c779003e84801952d01eb50ee73e063d99d41bb7079f57d93e53e93ec1c3d735076806074cc2079d56dd6f96b9be01e22067f1f06f8c1810d000ff0f10f80f90b70b80ed73d063d55c81ba406ed81912cc1e7c5f54f84f94fa734075fc010c8081069b96e56a98f436a10a01760077fc19ef4765ab5aceda8519041a7a06fbc1e6d079801a686fa6bd064b19b96d000fb0f406a9c2d03d43a5ce418f156e06e801812bc1eb067006ec81e785f14f4730075ec182f626077ac6345077f5cf9a5f71380c42707b90748818e142f13666d63a0689d7ed0a0c4281263003e43cc39dcdc1c36781d79079b96dc193b)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x1005a45a0488207ab41bb8066b41b2806d804dcee91f489c1cf44f6077bc18b132f00a60b16716416112112017f06c9c1b3f06edc1ef6fe965390508440c1fa0064ec1def22573c077b42079a5ea82e1e817cd1ec1cba069953d02c08981db4004fc2078e01b3d76206dfcce8182a001de3441af14c1b3c0f6074e0306b959c4407a8c18a306afc1deb5ad0ba0798dca82f81b7e077bc18291a0126129127001de250706bc1240ff81b3b0f5074dc02ea40c117a0e306e983901827077ac4911dc4942d03c41e6566f653a90b05c9c1ea006af05f56a84980081dbf5a200206cb4008193500b13a398f58f0187c141e32061b81db1074c41b350c1ea266a63f66006ae06c06e836d94601060ac013c2460f567e63b0c186c076bc1afb1a306dec4a0400eda74046901baa0668c1ce61a30628c00f213a17106e8c1dad4ee07de55f01eb74fe07b8800f20c6638061dd9ec1e2d061a41dac06ea01b3006be06802665079f419a1073909e818a1060a468468800f1148134132637061a01dab078b18d99e81e2863963826563a1b406ac80104d5adc0141ea900407ed80101a6800307aa80081e7c0ff004c44ac1d81db1076913941eae62752a061955cdd98b076e4206fa03075901d6663c065fc1925630004c04953901ead6265297650768d5c81e2a064981ba762f06788012f124241db7074 0x11e54f0001f7e00ed9330400a54e100294588017900a6433040177267005d802590cc1006e1ec400a85e3006dc02a1c481002a00194c541001f256e90028dba400a20053102040119cc01907e60061b0317c8014c0638c0106b8036e9d010021ac5a50036a100307ce80101f2600307cf4014698182f0051a653a004077e000c1e2400207bf00078804e84ec5ec1b6132b6c1ee654a074b419b23c27ff4f907b8819fc0c1c25521004e45e94681ee5241d2c066c5fa01cf41b85ab5a6070901a69001b2d138077f85c81b9306cfcca5907b908074ad92a54e81078ec1bee066bc2a1906010a0aa98ae46c100a8626041d2d075bc02a10801067dc1cae13d060fc36e14e01001b2606c944c819c5c81be8481ebd0678419bd075b0dd418e1060f4cf44e9fd84ecd88400dca83072a36d6c1362067ccd84006c884b81be53c1eba066f818be64db53a048077fd9c432a1920100ca86406ea3e56c1072edaa43b590a01a64b53b07b7ee9a81001dec16712607bc1112706ef4707ac819b606cb4bdc1b650ff066c8ac0695ec6192a4ec10d794ce81e23077d419b966a075c01ce0062d4cc0cc81df33337be4fa37a335066f4cf41e2933bba6f95b040077a5b341eed384901bba101eaf066cc1b2a2f4066bc1e67069cc1a713bd6aa0c1df3668072f8ab018b3ed8f96b04cb4ce8cbccc81df04f7330) (cond (Nat.blt j 32) 0x11636e7006986906bcaf4589bbc01ae13f721006c46884f9cac013f47c004bc7f802b706484013a067dc017e133063900133db6f95b040129da8e95b0401274e0004c329ba56c1005d81a2c00ab18c802ab377004af2ba55281004944b19c0012b1ee004a97800129c7da64a0401270628801267610049418f6004901a67009fc1a6800599fcc0165167062a400f527300594589db8016477e0058c1a74003bf693a4ec1008d58fc00f6435003af69394ec1008c50d800f5c74d93b0400f34f10039de84022c0e67aa008ac39449001351f3009ac1832004cc1a7e0089c1a7f003af1f6a0a81003a71f690a810039d8b4026572a851a040263137768009887f001fd737008d81b28004ccb98013206da001f9643950b040233821950b0400ad071a800aceda6539040233dca65390400fa071bc00b01ef7b0007b81c7f007b7b6190e41007aeea190e41002b01cf2002801cf5002a1ad001e6ed643190401e407484007d075b8006edc1dbb002901e22001e01e25003a41e26001fd99000f007efe952090400f107efeb510904007a0ef6fb003b81e3d003b7b6144241001d9a80007b5f7001ba76f7002e998001b2061d801b15a5006c1da400e60a865180400656e700198036e1c01001997ac00605ef001a17cc007e9d5d0007ea003ae55c1001fa6561001e65531001e6600da95304059ac40 (cond (Nat.blt j 33) 0x403b6154113c07aa41bfe0a1904905a45b404c49c40b00e3074a04f84bc4905901fa7079d03fc3ec4c43c43e9eac1f42f01bbf06de6a2e54a810a1ac1c78060d436990a01060f019770e271e6c3a4012c12116107e904981d83f830ae0f10ea0e87af060083f03dc1bbc071d9b004b818c1d02cc1b7707da01bf97660ff0b007d00938d204fc1fa2065858e1d064cc183906ba83130069c1e9836d90a0107d981e6c06fdc1c69076f01f2c0a662d1225401cc285636064fdb060dc4881a84f44fc1fa012c079b43e04a83d9e902d01bb806d881ef307485eac2e01bfaeb5310905ca6a12d4ec107c0ab761218430a041c3b060d8192f004074bc0142f40102f400c4d00084c800c3d800828630020b86839c2d9206a06c0ed0a0c43ec1f751320aa079d03c81a41bad3400e2078d44141e6106fa82f4206d07b583d81840078d03104d84dc1efe06cb41e3e079801f730fb0f0083d418df6a9441fed0aa06aece060a800fa0ef12f07dc81e3308306fa01dad0a4a42d01e3f0a3b04a455fe13074188c6a80f5003a81bb106806012e0f312f06ea41e9cd01ef40718c01200a3a81841a03c84b81f7012d7740961750609d2d429c00ed077282f81fe90a0ac1ef607185cc82841bbb0730b7001be207cbc1bae076a5cc43982802901c92cc282a282f4e076005849f4e9001b41a71a51b02be13b 0x400c2385a400cf7f70031839c00851350020750f800229eac00c3e400c5bc00ca0ac003070440081bc187200217a00459e004070d800c1fa400334e5800ce0a500216700e07aa0594306cac1eba06d9c1d3c082c4034e06620a07a9c590206ca81eb906d981d3b7be0a1d84c81bf2061a471630f9067841cac07106f0fe00c3497c19440a7884c41bf10c277c0700e40fd073065e000610647cc0c29e1a8b932a053801ea4072a44a838419760722a0061c1eec3c449c025d1c188a6c4b81bee16007a8c1df10095317042e82fc1b610ea642804197307acc4f41bc2d18e038dee1ddc1f270ee071c8186d0659801029800c59400c4b8014700413700316b00207eb40595602079e44904d82903804f83f43a029241620b50a1d428687b707cb41eab4bb0b27f4060ec4c42a42fc05c2904e81b828c183a070842c03cc0444a81faa1671321271c2cc1d2b104d42168701a81983c13bdb0e007dbddb4007b0aa0ac07a))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v294]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v566]
      cases h 1 2 4 <;> cases h 2 3 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
