import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,false)],[(325,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100d00ca9850400bd00ea8750400bb00ba8730400b900ba8710400bd00d98700400bb00b98700400b90b300a9872040081c800b60b000a98700400b100ba962040440366180100f00c98600403402e6180100d00b976404007d00c876404007b00b876404007900b876204007700b87600400750a200987640400730a0009876204006500ea85504006300da85504006100da8510407c032a154101d00ca8510406c02ea154101900ba8510406403a9d54101700da755040540329d44101300ba7550404402e9d44100f00a975704007400e875304007200d875504007000c875104006e00b875504006c00b875304006a5002a1d541001a1200a875304006600987510401402e1954100400e765104008501f000000f04021d950101c00876510401002a1d14100000023c100a8743040000006f0402ea4c8100000007c10098734040000005f0401950d81001d001d0c8c1001c801d0c841001c00190c841001b80150c8c10040087515040000007f04021d44c101a00c54130406002d504c101600a541504050029504c101200a541104040021504c100e0075411040140294c44101000743110403880054311040140294854100c00a421104028000033c100542110403401cc84c100b007321104024800432150401c6004321304010010c81410000002fc100000af0400000bc1 0x1a874109040264fe54109040262fd54109040260ed5410904023efc5410904023cec5410904023adc54109040238fb54109040236db54109040234cb54109040232fa54109040230ea5410904022eda5410904022cca5410904022aba541090402281a4a8541090401b80feba980401b60edba980401b40fcba980401b20ecba980401b00dcba980401ae0dba9680401ac0cba96804012e0fe976804012c0fd976804012a0ed97680401280fc97680401260ec97680401240dc97680401220fb97680401200eb97680400fe0db97680400fc0cb976804016c0fe876804016a0fd87680401680ed87680401660ec87680401640dc87680401620fb87680401600eb876804013e0db876804013c0cb876804013a1670f987680401381650e987680401361630d987680401341610c9876804013213f0b9876804013013d098764804013e0cb654804012c139098763804013709874380400b409864380401360c654380401340b65438040132096543804012a0ba96280400fe12b0987628040129098742804012709873280400a40986328040123098741804012109873180400f20ff098760804007c09863080400fe0654308040170097210804016e0c6210804016c0b6210804016a09621080400ee00dba920400ec00dba900400ea00cba940400e800cba920400e600cba900403c036a6141) (cond (Nat.blt j 3) 0x40376eb54219040374cb54219040372fa54219040370da5421904036eca5421904036cba5421904036a2bea85421904036efea321904036cdba321904036acba3219040368fd83219040366ea83219040364da83219040362ba83219040360ed7321904033ecb7321904033cea7321904033a22ca9732190403382b9a873219040336b963219040334a963219040332d863219040330b86321904032ea86321904032c17bd76321904032a179b763219040328177a763219040326ed53219040324ec53219040322dc53219040320eb532190402fedb532190402fccb532190402faea532190402f8da532190402f6ca532190402f4ba532190402f21e3a9532190402f023ea8532190402ee2edfe432190402ec2ebed432190402ea2e9ec432190402e82e7dc432190402e62e5eb432190402e42e3db432190402e22e1cb432190402e02bffa432190402be2bdea432190402bc2bbda432190402ba2b9ca432190402b82b7ba432190402b62b5a9432190402b42b3a8432190402b22b1d7432190402b02afc7432190402ae2adb7432190402ac2aba7432190402aa2a987432190400c3ec0088c002a62a50f176432190402a42a3f5432190402a22a1e5432190402a027fd54321904027e27dc54321904027c27bb54321904027a279a54321904022f1f9ca8750904022d1f7a8751090401f5 (cond (Nat.blt j 4) 0x100ff3b69d464100febf29d464100fe3b29d464100fdb729d464100fd3ee9d464100fcbae9d464100fc36e9d464100fbb2e9d4641010cfb61d4641010c7b21d4641010bf721d4641010b7ee1d4641010afae1d4641010a76e1d46410109f2e1d464101094fbfea1d46410108cfb7aa1d464101084faf6a1d464100ffcfa72a1d464100ff4f9eea1d464100f97ea1d064100f8faa1d064100f876a1d064100eff2a1d064100ef6ea1d0641010b3fb550641010abfb150641010a3f71506410109bb715064101093fad506410108bb6d5064101083b2d5064100ffb72d5064100ff3fa95064100febf695064100fe3b695064100fdbf295064100fd3b295064100fcb7295064100fc3ee95064100fbbae95064100fb36e95064100fab2e95064100fa3f615064100f9bb615064100f93b215064100f8b7215064100f83ae15064100efb6e15064100ef32e15064100ee8cdbea15064100ee0cd3aa15064100ed8ccb6a15064100ed0cc32a15064100ec8cbaea15064100ec0ab6a615064100eb8dcccf6a1d5064100cefaa1cc64100ce76a1cc64100cdf2a1cc64100cd6ea1cc64100df7fb14c64100decd9ccc6a1d4c64100dfffad4864100df7b294864100def7294864100de4cfcca6a1d4864100e80c9ea1d0864100df83f72190864100df03eea190864100debb550864100de371508641 0x1015d61d6d46c1016f1ccad46c1016e96e50cad46c1016aa952d06c1016d8cae94681014d61d2946c1014ce1ce946c1014c61ca946c1010add8a946c10169a10a946c1016aa4ca946c1016a20ca946c101699cca946c10169168d0ca946c1014e548e1d6906c1015c93ba152906c1015f98ca606c1015f15ed0ca546c1015e8ca5d4681015e0ca610681015d8ca5d0681015d15cd0ca146c1015c8f858c9d46c1015c15bd0c9d46c1015b8ef58c9d06c1014f9507282c1015a50cb142c10159d0cb042c1014e1506e82c1013ee1d6c42c1015850cac42c1012ba152842c1012b214a842c1014ed0ca842c1014b1506842c100f85da8c8281014d0efdda88428100e8d8c9d42c1014c50c9d42c1005d4c9d502810069d0dd4828100ded8dd08281014a50c9442c100dc7fb6e624100daffb66164100dafb726164100dafb6e6164100da7b2e6164100d9f72e61641011b3fb69d641011abfb29d641011a3f729d6410119bb729d64101193b6e9d6410118b72e9d6410129ffb61d64101297f721d6410128fb721d64101287fae1d641011fd1a7b6a1d641011f519fb2a1d641011ed19772a1d641011e518faea1d641011dd1876ea1d641011d50ff2ea1d641010f7faa1d241010efb2a1d241010e7aea1d24100befb661464100bef7261464100bef2e61464101083fa9d464100ffbf69d4641))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1019d6a1f952c1014e7263552c1014e6e63552c1019bea1f552c10119721b552c10118e1b6dd281011861b715281010fe1b6d5281010f61b6952810198ea1f292c1014aeddb292c10149ee63152c1018f6a1f152c1010ce1b2e92810148ddb2e9281010be1b29d281010b61b2d5281010ae1b295281013eddb295281018bea1ed52c101096a1ad52c10108e1ae9d281013c662e9528100ffe1ae95281013bddae9528100b9e5add52810139f26354ec1017fea1f50ec101386636d0e81017eea1f10ec1012fe632e8e81012f6632d4e81012ee63294e8101385db290e81012fddb150e81012de62e94e81012eddae90e81012ce62d50e81012dddad50e81014d662950e81014da5e950e810178e1e950e81012bdda950e8100add8f50f1d4a8100ad58e5d4a8100acd8e50e5d4a81009f529d8dd50a81018a2d53706c10189a953706c101892153706c10188a9536c6c1018821536c6c1011d6e63686c1017f2d53686c1017ea153686c101882d0b686c1017da9532c6c1011aee63286c1016de1d7286c1017c2d53286c1017ba153286c1017e98cb286c1017e17dd0cb286c10159a9d7146c1017d17cd0cb146c101792953106c101789532e8681010de616e86c10168e1d6e86c1016f2952e86c1016ea152e86c101799ccae86c1017918cae86c1017894cae86c1017816fd0cae86c1 0x1019c727fae281019bf27f6e281019af67faa281019af27faa281019aee7faa2810198fa7eea28101997727ae2c1019976e7ae2c101987727aa2c1019876e7aa2c1018ff2e7aa2c1018f6e7b72281018e727b6e281018d767b2e281018d727b6a281018d6e7b6a281018bf67b2a281018c6e7b2a281018af67aea281018b72e76a2c1018aee772e281018a6e772a28101897276ea28101cdb6fa1da8101cd32f61da8101ccb2761da8101cc2e761da8101cbae721da81017ce63fb5681017c663fb1681017be63f71681017b663fad681017ae63f2d681017a663fa9681017b7263b56c1017b6e63b56c101ce6e1fb56c101cddc86a1fb56c10178f663b16c101ccee1fb16c101cc5beea1fb16c1016f7663ad6c101cb761fad6c101caf21fad6c101ca5bcea1fad6c1016d7663a96c101c9721fa96c101c8ee1fa96c101b8ae1ba96c1016ae63b71681016a663b6d6810169e63b696810169663b296810168e63ae96810169ee63716c101bcee1f716c101bc5aeea1f716c1015ff2636d6c101bb5adea1f6d6c1015ef263696c1015eee63696c101b9ee1f696c101a9ae1b696c101a96ddb696c1015be6372d681015b663729681015ae636e968101aee1f72168101ae5a8ea1f2d6c1015a6e63296c101ad6e1f296c10158e632e9681019eea1fd52c1019e6a1fb12c1019dea1fa92c1) (cond (Nat.blt j 8) 0x10dcd14f85639742a05a018d8dcadb69d281477435070018f94e87cae1f552c10097424041b5bf1db32ffb6281d87e54b06db61ce815a3097320804ec01ccca8ca2db61ca81629731a05da804fb6e321fb6d543a0419c32e4ca01363009632004b96b632a048013d9af8035d50016315ff097543805c80186e5f696c133d73128f9c03b695414a8314b99801842e950e0126b26700cb964049fcba51905cac32d8ca012f6069b6da83a04260c820183a542a040572ffb6a814e10cba8680419571a84aa00eed1f515800fedb48056f43fb6e601341819c03f2d0e013ad683f2e4e01632f6a128130b4fb2445fd6f57ae5b696c100a8541051d405f4b9d543a04d5ff5f7009643404fcbda54a05cac23cfacc32724056e2e850f36c003fb72e0150f3ae76a1a814f10feda8805988e819f83fb726017e20bf13ddb97519051a8c80bf82e9d0e016f186a543a05ffd7b97b15a2e5b552c1da7e54b06e5b54ec1009642406e769da811dbf4aeccffb69442410070fcb96805288ff0bd8bd1ad85e109979870bc0b443a5f800ed545065ad50e81578096320804794c9d042816e200d8c1f51f4fdc26150e012f05e06b017201f8bb3eea68101a87b67ea2c101a87b27ea2c1019ff27fb6281019fee7fb6281019e767fb2281019eee7fb2281019cfa7f72281019dee7f72281019c767fae281 (cond (Nat.blt j 9) 0x43e04adddda0fdb638045063fc029d44c16f34fd4b5405c41a82444a8cc57e406e26ee43e34b88c0f100b86320551256390018370f64a41a8075472583cc499dc8fd8fd1ed83e002a5d1c16af07b3418f66eb6e56e3077dbae54b043e76e7952c163d064186af25b54ec1c9da76a061f6952810096324043a9fcc06b80c9643804796ba54a065ae90e81edba51904ed8057d7bb0aa0b754380556450c96328043d149c036dd541c97db5b047f5b7350f6060e04b55a418a801eb11b3276a1a812c3994b406aa47006100edba7051a42f83c5cf43843fb72201285d1c7a000e87450403a1904100ed64705984d3bb7afc86d43b04554032e5981171cbda86a054541bdaa1e882f725b696c152301a895b003b6d94116b061a8187c00ed65705dc81881f482bb6d8c6414f56a37b1076070edb975905ad85004310104380258c4201019ec18e54b56ad1290fdb96804876c70036d9541edb6419076db952c14ed0964108059e8ad09e83f6dda01edb75190404a17f600cb866044f80372e04147b00edb8504073f66f6693a550029d9141468432f69da81019b02884d01fc2c9bf81cc3fb6da010fedb88041bdf0fed54806e5f552c160187f66c5e8b97d53b0461370a100964320432e50e010dced8fcdeee769d2814a043e07900b39c9cd019899b9d0cb96280432e58e010cb643806db695281 0x53fc88c3c02c41dc03f72d8106476609ae11b81e14d029c2802902943ec1cce90700192e0637ab0754fd0ee16c17f16f0643419a7081dd0ad1bc182f01ea93f0881cf01edd90294ce196820710a122656212346e060b807e9eb973190440f2009743004e851afae5d464101cfd114182972d469b9ea74a055b15914a036e1d201dbfea8a04073373b2e1203e9fccb312ac1803f31b61ce8167c0018a416377f4f11f50e25dcc41c1cccb85ce52fc5805cdefd8060dc2e9d0601064bcaf81b9bf9bf02610c2010e7005430504907797ba54a061ee95281097410805fadfa401504041cbfea8a0438ffa9442411f2b9ea54a041b1c00182c2b41b006494182a7744e61ea0651687b44243fc86ba43a043fae1a0100edb8706e1f952c10e97e21eccb8d54b0419a5ee10a810db9628054060bee5f952c13f0629741a071b61ca81060b805ed7694d2ec2b01b52d44b46fc4a84f5ea43fb71a0129fb018f945ff81a4198913d2641ea26856c5763321390f033a3f6ebf96c1edba50904185fe8f98413972c728841a50b04a9ee7950e814200e4003c0318c82013eec6da83a0405b85e425d80191fd8185e007543005f8c18f06bf0e47e7064d43e56b55b725f696c177216816e5a4568c6db85a06e5fa96c1edb8419043fae5a0196b843a0403fa334064857f12e04b40062e92a41e9b4a30fb1ad)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4182a1f1fcba509072ebf96c17e27be200065f818ff00fedb60591bb1ee060e86f83fc2cc19bf7b47b27ae7ac7aa1607283ae066062c130e600a9513052a52f52c4187d16333f37fdb9f54b042d89b83a429a5ee90e81382c830ee273c9db86a045880065d819780e14b9061e51d43fb72a0156400a8513052cc32a10e011b63341b31e60ab1605c18fb6c1805ac8c97d54b0765f952c10c97328071b65ce811e100c6324042a418b1629841a040065b82dd2bc186f46b6791620a1062b418af46f0a200196d0bb0b64ae061b91a819ea060a81c01c65ee94a81060e418ab13546d2650a00e0062b44dc1fc01d4066addf04b9de9e81e886f01828192b0186c36e23e0b90e306e06f0c9743804025d0d01060e0183613e132066262402f4e0a913400c6424058a5d4681062a00771066f403fb6d0139dd84a1dd1df06d818227a05b05ac5aa0fe4ec2381a51fe13216d0a100edba1042f3b6e8c6415680f80ad00c64340403fae94106436c0ba320804a00db962071b69d281c6d974a071b69528167f1c3fb65a0176000eda510765fa8ec1060e9600193876376776f1a97f56e1477065f828568d5fc3c54d48ac5e04942c14f43b5b3630a900db860042b03fb61a010ac56b122125639852a04ea99825d6e86c1060d71b61d281edba109043190c2014a44b400193073b16e1a17ed1717ad 0x4329d0e0100c743205cb5094efc0321d0410fdc43804adc03721101681ae5b1d0a8196c743a06e9f952c1065849ac32e9da015a24feeba51090406fa6ee1381fb0c754380418f9067062b53489a82e150e012fa67443896c543a043f71da01dc7ea5b07b71d4641dc7eb5b054c41925549861b150e81796d8bb91edcb8590418bf10f088d07f97a4fcc186d66f01a9002e950c1061ad9b406ee12c063bbb72e9641edcba490531f0874ba1b04183d00ea545048e5ef018fa87ba43a0406bc6e8583f725a01061ec49418e7067d1f8c7a018ef068e47f5c9daddad53dd0fc3fb2a2010fdca8807b7290641063d99c8d97cba5a0480fdcb9806e5f296c1b96ca5b0418760b96328049865b210e81edc84190406a6dcbea8b07b72e864196cb85a05284066c00ba5450773aea2817ae0fdc868061b290e81014fc9a48919f406b26a60e71f21ef222061b83fb2e6010a100fecb1041ad3483b818b41b10f5062c04f419bd063e1eb0d301a202c49fb6e906411b363932b0ee220065060fc2227159ac006880771497b843a05487f6e1064107a0ec47401ed0194c82010e576ac6d853a040060887dd4a25d2e86c14f7075003ac18b8123120060b09e056766301f732201a947943a818b7063b43fb6a6011210fe56c0e2062902e419f04a00da54380469cfc4fbcfb65a950e811a5062c82f01925) (cond (Nat.blt j 13) 0x52841ae028182b00cb98506e1f152c1065a4036ea10100dba5304330db96c54b04ad4b8419be001a78062ad1b418a50629c71561e15a55b7182ec0069dc1aa70629818aa46c0b3ca7e54b041ab80fec5480418220628818ac17906588a184dcaf54b0521bd5a15b396ca43a042d80363388901939dbfec8a04b01dd6e5b14ec122e729da81066cdfdd5c4af7b29442415f40003fb7001061e90a018a216f064e82c8187e4600a7770069ec18780bc00cb9620403b2e14196ba52a0721f952c1066b0192edcfea8a040372a101ea7f54b07f729464162ba51a05594372d8a01cbea76a0400af080066061d41871061b523d60c1a2a06c57f57d064fcfec0321d0c12f40780610a033a07d0720a4161064b000619c1873061bc186b35043b00cba53042a11998808065a8193c069e4186057c7b4061d9a801a5788bc92b81d9c96c874a065b21ce81dcea74a042e590e012a66383340fea868041d9ee41f432e18e010019614330a15f973f3f1138007642104ba8192206e07a96ca54a041c82e590a0132e003f71d2016c1830430064c10901b04edca519051b54ec0060f0197a2772b952c109846b425060940060f83f715201069b1fac1839dc7e54b044061919d19b975b02e0068841900372150196c853a041cc9d98d9ec0d0019730fdca9805780183c0cba548041833060e559558c1925 (cond (Nat.blt j 14) 0x1b8ca54a041dedf29528134506dd098033f496b742a0459c1a3b0b55f90b60b70019200bf06d0e43b013606206c1afb6ca52a041a370018fe00b843204372d0e01064a050bb0690e03ac7c1a327a95281b6c843a047dc2d8c82016750019243ea23213e33ccbea54a059cc7d00063d819a097ca54a0418732b963b742a0550dcb638042dc2a42c84e4f94007d063f13a84cc18f6063f839061419b6feba519047d0f0018f84ba063e818fc07b40196a0e20c28c02e944c10a01819ab14006b8c18f2063e1398032ea101066c47c01e01967dcbe54b041af122a620067d0512d066a01ee1f2d52813fb72d464186cb43a056d405ea0cba4380418e9063ac387aebd52c100eba450432e9ce01dcfeb8a0418a35e3065fc19e987cb43a04006c063951ccdb4196b063a52ac1ae406b9818e33c1a3e0dc96380437258a010fec968043fb21a01c97e54b041ac1978dc8f54b041ac1b0032a104106c06d00cba43056ed6ad6cc8957a47843724ca01067c327a9ce81b6c842a056d83fb2da01066ecd9438c372e5a01065e03c0006aa018b746506ae018b57920bd2c3e5f0dcb938072eb952c1ecba519041ab81ee5b25a25ac5e44ea0dba438047ec0258c981066d8372dda012419e71adcb7e54b04af58add06810dcb86805f5c1819701966680066ac1977201aae062b418b14730ba25ea41b018b3 0x468cef8691dd81a2600183f060cde9c5e9fb41a713601ad067cc1882b09f41a3f06ecc8975ca1b059b1ea01b6b064e8adcfe13067e88a82068906a46883e5fc82bc685e17c3ac0b01a56b20bc5a2001831060f41a63cb6ea5b049e81a3c33d47e0aa3b81819e81e5f7296817bd1781c6a0688193387cba4a04006ce01839060b5ce4b069ade845d1d84ce83b869c19ed702989dc1a3906eb4021d04c16662a02b12c3d45d4c7be2019f41a8224343e05067f91e8298ed0032e18011a40678e1ad50e81064b9ee14b25f72d68117c00182877e06de468819e8335068f05fcd7e87620c85438045c402e9d8811770b0001b3e064b438c5c45cc19e71740be3af1750648f21fa92c1067d800608c1b2e77716a73727706dd03905f419e32a8330062dc18b55a70dca76804186e0eb37f0ca5438052f57bc186b17d16becb7519045cc2a800689419350ec0e006db018eb3c1a2b064bd9acba01b7006595dcddbdac4598f85ccc3729d2015240787600dc87480438ff7214641728dcea76a0437190e01c6ea74a043fb18e01141c43a83f42590c2013716a55b963c852a07b72842416730019b4c9ea74a07b25d46410d5d00069f81afc064a4192b064b419330be0b206cb01b2a0609d2fd2e49a418f933c3b3063dc19b10dc943805787ca54a051067842e5d0a0106a0b40b64c2fd4987f419e8160))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10f1068f81a3a3f51e61e743c42206fd8d9018621e8b6dc85a0400628891f20f80606e006ad0b801aa206ebc4dc7c0f941d97c05b01ab200feca405dacbb9ca86a05ce04f7f729424100dca55047819e9aa1fea5b29ce81b6ca73a055b83a02b802d8c9013ea06af4acc8b00061e986b806ab0ae01a7a12f43406ba03fb2a6017632818273bc37d0fa5438057a1798372a1a01cbea86a0458003fa95c106a95cb44cb72bad6c167067e086a0e85db15d819f07f20019f70ea13200cba73065ae9ce810603bf2e30ef3e006ad419af0f10f00018641251be06890ba4dc41a78064141a3612a7f6232dfa96c1dc8ea5b042edc060f86e418221ac1b30ec00dcb84041afe4ff00186006006ee8a6aa069f8db41a721210dfc92b90442e8fa18f16067e02b9706ed9fbbb72d06415c0060f8186a781bb842421aa01a7c0ff1b8067f8aa01a6a36b069c8fd019f64069c3472c97ea5b052acd3ba0b61206311b1001870069e85fc19ba064e86d61f290e810b5069dd28c60075320045dced418fc1a43b4dcbfeab065ae94e810bb0018370618ca841a633640f806eddead9c45f95069d440fd3f13ed12d068a419f9067bce9bb21d0641cb9751905fbc2bc6c470c5f85e06b81933001860060d123610f51ae067d018c2b5ea05ec9f81a6006ed0906db4193c069a085b07ee7e6086c068468068819f6 0x6e5f152c10eb932805ca4000dcba1054069bd7bc03fb2d41061a80062fc18eb63b3ef44ca41aeb3818f536400fedc60403fb710100edca30403b2a181dceca8a043b2a1a014b506aa50a0fd81aff06bdc37218e0176872672263c6e0874cb1b0402dd44c13390dba76805fcc1a65fdcb1090448550ac42c15bb01ec93d003fb2941060d403b2a0815b00018e3062bc18bb17c1700b12f906bdcef08a41abb069bd406cbc18a57ff7af4f1577060a55d55cd0b1be419ad066841aed30ff82bd8a58941aeb076064bc19671c1b2576b7ad1310dba8680424294280c5ac0067fc19f75ad1818c0062e1ff1bd818a24292f606ae03a8f86db150e81064841833b6ca83a054a1eb0d9cc0188c1ae56250a93b906b9cfe01b2322575dfdf76ddcafe5b0419f200fe5450508819754210e5232cb6e43b041a3a060fdcba590407f46ee4ee06da45941bfe06888784cf87b94e81b04069b088049fb2e906413252353fd097310804ff418a406af8006a941abf13053db86c43b04183a1879f6ffb2a810609d7843f6e1a014fc06ae93f8cecfe65ae1ce813f700187c07e3a91690666e606ae8f1f81c5436172068f87a0183600ca543047881875a86c43b04fdc196c4a600ec545040061e018a416507a0cb1f40626e22e206a901bb1066804e47c81a383a506aa81aac10182a060c9c1e45341e5) (cond (Nat.blt j 18) 0x4df81b60461066d81ae400edcb4041e0306ff84954943b65ce01001965063d43e018e906acc19f700fcba5052ae1ae94e810fcb8680418accb87419076fb2a28106c900064dcdd41b377a77ab260361206e01b23b87ca4b040b7ca43a06dcf286c17a7feca109040064c41dcdbc1b310744e906bac406db41bf0063fc18a35ff06a9d2888e81a273bf563db8ea5b04ad8bd41afc0a32f1cb8731904e941b3f47d47e00192e36c06cb81c3b07406646443212247f52c1803b2954100edc51041895f818745ba43d76adcbec5b076ebb16c106cf01aae46d7fc0710018fd064a41c2867706ce59cd9e43f50b41bcd9c1b2906c42a06127706af7fb25d641070ddf062817f1e7be183ecdc1c91cc82d5d981b3a46b6dfe10d41e2e9f152c110cad1d84e5607100ecb90040372d88158f941abf4bd001c2306490d881b2406a061f1b4280f85f86bfb29464136b76106cd51999cdee43d9b0b059fcd0c01cc02ea18811a31a6fecba59049bc1b7300dca90049f5fa0036a18812e966d06cd41ca46fffeca5090403fb1541070a90cd1b81a3b3353f212e7150e815ee07d73423e0db9328049e9ea41b253bb2ac3f306cf40063e81ae606033806be9d489a00372e4010ecb968050a65ae1ca81dbea86a076e3952c106ce436d8ca0162b841a05d1b2001bf106aa8ce9cc1180fec289be85a6e72a0e81 (cond (Nat.blt j 19) 0x4ff41bbf064ad4d41b714e066f2ff53010182f974ca1b042b40066f419b1060f52f8fec48c8299b4bf54b81b750b97438041b36066a019a4060b16814ad4c3fb68424106da65d3686c10019ad066e419670749cfdc1bb94bafeca41907b29042410fd52600fedc5041926caedc4a043b72e60100dca4104bcffb69064106da95d80101ae7080067063071c43fb29601001cab00a854304206b94182b06eb5a8418ff06afd3f01813f81af35ad000329510106cbc03b2e9412e50e6741abc06ae81ab6060c01ae47ea06ea850a41139c38d5e92ec1cc1b7622e3ad0ecb868072e9442412dec800e306b85f9e1a9d0e81541ba606006da0614032944c1dca510907fb714641700701b6487dc54a041b2507b0eca838042f019f87aa7a80dba738061ae9ce8143b6ff2ac11fe0edb8680729f552c11ffdbfca8a05356a00b8734050abfb714241edcf54b065ae0ca817bc06eea1b710e81862a51b043b618a0103f2944241ca7f54b05de83b29ce01001976065b84a41a2e3ac06db82c42a03b214e0110bac1812c02a598418bf4bc06ac41ab5edafc5b057883b6a1a0100196a3a806da9fa819e0072e0b1c18f606b8018faa54c10b052e018bb0edca88054e11e7b7f2a281fedc109041b28874dc1b040064e11941c2397eca5a056c54a43fa5ce014b306bc019221284e2fdca419040064d01960 0x1069a950a842c106efcda772e84241001a29062a519c1c29063cce9d4b47f5de43f000000fc10e11d5dc1824065f01978feda51904aeb2976c6c1dcba519042ed526332a56806fcc1935070dc3b6ea20106283fb6c4241061bc0068881a2a0f51f65261bd06b8002550c015714e7063ac1ae130eb10fc1c21076910981b3d2b40618c1821060ac1c33564102dd9edb8c1b6d065dc1b61723ecafd5b054b4dc32ebb56c10019fe43c06ff81b3a061801c305610f152237c56e0639818b252143b6bed6c14a4065cd0d41b675241e86ffb6da73a0458ffb6e96410a00edb628053b01be842800b98410449c1831070f53d448d4c43b6e5a010019f7067fc1cf4063846c81ab7008543004e850d01bf6241a8dd03a950e011e90e853856600eca57045fbfb7296410600edcb680418f0173074dccd0c9d442813702a406fedfb55801b376e313b177070cce8b6a1042414280a6feda509040067b90b01bee065f16484c81974154f41b6806d881b3e061914fcbdc2f59b19d19d99f9e81b1b926f0b906ee82fd3ffb73e96c1fedca090437150e01060bc0067a819be065e0e12e065c01b6e488f0186a463428300372e501583c474fadb7ea5b042c836dd0e010b6b74ca1b04032e84c10dcb73805eb80066dc19e342106f8c192f4e453706dc46a7fb728641edcfa8b061d3286c106e980066cc19bf))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x106cde5b694e810018e7063e4b881ca9001a78069b13c565e8070d15e51925d6d06c1066e419bd076f01deb06c077941ce54b5071dc1c17ace070941a2734c074d01a21067fc03695141fed8519058dc1b69070dc1c27dc9751905d101bf2068a8ec9f47e7b80f94f6e1d0641cbfda8a041c60001b7a063fedb419041b818080cf9d6f81b2c96ca53a040062f018ee87db43a041c7d001a6056d066b97801bfa975db1b056ec1cb90640edca98041c26436066d01db81dc068698f019fc3b4a54b10b0525f9edfba8a041b6006fc81c2a97eda5a042d8037290c187da43a04bc81c755b3063940068e01a64752881c64076e08b52f772dd46415b306ffd5916910bc19a9066b41da8076c41d7006cfc1b0b6e56e3073d81c310fcb768043b2dda010edb768049fb72e10641dcb851907f2e84241cbeda8a05280d942ad6a818ac062c018bcb7da43a0432dcca01001a2d06d881bb7067bce0769d4e82f97dc8901beb066f51e0ddc3b725a01fdcba190772e90641351801b2a062a8eb56901af696cb53a04cb81ae797edb5a059f81bbe5a55b4c85da4b0400689819745a606f816881bee5333fe1c1da0076c01a72069c01a6c5a333b97dba5a059f72e3696c1fedba1907fb68864106ff19e2d5368ac16ad1f80b2001a20068b15f01be846a070b01a3652d071981c3e062c0186a7a44713f8 0x11c03ae95c147b256dc7f07b90901c6a3f4dcbecab045cc03b2958106bc01b6e00edc5304182bb97dc5b041ce45e347317326f620001aa5101be75b297eba5a0403ae9501441c390c006a88906ec81cae06f916bc1cea077f01a663bf069901a6206980fe01c26070c01cf406e994f103461f41e642b00fed94057fc1a37070dc1c3f405ac3da5f290e811ff0c1cbc064b17ec1901a20fecb10904fd87a41c71009901aa6071c0fd40069f4806efcee81a3d2c1c37073941c215373f306e841a3b101bad072a41df7183e25f690e811fb081c6a061067f01aa45f7072e00069ec1a3f070ac2801a3d06ef44422070077d43d81cf3781a3718ee01a3b241c353f106dfc1c2506b95ffc187f06ffc186d00a7540041baa0729969c1896072da1d36c6c15f4001a78068f01cf0070a01f5b068d01bba3b5068e06070c81a3a07088ed81a246fe06b89ff1b88187c061a969403b6a181665071941c35075e13fc1b130609418235f46ef001bab068e01c203b406889bf01ae07fa068e81c26073b81bb83f95f006cf8307b641a3251ef81ad6acff59d03b6a0e0106bbc006ea4fdc1b3c06af9fe17b81bb63b1068d02068d81ce63fd465068a87019a5adc1a6f5f0001ba7068d81c203af00ecb5305cac1c211e31b5061d48cc1abb7f5074f81a2b060a7723ad6c1662edcb109041c614604c33f25e9) (cond (Nat.blt j 23) 0x10d974380765fad6c1001ce0069b8b99bb0187c6c36e50e01b9ca54a040074bc1b23070b5d8401d8c84106ea81ba806e981960061e83fb5da01069ac1a6906d841b7100d7530043fb54e0100edb5605ad81cb81c1ca237c201b706e87366e400b753004b06866e49b077901c33d9ea76a041826d9ea54a0436590e012d5bc3650c201370061bd0e40064d81a62061c01ba073623e23043e601ce6062f10fcff58941de5068981b7a06cd918c7ac8d41c2c7f4001c20073d41c2146e73506b23d22f40025d8c410fe96380598d7b01b7d064cd60689c7a03ae9da01070a003ae95417a5bad52810feb54805fecbbd2b02437438072fc18b5001bfa06de01db7dbea76a0436d90e01064b01a36078cc1b7436c36f068b81cba1b7edb85190403b294c12f5b6ca54a04c8c18b732263b852a07fae8424106bcc193b073a4196b001bf122e22000edc95052b003725881009653404496dcb5a041b780feb53804747e180429dcbeb5b0418af0ad001ab406ba01bf65e12261f84d0b81c743fe071b83ad50e014c1c69538209181cf14a427a1c1a6d3ff1e75f000edb5304362c96db53a041b71062acaa5090006ac0f06fc96f48887d10a81c703fa5c1be0072f07fc7cc3bd08908ff72e8241064958a81ca93f10018f8060c92981af04212a6001aad06b849d0d0718c1bef53200eb7550403ae5c01 (cond (Nat.blt j 24) 0x1072e1c881ebc06ce018e25f8074912fc8cc1d7c4be0af1b32bd0eb7328048d4006cf038c1c6c075a01c7e0aa0b807ad8f07984400cb855041b2d22f232072d5ae01c3d6b676b075dffae9064147e001e3e071ec29c630aacf982064a430668c1d77001b3815cc99d41c7a6650b707ac81ce82caa97724073c82944d01d744b653247c066e00071e41eb100ba41504192a56c6b3070e019b67e800ca5450418f37af230001b341c1eeb2a627877e6f6073d09dc03b72cc14a5068074b41d71141c750b20af6600a100ecba7051f01ea80a34a50a42f4075b8192e066a21cee86c197cb43a057a8abc07792a12734a1074a4307e07b088b85071bc19e1437071d41a4197b074ecdec183d07485298007191de0a809c986a86732003b72d4147f07c0749c522c071b65b6d52814fd090d0199c881aa2060e81978074e00cbadb5b051f54e418fa074d81976001c3e06ca52b01bf577327b26d0d1ec32e14e0149a89ba81ce8071a829d8d51c81b51eddb018fc6a5001c3c070f41d2706c9d16a166c4aa06fcddc49e41cb7068941b003b661416fc76a76c07d0098534041cf163a06de403614c014936e8073a84071998c5a841afe6f60654703a796b853a041af5063ddbbffb2e8641001c360739c1cb1067fdbdc1e1b4a452f00ba54205684372d52013a206eff67ad4e810d93208044065a4193f 0x41a3b062c418ef6be83cb52a044076d019f406bf9b85df93fd5e4bc65b720e81863a52b05c800062ccfc53f01d77001eaf07ab41cbe2f62e83ef072f01ce45f853a067c019ee067b01db00778836a10e01062c419b36bc7794fa0dc8428055cc1d74ec8f54b043a0fb4fb819a33ef96cb43a043b218a015fd238077bc03ef3e43ee066d804a55ac4f0076a4196d067a4056327b072d01cba074b033ed08f8818b25ab429076a01ae8067a0007a997bc19b30679c19e50769c1db942b5b1428001a78279072e0bb0af83ae9520100edba305db83aea12010eba8680559c1bb00cb881ab427c0678802a1d041076840072c81c280c1a26067e1bb81be696dba3a040067e07dc19a007789b965b6e8a8196dc54a06e8b146c1edc51090400728c181a073f41a6b309b01eba072b41cab072a419ff0a906f63b072cd4d03f41c2d00edb510419b8061881d7856207a9e1fad5281061af63ad4e8127076a0a914fe95e4372e0e017350a31ee00ba832054e4284197c96d832a041975076dc0077cdec1ca819b2075c81ea15be071b01b81b7c073d81a640788c1d3e3f0dbeba8a048e82f0298de829c1b83add0e0142f3e70b937a62b751a041db3001e6b06d88f541ef97ac2b407af002a151c10728c1c695e60af0b6181dfe074e41d373eb0feb7680403ae154100cb755054953b51cc1ba0))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x50ed19c1da406fe92f41d220639018f87a87e06b02ec11389098498fddaf802d90d0100b6424054b90801e30069d169c1d28001eec07ba81efa635577067e419e7067a41a2b4458802d8c9813fe078b9b955f58a614681067a4187b077ecbb9ce988c0073d01ee94b34b82e8632067d81a2847752c001ee8381e7a1a932f3210ab078fc1db546e07984af01cf7073ed6b848c49056fa2f10c1ced077a418bd7b932206a8c24bd2bd2e706f9d8c419f54790689d1d94ac0073c8fb92d9f912c40077841cf16a47290689c1b2f7b706a865b29d2814784af001dbf07b901cef00edb95056958e5bf4f882077901ce8068901a666a107ca58b01cfe06cb03e01a6a2ad7323282e206b903d83dc3e8ff03ec19b0068d96c80077bc1ced3e16fc073bc1cf507bc81ce906fb418b74b02ac72a327ecaf54b041e2647e14b80facfa07f01da600fec8507a1fd52c17b40f30f647f3f84603f7073f1cb99b81a6666f073e979d8edd46811f8001ebd626067a91f019e0067f11f43c0baedb290e8100abc1cec073b8c88bd052f107e074f84076f1181ab9df19f568425bf001de70c1dbb06f952a01ced07ba8ad41ce9098c98a1500be9b001cbd067e41aeb06be418bf43a00180aac1ef9071a01ce4073b0bf8bc15cc1bba069f9db1da81e2053506a81107a40ae0f00ba5230483f3feb510907fb2d4641 0x418ba069901e24001f22068079e41def4a8079ec1eb42f6074bc1d31074d4da4cec39478cc07ba070c1e6b7345a032f67a67013763a06bad9ac1a2f068fc1a63069859e41d41e23765771675063dc19ff0799c906894d9c1892fcbc04d4cc019d3898adcc681330068818e81e32771005066079dc1def43f29398d9cce438c1ded079e4bd01d31074ccce00372e48176400cb96305fed906b841d23b9dc86a041dfe070a818f2765101e6206ad0bf01a204b0001881e73077ad0ec64e207b88d8ccd42fc1de7077a4bc01d29074bd1d018ef101a3d068ec1dfd07ca8d8018f1062cdecddcc1db10dc2fb320501a29067e4e305c827b56bd2f906142f3a3078fdbd96b819fb635078b5db00076d8c88cb41a3600d84ccccd0b91fadcb0007be41f3f66206d8bfae146412f763c7e1001dec077c81d2233e3300ba2eb4039c507ccc1cfc068e01c706b507cf41d3206d801b3c06cb01af2069f9ef9eb81aae33c06be03f43fd9b5346f463b9ca74a0437af6b76e66ed0b64308050a01a785e1068a01a6806690b940076bc3c4ed4196b001de8079d4c0e3641ea51b433a32c0b6077801e6c2e7074881d26077d1cd818e86e96607ba073b826697ee49c9402e6073fcce5246a0c1dad0ef5f50f02f1067fc19efb9ca43a041a2c2f8001dfd073eccdcb901cfd0629dd9d0203b258a013283337a6) (cond (Nat.blt j 28) 0x10dc743805700cb747054543bde5c4a41e673aa6e0768071ec19f93c19bf06efc1e793449c032e904170cd48db7ec5b05ff41be5077fd694db847b60d854380418a400db857058a01e2f063d53919b41ab75ba7b1073cc69c0441ab20c1ae206ad836dcca0132e001d695c3a16ddeb81d20073c04c86901c26625060800070cc1d683a537758485b075d56b41df37607706ff761062f4cec1df57b07b906fec1aaf0c1ab35b6471073fedb614e81002846c91bc2e5cca0106af001c3c085c1be1241d7107ea4e84dc8bec276c062e4182b7ac070a40070b8e81607ea0a8c1d300e2071b819b2079b1128032d50c106ec4dc43ec6d01d3d078e4df01d6f7f1077cc03ae5c41096a99892e598cca0187c781e24001c2b075b5ce06a889c18e100ed97205e9dff01c24001c2900feda405006ee803b694c1081d697341a607e842ec1ee60648c18b7065ec1879074a4706ec5edc1977076fd69488c0070981d3b0ba2403b2d4813773690f3341d677321a407dfc7c403b2dc8100dcb72041ee0072d4197700eb875043fb6de0100cb875041baa06eb019be7b07ec076e17c47f15f819700748ad7b292812fa069fd689de41cbb16f001bfe181d6072b17d370362578076f95a1a8c2c8cffb2ffaac1fecb759041ba606eb819700cb54380529772fa96c100dacbe01d3106a077cc3ecbfa8b041b66 (cond (Nat.blt j 29) 0x13e33b507413f0791f8076841e7d3e00729c1db377e1f0125218e01bfb060d53078dd40c1abb067d59a41cbd072d41cb966b5a6eb8fa5b049c81e6606c80192e07ad93f41cfc001c6f077070841db16f4198d8ad07ac1fe913612306fe41a8f84ecc1c84f47d81d7f079ec1ead4664fc121ed50e814fe064b0d941eaa06fc81c2832d073b0da818607e863f96db73a040071b01eaa1200c1bf6074076b8ef87cc1d7c079e0eed8cc1830078c8606ff9bc4ac419cec01bc4e9de41eb407f981e6407988da56841df207199c9baff2a28107d3ea0708cb816dce81f91f94aa8d8d7001c6a06206307206ff0190194ef07c41d7a079d8ee41dac6ef07f904ace30b07fa01cb6071906067b81f6f1c1f0afc5fec841906dfb21681068a0d8d6060b08078b81ce636197b543a05da81ae7001f6f071987071801b81da828800b854304036e1501076072c019e807a881f69741bf679f3b63a80671325be07891dc44901d6c97c843a06df210e8109dfdcb9dc0da9347f2a14a0001c61079fcecce941904bc1a47a01d71079b4ec01da36e676e06094a981e2735ab81ce52a06b03e57bb001c600681bf0768840db543804036e95015c1bf0607941d6e079a81c747bb573063a1deccec1e36062b99d50d41ea4079f01aee06ab019e25a0260638001c3d075c81947901d6d3af3a1075fd5c41bef575 0x14e1f72d281061076d14889e81af007bd80079a41df1077df2ebd52c17ea13e001ebb063077b41df7067941df9077bc1979edbfa8b041eae6e52e8429062d01df4566565060d81e70066d81f34073b01ff129827932f2ab3f600dcb43044e0670d765f6d528107a89d0097422049e1fe00259098110182c07c88ff81b6406b83ee94424101c07bb93e01ab22c4c5cb81f2006af8da47a4daae9fd52c127401a06d881f22401eec44f679481e68641df0077b81dec077a01de64fb6fd52c107ea3fb6dd641596883faa0e01edfea8a0419ba079e018a8281eb633187db54a050fedb509053c01aaa00ba503041abb86db43a0419e62667bb36007b89cca942c133e06a943ae9ce0107bd0ea9c881e342a900dcb73049e25b2dce8100d076dfb6ffaac107af803fb6d4106ccc1ef300feda50403b6a501078dc8076f41db71d5cc19ad061ec1dbf0dba548041f77667076b01ae80eba748041de13e606ee41b2dfedb519041e2a7f400dcb53049f9ef89ba5b2d5281001be7064fc1ae307a8c0072881c766e07a307a889c87d5f955b0fa418e0066901c2000f9c2001c743b83b707c07fb87ec1db61f31f007691e85be41ea03e310f90182e060a803faa10163e3b8078d41e2b078f49bd1961fb29281072e8fe01d74067d81bf806fd81eb01ed7af697c019e26a87346a9679062c81e6a001c71)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x4bc80073f41d290a976707ca42836060a8907cec183f073ec1cf106ce41cef073ac1ced06bc49f0187d00edb8604eb418e607ad81eea3ee07ae81ffd66606a98d90032904410c3b72e2012f12ee7302b1077e800a5078b8f80d93fb7106414ea076f99ec2614ca0106dae17710e81001cf50a107ccd70608872fa07a941bf3149d0207bb442f32f1066ac1eaf061c81875073a400a07ffb6e16410739d8a0007e2f707a881bf0081ff706b98186f0669030669819b033d57f06ac13a4007d061801821464323001f09bc1ca806698e800073ec1ec1ef945ce41efb07cdc188ef403b72d81061a81f682b1350b8c80bb3b6ff6ac17fd06ba41ca1071fc4081ff262f06b84186a065d4b8882240619c7001e01ee607b932e3a96c1598801cbf001d8bf1febfb6e8241079941b3fedbfa5b042a807a1061891981f231b7001c81ef8fedb659040372d8c100cb96004183c1640a0e4f2a0001ce206e3b0060f81f3c2a506ee847ef079d8032ea18107aec1fe6089801fb062b066841ea1060f818bf06ad4afc007bf8182f66b068e90a0183a07bf0b90006b077d4407bac1def077b41b2b078941c35070b41b7128183907adc182407f981aaf50af418bd0dba748041bfc079b8b8dc2b396cb74a040068077d10077e81dfc077f81ff7065f8707ad1bad5b0bb862e1079b0f88da84edfcb8a041ea9 0x13b900cb8640428396018b1065a97078d019e01819a8219d81fbc07df01ea806c80d8818640a2b81ce81ffecbfdab05b956b01b41c418ad7b5001d3e0a0dd6062bc406699df01f3e781ebc070b81f703ab6403b72c81067b5784b072dc1cb54310818a01bc4793c1c2900abc1cec066b0e001d3b0bb77907cedb33408f816f019af5bf072dc0074b82e81e630a0cd2062ac1be407ba0183b3335263a509a07ae01c2a07db10e5494187d06bb0ab47e0de5081ac54801df4001d2d074e42e41d610798828324418aa06f8c1ee76419a377707ce4183a07dac633200fedc3041ebc3743774fe10187b2ab4b206bd81cb25419ac3bd00edb8405488ff41ef906ac41df13f24f26ae07d9c1b7f87dc43a04007acc1c254344bf3ba068a419a9072bc0074d02d0282d3018a577207cd1407ac81c2407d98197c0c1cea061dcd806cd0cc18613b9060981caa33606588eb1cfd6e003fb2d01072b41cab14d801bff46f001d320b20a0aca0628c197a07eb9dc01f324818360679819a200ba51404287f14ed819b10608cafc1c6f201ea50729dcd41e25064ec193f73c1ec26966900a5103041f60360061f9e983067811841ce0072abaff72a81017910dd5ec8840074b418310a1ec282614187e06784197534197776b07cb41f3f4f800db54304037151c1077cd28062f6735077fcadae1f692c1) (cond (Nat.blt j 33) 0x1134fed510904007af0187e001ebb67a001da46b8001da3060a000768818af001eb71b8001eb65aa001db30975208040076a41d4c8201001eb06fe004983f4007df58a000a090036a54410028237ee001f7b00a76410400a1f0fcc007df0aa4007a9c6bc007a9818b5001d7b7b9001fa62790028767230028777e00028fe00431030400f536e001d68075d03d018e407cc028e207bc81c645b233f7b207dd028a1079c1fb4187510282fcb7da5b04187533337c3387b73e2cb8da4b04007594187207cb6e5fb56c12fb073e01e647e67b3479132e3b56c1074ed9e00075881e772e1101f3807cf0186f06e6e5062f01e2e0c1cf6078981ab052b061ddec41dbaebfda8a040062f01f28061b8cf4dd48f80075ac3ac1e747a907dac1fa706b07ba41c3b07df42864063062f019b54da851066cc707fd11a94da18ee86c1062b428b407ad81af07c02e905c17f776d072fdf7737f8065cc1e31078f6e5b10ec107be8bcf25f692c13b4066cccc32d7692c13ac33206ee81df86bd001d650e57a307d941941ee3070d41f773ea060dc1cbb065cddc0814ef42062a01869061c8d9c007590390283d7018b57a207d90190fa41836072e8196e07bd8397c543a04197176e1833bb0678cb67907dfcad81ceb07adc19f7141c56c018b166d003881d627a007d88188f9c1834072e0197076d1772e1d241 (cond (Nat.blt j 34) 0x13ec07cd41bbd00edcb004ecc282a0c2cc1ff8082e819ae07be17f418a3063c55a4ebde801df05ba132076e800f50a3c1af429ad13f07ef41d2f0a0a403aea1010b020286e282dcc42015b0b7c543a047a9f8829a42f72f13a5125f710e81b97c43b041f129c007c841ca1b5edc4a0428800a1a51843b290e014a6002982a01e2f092893b9dd41de5001a01f803721c01071ee1cf106c10fd074004c439c28e23f207fec1fff0b70a0c429019a1401fed0e20be0b40c2065fca076ec1fa54e70bb0768569019a0078a42861003a58ca010b20e507fec0372e1c134197e12e0a2fcfbc1ffc0b40a0b8286000a8635043806076dc1db507e842dc18bc5a0da8631904fc5df3b3f6a28107fbf721d0641dc873190419780a0e400a5d0297607a0a0c02b82d8fe65bb696810cb743805cbc1a41fa00b0579081c83dc1c7a4363ec3ed02dcf686c1b74da1b04fa8197200688eac01a13f0006810f8017f43f005f84f4017d065c4017c4b6005eced0017aed8fa5b040178edcfa4b0401764a0005d7b6bd52c1005cfb63d52c1005c4ffc0170fedc85904016e071e0016dfedc75904016b071fc016afed9759040168072a0016742600598ee00165fedb719040163461005884f401613bb00580db0013f0bc004f90b4013dfed841904013b074c4013afedb2190401383ea004dd1c801363b4004d4fec0 0x10ae0ad078d428371c6311903093d92e1fa4bb49b9aed2cc0079c02b028360aa0e2062070f0030286900ed857043a150e010a7dc3a44ac28a50a6c81fa1079b42a4283397d843a046904e829354650f6079c82a41e30b7dca5a0418fe28b00db841041ab2420741c83d428b407dc803e95141db7fa5b0420fa067b9ac81f6006390193106688283859a542892bc000edca1041e660a20a0b03c52c41cf22630ea7be00dca13053a81c3107f5c05c3b85f04c8292d43d063dc1b00372d4810ed543804036d51c10a79c28630ff0a1e43b028ab2c2831065ed2885067a9e881ae50bc00dba4104307db81f68338181b28b8eca5a053902c42801c2f070a458819e40a29c19e54a1010c818ec0a29819e4060005d43a101c282d065dd1f828ef0a5a8194fa03ec287507fbc1e670798c1bfd06fcc3fc463b00dca12061f72928152c070c41f6916f558c019e1001e227b24bf00edc55042ac037214010709000e20a3a4298296428292a7c29bd0a2841a7b12000edb90041a32066fc2c41e3c078a01bf6068d81a3e0ba42914409a812841ce22333e700ac6db214e81073801f2c0e4001bff078ac2941a27003f72da0147800fdc850428a5f72168106fec05829230e3077c003b6154100ed95504282607fc82069c01a28066d41e30001fb70ed16307f841d330f90a0ac03eea101077a803f6e9c1))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x107fc03bc1a32674064a02122072815802a81cee066ec01c1ff51e3563b8dc54a0428a41ac00507fcc40dca848041fbc1e006ac13a428640a380021d0d81073fcc9d8dc1ff9068b41d65001e2606ec81cfe0a2f801bd0a0ec1dad0a3bc5cc28a70a01c4fc1a2000a543205ac01c2a070981a2d0a3b040a6068a9bb819e56344e506cb8300dc543041e3507bb44841cc19e506b9d89818fe0769c6b401600a2e81bae6246644e90ea00313b7e2066f46e42837076a45bc28a76f713f0a2e41a2900dcba7052d02874076901cb41ed0a4ed3857845a83f8197b067c01cf2066d001b716d0a5a11e028a513d0a2dc29e407ecc4a44a8f0fd244081a27063942d8594287347e066e4182b07cbd3818bc2a41a250b000e0fc2091281b616c0a59d1dc19311ab00ba54106df550e810c49c28e6141a252716a20e706cc828624bd068841a22099e8dd01e6207980282a07ea94944f9f0a3901e0287607ab82e4000da541041e62551b41b624e54ff0a38838e1f550e810a1dc287366b0b807e8510080f600da5430403b695011ae1640a4fd1bc4d028ae0a6ec1faa1201210a3801e7c079d8036150410b10ed843804283a0b1241e3828f153e52ec03b721017eb00dc843049bdaed2d1af000a7dc6a44fc293a46a12f0a2a429b607e943ec3f028bb06ae41e4e0a1ad09c40ec1429fb079dc1e710ed (cond (Nat.blt j 37) 0x42a315a84c1fb0304c95bd4c47f5e9828ec1827b37b4065d01d240a598050b13156e5300650a0cc7f1e9428eb141cfd074b41bf318282d06edc49428af0a0c41be30a8b8884186352a081ae512d16a4bc411e8d9517336a70a58c1933062c819e4064e4b981a70013284c15b54bc19028321fb7a40a3a84074b02a2d07ff0880384282c0a0c0196300eb964047b43ad8ca0172f3623727aa0a38851c000dca53041802a3d341faa0a0b01bbe13c5797b906b801da20a2d01a6a72eb97c53b05eb019f2064f81f73ebfdc8a06db21ce81c87d54b0406c282306eb43ec28a50a8985d81ff10a09c1bb907c84282d1f70a8d9bf428bd0f956452606e9c1af33f442d167060e54803ae50e0117a32906ae9ca02938122075f02830104da5f69528196da54a05bec4067d818ad005ec1cff32996da43a043b658a01001ffc06e9828220a0983b7152016720f16f50a2d400a1c920a081107fe828240a8bc7b8507ea00372a08106af418295a63803b6e5014f50f707fa0287a3029fb201d7210193e0a4c0212a56c0a2b83c55f15f41cee6bf00f07fdc1ffd396903d99d428210dca5480428fc072995995d81cec5776bd57857b0ef00d07fe47a428670a7e0607fd5a999e4192d5621c1cf5073cff7144241064f828f807290036e90c11b200da8460428a80f400907fd479428630a7d2e9f552c1 0x429c28737898c1d6f0a5d428e10a9c8280186844196d5e8068d42931065c478ee9b552c100ba760054881d3d342a6e0a1b45dc5b419ff527069a2db690e8156766e7fe7e0dcba509072df552c1065d94941aad0180a9a81d61075a4284286d06ffda1e90a1a48f428bb076dc1d3f0a68419af96b842a0419b2065a81d8036e9141dbaf54b0480a4a05982826068b01afc0829e17a74520630a3f800a2ec19ab07d141dbf0a1a48e428b73ae96cba2a072fb55281ba2d51b0468c00790a1948d428b3402a64072481e2506a8c496ba83a047074f01d60068f419aacbad54b041838071ac1dab07ddc0342a3f0a0b81d8286206fd0f06a8828ee23253b2c1bf2067d41d2e0098434041d6b068e82e4c8201074e2e76a0e81008b81c8283e24b069f02a3b0a0a81972064f028fc068801aec1b30a19019a30a2b02a3d06b1ba0a583f6e94641529060c81da507dc61b2e8e8196cba3a043b721a017774fb3f6e2810a3b40141a780c2a371a70a08819ee06c0a0e01bea0a0f88a029b15316315adb9da54a0419f91670a3d53b000c1a760a3881a889828a40a498282a075982860079b01e36076b01c2c069d16ac6ac1e6496b874a0428f352e62e069993a81c7b13b067ac19ec001a170c29240a0a01d640a0f81e66078b81daa7361a8b6ca74a054c84f44941cb30a3a405419828320a0d02a63)) (cond (Nat.blt j 39) 0x15310a5d773b6a2811f0070f8032144c101f64671006150186207ab9cc41eba07ad81d6a06c8428326691b50a3883b618e011ed071dc008b2000de0a09c0082a3700e25c101b6f0eda968043ae58e010a094044824c3c415950322407ba029741ab5b106de01ea606be428be06be07e07a02d02d43b658e01076e41cfb065c82b01d35074add9c7847cd7b16d81df94bd078a47ec05d20a5881a710a0881cfa0a4b0197206b9c7856bc00829330051a80060a7cc0302ab700c07f840301ee200b07b8c0281ee400907b940201ee60070a2d401888c0142abc0040aaf401c1fef007073b80181db3005076d80101ff900307fe80087e002700b40a280287c06d06b80292c06b070c830a7e55e59e41a57d41a33075f01d6c069881daa0a4f81a6c535b9da43a045ec00b2681df40a2a01a41f780a1d01ac1abe0a4a828a426e0a3b09188fc186a071e819700678d5954bcac0ac41d3e0a6c83b6d0e01107a06b46e41974066f81aa7b7da54a041cf60ecb42804599bf4ff41b615721ba068e000650ae0a2816077c09a828e8dba510904196c0a4dc1982c9799dbc292d0a1e41c2b06ae43b69520152dfda51090418b713d002a828762660a3901842a750a3070a018c1ab60a1c82978075c8a061ad4066f01970066e17ac29aa068e04e4293406f0a4a8452b0eda7680418b5da7f54b044e80060 (cond (Nat.blt j 40) 0x10029c9142942a96ebf6dd4641141f3207cd803f6e18167c0fd863804287600288284280198292b0a0c47d87d5988007707d07b082ab12342356aa5c1981b3700284c066141dc190288307f07c0a40a7842aa20a5c41f23063e18bd6d02abc0ac1200a823f26808287577d22d66006ac56c56d89887b81ae0079d55079954a802c1d81f828418c297007c8818f762e064068f08ac7dd407be01abf7e526122c06fa18fc03c19802e5d4c100d06b07b975da1b0402c1e41a568c0281e01a25d7706c10087c1da5d6c86c1006741d019b4005073725d6dc6c10030716a5d6d46c1001a9406407207406f0672360a3e46223072bc30846301e50a6a41d731fd76d7b60a1941ee9547a0006306e1e51fd0a6b81da6001c01b41c8199c85ca01eed0a18c79d30019c1bc1b01c48cc28f60c8807d81a7e22f06ab48d8293e0edb638041eef061941dab063901ce95b6664078c41efd4f60a6b56c0006006f3c1841941b41a828ee0a3c828f453c67407a0a1801ee0401ca8141ca20ec8638043f218e011b2064b168429aa0629c03f2e101076b41ce506b847e818e00a4e41eeb0018192dd06b71e0620630610690660a3b14e19c0283c301ca2219cd89c28ee072901e6006b8c28f00a6802c43b720e0100dcb85061f2e0681072d4032e0c8100b8511041fbb83ba52a047cd6c02932062e41ee401559c 0x400830a0d400c407ab80102a290040b325da80102a610050a4a00149073bc0182d44863db2b040142073a0018184019426b00558998011823a003648f000952370029c2a82b070a206c40298297907cac19200c1ce70a1e48ec2a3578a841aff0a7ed7dc2825668079fc1a49958c550b042c1))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v325 : CC8.value h 325 = h 1 4 5 := CC8.value_turn h 1 4 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v325]
      cases h 1 4 5 <;> decide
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
