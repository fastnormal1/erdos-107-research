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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,false)],[(325,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013f096210804013d086210804013b0f0065210804006200dba9404006000dba9204078036ea40101c00cba9204068032ea40101300ea98504044036a614100f00ca9850403c036a5c41002ac03ea1cc1002a4036a1cc10029c036a1c4100294032a1c410029803661c010029028402a61c81002881fc02a61c010000001bc100ba9620406c0366180101900c98600405c02e6180101700e9764040540365d88101300c9764040440325d80100f00b97640403402e5d80100c00d8762040280321d88100800b87620401802e1d8010040630098764040000000f041800261d88100d00da8510402c032a154100900ca851040240329d54100a00c8755040200321d4410063c02a1d5410043402a1d4c10000001fc100987510402002a1d14100600a87430401002a1cd4100000023c100a8733040000001f040261cd010019403550c810018c03550c010018403150c8101f5401950d01011009642404006100754200407cf006542404006b00d432304006900743250406802d5048101800a541204058029504010024404c000017c10065412040580310c54101400c43130404802d0c54101000a43150403880054315040380290854100c006421504028000033c100542150403401cc844100b005321504024800432150401c600432130400c018840810000002fc100000af0400000bc1 0x40127ecb4109040125dcb4109040123fea4109040121fda41090400ffeda41090400fdfca41090400fbeca41090400f9dca41090400f7fba41090400f5eba41090400f3dba41090400f1cba41090400ef1bda874109040231cb4310904022ffa4310904013c0feba9804013a0fdba980401380edba980401360fcba980401340ecba980401320dcba980401300eba96804016c0fe976804016a0fd97680401680ed97680401660fc97680401640ec97680401620dc97680401600fb976804013e0eb976804013c0db976804013a0cb97680401390fe87680401370fd87680401350ed87680401330ec87680401310dc876804012f0eb876804012d0db876804012b0cb87680401291680e987680401271660d987680401251640c987680401231620b9876804012116009876380401a409854380400fd13c098762804013a098742804013809873280400f409863280400f5134098761804016d0f0098641804016b0f1087641804017b0d8541804017909854180401770d754180401750b7541804017309754180401711600c6541804016f13e0b6541804016d13c09654180400fe09873180400bd0fc09876080400fa09872080400b609862080400f609871080400c59c010c41c1004fc4b819504201003e0194c42010059c260842010059425c842010058c31884201005842d884201) (cond (Nat.blt j 3) 0x100c8ff2a1ce4100c876ea1ce4100bff2ea1ce4100bf6ea1cc64100bef6a1c8641008effb148641008e7b2d48641008dffa948641008d7b6948641008cff2948641008c7b2948641008bf72948641008b7ae948641008af6e948641008a72e9486410089fb214864100894ad7aa1486410088cacf6a14864100884ac72a148641007fcabeea14864100507900707a0071ad00a7641040148e402a5d1c10040f90032ad0022ae00317c0022e60022bf007c4a98abea1d4864100caffb4c864100ca4aaea1cc864100c9fad4c864100c976d4c864100c8f2d4c864100c849d6a14c864100bfcbfbf90c864100bf4bf3f50c864100becbebb50c864100be4be3f10c864100bdcbdbb10c864100bd4bd3710c864100bccbcbed0c864100bc4bc3ad0c864100bbcbbb6d0c864100bb4bb32d0c864100bacbabe90c864100ba4ba3a90c864100b9cb9b690c864100b94b93290c864100b8cb8ae90c864100b84b82a50c864100afcafaa10c8641008c76a150241008d08f6a1d50241008ef2a1cc241005a7fb50c2410059ffb10c24100597b710c2410058ffad0c24100587b6d0c241004ff72d0c241004f7fa90c241004efb690c241004e76e90c241004df2e90c24100a8bf90c8241004d7fb504241004cffb104241004c7f7104241004bfb7104241004b7fad04241004afb6d04241004a7f2d04241 0x10109214e906c1010c21ca906c100bd9d8a906c100db8ffa14a906c1012a24ca906c10129a0ca906c101291cca906c1012894ca906c101280ca5d4681005b18a5d0681005a91f0ca5d0681011b0b9189d50681011a91e0c9d5068100b8189d4c6810022e4011950d11ccc995068100c96906c42c100fa0fc61d6902c100f86146902c1011a4bd5da88428100acd89d4428100ac589cc428100a9ffb72624100a9fb72e624100a87fb66164100a8f72e6164100ed8efff2a1d64100affb72d964100afffb65964100af772e5964100497fb69d2410048ffae9d2410048772e9d24100483fb61d241003fbfae1d241003f3b6e1d241003e8eaffaa1d241003e0ea7f6a1d241003d8e9fb6a1d241003d0e97b2a1d241003c8e8f72a1d241003c0e87eea1d241003b8dffaea1d241003b0df76ea1d241003a8def2ea1d2410038772e99241009a7b6e19241008d772615241008d76e615241008cf2e61524100d8ffa9d524100d87f69d524100cffb69d524100cf7f29d524100cefb29d524100ce7729d524100cdfee9d524100cd7ae9d524100ccf6e9d524100cc72e9d524100ccbf61d524100cc3b61d524100cbbb21d524100cb3721d524100cabae1d524100ca36e1d524100c9b2e1d524100c90cb7ea1d524100c88cafaa1d524100c80ca76a1d524100bf8c9f2a1d524100bf0c96ea1d5241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6a1f14ec10159aa1f10ec1005bee1b10ec1005b61b2dce81005ae1b29ce81005a61b2d4e810059e1b294e8100ff9db290e81009fee7210e81009f65f210e81009eedb210e81009e65b210e81015e6e7150e81015de1f150e81014b2a1ed4ec1014aaa1ed0ec1004cea1ad0ec1004c61ae9ce81004be1ae94e8100f99dae90e810099e5ee10e81009965ae10e81015965ed50e810158e1ed50e8101584ef1dad50e81013b53da1d690ec1014f53d21e950e81014ec3f61a950e810098b1b5d4a8100982db5d4a81008fa5b5d4a81014e71b550a81014dedb550a8100eb9db294a81008dadb1d4a81008d25b1d4a81008c6db1d0a81008be5b1d0a81014aedb150a81014a65b150a81008aa5add4a81014965ad50a810148e5a950a81010ca6294ca8100de1da94ca8100fc294b706c1014a94a50cb706c100fb294b6c6c1014994950cb6c6c100fa2d4b686c100f9a14b686c100f92d4b506c100f8a94b506c1013bae7550681013b29355068100ef294b2c6c100eead4b286c100ee214b286c1013ca0cb286c1013c13bd0cb286c100ecad4b106c100ec294b106c1013a9ccb106c1013a14cb106c1013993950cae86c100cb9d8ad06c100e9a94ad06c100e9214ad06c1012f94cad06c1006a98edd0681006a18add0681012a98ad5068100c81d8a946c1010b50da1d6906c1010d21ce906c1 0x4053898eca5a04067167aa87dc5b04057cb96dc5b040536c98db5b04066b674a87db5b040532c98da5b040532b98da5b040665b87da5b04056ecb6da5b04056ec96da5b04056cb96da5b04056a96dcb5a04052298dca5a04056696dca5a0404fe98dba5a04063587dba5a04056096dc85a04053ac6db85a0404fab98ca5b04053ab96ca5b04053896cba5a0403a1d87fe4b04037f630a87fe4b04037d62ea87fd4b0405fea85fd4b04037962aa87fc4b040377b87ed4b040375626a87ed4b0405fb875ed4b040371622a87ec4b04036fc87eb4b04036dd87ea4b04036bc87ea4b040369b87dc4b0403675f8a87dc4b0405eaa75dc4b0405eb875dc4b040361c87db4b04033f5f0a87db4b0405e2a75db4b0405e3875db4b040339c87da4b040337b87da4b0405bd875da4b04033387dcb4a040564a97cb4b04032f5e0a87cb4b0405b0a85cb4b0405b3875cb4b04047cb98ca4b0405af875ca4b0405ad875c54b040476985ba4b0405a9875ba4b0405a7875b54b0405aea87e43b0405aca87dc3b04046ac98d43b04052aa97d43b0405a6a87d43b0401afb86d43b0401ada86d43b0401ab86dc73a0401a986da73a0401a786dc53a0401a586db53a0401a386da53a0402bcb6d943a0402bbb9d843a0402b997d843a0402b7b6d843a0402b596d843a0405b587d543a0405b3a6d543a040568) (cond (Nat.blt j 7) 0x4036951c14b02b15b6dcba549065ae94a816be0fc962804e90dcb2769da81434017b43fb692010feda68043fb6a2015322314726763a16661f54fe00ed545072ebb52c1cb7ed5b049d83f2dda01003fb2da010fecb9804ecc2d19ad2cd1acfb54d425d502013793770feda980772e5d6410b9732805aac7a17cedb214a814f267217b52c101bc7b7eea68101bbf73aea6810189bb67f62c10189bb27f62c10188bb67ea2c10188bb27ea2c101883727ea2c101883ae7ea2c1017f327fb6281017f2e7fb6281017db67fb2281017e2e7fb2281017c3a7f72281017d2e7f72281017bb67fae281017bb27fae281017a3a7f6e281017ab27f6e28101793a7f2e2810179367f2e2810178b67faa28101792e7faa281016f3a7f6a281017832e7b62c1016f3727ae2c1016eb727aa2c1016eb6e7aa2c1016e32e7aa2c1016cb67b72281016d2e7b72281016c327b6e281016b367b2e281016b327b6a281016b2e7b6a2810169b67b2a281016a2e7b2a2810168b67aea2810168b27aea2810168b2e76a2c101682e772a281015f3276ea281019fb2f61da81019f32761da81019eae761da81019e2e721da81015d2e63b56c1015bb663b16c1015c2e63b16c1016bb6dbb16c1015a3663ad6c10159b663a96c1015a2e63a96c10169b6dba96c1016932dba96c10169365ba96c10168ae5ba96c1 0x1663c97da4b06e7a90e814340cb93280406794b11744fd27e0feb868044859b9898cadab10acce4f20057b67700edba7052b85c5100a754105485413400fdb920403fae5816a12046e10fdb868049dcc959a1881094ccc25d4ca01010c93f04bcd00edb85052bd3b5f905b890c9632804732796b753a04f32e5b90002e5d4c1dc97549065d7b52c1edb7549059f16883f6dda010f427a7bc010a0585be908d087b6e5d6416e77390fdb96804c9c0258c9012fcedba549041e549b25f696c11a66756ef0eeedb8549051ab6e3a92c196b852a05ab96a8fa4032ea10196ba43a058d0053e473603fb726010fedb68043fb6e2010fedb98041988072074cbfedaa04036a10414e30cba86805ba0be49a55b803b61141ba5ed4b042b65f2e968166501da0d46012767031b90fb4faee5f696c16b172100eda5505f8cbc4bf41b002a5cdc100da545055997dae5f50ec1b87d43b04edc025cc9816796f728b3b0da5fe4b06db61ca8153dd87e43b04052d0fedcb8043ed9903fb71a0157d4af4a9db97549059c8025d4881cbfed8a072ff6a281cbfea8a0432e54a0147b76c0fe0fa0fed7680432e58a011978d786e57692c1d75ea4b058a5502812e10cb62080404fe009752405b8cdd8df18a5d4681c6d872a05b8c03b45f84300ba632804b4210e800fcb94043f2e46010fcb96804c9c4f6e76a1a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x65ee94e810f8629731a0405f547b06953262648f7607d28c28100a745c905ac04b15f70ec0b60ed0e400dba4304afc8ec1b8bcc183d0a107073e0f307306b3a70f40f94a56b47be0f63b5012bded54947a003fb6d0176e3af0ab00fedb60403fae8c100fdba70403fae94177c4a37b838600a410305abdab7fae842410bb350d42988ad8c31b6d0e816f965dcda8c580df3617a92c1683261439011f9ecdddd7e51bb1b614a8111cc914754c28889dbd82614ca0113cd85e43b040061c91b803fb51015f85f40bf202e4a0ec7ac465011fc2e82902edaf53d46e028c1a13b46d1bf419c03f72d814ddc11e51ddcf9eb0186f37f00c6324041e8ec6da43a0403b691416a35f34682e609832080457287260b9cb8d43b0403f6e14197b832a05e8d0f038c2c08e999c06b44ec1af87ba43a061ee94e81dbafe4b0579f69790ec1b87e43b041bc4e1b8c073037163a5fa5f80a306e1f36e20c9732805cec4d8d92e17a92c1db8fa4b048a005af5ae46c5b20716aa4e21a50a7552e8685ba9400fdba50429c021d5041514d019d07fb6f80feb768041ac2a372e152410a900edb770548c69180d8d58c58bc5cb8da4b042b0633d36b242a9dd10ec04651a259b8da8d2ec5f8d904eb97549065d6e92c1159dc442c426064460775011896a0d845fd30c9752804f5b396b853a042903fae5a010a8665 0x54b94b0186512f15722eedc97590403aa11410e36bb97ba43a040292f0956700cb96004a1312dae0052d7803fb2d8107f0a000fdcb2054ec186b0feca980403b729c157729c0a0573dcbea8b0488ded8c18ba7b72e9241edcba1904da52cd4853fdf9818380b21226b096cb43a0772fa92c1015eff6e95241edcba59050904b0053006180a00dcba104036ea1817aa5641f70fdc96804af864f84f67bd060bcff90d0996ca52a052b5bd802e95141dc7eb4b0772bad2c16a924ed0063a528060e03f72a6010e15e7feba54907b7295241dceba8a043f72160177b062dccb3b71d52416f40fdc76805289080012c0f512b17007200fecb104188422800edba30403b6e941194eddac88807d8916f1ef939d395eb1fe8edcfdc1a5ac1ab8036d51c1c97db5b049a5cf1ed868f617ad2c1018ad8a9e813a048d4d87f5b0ed1247d4f94a0884a4e307f0b2572615a1bc129d2dc029d8d4133ec6da73a044f43fb61a010690c63208042d5681fc8c9d4428196ba73a044984ad8a61468107f4e7edba4090404bf7e50e45351f8583e94b47d120fb77f3e02003fa914100feb450403b690c100edb4304b4b47e97f1b690a815018f94674bb6e84241017ed2e02f54b87c4b7783b90b54f80ba732804e0f25251ec0f362bda7e43b04806d53619af9a811dced457e44b347d47912d5029d29e5ae94e81) (cond (Nat.blt j 11) 0x405b15ac061c52c8d73b5aa0638c6b418a35fa97f92c187ca43a041837dcfba8a06e97f92c11bb00cba430772ffaac11ae3005a5061a8187cc97eb5b052ab25fa96c100ea5430403ad51c17284712b900ea54505cbc196125f00ecb94055f418b607534c97cb43a05ed5bdd5b09dcbfe4b065f7296813327e90dcb96805fb8186ccbafe4b046809bbb2e1524101b88183d7f90b9742804888acc56f0361dcafe4b048c1fc725fa92c197ca43a05c8c03bfc97e43b049c9fb405760a706a71ee83e418ded83f72da010fdcb98051061995bd5b418340629818a400b6324052b10d0233034b060fdfac1dc8d89b8e6a51fa011cc0329514107d6ff0fdca7804f06380ffdcabb721ce4172f6eb23200dc54505f9a5ff71681b97dc5b043e5cc201173736ebb12c1015a45943fb29601325b97ca5b0418337bf22aedc854904996c852a05bbd4b8777101a995904b98c98b83fb2a2010fdca88048f41b8198c844f42e58ca0142496ca53a04476c96ca43a04df1ba5f9f723a92c100197852e43c12b0c75328045e41aded01b07ec18eb5fa01de56c511d5ac187b06520598343e66513806106727476d7c180186d5345225ef0dba76804067a77700fecb00403b2e9c15a734400cba8605f91599ed003b72d410fe2f6648c03f43ec50609d4c1afdfd438003825fe37735f8805336743558dec41825 0x418ad7af3fe0189018ba0af6d7f419362205ff0639149419380602003fb110177777f4b20e133a06129ca49ca5e43b0418aa7a486a532a041ad3b03f5b0c18970641fc062b76ffb22810165fa062fd4817e019312a111ffd4f89d16d01952d87fdcb5490405fd0a85f8062f53f99517d8192f1f918193d27f00cb962043cd9b1c8b297ad2c10dca868049bddf139c1803d8372ea201078017e018ae0a32d7c4192a3d4cf717f92c15f2062dd3e170a77a54c7cd2e818e9632ffb26810eb060d04373307f9dcae97b12c11f8142b0aca5f6e96810618801b515dbc03b1514100ec84506e5fb16c12af061a0047e48c98187b1ea4c05ee062917a418ae4ef38a1579c1920067bc7ab25bad2c1c96ec4b05db9da03a11ec1ac2a8c8dbc9136e5b10ec13879818773c07240628179418aa4eb062f003fb7001065983fb25a010fec86804e0b60607cf0dc943804183f729524100ec94505f7607664730a22fb00dca8405ba4186b87cb43a04c736ca5fe4b04180600cb98504032e58c1b87c43b046e4186adbfca8a040060916dc187c4bd5b5063b9977b2e9524123000187a060c05b09bc18cdfdcb80062ad6d01975741cc18794ba5b2063ad245355476373b4a42ec40365cca0160872c3ffc87e43b04183fdcfea8a05ad840af0619058859b73fae2810e0fdcba490478807fb50032e94c1227)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x44d407ff061f55c19888fc07b37b273e12e6fe23a227068b82b12b9dca7a0418f726a72d070010b4293297b12c17e9019b1ec95fc9a1773a12a0f70a42ee0715ab5a9ecb75490482b5065dc500fdcb3044f01b5d72e92814dfe55a04ac8dc18755fe62e0619e5b21ca814a101ea48c418af0dcb768042b003b2e841067d86c52a1fd4187756463623301e9de999901a568c3bc1f0b9803b72dc139cc4485bc48fe5b29ce8172c33d062e08b07e65d7292c1975cb4b04186c061818a58bc3f09841920fdc85490438818e7063b5bf41e4bf0032a1881062b3b65d52410fed96804406290f0a273a2b11e996db52a05d858b02ec80e1db5e43b05eb80639067b80261888123412a0b76cfe5eb25b2d4e815e85ec13c5d6018d83841b8192863162f063d81968232068dc1b419bb4c19f213b0f7383c0ae1b57528bcc18a40b6183e0186413e0bc00dca4505899eddea4182d96b532a044c0032d04c1cb5e43b0578c526012401f85eee5b2e9281cb5ea4b044865f72d681018b439d22294f0066c847a1248062d42b4ef819ef426ec8730905084187a0d973080418f773b7b57ad0a922c0fc0aa0ae061ccbe82b4062a2264ed067ed1c41d018b20750c3b44060b97dc06292254ec067e818418a506284d80ba0477d4700732fc062c772390ec10eb96c832a04182b5f4013a42b3723f92c10e7 0x1060885ac3e02acaa9ec1eb9ea8eec1936401a67068f43e4ac437258a010fec768043e3b25d52413f077b3270975208041964067a03e849c4bc3e1d88706bdd9eda856edabcc9caa83724ca01067adab327a9ce81b6c872a0727a94e816a7339fea52090419773b61251b006595de499048c78807fc7a03b1064b018e6062e93e45e71d7a92c113c0658c371d4a016a91ad00cb8430771fa92c1067896a579c4cccccec407f3065a5ac41f1dede849ec4f03a5e0678d80097631045c03658ca01096320804413e4eb46d064d8cc03e4485cd1d802062f818b24f112a064f108469d0f500a066901ddd9d061c4893c18ae90681064e8e1a501fb9fb5aadde45a5ce5dd5dec9d498838c1839062dd6a99a99c9aa13b9ca76a04399313032c7fe3958c391da019320f51650fd73073cdcea76a072fa9da810cba768043718ca010ec1419666751e4c6ea73a05aac3fb18a0162c851a040069cd98c8bc8064c20c6902c117acb8e43b04372d8a0162b831a04000a753004766b097310804193b63c01ef5ef1da04e1ca09908c42c99241828062995e59a59859dc193a0dca768058f18e82d7b729024106496c853a044e14c6902c1061b986a2063f81976734862c41b042bc07b6674064a9f76213272223e0ff0ac2704c90b573a0648070c18a0663064d01b32e5d5241103134014d44d12bdff018fa) (cond (Nat.blt j 15) 0x13371c18f2060c018c7ac406883617b12c1066dc9bd3aa1b694a810618004764e60f6060fc1bc000db964051e2e5b14ac1060a806fe06e0642dca019ed110a01afe6fa068f5bd81b6842a5c0372e5c133240cb6d832a0599060c19a3013f55c5f061f80066fc036e6141723067a18a419fa0697c7886f4edc5ec4b056d818e500f84fe403b6a181d8ea43a0499c18782b32a34a92a201c8c1866068cc6c41a3506cf9889b89bb0191b68ae9fc5fb4ff8197964c00edcb305e9836f32f02a00e20b0065f8197a4393ff3bd1a8328061dadb614a812a00019b606188ba9fb8585f9819ac19faadb294e81b9ca53a040372d8813233fa065e436e4ca010aa6ef01c4ffb295241136dbeca8a050c0c8406f8060ec183a064f9ec193df88fcdf90dccb88abcbd01b335f76e100dcb9004bfc03b72c410ecb968048d0bd9b90bd019b506685eecff003fb6501065902e419604a319b965b694e812a0da5ec4b04bbc18e61b996dba2a05be6e8b106c101018af42f25d7712c1975ec4b0418e500fec45059c418600b20b301bac182d3003fb71017b43e506581ed8d95ec9ee8ad019fc2e6067f803fb718100fecb507b2fea2c1065d54a94b3fb2e9241fecb549043b4bc041f03f61f20aa065b53f8037258810639058c2b99e59d418380e496da52a049c8006bf5784bc032e94e012af6b20018266e0 (cond (Nat.blt j 16) 0x1669066e01960063f96d5b4abd97eb5b07b2bed2c134890076c40573e06a8dd901aad0c5801bce8c19f7079776068edcf01a6d06ed82f0206de09001be876306ab0f96d852a043658420113d7690d85328041ac19f30b80ae075772068dc1b91c819ed678069a41bb26264a407e2310c2c0a88e942c8c8e5ae90681068907dc9bc047c0a1b85c43b04dd4006ea81931063b7fb0c42411a1d97ec5b0419bf0d97318059949876e3b12c1ebafc4b0419fa433b87ec3b04006006aa0fc02b428c1a9d9c1a2c063467067899b41a7e06e9c1bab281ac99429419fa6672f80a70abfeba5390470a896ca42a0430a8da5eb4b04be0ab418bd001a6e0a90a107f6f900b4103041961fecb109049b9b853e4006b804a8a851d98c0192700eb545049f12bc19fe01d8c1ab906173e0688c1b3637572e5c1a0dadcd01b34730664068d41a7533f069ddcb01b7e0a4066acc1e436636496b832a044bc1f46dc032950411c183dec5fe4b0403b2d501ec5fc4b04032d48c1062c418b7124db8e43b0448819e812117f463001f019a307636363cdb8ec5b0419e608192e063e01bc5f418ae461121066a83fc4b4481afc0069d4ef4d841a07c09068947066f49d53c080619c0360066d18e41e47c97f7fb294e4120406ad8036e588100db860043e89c518979018f31640d1e819ef01cd01a703b833c33007516a 0x4192206485efc4803d8b7b8062a52e81a35062ad0e8186906fe9af9ef1e8818ad3a93767a677e3e63e70e5b9da76a04186027e33c7af27f684810a400fe0f4dcaec4b049cd3ccf900063f5df077b4062ace941bf66ba7b87a206fe83f03c9d30ba03aea1a017418720698a18a906c10ecba88057c41ab80f4fecb40905f8c7531b40b0407b577e06fd03d83b43b01ae706b94ec498c2cc1aa77b0069d41ba86b67760ac4b058d17a0f27438c9d82f003b2a181068e86067f819f2583ae94e0148c99600edb9504ebc1aee0e243606a0e1066b019a6065c1d9e1f2d4e811b4067e438857b90eba7680407af0f07aa069bdac0eac3982992a83b09c02d9ba81ba23003b2e8010c6e819a2065b18f6e9f10ec10b33b43aa2740bd7b50be003b438de9c1a6c0a34a70e926d6ad3392f80ba5308041a3722c0760b10a363a638068941a23065a7fb14c2414f14650780699007a90ea0e0069a428129019ff06badaa8e9403b6a58118510032950c10ae4b4636065946d82d86cd7b6da53a0573ac2f34a3068880067b451f442b2f123f226003941eda942ec28c9f42f41a322af33101a9019ed4b496a532a04187866d66b067a81968063b96dc64af4c2a65f294e81003842dc1f9dec1a6007747b067d9d85a841a7206ac9da41bbb06efddc55069a8828595d8c1aa81819be0eba428052c002e95041))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x4ca4198e94cac1aa60dc8628058d9ac3b72d0241732b40b040064f4193c06581fe8418d06ae877eb7e90667f3063a0f90ec5f85ee44ec1a62062c84d4b85ba4ced7063801aa61203f91226418a069b0fc0fb0ecb628049e98ae146813377fe16b33600193a064e4193d7f70ca06adc47e87e60637f00638d1c818a113812e063853c818e53e13ae7be7b62e33fd3fe3ff068fedb69ce810fc52d64187826b1cad85fccd0addff04e0cd80064d81938064dc193b7f5201ab5007532005f95f8c181fb418e046f061f84d44ac18be4ef06388ef8eadeedecc02a104c163663416806a841a7f2ec0f917506ecc37294e011edb29ce814120b6320804187632e40fe03e932b02b1132629841a04cbd8a9fd45e00064c4193006ac81c296ed69fadec5f9c18b8062f0ee0e95ed44bc49419387af007631104463062e162069ec1a7936b2e60f37be3c5bc3b294e010ee2c36d8c601061c4b00192d59ec5f8d0061f8590ac5eac193407095ba5f9deb418b83a112b12223712500cba45048f8d066f46dcb32a1dee85d02e14ca017f4007310204f981ae706ba41a73862b41b06e1f106c10ecb86804006495f8cf7bc062b4192d1240fb7aa24187713d230153801a3f2aa3243ad3e0062c48e070f8064dde901bb4370330069bc5a43a43ac2a058c03fb2941165061a05936fa9da810e30db6328040 0x5b00ca845041977067bc584cc919c1abd53e001b66061801af21a1177060ec1b2013753b06ad81ba206cc81b702ee06dc8180ee01c6d1803b661410b8281a6706ab4aa11c94c1bf9ce01a6306aecc894f17901ae746506cac1c216beb6da43a04ee419ec13ed9eca4a05ef3fb284241001b61060edde85f05c8183606bec4c9cd81ae93342bc536070f10ddb3b3071a05a08801aa71781267766fe13306ad41ab34e14f652e068fcadcbf98ca5fa90e815a95f306af019e8067881b2696dca4a07617e92c1edca109042fded80581c63071945dc398b2b02b200ea5130403b151c1068e003b145c10689c1c803b2850100ca411040171060ac1af012716710032d5141070e9ca8372d060106af0c9c0341c3a18ccc1aff16e164060a01aed12452806a8d0ec59432202a32ff068c45a8aa47cb65fa96c100b070e0433106bf45b0588182606bac4894981aa143906be41bae27446e2a9d7ecb5a05edffb2e8641001b2e060a0800a4105041c3416813e066dc2a81a3d068ec1a39068dc02e904c1069a81b60069912c41a24068812a81a7c63b0e3068b8406be018217ff06b981b3842296da43a047a94d94c82a418fdfeca409042d4ab00063cd8f3b3eea28106aa000658c5884e44e01b5fe8fac18f1063ad3f01a77501bf706b84d00ba7410470fffdcb749049b04e032ea0e0113d4297eb) (cond (Nat.blt j 20) 0x106c85ad81aa300ca41307b7f2a281069b41afb678006dc2001875066ec1b7b1ac075072881bc1b86061b8196306584193f6b84f0570070981b2306c841a7d36e17b6a4230148e86c98a003b728c11fd0b36b11888c1a7806bf036dd4a013332ef3365b247bdb7ea4b0578c182b0b31f4733001b77066dc18711b21a808186a064ed5b01ae7064fc1c41ac1c7e57e0b006e069d5ab88c4bb41af911798cd051e3734061986cc006dd819b606907006a1b11a706e881ba018193e064f0193a6b34eb56b070841afe069e01ae636967f22b06ff52cc523557d0af06d069d1ab48c2dd7292c14b506bdc365d4a017ab775331d97ea4b04bb91cdca8186456a17200186c4687750684b2067d80061ac1b7d46706dec1ac1c780643711ac1a206cf4186606cac5895981ae147970c0c7588c06a0cf42067d41a6f46e53e2ec13606b8c58c006dc0186a1ab1a146606a071dc18cdc01b3c061941b2a16156506b811e069ccf17e5cb5b00cb541041c6a3e132cdc5ea4b0588578d38c1a70da5ea4b0418c19f53d17e67e40ef22ddb5ea4b051b85c04f97ac1abe06cc9484f84006dac6985f01b2513c56006aec195f3bd071c81bb706ad41ab32ae06ba54d9c901a692e13285b206bb41b310709cf80457206228addfa1f9019ed165ecbfa4b051a95ad584a9c1ae000fdb94041aef7383f70019a3 0x1063a018e14b2066e019b6066c0f0748c18af20ea034fb6f706db1d072065e819743af27023f43900dca4305ca88f1c901b7306dbdd06f0635c2a99c01880066c819b442b06824196e6ed6e506a00edc45041b27065065ec19751360eca768048ec03ae90c100eca4305c95bfc1b7006da019c19559002018a8062801cfc062e819ad070965ba90e81190943b6a5a010eda7680658a906c1065943fa58a015b10018b406cac40b7526180067ec1be00650688018b30669819a83aa06ca90c8181a641b3e386d81ae0feda109065d7692c100dca13051dc5243b658a01062ae58b286c14780edc968040067d9e067e418b3062b0197f481b371c1ab90668c806b8dbd81c64065ec1b3f24a2cc06d851abfb615241071b019a061206b81bbcdc855f31ec0edcb98058eb2df692c10b8061a4069cd82acd068dc0067c019f4062b990629c197a341b32edfda8a041ab3065f7b7eea28106af1bbc1c3d065d01b38edbfa8b043b6dda01b75da4b0432dd4a01065d8e201ab66e54723243685e952a5fbcb7ea4b0432d8ca01060fc183d0edb62804258c420172906706b83b63e92c1001ba83418a2065c080edca88041aaf6be06c9c1ec196d6b06aa06a9ffb690241068b003b69041ecfda8a0569c03b6d1412b606afccfc1ab133d6e05be06cad3ff2fb6a2810060658c196900fedc307b73ea2c1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x107830698d06efcdd4e378401b7f181cb84fb17637c06f8faff2a281ebfdc8a07297f52c1c87d43b041aab00193453036a5a900dcb920569c0069cc1932069e25fb7168100dc547041aae7bf0b0070b801d480815ab060c14acffc706e00eca41045ee5fb2968106ecf72948241ca5db4b041aaf0af36a06300ecb4504d815fc1b7007a57e001929060a8e94e89494decfac1baf07636246043f00edb55041aac06da8181fcd4ad51270664109ee97f52c1ecfdb8a041a7c53b001925075801d64070dd4843b69060197da43a04e070bc18e8341bf5063f81be34b50e97328056a0182387da43a054d01ba54ff5310c03b7290106d68f8800aa06080b00fedc5041b66065e01cc5071f4dfd63c406ea8036ea101edbfcab0419ee3b622422301ff129ccf99069d43100063e8294197406f7fb4f64fd1d897eba5a047ba5fc4b047069c8cec0063dc1a39068f42881d3697da42a041c22062ec1d317f5062d41c284f24e00679019be7257c1b7a4b6063a539018e72000000fc107d06cf41b7d7323d462c151865ae1ca81fcba5490419b9edfcb8a040066fc1c7024372e1a011f8066d81b7c0018ef068c01a3107a066fdbf81b730640668419b7066f52e4036a114106ff8df01c204ea06eca5da4b04eb87bda0edcb6807276e9e8162043c4b072e4eeb9da43a041b760edb96805f001a2a073 0x4fe1698006af01ae306fc82ec1f849139c1dbd077841cb2072d11c83b650e01065f01c6106288ff580c1bff06feda81bc1ab01c6d77e7f006bfc1af7060c1da9ac0382db290a8142862106fd18cc006b811bc9ec1c234700bd081bf36b26a8069cc186a7a406f841b63001abf06b884a45941bea0097434051b50942f07a81c231c1bbfdbea43a0448321f6cec16d8f01b2106bee5f72d2817addcafb4b042943b72a601001ab84673ff0b61e406ff41a8186c468209070844f81be300dba45041afa3f406d06ef06101af4b97c43b04ee0395988f8b2ebf52c163506ba818000edc43805db41aec63b2000619918803ae904100eb845041bf913606eef73a90e810aab87dc3b065f710e8163506b9b6ebf12c1001aab06ab01ce00f500ea7450419640ea7328055e8193343826406fb01c287f15e4061a4f901c3a0768c025cc9014f90665ed071ce5fb69681b97ea5b04192a0eb9328046070dcea41a041fc03b71541773062a4fdc1ae887db43a043941ba3079ba5dc4b056d40064fc1aa006a941bf5070f51064e81bff06180eec1c313b842f23b06f8dfa14ecf401abd7ee0bf381c7723800db9470419b606b8863b0420b9ca43a041be337613c08ec8356026900193706ff0183d070b95a94f9606fa81ab257100ec3b2ff6ac14e6066981be80bf001a7a064d01bf97e8060e81c2b429) (cond (Nat.blt j 24) 0x10fb073d164819bd077bd0f81cb2cb7ea5b0432dcca0100b9737041c7f072c41ec1cff5375bb7c1a01bed0d2850c44b01c65081be506f9c5841841e55c42f81ceb4380a13f806ae45880066e41cb05f10bc5bc5700019bd168396e41b6d06da41b654e35f03ea5ed1bb6fe92c1fedba19040372d0c10659e5f6d0e814b556b1265b70019b8163256d03c018af063dd5cf2d7692c107195f91af01c2b5b55e5124ecba109065b2d4a81065892c45cb2fb6928100fec94043ec1bff0648a5fb6d6810019b106bc81af713c4a16b05ad06a841a7f069f41a7913713013100edcb2041c3406ef8490495fb41bb606f801d3f0f97f30edc768055bc1c3d070ef1d7692c15691240638418a50fb0e6571066955cc394182f06cd84b0006bb819ad0e6072fd6a51f41bfd077a02a53c84bcaa41c31301a7b069e5ed9eb81cf3073c5ae1ad84c43a561c1bef068f419780698c1a86071b4197c0eda7380432e9ce010eca73804da6e729ce81068c43a0f887070001aea06ba41c3e069d1acc1cec0eda9380419720644772a3070adec04ac1be907085ea038c1a75073b5006c955c41de2062981af12429a5d7a92c1574065dc30e50791f31bb070b0f881a667bf07d08f9cef01a6c568070c01c0006fac3d4ac57e53c4006b981a706ad56e7e1466068070a8ef4206a1292e4070c928c1a6807f001be92af (cond (Nat.blt j 25) 0x41863070b06e01db516f0658c1e02e5d4a01331078cb9d87b041935139001a23074a41c69070e41e3047f57b4b1073d41cf3067f81ce348b076b81da232f2601d6bc1cad112cedb290e814bc6a31376a8737062952a81871071d81b786b100fd845040070b01c2a070b803b729814310eda438041b7c69fec006cf86a01bab06ea41ba54ad13000fa845052d9ee5cc41c766a2073a04c5c9dacdbfc187f1645b4c85da4b045e6dfb616816a1065ac0067e41c3f077e97d418f0064e17f1dc01ba706e941ba100ecb9606e5b292c162a071ac59d7d772e842415b10601630668c03b2e10197ecb5a053c01c7a0718372fe92c17fe6b40019f217d067b41cb2077fd3e01ce43ff5ee0fe1793e5287908063a57d4032e104106dfc1b79dc8fa4b052809cb5fa4b041c7746f00c8735048065bc19712ad87dc43a06e3710e81071c01c780fb42f005d83dc19e6072ac1df84f1072f4fe11b02577181c75005d419e5072f01b7806dc91e8346a4a4119c0196d07f005d03d41ca9077d81928063911a81c73101b7706dc51e7b73e92c14684a2fedca19059b4196a07c005c43c919c1ca6077cc1e4182f097e43919b12817d91d83f81bf00eb001beb06fb7aff6a2816ef5a6005b97077c10fc3f01cf5070cd3072d41cb30c20ef0e63b637e2ff06380006bf019e2073a01b234b26e1071801c32 0x11f50698c1b3606ce01a311ad775287bc1db806bc818691272b206c903f618a0108f80192e06be47a41c611019f40638801f306cd1ba87ac1cee06ca018a700dcb85053d06dc1c3dfedc5490419f1062fc006e807c01a6506e9d407a901bef0659003610c813c1c2006ee99c17a90073a0766796ba42a043a58ca01075d01de3068ec1a2963862c06cc01b2e062941863630076a03b6a1a01073bc5f41a320ea2a91e606bc43f29da013b712b6e2063e478c3b218a01007a41be8241bb4281bfa5e4081b2a06285da41ce862007b007a003ae900106fe003b6d1c117306ec41822060a81be5197841e6206e8c1e3620a0cba418041a23068d41a33073e81d6a101cb8072d01cb26e073976577d060dc1d2606ee018e97690dbb7b2bf52c1072b538406b96f76bf6e0007881a32073dd78c1ce1064e01d2900da432041bac00fda45041e3c06df41e3000ed535041e2d525253a57997d849725fb56c106ec418e20fc0fe4ed33f4380fa46c006f41a3206ef01c3600ea4150403fb694100eda1205200da4110419a707081ff5aa803faa101720072b41ca57fe073fc1a280689ae5fb56c1073b01d3e87ed43a0589c19780c03ae908162d5a15ec006d01c3d068ac1c6bfedb1090401b206db41c77160074e41d3707b065071b41c3d141af506bcc6b4698186a1a7072ac1db8070d45ec3b2dda01)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x418f9066ac1cfa081d247307b555c001aa9234075a58d41d37066a95a55e98ec31b5fedca5904c90023257a1bc1f472c6a53b3648b0006a988c54d018f50669c1a6f07b94032e590112672ccb6d43b0570f510e9904e059ebc03b6a08166500fecb4045b0ea45b8bbc1d28001a72ca5d43b04183d53a5fe073e837a3001be222a0793db06e069a01c29065f98d81b6d06dac1b670638818e0074ac7d46dded8d7b4306d03069c19b57f58f41a62073e41a7c7a2076bf21750ec1725001bbf06f808a01a7d06da41dcb7b206dacd06d9418e0074a47cc6d5ed0a1b20749c1de1634062f999d4f41b01ebc18f7a81bf073dc3ae58a0100eb964058f46fe5ee90a810eb6328041da907694dec1a3e4b53e116306ce40069e088c5072067068dc1c22073a03b694e0197da53a04037294c13a35361e01e23775232a6076946ed6d5b807d99a81a7b6275b3007fc1b3c1fc1c1cfc062c4006ed47f8306cec18b6073fc7a46ac1d2106cfd8f41881a3206ff41972073c4dfd8c47e19841a66141a64638b9da53a04006ecc1a711fc06007ac01bfb065c01dfa6743c0258c881076881a69068dcf958e81b3e06ce018b362e073f81cfc63e1e6069847b07feda5490418ec2ea1ea7f80c6fc7dc1cf7062b3fb7292413f647506be8ad87e04007e01a6606cec1a34b9ca86a04f8cad01af80ed8628047d40 0x11e3075f41d3f1a1001a3b068e46b6e3b69681074f41d7b7ba726009ec19f10bf071e819ef065fc9c07cc2acfdc2075d09e81bf4765078881ae906adc1b7c22d0048ca0739c1a7a069d82e94ca01763a53c41b041dff06ba8027700dca86041d73066c819ec1ac00dba53041c6807c065e4c00eda84043b6a0a010a8268075b028c1ce0fedc409061f714e81069c41a294e6077c01de682a531a041af1531c40b040070909b8d06790d981eb62fb071a41b3d281d3300fedb504afedba4907fb6d5241075b13b57ac7b84070e8cd148ee9710ec13301ee068901d63070be1f6d4e81009a019be1e6188c85f41d610099c7a1d845941dfc001bfc26600ba84107fb6e12410759419ba074847a81b332f14fc070fc1c331e2edbfc4b048b45e01d3c009882c42981c610749c36e90601072066601da806ac41d76066dd9881925075881dfa2c0372e9c153500dca96054d403b7240100ecb950431eaedfecba0453b8008ed206aac1d70066c42a81fc50dca41804dbc1ac18fe076841c39073fdf98193e070b41c29562564074a5cd5ee86b7b6bf12c1008e06c8ed41ae3008dc2981c36381aa7075b18e01d36074e81a018fb066b41aa5076f01d7e701ec70cd095f55998f94b461b8008d81d297317e01e006ae5e074854cc02350a407906668c075f01aa5075a81aa3076e81c34636074d05) (cond (Nat.blt j 29) 0x41bf200c873404406bc01b240975108050d6e721ce8127f1c506f26700ae41bfe1a433173906f901be006bec1d700619ca8dad41bc9ec1db2528064dc1e60fedb40904dd54cad02c10e20669c0071c41c6e071b41de32b606cac4943e81afa66506c99bd5b88ce01afc075dcba409040372e8c177d06cbc1a59d419fa7250edb868041e3a06fb01db66e10bf33106d982e8a932f69da813a22a2001c6c071a01b262b11200f506b941cb0068947077e1dc1bd01af96f006fd01e3206bdca994b41aeb335232229075b90b41bbe236081de606bd419f5359948dc1bb27222b0078e0db82f42f02e019a3001c672b006fcca948c41d6d0ff0f406bd8cd01dc0329d04100c7541041bef6ed0c19240769cab403f2914106eb81c7c4aa4c1ae9230078d08c48bc1be800ab03ec3c01ae222d075a42f01af233006b071fc1cf9481aac22f59c0758c1da5067230066c80075f040802818fc00dca82041c7c066b402a8062075941d6d00d9753043d83ac1df6076f01f6206bdc1aeb06fa81bb44aa42ffed7549043729ce0127a52157b073c803b71d41a72c41b041ba406a865ae9ca812a1065b01e290ad33f001c37077f0a84c075f81d66075c9b4e9074f95d8181d0f00e506afc1ab7066f54074e08b999cb1c1f2b071d01c7000c4103056a10a06ac1a01aee0789dda9bd84fedc10906e3b71281 0x41e710ba6208049101ea206da4ee372988641070bc032a18017402f8078c4616713c5c1b2e3a1069b9f85506cb01b77079b42dc1901b711c1e6f796e8a06866f0ad5e206cd9f89db94e81c750dfa9fbc20738c4d47e898418e6076e41e39060e9c980448e05e4182d076e002f6074f41d27c87d41b04f64182b86cb52a041db506af06e00072a41e2c2f3162137481b2937c069a5ef1006c9c1b72079a02c9f06db001d44001079a431d442010b75108040372e4c17d9982916e41f3506cc41bb60ab07bcc1dea00eca8404506cf01e754225300c5bc1df17e047e074d41cff4a6b87d41b04720186706ad55ec6b802ec6e9073f41cb7cb8ed4b044a1f880072882a4ddc1d6113912e073a41a3e6f6dcb7549042079c01b3b06bb4de41b211395cddd7841c22077b0007280ba1bd01de307bb029c4dc4b01b2673e52a6f6169077adee91e01c21074bc1cf94a00618b2d750ec1c7edb5a055d01aae1a7001df206ce84a41ce4068e52adcd92f81e6c06cdc007e841b2a005310305a90ad40071e41c7d2e206cdd2076cc284ce04c44981af607cb41e31077dc1f7d36406cc81b2606bf0506f9c39019ec181bf71ca06fbc4639068993941dd02a726f0edb938041bfa67593b872a052a0b673001c76071e8afc4b848c1f2a077d0d841b2f06c8c1f8cd402dd5041383801be3067a03b721a01)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x5bcc1b7857406a99dd41c2196ba83a041b7346506fa1b941b75079981be207e0e65fb0ed00ecba50418224e0065075dc1d61078cc1a9ee818aa1f35be077c47c47d01af8001826081cfa72c646c01e2a005bc5ac1878277077bc0078d0cb4ab83b003b7250136306ecc183206f941e6d071a41eed062f0bc01e7306df03df25f616c167173200ca81efe06cf81b6807706fec8181eaf00dcba5041bf05f30be2b60770c1e7006de41e3e0818b30608c1bb207ba819ed077e01df6079a81be2074e81cf4062b4187516616700ca01a7e077ed2a5689eb5fe92e16d84bc1d390629819ec001cbe32700dcb8705d941c67070fc1c3b062c01e29078841df94a765ee0c801b6e52b12d76012a00c941b73071981c62062bc182b077e05d03905a42e81b392be7e500ba96005ed8ac40072ec1cba06de0c8c1c0a901eaa06dc5cbdd881c640718018ad060a5ef05c83881d221673b006f0b8069dc1d7a06dd41b3b0cf80ecdfab2f6a1a8113707014bc84a41c3b06df41e257307383a078bccfc80072e0c841b7607aa01b6f070f81827170074801a7506dcc5941b3d06cd41b83802d81b41c62062adee9d81fa80258c801079d41b7f06b078d41b3606e854802a1c881a660788c02e1888112b2f006ec84981b8fbcbbc0078add07d98029d8c4106d0bc5e753e073c2e9b10ec116b16006cc01b7b 0x41c68070f01efc081ee806ed41b7f06ded4bdcd99e01ba916116a0638cbe84f4bf0036206edcc298b168c1d3516a141a68327070a41ded064099ddecc5b01ee93ff001cf8073e41bb6073f0d85990b25ae03d98ad6881d34169101a670af0c1c7a07980c99db41c3a07289e801dec06dfcbac72f0075981ab55ec0818207a407b881ba706ded2e04fd3f97c85a01c7606384a81de0006ed4d801c656633e506e901e750728558c4c01e2f075c418e073b001cf506ed0cfc91d8a56801d321673240edcb8804890ba0bb41c25077a41b7c0fa07a941bae06eb01e7307b941ee306ad17d9ebc03695041078f17a04b41d6e074a0182eeb8fd4b05dcc18e0063d06985e41e7d078a45e8007988cecdc81be20618418b1079f01c782ff06ea4037214c107afc1836001e60073bcce41bae0f837006fa0183f06fc94806cc1c76065e4197507be81d3607a801ba906e9c1d2807491ec7fb65d641079b41ebd068f18b97d9ce58ec18ba239078dc1e290639048c6b04a01db9001ced3373c217b07788698b060f41d341b1001bab51e9c1bed381c2507f981b7406aa8a6205f8cbada4b072eb712c12c1d2707c841be57aa6e8101aea06de01b767fd079a51a1ff9bd41cb106de9ddd5d83060ac6067e01cff23617127db8eca5a041df4078c818755eb001ce806e9ccc8a07f8862507a307bfc1ae87fb) (cond (Nat.blt j 33) 0x152201a2b30140098524040070941821001f2a4be01e075a523d37ceb818c1b241b51af141ef57e3061b5fc43d01cf356207cbc1bf413a06fa21f294e8187da53a04193a07a94db8dd96e81cb3fba5109041f3257a06ef405d23aa4d06cd00eda470403b7110106bf86bc19a4204d01e3f101de1075f45edafb4b041bf500dca41048f81f2d3684b200e952597381bfa06bec19a1144c41e3c13972506b9419333670c1df6077ea5d76d2c16f506fc9fd41f2b0136141c83a312f064c4d9418231a406ea5bf41f2a06fc41bf506efd18294ed06c1468069d01ca91ad36c01618a3a1214d588c1e6a136063ec0141bb400406ef400c283200306bc401078000c1d7a0041390031e8002078f40079f88074b442873773ae061f4187506c00edc96041c2f1f0070fc192400db873041d72063bc1a44a80081e7700221acc0081c39002149bc00cdc0bc40101e2a003078ac0081f20001d2236c59412828907acc1bbc07a847061c8186e541f2b066b003f61dc107ca01d3a00fda74041a6e00fdca40418f500fedc70403b6e5014f71240638c1e685ff001cf536640e63010306ed81e7b06af11ec1ead23b0b627e063c8036e9041069a41d38074d19b419b712d66f063941e3400d901ca70728418f0061a82d00073ec1cfa06ee0d8cd2c1dee06e841d6806add8b45acbb4ca0915dbde881ca4 (cond (Nat.blt j 34) 0x4cf81f2907bbc1aa60659003028019ab07bd818c307b901b5ee41d46e81f260a1cc1ac1ba3426061060362071ec28bb078881fb407f67c0677a7072701bef06fb723b50e8133c07c9c1eed06a901962001f819a907bd1507706e841e41dac0789060c1d41a01be507ecae9750ec106e077d49ac36b855089af81f25001dc1e2207c0669c1ef24c1daa07506dfc2871074d06071dc1b41df407ec09a826b751085af41f24001e5e89de7297b52c1481b80079066901eef408074077a44081fad071d018cc01b0a1b41d99908581ca206906fba7d43b040076066841eec341b79777073c02641adac4186d0644e807bf91dcdccc001d419a007bacc1af07bec3b6a06015c1b770a1801f6806c070063069fc1fa000a8211046741fa7141eb700dba5505dcc1de2081ff16ad06836f074d01efa001bd563dba2d41b04e063001f63069e819d2701e6d1b407098006e4428630653b3074981eb26c1e6ca7db53a041c240028c4e000ad332001f02b16ac00a8ecbfd4b04007bebafd4b0400a22ef001f81a330028b2d7b52c1001f8ce4007606a001f0788007806cec007f96cba2a04006a6f9001a93cc006b06ff0006a4a2001a41c20001a01c25001981c3400f845dc0072571001b01cf800ef849c03bd077b803bc22a00eec1e22001b9c98006a37b001a43f0006c5a601a7f901a327001ebf 0x4008307b0030a50030729c00de00207da8006ea81a829c2803e04075d41aae068a81af807dec1ca2078b41d01e01dff07eec1b7407bac192500dba80042749d9c076d0c6e17929db9c1f2e00206bd81d81881aac078ac1b72077f41efb07be419ba065b9f0029019c1b06f89981f2a40707ba01c47a42071fc1c01b41941fa6074072c93c40101d01d8f0a3066b81ef9066181ee70707bc0781bd07ca47a09941fb907edc20ac36506fe81ea17aa070e8195a9403828819ad07be0194507b981bdeec1dc1a41a0307506e941e2807890189e7a906fe723b69681))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
