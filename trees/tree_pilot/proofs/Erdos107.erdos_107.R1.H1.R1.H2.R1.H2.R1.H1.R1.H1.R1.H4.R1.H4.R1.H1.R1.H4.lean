import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,false)],[(2475,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400a800dcb910400f900dba950400f70a400cba910400bd00da9840400a000cb97704007e00cb97504007c00cb9730400ed00ba9770400eb00ba9730400b600e98750400b400a9871040000005f0403b718c100000027c100edb650403c03f2d94100d00ecb650402c0372d84100c00fc9650402803b2594100800dc9650400e000db9650400be78032e59410022000bb6c032e58c1002e42b002ea59c100500ba862040340326184100b0b300b98610402402a618410090af00b97610402002a1d8c100600a8761040101a40261d94100000003c1066009876304010032e554100000023c100cb9530407c0261d5c101d00987550406c0261d4c1001e402e595c1001dc02e59541001d402e594c1001ec031d94010019002ea50c100a00a9842040340261d1c100b00987450400710076542040000003f0402a60c810040098735040000001f040261ccc101f00b96370407402e58d4101b00b963304006100765340407002150cc101a00754350406001950d41016006543304000000ef0402ea48c101400765260404801d9490100d00543270402c0150c9410090054323040000006f0402e584c1004005431504000000df040150c4c10000000bc1007650404018014c4081004004310404000000af04010c408100800621000401801484081004005210004000000bf0401084101 0x11e0cb932190401fe987321904017fcb6321904023ff54321904023de54321904023bc543219040239954321904023775432190402356543219040176161edba60904022c13fedb96090401fdcba9609040138edc65090402261a6cb96509040229fc54309040227ec543090402201a0cb9620904012eedc610904012fedb61090401fa17acb96109040128edc5109040129edb5109040174cb95109040135cb651090401ab0eda9880401a90a985480401f40d765480401f20a765480401a30a984280401ee076542804017f0a983280401ea07653280401e807651080401ed0a931080401eb0a831080401e90b731080401e70a731080401e508731080401e309631080401e107631080401bf0d531080401bd0b531080401bb0a531080401b909531080401b708531080401b507531080401b30b431080401b10a431080401af09431080401ad08431080401ab07431080401a906431080401b00a821080401ae08721080401ac09621080401aa07621080401a80a521080401a609521080401a408521080401a207521080401a0065210804017e0a4210804017c094210804017a0842108040178074210804017605421080401740b321080401720a32108040170083210804016e073210804016c063210804016a0532108040168043210804006100edba50407c03b6e541002a803b2e541) (cond (Nat.blt j 3) 0x40379c954329040377e654329040375c65432904027efedc61904027ffedb6190402b227dedba6190402aefec96190402ac276edc9619040364277edb96190403622e2fcb96190403602e0ecb9619040331cba96190402b62bccb976190402b5cb876190402b3ba87619040266fedc519040264edc9519040265edb95190402b0cb9751904023eedc651904023fedb651904026decb65190403282a8cb965190402a6cb95419040234fedc319040232edc9319040233edb931904027eecb93190402efcba931904027acb973190402ebba97319040226edc6319040227edb63190402f2272cb9631904026b2b09876319040221edb531904026ccb953190402aa987531904022bcb65319040266cb943190402a49874319040225cb6431904023898643190402e3fe543190402e1fc543190402bfec543190402bddc543190402bbcb543190402b9ca543190402b7ba543190402b5c9543190402b3a8543190402b198543190402afc7543190402adb7543190402abf6543190402a9e6543190402a7d6543190402a5c6543190402a396543190401afedb921904026dcba92190401f8cb972190401a6edc62190401a7edb62190401b5ecb62190401b8cba621904026e1eecb9621904023fba962190401eacb952190401abcb652190401e6cb942190402249874219040172edc3219040 (cond (Nat.blt j 4) 0x100fefb2e1da4100fe7b6a1da4100fdfb2a1da4100fd76ea1da4100fcf2ea1da4100fc50dbfa61da4100fbd0d3b661da4100fb50cbb261da4100fad0c37261da4100fa50b8fbb2e61da4100dffb6ea164100debfb71964100deffb6d964100eb3fb25964100ea8dd3b725964101188dd7b6e5964101180f83f2e59641010f8efbb2e59641010bf2ea5964100db7b6ea1241010acdafb6ea4e4100da7b6e9ce41010d0d9fb6e58e41010c8ecbf2e58e41010c0ec3b2e58e41010872ea58e4100e98eb32e5d8e4100e972e1d8e4100e8eea1d8e4100e84f9b261d8e4100e93b2e54e4100e8b2e5d4e4100f83a61d4e4100efb261d4e4100cb3b7194e4100cb7b6d94e4100ceff2d94e4100ce7b2d94e4100fd0dd32e594e4100c97b6e50e4100dc32e5d0e4100fb8dbb2e590e4100d9ceb261d90e4100fbf2e950e4100fb4da32e550e4100faee9d50e4100fa4e9261d50e4100f9ff9950e4100f97f1950e4100f8fb1950e4100f84bff2d950e4100ee8bb7b6e58a4100ee0ce3b2e58a4100ea72ea58a4100cb8cd32e5d8a4100cb6ea1d8a4100b8fb6e54a4100e872ea54a4100cb32e5d4a4100af7b6d94a4100ea0ca32e594a4100e98c9b2e590a4100ddf2ea4ca4100c8b2e5cca4100dceea5cca4100df8bfb2e58ca4100bdccf261d8ca4100af72d94ca4100be32e50ca4100deee950ca41 0x61da4cac1015ca1d24cac1015c21e594a81015ba1e590a81015b21e54ca81015aa1e50ca81016b550dd8ac1016ad50dccac1016b10dd94a810148ae4f186c101482e4b186c1015f93fae5b146c1012fed93146c1013eae4f146c1013e2e4b146c1013dae4f0c6c10159ea56d86c101596a5ad46c1015d550e986c1014ba1d6586c1014b21ce586c1015bd50e586c1014a21d2546c10149a1ce546c1015a550e186c10159d50dd86c1015a10dd946810159909d9468101590c9d94681014fd50d8c6c1014f550d886c101595528c42810158d0a8c4281015a90e884281013c21d6582c1014f5d64c4281014edd24c4281014e5524c4281014ddca4c4281014d50a4c4281014f1ce484281014e90e484281014bd0a0c42810148d50dd82c1014910dd942810148909d942810149d51cc42810149509cc4281014b151c84281014a90dc84281013d550d842c1013f5518c4281013ed498c4281013e5098c42810148151884281013f94d884281013a50c9442c1013c5094c4281013e13950d484281012f8fc7fb6e5a41012f10f3fb2e5a41012e90e8fabb72e5a4100ed7fb2a5a41012a4fa7b6ea5a410129fb2ea5a4101090f97fb6dda4100f8fb6e9da41010a3fb25da4101098ef3b725da4101090ef7b6e5da41010890a3f2e5da410108109bb2e5da4100ff91df2ea5da4100ff4ed7b6e1da41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1db6ec5b0406eab96ec5b0405f8dcae65b0405f9dbae65b0405f4dc9e65b0405f5db9e65b040660cb9e65b0405eedc8e65b0405efdb8e65b0405eddb7e65b040678987e65b0405e9dbe975a040674987d65b0401f9a8dcb5a0401f7a7dcb5a0406a1ba9c65b04062cb97c65b04066a987c65b04067ba97b65b040626cb9e54b0405b7dbe984a040675ba9c64b040673ba9c54b0405feb97c54b04067c5fcb96c54b0405fab9c754a0405f8b9c654a040573a9c654a040667a97b54b040665a9b654a0405eb630876954b04062e879654a04057fdb9e63b04057ddb8e63b0405e3876dc3b04066b754dc3b040669b54c93b040635ba9c63b0405e0b97c63b0405fe987c63b0405bcb95c63b0405bab94c63b04063da54c63b04063b954c63b0405b4b97c53b0405b2b9c653a0405b0b9c643a040633a54b73b0405ffa95b63b0405fda94b63b04062da54b63b04062b854b63b040629754b63b0401b5a4b983a040625854a63b040623754a63b04062154a873a0405ff54a963a0405b8875963b0405b6874963b0405f9854963b0405f7754963b0405b0879653a0405f3549653a0405ac879643a0405ef548653a0405f05ed547653a040566b95c62b040564b94c62b040562b93c62b0405e5543a92b04057e875962b04057c873962b0405bf543962b040578874952b040576873952b04052f574 0x460a87538044a003253714d437d1cca42a594e016b236a47a0f8bad985a07994c8641853961b042a14ca0100bfcd1440fdc9880403f725012803682fc38a0fdba8804cf43f6e9e010fdba3804837f5ff3f963f46f6f132753d4bdba3c62b06e9f18ec16775f92653aeb25ce81732961b0407272f436000fdcb4043f6e62016a03380fd9838043f660a010fdcba804cc4dd57d4fbd8d5194025d84c1241e14c92ca60f18ac1ba8c62b045a2ea318ec162d0a87328042a0c8201982c61b04c9d842815a3001d0bd8cf8db03ee5d2010fb9758046b02a1d520137f0f35f73bfec65319044b9d2594e810a87438040675dcafe9b0407696a9dbaed9b0407676a7dbaec9b040325edfb98a040323dafb98a0406a1dbae98b04067fdbec98a0402fddaeb98a0402afa8dcb7a0406aedbafe6b0406aadc9fe6b040762db9fe6b0407606e0cb9fe6b0406a3dc8fe6b0406b7a87fe6b04066dedbfc6b04072bba9fc6b0406a8eb7fc6b0406aeb97fc6b0406ad87fec6a040730b9fdc6a040676661dbaec6b04072c63fdb9ec6b0406fdba9ec6b04067663bdb8ec6b040678639db7ec6b04067ed97ec6b04067cb97ec6b04067bd87ec6b040678d97eb6b040676a97dc6b040675a87dc6b0406736b8987dc6b040670a97db6b040627edbfc5b0406f2b96fc5b040623edbf65b04066ecb9f65b0405ff) (cond (Nat.blt j 8) 0x6dd318ec1b84c63b050ea58a81343f6dd2010fdb84805c9c2a4ed42e1d520106e4c8f8ba946b067c06353a961a06df694e8101eb0f94de429c1981ecfed9d42fcf841f14c47bc3f6d52013a60a73fe37c2384780604ee0ab0aa0fdcb88043f72d2012ee2a823e6ac720b8c975a06eb25d681178b4c973a04036e15010620633aa3340642e001e90dc4ef41fc280fdc1ccdd48c5bf539c29136054672e90ba875805ab0eb212a58e810fda84804036d3b9381bc1ec1f0fccdc48b4f51dc1df0ddcf95806a45d6a58e81156881adaa821d4ca0122f87a965a042ea1d20100da0ed01d81dcfb81a8db08a0a3c1e8df82a5d52017a222d0ba854805da5dd4dc0a6f24664bc336a3996c10fda728043f6a1e0172a961a061ea58a816a501dccd80eb01881b81bcf98d908803f69520119d89db8da4edca6eb43f1dba5b8d29c9c5cea58a810ba7548043f69ce01da7e65b04076d33a3a60680693b270cf8543a009762304de429426e34a126b13b07700ce0e91a0a46fc00dba8504dbcddc194198ef58f4394ebccec2a5952014320fdc658053e41ecdf583631f54ab0670fdcb580476686626603eeba5c63b06d725ce810700ba540807a5cc86412f20b87328049f4076132e37a40cc9c75290caa5868107936d37b3a529ae56ec025d80c1eda531904700ba534042e94ca010ba3208054c9d82c1 (cond (Nat.blt j 9) 0x5d314cd6ed195dcc372e1201672843b62b045223a8b954a0436a10e01185e50858752961b041a0063ba8b654a043ea10e010a8430804680ff01a0047f47d0fecba80407a936f0fec97805fd0a5de81b1c200ff4376dba8752904be0e52000fefb194864166c26a1ed96c124b3ff002a1cc2013ad009621704bc8d76600fd402e1d4c100ec65306e1f196c10fecb88053ccfdf2df996c11ea7360dcba8804372dd20187b954a06a1ee56c1634743b62b044b007d0620160236344ace01fe90d5e009873005233e6b476876a7720db8738041b002e1cc810b8730805037b4e543d6232e1839652a04186f7342be40d3e800dba840436e9520100ba8730460fdb738043a28edd4a811bf157d44d48ac3725d2010ff743962b0404283bc1d2f0ae1cb1cf1d984d0dfe6521904e1b93c02ea1441206d90ea14a8120b2404247e93b8009861304cb5a8c036e61014b62b2726852961b050b4280d06c5eb0ba8738046c86da8ee14a810ff0dcba38042e836e90e01dbfec8a06eb215281c87e65b046a83721ce0100eb0fe02e83f72ce010bd0ba5214230ad3af0f10763f30ae6c03f7290120be90ea586815bf17f17bbac954a042e90ca010ba4308058c0e81c914aa58681b3ca52a0403a33ef2c2c42c90a5aa44c4fec294e9c1b91fc1bd59c3a4fac298ec528d3e4d0fdcb7804d6e06be6ba6b8266 0x4186d7654bd0dcb838058b8029d80c112f1a24736ed1712ab0b200ba544044c1d80183a3b412316d13b0f87548050e1d4a814ec4ee0a40660760018e62bf00a954205bf1bf819256029c0260c8c14b562d7210095213057981f836ea1e010ee1e2832961b0566ee87a954a044e90941837060c52a610ea4ac100874360429a0e9d4a81ba7c65b0436e9ce010dba7480402a5cc01743a62b041b917929e9cf18ac1d8eca7a05183dba2a0430f2bac654a043e91ac188180000a94300509d0e584281ba2c61b05c00f6e883a962a057dcfadbb56b418712290ec97480436e55201743961b05ba01b4a93f19486416b12e30db654804af81a4361d0e011f522f0feda88043fb60e01da9ec6b060f6a4a810da943805ac10a00006521305aeb2e10c641008432204db1e063bc02e1510100652150403fb1941fec62190450aeb83c62b040210c0812640db8308040fec651904726f42d677fec610907b27d96c1952c61b0469953404a106f1e706246e32952810654ae3195281269673488bca00ba83204372a0e010fdb838051e36ffb2a810018690704700716c182e0c9754805cec284eb4e9dee5f850ed7074739651a058174008754604b43b4775390650dba8380436ea1201061fa10e586c10db843806e325d281b8c954a041cc21d0c20142857b254864123983a952a04042b37b7ab7b507a)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10bb07f0149499c7b0773700193363223347856223e094909b07acc89cd80064c9723247756123d12e32f6314f95351b90fa066b4186776b46f085dc7a85bdcd5ccc5e0bd5b0720628c187f3fd13926d1680bf00192f064c5623147656023c12d32eba8c65b072ea0ca414f65321b60f7066a818647681664727e816846c7ac4a6101bc18a606280590fe85b04d81f05d49a9cc9cc325f996c12f10bb0dc97380438c016e4f3065bd500a8730049b81c44f81c0bb90e9d4281170167001927064a554f052c22946e1b00f106690183e762066cc5811b1f887d8c066a0d214e0b234063b95b15811884cc9420362bac983a053e402a1c8812350dba3280436e9ca014b04287a400a4322041a50e9d468100312c0a965280419614f20bb015ad5941cc18a10ba0018ff063f418eb5382c19a91364627b81ec008532204197d0065425053914807f51886903941978060c9cd94b0032ea14122743510a77d561009651704a4a613320c6e8229061b2e1f152c13e51210048ccc837260e012262f543f437510a07b1944241014b818e17a263e63c6383fe4ac061d84b436e60e011ac06490032594c17746725f200ec655051f5ee4196f6bf7a5fec51090418262fc832951b043b5ca42a590e010618018bb190c6413b90a80f54fdb87c64b047ec04b90e02e5062f018e806c7255eb4ef2070a607e 0x1061cc00b05ba068d612594e812622b6532610b053e01e9f887e01920074320804181daf2e1486410db8748042a1482011a16f2527610a042a1d4a010019a25bb06b4905b12a24bf4e73b92ad0764308052e82d0e9aea3192c10a94308045ac4ec19bb2cab402a1d08166b5e30074313053903911992e018ba2a1132e90c64107a0fdba48043804985bdbd019c69419605b00a4016cc6667463062dd6fc6dc737716e0a5439652a04c9d442810a432080405af0db9848056e819ff1ba23f1b22a1bac984a04dc40063d1590a91781ad86e16984fc6ec4beeb66128101a119c02063c9ab9589ad12a06d88a46e5dd02a4cc800c1960065b098c4a836ea16010ae7680c0067ac1b418a37a700196b595c019f766c0098653040219518108643080588c1f4dbd20688c014c84410629818a20628018e066214700a9750047bc36e9d6014accba76190400096540050c52cddf400a954080402a550010a216d121ba5c62b0420b61716a97791f84ff018e802a5d0010db9748042918ab2e9d4a41061bc29d4420176c0e106480716bec97519040064e41979094f02e44b5dc9dc0cc82b1a888e51d81e51f81e818b01e00f91210a207d0a007e00193853b4ff06423847547d1bf120066cc186d418dc4b0cc4606d00ca970040325d5410c8a43c019760f807a0767730f707b0629c2af6ffb268107b) (cond (Nat.blt j 13) 0x45c470bf177060a9bd85d4192c064e0021d4901060e45c61f6d968136601d37317a069e460ab006542105be02cc5b1bd8dc06c4dd8036ea0015f95bd060cc18351681b83ef7fd16d42f16e42b3631701720da9748045cf25d0ca4157916d06084dec5c45bc062c067cd836e120066a0e88dc98883e082f31335380659019602fe1419e9061c1b918f92f12f87f419303c7e81832da8ec6b047b9fe45a50ac6f05a8c806f8cfdd0e582c15a64930b5374a3d972a05ffc0628067bcbbd4d0be8db8da977ea6857e006690df82a58420106a9418754b9287947d47a9fd4a99db54d4bf001d0c0810f4061c818703aa3a232a34e80c88b30062544dacd9d47e75c3c4032e15417bc16d00ba85705bed7e43dc197f379061ddccc22a25a17f11b60bb640061a9da1ba1b069d94c019280095215043e401d840012f5064e019345264b800741060436a1ce011bc1ec0074300043ac18690619ce84de4c84437787db54a04be03b61ce0101b801a3e063d9fe83fb662010feda380765bb16c1a3d962a0405f5069982941b0384032ea0c10ad6818687246fe6fc00db982047c819836e6160100dc98605ecc372152010db854804032a15c1cb8531905e9c2dc710682ea3152c100a854605dfc28c3840183209a495206dfaa10e58ac10019bf72e0618818760002a10c01843951b042066f1cac183f (cond (Nat.blt j 14) 0x15b9061bc18730638dc94182100a9644053e02a50ca01701aba0b843280491ec0b843413a07420da41f0ab96b8ac03690ca012ef1a046342933b1a787a964a0421d0ca011bc12abac974a058b8f804e06fc4c76bb252811f0943c61b04006ae018297c19b1062e540a843280402a19101068f018675ad7f54ed0af131084320804186800a9654041ab266106ba018eb7a10b6066fc2a54ca0126917c7f8cba531904032e95412bf00db95404af436d4ca0100a753304029d4c41b5ca73a043c0032e9dc10f0cb75319055e4036dd4010db754804ae40365d4c100db97604057c7e43052ae107a82ea0ca01066be0ea58681770001a2c0084313048065e818a2060c01832069fc010c844163912fcba8319043e86a8cb8308ca47949b95b8cd09c02d0ff02e0066106ac818b576b0a02600702f60608c1d41cc066006ac4e98e8836e10a010b206e842961b041820062c81c01f41c8bcc063d06ab81a4e8cdfcdf42c01b1ffc1bc41e0079062c5db41d8025944812ed2bb0065311055c418297b7060eca841cc6f58c449c1bc4941e81edf941f5dbc7f959ccb4006637a3c2d06edc8021742b9060e95c00068806881aa1382cca7210bc6230653791ba83a972a044f8df8a37a7682ff5642a6203610c2010818253f73f913f0e21be1740019fd2fd5622a46fc3780ec6548050d46f00361d101 0x10db6538048ed0b08e404391e92691671aa5fb25cc64100183506a84bb068c18331a04371a8267001abb06506091ab1d6ea27606bcc9dc1f5af82e01a2a06213f0073211048c18221cba72190402a5c9813b85fd00a754004b8c1b6133e5019340ae4b01fc594ca586c12cb981c81a7b0dba428050aa5468142a751a041826751960b06eb254e811ac00a932004ca944281329610a06e97186c1064d8006ab1667d6af7f54c888a1f31f139aec99c1ae426806e3ac5f13330a9067ec7bac653a0437194e0197c653a046902a5cca0132a751a04eb88064c0006a99067721ad4036ea0817ee307edaa0e957a8cb12805a59b87fd0801b2f753961b0402a5d0811ea1e80a75328048f41aba23e06437500a974405807e067c0db43e45d05b48b65d7186c1785f9d640069fdae097e81848d6e9798186237f5e467007c067b802a1d1013a93a200a873405d5b63763a200a8322048e04945dc4a0dd0fdd9dc69c37261201478001a7811f8cac56f56ddb959ad9f42a5d0e01501ab34b223506281947200a8544046e45a46dc06b0074067981b8c32f7f672a6bc0e95be06b9419f82af123842951b04196b0eb071060ac2a58ca0118954872e1b42c02ea11c10e22c3e41861060d4d431a8db94a076bae52810eda878040063850c9946c147a1a1000190c88121c987001a6c069066ed9bc1ae2))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x106a901aa2620a83b62b060e590a81434fec642904400974300419da53a5f4839742a041a7367901da0d9ccd81834973c52b04450a43c76b23587dc64a07b7f2e28116b01be0ca859c3b6a0e0100da83206a1ed52c1edfcbaa04a88a8363b25e8101b2f6bb262812fb1666a7a3db92a058c8073b6ef22f262065bd9b42d10cad46c1356f0372d0e0100cb641055d819f0423a8b643a0490da832804025cc881a8db97a0418a801ccc89cd439651a04c8c36e50e010699c196706594ca5946810a94f80db932804b915b7b1bd52c101b84733006df9f85ce5bc51bc1a2706a8d0816ac19e514019485c12ab5ea06c068918f9ca594681068fe8ee5ca8101af41b7a46b3fc735060cc1ab7063dc32ef061a4186b1fb27b06ad4aeaa2d94e816b22bd3f4069b1c901d47e0aacbe4aecb8dad8006bb81b766f10eb068f41e1afc18377393ee30196524193f432961b054981d53d13d802a50c8126a3fa3296fb2390683bf1819436e5ce01636466061907d89d81ab00054103046d86f821d04201ec9741904006b9cf9d0c9d86c1064f53fc021d0d01066d8ef89f421cc82016a7065e47bc523c26043123e001ae306d060b01b6d0e0068c85edb98f8d8a0da8aadad01a859d8a88e43bc195bc89f9f3b606bec9fc2949060f01aa82f32061a7061c1c0075320045af194c8641065d87b3f1944241 0x106ae01ae87302a5066e8bc819aa0eb654804bc803fad9414e6fe65109046e46eb65f996c11a801d8c1b62070804062a428cbac1931065f42a4dd4187b23a0d986ea1cca41666066b819b206ad018745ae62c61cd9701d841b3d7ad06d801879061ec29da06cc4d881b3706ff8032595c106298280ba0192e2a03ab1ba6c1964065e8dc81bfb37a4c18f2061c9ee8795ae9af81ab21ac06b881ae0299881b01aba0f7068f8700c52150403150541983c51b055ec189ce590a81642c51b04073a063b1ad0280db0198d906846a41a347b427d067f14a92a86b421ac4a2062522274067c001aa87dc54a053f8193601e8c186906f9c1a7f0668c1aa97b106c9cce01b2d1b14782e30704f10862bd0610620642e501cd81a3a368b52c51b065cf146c1a83b52b05c00186406f881a7a065f818e4068b1eb09d419f4a96dc5b043b6a5e0174690af869a0f658a810018662253f957a739652a04437146d065ec1a75721060d5d254c2810a8740804046b2fd008743004189c8cc8c197b326001a01b6f064e0196206e06f8c1be54670818ba2662e63f35745f20726fe32907307806ae018a273c1ff0710744342f101c9ddcc1b232690649d59419c99c032d95c1064a81b0ce01a206a006fd01bf2ec65209041bb5069b419717de85dfcc98af9de49a3fb14864100cb62304032d44c163e501aa6) (cond (Nat.blt j 18) 0x10e8068e9ef04b82e5d520101ea81ba906e99fd81c600f03bc0dcba78041a829019e3063bc19ad069e43a488ccc42881b793aa5801d0c8c106cb01a2c0fb501b6a24506ab03e0677e07900da974042d09fcb5109069ced46c1001a285e266e672064d85a407ef06c9ce0ec0689d78498a610c864106a992e4b0bb37c37f31fd059cdb436d90e010716bf0649407ec0e91fa1f4141aa20da73280429cc8201da7ec6b05dccca81a630b66f14b4001b20068816ea9ed94e81141a751600d96438059a29ed90e81069f5ce5906813636b61ee2bb001929068fd985db439c013a461064a007a75b1104c0006dc1f802e81b41b6437506cf02d0ad0efc7b81bc1978070bd2342f4eb8187a7a606af019e01019266ee6f206bd81af40c36a5ce0112e5af065d5606368be4a2ff53352d07d07e0a0321001b3a5b8530201a3c52807f1e601dc5ef42c48c0f0ba061dc1ab9066f47d41a94a4906ee019a1525173070b81b2d1717a306ce47ac19ab0b73a35bd214c4dacdb85feb65290419e206b80187e0a9753804365d4e0152c52a068e07881ec07b977f2ad1e76a33aa06bbc19f16eb5a9063effad946411270d97438054bd49c1a351bf07801ed82a88a42cc187006ac819b61ee0635220feb9880418e72a90098731047881baf065e019a206cb92986dd2a43f90899912e1b899f82d8d9c18f2 (cond (Nat.blt j 19) 0x1973c62b043e50cc3b036dcc201068b81a2c7ae23f5f25e47e23f906ad0ee1cc84844a44a04c49b54d94e578909c9a44809a8006fcdfdc1863072ac4f51981b9e3c1b77a3b652a048cc192a2e506de10a1c06ec81974063f0182a060a01826064b9891db81b3e3f72703362b527137e0098751052bc365d5201839752a041a3f2775311c46e7241b3fa8b754a04fc4fb047bc5b212e06ab98c9d4b186c1001a343a95ae5a606ae89903f403ee3e97e97b97a75af060af2dd4864106aa87c1ca1fd83fc98c006fa5462f0dc654804fa44a01a303eb3e60ef7a4b75c62b050dd84281060987b01aa67f272423f0fb01fa44bcfec180f069cd8ac30659dfe6e5cc86411361240eb001be606f8df9c4b4372e9201ba4321905c069bd8a402a50d8106b80fd8b3e100a8436049068fc1a691ed32407280236b12c066c42d8006f841bf506fcdf881a6a601ae0323069b18b9d801a70064e0197c4f542c4ee130432861b0402e5cc01254842e5d0e013bd0dcb73805fd9d0a586c153b38eb503a132683b742a053d1ec84f81e115bc001bba06edc032d94c12fb007432105206cf5bb41a635fb6253b60b874380449d3e4021d0881438742a0436a10a010fa84280402a10d017eb0087322044894914c01ab006aa036e0ca017a7b7c654a060e5946810db743804019440c1069069b56b43d20edd4681 0x106e891d109918ccc11a40070c01c2d060c529835bf064c419a71774a006906ec5b1740a807870dc918c193b62906df41a6747767d42e3e95a743206f8418791ea42042d4304685727f9ec97219040070b81c2b060bc187b641ce317547e0a607606706ebda26c0658cbf81bb1461075370073b01be147a36f3b7326178501c65067f41a33441a7b72d4734690c4881c21481a73069941a63069d4032e1d4106fa15898a17e84b90bcfb84dd6804f90e15bdf909d5fe01aea76813f2a35f813627f2a000182d061e41c2947817343f0a40733c1a7972b4675cc911c41ce147c07406506eb5826a06584bf0ed41c63068c41bb3065a516f506efd21762a706ebc1881a630698589d7e50b8fb481391664203b90609c1a7d0c4e823e612b544b44d805e610006bd44d6a77196813ff009f4edf67b1968183d952a040069c95909d5c898d90d61f71968113527700d8732044b03fb5ce01278a3d752a068f718a81d7ec65a04ee4006ff81bfb7ff072f01cb316546e0760665c1b7f288f019332ee3a7067b491682f643106536006d9de84192766b0f20f56e90f47f3001bfd061a81bfa7fe06fc01cb216446d075065581b7e248ec19322ed3a6070d01a2206e90193a2036e5d6016e5072e819eb06ebc372552011652f300db97404ced1981b7d42d06133c0699c1a3f06985be50fd4bedcf18ac1))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4cd43f26120133300fec9706146582c1131062e59cdaad0ee146810db43280400728c1ca5061c8fe98801cb5446e0372e9601069e402ea544100a9546048e46a90b419e5074b0187f5a27e70e51ff0698d2851a09890f802e610014650e6a7b954a0429d0ca013237ba06cf92d9f889d41afa0043216041bf50a64a52e947a521428751a047a07b292e54e81326110a0ca1842812f30b8b8c653a040b83c61b06e17186c10b4328510a040061881c3e071d41c731a84744b1073d82e42a42a01e81be206d27f065d8cc41b14070f019b806588183e5f05754ac06ea1d81ee9ee01aa80b806cb9243b44e06180fe8feca4a246aa87b62b04187906e94afc443c4a73ae183aa10e01a8ecb7a040060f81bac060e2e1718ac143c434435011f8ea421d4820163b435529610a057e8187606bd8abc5100070d41c6c060e55b02801915dcaa1cd41ba947b4a547f4a763963747346846d430daecb8a055e50c0ab51b90dd8a3db72a051a9ffc1badcb186c106bc80070c41835147070bc193506dec1a7b17b4670ac07b733073a52901f01b41bb5060272065a4c910d820c1e11a11c11ad1a55d80070c018340719de1819aa5677ac0aa17a4a30ab07b06c06ed1f064d01b7a17546647442a001c32070bc1c66060cc1be31794a206b06ecc3a3b952a05c1019a85657aa0a8064c82a41e5d37357072e 0x7b7f2de810ed754804006388192e441941832068e0cf41af052d068e81ba2075e82848a01c81aea0748d24d4066b8ec81afc07495eb9506aa81c6c620061247bc1a302a5a8db65a042a150a01549632a041b3d101ab536b36a2eb5e01e785db63a043b61520100da83b61d2014ea1e300192674182a068c095f8641d7706aa81ae43353c8801a344bb068b01b7a073f5e981e565031ea3836a1d20136406abcd94006490ccc1c620feda48043fb69e01a7db95a0499e614c864133fa4d853a04dc00062c95060881a280711f806206ae81cf300ba65104029951810a64328040190c4c1069d81826776068b02c80062b418f9401ab77fd0688cca00326154106ae87c81a264ad067f81a24701ab44be124075a46f36bb256810da8548055b2ea14c6410d853280763b256810fed848043fb61e0100da84204036a1c8187db95a041a245387faba75319042c0369d52012a0dafcb7a040072c53cc187e07385d1e4381aa63d02681b9069c944b00f60b94264774819f4062b89c535b146d3354277f645fb002e5d0814744b0151f81c2d062dc18e552256f188d9fa4ce97ccce44e52b99fd0add4681cbe984a04372d0a01001cac061e41caa421067bd38dfbc1b65606fc3c4d38cc1f9d6b1fc52ad1c89b11a189c1b27072f0906a84a2c98c6d02d10dd0c48062c53f95ae92e1ce816a87e4) (cond (Nat.blt j 23) 0x13204ee00192e060075901b320ed27456006b8019aa070a018a852f2fc066888e836a1ca010ab060f42a41b21d8ec94a049943c51b05bed1b80064a83a5c067f1dd01d90ca0106c8419f5074fc9bd4ec1be906a8c18653b452a26e00cb65104606ae81c22062891acbd9be1bd8dfa1f6d928100d9644042883650ca01d8eb94a041af8001923076a89a41a7d52406f8c3894d4025945015ff7ec76e4e0eda9619041c253702ef6b706a8d9858ecd80365cca0106b8804ee3a706efce90ea8ea40063f8196a3bd076ed006bb01d340bd072a0fa49914c0bcceec254c82013a90043202053af2610c641ba8431904e8bb690c641cb53219041aee069c82a10820137c06ef4036a10014f7849652a041c01a6706d9c895d069dd3f6a1ed4ec1532761b0421d442011498a125d4e81069ec7fc8eb25cc86410018ef0ae071e48d41fc1af7521074c81d307c18018419bb06206adc1c8efc1af97bb060fc1b2906ebc1a69069953c01a617876fd3ed393dc8a040d875480501fc06db0247b06906206b37924b8c0063b42b01c7707023307d06bd41d2e75e7c1801ab5713fcc4f5087542804e06da85901ae4a87b64b04ae6e9d0c641066d8ee81b24009754205bdc1839068fc8883bcbac1a6106ea41da1074b1ed41da61f6068dc3b6a12010eda74806a12d8ec148aecdc49e0b99d76d8e81 (cond (Nat.blt j 24) 0x41ca02f1729510a0488d381dac0065f02b81db206e801e3906da8b896b81c740d953280418a90095322041b6c2b8206a55dcceea36d528106ebc1bb306db41b6577317200b7533055e425d4ca0162d7a557f0db9728042a1c82010649dca50c281062b0193e5330019bf432078c02941b612c4c802a6104136507c33c56106d981c320db9428069f6e528112506d9840097422042a1d0a01068e0a9c0749532a0509d8428146206ba40066d90a41e2707c06ce04a4707188d861254ca81009653304cf8233b1b4537074801a000659c19b3078901c3f06ce41e5706cd402614cc1667061d0ab15e05d558c1b7c622695b97f0025d4cc136552f073fc00659019b0067423673123076068d9eb9c06cf1406dc8aa86f0198cdc7320a8db64a076a3952c1065f97f81b3e00a8746041b77db6fe5b069ed952810019aa0fd3fd0610603310d84328053c8edcec59b01bca8c9d1440253e065c5cdd0d01b734e67a932b00193c4c1b81d722a256e16b00cb751043e8a3293f2062d5392a2e5d28106be8227f4c1c224f86f01676cac8fd80064e41d350f80738c9fc5d0ab3d94c86413e3766ec7f65b04591bb53d8032d84c1743c61b0690ed86c1daec74a04bfc0064c8197e1419002e6150106cfc03615101075981b34075a03bc9d9589df08f01db706d901b6a102b8eed3c018600ac1763b19681 0x41bf730e47c0ef17c3235ef079e802e594415b95673af73c46610028c0678cef41e780ed06ea4c841d77067b4eecba01ca5101cb33b206506eb6a76d96817e873afc65319040066e01a24076d0bf872419ea2e50728819e03ba079d41d743b84771770ea06aa818220b006ec01dee075897a8384656d3ad3ab34decbbc3b8394e981cbc064c9006de2a76dd2813a1107f9f94bf19c50e5d4681461774b75c61b041c710019b40cbe97981bee06d816c5dc81c7c66e36006cf91c00172074f50ec38d0e1f850f4c9800e406f90192a00b9756041b2f0019fc42a42446f16f074e819c3e83ed4f5514e8d0e02c90d51b50f10ea936e4e8106e94c881c290c1d752a5669749320a05ef12940066b419f916c074dd1b10d50c90dcc80bcd6fc1b2f2e60bb7bb0bd0019ac16b0be069f9fd82901ba4069e01de206ec0bc96f81e691bb36d501a81ba0062f0dd80250c88100a954404dccba050e02e376a6fc378066f81d72064932dd0c6415aa567561a8db74a041830fe6531905e9c0067c819a61652ec5b80ad37b0b807606ed0d881dbc074c02bc7f81d6c0660ea872805163fa74b53b0401d0c8816ba32f0ce06d8c18297b107297b14c82412f522877000b9c1933062e41b3d06385688342c729610a04186a063a01b32071901c7a00197f13e074a4b947dc1c3f53e070f418eda8ec65a0418e4))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x13bb069a94845e178654f186c1001e33078853501a204402e988c16e707ad610e98ac1a43b62b059fc192f579ec65329048dc1a205765745ea43a752a041a3d063ddce40078841dfb3419fa38b7a806be81b7000ba653041e3e00b86530418ea063a292d94e814a16f406385d2994e8184a653a041ce1230067e55bd78d2b81a3773372c063c41961075959842075fc192b63d5fc4f901e881972096c81ba04f3077b01a3c3ad015acdf0e8148401c1abe00606afc0201d28007074a40181d2a005074ac0101d2c00307ac00081eb10019e963e32f2245fb1a8075cc3ec60778c1b3f0698419f977706dc5f8402e5d5010097513041bfd060cced51f81961570064d41b750ae3ba5b6438751a057b9bf5bca92e5ce814a24a15232a17f573b37e0019e40778131a30f606ad8182e0bc06ef01dfa06fa01ea106ec8ca97d95287a12ec280522b1020eb5e13b906fe1ec1eb8bc41b0e9c3e97b0ec99e95b51bc1ca4001a2f076fc1de20c422a252512898b81ea00f506ec4688ca4ed96c81e7b00c9613041ca206ce81b3006cb8bbc1cac0fb24becee5c811b46f91b849c1bb80019e1068b41dbd088a1280680c9d7cc1e68116f8ed00067801a2c192dcf451fc3c81df606f905fcc997c81e7d06fe8406ec81cb80cecd508eb8bb0182c3a3068e8bb40064e5bfc1b71011991a118c0066f41a29 0x185dba3a058c1e014f4e001ea20a30a006dbdff41e69076d41cb5070077e41af5064cc1d75781a7f06f942acb77b070cc1981841e67006532305c909064d951d8ca810dc975804456b0fdba5805dc41b3b06ab4295082010fd7a1068b819b8001f41a7906bbc1ab1ec9743904efc1802e5d0a01068ac192d4c007a07706bb01d6c7f4ba4c63b05c064a41a7506eecaec5e9e8cfd41aa7068f5dac21d08201563146433001e64077076241e3d06ba41d69070a402e98cc17f0069c81bb83e14fb25006a918c149e129d4e81063ec42b73be3f16a0075bdcbc1c25613078e5581d258ca816a3ec9753904007207106ed01a6e07880376a1057ec06b902075801a2206881da0a530406800079c01c41c01a6d077fe12a5ce81cba743904029d088106ec1db5fa32e9cc64184a732a04029cc881076bd595509d86c127a0854208043ac19bbba3c61b041cf05f3078b14cd9dceac0079981993b01ab90097633041ba87657e006989dc1cb402a1d50113f42873218197f063bdda0a670007632205cf3b18c86413661318ec1074f2eb26168172d001ab2074c9ee81d2e067b9cd82a15020106fbffb18c641063c01e225290dc9858041a71001e3b06ab818f006890036e90811714e00dba408041b7c7397b4068d818e473d66500a540205cc5ac951d84281a5b973a041a31074c43694ca01) (cond (Nat.blt j 28) 0x16e87ba6335677b86310609d6fc029d4d01465076e97981a267e37ef7e4003b83ac3a0197b07bd01979077adedc30639c1ef642247676e7ab74a961a042a1db87f97918c01c96e9f802c1edc1db82207b506890f996f1fb5f85f88006ae5db1db41b2306085ed818b77b4001ee707ad439c1ab40e5729063801bb4061881eae077e81cfa0b5078f81b3a076e81c7a073070a9f9c1ae469dfd1cdd9819740a607000ba54004372d5201401f37065e8196e1e00637f806be8806cd81abc076d01ee107afc1a2007ad5fa5ff8e7be06bd81ae0060a29325ce8100fec9505fc9cf7f98c86410feca4804372952017a5ca5e63b04007af9fc41af37be07cc06e4196b00ba75405de82e950a017a1069bc1a6b72f768281dbb076d42e9c82012a16a58e817b377606ad7b25c8241badc98a041f61525cac173f002d01aa37c02ea10016792f87277e006aeae1f18ec107ab81ae3725076959bdfd5cea586817e606aa81b785a67640ba732805d6a586817aa328751a06e325ce812ec002b41e7c0af0629c1b7b060a41e75077841ce107c078941b21076841c61681b6307b90193f06fc41a7f06a84d3159c19375f3008754005bfc21d502011ae1ac00dba74057c81ab047a74a953a053d4fd5cb51cd09c1da9069bd474a632a041a1d92e1718ec1b75c63b05acda9363b2de81566067dc6dd52584281 (cond (Nat.blt j 29) 0x419b7141e7753222d081e3717d063ecaed285ee5cac6d8183a06b9c1a71001f35060d48c0352a16d8ec14b1078cc006084984182006be0006dac1aff13007be41ba5078941ce50dcb8580419b200b98520418ab0f46b506bec1bfd0798c1d631240fe07a9c1c7306cb4ce04e418292ad066bdcbe92d8ca81a4b732a041b4196900e65350692e4ca81063c4ac51de92d4ca81201e2c078a81e26066eaa16e4ec10ed26e2e00eda5480697718e81101867a87b63b041df8464b73c61b051e41daf001830060a41ab406980012506ddc19b5061fc1b210719dfc5fc8214c8201a8b975a051d51fdab9e96d4f186c16f6063d88d801211200fe06fb4187b07b9c1e33074cc3b81e7706bf41eaf06dcc19b1077cc1ae90718c18f9681f2a066bc1e217ed65706bcd56bb72b7f384a953a042c42b15e8186446a009531305fdd98dbe85941d4c8201263072a01b1991be83841aec0a6469241dee157e21f6e8e8100a53220499138363b29681726065a400fa06db019aa061d01c3c1028dd2a4ca81291ac0294c4c16a30b1003d41bab07cb03061c41c39069a4a0b06a2003d83cc3d03d41baa07cac1f918402a5088106d9c19a506af41c37068bc029cc4c10d87328061f6e9681d87e65b04ae5eac8e1d294ca8184dba3a041e02a10a584281075d8007bd81ded7b9063a41a2507be01afb5f15bd56f 0x106db85e8186a06f901a22ecb8419041b7700ecb850402e1d00100ba87104c2e376d06aa01e3a06bfb2df98ec11252632018b5062c418af0dc874805eed3c6df724e81566ec93219041eaa781cf00819f87a9079a8183506c1ee0002e1d5010630b8540804007d941c32063801f2c079e01d7813307af01bb81213029019f40e67b7001f6406cc45881c31062fc1f2b079dc1d7713813207aec1ca706d841f7606536c16d060f419e96a406edc1e37073dcb8419e376306191ba44a0e2c19f323f181e63442f42067dc49d6bc1801b69771001f6316406cc058418be6e8072981b6036b16c060f019e86a307ca81bb6078d81cf62e0067881ef2067d03fc186307dac1dfc7ea101b680b8742804ae01a7d06bcc39838c3e82841ea3065fe92e0ca81001f3e16116006ecc1e33062ec491eb819f10728dddd6ecdf54ec2b450e406b9c62e96ec001f3d13f13d06ec81e32062e848deb41ca277606cf12f001d4c4c1741a79060b0ad0182b0085313041b62077d8de94e1521cca812e50e06e8428610a04013b1380709c18b507c841e6d075b44a01eb106eb419eb06cdc1c7d078ec2e5d4e011a007d8418fe06098afa92e14e814a30648deed6cdcd0013813706c901b70135062c9af01c2407bf81e6a075a84ac4941eae071e81b3433f160060c01baa078a81cea73623f067a1bec700b9842047)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41fec079bc02195081061941eae07ab05b0fc01b7206df81a3c1372a9062e04ec193a4f22f1062801e801ad06f95fb81b791aa1a007dcc1bff079fc1d3f068f41ba9073bc1fbe0ad3b4329068ac1a5de81f2906f84307ed01f45c402e5d48107b063b8706ec81a8c841ae6079e01b3c06012f067006a86a01b7707ef05f82ac19dde01c77064941f7107af41dbd17807c841ced06e9cec86cc18a306ff41e7d074f5ea4ac8fbc1a3d65db88068e4025d4c41075070b0a8212dcca81085942905ac006dd01f6e06fe81e7a074e81cea0a1079e3b2dcc6410dcb7580418e400b975004ba14841c41ea30069068c1b70073985dc1c70063f81f6a07ad81db617107be81fb50a40607717670c1bf6079d81d367a22ab3e8a74b63b04ea8406095ddc01a14ec061b612e54e810659c006db06805f41ea006fc81a3000dcb84054762071ac18f907d941eb1076c45b01ef5073841b7b1a7061dc1e71074c4acc7f818a206ae41e6d06cbc2d09d612d8ca81142f079321f98ec10658f6bfb228132015398197284b532a046001b6606ec9eec1cbc73d06457507ae81ef60719818f407d801eac076b059c1ef00638018bcdafcb8a043f69d201a7dc93a04196d3bb2d4c64184b932a041a802e54d81060fc1938005cc5d85c01b3f7b407bbc1ba70a84108041c3e063b01f3807a901da413f07ba01cb4 0x101ea43faa12010ba06ff3a9ff1ac13324e6d8ea75a04ccc01ea07a84c841975064dc18ff17c2fb2f02faa8db75a0418b7007a41c211e807fe9967463f072ec1efd078858e41f3f528071fc1ee923f063d07f419e700b9755057cc1da25ab26c5aa1fb07cb0af9d8c1934078a15d5d84006ffc1fb21e71e60a0c81a7747407fe1767263d62e3b76aa069ece07b9c18f21fb07ea41fa120bb8700a874004be92a0407cf149499c507680bb2a36e56814e1062cb2614c641001bfb1e21e307fd1366e6397f3073d41dfb73706e8c1d7d4a4001ee2263560075f0be80453981bef7b532a2e62e04ba0659cca001e006fe01bac1bf07fc5066b63607b807d018eb069c189c1f607be77a060f81d28072c0193c064b8fc018ac63007c901f364ff84a532a0418610e853280568ba3ee968187eba5a043fa1d201001bf206e986e42825299f459cea81a6e4ef621069b01feb665630301f3a069a1106390ae44b81a344bf2fd19ee1dd01838074881caa3ea53662a07bf81eb807cc05e3f18c8641064fcba6176e4e812e7077f8192484a932a05cc01d6173206ccc36a55201006d028200698c18bf07eb802ea1d412bb0a0a75b63b04183207ac4c8369ff1ac11e6001fa41b107f886981f77071f41c2306eb4192b07b8c1ea3069841de30758c6900194c5c117d07c984071e018bb074a1ae803194d41) (cond (Nat.blt j 33) 0x4183206681eb5ebe136a4e810da9428041dbc06ec80071a428ed0a16780a1f01ae307ee425fd157fc1a1a33e008c01ce62a60075322041a2d0a97428056981bbe076e8022c06fe41fb55f90ef5fb076e56008542205190ccc6f4182a070b800718c8b88ad9c8287606af4507cac1f2907c9c1bef06ae41aa507baccb02a550a013370d8542804606af41da90653383f9065d41cbf7a2380226228071808ac89c8901e19bc287306ae82150420106adc1aa30a0e1ac99f41cb10790a0e8f1b01bf061073e41f3b078fd9dc1f7d7c1cab381f2507c84a07af419b1062b4d06aa50754c32b07b1950641fc65419041f68079a019a4065d8377d00eda8404196f333332008841cf407cd81e3a67207de01faaa84dc3b058064dc02a150011e2062b81baea5db73a041dab289007f87f41cf007cc81e3666e07dd01cb40a1a435a63612f4064ea1258ca81066846ec006fa07e028671620e87fa06ff989c18a27770076540041ce3007e07e81c321f71f906f98286506aa868d407e981a760a942080510670a0a81a5a919bc1ceb07cb41e3166907dbd4e01bf70758c1fa166006aac6c41ca30a0b01f79064917942ec8b41979065f579c1da5065ad1f71d508641065a01f3c849732a072dcc8641a4db73a06136dce812b6badd681064bc6f8cd8c9d4e9d8681a8eb75a0431a2a84b73b041bf27ee (cond (Nat.blt j 34) 0x41fe90075402041b76564001cb90f1691c418b80a0841fe907d841d6700c6545041d680a1802862601e3407dd01c38074810642c31b041c3b2372220754208041d600db875804b00ba877041cfa074f036a1d6010a87508055d9d65082810eda758041eb82f5a5db94a0429d082010feda58041eb7077dfb7f2628106ac8e980070fc9b81871724073ae16a59281009b01c3d078941f650e12e84610a9642805d6590a8106d9c20739cb9c186d073b400be0a1fc01d48081729540a041d2a0709836e54a0100965220404428e907efc1eb3081f3b401dfb00283f26826726b07281000b7637042ddab9bc9ab41fef074e41ce10719c1c65073f41f7b07cec1e7f077ec1df96b706be497be07ef4184a06307ac41c819eb06b4eb07eacd307fc2071a43009981cfc656f81bf6077c804623320d97428041df206fd002620a0ac1c7b2c02d94d815290a1cc2c9bb5ae1aa5aa0196d0065313043b3f2d4c641077d81df4077c81af20db652805ed803194941075d01fb457d0063211041ea71fa06107e87195086411f40c19e0353803f803fb2d010779d6ccca01c3d438008e81aea0aa42a6fd06bb879ccec5661001c7123723923b070948e0286c0a1a82a5b91abc28a406ad41ae948010c8001c65320904d065889ac19b71c1c51b4ad8361d0a0153b066f11b83b610a01062cccf2136d8e81 0x41ff60e80a4d41bc19436e54e0118e9018f7067b8ee10dc1ae906aec18ff4b84344390fed74804d513bcb9418a74440051716367e40770a4c81b01893a5ca11b01f3107aec4063d4e80e8819ec2310cd87db93a0519c1a23078e819f80a6900071e41be30708ccf81fa7776001d05b8287e064062e01af670007316d0087402056f86621063c119c36a1020106107ad41af364064195f7036e5020107cc4282d072dc1deb0095402053a01db606eb09b01dd18c361d020100bcccd002f484db93a0402f212000bbe93718e8100bbc2f402eca4d753a0402ea27500ba81b3800bae5d318ec100ba03e802e73ef00b9aa12d4ec100b909d802e30658802e21e400b881b7200b80ef402bf73600af9cbc02be06f8002bd075cc02ba077a800729c18b9001cf253e001cf1066d00072910d00073bdbf80073b9d8402b80af001cec063ac0073adbe400a1e8032d95410028784e300aa9dac00a1d8032d8cc10028ab26700aac3ec1cc1a4191db8b071bc207df41b3b078f48d01822238077841ef50a0840071d8a0fa06347a0720a3c428bb078f81db207df81ffc07bc03081d28062a01d2206584192d071887f800710a3c01db107fec1eef06dec1fbd07b843e41891e49754932b041e3c76b0a2e419b206dc01fe4140259508106afdfecc995a41ee3749652a05d2548281070fc0542631b041c3b))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x4c88a9aa1758ec1062e818b8006b819428b4061842a01bf007d0a2f94c14b8182106fc9cb092b2069a10f598d28433e61c283c07488a90b9cbac1fa806ee08a829018f8074c01ea656e0a288246e1a746d07e906a01ba207ba0bf06981cba06aa86a418b7062e402b706b8cad8bec01ac0a606fb94b01bf0069999851fd0ed9c5ffc2c8296d0a707d0a2e819be008753404ae81a263f007e9436a56437254e01741b2006bc81cc182a17a43f4a30649d8ccbe018e64a107063400296a1a90a407a2b807e8c28c1beb47c0af0a2e41fe5079fc1e7d0dec018f343e4a2675060a50d81926632079dd2818cc00a50777b20a2e1c90f81ad13dc1ef2079f81e7c062b0ac91981fa20818f243d4a1060f11fd8c40074070079fc1f401a67f90a0a03e81d42b01be40a0d9a59207bc018aa6fc21bf430fec65804d001be20d75328041c904650a0cc28250a91a307d0a0073f424644948042f606e8c0079d83cc19fed8ecb5a051d804fd245001b8c0a517f07c7a9064a81b2b0a5801e81c028211a0c953219059e00254c8c107ee41e73079c41f7356d064a50f98079acc463d7ec95a058a035d4420143fba875190419ad070079c8007f1790767a3064901cc293a064941e6f067d419f616543d066b018f9001cf20799b5fb2d681749610a0489418b1001903c00361d08107a17407177e063fc1bb2 0x41a6c4e51bb4a44e86784e6003adfa03a092f63604e1533367073e89d4282a064a41a6a072882878a5db93a040203883c9f06dd829a7075e87b028c28f20e6070b83c43a832fc07f98207ca0286c074a9d33e268007ac3a5e075e43c41b751c206bfc3843901ee50a20a3c43982ed1d429a60a48c3941c2d0f00a6fc54ab0c00a4b81a2057306c901afc0a0c1ee99cc006be4292d0bf0ef1e90e42f933007f8c28bd0b21a31a40a7493801a66672a8dc65a051f4006bdc3b479c3841afd4354762a51d2f0688d82a16dcec106fb828224b9069881ab20a1c09b45e00601ebf1e507c0a3ac3803ac1b6f0b546f0a68028fd0e20bf0709defc3a81d77067ecbd4cb028b93c0318c8c13321bc07ee01af806b981bb40bb06b90800d8756043b61d6010d8540804036150814b506a901cfe3390fed548041efb07fedb9c1a3b17a0a19757adce81006f42e82dc1bff7b707adc2e038c1b670ad4671ccac1aed1b507edc1d6f067cc29780a3d41af347d141ef90a0f41cfb87db63a040215008106adc3b610201140075ac2fc6e428e96e10a51740648e176dce81060e01a35001d690bd1b70a39c1bad0a3064841837061ac1a342bf002d1e981fb00aa075a1dc42c01bf80b300db842041d81c428fc07eafb58c864184d932a04232106ea41dc1fcab8006b900365cd0107bb42831073bc021d4d81) (cond (Nat.blt j 38) 0x1075ac4b402200c1f640a2901e2a5a0078901e260a7e43f429300a3e02870075a05801d6c36833313313e079c81e2e13413613700a8752041e2b5640749c4dc4e01cbf07fbd0b04e44e84ec1ff16a307cc53841bed004907f83e03f028a00718090b53429244bb1a33661c2936076b81dac0f206ea029b936a182074f8507ce80187f43dc1c3f0f920c0054216046852e42a2a0f97f60ff0e10664280f20095420043901fe75e31e7001f3a06cd97883981dac06cd03c019770a180388db5a8c6d5fa91dc1b2c003dd09c5f05990941dab0be065d81f3936c06ccc1b2b0a0fdfa5a8800a1e87e030af0a3f85b070e7578070f12a401d50881070d45c828a70a70039428780fc1f60f10a4903e169c18fa57707cd81bf00a2882a420a3f03a01fbe0a2e81e78079e818696681e40028770fb5a607cd47d43dc18f906fbc2a0196e06ecd085ea429e2081b7f0c1a2b0769c00a1d85a028a00e31f45740619d0b01a42a029028000f91f30ee07bb41da30e706df419704210e347d4273f64796ad4230748c1ca7064b801f20ec070d028740f80ed0a90a3e0194292c0a4a81eec076881da00e606df03891f0e0e8065bc1d7a1cd943d42dc1be80bb3fe10025d5001063d41beb4253f44776ab542610b041d2007290192b003943c82e03a01bfd065b03a8cd828e34231a906fa46a818f306fbc24e4 (cond (Nat.blt j 39) 0x41d34078c01e32444d418ad06207dd81d321f40a4b8007b9c4b0293f0a0cc907d9c1d331dc94bdc28b90a2bc1e2f078c4a401f7d0a5a44b56ec36dcca011049419a24ed531077d9b854bc19b5d8eb97a04d841ba3b73c51b0418f5001ee31280a4ec282f078ac1e2f066c44ac1e250fe4ea52e6be52c06dadaffb18c82410fa010079d428a707b8449829394b810a07ddd2f21ea58e81128078b0007cfc1ebf1240a4dc1d2b0789c1e290a1842204b04b9fadb981b6d0fa12507dc590709c1d6d1eb4b700b3c4b4707dd03fc183a12b06ba93d1d8818626a243f071b828e007df828a41210a1801f3e07af81e28060c41d6c0a29848d2d829361e4074a8282a1ea06b8c1d200a2b85ec5321906e1f14ec1066e95cc18ed4e4a7db93a041c2f073a418a0074dc02c1b7806dd81af8a7db63a0538400c61091428ae0a2b02a2707b901e3476db93a041e6b07ddc292b061f01a7006fc41d7d07ffc1e31362072ac3fc4d028ed078dc1ff707fc41ae30a3d41ca10040a1c800c28770020a7cc0101e7f0031230021240029e32221429fb07d981eba0a2982924078b01ff85a20c4ac2078c03e01e2a069a41a35075a8c980221101f650a2941e2b5a10a7e81eb90a48c1ff7084a829e20fc0f2171075d41ca30a3941fe9061d02931063bc1abb12e065e81c7912306fa529c28ed064959cd2a41fed 0x400c4302e5cca0100320b066c400c70758c00c28e80030a5b400c7072b00104e001818c1ea000506207db40101841eee004077b400c1e340020a6d4075865c13613c139541fa212d104bc1fac00b6535041ef9079f41e7b23e0a9f028ed076c42961071ecdd828374e837a731069cc1def074066ebfb194e4101831207dfc4d81ee9079f44b828af0a585380212f0dbc1dd87bc1e356231311250080a2e81f6807ba04b42960))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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
