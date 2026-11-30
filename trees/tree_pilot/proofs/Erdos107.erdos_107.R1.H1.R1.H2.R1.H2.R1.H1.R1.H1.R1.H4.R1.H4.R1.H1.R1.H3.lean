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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,false)],[(2475,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10058c14c842010058410c8420100000027c100edba50402403b2e941001c803b2e541001c003b2e441001b80372e441002b01b0032ea50101100cba8004044036e610100f00db98204034036e600100b00cb98004028036a608100800da98004018032a600100407a00ba984040000003f041dc02ea6081001b802e61c4100000017c100edc630402c032e984100d00ec9650402c03b258c100900dc96504007100db96104006f18032e5941003380093001ac000023c100cb9630401c03ea594100500ca9650400c90023800626402ea588100d00c98610402de00b98610402402a6184100900c97610401d800b97610401402a5d841017100261d941015000001f040261d8c100f00b96570403402e595410000003bc100ba9440402c021d91410019001d951810018801d950810000001bc100b9635040000000f04021d8d4101a00765360406001d94d010018c03150cc10018402550d4101f00954310407402150c4101b00754350406401d50cc101700754310405401950d4101300654330404401950c410000000bc10076524040300150c94100a0054323040200150c5c10060054315040100150c4c100000037c1005430504028024c4081008006310204018018c4001004004310204000000af04010c400100800621020401801884001004005210204000000bf0401084081 0x1007e46c32e58c2410098bb150c241009832950c241008fb9950c241007c46a32e588241006bb2a588241005cfb728424101612dedba1090404fb69842410079c5fb2e584241005afb7144241005eb2e544241005843f6e6201005803faa6201004f83f6a6201004f03b2a6201004e8372a62010020f8004dc6b436ea6201004d46ac2ea61601006a42ea5d601004c469c2ea61201006942ea5d201004a82ea1d201006842ea55201004982ea152010049c5f42ea60e01005ec2ea5ce01004802ea1ce01005dc2ea54e01005d42ea50e01003e82ea10e01003ec5c42ea60a01005bc2ea5ca01005b42ea54a01005ac2ea50a01006c01d950a010059c2ea4ca01006b01d94ca010058c2ea5c601006a01d944201006f82e4c4201006f0360c4201006e82dcc4201006e025cc4201006d821cc4201006d0298c4201006c8258c4201006c0218c4201006b81d8c4201006b02d4c4201006a8254c4201006a0214c4201006981d4c420100690194c4201006882d0c420100680250c4201005f8210c4201005f01d0c42010068c21c842010068425884201005fc1d884201005f425484201005ec21484201005e41d484201005dc19484201005d42d084201005cc25084201005c421084201005bc1d084201005b415084201005ac2cc84201005a428c842010059c20c84201005941cc84201) (cond (Nat.blt j 3) 0x100beb2a5d8a4100cb32e1d8a4100afbb2e54a4100bd7261d4a4100c8caeb2e594a4100c84ae32e590a4100a97b728ca4100ad32e54ca4100acb2e50ca4100ba661d0ca4100d8a5d50ca4100d839950ca4100cfa9950ca41009dffb728641009d7b7298641004e08bfb6e98641008dfb2e98641009fffb25864100b9c8a7b6e5864100b949f3b2e5864100a8bf2a5864100a83b2a5864100ab89db2e5d864100ab32a5d864100afb2e1d8641008ffb7294641004887e7b6e94641009b32e5d4641008e7b719464100ac49a32e5946410099bb2e5064100ab49932e590641008c7b728c641003d07afb6e8c641008b7b724c6410079fb6e4c641008ebb2e4c641003afb6a4c641008db2e5cc6410088fb718c641009ec8cb2e58c641008c32e54c641008bb2e50c64100b83f950c64100afbb150c64100af32d50c64100aeba950c64100ae32950c64100adba550c64100ad2a550c64100ac82d26150c64100ac3d950c64100abb9950c64100ab31950c64100aaa9950c6410078fb7288641002985f7b6e88641006ffb7188641008dc7bb2e588641007d32a588641008d888e61d88641007a32e548641007872d948641007932e4c8641009dbd50c8641009d3950c8641009cb150c8641009c2950c8641009b9950c8641001b058fb6e98241005afb2e98241007f44ffb6e5824100687b7294241 0x51f90d48428100edffb729a41009e8dc7fb6e9a41010b4dbffb6e5a41010acf8bfb2e5a41010a4f80ebfb72e5a4100f9bfb2a5a4100f90eafb72a5a4100f80ea7b72a1a4100efffb29da4100ef4e97b729da4100eec9a0cffb6e9da4100fabfb25da4100fa0dffb725da4100f98ce7b6e5da4100f90eb3b2e5da4100f8bfaa5da4100f808efb6a5da4100efbf2a5da4100ef3b2a5da4100fb8cb7b6e1da4100fb3b2e1da4100fa88c7b6a1da4100fa3b2a1da4100f98ecfb261da4100d9ffb72964100d97b7299641008a0bffb6e9964100dc7fb25964100dbccffb725964100edcbe7b6e5964100ed4db3b2e5964100dc87f7b6a5964100dc3f2a5964100dbbb2a5964100eb4bbfb6e59241007d8bb7fb6e8e41007d0bafb6e98e4100e9cba7b6e58e4100e94cf3b2e58e4100d8bb2a58e4100cd4c9fb7218e4100d88b87b6e18e4100db0cd32e5d8e4100dab2a5d8e4100df32e1d8e4100ae7b6e54e4100cb3b2e54e4100ad7b6e14e4100dc4ca32e594e4100bd7b7290e4100c932e5d0e4100dacc8b2e590e4100ed3fb150e4100ec8bb7b7150e4100ec0bf32e550e4100ebbaa550e4100eb0cc661d50e4100eabf9950e4100ea3b1950e4100e9b29950e4100afffb728a41006889e7b6e98a4100cd49dfb6e58a4100cccbabb2e58a4100bc3f2a58a4100bbbb2a58a4100bf0b932e5d8a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1874952b0403b8843952b040568535876932b0403be839752a0403b2849652a0403ba839652a0403b8839742a04052b879642a0403b4839642a0403a8849732a040525879632a0403a0859632a0403a2849632a0404ff879532a04037e849532a0404fb879432a040574543762b040565437652a0405254bcb96ca1b0404bab93ca1b0404b8b95c61b0404b6b93c61b0404b4b92c61b0404fb4b2b96c51b0404b0b94c51b0404aeb93c51b0404acb92c51b0404aab9ca61a0404a8b9ca51a0404a6b9ca41a0404f0876ba1b0404e24b476ba91a040534543a61b0404b7875961b0404b5873961b040330853961b040332843961b04052a543961b04032a852961b04032c842961b040334832961b040328843951b040520543761b0404f1437651a0404ef427651a0404ed327651a0404f8543621b0404f6543a10b0404ff95a310a04052694a210a040475874960b0404ee543960b040471879610a0402f0849610a0402f8839610a0404f146b879310a0404ef2ea849310a0404ed749310a0404eb549310a0404e9429310a0404f0461879210a0404ee749210a0404ec2e8839210a0404ea439210a0404bf547310a0404bd427310a0404e4547210a0404e2437210a0404ac543610b0404b5546310a0404b3526310a0404b1426310a0404b8546210a0404a2432510b0404ab425310a0404b2 0x1dbae64b040634cb9e64b0405bddb8e64b0405bbdb7e64b0404e25b9dbae54b0405b7db7e54b0405b5dbea94a0405b3dbec74a040626b97c54b04063d987c54b04066b622b96c54b040620b9ca74a0405feb9ca64a0405fcb9ca54a0405fab9c654a04063887ba94a04063f96ba54a04062d879754a04062b879654a0405bfdcae63b0404a2579dbae63b040577db9e63b0405eacb9e63b040573db5e63b04062f5e6b96ca3b0405e4b95ca3b0405e2b94ca3b040674954ca3b0405beb97c63b0405bcb95c63b0405bab94c63b040472984c63b04066a954c63b0405b4b9ca73a0405b2b9ca53a0405b0b9c653a0405aeb9c643a0405f8876ba3b0405ea87ba93a0405e85ba76ba93a0405e685ba93a0405e475ba93a0405e284ba93a0401ed84ba73a04063254b973a04063054ba63a04062e954a63b04062c854a63b04062a754a63b0405ad875963b0405ab874963b040624426854963b040622754963b0405a5874953b040424849753a0405a1879653a040420849653a04057d879643a0405ab562b96ca2b040560b95ca2b040577987c62b04053cb95c62b0405ee543c62b0405a1538b96c52b04053ea96c52b040534b94c52b04057e876ba2b04057083ba92a0405e2543a62b040565875962b040563874962b040561873962b0403bc853962b0403be843962b0405b6543962b040539) (cond (Nat.blt j 7) 0x57a078d888f8d2cea1f18ac16754539880805bb3b1a87c65b048087542806a1318ac16a3542961b07995086415e90e0004dea31952815e50fda84804ea4036637e5e15f700fdcb4056b4f9d8c90e59b0edc3fb256010fec978043fb26201141a94c93b87925d318ec116b6666645e0729651a042d92d949a5f19528100f816d46c16e41b0ec03e1d52014610e166c429ec65219044a9d2594a810f874280405ac6a3edbfcab0405aadbfecaa0406beedfa98a04067ddbeca8a04067bdbec98a0406b8679dbea98a0406b6cbea98a040675dbea97a04057cdbafe6b0406e5dc9fe6b04072ddb9fe6b0406bfdc8fe6b0406ecdb8fe6b0406bcdc7fe6b040667edbfa6b0406b9ec9fa6b04072487fdc6a0406a5dcaec6b04056863fdbaec6b0406fb63ddb9ec6b0406bc63bdb8ec6b0406e0639db7ec6b0406e4d97ec6b0406f6d87ec6b0406f1633db9ea6b0406ef6a6cb9ea6b0406f0d87ea6b0406ee87eca6a0406ec6b9987dc6b0406ea87dca6a0406b467cb97ca6b0406e6b87ca6b04052c623dbaec5b0406bfb96ec5b040663dcae65b0405265fddbae65b04063fdc9e65b0405f9db9e65b04066ccb9e65b0404fdda9e65b040637dc8e65b0405f1db8e65b0404f7da8e65b0405eddbec65a0406a9660b96ca5b04063eb97c65b040675987c65b04063ab9ca65a04067887ba95a0404ea5e1 0x42e5cca0100fd42c43f72ce0107e07c63c4e86fb07600fdca404fe4fddddc1d9ea508d78c60e51c3f6e0a0113807bb87c62b06e325ca8152a6f5972a61b0403f263647023e42046046a4e25303c81d9941dc9803f6e1e010b8754804a81bec46ef3363345b266b16613c6402e15101b3c952a0597275f0008dc184006121bac006098fdd8bd1a48dcfe52ed4a4e6623c3f6e120119b9db8ca881c5a72d0636cea1d3346f9b4c972a0418d65670db2e1009531305af5aecd47a2833a8011948ccfd4d13d242e1502013a601ee148c43f33355a71cb01edcfc0f90025d90c100976130401d950010096540046a82e5d520163a6930b97428058d6e325d281ea9753906a5f996c1ea9752905abdb97aa54c641ea952190472fc0b84308042e10ca01378432761b07aa5c86416edb3c972a0406af6ab228270b4c973a05bd3aa5cc641e65321904db4a9c2e10820103aa5d0e41743962b04c41bb9a9130b87428051338742961b07aa4c86415266b7b4c932a0403a6202e5d0e010e728fae5e99528100dfdb5e73f14e11d7acedd7e9a3e50fdc98805cd0c383f72a2013a1184743961b0490b87438045a4037a3b20fdcb8806e32a5e815f351780fe83f72d20167a6741e5b4ca93a042e1d02014fd32700af94e97cc3a803f51e35f43e55f00fda878045807803b99d54e004656785613f35bd3a9))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4fe83b01c830b1420327610a04f07e0a8006f1499dc41a0976d4f6a97321905ce594681087320804b06087ba65a054c9842c108753280401b54ff76a6e70614ef1029dd98bd61ee98e81fea653905a9590018714a64fc2ea16c0db854805b8d6ec2f06c52ac2901b216e5ce813f277976ffea651904fac014c8441501e42e9d52010bb752961b059f001d0c88106c0075320042e994e0143ba61a05d0e986c1f653209041bf2fa9d281ea7f65b040061891ac68d4fddcbfa9886416dc47c4bc7b17ad7ab36a973a62b04ccc2bc02e5cc81975a62b04372dce0177583b752a07f99486414c017b4e57306ad1d40664c1b65e994e811438e5d298ec152b7640874328046b8e821ee9528100183543e7237271764e072bfea631904e2ad0097633051b802e5d0810a20dcb74804ff32df98ec1085420807f98c8641547632a041f25d698ec172e87b753a07f994c641cb7e65b040060a10c45a59ec03fa99415240097623055c41c9185a27184b973a0401d8c8013a70dcb54805cb72faa568137f071975a61b040190c881084320807f990c641327510a046cbf9944241951a60b042e50ca0117543b951a0650e986c10cb4328072faa528101fd55801850c18901b81fc1f8066d42747f6ea4f172442f1630a6b8ca73a054d8037299415eb5a7b83c62b06e1f18ec173a6e2732a61b065ce986c1 0x436e10201242832faa5e81014947dd7e4ef436e1ce0176e00feca40403b2a4c177252c23a060a42e43cd9905472404ac36e0ca017a61260dcb848043fb2e2010780018f54fe76e5f20f053057006194183f3fe3bc3ba3b03e816477d0db84380430b7060b02e8726912e3295281013ed7bc18623b77fc065a4ee5de95b4183c3e57761a41750dcb8380440054211053bc1832087430804eb800b4952a61b049a20ee54a81015d8d988b17a1fec2ac3955998d9cca586c10650636fd7c6d0f7bc0730097311059d84064bc021d4d4132d753961b04cf8691e4e4495015858c5fa0826172b951a045532961b04192077674b953a061ee552810e80ac4bd01f8c1b42e54ca01271480064d3f99506410b50e32b5749653a052e029c05375676272fb33d4294c40af749632a0427bd2c2c8723600192032f24cc45dc84b7014f8cf98910994d0ce9590ae003994d4100e643505d2e4ca8123126b87b953a061ee50e811ccac21d082010cca001d4c4c116f4af01ecc021d4d01953a61b0498007ba0087434042d89f80007321105ee5df4ea0ba81fa4ca986c12a987b932a04011cae986817b50079d4c5df01cd68ded81994854ad7b4987ba62a05374ba63a05ec8d729641a045b7fa9906410065103061ee9928147b06a00187f1e052a7756f206c5ea0eb4ba78c5e6fea61090612e98e817a7) (cond (Nat.blt j 11) 0x53881877062fd7f0fa8aa0ac802e614414dc0b14bf56d1f047114c1ea5718ec115fa005f93e700b85400418632a42ae5f266a6b87a21a27ff7f51bb4fc4e04346621e4061cc18bd0aa3c9d89c141502117e6ea632190772bf9ac1b4ca63a040b8dc65a06e37256816fc37a0198d0b418b65f13bf7f027d6b11ae252523292d7b18c864106184ddaa1718ec1b5dc93a048ac3fb2a201ec9321907b2a4c6410608807f16aa63c7e7426062bc1f17906b57a8ee1fa58c8b882e150a01295258ca814ac130060e6a1798ec133ddbfea8a043f6d520100b27a5b45e46366a476e0601335787bd7b93b41773f63ae061c4183b4a8247b86f47a0d4fc2281be1bcfea9219043f81874062a0aeed32a4a814b000b8534042e14ca01ca9e65b042e0c8201532960b05f9003283a8060f5291bf9ee7aa7d96c1014e09c16a96e9d91e888a961295dea0b20372e1e010db874804036e1d012293234b93a30fecb78057f836dd0201060d89fd1cedf295281014c488d9cc8061d1285156313c77b3d05b31354930aa7ee7e27ac7a822730e8c36dd52010dcb728043d9c008819c05061c51f8e77830d77e2665b07fb0f266a0a86684b84b6b8ca63a0470db870804e0a70a5060b5ef5e9c8881f86c436dd0e01014a9dd0825de89897f818310e11fc66c3e21c66660a466473ba62a052d52cc9bc39036e0c201 0x405ef0b900ecb85050f81a2b063c49d01b54d8ef02d5ed32e3996c16888c8f1fcc19304a5061d0d5d8002d59b90f0be98f9b81cb83fb2ce010fecb48042dcc0689c18ed2700638c1a54d14c8ee11f81869068ac1a296b67b0063e5223633c5367a400b9544044840194c8c119fb88dc7982dd0ca011fd08d84b8c7ec01e01b0a94e63b04dcedf2a52811f80a82ae001926064811eecf214a81061a4ce89d43721ce0107787ca54a04290cb01830001f82a19850b520aa06944606490187a0818b40f71ad33101a919819c0422a0b954280469d6c52d48d00064843e418869aa5798ec100182f0a300ea955058ed09cc060d8b9d8adab5f947951cd2062c0f46d063a0a00ec65306a1f996c122126adcfea8a04183106c4dd0e582c122f079c87e65b0488818fb060903fb21201ea5321904bfa13294e81005f85b50a92c87fc006e6313fd00b8744041e582290776201ba2ac2d12470c0194c9414af4271fc0018216a0460062ec0261d4412b92e3270ea6521906a5f196c12dfe5600197f67c17a6ea1eb1bd1d2a14c9d86c1063b8006fea953290589cfcc6c4a8c3721d20106084af17d99e018297ff0097531047f42f82e1d4e01063a7a994ca41c653219047da1f2996812323157ef063016c0563400b8754041874758532a047a04ad1e1d254ca811a61f27f61f053d01fbdaf019e41e9)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1087510804ac0f2360ca6538043980064c4192f2a11e127e2ad27c5fa7222210e52230600e400ac05c818ae2ad1774a91ba2eb168064b98ac5f05d038c885f0e4001a73064e4ad86847dc192f7fc063fc18361868c80638418e7062ec92f7164062986d85bd8a038cb0ca6548040068ad8d19d04d419a067200dcb8604e0b07755a327636b6656a56b547f3bb064b09fc7008432304a881832432961b04021d0d812b0a97e54b0418ba063e018b4ca9e54b046b44f0187e1ae1676200bb0c2c006af47906499dbd5bc836563f67f1ee14187d0c5a129d29418a8064b889818f65a32a2238228ea65109048a02b82e40ea65319047e02b02dc0119eddad99418ae06290025d0c411632adeca9439049f41928062f02b51945b02fd6f406786a83f44747ec064a406250ee6a747533d6776f9767231681973065c574730673c1e03c0372d02010dcb42804372d0e010ad00b54020402e1088100b8432053dd1e52ec19660ab209d44fd3ec7a4bfcbe43f6dd201111a818f73bb254c641b7dc95a04046b2f90dc8548048bc1f91b02f4187185ca63a058d42981869017e19e91a1ce9bb19a8a46606b0a31ed00b8742046f8384a0658cb1e6188b01c11a56dd1842e8186e53bcbea75a054f18c82e1cca01ea732190418e706192d729ce815fd00186f43e7dc0b75328041bbd94c86411246c2e01879 0x11e600ae4c840069d99fc807b6bd06d1687214ef2647e12e23b76b12ab2e6063e8ba4b957cc19a01819f51a01352726bba97e63b04bcc18ee66063e2670085402049a03721020112826684ca63a044a00069c5ef0af5ab03163063d4b90b817b8197b2e10766b85ea17a6fc4ea23f3a827e6b63642b526db84c63b04bb84b18ec9909880069bc19fe0746b67ba5e81781616fa4e823d2bb3a66aa6ea2a421717a27c1cafcbe018f32e86b412e3622b300ba8420432bd5eb065e09aaa1318ec12eb12963826123f00af9b0ed065b91064c13bfb14c8641065d49b6a5f14ec15e927e209b8006e6b07b45e217227e13b445d09d81b4e8003b195c1132a5d0e41a97c54b045e018a1009e84dc1a8d1700696ac7b05be16e37c6e0063cc18e517c106a539ae3194e8122e064d87b47b18ffb1944241019ddbb52f47dc19daa5eb56ec5ac9dc4d0a16d26f0664bb1f33792e110bfc7b8817c0feca78058fa9d718ec11ae0fc1a6032e1d4e41b87c65b04193fec653190401479c025d4cc11740c193a063891f57dc3ec0068e5989d6e44b26a0401a47a9af8a90de99d1ad1e9019ae6a21633cd1018b267e6818bd062e7b2a54e412e64b30638019620875408057d11f83e00068d99ad2bc890a8892a6062e803aa5d411d690021d4d8106498ac89a08c16dc193e5b11e92a3ea7531907aa5d46411be) (cond (Nat.blt j 15) 0x4f820ca986c1221068b8caccb168dd0e98ac12720db9548047a7b29d4a417e6b8ca74a047940069a002ea0c8124192910683ba62a05cb0ee20e994a8127c00019484c1067981b2200406490e9818aeeca621904ffd08436e5d2011bc3347fe068858a8006ac1ae4b95eb5cadbacaac6882d5bdc29cb0688019fc067e96e55d55c568cbfc3e490b4140210c0811e11b133283b972a041932328322066f019e60087524049cc4ac06b51c19fc15fa42c5bcdea55c46e41962727067d95fcf8cfb4b85aac4b0de89c8284dbae319528116116a1bb06491592a7195281eca921904193d670001aa86b17a50c19f856d066c85e95bc19300f9061adb8ca8d6c4bdc19f20ad6ef3ff4232fb273064b0cac6e9a9cbf86f46e03f6e0e0133937a174002ac5e0f9dcc5fc4aed82108514019265212418b51c2066c17e4cd07949c003bc3e67307f05f6066c53f13b0b32b11dd0be83c819a76a2307ccec07ac371d520113916075ca63a044d44e418fc01fb4192a43306c33f63f361060bc19e284b932a0406a972b1723e14803a994c1289063fd3e8ed83c4291b99fa97e06a13e08c06a4b8cab018cdc81945b06f0193101a9c940fe428db95fa57dc69c5c1be5c8dca4bb0193e475a9e654a043f99520106490193007526632a06698384b953a04694afcaa0db85a0000ea95307a54c86412ed0e6675 (cond (Nat.blt j 16) 0x472802e14d4122d234068911cc2061d5da59f419a8069d0e9c007406a90ce0197cb8ca95a05cd46e1dd402a594412f85a474a653a048b419c007006a801bae06e941ba30064103041b79064f59f419690054101059d0eac2ed306d07373a22801c941b41a7d0f31f05d5d44b019f2065b4fbc19a276906aa4f901ab900e965704684cc021d04201581a6464a2242250619ddddcdd0f436e5c6010690db975804025d044123b3a5061e8dd81a210db9428054f44065bc30e92a2065a403aa54810bc2e25647b26805690f3067d80064069d079ce56e56c2a406590f98197976006a80eec1abf00eca91046cc2e096b14a33f3260160001881a721e5315a90341a3b06bed37b82a206588f90197773e069f8ee41aac0d4d2e32a4e81067c01861773735065d0197023422a36f0b227c001abf43e2819e506006580f886060d1d90fc002a594c123133c065d8206780bfd5bc18a32e52fd067b019670b7010f1e064f8f801a6e1c196637f7202fc3202fb73a651a04bf8186b5e70620db84280406c193b3bd1419e0eca631904bf89dc19bb0c196273c17f0ba6548048ac072c1a8066b47fc0061f5dcc19e01f177f00197d581a661b91418e000983210450096327042150420153b0019f3067c5fa9f807b00069bdbd51069846d08067d019f8241aea007643205e9819303b2062e8d241824 0x187fe65a040492fc2ec1be80db910805aa895e2068fcdf9588187c063c003728cc106ac00290c44100a5311040298c44100a63130403698d01069ac1a616a200dca67047e018f733557156f06d0a7721226334001b310b206b8802a58d4156307b0639c8f802a4c4c16f601d9c553519db41aeb42606be46c12d42bc1ba2069a8021d5101532064c13a0823c088c0ca0b9da9818a2002b41abd0649cbb444b1179b8ca65a048c4187e2336a40020ab066ad0b5ef538c19b34af001b290aa066a90b01aba30853000a9655041b3d0619dfe5eeded53852069c81a3c066c48b898c18b100dca55052901938063c1298182200db974057fd6cc36e1ca014fc234069dd8b2df299281642a51b04006c8850a30668d0941ab3064841825068f90cd6a4196b7e153506d06ed019ab2300ba61080418b86e800a96170402a4c441001fc197f421363241b74068e8a889801a30063f5cb45239061edeaddad1c436e5ce0107d090b8c9c19819a01ad121620069dc0067f8ad09b8bc8ad5ce594a81001ec197b3fd066c1ddc1ab73f206b9438c5068d818e94f106b9d0063c419b223c72906aac021d0c81236063e01ba02f31fd47807f3f70d7f10e594a81069c88c419bc6819316449001dea9de819a001cbc1dc1aa71fa06157f2b7067f01981921065dcfe419ac77306accfb81ae106cc01a00190c5c1))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1061c01ae906ac419b2699f01b277302e040ae8036e108176f7690fed8480434f44ea83ba61a04d881aa01803dfa0186c06ab5ef8dfec610904f8ee0f186c1a93c61b041aa2069f01a7200d8734064cb186c1d8eca7a0763b24e81a73c61b05f882e9cca010dc973804b80010cb04e52f7fb18c6410027ad003d81b26067d91e01b42067f818f6062a018347ea2725fe068941a37068b4cd9881be19b01ab106bd57f0b889e45ad4d8006c0f506c953e4206ac019c9e01f0db8390ac4197f66b0e95212af4f32b20639dbb407b044314032a4d01064a419007aa0f206c881857e09d4384197c301aab66606bc4f0639818e44f02ab2ac3254e4064c08d8600963200407a80f006c81f5f62730bf065e8a06aa59901aef341a757ac00a63150403298c010c3b4d990bca9caa1790192c2f40db93280400ec06bf1b5f432c7aa06ca118c1af47ae0637b8b97e65b04a957e6e329d681b85c63b05d4e986c1069dc006d9839c1af7597b49a9e4eb0c18b900a961305af908db98394a89ec8a8ca8000e54e14e30e427f4220638404d7a9e983901bf1068f4b5a800a74310418356b5245743931b040250c4410e00db9418052f14e018b232a002fc1aef727271068e09882b819695e7581a78069d98cee1328ec157406af49e01e1ea93a95b1cb02f41d82c8cfdca17a1ca88c43e1d020113633f 0x1532a61b05cc81d4c82012be6a106ad07d9524c828100183f00ca97506a5f18ec12a97236a706da07a5509d86c13bc001bf506fd8183b0a20b23c1a7f060c41c7f7a54b47777a33e106506aa8eec02e9d1014ca98192c0630af781b3706771bd01b6f47e4270ba4328043073329610a04eb82a18f00a43c61b069d7186c1d9eca4a050e5d46810d9432804006fac55375310ec072941c7c00a6215041f8594de0dfc1b6500db744041b244735ced0006fa01be9060b8294029d84c1069c58070e01b2206ab8021d0cc106bdddd9295dd0ec802a1d10100a6515041a793aa0ba7428043729d201060f81f41b7e00dca86043fb662010dc843804032e11c1344fc452c5240d97548065ee9968100182106806bd9dadda4a06db4be418f306bf8e840329d4c134aa75c62b06e1318ac113f26a6b806ca41c31066d825d4ca0106ccbb1fd96c14603e937259d0b186c1b43c61b0569836d0ca0101f7fe4fa432fec65190498c006ec5d06d7ec2418be061b0183c4f806bc5a981ab763a63866400fec6507fb188641641b2ffec6539045bdcdc506094dbc3d0b8492e7b85c62b04199ab9dd9dc0906bcc1abd3a32d4e1fd94dae325d681b8c953a04bd4be0bec0581a60061958cc1a6406ac13c542ae4b147627726723c2a6001ba906506ce832ad2b7630770009631704006e9c1b3206ce018c18e0) (cond (Nat.blt j 20) 0x1062b14c0fd4f3b3063a019aa06280b3a306eccc060d838c3d43c02e5cc12ea9d318ac106f801bae77523b06ce81b2ed8ea97a065cb186c13418f5385cd02220018a60f90be06ea5fc01b2500ca953041ce2072c81b76068cdfb41b7e009743005000974320402590c0106cdd1f00255088162f30036e0c813793a03a70fed83804183b1e87ef009621004d061d01be10b77360ad973c62b04de81bb46650d874380763b25e81063a7b27d96c100ec95504597d950864100ec651047900061d83a41b79ca94319041c737bd061dc763d33f36a37200db87204182c7fc0fed87804025885c10b872a0b906ed41b3526200d84340419763b29281067003890c0de08fc182d439610a041baf0b46fea92c61b0400bf061b01abc061b81ac1bea06f880372e10137236c00dc980043b2a16010eca87804372a120106e063641b6806d98200306eb5c8a10e98ac1069fc19370739c4b00070a81c2b0b76a200ca93505a8c1ec39818d1b04072f01cba0a9069cffb18c2410bc0aaa32c61b05ac5abc73bc06bd818ad7f7190a8e981ecf06af0df92f50ac1b78633240070981c270b36a046967eca93219041dc389f126062fc18ab00a9631041b296a6874a63b0612994e810ad076a94c63b041af0429610a0508cdfc806ad41ab13774b66ac42406dc58b0dea12e8ca815a732a610a0612e94e81 0x45d41bf5060f01b7106e074bc1cff06f8c183a16308fd95841c6a064c018819645786e06ae06ad97881e40164072e01d2e073f81be216206fd0183117406c06df1c2c1c38070c81d390616af7e10c26bf1fb067dc193d074d88c81bfa0ee0058c18f006ad8186c63e1294b24f73ba0018fb071d45888bc032a51411260653f7063908c43ac49c8bea5318ac1064e41c2222f6bf9908641fec6529050c19d48e5509842c183ba42a044be90b186c1001cae13a063cd216a06206dc81d24073d01bb816106fa81caa190c92a01bb006bb41ae5235ec6f54b043f0032990c1060fd0c9946c11320ba6438047bc192f001ca9135063b81aa44f80fa060881d3016500b874104b2002ea1c014a262e3fa00fe65505ab61e995281069c81a36064a99c19c818384364630db732804029905c106e95cee906810018ba12d06d94032a50c13a33ae17c0660619c18617b70670ff06adc480487b27d52c106dec1b71124122001c2f6312b2001c7d063881bb9069e13b0d13910010c844106095d0a986c13b4070b018f262e52f2af0049818b33ba06ed81a754e9073c01ce006e904901bf6245081c2b62d2ae00eacebc186e76a061004901ce2737183a803195001060b00b87c64b06e1f152c100c6437041cbd0018b7062ac3f81bf2073cc1bec3b2181b360e306eb9fd41b2a1c1ce806e902e9d0e01)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x17989c8bc1bfe062e459bfb144241071fc03b19541d96ec5b059ca0f658a810bd006b402595081269275381ae96773bffeca109051f594e842c1429530a040073f01db5278070f87f0192b068c5f8c7f50f89f01b23743921b0402a48441001a6806488ed0bcc006aa41d3b070881abf065bc1cad138075ed3069b41ba1073d18fc3070c9fb5eac1b25ca65329041c392604b1068b019202302f17a20198d8f41aa7441a6b06dfc34381c192506d8c9c8032a554106c801bad7ec001d7d073c0182f101d3223d137372994c641070ed19f2a5d4a4106e98006bd018a606c801afc060a96904d09c44d4063d6372c02994441069e81a6406de01ceb0ad4310d97438058f418fd97ba54a042a09a47c41af87e406e972a548641108d41aed06caf67b19681071960f654a81001a7aca6521907299442411ed063c92800071cc1b6f0b4074f01c22074b0183f06fc03729520117800cba57041ab5318bd8a47901d7d0fa0d68d1a12f82891b41be66331c1fc1860f6dca81070f41b22061d88b03fc06271e2075f41b334ac62962b62d060ec1abd00875460476e8069c8347f186f5fe04b81aac00db94404016b1bf075e03d41be13f573ba61a052e51bdb63f00a6425041870066d81c376b47e601eb41c38481af77716b3018818901abe06af11d59c8fc4036d51017ab127070d81af9001cb9165 0x1069b81c5db0d8298b146c1070c8bb84073ba993146c10e90ea007f81c6a067d5bbcaa89d94a9cac1c01bb9069ac1b9da5ce59068110b065a10ca546c1062f41cea83db92a040769062dd906942c12a72a4001bf71f8243b1952016b02b4065e9ac9ad11bc1c01b7606188b801b7c074c5b906ac1afc0761a700a65130403b7284106af01af26e626d085101ac18019200dd98027126e0db9438041ce376406e9001f2652ca1b05e06701aadaa5ab51a01a41b6f060ecae41d2a6bd1a4077ac1b67006541505c881b9a980065ec1c7e06cf5aad48da9daa41db606bcce06d9418f706db422387214652b74fc060e48d94f00071f4c06bc8d0d96538041de7341af500eca6505a881be6124094e538c1a80065dc1c7a063cc1b6906cfc1b396a74ff076d01c7073f87d964a051811cc4932e14c641060b763b19681072dc036151010d85328041b780743208043610ca014f2062e01bb2001ae70d965480418ea06d801b38076f00195044106ba436590e0100d9644059dd9e59ec1da01660db9538041b706f0072b59d32990c64106085b4664e1001c27077b0aac1b3a0ed52967e0a50ea072a4e006e803b29541feca519048781c24006dc193a0e10e3439520a043d90c9842c1061c018664e20c19642c1bb2652a10b048c41ab96e1070808881ba5006cc186e06eb99f81aa600ca65305f) (cond (Nat.blt j 24) 0x41cb806f8418ad14bfc1b03070fdcc41a29fca6519041c7356d002067941b25068d5cc41c0ae01b406b476c069901a34070f006f9327071a81bb506ebddc72a7d96c1073070e00075d9ca5bd41cec1f0281da106f0db6518041ca70d96518041de1070b5d9c193906e8c2182801f1e95ec41b7d72f008e41ca5079a8ca41bb86f6075e0aa538c5cc3c85d01dc18e4d8ec94a041b77943c51b0763ae52810a672d008d54e96901b3472a643a51b041aa107677f008cc1d6d7201e76f40ba6ec6ee6f00738c1ba24839d07ae06ce01ae60a5281c7f078941cf106a83fb1486410a2ed95219041ce777c778061f81cf71c673e06198032944c12bc2a80e9070b41beb072992e93b147a5535063be50e946c15ca848e1d739642a0418eb53b329410a04022c066e41a796e56e9075f018630e5072892d8c12d4e0008ac1cbb07595be06fca06de82fc87a606cc01c7700d965507b6544241064a01ec1e41df1076e41d90ca01066643c51b0763b1928187dc64a045800066c41cb406dcdb854e5af41d3e077b81caa077c01b7b06de4192d53287dc65a041ba247a4ad13e701868741cf379f06ed81801854c818f806fc80074f1bbc6d9b8c2a5aedaf5afc1cb247a1344b85704fa07b6e5071e01ba1131061b44c01c2e2eb4cafcb071b81bf5141bff6f10a206dac26f70740aa52e27a008841c6d 0x587f5572073c0c201e640ba7538054bc19fc071d0fcbfb298641752a61b04a9c1c74367dca621905aa41a6123b0759149818e914bb9e940068b8cb8019485c126f063ac197b075880273068b08d84d8cb018ea26e07584197a009c49c9fb55a81ce85e05281a425006ea55f8b848d53d5f96df19528107fd8ecb7a0419bb3ed1b017f074f898c1d819290019fc26f7ea525067c8cfc1bee071e41a3e075f959c1ce56a25bd146843901c6a00feca5041c6b301e38078a01cec06ea41a6573f76152209ccccdcb98306fcd5e81c3d2310b87e107c009b59e81a66523067c0cf5594b232078dc1cf35b13735a433b2e6074ed8941974009b1f9d48819ef33c06fac1c76068ec1d7b564073896e83a1d0e0117d0e0089078d41e25073a41ba63342e306fc15dd6888b9cd1ef85e81e419b60b53e823e074e41924071009a88073e819f33040719c1ae7067bc1b2f068fc187573b063ec1cfe2e2065848c0ccc187b77d074881be17e55b807706fc7e99486410db654805be402670719896bc067b819f000feda504422b078c01cec073d81db6068b41b3906bac03b29841071dc1c6d064f01cf95a9071c4cba56e98a81201cfc06ed5efcc854f0da8af40067c01cf306ec9c81bf15e086b81427be0f706ee8657106ec0193a4ba2e606cd801c46b76fb6fd6ff073c92e85d13e16c14e82ec19e5))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x44881d29276124176073fd6fc48c192a073941da122f066ea9cf146c12ad00ac41bc1a05b41e2124a901b7a079ec1e6b074bcabc03298cc1275075801bff079f81e7c066e41a25637281c2f566242dd0c2015b47ec00db8700491e9063cc1d7e071843ad6f45076cd78d4c0bfa16e98e810678819340e906dea56e98e81d8ec95a04dd0186200aa81a01845981dfa00ca613049f01e75074e419b2070a019fe0074302041b71079c81e6207498a981e76a64c63b054f56b02e1cc201063ac1d76070e438d6d41bf906dd5e94197d56b072c92f002a506326a074d41ca2072818241bfc06fe01bf6066b9df81c24101c38063c01d75075cc1cb1063a93e9c914bc276a7a45e956853553b5ac067e802a4074d019ad0708c18e95c1bf5072c13e5c8d4b81889a81bf777f06fedb0768cdb4372552017b61b73019705f27f41b55390b1067e019ee1ad2761b4064f06d82a46c80077d81a2f77b77d074c81bf15f01360c1da75b708ac81b6b06da56c0bb13e402a1068b81978065d8da99f5ed0a065b97c14cd3e00068b4a801b6f77f065dc197500b9542055899ec02e151814f52e85301c196b009f41df1068a81c7841b2620799dfe14cd7adac15d41a20073ccdb4f3f6feca6090452ac29fbc80c1c273f9576072d02abaa7d52c1068e98adaa01cad6fe5364fe5a853a2d3e80077b89e81a33 0x107b841def3be3774656f15b206ea53d01c69063d4598813f3a73b3653a21b041ba2075ac020ba01ba5079d8eb81ebd065dc0195084106df09ca6432907a990ca41078d5ed9ea81ce03b96ec00974330418ef06dfffb2886410db94080419f1001e35078b0b841fcf378301be606dd01ae07ee132074b41d7f06cb82c04c4182c00ca523042c4a072f41ab77b13381c9076c02cc400a964004cc650e94ac1076803b018f7001e31078a0af4af04181dab2c1ae0077a81aba00dc986041b6f075e81e8712d0ab063c41be11754a9074c81abb373181cb906acdeb4cad4fc1cc9c01e65074a01caf87ca64a04cb07b55c41b07a84b82f8007894ae81e2e0699c8371101cb706ac41ab9076fc1d6a0798c1bbf074981cad066e55adf9c1e0512b12a0ab06acc1ea2079a82cd8a029d6fee3299281530001e23078b0ae0606ef419bf06adcdbc2072d41aaf7a93307e5071cc1d240760c4a44a0197306dac1d760a7063b41b250608c1ab11710718c6890d41d2e5e51a01a3061dc3982f0380b8419750ac001e2b07888adc506ad81dbc0759c1e6006ef01d23072a819b656807500c965307b1bf96c106fd9fd0498494197006da01ea7075acdb01aae06c078945c46f4d0b6073b4aa05d419eea43c51b054e88d4e881da2070fc5f85f05fc5f402b3069b01a81c4f0788c5bc1b7c0c182e3705ab) (cond (Nat.blt j 28) 0x176a3c1f2f073e0bf01cf67ec07399cecbe41db784da63a04c0065321057c58dd7e57941aa800c99206ee41ba12c6ce9970cac1165241dbffec32190765bb0ec106698038efd8c0da9d8d1c07981a795f4070f57b0663475ba63a058b98c58c00241e7432030d079c1a856ec025cc841c97321907298c864132d073b01bea06fc01ca600a6535041be562577162a6a20d8754806136e4e8122d2ea003071e00081c7b0030063211041dac075c0196707aa81c7f002077a40501e6807bac19a306ec41ba71c5077e55b0300a9623041c7206dc81da916c06df01da13a0063e81bb21713b0621069c11840079d81aab481cf12f206ebc3077dd5a819a1199c41da66f9064dc197f07f073e8f998ac1be96ef0778020fe073b41ab926e76716f1b52b806084ab41965001e7506aa912f109be0f941be86ee076fd9c0197e62a064f0ee81da51019a012707a1b42b7060801922065901da907b001e7440bc01a7d0c197f06efc1b7106abdeadb819bc1da4064e5bdc193b2b56ed065f4ad81f41cf8073f01dbe6e300ca62304ac58d8edc1cec073a81dab06a981bb60a25a606ac968ddb8ee968002ee079c8e069ec7065f401d0c8c1078a840a00c1bbc06db9ec9af41da1064d9bd18c7fa994a416e9075e81cf4465076e9ae4ee9dad6807a1efc0069e0b2eb103b2992017bb0789c197906df41ba7 0x147b547610a0400a807436806e841de60728c196506ec4029d8c0106b0b8ca7321905af8d91af018270d9732804365d0a01071ec1ab300d8c2dd9ac5fd7a8cc80361d501069e4cc8cd41825001d600a10759cd841d3c07ac45b4373407594fb91fc1b7c070e81c3006ba9ff00261d041076f81a611ef33e223077b81c290b80b132b66833306cad79c1a77001d3e06933f07f0ec074e81eaf16b081c2e06db81ae87fa076e4193a064f87b8cf4888c841c280b70b032a0759ccc81b2a771069d81ded5e6667001eb107e06606fc41d3907ab81e650798d0c8ed8eb436e5ca013e962507cb41ba8196ece009761104ba41c2f07095ec4bc173f9096d0eb01937065fc19b7071dc1e2206adce3c007ab81901ae80670682e8070901a26074d81eab4c1c3606891af17a41d267c02a440c1662732910b05afc007806007ab01beb62007ca01ba306eb41937754962b0436e1d60100a963304de81c70077f41b62076cc1aae063d821d4820107185d6590a81379642a31b041aad742931b058d988c0070601be35f807c801b7b078d445a83a0064ac18ab065cc19ab071ac1df606aad5098c6c1075420804006d5ab06f817d41e34074a01e7d387f8506ce01ab47a2063bbf2994a41076a8bfca631907f298424163c1e1076800074a0ca41a5506ef17c41d24079e44d4af46e01bf20a1118dc8371)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x13a713a001da51b2076841ef6542343070841f38003941c6e06cb0b9c00768c390e913075fc1ef41b02c7cca08dacd9c7d41f60077c01aa71f4078881e32068fc8066adab01ba316607aa48cd8ac3f01abb377002ac38c2bd2281d7e2c1de322307bcc186206180183e477201ca806fa05941def06a981aaa07cfc1e2b077ac1e31078872a54c6412c1cbd0668d7e840db7428059ac295acdaa4361cca0136f0618cdc000bf37f6a074ba53a0698f146c1061c87b400bc075dc1eec06fdc1de02c18f77ef66466e1fe06bf400a306cd029c2a01d7607baca0ba6528047a402594801076e47e4906ec81b3806d80bd41df707a81fb8cb4c077fc7ec1de1ca53219046071e45060e43071f468c898197f071ddbfa5ee94e816ff4c00b60a206efd306ebc1df4072c41a7d069ed2078ea5ee98e81067e81e400a037406cb41bad077c8dc8cdc7941923077801a7b077a0790dbc38c00b3373065d8ca81e21060d01a76336001d7106cac1f8dc81d6d07b885f9200ba970041baa06cc01b382ed077bc1e787e6325220070e83a486aa101df76a9187fb29d486413633280d97528041830001b2736e6a72eaca97539052c8c90dac182e001e01e5a9329d4c6411f86a8323065b8ca1bc59e8007607a881b3506e8c1de807294196767f06ca41e712fe071841f3006efc1a6b571077e03672217c41d39 0x41a770032994a01062ed9528c6c107aac19e206fa1ce400e12ad002fc5c5dbc00bc7f5011887d000ba061e000bc461ecafe6b04043f063c800b746a002d819aa002d2df2a4e81002cdfb0017973a005e01a33005ddbfc013e069dc017577400581cbc013f7e9004f8ea8013d932a51b04013b632a51b04016d060fc013806ca401376e6004d9bac016906cb000a206fac04273ee00281ce4007c073a8007f4241ad001f908c9b00079073fc007c421feca319040079fea93190403fd3fb001d9db40072075d001260768c012577000492994c8641001c4fd89b0006c076f803f43e7001b5be8006dfda80006df9d94006df5dc8006ea1ca000fb3af003e9de003eb0ecb4080400f7770001b7656400189d98007cec02a595c1001f3947c001f3800a963704007cd82b8007cd0029d8cc1001def00984310400fd00974350400fb0f8003e928000e10610038002590801001f2a3e6001f28362001f387a4003cc01d0c4c1002ec02988441002dca3af144e018a0101e2b078a41be606ef928d0f0025d504107706ffd60db95280401ceb01f30182135061f41ce7066ac1db043906dbc1c7b061c4182b77c6fd6b306ab41ae3078e98cdad0007bf81b381443383ff06ab01fb107ebc1e39075a0ec819a8066a819a26b3076bd8e41b6e3b7060a9b800081da70043a906ce000cea01b3d002) (cond (Nat.blt j 32) 0x418a4061077b01e860768019760fe0b60bf06a881e41be80e2b5ca63a041f3076e081eb80a9064bdca1cdc1b1ee018680e77b90028dd258428107ce002dd00816e80e2003f9c4ec0ac0779c1d42a4197d07ec5681c903c8197f068dc2ed4ec3d52143d0019509c10ff068d030b4075076c019b80a30a906607ce427b3001cc39c1f01e9dd12cddf01b6906fb4007cac1ef111af01cee4b215decbf41bec06cf00383883e984e80a80a5065e55f03b81a335370778c1c43e02b81d3b0721ad0b10a3301cc1aa107d901f2e0d75328048fc1ff5069141cf806ad01a303b4009532005ae52bc1f6c0e8742805dde9950864106f9cbe01b37021f6e568156b0ed8748040361d081068b418f9d7ec95a043fb5d201001e8196e4ec6fb352f41f41db8069e81870062f97ac68deb419665e8141a265666e5954a10b04a20507c8000ed2c1db606407e802cda941e0196c4ea6f9069e1aa819aeb7ca65a0418bb5e81a05632be0aa61b881883b6152011e176e4e8107bf0400a6103046549610a042b41b2717d072466001e600a0753ba1b041b257a406b001bb407a06c98fb41fd8ca842c1001b819620e10770a0842e01eef07bb41eeb006431304282c068d41ca5071fc19f70a1e01cb500653130558c1bc1d5042014b406ea43721c2011425e667c06f916ec00a6652a31b041b7807c8c36e54201 (cond (Nat.blt j 33) 0x1064f01f7f071f01ce60ba7ed060c04a9f94192406b8848c1fbf0e8069f17fc04532df49e61b072e41f22063b83cc19797727a70b712906b94187a0e7062c41c69061c03061cc18ed061c9509cc6c112107ef41a7a5fd0113c9759181cb70f1065dddc1e942d449c1878062bc1f6e07df9fb018737e8067dc00ce5a2004603c001028fd004381aa7004381afa003441be70021330103d545607df849c4f83a01bf10e406f9c2f01ef807bf02d03a418a7124061f41a33123081caf0638c18a8061d01878061e4187a067bc187c01228f51539107df42ec2cc48c28b307dcc1bf01214fd13d27d06f9838c49978d6e019fe4ac4760be00a751305d46982c10ec06aa13d91bcca5442810f906e840081ef50070b300606b9801c2f402430eb00912200907cf402048c01c48c01c4b40184b401c28001c1978006072dc0141cea0040769400c1e7000207fdc0242014b028bc4bf0c27e007d99fd82903ac1f0db401d4ac28bb4be0a2f41e740a0081fbc72f7e907cb44882b1d903995c41d81f8186e0a506cd80194a828ba4bd07e0e60a2f01e7307f07b802e98ca01120065e83b82f41a3607c8c30ae0b707b9c1ebd07a0ab0a907c9c1f63873a61b05ef19b438c1cc00d49c28b74ba07b071c802e5d1810e60a2e01e6f07b0fd0a7064c5ca9cfc1bc385ee81f607f0060fc39419f50048c2b819a2 0x4008307ee800c1e92563003501b958400930f60021610018860691c1c54381d81afc06bf83f83fc029cc4c153906ebc4c01ff40c18a6549732a052b57e05841ab853d07ec40141b8f070427610a041c7013a06f900081fa000406506ae8010b009742204008b5fc002441b0d0050c18c18025c1ac194906807ce01f2a0e573106c944d41ab767406bc57bc3cc2c41c6752f13306ef40081881afe0019523ce5470690db1418c1981faa06c9c187f068cc19ff5f82838c4cc1aef47b0f10f300a5313054b1f9c48c1aac7367f5071991dc1bba13000465de800d9060d800cd5af0020a09007555018c51620f409dd9ad419376b7065f44b81c3d06b12007dc038c01cb78188e081fa3061e019fc067e040c2f1f844b03b11d001935196dd0610e5d2986c107bfc1afa06bd1ee418bd))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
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
