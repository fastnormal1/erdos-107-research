import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,false)],[(3021,false)],[(1400,false)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10ea0e4edcb6090400f20fcb988040303faa620100a0fda98804020372a62010060eba9880401036ea62010000000fc10cba9880400e30cb98480400e10cb97480400bf0cb95480400bd0cb98380400bb0cb97380400b90cb95380400b70cb98280400b50cb97280400b30cb95280400b10cb94280400e107654280400ad0cb93280400bd07653280400ee0cb43280400ec0da43280400ea0d943280400e80c943280400e60d843280400e40c843280400e20a843280400e00c743280400be0a743280400bc09743280400ba08743280400b80b643280400b6075432804006f0cb94180400b20a432180400b008432180400ae074321804007907653080400aa08432080400a807432080400a604321080401403fb2d410133403b72d410112c03b72cc100900edca50405c032ea5410091403b7194100214018000017c100edc630401003b2d8410000002bc100000bf040372d94100507300b9861040441c402e5d84100000003c1440261d9410000001fc100cb9540402c0321d4c100900c87510401c02a1d441005180261d54100220000000cf04000007c100987530407002e594c10000000bc100976540405c02e590c101500b96330404c02e588c100c00a4324040280250c80100800843240401801d0c9010040074322040000008f040150c80100400b9613040000006f0402e580c1 0x1004b654ed82c1004ad50ed82c1004a65cad82c10049e94ad82c1004964cad82c10048d4cad82c100486546d82c1003fe4c6d82c1003f54c6d82c1003ed486d82c1003e4c86d82c100306f0cb75080400f41f41f5875960b0400f2743960b0400f0543960b0400ee742960b0400ec832960b0400ea532960b0400e8741960b0400e6731960b0400e4531960b0400e2821960b0400e0721960b0400be521960b0400bc421960b0400ba321960b0400b51b9879610a0401bc317650a04017d17e178fedcb6904017c176edcba69040174edca969040166edba969040178176170edcb86904016eedca86904017617216cedcb76904017016aedcba59040168edca959040166edca859040138edba859040162edca75904017b160edc9759040179feb9759040177130edb9759040175eda9759040174138edc8759040172feb8759040170128edb8759040085c40136137131edcb65904012fedca849040121edba7490400970030e800216d004b44b84a3b72d924100416c00312d00b8633040128129123edcb639040121edc95390400f3edb95390400f1edb85390400ff0fbedc65390400f9edca4390400ebedb94390400f90f5edc64390400e7edb54390400eded65439040084dc00f30f40eeedcb6290400ecedc95290400beedb9529040084fc00ec0ed0e7edcb619040084f800e9) (cond (Nat.blt j 3) 0x40220a74b63b0401fe974b63b0401fca54b63b0401fa954b63b0401eaa7b653a0401e897b653a0401e6a4b653a0401e494b653a0401e274b653a0401eb84a963a0401e954a963a0401e7328329875963b0401e5327874963b0401e3320854963b0401b5323879653a0401b3849653a0401b1749653a0406e931d4a81007c6a56d8ac1007bea16d8ac1007b6a12d8ac1007aea4ed8ac1007a65ced8ac10079e54ed8ac1006c2a6d8ca81006baa2d8ca81006b25ed8ca81006aa52d8ca81006a152d8ca81006e9d2a58a81006e0b88b8e1d658ac100b861ce54ac1005c5d2594a8100af61e550a81005e4aee1e58ca81005de1258ca81005d5d258ca81005cd5258ca8100ace1e54ca8100ba4ac61e50ca81006b2a4ed86c1006aa5ced86c1006a294ed86c10069a54ed86c10069150ed86c10068a54ad86c10068250ad86c1005f950ad86c1005f24cad86c1005e94cad86c1004f1cad8c681005bd4ed88681005ce12a58681005c49d09d61d6586c1005bc9ce1d2586c1005b49c61ce586c1005ac9aa14e586c1005a610e586c10059dd0e586c10059550e586c10058c99e1ca586c10058610a586c1004fdd0a586c1004f550a586c1004edcca586c1004e54ca586c1003e5d258c681003ddca58c681004b1d2588681008d61e548681008e10dd94681008d909d94681008d0c9d94681 0x40432dcae98b040430dceba8a0400af42edceb98a0400addaeb98a0400abcadb98a040428dceb97a040436a8cb97a04042942adcbfe6b04047cdb9fe6b04042507bcbfda6a0404234243fedcbea6b04043887fe65a0404203fadcbe65b0403f8dcae65b0403eadbae65b0403f4dc9e65b0403e6db9e65b0403f0dc8e65b0400a93e2db8e65b0403ecdc7e65b0402313bedb7e65b040423d97e65b040421b97e65b040420d87e65b0403fec87e65b0403fcb87e65b0403fa3fb987e65b0403f8a87d65b0403f63f7987d65b040073b8da65a0403f2a87c65b0403f087cba5a0403e2a8cb95a0403e0a7cb95a0403be3ea87cb95a0403e887ca95a04027a3e5a97b65b0402783e4a87b65b0401cb94018bcc014be0010bf400c8cc032e6001009c0ef0ef661ed96c100eea1eea568100ee21ee99681009a4eda1ea5968100df8de372f992c100ddb727992c100dd3723992c1009a2a1f192c100e829f2e528100dfa1f2e528100886a32dd281007a7c854a04026087a964a0400c7dc32e1520100207d002323008e8df8dfe1d6592c1008bcdf61e59528100d90cfb72f98ec100cf372798ec100cbb6e798ec100cb36e398ec100cab6d798ec100cd371398ec100d8a132e4e8100d81d32e4e8100cf9532e4e8100186931d4e81008a2a56d8ec10089aa16d8ec100892a52d8ec10088aa12d8ec1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1245984e01e0db832ea5e013690c7d47f41c3b6994e41162004f44e4eccdb45dc5e81cd4b12a92911e0cb45f61ee992810cb83280428032e1ca014c6888f0036e15410eb0673e60a00682637cee818539c01381741750b806d06e0fda878041c41c0b0cba878042ea152010ba8748042ea1ca010ba873804cf0036a15415479c8cc7afb6950e4147d3b698c824107695ba63a048e0016a33d16700ba857046b8600ba877043f6e9e010cb873805a0fdb878042c8d907886f8ead1d4506f0049c48dd0615d3e11b8329cca01106b02d0e9c1a402614c4122f0a8532804733e003fcde84fc5811c0bcd1a93c92c4fd002595001303f2a1e010ca85480432a0ca010ca8728076a3996c1da8e63b047f8a2f995086410ca54280432d50a01cafdb5a04e9401333720f243e4e636833132906542a0a85428042a18ca01984e63b049c398c8424107421080400f13211cb1a716f0cb87480432a1d2010fca74804ceb2bf6e281003b10fc3f6e620100edba5051843f6ea2010fdca78043802005ec78443e43be0b70a752180429d4ca012652e343400ca0ecc1c8de8d9483ff0a87418042a1d0a011a0749521a046fdd254ca81e65210907994c864142d00ccc3e8cf81acc84ee05cc3f50a8fd001950dc1e65430907994c82410ea1e43630a8720805ca50c281010f372ffaac1010d372bae6c1 0x113e17c16620043e2240721bb0ca9548040321d0810e4eb95429043f71d201c7db95a045d8583f9950e41007806f8fc09d83c4342010e1e43ea4aa148e951c3fc81e61b813a24a3ec1b42cc3401bf1bd3ef4392750f00fdc98804ff83fae62012c784f9d29c025d0cc1236442a58ca012e10874208043e4321d0a011b11330feba88043f72a2013e31ab0ca942807aea54e41429530a0401f02671352690674b4481bba994ca4100a6535041b41d4c4201075321807a98c8641ea6310904abc6eb9743904ac929c21d0860132f421530b0421c842010068c8f0ab11dc325d0a01279427531a04325c860108421080485d4c281005f4ba84909808f91c53b539c8a8325cca0132f327510a07a994424100eb84805e48d02bcea068803a995413b333fa994241fea6519053908e48dcc97fa94c2414690843108065ee94e8137e0c973180401763a60f80ac3ba4650ab5803f6e90100fdca404422a2322429403aea44143343dfea653904df05d804ac4a83e410ded0ecdfc6a402ea1c016c1a4036ea041063006ac3c0f912a46bba9950e41445c4e06613500df06a43b8ec10ed184888025d0c41ea97439048a01ecfcced92ac036ea1c10da8748045b8dd8a16a372ea95439045ad0e3a994c641ea6530904f99d254c681419530a0421d0420100584edcdc41d81dce950c108c384e9fb6990e41) (cond (Nat.blt j 7) 0x42bc9951ad4ac2d94f185b05a40b343d3075f20c7521804180ad0321c860143d1a10c73218041bd4ec7b0ce86d032a1ce0123587a952a04294188023b2ef482b4bc41fc3983eb95329048b01d81e07b81e461b8008dc1f031ed1e507774c953a0402352372eb382a40194c94157957b5a54bb2ec07a0e107917817dfe65329046cc306607fa4c953a047f93a05c85d002332314632e91640764730770a123743d4fd0782ad1a916523922b43f07c0ca95380432a50601eba9529045c03bc321d0601419320a051dbaea4ca410fdc84806132a4e81008a88a10e8b804ec1b51a81b81e08b90d13d01bca901fd4241c42805a41c88c08886916ec7f01cc1d123ba4360095322043254ca010730ca9328046cd0a54c681eba931907994c4241429310a0402222204322b634e80ae04cc1951881981c08990b13b0df095b300c75340431d4ca010c873280431cc82013f01616532109046fd12bd385ac4bc7d61ea54e81065ba9e65b0402ae37432014de0213613b24033913c17f1ad74cb53a056007d47dcaac025d0d413746990a753080431d4c20159536e0c3254c20113417f136007c1088bb001d508012a7122510c5f1f53fb4bb07c4702672c70fdca48044a4782e5798ec10fd07521080429084201325a4c952a0404392282a14290e600a7431051c4fd82a5952012e11ef00ca740043e86 0x4ab423a342322d6400cba8480402a1d0012b20dca748047ac89c04e82b66352b836e1e90fb5d0a8dd94f41e1e52200eb98005048894a843a07c07d402a1d1014385e9348f0988842410290c42010a2a4c853a04fa0990a99103d94c42414724aa84cb53a056a029bae7d96c122200ab4d8d0c43c848029d4c6010c75318045a8527d26100b953504bc03a91a9d324c68100cf9253f98c42410fa00a9873660680eb4e857212b56e00feba50406230f033c1b82ac4b227e14d90198c0eb320feba969041d47d4c0dc8748058dc9e0be8234e16216116300a843988dc8bc3841b004b22a04f027d0e54e23381b3571182a594e0133d32f1203295ec5b42a50c9730804ad12a801cc80410e95694334ab2750ca972804027b27d5fa3310e04bd00c9742042e880e01ee00feb65043f72160162d22e00e653507f994c241fe653190418c3c03a7f98c8641012949ccdbc9c0ca55912e42e12d43bccac69838c8bc9e51fd4fc9ac32a5d2014d20a50bea8c974a049183cfae5cc64110fa83b42a10820106e427310a04036932326a1ab0e10075320042a108601371849532a041ec062526653a2250097547054ed2a8325d0601506b0cd46c16e16b06ae9325ce8157ae5cca414fb417320a06125486810a841080401b946f17526900cf0bd83063346946916c4026123f47133b2f52f71720a44a10a5))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x5caa5468111185d2a4ca810e5da9e63b0400087424046b46bc6b800a95318049d81946ac1984c004fe2ba3ea107cc498010c40016e44f32e713c0dc74180402b356153913c3b13e726207133553b5fb2b75250706287518c65270a04f10a20cb5328044e4aa0a88371d0a0100dc744042ad2a01a4361cc6012e9066301f5be99c86a84c4032c2ae53c3e223d06c3305365f61713a63ac62747e1372b25760761b40780c4310805607107032326a0a874080478d3e10c10a09add24c42810b9159e129d1a42a1cca01a7cb53a051cc29cc4201014d4c954b57f12ace95880aac1b8a84eec8d95c4827f988424100e632504dbc800dc84005b2be101cffae54a41f65210904980052f2ff52723056b00db980043fb6620126f27107a1591c8f4601490daa132d4a81feb9319052f09b88e83fb69201d95e62b0693654e81009e14993f8ea889d62fa5205e05ed00ba957049fc9ecdc4e9612a54e8100dba82041bced43fb6a201262232da9e65b041b836a50a0114180cf8363f1624b200b532504042e42c22f0da9328044d0fec3ac04f42720dc8428040372108184a532a043fb612012a4118dd1990a0361cca0187cb53a0404e14a70d87218061f2d4a8100b889913c8ef10c07cc03a994c12e54eb5ab52b2cfd56f8acde00c8744044a09c0321042014ad0c85328043210820143d62c4bb1f8 0x10b246c0b113d244fc03235b173b37c4351386724372b20e13a55ab66b377119c03a8bf52d51b54c47f07cc312c4a54731fe0a97218047f8037f3215af7395a74331366700f446b314dc7c4ac02fce8d6a59a4dd42a5d0a014b21f90f152e2f00fb00a9742044a8ba439436a5d2015e807f0a03343be1820e23742352f00a4355807e8b3005a342f3bda8d974a042a58062407dd4f87e114803792fb5a942d42f2aa0b937d5a36632ff5e30e30e22f53f90661ea0ec6922384fb2360f108dacda43d82e82f9aa8fd50a4ba43d402fa5a83783b542c5a02a95e407b07cd95e63b04ee42dcded685984fb59c8fecc9402e54dc1462feb9539046c18533075320804798b98b814b03c4707c0a3a8db97a04ac93b4453756f87cb32a042a1c8601011a868c6912a293654a8100bc15f8ec09fc2b8dc95e0b88c5889dd2a4c6813650b50da7428042c939a12a4ca811e852f567a7cb32a04369c860101b8cba95e15c0ff02f0bf0bb891b93fe2790a836c5726321ad3e2154f0a984e9732c33a3b8077526106e90d148940780da94180436a4c60113942e00e89b815b4fe4b9d5d4fec9d8294da55bd8bd4e4a8cdad5cc2e003b594c1328073da7e65b04369d06013e00dba728044cccccf942d4bd503b12e70cb531804694ee82a4af12811f8b3b64f00a954280436a552010a9541804015040c14f8) (cond (Nat.blt j 11) 0x57f8db04ccd99280bedbbd2991e11c9eddcd432dd0a011943bf6b35f33333ed26e26f575266f53210904c85942c1ea6f53b042e98ca01014b15c8997f9944241017c8f88d90ffd8f0ef57a94a96a91e0bcd8b8394398488de8f997b1ab0ee0900654350402594c0147e47cd9e654a05ad9ab8191eb1ca9c91bc9ba988519c1991ac365cca010eddaeb94a048f8c85d42c10ec6e55782394664432e90a0100ee9788cf17a91b8ed51c0bac3e8ef9791a90ec18982f42f8dc8189aa5d1677de5fc3261226900c8d4298014c854147b16e185b403b877233a5e85e04b23b32e90f83bc5e26a23ae70594c90480ca85bdaa5d6da9d8902ec2f0dc0cf8014c84414ef11ba83f4ebc9c0cac2fcf0c5a82a05b02a5cca015761664e616700ec13d46e4494f0eb77e52d1e901db8fc16f13f05ada940365d08133900a85440597670e10700e200da746042f82a54ca0184a952a05ae1be93bc6cc2a4922c0da73280437290a0122e42a951a055a003ab32d5bb43f5b32d184af03acebd6d59d4e844e0bdd01d9e97dc2b82bcd8dbe9bc1bb87f460920b80ba0bb00ea8cb16e96c8e95180aec3a8eb96d17d82b42b8d88cc03ccc983c0e8898cbf82c803729081a4d973a042ca932d4e814710b94eb5611625690a41640b0163013b8e856b8b0a97418059d0cac01d4c401065070849531a042a5cc60153c 0x43c45f94cc3bc5c36a7ad6c187da94a0436a486014b8219430a0400676643f25e0217430a055f436a5ca010a82108045a6a36dca81167011cd4e5ca10a54fc70c8542804f98059c6653d1c9b4e91e05372fc43963f6ff2750d2acfbdcc12e55a61ea552812a50e41ac5b800b663350bd947078fb5cb94d4be90dd8f5bf4ee40194c8c112332e7290a3175788e0f883721ca0187cb54a07fad50e41eb54319049dc1d0c42014255ed0bd729531a040098cc4bc00cfc00299fcdb8025195adc021190ea4aec01d9ec0319514100746200c754404019180029d51010064600055690097330087340077350067360057610047660037e70027e801898fd92a92b0c9c4fcdc893b637c54776723a1733b03e83b46e500eb9550470dd91ce899c596d4f98ac10f157a5382b30ad00dd4fcd0bd88d0c129d2a44f0648c90ecc41703e54770dc854805e94e988d8eb1bb44c8fd97f1af0de0db823310e43ea1fb23b5321f80630b45265a22240bb26316a57601884fc44408d4eadb812bdd8929c4e8c88ec773fae28116d3ae0fec84804f84dd4dad3d55a45e8884cc14bc7cc4fc9b1ef0042b13736a4a422e6ef08346e4ac6e91761771655721790b74f401284fa1cc88fd2a46e403e74a06bb1353680c5d05d45d85dd3c12f826b63e206f06d26726a269017ecdb44d1284bf17d4cd4fbc9e805fa3e5)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x5b9d2c978dbb5b8508652e98e813a94b63ae52815bf532a61b05f8cae212e94e813e206162b002bc2f02d93bc2cc2e02e42a82ed2b5b893b90d0bc90e028e9f2d5281703721c2016b40fdc878056ed18c371cca0100c8732041b0afee5398ec15b67ab64ac07f4eedff58903fb29e010fec8780581e0c84e63b05ef03e2a32d5281243fae1e0114f76b44ab5dc4fc7aa7d96c1fea610906e3aa52811c000ba95204a9dfecdb47ba8e65b04b001e9ce42941fd29002e984c16a9942a61b05da002a5d14110a88cb8372a1e01ba7e65b045032a7996c127f0dca9780773faea8101bb0fe12cc1dc1f41b81fd1c5a98ad909153803990d413e74a12a77a657ff653219049e0794e8d7b032e10a0184ba63a06e1398ec167b0a273b3aa3e70ca8428053b05f4f809d8006c07107067f0754233f5007421005793d95086415a9334790b5d00c872204ef83f71ca011bc07c001acfb129818129d19c1d59c894ac00ea63304aa5084fbc183c504ac36550a013705681393f80f25fa57eb54e63b0552e98e8159a6704326267304e8190f0db4fb9ca836cc34e176a8d972a045d0006b759b01a8af03d06858a10a2a72cca81172105192f470018c1a5a672711891fc1b50fd9a81a0a88fa07b5156413332946666c72c43853031398fc0e2a63b4493517d15e14e161246221ba4b8829531a0460e22b9 0x156513256856700eb85505a67e0fe009543505aa4da56b43cd3ec18260e872b41c9c182c56f6e7591061e803fae10107f0fe854804d00ec857051f315398ec1426101dd2d49a03214860157c85a932a051cc600187bdcfeb5a042ac3715060100eba5506ea798ec10cba5480552a4c681004983e83f04894e14dcb57f4ed6fd7fe33b0e5f632109047eb9f63b04186a0704e906f6e50bf2bb7f66f70063213047d42dd0c5ef04a449f2a798ec1c85e62b061ea4ca813c1e938c00f50f16fc0fb531530115e1fc5bc9ae0cd12a13997642cd4db63ae56814650d8521804484b003c91cdd9c3e93b83e14b83dc2c01f53e5fe14cc2a4cc5f882a028d200b95400402d50d416a10a90aa62b00b54250402e50dc162d6f73fc6af62b7b76e76b11f956f161f25528117b87ca54a0474730a9521805eb829c05250bf0ef0ed6f17ba0f543b0f852b85cb32a042a1486012a90dc8718057c19b94f05c2572cca810b2320a7d954a043725520142f1d49c1a36a3ad6c1a8c932a048002f51893f4384391ba03992ec3a52f439cc81ec41dc1c81fd4881e11d119900b100dca700403721c012a00feda78043fb61e0106738d6e02d0c067a6142a4bdd0a018550da8428058ccfa9ad59fc36a08601a8cb32a0400bf0b00e14b35e453243e1e852e5e21e95f82bc3e76305f21ee108a1f9c04390be0af0e0) (cond (Nat.blt j 15) 0x54897a97b8ad448cdd9ba928404f310517719f9d6ade845e05a55b05e83f55ec187e0e65a30e357d06288be54844a4a1202b40ff3756e94a00021d3b801033fa00356c3b100356d3b10034e8002063a0bc4016b1674ec7725a75a41731713aa4f04fe12912207a5ee062954a63b054ec4cdba42b02b87060cddcc49216e98e814702ab0d8532805b8d3df63aa56814750b876806d4b00ba932807aa7d8ec1005916805b05a95fc488e8d3a41cdb6e32345ad5e712d53506180f0fd1d1adafd1c9d941a9d8418663082d2e53ad19032948601101943fae96013aa0eb6f76250b30c85208053c0016857b16057c16606f5dafcdfcb1d39c3294ca010fd4e422f5a80f80fdb54805195ae51b1cfc18605e1127064db9f63b052c90f45060e5ce818b552e6952a4ca8161f4ebba5e63b042b0390016216013a5761385730695bd5293794bf45ae48a848c3e03cd185ad51a0183ad7d8ec1062a42b94a801d084812f97397fb74186e1798ec10624330bb524004d04d84c9cf44f95c55c84f0dd53a41956e54941dc1e549c1e01e8d6b50f42d191ac518048075234e5125182ea1e94ca8187a542a0769798ec15b400dca560441945a3759bc012d73813956c13156d0605b4522370190fdab03ed38028836150a014e30720740ee4b74365b15e1d8eba5a05ce8aa9154ca93a04d0dc542804012c136 (cond (Nat.blt j 16) 0x46f97e8d4a44355e17e70629d6cd8dcd8002550c41729431a0402a54d0150f8000ca3b30032508c00819a2006f01adf0671b7497cdbc17a04a1598c4bc63a009542204020406606b6e0062ce1ea50a810fe5b6ebf9ac1061e800c19cfe800c77bc0035a70025b400506259e1ae257a92c0032a1c810fe53cc8db95a052c58bdaac009f3f400691a786a06b5c1b11aa5e61b41a1196995cd3fd3895e58b69f2552815340609d3bf9950c6416b117b00a872404e8c5b85980086b92d001ab497805fdb1af1a55e14b26a625950842414ae115b43ea1ca01232a8fe65a0459d39c057d7fa7b017a3869d55971a15bd4ae15e81a8919d691ea8186a66e5763e677a3ea0ca821805ead9bcc8873ea3e877beba9439043e1c86011615214e301eb05d96e8694689167e4635a07a6061999a81d5086010656a333d22b5ad5a916866f3e57b300942120432a48601016d06845fc65731034a70c84218052959ec017a2c75b21a15711777a64f800c85440418a66e51695ab4ae4eb1601a46ed47b6f1542631b04488494fa048d8917c1df9e81390183e3af37a01fa45ac61c5dc85af17917a17c0ff2fb57d062803a169568c3952b148d5fc4f818a40ddf4183d08ae538d0f988cde41d9dfc580db5bbddd528801787e81461761c35ae17916a56d17b0fe57c061fc39d6892ad3a11cd6903915f818a32fa 0x401031e9563ea632090400ca30009b8007ed686dc6385)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
