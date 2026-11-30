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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,false)],[(3021,false)],[(1400,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003a40372e4010039c032ea5c100394032ea5410018803b72141002c0036a6101002b8036a6081002b0036a6001002a8032a6101002a0032a608100298032a60010029002ea60810028802ea6001001ec03261cc1001e403261c41001dc02e61d41001d402a61c4100700fec6504028600edc650400c600244018000017c100edc630405803b2d841014140372d9410022c04400002fc100dcb6304038032e990100c00cba610401403b2584100398036e584100390600cb9610400e200ba9600401000002bc100cb8610403c2f402e6184100d00a98610400c02e9d9c100b0b700b97610402402a5d84100800a87630401802a1d841004140261d94100000003c1000001f040261d8c101500cb952040000003f0402a615010019c0321d501001940321d4810018c02e1d4010018402a1d50101f00a8752040740261d401001e002e594c10000001fc100cb94604007300b964304050021d5181012008754404040021d5081001ac02e58cc100c008753604028021d4d010019402e588c1006008752604010021d490100000033c100875220407c0290c90101d00943240406c0250c80101900843240405c01d0c90101500743220404c01d0c80101100543240403c0150c88100d00543200402002e584c100900432160401c010c84810000001bc100b9603040000008f04010c8101 0x1007c432a612010088032e5d201007f832e55201007ac2a615201008c4361d5201008bc321d5201008b42a1d5201007d032e5ce01007c832e54e010089c321d4e01008942a1d4e01007b032e60a01006e436a60a01007a032e5ca010079832e54a01006cc2a614a01007e4361d4a01007dc321d4a01007d42a1d4a01006f032e50a01006a42a610a01007bc21d50a01006d832e4ca010068c2a60ca01007a421d4ca010000000bc107653280402240dc43280402220cb43280402200da43280401fe0ca43280401fc0d943280401fa0c943280401f80a943280401f60d843280401f40c843280401f20a843280401f00d743280401ee0c743280401ec0a743280401ea09743280401e808743280401e60b643280401e40c543280401e20a543280401e009543280401be08543280401650cb97180401320a98418040178087541804012e0a98318040174087531804012a0a9821804017008752180401ae0a432180401ac09432180401aa08432180401a807432180401a605432180400fc0a984080401620875408040160087530804013e087520804017c0a4320804017a084320804017805432080401360875108040174043210804007a00fedc10401403fb2d41001f81d803b72d41001f01d003b72cc1001c803b729c1001c003b72941001d80372e941001b003b725c1001a803b72541) (cond (Nat.blt j 3) 0x100bdcbe3b261da4100bd4bdb7261da4100bccbd3ae61da4100abca9fb72e964100232300aecab0a93b72d964100a8bb729d2410026400c6c8008c8402b42a527dedcb64904010c9800cae402dd8cc100abca809e3b72d8e41009f89dbb72d4e41007ffb6e54e41007f7b6dd4e41009e09c3b72d0e41009bbb7250e41007dfb6e50e41007d7b6dd0e41009b09a3b7190e410062f700527e00b86230400ca8802dd88c1009e09a4987b72d8a410099c8ffb72d4a41007a3b6e54a41008efb71d4a41008e7b7250a410078bb6dcca41008e48d7b718ca4100632100526b00b86130400c9bc02dd84c1009948d88bbb72d8641008d08b3b72d4641006d7b6e4c641008b08a3b718c641006c7b6d4c641006bfb6dc86410089888bb7188641006afb6cc8641009a661cc8641007dfb58c86410062ee00523200b86030400c8d802dd80c1008b07f47d7b72d8241007ec7cfb72cc241007d47c7b718c241005ebb6d48241007c47b7b71842410079bb5884241008e43faa6201008dc3f6a6201008d4372a6201008cc3aea6201008c436ea6201008bc32ea6201008f832e61601008ac3ea61601008a436a616010089c32a61601008942ea61601008d032e5d601009a43f61d6010099c3721d6010099432e1d6010098c36a1d6010098432a1d601008a032e61201007d43ea61201007cc36a61201 (cond (Nat.blt j 4) 0x11ed943b60b0401eb743b60b0401e9972b60b0401e7932b60b0401e5732b60b0401e3532b60b0401e1971b60b0401bf951b60b0401bd751b60b0401bb931b60b0401b9831b60b0401b7731b60b0401b5531b60b0401b3431b60b0401b1921b60b0401af821b60b0401ad721b60b0401ab521b60b0401a9321b60b04016e84b610a0401a075a960a04017e3e2874960b04017c3e0873960b04017a753960b040178843960b040176743960b040174852960b040172731960b040170531960b04016e821960b04016c721960b04016a521960b040168421960b040166321960b0400e3759630a0400f6849620a0400f4749620a040125859610a040123429610a04013b421860b040139321860b0403e7438750a0403e5218750a040135543760b040133541760b040131521760b04012f421760b04012d321760b0401f4437650a0400f0547610a0400ee327610a0403323232fbfedcb690403212f9edcba690402f7edca9690402a0edba96904009f00216600ca8be4bc7b72e1a4100bbfb72a1a4100cb0bd4bb7b72dda4100bafb729da4100ccbfb25da4100cc0b9fb725da4100cbbfae5da4100cb09bbb6e5da4100cabfaa5da4100ca3b6a5da4100c9bb2a5da4100c93aea5da4100c8cae7b721da4100c87fae1da4100bfc983b6e1da4100bf7b6a1da4100befaea1da4100be4bebb661da41 0x1759432a04027e547632a0402e8a87b61b0402e653e987b61b0402e4a95b61b0402e2985b61b0402e0a75b61b0402be975b61b0402bca93b61b0402ba983b61b0402b8a73b61b0402b6973b61b0402b4753b61b0402b2a43b61b0402b0943b61b0402ae743b61b0402aca92b61b0402aa982b61b0402a8a72b61b0402a6972b61b0402a4752b61b0402a2a42b61b0402a0942b61b04027e842b61b04027c742b61b04027a542b61b040278a32b61b040276932b61b040274832b61b040272732b61b040270532b61b04023b73b621a04023953b621a04026573a961a04026332a961a0402614be874961b04023f4bc873961b04023d853961b04023b753961b040239843961b040237743961b0402354b2872961b040233852961b040231752961b04022f842961b04022d742961b04022b542961b040229832961b040227732961b040225532961b0401b1429651a0401b9729631a0401b7529631a0401b5429631a0401e8849621a0401e6749621a0401e4549621a0401f6542861b0404bd428751a0404bb328751a0401f2543761b0401f0542761b0401ee532761b0402ee427651a0402ec327651a04017e527631a04017c427631a0401b1547621a0401fd43c987b60b0401fba75b60b0401f9975b60b0401f7983b60b0401f5973b60b0401f3953b60b0401f1753b60b0401efa43b60b040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4067f54a983a0403b385a963a0403b175a963a0403af74a963a0403ad54a963a0403ab670874963b0403a9854963b0403a7754963b04037b849653a040379749653a0406b3548753a04067a75cb92a040678a4cb92a04067673cb92a040327a8cb72a040325a5cb72a04032395cb72a04032185cb72a0402ffa4cb72a0402fd84cb72a0403a7a97b62b0403a5a87b62b0403a362e987b62b0403a1a95b62b04037fa85b62b04037d985b62b04037ba75b62b040379975b62b040377984b62b040375954b62b040373854b62b040371754b62b04036fa93b62b04036d983b62b04036ba73b62b040369973b62b040367953b62b040365753b62b04032097b652a0402fea4b652a0402fc84b652a04032197b642a040324a9b632a04032298b632a04032097b632a0402fea5b632a0402fc95b632a0402fa85b632a0402f875b632a0402f6a4b632a0402f484b632a0402f274b632a0402f054b632a04032087a962a0402fe85a962a0402fc75a962a0402fa84a962a04063585a432a0402f65a6874962b0402f4854962b0402f2754962b0402f0753962b0402af849652a0402ad749652a0402b257a879642a0402b0859642a0402ae759642a0402af574879632a0402ad859632a0402ab759632a0402a9849632a0402a7749632a0402a5549632a0405f5568879432a0405f3859432a0405f1 0x101fa29f2e528101f9a1f2e528101f92972e528101f8a172e528101f81d72e5281011c6a72dd281011bea32dd281011b6632dd281011ae972dd281011a6572dd2810119e172dd281012d6a5ed92c1012cea1ed92c1012c5de261ed92c1012bea56d92c1012b6a16d92c1012ae616d92c1012a69d6d92c10129e5d6d92c1010c21eea5281010ba1ee99281011eaa2d95281011e262d95281011f21ea5928101bfdbdf72f98ec101bd772b98ec101bcf72798ec1019f36e798ec101bbf71f98ec1019e36df98ec100feae1f98ec1019d36d398ec1011a5b8b59398ec100fce936e0e8101cba61f18ec101d8a9f2e4e8101d82172e4e8101cf9d72e4e8101cf2132e4e8101ce9d32e4e8101ce1532e4e8100f96132e0e8100f8d532e0e8100f96a32dce8100f8e972dce8100f86572dce8100efe172dce8100ef6932dce8100eee532dce8100ee6132dce8100edd532dce81010aaa5ed8ec1010a2a1ed8ec101099ba261ed8ec101092a56d8ec10108aa16d8ec101082616d8ec100ffa9d6d8ec100ff25d6d8ec100feaa52d8ec100fe2a12d8ec100fda612d8ec100fd29d2d8ec100fca5d2d8ec100fc2952d8ec100fba552d8ec100fb2152d8ec100fa9d52d8ec100dba1ee98e8100eeaa6d94e8100ee262d94e8100eda5ed94e8100ed292d94e8100eca52d94e8100ec212d94e8100eb9d2d94e81) (cond (Nat.blt j 8) 0x1746f06998a83f6dd60137f84c753a0589042a677b0fdb97804025cc44163302125d4e810a9753805ad6a7f71e810018a96e90c8521804fa89e9a90a574016f158dee8a4b777e2de9088cc3530fdb85805e9c7c9ae9e9432d4c6010fdb53805d32d4e813598c3f71d201357d95e00321d5816e10c8520804f889c99f03f6e620156b016cd4e9ec43f6e120177a1f90763218040194c9c11c32d486010fdb52804014c84015206216e884cb53a055b43f721201014dc032dd5015e406c00b75230799484241769001827dcbfeab0407fddcaeb9b040529cafdb8a0407f9dcae98b0407f7dceba8a0407f5dceb98a0400618dfcf73aa6281013dea7fb5e8101fbf72badec101fb7727adec101faf72ba5ec101fa773ae9e8101f9f73ae5e81013d2e3aa5e81001864a8cb97a0407f87e9dcbfe6b040062d36e7f9ac1001826a97fe6b04006096a1ff9ac101fc1f85ee772fa9ac101efdedf72f996c101ed772b996c101ecf727996c101cf36e7996c101ebf71f996c101ce36df996c101eaf73ae568101ea773ae1681012eea72dd681012e6a32dd681012de632dd681013faa5ed96c101e9ddff72f992c101df772b992c101def727992c101de7723992c101ddf71f992c101dd7717992c101dcf73ae1281011fe976e1281013c2a1f192c1013b9ee261f192c1013b2a57192c1013aaa17192c1 (cond (Nat.blt j 9) 0x1066a12a1189d52d4ec176d065904b5fb912e1017a97acb43c7aa062c418ab062a4036e61411af2a126900ba877044e803f6e5017ea7a926f00a9746049c10f0c7b90fd974804486532d4e81d97e65b043fb25201061a405e10fdb838041990c9e81c817c029803f6e481061f98a46949dc03eea5417e100fdba60499dba5015dfc325d4e01432e6532190579c3ddf98cb53a0405b96f95e907f623061c82bc3f72960117e7bb262781dd2b896393d9065c9f95f846929725d2817676ef5e3339443f72520100a9744042a5d0a013fe0542108042a5086015284a532cca811ad016c05d9ecc1bc1903f98e42a14ca0116b22b7b872723f003fb2a2010fdca8804182d0a25e00ca97480401dba96e81c08f002dd4cc162a7650a9754804d625a9fdb7a056cdbd4b2e398cb54a04210842013f1016916a9b916d01a85a9e9ca0fdb828053e55cd3cc32dcca017bb2fce6321090469c5f43f6dd20152632cca81b74e63b048c03f7262010a30c9754804057b69fc9f81ef08adbcc1893bcb7b215aed6ac184183c2212b11f71ff6ed0a85218046cafdb9a04b9c3f2a12010e60077ae7ee793adec9ef0ac49a4025d48c133431ea5bc8214c860162b5af6eb0fdc858050f9524c86811a767bb93d62b0405713dfa184e57ac41ed8885ba5ec8014c85013f44ba00753210418ee087310804a5a8 0x5fa05b019ab0fdc95805a985e63b047907887981861060ec1867b84e63b06e5398ec1a94e63b04cd43fae16011f685ba94a041d82b8f13f7a50ca842806e5f98ec184a973a04b999e8b0198c2bc290842013faa4c872a0432e152010fdca480616ea4e811360ca854806a16dcec185a973a043faea20167000025d51c13f24ea0a4013fc18ac061d838c726db93e62b0406a700e64350403990941fe6321907f988424106298062e6a21680ed0b406e0650f463e06249ab5ef1e918320060ec776262885ba64a0402990d41ea64319057054310804fe3a98c4241061913ac062862e0680ae7c3b98e1c31a9ddf922fa7a84e277c35da850cb75080432dd4a014206ad5825a02406350ab6496a477b3cbdc182e064c988c715dbc7a400640aa6c3a98d1821a8dde8e2f6060b418316a530036e9d412a100fdba4043f6ea2011eb0fda858043064b4276a07466006284062f12f6237b50683f91af6a6017f99cd8b829120097533059f1dcc72ef06099df52dddc403f6e10173e00a964405fb9a88b1ab2e91f50647fa76566c0f30fca7580402002e9d4815f62e0017f44c41f5ecddd432dd52013ea064ac49ba98c864106a75ba63a057f17b8329d52017272712bb0fdba78057c00066adff868c1f818a262b7a50c8742804321cca013bd4a3d87e63b041b9c017cd7f5d85ebc32dd4e01)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41f945976b55674fb7ef07d07f1c284cd429032ea12016f284a972a0406ba1f2060900321d101062b94fc3a01833067ed5a56ad6d41ad13a7063802b9c0af12084ba63a072b6e62816af0727e933907e0cba85805bb216a5d2810019a110300feb6504182d065d819ff067c9fb5f9dfc5becf849dc19069d40750fa4f1556072062e9694cfd701d8019f40649c285d79f98388c9807236b0067d4191fcc197407e22922b0629818ac37d0e019bac4067f5fadf95fbdbe52bcefccd46952061a41cd3bd30704f742c871a048b83f710a010018287f0067c01923060c1689408ca151aa0766ba7ec0018b80608cdf4c9dfac6a5ae401e46ac00ea6330419ed06480182d57f441825065b88325060414062d81b0321502010c8542804de616e98e81547210a055e5f959fd4c419818dee419c325cca010684f817e06406aba9e63b041a81b006f6067a170711fe061fcdc1f98688196700c97560418f8060955dc3254ca01a95e63b05fec19ed7bb7b57bf6e93af485d4321c86010620e74bea4c972a069721d2817418a557032a0a954280406ee069066f818f17fe5700c8532805ef4bd4026150c14320098545043fae6201b95e64b0438c752701c9018280650076320050fc294214842011374f456e527310a07f98c4241019c5b8c3fae56016b87a433e061dc32e10a016a7066cc3f71d601 0x419e9717770dcfeb9a05d8418611fb37b627067a8032a5cc1061f019ad768065ec18a85fa1720e546454a972a0693660a8126c0dca548043fb692010dc5328069721ce81daeb85a054f21c2810da530804076e6fc060f8b22c06b0e9274063c41a3e065c4187e5f00a2066fcdd818661f8142e1ca01dc70073213042c6e1798ec15380ac0bb854972b056a4594076a1c8a019c19bb068f01d8196d061e97b01dc183a068e81f8dc87d2e5798ec1061ac19b82c3909b418e60ae0ac1f50af061c41875060d56bc2fc49c498bf4f8cb9f73fae281063cca80306980183e0dca758047b402b62ec1eefeba969040066fc8a81a340659c18745e6078060d019b318186c062901a36065a438c294188184180891f36c07b1418700619018305aa0097541052f55fd2ac4842e43ec1f84f4480e8cef5ba418ec331f6e5281eb94219040066edd81e75c068c01963061c17881d1b368077060e019650bf220060c019af00dc98404187f400261d0414a23b800b974506e5f992c106a801d08420152d0f956920aedb8440761ac527431a041db990c424101fe15c92f029484201768365a5c942a0616a50a8112a38d2a5060ac07341fa061d01a24ea6430907a9908641527430a0528c6880066ac7d9af81a20064cc18605b20642cce019350af38d1f0301838062fc6366144a83210860107c4b74750e7) (cond (Nat.blt j 13) 0x137637400dca800436a5d6010a975280432a5d6010feda8805df47d82bcacca00431050420bb0ba12f06000197e6f5217430a042a5c86016b34f94f30063213045b45a8de369f992c1a7cb32a04369c820101fb3f990c2416a9da9e64b04196900cb4be56fc19781e23ff01dd9de9dd1db01a632be06712f0e400db852043fb6160106ae85b45b0e067a4431a065ec029509013e10af5e5528731a0515a001ffc1d8842010679418ee0638818ae62862272453c5360d87328059061bc4f84ec9f761f992c14c196f52285a742a0729398ec1a74c63b0763b29e8101da448832e14e010cb85280419bc773141afdb973219056e16b84b0eb8b064bcbf0036a110164193cdaeb98a056a8fa018fc002a5cca0130021cc90156f77f0872108050a1cc6810da8428055f216a5ca810dca85804af8bc8193d5a43e41a701cc419ba4003b6a18100eca8204037294812f25a006bb868c2a1cca012652b93bf064e007a873572c066ac19f9067dc18b0061e01a819bd7780652660a51232ae064adb06a8818ac061c0186a061d1177e6365343aa3ba408a8321c4201165063b5dbd9c569cc57b62742a971a0402e151412b10dca428049e818f7a4c873a0437150a0143c870a043690c20137cdaeb84a0419340feda58069766128101ca5c80f060f90e00321c9010c82108055881a74061982a5598186a (cond (Nat.blt j 14) 0x12f40cb542805af019a23f200a97540469c71af0e827616f333068b87c91c52bed5398ec10f3dcfeb5a04d9c182d0018ae7f607e06ed19c802dd0d416b70da973804197c009743505bd46a5bbdac49d01971623069c1badced843d27032d1ecfe65109044746daeb94a050aa546810678c3a518807fd064fc98c19ea4630674b5546c003994d41da9e65b058ed8e437250a010e50f043e066fc2c9d0a00bb1620688552a5ce8100da5440419e552dcec11776e51fc676b995281f654219040061991e08e819e12640af5fe2a10cb91fa869c2a58c60117e002b57f09fd1d88e019bf4aa0664740dca748045469068d81a2231cd4c9f69f996c1a7cb53a04369cca0101fb48cc19ba00b94350429d7d89e5ca82a02a5898021cc8810da83280402ea50014a123000a975604d1ed23b00b9757051853ec1a2c067e3f994c2416ecf65310905ca4beee5f996c197cb53a06a32d4e810dc97280492fb0b784a752a07adfd96c12355fd6230aadaeb74a0693254e810668800780795f6148908c9521cca814f70fd0da854804c88372a120101ee01cd7889941fdfb036a5d2011fe2c032e9d410705fa6ae6a413f0dc852804dbc5804d419bc16dda9e63b050f14aa4c681daeb95a0432e94a010da5428050d807a106a5b923c1bb7e307508732180402ea5c0106cec025d0d01066a42f81aff32a3a0 0x488dcbdba41ec19f500a9732042ea5ce010ca9738041d83b01b21512368061b8032a1881061fc2a594e010a9654805bb41ba6061dc0329cd01341a7b07c0cba54804633c84ca32a04ba04068b93b13a8b95d800329d5010ca542804073f2af3230ac00de89239fe6543906e9798ec1ba7e65b04e8c329d4e010ca532805ce4000dca850419ab4211af2ee1aedcfebaa0418a2001837061801ab66b306fd5be4194aac1a324ab063066fc193412c061e560bb3f7068e12b4cb837210a0100dc84204037211010fed84804037250010fed94804187d29bac021084c17266a00669198018a26386742b172c0085420040215088185d982a04494037215811274a4068f43f0187442a871a044911f438019fe061bf6bb2528112e061e037260a01001828060c43f4186a06a9da901be65070ac3e8068a51f8bfdba819b013867027e1f112e06ef04c11e91d003729081130061bc1b7b06de419b506e7250a953280462a0474daec95a051d418730dc8548057995b019620dc9858044bc18751270619c006a85b9019aa13266a06f819f8e0c9e0a984a05c84a81e11b91b019dbe98c8a8cb9087203780da532804400182a065c01bbe67c31b8819a82c19e418500cba8004efd1a4dd5894394190036a1501067c5af81f51c13a83dc1a790f5328710a05d8c0062d0182a06ee99e080678002dd5141))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x5e855f41aa700b85094c428157b06a940063b908818e01b5064896d8021d08810aa06a842a1d0a0106fec1916a021d08601071f41b3c0728deede85cec0194c8c132af65321905cbc1a652ef3ff33e0623a53b100dc9800418bc0dc7428041aba0fed9880419f4424a8cb54a04f2fd97c753a040325d4410d9742805598fa3ae7d96c114032a54c174a953a05f06384cb8faf73fade812a933b00032a5d810ca953805bba9e65b069d2d4ec10feba780400d9732804025d4d412ed069c4bd403e8064885ec1c6206ac47a01c2743c41e891f9681bd01c6c068e81a2e070f81a700ca932804025d4c4119a99a881af916f729431a04a851fc18a5066fe1f2e92815226b46be0ca9528054a4c4281069d4790ff803e11744356bd52927e066ec18a147b94ba63a047a49f99a9d985a403bf062ac5c81afc2b30ca752804966067267e66c26e2f22b01e70cb74280490c7061f51ddd2e98e8106a94000ba974054a14881aa387ca94a04006e985ac18b878e06ed418a6067a01ba4478566061e01aa12ac0cba75805494025d50c10ca742804994006e8818f2167062d1a281bb10628819e4184ec1af10f453423806ea5206de01a3c4fa4f82f30f94018760a96328051cd89c9a81a7c13cdcafe6b05481ad8c94d9e1729d28184ca72a041aa32f256276a340064941b7d0638c58818af06bb01c2b (cond (Nat.blt j 17) 0x10600a9001933171069a4032a5dc123700a974204325d4a0106bb193ad46a06ef41a6c065c86d06e01ce106ba01aea06dcc18ac063a08073e8015084816f1072b81b3a07362d5bf5e16f94858909d485842c15ae0a3162068f1268900b5325043ec210c4201a9cb53a06136a4e8100193732c06db01cf50638c1ae9081caa06bb41b347589c183f381af30018e06220b57d2e06e436a54a01001bff064981c2406ab818b634371cc60106ec81a6100dca6404032984c12c5841a39069fc1b3a06afc19653069c6ac1b6654025d0c41062b9882a5318ec113446545d0a986c118187c062e1cf2d4a8174a952a055f81edd254ca810729994c8424117d0018fb1395ab00dca7404b06e9c1a360dca728041a2f06ad4193b00ca877045f06801ab20729c78cdf0025c8441072c6a4b186c10cf061894d14d81b350e2062a039019b63ae9e8106a0018f4ca9e63b045b86d2136a4a810e0001bea5e70dc7528041c7f00ec6330535c1cbb5313b9060eddb41ab9061dcbeea5718ec1101ab27ac421530b0436a552011b716714006cb81c7a5e54a7215430a05ce06d436a50a0172a931a0458c00639c18f51bc064a56f4a201ab156f3ff16b16f0087424046c41a7a7ae066e4bc9dd01c2306c7260874208049063d4694d886d068c369d0a013fe27b13edaeb97a05decb98227c2a41f747d069841af8 0x61725d281a5c972a0517e63220019a5065f41c6e1312715fb00db980043941aba26506c881ceed97e63b04d85127aa5d974a069765ca8106ea9f859c4bf4c001c6912c26c060881b36073a8cbc308aeccc13d018ec06da40067cc1c6812b26b060841b35073a4cb82a1482012b932e2ba00197f085dc4a48f819bd4ad5f125eb4fac8a4984988006688197d065f85d81bf31283fb00b873705fb48f01cf406be4fd01b7e066ed2ad7bd41b85fb0873208041b3c062db994c82411be4b5001bef3e63393f4074c88097e1cd12a01af6001d3106fb88e01ab73f06297734e5068d43263157b569ccd41aad3687314a90a8540804ce8fe8bc819a27b62fa01dc41a33074bd89d38c19b5a87c63b0478478000da8748048f88c57a00067b01bf6071b4e3e61bf4a384a732a061298ca813605a1da7e63b05ef8369d5201498fc7807a8006fc41aa04be0f822d141be306c88fa070cba74804684206cb57ad7a51ec6c86e4006c8019aa073c4021cc8011a67bf3af4a50c6b86c06dc063e62206af004a317e17f1a00019e1066d419f6064f8f881cf82a01f9068dc1ced22906ef41beb0718802e994c100ba633041a78069c81af8065f81af606be81bb1a74c62b0402a1d1c15ea74a632a05d2994a8174a972a05e330fe6520904025c84c106677706284a932a05eb15c95d01afe1207f81220a4)) (cond (Nat.blt j 19) 0x4032dd5811e601480187a06ce818e407f7f663806be819e097ba63a04fc4ef448909cc428106e9821508201ea975390418b6467001cb00678c19e74fb2ae067ed3cd2c0a060a49008742604a8c1be346d330301d7813e0f40c9742804cf1fdd9a4025d0cc106da81afe4ee061f8186e0f00f74333b913b06e80585fc03d58f04cc19ba3b612d13d066e01af2eba9439058d6172a52810ca9548041be8061c5d5298ec106dd80072a019bb068b53cca9819f34eb4a800cb84204182006dc8ca042ef7706a657e53e53c57c5b2075c01aee43c42d3a10679019b433512b06be08dc287aea5ce4106bac19b197ba64a04eb0be4bc5df0d940066d819bb066dca881c2c071f802ea1c0106bf0580894a818a8c06ba85075a01bb754bb958818627ac7a07fa068ecbc823a54e64382f10019b3066ad00f4d94e63b04dae97650a812702a80019b0066a01c7913c27c626343c41ae6060c89c41b2e06d981cfa67e0eb198e87074d4cfd3273062b0d81fc034e236138db9e2b12a7a4d972a04e37006ee018a367f100066c01b2c67c0e9105074cc9c5fb89ec19e8220638071dc4e89e98906073e11f50c819ba221325ca810a85428050a018a0001aff06bacaf4dd40066b01c7313627662006b8018382e877667800cb980049d819e300ca872045a01b26073c81bff63210de52e90d4fc50b019b4 (cond (Nat.blt j 20) 0x17bd4613a0068bc1b690a1069842a43076e8be018750f9565061bd2a8032a108121fa01a30001ae356d068d41d223a3292bcc801a6d565522069ec0326108176e3bd07b077901ca97ba43e37d068b01b66068f8299cf81f95a92fcb941b234a0854c62b043ea1520106ea0da8026148c1a85c62b05d89ef9d8128cfdc1a2a1b584ca92a041cc28faea48641071d552484281001aba068b01ca12f7069914f03f720e0100cb83204187a4f70714b500cb85204ae81af8061bc1bc1c2a280214c9817a80085426041ae35b75e5061ac186f85c942a043068c01aa985c973a043e805340fdc978052965d318ec1985c62b051b01b37535001a20066070841a94d8bac1a385304ed06706198a06ee01bae3ad241ce5072f41a6800b9845057d57a5a9c1863070a85068a52841cba072e16dd5b4aa418676af53313106ee43ea50a01061a399508241a9cb54a054d8052b07392a325d28100c9744051a81be8127679001ce6073954c019f8781bf906252e2e3068c14a1395f060f83ea10a014a200fea65041afe36400fe965041d28071a81acdf91dc19ff4c18eb060f418a75b35ab06d9c3fa5d20106ffd19c5e403aa5dc1067e4c36eea7321904406c901a285620feba58051d0867b0638c0329d5811a50019f352723e0679d52e9ce8111fd25ee9968107183a99442410019ef46e00c97520418bc 0x43725d2014c372102010085402048f48fdb263078ccbad0a0cd41c29073c12b92917a4196f069b502212484281181bac069c95b0fce56e98e81fea6109041aa8181c24d8ea95a0654a986c1001a794a8065a61254ca816e406aa818ac3c18e66ba6b80d853280538c37255201d8ec95a056f49fc1a79d8eb95a053881a7c06a908bc372a4a01001a64849752a041bbb0dc9848041a7e4b136b063809070b08001a6b5a3069841dee32c062a48cc021d09c1077e8fdc1bf8381cbf0b17726b6062c1fc1ef01b37062f10a41b2647443930ecd6901a6253606df2132e8e81062f402ea5dc1062d01c28062907ee5d718ec16e31f066315ade125cca8106ed01bb24c1a785665b4365d75e63b0418a5a4d752a040068e5088c892e83a9e8cd8a636dd6810b21a10be001aef069841a65229077e41df13ee06fbc532c069e4bc81b30072d94b9f4e30a86ad67d1d6be61318ac17e67b2062c818b06f006eb10bff994864184c732a041bfc6605784f74a34b5062c9af01bfe001aeb068f41a610a7328069d4bb81b2c072c95b55cd3a14a930a45018ad0fa83280514a84b6281dec7e206ec9aa1be81af8062b86692f8032e5c01073d99a56a5b984c63b04f9c1c7f06e98187a066c15b8ad81b3e2f96b8973c61b041c6e4ea06687994c424127b572015bc1a37322069bd59d4901f8c4b10779c1cac))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x44dc03725d011e2179062c818a2065d01970360070e93ac371d52014eb4b00a3174974a63b057e81ae62c0372a5c14eb141c7f065e419331fb070fc8a56aca84a8f63ae5e81d8ea97a04887aa7d96c127b5ae22706fb8006ac5399cddd72a4e8106ac81bec063c90d86fc6f09f8006adc1aaf078f1c079aca841c0de91981c6707d1233a406bc41d2e761063ddd06f27b27c2482633780ca972804032a5c013fd063941d6200dca9504fecc89ca04e0de0ed43fb69e014741cb078fc1825060e5eec1dc1b714a406e897bdabcea4cb32a04192806e941c74a75db3b041b41c4006ac01b3e06ad81aa837d06ba81e35541e6473a581a09d0036e1181279070fc4008632004187e062a81c6e06ff81bfa4b976606b89ca87acebc1c7000dba400418bf060ccf46e01798de41ae6078c5107981cd9206427143b070f01c81d234b847d3c18ee2419220c186c062ea65219057f43841bbf06a94006a881bfa06fd81841abe062b8eac03729001081979071a5d853c0ad1794000b75130419e906dba932d4e814ed073d41c66328510a040069f16f90cc1cfb4b01c18e606a47506d88dc41abe078a49078e1cb8a709a40321d1c100dc740043fb5d201070c41c650718c0214c8012ab7018b2071816f16541bec4616fc428531a04006a801a7606a916e0021509c136a06adc1e220087420041e30726 0x106bfd7e4754ba63a054c57d54bcc8c19f8001b2306bed8f41b2957f3f006cf4b981cbd075e81ee1067e4021508c1075b54dc1e79074941801d73073ecd076c41daf06db81afc077841dbd00ba750045f96949897d45fea630907fa98c64100653030419fc7e027c001b23637067cd4c89f09ec19f5066c7fa994641071c02e994e01131239532610b07a9fd96c10a475ba61a047c50d9ea74a041caf073989c8006bb81eb40658819ea075b4196c066c819ec0bc3e306cc01c2a241c241819ee0658019aa6ae6ac071a81f0dc8dd82668063f8a88edc1d6b33a2fd632001afb52a5af06ca436a54e01224063d8c06e068d81bbb329510a0478436a4ca01001af7075a0196726f22a7b30097544054d8025d088162b2fc0f652c07388006bd01bb306cf41ae6077a86a802e984c1070841d640678d4881d3807aac19e10658c19a90b313907888ee81b272ad00dca87041af4641da90768d3e88e15c08b485ae194c88a88e4ab4cd027741e55f622c001bff2711a1064d4197f063c767add281560072e58f1db10a5d46810ca942804006cd81de31a306fedef4477d53d17d23b639067acca5d4281001bac6217cc981d3a74a653a04bac9a819bc0019397b75b15295ff001ae85fc06ae81e673a5471075b42a04b81df73af06bf01d39079d019c1e760a4302a81cf1071881c360708aa36e5e81) (cond (Nat.blt j 24) 0x7b65d0e417f0073e81cae00dc976041a2d067f4183f27f276075e9590bddd72a52814fd7f42740cba72804006dc02a41a01d2c5e63419b407c897a402dd4c4106f981d2307bb90b01df412f1b5079f81ee2074955d001d50d810075426049ec19fd066cc197927f5e206abccdc6110a16d17808fa5f2d52817f07e82783ac441a260aa0063103053d88e01c6b0002ea5d4106dddface2e916a06dac1c71001b3a00dba95046b50b81b7b4623e100dba4204ef028019a42a27ea00a8426056b087b124006d901b3607d701d205ba073e10ac1b783b01aa079ccaf1bf9be01a3c067c81d6b5e232e072c9ef9a071c83e5ef0b7f000b7535041bbe065bc1cf90097540056d55a9eb81b64071a9bc8706dc0ef2a36dd28100a8424042a1082010a82108049c20a5cc681069fc0266263429531a05eb4006ce81be406cb01cd6c12073d8ac81a3242106db8e99bd01d61073b9bb96e10071a01eb93f7067a01ca8065d02e8bdd38c3e81dab52f53f0076520041a27068943dc6a05c5a84ebcecc44e41defcba8ea99c41c6167f4b900da95405bc01b663262be3f3c97e63b0401fd0943108045b1df5d9dec4193f0668c197f3f006d8c8fde429310a041938001c6100ba9550402ea55c100cba5204e80032a5401072dc037255013fb778764069c01a6c529731a04dedde4de836a5ca01018fc1b2b (cond (Nat.blt j 25) 0x116b0738a172e8e81066bdffc19fb85ca32a05ea81cba181df507499894182c6bc0ec00ca852050ae169cca8185a932a048f0ff08f4ada9d718ac117e2ad06788006dfc7cc1963754a32b047f12d05988bc19e6426469a87d63b0519c006e981bf86be06ea91814cc38d8802881d68075987078c41b7e078fd8a19e3fa990e41fea6539055d82e995201076b81f55098c6c1069f01d3c57b75ba64a04006e901b7606df82f57e818419e807cd97f41d2e078a47a91ac1bb8072c95069c863fe00dba8004fe42f5d841da0066d418275ea7ef0e1525cec1060b87c5ba80074ac1da857276772506b8c1d2300a85240419018c0072b500b85f57019e35281e507ab8406295ced706eb4025d0801075e418202a8066c0bf9fe94a50c68106dfc9a41ca573f6e3076881829001b6e06fa87881bb6078b4adc1caa342d57c99067801f2e074074e01efb43952513c4634372eb7ee201d79724066f01f26102066d9fd81c4fd10852c43001be97f7074841cb52eb065bff990c64107785ba0ffc1d3d0a326606b80197e2ed001be7066e41f23074c41d72075981aa5066a52b81d0c42013f006ad9d8bb65d5241073f45068c49e94895809fcfdc70da752805fb8006dd41b670ae5eb4819b95bc07c9d0c06ec1baf07898ac01ca3181b41d315ee1c1bec07bd10c90f01ba93e14fe1350669c1aa32667f9 0x106fa9007eb1981c295f01aa44bf7a02334b5079f6176e52814a0077d01f6c7a523d077e81b81a7f52f079a06dc19bd5e2067a4192726e3322601d3a09d4df6165cca8126e0a4073f92dc19a04b653e068c01aa4074c0361d0a0132f321c74e63b0529c3fb1d601feca969040a5db94a048e81a30001be11c1fa3637077c88d41f37074941cff3bf074a44d9ebc1ea6077b01873098d89b41a334e07a54b4001be0073f9eb81deb074904d41e73074982a01d2007488607e898d81df10651ae078fc1bfc6ea4bf00dba52052c9da5e8c1a2f068c419ff07684186d528431a054901964a5d742a056db5d398ec1001be506eecd07cf92c01bfd078e81873062cc02150cc1062e818b41bc00cb854041f22073f41cfb073dc1ab707484037215010cb5328044b018350619402d50c41075e01c611c1a264a206ac8032e1001067b558d2c257721281060b1ff03fb65601068bc1b23068b41bff47c075ec1bef0679d2c90a0c42814b20a5420804006ec01e2f62657942407d901a2c364060881bec3aa4b9001c6706ee5bc41bb706ebd407d801e6217d2234a406fc51a81ca8078b81f2e074bd5e8eb0021509011b2066881b3c0699018ec0075421057841cac5a6005210004014c8441005321304015084c122e073f41de80085324044fcbc5fe1f914af65798ec10688ded419ff06ea436544201))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x4007090e070e14a4907abc1c60075a13e41c6607a8c8064e0187e77e071900325c9015a86701432484201069f81b205ab06992a56dcec126f099dda9419e30659ccc09f4ff8fbdbe018713ea1b9070dc6f0007080a070d1495de80325d50100ca956041e7d061e168c1a7a6ab070f802ea5cc107ecc18a700dca94041ea7070e01d764f1070f81af8069a81ab623c3bb00b954704f9a1325ce81077dc3070c0876a4b14f585da94a041871078b803e12326ad062b1ec81e2d001caf73906ffc1c2106fdc7953b01c394b2073c01e7607aa81f01a5d07eec1fb9078a01de166d5c19f7067ac1aad064d48856a58ad7c14f49f1a8c1ab13605b33e226e553d8b975a63b041c32074f8036a5181077a080698debcd0dc8508052ac1bb8101d30061b81c34341a7006198186a077c763ae5281d8eba4a041c28068f8eed3ac073306fcdbb55901c2b1a4077ba50a986c1d8ea94a040076b8c98dc4187806fc01d2a01cbc1bf506fb41ea04c1dfe07ebd98c1c8d06a8d4cc1e6c1bb0678579819ed064ac9c8cd8990b4ec621261279081a3b37006fbc1d29061dc4b94d45892f0072e06fd01bec06fe81e6b1ba0713019e05e5064a89c4cd4e8052720a8620481fae662781f7d079fc9801f294e17a2101df74a30c1bfc16166a47306aa0dc0dc86334064b0dcdd32a4e812f706fb55c41d27001bf2 0x133a001c6c070f913f252753306ab1fd01e692ff06807bbfb650864106c8c1b296e4071c48ac1c7f07af01db92a76bb4b500b9740047069d001d084c106a8cb43885c972a057c4406cd81af866d6bb076e01a6a063881eb706cc01fe307ab41e24469077f1095bd41b6e06ae0680e80fe9df9e89ea09981ba6a9c953a041e3a5ec73742a931a044992a14c53812a46ec1e2b001c65070dc1e6c28fad4801a6f6be00b9737041c6e060224009542204ac89ec18eb27aa8db95a057b41ba04bc060f17e92bd2c5cc92c12cc37294a01a54c93b040070c41dad071a52a4036ea5c13e44f9069a1ab9a071907f8a914941c722b206c916992a836ea1601062ad3a1ba95d57a139c1b57d54b9cb53dc00738ddc01c38070b98073c01fa80096420041c61522071bd4c81da7281d69070bc606be41af3069ed5e01ae77e35e9078e09d93e0307194a80527726d084c89c41ea8079896c8abc1941c2b6e24e474076e07391485f881e37581c60071b81eab136660074f9ca1789b856c5f989bc076d076fc1da7ea97219045d41d3c13401dac99c1a3926807a980070c9da81c28070a92070f14b41d6c076881df91f64fd071a81ea767e56a6ac07fa819ea07f901fe2068817cc192463c62100a6535056a85c95e818390768c1cc036e10012646fd3f467372206c901c601bd1be1b81ba0769255298ec1) (cond (Nat.blt j 29) 0x56d0282e333141dee099acedc1a76078f1bcc18fa001c7f071c41ef00644256f8101ded701ae96ef41bd58e94e81ecb94187963700ca933069324ca8176d33c4694e55782fb001c7c071dc1c6e356c0282a07bb4185089bd4bf01ae807823c2e207ead58c1cb0064801a68076d9e98bb199d3c81ff1061d93d91ac262506c98cac4071f9a90027085c932a0418a806b9007ad071e41c6b560072b4afca5ad0a09c18fd7a34ef4f32e967e077b41eea239069959919fc1db3009742705bb81ff93275353360c1e34063c19fedd798ec1064e41c6b071b41da506aac995d810d50dcdd56857bcee86e8de80071a1b3fc5311d6a8282432907b9c8d81a6266147b063e8b981dea068a00261d0016eb0a084aed4f01ca906cac6b4eb41df173e4334351b41b53b5430072c4307bf8ef16da12a54e81001da10ba953805d806cc0069e41ae70719cac4dbc6c8ee1cfc1d7f01e901c7054fd81ff853707b841b2e06ac1fe01e6d141afe063d01af437e076a81c2837c3a3075c01e2c06bc02676662068e0e859940071bc1c6a071854d9fdc1e6c06bf4fbc18f16a2063cc1da93a2078ad9b41aef064ccdf41ecf9c1af322f0728c1ee03e80718c1d7d3ed063856d832b0079d99e5981fed7e8037214814ba6eb4f736c5e65780e03b106ae0ea018a200fb419310769c1e2312106bf4dfcab57e01c63 (cond (Nat.blt j 30) 0x16676260b907cdcbf4b1e77a425d6a50a815bb081e39077b4b3bf001d207e6072c81ca45794c283c0ae2c18ac87c932a055b860075217041cb6622679060881e7b0b507cccbe471e35a7436729062c15ad30798819684b57ea4250729198d0079a0f06ae8193406ac8bb1cbcb881af406ea0b9c1b7e00b7547041c41bed0c95428041eb50f32fd064d98dea36dd6814fb5274fd4fc064cd3f80073e9f801cac071f850a8072c8d5fe6757fe079dc2c41f2f2f50c6fd68d0c9c9418ac078f98fddf019644b17e22c9b15cc1ce007bf4dbc2061d8193006ab8192607988ba01b740a09c1e6806bc81af0079811a47901e7f3e816c6fb5264b901efc1cf9072ac1c7d0a7072c4db9a804301e3d6747fd079d98f97f42c01f2e2f400da943046f5de819624af7e006ed8a0a0d01e620629872f0078c0791ec0025d08415233b53bc3a307994eac1b293ba001d32072a05242901cae26807be59cd8c01a6c5ff56508cecde463bf0749c1e2e077881e64201b62069c01b2863367d3b9001ef8267672069ad59042060a3072b41ea40074314044bc1ff906199509d06c1630076d4283d06cfc1a6b079841e2b62e063fc1b7b368001cf2141e360a026406ad04ac1e6f7f6001d2d07f072a41ef426366e62b5fa06ab44094210804dcc192607484af83250820106de4ae18b0026007bc41950994ed16e8 0x1776764061e400758818287c307bc4187407bbc1f31073a0ce45b1b8d8c1f89be95c5dc81a6a073e8325c8601001826741d60073901f2f072801eaa07bbc18b2071881ee707ba41e2c581ae606ae9be1db3d8c842416e06ba0639c18ed062fc1867341ce56a0381dff3c196dd7ea94a045636078d018e4a87e64b041ce543d46bea9f63b041e2cdcfea8a040081e26077d17d06001d39581cbd07ca01c7907a8c1e253c1ab37650639c18e16b406afc1e71071cc1ee8062ac1c3b07b90187156c67e0da721805f895a81e2856487cb32a0488c2a1c8601001cb97fb074d5207c90b06abdd8418bd070dea72cca8106ae81ee36ec6b5062d01cba077d0196207af5abc183c75cb32a040371d4810fed75804371d4601071c01eb741d6a4ca8175a921a041c6c3e0070a1d6908681d7eca4a0419b401fc41d2b072bc807ae8283006cdc01d504c107add7a001d50cc107c881ef0079ac1e69005210104015084010718cf881837062b41ced079857d54be56e9928106fc94c81cac07798187a0ca951804e841cad7e3726001d247ea072a15f4bf02c81f395c2860079a15079b933d9fd8a018bc062c01828181ea15732ff6690bb42b341caa1e965e98307acc1eaf444fc2829060d2a1f592c1441bf357652f0a1b4f817bd4d41e7116563e064b57a858007e807488d541e660b067d060981e7f)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x4f8418e2078f1a941d22074d06a1eb1ff0aea6f53b04c85942c10ba6328040381d2a075060f81c38201cf600cb744041ca1070b41eec00b4303041e221c5073c81c78072d9cd19fd78c1d3c074b81d3607ab01e3c2317a41337a6574063881f2f073a80150c0c172c070bc1ee33fe00654350419b6078d01cfa7f41a0fea6509040201d240c01d0c0c1071ec28e607d881f3e576073941c7f073841c37728079b41c231e1074c5edc0181f79073d01b41c3000edba5041f7e5fc57b1bc00dca82041c2a062c81f3707bcc1cbc071f00210c0c107ae41e650708400819e6001cf7073bc1a028ad0a2ac1f3a07be81ef8071b42870071cc18bd20dd01e2d0a2d50e01eb9318bc1977281e2b062e56e15bd5d49141dee777063ccdd5ad5fd41e3b543577173a8d975a05577d57906bb81c280019828a907be0286e1828b307adca065d41ef6201e29062dc02a5d4815730a2a96d41f3709dd1ac9fa98884060995c58b15d95f40064073ac3060941ef407bd8286c625181e27062ec1c6f0a29c40a2c41eb5201973062d55c450a95218055bd8a81d22062e01e28069b81abe069c95d9de42dd5d55c95ec0075941881d6907bd01c6d0a294286a00754230428ae07ac85065c01ef10c1e24062c95b9485d02c156e062d41e25061d4286607bb01f32773073ecca1a90186b6be76f47706aec1ceb 0x1601d224a00c1ea406ba019f2063219430a0400778818a80bf075a0186206a1ec26f0c4001de10629c2f819bf07a841d6706184ea47ac1889b82e990a0106da10858c2c14c0074075c02ed9067f1d941d36067d0025d5141073f41cbf074e41d79132075f58a95a41c73078101b6525fa4ab43725d601065916ec8e2572cca81214ed99cc2c006f0b77b3074d1ef01cbc074d8e0a5421805acc1a351a4068c44bc1e7b067a41d61076bc19bb5b33f3218730a041da407df436a0860106af6a32cca817e2064f800759c1ac2c87067ac1d757b7074c58890067cdcf01d2d7e0073d41cb706cf5f841dc193d6ff5b4060dd8f552a4ca81eb7f63b058ff6badd681a5cb32a0436948601001942b019019e5075bdea01d29074ad7f01c6500eda95041d7e2419ec07ecc6076883068a82150860106cd5ee5bddeb0f9cf940079b803261481066b5f90321cc201075c007b900fdc940418a40fd98580407028c1d22081d665f37ab3eb066c90bc1ef4001d37074cdcf0907bcc19b17b6074f4207fc01e653a915ed40681d360a173b070f819ba1f543d07ab8286507298bac19a8066b88654c28173d0da9218041d3606a981e3c7ae06f064a800619c1f81eef07bc41d2706085ce86b3fa98ca4122d0ba6528041aaf521630b041f650130618c1e81cbd238079e41cf9426f532109049067a819be) (cond (Nat.blt j 34) 0x100b7325056f019f633d7706a8018bd521c86810738029504201418720a0400b10f80a4068c41d77301fb44b6102076ed9a1bd41cb1060b81b7307af419fd06c841901fe0002c02bc3dc1fe106ca828c1a3007b8018f606dc818630d8521804ffc19651a5076c41b2f060a5385807ae41afd0689c1e17001daa062f81df80a1f01da60f50ae0a1252cc1fb1075d0182300b7431041e26073e41a2d7af0608dde0197f10a07af57cc50a2d870cb4218046cc1d70074d18f86b5dd94075f01d41eb6a9cb42a04cf01eaf068a41da9527002a82a43c4197c141fad073d81d70068a81db0169076d1985fd9bb81caa73e061d85a90b999c19f407781f75e001df30a1dc1da10f00a9774068a4607ae57bc28b20c6c18ec183c773064c41d7900b9427041eb2073b0ce41c41a260bf52807ab01da60019ef3b907ac41d77002983b418b6075b01a2606b4c1eb65ec069b02076a1be4ef819ee075a81eb0064075d81b783b87a8001da10a50a1cc1d73062d43b01a2d07ad418eb069ac28304bc00da9620428ad068917a9dd41d66075a9fe41cf00777fe38b7a67fa0b03e1065d87062549732a04ca92993063943654860107a9b67a9d681181d7f64329cca01537ea7f63b041dad061a41ea9001d6c0e5075e81f828294b5075881d264f217f7f707d8c02550cc1d9eb75a0403655101003841b6c (cond (Nat.blt j 35) 0x1006d81df7006d41df8006d01e23006cc1e24006c88614c281006c08610c281006b81e29006b41e2a006b01e2b006ad59801aa5680019722b700197112c001970061880065bffa98824100196dea632090401a20608c01a1065aba9884241005ffd9484241005f418ff005f0584017b062a8017a526001e206a8001dff568001dfe6fd001dfd26b001dfc6b3001dfb724001dfa5e8004a832a1d201001e217e2001e24060a400788dfe0007888187b001dfd0cb8418040077fc32dd0601001dfd0cb73180400fe531001e6d062f40077d432e10201001df70cb74080400f808741080400a1a83cc00a1a403b6e4c1001dea26e001de9466001de90608400a2d9cdc00a2f81b40077959cc007790036e1081003b12e40078d5ec00078d1ed400e90075437040078c401950dc1001e7e0076310040079f001d88401004a001084041002fc498f0a5e4807d07cb41a3f060ac1dff06b941aeb06ee418ab6231402e1c801074981d246380f306c901df40629036a14601071a8cb52a041920074981af407fb4182b06bb0012206ac42075f41f6762f077c41cb706f075dc007fac183700b75250418fd002dc2e03fc1daf068e018242029724ea07fac1fef07fcc2929069f81a3e00754270428ee07b8c1d790bc077dc1abd0688c1a330628d8981fbe06bdd6edab43073fc1ab106abc1c9ac58881de9 0x106f9425cc86010da94180419700075327041e83068897841c2409532180400a3d428f900da95204e897800372558117711525c8681064fc1981bf506edc1bb35a012dd8eca5a042bc007fa41b7f28371506010043100041afd06ba41df10779c36a4c601419320a041bef004902dc28ef681ebe064802a5d06010fc201bf300b973505c842a290a89c1b28064841b3a547321a04e08541080419f406db105cc828107a841dbd063e82a4c8601066d9bdff98c8241001eb60f54818f807ac860a4c43f028bf0a38c2a667630618457e90ee103a970f706eb01aec09fb81e7e065e01fec061a01c3207ac01ee4663065c41ebc0a7982836064fc19800ed0a0a5a0f40a36ef061943c41ba1066cc1ba713f071676760b85e62b05eb41eae003e42a630a3801eb3060f82a1086010ea07fa81c3e2c28265c1eae00dba9004292c7e43418f372109bac307fec18f607af41bb713b0a2e03b13001eac7e8079e0197207f991a41c2a07aa81ebe7ff63d07ad8196b003d428e006cb41eaf0a2f0183a0e70ee16207afc28b86e9067a5ba02a150601739075eae5f98ac1069066ac594183d07a969325ce81006854c001e753c005f818a5007941964005f4a84017c06be8017b06bec017a5ef005e4ec801785b6006f81dbb006f41dbe006f01dbf006ec1de0005cc1ded006e41df4006e01df5006dc1df6))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x448c1fb406d0a19828307664bf06f983071801b6817a76f0a0a83803902a77067a81b76065e81f220c9741804197a07106f070005b8293906b0a0b81be40f60a4d44841fb20a1912f41be80a476474a0a0a01eee081f20065e019e80bd07c982f94a8183f061bc19ad1311220fa06681f0f307ab02e038172451700a1d928060090a09c1eed16d0a4e01a8282d06f8c3d429340a18c1be70a37630c9731804bc44e00194c5c12e12eb5ba065d82d4a102a354ef07cac197d06781ad51e019e50f007aa41f230bd1a56e98a8116c0a1c91f254e98ac1003c032150601066a81ded85ba62a042f401655018849829fe1e807b73b3c1ef307b9c297e0a4c0282506eedce02aaf1b30a0ec292c06fdd2981a3d07c8c1c33066908582bc707bdc0325cd012e40c932180432548601070b01bfa5b752e0e707098306793236a568106fec19a40078c581d07673628292b0a0801bb66bb066d4a95a9c5881ef4479004fc29267048029f81e2075735241eed84ca73a041ee00a48c1b6600ca942041efb06fbc292807ff41bb30a0cc297800dc98604192d6b70dc841805a95a8a1729ce81849721a06125486810bd07bb0196a07306fc01be43eb13a070a91c400ea0a3f8282d06ec419a706a0a4881ff706eb4297007dec28fc0a5881feb00dca96040372a18107fbea5f18ec15b2a97cb5b041eef6ae (cond (Nat.blt j 38) 0x17251275c1b2c01a12816616312a3690abcc297406eec7ac27a85c2aae06e8c1ba90a2b42d82a400a5ad90a6c44b1c804ec588fbc1bea067e02ed2a42af21293680a5cc1bba1ea06de01b3c1271650a5bc1bb22350a1808ac1e681a32c1fea0e3303902969071a0a0a7dc1c3a070f080a29850a1e819e70700a84108042130069ec1ef70b4001c6e071e8293f415320a0400a59429670a6b44a1bf04dc4f8fac1be6067d02dd294296b123071801ba606ec019b1066d828782a4069801a2c071e02961a4d753a041da3d75e62b043e0006fdc5f8283d17f06eb41ec2938079b5060c82810a4ec1c6c0029624029a81236f71321393e606f8419ef0b24a006dbc02dcc8c100b5327042e4293e070f45e02e01c6da4d973a041fbe0fd33c0a59c1bae141f2e1ff0a9731805e94197a079a41d7906ecc1d45e420a1e42837070c45e00069c138419a40fa068cb65f98ac10ef0090a6843f1bc0282c7fb101c3806df829390a9fc28e00b40c293b7770a7973b52b0400e20f47bd0a6002ad4f438060a5f83d9f9819651b70a49028297f80f4222065d1de45073dc2fc19a2103842c83c9ef01af7062e6172cca810828726ef070c019f8001be97650a0bc1b6f0030a5ec3c47fea325d6810a095fd019700a70f27e20658429200f56e90a4d02801c6177007106db41f8282d06f9c00a61700a4ec2937 0x1008242074f81d620a6ac5d05f04e01c221370a4b002049c0206b401c3dc01c49801c28a10060a2d801828a90050a2f001028e70030a3c80082a2c009841bc5e04fc4f4df85ed61c1bf00a5c44b01b2e067ac40a3f8213b074c0287a06fa81cbe1260a5f400c28fd06e1770a1d44f8df4606fbc296e06cac9804ac9c84f05e8297006cb419ea0f35e2543e84a41981f6f06cfc7f40372548113e5e03730a1e1ce01be806790490297b001b04f0406b8c1902a2607dee97721281483de132cca810739c1b3b1360101240690a7844dc9942967106801bf03c01d4c8c106aac19af0e40085431041c2c0640a1c87e01be20fa0a3d80343e828fb0f2781f6706613417213e201bb50828a74f206fcc4cc28fd079a43ec2974072d419bd13206cdc013d303c5d0a7fc1f74065133171084c828fc079a030fa1340a5cc5c99e41cb4066f04c41b36005f41c2d06cbc2932004ec28f4283f84f418c29bb13123f16c0a1a81bb83f00799819b10d97548041fb40fe06ea403b65d414f30b9678a8d754a041ce14f312c002aaf0a2b04dc28f01802a151810a4b030f708287f0709c4ac28f506ecc1e614e90fa0b6003c428f206eb81bea066904a800aab028a90c3ddc1650a18c296c066e01c6b362066a81ba30029390839c3d930a7d41f6a6c29b312923706f881efa134069f85e83d019b7378601d2c)) (cond (Nat.blt j 40) 0x107c9d817217e1e806e8c1ba9501c790a6d05bc29e2181ab306a9428eb2e52e60d87218053993ac5fc68daf078a1771d28185da74a04197874cb32a044c81f7d1af0a2ddc9c4fc1c252f701655b68f071d029af17a0a5901f224c5b44d078c5e05e44fc296016840193b0828b607df01976070d8193d060d81ab012e0c055465310e071cc5a429ae1790a58c1f21485e0193a06ccc1a3e13e0a4fc5dcf06e8d184c2405181780a5881f20445d84f428b40ba9328041a732b80115926c306ab85d8296007bf8f1751be2c1c700a6941afc0628029ab064dc1b3000c8532044e8293b1732c29a6163065981bf706fc41864066bcdf81fb70103d4609071b829a91740a4f81efc345cc193506cb84e4293a1722829f70fec8580429a406cac1b7d16117b0619c18e706e8f21f98ec10678c28be0629c03511710a4ec1ef9285c04fee9f98ec13ef36207ee803aea1410618c1b7f00828e1330a4d05b8293807bd8716d06de10d83071a04f829b10dba75805b90aec18f30083111310a4c85b0293607bd0516b06dd81b7016a13f12b0a3c85dc1aa406684c901f6e0a2a040a6bcad92d81aa0eb9f63b05af019e8cadb97a0419a0072a8ae01a7c063c00149385a42933065d41ef1084f05d0197e07dac28a506fa44b8292f16806dcc28ef4b116a0a4b44e05f44d44b028ff66c061f589da9c1bef422 (cond (Nat.blt j 41) 0x107707f3100720a980014c84811bf0095325047d86e5bbc1af106bc8019484c11f3974a62b043fb21201c8ea97a04ecc2aae06cc47bc0398c9417e21fd0095425047cb29f996c11a77bd3b27b80cba7380401018c1a6e0040b60feb978040082a720050a498300feba504006a06b0ad0610b10600c292807fb86f8694193f22423107eb87cc7814e5d6e98a81242a2e002b5e063601b02a81a5b22c2480a8b46feb75290460a59c1a7ffeb9329041c24069f01dae0e129d4e817ac060f41af3002a5f06859b2281440a8a4025d4841feb9529042962066e1ec07ac1d24075f9bc018fc01d1a61be0a5e5cc405c29d254190290184f06bd94bdc807a61369ce817ad84dc73a041ab6102b690a7fc186107cc81e620097323041ce5069e86dc1d2b17b6b673a921a04900a0a2641f5f07e6d545bed9e403aea541067a01c62070f03ae9d2010c1d271dd24c86811601f40b700e07907e55b611341e8606bb548c1e6706ab829fc072ec5d47d9498782136e4e8113d6af07be02d47c81ea874a921a046bf6a798ac10025ce060c01d216ea069ac00c6d400ce7b000308183600707fcc01c1d41ae80060abb002058c0246e0020292e0070a4bc01829300050a5b401029e3005063069e40181901c7e005065071fc0146e00146e001029eb0030a7b80082b6c01b7d906370191a13e16417f0a5942969 0x100308aa800c4c01f3f0030e23c3985ac00cc2650032c3a87c80102fc1a81840141e4eca5e63b04015100eba75040103a0294c8601004077068d40102dc1db900406df00103801ced0030bf281e80102c01abc0030af062d000c2065940102b8286c0050b700a75420400c2d41a6f0020ac069a400665913c80a70b90b05419c2d43e02bc2ac4075dc1df16f51f20a0ec506dc4317f068ac29b5b95e62b041daa065a88b82a201bc07c984cc9c00068181902c540f43bb29d4a41077b8283873b57e074d87c03f729e0106db41d732743dea81f2184a921a048aaea798ac10080a9241f82bc2c82801883c0f0a406367e06b981f22075f2172a4e8184ca93a047901ae206c943fb1d201077cc1b67225c75e62b06dd798ac10dc753805dec00870758c00829640020a0a401439c3941d83801e42942901f81e9c1ff07bd81ef423626016e1bf1a206bf07f01f781230a9940079103901d019740da841804282607bc9a1fd0020e67c007c0780a10a4072075542a651e01c96f687cb53a041af7062881af872306cec7e43148cdbf6dcf98ac1771001cc2841c81bc1e43801f01f81c06106f5bcc1af506bd81b391f7974e62b041af3078e187e3061d01b2e001d41ecf07307a0be07c07006d))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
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
