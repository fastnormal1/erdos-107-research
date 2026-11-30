import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,false)],[(2203,false)],[(18,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013c00dcb940403c03aea54100d00dba950402c4d8032ea5410039c03ea610100394036a61010038c036a608100384036a6001002fc2e802ea60810022000bc0b700ba9800401c036e5c4100500cb9710401402ea1dc1002e42bc02e61d41002dc2b402e61cc1001e003b71941001d803b718c1003a003b2d9410039803b2d8c1003900372d941003880372d8c1003800372d841003842f8032e584100f0bf00b98610401c03edd94100500db7650400c2d8032dd8410090b700b97610402002a1d8c100600a8761040101dc0261d94100000003c107400987630400ba00cb95204006600b985504006900a985604006700a985404006a0098757040068009875304007d00cb65504007b00cb653040000002f04025d940100000017c100edc430404802e6114101a0098745040600261d0c1001b4032d9141001ac032d90c1001b002e590c1001e0032e4c8100400b983704000000bf0402e60d4100400a9834040000003f0402a60c810040098737040000001f040261cd4101600cb62504050032d88c1001880290c8410018001d0c8c101e0074321040700190c8c101a0054325040600150c8c1016005432104010032d85c10000002bc100cb613040000006f0402e584c100c004321704028010c84c100600421020401000c8410100000033c10032102040000008f0400001fc1 0x40265cb65409040263cb64209040271fe4320904026fec4320904026ddc4320904026bc643209040269f543209040267c54320904026565432090401bffedc1090401bdedc610904022ffcb610904022decb61090401b7edc5109040229cb651090401b3edc4109040225cb64109040223cb631090402320fecb980402300fdcb980401e10fda9880401bf0eda9880401bd0dca9880402280ecb9580402260dcb9580401b70da98580402220fcb9480402200dcb9480401b10da98480401af0a985480400e50dcba380401f80dcb9380401a90fa98380401a70ea98380401a50da98380401a30ca98380401a10a9853804017f0a9843804016207654380401e80dcb9280401790fa98280401770da98280401750a9852804013807654280401710a983280401340765328040132076541804013007653180401690a9830804012c076520804012a07651080401ad0a921080401ab0a821080401a909821080401a708721080401a507621080401a30a521080401a1095210804017f085210804017d075210804017b0a421080401790842108040177074210804017505421080401730a32108040171093210804016f083210804016d073210804016b05321080400e700fedc50400e500fedc10400e300edcb70400e100edcb50400bf00edcb30400bd00edca50402c0372e901002e403b72541) (cond (Nat.blt j 3) 0x4aaae5d4ca4100ddf2d94ca4100de2e594ca4100e8cbffb710ca4100e87b2d0ca4100dfccbae610ca4100df7b1d0ca4100def2dd0ca4100de49eae5d0ca4100ddff990ca4100dd4d972d90ca4100dcff950ca4100dc72d50ca4100dbee550ca4100db6dd50ca4100dae5d50ca4100da7d950ca4100d9f9950ca4100d971950ca4100d8ed950ca4100af7fb71864100cbffb2d864100cb4ae7b72d864100a84bd0baae61d864100ad7fb71464100acfb719464100c97f2d9464100c8fb2d9464100ab7fb71064100896ea5d064100b98af2e61d064100a9fb719064100be7f2d9064100bdfb2d90641007eeea59064100892e5d5064100bc72d95064100bbfb2d8c641007fae5d4c64100baf2d94c641009d7fb708641007b6ea5c864100ab8a92e61c8641009bfb718864100b87f2d8864100affb2d8864100af772d8864100786ea588641008b09e2e6188641006f6ea54864100ad72d948641008ffb7108641009c2e610864100abf2d908641009b2e60c8641006f2e5cc864100aa72d8c864100adff90c864100ad7f10c864100acf2d0c864100ac6e50c864100abfd90c864100ab7990c864100aaf190c864100aa7d50c864100a9f950c864100a97150c864100a8ed50c864100a85950c8641009bffb2d8241009b47e7b72d8241007848d08aae61d8241007d7fb7102410099fb2d90241 0x40179537610a040177437610a040175527610a040173427610a040171327610a0404a7437210a0404a7432610b0404a5432510b0404a1435210a0404713fdfedcb690403b23fbfedc9690403b83f9fedc7690403b8fecb7690403b63f5edcb7690403f3edca7690403bafed97690403b8fec97690403b63ededc97690403b4fda97690403b2eda97690403b0eca97690403af3e5edc87690403ad36afeb87690403ab368edb87690403a9366fcb87690403a7364ecb87690403a5eda87690403a3eca87690403a13f4ed9876904037f3f2ec9876904037d3f03e6fb9876904008bf4037a3ed3e3eb9876904008bf003773ea3e0db987690403abfedc6590403fdfecb6590403fb3a7edcb6590403a5fedc6490403f7fecb6490403f53a1edcb6490403693bc3b2b98764904037dfedc54904037bedcb5490402f3ba975490403b43aab987549040375edc65490403e7fcb65490403e5ecb65490402e9ba965490403343a0b9865490403bffecb6390403bd369edcb6390403313a437ab9876390403b9fcb6539040083fc008980032b37e374b9876290402b9ba9752904037a370b9875290403affcb65290403adecb65290402b1ba97429040372368b9874290403a7fcb64290403a5ecb6429040362b9854290402b2b97542904037fcb6542904036633cb98732904033ab985329040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015e2616d8ac1013a25d6d8ac1015d2612d8ac1013925d2d8ac1012eaa0ed8ac1015ba60ed8ac1012fa5ced8ac1016ee50ed8ac1016e610ed8ac1016ddd0ed8ac1016d550ed8ac10158a612d4ac10158260ed4ac1012c25ced4ac10129aa16d0ac1014ea616d0ac10128aa0ed0ac1014da60ed0ac1011eea6dd4a81011f2a2dd4a81014c262dd4a81014ba62d94a81014b262dcca81014aa62d8ca81014ca1e590a81015dd0e1d4a81006c55d550dd8ac1013b15cd0dd94a81005bd4dd90a81015bd0dd50a81006a2d8b706c10069a58b706c1014e6d93186c1006894ded8b186c1015950cb186c1014ced97146c1005f14c6d8b146c1014fd0cb146c1014b6d93106c1005d94aed8b106c1014a6d93086c1005c949ed8b086c101392612d86c1010d25d2d86c1010ca5ced86c1012fa60ad86c1010969cad86c1010b25cad86c1014a50cad86c1010a25cad46c1012f92d261ed06c1010925cad06c10079d509d86c1007954c9d86c10078d3f50c9d86c1011d109d94681011c8c9d94681003d54dd90681003cd49d90681003c4c9d90681013c50c9946c1012fed93042c1012f6d8b042c1013ad0cb042c1012e6d87042c100fa25d2d82c1013950cad82c1013854e084281012fd0e08428100995505d82c1002ed49d90281002e4c9d90281002dcc5d90281003cd4dd88281003c50dd88281 0x10199761fb1ac10198e1fb6da81019861fb65a81018faa5f71ac1018f6a1f71ac1018edaba61f71ac1018e2a5f6dac1018dea1f6dac1018d5aa261f6dac1018ce1f6a5a8101aef2dbf96c101997b73d96c101adf2dbb16c10198772f996c1018ff71f996c1016dea5ed96c1019e19ba61ed96c1018e7b73d92c1018dfb73d52c101aa72dbd52c1018cf72f992c1018c7727992c1018bf71f992c1018b7717992c1018af71b952c1019f72db952c1019eed972d2c1019e6d97192c10198261f152c1018d2616dd2c1015e6a5ed92c1018e98c261ed92c1015d6a56d92c1018b2616d92c1015ce9d6d92c1015ea5d6d92c1015b6a5ed52c1018b989261ed52c1015a6a5ad52c10159ea6dd5281017fa62dd52810159aa2d95281017ea62d95281015aa5ed95281018ded9710ec1018d6db150e81017f17ca61ed8ec1014eaa16d8ec1017ba616d8ec1014cea5ed0ec1017d17aa61ed0ec1014bea5ad0ec1014b6a56d0ec101792616d0ec1014ae9d6d0ec1014ca5d6d0ec10188a596d0ec10148ea6dd4e81016ea62dd4e81016e262d94e81016da62dd0e81013faa2d90e81016ca62d90e81016c262d50e81016e21e5d4e81016da61f18ac1017aed9718ac1017e650f18ac1017de10f18ac1017d5d0f18ac1017cd50f18ac101786d9314ac1015fa612dcac1016995f261ed8ac101392a16d8ac1) (cond (Nat.blt j 7) 0x147d2af3611fb1b70098436059a14b05b8af0ac14e0489354a37016006864da00326148185c972a0470c97528044e58d44cd90a854380432a5ca01a8cb75a042809007958a568d1d4a9ceb56f461f31af12f6615252b52a90fb0c9743806632d0e8133f7c037d1e26265a04722a43aa00fdba405684667b5b90fa9728047b86a8d818f03ea0ca014ff66b2a30f50fdca8806a32d0e8100d90e1f05be1e462e57a37e13e0ea3a412833046c347a86998e13f0ab0a814a03c832dd0e010c87438043f6d0e010875438076df992c133bedb4219044a83f6dd6015c3f72160185cb42a042a5d4a015fe752b61b04036c56e3723380fdb8480478d6c44c43f6e0e010fdb8580403f6e5010ba3740f81ac5f043c26e3204fc5e45bc5aa0fd9838060cad86c106433c62a6220fdca38058e614ed8ac1a3cb72a068f25ca810fdc988056940214c081edb721906632dd28198db75a05d4ed82c1a9fdb7a046d42a5d4e010a97438043c48dc21d50601087410805506d82c1e654109065f2d52810a000cbf73faea81018b7b7f2ea8100ca7b6bee6c100c9fb2bee6c100ca373fae68101cebb7f2e68101ce3abf2e68101cdb6bf2e68100c81abf72bae6c101ccb6bb2e68101ba26372de8101bf7b2ff9ac101bef72ff9ac10199371ff9ac1019b2a5ff9ac10198b6dfb1ac1019a365fb1ac10199aa5fb1ac1 0x15643366e22722746641200dca83804afd1d45cdaf5b9401d90c014bc3e00f60bf00ca97304fa43fb28e0153a972a04fc437294e0100a8754042a1d5201caeb85a04ad42d81d98f46b404635f853a27232c6b826a63a3b0a9cb74a05cd14d4ad51ac5a5ad48ed9fcfbc2e83fb252010fec958043fb24e0163a22c95cb74a064f2dca812ac0a94308042cc400754320436dd520137d0a300aa802dd51411aa72dd6810002a5d5010a97548042a550e012a4010c94a48ad9bd7a5c99c912ecdfd494bb41a803f6d8c13003fad9c108be48fda95a848dd89c38c284f0a43ad3a5402947fc2a18ac042f6f55260645e63f01744281b222866c4b82ea72152237c3ea3b406e0087430041b802e5d1c16283aa23822e1a865a67800c98300577a7635400325cd0107b83b642a04f41a8d213d0fdc758050753c62b04291100975250404263b84fd6d6f4f9c5ac7fd98d2bcb85be13e4dccf84eac3fae4e010feb948048bd162d5fb0b7075399f59dd9d64ed90a81a3c872a041d41d8dfc1e4ddce0fdc8480419c03f725011ef853c62b041b97e97e01e2636dd2811ff1791fb22d669663742b61b0419821d0820183c742a0440baa9fdc7a07f990824112c00ecc3fcee44f52855841d4180aac5941dc1d81e01e41e83e405ae3b813c4a02e00675c032e0c813730fdc8380405ab3af0fb3b51391ed631))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1013b166a15e32e57293a72f32f16e306f17f4610a112247537f0a4328741a044fdcf004ea099fd784b8dc9ce9450c0060b9b912013a19f56fc21ef263204a82918dd8b4f7392ef2ed6bf06b17b43d07d13c4710a00139d6f92e1289b91dc81a8bb9cf0e62622001399f812a59ed6f4900b8647058d16907f8bc81d9042016bf11ffd2d478dbc5b87b1504241fe54109058848846f5b737306c4ba4b9c1a9adc5cc01e823c087540804019500c1012f91ad9cd6d488c76b92bf7291464791e56821d50a011be542b61b06632d528101cbdb8c9f4ebd5b47848d43f17fc04b966e43e0675b01fe008743205accae5c8c8bc2a1d0e010792b06f4008732004af4aec4982b401cc85c16e66aa72865da8dcb7a0468ddecb731904032dd541ecb751905d00b743004372d0e01ecb4219060ed082812bb1d0864183b742a072df952c118032d94414b2dc6fe5b0401950801fe542090401ac2200e752400371d0e0193c742a044fcdb509d44281fe6510904047f47a6345762786bc33a06e42454da0bc8ab93c1be1bd12a0a98a919d130dc9838050adcdafec9a04372e12010dcb85804372dd2010fda83804a983ac03b2dd41ecb7219059c99c13809b87c8781b8842ee1eee654219072df996c100fe4372e0e012e400c754504cdc2920ed50a81a8dcb5a06a371d681cb5e64b044ad2f4046846d622 0x13657a91bc43f77560ca54c9902c160c810e86cca0f5ecb75490402dd48010fb752804eb4372d4a010618de89da003ed90c182b531a0489003f991c1cb5e43b059c805256f7062ad69cbd512f71aa6b10a764080548818312d34946fa576bfb1e8159566f014fd489bd01d8753052a63633877c3fa5c62a4062a17f9481691fa990e269b73b25d52413652fb3f533b7b325ddde8cb00a8724050b8bc002a1d0c13a11a42cc34e6f53f69ff92c1419a8053a4fd49bbc1c401d9500152a5246303327763f4060a4021d0d010a2060f01b5eb5d84fd4bd4f00eb643057d93e10a94c9906c17e108732080421d4ca0138f43b25d4e412e640cc1de1090de05ec369d4a01ecb753906a772de8100dcb7405ba0371d4a01da7fe6b071d790ec100fe64505a80052a7dcccba5dfc1d0182e0fec98805af9880184ca9dd0180fb8c89d98f909d0bb19899832df992c1403725ca010dc9828043726160100ec9750725f992c13ba060c8c831d7992c117f73b767952b61b0437254a01c95e64b042a550a010daed1e43a09167a8c752a04017f46b14329d4a01c9eb75a0458c04f97b74099818cda9ab97c0bc9cd8ed11b86904bc4abadfd92c123b3ab12b1ab20372a16010feca880402ea15412f073aa52b61b044f437294a01caeb75a04047aa8c975a043fb29601121a5c972a048ddcbdbcd4a1d0681) (cond (Nat.blt j 11) 0x10bc07e0067750680ad361238085320805d4ed8ac1015b8c76e1a853e13b0f007b5660632c25261672297e237837c0b26f2015b4b76d1a713a07a56517a0649ca751d43bc189a2fd1223233250f046953d230145984942a8372dd6012270feda880436a0ca011fe3761fd0a40a86ee52e0b476e07600be5bf45064a9ef42a4c82010e9328410a05d06d82c100dcc79dba4afc05af5640fedb98044c1d8c5f41c14ec395840bcc3e0bec5c018fd6a50e63af7f94730609c182306085ffc014c84013b43b21ab93b542a064f150a817a077c12f1335320feda380462220f71ae2651af346c9e8cafe632dd681a3dc52a047c4031d48811ef0a6a9fec7a040061cfb19086413f55294f112db75c64b044a44c56853b61b07b1d4864177a2ea1b313213313423efe6421904057f2e4161063b8581cd19d82dce81fa9491f91f88df0de9de1d8848cb0dfe14e1d0a811f01a21241bd4eb00b8839c18aa43a932b61b040254c98195b743a0656d90e8195cb43a05ac4a9c1c4394057772c4fc66e0638818e063653800b6427056ec3f0c8474677bb3b13af76f7391e80fa7ef0fda858051a01842a1cca0185b732a0438098b2df90ec1dc6fe4b05b9805707254f55310fe53b6670a875280437e437637483b752a05d8c50f20bb0f6015b54c1c8818b65b22f84f252e0fb0dcb828058adaed453d537663 0x101de1dd80371914100ec64504bb8b803fb66201016c17edd996f81b9ec1bc96807a818de91a9001d84001062945fc6a109dfd4f0658dda5ae58acccd8fc4dc63a51d2ec2a1c4201353b1ce070e57f6060897a8c804e402d945813b50ae0e54e700b53140425a40f20f33f4060f13a02d90f02b805f65b97ab32f6b562707642080497347f25e62fc064f98e8e813a0385d904cbb2d042415791a2832b41b05ff0ec02a4381ba85e1081fb84cc193e082c858139018383f03ee7b607f177017c9395e9dba42a44085d9fd5ed50dcfbd38c1837001f43f6a0a013eb433060d538405ef6e63e8060b05e55d05d4af81fdbf82b41f82a46801f429c2a1482014f7017b5e89b915c85c8fe9fa05ec5cc187806198186223f3f43f27e67e21703ea57a060c85c52f85d4280af04e85e42905a419285be1667f4168017b1e85b8d5c59d45c4fe5f9cfb4183706699dd4cc402d90501006431104019040c16b02680c183e3f07fa0084302053f44c830179ccb1df1af95b05b0fd1f892c04c423ee104b805e677b6bd56b16b3f37e13e7060c45d01871064f9fddfbdeec5a55cc5a85b84cc500b7432044ec4dd3f84e04e405e4061bccc43725d60132e3284ac12d7786ba3a23a6ecb741905bed4844bc2d0c1c30ba0be0bf3690e120371d4e010c056d1647a33671add4c864198c753a04369d4e01)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4cd0dc83d83a8dd070076320045060bc1d5042016684001d94c014f100b65350418f47a800756d0c18f377b4ef06384d67f0018f01267ac424018ed9b42a194a011b407d6b056a4a00fa87380418e7521a8fed6a04b24a018a58dc6c439c1a01e82a5cca0100d973205594035d8dc1063a818e20fed638053968f6d8a810a87538053e59cffb104241062d3597b12c176da3d652a0405ff66562d6bb2200669440d974380419a2341bd8a018e60bc061c0186638ee86cc52fe0b433e338edb642905b1e10741e3018a819b206d54ca8693fb190641019818a1ad8197e24a1fb3b60d8743804cf4edc75a7765061dcecc36a5ce010da97280447b5437267fec520905d2594a8134062263a6b00d96438047d05d9a9419770764308072d50c2413ad00874360419a44a8739642a0418771264fd4f9729641a055e8032d054100cb51105fa1f93fb1442412b5749651a0765bb16c1017a18b98cda907a4197e64298bdbfb188641209ec6fe5b0419b3060f8182e1701365f952c12ad76d32306294182543701790196a5418ac0a2326320db6e54b07b6d952411a6060d06a00fec654907b1bd52c10609de9c05be065c9cf0ed13f0021cc901008752004182c3b80f35e8060981972341e8ef13d8365d4a010853108047532b75c43b0436dd4a014642e4060ebb1bf92c192b731a05cc36df90ec1 0x17a87f86f86e06ba66c00b8613041ab7532b61b053e12891e8cf832dd4e010cb7328054ca186c12671a91e80618402e5cdc1063d01924262067fe4cad82c14634bf4b74bd754b61b0519bfb2d52411e3060bc2150420137374325d4e0198cb53a049eb5f64b045910dd9b599599c3b260a01d9eb53a060a5d068113ca8d932a041929002065b00065a43d0000753210401d4c8c1063801962210e10d92b8b009752404329d4e010608018300097320058dfb2fd92c15e80da93280418a3a9cb43a040068bc187507f325410a04e99d52586c120047c42e4a41dff367b2de8113e01a89afc7f0019085c1062cc391bdd6c41937064cd4cd3960e590a81068fdec95a02b01c4e8365bb12c10d975380486fc6fa0da965804f84efded6a5bb12c10d87538060f658a81d8ea97a043fb60e0100036a59816a80d865380436594e010da653805a8e997b12c13a80ed8738043f61ce01d8ea96a0763fa9a8133a01a95aa8e842bc19a06fb2600b0669067cc7d126b76e3063dc47b1064fccfc484357d0648c18fb4ffa3dc62a05c0783b036c2806a30ae667067c506e10da873804193c33c0feda5805bdc8f07c1acc18f37ad00a873405cf82a819f0060d8180c9d042813670a832080443aa593e018fc0a5320805eae97660e810198d8d5a859edadc18ef7a77650f30746f10d76438042958f819e8) (cond (Nat.blt j 15) 0x5af3fb6d9241060fc18274c5950fd3cd8ec9066bcffd5943b6a160101bf5cac1ec19bf06ac4187b4f316106694f2d1bc8d53f5ca4192972706acd7182a50ac48ffb19024116b1662a413f0fb061d98e08d97e43b0419ab066a419a7859732a0656dcca810649c594fe460bf01c981d819ba06ab018764ee13c066803adc89c901a23304f93b036a5d6013f70bd1ad4372af4b6dbb12c127e6320f50668adcb106c1a5db72a040071141aee065941969066d41a7900b65450418284780e373afec653904186f3e93ff4e74f30bd144d428c18ff4e5065e53a53b43ec4e1ca58c681063b806fd06d1819b138806a941aa3277225061b53dd3941a751332260d8732804197612e3fc0d97328053843064d5c9cf942e50c43ddcad7ec4802a0032d04c107c0eb01e9c7061cc3b518cf8c006ac8193e00873220406e80664803b6e501066a41ab8246069f41a7b7a30638dfbfb6d906410ec0b906190ef9098fd12f05f03a47f4f981bdfd040065433043b002d9510100192b3707f343500c06306acc995dd019a447206d4f00f3622061a07e43006543204db91a50cc0062b19b129818b801d066849063a6e54c8641009853605e4e306ab939c0261d4414ee06d1f30683ea00cb74504384032d90411a34e83675fa0629bfb194641b7c654a040722067f019e855806aa08e8197900fecb5041868 0x139cbc88599cfb1cac294fe436dcca0112a36dd6813e64fd066e4ac0194886dcf186c1320003941901b38068a41f81a15d418eb5365f992c142e57007806cfc1d12e0fcd3f018ec063a13d8bec1ab52e97f817727d6f0474fec6109041b38067f418b54c19eded97219043a01b6366c1dca07e8f95c8803b65d41d75e64b041b37ec63219049e6dd718ec13f42f8a8d752a047ec19e30b866101ea42f01b3d46c17806cac19ac065b03901ab85a6067b8aa436a54a015370d953280470ecb4380439c032dd041223ec7f64b057a767b1d681752c61b0400b40a10bb2aa0bdd9eb75a04193d3e96ef2a601cd1dfc2c81a3d441ad556206c94addf993905949adaf81b27067b018a400874260419bb067d418b5062dcba01941b2c0614a53e04eb06d0629c1ae1062cc4d819d38432a5d601710c1098a7244321e9063901824061d02dd9f98e25f2d0e813b92760ec972804a952b003fb25412a6575e97f64b0419bedae975a04a943694ca010eca5280697250e81003bc6fd1a6a365d681edb610904e918b589d2ee9765ca81065d819b2528731a04076f6c553206bd4a9ded92d04d48edab819e606298ae5606bf524763b14bc52e6b66b43fc6e01ad061932dfd92c1063d44985a46e0aecedd2c725fd92c1066c8cedafc9b0559c401c801f9dad2391c88e1a067881ab472a0f3061f948043f8)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x14ff49b06df0cb8183d53b1bc2e26eb0ec0eb0ba4fd43856341584d801afa06ea99de5f710e8143e1a32e42e6feda7690419af00306de54e10cddc02fc1a6a00dc980052a498c07a6341b77329060e14d86dcaf41a680bd5b46e60e70e60b54f8433730064a0192a064b165b073e0a426f066c8a065d81ba5672b74c61b04bc0c903b654a01067d022621f4432468001a650ba5a96b54d1cd3dc19a94257710e810ed9828042a54ca01634a9db75a06df710e8100d06db8c80182f52d1ae2b4068fc2d16adaf42f82f42b13bd0a94d43b65d6010648a5f7192814b74631eb4b346b06684077a0b15a806dacbf4182c52a1ab2b172406db41a32063a81a01a22068f018fc063f8cbca069b96901a2a068a00215098152d2e00ed98580403260d41069ed2cc196706dd998e4cb186c1984c61b059f663710e8122c4e832c2320fed95804842195db72a0407710ef06d882a15ecbd0182306d901a29063841a330ab0a306da81fd38cff81c94855fd49c688c99f063dc18f5063ccaa01ae0067e4ffdbec1b9e47f38c343d50e4fc81b70731679500372a5c173413600dca52045067ec0294c90107ba5cb43a06dcb186c10f10f801dac3a41a01b3c068b42881b15e418ef60643357507d06d901e52f4fe148418f1063b53ecc801aba2ee7fd17c2a26f54791c1b3e0688c18bb6419f3203bc1b6a673 0x1326063fe597712c11770a965380419e9a96dc4b047fc006ab5f06dfc19695eb06e841ec8edfcce067c548c791784c881abf00dc972045061e158019a2063a819b200c6403065f150e8129fe16c9a068f94cb106c101a06df01d88d9fb89067b13f86fc1aa806de8196497db43a041bb64ad5bb0e8732804bee5d7712c168193f6b5edbfc4b0418ba4f697dc54a0419ab068a51bad97712c1532001aa14c1b73064f56d4bd83d94c579cbdcb8007ec06a803d41932481b72064f01b819d6e88069b88b96d0bd4187a0d2b96063994d9be819a62f8068996f1fe14c1798bd8bd007eb069fc3d01931441b71064ec1b5fa52fc1996e47069b48b56cc8841a652f406abc18790a76438041b721c1bbb6a86f86e00dca7280432f7067852ad35332f50668e9d710ec106889fd14b1788bc8bc00060901a41a7b341b6d064dd6bc7f41a6106ee1afc3b65ca010ef064b01856d00214c9810699c1b6d00c641505bc9a88031885412257bd54bb06b91a25f718e812e5f71968100c6325040318c5c152700c652505998197866257c57a7e0068aa5f714e8100c5313040741b7e330060fd4f46f8b908087f52bc606585be401d3701b7d32f060f94f06f4b8c1a6e0e35ba6ec0ed0ec0bb4fe43956445589cd8d841afb064c9cf09842061f12411d0197e2e8460066c8b98400673b260069b43896e4192d) (cond (Nat.blt j 19) 0x11660cecc1b41a2526e13776706ae44cc2e89dc0060e0182a06ff41ae207e065f0a841aec06ef819a80ba62a0cba09e95b099fb6d9024106b00606cd41aea07c06ef019a65fe26c06ac01bbe0b8060c01928564972c41b05d07000406ccc2d81ae807a06ee819a45fc06353c26a06ab8cf41bbc13d065e89d15894f89d82bd8881c01ab60d899c06f734972c51b0418fd3c1a6d3981cd201bab065c4199724a5390a60a22cc001ae613b065e01e01bb8066882d01bba2725600ad62006e06ad07f49d17e8184cec2a52dc1801edd8019a076a063067c94e04001ae507706edc19a15f906033a060bc1bb90b313a065dcae14949cc2b0182b5ff06d06acc1981a2953b1fc102a12d9f73f752b41b0486f65360648ad93706c1078067bdd9c0074060b148818c1a2606406ff41ae2137065d01bb4065f82c02a57f01a81ab02705f6754d89901aa8337620581a5cb9ca84d48d41920063e0a069a1325ca550681a95dc4b04606e90196a7d0c653209040259488153007d079fedb41906576d0e81001abb06d06eb419775ef33013056b62133132f1a2067d40064984d8006ae41ac1bab065d57b48ec1a7f7216819fd0a7267514b4cb818b306fa0de819a37a313896dc54a06db71528100b510505ca5946810a964380549bfb6d4241a96db5b040069941fc1ab106306e8c196d5e5314948cc1a77 0x420679998019e42777ac7a2071d41a7406dc01c24065d81a6a067809d14f8af95f09c47fc197072e2362ff007ac18b8062cc1a73069ec1aad06dbc1b3106cb5afc1c3a066b4a9d4f4af55eca17700d9754047f4365d520157b72b7270d954380420649819bc46b06c889b418e0017f57dd7ec36150e010854308049ab63aa56817ee1fd066820f65ca810018af541b66069a81aa406c91ad819a45342b4071c41a7206ca018ea2ab065e0306ab01b47c425fc1734f15b6001a7106a8c1a3f1b823206384187906bf47dc19b55a71f2065bc0062b47801aa206c89ad01c2f27c06d901a68066894c8ac95c019a606cd01a6a069d818f4071bc210c4201069bc1bbbb9543190436a552010c18ad5afa97cb5b041af0066a818fe6fc5f82610018a81bb381b3f0698c1a7d6af065f54b4ab41c2a277070a1af4032d4841069c099436a5d201063cc906fcd7ac36a59201262087430804197f56b7e71f0fec52190419a21ed27083d952a05ce594a81d9ec65a0419a1c654309057e801b10699c18ef23a16f5f9003062d8008187d1ff00206cc81a360730028c1be306f942fc1c2206b9ca065f4032d08c1143060d8192e56a56600c6413042d9381acdda41abd006a8182c060e81aee06edc03fb114106694907f06efc19a962126f06acc1bfe06b8c197d2a2060dc1a370bb2e90b927b56d268)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x15c1cbe0873108041b70065d90cd5e0a5dc91cc9ec01c7d7a0067b819a8159d81c34065c19b11943a1d0e010775e95e5060f46067ec1b2d07a4ea5b716c1069f20ea58a81773014481b6c1e8065e81978065a17faa771968163b4b20735e5060e490eda83805fca0ea54a81069de54b706c100d072d01d0c420142906de81b660bd97dcb5a04196566197db54a041b01832141970543610b07d950c2410f0069c97a950f186c10e10199a5f195281067ac18a106bf56ec3b660e016feb52c10b06d4b706c1069a8006c1f90debc19f17b3068ac1a290689cff99858dc1c21061fc1977769430065d55ed6d56cccc558d5cc19730ed9738042e8006a1f706dec1aad069fcd7ad067bdec4a882068a41a2763f63306ffc197527c1e15695a72e9001a4c067b8a843062b0284c9d506810018e006606706a90a067b99a01ab67aa6a006dd8706f9c1a7c06de0525a918b019f810b9818265660ee1743250dcb73805e9dccad86c132506999fe80062f418c7c4706acc66a1067d425d50e0162806a8019ea664067982f01b227a667c06dc8306f8c1bec070c0206591de8d88ef47e04d84f589090018bb061062f01887bc57a50679c9e97fc9d15fcaac1ab167f067cc19f7627069fc19e966367b06dc436a18a0106f841c2e1fc1fbb73c62b05e850acc81fd44ac1c6e13233f01e1ec7c1a7c 0x17754f34f177b06da427e177d065d5799ba43067ac00f3065b42a97d02a01be206989dc81e5df9af818b47761418b25ea4b763c4ba064932dfd96c10a3067a40070c4196b06f067881ca006fd0b30a06981da1da81bb00818b0063009f43c0196a0a7063fc1b42941bbf068fddbc1d9dedaeddc42881bf37730dc973805d881ba600fecb7041bb9073d0eecefcc0fed94805a48036e508147e5e34b098eb54a05276800feb55055a52fd353f2dc86414b0063f95b1b80007f070a09d018f7065889d419819b906fac3725520100c97510418c1ec1bb106ed41cec00b9753041c7400fdcb3041b2358ec4d8ced403fb650163462e00dc982057ce6372d681edb6219041a2d983c62b05c8a61718ac1b75c62b0419ac72a0fe9838041b7306deda9c946e5b30b398ec54a0402e5d04173700fec55054e12bb6df952c1a3db72a045eedcb146c106ad4bec18c1b656adedb6519040064b89857fc1bfa00fec65041a206247a06feedb652907f994864163262e77a98dc74a041b2500192906ec81901b7e2c197677c0dc9748043b65d2010c19aa066a019a462e12a624067e81ca911be9cb9dd9f06c8a637152810019250c19f86f0975c62b058ad9fddcc1aff0019235f41260ed9848044a19f4031884c10688819ee06da25d770ac10028c1be5063fc295c00eda950402e5d541065d03b655201) (cond (Nat.blt j 23) 0x1073b0196c06ac82941d3300fe655041967068fc1b7f4a10608c02d948017a8068890890981be44e77e206fb1b9803728c8106ce41bf9a3c642a041f8187842e07d93b742a057bc0071c44bc19ab074e419e8403981d6d0b106ff01c20068981b4185e101a3406a90196606181e91ea9ef1ec1ac832a5ce0106f9dfe58f4186506e954fd498a6ab3aa32d52814205c193000193d071b839419a82bb06a79b064cc9dc1d3606794d0e306fe41bfd074d01c33070bc1b6f3803fb2cc163c3f23fe00dca8206a3725e8167467a4f2071c41a7806c06f4f4079b54c62b05ddea1f18ac17aa7ae06fa9bd01be028bbc4067c1fd802a5d101078567d97e65b0418b6148c0183c0019a0064d4acc9bc19c2ec1bf1074b12e17f43f5e841beba3d842a0763b1528106c28dbe8f65ca8112e060e0da08b01bb20b006f6fa00cbc19a16a306f8c1cb5069f419f17ef6ed4e600193007184197b2ae06d881c2675138192626a0b606fb01bf00749c1cb0501a70063f9e89de1eb14813f803660c8106efdbac372d52017a62e5fcb52190403f2d4c106dc9ea803fad5c106f87f95086411d7c92fccc818819054e2d8ecb7a0436a10e01064b3b2fd96c16eb067bc0065c4a902b81a6676a06ebbfb2dd24139894180f9c0065bc1a647e277e065d979dba84067b00065b82a41be3062d418b35fb0698c18f1 0x400c1d2c002074c401791301777c1bf01b1067a1b67a59ba915b90075436058d04c4dd801d4c881067d9be01c66076bc1c38074a819e006d881a3006bc9a899f801d500810a86538043a194e0107084499fd41823060b60e594a81061e04981aa206dc06d6d0b706c16b7a8ed96a043fa1ce010e87408043aa1ce01e8fda6a06a1f6d2c1a65dc4b043c60e994a81004805a46072e4b66a066b819f8730241c32074b01aea0e8753804dd5aadac43b82070dc18b506bb41a7f061ad9bc1a770fe1b50019a4067843f81d393ed7e67fe32506adbfb6d0a41119b6a5b6d2c106d89aa83a0183a003ec19a1199945066a419f372b070b41d290749c1ae5065ecfa843716ad0ea0c1c337e37fb060ded0b042c106d800065c458840dca49ccaac18af06b9c18650f8069c46bc0067c01c2a72806b881d24060c1dc01c3406bb8016008617806edd7f03e4cf9b841c2f075e01cf5066a5bd46c019a766706af5aac5883c9fe40071fc196e0f6066e4197c13f2ec141bb607b42c11b817edc9bb6dd5241065e4197766d42342f081fcaa09e1ec5edd3d418ab06fd51a8db01c295252790a800ba83d0197666c42232e6ac00196b0f34290669cea89e99accb5aad0840066d4b9cba03c8196a0f0070a01c262da88192ca97d65b04192da97dc5b0419b66b8071fc1c7d06a9803f7294100ed653041bf8))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x12062ec111e8196f0c36d90e01601b6a26d6e02e606ee85d05d4016f1b80607256ae1c18f906cf4610baa16a5ce81477064f018fa6ae064901be206bb819283ae6be06ed09ae5d3706c1006d46d05b1d068a9c89aaced0406cf0ed418f60648818f872607495bf955790a8532805dcded41aeb26c6bb005a9b067c02063d9c817e93d41d230774787726fc577005a4cfc1a2c723074881ca5071f4a43109b851dd28c33a46ef3fb005a19068accf9bf9a9c1cff06c8819764724750019ed6059c1a2a6fd5f74f2201d1dbc1ca3061ec1cfe07480ae1be58f15d1dce176d9281070883fb6160109af41aff066b59e96b801645419ea33a0689dbe97d13bc5071071e01878073f4e891fa976d928137e0a5430804fd019626ec06bda8f61ca81005801a2345bd99fc1c7c061e01c785f0061d01cf76aa342065d1ac01af80669818285a912f6752b106ff18d5db0013f067f506f567e3a7071ec1a61061dcc15aa41c775ef061cdbe48f04e89807060a5dad9fc2a5d0a01170633064c801d084c11818f912c06e8e0ea5ca8120013b067f8c6a56f15eb061bd7a41cf206efdbd41c6d071a6552d8ac106bc9aa88dc8ee5f6d9281068bd9e45ad8b8192d064e6a36d9681063d03b6a120106df612a5ca81972dc1b040067dc19f214ce81a6806bf81a26062916b41c646a406b919d08c65d370ac1 0x15232ad070841b21066dd3bcfdcfec41401b83ae2211c1cf406e901c6e065916cea7b2de8156b6b9073e41be106c8419bf4eaedb7419046ec192a3f4a5db73a0539cfdc0081c34002073ec0068a46c81801a750a33a8068a95178067b9ca84f01a206bd66006bf01a3472e20036e550100db95606552d86c100d985407657992c17b9061b4de81cb5fe64109041960001f01a22069b991ab3a172306bd4e1350619c1cab064a4db819ed0679d8ec18bf2f2721066e41a2d0db54380466ea064d8187c073981ce200b7547058941871626621a5cb74a059fc36950e0167cdaeb85a05ec9aec1c62001d87b819fc069a131a537b6fd06bbc812f061841ca50648c19e1061c490689deb4bb1bec19b36e406ad4025d0941063e96c419ee152d43073801cbc4ae4ea061b036a14e015fb67a0019f91a23786fa06891ea81aec1419e657b4ea0db8328041db5001c419f70698ce074a4680dd87a41d216f806889ea01ab05ad067a81baa0658802e5d0c1066ec03b6e901128061a802a5cd012e46f3066ac1ae73606bc07880ca1d0281532740b05ccad82c1071992a436d4ca0100b7537041dae7fea8cb73a04d841b7156485a932a055895941c7edaeb75a05594b8959a972dce81005ccda46f01d2a2c26eb06af419a1178177005c818c6ec1d332818fe0db743805c9dac5ac018fb06cfc1d28) (cond (Nat.blt j 27) 0x4f078957d9cec21d0c6014756f36fc5ae068c81c2606d981bb6069f81a22778062f94a14d01d2800dba3205b814fc1cb50609418b907484b72520880f90f994b07141ce5072b57caa7fb5e81074b28f5d4a81a3b642a04cb54e8023e062fe632dce81074b07e4006252163917b5b1062f418794bb065b41d2b06fbcca41cef32a32d001ab50e3069c01830069d81bae074e01b2e0639b9950c6415fb7b5839752a057e58d803b52ff007543105b8c02351ed236701df7078f81d29065e419a306ef5cb51a1b99df41a2506dac1dfb4c1cb9061d41873061bc1be90d6841d3106ce419f5069ddbcc196d1f24fb0cb5328054801d4bf16ac2881836001aae2340698c7ac1d27066841b69077e4187106f941be7065dc186d078841ba1078c01d7a0be00753200419fa177071b886f000db743053fcdefb5fd92c106cc1ed01e3f064b14c2a7710e8175dc43a04bac3aa4ca01a9ed75a04b94af418a42bb073b0ae569c022c1e3481c419f30719c1cff2c196f0619482bd98db73a045383b694a013ff00a95220419f4fedb61905688b801ce7061fc02261be22706c3b4341cfa18ae0ade576dce810edb7580419ec071801bac3fe2e7066e81ce032e2f057f2b02b15b3067c01ca44ea06098bb01c802231bb224068cca76b073dc1bab0659d6d00214c881060881dae2b30c19eacb73219041c3d 0x1064a83faa0e01074cc4061ac1e35073ec2a54c201773068901a346a7372b82c61b04006ad02ad0c87cd5d95c81970069b01cec069a826150e0100854320402150d8172e063e41cf7772a8ecb5a041d60063f01a2e07598db019e057c30828b00298294a801aaf27e42d0699c1ce756d163a3b752a05ee87b418f2074d9997b6dcc64156f16b065a41ce7076e81a6d0698cb062c401d50c0100b75300418b1073bd8b83b2d4e01678063c818f6074e81d600679819ba4b0a3b542a045a2617192c157421cdb6d7992c1228f6d4a81362b52c61b0402752730ba138181a3c072f81801e36079cc1d60074e019b80678819b6066d189cefc021d4c010629c18a90739c1cf7060dd890ca1506810854208041d019f308ded5c4197d53a53b009c41a26068914e4580006ba81d81d43e1b100372dc0100dcb72041a31075a41be153f063844ec1d2573f73b074e419af2233eb22c131001a7c0b206b9c3d48901ae2299f41b38119b96e1df818f66b4065986b81960064e03fb6de013b5071a4c90031840c1060b819fa234001ae407006f0f0066b41d35074e41b6d06ef41a29062f418f3063ad4ec1d21137065fdce01a3966773c072fc19330daac021d508172c072b81d2806380006e06c43da5db74a054e019326a90bd95db74a0419e5323065dc1a6ba3d982a0401fb06af8fc01a81a720ec)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41d2b065bceb88d0300b75250418ba062e01d3e728065c01a686e8064005b85c11d49f41db3076d41aaf074bc1d313c19b1b75c61b076dfb16c1db7e65b041d3a0975108048b0193f6bf06ec41da922d068a68edd0a81009e41b3c16a168075b4a81ca41829070bc192f078989dc1daf2a706a941aad06f841af30dc7548049ccee9acc25d48201066a64ed94a81ed65209041d3357198d654a048c89ac183400ae85909cc1b41aa307494e069fc40697b2576074bc1823064cc1af306eec1d7b07a856d0ed5d53186c1061f818f093b752a041d3d0769c1a0006ccc9c01a81aa0073d029102c6077cc1aa4241a7c066901e7a067e81da8064e89ac1824070981bb872c98dc75a06a771d681074a9bfd6d04d65771d281075fdd0b186c1009ac2e86065fc1941a7b073bc1fcb079d450668c19f557500b6425041da2364064c9bec8e44c4de81d7c73f061d81d265b077fcb7421905ac81b41aaf0ed953805ee001382677a60dfdd6a01ae7002d44dc9981aec2af064881d660605a01037a50db753805fd56981be352b665067ec1cb7075e4fa47e000b326443a57e064801d64781a74073a01e04067b95b81d7c075e0cf8192e1f71241cdc41a3a378072b1fb9fe11cc6b800b206aec3c50e55e41aa757d00feda405c069c81ce6076953b62b05f956a3db82a04a065e019ea4bc075e01928 0x1081929064ad0f0f8818734736ee474063a402e01af12f16e6581b1061c1dbc23b9077f01af00759030bf17673e061c97b81d2633862b072f81cba3be4363bd060c002bf1b025612e061bdff819f7069a41d81df70639c19a76ec2ae061c401af32721db5ff41abc06ad179c2841f80181dbd0065419a200532300b63250400cc8819a5002065d0006de81b2f2b71a81652ff40c80e07bf01c73068a419f9261067cc1c6d074ed7b51a41cfd061ac18670719ced02d81a733b87f6766b63dc2b065cf70ac13b306acc18ff06a9c2a5cc2015bd07700743020419eb643c10b045fd7f401019e50051a000965420401c5fc025d510100517d00975460400c1bba002078c84ac013606dac1b202a81790a2081eed232067901c3e5be43a073b8183c060e01a643a97387e8066f01bb6069f018ac2ba005e0a9c1aff0f617613547c47d0a106adc1d31074e41e2c06afc1963065d41da754ab9cdc2a0a94197b060dc1d35076fc1dbd076ec7c81967065c41daf075edbb4f5bd5e11c1cef1019b90759568c196b27d076d418e598c654a048ef6dbb16c16e1075f41a3353306eec6f48e48dc8e00076b32dd48641069f418bd062ec1d6172b438520a0402a14770f017006be45c8aa09fc1db506ac41d33065d47b01db9065ac2881d2f065841da9256dc1ae55bb062731060c41e30238064f41da1) (cond (Nat.blt j 31) 0x1077b400cd00a985004006c5091cf07b1711f307a067881e2a060b8307adc19018b40dc643804ffd8b81e3d62f073ecff91dc1871007493d8e105bc1a8c181e081f1067801e28060b01eaf2b7175098b8bbc1b2807cec19e8066918b41e38073e81aaa476136061c0ff402c1bc6481a45b47c01e019bf0789d184192b7f423d7746f3063d40325d0c100538183f0040737290061ec060e80147ac1825005064840141b4596a57192c100306f1635400c8068d400873b700633c1e416006c1622f374199706aa4031904013c1e2e0789801d4c9c17fc4c18f7401b7106dd58ada942ed1d4a900081a41a6600207d98006dd0cdc6fc19df2ee1bd1dbb81aa42c1e2a07891fe50a97dc4b0418f306df41d35074fc1b7100c651404019440c1075f59fc21d4420107ab75c41b0400617c4dce183064c01932463081d300719978c1ef6063c1bd4182a6f8070d01a3e01e06cfc5d4187b061e4fa1bd11e418ef47a00b98cbc1b3e1b71747c4076881eb8081e7b061d882ea775241e223bf5ef2eb0e54385fc478074b0f8ccf8f918c41d24004c9e076841eb7074b41c63204001ba732d38cad3a81a7a069e01e20077b019fc066902e81da0001ba606cec4c8cb04c1c21b06bcc1d670c1c79070ac1d2b07184bb57e54841ae15be07bc6a5f192c1063a85060918a04b54904b801c4c01b39605bc1875 0x10020c6a15dc00c69918800c1b3f0032891e300268f76501c2cc142b03225201f068c5a92a90c69765ce810628d5c40087074b0009d066dc0081dfc0045c181ca000cddc180ccc00c5438004079a00101e2f00425806400406e459bc011065bfc0105d92880141de2004)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2203 : CC8.value h 2203 = h 8 9 11 := CC8.value_turn h 8 9 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2203]
      cases h 8 9 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
