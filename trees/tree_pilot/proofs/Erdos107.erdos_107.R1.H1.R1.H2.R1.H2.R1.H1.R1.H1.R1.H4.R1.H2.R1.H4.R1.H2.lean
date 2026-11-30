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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,false)],[(2203,false)],[(18,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013100fcb6504012f00fcb6304012d00ecb6504012b00ecb6304012900dcb6504012700dcb6304012500dcb610400c48c032e18410110e200b9861040140371d94100700db765040143ec032dd84100b00d9765040242e002e5d84100800a87630401802a1d8410040a60098765040000000f0428c0261d8c1003e8032e54810029002e61541001d802a61581001d002a61501001c802a61481001dc0261d4c100380032d95c1002f8032d9541002f0032d94c1001ec02e594c100600d765004010025d94010000000bc10087650040000005f0403b71141001a002e611c10019802e611410019002e610c101600a98440405002a6108101900987450400a200cb6470400a000cb64504007e00cb6430407402e590c101400b98330401802a60d8100400a9834040000003f0402a60c810060098737040100261cd4100000007c1009873304006a00cb63304000000bf0402e6094100194032d89410018c032d88c10000001bc100b962304006b00e432504006900c432504006700b43250400650084321040063007432504006100743230407c01d0c84101d00643250406c0190c84101900543250405c0150c84101500432170404c010c8541011004321304000000af04032d80c100c00432030402001c84041006004210504010010840c100000033c10042101040000008f0400001fc1 0x1009c715084241009bd95084241009b49bfd0c84241009ac9b790c84241009a49af10c842410099c9a6d0c842410099499dd0c842410098c99590c842410098498d50c84241009883fb2e601009803f72e601006f83f6a6201006f03b6a6201006e8372a6201002dc372e9601008d8372e5601006d03ea61601006c836a61601006c032a61601008b8372e5201006b036a61201006a832a61201006a02a61520100898372e4e01006903ea60e01006883aa60e010068036a60e01005f82a614e01005f02a610e01004e81d950e01005e036a60a01005d82a614a01004d029d94a01005c82a610a01004c01d950a01005b82a60ca01004b01d94ca01005a836a60601005a032a60601005982a614601005902a610601004881d950601005802a60c601003f81d94c601004f02a608601003e81d948601004e02a610201004d82a608201003d01d948201004c82a604201003cc03fb7141003c403fb704100b00dcba40400ed00edc950401a800dcb940404403aea54100f00dba9504034688032ea541004b0032e6041003f8036a6101003f0036a6081003e8036a6001003e0032a6001003d848802ea60810022000f30ff00ba9800402c036e5c4100b00cb8750402402ea1dc1003c803661c41003c003261c41003b83cc02e61d41003b03c402e61cc1003a802a61c410029003b718c1) (cond (Nat.blt j 3) 0x100e97b2d0ca4100e8c8caea10ca4100e84cbae610ca4100dfff9d0ca4100df7b1d0ca4100def2dd0ca4100de489ee9d0ca4100ddc8cae5d0ca4100dd4bf661d0ca4100dcff990ca4100dc7f190ca4100dbcd8b2d90ca4100db72d50ca4100daee150ca4100da6dd50ca4100d9fd950ca4100d979950ca4100d8f1950ca4100d86d950ca4100994b9cbb2e61d864100cc32d94c641009fffb71824100cb3fb2d824100ca89efb72d8241008ecaf4b8ae61d8241009dffb71424100c93f2d9424100c8bb2d94241009c7fb710241009bfb719024100bf3f2d9024100bebb2d9024100782e5d5024100bdb2d95024100997fb7082410098fb718824100bc3f2d8824100bbbb2d88241007f0a9ae618824100bab2d94824100ba32d90824100b9b2d904241009fae60c4241006aae5cc424100b832d8c424100ba7fb08424100b9c8b7b708424100b97fac8424100b8ff2c8424100b87b2c8424100afff9c8424100af7f1c8424100aefadc8424100ae72dc8424100adc5d2e5c8424100ad7f988424100acfb588424100ac7f188424100abfb188424100ab77188424100aaca832d88424100aa7f948424100a9ff148424100a972d48424100a8ff908424100a87f1084241009ff2d084241009f7d9084241009ef99084241009e719084241009ded9084241009d7d5084241009cf95084241 (cond (Nat.blt j 4) 0x7faa5da4100ed3f6a5da4100ecbb6a5da4100ec3b2a5da4100ebcfb7b721da4100eb4d93fae1da4100eacd8bb6e1da4100ea4d83f2e1da4100e9ccfbb2e1da4100e97f6a1da4100e8fb6a1da4100e87b2a1da4100dfd087b661da4100df4fffb261da4100decff508bee61da410022ef00de0fe8fffae61da410022ee00dd4fdcff36e61da4100ec7fb719641010fbfb2d9641010f0eb7b72d964100eaffb719241010e3fb2d9241010d8e9fb72d924100d9cfa4fbae61d924100e8ffb71524100ba6ea5d524100f8cfa2e61d524100df7b7195241010abf2d95241010a3b2d9524100cd8f82e619524101090dd7b72d8e4100cd4edcef2e61d8e4100ed4eeae61d4e4100dbffb718a4100ff3fb2d8a4100fe8dafb72d8a4100caceb4ecae61d8a4100d9ffb714a4100d97b72d4a4100aaeea5d4a4100e94eaae61d4a4100cffb7194a4100fb3f2d94a4100fabb2d94a4100a86ea594a4100cdffb710a4100cd7b71d0a41009eeea5d0a4100dd4deae61d0a4100cbfb7190a4100ef3f2d90a4100eebb2d90a41009c6ea590a4100b98dc2e6190a41009bee9d50a41009eae5d50a4100ec32d950a410099eea5cca4100d84d9ae61cca4100befb718ca4100ea3f2d8ca4100e9bb2d8ca4100cfae614ca41009aae5d4ca4100e832d94ca4100eacbbfb710ca4100ea7b6d0ca4100e9ff2d0ca41 0x404a097b631a04057098b721a040470a8b621a04056c98b621a04047a87b621a04056898b421a04053a83a981a040279543761b040175537641a0401af547621a0401ad537621a0401ab437621a0405ab721c60b0405a9521c60b0405a7421c60b04057ab64c50b0405a3621c50b0405a1421c50b040574b64c40b04057d621c40b04057b521c40b040579321c40b04056cb65c20b04056ab64c20b040568b62c20b040520984b60b04042c974b60b04042a972b60b04056b921b60b040569821b60b040567721b60b040565521b60b040563421b60b0404f098b620a04053f21b620a04053d321860b04053b321840b040539218740a040537218640a040535218540a040221543760b0401ff542760b0401fd531432760b0401fb541760b0401f9431760b0401f7529521760b0401f5527421760b0401f3525321760b040466427650a040464317650a0404624ff217650a0400bf327640a0400bd517640a0400bb317640a0400b94f7217640a0404f5217540a0400f1437620a0400ef517620a0400ed417620a0400eb317620a0400e94eb217620a0404e9421650b0404e7521640b0404e5321640b0404e3421620b0404e1321540b0404b4425fedcb690403b8423fedc7690403bafedb7690403b8fecb7690403b63fdedcb7690403fbedca7690403bafed97690403b83f7edc97690403b6))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1018ff72f98ac101be6d0f98ac1018ef71b94ac101ba32db94ac1018df71b90ac101b932db90ac101b8ad932cac1019d661f18ac101afad9318ac101ba6d0f18ac101b9e50f18ac101b9610f18ac101b8dd0f18ac101b8550f18ac101acad9314ac101ac2d9710ac101abad9310ac101ae50f2dca8101add0f21ca8101aa2db150a81014fea5ed8ac1018e58fa61ed8ac1018f2616d8ac1014ee9d6d8ac10159a5d6d8ac1014d6a52d8ac1018d2612d8ac1014ce9d2d8ac1014fa5d2d8ac1018ba60ed8ac1014b69ced8ac1014e25ced8ac1019ee90ed8ac1019e650ed8ac1019de10ed8ac1019d5d0ed8ac1019cd50ed8ac1017fa612d4ac1013f69d2d4ac1014a25d2d4ac10149a5ced4ac1019a650ed4ac1013cea5ed0ac1017b57ca61ed0ac1013bea56d0ac1013be9d6d0ac1013ea5d6d0ac1013e25ced0ac1017a262dd4a810179a62d94a81013ca5ed94a810178a62dd0a810178262d90a81013b25ed90a81016f262d8ca81013a25ed8ca81018ad0ea5ca81018a50ea1ca810189d50e18ac1018950e1d4a810188d0e1d0a81007f588550dd8ac1015817fd0dd94a81006f54dd90a81006ed7ed0dd90a81007ad7e50dd8ca81017dd50d8cac1012cae1f086c10179ad93086c1015e55fa61ed06c1015dd5f261ec86c1015ea616c86c1015e2612c86c1012925d2c86c10128a5cec86c1 0x6a5f6dac101cd6a1f6dac101ccded661f6dac101cc61f6a5a8101ff32dbf96c101dafb73d96c101da772f996c101d9f72b996c100ec1d9773ae568101d8f73ae168101d8773add68101e8e61f196c101a96a5ed96c101dfde9261ed96c101fa32dbf92c101cdfb73d92c101cd7b73d52c101f8b2dbd52c101cc771bb12c101cbf72f992c101cb772b992c101caf723992c101ca771f992c101edb2db992c101c9771b952c101ecb2db952c100db1c8773ae528101bff73ae128101eb2d97152c101ae9d9261add2c101986a56dd2c1018fea5ed92c101ce5cfa61ed92c1018eea56d92c1018f2a16d92c101ce2616d92c1018de9d6d92c10198a5d6d92c1018c6a5ed52c101cadcc261ed52c101cba62e15281018aea6dd528101caa62dd528101ca262d95281018d25ed9528101be216a6128101ae7b73d0ec101d9b2dbd0ec101ad771b90ec101d8b2db90ec101d82d9710ec101bcdbe261ed8ec1017e2a16d8ec101bd2616d8ec1017ce9d6d8ec1017fa5d6d8ec1017b6a5ed0ec101b9dbb261ed0ec1017a6a56d0ec1017aaa16d0ec101b9a616d0ec1017ca5d6d0ec101786a6dd4e8101b8262dd4e8101afa62d94e81016eea6dd0e81016f2a2dd0e8101ae262dd0e81016d6a6d90e81016daa2d90e8101aca62d90e81016bea6d50e81016c2a2d50e8101ab262d50e8101a961e590e81) (cond (Nat.blt j 8) 0x5ad53b49fc025d0cc143a26c98cb74a047060210fca00c974404280325086010ca943804998047f47e6af4ab13d4354a54e7511a403f6e9010606b02766f2266172499f02a1086010600620642694631c9dea32dd28100dca80043f72a2010feda88041dd0ec32a5d20101a9d2fd28c4d51f5185926f6eb16b6757098c3bd0b56bc21d0c2010cb7438055edb7429050c03f6dd60141d52d8ac10875438079950c241543b60b042e6632d5281011b59f51e56943fb6e6014360fdb82804dbdbfca9c03f6e5014700e21280875428044c43f65d60124eb8dc98e818740c87428043ad0b6632d0a8100dc980043f7262010fed98804fff65f992c10c974380406704a842a0fdb848048ddacc89d1ac3f51f458cfd4187d0c84218042150860108742180421cc860100c8744043f8899081ab19d83f72160185cb73a06172dd281edb7329048c2a7f6de810a9743804042fdcfebaa0406ffedfcbaa040429edafb9b04042adcfeb9a040428dafeb9a040061e3b7f2e681001876eafcb9a040061d36bf2e68101081ed772bae6c1001870daecb9a0407f598dcb7a040060fbb2ff9ac100183cdcbfe6b040760dc7fe6b04076aa97fe6b040760db7ec6b040766d97ec6b040765d87ec6b040762d97eb6b04076187edb6a04073f87ed96a04073ca97dc6b04073ba87dc6b0407397bb987dc6b040736 (cond (Nat.blt j 9) 0x16fd6f91f31af63f5254a30dcb83804193083b642a0499ddfc072c060dd4e94888801f803f6d8c13403fad9c14e2141a9db87b8241be007294ff5371fd2d384406976d1ed5612e11715251b74af0be2e5282e52d42d802150841fe6542905dc45841a42a8298bcc29c07264ac53e2f000cb744042062a4bb4badda41c4072453c2b200cb8400469c3f7212010fdc438052dcaa407204a64fc538182d032ea1b411cc050ee013b1bfd2954dc18cb95c1418fb2e906b4357350a54218043b2972dd2810fdca580406fb4f74f11630a31b31a94a15336233d2c43f720a010fdc838042c4032e08813ec77c3242cfc9ae8f16c00cb7520432dd4a013a172d0a810a00fdc758050a1d982a1486010a016d22da8cb75a051f8031d0d016eb0680a10c73218042f85f0ac832a5ce0101bb93a85f0321d0e014a30a55250a10a21a12a972f6f90aa85c743a06a7f71e8153901ba9398bd97c8f91ab018e213e83cb42a06172d0e8107373a0752224746e20c9753804214c8601753b42b0404b10feb95805b8d2e44ad2fc5c53c46dd1a53ed7ae552d8ac115d008743005c94694026151816ae07527c07046c06d98cb75a05e7c1801843e418804ab6be4f60feb94804a8d2cc4949ad18ca9c3fadd2012018667206f20a94318050e1c86812f463c00b75250432dd5201a9cb75a04bd42a550e010018b13eb 0x52c019ae5b226c26e2645e42aa53c5ee4ec7b4062f403fad94116b58b7f70db8538049a002ea15c1a53b62b0470cb7538041e43ac329d4e01754b60b054ed4dd2dded418335633bb2ddc488c4eaa32d0e810790a8321804dac04e223a538742a05fb418f3953b62b04ce801d4c9c14bd3eb0727690ebeb7f64b042d818c7a82df27add6810dc5438043fb2a20100c9542072badd6812330dca5380432a54e0116f00183e57c0bb0a5321804a94a8debc5b4372a16015620feca5804032e9481a5cb43a0696d90e811ee6660078419b2777537060c4372e160106b3c192a6b05f01e2632736fcb4109052f5cc49dcdc4f94021c84010a872180419697f926537b3a54eb4ed0875218044a8dd0dc92d07cb7e42b072ffb1e8183b721a0616dc86813ec19fc1fa8372606014099cec42a8076c065888f8af018262137520d70853208049cddec96d4d4030a3b1d790ac101da14a1d060892807e08888802a1d0e010dc9758059065b1389ca97d1ab122a227c762540372dd013162c60fec988043726160100ec975048f0707f0dc753804c014a9077023a07d2c369d4e0198c753a076bfb1e81c75e64b0400dcb75805cf83f6a1601a9dcb7a048c02a5d4e01074753b62b0407354f529fbc18f57a97770dc9838060edd0a814fdcb7e64b076bfb2681a8dcb7a043f6a0e01001932109a9e8804ed)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10fda5dcb4a052f83d03fb696010543108057b95f02a1cc601003066e0186e008743204062663806098192f074072071068d819836a06b42b60e01bd7818e0083dcf1bc2bc2ba060d83903b97c03d806256375e50fa0b0068d41d8c86016b22fa1bc06467e2b41bb3bb2dcca41ecb74290402dd0c0185b743a04cd8372d0e010618c18a12b583b421a060edd0681cb4e62b072d394ac17a5360ed886812642e0760155a85f0215042014a70018b22a80874318042c5fdc19200650630b30be0e831eadcf4d8c92612bd543621b045e046780bf0b11b50e0ec9742905d6d90e814a40e40c2f042ec019cc18350608dfdccbcbb50c5882c10853108052842c7b1d50a410b20b4018e489c18777a50001950c8116f671237002a0371d0e013a93a71aa0da7438042cc18627ee46c0ae7745005e97e92598c9e428c19281a06f36235e15713a33a73a52332af16713f1a80ca74380402dd0941742b60b055c12f9fb95f0190500854230438402a151012200f5a8cb54a04590ec459405e27e20764218058ec9c45e0dfc5cd5bc680dc45dc25508601276272060f018247ee07e518420a054e1c8681a9fec7a0569c2a5442010a95318043fb256010648a571d0e8195b621a071d398ac17610003fb2d817b50a9066f418275e11ff13f7dafd6cd4f528c9944cc1bc27b14b92f1060a400628c18f36be 0x17310747754e576f061f41aa3060ddfa54d4019484c15ee0843108042a10c60112f531620b057c402a1d101087531804decde4913916e2002150d810854308046e12ec2a5d52010da754804371d5201161ec7532904187b13b00cb0ca818a613413e660166001cc685b731a04ce018f04b432a0854318040664061c8197b1f962e06b4b424af01a726fa6320688019fe063c018b8062a12b9e069f07064b018a60fd06406543c63c06099ee05894903f6a12011b9141bfb2dd4a4184b731a0652dd4e815e04fe06507e7646fe062a0013413e065596fdd94190067e63e065fd8067e818a423c647cd8a0195cd03729d201061ac19744adfeb652904ad018b04a65a0062e81a660b86dce18a9dd1a917c8b8002e188c13f94334293ff00db8420418ea0fed84804f00ca871058b17f83b03fb29201a5cb84a04032e90014291928d1f46b8187d752b60b04fd10e148681318520a04290c4201001a680a543180402150c011a5ed85329054cc03721581142dc03e9064e039c2a1d520100a9754054bd1dc691532dca811770b32760189c19e3061b4894372a1201061e86ed7c0d068c95b17b84e4466e5bc3e44203fe13a0ba5facaeb84a051ac37290e010198c01d90c01722068b95a0798b904d41a38061981876068c1ae018305f0063a8494372e12010dc98480402e10c413f75f76e97e1773) (cond (Nat.blt j 13) 0x4ef54e589c1d09981a01c16ac38c18a30fe0fb07546100b5432049c803ad51416abdafeb5a0418fa01cbd9f4bb52952f49cc70dc9438042a50860123b94cb72a056901876061f08ef25398ac1064dc6b898406e2722066fc18f0067e49ddab04f83a41aee0e15326287e27be0a707f069e81a783b61d44dfe9ca99e12a92f12e12d899898099c6b45b8f44ec0a981a3a160231786063e02fea72dd281ca9e65b072badd2812350a94308048e55d873b0280066e81a7500ba847052c01a724b238ae8d88ca08f4329086010ca430804a4a0a42b60b057cfd950c2410c9420804ea727add281eb7f65b040378376063d059cac80066c11ec3f4026151013a0068a84c0884e22d0ca5438048acbf418e701ac1bc018be0679c4b09959e82dc2bdeb14801d41b4e9003995141006543704c99eb81aba5f412867c063a018e60dcb8180594754a7231008421204372dd201064fc03f2dcc1cb7e65b0403faddc14bc37a7785ec4f600e7545050567060ff2df98ac1349a87d6952d8ac15e12200da54380490b70b4390ed4868143b721a048ab2d798ac1060bf6a79d6c100dcb540418b112adafec5a071539cac10206d0828152f064e406ba062a19a04cc196207977a06a99780cf9306490485b421a042b00062999984c4196050cf110648aa372d28185b431a05d8006b50628d98c4b8193d7634eb (cond (Nat.blt j 14) 0x16f00e12261695ec16b16c00193b52b4f506ca818b900b52130419e27a43a477474b653a042dc0068d402e1d1c106b9c1ae50678419a7065f4196d00874020451305202feecb7409041b37577063a4187b76f0e57bd77f5e737f0e9001a31064d002e1d0c10d9ac89c021d0881066880069b9c81d8c1889e09dcc4419316f12282f1064e4bdc1b610b74218044b41b327be7b8706ec8944881e04b8328606390187647c12146c85b643a04bb819b1065b4197332b1333e567f1375bd3f3079208ac18e53f5066ddde4006ae819ac065d03809c13e15c018e2061d1de0019480c15bf67f37727512408752080418220bd065982fd0996f04f006fa064adbac889c2712f12eb064cc9c97185062fc1871477095b5dd4dd4fc42a41c000699c1c9ba87fc6d4a12b4600b7431804ba0196d066ac19673bf12d3256791315b73ed13c07313400fe65504fb818be772066c006f60649db9c7f9826d2ed2e7064bc9b931fc00b974104343c00b743204b9019a70658c49c4a04b0c844a818af001a616f36f23ae4be27a00a8644041a6450a0712632640648db8c7e89a4ba4b8c192b26a3c1ac03b2ddc100b76470558ddacf9c72fb0cf9401d50c8106a7fc014fcedc4c09b01baa771d68100da754041921da7fe6b0406ea6e9063ed4f5d94f852d49c4c0feba58041a08e88edae81807d819002e5d441 0x11b56790d2e52d419f126a67f76724b93b642a04906580fc8076a06dd43fae4a01062919b9c88197a067b1e98f90c90ae81976061a07f4fc07cea72d0a81a9cb43a0437254e010fa9218042a4c860193cb42a043fb24e01c97e64b07257992c13300a9542806a7fade812bbb75e64b0403fd227065b419bf7793b72f772d1f82263233244230f8066c48f85b85b0073b77e10196c72c26307d32c065d0cc8ac81b6a13d5386a4060f8accc881ac1e10883dc18301f713c067a149a16d886812e10e4a8dc74a0418f436401da41e81969729260592060a48f46a5f9df8cfe4d2bf1a50670ec0ee06aa827a33611a153501da01968448f06a1f88fe0bfc59c8e44094994914d0c9c5fc5f48c41b4196c01d9c196723b1a77e13f72fe166096a5ec4ec4f0e501d981966062b018fa22d23a1a67e03f61700c9012851fc19a723732d01dd9d9019642381a47be3f416e06ccc18e24b0062a818f82202fb06dd0585fc8622d065a05c85dd50ec86c116e0dcb548050a1eb05d019f0dafcb7a07b2d4824117753201cfc8cc5fdee4fbc5a41b2e062f418f32f62fe2295333f9185c819e716a7a9425005ad7b85b45b8076f73d064f4a06e188c45f5edcfb4bd04f01b6d13a7eb7fd6fd2343234f752d06cb018f10628dddc18bb1f92241019e57a73a74230cae87dc59d50d882c122d2be2b60e73f616a))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4700edc6104fd69766128100d9842046a45fd894f9c6ba9361ce81060a10b8698192e317520a040fec620907fb194a417324261b71a962001eb818e17f17bf066fddfcad83c0c94e941dc1be7068c5fad0a5706eb8197306495fe54bc02d94901064f001d8840113c26c486e8186b0063203052c821cc82011422691b35b772d246c87ed9b4183506f012c019ba77a1ac2652ab3e61b80ad061e8306e15c982a10c20101ee01b6e060c931f8065d007e97b7066dc6d018657772ac37d0c6ac620206db41831487dc1973001bbe06a131668001baf00b64370402d084c113e36901fb819b27722a70a76218041bb91a51b33836a10e012ed081904ad98807af060a50b41d9082011ee5f2ecb42090419695af5ad1c9dc9bcedc2c819b100196006680018c84c147d00b63240407a9061066a419fb7b53f33337692a00ba36f53978b06cfc1b3d0638c18237a742706195bc47a48dc021c8481232068b96c1c808dd4f94f080659003f99141dc6fe4b04ec8308197a7204785b800b897a49bc33a10678c04ac4aa066d09b0db007b51a0060c52c4997b2dd52410622680128c19a176127622c6e906ddd1cd6cdbecce5b8c8d803b2dd412302382332325fe067f01a2223447a2632bd5e401db81ab2065fc19f17ab3e932933f0669cd943fae4e0142e438238178239067912062a0dd802e180c1 0x1b84c21b048fded6976e12816f60a9410804295042013aa6f094b653a04021d5001069e94e8206d22227006e6f006f1f307101ec478652dcc6811e20a8531804fe81c6a36dd681001b6a070f53adfdc1be5063ecd67b6e96c77ad0612651bc09543180419207a6061a8db74a053ac36e146013f5518430a0656dcc68127b001c37062f41888b018db9d63b495b743a05598254c42010a9310805b8a4edd0681008753005e801a742384e6013d418ef06ee51e4184ec46bc8e80060812f819e200b642404019084c13e3070b818b406bc01b818643fe2220feda4804186506b840372a081070c01ae406fecec43b2e0e010ecb848043b2e160174be10cd0e41b28062c403718941061f01968570edb632904197d34c3673a222f069acb49310246f4eb3a70ea01fd8198eac1b7c37b1bf96c106aac19b901ac2dd7192c108e814dc606a8c00db753806976dce816ae0a531080401fd22006981db12c8890022a76d537381a7d02a1f086c163b6ab062fc183fedb6529043b2a1f196c10ec0c6946ec7b92b6976dd281768069c8ecc68c0061f58d418eb068bd3bc70873108045d06d8892dcf086c16a3a4db73a0612dd4e81edb75290407610087310041a704fe170172b75c63b052c436dd5201069a8ea45f807bd47b34dc878ca945b98b59f45b018ab00b8433046f418a200db640043fb59201) (cond (Nat.blt j 18) 0x15f9069871b6e0a810689801d88001060860ad882817aa0a972e7300a87208041b374f56b306cec186f6b922a81b620a04280a801cb007f06480ce4036e908100dca520402d8c941064c43b10f99b55f43b5900edcb104182e0cb72180402dd084100b752107fb2d0a4106388463c1cfe0026141c13f806b959b54e1086813fd2aa34298ca0290006ec88dc1aef06b941c7b438621a058f89801b20318620a04006ebd4b10cd8e9bf81b2c72000b620205de5dec8cd8d5bc4fc4021040813f1a8c974a04add506c82c16643f70609821d506013f42a10dc9808043725420143b620a041ea572d0e810a006173b621a054e18868107206ad4fca6172d2c1426013fc1aab06a8c1a7b3601b5549001860065c17f81b323f506de51e91e01a7a2fc3280a87428042c5abd8e5e9419fd00b6525041b7346a4b643e00a8752048d098402a5d5816aa0753b736f3ab00183b06cb53e42acfc01825070e819fd0628c18a1741b2343b79f23f420071ac18f1701b2b091d4984c8c1fdaadbec88860a822d2236a946b2320a6062b52cc8ac19b30a700183a6c1b3b4f8067f1c74ffc1c6a063c01b2c0aa062810e88f9e062881afe7c1c6e069d01a7c06a901b22070e4fbc1b7706da418f2063062f819aa5b206406780195ad12c82ac79cbdc206fc8e07e012c41b3a063bc182306fcc1ae506ab4021d0481 (cond (Nat.blt j 19) 0x59edfac2a5c860106298ba02bcad9cc9cb10f41b2c2b16a42b30018e30709019f3063881c200a96a12a95a1478062b44d5637f06ddc18b56ff0e72e70659c1a5adc3071f41b6f06d841b3784b621a041cec2ea0730ad6b07324382b22b406dc82949bdae1cc1ca94e8dfc1b2406ca819fa061e1a890ecac4abc00638419f10708829d5fca9d406dd5bf4391299ab41cf50695e577106da52fd9fc4ccdf418b32e506876f062c403fb69810fea818044bc1ce00a9621807fb2a5a410eca8180594716a4460072061e0df931aa3b2de81065460067c418bf0666b54683245af0682f32f443b621a051a8dc2632d0e8106da4021cc481501d439c3a919c1d91f01b2a57c01d9c1b75061b41b214830083102042cddb01ca0001bf6061ac1aef32c57327b201b696f10b847ab74c62b041c6267c06688187e25ba8984dc6dd718ac15a572115fc5dcd8fc0210c48126e0a7985c74b041b6157106ced9fcc91460c8281001bf006ba49d40218848106d89ba82c42a57c81b3e28b8dfa8ec51c8bf6e17192c156d32a3217000e311bf0c61942815ef06cec0066e99a03f0d994893f838418b0edb650904031949c16f806bc8e9dfcadd314ac15eb5e793b621a041b360a3318420a0400629018ee066f818a306a6625620f4439061b8031d880100c872204186842800dca87041881bbe06ec02a819f1 0x1274069b253714a817fb00197607588187c068b8c2722d4a018e406dc0cd41a367a6068901cec063a0a2e47f606be1cb1cc1bf83e4ab12e96b98a84b105f84fa4a50d7f844e6edbf65b04500ba4cb1e892bc0063841b6d2695fb6f700cb75505388fbfd950c64106be72dfd96c194db52a0549c3b650e0100196d0689436a5d2014fe00a974404ca81a2b06ccc19f907384186d07a2ba4a106eedc85cc7fb6d8a41fedb52906a36d92810eda858057a4ae8b8d1c9dd4af019e70d5fd9965f6d96812b82b6141a784fe01dd419fd072a419e70c1bb7cb53109040069ec19794fb0ed9748065f6d4e810a9731804186c16c7f6975dc2b041a6d0019ec3e62af4a22ad6e67be06b8006e5984c62b0438819600018fb7694bf2044b0062ac193fa8dc75a05d5318ac10018ae06d881c3d062a85a02f81d58062b1b801ab01000098541056e96d81b6836a0a501d8c2a150e014b8a8ecb5a04182fb54c62b041b836d50e010eedb5e62b064ed486810018ee52806ff41ad6b04f928f6df992c1683f92c8dfc1871373fec6509041b3eb7c654a0448d6bc1ae90a85428052882f43e00064a44e4ba1b8c19e9064bc2bd3a51c401380688019fe3e74e84700018e76a5318720a041a64072e4f061981a3c06cd81be713647b062c01ca006ce8bb9af9cc018280ed43c067f1af1f995e03710c601))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1070f00066b41d7c06ca5ffc1af106d841bf51c19b75f71f052f32c190f01d6106894881fc7f2d0824146e7ac001b7d0063211059e036d8c601018f99806b8cb51a8ee018380019a7076431804cd01a7863a01f94ec1fbccb4c941a316a132709753180400648c1bb776b09dc4c6613ad4eb069b5f941ac4e17ac0065d01bea5245ec073e84dc02d950c100b6545058a01abe066a819a8070a3fb6d524100b64270419a0063a15803b6d8a01075dc1ba3fdb654906d97712c167d5a552406abc1a310aa060fd9be5f714a8106fc03f65ce01063ddcf54c40066a81978076801b763750f266e53073c097881cf012d065b01be67ba2c73b806d981b625ea5e856253a401b7e5a2537201aa6241836062e0a0a7001969066a4197706dd4dd03c59b54bdcec1d7f72d063dc0372d48100db956042a1d4a017b0423072cc1bba06cb8d63a073b002d948c10659ded4600b642504ec81b6006cf17917894f14d0a06de15f14c65f715281069fc031940c1060b818b097dc42a041f8007398196273c62c0d5e01bb806dd1df14c3fb69da41069f4e9018e352472900197e07390196006da8da4399989491cc1ce98a818ec06ea002a5cd0152a1f77291f0522063841b31069ee5f7192815340ed9738040736626075c018e806df1cc01a6806ce01a66296c13fd68bb67d96c172560c3e5f719681 0x100cb213041b69965dc2b06a5b70ac10a965480403744b7060b4187d37b3fd3fc001aee06e808c01dbd068881c7e068901dbb065b01bf8070801b3006da0183e501bf25f63c1c34067d98d88bd5b8dad1ece061f96ac1864357e003b6a1010b70ed8718041d3a1821d042010da8d9fc7bd2cc02150d013f8061e0006ba419e722b0f6101d7b068fc1aa14734276ef00b421505fa1f912c05060a8193452342b06ee1d6b418006b9c19e52290f40097521041bf067487dcb4a041a3b069f48d9bad87e57e14ad0a97518041826064c13fd09c1bb465ac256d8c6810019e047a46e6707bc075d01a38548cc0067c41ded3b664ef019310ab069ad7adad4edc0067c019be06f917a01b22073841bbc7fe3bb365069a9af05641ab006ab99baa77192813e75257ff0689589c5f42a1d4e0136033e5e833c0eda848041a79001de2076a41b3606bf81b6e061b0f949e15e4c6786a2068881c6835eb865711c1ba41ae62c0019f5066a819eb076a01b3506bf4197706db48a41c6b067c403b6e90157c06cdaecb8a042801bed06f9cd069dc182b3b40da8518041a621fb6ac6b01fc46c281dbe109d076740874208055b0019080c106df86a18980066cc1a73064dc193338ccc1aa50649598c36dcc6013bcfcb732905fcc1b8be419f95f927967734006188eec9b8f9d9d83b2d52017a1067dff2d48241) (cond (Nat.blt j 23) 0x1543c920728851c1bb206de81aad0f086c100c62030418b276226509a89da0ef0ee8006aec9300068d8019509c127847506dcc1bf5060e57b41c2b066cdca41cab001a34071f01b26077a0ecc267e5b64e306ad8183606fd11d01ba00c414198ee018cb261001a3306c941de706adc5060dc1bf3473964dc2b042a590e01759643a0418857c8f4006de49d579c014c80c1070900194c901721001a2c0778001d4c881060bc1abf06fac1caf46b315420a041b76001c274345e10dc654805bb9ff81d7c06f881cb0581b72235100077e01a3d635717c4806b9ca5e9070b58c49441cb9068fc1bbb077d81dbf6bd1fb763407f16f56f87063cc1b671018b95e67fb4c3b65d6010be6e043943145bb01e01be0072b9406dc08cd0c5482c1004063c01b64077d41a3a632657b866ba5e6070a98b8506ee0ec90b8186406bb818660e13ab0f53a30edb648043ded9770ac14b166c001df2068dd8bd65eb0ed9848041ae00ed985805ad4e90973b06fed4f0021d0d815b606ec87c87cd6d56d17801c24628072c01a36077b526b843118df90a0197006ba018600f10ef00c6521065cf70ac10b7068e81b3c06bea5f714e816e1531c20b041aae071f80076c43b6592016260ed983805ccd88418a94224265b600b65400488dfa81a01bb0071f840ae974dc2b042b01b6d643c21b040739621a04186c (cond (Nat.blt j 24) 0x10f87a5859643a041e76064070f01bf44bc06b01cac1aef4ab5b8317420a0418be06f98006dec1a79070b4af41e6a06abc2b98ec1c7f6a31a81dcddca41e2d00cb541041a7a0ff06da83cc1d90c2016a5661079077e81bab06b96d0f102c1064e9ff1de1df81cfe2e951febfb50824145afc19af5245b2975d42b0418b853e001aaf06dd41a730709cadc1e6406aa42a18d41c7967d1a26a163d07406ccc1f478c1d81b41b650ee6510a9730804d0075302054ec4b0406e941abf6e1653c40b04031d084177f6267f3070e41cf77fb064cc1a710f6001b70069b81aa0078fc1aa40a3630071d19e09538501a01b6043f558b43a41e2207088ac85f44825d7712c122e091e055ef6b7001a6c06cf839c1cbe072d034ac6237ee07806aa81be40fc543c21b040070e019280fa06de000fb06bb43bd7fd9bc1c290709fb6ff12c197db42a040069e01a6606da01e37069f01ed8a01c6c67006fe8aa85d59d18c019c1b2606906006ce0384c102a5cca01065fd0d93fd9c44c616a5ce815a1137623063d11d019b6062a01930070b01ba45fb0700019e518597dc43a041c385fa06706ee81ba2973c21b050c7082c126d0019e100dc970041b7206ab25cf10ac15f5070bc192372997dc32a040068ec1a6d070625541b2d42c0e87438059882d41dee078ac1a706686c1afa757f01c6006406fb81e29 0x17ea0ed9828045c14841bb30a76438043157f4192409ba81ce66a217473206fe16881caa061d01d3256f06ba81a38063a0006afc1e7506ae65f718a811402dd9001062a47b19f169c1a25065f4197706fc41beb07116d63f060f40079c81ab6067d8267e07389b987ac1e01a2407b065f01bf0001cad06fcdea41a35063b4006ae81eab07aa41c6e06bc1ba03bda919f02ec3902f01ce0068009874105dddda41e6d06eac4d160b4171101e337232fc7a17e90ed96580538dc6c2941c3006fe03a028019a2064c9f88b950f14c5902c1001ab606ea01e6a6a4071a81ea5078b01baa073f81b3a481c764f6542881abc2437e00e87538041fdaf4b8828c192f070b4394006ad01ba606cc88241cfc0a012f079a1a8b2d0c424107b2e0070ac388280395aec90fe87380403faa101299f4c00ea964043a990e01001aae06cb02a190e010e864380449cf7ae401d1ad2a3b65a810708c3fa1d6010ea875807a3f69a8187a643a0699370ac1001e7f062a5e9c1dc1c0006e992734078e1d881c382e8079d41aba0b9666072a9ab86cc1a24075ecc136141aaa6ee87dcb5a041b77073ac1b271290754218041c6207180187e703a1c860169a9c006e881aa0079c41ab66ae0b566a0a239cc01e3406dc81dbb1080fb070d0b919881ca66aa1af0087544053569064bc021d4d8171a171066e04001a7d))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x17b506a9490ed972804b6ee06b881bbe5f94f85f7075a826e872e24785cc16f8006a8c1d3706a063ac36a50e010da97280418b97af0d97428040365d101068dc36508601007064062b41ca5062ac192d5ab72909b841d3f281839063841cf96b5001aee06307c889d867ac069f03b6a0e011e716107aec18357f307aa41cf76386b3062fc6cc03b6e5016e41b7060c0365d0e01062dc595ac05b81cbb073a72dfd92c16a25bf7b26365e2001af77818a707ab46985e81af136a53707cd01c65141aa36e15a3769070bc1967073841a3f5a4075a5694365c8601075f01b20722063c1c760063f9ab81a6e062e9694365cc6010da97380418aa068e9ae16f878019a00b1524001af368688d981f3007aa41aed7215335c18bf0628c1a7300ed984043b61ca01281e6306bddcec1bc5bc02d949c119aa018b41a897db52a044075bc1d61cb54109041cb897db54a05cfdab1abdbdc1cf3001af6070a9ab81a36073c87edbd8009cd41ce9069a41d33070a4073406bf81d4c8601074fc1cbf7bd001ae83c5ac1ee2079f81ae26f60ea7f00ed98180419691c5d949cb062cc3141c75066a419a3077a81bfb06fd5aa41ced6f16a6177072d59c41ed6c4192b624072f41a2130298025cc901003805f5fbc18a90875328059f01ce2069899981c20001ae3079e4031909c107ae8916507af01abc6f00e4 0x41a242ad0629018a206706280cec1df0076b89a81afe2660fea8380400609018267fc06bb01f640dc421804306a8c1b2966063e074b42078c461000b106ba81b2863f63d07dc0b91fe8bf81ea90aa17416c065d818a6061901cc1d666a763163b63563063462c06bf07f81d70001f617f972b075bea7710e810c2a0b065d803190841001f3e06ba01a7e0dc7428041fa006b941da177373998dc42a0663710e81071a41de9076ddd07182c1069a0ca1d0681b74c60b04fb24edd0a81001f362803190d8107c9dbfc1d6372b7f70a406af41d6906afc1f459c4fc18fd061e41837074e56cd9eaa3710e815b56220ed953804cee57710a81065801868069c1d4f18ac10a95218050ec007e1b81ea075fc07a07fc6e007498006cbc03190941762065881d00070e41b6906afc1963081cf5067ade847940079063801cba7e206ac81d66063e818e2074f81ab46e9063c0025d08416f01f9063f418af67947967a075de6371d2811327e66e66711ef7ea1f01ae001b2165efc1d818bf06abc1e202c1b65070d418a706b59be41aed521624063e58881d750c1cb7062f56f47b172018ed6e6073c41cff61ae5881fa540da975805bc8007406ab41aeb4ff063dc1d7362262007cfc1dfe0d97208057281f6306890036a5cc10dcb7280479edc7182c10db74380402dd05414001d08401073a0006bdcf) (cond (Nat.blt j 28) 0x41df40a426b001fab06b941b2d077843d01975272086b917bb072cc0292b41c7627d06cb01de00f3065d09c41f3e065e13d019ee36107ea81ae4061c8187000c6545041ca526e7e576d076c6a772d2816f24b82660c1be0072c0ba81a60437521a0402637b252f004060dc1b27076ec3b8196f07db8021d0d0100974310400eb07ce089c2b81f7e0629800ea088982c41f7d06294006c901832157072d9fc00371d10100c740304031d08c106a95cd81e250758419ad001838179060d8182e06bf81db20e50659898c876007690615eb01bb4072902273101ebd73428006bf41db10e406594192d06bfc1f290778db952adb9a5371ca81068c007a906ec4182b73206beddbcae83881da706bf4193506c277063e4da00060d05d4473c076802060c8182a0e106be81da617b17c26f060c01eb97306bb188e41bb07a4001ab1068c41c7f7a77a30b90a974280419a622f074f8006ddc1831172060bc606e9419b70be06bdc1e7a06cd59b19a840b1179067e4182d074949d802a1950107adc272c06ab81d38340066d42f01af5075fc1da106bdd38dad89bd391b891e51e08a41d7b001b740bb06bd01b32566064f81dba064b81e2600fecb7041e7866c0608c1b790076540041d7e06bd01e3a7a076606306ea01b6c071e018003f2dd41063bc031d504100c7427041a27073c4031509c172527d (cond (Nat.blt j 29) 0x106fd19f01b38001de306dac18e10798c0065e81bf00f706cd800f307bd860a09818350b625ef41e2d077ec18fb149e89b81d3907f9418f30c18eb060cc365cca01541b24068b9c9c0063ac2f03d818f3066b4499e854c9906c1001875062842e80341cee06f881ba606b89aec372d0a016b8ecbf64b041da600a3019735b973d7ef67d67127022800a8754041872075a81b2a06be1bc81f7827126585d972a07fb190241068901fba0fed8580418e17e10a87328069761ce8106bdd98400c1e7000306ddc00cff00081bab760001b3a06ce03fd5061a12197b96c99c81dfe07bdc2881822061f8406d903802a81866065d96e8032dd1c176e076bd9f9aa0289dbc1871065ec365d4e010a96a177a6f32a21730120619435af077ed9bc1ef407f061edffc3f01b354c281cdddb01cb3072bc1973065c5fbc2f5dd17b09a41dbb399f81beb2f4064d418eb98dc54a046f8006ccc1de70fa065ec1b3507ec41c7d067d4197f06bacda13edff4427844a912d03061e41877072c41cad7ed276775076e4c06fa41cb9064c4bcea771d2816614e0069a09b8006cc41de50f8065e4227607ebc1ae91b255efc1cb70020f7067c8d95fe8a06cc01b3c77a0a206db818765a2077d8197a001ba1079841b2f0f6065ed3dc1b3507eb41ae70778c19770c2d81b3b779d9ecb4a041b6c0b15a00659819780ad 0x1001f7400c8643040071843c00070c8036e4c81001c7062f001f6e00c862304007db97cc0074f001d8c401001fc1f6d66e062060e0307ec0433f07aa81bae078887ec6f54b04007d060d9107d841c4b0a0077d82830060e81e6206db828710628018fc121fec6549041b670dc652805220032d90412ea7c37190a014320bb74183c077881e74079881960064e9dbdaac3e836a54e010638c36550601077cb67b1d681ec7f64b040074060b4807ce01a367b2de810a197fb190a4106c00ec64507b1bf92c106dc41ba1fec4209041de46b73b65f90ac1336060c41e69078dc1935064bc1a6b764001b41e22077e037190e01341983718ca0106df80070fc1b01ac1a819ff07ff403fb194107cb5d00b7620041ff2076d403ad88c100b6421041da500ec625055f4039909016ab075cdab11dc182900c4213041db8776b75c42b076df90ac17ec3fc078a81a3e06489cdc1dec271ec6f43b043718c601001cf906007c8921c1dab43b0064211044843719060107e9c1db507fbc19f1067bc18f76a306085dbdf9c36a5c6011210e7067e018fe7ac077c89ac4a81e3c069c15e05c002d94d010065313040683e41efc30282c1c1f67081e71078e44901def062bc18ad06c6ab7a97fd066d5dac3f9f8c0070b193a5007652004365d4a01065f89bc1d2c27107fa018f00c27a6066c83edf81da0c7fa)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1072e01d3e075063e1fbc1f7c07db04d6dcf10ac147f1c1ba3061f0254c86017e20699b65790ec107ee41f6d0087512041cf0072802c03654420153e95b721a041a80072841a6753b069941fbb06947493b721a041c7e527005fd0c8017f43b005f90fc017d43f005f10fc017b462005e928001794e8005e2a7fb5e81005d01923005d6a3fb5a81005c7b1bf16c1005bfb2fd96c1005b7b1fd96c1005b36df996c1005a43e8016657c0059c4f401660f20058f71bd52c1005910880163db5e64b040161db6e43b04013d95db83a04013ddb7e62b04013bdb4e62b0401390f8004e36db90ac1004d41c74004d01ce3004cc1ce8004cfb6d95241004c01d21004bd4a4012f06198012d0bc004b7b6d90a41004abfb18ca41004a52f40127077a001274290049bb6d9024100493b6d8c241004853e80121edb62090400fe0b0003f41e2c003f8182f003f41864003f03fb69e01003e83fb65e01003e03fb61e01003d9a8c00f50fed9580400f30fed6580400f147e003c03fb65201003ac36e15201003b03fb64e010039c36e0ca01001c7f2fa001c7e6be001caf67a0038c03fb2d410038c03fb69010038403fb6501002f803b6dd41001f3400cba760400b9071002e003fb18c1002dc03b6d941001c3f00db95204007ce9aec007d9402e5d4c1001f6500b8753040070e0036e5081001f3357b 0x1298a84073d01f6007d88380b269064c01d2c061ac217306b0c1fc1c7a072a0192b0a090045501fb81a5fc0006ea5880282107edc1ca507a941d730748c999fb5fbc00a4c01a2a1f55018b0074c81cb2241fee07ef0506ea01bbe83c642a041fff7fda5dc83a041c7e0eced97409041d2b220001d3e0fd9838041fb70a6c050729c292b068947c0f072b41f3707ce765fd92c1064987f41d221c1d28061843a297660e817f77eb060f81fb7062dc00a6b401d50d810728c2927068847b0b0629c1d29072a4292b06cc41aa706ab41864008321205f981e3e07cc81ff60648419221f9073f831650b10f5071071b1fac296a063f5f94182e063a028ba069e02f018ad07491fa4183b160d9eb75a041a21160002924067f87a41cf607ea818280a2b43ec1cf807dd8907de8806498293fb73c62b05db5dbc506cb41aa37e300cb741041c6a36dce8106d0b7da9ec7b041f7a069c818a77e323213a13c067f04ec0073c41fa50a2a03d81cf307c0a3fc29290a49c1fab0dca838057d0193a22a0bc0b44c007d8c1ca106a8c407eec00a3f0296a060e57aea7190e810e55f10087322041c7e0028f91210064205041c6a06dc01fe80028700a5e828f30678419b5dc64209041801e7607c801f2c0aa07bf01ca80a4e81b3c07ec8293606ab84e96e41a6207606846f07f9819aa06dc81b6806db81cba) (cond (Nat.blt j 33) 0x10f1629081abc2af066b84a03067a1ed002e32e70819ad07facba01ae3078b4d8509c012e126a5db63a0419e55bd061ccd801e2d0029f11a10a39d508296a068e01e42e01eee07de01fa407dd01d200a6c8282a0a6b83a4b8c1aba0ee0e006d981be806f881bec068883b41d30074c81867065c01b6e06df088caac1bfc066a8183c12c2c00a2a0ac0afc29e30a7c8010c41c10a7bc296c074069981a640064301058230061bc3e83f41bc196d06ddc1b7900a9736059810007543105d765ce8106ac0182c00d9756041ce70d9521804207dc81bbe6350a0d81fec072d81eba072800068f418e3065fcaf01a3f0739c56ee069941ff30609c1833a5d973a0448819a0075c83bc2bc1caa071faa32d0a81072cc36a08601001fe51273e44aa0a3d458418e8a8d975a05fec18750f6060ac197c0eb12f0ab0729a54ad82c106092972d0a810da5208076badd681015d87c01fe9068fc1a3b2702c39c1cfb005b428a51330a2cc1cbc0a6f403b65d410630a4e41a331fe060f428e206119d0eb0ea2850a4f41b6306afc1ab1061d947f9079c41cf907d942829064d0394296f22c26e068ef5d7992c15a27f5a8d753a045d81d2b0ed0e20a207ea41d35071f41c750da9218058a001687c2935068bc7e828a012e0a2b829b874019080410e60e5155bc1fe2068d18064d81838072d81d660a4f01fe0 (cond (Nat.blt j 34) 0x1079d41e7f3300c2078a41ea57a73fa630432071f5143316e001ef40d964380419b81a44b007ed468c1ba33a0105b01c6f00c521305ce5906810a29d8b08069a41ae5066847001ef01a000ec52504bd96ec5b05d258868142a749652a050c989c1f680c1a6406b80197c543641b040079f01f620a180fd0006018988bfc29af06a9c1aa506ac41821272066b8dd81bb506fac29e607eac4bc3a058c19e90a0e436a5920132306cc81829060840150c4c106aec296b07be41faf0a1f41e6107cfc36594e013f0621423071bb65bb0ac142313e00be8288206a888b019a906ec04a838c19e413e001e25174079bc29a70a6941ee3126079a41f3d0799c5cc90a8986079e41af306cd429cc82013b8079b04ec306788906898a1620fd875804b30d066ec0079b0d884f04ea9f590e81067e500c388016f079a81ebe36016e0a6881e621210a6801e200a7f0b06bd8ef41e7e3b4079a018701370c19be1601384019f83c3ea1d6010e0001e6807af036190e0107984036a5901067f836990e011390fd873806993b0ac1d8ea96a0763fa9a81066bc00a7c8197a16547107dd81c7207780287c0a5e01e380fe07cb83dc1eb40a5800365d481061f0293d1381832ed1a807cd5fc57954135066cc1ff10da965804d941e3c001e652b2066c44cc4ac19eb7b737f07cc44a978f593b0ac1a5d643a040 0x50a5d743a051062c81bfc0a2f819295aa660539721a04187e5370a1fc19f1065fc19bc001c7a1fa0a2c8286a072f01af007f9019f0654e62b0419ba779005c829ee1e816b57763800cb74506dd32cac107f904985f48e58e01ce61a21a1068a0ff9198286606cf81ca8061998f00301f86e01a351700a7ac1ae5067b030679c1de3067d02a651b91730a7fc1b2b1e40b318287706dac206bec29ad16916e12c22a0a2f41fed5a1001f4ecc6dcb068d05bc29ea0b21e30a9906e05c829fe06ca81ae4067afb65d0a41067c819e50778440a1d41b6f061981b69009743204cc418ec0a5c4183c060f41f2c07f981fe206fb81c20571061ac89c1dbc12b0a0eaa72d528100ebc1af406b8019e70a9801a3a077900372a5c117b6261200fe0ff06fa41fb9066975d398ac1a9d743a06a35d0e81062881bec0a2b959c2069d81af2066b8192806fe84a4186a325069a15ac18f5001a3b0788c5b42867063d01d6b075a55a97e8c903d04dc00731ad6540a7804fc1ea00819fc176068d818e446f06ba01e30069d0ea429a007ab81efe0a1c800721ac4d2e01fbd07dd41b7b609d0606b9c23a83ab069cc297f07ab41efd0a1c40078b81e2c07aa8361d4e01008753405ea8ccc1a3c3fd07a898ce1f659281434071fd3435170001b469ce4b307ee01f7006dd81ef64c9bccb09fc361d0e01066e81a39))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x137477206cd767add28107da9eb801829f922c402a6d0769c1f3b5640a7dc8c81f6107ce44ec4f0a7b71a71a31f4163070a41c37070d41b3507cf41a2406795ecc1ae9067981aab0679deb86ec28a9068941e23da9e65b076a7992c10a6dc19e8066d419ae068f54b019ba060f08901c2307d9cb95eac1d67daeb74a06932d4a812402c1f36078c828ba0a2c028a00a9984d8a146885f81c2a06ad028ec072984e01da00708040a2900261500106fed4a01829077f4182b1e2a4d983a0401c807ccc287d1330ecb748045f85e81ab00a2d82a620709828e81341eb0788028ac070c01bf622c1a70a1f81a360a9901d7e078b81ca000b854504183c06a9c19ae063881fed074f41830065a9a806e76bae1281077e036908601071e6932dca81060c400a1dc28a70a7b4222407ccc2a3f075e41ca3078a41de91740a1d4286d068cc6d46b59f04c81966227070a57d819a2066a41aab071f41d77060841bf30a6bc287b066b81c7b0020a7c028a6060e800a81e2581a3f1ee17a0a7d41aef067d8d067c419fe077b4b0075427041d740819bc06dd01b7233706dc01de60a38028a00a1f8192b0a1a81a68077c81dee62b1aa2f212853453a009502987801a3d1780a7cc1aed067d0b067bc1deb067f018671ec0bb0a9b41877188c85f85d41878074d41bed06fdc1beb101a67077c46c46a44b01fe7 0x126400c3c0372508100a26800a3003724c8100826b0091003725c810081f40071f60061fa0051fe00422100322b0020a4e40079a01842a7e2630a1e81f6c076c01db807dc97575381e281b307d9828ac181a721f41ec17117006ab01c3a0a6845bc19f622f7fc0a0a81bf8115f41b3657c06cb028fc063e4192412ea5db43a041c3f1ad5e295b421a0418e301e0a9ec1db5509801f6f2c6c03069bc7a45b81c377e40a48c1f63067cd9941cbf63206d8c1f6957206aa4297e22c07dadf845e81ca3076cc1b61072f41ce316d36a224078941a33062eaa372d68157d06ef81bbc06ee828fe33016601c0a9e41db307d9d25700a6e892280789428a30788c28a71ae0a88c8f81f6d072f41f650a3cc28bd0a2ac1b31068c466300718c1cfd066f01b6137a070ccdf80365510137cd9ecb5a041a790a0a41bf757ad9ec74a041bba072e01f72a9c754a045c805c2a74076b88e41f680a2981b2c068b02aa007d814f428b810d07cd82a670a0a81d2806091fd81cb606ceb2dd4ca41081abf06e941abd7f911fdc1a751bc0150a9d01efa072d829ec07ef86b41a743a00dac81eb600a07ccd423607d941cb507cf42a731428a353a06ca41ef90c28271ab074949a018217f337f072cc365d520106ae81eb407ef1ac000c80a7e5223407d8c2a6f076a41cb3626070f41c3906cdcc3701f6165070a58) (cond (Nat.blt j 38) 0x16419a7064988c42941c7b7663b2d28107aa81c682a7660f2c86811ed0a1ec3981ae0d74eb2b047c8006a1c1e41b01b81f750ab9029731bc078e41e376b31a306bcc7b01b75077ed3001a9e078181d41801e380aad01efc071d09847f50f41af22a1079981e64079d86c828ba6ed066b479cc908b8799c841d62066880141bc1c77004065071c000c2aec0022be0019c19019591e90719c2aaf2351f827c0a2d406018c19190610720690a5808b81c2806d881a7a0aba41c6c4450aab82aac07bd969c8ec7dd0dc1c7006bb09ec1e600a2d01bfa7710abb8297e06fa088359790ec198c632a0663594a81079bc1e6d06ab419a4078dc6a4bec80708c8941d391bc068c86e01bef06fe42971064e98e0075f062073401941b818418cd5f107ed01ba41e306eb81baa06e981c304f70a1f83fa5d6010a5bc293f0a48402614d810a3b81fe006aa94a0c86810659cee802a1cd01141e2895b742a047d2636dce811a206b886ec1b64077aa572d0a8101b65a06a8e5d398ac10e572dd2811b60bf06aa42f46f004818c195a983c62b041e7062798dcb4a041bfd070fc1df795db43a058a47d0192b06900527400a26b00b079ec02c29ac00c0a7880309c8031b00da95704029d00dca9004021c00eda950404429b2012600372608101006b9003c1ae900e0a5e8034297b00e480372548100c (cond (Nat.blt j 39) 0x106afd0560063882977071fc1d85071e47dc282b1ee066cc1a7a2630a78ea36d4e81b53c62b066372d6810a1901ee206ec01a7e06b9c1abb078d81af0002941e41842cc290288f2c18be0a684326f06e8c2aef07cdc1caf27c23847806cb4af01e610a3d429bf0acbc1d61070a41eb1064067a01eb333f069d81c67075f400a70a40780600b20a30a138a062f429a00086541049b41ba106a90706bb46082aed07cd41cad27a23647606cac1e3f0a3cc29bd0acb41d3f0709c1eaf062067981eb133d069d01c65075ec00a2782941c829dc0b0301aa3181aec079b82b34141c6c20297e26c06e801ab8254e418bb0a5c01bf0071c87c02824069cc8ec19af98db75a043ea54e01067fc19fe98d753a048946c800a60a107e0a70a907d681fc2c0297a26806df01ab4201a7f954c62b041ae70adb01e63079a402e5504162f36f008543204021d504153107cd82aec0a6c029a26691eb328541a05ee4841ec81fa30a3c46c48ccf1fa93db52a04fd41e26001a429d30c297106fd41ca70a9de57721281069dc00750720a807e0740770a0065381e8f0a50674428c1e01d81ac297123f06dcc1f31626620482aee0abb02ae70a6ac297d0a59c3fa60e010fe9738059887901e617b393c652a04906ed87d41bbc06ee1eac28b00a5c8039909410087520041e3a3ed198801abb065f48ba57720e81 0x400c20ec2e2003281ef50031c1c640030f4483848e000c29e20030e627e004481db80046029630035c296800207abc00e20e10e40b20f00bf0ba441e8c2f92b22650a480406da81f6e06f802201bb206bec59829bc06af81db2064d81eac00d0ef0c1b6907db41b2c076ddd2d94a8106bc800eb0bf0e10be1c1ecb402bc80f30e02f62af26206caa5d318ac16b26b1081db4065b01b3146b0a6e058cbf400b20ad0bd143ac28fb0a3f6d9758ac100e6525041bb926c076ae636dd2810a6d00281c43326070c41c2f0a6cc1ab5076a4192d07a8c00c1c62004071073f40102d8aa80101c270040a688014bac0181b01d3400506c075fc0101da40030a5840082b6a002b41f82d82e02b02fc2802ec1a42bc1f429a927707da41bab06b8d70a5ed44d98159029a73a02850ac842aff0a78c29b50a5fcfd59f07f81e7b7ed701908c01bfb7e60a3ac192b07eddd2331e00c1e77081a72347948ac1e79002b81f02d42ac2dc2b02f81982e82b42a560a5e81cf2102afe4829a827606ea81ae24d58c29b41fd079e9fb029e267b07da1b0637e522f0a3a9c0a5f8906fe8192a2321bf93d752a041e7500852120429e407ed18f4df5cf81abf06cc88ac1af406ed01e3a06bac00a90790ab0650b70a60634cf0a6949cc1ba7))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
