import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,false)],[(3021,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101207653080400ff0a98208040381d948201004ec290c8201004e4210c8201004dc1d0c8201004d4150c8201003cc2a6042010000000bc1076510804012e043210804006e00fedc504006c00edca704006000dcba40401c03b7240100700fdb940401403b6e50101b600372e501019580372e48101700cba95040480372e181002e003ea6101002d8036a6101002d0036a6081002c8036a6001002c002ea6081002b802ea600100400dcb7604000000bf040372dd010000001fc100cb97604007500b987104007300a9871040000005f0403b718c1002d803f2d941002d003b2d941002c803b2d8c10122002e618410050ae00cb761040400365d94100e000006f0402e5d84100b00a97650402402a5d8c100700a97610401802a1d8410045c0261d94100000003c1500261d8c10018402a6158101f00a98540407402a6148100c009875304007200cb65504007000cb6530405402a6110101300a9842040000001f040261d1c10019c032d914100194032d90c10018c032d8dc100184032d8d4101f00cb6330401002a609010000000fc100a982204060032d88c101d00b43220406c02d0c80101900a43240405c0210c90101500843220404c0210c80101100743240403c01d0c80100d00543240402c0150c8010000002bc100cb61304018010c85810040043212040000008f04010c8081 0x1008e03f6a6201008d83b6a6201008d0372a62010021af006b06a4372e5e01006a869c372e560100694372e1601005b037261601008a43ea616010089c36a61601005f4372dd601005903725d601005f05e4372e5201005dc372e1201004f837261201007ec3ea61201007e43aa61201007dc36a61201005b4372dd201004d03725d201005a4372d5201004c037255201007b42a6152010059858c372e4e0100584372e0e010079c3ea60e010079436a60e01004ec372dce01004e4372d4e01004e84dc372e4a01004d4372e0a01003f037260a01006e43ea60a01006dc36a60a01003d83725ca01004ac372d4a01006c42a614a01003c037250a01006b42a610a01002f01d950a0100484372cca010069c2a60ca01002d81d94ca010078c3690ca01007843650ca01006fc2a50ca01006f43610ca01006ec2a10ca01006e42610ca01006dc21d0ca01006d41d90ca01006cc2d50ca01006c42950ca01006bc2550ca01006b42150ca01006ac1d50ca0100384372e06010059c3ea606010059436a606010058c2a614601005842a610601001c01d950601002d4372cc601004ec2a60c601001a81d94c601004dc2a608601001981d948601005cc290c8601005c4250c8601005bc210c8601005b41d0c8601005ac150c8601004a43ea602010049c36a60201004942a6142010048c2a610201) (cond (Nat.blt j 3) 0x402effedc6190403a4fecb61904032733a12eb9876190402e9fedc519040128ba97519040334128b9875190402e3edc6519040378fcb6519040376ecb65190400feba965190402bbfedc3190400faba973190403260fab9873190402b5edc631904036afcb6319040368ecb63190400eeba753190400fbb975319040362cb653190400ecb9843190400f5b97431904033ccb643190402a3edc6219040338fcb6219040336ecb62190400beba96219040332cb652190400bcb9842190400e5b97421904032ccb642190402a2b964219040328cb6321904026ffedc609040324fecb6090402a72ba0aeb987609040269fedc5090402fefcb65090402fcecb6509040263fedc309040261edc63090402f6fcb63090402f4ecb63090400a9b9753090402f0cb653090400a5b9743090402eccb64309040233fedc2090402e8fcb62090402e6ecb6209040070b9852090402e2cb63209040229fedc1090402befcb61090402bcecb610904023c066b9861090402b8cb6510904006db9741090402b4cb641090401fbedc3109040067b9731090402aecb63109040063b9721090402aacb621090401b20fedb980401e80fecb980401e61e30fdcb980400960081a100a6402ea55c100806500ba94704018698036ea5410041a60043c02ea1dc10031af0021b0006dc6d0372e6201008e83faa6201 (cond (Nat.blt j 4) 0x1133547610a040131437610a04012f527610a04012d427610a04012b327610a0403fd3f3fedc7690403fffecb76904042afed9769040428eda9769040426221eca9769040425236edb8769040423234fcb8769040421232ecb87690403ffeda87690403fd430ed987690403fb42eec987690403f942c220fb987690400c7f003aea54100fd50a07f3ae61da4100edffb719641011b3fb2d964100206b0022bc00fb50807d2e61d924100ff87cae61d524100eb7fb718e410118bfb2d8e4100f94fe07b2e61d8e4100e9ffb714e410079aea5d4e4100fc879ae61d4e4100e87b7194e41010dbf2d94e41010d3b2d94e41006f2ea594e4100ec86f2e6194e4100ddffb710e41006daea5d0e4100f886dae61d0e4100dc7b7190e410109bf2d90e4101093b2d90e41006b2ea590e4100e886b2e6190e41006a6ea150e41006a2e6150e410068ae9d50e41006bee5d50e4100fdb2d950e4100cf7fb718a4100fcbfb2d8a4100dd4ea05f2e61d8a41005e2ea5d4a4100e905e2e61d4a4100ccfb7194a4100fa3f2d94a4100f9bb2d94a41005baea594a4100d905bae6194a41005aaea5d0a4100dd85aae61d0a41005cee5d50a4100eeb2d950a4100c87fb70ca4100582ea5cca4100db0582e61cca4100ecbf2d8ca4100ec3b2d8ca41004e2ea58ca41004d2e9d4ca4100586e5d4ca4100ea32d94ca41 0x405ecb62c31b0405eab64c21b0405e8b63c21b040372984b61b040370983b61b04037b952b61b0403a7942b61b04057636a987b51b040368982b51b040572366987b31b040364984b31b04036d974b31b04036b972b31b040379942b31b04033c984b21b040365974b21b040363973b21b04033698b651a0403b192b651a04033298b741a0403ad92b741a04032e98b641a04032c98b541a04032a98b731a04036394b731a0403a392b731a04033f94b631a04037f92b631a04037d92b531a04032b95b721a04033794b721a04033594b621a0402f898b521a04033194b521a0402f498b421a0401e5543761b0401e3542761b0401e1532761b040438437651a040436427651a040434327651a0400fb547631a0400f9527631a0400f7427631a040165547621a040163537621a040530b63c30b04052eb63c20b04052cb65c10b04052ab63c10b040528b61c10b0402b298b540a0402afa8b630a0402ae98b630a0401ff543760b0401fd542760b0401fb532760b0401f9531760b0401f7431760b0401f5521760b0401f3421760b0401f1321760b0403e8437650a0403e6327650a0403e4417650a0403e2317650a0403e0217650a0400a7547630a0400a5527630a0400a3427630a0400a1517630a04007f417630a04007d217630a0400eb547620a0400e9417620a0400e7317620a040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1012b2a5ed4ec101ae12b261ed4ec1012a6a12d4ec1012a2612d4ec10128a9d2d4ec1012be5d2d4ec10128a62dd4e81012ee52dd4e81011fa62d94e81011ce92d94e81012d652d94e8101a921e594e810178951d94e81018c771b94ac101b9ad8f2cac10118ea5718ac101186a5f0cac101b82d970cac101afad930cac101af2d8f0cac1010e6a7194a8101192616dcac1019b918a61ed8ac1010fea16d8ac1010fa616d8ac10119e5d6d8ac1010e6a12d8ac1010e2612d8ac1011865d2d8ac1019810d261ed4ac1010c6a12d4ac1010c2612d4ac1010e65d2d4ac1010b260ed4ac1010a2a5eccac1018d10a261eccac101096a16ccac101092616ccac100ffa9d6ccac1010ae5d6ccac1017aa596ccac100feea12ccac100fea612ccac100fd29d2ccac1010865d2ccac100fcaa6dd4a8100fca62dd4a8100f9e92dd4a81010a652dd4a8100faaa6d94a8100faa62d94a810108e52d94a8100f9a62dd0a8100fc656dd0a8100f8a62d90a8100fb656d90a8100ef2a6d50a8100ef262d50a8100eea62dcca8100f9656dcca8100fc652dcca8100ecea2d8ca8100eca62d8ca8100ef656d8ca8100fa652d8ca8100eb262d4ca8100f9652d4ca810188cea262d0ca8101884ece56d0ca81017fe16d0ca81016ba1e58ca81006d551d8ca81017cad97146c1017c2d970c6c1017bad8f0c6c1 0x17bd87ed96a0407baa97dc6b0407b9a87dc6b0407b77ea987dc6b0407b4a97db6b0407b3a87db6b0407b17e4987db6b0407af87da96a0405a5dc7fe5b0405a3dc6fe5b04076dedcf65b0400608b2dbad6c101cfea772d68101cf6a372d68101cee6372d68101eca61f2d6c1015dea5f196c101eba61f196c1015faa5ed96c101ea95fa61ed96c1015bf2a7992c101cb6a772d28101caea372d28101ca66372d28101c9e9772d28101596a57192c1015c2616dd2c101de95ba61ed92c1015aaa56d92c1015a6a16d92c1015a2616d92c10158a9d6d92c1015be5d6d92c101db958a61ed52c1014faa6dd5281014f6a2dd5281014f262dd5281014e2a6d95281014dea2d95281014da62d9528101d821e5952810148f71bf8ec101e932dbf0ec101bafb73d8ec101ba7b73d4ec101dfb2dbd4ec101df32dbb0ec100ccb593b0ec100cc2993b0ec101aff71b94ec101dd32db94ec100caad9370ec100ca299370ec100c9a59370ec101aae6372ce8101aa69372ce8101a9e5372ce8101d9ad972cec100bf1d92d932cec101d8ad9718ec101d82d9714ec1013a2a5ed8ec101bd13a261ed8ec101392a56d8ec101392616d8ec1012fa9d6d8ec1013ae5d6d8ec1012f2a52d8ec1012eea12d8ec1012ea612d8ec1012d29d2d8ec1013865d2d8ec100b81a82592d8ec10129e952d8ec1012f6552d8ec1) (cond (Nat.blt j 8) 0x116b3e13271cb850e4f94215082010542108044f7f8c842417bacb4e32b0616d08281012b11e5abdbfd3c5ef5e9402108081310c90da16dd0a81085410805ca04d804b14756fb73d1e3984cb3b057f16a15801d8c4201076320807b2cc4241ecb320904cd09f82a1042010a84208050b10a20add06812af77901fddba1ad05f070fa8418043ea10a01336278984db2b07b6c84241ecb321905ef004797624be6a012673c0e6ecb543904d85dfceedbbcb95ab43df2d398ec133b2d0c641071281d4412fa8c754a0550b6fe654390441334a900fd8e897a3f98c42411ad1407a0768ecb530907f94c42411bc084310804067c46d4b26740fa7306e42ba6a20eccb4e53b043cdc9419fb2dd0e4127a00b9741043ea5d20173200ecb75041fea371d28198dc75a07b1d08641c74e52b07b1d50e413640fcecb7529072df996c1113811c8291cf1bb3f9484241fe5321905e840b4c652a042c02b821d48601849752a07994842410842108040627edfcbaa04042bedafb9b04042ddafeb9a0407bcedfcb9a0407baeafcb9a0407b8dafcb9a0407b6daecb9a0407b1a9dcb7a0407afa8dcb7a0407ad0609a6372de8100186cecbfe6b0407bd5e7dc7fe6b0407eca97fe6b0407eb87fed6a0407e987fdb6a0407b9db7ec6b0407e4d97ec6b0407e3d87ec6b0407e1a87ec6b0407bf87edb6a040 (cond (Nat.blt j 9) 0x153156d1af0087422053d1ce01a99f18a17807f07a82890e828c1cc29492c1da12dd4a81437101e12cf2df8cac184b721a04057c4f07260762108041cc21484201634854b62b04bc5d8c000c653405fd45842c005320065303045cc21d4c2010148c2064ccbd48d41d01e16cc1d804f952253e1a07b20f40af072178130064d9e887d822340625b2077075013e05dc3cd4f45fdec5395dac182f7f9643060a45008431404de8289a9144ae013d94ec5f5ebc2b02bcd8cc94ce428398c84241142f43d02c42bc04f47237f554182b17353917b7ad0ef0aa0ab0ad4e16f706095fb41a8021084012c416077236485b632a041f3f98c8241013c12f5bcd4d457b37ad17dcb5e64b05dbbf990864185b642a0407e57fd4b973f07582b540a060ad506811000ea0e83428fb1d0824101f81fe12d1ce830a71a03ea07582b431a041c004e552a16c77e4b27382c1c86918c96e13e90f8fb81d60ad0c28107900018c854182b631a04c91ee804e06ef063f5da46f44fd49459dde42ec1d81dc3dd2b5b8c02d90d8100cb631058cd6fc6cc1a4684554bb42a5d0a0173c482f84a80150c5013eb17507c00fe655041a01ac5e93c004a77a14613ed0a230d81b420a04ee9fd804b84e14fd13f77106e4a56bb2251f3984c63b0402d4c8c162b5b756f1797610763218053a80194c4c112b087531807b2dd4e41 0x123176b49057b0fd9848043f6616010fd9818043f660a01233288066c019ae6fb6a712d1213a112343710bcc3c418310aa0c5fc90a87418044914c005a45e922b060f44e83cd19c8f54bd2cc3f005a36ea00763000579c8a4183b00874360418360a87308047f45e46d44d898cebc39c057f5e42262ba066e018b6060d002a1d1011fb1770a901698187e0e92b8edb6329040063843fb2a2010feda88043fb6960173b56577b7a97bf739063883fb652010fed988043fb262010fec948046ac5bc4b43d81ec196f062841863060adfdc182500b8431049d01b103c19e1062ba12cc82816c18c3e72cf94ac1cb3e62b05ecc18b21bd2a1085320807b2d4ca4184b531a0475a200653270478c513112b84b753a07b1d4ca414a1125fe62109045a0012f4bb12836f014d1de212d94e81497a46a41861127014c9dd85f0581e84b632a049c5fd43f5d9dedc38802e0c84184b321a0402d8c9817ea5d107116216098dc73a07b1cc82415bb2dcc241ecb7319072df94ec1428730a0421cc4201428731a042a5082010a958197b65dec3cc3dbb1d486410a9754804cf49ac3d83060b653194e810e7178015a7994c86411aa087532804012c1684fe7347620bb246c887f043e854b63b057fddce63194e8117c00e6535072d798ec10ed84b532a049fd1e404f873c4a25e12dcca81cb7e63b040528)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4353619c92a36d928133d062dc0382a5086010098427042841a271869879cfe805311baedb631904ce018b227a1b71a81a71fc1b01ac017f0182b6612a3062d42a1d0a0113f1f41b21b100186b06888684f9ddbc1a245a70a87218042a5c86011f122d00b972104ae83cc5a4000eda97041ec05fd063d4580cbdab405f37e07b663827a062b1ed0193f00fdba4041a5fa81a003b6a5415b65e206906c07564cc0cb10d01941a2a106e55a03f42a5cca01d97e63b0405ee5bb06185612c5bf06632963306727b062c49d418a732d0620694311320689d42ad0c684018c40c177a18187e10bb91d88013bf9950c6410b64005ea5bb0fd983804191142c62e27006288ca04b4184c901a223cd8098002a5d101061e418ff701849d418ab32d16547f742b31b043f650a010608765398ec117e0f51e494dc73a0429bb1cc4241142c8be02b802a5d501542731b042a550a010001d4c8c10ac0a975380765f996c101ca1ab8c85942c14e51a2016e57896a915fe260061c819e16ba2ae1601343b41402d94d01062bc1863066bf2d4c4241e53210904c9c5f83e93a405b55be066f5ad84c04c9ca97e9698e262061e0d23c061b97a82e48b09d080874108042a5d0601541630b07b65d0e410875418043f65d601620014e51844983f65d2014bced97539041dc05ab5b476e5f00fdb6480418f6 0x42a14ca011222bb245909bc680063c062804b0df17985942a1cca01267018e81870061f819af065c97804f819612d48681062bc0215008100854120418755f957f2237ed2284210a8521804ad2a371d681cb5e62b049983fc00619d9ecaf5937b0a87538048f972252240669c8b08a806646a92eb063f58c418b7060941c5e0ec24614e8cdfc6881f52069fc1a7d0063211041908c018ec22b7760654aa4d6e85bd1f82a4bb84ecae8ee86061b994c84241754b62b044c04b0dd806606a52e70874218041b01a677b46f83341e65e643a43e1b52273419700aa22c063a8f6742ea2b646a0854218054858c2c14b2222128432018f0186b6650696a12e3063d491a01f33ad37b0097433047c41a637b073c061987886d86986e018e64f24ee6700a82b22fa0aa0ac2ec0da9758042a5d4a01226eda943905d6d90a815681d0858c2c113685a942a04063476d069c418bd06167956753f76f73572706d0da974804d80db8ea8880196a0fda808043f6a16010fda828055d4aec1a3e063ccdd4611ef52e43e420fb06f07157b00183000b975104d8c7b83ec00063101057a43cd19c3c005366fe2a253e72c061981836742b61b05d52d8ec17b60f4532610b04cf43dc062766c2ae30422000a8742042a402a5d181062e85360538726018901833061a496692ab062f46f46e86edd062d402e50c41) (cond (Nat.blt j 13) 0x1062fcfdc4f81af5065c419b5064ccce4021084812bc1ec32600a854404d9c193952b2310bd001a672ee2b2061f1a9818ea06ad019e6066a01970064f018ee063b297661281065a4ae5aac197716508f9430658c5cc691eac18419fa066d45dc5c8edc5a00064e819a606afc6c006a3062e418e73e31731a7063e4f9c21e61a927616c6231ab0671aa32101a8818e6067a859021cc82011663b3165ecb732907f994ca4123984b731a049c419f31671695e884b621a04214c4201060c99880061c59ec18b1062fc192106b06ab41aab06aa419bb065f41965064c418e7063847c802e1084127a6a00fda848044e43fb24a011a10ad86c15bd5b5ecb42190418367aa77c6643b64c5d16b8021508810a54208045e0ca019e21306646766806af064dc29cb06ab9fede9dcfc8848887c888c8902b51cc6907dc21c842015b64fa53a4ac00a9724042a484201100194c5817751a62f91f10a87548049e80066fd5864b194681069d9ad3b2d44241064a54cad46c118f980669062b4ea44e49181a757e976f6ff6b10065320041a72101976ecb52190419bc43b5fb0a21772732afcb7e52b044cc0665062a56945bcb2712ad13d2bb23a0199018a813284b652a0510198818a616c205b49b80661062944c612d8c681061d81a280b76c4f8747b18c86415797a51671078c1ab5173754c63b0418b43a2 (cond (Nat.blt j 14) 0x40369d50162c0da5428040725460068f01b3e76a3ac066f91884c8ef8e13f98c86412300602ec59ee654219050d8b8c7c8193e0fc0fa062c007227673a9066ed0fc7d4b88193d0d851c4351f10e10fb2ea062bc3e4072106ce9d98ea019ba7f416762a5304cad1774ac2dd398ec101bd9bfdca018e2764064a0eb019e2064e04b01978532067a979818f76e61a606b8c18018f506ad81b2700eb6330418737ff7b73f32a50064313049e13e13a13b89e836a10a016c19274d8bc019084410e65b2060b87ec36a50a0162b34500654220421d50a0100b654504db806f673b37d08742080419ae542630b0550acc6c13b2a9e654a04193172700b652704197c2a100b5325048d90fcc0da742804037deb7543904369d4a01dafeb7a0406ea0648d39418ad72f063ccddc3dc18e20ad2b253f67713527600972120419740da921805bf53c4cfc2b0ab52ec369d5201dafec7a0769ff9ac1c75e32b0403f98d4123501b8818fb0ef06ba89a52f4eddf8c1837727063acdbc193b066b4da4197b27813f4f11e65f5065b4aa84b406e16b86ea501a6f00feba40418b60eb6b10ee0628dc94d9c197906284ae4bd5abcbec9e49d85a43fb692011c3b0422106ba41ae7060d1f80ed36dbf8ec12652394b91e01e222d3775ed2334ed0e12250a8421804ce806bc0e9721363065d41a6a2b52722752f76a9 0x52065841d81d0fe8ca4280298076a065e41ae40668c192d17706dc8bc55941bd0dd0fc1823062fc1b2106d7af00b96410436a5920106cb8fbc4a8cc159fb0c842411354ee72e07e1ee01d981929065fc5cc193e066c419bf06bf4f7ab3ed067fd2952856a44d01b7f067ec18dcb47b4c2f20c4a0cb86b12f44948d51e71d798ec107f0a001d9019277a93eb067f528c4c9cac7ac197d47f067e4bc0ff45c419bd5a7061069ec1b7d065b51d5cc419b72a24a1064f019af181aea065fc31aa13b4bb063c45e04f42d88cd1dfb1d4c64107d07e01d8819257a73e9067ec1d0371d0a0107cc74e63b04073f7a43e6067e0bd7b2dd46412fe56d0875108059a3f994424101cec18fe7a03e2067d11e84a5c8803fb2901064c078419633e7067f51fc36a5520146806bc003fad941065c459419b157b551cc1a6f06dc51ec19300688c1ab22c4c18eda941963a9eb75a04ba96808bc03fadd416a522a621571fe73219060a54c681065cc86ab0da82180492fb2ea3150a81371539cec1dafec5a04072f063c9dd0ed819e86fc066882881af306f1b76f4067e819a8065e81968064e0192713c3bc067c9146c46a26d57247206da01a663ce98fb9298b3be0075435044998c59ec19392e15771c8988897e55a4196d007310305a92d5398ec1ecb710904bcf6bfad681542b71b0440052340642f0))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x10cbe4be90d90d1cd8bec1a76066b86c616dc868177b2a454e845e007b04402d948812f23fd0785c1969773066a57ee152ccac1125067a15d866b6605a4019484c100b7522072dfad6c136a062d4de4ded4f49b43dfb25d4e4138028fdc1c910658cd949f84e15d4bc89af2d78cac17643ea22701df8fd4196176b066bc19f106995f8c02e14841067f10a8bb57c83f440cd899e9c881aba81b520a040064f9da019ac6ac13f36356053e276066b8ba9db8dd080f0000195094112443809842080407a006920193a06cb9fe9eb0ef89069c81a2228b4e0182060c11b0b8cce40537064e5fe41a710638dd8c19a7081ab8069dc68dbdccdd2bc1a65066a45f89cdda43f8336f0eb0019387aa06880186806db8353a5380fe066a03a9da36bfb268100186667e1b90b95b6069b00772064064d5e9c19fd3b9192ededcfe41a2b4e306ca440c193306ecc9b0ad821cc8601067d1cd8ccc7e51982d80770064cc1b2765ed4fdc1a2973d0678c19e9066a4196817d14f9c1b670618dfcde94edfadbf96c167867c069a819fafeb521907fad4ca412fd5a85324bc4ba4622323202ab5b006bccbf06ccc00197b76c775064bdec419753f9068bc4141b32066945e419e557f068dd8cc196406c8d51c1b7406384186d4610ab2f30702e706bc94f4ba4367f07213727f623061fc9b01cd9f4f94371d4a01 (cond (Nat.blt j 17) 0x5d6590a8106690eb88550c28116467d729631a04032cc4c1d96ec3b07fb0c424101f8c19a6060a11a81a7c0b507406d43a183bc694af47a41a664a2141938063903c03b11d1bc819f010de419ee3ba3bc3271abec97439046b1bcc1bc019080c11ac1b106590b855d807e00609519cae97bccd407bf06688182446608ae41a620b1070069e019a04fe3237a4124267002c01bc19a17ab067bc197f54227b6215ff069841a337b106b1af1b81230144419a006dd02bc298197e2ed4021b712201ef02b803fb2d8106c06543248197e06dc8290f2eb38018c80c1064f55dd1e401950dc12003990d4100e654505ff10f81a704f6067d08fddf36a7996c1da9e64b041a66081886951801a784fa1ab1f63756ba46e0325398ec1141a341e463c7700658007b2065d46fdfdd0e41a6b4f1067bcde83e1ca7d8c8424117006aa97b0a808cf2dfd8ec14e5066ece9c7849ef25f98ec11a7701a7217f43a0024bb0a07c197177b066fc1bab06ea41abb069f41a65068c419e17a16c8ec49048c4e9dac193b125129773108dc05c1fde065c1de819b006fec1ae806b909f93c13a1398bf41aba069f01a3006781e81a0fda548044844d821392776b10019e21b677c07d71dc03cc3b407aa7b3501f1b065b5ddc19ad7ef06d841bb2063fc18ab0618fadbf8ec11f27306bc3252f52ad3275765a806798c 0x4a9f65fb16c15ad070012c81c34061e81b11e81b47f41872066d3fb194e4187d965a050854c2c14611b406c061d41b41981c81d41d0000cb755041ca43e95a1cb53209041ae00c18644ac075310804193b004f0c89094c4281cb75319040061bc8d81b81837070e819f17c5fec6319048cc19ea43646c46a0db742804ae4adb2dd0c641436422063061061f8186a1f400182c6c186b1ee06a060cc1c363c1869060141baa2b42b742143506a941a35fec643907fb18c241859742a041c2d118f18b07d1ce8ca40060c418287373a30619d822e1ea067a5fc41b7e00dca80050f1fd918818683419782b03add7192c1066f6a1f0c6c10c7c1ec98e0021c840106bf4006189517f38473400875220436dd4a0162206a80617f4a66e63797ac0025484201258c0b1000609c1a2d7fe379341ba7060f4e3c89101e0701825070a019bf3623b5065e4025d5041edb74390494317eb437060f403718d41065b0a93b6d90e41975c64b051f019b01e177e72a0a95208058b478c5d029484201b72c31b06976dca8101ff5fd0dbd206dc89f09fcfa50cc91bb060ed2941865064c4b30ee4d1703a5cb0c6c13d001fc81831008754504361d0a011f60087424046c4d7f606fdcfa8fa09e89df67b2de813e30d97428050b0182a063e01968060d036a5ca011b347d060f4192905431080436590a01)) (cond (Nat.blt j 19) 0x15760fa875806a3fb5a810018a4196072b01ba706cf4f00754330418a60e152a0729c1e41a640aa4e032e4ac066c01d0c4201068f419ff062a52217430a042e99b884662a90d87218059ad9d52ec2b41aad00187f06281106ee01a260729c1ba206ce0a6f4062882f54981ca3075069802992f0ca92a002d90c41062941d9086013001d08481005421205898b0d97218050fffb0c824166666466edb4ec3b04a808fea1f6d2c146c2ff014a4021d510106ce93b01c6c063a01afa53600b5425072d5086410742108072cc84241cb521090599c1b6b00186f0ad061d81c77071e41a30062b85ecda49d42801cbd06bc819f606006cd0906fb4bdcbe9190b0a24aedaecb7a042886a018ab5bf0a300cb5310440c2d418e000653230538c5d4cedb065bc0072e41af052a681c62065c9706bd80062a4d901aed07c22c071c81a250d4a41c630718422c006bb818a02419e248795bf828c290294298006cb418bb192fc5c40061c11f12894e81964066e0f88da7b6d94e414bd52516f1730018a433f06ba164fe401bee06ca81d89ac1dc89c5c428c186c43a060d01be106af92905a8bc19d19b74c53b04e067fc716d542631b0548adf1952810c1879066ec90d9654804a46a1bd075061f81d81bc1ec1f81f4006dbc1b3710aa803b195415b0468073001c334b5062c41ae3101b6d06cd7fb14c241 (cond (Nat.blt j 20) 0x10018f3066e41d3c073e81ce90659401d9500138196c063f8906ab001d8c4010d97318058d8ce41be6066c01926069a01d4c8601112d81d484201849652a041a23001ec85d4c2816b5071001ce047c0b6636067c01b74849653a072d4c86411f8065b01c2907806f880064fca1849018ed073c01aa7074c9fe5fc41a210688c1a250689c2e0ba81aa10678c55233714ef0d973280434ba06bb8acc5f95c819be066e873ac66243573a0d975480418f15391c19eb00193c063b10fc01d8c80100764200419fe067f0da8da69765d2814f52bf273066ed8a509cc428123943f734067e08fc1af2063b94d94b909d4c6810aa067941b690018bd064d81abe0fb063901ce5069f81bc1bf606f801b765640738419200e4067a818fe701a7806806381f067e9a3bc19fb8ef439cb00b96510434b136552976d8a810f87380018ba06b8c36a596012819200018b8541a81b7153f6819f5073801bbb063062ec1bf1068fdcb41cfd3a70f6072f02b81a790bf4f53634e1067957069cc1a35062fc2a1d4a01008752404361d4a010d97528053bc8c018e133c0e14a906cbd3cdda43b818fb0ef0eb0f10f00018b2062cc36190a010f0065210804ec42ed8e99252981aba859642a0418f74ef00da964043b61d6010fd87580436990a01d8ea96a055f11f363fa9a810018a80a8642804cc4cc297590a814bc 0x109ab41beb12c0019780d8654806997b0ec10b40b352e00193b066d41965064f01b3d07706dd41cb83e717a201d60132565075912a02801f002d90941143ad2b01d7e7b007810ca41b35072d436a192010748b69fb1ac127307e442840073e819d6b40067f81b707367323254ff72206bd82f801d8840100193e072c4f801b3e06db81c05cc193c074f41d3f5e22f820036a5c8116753d444ac4994ec6f53b052b92bd1fdea05c02ed7b2ccb0c6c16b9b75c32b05cb13e418bef532109049a01bbb2690f76bf5a12f4097521804006cf41b375bb06fc479879c1caa3b9069072075b41d3616c00da976057066d9cb1bd0bd065be267141d24066801bfe101a6e06ad01c6f0be070a019b2749653a0419ed075320804193a14a001933075a59ed29860f60b216606ed43a819610019a2074c41b5ca0032cc8c1063074c85995fcdc4de4361d5201181a680b7fec321905d258ca814244ed00ec635045801a3952f84d962a04400192b0666e1741d6c066b41d2c160071901c2346e06b87fb18ca4106aa019bc52c0fed8480613658e8119e801abafec210904010c4081d96ec2b04da5d258868101d258c681466366467415320a0419b5001b26066f81b205a42ba06ee86bc6c01b300d9741804b90556b4ddac183f068dc1a7d00b6325041c3706ad0182a46d00431000505cc828106ab819a6105))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x106d885072981c7e4ed063a90982841b280ad5bc5aa06d829365ce810e1062d4295042010ac0ad06ce01a340a873180400769c1abe7f2242f96985d3b1bf8ec1064a53b8e9765f8cac100197a0668c6e019a1355bd08c2d42f81da406ced5c56cd6b4684036d8d41edb630904ff76dbb0ec163a063f93cd38dfb03ffb6cc82413390a542180539add30cac16212bd0648539a976dd281071800366150176ddb7e32b05461082810619c365442010019e7065b81a350b20ae1ac073a81c3906ddcfe5a075c94164577281aaf072c01c7306cb419bb11794182d0065211054c8207833b1c19e806c882a939418a200196c065ac1b6d082c42d029c1b75201aad071c419b932f06d981ce64c1d341aa601d70162501ce83f70b0067d4ccc19f92a606400196a065ac19e4065b02bc2982ad7441ce73f61a9075bc5855d1506e90706ab01c6c6b800b5327041c6f072b01af106d901ce4441d324819f5076a41d61066f43ec1e81c3b0719429ca9133380819ef7c1a2b060065e41901a40065a41a30067c0c066b16a02ec928361d06011c2f801d904015387e60be06aa65ec2b0400659419be065b82a428029512c1ce13f01a3075a44ed5b8f6f0066a01b7e067c01d6d4e14b10ed0f552d4b6075fa1258ca810769dee4680284036a598130cc48074e819b668369952015a10ed8748043f61d201 0x41dfa62d6273f4db6e53b046a95a93c400699c19ee067dc8b019f50a15e3330477129132069e44b81df806ebc19b7075919950dd047900dc980058a98917a003b6d9411f30740753f04710766af4f15675685384f2edb3109048a01d85cc187a7b807828197853d7b5938cac10738dfd4eb96bc196f0ba18183f3ad076095421806617592c1076671072d41e0021d4401062f819700a951080404d9f99e836dd52010709c1cb307415a062f42a50420101b714cccf818371ed41f07097b6dd4e41985c32b05f9d38018f1003e819b0302074854c01b20060d00122066bcb74025d094177c7bc069a00261d0011fa0678c1bd6c51911941de406df45b01b7b06de41ce1460063c41a2d5f7a8db65a042a15060106f9d0d8f881a27974c21b041b6c00d9852042eda0fed8580761fb0ac1a5d874a040066f58ac1b75065f41d2a1f2066ec19d6a50f06b8bd83bc3e01a3f076f8021d50013330f87548041bf55ed5e75ab5b569b3b64377003b7184167452c52d4fd0ac1ee00fec6505ba87c32b05e807064f1484021c84810729dee4dc95ccd98193307ea8db75a05999d071f00366110106295061482810d94108040094210804290842013234a77b4a4d982a046c418b7fe6521906936dca817a7db7e65b0400bd081ce44f306b8dfdc0066a8197220fbc6fc19a8515d8b8d0a50a82f01dab) (cond (Nat.blt j 24) 0x17fa3c1d78409dd1fec510905700b643505af81cf0068999b18c0de5caadd318ec11c1d783b20658edcb146c1081e613b30649042280b2065802bc006384186f0a82108076df94ec1a8db72a04006fc4036d9541edb6529041d61edb520904c73a0087312041d217f5edb6519041d6aedb51090418b5074949a36dbb16c100fec5507b6d94241066a17a0891ea01d20061a91b81d264ab2b773e073d819a2b73c62b05060c8281063c818c00c18f706f9419ed07598e8958aa76e0a81001a2b26006f8c1e2c068a42d57dd2a95098f58dd09941bd57d524001a7a181d6306d88581413c57206ac0187607b520077e08fc1a280b45f636316506ab01be22ce84ed01a7e068c1da84d44ec1b38072b293594a81068e41b271bb0a86548047b2936d8a8117a061ef597b0ec123a0019fd3c8e81a230af5f14a4078901bbd318dc306af421ac074844bc1a6f068ac4b0df0038206dd08e41a220ae5f04a306ef0b636312984fdfa1fe908c1e84c8dec1a2a008e01a210ad5ef4a206eecd298d41ca50ed4c84241065c1d88eb00068841abf073bc4f01aa3236067fc2ad7b52801bb92c86330fa87480484a2077b8ce41e21073d158e93594e810f61227795ff06ed41dc384ff9edc69c1cf1069f42a194e01171d65ec2b043dc032c84c1b53c21b0418af73b0750019fa4760c6b14f50f01c7c0019f9 (cond (Nat.blt j 25) 0x1528310a041926001aa007f06a727074e401d50dc1074d01eb807181f8819e80668802a151816310f26e9067b4507aa81daf075dd7d0d067a41ecff01b7b62d065ced5318ec1db5e63b0436d50a01001e5e9cf9c1c3b062f418b55aadb7e63b040069e01dc02d94d416ee06ac01841c38069800194c5c100654150419340086512056c93941d3f0758436e08601070720218430a041d35066ec0072d81a7a069c41c1b6f8074a9ec002e58c412ae0076530041cfa006543005fb402d94c01072f09079981a6a29aa836d8ca016a74f74f4661073941ca50da9638050e5ee1dd81ea4076881d6c158cc2065d01978065d868c69c187a22c27e228001e6306feffb1946416721a61a506cd0c9d44281012b819befec6509046899bc006994ab5f81c801cf6001a6406339bac1cfd2a207095e69c5c1da3065b5d074fcd281a3367963d3a61c19e56255401d0c40106788706780250c42010a4310806936dce81777db7e52b041f41938001a3e118dc1bff411075c527ff501d7d549f161d77486e5073dc1967601da03ba065ad880a18b066f6dcf146c1079a57c0187c3bb7780094212041cbf0659d4d80068ec1bfc34e075b8f2794d1075e84541a386856e2073d1de81db94e34e6630072d01c74429061f818204bf7664a2065a18cb146c117662226d065945061a40068e41bfa2cc075b0d 0x1077e41d69073e52f95ec1a37064cddf5fec018c8041076c88ac18346f83b71602e6fec620905ff41873075079c8371cca012de0075321043654ca01141aac7b67b2d6817a306e47a0648f67b1d681067bbb1fd8ec16b0338001cf22fa070b01bac752b61b04ba0cd8c86d82c1ecbf63b041d6b001ae3078fd5b83882b5da81d7c060892c5fb87fdbb01cec770076981b5ce01d3c06499fc19075b1a7a207bf0dcdce8c846d418e6292ec1cfe2f63ec00fecb3041c2706e9c53eef6542090550ad82c1ecbf65b041cfe012d5a991f5486d82c132d74b532a041d39cb5f63b04006ae8be04ac1d33061078f8dc018bd0b90778c1a212b17e742736a0a4761075cc294d2ad0975328051e3d94c86414b16a0ec7f65b07fb18424107bf5d0b186c1064fb67b1d2813bb0758dfac006acc2c818dd7287e0363241d3c29dc9c075a1ca81f5ce81d6c071d01a786ec6e66aa53b0c694ac859c1d3206f89d801d766601d2ac4c4eb74c62b041f4ef89b0006ac42c1ef8ff81ec01d4c98115ce41d7111d6d8ca81b75c63b048002b1ee83074d8476638006ab01d61142adee4021cc881074d002610d010741c6cb75219041d2876229cd81d6c001aa80a77b53f507272f075841c69063b418e5dc63209056dcf072a8db74a04006a942901bdcb01d3e071982a5486012ad528431a041a3c067d3b6d84241))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1edb751905888187e341dea069ebb5cc4241061bd0a14c681a85d73b04183907bdc1d6b569240126060d11d01ce8065b819666370af001d6b364125060cd2e51060fc1861074fc1ae76fb2cc733177076a4ed81ce753700b97310450ac0adedb731907b6dcc241077f10817ac861cc281065a45ec006c84480182e4b430183c074e8cfc1ae26f65a973606d8855ec2fc4e9595816a81e2e0eb7a8076e81ce206ba85d52c8183207591521cca81561061941dbfa5db84a046b612d8c2810e9071bc0073f8cec3f0182a4b0201836060e01d3606af9bc803fb69010fea84805ca05b10f41d7e0ab0a577200873240519cea81cbb4ed060bd7a52e51a53cd1d85e0196dd7186c1b72c61b050a1d4681174171001af60f50608d2a4298281db466f906c075fce98381df41daf060d4cd01cb706d076ac77b507f11aecbd46a81d757a3076e4206addbad5f9cac5981c251676a306406a63a174065071001af50f4060892a02941fddb036ba181f2e3a50bf77c076b81834333074c1bb9bb15f58e5ba9d2d8ca814c1c3906ee57001af30f20608129828c407cb0e8c2f5de81dac060c8cc42074b81cfe6ec6ea06557b6376e8070e01bb84ea6bb3633d0075e800f17ff4a50a20c3e1cca016f432f06ac9b995e5cb1c98584184588006bc03bdff41981d7906707ca50f4e802e9ddc1da9060bccb81e6c 0x53078a402dd0d4100b732304187b3aca4d873a04186cfecb329042137363072f5ddde8c9b4401d9b63b2de8100d9842049a8011cf4007e801e6872fb73210904020e8c03fb2d41072a41c2906eec1b6106c97fadcca41732b61b05ee5ced94a81075b01ea356e521075eb6a7adec162b063e5c94293d9484241076f0284006cf84f44a1f94186b37c3ee4ab4f10ee0e87b5069061e41de1075dd8e04075e41d6973973773506b5e95e656f7330708c1bb573b53566e5700dabd3f89ec187362d0a7532b61b041fc1dac001ca13ac0780790778c007bd01b3b13a1257e2066061d81dbe635079a0021d0081075cc18730619d3b43a8391ec529c02e18cc137706be9cb9e5e25e17ddb9d98a0db7328046428631a057ff2dd08641070cedcf186c11e30a006bc054af0075402041a39001b33104c818604e678186c061b81d6c37106bd1ca1865d816edda11d56f01e6007cb838c2f5ea9a4a03e30fd7ba077b14d0197a0ad0fe1e11bf501d764e906190307e093c988939029869c04ae1ac6c6bc006b994a85b9880290036e12f060f538db061a4186b075a41af172555673d1a107caca094c4006cbc4b9a061a81f2a36d060f13881868075a01af072451573c1a0257e01db2075882941db80f97b662906ba81ea60f186c1428310a041d6222a7fb5e815b45b50bc0b67a3073b41af55f4589) (cond (Nat.blt j 29) 0x419ea06cc01b361bf22106b881abedb5e62b059e80070e8290c819d8ffc8c878018ee07689b0f4110f81b722e47a61ff06ac8e06be09064d1aa0b3068803fe231079c46fc18ed07686e0f14ac16190f200ec625041af306dbcb847f0031484c1b83c21b041aad07adc1eb11af0065203041832064d821d482011c1af1531620b04192c6a00a8310807b6dd4a41b73c21b06a36dce8101c8949b2dd4ca4176206d987c04ec1aa0001bb21b107fd418f717c060e41d7306dec880026150c1008542505a841fa10085321047076c851f9201ae47ba24006eb81ef01ad063cc5e01835075bc1b77085321804254c8601062f418bb077bc2a5506011f9548321a059ec1abf00db852041dac1f3b83c62b05ecfb1884241001bff3e4541de106d9c1dbf77b4e81a506952936d8e81075981b6ea4db83a058b01f7f5a5078d41fe7063a4b8c1ab10073213041afacb73219045e07f058c18fda4db82a05ea3b6dc86411f147d6731fe063d41aa7067ac496936d4a810c3a81b3c6312418b0cb83219041de10768430018e2141f6e077809854b73b0552084281075fae0b186c10018aa064a94a99e5f92d4b186c1018a4254c82010629c18a5076e42a550201548320a04007ea81e701ed06ba8006dc9517113c7f9078ac43018ad076acb4b4081fa9079bc7b0d001b7117013b7f800b8740041e7d073 (cond (Nat.blt j 30) 0x1079a819380a0882873077a01b2e6b906f901db61721a6141ab06f0000215080185a542a059941ff300a0a1bc1b2a078d81ea6222542861b04015080c1079901da6064c80214c8010f807aa41b6f0f30f400643d073901bec576078c00078dc1ea114286a0e143c076fc1be707dd01f3907af41bbb105a42865842c61b042f297721281079a5a941bbd7f1001e3407ec01fab7f0060c9a9159000bd1f90819350ddaca981b71064f41eff00283207be9f841b70010d829c1e3306ee4283b0bb0a61f7064941db906f841ff307b9c1eaf078c57e5fb5a814e81d42b01d08b41cc1f3a06b067078ec36e152015ae0899c1822060b8be02bc0071bc1bf61f50649c1f380721e0061f4e07a9c1e310b93350648d0d01db72672f6a4dc63a04c0789968c900b7540041e33181b849d7ec6f52b04197406e90bd88c4207bb87999061a8196e68181b06ca9ae9aa5e746d002a652f651a05ec803f995c1007b81ac2c81db00a0807a8c5601b035a9f6df98ac135bad68c1b6f06d847a019f5065a49b14f4042b23e0b00a0b81dae0075427041b2106cfc1dabfec621905a8d68019a22968c9060d88001bea42823b07cb07a41981dab06ecc19c6d0187100874120418f600cb855049079c42a0c860100a8734045d868d4d4183d08180606bec0079d82a01da607fd8782d4f18ac11a5a4db53a049841938 0x47a478c18b0063e0d2aa1a45360a280695cb03e18c01ae207a981bfa1558818f2f65421904032dd4c12b51a11b298db74a05af9b84182b1a353d07b94196d001c35072b91cdc0a2843e08d0d065c01f6c06fc891a00a1f03d01ea206fd8dd0a994c8287007af8287606ea87fc1df606a181ef807bd81ef40638818be07ad01e3e060a9af818b6a5db64a06d0b186c11af06a881abadb4e63b050f2976d0a81001ca9070c1706cd48bc7e818b707ba46c8287c0f336f46e10a854b4cc08065ac287106e941df1065d41b336717e306dfc2061e46d01a671b65ae1b506c940072a08b8197252a46d58287b0f21c196a07d981bec0c5e828760ee079f01bf036e32f07aa01e29069a36bb2d6811b2001c2d22c1f7062d05065a01ee26b01bd1b707b800361d1014c1ee5065ac1fe107ef018370618c18612766b76b4275060d41821062e57e81eef06284197136900d9754041b300d954280400ec0a1a9006cd08a01dea0a0981eac07988c065b0196e2dff84b95ac4bc406cb82060d96a41cf6062807fc1dba0a51e207cf803c1eab2272c196b065b4306cb41e6129ff55a8282307ae41e3b0eb0a1a41b330a1d11981de91e0061ec4c8c882f829c2065f43f84c07a45cc1f3d06f9400709c1e6007aa897fc6af078e91943a82868381b321bf061e8898a065a8196c081b2c5a7061887c418ae275)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x10a1b81de2073e01c726be06fe01faa07de3f2d48241066bc1a37159f818ab001c75072e018fc2e307ae019a62018ec23106a8027640e9066a81bec4e576006ac0186c4e601a717d07060fc371d520163207dd01f72066b03b6a1201061ac18a700fcb75041ce6fc753290419e5b75c62b04d060d04c40071b41c6e581e3607fa01ee707a9c1e68335060dc2836072c50063d41aa15a8248630183729d201241efa081ab0066a019a007db9ad01db80639019e673c62c001c75076fc1d23064dc19317b833dfc32109041ef6a75c32b041c7d063841a75060bd8b80071a41c72072b018f007c8819a606998287107483f2cc82417e4001c67072a818ee07c801bbc632579076e819a4001c65381cbf079801fe032d0a0b885a0060bc1e7f063fdd941d770688c182e155e00369d10106dc01b7807bc81d360759018bc066f81924065e1cd001d50881372dfd96c1065f81e7e07de98e98f01dee001c62072eca079ec1e3c060add841d73067fc182a0729418e907bec19b1065fc1d6100b632704fe9eb0192007bb01c74001c3f071808078e818290728c18e707be41fba3270a0a3fb69da41079e01eb8edaf65b051fcb5439041a761818fc074b81c7006da01f6c56ffcb53090419ab00306fe80081f7e001c39072c81dfa477238223063803f0287a3780600a2951065d01f7007bb81bf66bc 0x41a6807af8182272c002a41e630a1d01b419b907fac1a71068fcb0a4ac1e23662063070fc19656e5061d81967070f438418fa06bd400e428293f0a1882e002148081082929078841841c3d06595b8c0073e81f6007dd81e419a62eb6af064a019640bf06dfc75209042975832b61b04020c80810c3a89ffd94c82417fa0019e3060941fad003c418f2003c018f3003bc18f6003b8196b003aea771d681003a5af000e8062f400e7a9dc74a0400e5062e400e498dc74a0400e4edbfc3b0400e20678400e10678800be95dc73a0400bc733002ee5771ca81002e81cb4002e82d000b9072d000b8073ac00b7073d000b6fedb6390400b4073dc00b3fedb5390400b10749000b0fedb439040073981d29002b41d3a002b01d75002ac1da6002a81dab002a41db8001ce0077b400a7fedb2190400a50788000a40789400a3078a80072e81e37002841e38002801e61001f41940072d43a190a01001cb342d001e479c0072ec29d8ca01001d8371cc601001caf432001cb67f9001cb5060a00072d01826001d237a9001eaa3ee002874009764704006c00dc734040072b48d800728c03190d41001ca100c6431040071fc9a40071f90840073d8ef40073d4eec0061063071ec1cbe06488ba41ebe066b0e0619891418f22371d7edcc028a907dd080eda828048614c281768061cbf1d4c2412007c2870) (cond (Nat.blt j 34) 0x6a3b65a810fe87480403faa101e8fda6a041965a65dc2b0403aa59010ea653804007fec287f0a10669cb0e9062d0d0ed9648041ce4101abc4a8b53c20b059fc2d93fe59770ac10a1a000a1b45d314c8424143c77c073342c0031940c1321c50b041cea97dc32a05dc4007fc8283e0fa0a5801e0197a060c8b061065f83b6612010a4f4282b0a2a12801aaf00b5435041ab2067e0297e0a1f01ffe064b41ab6062a43b65d201071bc1bbb07bd428c014c40c1060a83774072f8bf01ca0975dc1b042ac0973dc1b065f714e810a8532c10b0400f0581e019e407fd840a59c2965077d01a2806f0b20b1065c03d83065c83b01b36082934078b81d700a1b01fe812242e06ab81925062841c680030a5901df30b10f50ef54296606e0819710eb06cd429390e30a5a8196f0609c1b31078ec1eaf066cc1b67067ec19214f5720064900082963077c82c03d0381bb9aec1aa4066c818a6075b81fe6001d2507cf43b530699c20bf0ae06df41b7b061a5bb4384a065bc1b00069981d019e03a707df028ec0ec4828c2fc287b0b0fc63219041e6906bbc1838207066bcbd1ae0607fb439c1a73065b4193107dac1da60b186c132500a8426043752c61b041b3a00a9c3c8182327d003982066a98f0bbc2a81e6406e066e81fec069c81aee067a81a6c067c018fb0a1a83f03c41f6e064a818777fe72a (cond (Nat.blt j 35) 0x419f3062ac28b11344f307d9d3b01853a41f7f07d060b53981c7b1448800667c506b881ea03691720a6e03c019f2062a828c2e419f607a0a2901e320a2c01b7c06ee81f7e56f1334f207d981dee0604e842e0e87548041ec182b0678c19ef4e4071e7f6c842414ea5b6cac11800a2801e2e062077d0ef43a19520106af4d901f82d029b30eb067c41d45b419ad0a3f04c41efb5c4bc8066891dc1b7706ed41c37b32c10b043e44890b32dc1b042a595201965db3b0419e70600610620630669e99770ec10640ea6548040681ab60a3d5007ae859829ac0e406798187e0770ad067a81b81eec008742605cb8207bb41cbd4f506f070ad30f20028760789028360054213041ee70a1a5706ae43941ab333a3c1d02a829a90e10679c1ac58c19e36bc0e874280418f356506780807da83b65ca010718d7a0032cc54100cb311043b259770ec1a96dc3b042a594a01025d370ec197dc54a0439950b0c6c1001e2f52f001aac0b807bf01aaa32d00b6531042979533143a2d9770ec1975dc3b0419af4b70b67a997db52a04000c6303054870c2c1074a65f714a817a4004b429730ab066b42971781d0283f0a09542c20a2c5599606bac1a2d0a0cc04c28240a1c028a80f6741cc29720aa066c140a5c04b0196c07a881ae64b23a17e331aa8287c4b10e152a076e0287407880d3a50e865380419a9 0x1136068ec3b660a01070b86d81a36063b81a7a3bf141f645b8063c81f7a72c5af5ec5b37e5070881bf80e0067a25f719681c65210904017767d5b0067941bf5017069d8187077f5ab0e30f9177206c83e029610a4805cd50dc321804032cc9c1302a2707e914a44bc1fbc068c01a32063a06b0407af01f94982e8186a523072e2c87082c1164963dc2b0492000a3ec6b490a8904b01a2d0f3481a7177a068bc6a612a5ce810a4ec5b54941fb80bd0f31710ed965804ed018fe06598021d4d01063f01964074d81d3207ec85804fc18be963dc1b05ce58868184a963a06a5b70ac100a3ae1660629c28f10a3cc2934069a4021d50810a0d02d43ac4ec1b2206cb09942b01a28067b04d44b5d4f18ac106d9468add7182c1066d0861d42812b0521c60b0428e60e898dc52a04013f16612800c7323041b7767a06bdc007006bb02078a019828ec0028ad078ec286d06f07d84e5b106bac1aef17b0a7843e419fb062cc2b0389ea8312e12506c4e106dc41d7506ed41be70a38c3a1c86010a40650028ab078e4286b06d07cfcc5af7a806ba4dc05e429bf0f7067e418b10aa0e00662061c19f7067d5c41d141f275764e2759632a0428818c28e00075212041b6d7ed17a97db32a043a000a29c1e350690a60bc0a19c1f3b216ac40e842180403a1d101067c562818019ef07a84da85cc29b90f1))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x4506b8028f606d997104801ba00a9f82064d01824068b41cee0aab068c1a78064064c0012813e0c3fc1afd1c2a6c1f706de6dd72cec1064b81a3a007d450a3a42a7500cb435041abc0a3c82a690700791ab068f0b00cb737041bb500c753504007606ad41b828a13fa1221381f11a8060501b6f11ff4192d06dcc1929068d41a711a2170321c60b0453b01e506bd829360f8072826370ca816ac163001cc1ab206b0a1f9106db1d0ff1351a5202a360a2f8286e0f60a3b01a7217f177179985c62b04193a126101baf07185d4f182c1064890a14c281001a6e169175068c8fcc1aae3aa33f06498ca1d468137f2828bf13198dc53a0400f812e06c06aad78028ed281b730f173d1e706bb41af306dbc2a6d067f07f5012f081a674c18ff009541ac1aaa73c0f712d1e61711650a9e950b186c1072eea77152810fa9428043b650a010a38253714e81532c61b0418fc06d88e8018f8a9fcb7a0403418c1aa27347ab5b70ef1251a350f9c6f84902a3507db04f46817801a62068f81a60063e83989063d86e81f3006ba81c36308193e81cc5ac5d02b258b706c107d0e7082841c7d5267a67366645f907f9400ed1230611a1482a58ca014e12a58a815e0067bc0783a84802a30138068f43841ae51b9068e418f1069f5cbd6c81c21067b96ff1950864107f8045f40e2731070900703a03f82a2e (cond (Nat.blt j 38) 0x106f81ddc28a8778076881a652a56ed072e1bb805c2aa406e8520a29c6a9d1ea0828b50a2941bb706ca4a90293f076841bbf23d77701606e801b220a4d0ff510a299c747a429220aab9b0aa8c5dc1af60a4b01b7c1c1b43076881df20a953280468c306efc2abd0a4f419eb06c9c1d23482ae106ac46e0050506df81b200a4c8fecf0a291a6c5d429200aab861cab82aa10a6ec297e0a5e81dec06ef81bb43f60ed954804bb84cc6901dad06abc5dc28371bc0a2ec1c2b721c60b05521c868101006de81afc0a4b8fdcb0a28165c5c45b828fc0aaaadd32cec100b742204aa02a7b16d078f828760829b50a5e02974077981bb8065901bac2ff0a2d88881e2217107fd0182b070a80345b01b7706be4292b3f420287d4d416e16b1e00a9e8296500b631204182f075e01de807e88206bf81ba20a4d0182206ed85bc18b2220075d81c2c068e4018287b16a4478401cc8441fcb7219046f01de5078e428710a1fc5f82a7606dcc1af50a49c1bad0a98428b11c193f854b72b06a365d2810a69c19bd0a4841e2906e9c1ff70a3bdf8c0181b7006bc829243ed0a9c47a42a7306de1998186300b7535041a650a694296f0a4b41af706bd428730ed98580458858c3b6a160106985fecc9c1e2507fcc0081e6a007e44a85801f81abd4225f20a3fc90a9b82a6c0a3b41ba507500c6535042a78122 0x1706c510aaac1c428bd0a4dc2aa906f947f07d8b22642e061ac296106ac4eac91b20701829a70a4ec0210c4416ed731c60b054a1cc681065f50c81a26073e81cf2725079b73c60b046ec1e4ecc29ad0183041ad06b1e523506ce8296c5c6b02aa606c06f806061981aac47e2429ee1f7b32c60b047c02af50a4c42aa306fb46d41cad743c61b050bd0b81cf607388ff41a227f77210750a6a86e01d801e223206cdc2969506a490aa8c1a41bbd0c186306aa51ec7b860abcc292f079ec28b3066fe16dcca8106899c80dedbfc1a20065dcfec29321b106fa82964007b02af51f21029e90abc521a71c2aa106723006cd4296707895ccb182c1067f8031d0d41074d46b06b8293d0a5846dc1be707e0a4bc6981823079dc28bd001988b41b320a5910b41db2102a7c4828ee06ee01bf0065f002615041063ac28ad3ab079d469131651b306b85ccb186c11e70018818c8a81b2f0a5850a81daf306841b3506ee4296b060e40214c901061fc1bec00a87540428b10818e7076ac4069b82abf06efc8d46901abb060d86e000602489c1b3400a9756046801ab7060d06d80781dfa073e001d509416f2c632109041df41a8060c40214848117c0a5e473fd072edbc45e8995dc63a065770ca811e20620181ff06cb01bbe0a3d828b60a2982877736073801bb806ca85d42a630aad8297e0a5806b01875)) (cond (Nat.blt j 40) 0x41af00fda878042d470a6fc1f6b06cbc1f6d0ea9758041aec0fea7580403aa1c41076063841e6c4761f31d9dc1e6e068f65f719281172c642109048f41d2c078c0707a90192000f441ec2c14307b828f006ca47c02b81ba385a974a041f6023c0a7e9cb9a941aba073981cf4073a83a1486010ed97580403a1d5011c2063ed9c81e7f16c078ac8e0024d0abcf2d08424197dc42a065f6d0a81421c30b048988cc1afc06f9001c1c59f021e40a3981aff23f671071dc18f52292a212a06f8c7c41afb0090a607018898283e07fa81fa2079e09849801d60fcb310904a8c1d79072ddb9c18f20a78c1aff073f418b5062b41b7706dd428f30a31e300322100306bfc01099c00c7e000c9a00082aee001f89941bf006da8297c4650671bc2c2a250a7a029e4773070a1f06ff060a490dbcce49c81e36077e118028a2071d85227754c60b0654b182c11bf0a85208041c770a48c19b106b0a38c1a81eab1ec1ba069001e81e470a88429e46c1c24335077d0287e071c89841b660a5e11841bec76f0075327041e310621b70a6fc1bf726d062d828e906fe41af506bcc5e590a87208046dc18750072101041ea7071cff2dc42410a2f828fe854b71b040746c88ec1b6006f9920aab01c8f0abf029f4081af006bb81c4193c061b06cc296e079d81e3007a90286406fd01a2a0a3a8293c060c00382afb (cond (Nat.blt j 41) 0x150193700328197400312806ff80081bf30022a60022640020c6f001230a00a1348181a49e1e120064c01d39079e41a68002181dfc0030670638800df079e00101d310050a1076f801039ddf4011e0e6b32c30b0400c9fc008a90008600307706dbc0088d00581e02fda0f56c29630a4d08c89a49d42839fcb3219041be8074a8186e068e41e6a001cd2641d83ccd141bbf06f9c1be90660648018ff0aa988c88c49ac28370eda758069f6d92810799c1a36079a6169d0a81064ec3b81b6a00e06d0ef0724c3b89bc9d4287122e22c2a127f0ec1a70620a4b81fa506c9dda828ef161658ca816a41aa070b81b641bd0fe8758046f86fc1b23070ac7843a990a010110ea0087526041a2f062ac1e607690e87528046941b3f0a96428041c2800a0e706406518d064f42ae923c975dc4b041c260e3063cc3069bc69429e406ec89b02868527431a059ec1a2a001883067108e4384ab41e3c0a19828e400b6315041bb5069e01ee366a079a47a49c40088069e00143841d7b0042740032790022a80020600a18c0082a630196c2e82942ed61fa0b8081b3566a07b079cc18b8073c41cb76b00a2fc2a25078d41f6d56701a0ba7551f70a3e41b321f92ae0b82829e267d07dc0d0c18e2075d028600a2998ac2a201350a2f849c5e41e34065b41a7762d07aaa5cf70ac1078e499800b861b4c7d428f7 0x10020d40758c00c1d01a73003604ac00cf07a8800c2ac1ba5003))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
