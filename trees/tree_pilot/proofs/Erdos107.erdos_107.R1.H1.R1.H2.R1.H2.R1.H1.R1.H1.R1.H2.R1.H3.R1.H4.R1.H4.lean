import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,false),(889,false)],[(2782,false)],[(1709,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42ea4c601001882ea0c601002f81d94c601002a82ea48601002e81d948601002982ea4c201004d403fb7101004cc03fb7081003063003180081a80086001984b403b729010019003b6e841004a00372e84100c00db9840402c036a600100900ca9800400c19800ce002780101b402ea61010000000fc106a00ba9820404803b69cc1001a4032e1cc10019c032e1c410019402ea1c810070f100edc640401403b6d84100500fea650400711003b69941001bc000037c100eda6304006c00dba6704006a00da9610400c02ea1881002ad200b87650400a94002e1d8c10029c02a1d84100294000007c100987630400b600cba530401c02e1d54100000023c100ba94604000000bf0402e1d0c101300da64504044036990c1001d0021d91c1001c8021d914100600765460401001d951010000000bc1007654204010036989c10000003bc100da625040064008762504006500e432504006300d432504006100a43250407c0250c94101d00843210406c01d0c94101900743230405c01d0c84101500643250404c0190c8c101100643210403c0150c94100d00543230402c0150c84100900432170401c010c84c100000003c1008760304000000af04010c80c100e0072101040300188414100a0062103040200108414100600421010401000c840c10000001fc10032101040000005f04000013c1 0x40270fe6210904026e1a7ed6210904026c161db6210904026a1a5ea621090402681f1da62109040266a9621090402642328762109040262fe52109040260ed5210904023ef65210904023ce65210904023afe42109040238ed42109040236fa42109040234da42109040232a942109040230a74210904022ef64210904022ce64210904022ad642109040228c642109040226f542109040224e542109040222654210904022095321090401fe75321090401fc65321090401fa1ebf4321090401f81e9e4321090401f61e774321090401f41e564321090401f21e354321090401f30fedcb80401f10fedc880401ef0edcb880401ed0edc9880400f00feb9880400ee0fdb9880400ec0edb9880400ea0fcb9880400e90fea9880400e70fda9880401bf0fedc780401bd0edcb780401bb0edc8780401b90fedc580401b70edcb580401b50edc8580400b91220ba98580401200ba97580401af0fedc480400b30fc0ba98480401ab0edc7480400f80ba97480400f60ba95480401a50fedc380400a90f20ba98380400f00ba973804017f0edc5380400ec0ba95380400ea0ba943804007c0ba84380400f8076543804007b0e40ba98280400e20ba97280400e00ba95280400be0ba94280400ee07654280400ba0ba93280400ea07653280400b60ba97180400b40ba95180400660ba85180400b0) (cond (Nat.blt j 3) 0x100adffb590a4100c94ae3b6990a4100adbb6950a4100ac7b5950a4100acbfb68ca4100ac3b6a4ca4100abbb69cca4100b976e1cca4100a9ffb58ca4100bd4aa3b698ca4100ce0ad661d8ca4100ce4a93b690ca4100cdfb650ca4100cd7aa50ca4100ccf6a50ca4100cc77210ca4100cbf6e10ca4100cb771d0ca4100cafadd0ca4100ca7a9d0ca4100c9ea5d0ca4100c949fe61d0ca4100c8ff990ca4100c849a7b590ca4100bfc9877190ca4100bf4ad76990ca4100bec5ee6150ca4100be69d50ca4100bde5d50ca4100bd7d950ca4100bcf9950ca4100bc75950ca4100a9c8ebfb698641008e3b6a5864100ba3721d864100a848d3b6990641009fc8cbfb69824100bdb72e98241008bbb6a58241008dbb6dd8241007c48abb69d8241008dbb65d824100ae3721d824100ad88f7ae1d824100ad08ef6e1d8241007f7fb594241009ac7fbb6994241007f3b6a50241007dffb590241009947e3b6990241007cfb5950241007c7b590c241007cbb6a48241007b7fb588241008ec7bbb6988241009f87ee61d882410079fb5948241007a3b69082410078fb590824100793b69c4241008bc78bb6984241006f7b590424100a8bfb48424100a83fa884241009f86ebb6884241009f09fb2e884241009ebb6484241009e3f9c84241009dbadc84241009d2a5c84241009c86f661c84241 0x52b485d94281012ac85d90281012a485d502810129d085942c101295485902c10128cc85902c101285085882c1011fc85908281011f4c85502c1011ecc85482c100dbffb6e9a4100ecffb6a5a4100eeffb6dda4100dd8ebffb69da4100dd11cf72e9da4100ee7fb65da4100edff6e5da4100ed7b6e5da4100ecf72e5da4100ec4e8fb6a5da41010cffb61da41010c4ee3f6e1da41010bcedbb6e1da41010b4ed372e1da4100233c010a8d80de3b6a1da4100227100233a01098cf0cbf72a1da4100cb3fb6e964100ef4dc3fb699641010d372e9964100db3b6a5964100edcdabfb699241010bb72e9924100d9bb6a5924100dbbb6dd924100ca4d8bb69d924100fcb721d924100fc0ddfae1d924100fb8dd76e1d924100cebfb69524100ffb72e9524100cdbb6a5524100cd3b69d524100daf6e1d524100cb7fb59524100deccbbb699524100de4cb3fb698e4100fc372e98e4100bbcca3b69d8e4100ee3721d8e4100ed8cf76e1d8e4100dbcc8bfb698a4100f9b72e98a4100bfbb6a58a4100c9bb6dd8a4100b84bebb69d8a4100c9bb65d8a4100ea3b61d8a4100e9b721d8a4100e90cafae1d8a4100e88ca76e1d8a4100bbbfb694a4100bb3b6a54a4100babb69d4a4100b97fb594a4100cccb9bb6994a4100b93fb690a4100ea372e90a4100b83b6a50a4100afbb69d0a4100bd76e1d0a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405b14e7876a42b0404e587a642a040430853972b040528874962b04042c854962b040524873962b040428853962b0405a642c843962b0405a4743962b0405a2543962b0405a0743952b0403fe853942b04042c839752a04057a439752a040428839652a040576439652a040424839742a0404ec879642a0404e9769642a0403ee859642a0403fc839642a04056a439642a0403f8839542a0403e6859732a040564438752a040562543762b0404f3560437652a04053e437542a0403bc853921b0403ea839741a0403e8839641a0403f4829641a0403b4859731a0403b8849731a0403b0859431a0403ae859721a0403bc839721a0404a4879621a0403a8859621a0403b6839621a0403b4839521a04047c879421a0403a0859421a0403ae839421a040476879321a04052bbac320a0404f547c876ba0b040429874a60b0404f4432a60b040521921a60b0404ff821a60b0404fd721a60b0404fb521a60b0404f9421a60b0404f7321a60b040460873960b040364852960b040372832960b0404ef37e821960b0404ed721960b0404eb521960b0404e9421960b0404e7321960b0404e5321940b0404e3219650a0404e1219640a040360839540a0404bd219540a04032c859620a0404b9219620a0404a5768320a0404b5521760b0404b3421760b0404b1321760b0404af521740b040431 0x1019b2e1f152c101b8d9aa1dae92c1019a21d6d92c10198d99a1eea52810198616ea5281018fdd6ea5281019821ee99281018fa1ee59281018f21ee95281018ea1ee552810179e1d6992c101abd7961da952c10178e1e995281018a21d6592c10189a1e5d5281018921e595281017cfb6bd0ec1017c76a790ec1017bf69f90ec1018e97b769b90ec1017a359790ec101abf2eb58ec101882e1f58ec1017fae1f50ec1009bb276dce81009b327590e81017e2e1f18ec1017cd7da1eea4e81017d21ee98e81017ca1ee90e81017c21ee50e810199d5f61da90ec1015ee1e990e810198d7821da50ec1016fa1d650ec1013a2125d4e810139a12594e81012fa165d0e81016da1e590e81012ea16590e81016ca1e550e81015fbb5bd4ac1015ff6a798ac1015f769f98ac1015e359798ac1015e769398ac1014bad9398ac1018ab50f98ac1018a150f98ac1015c769f94ac1016f15bf69b94ac1015ab59394ac1015af69f90ac1016d95a769b90ac1017f350f90ac1007c325f58ac1007bb25758ac1007b325358ac1017d150f58ac1017bd5da1dae8ac1017c1d0ed8ac1015be12ea4a81015b5d2ea4a81015ae0eea4a81015b21ee98a81017990ee98a81015a21ee94a81017890ee54a81015921ee90a81013c61d298ac1013be1ce98ac1016ea50e98ac1016e1d0e98ac1016d950e98ac1) (cond (Nat.blt j 7) 0x4019084410874318042e508601439621a051bd9ec03f207643080444e10f200ecc1b5880ec4a2d0b8ea59a88f43fb662010c3c07087430804006a3a666f3e300d964004035909414a5739642a059c8c52a5f23251356a2001983f2dce013a90fcb8380402e1cc4137f6386683b64244f40fcb858043f2e12010fcb82806e3590a81b8d643a06e17592c15ec087321805ce594a8100d652506e3595281cb7d65b0450b7543805d5258ac10854218056b0bbc28d9b0050fd79950c2412256d8c80729b8da97a040727b8ca97a0407b2cbafe6b040336a7f9ac101bcb6dff9ac101bc32dff9ac101aaf69ff9ac101dd321ff9ac10026e401bd5dc5be21eea5a8101cab69bf96c101aefb6bd96c101dff2eb996c101adf6a7996c101ad769f996c101bb2e1f996c101ddf2eb596c100ceb25f596c101b9ae1f596c100cdb276dd68100cd32769d68101b82e1f196c101aedafa1eea568101af21ee9968101aea1ee5968101bb369bf92c1019f7b6bd92c1019efb6bd52c1019dbb5bd52c1019df6a7b52c101b899d769bb52c101ce72eb992c1019c76a7992c1019bf69f992c101a9ae1f992c1019af697992c10199b597992c10199f6a7952c10199769f952c101ac198f69b952c1019eae1f692c101c972eb592c100ba325f592c1019d2e1f592c100b932769d28100b8b27695281019bae1f192c1 (cond (Nat.blt j 8) 0x1215b06141d4189a974a62b057060a17bc1b188d0c5882c1973a21b0428005226bc4354fe17f56e0694524c2ddc011f41d90c6010a856c17d014f539c1854b8d974a054060d3b65cca410a638458210c42014cc5d882812ae5e5018b9898ab765398ac1b8d943a0404366a34340b05356b142a0ad4bf5ad0a500ea975054b803aa50c100ed94704189854183a0b2ea973290402e5cc8100b9734042e5cc601b8d973a042919a93e62b048ed97429042e5d0e0100b9744054bc2e50c601b8da74a050dd886810bc5f40139c2dd086010874218072df592c11750765b647c5f2317420a064e9886810b931080403a96300b9742806a5f992c100fc10e55cdfd4d6217e7cb9d43b0470b9721804eb15ee5e990e8193a642a042e5cca010b9321804e880a97e42b065e990a815f60ed002b10bc021d0d811a512f7bc4fe5f61e3076421807aa590a41002a063e44694216a52786830087434046fc4ad5c8008306b002954d98c0d845cdb8003ea0a40fedb880443bf6a86b63fc4640fedb78057635b73d62b05b196d92c042db985655e92f876ac4a000f98280ef1a95accfe51858ccf91d55e50036588015b45a8739621a05ba421cc420156a1d54ba6a847c1170097321055d52acc65082816e00021cc820178024c80416236e7166001dd0e0ecd9d099ceec3f2e0601637b8d641a043e72e7592c1 0x10f50d300a642205bb0187601389dfc3e93fc1d908201063e00261cc4107072d4ac4be12f0087322044f8365cca010ba732804e9432e0ca017210652660cb8528044e099ee369d681673098ed3ad1d01c801736fe2cc75a643a04ec059432e08601b8d732a0437ad08753280498c68406ff77d6f5474d7e653a04d005b03a93bc38dbfd1f949c01d90c010ba743805299cbc18189d0f0c00a9643042e990a0173a642a04dbca844e82e0c8601085321806e369ce815c6fb69ff92c10ba753805b85aac5b13b5decadbf99502410ba7218050e804a50bd52e0076320055d57ed0c13842d51e9c8c3fb6d6016f04a10f26244b41b91a717d435327640a05aeda9da95dd53b42e994a011774390875218065d690ac11c32e0c6013a0b97d42b0530b9753806d765ce81202d4c8601011e52d9b991dc3a01b003b65d413b5d790ac1377b8d753a0432e14601537642a0616e98e8108532080404717e60a94ae5e86be46f0e06ec0ec0e80eb4650a46f00fab8da93a06e36a528169bb1f888061a02803ac03b590c100ed6450403f9914167166f060dc183527c2200721f80c1d9f3f8d97e42b041d81c81d0ff57b00141c83a57ad1ed0902e98ca01011a1ad519838959db8d0f02fd6fc2dc44243f267b6795f306b0e51a6d97e64b05ac01dda0e6973a62b0404655266b24630bf5646e04390bc0b4)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1179399b89fc193c6327aa5ea0bf1b07ae1e00fc126db97329065ce94ac10648dba96e1bf83f8029484c117c061943f17c469e5e994e81233974a63b050dd88281531620b06d765d2810875318042d50c201975a63b050882e5d5201014a9ecc5b15c5e84213c5f523822e165737063f4d98d90b80ba03ac07f00e316b7a05310740705f4607802075175078064fc6c1b9801eb53277f5f35d4f54c0687b6590a413255d3f5698284289aa12f4b00a74230496520c19650ba42080532696fe1a2017bdb87f990824100d6545043987e2e365d6810875438065d6992c100f89007d6bb1a50149d4adf907859f92cc1f5dd0c5a00615326705253402990c810674f257b0760775630e8060c4d17546a00a742705195e6b63256f242d0a81a20f80ae24389780325d0e0107b06b5c1b45882bc500d654405fb10c5482c174a652a05ac00006543304e2c25d50e012cc3c05217ba1b74fd16c76a4fb0ba6438055d5642407f0ef0a56734a80725270cb853805c4e7060983fb262010974208043da5e995281282e9cc6011350c9731805785d7c2845c97e65b049dc25d4c601ed7542904403f994ca411dfd0c5508281003b9ce9886810853108041914dd086810651b0531fe65429041d508601002fc2e82ec2983a83a001a200a962306e3690e811fe0690e33ee3e80a36b5b97d62b042ec00fc521 0x12b30be43f543621b06e36952817b4dafe65a06e5358ac17b04f3d74e62b04596e35d0e8101cdd5a8019084c17f05754797ae2e973a134126136753a62b05ce994a8116823ed75e64b048fae5f596c1097542805fd405b9060996dc8a04dc29819b2060887c5b98bdc1e01e419b46aa23830b0bf7300fedb3806e5f592c11741b4087420805f9d5b06e05c1cc4183300d9732072f65ce810bd0649c035d0c010cb321805fb429403550cc1b3d542a0402690e943537f13616c1351ac1697e0016b89a1690182d1e663772512c7fb57a5ac1fd066851f01cd4e170e84244360cb8438044fc6990849899e02dd11a777c77ab84d62b04039949410084212049b83d02e9d4a013d4c51d451350af00b8526052d90b802d4c901170b5d943a0405a57f25a31f4b8da95a048888aa55298ac10c954380436550e013b700ed955052ab55398ac1122b8d543a04062656957b16347b1291fb0854318051a02e9d520123f62afe6520904c5d48281015e11998ac6c18843fb6d2017e45751e676c7225f017174019480c10ba6548042e994e0126a087520804e0fced97529044085430804150c42011ee1370fc46a017e019706a243b0cb85480421d506010fb541620b0451334d1a15ed7532906e35d52810b8410804012e07c334537621a040b4d973a072f65d2810cb431804062f176064dc0561) (cond (Nat.blt j 12) 0x5be4920a8dd6588681539621a0418fb0ba75180421d442010fd33c0053102045f3990c42410018200ca9002ea77b06185690ce0192100db5ff8187c62d22c2b5b74d62b04ab032dd0e011330a62e0cbfed7a052c8299fe6d75d0e8106a00b919fc9801d8c86016360dfe00358c9413ba2a72a82a92f42aa0ff2af00b85a892bd8e9da09c899002588401063ac192b3383287ad23526726427ae5431090419c18ee0fc13c6ea2f1008f018715fa0628c3c419ff061b5cc5bd4d8838ca8c3901dc794e7f967d42e0c26b72e0064adffc00af2f9783e8062223a0ef72f360067ecc7f70641ff067f5bcc186b0e12a10e20751e37ad1e006799f85ccd7e1aac8ec680186f6202710fa547620a04300db971057d06a44007d46907d02e46942d4c420100cec7e9a9832e5d601db9742904fac4844bc1e09e42d654e886c12a0244a2e57592c11a45770cb83080405f7061917d48bc391c90cd419f26e8061802d89d82dc1a9006b0097430046dd78859c19ef5ec061d45d09941a03f05b01cc9d254e98ac1747ac365d0e015e817d0cb94380432e54e0100db951041c921ee2776ac138754a62b0440caf09c839c8e6543190519dbe8b3006b31418b70018f40ed7ea2a9b94d52b05f9d3f35d394ac116e2c02a412426b7797b90e94f222816d0fd16100c9c798021d0c81706a42f403995141 (cond (Nat.blt j 13) 0x482ba0964218041a656e16bd4243f0edb964907b65952410fdb75805b99cf0df402e9d40175a421a0419406a233b063e41a19f8464bc418ef063c45c9d8cc24306585414fb8fd8fd0a6fb2bf4f60c873180518c03396a0063dc1999f03f6e1601589069f1dc1d80bb85bd9c49d418ec063b840c87438049ecb9dc8c8ee5d294ac10698418286f6060f06888ac5808ec19a41b173013707b2221750018e96681ed00a974704187b6e50a4166c063a4fb8fb3b6e58a417e26f25a14f9942a60b053b01aa443a2ba23326a1b02772781c801ce1d66926d0639018e6009742305699688b809cf6e7992c13e76ee1a5e9886810cb971804ae9e80182627b2651ab2722730c8310807236a4e810018bd66e062fc1969c8da97a04321c42010fc871805c650828100fcb84044fcbe00324062dc18b96607ab6e5063e41954065bc472309b28500c8d8fc192827f67c06988af50ecba002782652e70aa2bc00192c3b32b22b000c818f01933673280255084126200a952404fa0036a554132572872677e32b0ba54380402fb637064b99d05e0255086012e63e06a33ae34321d4601064e9be146508281009742105fc08eb21f592c1018ecbd418a86276392aa1b92742731eb6018fa063c818ea2e400eda9105e95ad59b56a13893906902b8a987ed16a1009754104af99f01928063f16ac6e9d6590a81 0x418c06f34f34e30ad368060b073ae001b270e66f2065b4196f06bc41b432108601c8d643a07236a528157100c8734052f82a0d8c18270fcb97804ea0007d2f70ac2b701be4eccec81a818ee063c019700bf6f507b50da01968401978449afb6590241072d96e54b04fc60ee58a8185b962a04192e063e019e806af81c365b90ec100b9654042e594a010b963280616e58e816a86aa0c85218042e5486016c993236a5681d95e42b043e323654e81002882ec0065802bdaecafc36818be064e170818fa06b8904bb2ba34cf406e8064fc2b9ae99062f4af8025d90415419362819346b32386e30fdb83804cd41c8a80b28306907806c2a1063c5583b942a05267100193b0706e00fdb8480402e1d04142edb7e64b0418ec0fdb73805cee50a81001a642018311c1850c802e733c0c192600dd818b3564062c4bb11f90a14c004ad2e3181b4006981ab01ab30b96428055ed2afb6e5824100976030436630c8732804b801a0af800c8321804afc190af406b3064c8c8819200648818347f87e47743ad6655a94a556f062d8ae86069f09a41950fc9a8a972365ce81317640a0418006b00649c1d9ab126a22ff063f418ff067064bc80f2155b95b001d884812b60c8721804180af1afcea02e988601062c12f403663651fe18e982e588601062bb65b90ac101aa4d88192006f2f8063d818f8))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x4076f3be066f819f0067984d5d841801b64061c1f30186c07311fd04841876366c8d974a04cccd8023343663355e2063e40066f1e74a067904cdcfdda43bc19ee061b80321d1810fe061ce16e5d28100c8544041f81b3d062f5bd0fc097ef062b419e9638066ddcd8d90193f064e57807a0faf2369d281cb9d65b07235952813fc0b95438049f150dd86c14291eb00ff5d90ecd506cdc186d06bf4e06d84f066ec4a9d801fc289cd819b17623419fb00b97420432e5d2010fdb7480418ae7be6eb06384b972a041929217a212e58a810fc84380403210d01303cccdd0c5d82c1cb9fe6b043a8192883b721a05800fcc19300e133318800fc41b2b061841af10076422041b34ed9632905780036589410bd063e212e58e81743921b043210c60100fadc9deb019e85bb01cc0fa4fa819a70f672c0b272237f065fcc982841927063fd824881fc4e8c8726061edcf419fd066fc60b332d3a03790f4749652a05fa0ec019f447dc87d65b04ed0ecc89550e582c106799ee8fbd0e548681064b40721067a83c41978065e91dd1f43c018267e42dce5086810aa00f8cf89ca41e818f8440190848137b7e93771f8063f418ff065fc3b9be8bf9c9018c1981975726065dcf06747a0ed5a8326061c494740074212055ad5ec32dc8601662182983f21ce010bb3b2063cb6e798ac1db7e62b05cee48681 0x11801d084c1763067d019a006f8819260c86548070f6dca8186c320a04006b9d1bc01d50c8106885e808e9ec819ab63c228066a58a9a88186706600fdba5041a221c3248fc2d418ec06bda7f65b0407b146b067f9ebc19a863922506af818c03f72d8177c3ff067fc18f943d065f765f98ac12254730670b107384ba72a044f5bb9ac00467067e99ec197c42e475066918dc1a647ab6352210668819fc0604c2be5d698ac184ba62a0612e94a81437521a0418f26eb01ea11891841b7b062c41b6107206e9418793f7676ed9652904183a077067f197a1067d1e9419f6068b81a38381d98bd5d4b84197eed96209041b6a7ff065955908c91f212e98e810cb8418043fae1201c5db84a0418290c543180418b466d062f08d0321d520132e13214ef8310c420123833ed97e65b071365ce81001b6f062941b3506606de4186d06dc498cd8c9959e099cd84365d520101de81a819fb061ed9a01b6f3019e77667783e9067a4187707e3cd81ffc4b018a13403b65cc100eb97704187bc8db74a050a035ed5eb3d9d418623232a185ba74a047ed9887f0182543a1fe1fd01dd4f901b6a0679019419f6061d8a127061f0833a2fe7fa061c8cec1b68061f81b2e7c1b72061981836663060a019e277306481fb8cf08891ac2e98c60166e23bfe6310904bfc8f216e99281d75e63b047db235d528163c) (cond (Nat.blt j 17) 0x1543721b042e40321d5012804e206d9c2841a6f06ff41a75069dd08819ff067f5ab020ed06a065f4197b065c41ac4b41b05d400609d38428108419f86650feb748041a730609019fd6ae27a06bb419fb67c6b0064bc1bbf007643204193253f0f5069b01bf80b7781b320767f1474069d01ae0071801adbc4029d51410075427041a02e90860100a842704189ea48065a92b9cfc19ee10191b0ac4a70c85438044d32369d68127d5fb27f14a805b0a85c01ff81c390b07f8069adfa9ff11b41a6d06a96e1398ac10ff1210b00b567106f5f938020c858172c72683ba72a0472050b6259e4c84298b4a127901fe81b2c4b4070d41a677f8067c5a889b81c2d066c419ef069bc2b1fd01a1f991a41a6906a841c03f03f82b42c99b92bc19e706c5f60ba7208041c28066b912a0ee98681728722c5db83a06e5398ac1a94e62b0656e9ca810c532080436e50e010ad6707e22f80a8b8ea95a051dc9bc07f00a27ea00edb80041a3c7bb7ed43e068f85f8020c4081c8d943a04a0cb810804ed5be8de2e3a1468107600ed857051c09b0063107b00fedb0041a357b4068dcb0feb858060ee9c68107117546cc8db43a0723550e8154ba62a04036d510126400edb5504006bfc029d80c1064d1d9419280feb838060ee98a810047660668dbc8192919bc0006bf01bf66a9061b802a194c106eb41a756aa (cond (Nat.blt j 18) 0x1014c41c7e06b9018753b177d42322e1eb062a0fa418a20678018633e806b992ac7e93805f91d199c1932377742a60b04fb0019484c12453ee10eb0216806890193a37406cf803f536b752a60b04dc805f233b2a33a3001bb006732b2b40c85318041c8000c853405c0702b10149ce9ddd52ac7f0e832369ce8100ab41a6e42e621a04039909013fe001b7a743e82d81ab5063859e02616e844b1001ba9701ab60628818a00aa6002ea0c81001b774ff681ab2062f980f70b366f5098d51d88681070a01a23067bc1f4183e061881ab306bad6d8da42e99060175ba64a047950803fadd60100edb7704a1ef768062ec7c8ce0600641030505d88281067d5cc819e5ee992810673e20c5310804bd805ad08741080421504201974a21b0439d8a0cf80060dd3c41aa4062c16a51ad1d402990901070cc19272784331b9241bfa067d419e1060d12941aa50c32e1420133b7b7625062c10a879c690fd000e33e24ba3683622eec8d753a040063953b81b39068b40063c94ad1881a34001b62069f418a90d98019bb0e207e1b35a206f8c18f152a064941a335f4070dd1848a15e019210639d7ba0e9086811341af1be3f6001a7b069f418b36a81b1063956815d818ef007642404006dac1a79069ec1bff064d5be81be5062fc3d818ed0a5141bf300a7623041a24062c818b0067d818a4229065521 0x11ec43d0b21ee0bc7e426c2e62fd95ba62a044b8ba10f818ad0018b8241aad67653773ba62a045a43c018b106c9018b552606c981b3e42d0c5321805190383176dce814610f9063ab6df90ac1221061986bded32f6a5e8146946a222001aff06bdd8f82068cc18e3061b11a8056b06fc01af61c1afc06bf8187d06c8108ced99dda9419fa0f3060f47f0690ea053fd10fe82cc006fbd5a81bbd16212106bf4187c06bfc1a4298fa8890889ee1ed819f9063854f50ac1bb106eb482f2066072a5cb20e990a81071e1af48222181afa14688e9833fb0c8532804fdc2c0006bb0186d426754a60b04006bd81b74639068b81ba2061ac00728d9c07dd4a5f3fe0158c1be806bd81887f418ba14f8debc1ba607e2636fd06ed84ec3e94d818b4061d4fe81afe072c12e936f96270d6cc19b437d85a643a059b949c19733b24a73bc3bd421063b55b0efcef8056106f981b3a0098741041af31fa062dc029d90c14b6072b0fdc18a33bf7ab43106ec84dc3d94c81af4218945119e616e50e81066c419af4eb269b97e64b04994aa09b403f848053b06bb87d418b23f3621061b41af03fa008753404321d4e014c990e068c8053806bac7c818a95fc0679c02a580c106ea84bc3b94a81aec5ff3b400875440419613b257056416fb97e65b04be57c57cdbcc193ecb9da5b059c032e5ce011f935cc6582c1))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x106f916cc1f4186506da01a81ae8c83d62b040260c84106bb01aee06d9018e30ec46806db06a418f1165063d41b7e52b27a4f45760a2092d07f8a881bb606e9819245a657706b915e0db5bc47a96e5cec1bb01217a31253ee77d57c3fd57d665066c0006b953b0fcc025d0c81063a5ca4c8dfdca903f20c6015ab06b8440ff1d4d005ac063cc1b6006406b895998b419b45623e306ba018bf0e84641a512c06da01c2016406d88c6e53f81f66ab06ee01a3c5a02600c93218041abf32e4f98ac15f9243c0fb402a509c1060c0182c107dd3b53981ec18e4b97e62b04bf432e4c6017f00f927d52e001ba006ec81b6206873d2b25f906b26d1300c9f1ff60ee486810f71e90fb016941bd3a81d09d036e5ce015342760168d68818e95383b90096432041bad641bf517a139066a4fb55d41ab500e6425057bc1b34063c802a594c177c33c068bc18e46ba3ec06ad54e58801abd76e33a062c82ed0dc1b3506bcc182a7a083ba42a051fc4a17c56aee3995281b85e64b049981afe3e50e42750875428072365d6813b9015e81b2f072e4f090c977a2001bf1579401ab400a6420041cab6a2072dcd2b6066bc9d86dc1ab51700f712c06cac18bc06cb41a3f063bd7d16e19f01af706b854f41bb12019290feb738050f4da96cc1f8187543e46719d8d4c9902c106e3e20c832080616e98a810fe 0x57816f3236dce8107800192d5e752a06df048b235d0e8107d06c8ded07c01b211be16557b36b4b500edb75046f836dd0e0123176c7240019295e30fe53d5a82ac06de01a832760be07a06c81ec47b41b7606be15f198c1afe1bb16257826006ce818bf061b4aec1aa473ba42a0538cdb01b09dd6a43a53887887edbe01b6347e0670ba36d0019275e15e006dd01e01af657a661067a0192506bf9ebcdec18f30fc4781b9064841c3417857606dd81bae141b3423e06ce018bd7e106a8bb65942414e07bc0c1a6f5b3061a81af306237c1301695ec06307163206d85eb0aa41950b0ae0ff819019832150a01016f8192457306dc418f00f947506cc5ef92f88ec1d41af906bec6d818fe064881b7306ead9d85a0ec17e8a9c4b859c1b3f2b606f0748c18dea8ff10a819018849405bd4419e406dc0192107406be9eacddc1af8063bc3e11d06d418fd070c05d01b7206ea88069b05e5da59d459c894021cc8015724ff4a512c16574ba62a04183106c2f594ba62a05e996cf236e528142506bb01a2a063bdda74e62b053d1692e3a9d6814ba22432e06ef0192a57d066c0ea57cd690fd005b5063f01be706da418e80f146d06d06bad5bd8d83ecfe01b6b1462819bd56b3ec06bc46b84d41b71070a45b41b7d060f0466866e770356a4183806ba41a2731076e1fc0c73218071f6e4e81001c2b) (cond (Nat.blt j 22) 0x1074ec1a2f46e4b50678c19625b353e0818303f53e952b1ef1bf4f0061a80071c97f019635b2060c46f481c1bb0064bcfa41833067c989c1d664733ea7313eb529001c74071c41c725fc1c03fae941072a003fa9d41065dc19b1066fc41f21ae06eb4192c4b04b1067ed9a8300e7620041b2c06c912e9db5d9c3d44bc4b95c14f12c5c95af50cdccd6f81a2a46953e4733f94b80669188d1d91d40064f81c6d5f706eac192a066bd2b92bd9a19c819750c03fad9415ac0777397634b80709818ef2667314b34ea4b60668988418f14b700193c071b97d47b86a81ba9064a16ac4c52b42b45065cd7c59c19981b297620699c1d8039908017370709018f9074912d81d726e5063b7f990424147e263327641a05cb52bd3992c8197e5fd063b52cc0081ba10a7001937078074d01a28067e02a01b2c12c1e91705a606e901ba606544a90206a81bd5aa56d88f02841eca0f85e806c901a622c9b818ed2e906ac93c8f8d8b4a981b724f107672737c4ad0e9017bc193606fa41ba30a706c941dc1d3332f6e60ba3218041ba43ca883a8029cc9c15a766e067d568d0901b291e616d06ea41c611a5061d060af6a06a62f96707a85e12a72390c972180459c1b207a16f32330654fc061dc186d0db971807236e4e81060f4184b91c64c8281001c0927c0a006c904901c3c1e11a006df958d6b870c1afc 0x106fd53f04dc6a043e906acd1bc2990c60167b066d80072cc1d2a06fc5db10061c155133ce060981c6906906806fcca06dcc1b7127d5f70be7a606995afb217592c16ab6ed2321a206bb11fc18e30c4d04d825a02aa12e4a04b47b73320629407f23674b71240019a10738c02ea14815ef0709c18262614e982c10ea431a60b04014c40015c32144201565062a80635301be806fa8494bbd0e988681066ad3b0299086010f90f876d85ba43a041aa56b2001ca92291e506f901be606db019f07a7061fc8981c78167168066c00065d81cfc0097623041861074d17901be206f90021950415fa1753f90864218057e05d42cc1a343a44fc06da01afe067b0187b47853113d322013881aa37e806d9c19eb56c2213f7001bbe064f41be01fc16e172173001c7f62a55422200fedb2041bbc064ec196d06ef81abe067b8e069e99e4c4e0063e4183d23f2c1b6606d901b3c7f776b3e53e31e26332713e73f5273063dc183b7e3288d0785ba72a047e4a817d0a8952e9ca81954a72b043ad50e0122600edb57045dcfb018741a72f9001969071e588c1c7838d201a74673141b3e06ee01bb6064d52e88e41ab81818f30659c1b607f13bd06cd9d946f09ac9b5ef49072c0a4e406cb96e01bf04f546f061ddfbf6539cac10b3c5d943a040064c819643eb061907c53c80065957f81bb2064c42e9d0a01)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x4206bb18c9fac1b727a506eb86b85a45cc183f16473d5be06a90cfcac80073b41d64071ec1c2b4f5061801d795ef069fc1bca06a1c63c1ca30a30a2073ac9c08bc19bc070b5be06f43bc233273006ead6edee02f8b94ec96d0ecc19b23fd3ec0b30bf32b063b88895840070a9bdc6f019a952e4b94f4060fc1d785ee069f85381b81c2c06c9819e8063f43060f4588e89cedac4cc01aa243b6a57330609c1835542a60b0418fe7b243b33c2e15bb17036b06eac18e67f20019bb073a8c070a019a752c4610a007f066e58a81c2a33e5b81654bb06ea81ba863c7b56a32ae2e24b83e87ef564062f4fe94f82c0ca0daa0ee94a81167063f0062243e72b067901a32737060c41af672f6a1001ce707d07c0709c22a7270264060b80066dd8996c488c8ac9f01b28001c730718c1cf50708c19b40098431050a41c7a00c9851046d40321508126a16600c954604a84ad032508601069a822270c1afa5ab1f31fd276001ce22621fe06ff41ba5068a5ee8eb85fc0066d0032a1581074dc8941bfb065e88850d01bfd06098891c901af73311382b5063b818f000c8755041b7c4aa13a7e133c062bc0074c987743a4069f5d06fe41bfb075ac1878067ddc6d75890074312057d00150c481062a05060c14e01d4c860106bc819ba773141ab66e31cdb82e90c60134da8ca018e2517320a05fe405c1bf3 0x10bf0be6c1be709cc0d060801a650738c0067e41cb67e13f106ba883300650aa2ab0ab668071981c68641c2a066bc1b74081b625a72a86ef4a556f070d01df80f51380a91f11b807098ead04f10ef13943e5b31ab062ccd980074dc1c670a96019ae06dcc1d230719419f6581c296fe62867732f23a064f019a20779490c8742804280ea42520062c4d90aec6b0ac50edfd40067d81d3556c07194cb4ea08e019a00a7581c27074841c63067d14665070c50c1c981df56b62e93b54ed7244ee08ca04d95fd6c10ec18b01a8363001d34237065f419370629c0294c941361c8da53a040074c4ca428c1cfd070fc19f0401c61381db10087541041a3c11dadd8d106ce81c22070908cc19356f73b606f85ba42a04321d4a01321065dc007f2a00a0070ec1c3d06dbc19ff00a6427044d15edb8d5b51e958c19a52ff56e1ef1e575ba62a05d4e90ac106890df7236dd6810b7531804197b23e0bf2e7531640b055b75d798ac100b9723045e018e8375001c3216a0819f66fb6bb7eb068c01cae005a5ae01d41cef070c419e20fecb88041c3273506cb019ee0649dd841db006ff8306fd01bf66e93a87a3060c4ba0cd8cc01977062a6552982c1019ed4cc4e018a3001c41c2d070bd08818e83340738419f1132137001cf1071f01d6506b2c1c09c48b41c2c070b94075e93d97c0186106a8081d0) (cond (Nat.blt j 26) 0x107b0e2063f80068c5ba9a801b282418f5078b81b22201de607389fbd6fde8cb8023b43b1063fc1ae47274be4bd2b22292321e2063f41b68070a81bbe06ac8186d073811b13e01bf25f02b32b5001a306e967f06c9c707794afde888063d01e2d06c856f81b23077fc1c7f06ad4362d6b6182063f08c40071f81ab4071f08c41b6446022c070901bba0be3e638f840071f41ba1071ec19fa365070e419b83e000a97450402a5d0010e9001a2b6e46e5071e81ab067a06c88036591c1076fddf003659141063b41e2606be81c760818b107207167913507a330068d818e106af1bfd2d5481ac00068a01d3a074e1b89b841c7706ab5f983b43a0ae89d81c75068999dc1cb956206ffca8c1aa31765ba8ac10783b91f606f919c1bf52d01c0a8c18f12a42ac2a94e06654b65e62ab001a26074e01d350738c1dac6e06bf0b70eb0ea2b8274675071cc1c750727ee3fe06bdcc0097627054fcbc41bfc2a006a80df365b94ac1069f41be71ba1f35b26fa4b100972130477752b2620141aa83b50c894206c07406b001a22071bc1a7b5272b12b40b4671071c41b371e11bf4fa1ff4a7647a85882c57803e07957dc7b018f63b1003215020106b420000321d10127f1f62ed1f51ff001d2f2af26b071b01abe1ed536421a041a351ad1f4001d2a0e00bf74206fc0182b1b1001d2970cc5f88fc81aeb (cond (Nat.blt j 27) 0x11321316bc06de81b786276023e1070e818714ac640726078c01c6106fdc1c2b065c98a81ae76aa3fe62b0018e1665070f80075e44bc4b9accce418e02f6008072d81a675d3f01b7c2fb0698c9301cf0141e223ec06c265079901b3a0609cdb8ed83389cf1761ce812e72ac06bacb901c3d662337001a6772018307880fa898c1e6206ce018253e7072d01a65553e81b7a2f9069847295b5ad81cee1b2063b4cccb881c2a064e48b18958b8b9c1aeac5d874a040075dc4072c81a634d5ad7c4bdc1a3f2b3073b1ec5edc1df806c99cfc1b3a060a50f41b360608cda8ec82071c01c68063d418751b02a926f00197267500a942305eac1afa001a62075c5bf10077b4bd01a3c00db852040361d4010fed758041cac068f53c81b720fed858055917a83bc48c489ab41cad073941ba7069bc1ab706ab56c15e0298c8601060c418e50658c18e306da81b68070b01c2a1a877743600c54340717610e81c5da73a05fab1769d28100ed8450449018ae060f04941828c5d743a0419775f1476c5d973a0423b93a97a20629018aa065e83c019645ff0321f50ec13f96b36315ef36b3e6001a336ec6ed0e4072801a316a207288e078881b2a28306df01a3e06ab06dc5b95b418a70669c18eb062eddfde8529c23b66a313f0be3ed33a0770708818736b43353262ed52a6ba001d716ec56c062e88a018a8 0x1076ae4c6982c1067ec1cf8060eee768ca81073f471e7068c2e7590e81070c8031a7d15fb759643a06e329d681074fc1d216b80c9732805ae5fac1aa3070b832e48601068a8065468c553060ac1af606794e811c88c81bba06db001d500c1062803b01a6c5f81ff5f52ae00c064cc03419f800e06ab00372a44100d076e803729cc100b076dc036e9cc100a73d1be00a73c5f4009077807f4029ce96e80241dbe27500a738222009076f0afc025cd81a620080699401c1aa300606aa00141ae500406bb800c1bb500206ef00073841a60081cbd072e478dff81be35b8068800069cc1da53252e1073801a716e2073881cfa061077f97fd5e4348b06b981aac46b06d90183109f941bf406e901b34263068950ad88018a3065cd0946f98a58a9e001a7272c72b441ce1281ae546a06d8c18306f106bdc1cbf069c01814941ba5077f55e0021d4c815fd6e0073e01e28106f018f7538642a041c672eb06bad5814a9088186423562e6376b92f0065a81b77635c5d974a040069b81da0728341cbd181ae146606cfc182c06a9c1cbb069b1c52106e855d17e83fcc801a682bc6bd073d5358bb4ba85095cc186206fbc8f81aa106880187e420065b98958919001a6d075f01cf4072f0506bc83f81cba069adb52006e8125435d5cc183d2ff0699cd40c06b811941b3e2ec2e94d6060ac1df838f5f9)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x400a00a206598186262b76062a47f6f5001da807d07c0a20710780a107f061cc1b3e7bd061ac196d3ae3b041cf0d07a95bcc182f0619c1ab9075b89c14fc18310659c186166e3c32dd4e0120025cc9410698cfb862f273d22447c068bc227862a7e7571001c41b81f19aedd7592c11ca8002e9cc8172e6233ef072ff2e758ac1001e81ec1a32073f479dfa8414007507707907a076b1af402a5d5c15e40edb738055a44a98881a7f068bc1cfa3e67e7b7da42a040070073075f01d81a41a01d41c4183b06ab41d62264114cc18250619c1b327b1060fc1961341ee273d062f41da827163f6f73a2676539642a046d8e8c325d4e01076a84996fc1a7b001b41cc1941981881b81c8186406cbdeb8183c06c94183806aa81d3f071941bf306e941a780698999418ba73a675076959cdbd18fc6d1bb5d6990a817af06ae425d486015c1a26b9da52a04006b078c41bc1841a9c182981bb100dc63304187b0609c182576000dc545040371904106df819a1633634b8ca73a04006506406a078b19069060ec1b2610182f06a841d3607b901cf8203073e81a7d231076803f09882e550a017ae375074b40075b81881e2a7da067068063060b41a7f074d06068841cfe0618480749018af0699c183906c90037194c12350b853280486257ad7ab95a643a041d290b9532804dc0064189506307bbc1a2c 0x42846077885f41bfc061dc18af06c841db62b85a7062a419b1063e418ff06a9418fd7a407ca81a774eb06a845113c001cc4001719620a0429c1ce426e6800bb069981a3e578074a40069ac8a93b000e00bf0e20e10e50b70e407c0fc0709c1da9063a08901bff062d81ba10608018ae066c018aa06bf01db10629019ac0ac0778c032e148119ed825cc8601064a018f8064b2e5f68ec107189df14f4186f53a193063d4ad81a6f3dd64c8681519320a054800077942e42d42e82f82fc2cc2f02981dbd062c01b7b7fa062a019aa062901af6076ac187e066981ee22ad066901b55f0186c73006a4d58032e5ca012b953677006a850b0190cc01be62c9062ae1f2e568107543180599b6e550a41173141cfd072dc6d5dad52988281b9da43a05da88fcc6550281015a0942123d76876a001dbc0b10b60b30aa061d4197d537061ec1aed07688a90ab97c93c54c54e13d14e508681073dd59800b10af0b00b40a806b0eb06fd8187906bac1da0061cc197b063c4c0097531059f2e5758ec185cb93a0432e54601b93d62b041cf1072ad3b1465882814ee002a01db30a10aa0ac0ad61b060e89ec183c064061c81ae4061b01974068e01c2907ac1d9c9f59d8c00754360401d4c94100b7541041aab753962b072d7592c1076a832d486016b5625141a3e074a54ee90a817f50edb53806d7690a81) (cond (Nat.blt j 31) 0x1005bdce801625b2004ed2d0013a0b8431804007f060ac013872b005a94d0007c7bc005989980079060f00079060b001650ba62080400763a0001d1fd8012d77d001bb900dcb9604006edc0372e501001bb500dcb9104006ecc03725d41001ee100dca5304012800ba752040078dc0261d441001ef70ef001eba00dca4304007ba402e61181003f40329d08101e1a4001eef78070021d5141003cc02e10d01003c402150d81001eee00ed62504007b98037188c1003e401d88001003c8480f0fb769101de47bacb9d54b041cf1071fc1c313419ac078c41e21078edf983881bbb006540305fc10a81b316bd0bb061942e800e80f70fc0fd07afc3e03cc3bdfed9e65d2982c106ee01daa0b607db818616666670b97528041afc2418aab8c975a042e14860106ad8206cb81db50b40658000f70e31c3d43a83b03e01b69077d1fd81aaf7ea726b8c973a06d725ce816be6f0068ac19ef075e03b614e010619217690a81003cc3983b81ce5070941af877476d0020bb775001eb306d9c3c438c2a05062a028c037190c1071c8037255410788c1c21064d803254c816b707a001df30ea0e80e60ed0e10ec0a4062c81b24076e418ac066d0aec1db1241de51a006ffc187e5aa061e83b6e0e010edb8580427bd4be4637d2ad5b0b989e9dec1aa2074b50d55f000e7077c038c3943802f83a43a81dae (cond (Nat.blt j 32) 0x1009bd5369ca810098d4e8026237a009bd0b4026e2f9009b54e4026c3e2009ad3fc026a93ba62a0402684280099c1b25008f552e58a81009914bc0263061d8026273600985ba00260061c4023f6f8008f81b28008f41b29008f01b2a008e25e994a81008d9ebc0236062f002351e9008d01820008cd4e990a81008a81b2b008a46b4022806cc4022706cc80223577008881b3a008881b63008841b640088018f5008881b6c007fc182c008a5d0a986c100899d298868100890c8401fa663007e41ba0007e018b4007dd98401f772f007d8186e007fe5d6982c1007f4ac001fc3e5007ee54a982c1007e4fec01f83f7007dd4c6982c1007d41ba5007d01ba8007cc1ba9007c81baa007bdd2988281007b50e988281007ad0698828100789d0a582c1007810c6582c1006f81bab006f41bac006f01bad006d81bb2006d81bb3006dcc6588281006d41bb8006dd3e001b606ee801b506eec01b406ef001af7ae006c109d88281006e41bf0006e3fb6e5a41006d81bf1006d41bf6006d01bff006cc1c2d006cbfb6e5241006c01c62006bc1c6b006b81cac006b41cb1006b01cb4006ac1cbd006a81d76006a41d7b006a01da40069c1db5005dc32e59601005cd9f4017d6a2005c5db8016a0ed84380401680db8438040166664005d4369d0e01005a5cf800a956f005cdbc000a70d874280400a51f2 0x100b9c7806841ea917f06c16616e0ab0fc07eccbbc192b5240a1bc3f85ec6a1f8830f02b9074d002e606f0fe0e9065c41b6b063c447aa0610c6805f81ac5943bc1fb22ee0a1b85e9f86e7594a812b7074c8006d0fc2e40e706da418ef539742a05e9de065b9e8032eb161073e05f04a6e759528107ec9ef5ef80131b9d642a06e7690a8107e8c18000670f606d16d0e122100cb973041d6607f8c406ab81c2c081fbd07eec1fb74e81eb7b80699018751c9004b0293e1b5063981f2e3290e810e51ea07dfdc005d01e7c1727c3b81fa60a5b8286216e1ff1e87b506984187200a7541045b07843074b839018e3b8ca53a04007b2b4062e1407a0089c9e802f62e64be00bd53d802f22e74f700bc4bb08919b802232bc2e56ff00b99bfc02f1edbfa9b0402e74b000b99bcc02b8067ac02ec067f402e4cbda75a0402e2068b002e1b9da75a0402b32aa00afe5ee9968100af41a2c00b881a3100b87b67d92c100afc1a3000af81a3100adb2f69d28100ad01a6e00acee769d28100ac578c02b00648c02afb5da74a0401e4b9d874a04027d85ca94a04027db8ca74a04027bb5ca74a04027985ca74a0402795a800a9138002a395ba64a0402a14b800a81fc0027e060800270239009f418fd009f08f4027b060f0027106b980270261009f41ae8009d6e369ca81009ced769ca81009c61369ca81))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1061b828a20a21a116d0cb7518048add6e90e810770638018f8062e19f01ab512a01fb99fc4b44e81f000b312d1fe441fae1e5166102221222131062c078878078418252b4066d449c287e0a01690a0c08a01a261aa4f201007eb431661f92661e51e40a6802e06e02c84b029f31791ae06080019080411429b6244c42b01881ff40a2c06f09b418231c19b3278209b8287c064f8282e07806ac59d81d7d0ea32700e1e20b007eac5848905f03b4297e12a2211418bf0608d50d882c10651bc0a3884b54be906811fc07f841ff100da424042a000a19ca2601bf07e9c29771b700d652604035484c12f30dfe04d00359090112926a689c01f41da90a09800a8186e85c04887cc1fa313b13d2301f61f70fc169062946dc19aa06e906d88b8aa430a0941da84e7319740a0418e713e13f7e21bf7bb0fd7740018cb0c4a83f002e15101079007cc6cc8c41a360638462000a30fd2397ed487c47c81cbf3ff12173a16400a7425046c4031909411ae0668c18aa06df459977f31fec74d62b049062bc6068c8b067cc1ffdb85c64b06e31d0e810b85318042e0c4201062e400095423043c00325510106a003cc1ebdb9da54a0419400a6a418f81e51a51e4766763005421205ea5ad1ec00254c841539721a049f818b34b2066fc017a307acba4788400b97410427e706adc197b26d5251630fd6782b0 0x1009c428be1772a6281c41a7926326e06894183c06ffd4ec7902888a0183d1e80ed9438041e220a1fc7101fc21af2380e60069419300b85438045d83d0006d060e41dff0a1f029b862a22d2a5069d4207fe86d06c82902f0006c060e01dfe0a1ec1c620659ae3250e81074ac28801e20a09e53694a810e9001cf41782380099c19c186b06022b189c88b4183300cb974056b1b8c1aec1fa17117e2637f81e821fdc9b46f8c739521a041b73b95d62b04bcc32e55201063e05f0006206199b2262620a89ce17a1e20ba1680097425048f828aa0e01e50a1c01ae76b80be3316fa7f300b7421044f41c6074ba52a05d2e54a817efcb4d62b047c06cc6d403b6dd010edb75804cbd0ee4868126d75b921a05bda172d0e810ed7518048f8196b753d62b042b42b0192b06ba04f4699abc18f3001abd060e49b028aa067a40325d0811390738058028a700dc871047ac7f840a1883bc1ae30b842180419711aa07fbe13694a810b10018340a7d48c828a51390678019e413c072f05f002a5d5411346a60be0cb42180452366641b31a607fac1c380aea97f65b06d3694a810a70edb438040431750b04186f062945e41c330029ed22a2280a5cc29f716e1c212e0a70a0dd9fc4009c42e5c82010a7d4287b066e84ac4bc4d05c419b6061bc8b8186c008a46e08946d86c029f42261e613d13f12b228222) (cond (Nat.blt j 36) 0x65f690a813360ed9738072f65d68185b973a044f4ddc19e6b5d942a054ee50a81377002bc8d432e50a012270a7e42a6b0a2dc28a70a28cac09dc4ed594984e88e8c227026d077f01e221e97670fc0a2f41e6012b069cc6fc00ad1029f82260a2d8abd5902a6a0a2989d8980e848eca88996df5952810cb74280418af069b0be85cc28ba1280088c2a670a1fc4dc2c02a2a2380075421047a028b20a9b01cf9403dc28b8002a6d2a8061267062606d0b9028fb0762602734cac07cc28350c1e641640a3bcba81dc5982fc5f02d5086011fe641d671e6071e4f0160a9aca99f26544ab87c428331b20a606ab828b527513b3479598449c513c102929061c802a509413751fb0859c594c9828ee2381391a176500ba01ae8065d869c523836b0131af0a30a9a0a8dc26238aac7b828300a2c8a1e263e1240cb5438044e09c44dc28ef1ad1818653721402a5c9c11f70cb941ae5065cc6914ee48681234367004d05844e4c8028e823213317b73f005d85ddcf81ae21321380a39c01a8078b419772fe00edb5404506ea03b550e011f206afc5c402620c97548041923071ac1e2b061941ceb439721a04029d49411ee0068849c8889c49c03250c6011311290739c28a40a2f88881afb1350ba521804ae018b7232066a06cc6b48f018fe17e1e607898193f487a2e7694e815641fc319520a048d8f (cond (Nat.blt j 37) 0x1006076a8018bb0018293d0063390052f10042ec0030a7fc0082a200102ff0a4b4abcab0aa4817f2f51f82bf0a28c75f3066ac36dd52010a3b88888b81fec1f02f50db9548045d01a331f11eecbda54a041bf326b062941d3f065bd48652e94a810db9748041e05e002829272a32e40a3dc29e72bd1ec2f92a600dcb73048b86d72f6dd68106de81b4192b1ec1b20db95380441b00c9ec7a9eb41b3173585cb74a042935002a7c071e44c819ff0040a4849f4af828f12a02ec1eb070f96dc7a4bdf236e5e810db975804293120e8c00e706027526d2bc689fd90a5b8a90bf840a3d81b77065f03135224074fc28ba336b97c64b0400a3b04e84e007560a5ac28bd2a10e426a5c2a710a8bc1ea073b73d18296f0a58429311621612680a4b5df4db17fc40cb9828eb1b2097841b761af2323ec079880323138067b402203b3009dc9d0ad45a828e8065d819f51a71f80db753804026d0bf265481e7106a8110c9c84e8adea5fd92c10a2ac026b263401e6f069f8cd81bb710afc7982a282365740a5909e9cd1cd8ec451a40af00a9753041afe22a06bf41e2e3ae775b7d642a0400a3849a4690fa8026723f301e6b069e8cc81bb30c9981e752b72bb1e2081a7e2301a906333a13a20df819ed1ab28e8002ba1e126623e2c1e6a069e4cc41bb20c97528049901e732b52301e80a290586e3690a81 0x10020cb23200354d0a70032d37610030a58400ca8400caec01032dcf000ca222004281bab00529f9001429780052e10072fb0072ae007237))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1709]
      cases h 6 10 13 <;> decide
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
