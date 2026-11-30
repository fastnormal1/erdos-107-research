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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,false),(889,false)],[(2782,false)],[(1709,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10b800ba98204013c00cba730400a300ba8720400b500dca6304013600cba630400b100da9650400af00da8650403402ea188100d00db7650400a900da76504007600d876304007400d876104007200c876504007006d00b876504006e06b00b876304006c00a876104006a100261d941001a0000007c1009876304006e00eda550400f700cba530407802e1d5c101c00b87550400ba00c76540400b800a765004006200eda450400eb00cba4304006300ba94604006100ba9440403802e1d1c100c00b874504034021d9141002a001d951810029801d951010029001d950810000002fc100b8735040000000f04021d8d41001f001d94d81001e801d94d01001e001d94c8100000037c100eda250400aa00cba25040000008f0402ea49010000003bc100da62404006b007652204006600d432504006400b432504006200a432504006000a4321040780250c94101c00843250406801d0c94101800743230405801d0c8410140064325040480190c8c10100064321040380150c94100c0054323040280150c84100b00765160402401d94481004004321704000000af04010c84c10000000bc10076502040500288414101200a2101040400248414100e0062103040300148404100a0042103040200108404100600321050401000c840c10000001fc10032101040000005f04000013c1 0x1009d194c84241009c88ebd0c84241009c08e350c84241009b88da90c84241009b08d1d0c84241009a88c990c84241009a08c150c84241009a43fb722010099c3b72e201003ec3fb66201003903fb26201003889843b726201004803fae6201003f83f6e6201003f03b6e6201003e83f2e6201003e43faa6201008d43fb71e01008cc3b721e01008c43fb71a01008bc3fb71601008b43b721601003b46902ea61601008a43b71d601006802ea5d601008943fb712010088c3b7212010038c5e82ea61201007fc3b71d201005d82ea5d201001f82e9952010078431d95201002e45c02ea60e01007d43b71ce01005b02ea5ce01001d02e994e01001c82e990e01006d41d950e01002b45902ea60a01006c431d94a01001a82e990a01006b41d950a01001f4369cca010018c2e9cca01001882e98ca01006941d94ca0101d0ba75180401a10765418040682e98c601005f41d94c601005ec1d9486010140ba640804017707654080401750765308040382e988201005c41d948201005bc1d9442010069403fb71010068c03fb70810063c019800606300706800724018c0053c011400dca730400818000eb17700edca40400e900edca10400e700edba104017000dcba104016f00edc82040200372a0c100d18036a600100b00ca9800400db0045000c19400ca0024c0102ec02ea61010000000fc1) (cond (Nat.blt j 3) 0x100dcbb550ca4100dc36950ca4100dbaa550ca4100db05f66150ca4100daa9d50ca4100da25d50ca4100d9bd950ca4100d929950ca4100d8a5950ca4100883fb6e8641009dfb6dd864100baffb69064100dd372e9064100b9ffb68864100dc372e88641007d3fb6e8241009afb6dd8241009bfae5d824100ad0ac7ae1d824100aeffb69424100d9372e9424100adffb69024100d8372e90241003ff7259024100aa098a61d9024100abfb690c24100ab7fb688241006effb28824100cd372e8824100a9fb694824100bdbf90c824100bd2990c824100a87fb68424100cab72e84241008ba61d4424100c93fb48424100c8bfa88424100c809dfb688424100bf8c832e88424100bf3fa48424100bebae48424100be2a5c8424100bdbb588424100bd3e988424100bcba988424100bc2a588424100bb88f21d88424100bb3f948424100babb548424100ba37148424100b9be948424100b936948424100b8aa548424100b829948424100afbf908424100af3b508424100aebad08424100ae3e908424100adba908424100ad3a508424100acaa508424100ac02ce6108424100aba9d08424100ab25d08424100aabd908424100aa29908424100a9bd508424100a939508424100a8b5508424100a8295084241009f995084241009f2a4c84241009e829e60c84241009e29cc84241009d9d4c84241 (cond (Nat.blt j 4) 0x1012f9486902c1012f0c86902c1010a0dea1da882c1012e2486882c1012d9086882c1012d0c86882c100aae14e582c1012c1486582c1012b9c86502c1012b1486502c1012a886590281012a08658c281012988654c28100eb21e50c28101289485d82c101281085d82c1011f8c85d82c1011f1485d02c1011950dd942810118d05d9428101184c5d94281010fd1d085d94281011c885d90281011c085d50281011b885d8c281011b085d4c281011a9085942c1011a1485902c101198c85902c101190c85882c101188c85502c1011810a0c85082c1010f9098c85042c100d8fb6e5da4100b8bfb6e964100b83fb6e924100cdfb6dd924100cefb65d924100ce7ae5d924100df8defae1d924100e97fb695241010bb72e95241007b77259524100ac3fb6e8e4100abbfb6e8a4100c97b6dd8a4100ca7b65d8a4100c9fae5d8a4100db0da7ae1d8a4100dcffb694a4100ff372e94a41006ef72594a4100db7fb690a4100fdb72e90a41006d772590a4100cf8be261d90a4100d97fb68ca4100fbb72e8ca41006b77258ca4100cd8bc261d8ca4100bba61d4ca4100eb3fb50ca4100eabfa90ca4100ea0cdfb690ca4100e98f832e90ca4100e93ae50ca4100e8b6e50ca4100e832e50ca4100dfb6dd0ca4100df0af261d0ca4100deb7190ca4100de3e990ca4100ddba990ca4100dd2a590ca41 0x1011e152e98a81011d9cee98a81011d16d90ee98a81016d10ee58a81014d61ee94a81014ce1ee54a81014c61ee90a81014be1ee50a81014b61ed90a81014ae1ee8ca810169990e98ac10169190e94ac1014a11ea1da90ac1011e21d690ac1015f990e8cac100eb615258ac100eae14e58ac1015e0ece10e58ac1015d9d0e58ac1015d150e58ac1012ca1d254ac1015c0eae10e54ac1013d12ba1da50ac1012b21ce50ac10129e18e50ac100de614e50ac10129a1e594a8100ea60e594a810128a1e590a8100dc616590a8100e8e0e590a81011f21e550a8100dae1658ca81014e150dd8ac1014e54d90dd94a81014d10dd8ca81014c90dd4ca81012d92ce1dae86c100fb1cee98681012be1ee88681012c108a1da886c1010821d6886c100ffa1d2886c100ff21ce886c10118a1d2586c100cc6152486c100cbe14e486c100cde10e486c100cd61259468100ca61659068100cee0e59068100ce60e55068100c8e1658c68100cae1258c68100bfe1650c68100bf61658868100cbe0e588681010a21e54868100cae0e54868100bd61650868100c9e0e5086810138d0dd94681011911861dae82c1013d1886e82c1013c9486e82c1013c1086e82c1013b886e88281013b1486982c1013aa486942c1013a1886942c101399086942c1010c8e921da902c10138a486902c101381886902c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x61da952c1018ba1d6592c1019c98b21da552c1018aa1e595281019dfb6bd0ec101c832eb50ec1016e71769ce81016df1369ce81019dee7698e81019d6df698e81019cf17698e81019c6d7698e81018f98ee1dae8ec1018e61d6e8ec1018e98de1dad0ec1015c18d61ee98e81015ba16e98e81015b1d6e98e81018be1ee58e81018b61ee94e81018ae1ee54e81018a61ed94e810189e1ee90e81018961ee50e810188e1ed90e81018861ed50e81018895d21da90ec1015ca1d690ec1016e21d658ec1017f16da1da50ec1016d21d650ec1016ca1e594e81012ae12594e81016ba1e590e81011f616590e81016aa1e550e81017aee1f90ac10118725b68ac1017aa1db68ac1010f725768ac10198310f68ac1018fad0f68ac1018f250f68ac1019d32eb54ac1010cf25b54ac1019c32eb50ac1010bf25b50ac1019b32eb4cac10179ed7698a81018b9d0f28ac10199aeb21ca8101992eb254a810198aeb150a81016b16a61dae8ac10169e1d6e8ac1016961d2e8ac1014de192e8ac1016861cee8ac1017f250ee8ac1017ea10ee8ac1017e1d0ee8ac1017d990ee8ac1017d150ee8ac1015d61d6d0ac1016915ce1eea4a810168a16ea4a8101681d2ea4a81015f952ea4a81015f1ceea4a81012925ee98a810128959e1ee98a810128216e98a81011f9d6e98a81011f212e98a81011e9d2e98a81 (cond (Nat.blt j 7) 0x7aa590a41a96e54b05de99cc1d9086015b00019772fea6c101fecfdb8a0406f3edfa98a0406f1ecfa98a04072bdb7ea6b04072fd97ea6b04072db97ea6b04077276fb87ea6b040723db7e96b04076e87edb6a04076c87ed96a04077b3f2e769ac101de5becdcb7da6b0407776ff5bbc97da6b0407756fdb97da6b040773762c87da6b04077176073db87da6b04073e87db96a040096ac067973b738b87ca6b04073987cb96a04009ae0076473673387ba96a0407e8cbaed5b0405a7c96da5b040761cbda65a04073fb9da65a04073dc8da65a04073bc7da65a040739b7da65a04073472387ba95a04063c97ba65a04063a6ff87ba65a0406fd87b965a0407b2cbafe4b040725edaf54b0407aecbaed4b04056dc96da4b0406f6876da4b0407a8cbad54b040567c96d54b04063fc5da74a040563c9db64a0406fdcbda64a0406fbb9da64a0406f9c8da64a0406f7c7da64a0406f5b7da64a0406f3c5da64a0406f1b5da64a040772bac874a0405fa85ca64a0405f875ca64a04076cbac764a0406b66b3876ba4b0406b1875ba4b040663865ba4b0406b06ad876b94b0406ab875b94b0406ba6a987ba94a0405e185ba74a0405e097ba64a0405be6a387ba64a0405bc85ba64a0405ba75ba64a04067d87b964a04067b87ba54a04067987b954a04067787b654a0406785ea876a94b0406765e8 0x5d2d94e816aa0fdb74807fa994a410b2011fc2ffb6e58a410cb974804cac00e66ba12467e6720e406d0098741045e5b305dc62f36250a4079099446d52003b83a03f84906901d54a81fe59294ac16eb06c6a14bb07a1a51a7fea5429076e7a96c1003903a85c85d03f8021d09416c01d0848143c4605fe00a65030432e50a0156c0b217e0fc62ea96540905bac00ba0614706660b850558ff90e832e5ca010096403042b802e59101005c03c03d060f61a63b6e7a9ac132d1a1ea6542907a990824107542080400bb0b5db9ea4b07b6e50a41db9e54b07b6e5964116d0096423041ad7a17e9f2b832a6f85607892b6002ac2bc2d439526634616370a90097641051985e04e84d3b6e592410fdb72805aedb9409054ed29439c02e5c8813ea64321c86016f12af952a40b0400a30a862f0a1298fc40790fc87080461c4143884d827b91324fa4bc48fc000a10a60ab0a563d07762d07f00fcb84043f21d6010bf0fc8748044f9963c4e41324bc0b80fc8738046ac3f21ca016ec0fecb88043fb6e2010076436041d90c20121888f381d8c860113bcb9e54b0658e94ac1dcb9529072e7696c11ab439520a054d0007b0750670b10ab6791e1a96542907b6e5524127957f6b1965a42b051b06903e94a01d508601cb9da4b056b09e80a95430907f950c24112d00fea55072e7a96c1001c3aa595241)) (cond (Nat.blt j 9) 0x43150c601759431a0475ad006819e0029884c1754962b0599031508601b94ea2b07176e5281005c1bf05b83df6e7e9ac10a75b1077229005b9be85b03d5c994901c9f06a228105903982e832e5d601759643a056c0016b16f6f716906f71d0dc8c3a43c825271fb1f506e5a15ff56936514abd1f5118016a16e17406622a5b01fe5a86f616806e6dc0c87518043adc8439c3c03c43c9706c75b962a05d6e58e8166975b621a04c56411d6e90e816a1fea43090448dc88484016775b643a043adbe82cf6dba92c175b942a05d6e50e81c8fdb6a059fa50e882c10c86438043ed7f0bd80165062b43b9d6e90a81963a42b0402e5948117a00b6324041d8c82010fdb658076db90ec15f8004cc4ac3f6e12013802e1d0416bd12f54321d4e010c8752804d6e70ad382d9fd56dd6ad3f43df6dfa92c147e0c8521804c958b54dd886810076210043214c6010cb72180429616d90e81db7e42b07b6d90a410e566263a332168004944bdac448c90c87548040321d5010fdb85805ae82a4183528f695a216e5928175b964a0432150e010fdb75804e813b000fd0f71276b56a90fb0a413b60183000c874204321d06010c8742804321d0e010087545040325d18100754120401d50881007643204de018a453a6260054211043250860106400b9640043f6d9201edb652904712fa96532907aa594a41 (cond (Nat.blt j 10) 0x55d9be3aa5902413decdcfea64090478804213ff16472f00029081410cff55c45b401f51fa1f406189e9828d177c1ee061805d9a908d88c8029900c1965a40b05c91c895b945d9028118c16928edccfd3f542c01f1061f07d87c0e00a764704b064c1e85ddc7a4183b1715ad27b275498859fd7fd7a48c4cc4029d00c1965a43b0514210e70a10bb53f0cb9658042f216e58a813b3962a40b053d945d882810c85108052ea16e486816f9cb9d42b0401e11eb1e5060cdddc1d003f72d8176c1be1671b661f98e00a96470402e59141eb9640907ae590a41134b96ea4b057c4c842e41cc2b4192d5650af19f115f49943fae160166e5b81fc3b24ec00a942305f7836ed006f14e05dc4d1bd0eb8f919b07e93a9bb1eb96e42b0401b05765361750c97218044c5bc6e5f90ac13e06e81f60018ab7a71ad7b9009764304026190410be0662ff758643a04325d0e010630ad17beb97429043214c2010c85328054dd08281537642a043e001b371cd469ddbc1931eb9632904ba82981802959242bc2c062260d8c95e93e90a960aa44f990dd886816a9005f0a0e05f83ea3c02e58941743921b059f001ad1795e7185bdd8470cb9738042f17d0025d0c413e55b7211671289006a819260087546048e57b4ecd78dba403aa594116a73c0db975805d65086811dd6588681b96ea2b059a990e886c1 0x401d50081954a20b0436e55201eb95329043254c201653a20b05d2594e813b61a606663e0e6009ac9d497f3075321805ac1fd89a04eca90aa07c4aa8ca836e5920117c17d965a20b047170edb95290418af060956fe54e882c117d0c84308048ce12e54e8164026726d7ef2610a3066067b59b511019bd669367161160065f0e2310aa6036a932316300c87440459194e469d98fd9b73671e74026126b2650a10643cc22f0a80e47ff7ed23f00a64230419ba66636413e1e20a26621e706080d16d0651b5a9642090459c1986c440b3537640a042d2592882c13f56fd009818f81d90c6011e485b943a044cc3fa50e886c16f97293f3b64ea2b043f723fada81009819ebfa990a410b9643805fc87c4023d7bf073590066f58f419782317f37f90628cbb4ac4ab4aac4ec3843fb1d2010c842180419e1ec75329058f058c0321d58112c0b965480426224b01300b746c0a8730008dc1d03fae12012e884b962a044b43215060172c4ac547631a0550d886c13bc0c8431805bee12e58e81963a21b04022e22276676e00642130419a1060a4af49edc95eac4a803210d010c83218055ce0ee58a816ac0feb8380401fe22879ea87f0695ef819a4060b02e590a017d20c764380401d909011bac7db96a0419e273aa96410904197533f0c87508043d82c03a819b3527641a043ac8145cc01d88481)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x13ad22a654a21b04aa1ce55068113a00ae9af0984187a0e11f700b8c19302bd06194adc1dc6a9bfd328189eb5de50e459432f93791e153d0096523041b802e10618cad41d46a1bf4e8c183f06e2f5061b45a818672ad1682403ae54c106800ed95705ef418f7060141d06ec6f4206a3ff1ef0af6a712f03a994ca414c9fdd254c6811ec00dace844e5c9dd00ad0ae8a060f0ab81b8685bd8df0bb8186616324a98587236e568114da519dfe5395bcc7c898da9c4c89ec8afae550a41370061b04b47b5152237e7e07240c954380593fd13511dfdce548681424005f1184ba41a86c86cc1a2f52f2119def567210c873180482401d4c4810a34eb3f33fd25dec02b243e2e62e83680671b052c7ba1bc1818660a21bf46827607d00ac5bb418332a50651782e5060f4b43d08b9cd9c1986bd4adee46ec5061942846f919c9d41f002b0064dc5dc19a7060b9d853ba2b045f10eca2c19a26eb3712e3181906b54a401d50c017b63dbe90dd486810c96548041f1390fb0fd994e886c177300aa8ce8d89fa9b908d048e152e8ac1060f46846f9bd6e5ba96c136e00a9c1867064b818f42a1060a49edb16e00a875504032a1441065e0032614416e03660608912b42b8060c04b402e9490100ba62405db1ce10a0029484c1123062e4d26d128eb965290433303660fe6ec07543180400c8740805217b (cond (Nat.blt j 13) 0x127b942a51b049e0033233c336062f8cc03c088c33722b9063c81ecb943b1cc04e4ef031d9060100cc0ca8ce8cd1f064f85c818bc32e0ee22136e0c975380419a1063947885c0ad818ef325281a683fb3bbeb9754904f2a67e272c3700cb9718046b09d402a500c11745666702a85a0060f8f0c7521804190340183f06b8dce5086810e10a1411c80719520a057e8321c420100cc0ca818bc00eb96504bec18b13230e306999406aac01d90c0122c064c85987d4d8819761b7165062d018e4068e4b8c1aec061909a403ae50c126a00ed947041838069d8fd8e064c831d50a01eb96549069950424160727b57753157316316516a060ec5f94adeccd8594a902c1634060c82d6d9790ac1b95e42b0594e90ac142f739520a04b019efae550241ea6540905ca5506812e223e00019508c106188f92e5b952c1355ad9c49bc02f60659c187e2f00b01e332c330062a018a2062c9bd1a063e07fc3dc2cc183c1fa6f037e2a664ba04dd0f832590e010c873080419c9d00321cd0100753020403f261014002590c814a40cb9438048b831d0860123126600c7544071f6e56816c6eb9650906596e8ac1c96fe5b05984192719fad6f6e5394ac1011ec18795373b37f5739230a6542090562b02ae317420a0438c580320c4201560ee886814377b100b88ad1ec9df90f81e432e54e0121025f9418ff068 0x5aa4037a3a0063e1c89ab11a97d96a258e902c12f16f900de0df81920372288b09c8ff9dc96b10f06f1ea12c819e46103b6060a01924732064e8bf8314c860123b471c5d973a0717658e8100a6325058ca902c16a1086a8e1ab0628c6b199401f463c064f06ae5ce90ac1517320a04036f3753f576977f7ff06a88182300654030418f63683a84aa5a414321c82012e5007520205b99bb81ac5ed94e902c15bd065fd2bdbdc1e459c036b37036a3f07645a077a4a63a4066d8a00fecb604e9cbaceadfe50bdcac18f1363063d4192553b56d6776790669db2f8068c7d965a0403b65941141879061dc1ab7d96e42b0759790ac14356315736770f80674a9c8d653a042dc284300da4d8cdf4fa5fcc189cf4bc95e5dcd1fd09c69c1af76370f60654a70b6071317520a041fc0367361063a4cec3ec8b8e37d08f9dfc5cec5c0bc1aec197f2b967156542772300d9818f00c0372e4410639cce43e41a7c06a06b858263065a45f48b0be8a88187b27c56900ce8d90cf818e63380f822b2cde81a7b06906b817262065a05f0dd0b8418fa10ff832e54a017a5061a41961065ec9fcbb1cdcf8cf94be031d90a016ba061e04fcad059803373610662032e58a01060e00190858106384ccc3cc1a7606aed223d3f52263752f0063cc19631772bc063d4406684196106bec4f0b9c9d508ffa9442412f3)) (cond (Nat.blt j 15) 0x14e214f0c431080478cf531620b05d925968c2c153101a906fc68819e073e32a00fbc02a580c10676f2065c0f8819aa62472400a9625047f81a2b6f3007620004bd59f8507531080577ed00c5434052f8af4182e29b547630a0403e3431720b049982e90c601060a80290c1c10cb8548046c4028c41414e385ba31a04800a6305047d06bd05d8c2812b30c8410804029040013f2674651a10b040068b0ef1606abdb064f8ec019f67322c784cb8580e295f1fc11d01b706ec30d06080966e15a1294ba4e8631a40b04f33a075430805fd91f0325902012677b71e36771ec00ee0193e065d01d0c4201076310804314c42012331a76d3e4d001a243b4064d8ea1372a326574067b86e4029080016e3341aa60076402044d91a8029500c10c8540805981fd019ec0764208041935065947e4c1680054302049d40290c14142f4b92f20c75438041d5042010f833279906902c123b6590a410e066300e8c19f8067d419f23a200ca856041a7a1819ed06164192937b323064b4193d00ba644041aa906a9c03ae91417793e13bd3fd4231ad13c1e36fb33a1f25ed2f7062cc18b1062bc9b003214d015705a25624fe3b82e16ac6ae0a01a1066f01c02d574e2643c59a8c5d902810ba00df0df41924376060c1181088182c7ac7766a64b61e05b0389d89a89a5ba09b03157a832e14e0126e56f26c (cond (Nat.blt j 16) 0x156a531a40b041831479069cc4e7b50c42411e9526768664010d50ec19bd5d1950bccbc19e106ee418774fd553ad2a4e00a654504cd8ce0e00a6507041a3f6b37a77a90065205040294800106ef4029948c100a4300041dc1be9dc85329041822194c94e80294c0c1069c4cf06a723659681085310807b658ca410766f0001aa2069e50950bc19b14232d0e4c8c186b4f124029901810614be32c6a800a650504019481c10096200041be34797791bd6bf3a80e500feba504cdcfa019e406180706ca419f013117773ba40a05def136dce8158042706ab4186323322f643a40b058c88cc1b81b5cc06a81872068f93b1fd80069e02905066fc19e1101ba90c1ba30668c183b0a900ca64605b06c8d1e01a48b003fd423081a310a20c1a690bd0b506694fdc19a9066fc19ff3a222b07777923137566d5ef7a372b2ed0a41b03a30a75390682b17f743b22d1ba2e12363b80a96e7064b42e000a10819a43f607b1019a07aa067f889c0007643404182006df80069bcffcfe81e01e41af272306684fccdfc19089c029900414ae46c44bedd9879046fa73684ba52a058f432e10e01001a6b3f53f63fb065f4fbd2ac5fc029d00412f82f6468066d91b81cc1d01aed067802e9486012e300a532105fd0a0782622e55e65ba4aa72000a620505bf4bbc1a00295004100a5305053ec3f0588029cc141 0x51e819fc46e6f43781c1ab206681ae03e41a20068d1212e44196c00d6520043fb54a01210b41c36101aaa53eed5410907b65942414ba7ea6e43e8011bd1d43d019f74696ef37300a9657041aac065e9ac8b110a41c3206fc10063f81bbc33c4f6060c85b1af9b80f99fa819205b617c0c87328049a4c9d50681001abb46b067cd195bacdbc19f7068ac9070afb65842416fe52012a06706ad819f800a64250419af006542705db8bc001d08401533063cc19333bfc96ea5b059a803a94941011901a2400dc9610419eb43d06ec4cc41aab07094192b06fc5b8cd9d3e41aa106abc19f1067bccd4eedacfb659524146cc96ed5b041a650629c196b0659418a54ff6735bf4ab063b5cb5ad56a590a942c11b316e17c17d011810fd19439019e743906aacf841851bcb06984f909b42e5eecedd8c5db43060cc18214674002995041069f01a620658818a24a62695700b61b116c3780e217b16a72a5bc0118c19e54370e2241a3f26b7b93b562f76b7ccdcf882dd5e418c4d8d851b53ed9842cddb41a7f069ec6079105a85ac5b05e83cdca424e52680b50b13a806fdcfa85f830b9060e42e9bf4043d43c4620e106aa0ef8183647e1f93eb3f70c9653804196d5bd010e91815b018b6060d194e906c13e857d010e50e019e04320bd101a3a2667b43b068cc8ef42c95d07e91a01aa43ba0bc1ab564))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x10e3069c81aa8068b0590dc14dd086813713b867f62f0669c6369a6431090419b013600531020717650e812fbd94ea2b05ecc03743ba007431205e9c8c8be19dc5c004be069992e0eac1bff00a653504dc41c6d3b7573063dc58838c19ad065e46239651a20b051dcebc4acbd58c6882c177f012e93801f0196a21b881bbb069892d0c5623a700a7535041bfa3b356f063cc4f82fc1a7b1819a9065d599c029084c1234c5d964a051c8ea849818f9731a20b049e08a50c6882c15e7015a84e41a7066810c9c19fa6879d5001a330689d794021cc981004d82dc1a7343713b963ba2b044f004ab06bfd2bd4fd5947066f41c4193f16f0ac068dd2a50c81a3b069ac01d509013f943e1aa00752120402908041067c819e806ead09019687206b42b6fea420904abb65ba92c11e1163012a52bdc06b064e45a41af5068c528c3fb21e01069a81bf606bc01ae606ac1ca0dd81c6a066b819b43ac6ec5432594a01a96510904f6ac181ab2720530965ba4b07fae552410c865180723ae5a81001af14a1063064c4a6a953712616107e068b41a3d250f06d079051adc7d964a05acb65ba96c1fea5209040964b52b06592e8ac100cb521041be0011e5e8419e7064954dc047e47852e6819285200fd068811c81a343f03b53b77f27f63bb066fa596942c13b927a0c9642804192206a8a5ae952810678c0 (cond (Nat.blt j 19) 0x1530067e9ed819e60a20fb063f97a0400a542304019508415b81ad06ac14892ac1ae45e4065a91e4ca52b4cac9acfa11d81ad8f0c809ec40149d4b43a419b71ac12d06abd4841e56bc400ba4240419f606789ac01a5ec8bf818001d8c4011765e12780659d8dcb9c1c4006dd14814901c2506ab13f839819b40765ac3f106c741f01a323fe3f406dc00321d4810fec758052812947883fd0d539869c1aae18246a71d47a778061f84013f548438c19b11a606aa53ed2901aad5bd00db96207b659024117dd96e94b04187a4b9068e11d8ca004f906db53f548d6b42fc19ad1a21bd0fa06a953dd2801ab906a5b9064fcbf8afcc831fae5a8100feb9504662d6b30649c31cc860100732120519b1f590e8147072262c068d0af12cc19e46aed64ea2b04ee0e001b664f64f24fc06ac818c5ed6c819382f72f96aa6a65a65ac0b8066983f06d83cc1a7e4f047906ae09a489001d8c4812f137176e0e81c5d643a07176dce8117e2ef73ba21a06a58c4241067ba0ee90a81066ec8b0bdb6e7a8ac100ea425051960ee48681439066f9bd81a284a76a2d64e92b04eb323fb5a81013bc5cccf01a2f2a7148944ec04e80aa065e01a704e2069a01a3e5fa07c0139c1b374e346a1a70e47cfe90bc2a41977655bc5b03b41a736ef551b4e0be2824a273b067fde001b3667a069b9380eccf815f019201a6 0x100a921304182e06d803658c601c4d963a0461a62e50b867601adcbb02d4bb4c8419751ad417530a042d86e0183600c9cd950dd44281061902cc0573322965a21b0418e406188680006eed59c1bf756b0e300a652504029d89c106bc558c946c073a4029cc841065a91b0c8d3ac8a05951ed4b01c6906ca81b346f8726720c5db74a04ae826677eb11af45981a35077015b11810fc19b200a754504fa918c1aa53bb3ef0698ddfc056a069c8196c6f62b82be17833a223a65310906a59482416a8014f41bb10b9069bc8844f91d07981ae953b4e406bb41afd6da00542130486f40075421049c821d4860123000c764404a812949d09c98a6552e8ac1066b89dc36550e016a72ae269277278060adff7657a8ac127b0689805390b112a064b57dd7bc3ec19e91be06b854cc1a29067d4d2178454be6a138ab099c1b3d27a654a20b046d0c5d50281641a20b049cdfd805350f70679445bd241a255eb065bc2b41ae106bc4a84ee7b6594a410c74318042d005321819ee0aa301cbe00653210448819255ef2579c1c3206ae54ac1abd06bcd0a81d0197d1280096434041e990e882c10c5430804052d5331019e9067f42943f819215eb1c51978c19670ef066f46c84cc1ab506ae41ae9065bc6ac19294b22ef543a20b041b304b90f21211e52a81a73ff5b417b06f07896ba43a04052652a)) (cond (Nat.blt j 21) 0x43b5bfc05ba06cf155e423942523e6fe0ed964a21b041be3327641a0405b15b75b206ce56ad25eb4aa5e106dcc1b33067acdb04069b5d84182f4af0954275fd66306abc8ddfb47b88ec05ac3a643576cc5db84a0405b42334b7067c06d01830067a01d2a06cd96a0f5e84a75be06ce81b700638818fc08b24e88d3a11a5067e03e10cc0060e41b355a73979d2996f41b3906de464ab224067ed50dd86c1060a951cc428106dd46fc1977973a21b071365ce81016a16a495b406da819f20cb543804d2d7cd8e50c47908b5dcc7e54060fc05a7062e88ad2bc1b2e5a01d7811cd6d81b68531760b050c5d82c14770ea00a643505aa57f47990a019ed0168c1b2a57c4a433d0d6f11ed6c889c6a0dd8186806198dd47a832e1460163310006fc16996808946989805f41b2857a06cb01b62072843e12cd5981812892912a41822067896069c01a3c251e51b419ec754a21b05b07381d06882c1743a21b04384315042010543108071765d2810e40e0171749631a040070915e15f8e069a01824068d03c0f401b20572611ec1cf844197a1fd17e47c7fa47a333169065b04e81a28620678060991fdff0ae4a2129c1bb40cdc01d07a4bad4c6882c16a3015f01c2257606c883b81afe57058cc51e07ec5f11e9fe0c069981a3234e479073d8f065e19d84e01a265fe47d2b70609081818c02a589c1 (cond (Nat.blt j 22) 0x1017c06c81aa027506de17a81b7c0f2167065b01b285687f8017ad7bc1c3f5f506ddd7a49d07d41a312e84f33b12af1ec241abb06afc1c3b06eac1c18843b98a52f15b46c41a7f57206dec1bb1004310304fc8500a3212049dc03a8c9416e600ea635056bc3bc3b45889bc19f733e6fd009bc48d906fe005e5070e57bc1b715e326e1ef068acb893b4306adc1ab9070d41ba506a5fb0e86234b65672a91e656c075f5690ec659368ac15ac0ec0179d7b46a41a7726c1ed06dbd78574eb67d1c3881d2f06a8c4c01d1688546b09cc4187f3a723626b13333a6f901798606a881b6e5e0593a8187667c0676204b35f626b4364b9537410a054dd906810af0178d7a49a07a46941a730c2f81d39069fc18fd56906dad6f534e76790645fd4775f306dbc1b7f2333a50b1068941842d45904a545d0c2811b906298fec05bd5b55e706da56ed14e56770cb7438041ceb0615fa4ae26556377477c0a20c1d723a23b657b068881a20c8d964a059ec3e949c05ba070b96f81b665b8393899d01c2a06de9f5f00bd5f84ab53c5ee1a0069b898c7909f86ed5841b6a06e811890ee8868100ba43604700c853205ad5ab5c943d15842e8c8601fea632904029cc9c157c00a7213042ed4bc8d44b9efd5c81aef001b3e5b0192e9da99b175f04a34a45e623b0d0a41b2e0075321041afb76d0f13284a8 0x54e50c01b7a6ea6ae63006cd03b6dd60106fe6171d0e8125d4e58ac106ff52cea5fd92c1400631541c3d1fe63d0cb542805ab01db87e0070c81bb4076c1fa0862a06fd1ac021508601008543404197c06dc001d084c10853218041924070801b2206ab81be20edb5380588d4ee5ca81018a98958bcd070d47d998c1db16bf3e452d52337c0c8542805b802a03b6e160106aa418ff065d4fcc647d063c42b4c5d88281962ba0b07ea5882413b8edbfa9b040623628181aa406c8018fc061808b5fe81afc00fa96507b6fe9ac15e084db62a043b610e01017f988c1bbf06e957dc1f98dd8b53d9706bb5eb4187b4fb0c02a590c16b26766b41d4812848e4a891c8a981afa060e005f7071ac1ca762106e8c1f18ad7d58d53d1506badeac18794f92a02bb1f857e06ef50b4908e94ed93f93fc9c01b01b3b7b94244715bf06be42d418354a501406ba81ba25f407b6344e82ba00fedb605eb5ad42ec5081d7b4a61340046b45ea06e817c81e58c9399206ba1eb02e93958a09f41ba476246246900edb91051a84c8006df81dd8981bf606de81b7076046701ac4f06b941b7d5ef07662f4e20d96438045841b78017bc1c635f92b31f0341abf06b8c1c3f06ebc1d18943c81b7b5ed62d4e05712781f957606ed41a352ec4f72c1b39466141dbf076f52e840053214049903d89f96fa58fa8ac1))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41c598b72e54241076b81b610096503041a019ba066cb9d52b04199cee4868101abdae42dda9c1cef2a0077a032dd5201072d83b6e1201061b41869061845a0a885c00259494106a881bae28186e5260edb74804210c4201101b6600a6203044dc2a2df694e8114067fb75da2b06dcf68ac13680cb7318040073e99eda9c02e990810edb64805cec39936fd31e586d5ced8868106dcb2db68ac1b65da2b0432d94e01019d09b41ca4070d9bc81e20060e1cd99c832e552013b1953ba2b04a06eb0ed460bf31bd90e5486815b6e548241b95da2b050c5482c106da0b1aa019b41f59c59ad6bc1837062e50a832dd0201b96da2b05d254c28106cb9098066907966d6674f05ab72b071dc1cbd063d5d2594a810b5087431806e5b696c138186c431650b041d6806bec21cc4201fed5209041975b96d52b05ce588681019b19c81c19899801c6e06fc1af1c881c7606ea84b519819f006ee81bbc077981b6a071901c620087436041b795ab08732180418ea06bd12e02aedf6952816fd181bff0edb7380402e5cc8173b962a047db9650904006806b98196273cb42a041c3f1519836e5ce01965ba0b05ce594a810018d997fb6e5a41702e594a01fa9650904063162f6617c1c3d06efdbc41c650778c1c67228675087543805af1bd01c220cb753805abc9076d421d086010c974280432dd0a01 0x432d0c601064ac92f8006543705d91cf034be064b04a049c2066a01e588c5724181cf833f1c1f4006a1af7a9124073b51f1c8c012c062e1d06ea9ef82f43c41ea8063801eb463c0819a60691ae7a8065881cec12472212347b01bf5bedd841801d9881cfdd4ee8ac17200610875318041cf306596131d4e811200773390049dbe419a306e9403fb6d41078dc1cf86d6390e49fedb629058feb65290594ae82c1653ba2b04fd818644af0eb9748041c25d6e8ac1973ba2b04ee8e003f900db62180402e588c10f9fa6532907e99482411000f96fb4a94e40f3fa965290406e90b96218041930749621a05b8c19189e5d6d8ac197b653a04eb8325cc601003c41b6f0679c1be70c3b8401bc83c0196c06db95881bea06798192c00b65250430738436d952011a10eb06f9006bf0ed072f41b3f065bcad8513e06ce4325d5201a97f65b05bfc39436e5d20101b943a5bc41b67066fc4fc18e106effb7e996810e50ed543805536d8a8101af5b85ad5b9c29c1871071dc2edae50fc7072ddbedbb5bbc41224dbd50064fc4ec2150c60153606ef952e58a815686b156f01b91dd01cc29c187c73606c0aa754ba2b042912c81bbb063fdd2e58a8179ab806e16af0bf6bb7710a10700a4078ec18730799c1cbd26e2a8009654005b0cb9648052a17a07074841cf7064e41be50fa0670628dcc5d2e54a81) (cond (Nat.blt j 26) 0x5524c42811c07a07726b032d4f6954a21b053903ef6e54ca4101dbd7c81a29009731306e4f486c184cb93a041d6276e66d4a17ae061d128d4900767177074a5f952941829075d46d021d0c2010087434043fdfa50e5842812d0e59468113b128120060a419f738029840c1563543921b041c310758c3bcacae57686c1439510a04076076b73e060801d6c063e84c01ef60ff1330aa741928065916e19b8e0f845d901e30074b8032e14814e12830608c4c58e8cfc4082b84ddced7e4076e16c06fa85905953f0598073d76d16b7fd12d0fc1300a768192506584b078b485b5383d41be907b9c18ff075a460ca0f8431620b0458858d3e8590016906be4a06cdc1be70aa0c9621805cd9db96fc3c43e03d5950c42410ea074e41941b81e859000759001950c8112832e77b005901be2068e81c3a16129d36d8a812c01627647f44418fc0d87438041e230eb1230f212607d06bc5d2e94a81070e8232953177612301cc44fd6a65d2e8ac106ef01d30204e13b83e418da0711d1c41d78071881a3600fa65507b6fe96c1ed7fa6b05d36d4a810ed74380404af1418a4181c2201ce44dc1d292e6fa974290403ea5541074bc1c39075bdd79a4ac739651a0500628019c1bfe65ba21a04072e13273472206e7e40f40e30f707ab818e607ae818be77e074c0032dd0010cb7418045b41cfe061 (cond (Nat.blt j 27) 0x146b06280284b955bdd072e81ca6065981bb207d801f2d67206013e13a1e406fa81cb406289e061078a01f767c1bbc704cb2e768ec1773581de9076fc18237f5385dc4a8d3fe0cb53180450b963180552e58e8132c0edb5480418e101f81fa9ff81dba1be061f0187a00a9635056ee58e882c1931a20b04406fe5d2e4c6811ac062061e95058c2c17407b20b31304257f206112d5b201f8d0b84c16d56d00079adee1f89ec06d8187412c00ba842041a67076f610e886c10755af0085436048cc6802150c2013ae060d018721ae1a453b961a04182f961a20b047dd0dd8428101ee9ea0186a076d8d9ce8568db8c9a55a41df8077c01dfe56b951a20b0418e10c1aa906e1f4164060adcee5468116b01eb5e944855a84fc491d2e54e8106ca08e84884a449407ab07891ebc1e221b37b5534064ac036e88c107bc41c7800d5213041deb00a6521041b7e42d2a7071a0029080c106dcc69418630854208041f3607581ff1e881f2006ea81bac0fe07bc81c7a237632076d01f3006181df36e58ca41138b96d21b058e1af832e50601558814e03a01bf51cef0433a37453706fbc1dbf1293ae5768ec1210654c28101e906a1de03cc1b6c074e81c607be7b20875418041fc49418ab549631a04ba007796310e206fbc3d0010c408108741080421504201204bc57b87ac0875408059d83fe1f2e4e81 0x1715bcbe950e886c1541e320954108055b80079fc1ea1060b01f20230060c818d9dc19ac07f07dbc1cf675f9d7a41c245b1073a068019a80a0079a8019480c106fcc1de10608d97fd6bb14dc4aa419215ed6bc206c81ac1e2f10ef8bd002a54d41319540a055a50001e28061890f44900060b41e7a079f0182707bec8adfec1bef076f5ffd57f973d6b767242d066ac1e81f6a073c567ad07f7819a761f897901bff070856b019a307b079941f01bf90738d9940258c48106ba9d658c6812ad0cb9318041e3a0cb751806e7694e81b9da43a04aacdb578cbcc6060ec182f07e060d496b5281c6dc8edb7a054650c2811600ec8518041c3285cb94a0407fc22006089fb81be4076c81cb83af196902550c6010628ee57692c108751080432e54601066001e6c7f7079a87ec1bbf076b5fbdfa5a9d5f0197306a07ce81ce106b078d41b01be91a6072cc1ce7071941c69563078bc1e5506882c1941a20b06e769528106e001e7f7ef07b9c1e68079987ddfcdf9dfe55e0196f06607cd81cbd067078c41a01be563e3f9065dc034c84c177800a6321041bf1201cad065c4035084c17ab642a20b041bb71e9072fd8b588418ab1375b80b9641805ba8600a6433049acae0190029d0dc100a943704cc41b41b81f773362c530590a13d160389d54b01e275ba6fa001ebe078f41e3f7e61ee7ea6353f0))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x56b8906c9d7595b5487cb94a05c98e759410a041c432dd42010818ae063f178000087544041e9d52c86c100541020400a0cc8e03c41fef2f71757a500187406188186a2726002e881010a09c19fd0a40c1cab069f5bc49b52f4bcc7803b81feb0729c1a2b07fdc1aeb068a43bc032dd0811bc16a078f89a858c1cbe620166061f8007cfc183f061849bc282554289ad91c55915f18d019b5066cdae4ab0183d4611fc74ba21a055f0dea52e8868100cb73205000c973604324c420193ba21a04c6e0060f65ee886810edb93804325c420106fe01bf60074102065ee9528132b06b27d079e14b95bc1878975ba4b057bcca01bbd6a797ba42a04e9dfb9952e8ac1fa654290436d94e0123c00182e101ff436a0cb7308041c0b739410a04c8c007cac183d07aa81eac060cc183723b06e6756a243d5bc07dfc2a81d27073cc19bb066cc1bff07de8b901ded1a707484182f0660ab7bd079d419c2b01c39070a4c19aed7ed88019a1065fc7060a50b47a0187106195ac9b9d5a5d4e486c12021d4c201575b94d21b04bfd4e504281001d9288ae069418241e1071b01fbc071f019780b2001ea407a98183107c948d418373e4181a19f019b10a407dd01cfb0627ec5ee070a56d819ad0a5079bc2981c2306fe41de7060a41ced074857cd5897e8197b065e418234271e26ac563953a21b05ce590681 (cond (Nat.blt j 30) 0x41ee913926c07c8c2ec02e80fb0673af0f70770ae079e836e4c601319640a04c658828164ba20a047a436d90e011bf008c8306af0527507198007af418f70b61b900a6201054c5902c100a64050402bd062c65ee90e81079b81c6e001fab0799c1f63062ac18bd062dc18ad2bb0ee68e883a818a90a16f50e3131069c402590d810b10b307bc01a5ba0ce46ac1a742644220a1c1ce9ee03259060100dc96505bfd2e8e0a1f01e3a078c81e3000a321304028c804107ad819a2066800298c0c1654a30b041c3006fd81c3c6f80cb9218041ee397ba32a06e768ca81a65f43b05cf01e622ad73d071880372d84108753280596e90e8187cb65a04007cd418a807ccc187b2ab0a1842f81c5ae4a32a17c069948d5cac19f168fcc02a191c1841a20b0432e10601069808e85a0dbc2dc187623b2791aa739642a05ccc1de96600b573426c071ec28c1e39070dc5a0029480c122907a98307af8c55082810660652a206700a9068ccf86a85f0a861f6d9681001f7207ca81874061c8a88187a0629110680a0e002e885010b46af6e84a30a18c1c2d0043101041d9042012ae06084182000a6413059290c681072dcbdc1aab00ba415042b49e0ef81c6a5fe3e307ad86ac7c42064d18b02c83e89d82dcf2721ea7741ed0ef1b90bb3220a0901cea07ad199de9c0061b4186b0a0c41b2106ddc18693e8 0x587363a70c97418041bc28bd17e00975310462b90097323041fee4f68ac1b93d52b05af02862073dc1de90ff12617346b0097541041f3c6e066a073d00063ccc850230444d0280fa01a428b706994021d4d0106cb819e4073b99a01926001935064a448c49146590281001fed063bcbf44c0c22c14ac01ddad81cf112b07c3e412c063ac38c7fdea4361cc6010ab5c3d4c0a2c9d8c187d6ba06989ea55c8bb43e01eae072b01e419b607cf01f340eb0053101041dc1efb43c0bc0bb0db651804bdc0063acbe44b01e0f804a018e70bf2844f10cb92080472270a7070a028ae079e81e78079d01e70062071901ef8068f1c067881a169c361cca017a307aa41c7f7a4072a41f2706a5c1ac1a01d4bd00063a018e62f6149ac8944a41d4ef449418e40a52665c029909c106c841aef60029901c10a1901a382a7070d01c22601e76079b0189e801ef4066f8191e8568c1ea6501c7c07298e9c1f240680650db652804bc0007f882842e01a7e1257395722e9553001f7b063b81f790638418f32f10a00b71246ff0703701e206aac9ed0e428a777106806906a06aa4a8dcac3e4ee048018bf16796ba20a05cc6582c12644c182f77b77c3d1f9543107bf402994dc142e00a953304c071cca8018c19c1e2f0fb2b2181f256290e60690097421076e550a41b94d52b06e5368ac10bd0a0a0eb81daf)) (cond (Nat.blt j 32) 0x402904041073b8f078900368840111c841aa906a9ca4ab3340680a30c1ef5360fedb659042fc1a2007de848c2f800658d3c0192f13d13a07d17d2f01341b167d07dec5901d33135068a50980065881932064f0d805cc576a00a42060428b1074ec1d3d06e26e06f1257790be16742616e064b46d41af50a70ee0a3d41b6d7bf42d241d2d0094310041ef0065904dc19321397ea3e454207e2366a6068880068e581611b413b16200193e06712216f7760bb16442316b064a86c81af20a30eb104c43006431704507bb4192f75f9c4cc00a0a8192c06926916d0b9421169064a03a5e85be1f9d289f981f800a0a4192b33906106826806916c0b84200e80a3bc3fde80e07bac1ce9067cc5801f6d2656e88681102069f81a7c7e570ca5d4a90b507de01f70782d11e43e03e5f33500cdc3f45a81d7106bcccd036d9060100192700c975404325d46010c9510805cf80064cc19230a084cc4607b8dc7785336418b3006320305f23f0f616376a0af1383f713f063f86981ae607706fa82fd9b04d402594c01491bdd911c59e41ee91c4cc49deec8c421cc8201069ca1f250e810759c1ae9065dcca8013f0ab3f313b063e83c828e206ec819205f87b8719640a05d65906815fc0e1f2e568112e12d30007ec018fa07fe0ca1307da9dbd4a90062a84d01d2413b0a73ef137063d82dc18c4857237 (cond (Nat.blt j 33) 0x41927127002875066841977071e4180293d0799c5ac6e1fb05974ba1b05fb818a93fd06d81dd8b87236d928185c974a041f6200c5d04281007431005906e82c14b70bc00286d065bcdf41dfb071c47073a4ab058c6c1f90c1ac067077065ac1ae3060a4db8981fb1ad5140de81a000a1b0df0196e06606b80532f06b88db46ac196a7e32c1d81dfa1620828b9060a5faca88182837923f27e0ba2ab3dad000a1ac196d37b11f88195ce46a81969281d41d2b074b41df96651c0325cc812a97f107dc84dc4e0a4605f107de914b1f6d968137600de0196a06206af069c1966077d81c6c13e07be81ef4073901f780c97328042842ec1823060902410c49001f72066b01eec0e90019653750df06ae458cc88ce41abb077cc4ec6a0d98ca03bc2066acce09b4ad43c4824180dc80081f74781ab816207932113a343c460019650658cdcc2863741ab71613207ba731381e270bb06afc01d9048126306c074886941ef4a54310904c901a2b12e0eb07acc019085c133522800dbc1f7f641ab313d2fc077b44d468890eb10c883a590ae82c1fa6420905836a00db01dea0053211041cf3079d7e9950241654ba0b041dcd980368073e81fa02600e56f707b802e41ee43650bc0e600d9c49c4a04a4d9000a0d8193836612c1797ad0a3f03d43950b42b85d41d49d41d81c4b7700064201042881def 0x41ee8011ac1ee9011a81ef0001a6507bc4046807bc800698c1ef3001a62dcb94090400699bea5902410118bfb550241001a62065f8043f07bcc0068e81ef6001a3f4f8010f3fb508241001a3c7f4010e41ef9001a3407be80068e41837001a3807cc00068b50ac0068d436a5d601001a2a37e001a2137c001a22365001a270edb838040067f4fc40067f9bd80067ed1a00067f018740019f90cb7328040067e42c40067d8bdc0067d4de80067d8ccc0067cc18f30019f4061980067c4e980067c0790007eadaf40067d803b6e1010019f800dcb67040067d80372d8c10019fa3f400286800dba53040067c8aa400a1fc02ea14810019e200cb756040067880325d481001fb006300283c00ba652040067b55e80067b002a595410019e400dcb430400a0dc036e90c10019b400cb7440400a0c402e991810019e200a964504006780efc007ea418250028a600b76450400a2a8182100282700ba73204007eb402614c4100282b00dca230400a090888007ed00261c8410028a01e37f7244077a803e9914176d774fa4310904197c0f2060e8007dbc19af3ad074fc0261d4411723a83a9065a0e983b61d6010609cab43c029250075323041f2637b33d06bc08d81b6687db64a040065e819aa3a8078985b81b342bd07088adcdfc8f41be23023a43a53a21018240028771ba7ee07787e9904241)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x11613611720e417f5b0184dc92070ed86480468c19a90a7c4b102aab073a4286f1a575db64a053c403b5d5013ee465122065f54981e21063cd1986a53e428eb061002af02f033d17172c7ff071c04853edbf0fb419796620a1b000abbcbbc1cb533c17007d8c1c6f4fa6fb065e019f66bd07ffc05285220149c1ae30149948c0525ed9fa6b0405233e901488f9c0521ed9fa5b04006bec1aa5001afacb6da5b04006be01b24013efb6fe92c1013e7b67e92c1001af9a96fa4b0404f506cc4006bdaa5bd52c1001aee069fc006bb72db692c1001aebcb9d54b04006af6172dd281001abd16a013a81bb4001aeba96f43b04006b8c1bb3001ab685cb73a04006b9818f4001abf43d001abecb5da2b04006af018f7001ae1067d4006b801a62001abf069a0006af8197c001abd525001abc062b8006aee5a908681001ab963d001ab8964a50b04006ad818bf001ab5737001ab406394006acc186d012c11bc04af078fc04ae0798004adfedb9490404abfedb6490404a907994006a901e66001aa3dcb954904006a9fea5952410128c1e65012881e66012841e6f001a7c079c0047f079cc0069e81e74001a79dcb9429040069f7ea590a41001a7b068880478079d00069cc1e75001a78fa96329040069d8197f011cc1e79001a7407ac0047107b8c047007b980069c6a594c641011b41ee7001a68 (cond (Nat.blt j 36) 0x11c1a47994cc2aea074882aee067063f9aec2aab965ba3b065d6e8ec14a31220a3b089c4b81cf84f6074981da8421072e1d7258e8106388306d84292b07f85c963a0529d4ec1de407ee11800068f818b807ecd5817ac037b6819f5075f03c81c640f10ab9828aa07e8828260a3a02ae82088c4a8cb828fa1371343bf0748106a1064e85133494c82af053900542140524d406cd550768cdb018d3c43067a41cfd072f4bbb23b65281580369067d4bc892ec289888a0cf803775819f1075e03b81c600a390c975310904014c840162167b0eb00975330428f33b812d07ffc7f02af912a0778c48c1a2f13f00b7521041fcdd46063900150c58147c0097545041a3606cb1390d8c19bc075e8d8819ee4e82eb519320a04b936e5042412391ff335007d83f4c842ae1073e6d4f68ac137200bfc4a01cf11250a3ac7d03ec1ce5084912fc1a26068c5cacdf401240a3a8daca067941d6c0e2070d02ab60a1e81f720a2e02ab81f30fa2fe0096325054842abf5285620954218041ae252485b963a059bc025d51c106c8819be00db96304cdc1d6f3c19b026b06185d72e5281332072a028f206ca03b21d601068c41aeb073858b01860c7ed94a0402f5072ecd885804804f81da95a50828e10fe0fb06c8c1ce7066ec1afd063d0192b0689c287146c3734fd66872146d067f03e802f4072e83fc1da8 0x715368ac10ec543804054ee47b42b2406cf419a2073a82b6606dd14e429280a3f88c429a60bd1bc06280213f066c01eb407b98bd8bd000a484e8432e4ca010a3c8ca5506813763a6062fc03b56bb0659c1b705ab5b1462179445dc4e09079e032fc53522b1fc22507d0db64280400f20f317d067dccf4cf81bb42306660a68158c8dc4001db953143f176385d0ec87982b6752c2722018ac065916a01b6d062b470a4c44d43c83c41e75181b362f9067d8cf0cf41bb30a3a429a708754280420a1d08d41d6a07be05f401330790780ed973804bea5f6d8a8123317a07bd4043a0a8f028bc72e53f437008d04eceb01b6d2b1067c018682f30a2ec0069e01b6e0a4e10e02a3a16e16f1c5b08cc2b3016013a33e3ab0abd81da60769028ba0f853d0097423050eadd368ac14334b752b0a4a01b64b96da1b054814acab54c818a33755634b50c9b53cd4e150e586c1001b7d4f50a1f53cc03383a51b606400975350419fe0abbc1fab075f41da5074b428b317a0fb06b071b460651e70a8d4a06c06a1e94a85360abb41d2511aa93f82521076b50b80336073f018819fd0a3c0e8c36a9082af007ea85e4906906481af41da40fa071b01a87981d2c06b1e822b13213b072f019e21c1a700a4c01b6601581d854e41a3c13a00cd0e8418019fb0abb028b0076883e01c6a07ea05dc1a07901d2a)) (cond (Nat.blt j 38) 0x106790292a5ad00b9642054fc1d86ec1ae040a886a41d731b2068e46f41ae707252c57c560125101d33066e00259514187c965a056a000a6d819af1fa1710a3b029fe53f56000ea56075dc1bb727e1a53f652706bd41a3a569077fc3114995855942077c458d5b96801cab0a3b55b419306fc5700020c29e227d1a4541bb6068e4af8afceecfd4cf0292406bd0ea01d762290668018ef063c0be81a81b15bd69c9c86071f1dfc5e803f4501bb5068e0cec292327c1a352556707006fdc1beb4b9063f54fce077fcbe49063bc18ee009ec689306ed01a372bc2bd3b93f333a065e4589490036e5941b64da2b047f429203a4075c81b43063ac18ec2f606656b319420a0418f40a806da4f801c61063e52d4a00f06ec01a333367710a398282a27717e2b82b93b53a2075c12bc400b9535054f40254c4810649d9d159c04fd3ec07fcc1a630a70b5301bad068c0ccc28fb27417b53f06bac1df5068007532204df81d6c063d254f68ac1152bc1aa00054312054e588681539421a04bb1d33b001c772ab060a83b21ce0100c8732071fb6568106da83fb1ce0101d1a20aa949a45c0dd0f842b2a2428f00acf95cd5841c66073c8abc1b7c07c07fa01dbc06f901c720aa068e04b81b3a539064a01c7607ff01cf6073881aa866f954da2b06d5368ac1c8ed95a04a8c296572000dc85507b3f6d681 (cond (Nat.blt j 39) 0x42837078ac1db90a4fc19ac2260f8065c43dd10f1482ae15eb53d35cd865e20ade41db15aa142069bc7d13816e16b41d694bf6019ee65780014c0ab42f0a0d89808943d83c02ae00fa0ed75380520f60ade5106fa46c47c07981ef10a2078ddd76d8a81079d81b2c065c01c2e0a490008942c0addc293b40efc1da506be419b0069ac19e15f4010ac87313be0a71ec0add8293a076d0f0a0c83cc8843c82aef0a5e019a7065b0c357994e07fce16a1ae2b31ba0ac861f2d92813a2072c41daf0a6c41c2d5f6275067b819bf064c17c81ebf0758c40a7dc196efa543190419290f50a8c2136d4a8107bb4000b6545042861c8db65a041aec00edc1dad21090282b0ec070ec716206efc3250c6010769830abe4ddc1da80a6a819e2c8db94a0403b407d1e24210adb02930076a850a0a03a47dc3a02ae50a5b8197d065883b614e0185db64a056e94b01970077e0213d1a22a71ae2385b15760ada01da6075c07b079c29ba065cd398a90283a4bf2744e20023fe065ec19b00e40a0947d000791be2a51ac3b03fd0a5f1d201bb80728819af06b8c2723574065b81e660769089d4e12f14f01bfa077a06b82838074d8196100297b1c1bb7066b81ca170ebc6e01da10781bd538096801a7a4f457e07206fe41e65064fc28f300eb8297a6c1d7c5751b7076814dc63fb06ed819ad077d85a03a81ca0 0x42bea1fb07ad038489c1a47a06941a01c20598eca06c808c4906aa4fc0fc4206ef81f2c0a590a904e04b940b7015075d4bb07cc1939075f4907be430d8310804c3c19c68c2fc8941981bfe1c1aa73ee3bb071906881cea1a8070d81cf83f63f13f012b3ae002f88901941bfd181aa60718c198688fb4680025d4c010db9538048a85311064d45fc1ce71a5070cc1cf53f3076f478c19656f32b206592552e82c10064211043d8008b947b0e064c81d76075b89c419e80611e05ba356dca918e4494ab4da00341d6d0601bf270181be00afa4308e8d6f0ac8a8cab04902a40085079f1f1be07bf89bc182a3018fd1ff075b18c419e6781bf607bf02dc7f48882a41f74103004079ede1bd07bf462c192f179073845fc1c2d073bc1d6b630741bf517a0b61fc0afbc2bed2fa3a10d83218041a7d00d873404f8c1c393b00a90a3ecaf01df107dfc89006c6e81efa210ddee002d909410a3e4d843f802bd1e418192a075b81d66269067801824063dd90828429002bc1e3141929075b49a01823063d87e01d65606dc2bb91ea07a8c1aef52d22047f096c445ae27b2a40fc33f0099c18221018f51f7629581bee5c5cc6d8f990cc1a774e33bf5e50a4c81efa27212697db42a043ec29002b91e0081926075a81d62542b56b8aa96aca9c051316e0ac1f10abd0ae06fcf8c1da94302610adec297d))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x4e0748c8d41f790afb429b70a7841d210d7643804a813447d0c06abc1941ff62c62200a6c01cbe2f01a47f417c2b787db42a041fff06fc5cf01c7375db42a042a3c0a285cb43a041aea66c0a7dc1fff76d0c963280400681ec073ec8bc9ec706aa81801ff12780afa41e7d43876b06fb41b25634071bc2a392a585ba43a0433a607fe9cdc1b37759632a049ac1ffb06b999a001e90af981da42aa65ba42a04fa58c82aad0aa958a0ca8006310ba81e7816e0a6985f807eb1ef071b45b4ba407de0605429aa1e5598d41ca820b90ca429a407fb02be2079d89c41da00d872180431e73ef3e50aaa42aa1326624649b5cdc2071ada7e9007845a41ca81ec01e00b96410402e590c10db9428041ca41651e8017398b81ca123b0ad88f22107d942bb91be1ea274166165164343b61ce010ed8728042b7c2b8079b5ecc297b067e05bc19bd2a207d87cb42a06176d0a810a887236d0e81068fa0f6d0a810ed8318060c6e82c108dc41c8296d06cbc01b5073a0785584b0c8653805ee7236e5a8100b389a04e04e801950cc1621071d001d50d010096541046bc1cbe1bb1ec1f287db95a04ee41c3542592e82c17b207ed08e43062e8bcc8d840a9a81d7a7fc2ef5ed071e9cee90a811bb0071ab1e8061c194ee86c1075ddfe57901c771e81b965ba41a04fd548d7c401079000c9d40089d804652ed (cond (Nat.blt j 42) 0x428f326a23622422c6be073fc6ccb916fdae01973753942b04acc00b30b40b10623330b1d41a7e2acc64da2b0499e17190e816b40d8ddaad6e82071bd0fc1d675bb002b82958889a9a941cfa01e2bd676067e45b00742b82bc2c70673072fcf072d82aa066d2cb859d47ec18b21028ba069e4826216b6f509fe0ad0022df659681071a89980071d151908681536421a041d3d005421004423d0abd07f800a80a70a68c7fc9ec1c706f2069c8ab419e423b073a6dd7692c1069901c640b96538048fc03829428cbf99b19b5ce90868106690a808e08e58b81d3773b941a041c6b08297e2761fa4bc436001fc3d87c48001f8284f0af842aba0aac82aa40096544041bb6070c81a6f071a02c392e72a71f300964250428f423027b1b2075b03a1d0e0153b674071e57d029b70aba49cd8c98f027a027113a0ec1ed66462800b07a07d662b6da54a0598832d90e0162573b641a047a47c48fc00cadc0141c7d0052740042790032a90020a8dc00730702231f7074983070ec1e36060988a81b6117d0800642a50a8f41ca2001b81c48801d7c065dc7d020aaa829ec0a7981d3c060a86bd5885ec1c7c001bc1b81c029b90a78c7d01d23401d250c7d47c85e81aa71fd23e1ab66107fe429b30a08c1bf50afc5d801c7706ce82a612752ad06bc0a6720a7e428251b90b9632804006b06c06e06d1f2 0x12710ad9c32e623906cdc28390a9c428a50acd4cac18ecb7da52a04a90032df690a810733280a28028a42742eb2e10acc9af82a74003d8a0a984aac282d0a8ec1c8b81af42a730acc46b01d612ea965da4b0428a20ed963804c948bc6003cc28c2a3e0b1e81e62072a01f6a1f026b2f12a80a0e82a3806ca48d4ba0c901f2c078da58f68ac10e8721805adc1cf073b942a048adae2df650a810020d1003b0d94bd81c25003b81f03b03ac1cfe06e0e42790b2bc1cf50aafc2b7d0af942bbd0edb618043b6d8e010edb658041ce66e400b96120402e58c8100b965004984a2752a127c27b071e81ab7072c01cb1072948a01d7d0e87538043fa1d6010b0d01bb100fec8404aa01ab606ecaa50c42410a6ac18e70a6fe19328ac1483a190e0143a3f71a81002f42f83802ca1073c050788c1df70cacc2071c81ca806eb41c3e078849d40075e01d720a4889cc1e2c235071c8000db645042c7e131079881ca5077b01d70071c09c48cc00680bc2f2073b1c0b1f42c236a00a4071bce182c342af63d0c1a7c4e209e9d15cad09d51a400ac917909e41d24002e82dc2e41a08ec306aa41ca2065ac183306a90b9c9b89b41b7fb7da43a05ac80066075c41d6b26d2a326c07cb48b9b813fc1b7b2e5064c5ac41dbd001841ce75c2c78072f82aa8078d84071fc019084812c1d6f075a57c82aff26b2a1)) (cond (Nat.blt j 44) 0x41dee2ed003944e04d4e80d0ac8cca82c780adc42b690789c1cea0a6b41e2500db95304907888b8018390aacbe950c24126a32a329073fb6e7e96c12660bb07be1dec6a436190e010708b23b65a8100dc8670418b80a0ecfdb6a043b190e01004bc4b4436a2f82e10b0ccaaca88a8cbfc28b8073dc32e58e01271072cc2a7707d9400ab8028e60acf8bfc0182abf0acf420aacc28e50a72fe004ac2e44a41d3b08bd49adc0a9d02cb0142ab80b3f0c98bd81dbe7a733407372406fd82b6c4af279075d001281290b8102abd0acec18fa0aacc9c82ab52750aaddb0a9cc2caf079dc1b650a1a419ad0a2fc28e30bc0adacaa49e028b7075cdbecce428bdb7da32a05fe5c89d6e8ca81004942c42cd80a9c01f7c074dd3078f8891bac3bdca49075e829e8077f81dfa077802c372f12ba2b22b02f30a9989e47b73d42b04ccc227b2a40adc428ad0a18ccd4c002cdbd828028b8068d08ec1d660cb521804ca420649c1c223200a0fc307addc9c00a0e9eb1cad5a4a8d4ee58a81002bc1e386e76fa07bf1cee54a8106f8c28390a1bc1999e82b6b6be27547307b003f83f42a42b43fc1d2f40b1fc721078d9b8c2a680a9c81b7f06511b94de0e07be88fcbac9882c2f2e92b2071c42a780a8f8283873a542a049c19e0aa1af1cee94a814700a0e81e02b68272003ec2a6f06df0c841d3d141a2b077 (cond (Nat.blt j 45) 0x4010d80038ccc034da40302cae00d126069e80304941c2400b124073b002848c1c3700a126179db96409040205dc4936e590a41006122175b96d54b040104805cee5b692c1002075c00065282bb1081bee772071dc2afd076e4af800f9242d2606426c084a430abf05901b2f00ee8ce429ab3220b1f8bb41eb52e432d0a3ec1d212b9073cc28ad07ea400f716a0fb16b071bc1e200788849c19a006dec1b3c061e09b82cee0abe829a807480ab89a0ca4da41d3c0cb6218041878c7edb6a0440a9981e02bb1fb65a810aacc2aad2a3b6d942a0400b3a418be2e00ab06798cec18e10059059c3c4595c181db006ea41c61071b832fb2fa077e8a9c1b3606f9c3a4d8c20719c1aec06cdc2a6406ce0016607191ec01f232bd32c005945903b43684076b81c6c0e606cbe14e90ac10b90719001621610f1602076b01c3d3eb0be0aba81ba50aad82aac06f06f8c1fb807ef81fba070982a24077d81ae373c32e2f77c013f1611600ee0ed5c2b2d3aa3200b2c02cae0aeac1c3c069a01c73581cf52c2bb1064c8becbaca0aaac1fbb0ed86380500cad8adc2bac079e140a9e81a7c27483b952a041b69004f84f43b02aa80aac82bae0b2b41c392f32f20aa881df6077d3197692c106812f0a3a43b194e01073881f7607dd09f8036e50c1db9fa4b05ba09d2d97692c120a0638001380ae073d81b23 0x400841a6181a0011b0a885cb93a040101e4fb00142be60052512e900407d3545908281003077e000c9625002201cb0001b0207507117b07f071f01c7d0acb5b00306f0a4a000c1b8d06a9c008c06a940081c418c6940085062e400611c1e0806006a06507ccd3c41ba8075b429270a08c011b00965120400c19029340030745fa00207306ad00105bc18890047c283c00316a07bcc0090e8058f6dc0650607d206206e16b0c1d6307fbc1ff90a0ec28fb0a3f5f804a81cb8078941e2106bb41aea953a42b042c2607cb81abe06ca872c0169781b0e102b650a5d428fb3240aff54f54ec20788d3941a7f6640a4c403418d406269b16806b0a5c05d8297453f062acab0292ab95d43b041aab01778d0610606c1a85981a5eec494ef846e24eb77d7a70a5b018a90097523041fbb0a3cc214623506c94069c54a0abd8eb41ab756477500199729865b509077f52fc1ae50affc1f2777a4e37a4061e81ae20a3c420abd4eb01ab656377400198589a065b96d42b06e5750ac1b93d42b05dcd6f1dc0c654828100633a0065c1a6f005601ae4004784eb6e5952410021aa065ec0142bbb0083c28f600813566e5b50ec10064803550cc10042ef0041a106fd00106801aa0))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
