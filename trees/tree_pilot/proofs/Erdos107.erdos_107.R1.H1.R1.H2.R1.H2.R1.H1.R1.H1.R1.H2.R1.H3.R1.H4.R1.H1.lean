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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,true)],[(889,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400e50ba93280400a10ba832804012c0c9732804012a0b9732804007e0bd0ba98180400bb0ba95180400770ba85180400b70ba94180400b207654180400b30ba93180400fc0c973180400fa0b973180400aa07653180400ab0ba92180400a607652180400af08732180400ac07632180400ee0b9730804007e07652080400a708732080401003fb690100000033c100edba50400f300ecba504007600eba9004007400dba9004007200cba9004038032ea00100e00eb98404030032e610100a00cb98004024032a60810037000cc0023c01018c02ea61010000000fc106000ba98204048032e1cc101000cb8710403802ea1c810018403661c4100700ba8620401c032dd84100a00b976504078400b87650407000002fc100b87630406402a1d841017480261d8c100700ba954040000002f04025d940100000023c100ba93404006a00b973404006800b97320400860021c0064000001f040261ccc100184025d8c0100000003c1008763504070025d4d4101a009753004060025d0d4101600974300405c0350c94101500a43250404c0250c84101100743250403c01d0c8c100d00643250402c0150c94100900543230401c0150c84100000037c1009731204000000af04010c84c100a00621030402001084141006004210304010010840410000001fc10032103040000005f04000013c1 0x1009bc2a369884241009b43f2a5884241009aff9484241009a7f54842410099fb548424100997714842410098f6948424100987d9484241008ff59484241008f7f5084241008efb5084241008e771084241008df69084241008d7d9084241008cf59084241008c7d5084241008bf55084241008b595084241008af68c84241008a47fbd0c842410089c7f1d0c84241008947e990c842410088c7e150c84241008903fb72e010019c3fb6e201008803b72e201007f83b72a201007f03b726201004f83fae6201004f03f2e6201004e83b2e6201004e43faa620100630036e5dc100413d00a07900da975040201dc036a5cc100607700da965040101d4036a58c10020f8004ac3c43b6a6201004a43f2a62010049c3b2a620100494372a62010048c5883aea62010020e6004804fc36ea6201006e43b72d601003883fb69601006d43b729601003e04dc2ea61601006c43b71d601006bc3b729201006b43b725201003c04bc2ea61201006a43b71d2010069c3b715201002c03b6952010049c2ea552010038c2ea152010039048c2ea60e01005b03b25ce01005a83ae5ce01005a032e5ce01005983ec2ea5ce01003fc3e42ea58e01003dc2ea54e01002cc2ea14e01003cc2ea50e01002bc2ea10e01003b01d950e01002b83b42ea60a01003a031d94a01003a42ea50a01003901d950a01) (cond (Nat.blt j 3) 0x100aecdefb2e9da4100ae4de772e9da4100bd06b3fb65da4100bcbf725da4100bc3b2e5da4100bbb72e5da4100bb07e86aff6a5da4100ba87e3b2a5da4100ba07db72a5da4100bf05effb61da4100bebfb21da4100be0afbb2e1da4100bd8af372e1da4100d87b2e9924100af07a85ef6a5d924100687fae95241007985df6a5d5241007985d76a59524100cdf72e98a4100ac87805c76a5d8a4100ccf2e9d4a41006f05b76a5d4a41006f05af6a594a41006e05a76a5d0a41006e059f6a590a41005976a550a41004fb69950a41004e369d4ca41004eb6994ca4100bd3fb50ca4100bcbf710ca4100bc04e76a50ca4100bbb2a50ca4100bb36e10ca4100bab2e10ca4100ba05b32610ca4100b9b71d0ca4100b9049369d0ca4100b8b29d0ca4100b83f590ca4100afbb590ca4100af37190ca4100ae83fb6990ca4100ae37150ca4100adb5d50ca4100ad3d950ca4100acb5950ca41008e85a03e76a5d8641003df6a50c641008d85903d76a5d8241005903cf6a590241003b369950241004f83bf6a5c8241004f83b76a5882410039b69948241003a76a5082410038b69908241002f369d04241002fb69904241003876a4c424100a87fb484241009fff7084241009f42ef6a484241009efb5c84241009e42bb69c84241009dff9884241009d7f5884241009cfb5884241009c771884241 (cond (Nat.blt j 4) 0x100d9a63194a8100d9263190a8100d8a631cca81011e90ee9ca8100ffa1ee50a8100cba5e990a8100bc21525cac100bba14e5cac1011c0bd210e5cac100baa15258ac100ba214e58ac1011a8bba10e58ac100bb2125d4a8100bda0e5d4a81011910e5d4a8100bca0e594a8100af2165d0a8100bba0e5d0a81010f10e5d0a8100baa0e590a8100ba20e550a81004bd0d950dd8ac100f8d0d10dd94a81004854dd90a81003fd0c10dd90a8100f9d0b90dd8ca81009d6a57586c1009cea53586c100ae20e5506810108ca8a165cc68101084aa2125cc68100a9a1254c681009f2165c868100aba0e5c8681009e21658868100aaa0e58868100aa20e548681009ca1650868100a920e508681009ba164c8681002fd4dd906810039d51d88681003954dd886810038d0dd88681009e20e59028100ab20a59028100fbc86590281004dd509d82c1004d4f810c9d82c1004cd4c5d82c1004c50c5d82c1004bcf95485d82c1004b4f8d085d82c1004acf84c85d82c100d8cc5d9428100d84ef485d94281001fd49d90281001f4c9d90281001ed45d90281001e4ed485d9028100ecc85d50281001fd51d88281001f54dd88281001ed0dd88281001e545d88281001dcc5d88281003b4e9c85d8428100e95085942c100e8d485902c100e84c85902c100dfd085842c100afffb29da4100af4787fae9da41 0x6e1f192c10178ee97192c1010c2617192c1014e2e1f152c10158a16ea5281014d21ee99281014ca1ee59281014c21edd5281011825e995281015861e595281012f6e3b68e8100faea5758ec100f829d758ec100f9ea5750ec100f96a7594e8100eea9f594e8100f86a75d0e8100efea7590e8100ed29f590e8100fba61718ec100fb261710ec1015ae1325ce8100ff2631d4e8100fea63194e8100fe263190e810158e16e5ce810158612e5ce8100f9a125d4e8100f9212594e8100eea165d0e8100ee216590e8100eaee9f98ac100de29d370ac100eaae9f58ac100fb0df6a5f58ac100deae5758ac100de6a5758ac100dba9d758ac100dd2e5358ac100dcea5358ac100da29d358ac100dbea4f58ac100d929cf58ac10148b10f58ac10148290f58ac1013fa50f58ac1013f1d0f58ac1013e990f58ac1013e150f58ac100eb8cfea5f54ac100eb8cf6a5b54ac100ceea5354ac100cc29d354ac100cdea4f54ac100d82e9f50ac100e88ccea5f50ac100e88cc6a5b50ac100c9a9d750ac100cb6a4f50ac100c8a9cf50ac10138150f50ac100bfa9f654a8100bf29f5d4a8100c8ea7594a8100be29f594a8100bfea7590a8100bd29f590a8100beea7550a8100be6a758ca8100bba9f58ca81012b290f18ac1012aa50f18ac1012a1d0f18ac10129950f18ac1012c6e9f14ac100ceaa5f10ac1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4c5d08281ed642090404e1453b4dcd6e97b13c41acecc2b4c5d48281ed652090404be393a8dc178cdf83f2e160116d4bf0fcb84804f9979d3b0198210c4201085310804b98b9001d0c0810b97438042e5d4e010e90b337f0a3073ed54309051f01d508601ed65429055b403676b5ecbfdab0405bf6b3cbfedaa0404f5ebfdcaa0406b06afcbedcaa0406ae4f1baedc7a0406acb9edc7a0406aa622b8edc7a0405e7ea7fd6b0406a5cbaed6b0405fbcb7ed6b0405e1ca7ed6b0405bf4e3ba7ed6b0405fac97ed6b0405f8b97ed6b0405f6524a97ed6b04062ac87ed6b0406285eeb87ed6b040626c87ea6b0405ee4fc4ada97dc6b0405ecb97ca6b0406205e6b87ca6b0402fdecfda5a040669cbaed5b0404f2a97ed5b0406664a9baedc5a04056fcbeda5a04056db8eda5a0404a3baed75a0404a1baed65a0404e6477a97dc5b040639cbad65b0404e2473a97d65b040635ba7c65b0404bea97c65b0405aab87c65b0405a887ba65a0405a687b965a04062bcbaed4b04046dba7ed4b0404b2a97ed4b040531cbeda4a04052fc8eda4a04052db8eda4a040463baed74a0404a8439a97dc4b0404a6437a97da4b040460ba7d64b0404a2433a97d64b040431a95d64b040426a75d64b04047c42da97d54b04042ba9d754a040429a9d654a0403fea7d654a0405e9ba7c64b040472a97c64b04053e (cond (Nat.blt j 7) 0x43fb2e2010ec5438043f805b456ba54c62b06a17192c17805aa617bc02e5d10106d37f0b94218048b17d4ab16dc8e1ba58a4e802e4c860122f0a83750853208042d4c82011ed0edb85804db84d62b06e3b652810c84218043fae1601c8ed94a04300ca97304fb8f902a0085ca93a06e32a52810fec858043b2e160107f0179c32e10e010b8421804fbaa1318ac1578533b5ca93a04f9000cedc008f90063457652b5290795393e93b35350b30fcb818041b0ee8807106350d9ae3508681085421804b00b975205d00ba75604b902e950e017e95358ac132e4b000fbcf94852107152d3b362c5310ab0fd10035d88014ae4a6548b139818c1d90860170012a1304fe06e52a3b03be0621ae5e733e558a54b82a0780035909411fb48b856d819cf943a4dacb013f01b14a0eb989d4b02983a0f4aa38035949411272bd064013e81a9498eb17fd8954a82903fb5ca010fed73804838f803902d0700d742105cf5082812220b9742805bc8a127ed5410904d8979fb5950241003fb5d6011c3fb5d2014f00604fc3a25fb52007a0d1f8035909c11e90fb6004345f94fe0aa4ee793e8e8001d88401402e5c8601307b17ad29804eb6d3dcdf4eacf17b5b432b0853218057d53e81d140b9754804ab5d4f50ac1753d62b0509d1d4a11085b974a04bc82150c6010139144f03765bd5ef4f406e3ba0f0 0x10ca6528064e994a81b8c652a046e03b2a4e010a14801781f24bc0616716bf7714be5b4348c061dcc8c124148908a94800319094127f57512c3ef12f4ad1ad1310087544054886d99f771950a4101db5d66dcb9ed6b043b2dce011dbe17901e82c179b72e5964126f47722f126621537421a044a12986a84a88a92ebf5950a41b7ca65a047005b52c479d6a421d08601532dc6420907f590824187ca64a047cc7d57e41c7b2bf5ac1019891e4b854946ec6f478479c02a5d1413c4f97919f4fd18fd30b633452a57e57c5785a632800fd64507a9bf52c177d6735f400eca63051ec59c82610e83750fb479087543804698032e58c1cb9ea6b041a3b27f5ac1ecafd4b058ce5f290a8100513863307300cb852041e7ae7f52c10f63260770c87208044dc007e46a1c6cbfb590241fed64290403b591413ef0764208042dffb5082412ad013981e19e43a4d88616c0b8360102d0eb02d4150c42012613f7fed620904062a07572b12f5e50730e60076430052d0cfbfb594a4116700b9754042c8ce82e550e011a700ba971041d01d41d980a43b6652c94b14a1498c908e89918b49c1732253b972a058a83b6d4e01490b891bc2fe85ca94a0432e14e010c54218043b214e0100c853205aef17b6528142c0fec5380400b85438041a2e32a568106bb54d62b055bc32d50e0100dcb57044a715358ac1)) (cond (Nat.blt j 9) 0x403fb2d010feb8480407ec6eb7a31f01439dfa41b069c01d50c0100b7535044e44e83855d85a11e82dc7a86b849402ea14811760f71775eb46701b9c7b070681a33fc52e73373f0e30609cfe82e9d520117153752b2250075302057e821d48601063229dc65209077194c2411762eb17b001885f4fd94a02bdafd00740b9654804316b0075432047f95d806be0ac6bc341c46c46bc5fdda58dd3a59cc6cdf13d46f17a5631bb6611bf0ba3f175ba74a04032dd5010e61978d78483bb246ac3ae10e0112984ba62a061729d2810f40fbc8ea74a040605cdc8d0d82e5886010ab57b4a1006e960e81344660e90a31b65bc5b85b43b454b962a04bcc398488ec49b43ae14e0101ac9dfd8dd9b5cf58ad2f599d8a40372ddc1484c118802e5d08100b7647045adbad1882adeb43b2e12010ecb648041842e83c0ac8ac04ec4dc3eca0fc0a716a1380fddc7532904efc3f44ec29d0ad3e4206a5ab2e10b20a90aa016c03e5dc8032e984154ca62a0552e98a810b60db54380403b1d5010acec7fd6b05690014580ee5bc13a478d6e42dd48601437521a044ec4dbf59482415687d901a812dc6941b8685df1af10cc2d59f81f0894e7bc0f57d7944a1ad15ed0fd4fcebc2e590a012ac00832120511280eb821804ed02e9d4e0113900a7525052d86e801d4848143b5af53bdc6540907f5950241 (cond (Nat.blt j 10) 0x42c018802a5d1c15f000ca7430578c3ae50e0149dcff719524142f2ab12a00a7541055f83062b06e9eed50632f436630cf165c3a9966806d4e2431620b047f807632681a15646be56e7254818af24037191414bf71902415b8fdc4209054c4ce41f42e948601a75c42b0438d1d47a1aa54c771bd0ec1a5c632a04073b26017953c6b629098ba8cf29d7192c10064213059e0d91aa02f98f371fd92c11e2753c62b05bf4073623b1745376b17bf061d0467d6793771bd52c1fdc650904ffd48c073356a23800ca975056e5eec69ff7190a412e009743180425d08601a74c52b069d318ac133e630622543621b04031484c1b9c654a05df090137295e2060a88b859d4d0891a987b94a9a916a9ccdb2207b252e6a06a20ba7418042e9d0a010ba74380401d904014b60fd67246043afdc6419056b7f718ca41fdc652904adcbe499ee31952813201ab00d6545048e464335b56ea31d5281570dc7f65b0421d4c6016eb3be620151f14c5882c11b500881bc42150c20116b4e1129fdc620904009f8407f86f71fc7f50f30781b31760ef4a85a444e3c59c5a03135522353e19c8ab02a150e011a51254755f901fd8f0761b131ffc3bc3c03b4557e276554a1acd5e838c7d9aa83f47a803ae1501b5ca74a043ad50e01007d911fa0bf1f200ecb83041c46b15d403f71941153e9a907902b6e329d281 0x17f6b8c542a041b80371504106f2ff325a8c652a041b418dac75d64b04a6819dcb5d268008a00371d1417236ffc7d654a0443165aa5c02bf2255f10713418f810037190c11a9ed6f54b048b5bec07b7728063d42998f9789cc0d982a040a94e21c2a0c8601063caa3190e8100ae42a066b700dc655042a29f195281007f1be1680cf3fb59424100ad07e828828daf9ac818210a41a833a01cd9eb82e018662b31f907d63500da7430419018365b27245b87267b969c2ec2f26c1a4035d5041609c5ca47a03fae06010feb828043fae0e012740e213500ba832040371d1c12c03719041325323329b8c642a06e3190e813af0751296f322e0c6cc037188c16a617952006023d007b4c854cdb9c1a9b854e5d0a816a2ed7f64b05e908b4c86e7b5d6810b954280405b41e816c16d16e53c56e1f25f26b6b8c721a042e403710cc1c75d42b06e1710ec1a8c753a052bc889b8d5afb5bd0ec1c7d632a04077507f1e027a7a1fed654904acc25d50e017fc5786ea00dc65304adc184b5f900cb975046bd5c9bb10e87062f464018515e849588da82badd710ac1088e4e1e003f71d4a4136b4a51a41f85296b943bdc7f43b04076c6c55f348be405a21b62705f2062c8781f844edb0692ea2e82ee36c36271d0f07d9b81cd3a08225001d1da96849bdfcd5bdb855d591a82652616e722f56b6e55eb)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x58b8bf82b71d358ac1b8c743a04027d2cc63d743c61b051f9fff1d758ac11330975218054d0bd1cf818377aca94c52b06e7b5d2812610018e2060b09d598ccc49dc38c198a847f01d1c06427a065b81cc19d4fc025d50010ed95480537fa198d5e8dfc8753f2230b915bbc8814a42a11dc18344e712ca8c654a04d00dc75105af4dffb5fd96c100182613032b062f09c42f41b402a1d0c10874318054e47f4d8c2cd453779c27206598196b061ebfb58ca41062b18a1de98b9fac9849144f97f01ec4e2e3194e816a1b8c754a04aeb1d758ec11253c06703604263802e9d1012b70ba43180448a93194e810003725d417e82e377574c653a044d19e99a8ac880fe00bf498d4ac031950014ba6a800c75420401950d410736f833000dc957040371d5411e90e876e2bc67412e2ac6640f809753180406280fb062a4bd88f0b248fc2a0998785960187a5f67685fc76a7b37fd07e33007f00a75450402150d0127e15db019419cae81a01b2e3150e81441dc356bb8c621a04a9c1ac2a878c02f16ef6ed1fc1f823d2fd01790ac002e9d5010e50f001fa43cd8808d0bb8280323e1b94418725ee7605f422737eb85c64b05d8c8917a4ab400f17e7061fc8c8bb0e00a9743041f4186f5eb73d5f173f577063f83813bd3c4fc56fcabc3ae14a017fd7626dca8c743a0402ea088100dc743047181920 0x11b532006f06180193e4980cdb08060b018fd062ec019509c13b17bb7d4711ac5f006e01b33a406098bf9bd0193c0631bd3a237a063cc18401d0c4816f197ba64a04c736772062cd2d0ce0d848f4325d4e016e197ba65a04d91bd000669818a61ae0087430047a419c183836406091aa0ea9fe8cfeca62904983fb190a413002a588c177fb97c64b045fd7b825d0c20117f061fd64309043e80060a0e84698dcc5dc19ac37713600dc65704036995c1060bc192dda5431905cc1ca87445acdc9333a7fa3a017000eca6507fb299641fec652905d2994a8100afc9b4f063b8017d3f8b97c54b065ee95281ed5431905fc4df4036616a0609019226b84e874ca52a046779ecafd5b04d98700d8c59c31d086010ec743805acd38c325d0e0177436200fd655043fb262011e301fddfc0ac4a00dca900403725dc17f976523a23400ed65504019080c13e1fed52090425d082014b5192e56bc329d0e0113a0eb8318058d58e4c26b0059c183d2a806399989ed03d02901e01dc4bc1b5211cf84c96f0196d138061958d8c98f982d48dbb5bf56c12818ae767c74d52b040060e8a8d9c5fa0a94cfcf0f10742af22a0a206a0722a8065f02841d55b504418c182a6657b300d9623054e0186313b155b96e08cb19758ac106688ddd0fed610905bb0037184c114013f060d41f01c01bc49c18be63a7ac130) (cond (Nat.blt j 14) 0x41827060a432e50e0194ba52a043b832508601c9ed74a0401fb06289bd0ec9bb03210c6010f453900da9450518918002ea5001063d8cc032d0c60185cb94a057c56ecded49c55ff2c0061e5e902cd881dc1b99bf0dc99a8019484c16370ba7218042ec6ca7d62b0548c61cddd7ec0062accc97f0b810980261d4416210e476b06881b85bddf9caf1994dfdac53629dca7329052d032e146011e985ba74a0479cdc92b17d8329d5201001872061ac7accb0f982941f41f9d917d9d98197406189b98032e5cc1060dc507a1f43b92fc1381f57e12b60be2b9b85c74b04e73e32063e16e4ac73836e3784240b94318057c478ee71d52811e10be0079818be6e1060ccf8c28018716b36c7bdd2225bb01bc8c98794cc01fc1870065b913fa11c910e89d4aaced8183808183c1ef3e274191b01c94deceac1d11d4ecdda4029909417a40648d44e67be36a6363730018696ef066e8c8c19e806380e4613f7587f8cb41f00372a481065a81bd3886a46a056b23781b2071dca742904ebdedcab0a986ac5910e4329d4e0163236f1726a04aa0ba731804006190183d1bd2fe07706f0700659818346b8060a8406d1e73ac12b7b42a92a3b8ca93a0469d2945805bc3d4db2e31d4e8162e006e818b26b50609cedc1d018656a73c9b878d17af00a7423057f90e988681feca429041c2e3290e8101b881837 (cond (Nat.blt j 15) 0x142b73f3343351ad3333b9061f418a77235e3065e01f1ab47c402a5c9c15f4ca7d42b04036994c17324a827e5e40ad0ba7518059ddbf4321442010819b3062a9cc87a57e006f15e53e885ca73a0403a7066e019b000632030418a65f41e50018f53a506398193c73576b599d59bc51383335403698cc14786385600ba06181ff9489de1ae09d212e98e8166b0cb841804cb19f1c880260069b9b9d9ac1a647670679cfdc3c1ce50cd0bd09d0a4a06419ad4183d060ed8d40299494194ba62a04de42c0180d300325d4817ee25998032dd58137433c24c00197b42e666778118c14e94b1fd83fb212016fb42f325069c198de8c321d5201476008e01a3c00c9744043250c6017a5065d9985d3e5c8ea94a04db61725d2813b963d0c9754805db8294ef5fc0006981ae4d8d926f6a7060b40068fdae0dd4ed8a81a98182c0018e1230371062c8dbdcdcdadc85eac4a41a3e6b763b066a5cbdca4f9cfb403b72c012fe7d1911894e9b541a6f6b20ef00da61304d1b2375007542705ac880cb941804e661439721a055b10e5486817fb53784ba72a04032e550133932833b54ba72a04cfcdacbf00062b5bdde843fc1a346ad72d3d4e4e66f5656616e90e8164ed4da54e50868136c063f8036a554100888d8d5941a306a962d729066a4ee42c9bedbcd8ad50e986c1232063a40369d4415310e85fb 0x14710b8310805ccc4980272319540a0569c19fc01fa8ff93c90a0e8d4c81afa068a46c403fb59411a8260066995e4bb5ebd1ed7857941929062bcea0306b884d419ba543620b054e8006ac4197c4ef3a872f7771802e610410b84308043c56d4182772b773067c9bd50654c2810b841080404b04ea23a060a8aac6ad19001950dc11ab2af1b900fd019fb3a24e817b1a75727ec5e45b01b82a41ac062a8dfc1c1ca03a51886b42e10c6014fd2ada4d653a0404ab63b1ee735194a4c27824200fc024e44e037e062d1ae99a8a80006690fbcab8193506bac014c8481061061e8025484c162d73100a7524058b9a888bcf9c6a81971062c19989f1ad81a0de818b40b8064885ec18a27a65ee063e2e3b5d2812b3164ca7d65b043a403e95bf5f700ed62504035484c1061bc03e672c76a00a7424047ac7a92e425d50a0101ee51f419203e35f55ff0e524fd41ab0061cd7ddb8401d8c80117500dc63305ca54fc01d4c5c108ffc35a05d3d1cc8d900063f0efc53f16ab10d909993cc0061b97c9af019b57263fd5aa1718ec14418eb0018f9064880369c8c100d742604fb01aa700754360478c01d508c100da725040369084100a742605a8418ab062a53a47a47a819f7067bc196e0eb9538044b418ec4ea067f02cfa9fd92c10c95428046c9ea75a06e729d6810ff06399098077b0659018f03af))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x107f063b95069adab8b8ced4fc4381eb9606caca2ec1610688d3a0206bc4aa4bc1690fd06e41a75069b5c886ec1d819078571e97f8065c80062dc19e6066a0c91194c8c19aa063ed307e063b54069a886ad2e21604e706a9c1b2a068895e40261d0413b33ef1b80be7ac514e2e5fb56c13f1ed6fe5b041a71069a419201b7072b96e52b059b46f127657f358196db9c743a0478d0a81819c0c6508281068f00060a90f8f8c8f11a1cb01936081a2707b2a05320019a0060cc19ea060a50f4fa0b07606394c069882dc1f07c1e9418f3007654004182c27e00d6526041d478835b73d14823e03e13e27273e337567301ec95b95c15c8b81b3744a976c010e4197c1c1c818e1201a3e3e4063bc1ae2068b819f20097512041af97b676a0ba531804456b67f5f72bd2b44a60b85318044c4aa148297590e810018a6065dc182a4ee060810d0efc036589c106c062ec036484c1068dc2b01c47941c9de801d880010639ced8edcee1bf4ee51c199c1bdccc2e9c82010b8510805f86e1718ec1064e80065c819ba7f942d7bf064e40372e4814aa5a8009853104254c8601114f14b0ebcec5bd8ec9980999cb84bee71d4e8124fccc6588281662068940069c419be4277f37b9064cd294029d91c10a743180402a590c10cea4ea90b9ba1bc018f20b83218048fc4a0077a7327b4064b92807e94e1be03 (cond (Nat.blt j 18) 0x419757637654a80ab2621b12310019ef56636b06dbc8dc1a3567a128067881866066e1dd92e9680afdc881a2f2297602337b22320ac26100b84340405647f06742bd77213d7ee101b330698d2c05991b99f8186ab5ca94a051902d5086017320019ed1645bd67529eb52b829c32950e0126e270014fcd9129419eb60d7e776f433579401ba4224121066ec183f066c5dd718f58ac106dc5fa9f8819a60b9320805ebee7150e811c0254c8c1068e8254c420113d5b6a53d61b0425508601b9ca53a0499c00053214052e8014c408106d06c014ccce03d419af060cc19a5067b1edc197b276663452f475af267069b8191c94b099c4a7a506b0019bb4761f572c0a6069d51d40250c4811f06774660019b9530335475067983c819ac060c019a2067a4aa5bb019f906d8def1d81ed019782731f372a7787aa16223f069b43b6146010a31fc0edb818047e88a5cf0c4b80054312042950c6015a82d0d81a67741901832853d62b05464c82810b532180599d1b00066c418bc061901b2446e46d0688dc06490fe429d2a818f6741a730e80ad22145ad8bac93fb062a1ce03a858de88ff04e803b2e08100edb80053b95801e4300a9723041b9ccc34af3f55a111fac1a6076351d7e90018bc69be1da01e01d5cc82550c6014ad57fb85d64b041a3d69465c82810018b8066a419e7466255e83063f14 0x41b6f5a24e6062c01a3b26577c6b22fb008543105dcc3009764705a99aa01bb3067a1ed966ea060b01e018c1881b9af818284bf4e306b23f7ee4b56ba6e606a8c0069c81b7c0087530041ba30ba6ae5f85f26e84fe6e06a606eacc841938664060e01ab97e20ad0b6060d8057d068a538c406b981aee5455b72a7069f94894c8a25495ebc1a7c6bb4efc64d62b045fc1bad66a141aa90ac5fe62a5b05ae7aa0717bd90c42416672f700dfc1a2606b8c1aeb4803594d415b32a306ba1ae419eb061c418795b1067d42a44ecdbdad434fe7aba53d62b053a85ed7c81a772f300df019e9061dc19f3139061bda9d9f616e9ce815f01ae6e07ba67e060c01930015d41ab8181ae661a9418a3068b827670ff06d067a52e0187b012e01ae5318d93e429461d1dc8cc057306dbcde01a294b94b76a3765069d01ab606b90b2ec4667a31353139c19ef5ad061cc1901a2c067941bb8b53c62b051ac8237180254c401009531204285ea254f58ac1b8ed95a051c48b40067d95b4dc8312f067a4186d066fddf538569cb99ca41a3606ac08c1d9c47f57f30e17401d50dc126776c23800dc04b419e71a7063ad59cbf54fc6ac1af922000dbc1b66067cd2c15a88b5d913f81abb00d6325050f003590d417784bc5a2641bad12a067901868066e81a21063c01b7b7f42e172422d22e14031d5001068c827f1)) (cond (Nat.blt j 20) 0x17762b9062e0072136d46b5af0018fc53a354f00069c97a41be4063ed4bc036590c132b6621802590c010764318043b590e016b36ed33d06ba02f81b2806bd9bfdbd41c2400973200418721280687ea061c018341e612a06b8c3b018746603307f05fe66806198636d018f41a2d08186f06fd9fadba41ae65682005e2068b0c959b98f11dc506174d0666fe18eb81b253b85b4081bed06b940527068ac49446fb060c478c49c1ae0431650b043a18f0cb1fb17e99901862654310904da000b75ba0741ff0185ca980069a14881a2606fcd8d87a4186837f0629819f47e206fac4808b051c1bb02260ba3218049e81b635b767b3275f563f067f44fa8f5d0a81a3d542a058dd23334390019b4066c96d0dab2bf592810699405b606afccbc18e4069bd5068814ec1941b256f6681bed630441b606f46a2009832105394024c84810f8b9ca73a042e81afe00b853604c37f080096b4d8d6841a61016c13d819ea32c061e818a006eec1ab300fed630403f718412732fa632c65f64b0419ef5ed73f0875428058a8542c3a2753d61b0729f592c1b8ed75a041a3b26800187c56c06880b98c887cc06e326f37d56b001ba206abc1a324ec141b3006ee51e419ee7b66ee7018326f052b4fa51b901bb74b60680098421041ab27b34e61b26296276e9064d49eae7290e81120caed74a049881a33001a2b (cond (Nat.blt j 21) 0x10b006ce727b5d68176d0c952180400cb77300276600b38c43a12e07862962106da8ba018e36b56af2aa069d41a71066fc1b640c325c8601063b819ee73c5b906198aa8196a2ab063c019f0003438301a6b7ad97ba42a041a6667800506ad00369d14100306ac8df800c1b310042108c00c1c3700328b8000c7b00097940081aa400442c0649c00c18fe003069e40101a7600306ea40081bae018850950981bab064b58959318068f41a37b96c42b04306dbca0f95fc5f62bf069e01ab042f5f04b94019fa73a642a0418694caf405fe06aa81b3742306bec1ba8589541a34281a3a070d5888192a071ac1a64062b1b06cbc036a4d41067a41a6100983110455f85f22bb2ba069d01aac42b2a033b2bd0ec113eb8ca32a04dc8b061e03ae08201017e0ff54f81a3e06e8900cf068b844e237d062c818e615eb01b6300ff14f57dcf57707606e84037191c1341a2cb97c42b041a3106d915e9cd4182706ff01af4729219d49c9de41afc112fcdf418af37f060ec025c848163406cfddf818e042c062a0a23f13213a524319520a05cc41b3600fdc1aef5f6063f97b97a0ac41a6a06a890849d978bfb299241fec6409044133061b03ae0c201001bbb185068a81b55cc182006cf5cb95b8187a06f7f4132b8ca73a048e03097a56f4ab01a7d014c833304b6068a8186c06bec1b37374626 0x400c21c193e0032c1825003256d14e000c85b33f2003400081ab101606a0f10800c6116bdb15313509b8c6fdfe50d81aa3064e47a8f94cb9b9cf2b001406106306d94307f06a917a0880187a065e13a06adf981f400c18d327b005718e80141809e0010e007421604008d3c02d7698061351983072a8263562d06dd8bd018ef6e12b60e87ad068ac1b68062d4adc19772b8063f419fd00a7144d706bfdb3018169920074212041ca80689c18f1063e419275293243ab6b90b66796e376527506a842d1af4a982e9d4a01063a020e55e31018703ba069e00601aa7063adcb42e9cca010111d4e5d0681)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2782]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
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
