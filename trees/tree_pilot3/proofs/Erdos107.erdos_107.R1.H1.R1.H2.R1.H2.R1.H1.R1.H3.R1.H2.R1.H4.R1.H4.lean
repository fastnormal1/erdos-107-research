import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,false),(2749,false)],[(1436,false)],[(1930,false)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002f7b7148241002efb7108241002e7b70c8241004cffa884241004c7f2884241004bfb2884241004b772884241004af2e884241004a6a5c842410049ea588424100497f94842410048ff148424100487b1484241003ff71484241003f72d484241003ee99484241003e7f9084241003dfb1084241003d72d084241003cfe9084241003c7a9084241003bf29084241003b6a5084241003ae99084241003a7150842410039d9508424100397f8c842410038fe8c8424100387a8c84241002ff28c84241002f6a4c84241002ee98c84241002e714c84241002de94c84241002d594c84241002cf90c84241002c710c84241002be90c84241002b550c84241002b83f72e601002b0372ea601002a83f72e201002a0372ea20100298372e620100290372e1e0100300fedc10400a007f00edcb404007d00edba504007c00dcba404007900edb8504006600a98750403403aa194100b00ca8650403802a6194100900ca7650401c02e9d94100b00b876104024400a87650401c00003fc100a87630401130098765040000000f05000987630406803b2554101800cb95704058032a55c1005500326144100300a985504024400987550401c000007c100987530402c0325950100000033c1008765104018032550c100400c953704000000ef0403254cc10000002fc10042101040000009f04000023c1 0x10099cc85d42c10099485d502810098d085942c100984c85942c1008fc85950281008f4c85502c1008ed0854c2c1008d86f7fb725641008e7fb6e5641006e7b72a5641008d7b6ea56410089ffb61d641008947b3b2a1d6410088c7fbea61d641008847f3aa61d641007fc7eb6a61d641007f47e32a61d641007ec7daea61d641006ffb69d9641006f7b29d9641006ef2e9d9641006fb2e5d9641006f2ea5d9641006efb61d9641006e72e1d9641006dc6cb6a1d9641006d46c32a1d9641006cc6baea1d9641006c4783e61d9641006bc6fb661d9641006b46f3261d9641006ac6eae61d9641005affb7292410069c6daa61d92410059ffb71524100597b7295241006f3fb255241006e8587b7255241006f7b6e55241006bc6aaa61d5241005daa6195241004e7fb728e41005d4692a61d8e41004d7fb714e4100694682a61d4e41005bc5fa61d94e41004bfb7290e41005eaa61d0e41004afb7150e41004a7fb728a410049ffb714a41005fbfb254a41005d45c2a61d4a41004fc5ba61d94a41003ffb7290a41003f7b7150a41005d3b2550a410058ea6150a41003dfb728ca41004c2a618ca41003cfb714ca41004eea614ca41005844f2a61d4641003b7fb714241004f44e2a61d42410049c4da61d942410039fb729024100397b71502410038fb728c24100387b714c241002ffb7288241) (cond (Nat.blt j 3) 0x100dffb6ff16c100cf61dbb16c100def6dfa96c100ce61db716c100dae1f72968100da61f6e568100d9e1f71968100d961f6d968100cf6e5f296c100ceee5f196c100cfccea61f196c100cf61ee5968100c9cc8a1daa56c100ce4cd261e996c100cfb257e92c100d876ebb12c100b87717b12c100cf76e7a92c100af7717a92c100cd3257a92c100ae7727952c100bc21ea5928100bccc8a1da552c100acf71ba8ec100cab257a8ec100bd7217a8ec100ab772794ec100aaf72b90ec100aa771790ec100c8255328ec100bfa57290e8100bc261e94ec100bba61e90ec100ae21ea58e8100ada1ea50e8100ad21e990e8100adcb9a1da54ec100b921d254ec100b8a1e550e8100bb3257a8ac100baa55328ac100ba254f28ac100b9a57190a8100b925718ca8100ada61e90ac100ad261e8cac1009fa1ea58a81009f21ea50a81009ea1ea4ca81009f4ab21da54ac1009e219254ac1009da18e54ac100a9a1e594a8100a921e590a8100a8a1e550a8100a821e58ca81009fa1e54ca81009f261e886c10099a1e988681009a49e21da546c1009da1e54868100a8e486902c100a85486902c1009fcc86902c1009f64868c2c1009ed0868c2c1009aa61e882c1009dc8690c281009d5c86542c1009cd886542c1009c5086542c1009bcc86542c1009b48654c281009ac8650c281008ea1e548281 0x11631e33bb40e0d85438045fb63fa96810fd87380400692b5129cb7ea6b0403b2e141cb8ea6b04032e1dc100b8654043721d2010b8543804af29950c641a654329041d0c4201074321806994c424137f0b85318044d002393b56c3ef2e9952410bc3ba0626c2e03d83fb2e201cb9ea6b0403bd3e57d34170f7602dc3fb262010780dc972804cbc03b729c1eda6549042840372618100a654304ad571a317ffea542904ce02dd486010b91c36e1c60100b8712043721c6010fdb718041c76ffb22810068469cbe44f400e8220209bb73faa6812bfa9952413fb062007e4e84df43f72a2012c032ea441000007f04d000005f049ac387b29952410a007e0fdc98804994025950c13f36ba9950241ea65429046e85b82e1c8601007d87a050b8003fb2a2010feca980489c7cc00000fc100fe7b6ff2ac100fdfb6fea6c100fd76fb2a68100fcfb6fe62c100fc76fb2628100fbfb6fe9ac100eb61ff29a8100eab65fb1ac100daf727a9ac100f9f6e7a9ac100f976dfa9ac100e8b25fa9ac100e8761fa9ac100dff21fa9ac100cff73b29a8100eef6fb29a8100de61fb29a8100ddce9a61f69ac100ed8dd61f72da8100dce1f729a8100dc61f6e9a8100dbe1f725a8100db61f6e5a8100dae1f6a5a8100da2e5f29ac100d9ee1f29ac100d94dd261f29ac100d8cdca61ee9ac100df3b27f96c1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x7b29482413f226a00c53250403150941ba6c52b06ea714ec1ba9c54b0436e9920100dba64048bc8b49f49ec2b01d908601643a52b06d9314ac10db64380400ef0e30dca988051b4032ea4c1003a42f43851d51bccac6842c43885842b02e8b13300dca640491220ac0dc974804ee5a1ff1fd1d9eca542904da92cc29037294e016c29c189d06c06300ca325041f4ec01aa5d2886c13350d87418040608acfac69401783220b80bc0c2f49d974cfa87d800bf0b30b00b71770b82b543107e1394371331370a2321465402ee997a92c12c2ec9d0c542e5c86013e700a4325046e880873218065ce90ac10dc97380725f90ac197ca42a04ee772bf92c100bdc5b42b7a9950e410754328042bcc3fb271a65e43b041d94ca01002c02902842a05a02a44a01ccbc90d90f03a81d0e88447d0fea965429042a8361c8601145c8790ee004330ad0a107e0a51650a61250700e707137f2efec965490403b259410690a91e31e13330ccbc5bc1d5086013b40109d1c400000bc132416042e0a807c0790a00a112006b0e206c37a0660a61ee3a807200b7654046fd0850bc1b01b43b41b920691f1dcfea6a043fa98e01ec65429044b837194e0100a653106df719681443fb2de011d918bcadd328ec10db8748043f6dd201dbfea8a0401563b501188544692e37196810db873804043f00985430403a94d41 0x168d0f93a81f20fed84806e9b152c10da64280436990e0187da64a04ce421d0860174a962a05d254ca8132675b0600aa06284da63a051dc1810d948681063084310804056407417d3a034e53817137a2303623a44f03760dba7380402a5cc810745018d60623f62b22e62b43205ffb250a415060fed878047887e828984384726a1f698e8171ce548681087310804053c06c17516922837c4e8409e1d2e0441fcac0bf81d8c86016f2ea5524123a2ac2fa0a12b22b006c30aa8be035d886013750feda880403b698c133558807c0dba6380699314ac1a64c53b069b250e814630764318050e548681014c01805a44f47f0dc12f11062cba9659049fcbb43a988601cba953904ac7fb14ca4136a0771610dca8380402a60c8128ef81b2e9b14ec1439fec5209043698c601d8ea63a060e548681316520a04360c420101213b12f1ee3624aecba9529049ef2ea5424106bfeca959044d0372992010dca6380763b29a81d7eca6a0402a5900100a96300436190e010fed748058ca542c1643952b05d3618e8107432080400929004f11272f37c4a8032a60010fd009765104cbcc943a1a2ff1bb2edeca9659051e9389398032e9cc1eca950907b2a55241eca952907b2a54e4100dba840436e9ca01ecba9590479802a5c8810fecb68042e8a80bf83e036e1c2010e407c2332632672ab26f2212a1) (cond (Nat.blt j 7) 0x43c92f4c08742080429d7fcef8ec0029908810a9642805ce990a810dba42805906542c10720730874328041d00250c94116507532a641a0436e8ca01017990995c87cc82b23e43f81200760f80b80e7341f9d2a4ca8174a632a0593a23a606931d298868143a621a0418ce743a92b04f403b11493017803c10815b07b56d192ac3be26207362ea714ac11233f53f106f0700a62bf0b32fb0f90f10b10e00bf69b00a521204371d06011246c36e8860107cbac532a0580a1381c9c00a742104f7c36e90e0141a920a050e948681fec92090421d0c601743c92b05d2a58e810843218042f6136e8e8141a320a06e8f14ac1016b86ecf909e8eb0fb94e8f801b01b42b81c41d4ab83802802bc288bb21f6e92812ab17eba4c52b0590a542c10b707a2e507b06f5cc69082816005a90b93e95351b657dfec5429043b0ef89d0e98ee819819d8641bcaa02e81e81f02a12e02840314c90106a749521a04015084c10053213042a5086010630cb84a845d090af076430804af0d06638f4005a126d1ae37f3e152d3b37c2cc1cc2850d421d04201416520a04029904810a964180436e90601649520a06e9314ec100a74310421d0c2010087434050e5482816aeb250e8131a640a0436e8c601015c82886acec93f85fc2d95988f81ccea0dc0e902b02b8cb836e9d20100a974204288188190eb1942443c 0x44ccf99c65482810d871080406372702643234775e31373ad13816912946d4354691711733f31e03a73f50ff12b3bb0f8183f8cdcdcd1cc4805dc5e05e85eceacea4fe4fdc3f45fa58f14ac13aedaec96a044d036988601a63c52b045d43f8063216226b23f2fe4725be13346843046416c16e3ee0f93320e216412412613217d1346260ab1760e100eca6204d4691ba3a13b53a33ef1263f11741783a53f30cda420fe1760a917306f1a636f32f22213d008f4bf11c16f03dccc04c03fcda84803f1580062f13f23c2fb46f5bb13016112146542d46116916b3eb1b837f3ed0ed0eecba951904ee04b8361cc2010d8731805ce544281739520a0401d8c40173a621a07fb144241120a63c51b045a03c4062523e23243b2f14234655b14370b50b617023a4610ee43300dca76043acc904d83d83e17f03942d8af834f84e63fa0bd16b0bb649532a04c8406221324625ae5f607b2ee22f4202a40b5134fec965904a94594acc3a0c850cc4ec3cc4884843e41e4032948c116206152c00e542504becf0732fd0740a62aeb150e8107000a73210465a13bf07643280590e542c13b5060061bac932a040394c941321005d0290c860133112300b8888cfd10d96890a02d03dd388291087dba3a040298c8013e417073a942a0473b306973a421a041a42d805f143157d1fe1342bd3ef4230af1230e3))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x47f839d1d83a0036d2ae47f4e162d1a24b74b31bb1bd43d16842122a3233a100ca543069b150a812878c4c8029508810e30b30a91250a143800543250428c28801ab53e3a8dc5fe3b055bc194c86015e643e5f8da9e32b0402a484810654328042f1486eb150a81019d4ab8a892acd851cd2d588529c4944984f0dd469c59c5a52c44f92e43fb662014f806300edc9104e4ab2f72fb32d125494ac553500dc53505598194c820112a46756d1281b8964c32b04db8066f17f4af5fb33b27c46d2f11224a54a112d12e0ff1201a116116f523195fc5a04c83a821c3ccdb43c43c0066e27b33a4ae5fa13536e1a016052213d3a8132431520b045aa5b150e810a9631804066a4aa5f63362774682ec1621ad0fd1ae13136a47c12817c13c16a1ac0c1f01f41f81fc1d659314ec10f006c06e5ed072019a05e89d52a17d04e94d10da59314ac13650a20fe019985d89fc9cccc92997c859d1f11911e06806890885e04e04e86c49ec7bcfa8213b2c6a5016e37c16a6006652723314a55f11653bb16617713747b46347717f1a14211ee3b542312d1393e912612c3654a112e66ad76ec5b0761bb16c1da9ec5b045b036a5920100d874204df831a73b816916c2314225b80da932804688026b32a47e5ea13f5a63fe1a20da942804016c26947232843a47c5e846e0dba7180402a5c48113a56a 0x106e33a63e4e84f006f27836427907206a07097ba42a07fb1082413ec008a08a41c15c5132037d5256a13273e72ee3a96a75210682f76b56bb3a73a33790dc98380403b7284156700a983504180bfcd90036e1c0114d84efea5950241965ca4b052fd39c037291415a826e5ec26f6c02214fd6792ff3bf2e63a167f6ad0650db953804426c26d06bfeca42906e57292c10199d986e7294e810db93280401fa061562075420805be09d803150d4126c00c543705bcd3cd9bcbd4ed4af0ddd9d5ab5a8c9d96dcefceed2cd89d887fb1042410ba72180498002a5c9c13f83498401cc858123f1a74b72652690b9532806e714ca8100965330699710ec12b100b965406e57106c133d009531004ca036e4c6010db921806e7290e814675a70079c7a0f42450bb1391980b98e98ab4da1998ad8afd9e899c8d86362338332232314a003fb294123797ca52a04afd690c88e8119a59690ac107652180401e3292ec3fb6a6012e03a02ae32e7d2f98e8a9cd89980029951414bbfeca64904032994c12edfec65490436e5ce012f5b97c42b04365c860101aa8b8c000013c11f42b61bb52d4e94e54bf3756a12be4a76351724bb17d1aa17017b1e31671e5168465540195088106542180509dce550a810b922f0e8721804c9cc94cb4cfcceca1403b1514157452e5be4763e4ba6c42b0402988481) (cond (Nat.blt j 11) 0x14287265f23765f000dc87204fedf71dfc3e003295181965c54b06997152c143c43a43443007d3ea07f0be37d3e672e0db865804036e1c8173a43c3be0a30e60db97480456dc87c543a06e7150e810620a50b50095322041d9a75a9019c18c1901a01948c41988c8077907e5796f537b43b3623fd6fb76300cb533069950c2411a56d4ca810aa0b10095212054bd9fc86036e50a010095422040434374335006543505dc41d95c5bb4ce8fd5bcc1e40194c9413350943218059e57aee5314ec10db94180402550481a65410905952886c11bf6621b960026c36436b00c65430509019419d0a8ce82f55a1b90cc4fb1ba837150e017613714e8132906e1a9009a5d942c15842a0d9d09ccd4ed4399595b84cb8fa5b9d6c5becba01c81d50c2010754318058009543004b996a6542090595290ac1ca6542904d98019509412ba5ea1ab004320104eecec4dfd99d4d9ec53a05a5e670364c82013f937b0600db94380428b2e550a4119952882c1feca209045b94ca2b0451ed0701ee319420a0405346b03363f62fd3b86b612e5728ac1b93ca2b047a41b07a85014c5ab4cccfccbe8ed5acdb858a57ee5ce886c11e8431a20b04c655028106a068008c41e0ac15e5a0b7543804ac14b1aa0cb8fb8bd4e89cb14a01bcbf0df02b41c14a9af182ad5c3714ca0187dc53a04606fa65ca4b0729950241 0x1653ca2b05235038f01fa4bfc5992f4ff44fd7e599c03214cc17fa0772af365510b10ebfb29964147b484b02e54c2013dfbd2d82e594a010b9653805de9c8019fe994ca41765653a42b0594e882c10b9521807b27e9ac10bb4270db853804df6e1728ac166b0d8521804ecf63b196813b00b9543805490db5c99bf94a3b1be92c100bb8fb18e18d9e80fbc3ac3fd8c16a9cd8ec96a04d983ad4a43bc06320ff3ed001909f1f9c4c979dd8cfa52a4ec11adda58cdddddf430ec4d1fdf6e33640949cd8cfb0da03b9bf400631317765e67623e84a83af46a76827b0db983805147d75b84d881a403294d8100ca65504389f8c3a036e612015be1253b23b4668365641c8e9595298ec14e3eda5439043b41a003194c4100dca5604037299810dc6328043715060107352b7250710726e53a00d841080435d4860174dc53a061254868100d765404ad0290ac1ab002b93b76234773a7621673feca549040329944100ca5450403294cc100c6533052d836194e0100d873404361cca012a656b06f0d8321804cb660e90ac16e1003d56a9c98eb11b0dcd0b9cb17d9ce91883c836e5ca016a53264e94f96b3081c42c0ca9afc02ac0f35a40eb3aa46a3783f81295a872437142c72a7384bc0d95438045bc5c367b29681973a20b048f01bc1cc02a72a87a40ef37f5a00e73a64663743f43755a472036d)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x17f20b100ca6450454f9742e5e73d3be5b15b376b77b0a93e26f130bedbd44d7eca5a0763b2968133833d3f636042242400d886a5aa94811806898f9ee909d389f81030ab96ca4b05fb50bc2b13d42d5ce4ee96bdddcef836e5c6011036e552015737311255b5971a20b047dc033d1a44fb7d559fa4b6397b543b4224bd7bb4f10b17353b61075a97630bd0b03fc3fe6b50d8740804e865d2882c12a6121125006855e081036e596016357b14374f73fe4b97b777f77b5abb96ca3b040337145f98cdebd0d53d4ff12dded5a859fdaa5fa72e595241a96543904eb50d84c92acea4ec99dd7c4b98eb95c5d9c4cc4e01a44d828d4d6a594ca417a6500332333545e93c50c50850a98b5f94ec9185707c2844a74a31316f16b96a916f965a43b045bcea16c94f294a8100cbccc05dd0b99e93b98a90f944ae1d0c59c91882b9ff0ff802a551c16777e13a73ac76312c5eb1371694262e03a856b131fea4209044b13d018837258a0186b942a043618860172501fe0ca85c50a13a18910e059108d199f30fe01cc03294c8100a653704c4a66aa6be3a74e238f7a872e007521004fdd242b3a76a7565563465439feca32904488cd0ed4ebcadd6b94a99f83b053b75360db854804f9195328ec148f95376a762514fbb1be8ec100c893810805899a99d14814d8dd8dfddd1ce1cc01d4c86015396b5 0x4fe58aa5e90ca815af7b31e23f700e4325058b1690e007c1a847a1c4f91a30776a50608529d59d1b94a41827523129537061bc18351ac511a0fb54ca3b04595b542a0402550841170009432405ddc73e91005cf1eb4a24f4282854d158918c4a9a81ff11a549018220725321a70a64726e407c07d4fe124146eee7194a817a92ee0851317e9180541c07a55812804ca1f6e52811322f2133001b879d9f1fe11f94f9195481ff84a18d9e9ae5328ec113e12812902e728ca81b9c632a05ef15b801e26777f34795394604fb0690db98280402a609417f76e173b7275fd654a32b046bcfd6e7290a815fd006f59c9fb91d14d10ed3d9fd019095241794644e66b666e1b51704f00ea1ba670078061c0032a4c816bd3e900954340402550c815a3136144e831791a90f61737ad12f739421a044e8c9801a913c7e3009732104ef0036f1b666b7e746d52d4344ef7ed7424fd17257f6b71296671ae4bf1694e91b313513b1340021b50cf9d6a806c6d19a5f951ad4ad0c93b5fadad5fe5d958a438458939c036c1cbf5a5941b36641ab46a52a4384b81e96687e46b66b46ba6ee7223eb6f216e77e3e96f812a12b360d9eca6a04d81dc4036195010640ae0d8541804ff0f882c03f10a1033f73f42a2ff363963ba2b05d3658e8100bdd440e0681ad6627be46452442b4e67e41a64346ae6b46e8) (cond (Nat.blt j 15) 0x1441877529061d5b8dbec194eec83bd379625112e8ebd89ccdd28b2e58ca4172256e0660ed8748040063981993cd6c9c9818723e739b81cb818746fa16a6a23f83b87b26b60a9632804346e57f56b765b96c53b0404f05af723061bcf91a94edd99d8dc183b4260018434ef5ae722061b8ea5ca0c12610c86410619596217004f90d6b80763149980793dc00001bc14eb73506197f29952411e01e11aa4b14f66a846953e7fe4656280018bb69b4e83ed7237216fb5a76b900ba9550402ea54c1ba953290418660dc984804186300cba5505ac17c9ba8ed8edcdf4ea0df04e85998b1d0e54ac1843952b056d19c0c43d0d8743804e6236335b15e95f36713bf37b3a200d7653046fc5432905fe7150c424156414fdc1d8c4201198e54868111f8803579cdf0fc4d817fd794de19b4df49ecfd1f85eed587b5bf16c164db52a043b590e01008060f496e156352d0ed84380403b714c17276f52390065724b36e6060cbf2ea56416e74e50ed87380518fb7f2e2816bd00267a00ec47e12bc183d6f96ad6a956f060a47c11d91f53f48b81fc19419148c41a50c5bc7cd0950b87d1f8d3a4ff07dd6d423fd3fe1ef1f57bb1a7573007ddbe15b92b83ca654390508c2c50b9fddffd09478403ad0611f56aa060992b15b11cd4b81f155836e60601060ac18395271f11214fd15ccddadc8cffa62908681 (cond (Nat.blt j 16) 0x403b5950196dba3a043b550e016e9536062f54e000620e60636ce488d4187c196a93b8196900cb967072d950a416260c3b61c6016ef23d6a713500184b78e281e038907d7fa65429053a44e72e7e9ac122f061d9ff05b3b63e9ac1edfca8a042f04945f44985f0884183e0026018650022078000c1cd79400819300040639c010300db9840400d79802c2d55c40449154a404127ad00f1ca88038652f00e062e003818802a6114100c06123800b5fa00a72f0097340087750077a00067a90050638801018e700353200306700253b018431642812c14b9d85cdd7b51b018ad00ca97005088c4213e74fa57a1246206bc27c6a0132ea50a414630096421041866465001f10b5507d4ac4685e93ff57524a52a73d062a4ff583f13d8ed3b90a519cf917f4fb19ccff8485aecf941b18e4f8dbe55f41e03b298e0107806306763463a942a05aed188fac4060bc20720702c1829464001e993714a8106f0609d6b40077428401e129d18d790fe83b298a0100a6421055b8032a59c10dc964805485cd018a03f43cfa066324e542043e3bb5f437307071bb9cf018a26f27bc7a233636933c43a920a050f2e4b142c1edfcb6a05936e4a8106700706f47e43a5bb6eb56f4fc72f061ec1adcc54bd2a0972906d00306d600081b07d80115e800c18ab002062b80063a41a4a4f63fb73172b7295b56e7 0x10030920037818ed004180641dc032e5141004b43881c42b1c69eb7b7f262815356f872c063a99f001420028c1bc1c829c1fc1d84a81c01f990a907a0e207712762862c62a66806580ad1fe8183606099fd0a92e5728ec110ae59ac0254c8015ec2be105a14b000a60bf07306f07c0a41276bb1189589d995fc4aead97292c16e6668fa65439057a400684c28d2381b01c01ac1f41f94b4189bc9bc1c91cabf290824100b95410418a22b54f52b312b6e85261b20649004b00780b71210b906534280e0723c1f81f41e41ec03f728c1516e979818d56200f87218043f03b590a016ec6ea6fc6b2063832e90824100ba421065b6e928165dca4a04d403b594e0164dba3a045d4df46a018fa002063230003068062e800819018bb00306d52100206c2ab001b9a581c418c1a43c82a819c1bd212b4fa5b6065d4e3d8d036d94e0100db652053e402994d4138d0a96f57f7061d402e8c94124186eedfca9a0569fb7f29a810ed965805536e8a81)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436, v2749]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 5 9 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
