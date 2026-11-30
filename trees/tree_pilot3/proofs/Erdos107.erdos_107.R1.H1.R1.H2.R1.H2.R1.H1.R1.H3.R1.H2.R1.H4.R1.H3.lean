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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,false),(2749,false)],[(1436,false)],[(1930,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001c819508201004902a1c420100500fedc504013700fdcb404013513400edcb404013200edba704013000edba504012f00dcba604012d00dcba404012b00dcba204012900dcb9604068036ea54101800dba9104058032ea441004840372e181003fc0372e08101600da9840400e400da8740400e200da8720400e000ba8740400be00ba8720400bc00ba870040201c8025d9441006072005000007f04014000013c1003000003f0400a20b100a98730400a00af00a98710404402a6184101100a976104007d00d876504007b00d876104007900b876504007700b876304007500b876104007300a876104007106e009876504006f06c00987630400b000dcb5604007a00fc95504007800ec95504007600ec95304007400cb957040141c80326144100300a9851040066700261d54100191a0098753040062008765104006500a874404006300a8742040480261d141001880325514100180032550c101b00a8732040280261cd4101a00c95350406003254cc101300a8722040000001f040261c94100000003c10087627040380325494100c00c952304000000cf04021d48c100400a871204000000ff0402a1c0810000003bc100c9503040400148414100e0052103040300148404100a004210504020010840c100600421010401000c841410000002fc10032103040000009f04000023c1 0x1009cb25884241009c078261884241009bbf9484241009b3f1484241009abb1484241009a3714842410099b2d484241009908cf25484241009888a61d48424100983f9084241008fbf1084241008f3b1084241008eb2d084241008e325084241008da61084241008d3d5084241008cb95084241008c315084241008bbf8c84241008b3f0c84241008abb0c84241008a32cc842410089ba4c842410089324c842410088a60c84241008825cc84241007fa18c84241007f3d4c84241007eb94c84241007e314c84241007dbd0c84241007d390c84241007cb10c84241007c150c84241007c43f72ea01007bc3f72e201007b4372e6201007ac3f72de01007a4372e9e010079c372e1e01006b83f6a1e01006b03b6a1e01006a8372a1e01006a036ea1e010069832ea1e01006ec372e9a01006e4372e1a01006dc372e9201006d4372e1201006cc372dd201005e836a1d201006bc372d9201006b4372e8e01006ac372e0e01006a4372dce01005c036a1ce01005b82ea1ce010068c372d0e01005a82a1d0e01005fc372e0a01005f4372dca010059036a1ca01005882a1d0a01005802a1cca01002a81950ca01005cc372dc601004e836a1c601004e02a1d0601004d82a1cc601002801950c601004c82a1c8601001f019508601004b836a1c201004b02a1d0201004a82a1cc201001d01950c201) (cond (Nat.blt j 3) 0x100e9bb6d50e4100dc7f2550e4100dbfb2550e4100ad2ea550e41009affb714a4100df3fb6d4a4100d9ffb254a4100d94997b7254a4100ddbb6e54a4100aa32ea54a4100aa8cc0cb661d94a4100dc3b6e50a4100cb0ca661d90a41008e7b7150a4100cdff2550a4100cd7b2550a4100cacc8661d50a4100c88bfe61d8ca41008bfb714ca4100d83b6d4ca4100caff254ca4100ca7b254ca4100bd661d0ca4100a9a6190ca4100c8f2550ca4100887fb71464100bfffb25464100bf47f7b725464100cbbb6e5464100990ba8b9e61d9464100ba0b9661d8c64100bd72550c641007cfb70c8641007c7fb71424100c8bfb6d424100bb7fb25424100bac7afb725424100bf3b6e54241008c8ae0ad661d9424100be3b6e502410078fb715024100b87f255024100affb255024100892ea550241006efb714c24100bb3b6d4c24100adff254c24100ad7b254c241006cfb710c24100ac72550c24100b8bb6e48241007d32ea48241006afb714824100af3b6d4824100a9ff254824100a97b2548241009ec9c661d4824100687b7108241009b661d08241009f725508241009ef254c8241005e7b7144241006faea544241009d725504241007d2618c424100a8bfb08424100a805bfb7084241009fbf2484241009f3b2484241009eb2e484241009e08d661c84241009db2d884241009d2e9884241 0x403e5326540a0403e3316540a0403e14a9216540a0400fe426530a0400fc416530a0400fa4a3216530a0404a1216430a040130436520a04012e416520a04012c316520a04012a479216520a040477321540b040475421530b0403a9475fedba99040460360fedc959040471fedb9590400a5fecb9590403a146dedba95904037fecba959040469fedb659040334edca659040465edba659040374fec965904037232eedc965904037043fedb965904036e073fcb965904036c071ecb965904036aeda965904036afed8659040368fec8659040366320edc8659040364431edb8659040362ecb8659040360eda865904033eeca865904033ccba865904033f427edb765904033decb765904033beda7659040339cba765904033736ffe9765904033536dec9765904033336b472e5d964100cc4edfb21d964100cbced72e1d964100cb4eccec3e61d964100cacec4ebba61d964100ca4ebceb3661d964100c9ceb4eab261d96410032ec00236600222000c88ea0e96e61d964100fa3fb6e524100be8f9bb6ea524100ac7fb71524100f8bfb6d524100eb7fb25524100eacaafb725524100ef3b6e5524100bbb2ea5524100ee3fb6e4e4100edbb6e18e4100ed3fb6d4e4100dfffb254e4100df49f7b7254e4100ebbb6e54e4100b90da8d9e61d94e4100da0d9661d90e41009d7b7150e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6d714ca81007a50ee5ca81015f21ce58ac1015f55ea1da54ac1015e21d254ac1014a619254ac1015d21ce54ac10149618e54ac1015cd5c21da50ac1015ba1ce50ac1013fe18e50ac1015b55aa1da4cac1013ee1924cac10159a1e590a81015921e550a81013d61a550a81015821e58ca81013c61a58ca81014f21e54ca81013b61a54ca81006cee53146c1006c6e57086c1006bad53086c101592553086c1006aee4f086c10158254f086c1014bd4b21da546c1012f6192546c1014a21ce546c1012e618e546c1012de18e506c10149548a1da486c1014821ce486c1012c618e486c1013f21e58c681013ea1e54c681013e21e50c681013da1e588681013d21e548681013ca1e508681013c21e4c8681007890d948681014bd886d42c1014b4869d8281014ac86a54281013a539a1da542c1013921d2542c1011d6192542c1011ce18e542c1012fa1ca542c1011be18a542c1012ea1c6542c1013ee086542c1013e5c86542c1013dd886542c1013d5086542c1013ccc86542c1013c6086502c1012bd2b21da482c1012aa1e550281012a21e548281013a58860c2c10139c86150281013948610c2810128dda14828101385085d42c1012fcc85d42c1012f485d90281012ec85d50281012e485d8c281012dc85d0c281006f90c9942c1006f10c5942c1006e92c5085942c1006e12bcc85942c1 0x406e8c9eba5a04062aa96dc5b04062aa86dc5b04062da76dc5b04062b6b1876dc5b040624a86db5b040627a76db5b0406256ab876db5b040623a76d95b04062176db95a0405ff76da85a0405f8a86b95b0405fba76b95b0405f967f876b95b0406acc95fe4b0406bdedbfc4b0406a8c95fc4b0406b9edbf54b0402edcb9f54b0406b5db9ec4b0406a0c95ec4b04057edc9e54b0406afdb9e54b0402e3cb9e54b0406abdb8e54b0406a9db6e54b0406a7dbe974a0406a6a7dcb4a0402b9b95cb4b0402b7b96c54b04063d876b94b0405b1a96b54b040639636876954b040666c95fe3b040677edbfc3b040675edbf53b0402a9cb9f53b04063ec95f43b04066fdb9ec3b04063ac95ec3b040638c95e93b040536dc9e53b040667db9e53b04027bcb9e53b040663db8e53b04052edc5e43b04062cc95e43b04063e86dcb3a040271b96cb3b04026fb95cb3b040624954c93b04026bb96c53b040269b94c53b040267b96c43b040265b95c43b040261a95c43b04023184b973a0405e75e4876953b0405e2874953b040573864953b0405e15be876943b0405bc879643a0405ba879543a04056b869543a0405b9768543a0405f9db5ec2b0404e4dcae52b0405f5db6e52b040229b96c52b040227b94c52b040225b93c52b040223b96c42b040221b95c42b0401ffb96c32b0401fdb95c32b0401fa) (cond (Nat.blt j 7) 0x4ee989494e746d2e62b82ac0db710806df2886815731ec00fcdbd0fd46ed891237d3756ee0fec9880592a54e810ba642804cb0e0b842180455785264662ab00dca95041d0c42015fc33f3b10b8631804e3aa4005fc36d6e65f47631fd0b742180612a54a810ba84380610e54ac1074321804c90e3a43a6283fb2de011edf2a12813a801b9002a194c16bd5eb5f300b864406e329928137e368117bf6ffb2a813a300ef99dd78d6fd13b64af4353fd36c0fdb87804decf33f06b6281f3261aa54a8186a953a042e1886010b8632804abcbdc0258c9410b7321806df258e8100ed483e61ccdc2a550e010621283f317a42b0ba8638042ea192011ea17c0763218041d90ca015ad00ebc3f7262014251be33c47f5ad6670fdba78043f6e8a0137abac962a0429d886012a001aaf6ebfa6c101dd7b6ff26c101a9ddcf6ebb26c100df5dc7b6fe62c100defb6be62c100def73fa628100df7b7f2628100defaff2628100de76ff2628100ddeebf2628100debb7ee628100dbdd876eba62c100db72eba62c100dbdcf76fb2628100db76bb2628100daeebb2628101ce2a372da8101cda9f72da8101bc61f6e5a8101cc7b6ff96c101bf3b27f96c101beb727f96c101a9f723f96c1018eb25bf96c1018fe9dbf96c101c97b6ff16c101bc3b27f16c101c876e7b16c101bff6dbb16c1018c361bb16c1 0x402e5c881159dc480fd02f82ea10a010690a95428076a3952c1628011c05e0e6cd90d81bccd2b2a7b942a058986b4046e6bf797210c05d1a31942a1be2b06730df36262587b942a046ac076946846c73d6b171517242e63b2e54a4127d0da732804036ea0c17266744290feca7805a8cfe002ea18c142366c87b964a07b2e54e412296b65b60da72180599fb2e542412ad281e990e54ac1a7c643a041b1e85af0bcd780032a194107b667a64c52b0436990e01da6fe5b076bfb1a815b7c64e52b0406293301e0a7b932a0404347364380631c53802ea54c1468ecb9549043fb2ea01011cc36a192010da8638059dda8c6889d07f845354e11b23a6457d43270010b51c19d9a89c63e3af281ec1f071a12731fd0d4d13806c4e9505f40764218049b801f11f50764318041ed89c1e8989ee15855ed0c5482c12b507631080407a15244ae4746ba6b86a217b250c2412641f207637c5ff0a95328046d4042442663542d6ff4c477e5214ab4353686b75fb250824163286a942a04f981a4190f8019800d8c8e8d981a805d61aa5528120500ffd1890858c0e85be8e0655264b243e1a136906532180515e162da86c32b04f84191f43606100ff13c4ff98b5bdcb2948d0ec0194c001382e18c2016293b83be79c00fe4fed8a8dedbd1888873f0b76438042e190e013bf3b53b76d306f6403fa5541))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x59dc04f712632f29655ba82910013d94e5fcdbf5c9c69803fb2d010feb8780448ddf55ec1ec18722e413054186a1686fd0e950510cd83a818765a7ec9320904194c8201013c448063c907e032e18ca41b86c53b06e1bb0ec131b89ac03a4a5f4068437013b0372192010600650db7408056ecec00c86e53b0721bb0ec1ec863290456b96a90e25ed430061c86e32b06e1b0cac16a30db8648048e45ac05250e51325752a80138436e9d201060d818386e76f11700fc1347bd6e90ef060902a18c6010a863280402a18c8174a863a04fe836e98e010db7438043d72e990a4100a8646042a1086012d1cc80a8643804c63f6390790f0b84c52b06df2592810dc84380436e10e017c4eb21394ac1177630032e190a41ec864290596c04ad26df21928118b8148c00a9521804d997842f8ff004a906046b77c0b83e52cc5c1e4d477216992e8797b6a552413ec00dc984058e02842a1886010f40dc863806e1b10ac11323c3e1112cc86e42b046cd8c003be105401c91c0354ba109018280dba7280404a07bc3bc0a76428042dd90a01301b91b03fb2e2010b951dc10ccc358d11950fc2a190a010ab3f46396375a3b86c54b04f344a436e9ce010ee7f873a842a049a436dcca0106eb7c863a0436e18e01c86e54b076ffb2281011cdebd19ca7664293af0a9642804026191c162843d4330a043b6e4 0x4ea8e99bdc36e1ce0165f881ed5a44807bac974a06e9314ec1553015c05fdbe5a9d0b0399388ce0290c42010db874805f1d5903f6e92010fa012a8cc8029d8d010a73218047e9e8c700ba951049de92e54e8177128b53e08e64df8cc1bc42f805671aa0e11e95be53743b952a04de1ecded72fa5d2812405681a74f84a21260fe37437a3761bb7b343a1ad83b962a0692e58a81a4b963a05e98369086010a432180403b2e141743952b054cf6ba5d2810dc8738054ac6f405fd53e53d0f14fc55a401f51e01f00194c4010b112e52552726500ba763044a03e83c94893b3b2d4c64136b7740a2253d41826129ee59281a74b53b043e05c000eb0da7408043f69d2013f8dafec8a043721d20152601d2e18e81a7b864a04369d0e01014ad4bc52f113a093dd3e48dc3ec3b4394fd4d8d0fc1a9ec83b0de43d800a763180429d8ca013b4360679062d8052756a52b136062a58b96e91c5654d9c5f93d48cc3dc39c0526061d04d41f9ebd6b4026150c10fa0bc4e74a71b31721731740ba8548043ebb6a14e415b6648532a0405210ba7648053b1ff5ca5c9c1e03d42dd389fcc4bc186473100dba760436e9c60107e1727c6b818b306290187413a061d89061abb6a54a41eda95390402ea14c13b132f2e336967e00a864404f00c53250418d2d41943710dc4d04cc19c1a029b6e3f96c1068) (cond (Nat.blt j 11) 0x43e9c82011c6dfb258ca4123b017b88b4be0690fe8984a906e4cf86ffb2d90a411ab57d1a83b13fb064642950b07b2590a41331a7dc96a04aa05765005321305ce5486811ff0619c69e1ed90e81032db94ac1cb4e52b061ed8868171b420a04187301784bac6b108d3e5de21ed90a81cb6e54b0405ba5be2c187900dba72042ccdfc7a16c481a957907c00ba861056b81f82a43721ca0137f129f721a812e21a517032a3fc3e808fa85886addc4013a0a94f140006a0ad113c8ca01acd38fa829d0c2016ea521016c98bc2b0de07843061bca9818715a45a00610680aa0ab0a94874f007406908c98b134313b8d59006084f3e446e73b00192b6ae6384f5061908a06bcfac05b01670628c6fd5c83324064a9ab58dd784bb04a53d01863060e44a9d846a84ac6b84b07f8fa88f889c2dd8860113d17f13357d12c22313a13c23712d2bf73c016b98ad7c45955c06f56804982a5efc2b82a0dd02903c03c43c802a18d010065320053a802994c010a832180436e94e010707c029d91010a7643805e0a7421804dc1b1760fecb48044a55f4a2475050670dfd029d0c6013b672d460016a0dac19d65fc00db9840401292e18e8136853e4c021300a743004d99106f12b57401524057c0f653866dbac864a06d3218e8143e00dba440436e90e010db4308050e9d8281015d469159c18b9182e548601 0x16aa064321805bf42a150e014370f913b12b316420a052f829cc42017ae738521a06a1770ac1018f019ac6bb63658f0098523051b4ad169d684c28bbc36e14a010ea0efcb85409051c51b4742142fed95309044009542505d916959f8019508011ba00eae9f6552811b80b1572003ac4b83b15cc07235e052a0dc96280406304620ba762804192a2bf2a87ae243fb6620100edc9105c819b99816f403fb25414f25243f43a25fe4ee0e41271250a71b00dba218055ad5a4a8c3902a0186643b43f0ad0bb061f03bd7ac3c50ee18a81374061e436d08601b4c962a040063918a49b08e01e818e800edca7043fb69a010feda38043fb692010feda78043fb29a0100dba6204036e8c8100dba42041a03e8f98e5f806717a063bd6f0b90a8818e76f16bf6776315be00ca861057bd6bc31ef5edbac863a043d4037142d3e3102cc3d83d029d9060127307c53a47c4f20be06843b962a050b41868061a82dc2fc036e0e32b45e4061dc186d06184183700b87120402e1c88100b87320402e1d0814ac43c3e642c42877506200e542504efdb266a7b643a05fc42ac05f35f75e7236064062c9b0ed3b9222060a9ff05dc192b3215a75bd1b51ad061c01866060e818304231a400b97320402e5d0814e5061e10fe1ee58a814bc4e62672aa507061c4183f749521a05d2d8868174b963a04d76c2b52af)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x139fc000619fb654824157962f2f101aa0197b1243e86869dcd44dd3b806bf3b573e6b30db8728041a62645b45a1a9819791223e606a84015080c17f6fe542090401504041cb9520905f9dfe53b0542451ea4fd96a03bc36e086012aa5adb8c942a04fc8b0ef964c53b0404f65ee56a12d4b017da7db94a05984047e1fb3fe00c964506a36e5a8114fb800a96418045dc0190844112600a84bee50f146c10629a9ee50e8113f01a959cc19660ef3b33a13ab07f0780688dadbb6550241ed9542905ae0037151413365e8064de9f6e5a810db8718054d9ef529007646fe6a5065d99e41e4190182a6f67473333352f800dba80044b84cc1e92e87151991a04d85e047213f4067e802550d41060d019284def9d79f5290607f2a85b92b0400f60f70fa539019e9cfdbe5afc1d1f6f132e0609429948601065c0cbc1d69b6e168167200db872043fb61e0150bbd2e01d04ac4981a419fc067e8186127b2dee7b654ca41fec532904da083ea06107b0f05320f372b1383e93618e81118e148681305b0b6ff416320a040cb8520904b5e17bc213b5d214c68101cc9ac8b2e64af067c41838272cb85329052a019e80608c18f7cb854290480e60720e700654100401950c017b24e37240a7410805ed44b1d2148681a4d853a07617b0ac101ca4019484012bc47f066fdfe818ee7a44a50679c182e6e6 0x6a1ad4ac1240775736067ec196306ad93c802e54d414e7cb95309072e54ca4123e332cb93209041929063cc19a9cb95439052855cda94c895bcbfea1accac10d8621804ff763b25a8100ec53504652f964c32b0436e5920101c91da5bf83f83dc299bc90a819e516e43211d8c2c03b7657b0ec17663b723466ffec32090428828d6e14a807217286fb0a307d6ef067880369d94112100ba76105ba45a50b43e43c909403b655413fa00edc510403fb15410fa0ff4e4545f5af0ec1dddfc459dbc1aa94b84e4d4e80b86428045a58e54bc196c128064e8036dd1010f22419a33d5aadf258a815f1362437621a057a032395f4063b6df24ca8147f014a14c0018c80c1a7b863a045dd21a852c317620a041978017a18a2d325ca815bd06580cec5d13fd8c46d40068b9ac1198c3632fc0098645054956e610e542c124b9588210a542c15e7065d836dc86015345d0c90b29ee10e81b7c942a0419330f673b842a052ec68818e8010f9ad819a91323f63a43e4066fdb891a7db86a045dc5f0853752f4b94b15e977676c26f3c1aac07642080460764308052d48c8010c804143465cfd3f17a029cc82017f60f2b64c52b0403bd7706bb281a6b0620db8708045d5ab819a112a3ee110c100600fd73b7b55782a55b406184bf4e00e5325056ed19ee324ca8101aac197e1273b93e3111e55b424f15e1) (cond (Nat.blt j 15) 0x5d36a0e81a83b92b040061e9eecdb81a3666d060b10cc19e846d17306ab01a03fb5da015f039fed4a85cc1b30061bc196b068fc183f0d75438075fae968119380369d8e010da7618056998eaea150a4106490da54b92b04600d981a2e665060910ac19e0066d836e9da01cba542905da950e810da54380435d8c601184dd5001826360068a18fdff909419ba4b337b4b7066c90fc9069f8d38035d90814b43d2066bd1d6eba5a05242dcba532904036a15014520da5308072e14c24101ffd0b035948601069d836e552014a6060e4190c82017e464db93a04369d92010d76418043b5d92014a7648521a07b7ee9e81066803fae9e010fed648072ea14a413fc0da8538075bae168112701dd9ed81af700cb537041af43290699ca84dd4193b064dd6c8369d8a010d76218051f11e11d81977a85b32b04021480810da820806ea30cac1a8b932a041a13ac07ad76e0b500b95250418bc5f50c19ee752f56bcd80015084c153233d61a5aa2776c07aa76b1149f2e54c641600150c4c136806780196001da14a96c8cf4680cf0ed14d968802e551413b2e508241067d407650ac5657b606bc50cd800ec525072590ca41062a8031084c1963c21b0419e608631080474b052c33333401cf9cfd10d8643806a1ad0ac1a86b54b0418ebcb543090419e0527cb954290407386375ebfec52090418bb426 0x106f809061ad5895910ac1a3f0e36d9067859c0880025509c1a8b952a04021508016836a10a0173070192b73c064fc1aaf62800943250528ea2e50e81067f436a0ca010018345385361240ee203ec1aab241ae35fc0ef1dfd9342373666e541d8c820147fcba820904020c8041068a036a0c201ba8c43b040060b4186d060b81aff069cc3a03d41abd0e96663e506aa72e55024176d6bd0fd06a932e50ca415f406ae46fbf2e5524106e8c032d51c13bd060d41a33069ec1afd068b7b7f2ea811ae0f467377b4756633f80eb4f70fc00ec54507fb108241625963c42b069ee58e81014a01a2b3b7069fdad8187547c00fdba4041a30069d1f942ab2ea152413f13f00085212046a82902d036a086015220b1ba8c42b05306dd5131db6a1281cba843904e101a7e5b1062c8210c86010678419b90aedb9fc3b040069fc19357bc2018bd0043211057a5194fb80218c841318420a072ea0ca410da83180407b60da862804e3e4064d8021908410085412072ea10a4138006680197ca8b942a054900068f81a6867f3a0060f919419fa7af3bc3bb0a04ef00da864053c01cc1bc36990601068985ff2ea14e4147c06cf94e82e550601a6b954a06a2e5528107641080401508441d7eba6a0436a106010da843804ecc3b5d0601841920b050e1486812ba063a0ec87dd6941872063f0fd9060c8281)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x16f2069a57e836e58e010db9628041a6306ca41b3506e84032e5801963c52b041a23cb6f54b045cc28c8c00065d7b27d52c177d0dc942804006a801a784f4b64c53b06992d4ec10610da6428040062881ba50628d0d81aa606dd01af4067d11801a28a7b952a05ff81ae76b4439068a4369d4a0100a7651041a2306a9c1b6107e06abc1ab106aa41abb06dcc1b251675f047175ac2992d4ac1451b593cd7b96e52dba402d4c941069bc1a6ba86b53b058cc3618ca011721421e616f07422100187bfcb9509057c9dc036e4ca01001963ec9f53b05db43724ca01001875428069f81ae606bc01b68062bbf2e54e4116106c7ba1f972413f0018730053212052a45818d80061c4187006bb1c941b6206ab019f667f0da74280419f300dcb91041a7206f8d0881a7806d892942baa12d4ac10d84218040361910142b0dc964804cc9fcdfe418c7c14e763b25281067a650f14ac16630db943804027042ada6ec5b076bb2da81067905f803f77e006cd41ab5066d50841a6d069fc1aa906afc1b3706cadfc1fda9ee58a81062e1ef418a0db9fc5b041931db9fe5b05ccd9cd9bdbcc799aad89419be066f0fe06c45f49a57955f50a4fcdcddcd51e10c90819c49a84905eb63b2da81001ab00da856bc1a7a06ecc1821710b419e466f430067c819f822ea3152c1015841b2e00da762041aa106ee01aad 0x185da92a05536a4a810668003b615010ed5438040065841b3907284547b06dbdf98193956006bd418380e506fd86eb2ea18a414b64b517a071c41bba33806ac8196e13a0ed763805db803b61d01068c15944ac00638c18e447706bb41aff06ca41b3506cfc1bb706bccf77638b22bfcb9529042d81bc2ed8cdc95abda95cb5a9c9a05e0bed3e92d14bf2d50ca412069eea18ca41143cb96429045f120018bf24606b6a1281b307292f752b06ec01afa6a33b006ce9dc48981ae206c91aa4e99ddf2e58ca414ee768060b000d86318045fc182a7744ec00206cd8676d06cb12a92a45b80065e418f9062e8406cd4576c071909c81abd06ba41ae306ead7816f178836e54e014a8166124070ddbd5cf41a7e068912e003f2e5410fe0b00018f606cc82769071841aba06b981ba8064b16f56fd29848448858c1f19e5cedbcc1c35068881a7c52d4b60fd001abd06ddc2d01ab906e9c1b270689d1cc1a3b54206395899be01cc0062d018b506ae01ba606c981a264724dfb46468068e94060c41a3806dd01ae006b901ae606af81afa06ea019c2a0185895bdda859ddbfc1a6e069a983d485ba5292a1b152c10d8642804a0c6988e02ada5e77a70db9428040062c01a3606ad01ba206c881a2246e41d67306ae81ae2464060b4f7e9a7b642a041abf0a362006bd59f1be81a334ca4fc6e447f6f0) (cond (Nat.blt j 19) 0x55f8193f064c5789ba9da148c1aa132e1d4f54f14ed4e82063819988994d0183e001c270708cd06aa81b60071e52e018874f40639c1b3257d064f9ba4653c53b4ef064c14881b76767072a419f07f3062b41bf6581a3a0a50a6062adcc46c418ef06ff81b2a26d470b8c964a0538c2e990e0164a952a042190860106ad9fd41e49a8006dc52cdd4ef063881b2d578064e5da81ca4067adfb81bf1201aa572c1ac063a81bf906c94183a7f606bb55902a818ba23d26800706a91cadc06d901c7b4b2733141ae60eb0c193857706cb038418e1cba8309046ac4b1ff8006fec1b62071e4506a89cc4306b903a539d2c2a2e54e8153e06ca55d019274e9001aa00aa567009532505af00066e018f92964ac06da81b742b17ab0f6065a89801a2a0709d5c47ac1b264d3a0206176356f33113f0019b7064dc18f8552ac1b737aa065a55c01b252b00f5070987a924e64e7241a2957e5aa23f62206bf4695cb9cd0025480c106888196e06c801c7506af13d81a3413d56d285d0036a55010da9218041c6b0da5218041a6306a972e94824100b9325041b77edfba5a045b072403528c1af906d841b7706f8c1ca906181fb83b4196106ff85f55a0789cb1c981afd292fd2f868c90d7632805ac41c6d179065f01ab413556f565edafc9b04a16b0ed7608045bc1c637e77f3064b81a7e067e0a981b72 0x120197900b9543044fc4f418a90a96218056ed2fc510197186db52a05d5e76c1ca5b86c52b041ae301d33933e065c17d4063a2be069c5cf006d9b4e86b952a060ee54a813eb4b877306284fd01a3a068e29f6e0e815f05b6339017072d52c9daddcd4d41957bc1d2606a907669281b64141be006edb250c424106cd45726b86c43b042e54ca01430062b89c01a333355b2001cb306688197e5b1100072e81b2f06cb5b91ad035b000193922912d06ec018ab06cc14c5bd40064e0cc48bd8b81b3d5ab42c662061f9be88940064dcf7674aa2fb6a75a05344b552806bc01aee06bb018ab0ddadd06cc1691bf41cb7224068e81a38068d036e54a015e65ac62c32f001c6d064d4d0098643059f92ee1ae552814b50c1ce90ba4f10688862ad32c1c19fa261b715281001931251c0186b3a13a406dc8fac18250608e0ee50a814a700cb945059b59ad98c1abedaecb8a04aa0c9d983b7f2e28186db42a043b618e0100206fe40066441aae735096841b360eb063ac6d84dc1aa2001c2a0c1941bf9401aad7341b4063c81c2106cb59068f42a02a41b63071f01b79072b12ec19f3065841933062c1791fd9da93d41aa3063a8cc01b350629818ae52556a242d94f94f54f022704731539c61c806af5ff02809c400638599c89d4d4183f001c24381aab06306d841c7a4b906ddd3c084f5063a01b33)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x61b6cca81067b1cae1ad4ca8106e840066cc19b2063e4186d2a0069f02a54c601332d4c42410019af066801cfa072b42a019b0370371641932181908b5053f07a4ea52306ccc02e188c100b96230436d886016cbf0a8c18f3061fd3d15b09e84d1d5a5641a7613013b0639c1b7e4ec4bc1c2843b618a01001cf5072a01ca6066a819ac065ec19ab0a3061075a1f228cb9510905c2c4f14e41d13f41b2d06136a36b4c18cdd03f418f024193827706bf56884b4706ca41b2706cad9d81ce86a267e52b4ad0638802d909414ef4c466f629543b6192014e1b6d4e815bd4e613506384007e073998d99e99f9ec81bccacdfcdf81826674a7db64a04cb5390ff018bf7b346306fc11940066941974071fc19a407c60885b7418ea27100a9534055ec4d4db4032e59c106bd43d419300db97280436e6120100a9544054b93c8031509414a26e87345290a963280418b5062dc2a5086010a9321805dd5ddea36e52814e008db8b36362a001ce3071d8ce4ce802e19441063ea136d8a811431255ad4e20ed8438052f81a804240ed8748041968068019c61f6d8a81068ec1bf500b95030418610019600db974804da0d9caee936e4e813e542c77c42e06ee40071a0196d0650c42ea099cd984197c161069e8af018ad7651800719c196b065b0e4f34bf06bbc2a54820100a965505dd92a4ee818a43bd 0x13018f63270a84318058e612e58e814e0632950b06936dce8129fd8b42f241c39417320a06dcf14ac10048c0190c9c1060a0c0096425056e818ed4b91a966e075ac1c786b1741950b06d8f14ac10a8410806936d8e8184b621a05fb0006fb818eb0864328061ee4ca8184b932a041c7506388500976400590e542c1009742504192107189ecc00b9642806a2e59281064914c80067ac1fd5e82d54942841da87f726806206154d3bf0659c4076c8192552a061ac23e40a863e4bf064c5eb4ae000e267a0bd0688dac93e59fc531090400679c19b8067a0380a781f15dc2c81f9256900964210418ff52e07690991e07952153a06da83b5fec520600db86104306d941b67074981859d990ed4ac13bd4a336d002f03a80258c8413b7064fdeedef5efcae41d16882d85c419b74720019e20ba3b61746b006d84b85ef1ef81b3d073d86e52b059c54e0ea8053307636515ae1ee01aed0019be066fc1cd5b82a41d55254988f13e54c81b62407063e45065cc47b7cb96209041b3b0a8620805a8c1dc06742b206957b16a002cc19bb7ef063d58dc5b5f9c1ce70b163b073e41b387b312d2b113057a169074b419c3b69d2011613f1062b18b40066e019b906cf02fd3e04498e41cf706cd825b12a6166063fc2b54c01d0006ea41ba54e713e0ac002bdaacc981ae47af001d7d4f576406ddc452d070) (cond (Nat.blt j 23) 0x162b188488dc1ceb065064001a6c00b983204021d08410087426041ecd47d67f6270864318044839521a050e5486812c8c01ce479d001be306efcdf5a640064e41c320717e7001dae075801b2113a298b1cb019bc43636106cc4025d40c1069c1ec4036e5541067b0ef4fe019a6064c81bbf06eeffb14c24106cf919ddec6067f50e0cd81ca0071d81c64711b01c81ce206500964270401d90881072c21d2d4ec1065b81b41a489a1ee50e81226072c11065940074e15d026245bb53d065c96817071c56941a2e5694e9579076b819746701e8004c41a353b60ed5e812357306f1819b16af066cc3726120176273e2720f74e75b95af061981970065f92bd5f81b3974a953a0612e54a8186b953a056815d19ac196f66c004b01a819e00e85e30fe56e075a019f8073fd5999f5e9169cec4036ea1c1427067a456e3067c41d7306bf819bb5b453606ec818f1065ad08d5e445aa06495a9613258a810719f6bb212814ec4ee004a03bc3ac19ac1230049d08c19bb5a2428427326071c01c66070d1ce5be41a6c06bf81bae32e62706ea90dcdaddadecdb1352534a5007643205b901c7958183c12a36d8e81a8b643a05db804a16e147e0fc4e5063fc18fd5fc4a24603640a7465060841caa83b621a04c5d082810a83108040068a002e61081060c802e59081697818071881ca2071c212e58a81 0x106ed018fb061b4006ab81d256fb37e061d018f037b068880075812840623064f03d80076a468c1cd9d41aba775068941ae806de9fed1fcea83201cb03ee5353e63a2078bc1877066a5290197937473b069a4fcc1a33b8c962a04197c6211656315e467c01fe41a3500b9644041b237e406dec025908c100fe54304025900c1676070e819b10639c1d28005f01df006a941da2069e01cf100b9822041ce406b66d06d8018fd06dc818c19fd47706ac9fcc025d50c106afddb01a2e075b493ff00ba9430470098421044945c58d02cc19a80748c1cf300762100419ad066ac1863fec5409041962066c1d0af0ab0054325041869a8c543a041cf14ef066980069f05cc1d79063665067d51bc19f7069bc5b91cd1d01cb2076072f01dad068fc1d7476537a06ae0183d06aa9fadc06da81a270629c1d6600dca8004fdc02550801065b59a818a961bb001d8848172e073ec18e206c8cffd66e4386431008432405abaa1314ec1060d81d4183a076073cc3849521a052b81f81cf40770629c016c06ac418366e0067b91a019f0069a059d1b11b41cab076981a3873e37306a8df901b63068801bf306fbc1b81e00069d01a7206e3a128187f6a9008432104306fd41bf106fb4896a0ed4ac106b06f630067374061fc1cbc001dbc009752304a0c187d076fc1cba06d437521a040075ac02ea58c13bc))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1068a46e95a82dc18fb1a10db9718041ea907a9c1c2f065a09077063665075c41d7f7e87e243d138064d001d8408106feb2e5842411a5749621a0418a10629401d0408106f9c1ce1068b81d610096410041b2e0db9418041836063881928719420a041a29001ab6681ae61be341caf074ec1a2007ab45e05989e01a2c068992bceccae9dd818a8060d818b24ae072fdccc19fc141e770eda718050fdf85eec1be406f88a061ec1d681dca50c681074dc187c062a10c029d0ca010161ba06ac81ae106b881ea906888ad81832241cab074dc18ae072edcbc19f8068a0ebc18a44aa2744ab772067f05d0196e065c04c87079901d650eda7280419f143b17e7b7cb96309041bbd749632a0418770074212048b419f60096420040401aac06af01abd1b45370db8628041a213a81436e5ce010728c187c4a226c4a376a067d21ed4ca81063fc1caa061bd0a08b10cd7e019ab4b2122079bc1ba012e86dc53a04006ae06bc19f1532072f0fe818fd064841ca85e6061b57d9098006adc1ab51ad531431065a01c393f1066d06841f818e23f9072edca419662c5cc61715ef070d41c3300c5213076a7b16c1077c81bfd4ad73400dc32505de6a5770ec116c063f06a018e65e11b80728c042c0658c1e54ecfd18e17ac18e5063846dc206084187d6a2072a840069c1bab06beea57712c1068841d3c 0x54ba0e590681a7db93a0479c1aa04f05e2066c819ec076fc02590c81739510a05ce5042812ea071c0197f001a7e46f749310a0418f3076e0006bf81e2b06fb48983f6e5e0120021949c1681eba072c401d485014e30075210055882a1486016a0076b01973a8db95a04182228192cdb5fc3b041ce4001c7f08182826e3b307a901962073ac006bd41b260791fd06c9036e60e01073ac0218c981071f036e60a010098621041a01cea075d95f01a7d204064b43a41b1dd01c81e3106bd51ec1871063b419651f44fa741cfa07ac9db819b3072902065b418e7073b85a85e81877062bc5b41ce2001b203ed00b953304ab01a7306cd87cdbc06e4192f178001c87d81afe73d06bf41c77181ea50728c1b6f3b10648802e548c13b15357ad072e81923071b0196924ea0024c84c1b95fc3b041cbc064dc790186f7a3167174001b81afa1f27391f1071cc018c8441068cc196107a801ebe00cb9630418fa062b802e58d410629ffb258a41072cc1bbb0739cf941cb77a6dc5fc3b06e5bf0ec10658019301bd77c063061a02f05801c793a716d001ae306ec87ac1af31be063fc6945cc6152adca548681066914a9481d959a41d7507a8c1da3064f0906ac1fb1f99184e719520a0418ad3be070801bfe96b521a046b41ce7068d06a41d67201b3524183e063a81930281a32001abf06bc079c1aef) (cond (Nat.blt j 27) 0x106ec81b7306db439ce4ba06b841be8066772461064d509c1ce222506f901823077065cc1cf856056c56b30b00954240509dd8c8079f0029d8c814f100a963605d0e486c10a93108057f019e4a4d953a041cb4d95ec2b04006cec1b6b0bf1fd07e0619c186b4e5064f4ab01cb206784025cc4416c1de9064d0006da41be207b850c14b81df86e707280183f4e2001c270bc26006da01bb97f856143f075b41ced520065a018b8062d10bc1df7423071fc197ea76dc4b05ee80070942e88f81ba506d992b41ab406eed97654343fa072d41bb77f6073ad3f81ef2241caf0c253f53e060f07e5ee57d0197c067f855bc077ac18b642d001ba40b923d070901b65073a93f41ef100dc5250418386bb060f01bb57f23f8072cc19ec6eb4ab06ac81bb95dd8d0c8a887c01928774067f1aac5081de973542b062d0006d8cfdc1cb20658c025084c1073b402550981061c4186f062a5f841cf023723601aba19370ac1233235001b3a0b223606cf92941aac06ecc913706ebdfb0fc81cad06799b95fb81bb10dc9838049ec184193d073881ee9066b4ff01de24244a1062b60e550681471066b8607990406ea41bab060d036d50e011e7063fddac19f3543c21b05a85aa08a48b88c0006ce54c94c47b179c19f10a96438056b89e52c8006c9c8bc1b37a8db93a044bc1f41830060a92941ba527752f 0x59fc01247fa060e9bbc1aea62006ce01c7b07bc01920076cdcb1bb436e9c20107cc41f216f007d881f33067c41f237e606ab41a7d7e547800a843006ea314ac163222eb25928157c76b7b2066f1df41d6106a80c92eb250a8100a881ee20fe4075a3266060e81b68063e81c7506f8dba01a70065b002618d41066f4197706ae5fd5dec1e2c766075c01f01a7f7f407cb419f30ff060cc1a77075e01d76064c4ccea2e0ca81a7b832a0402a08481076a55daeb24ca81009f01b74078ec1be306e903e0a066c01b2047b079c41da92770fa079f49b42dc8d81dc1ee000edc5305e88018c8401070b51c1fd401d88501a76b53b053e801d8c4017eb2e2077f81a291c0258c481078bc1dfb0db9318042b419614667b4065e5c64c828106ae01ab0071c419660639800ef27306dac1bba06dec1bec06fc1388197b060ac2b88b41b9de91a46064f4da48007631205dbd9b81df9115cd34f448af4196606891d258c68176d078a81df676c064f41ae37b05f2719430a04db539000eb06d9c1bb606ddc9bc1b7606fb01a9dd91941939119addb12f8014c80c13640a942a07394025c8441077e01be60609418232b3079073e81f2106f881be4061a4186b6b30b142807c99abc1a216a31e52691ef1ee001b7426c26b4280738d2ec1f20067f01ae23c206f850061a01866072f5ad05067a87009ac1b63)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1001bfa3a1001bf93ed001bf80759c006fd81d7a001bf21bf001bf10b9001be4274001c327f2001bec00ed98404006fc0032e594100b94036a54c1001eea7b600b8c036a14c1001ee400b9651040072995fc006ed81be606c067c9d412f41eb313c12d0cee81b2606c9018393ce069d801cc4081079d8006f90af04e01bb40728c1a8e4bb07ac44e82dc9d89901b602b75bc6daa11ec1ca5064d0b57c116b1d898e4025cc841067d41afb63a067c41e2e6a36a1276a4d873a0419be062e81d6300ae44d41bb1072801b215790672d2e01eae1370b427306cf4ad018b753b075881cb6064ac30ae066f5d24c8681078f41a7636e079c46001baf07b942c849802a5cd81671264067c1ce590a81066e41e3c06bd49b9ce508681066d8006eac3b81f350a80669419b706bbc180006ea81e7112e0ad26c1210ed0679858c182d078f418b0534067f18070e419240dce5886810ef069a41e38078d81e6a067ac19a3065f43a59b1fc12882981aed066d5e001ba8079bc18ae594c83ac19b0275074dc3a01a6a079a402af06edc4ace741b335b02730619c1b752aa071c01bab068dc23691225a0004a81bb60608018606b46f506bc01b3e0bf061c81ca10649819e246212c12e06dc0706e812f41df5077ac0369cd010da3218068ee58a81a3b862a068ee50a8106a8c1a7b06a952d9e892d019e16f4 0x41cf8076d01e6406fbff950ca412e8066a9306a809f01b7875e98006dfc19c1e81bb5079b018b90e506ee44c81b41901a21062ac1a737e600ba867041db31c1bc1bec076c4510019084817a300a642505e8400763c817b07ef41a7d0e10699d39c1bb512e069060067f418a7069bc18b506dcc1df2077c01df47bc327003801d41bb206538717607fac1aec06ed04b4a841fac3e8061c018b422207e881c019c1c81bbc2e22e4076dcb97b63f16c1002f81ccc145d01fe906ba81885e01fba06de01801a7a00b5425041db006ec44a89f81fa93e5062c47fc1a8ea94b41b297f62e7fed950905df41cff06586db54a04aa8006f06eb818ae0ba181b747019a411ec9aa41b6c6ab069882064b0b801be26ce9c1b2600506dcdb0668c300a7642041f687777b006da9de01b01b41bac1257c1baa7418ac0b807db81c7f073e41cfb07fa01aec06c90ae8e941be000306dc41b01bab1247d6067cc187d781ba9741a41bb3062ac2dc19270639d6ac1c7e074981da406efc8e4197b2bf44af5a901a3f839642a041b685696a72ac001a81ba91227540b5068ec18a2076064941fa7070d8032657b00c9418a900c9018bc00c8c18bf00c8aa3725a8100c815dc02ff063ec02fe0648002fd0fe00bf2a36d9281005d8eb002f91f500be01bbe001bff3f5005c81c37005c41c6e001bfc4ea005bc1ce6) (cond (Nat.blt j 31) 0x419a07290064321040150c8c1074a41cff074942068f81b307b2062a1e981be67b600f4018f123f0a08434f4063b41de2076a02e550e01067981bec07a8c197c061a5ef4186a364061adff41afe00c34e141efa063bc8f41dfa5f9073d818eb063d45a019770713b116d4f70ed7618041cb506be18b41f41d2954db92a06176e4a813aa3a9009281be7079f81977063ac8e41df60ab7e80650a0c94984801fe7078881aa74fe065cc18e7071d01da2072e3f250424186b942a041ef007b980250c5417f5068d81aa806bc018ba43c3350053201042e54c201002079c000c197400207e003b828dc06f884ec1d81b41a2a062d01a7c5461a407fec1ff906d981afa1c6cc6f41c3c101de50c1fe006a071bccf21b714a8133d003b02841bbc079cda4c6881ff706be01c01be0101ff906d9051bb5300deb41a76066d8c060dc00a006efd9486841ff60eb0c1ff806d8c41ba06bdc1bc4e01cc1a81a27062c41a79062fc8b41fad07b34192b33b2ff001fd8446801ff50c1af406ef83a83b69c20107fd81b611b806bd41b44d8aa81fb53f10710680689418af062f418222a95392fd068ec19290778000e807d58f17e07fcc1af406c0eda738041fbb069cc1bbb1342a807eccfbc6841fe306e06edc1e6e06ee41b01e41be3062ec1ba1069066c41aa3068b4b0dc6d70708da6149818fb072b81d36 0x400833daa400c4184d00101961005582d4015006eac0153063fc0181eb6006081e7f0060c18fd00739024d06288018906b8c01819c19b6006066372005069b801818c1b6900624a2cd103d401cc5290080ab0070ab0060ac00679488015d3c01019f30040a300307600310cf00083678002515d405545818f726572c0a09c94fa063cc1de81021a20ab062d01d2a069840515213e41caf3019ec061b41bf207aa419a2063d89901e210b67f386b932a041ab97b50114d24018f4262193dc18f0076aca067a8186b141dff06fc01ea7)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
