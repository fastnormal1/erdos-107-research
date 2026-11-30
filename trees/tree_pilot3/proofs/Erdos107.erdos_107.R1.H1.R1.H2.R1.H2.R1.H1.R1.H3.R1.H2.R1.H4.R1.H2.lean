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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,false),(2749,false)],[(1436,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004e03fb25601004d83f725601004dc372d9601004d43f72d201004cc372dd201004c4372d9201004bc372d5201004a837255201004ac3f72ce01004a4372dce010049c372d8e0100494372d4e010048037254e0100484372d0e01003f032550e01002bc3f25ca01002b43b25ca01003e4372d8a01003d037254a01003d4372d0a0100294325cca01003b83254ca01003bc372d860100500fedc10400eb00fdcb40400e90e800edcb40401403b7284100500feba50400bf0e200edba50400bd0e000edba30400c03b2e941002e42f40372e881002e803b6e4c1002e003b6e14100194032a60c10018c032a6041002c803b6dcc1002c40372dd81002bc0372dc81002a4036e9d4101d00cb9760406c032e5cc1001d002a61d41001c802a61cc100500a986504006b00b876104006906c009876504007a00dc95404007800cb95304007600ca95304007400ca9510402c03a6144100907000c98550401c02a6154100706c00c97550403802e1d44100c600261d54100a580261d4c100190032594010060087651040400261d14100000033c100875430402c0261cd4100900987270401c0261c94100000003c10087623040000001f040261c54100c00721030402801c8404100800421030401801084041004003210504000000bf0400c840410000003bc100000df040000009f04000023c1 (cond (Nat.blt j 2) 0x7b6ea4241008c08f2a61d4241008dc8ea61d942410068fb7250241008a88da61d50241005ffb724c241008caa61cc241008b48c261d8c2410078e6190c241007d66150c241005d7b7248241008948a261d88241007e889a61d48241006e661908241005b7b724424100882a61c4241006ce6190424100796614c42410089ffa88424100897f28842410088fb288424100887fa484241007ffb2484241007f7fa084241007eea6084241007e6a5c84241007dc7aa61c84241007d72d884241007cc5ee61884241007c7a9484241007bfe5484241007b7a5484241007aea5484241007a4696614842410079e9948424100797f90842410078fb108424100787ad084241006ff2d084241006f7e9084241006efa9084241006e729084241006dfe5084241006d7a5084241006cf25084241006c6a5084241006be61084241006b65d084241006ae99084241006a6550842410069d9508424100697f8c842410068fe8c8424100687a8c84241005ff28c84241005f7e4c84241005efa4c84241005e724c84241005dea4c84241005d660c84241005ce1cc84241005c698c84241005be94c84241005b654c84241005afd0c84241005a790c842410059e90c842410059650c842410058d50c842410059c3f72e20100594372e62010058c3f72de0100584372e1e01004fc3f72da01004f4372dda01 0x40375321650b040373216540a040371216530a04036f216430a04036d321540b04036b421530b04036b36efedba9904036936cedba96904036736aedba95904032a2a7eda8759040328334fe98759040326332ed98759040324330fa9875904032232eea98759040277edc865904033cedb8659040279eda8659040338edb7659040321324f9876590402ff322e98765904032f332edba9490402fb2fea98764904032b32eedba54904026beda85490402ec2f8a98754904026dcba65490402a9a9865490402ef2f298765490402ff322edba9390402eb2eea987639040237edc85390402fcedb8539040239eda85390402ba2e6a9875390402e12e4987653904022dedca4390402ef2f2edba439040229edc94390402bca9874390402b72ba98764390402a1a9854390402aa2b698754390402e32e6edba9290401fdedc86290402ad2b0a9876290401f9edc85290401fdeda852904027e2aaa98752904023da9865290402a32a698765290401efedca429040237a98642904027d2a098764290401e9edc54290401ededa5429040263a98542904026c2789875429040276a987329040229a98632904023ba985329040264270987532904026e98743290402219864329040233985432904023c875432904023a266a987519040261264987651904022b9854319040260987421904026d270)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x61da552c100f9f727a8ec1012b36e7a8ec100f8f72ba4ec1012952a36eba4ec10129b6dfa4ec100ef772b90ec100eef72790ec1012836fa54e81011f2a3254e81011aa61e98ec1011a261e94ec10119a61e90ec1011851921da54ec10118a1d254ec100fd619254ec1010ed0fa1da50ec1010c10f21d650ec1010ddda150e81011ab6e3a4ac10119ae3254a8101192a3254a810118adf254a81011829f254a81010fa9b254a81010a61daa4ac1010aa61e90ac1010a261e8cac10108d09a1da54ac1010921d254ac100ede19254ac1010821ce54ac100ece18e54ac100fe4ff21da50ac100fea1ce50ac100eb618e50ac100fccfda1da4cac100fd21d24cac100e9e1924cac100fc21e594a8100fba1e590a8100fb21e58ca8100f9dda150a8100f95da14ca8100f8dda10ca8100f9261e886c100efcf8a1da486c100f821d2486c100dce192486c100e96152486c100dbe18e486c100e8614e486c100eda1e58868100ec5da14868100ebdda10868100ef6086a42c100eed886a42c100ee5486a42c100edd086a42c100ed4c86a42c100ece086502c100ec4c86502c100ebe0864c2c100eb54864c2c100ead0864c2c100de4df21da482c100e9d086482c100e95086442c100e8d886142c100e848615028100dfc8614c28100df48610c28100decc85d42c100de485d5028100ddd085942c1 0x1dbae98b04056f5e0dbec98a0405bedbeca7a04056f5bcdbec97a0405badbec87a0405b8dbea87a0405b6edbfa6b04057f5a2987fa6b04057d87fe96a0404e9dc9ea6b0405aedb9ea6b0404e5dc8ea6b0405aadb8ea6b0405a8db7ea6b040571d87ea6b04056f572987ea6b0405a2dbeca6a04056b56e987ba6b04057edb8ea5b0404b5dcae95b04057757adbae95b0404b1dc8e95b040576db8e95b0404b3da8e95b0404abdc7e95b040570db7e95b0404adda7e95b04056cdb6e95b04056adb7e85b040568db6e85b040564566dbec95a0405624a5baec95a040560d8ec95a04053eb8ec95a04053cd7ec95a04053a4fe87ec95a040538a6ec95a040538dbe965a040534b8dc95a040532b7dc95a0405304f487dc95a04052e76dc95a0404f087db95a04052a4eeb87c95b0405284eca87c95b040526b96c95b040524b86c95b040522a86c95b040520b76c95b0404fea76c95b0404fc4e9876c95b0404be87c965a0404bc4e8987ba5b0404e3876ba5b0404e1876b95b0404b687b965a0404bd876a95b0404b24be987a65b0404eeedbfa4b040425dc9ea4b0404eadb9ea4b040421dc6ea4b0403ffdcae94b0404e14e4dbae94b040421da8e94b0404e0db7e94b0404bedb6e94b0404bcdbe954a0404b8b8c954a0404b6a8c954a0404b4b7c954a0404b2b6c954a0404a0987a64b04047b47e) (cond (Nat.blt j 6) 0x10b7631804ebc7ac28c8bc29405b053416e7578933701aa00da98104dcc03f6a1010fd865804b0754208041fd9ac40fd87280510ef2f7ea654090401a330029951414e25f05ba2364b227200ea6450761ba92c1a964109043942e190601005f4ec57ac652b5350065425049292802f02dd48601b7c965a04052313d5312c000017c15e65e25b233e17800fca94043f2a520156a4680b87218048a4506ea96542907a9950a410fc9658042c804ab4a10fc9428045d005754f91330fdb878053503f2a62015f936732913f5e532107b0fdc878045a802ea1981502ea1ca012fc0fca8780500ba6548050f0032a18c10730ba7218042ea18a010fdca68043f729e011f143bca6e95b07b29d96410a7621804828c348a08886e8d906816492c0e40f3ae003fb29e010feca88055e448c00000fc1000004f043f6a1e013342f612a0680fda7680402ea1d810ba7618042e9d8a010ba7638042e9d92011fc1f61ec1b41ae338174180369d4c10ba75380473a033a0653218041950ca014b6014f403b69d4100da75704a0ba7548042b803a54d4100e9545050a11e91808d0190c8601075421804ceba550ca4136900ba854042e950e0100dab5d7a52c10654218050e005ed5f0edbfcab0405ebdbfecaa0405e9dbafe9b0405eaedbfa9b0405e55e8dbaec9b0405e6dbeca9a0404fddcae98b0405bf5e2 0x12ba0d0e89d8ecba550c241001942dd90a010b7421804e9800063210042dcc860100763130402dd8d01000372a0c16315b51ef0be00dba81056e16f17997c13810e0bb0b883bc3c01d1ad91890907f07e10d02fcaf03faa1e010da87380436a1d20106c00ea855041a0be8d528524520a86e95b045f45e6cf294a81b4ca52a06db294a8106e76c852a0590fdb328043f6d0a010db6208043f71da0126d2311a117b53f0b6532805746a57a43ab4c753a057691b402bc4280e070bb9acc2fc7b02bd0996a07a0fd10c8b896d8015084c140fad0a4037215411702ee738521a050dc1b064353fb2370efe954209043c09eadf150e8106b0b7310804c59082810019dd214868100b764404190c0b7410804184c6cd43f26b3ba54c8241b4c863a05058c8281ea86329040695e15f16997c2db215281b7c854a043f6d92010b64218045a90902dd90e01436521a042dd0c60143323f0b95330b30b4321807aa14ca41b4c853a040ea8542906a17a52c10bc4f300a2d2f8c0130a06673f33771a93710e90e70771874b320c24a4bd2c05e256417e56856c57000edc9704d941ec18403f728013c1f400001fc16633ef3731a533d0e50e31b507e36d0730ba8638042ea192014ad0b762180450ba852806db2a16814b40b6521804026812c3e23a63744ae648521a04a958e1486810b7641804014c84c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x52f0be1689d00e9525072dfa52c1cb7e95b04a1ad5250b743080451b34fa0b7543805597e550ca410ba85480418c046c1be0750ba874805cf578d7afaa3e52c10ba84280404681ba0710ba873805cf98857e42ea0ca01ea8f93b0403604641b41b60f24b252806d2764744e07340ed4481e063faa14a410ba861804ec02e1486010b76108047f986148281fe952090403635370db76180436dd920100db76404de8ea12f028436d90a0156700e942507217a4ac12a50b3b6ca42a06152a4ac13ad178010d0699d12f56c0e24f83aa5742b72be56c11afb7ca52a0436dc8601019f18a82f10819e98998897f88e049c2ec03f729010b906a0693861386ff4ab261602e03f6dda011aa06b06cfea865907faa14241ea8f95b044acedc2f0c9c1d95ac06745f82321215fc6260f76bc46643426e0f2438fea654904a1ad1b30f40b8653806a5950e41a9653290659690ec10754328041d4c86015eb01c66c5f022a0f95f46c80076525044a92f50ac9943a51ed5a43804f82dd50a01007521005ca2df2196810ee0e000dc863042ec03f72101019957a488c3c965ed5f10a41441240e842523f0e34290ba1380b865280436194a017221a30bb0ba0e93af002988e8f8806a74c36a1ca014d40ff12052e6e64be4b42280a70065210054c4ec43d7aa150241514d8bd8bc801cc85811ceb42dd8ca01 0x48bc8d969d5f436dd0e01b74c92b0435d0860100d7544075fb29281d7eca5a0690f24ac1a54c92b042e90c20122a5e007d07e0e001cf45dc70714e923b0f207f23523f2652fd0a207e0ba7608047d87e51b90a14c3fb2482415f52230b057b33b0ba7438043e69d324ac101ce13908d9ed03b482f40a32f60673e03ea3f017200eba93041addb5df4c847c0be53cd4841b003fb290100eca810403faa1410790751f422357256a1f3443eca85290586210a242d0a10a0015c039c372a1e014bd22f53916f0ba8538041c18880214c841fe85329045bbb2a0ca412a5ca7e85b04a8803729d011a10b75318041a0371d4e013ff5bb5755e30643108071d7a4ac164ba83a076ffb1e8112f013b87915892c08882e46ad7a04f87f0b8828c1d436dd8e0107507607f0db753804fb9680db13d8032dd5415bd5bb0db630807fa54ca411e7b54c92b04cca8e92b072a3a56c1482ea086016d6e54fedb150e810db543807153a0ac1dbfec5a0407722b40ab4a21f414df95f19f1cb0813024a17d5ba7362b82d3c1599cf0b812c93f87c8700db87404036e19010650700e73e05ae3b2dfa4ac1237243884a0fd418c012f0db7628056e47e45f41c4067672600ecb91044a403aea44100fea95051e47ac288f2af0fec87804aa92a01a4e90df8dd156be67c0fecb680402dd848100b7642072faa1e813b4) (cond (Nat.blt j 10) 0x5db2a1681fe94209050a75e94b071d7a52c1442b405fa005432705900b75440461e00ef45db021be3e20db9006311be1ed67f17d016f8f806effa550a41b6ca54a04bc801bb7a700feca5044a4fd801d90d810ad3bb2ef6bd543921b05db2952811686630fec768069d3a4ac1c74e92b0773fa9e810dc74380407a352f2a11bd06d1383613657b97e936d53f56d7ff0b70b243b435282b9ddc30af2ab2a90ec0e80e473d73326327200b7632042e96e0fb15d8ec82909a8bc838179838438849007a152d209f5ff4cfc4d89fc2c10a50cd0e46ec1ac2d48a199438d5ed7c54f55ac3c81fc3cc3f51b55d58ec03a4c9410f50ba3b637a2e4b7ca32a06df290a814a44a223e26626d5bc5be07d66df2a1681b7ca54a043d150ea4ac13ef01fd8ce04bd4989e02a50b10c9ec1f80d908cc6d09c93b14914d81a818d1fec932907fb250a41710076452a8fa0f89278e19bb9b988e50f95c2a1724ec10db7548046d08b75c92b0599c35d48601006b5394cc4c34394e8d59c3913fc9c44a02d54f48cc8ed6c56cc1c8eb75c94b04e15a910d835d50a01a85c94b075faa1681011a8ba84c92b075faa128101dadf9cca44813dc9a41e8fcc695507f7a17b13352244233fd513d5becaf98b04e0bb4366240a42b00bf3662620db7608051ecf4bb00db762043fb5da010b937753b0a95230ac0a8 0x1061b8183a5e642032a2f93b62adfa654290598c03b29981062a036e596010d854380763b19681cb9fa6b043fb61e010ed871804be13c9af953728a81b54ca2b043b550e01edfcb5a040060ddf950060b4ae0ae4187f5af1b8065431804bc4c805a03b2a1e0163700954230418a33bc0d75438048e8d2b200fec950429c1c0d90ba8a76ba85a04032a1541ca85429042f51bdadc3853bc1d8c4201831920b050c6482c10ba831806a3250e810003b2a5017fe2a922e5660ac0ad5260ae0ba0b40b6018a4ae15fcbc4ecc0329d5412ac2ae4be4624666aeec94329042882ccaf0af4057c2ee061b0eb08b18c87f1080694b2a91326300b722a2e863663414ae84c1c883d432f236009f007f46b81982ddaac057a2ec061a8ea88a98c07e8ff8ae18c84b83cc032a14c1005432505bf84ac6844b98b0898b905ac2904f429caf93f93a3b23e56c10b107fb7ec84a042ea10e01843c92b0407eb5732e517c00ba872049fd6c04b1cb8a99890a9401d0c8814797690ac1ad1ff53b5bf00cba93056817b1ef8b819161dcafe9b0480671f5738542a045068104c43f1467c3f23ec74a921a0489478d0594828100c8ccbc1901e800a95438050c4f0bb32d015a0ae85c43f97f16989f17e9ed911392b81a41221f65b65785e4060e0183000b7534045f51bd1a480f90b85438057c07b019508201)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4cd19a18a91808cd1a10f8df0e90032a1d813243a53360ab76133833936c32852f5614ed7a97a32af7f3a7c842a04d8cae8cf003b211413eb76d6b97732f133aa75c42b040063bc183b601a1eade9550a60628ccb818f562522e3773201bf0791bd0648018fc43514ad0d100250c94152e4e821ef9fa86fd2d828dbb9689682a324ca8117d0018ec065060e1ea120a306280cac8ac1d957a26223741ba00ca8430491bb063e0abdb955e5deddf5de56a51c51cdbe427bb7eb1bc0a001880dc818f02290744302af63e3346b217375ba42a0441244e7638542a041d8c8601017f0db8aa9788ab85841d1db6a16817611c7b84a43f0d875fb216811c007a061dcc897e4dac18e922206d4292f97356373fd0d76218053f94c1dd1dc0025084c10fc0dc943805c984ec1b9f81fb87a4ca83a0cf1aa214f24ac106197b23e52c11670feb76806dfb216810018bb062f4183d0609c025d51c1772007432504183d0098547052060a0f98ef8ce8fc03a1d0e0142727b7bd2f64818b1061fc187b061ad8a50c402a6114146e5fa062a9c88ce9da9dc0032995410d872180436e50a014fd37b4e173f73b0eca4380597729281b96ca4b072e7e92c17ad3478c78036194e010db6538043b594e01d8eca6a06d97292c133b7f2da8100182a060b1000edc9304eb4eacca4efcfdc4e49adeb4b981d950e01 0x1063cc4fc4d88f99a419212fb0fe6e9064f4bf4cd041221b12e30ff5af77b0018e4063c9138dd44f84d48f59a0192066c3be2752222fa0fd6e8734064f10c04008764104beccc8b809f3b2a196415681ae1f80fc77822d5ac0ff2e00018e142d063bce2cdc84ec4c88e99a4eec9c87fcbdc3e8dcceb1995cc421ad0fb12f293b47dc9e959c034a3716683ba3723ab47e3e22711fe064e818ee13a131239107f10b19901938478eca8509046a7b2a14e413662f55f22f75625a07a82ff2fc2fd2fe3206ae4ea52e3a23a4010a402615041ec85429044a6df721681dcfe98a04012676e4e45a42f80018e5063a418f932c063c5add9a528cdf0ca0cc0cc5e9c02e594013ea32800b7656040062a0ed0ba18b05365329064819998c1280be1f9018fa23d00b765406df72968143a3e6232239dcfea9a040062f819286f663826163412a3aa094f8ba4991dd1df8ce0ba98c89880062bc18ab062f44a4b95bed6bc3fa90a0100eba4705e8c18756656fd5ed6312674b97bb0b65428058d0e988f47a819267b41ec062f818ee4723616f60ba74280403a9d0410fb2231b23ae0e3009542705ead6edb36cca8e94b05290fd0fb85d08c42e150a0100dca95043819e8ad1cb9cf0d8c284b86d0f246c1743e92b04183a00b7436042e43f89853bdfd40063d01860746062c0e88e8018b40ab0639018a8333) (cond (Nat.blt j 14) 0x4ff5df59b4ae8a2402dd50c100b6540059f5085d6ea1281fe94329044c53f548c1f86c036d886011f0062913e9dae90e812760af062e58ee90a81007f06a1cedb955bdbd4ec8eccef9b9c18733bd001920064b81932065881b41a8ec4ec8cd819786a82b16a44e617a3eb13976c3fa23e4241717323b52793e1745ac8e8aed72e83a83387e4339447b11804e8d14ee4d8145ec7ac1787b62fe0dc764806a17a4ac12fa76ca52a057ec06a43f62ad23a5a25b2064a8192e064f9388ec5080cc9bc85d9a81bb14a002550d4111ec45e14c6a17a4ec1748532a0418633bd2b773512f01491ba0024c84c15e116a3bb0ba741804c81d0ea4ac10018f426d32a12d2a51e012e0b75418059ecfb4cb48bc4e1f857845a0d95ea69d7a4ac11e816a0dc7548040063f81922064c9d68e852d99e0fa8e94e88eedc88ec47ca7e95b04a808b4c13a2aa5a5229231065b85a59cdbcc18f93e70fc1f00dca76804ca29dba56c17bbdbfea7a04ca10f0bc876bc3b0060b8182822fca8e93b040063a9750ded9c8f909ec8a0df0ed5bf071352a55705a0224064e818f816413b263063f0192c4b01f24a83ec32012366e6ee063d019327b4220326232193dbfe98a0448d11b51b30f62253e153a4ec1b6dc85a0418232ed3ab00b764005ad8006394248f37666d3bf2762233773b06f71302a056b7af3377691fb 0x44063d02c21aa54e815b53e10764328057c80854a93b05bf12801b184e84f60ba53280428802950c4176e76c4074690fe0085422042e950a016a24e83150ea42c1b8ca42a041b9aa1ae9fdae1324ec1012f87062b02e90860155daea128176b854a047bc02a109c14e054a932a059cc7d819d6ac19005a457a4018a06e40db84280614ea42c14bc06201bad1bc4fe93209061aa4ca8162b3ab0169969192e8ca81b6ca32a0418fc01b951a4a97fa550e41fe95309061aa54a810095327042a550a015763a26226b6076421804066a0a94318042a50ca0140010c8441062e418b3062c4192357d061cd01c2fc57b7b8c943a0436e0ca014a9fe954090496ac200009540305991aa8e19298702152a42c16a810a14b4a47b03198806b343778196d74d066e5ec5cc5bbce3ee3ef6eb3732ee5216a13fa7a96e76af3e027f062e419e0066f0c006321304187e63e6a6062b818aa062a09fc2a54ca015a7e95f43b072a390ec12330d76328048904e13915c216a50e81b8ca32a042e14ca01b85c94b051e9e9836e0860163701e99b90f919d8f8c19aa4c19624802e9d48100a754305af93d018ac4e60b8621805d84fe8d95ded8bdae4b8082419ab6a5429195ec8a42ec4bfb2a152411fa089fd4b042c086a942a056f8d8c0523521289f818e101bf9af0ef0f9dcf0fd4eecd81dd98a80290c941)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x53dceb88d019795b37b74af5637bd0e4e95f93b042c01968064d9d892e43b82bc2a82cd8a10d1da19214ca810b3010c1db03801a727704f43ab231065d96c11f41a7d76a06199f80026188410a962180436e18a0173d0a20ab0e353d001aa90ba0f74a80076543041a2b0618c183977176f5e149cc403faa5017a8eca65490419bd37352f2c196b064cca0b96528047896e82e594e010638538c196d4d400a653506994c82413791e33d8cc19351ae064fc2e58ca0167037348192406489f817fba5be8ec15714d2515597065ed8b5c962a053a325ba8ec10019fe068b01a20060e1c9819b400a97350419294f75770db97280436e4ca0106296e7298e811a5064b19a1a90ab96ca3b040475067f90e6a595024136572d36807653280419323660003a58941060b9bf16b1ce819fa4350e157000db870042e1cca01436622620660064b81926ca3e92b0418f336233f7af6771ad561062b52bd7b436d486011b0d8e965a0436150a010d853280552e4ca81b85ca3b0419650db854806d724ca814b15e3c96e92b0437259601004363463427067f95f8029950c100a95470400740780b0066ec371d8e012a87244a82f10063211041c42b419e51e42eb43e43f064a41a273e30689402dd94411ac5385627f87666fe07e0b863180422772ac2ab0ee5e97cab5b8c06ac068f5c8129018c18fc467 0x49e007733c02a0c981066b0698000985210402a54801068cc3fa54a016f06e86e26f800954250478d2943f294a015210feca6804dac0215080113b76c77e3a8062ebb2950241eca843905e80ff948dda950e811ea1f126c0669cea006706680fc3a4065b001e9ca8e32b07727f8ec1065cc04f17e853a3f13a200875310431d4ca010b75328044a5bfc1abc0608d3e4197f3a000a853404194c820106bc11c418a7831a90b05cf01ab2271066d97c0183e0065320042e18ca014297aa0fe37606ac92ec1abb0ba8718041abf7e17f14e95795a357dcb8e95b056802c8d892d436e0c60135f0dc7628057b9491a063e03fb2de011e42895bf0095303054ea5028100a53030418a6062883b43f419a20087541053b043d133fb28c2410a50f9063903f002608441015b9ed1498ef4da81aa6263066a118818780ab2c2d4390193a012f01aa37b35253bc2620669d7855063bdbb439d886011bb4630db864804f43f061d5fbd395cad2edd843dc3d034e6065d46a3b2bd0ec101ebd484ee08f819a343d061cdfb538dca43c828d6cdde43b5fec02550c410a37f2b8c942a0434ea0a47257310a6061edfb4576dca5a0404397bd76f0bb76ba54a042a81960064f295324ec1ecaf93b05dbb29681012bdf912e90d1dc03912c03942c8196a4bb0b10b562a76a0b6012b9f8d2e50cddbc38c1a757a5) (cond (Nat.blt j 18) 0x1062d818a6063902d1ea1eb0025484c13e15750ba6418053e99e98b96f036d9060142a2bd2be330a8c942a049b969c81c5d1a0d7641804977366764ba53a04cf87902e95d82e950601a53c92b05506482c1064dc0062982d55e82d84f819f40190ea4ac13360764318042c8056f2310139d69418373e708ac0d905915b88c004e64065a006598bfba57f92c10a357a06684ec72a390ac1014f81b256654e54e44e35a10628c183553f060069cdc8dce5cd539cebc606a7b5009532504192233206d0af2ab11e006b10901b230689d9854b598d4cc196f0ba62180538538018a0060c94a5094aa85f4eac47203ac7e0169cafe98a05b01bb9b988d0fac19ea006a1088a9cea0dc45e81aff63f4bf481971eca8429053902ea1060112a0085412041d904201e95410904006be58e52e52dd5d4182906bec1a7f53056f52f06f63d6fb52063b53a5375385393fc061c5ab5da5cd5cbdb9c8064e49066a4cc55b018b3562a75c93b04436336443b67c2ebb7da84a04fc17af6bfa62811e70001d50c01062e158019b80679a553a4ec17d79c03f34b056e3ba154a58d94c14c5d89dc9cb81932066a00324c941739a84c93b0402150cc173b1f600ed81aee62e4ad4fe4ac063885dd13f10086431049d45a0cfcdd8193f3bd0085212052cd7e8dd8453853a6e42202771ff0086321051a8d8cc6108281 0x1438521a06a1724ac1015b16a0187f5f106dbd2a0bcdabd4bc3064d4d57a06de90e41b7643506dc4cb81a736ad57957f066ec1b81ad4b57ac19b757e0772f60e106dfd0b419c19ad7236fb06532b843921b04056a5a6061f57bd298bc4b57806de10dc1b7443306dbc1b6d32c069c5aad5ddab55f419b906c06952d52b5e9066d55f01d4bd01902fc1b7d062ec21d0ac19419ab7210b216e7ad73f1ff3f35b101294bc0187c5ee2825ad4626b05f2001a7336d06bacaa54a579c187b5ed06dadaad5ec19b752c7a73774a44b743506dc9ac418e36ff5b71f9068d41a3d068bc1a2d4367b500ca833047e7b23e4ec142d5f3854c93b047c0a9c06315645a0061dd7a5280c990b4bac5572066bd5d81bd49578c18791aa401b7243106db81b6906d9c1a6b6a55716a7577066cc19818de062a4bbcbc040ee683bd6e867fb7f9a5c942a042e948601015f418745e62ec62e47d00ba874055b81b6e42d06da90a41b6506d8cc881a676a156d6a3573066bc189f5235215bf06294591cd4536ffec930905df9e880254c84185a932a042ddfc9fc09e42fd0c03898b86d80578061bd7841b3f67f4ff160008643305cc0b98b9da801a7062847742406d813f16e8db01bc29c1881a30074321805d2e94e8134197c3a67b0841920b0418404f85b6061a0dd51009543307fb250e4162206ce19e13e0187a)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x15e33cc6ec06ab018ba62c3324e33fe4c8cc8c869c1baa36906ab9ba11c01bac568062f018ec064a0197ecb6e95b043f01af506b9c6dc500b8632052907cc6ac19f45fb5ed068e018302281c31d8860109f84ad1dec7e4aec3c01879001b2e5a35bf564065e8182e06e9818b66284bf36506aa9b9002e18881067c4d98d9ce46f06eb16c01bb0062dcafc1a2d068bc19e3dcaf94b04889db290e812b717a069b407b876b842a041a2bcb8e94b04057c5b84b83f3667062bd8856a819e7208a11fc89d4f418fd065cc1aa700b762405284e810f8e991f57d93a8ddd0e0182400eca80051c40730063d055795b5062b17f81b7c4b533b06a81ae96996a56bc8948911881b7e46606e8d69c1ba7694e97e01970062a97f0edd09437298a0107943f3237ff5f306a8d4f11c0ffdeddec5fac19bb066e51d0e809f08e518d1981a2b069957b979cff2153a4ac14210658b6ffa1681425015d56c54d818f64b12fc06f30e88a662083fc1aa032d37a2b606be00259855d16c018a75f906e2c193f43b33006ddd2c0bedadd4dc193d43d064ed55a206e891841b7e06de4cd81a7b6b55a15a70678c1d81cd4d819bf5a607f0e906e9d4d57cc196b52706d37100b7653059b836d90e010dc068ae550c4241066d06d0bfc50d4edfe800628d7d52b10e41b755315ef0659dbfc2e0cbd92e94a8115fe019b2 0x57068c978d7fc1ac1a1ca1d13c6b016d063d99a0db9de81bc9bc1b7a06f993fce941aea7245a4662064a01964066e84ecbfd21f6069f0029508c1542a90b05380029509413effeca429047c018686b0b85c93b04976db84a044a47a96a4210c86013e93627b71ae1324ac1067f90a0183643a921a0552a482813671cc615028112f001bba063a98f13ccde41abe6f80db8638055dc19ad638421a04d8d0c6a42c10eeb8ca43a044a8006cf56c97b9e23e23d1b26ad181a2123a4ee690a55ccdd976f706adcddc18e563733d2b8064b51ec1bb75e006f80dd01ab9062bc18f7066a58a01a65060f452ef4019f323500a4327048817e4190c82010054320046d0006ce425ae5ea5936f32049d3a90955bcdc81ab337367b138063858ccce41929688e88e46b9aa418e3148b431caf805ad5e9063818c9548ce01bb04e936f06ad1bb95b819a422a162061f19f87ec6f805ac5e856d62b0638419a35f41f21b7078061fedb250a81233001b355aa5e648f6ef1048d3990855acdb81aaf36f062f58bccd4ac01925588d88d46a81bad36c06ac5bad1cc1baf5b806ee03fc1bbd6290629c18bf063bc19a106be41aeb246067e48a430762ba1315f25f900843200419281af1ab1ba067a99e84a0888006ccd5a4db0ab818bb62d4e447506ec96d81bb636a06abc18a5062f4197f77f2bf069d47b005a7) (cond (Nat.blt j 22) 0x57e58d4f0a52a54f2535064b19f8e912951c019f4063916e819f006290a907e5bd13d0a1439d90a010d7642804eecbf5cf1b9018f03b91e4376625070941afe064f07f4fb0bf07a4b1636e816ded853090419f716f17b062a49bc006e81ce81afa5b63b93ba6e0064a19e8e81b8818f2064a952a50a81009542104dec5ccfb54ea54a8100e9544041b600e32721f506a321001b7b5f062c07c27c27b1f06eb067ac18bb4eb5b10679c187b3b452c0648d9d464e937b47c4672f673506bd41ba727d6bd4b906fd4ec81af7064d418a7067c451f6101aa900a54210488de880294c94106cf43801b07c89c40629064819c94a4ebc1af43e22f21394005ec6285ad0678c1877528078063fd9c49e024e537747846373106bc41ba32792771ec6e706fbceb81af372d06cd58d01aa526f06a274068ec18bb1a123a6bd2f1017ad89d6b019e20730702418240c1876069e1dae90a8176d01ad81c41b85cd7a58956a8196a1c18fc66e5253ab06bc1cb818c5899a018283f8081b07d818383f636f374075067818fc8253a0b1fa7e46ba4c05e86245a9066fdad41c01b4676ba52a04187072c06116066606098fd818fa66c1f7171372065881cc1bea5233a906bb9ca12c01bec065a01a7a00a8423058f084e51f76b72511325b26353f3843a92b04dadf8036e10e01281a27431060fcb30dc92344ec0 0x6db294e81316520a0436d8c60100196c6be3e45fa066e81a30066a8186c061f2192a4ac1062bc494bb57e849d4ad9fc18b3852a90b0614ea4ac176b853a0592e14e813e212d431520b04006ef59b9ddc1b375f33f63f76fd06d9c19656b73bd6ff070d55b8fd01b3977363f4fb070ddac419b37231a81b51ab581a63061d51841d45f8bb8ca54a04d06e0818a80e72e60ff13a1280fa47e403001c330658dad55b0fc81b377711e5069fcae06cc1873069857c5abc1a27069cc1a713d0e09a818bd0819f90bf1290e20e3062e40070c819626b456b3f106cd9dc06c97c01a260043206043d43d9d2ea0e81060532a90b0418b55f5135004310005060c828117cb83c92b046800070ac193b6ad5643ea06cbdda46ad7a5a9c19a9067fc02a151c143406800843240418af2330db84180612a48681841a90b041a6612cb85c92b057ac062163d064d1a982b4ab574fa3ac5e206688667752026453d4ad4787666ee07090f8c1b287626a0006543204e999cdfecfb802150c810b8643805d6ef17400864230419ae068685d818c1a6046a061e0190194eac1ac1985d0006e9d7f18e02a0aa124f576106c856f4f814e0192f6a13a74a84733e12a71fc6f76e906ffcef81b2373d064c419f3067dc1c360639c18a74f7348226541a90b04366332b07427a2781b0063a9bb09a42e150601001ba4))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1781a770659c1a2b0065420058f019fc066b9c810995e802e1508100b8546042e10860146606df4743c5b413f3af101aed56b093b50f53bc0181aec538068b19ddacc1c7a066a9bf16cd0e41b7e7b8638067e01a2656d06ae021706c1a60758e89e0e001c79066a5bed6c90e01b7d7b7637067dc1a2562a0640794247c18f16380019a86fa5b153e071e98d8197284a952a0610e54ac1432001bfd6726ae0fe2fe2fd27206695bdd8cdbc419f3069a50d96b819e373f76d0a856b7b73fd06e9c1b774fe4e973d4370776e82b55710720612682c1ab506acc186f1c02190941062d01ae04792f92ab063f9ae1c4dd138068e84805a992ea0a81b64c92b0592e14a81063cc1baf618ee086816cfec07376a87b106e84197f6f13f7071bd6a10b81b737ad62d066c419ed0698c19bd067ed8bc1bc606e8c720400a65200418f4063c94f97fcbcc4bd54732a5063e1ac963573ce891863a92b049ac07366a562a0698019ba069916fd6f8bc41bb0064e8727f1b52c1f04c0e064d8800aadeb41b7d065edbb4fcc1c6b5a442a06dbdea58a41a3f066e41a63401ac02e1908106df8036d91010db4218045538063b96ed6e8bb41bac064d8025884c143ba52a049e47d4507612a2019300db63280406220669819e2068e019b2067c01aba1252d7d4bd9aa0c0b8531805d2e14e8153a921a041d0c4201 0x17f0670067912a002550dc12f8e95f94b05c8c498197c06ce0ca8cb006ac6e8066fdcc57a15e41cb600985310548c20da137574072c01cae7ee3291f31af66d4a43e1001c35084d9aa9b9819bd72f5e6573072bd5dc1cb46b8072e05ad1b19adca51b90d1c956b91bd4846ac7c80070d181353356a96e5066f1cb97951ac1bb066a72846d068f9689fb81bbe06eb8b1c40ad062f01afe6750d0cd1b8889483b2e14a411ae6711af4671b113b1a1069c4187d16f63207c07f5230160818ba06bf15a05068f1a9db8c1a36359a019a44a053057d06ba11c81878061f121a0001c3111a99b884c8cc81a3b57f7eb06eac1aa1065c55072a419b972b5e246806eb5f9d5bd99c19a346a067dd9a42a402e1910136f006543004d4fb46952d061dc18752a71f8065c45ad0380070b9a8dafc5084bccbc1a3857c7e806ea01ca6066d9ca16fd1941baa7e466446723466622636d2324fa468001ca5066d5c9d6f91901ba97e3663721067cf2e14ca410e4067b07cbb24c82412230638c067f6bb066c9c904accac1a3457842a381ca25bb46106e99f8198019e4069d819f0081bf66e62f66ec2b506d98197006388bf1988ae0067e6ba066c5c8c4a8ca81a33577429072856e91801ba57bf63f065ec19ff069e41a43065ac1b731f2006432604a801872660001c27128328068c55d41a19f1ae1f841bb1) (cond (Nat.blt j 26) 0x51f4007806306c06b07977e06f94bd81c352fc731063f4193b065d41c2906fc58f8cc81aab964ca3b050cae32596810019c1d41a41a81881c81d8195c06f0660770ba63280402a58dc146006fd0bc4b858d19adfa0a72506b912549632a041ba300a3213041bea06fa01be62ee2e64a2061e818367a87a4063881c2e2f42f72bd06d98bed29803a4c90100e9624041c3e2f600fe93504bec3614860106f8018bcb85ca2b04becbe325b8cac17a801c401b1a06206106b2b862b00965430402e550810b95418042e550a010b954380436e55201070d41c33654a21b05bd41bb4654a32b069950ca41654a63b05952a4ec17ae7ac06cc01b703ea061a003a8c9416296f12e106fec18ad43e6f2062841c2900b8740041a6c1ba06f901bb206ef8193c2b22ea06088b8c00c1cb1002072f800c1bf30055cbac015ed4018743600661b8801572e6004581a2900f067a00401cb9012060f804419eb010067b003c19fb00e068800341a2900c068c002c1a6b00a06ab80241ab7008071b801c1c7d006071f80141c7f004072c00103067e400c19fa0026f301ad4190d30226353e01ad1bc01cb70679dce57c11d81bbb7f5302e190a01062674066c018a4062a050a95418051f4186986a954a04bd0ad59cc0150844106ebc1b253e70639c06af6eb5eb1149819e273457c072e4552719e072c91c41bb6 0x16002e1cc810b8731804182a061b01ce20fdb7380401d4c4016746b777f653a21b04183bec9fa6b041bba0dc8538076ffb2281c85ea2b0400bc0e50b70b50bd0e60ab0e70b90be0e40e20ad0ac064648f81b3e6b03336a6778474060e99f9bcb96529040259514177d6a6a9652090659690ac16a57697e71e9007520004014c80c100a4213041bfd06fec1bf96a0a964209041c2447d4a306eb8183006ec836e14e01b93ca2b0402e50c01072dc1bf32018ed3421cc82010db873805cee50a8187b942a041cab0d8720806df250a81061fc18e5002c81e41e82d52e418a200db964052cd2e72e7a92c14b64bbd8ecb6a053952ec18bf4b865db42a0400a50ae0ad0a00b007e074075842bc1fcd0b9521804026149c106ea4be99b59b9ffceedcfd0ec1821076521805ef818be87b943a0616e50a8165b942a041c6532b768712bee3190a812e44bc0618818bcec9fa4b0437194e01dbfec6a07197a8ac1001d01c82802841fc2902881d819c28c1a082f066306ecc1baf0b76528059c4aa836e54a017f57f32367ef2f02ff2fe067fc2e5c860163807584193806df01c743ae73b952a0419330873218041c3a87b953a04006d07d07006f07b07307606b0602e963c468007632204be06099941b7906eacbd0ba9fa4007906d0647c1e8181dfc1be62f70818a27e8061a11e4193a065d81bb8)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x44a44ec4804b4491c801ad5b4180b063e0606da0ad83e53e59fb293a8ac12ee5b28ac1094ec183d068d01ca4004dc1ba7568063c55b95ad5b15c0187d069ad5bc1c3954db62a0400ed8748040361d081343fb5d2010648bb7f2e281004a43e848c4c03fc4c41855e419da00eca23043fb2e2010fecb58041a29b53ca2b0418fc071e036d4c601141830481b395621a466f6001211201290fb0ff1230fa12a0f912b0f40fd6f00653776ea0a87bc4b8061f9bd01860060f01878064c8de81ce63ac7e265b3d4f9a1c2d018a800cb8550418750db87180436e1d2017e60769c1a2d06cd41bf706feca8cd0bb0e60ba0dc54380418e0750068881c72060ad4f7153a8ac166966b003d43cc4944903dc3ac3b9f374241b7c0a20a906de8dc5b901a05e802e14c81060fc1875299073ec03fb244106fc88181cec385ecf5a506dc81827071a01c6e070f02e590a01c96fa4b07a5be92c13ad0638c192f3a4b5c942a0400f40f30fc0ee0e70f00fd0ec0fe60db594e90ac136906dd05c9206fb003a90941a65310905ae9e061b018360786a27ac4a8061b8806ec836dcc20129b8c19217b107e06dbdeb2df214e813f25ba92c14419f3401c630fdb74805fedd2e18e8106d945b95e29950c641003a43c83d03cc3903a83c4388d80e36300a653307fa94ca41fa653290418f806da1ac01b9e891f81864 0x1113b0011b00feb950400c68418be002077a4016b16a1a31a01a61a71a517917b16d1a216c7019741263ff072c81ca40fb5a50699845b6060fd08c18ab76c073b01ce4073881ce07690dc9428043c8032e51c1072f0016b1681781691721a371a1019777917692418020b406aa4d005dc5c46885985f059c5fc5e05a85ac5d45a05b04881cae66b40032e5941065bd864032e58c13f9071f95fd9065d1b06981d9867419c1c70076e03fae6201b9eca6a041c720c03290941062896801ce9069e4016417116216117c16b17d5419705ca762ea6532906e7fa9a8100fb954056450198a81b01b419695b006e0fb5318041c9af01fc1ba60a51f1008062fc03fa618106f0fe8718041965064d41a02b0013913c13817416e38b065881c68069e9306d5c19646819c017016213716d13817313906584fb01c71572068d4c00a95330402994dc1073dc1ce9069bcfb4013f0f50ee141cf6006321504014c84413bf006531204013d16316216113413113013216c13b16d16913f16613a0ea6357363b972c73206f9029d3dc1d3206300dcb9104193900db98404036e55010db95380436e5c6015773f556600965320654e90ac1cb9ea6b041d55dcb070d01a6a121953a21b04294361c42016c3f61c6015760db5418043614c601061925c6882c1064bb63f2d681d8eca5a04f573feca20904012f13a) (cond (Nat.blt j 30) 0x17cd062bde138071901dac20032e1941641cb907af02e5c820107abc1cea4fc47013906ab9607ae48073881c97dc1cbe0f41418f3175074d01d3a7b442a0ee0719819fe132077a019aa953ea2b043dc5dc03a595417afdbfe96a057c400611e80601e61eb1ea07b1bf651b14072d01eb713506ab06b01aaa0f01c4c81a6a0769920db8658072e3a9ac10629c3fae1e01062801c374374721710668c193343d076dd0ea553a8ac1075b36ffa56817ab0b601a1e21b71b61e01e40751e51b34d198e072b81eb112f06a90c064f01aa60648116230f80ef77d0f600b8742041a6306fc4193556b00b865405e8c70639d2e8187b070c81c2a0fe965805990372152012780ed17f23933c0e7075981d3623606afa593a8ec1c85ea3b050d1cbe1f2592810121bc06d1ba1a61bd1b11b8063e17eddd4b43e181ca607aa449c1a7c1019345640dc865804192d77c203bc3b41c2f07a981d27074ac1cf70bb1be1620e5c86ea4b05e81caddf419ba006e86a06b01873a65ea4b0418bd073d00342c002e1c4810fdb718042006d468cf1a506552cdbfea9a04192b773006bc6b06c45dc6b881a71a51b3066e90c0186b42f06cc018b777876a141cee06e0f100b9534044d44d049a5ce90ac1072f002e5cc010699c1da3006a86845d46bc97c1867062cc1cf442c06cb2597a92c1066fc18f70f70f87218040 0x10031025fc004067980147ec1abb0051ed06de001421ea5a900510795efc019f0051e51f7061fc0107d8791ed40101bc6f6e7729a8100206d0658001f10606c206bdc00670661b41ee06b1e10691f11e31b71ba1e51f01ec0a1)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
