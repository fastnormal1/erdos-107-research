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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,true)],[(2749,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002e836e90a01002e036e8ca01002d836e98601002d036e90601002c836e8c601004d0372c8601002b836e8860100500fedc504012e00fdcb404012c12b00edcb40400a600fdba40400a412800dcba604012600dcb960400a000dba9404007e00dba8604007c00dba840400a600fc9840400a400ec9840400a200dc9840400a000cb98304007e00ca98304007c00ca9810400f100edb750400f000dcb7404006a00dba7604006800dba7404007800dc97404007600cb9730400ac00a98750400aa00a987304078036e998101c00dba6404068036e988100f00a98650403c02e5d8c100d00b97610400a300c87610400a100b876304007f00b876104007d00a876104007b0740098765040079072009876304018036e958100400dba5404000000ef04036e948101e00cb95604070032e54c101a00ca95304060032a544100f00e985504035400c98550402c02a6154100b00e975504024e00c975504006100c87550407c02e1d44101d4c0261d54101b440261d4c100400c965504000000df04032594010140087651040200261d1c100600987450402c021d91c100000007c1009873504018021d8d410040087625040000000f04021d88c100000033c10087523040300248414100a00921030402001884041006004210304010010840410000002fc10032103040000009f04000023c1 (cond (Nat.blt j 2) 0x49d7f9084241009cfe9084241009c7a9084241009bf29084241009b6e9084241009afe5084241009a7a50842410099f2508424100996a50842410098e610842410098699084241008fe55084241008f7e8c84241008efa8c84241008e728c84241008dfe4c84241008d7a4c84241008cf24c84241008c660c84241008be1cc84241008b698c84241008ae54c84241008a790c842410089e90c842410089650c842410088d50c84241008903f72ea01005f83f6ea60100880372ea601005e83f6ea201007f0372e6201003cc372a6201005d036ea6201005c83f6e9e01007d0372e9e01007c8372e1e01003a4372a1e01005a836ea1e01005a03f6e9a01007a8372e9a01007a0372e5a0100798372e1a010058036ea1a0100788372dda01002e43729da01004e836e9da01004e03f6e9601006e8372e9601005cc3fb25601004c83f6e9201006d0372e9201004b836ea5201004e037261201006b8372dd201002943729d201006a8372d92010049036e9920100698372d52010048036e95201004f437255201003f03f6e8e010049837260e01005f0372dce01005e8372d8e01003d036e98e01005d8372d4e01003c036e94e01004b437254e01005c0372d0e01003a836e90e01003a03f6e8a01005a8372dca01003d83725ca0100598372d8a010038036e98a0100588372d4a01002f036e94a01 0x136c9876539040279edc9439040277edc8439040366a98743904036b364987643904036c3629875439040367360e98762904036533eb98762904036333ca987629040373edb8529040362338a98752904033d3369876529040263edc942904036bedb942904033733098764290402fca98542904033632c9875429040239edc9329040361edb932904032d326987632904032e324987532904032298743290402ad98643290402ec98543290402fcea987190403212fa98765190402ff2f898763190402e49854319040223edc9219040221fedc909040329fedb9090402f52ee98765090401fbedc9409040323edb84090402ef2e898764090402f02e698754090402eb2e498763090402ec2e298753090402ae98543090401ededc92090402e32bc98762090402e42ba98752090401e7edc42090402b698742090402a298542090402b2987320904027e98532090401bdedc91090402b32ac987610904023798641090402769854109040233986310904027298531090402b9fca21090402b7eca21090402b5cba21090402b3fe921090402b1fc921090402afec921090402addc921090402abcb921090402a9cb821090402a7a9721090402a526e98721090402a31f998621090402a1271876210904027fcb5210904027df95210904027be952109040279a95210904027722e9852109040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x4043254dba2a04046fbac952a04046d93c952a040476987a62b040474987a42b040472987a32b040477470876952b04046e874952b04046c873952b04047146a876942b040468873942b0403f3863942b04046b464876932b040462874932b0403ed864932b04042c854932b04043c879642a04043a879432a04043f768542a04043d768532a04043b768432a040432987a21b040437430876921b04042e874921b0403b9864921b0403f8854921b040428873921b0403b3863921b0403f2853921b040429768521a040427768421a040435321c90b040433421b90b04043121b650a04042f21a650a04042d21a940a04042b21a430a040429821940b040427321940b040425821930b040423421930b0403f13ea876920b0403b6854920b040373863920b040371861920b0403f9421650b0403f7321650b0403f5216540a0403f3216530a0403f1216430a0403e2cba87590403e03b6fe987590403be3b4ed987590403bc3b2eb987590403ba3b0ea987590403b83aeba987590403e5edb7659040339fe976590403affe876590403aded876590403abba876590403a93a2f9876590403a73a0e9876590403a537eb9876590403a337ca9876490402a9edc85490403a2378a987549040323a98654904037b3749876549040379372a98763904027fedc853904037836ea987539040373 0x1016dd6c261eddac1016d56ba61e9dac101797b6fe56c1015ff5ff25681015f69ff25681012d7723a56c1016f76e3a56c1012c771fa56c1016e76dfa56c1016df6dba56c10168e1dba56c1015bf63b25681015b75fb25681015ae9fb25681015a75bb256810159e9bb2568101595dbb25681016a29f72d6810169a9b72d68101691db72d681011ed5ca1f729681013f1db6e9681014e6e3725681014dedf725681014d69f725681014ce9b725681014c5db725681015921f6e5681014b6ea3256c1014aee9f256c1014a54fae1f256c10149ee9b256c101496e5b256c10148ee1b256c101486ddb256c1013fe9db256c1013f54be1db256c1014c2e1f196c1014b949261ee96c1014a61dae56c1014aa1ee59681014961daa56c1014993f261e996c1014cfb6fe52c1014c76e3a52c10109771fa52c1014b76dfa52c1014af6fa1d281014a76fa192810149f6fa5528101289db6e928101281976e9281012f6eb2552810139a61e992c1013ad3921da612c1013a538a1da552c100fbfb73e4ec100fb7723a4ec1013d76e3a4ec100fa771fa4ec100f9f72790ec1011b1db6e8e81011a9d36e8e810129eeb254e81012c261e98ec1012ba61e90ec1012cd2b21da60ec1012c52aa1da54ec1012a21d254ec1010ce19254ec1012ad2921da50ec1012a5da150e81012e76d7a4ac1010d29b6e8a81) (cond (Nat.blt j 6) 0x437218a010dc86380429108c29d8860122a2241fe06342a0a91802614c411e71e30dc853805120a0661aa4d235443aecb8529042e150e01515000372dc017803a54d41469062e9532090520a7630804029d8c810a763180692dd8e81709f03f698e01638521a041e3b2e48241a6dc85a04cfaa16e4ac10a76438040190c081179c76e94b07a550c2414270a854380419508601ec8542904032f559b7dc85a043cbb214ca412ffa6b853a06e17252c12f71af648521a0429d906012eb16d064321807a550ca410003b2dd412b72bfcb7e95b071dba56c100ba75104371d8e013211a317d1c194c86010a75328050dd09f1d7a4ec1065432804371d52012e0010b4bf45a6b753a0401752f900a653404a0a63218050a40434583d03fb21e012a72af2e55f143f46947f4b54e90fecba8043fb2de0117f1671310e70e3bac873a043b1300a6532042994c2010a6532804029951010a65428043f6dda013b23ae00a753604cbcff4fa54e4ec86e95b041c029cc86010a64218075dba56c10670dc86480692dd4e813392bb0d7643804290c82012e9013d0ff92d90d90805b82d800001bc12b10bf0a65218043f721e013a53a1bac852a05e017efb6ff26c1017e7b6fe62c101682ebf26281015f97d76fb26281015f36bb2628101683b7f25e81015fb6bb25e81017b76fb21e81016e56ca61ee9ac1 0x4d509b9dae14e813ad76b854a04ab0a9840ee5220eb3ec0be0fd753805048f8f5d7a52c10b84bc00eafb2150e413f63ee0fd754804c0643108042f51993b029d4c601d75e93b0401bf3daf4da5495a807954bc6e4decec4fe428466d40b9542b03f5d92013241829d086012a32774e74a10e00680a00b306774b853a05d2e18e813a90a45828553bd5001ba07236e3ac3f41c1a4676dc85a069f7216810fd76280429d50e012743b24ac0a80002550d0106309207a6d42fc583b91e09d018000b9237239182992a429405e81b20dc8748041a419cccc1a0ced3dd9ca9dae56c136436c3a23be3ea6ae07132c0ae06563c00c8655043a1407130ec48cc307e2c2d48d40250c9410a14a40a0001bc029d91010a60a764280402dd91012f00b74218049bc98d2cd1b42b02d41b01fd058c828107f0a7410804dd5d214868100da47ac1d4284bcc2801812bc9a4000a7634041a4a06a0065310040194c8012e9e953109040254c9410a43218042e0290c420146123d20906a0791e3007f07ea9ee54e810610a7632804b882d08e88d90f860095435046fe9ee552810650a74318050d9486810001950c810a954380418003a5514136a4680640ad065e954209069ae15281316420a04cf429cc4201738521a0405a200edc8704bb403721d812c1a0b985a83721ce0166f2f34af62a16f4b92fd32533b))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1078622006a96a46acfcd6bdca89bd6e5dd96d42e82fc02190841ecb84290508c4d001950c011605f24383fa647c83f6e620132343b32900cb85305d888f96e97a859cb2839d1b11bbe550ca414d500c8542058d0032d910100cb546072fa1928106de86f95b041af73fa1e8100cb754044e4043f57b17d5a73e55a16fc0ac1353f75e7145e460691e31d7cc19948c8241f8cdc7e539ca004f402e55001cbe954a057d18a880bba4b653a0692e14e810640085325057b53f402e1900164b521a04cbf2d7a4ac14be010e50ed94a8100b864205d5e700b98bb0bc803a549414f12d2e4024c84c10094213044b83f5010aa432710f10f8142d82bc03e23b81ac38aa292e54e810ef0b03710ac10b84be53b47fe9542904c594828126d0ab0f40b20029d882010e0006520005380dbbfa54824143b862a07fa5502415f32670aacbe974a041d9d0e54ac13650a8743804188ae00fe9532907fa54c2412ed3670b6018c94e84f1598e91581aec1ac3f69da011ff0fdb878055a0dc9581aeceb0ed1bd94f15b95f969019c3f6dd60112e00fdb74043f6dd20100b765104812d2b2dba56c1202b16ac3fb5da014ae682b4ad8ac042c2fd92e14e810e7c85e93b043cd3e800e2c85e94b0438139001ed0a56f374ddd4cdab9e3a13bf4273c2a41c82a803765326ad1f253c3a03a8cb8e95b0449c3f5d8e01 0x5bd80372a1010db9548043721ca01e95fa4b042b4da16801d5086010109000001fc17af4eb46d46542f2b700ba95304489880ae8032e18c1623cbae98b058f17f03fc5a42a4fe82d0cb02984d44c4fd801ee6395f95f15ed1ef7ab4e74bb47f4694614374352ad4315f31bb76e2b30fe5fd2a71ba0b4dcfe98a050a828c916700652100559cfdd3c420a60b13290a313212e3f3007adea10d17c1dacac17e8a9002e188816a54e32350b70b63b70cb753805ad869b2fa54a81cbe862a046995a0371d8a01068069017907990b97a9d94aa97d01857c03d50e11811d97e98c01dd747c4682ea2e830600b76550402dd8c8166a0b0a6b654a042d950a011bb5a0016fc7850a5795d80a957bdeb17ac3c04980218c841ecb83290458d8a51bd0e50c41c02a88942ac6d02a1995dae14a810b300b86300558c8e4df58ed48681526069018956e46ed1ad0d50b508d6fdce97943a81b0817417c6b10a127f5e95ef47b2fd2f71a51a1fe943290402990d011ffcb8e94b0449c6b5dae10a8147f57176b543a0459bb2d50a4146f22d0be00cd94c16c86d0ff16e1ccc9e17896f838d0997a0657c1381cbd8bb96b16805e02990ca0176b832a050da9add52811a61f7017e96b86c11810a9088fe16d1cbd6e82fc184cc94b09d16f97d039060063211055dc4cf2e3a4ec12e817657a00ba6510592e0ca81) (cond (Nat.blt j 10) 0x41dc18287e37b97a94ed36977b6ed67f060880372a50150bf1cd8ac97d1a88361c86013ef102a6a5950a41ea65429041f81e406326260db9428072e7a92c10000000bc1060c92f92f19f19e847f77f533e33a6a86a40a7ecb865905a841ac6917bc7b8026278c9844ba32edbfe98a0418c036e1d0101d95b3230fecb9805fbc3fb2d60123c0fecb6805ad964a007526e0667f77b277a4e64bc33865da8029951410feca88072e99524176900db954041901941cdea836e1c6015436e1ce010db8748057acfeceecee4dfd39c1996b403290941b65ca2b0436d94e01252074321806a594ca41a6543290419036d50e01b96ca4b06d5328ac1539642a041a57e405fe632954ea3b05d01cb9a8803b725c146b00feb94051b18f1edcd2252260fecb8804ba46788dd2bc036a60417327344436e1ca01e95fa3b043dcea01d4c86015f3014a8bb036dd8a0100b7624042dd8820176300ba723043a4029d88010e96e93792e16fb3fb01ead0f120da7e85244bc4a647e2ea4682f06c7e18e8bd0b918f9d67866263813b1a50e15a64361a213a0db8628043bc5b807a9448a8000017c17b276d4a147743f2f372500fea940436e54a010db953804ffea6549056a43a10fe95439072e7a9ac10765218040194c9010753208041d50ca010db96580659690ec1fa432090406f37aa2000000fc11fa726468 0x100da76404369d0e012ac4ed4a7ca7e95b057ca9ee1528172d2770feca68043698c2015b5a6c543a04227c6a66a013613502952e4ac10da5438076bfa5681dafec5a058c7153a4ac10159e992e0ec10da7648043f699201dafeb7a04056a0e75686e4060fce91bb9189aa1ab04cc36e0ca01015a0395599b88183d3a26ec43a6786720db84280449807100a54f000eb95305afc6141982cc18647ff354a4e9403aa54417b672800ea655042cc2dd8f42f02e1e965a42b04391f00183c0be6bf5a35310e637f6e90e86e31e62300eb6314e10ec5bb01ea9bf81f803b654c12a22a3182f018715ad37336f2a10a50a60b7621804aadfa029d8baeb218a810a77a10feba2805db9282e9ba56c101e901e8d881889f418dad1be01e1389b0a8060e5fd002ea60c17bb5274fd37907a06300da95105ea818c191eb018240a80b77ee73606607a0670686324624224203e652e0ad5f406a1c1a41acb0ba259a8a4380b00706a40b107c06d001832060e1bd76ffa56810fe954804ddbfe97a05875b277709e01d01e8cf0d901881d818c1902c4aa95d10f8ff8ff0fe8f88f814a8ea8289fb94893e0dd1e9803b2a5815f15ef3f100ca3250418df9ad97292c1064102cc36d50a01662b54ca3b050bc29c19d9ec2a01cc19002419c29c196e5b28ec1063549632a041819c8006808034201ddc90a627f)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1062a418e829f8c8a465bf0db7648043ac036e5d01061bc183b060df2eba5ec100ba98104ce5e95dfc28d6cc6b419221e13216b127a30b002dd90e010b643280568002d951017807722f1062e4187c76c062cc5c56a04edd73c5ae2f816300b6534056dcfec7fdd95ea459002dd90817685b41a21a00018a30765bb138737062c8fe5d8d6dc589d9c18ed5b9735062c0fd5cfcfa5785a063e9aa52ccd1fd7b77a73c02618d411401cc84c16f76fb00763260468468d1c05f401d9090172576b5af2f117b2ea5b117d00cac1c56d84cc18e85b4730062acfc1ce8f916f081f87a21bc7b2732062b4fd1cf888002ea14c10a8521804cad6c04edcd88e5d80fa0bd9690bac0214c84116b42ddba56c100b76470420e52e022a5a90632bb2bf2b03a14e11b313a6711b40018785b012d72c0629cfb9ce16b04ddcf16d82d9486011f17ab3058579c18e15ad72906290fa5cccef5dec6d4026191410639802e18c8172f2321f7317a579cab8b1fa5eb0654308046a7db85a04de42bc22a54e116666b1ae011885af2d7a52c1fe943090405a71245a5721061f0f85cac64790a75218048956d8ab1ad9ac1d6e10a8116401ce04dcadd6e90d8b8005a16fd061e168c481bfc187a3e172b57f12a72522873972f73f3bd7271ed000004f051d11e803729c411bd0da760804369d86010da753804369d8e01 0x419341b2063d56f0485df018f743e7a81a77a22a5064c90e9e910b96e99061986a1f898997c17a089c49036e1920163b32047932f0790b8325cbfe98a05ee8fb08e81ff6bf2d68156f0ab2fb0aa0025b65ba776063c50d9e815061886903d059c01783711695fb43b77176f0f31271683a5775001868105dcdc05a018f9062d018ac062a8187a5be43a061b1ef9dc178018f30b757e0f31263ee0b8061c018283a40db865805b95dcf2e3a9ac10f216c77c4e04340f50f317a0018f2083e17f579d6d56c5dcddc418ee063b10d50c42dddfddec5f898507791b0060f45fc9f1bcc1a0aaccb8ac9d952bc036b062e818b8062d018b27aa3a27a4328063acb1436d159f883ed2632238061b0186850db02d819285fc32a3b64e21fa0680dc764805fedbac7b47ac7b007a80cc9c18ef2418b27a2063a58816d11b85c41cddc97905e50c9df05ede8021a77f02361a91a8728363018a52ad295d84cbcca801c18b67a27a624cf44e036dd96011c36dd86012d7b13892f17816e12a13f11a9ba07e1cf8accc814a9ac0c9dbe8b883d18a0bd8036e15010db753804494032dd5411af0060c4c836dd8e011938d1f578cb84be9ca40062a1de018bf062b9de8dd818a6062b03bc6061d01860060f002e9d8c11ccfc1a17bd6e569568c5c3b2fe62c13647aa1700ec1ef1330018a5775062f0dcc18a3) (cond (Nat.blt j 14) 0x1061d018627ec00b87220418d1d42815a419a1ecb943904d00cb85504187906194183500b85220402e1508100b9532048f952e18a8173d53f7313b83304316e10da62080450d8e0dbddf9e888a69ae0ca8100fb06ec3c8406a0f3372dafec7a0403ea1b95f83322692ec7c3c0029d90812c3c003e81b75f4064bd1d1ef81cc18a01e206546a060d16065d0196c46806481fb17d8785ff18a99802e402e9d801580150c9011fa3836d5060125c52f52323eecb932905cb84e993ad283b58ecb520904d918b6992e4ec10a764080439d92148281dafcb7a04c8c39a9b6e168100ef46b17a51a5ecc1a018751b7065850f403b2e0c16455ea0ee2702787fa1e723472a0740db521807affa628122f6ec53e53c27933a00ee46a1795195ebc19018711b3064f50e5600b7653047143a89b09d03d5489fd878c8c1c9843386224a43392e6768772cb5e93b05dad4ca81008a54dd38db9c03b41a35e04607aa7c186c1ae450d8182000b873204193f064dd0cc18eb7b75e11ac7e75f562b0a408a4f122c6fd1290bc1d73342f75fd33233300f2ca125064d98a97d17b17897816f90d1e81df847ec063ec18f9151890f819387ac7a81ab43275f99e98186a1ac2a9253c08adbf04a02f436e18e0114ca58fcc911f4ccc21e51e413a2fd54c80bd402474ee6fa21781df0d43200cb97505fa402e5d081 0x4025d9441004067a800c8ec0086dc00648dd781801848c90ac88c19b4065bc19356b96794f50f30649c6b8192b225512ddebc5f035d48601448d86bc80678c8b492ca4781c7a861e86aa0ed8748040361d0811e24e80fed74807b7f2e28101969b425064848b019691fd673308c46a88a12c4193f35dec6a55e418254ef1bb062b48b9fd5fa469068c06818fc657588ad0901920345d47f13b99c8b230fa6542904192d1a60659c6a037259601ec9fa6b048932e7e9ac16b84ac1b7066a419a30608078436150e0146b403b61c6015b27665680ed543807b7f2d681edfca5a046f9cfc0063c8d30e3d02213fa063d929819340db972805dbc5f55ac036e54811697f81f04e21ae064e06b0192217b668061999999c0193c7b47a87b07a67a25a2062a93d068037250a01cb9fa4b046e3b27e92c11f8066b141f77eb1e31b40d86538046c43b594e01d8ec96a045b3b7f2da810fed878040147004063d800c1925002065ac0065a1fbd8cd2b4fac032e95417ea00197c07007e065a090b9542804026151c1105c98e52acdddfd5e843579231ecb843904012f07400406b1eb3e4074076542804196c0649d8c52b418bf12a1e512ba9654390478079400658040989c30079cf806e019244aa062f059459878c6f801ed2ee1ee7eb4a71f07f1001951064f41cd03f61e5065e99b98891e128818ee)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1064c425b36418e13e442e060bd16800a107507a736475065f01920562cba53290402a54d810a9321805db42064a442107e700281592e9b24ec167d54197d5fb001bc1b01d01a200720780790a4063e94f0197600a84120418f772f065a4192500a86220418192a54e8164a853a0418241a77590624b023836d4a40a45bc0657fa7b2664841920b04198007506a0bd07e06972a469009542504a241d8c86010063212051b4ff940b8621804ecd6d14914b8bec18b059d8145325386ddaa14e81063ec196b7b95dd09e7f37ab63d7c180064a321a05068c82817400610b4075009532104a1018ea062aa92e18e813ac008632504fd5fd8006806b06907106e06400a6530041926064894b8029d944166700a7653051e402e9d50106594fc1fe4032e9d417f05301e426646d4a80018930aa5829d9541adf7356f743e3f800a6323058ea18a8152f3a27ed2ea0639c187f1e00d76218072ea10a414ff52552b4f14fb74a853a0418e843ecba543905caf2e14ca4100a86400699324ec1ecaf98b06e9324ec176db85a075fb29a81064c11b802950481061579ba3c92b05ed9db9881506482c10764108040101e16a86b95b040101871003061c800d24f700451498014186b00d0724f200f07026a00f0618003c1b93f40393d80359ec0319f002da9c029ab8025b8c021bf801dca401819e5 (cond (Nat.blt j 17) 0x106c8c02550cc10a75428053f16d96f16e02a150a010678c1a3b060b4707c2f706a00986250418a05e0602d4e4f4067a16c15f32e9042417a100a8416043067c802a084016f56fb0ba1800f8008543306eb210a81bac942a05df5be5097fb24c2412000e90ed0e2069bc4c84bc2f83cd384191c8d96818e92c1d90ca010064324057fc18b90064212051cc99c2a439d886014285b35f30649539d69ddaa152816a07fe062f818e20af854c93b05ba5dbb2168106793b23e4ec1bac832a0400e31280e969be4c7750ca1969c29d0ca01063f909508400af0e70698c2c8499a4250a864280418ae3ff1ed7018fc062a802a108815ed066c400be1201230bb0b00e47706f41dbc855a2064e818fa4bb48ff4600a7433051990c83a98ca013ee06199bd98a158117f0062f92064f82dd4ca013af5a55312bb0019720658802990c410c9002f82d41c52c10b400b70ac068e42a0193300ba84505bb02e58ca0100986370418b007864a832a059a6ea324ec1062b0007f0b10f60ae0a26e56e70a863280402190c41761375062c52c43cba8439041d55c818a8064d99901c800ef0f20aa07f0b3373063a52a8fb10d8fc018376e73bf2b374b862a05f81398192e4b800fec95055d4dfcaad48400a647e278473004321204fe9cec1d9086010800ad0ec07907807d4002a55081064d2a2e55281 0x40063c018a876077e5cc6950281431920b041a68bac943a04013d1621721ae06d00543210586290618c197500a85420402a15101067d439c3a002a14d810e80a83218051063c53c0b901fd8cc4802818c57b419eb62b0a756500a87400419fe067b80190c84106cd44a592a14a81060d0183a063e81d90c20107643180456700689002a10c8143a521a0610e482c11c50150e482c1954310907fb248241076310806e9724ac163a521a040125102f00218c9c10688802a18c010b60eb6b3005d84cc4c04984b44dc4e85e44d15065c14c51ccff92f41b39378062f9db0187e063a8ce90855b819f40aa300215094128193d00632100401d8c54147d5393c19e55fb331573fec86590403fb2141b4c862a05df026624a506e7620d1818d98c818e06b6004c018b7063ecee419036d086013bd0086425058c401204a64b73f857c004a04945ac5b84bc3ec4a549819654684b2062cccbd58c1fdd84183936d062fca1720b75428040150c941008542004fd00210c94157b5773254b25ef00854030419b8060c1cee18a81a7b843a05dae10e81529476737003f03f83b85885944983c93d1ed141691c01950801201b28060061ac5064ed3f10f92a03e9d8a014e6062a15b1ec0c9003fb25c173932a060cd5bc2e150a01003dc5801abe0e90ec069f44f4484f1641654ef7af337063941d508201)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x43594860167c06aa01b74061062e028d791ac01a7400a864204be0d5bc062f54ea10a8100a75300419b3ba7c93b056a01b2c068e8029508c1688062fe95324ec15af061e03b5d920100d764204ae5ab978bb7f2de811a90fed648075bb29681006f06c48886d06e818aacbaf98b04bb818cec035d50e010a0063d81b2ea324ac1b54c92b041a7e43a821a075fb2d681064f92dd7c07bd536e0a811ed00706580021cf401dd88019d9c01418ee004064fc00c1bab00206eb001f51ac06dcc5f86d86842c41f531f95705b41fa065e99d02b01a7c00a7622044d019390e763515c85daa10e81ec9432906ea3252c1001b2d1a71791b15ba17c078396bd9bc1a77130064d45a99958ec2d81a63515ac90ac22e97252c100dc9450418b3061af727f92c106399eb1ce01960ba8c42b0402a0848113100e4325041aa37ab6e31c01751a01721aa17a0711d6a19a01a70129064b858d8f81a3c6620ae0654208041bac063c429002a5518163a542a044b019a906694ca9506816be069d14062a9e99e82eb24ca81069f4016f17a1741a116c1a406b63c061a1306543180429950e014f84b553b660065a8025508c163b069062f41a67068cc010c8441067b0021949c100a8632041922137628632cba542904183976a543a0402950c81120068dc0298c84116e9324ac113e63a421a041a6c64c6908281 0x419b56790feda68059d99b03b5d0e0174db92a04022e6773bcec8f95b0419ae3f1d3a4ac10028828d2e42a108601335067fdd9402211fe06ec82841ec1e48b08b48a4d6286f406ae0198cf41c22069d1e89bb82b97c04e9da950a8100a5424041c37065b819f8067d019f2067c0ac01aa0065f01a7c6ee0a7541804029d498106382dd7252c100a7212057f81b28068c84eeeb1d0a815fa729063ec371d4e012f5c75e94b059a76ffb1e81ec8f94b0401f206e988848801bc7d57f1ba01aac68cc5dd8b068b17d425e4067b819ea07b07906b81b007f48807c41ba52291ff1f42656e10ba2818fb0a749af57edb9c1aab64cc019418ed0ad0085423042dd50e0106406ea478402e9d5c13f1069c81ce10e486c10d53724a810632320652334fb0098c7b8197f0639c180197b065e59ed8d53ebb7ee968163023054db92a0401fe0661f71e806df07ac1ac7e07d88808f07a87d096b45f26be06a890327764cba932905addb5ed7bb062b46ec5b0029d508106ba1ae0c06cf01a6a066b9daa10a813019e15b71578018a90d764180524cbad92a4c6816bf5f34c6ed467757fb24c6413c07c79019ef067b4316201e1e31ee06373c764062f85845067e819ee5e654a832a05daa0ca8106290b069803e40329d541006f01b706991bf1ec1eb1ea1f42301be1e86ac062c01941abe00a85220419a3) (cond (Nat.blt j 21) 0x403594d0106ca8194c420120186f26a2459419fd067ec19f97376ff00fca95042e02e42efb7f29e81009a01bfc26b2772a02bc2998c192c66b065b19c9cf81b2221ce81bbe36f764678738221534068c019e05eb0b03a7077641ac1a41a640043216041b251f713213306eb7fb20ca41ba4c83b041b6f1fb226101869067a419f50043102044f898d92948681009881bf627127a2b6064984665065999b1ce01afc64a753a05ccc1bb736873d67107006bfc7c42a4e819294c681148fc1b6c1fa23d138009b82f49883882e89a8188193b06e06bf59a5cd41ab57bb7bd071a1cbc1c7c069bc1a6d069a41a67069ac1a731e0ba5c93b042a14ca010a006784bc41ae100a5312041abc72e0a700a7316055ec029c8401b75c93b041b690db754806eb1cca811a66ab7a51a563e06463c008e49948d81bea2ae15981cb01af007e3757260651d95c1a32064c81c3a06cf81bba7ba064f019601836a152011a00bbfc94329041ab819a89c98182c3c029d51010679da8d9e55dcf40054192e0610ef57d06ad9c90023406f949808c4aa58edc9c1aeb079070d4193777737072106000a8546053441a2c064b01aa606ce01bb4064e98b13b85ec1bfd2e406ad0029d848106abdc86e9f252c106098369d520157100a74320419e006c82eb215281bac754a05ac0371d0e011c36dd0e01b74c92b0419b7 0x10ed7638043a35fb29681a54c92b04012c1322b27827a506de59d1fcc1aab06a9c3ac4d802bc7f406699b8db91ba41aae004c04bcac0aecaf44a4b94b88ae1c3e356627f186984066d4a8c1b6700a654005e881b6a2766ef289e01a7006e809e6eb2192817a76e43ad6ff00ab4b884b4aa9de9ba59dddb1dd89d5daa14a8177f069c41b731641a4062ac68c19bd00aac4acef9749de11341b7628688477e06e981b7206d880299084163a852a048fc5981a6e17706de85e401282bd2b51242b00076426049bd0e994a8174a652a059bc1b76431620b06eb21d28162a0669802b72af0fb2a320306ce5dd49a9b899b0025484c1066981a2e36c6ea00a80480ab49f4ad43e83e4ecc6c5db402a14c8106da84e0bcba6429048d01b6516c6ba136767065bc19e513e0095203059ad0c5482c100aa0ab4a9c3ecac03d49e070076324057dc02194dc1067e819f80a65318058ec35d8c60176a00a762305cd5cfc1b2d1322230659c2ed8065ec1b7f164139270138066f400f5065d0216074ea00271070949d0a801ba72a90ef0a006cbd367422176106267b76706cac2e4ec19b17d0193522a2803b720c10c19f4449bc2b5cf16e0196e853c92b049a019b906de48a4894026e070889c49f4a989dd067173e67876406ca19a489d4e81a36064c8c81db02d8eb41f5f07106f069a88065c0358c8601))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x154a763a05e07c64d763a069db616c106ad418ef071844d0f3ef79fa5bf44f4b944f84fc02ef2fc2fe16a16716816c3242f772d16f07b076600190c801064cd9b99adeec9ed6501d20340324c9412e306dd880075213041ab106aac1aad201846e01cb60698ca06e8ee9b246c12b500a621005f8c1bf73e972cbac752a05ce91ff71fe56c10e4069c5b9c3cb1dba4ac100598bcc1c81b598c9cce3051bd7261be7b906eb402e513e1652fa2ed071070e9b901c2a7b206aa81aa406a99a0dc852805b842e9d8e012ad7bc3e27340ed0bf00b88588bc4bdcba8bbc1b81a419272d989ebc19f3069bc1a6d7ab0708ce00d763206935d8e81edfc87a043fb58e010feda4805db9ca048436a14a0106a84013b13a2bb1342e806706253bcba832905a062e5be86d5eb41ba100ae4ba04e4bb84d019418018fe09ac4197a062a88ed8e52d9e999f06bc18ded0a84191e881b6c7ac175066d068caa41b702af072e01a3a06f801ec1dc9b01be22b52702b30688002b81382b52e32ed1320647de94921eac1bb306dfc5d19e85c088019bf1da9c1a29085ac6b8189ddde85fc45c419a91781752b217706f8402b413732b3282e02b62e22b72ec7a42018c77aa06df99e47fc19be19a9819b0129625070a8ed9ec1b90ab1e3c1a7c16f062d86bc21ae069981a647a07640c02eb066bc4a01b71775 0x43b6986010668c1a23062969b6e0e8106aa1ce6550c8241b83c92b05860c8281001c700631bd0623b136836936a06733e3cb898b430b8521805c89ef508c036333e33c069a037ac43a301a26b85c92b050841a6b064e40071b06e5e3ad3651b633c063060366336073a8d906cdf5ea06998b2be6294747e00db621807fb214a415f1216cd0d9bec1bfc7bc6b700ba753042dd4860106a818b1ad9af42a190e010db6438051bedb215281068e59e81a2b72106cac1b23b6c842a044f000718d654d94cdc6a4cf41a3d6ab00edc9304ad0182806fc8fd02069801a76064b02cdafd89801ae3a233a33b6133633353a31a832f33958182706fc4fcc1bbf068edaa57f91a5ed47081ab7064b5884192b6716fd6be34a6bc6bd069fc03a03363a21aa36237e48ce869c6b4ce1576d068e9bbd1e81826daecb7a043b698e017e4006321605a9ed4f24ac100cb92304f89db41b01bb93f2074941beb6a35b900e94250418345b006c81bd85ec86a7743b92b045a64b92b05acc1a76a6db54a05acc18a96b473b521a0401ccbdce8029d9181067d9aa1badaa40a4db63a06936d4e815a20628c0081b7c00333137066a00636c72700506d940101b6e00306df40081ba200bd85d8c94c84bccc8ccacd9cbd4bfc59df8c2881f4193b6737dbe40150c8016ed1c1cae06fd01bb07b400da850044dd52a18e81) (cond (Nat.blt j 25) 0x100ec88882bcea9ea9dfc1a6a06ec81bac066b90c99063b1d770ca811f30ed75480401ff1fe3a13a43a73b9074d4ec4884e94fe4eacfd42a4ebc2ac1a1d9d5c99060701f5d7e443e0da6218051b92fc36e14e010db854804de11f00372e0414b5064842a18c6014af072e01a72069e8a06ff01d13f01a600de88f06988ed45c29d6e4ac100fc8ea4290fb8ea07dc28c1d818fe06ed01aa477d627069f84b13a69d6e52c11ee1426a81f21f076b06dd41b6d2869c00a63a40a43a61f50a337e3bb6be62c100da854053c13bdda01b7206da862000a30a13a31f20a037b336bb216816a34ee293b5d981b7006da041803ab3a23a11f007e37907c0a1061bd1cedd724ac14793ab068d8506eb01a7c7755751241e976406db81b66a6b842a0437210a01cb8f94b045f45199f8037c1ec07937407707c7747692ba06df01b763fc0dc8328072e3e4ec12baedfcbaa075fb21681679001d0de0ddc4c918c1a2f76f001c0e80ef12d84e9194a06190180006f075e819ab064fc7001b81a7a06ac0193e066a86001c7b06e1e83bc37337437507236936b06d68bb58e1fa4408f069e41aaf064f419a9140071e81b4eecdc8dccdd01c4da078478879c1b0da8b72a0699818e20698ae1724ec1064d41b7776f068ddcec18e960bad8d9f9d0c436e18601075c8196873b4a94b01340a7610805cef69fa56c1 0x6936e0e817eb12606b84183b22f76db52a044b402393ef3ec2600ea3e80e63f206e95f81aa41aa14f30688c1b7f6626a84e4760060c50ee14a8106b90b806ec1cae67fb4c852a0418f32e2008e01cf00e323d4313e80e73ea23a3ba075b8388fa4394fc90b8ef8f902bcd89ab41cf606ae9ff53e018640a60a17de813b41abc064e01d92201a7e47353a7b472f19ef5f99f89ec4186206cc9385ccc18b6734071b82c9d2d4868174b861a0402e1d081441c819b1061cc1b630b2064fe9b6d4e81008cc8e0f802f93ac1be306efc1bbd064859999b12f01c6d060a6db20ca81322001ce90bc0bb42a3e23e30e03b30759cf842f88c48d82f48b877b9069e4b06f07a613982a0ceda981ab16637ae76466506f841bbd2ff060ec18ff0db72180598dd6e0ca81a7b832a041c304f70da721806df20ca816f7063e000738c2d82d4ee4eb41d610b83bb4213e515fd41a41d1dcc193106abc288cd49ec0190c8c106f998d4bfdee018bc4eb636a6b843a05cf0ae41ab506e9d3b29ad50e8177c27e06a981af41ff221223061a1ae402273b93a93b33ad074f48a42c4ee0edc8982d0ebc1941c1dbc192d392f1fb01ce506aa55e81a11dcc4664e82819018490eda768043b6992011a24e946006af41abf4ee58406f841ab17aa6f206aac1aa377906e8c1b7b066cd7062d5975db42a047d83b5d4e01)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1061f07b41bb66b11f34c5dc1ba6507bc1870a7db54a05cdc7b5d36d4a812621ee009b41d270fa4683ff4204210fe3f527426e3f70f92c97ec7be064dc1ae519fa423ae065dc2d5ff41ae9067841bf1060b0398de5b9018750b0605d01ba3142d0e0b6067e42dc2c4046826c074983e519cff8ffd0803f4fd09b49cc3ec3e0fecfd8a7bd06ba0193606b9057e8067801bf0060ac394de1b8c18744ba5c1bb26ad1ef17306e881ba406bca98ee4ac153f7b53d8e1086810e72e9b6e1281009a03e01d220f44633fa3fc0f926c3fb26f0f73f70f54c1bb411fbdae0384dd1afc67b913f6a2061d82e01bae6717e37f806bb98ee14a814ed072cc183fb6c852a047a40267073fc3c83c5180fe0fe43d8fecfdcfbc9b03d09903401bb10be3716bc06b9c1a31173065b419670708c1bfd7ef679066ec1aaf67b0a7061c59b9de98071a4cd6df214a81009941cfd0f00ef43e3f53f63f70f43f93ee075ec3cc9a899cfb4e06ebc2f0dbdae81ae506aac3068bcd945c4d88d98196567d06fec1871066e42cc29530db8528040073ed0f0fccfd03c898c3c03b4fd499c9843b8fa4fc0ff4fac9a0c16806ddc1aa94fb67eb84c92b041bac2f82e400b8540041c7f06e8def558c1cff06b8d1f01ba50b836b6b61c1db66a00619f2e3e56c1061a87852c13a76bb21e81648321a041ae8062f1a0a57630a3 0x1239069801bfc012c4595d164785852b44d56c81b351790dc8548041c2006d8a9ad486817a25b1b5dc92a0418fe6390af2addaecb5a0402b2584f58070f01c623a20e800ac0ac52ad1850f98444f90e4182506cbee4f24ac116900c94250418a51fa2018f9a7dc94a041c1deddd02a88add3724a814e8102060a81b3506ce48a08adf808a41b89fc043a2ac4504d0d01876070d81c62070f018325b21f675dc93a043889f42b003cd2aa00f953505ba41c330609802aa4384351321311354302a6061f838c1a320677fc06c982ac28d5e96a87f81b6e06da81aeea75c92b055fc3699020107e083c85068b81bea011fca944c892c61c4f848e9ae14a817b706fba15324ac143e0b80b106cbc02a212c42a2a71321c3084ad6901ae807d13b0e2063067d82e81c387337ff06ca8c5763cd3801d0b9dcc01d0e818ee006072cc0141ce00040738c00c1cee002075940074c89e44a50b10ad0a91cc9e0ff04949fd0884904a848c3c41af03a46ef06306ef85fc1bae583b1fa41e200658947f706c891077bdae418a07f46c18a41fb067b01bfc302d41a246436e10e011c0369d801843c92b041c95ac2be9d324ac17270d74218075fb21281009c41d2b0fe46c4234244251223f50fd2722783fb42015c291f41bb506ba5fb419e500b542504e7e1064e81bf40e4077e0c7ef06be83a4df1b9c1de7) (cond (Nat.blt j 29) 0x41cafa75b93b04187a26806ce804eb2f0301e0917e47e4a22f14a10639c4b01a6b070841db70709c600b932504193a0b20ec16b26d52ba6b943a046d818b7a7db94a042061cc1c7c072a818c187606cd802139cbb01c81b41c01c2300b9425041bfc06dc81ca20ea061a5d76e5281063ac1b733a80fd7438041c6c2697b0011ac1c11ed1e8b9c1b85cc5d0446f06a00da8640419340a652080418ac061f418731bc1f01ec071f46e0183636106fdc18b5062dc18b95371b006dc46b5fb004784772e406b0672ea17006c17106d46e47346c4a0096e41932062ac187c061c8f8c6ec1c30070a81c7c1b76eb060d46a02b04b499c192c0a7062f02a14d95bc1b7006591facae02a86bc04bf2e506c2e72e20682e417206b46d1702ea47616f0660671715c37250e0117db94c92b045843988079f801d084c1071901c60070e81c38a6b742a041a330f30f4065dc183b06f8c1973b84c93b043d09c03901a363a4071f0186506d987d158430bb5b10ee0ea0d7541804046b065064a0281eac8ec9a1d77252812af0bb00af12d91ac59d1cd1b91b12d4b841891b45a45992c85ad1d8d303361731061ecb061841b62081b224f706d996f82e1f844d8187c064e818e6565011a8b805952d11ad1b11b45a85a0598ae4b2bb3fa628172f060b81b380da643805bb418e30f406edc36984201060d42127 0x1004084f4010298372186010031a964de000d2d06a0e880081de4012a131a5063c44d81a75082f4b1761350618802fa2f9553d06906a81ec1fc1e81f46981c2a00fcb95041c2f38a070ac3d17ec4c41b3f7aa064ac606dfc1caf5ea061d848c192d06e8435d50a0100d7544043a9d0e01071e028a9d2e4ac1005f929468129179819fa061e435d4ca01)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
        exists_eq_left, v1436]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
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
