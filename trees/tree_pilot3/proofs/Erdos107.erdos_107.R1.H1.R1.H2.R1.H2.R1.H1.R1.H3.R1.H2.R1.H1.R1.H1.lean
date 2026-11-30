import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,true)],[(564,true)],[(310,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004ec21484201004e41d484201004dc19484201004d42d084201004cc29084201004c425084201004bc21084201004b41d084201004ac19084201004a4150842010020fc004983fc10c8420100700fedc504012500fdcb404012300fdcb204012112000edcb40400fe00edba50400fc00edba30400fb00dcba60400f900dcba40400f700dcba20400f400edb970400f200edb950400f000edb930400ef00dcb960400ed00dcb940400eb00dcb920400e800edb870400e600edb850400e500dcb860400e300dcb840400e100dcb760400bf00dcb7404007800c987304007600b987304007400b987104007200a987504007000a98730400b300dcb660405402a6194101300a98630404402a6184101100a976104006700d876304006500b876504006300b876304006100b87610407c02a1d8c101d00a87610406d80098765040656009876304007900dcb56040480261d5c1010009875504044021d954100f0087653040280261d1c1008009874504024021d91410070087643040000001f040261cd4100000003c100876330405c02d0c90101500a43240404c01d0c90101100543240403c0150c88100d00543200402001d8c4010060065313040100190c4c100000033c1006321504000000bf04010c8081006006210004010014840810000002bc10042102040000009f04000023c1 (cond (Nat.blt j 2) 0x49e0372ea201009d8372e6201009d03f72de01009c8372e9e01009c0372e5e01009b8372e1e01009b03f72da01009a8372e9a01009a0372e1a0100998372dda01009903f72d60100988372e960100980372e5601008f8372e1601008f0372dd601008e83f72d201008e0372e9201008d8372e5201008d0372e1201008c8372dd201008c0372d9201008b8372dce01008b0372e0a01008a8372dca01008a0372d8a0100898372d0a01003ec3698ca01003e43618ca01007d836d0ca01007d02a50ca01007c82e10ca01007c035d0ca01007b82dd0ca01007b029d0ca01007a821d0ca01007a02d90ca01007982990ca01007902190ca01007881d90ca01007802150ca01006f81d50ca01006f01950ca0100790372dc601006d436d8c601006cc3698c601006c42e98c601006bc2e58c601006b42a58c601006ac3618c601006a43218c6010069c2e18c601006942a18c6010068c35d8c6010068431d8c601005fc2dd8c601005f429d8c601001fc1d8c8201005f0190c8201005e8150c8201005d4298c4201005cc218c4201005c41d8c4201005e436484201005dc2e484201005d42a484201005cc36084201005c42a084201005bc26084201005b435c84201005ac2dc84201005a429c842010059c21c8420100594298842010058c1d884201005842d484201004fc29484201004f425484201 0x40330a98643904036836598764390402a8edc54390403a5edb543904033f98754390403a1edba92904033e33ba98762904037dedb9529040337a9875290403383359876529040333a9874290403343319876429040274fedc919040371fedb91904036fedba91904032c329a98761904036bedb95190403283259876519040268edca319040266edc9319040363edb9319040262edc531904033fedb53190402f998753190402f7987431904023aedc9219040337edb9219040236edc62190402b8a9862190402f02ed9876219040230edc52190402e998752190402e798742190402ae9864219040220fec32190401fefea32190401fcfca32190401fadca32190401f8fe932190401f6ed932190401f4fc932190401f2ec932190401f0dc932190401eecb932190401ec2af98732190401eafe532190401e8fc532190401e6ec532190401e4dc532190401e2cb532190401e0f9532190401bee9532190401bcc9532190401ba98532190401e0fedc9090402bdfedb9090402bbedba9090401bafedc5090402b7edb950904027427198765090401b4edc530904026d987530904026e26b98762090401aeedca1090401acedc91090402a9edb91090401a8edc5109040261987510904022898641090401a2edc31090402a00fdcba804027e0fdcb9804027c0dcba9804027a0fdcb88040)) (cond (Nat.blt j 4) 0x1011e32ea1da41011d91cfb661da41011d11c7b261da41011c91bf7261da41011c11b76e61da41011b91af2e61da41011b11a7ea61da41011a919faa61da41011a11976a61da410119918f2a61da4101191186ea61da410128ffb6e564101287b6ea5641011fffb6d9641011f7b6e99641011efb6e5964100debb7219641011dfb6e1964100ff32e5d964100feaea5d9641010c3b61d9641010bbb21d9641010b3ae1d9641010ab2e1d9641010a2ea1d96410109908fe61d964101091087a61d964101088fff661d964101080ff7261d964100ff8feee61d9641010f7b6ea524100cf3b729924100fe0fd7e61d924100fd8fcfa61d924100fd0fc7261d924100fc8fbea61d9241010c7b6e55241010bfb6e1524100fa6a61d524100ec2a619524100fa0f9661d952410109ffb6e4e4101097b6ea4e410108ffb6d8e4100c8bb7298e4100fffb6e98e4100ff7b6e58e4100bf3b7218e4100ee3b61d8e4100edb2e1d8e4100ed2ea1d8e4100ec8ebfe61d8e4100ec0eb7a61d8e4100eb8eaf261d8e4100eb0ea6a61d8e4100bb3fb714e4100fa7fb6d4e4100ba3b7254e4100f97b6e54e4100b93b7214e4100f87b6e14e4100deea61d4e4100df0de661d94e4100af3b7290e4100ee7b6e90e4100ae3b7250e4100ed7b6e50e4100ad3b7210e4100db6a61d0e4100ac3b7190e4100eb7b6d90e41 (cond (Nat.blt j 5) 0x1016a661e8cac10138e6298ca81013865e98ca81012fe1e98ca81012f65698ca81012ee1698ca81012e65298ca81012de1298ca81012d5d298ca81016ca6290ca81015d61d658ac1015d95ce1da54ac1015c61d254ac1014e219254ac1015c15b61da50ac1015b95ae1da4cac1015a61d24cac1014c21924cac1015961e590a810158e1e550a81011f55861e58ca81011ee1658ca81011e61258ca81011ddd258ca81014e61e54ca81014e9da150a81011c5d218ca81014d9da14ca81015b14d1da10ca81011ad51d8ca81011aa8cb0c6c10158e0ad8c68101585cad8c681011920caa46c1011894caa46c101180ca994681014e66298c681014de4a98c681014d60a98c681014cdca98c681014c50a98c681013de1ca546c1012fa18a546c1013d93ce1da4c6c1013c61ca4c6c1012e218a4c6c1014953b61e58c6810148dca58c681014854a58c6810139e1e54c681013f5ca18c681013ed4a18c681013e50a18c68101389da14c681013d551d8c681013cd49d8c681013c509d8c681013bd5098c6c1012d61ca542c1012d92ce1da442c1011ea192442c1011e218a442c1012b61e54c281012ae1e544281013add2484281013a592084281012f5098c42810139ffb6ea64100f9bb729da410138fb6e9da41011a0f8bb725da41011992ffb6e5da41011f12f7b6e1da41011ebb2a1da41 0x101c876dfa9ac101a9b25fa9ac101af361fa9ac101aeb21fa9ac101ae1ad661f71ac101be2a372da8101bda9f72da8101bd1aca1f72da8101ac21f729a8101aba1f6e9a8101ab21f725a8101aaa1f6e5a81019c2e5f29ac101a9ae1f29ac101a91a8661f29ac101a899fe61ee9ac101a821eea5a81019f99ee61e9dac101af7b6ff16c101aefb6fe56c101ae76e7b16c101adf6e3b16c101ad76dfb16c101acf6e7ad6c1016cb72ba56c101abf6eba56c1016bb723a56c101aaf6e3a56c1016ab71fa56c101a9f6dfa56c101a976dba56c10198a1dba56c10168b73ae1681018fa1db716c1018f21db6d6c1018ea1db656c1019eae772d681019e29b72d681019d9db72d681018ca1db256c1018b661ee96c1018ba1dae96c1018b21dae56c10189e61ed96c1018a21daa56c10189a1daa16c10188661e996c1018897fe1da616c1019876dba52c1018ff6d7a52c1018f76fa19281017de61e992c1017e17d61da552c1014e3717b0ec1018d76dba8ec1014d3723a4ec1018c76e3a4ec1018bf6d7a4ec1018b76db94ec1017aa1db70ec1017a21db14ec10179a1dae4ec1017921dad4ec1016fe61e98ec10169a61a98ec1016f96ee1da60ec1016f16e61da54ec1016de1d254ec1015fa19254ec1016d96ce1da50ec1013b61ed8ca81013ae16d8ca81013a612d8ca81016ae61e98ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1491062300329d84100cb761059883f71da010fdca68047c02b03514a110b653280516c19800676ed5b216222d31d4a810c75428042ea152016b198542190403a10626e81003b254c1da8e95b04628f0a301f37e0a46e5773eda8659042ea192010ba862804edd5b475f51e73f94fba76c95b06ddb256c1242dd90a0107c648532a05db2a16815405f559af15bd0c46869db252c16345e8009543507a550c6410fdca7807a54c824100b654404190c4201072b6ca85a05c318a14c68123a66c0189c2e9d8a010ba7648043f69da011b0438174da7e95b040369d54167e4e6eda543907a55086412320ba542807b6a14e4100ba8540405266a10fdba48043f6e9a010fdba78043f6ea601000006f04f8ccfc4f72e9d96410fdc988057d469c684f9cedee9b252c112aba6c95b056b43f721e0100a6534042994c6013f05f8985310907a54c4241bac764a05db214e810e801dcfb6ff2ac101dc7b6ff26c1019c3b73ea6c101db7b6fea6c101daf6ebb26c101da76ebaa6c101d9f6fb2a6810199bb73e62c101d8fb6fe62c10198b72ba62c101cff6eba62c101cf76fb2628101cef6fb29e8101ce76fb21e8101cdf6faa1e8101bc663729e8101bbe636e9e8101bc21ff69a8101cbf6ebb1ac101ad365fb1ac101bab61fb1ac1018ab727a9ac101c9f6e7a9ac10189b723a9ac101c8f6e3a9ac1 (cond (Nat.blt j 8) 0x10fc4fd0f2b7c542a044b5cd9ca14c68101bb9299cb64c92b043f6d92013032a19201b7c864a0402a19541a86e95b061aa54e814d6d44763426531a055b848c2dd082013af0002dd088141d214ca814b201aa5127b2e956b41cf42dd90201060ced32a0a813a7b4ca83a07b6a08641325648320a06d320ca8123b56f17a94c82415a8c8da53a076bfa568101585ccc1fc2bedb6a16814a6852a91b06d3214a81019ec2a8192df2a1a81864a93b0403a25e65ea5f062073f7ad4764303b86b86780fea928052dca46117b2402e1d4810b875280418da0fdb75804d80bb04f9bf1cd002d50901b5ca64a05c6ed7190a81b8fdc6a052b0042d7d9cc02f62706e0b9c972a0400ba00fdc9404fd45c4a14bc4ebd0d47002c5cdcdf96f1789cc403b72441061000007f0400000fc13ff3ab3a900da981059983f72a60100fda940403f6a1017fe4a30fd9818043f6616012e742b1650fdb87805d94b7f10754318042150c6016fe3fc985a64b043ee1d6010fd875807b6990e41b8fda6a0449c2e190a01ea64219040434a98543904500b8754042e1d52010b8541804bf006f376c000005f06a5950e413e762f0065437040194c8c14391b30b7532807a9950e41b7c965a043b000706f657b5a90753b73737a47a247b4373eb3af1b13a95f71ab6bb62f0b500ba876050f03f6a1e014e546f442e9d4a01 0x57f09d0594372a1e0110062c5be3743f07be02a1b256c10a853a003bddaea1681a85c92b041c5ce6a1b24ac113d194d85803fb2de010c03b2e941003ca8e95b058d04f8e8837b416900584bfcafdcb406321a10085320042ea0ca01eca831904772907642080402190c41428310a07b2a10e410ba84280405652b513c138002f0187b5747b45e006072856a2aa2662680b75428041b849992dd4a817be01fa1f99a9d9c59b403fb2d8143a0feb98805fd10c42c90d42d1a6432469c032a60414a20b601ef8014c84c17ac7aa7a256c007532406d7260a810b25245644f62f877e7384e21fcb5ca62a0428bfa9886410a31e001242d13c66766d145983f7206015803260481082b493791f74bd002ac9d10f0066300cba81044ddef59a19c1a89eddfdcff87182a8e0a9061ad3f94e92d90e9189191d909c9c996882ea1ca010ba87480530c3f6dda011a1418569003e81cd3c1e013a41f4edc1dc00ba85380448c326d00a8755042881d1398ed007fe0ba875804280183d4f45f00e60003f7290112b7b163663c6646767ab06d07e000004f041f0183e5354f146946353f52d4a942d77516d0a47372650ca87280432a1d2014355730fea87804032a1c8113010a00ea855043fa94e010f733f0bd01b898d18f14c93f89b9de9ad83c03d03da152a4ec1b6c854a053887e0037215410ee)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1dbfecaa047c84e93b043d47b7dc84a05ed001e6565064e88276ffa628113f0ff0e00f212f26df69528125ec42c03fb29e011e9a74c93b047e42e9d0a0163067a061e0062b061ac4f579c19340710720731818771e830dac03faa54100fec9504b0f80b9304a372bfa6c130372a1a01017886d0be81b18a992e14a811f10db7648043fe9dba56c1265dbfea7a07faa14e4101cd0186c1bd66e50d8150a4c6c1ec93109041a2a1724ec1a85e93b041c88f8b9036dd0a01b7ca54a0401f30648889c6b8b8cc8dc96e1b256c17be061d6ea3a56c10b40b8064915ad59deac3ad8857dc18371295b36b50631b325d73f7a579d2e14a81061803dc5b500f76428044addb72568176fe95a046b42001a42e94ca012fb6fd0602e506c060f4194876ba84a04189dae15281842a91b0550aa46c1543a91b04ae8fa8b060808628431a040060d818402a14dc15e9060a43ec1b5695ddc01d909010d76428041b81bed9324ec17fab84c93b05cdd0aca76db85a0436e0ca010db842806e1724ec1428531a0610a442c1531a90b05ab019ee0f246c100aa82e14ca01853a91b04194c4201831a90b07fa4c424162b831a04bf80060949fc18f8063d80194c8410065425044c83ec3e818bc07000b7653045b96f0a99be8f89da802950d4174ba53a05dae95281063b1cf5fe592e94e816f80db642806db294e81 0x13764019ad7b00ad3720db86480436e18a0150da83e438840ded836dd8a013928d2c40066a4da8ea9eb02a4186613d161066b57c018340ec0af01a8c8f41f03ac05f22785ee060c85c818fb0a813b604fcab08ccab9aa019215d90a6061b0fe81d12b9cc056a226a07b23907c2e02bc683fc03fb29410f312d36551db294e810dc76480405b67f60a2061a0fd89d018fd4da90aa8aa04dc18f70a413b517b97a8182e16e541c19063d48c08899e818ba1ac692a83a9be81a9bd003a50d417ad69fdc2ea1ce016fe52a063908d5b999a018203b000db760043fb5da011cae036dcca0107bb7ca53a06dd324ec133b7f30e9d7ea84a06a1324ec10018ed07a26a12d284c418bc6be065078060f8fb018f3259e8a809f979178018241642c198f063ac8987e19c018b01a241280381bc0181ba9c89e9117ee5a4312200372a5412a7337129b7ca84a05fc1d3294e81a74e93b04371d0a01dcfea7a0400710639818373e5263063b0032ea4c167227827612507212900ba874056ed6ddfec4ec2e150a0171be3aa3e56c100feba5043fadda0100953230418bd1f81ea662062885d036e14a014710b16e145aec02e151017bea84e93b043a8196813e1fc62f060cd4ca442c1062a9ab131f33640dca53805700dca8604032a14410bc1bb23e56c1fec9109049e610b246c17adfb21281003fb21e01) (cond (Nat.blt j 12) 0x1087531805ac018f2064817c819e700edca5055f42e5d4a013c3e1d4a010087524065d6992c1975a43b04e90192e2736bc3661b8dcfea9a07fa990e413740db752806dd7292c1061a802e5c881525972a31b046064790f05b0063d06295a8c18f3065d96ec90dc9528054a99c0eb1fe87064c95c158a54a8c6c10d8752807728c424137fb96ca3b0510b96428040065a41961065bd6d0372606015236693a57f30dc98280662990a81633061ecba403f728c1fca643904372616016b80d86428049819d418bb063956d56dc03b725c1985a32b0616590a8100a321507728c8241ed9643907b2590e4100dc96604db6e3725a810dc6428043b61d6012320db875804dbdfe616d90a81b64ca3b0763b2da81d8fcb6a07b2fea6c1cbfea9a0763fb1a81fea310907193a8ec1009a07063fc19300bd37d064d8ab41b1dc5af589d6066f188c5c0ef49bce8418677bf2221a70bccb8e95b04b444c0e4c4a02fc032a15410eb123a54c93b0729508641fec9319052b13d018e20018f9064a82dc19300669019a2061edf849a9efd8e419bc67d3ed1f51796fb060d47d05a8186127353f06676b6b76212bb40687b2550e413a024032e14c137954df43f6e1a0154a0db7608042bf6ebfa6c14ac4724a652a11ca3e55086410fd5438c4a018270e607406f06e070d7ec84a04016239cacdbcebc02e1d581 0x50bc187d4290b9742804a0660a20a900975410419b3008752606e57292c10ea5efec952190419a42e50732ae0a10db9528065d7292c162e3fe0dc9728044c42c16ee16e592816ec0019ee6332c18fd4028419f01211282b62b75a36e9425061cdcf4b981a382ee6bb4a306487e9950e412ee2f20dc965804f8c03b25941ec9fa6b042abb1950e4107a53acb9ea6b0436e1ca010fecb8806e1f196c10019e40679819b16ab6a74a52ad23137f37d2ac069b018f90fe73b0c2cffa550e4113c13d1f4011e432a152011bd2f5061d87c2df2a16810019bf06785cc029d90a012fc178065cc72a72a6069a1bed9cc7f0029d94c10f76b263637800ba872058e46e01869582ad92a54e8100e953505bb4bdc59018612b2134271fe9531904bd06896806900066c97c5ca401d908810c974280419e25f10679003b728c1066d41bd7e17e8ad419ff6e26221e9006542304cfd037b2990e4164e90e9855ae4130639821d50a01068d8accab61ee596810ed060fae325968101bf8a9ce981a17f1c806dc1a7e5fa065b8196c758642a0430730722a33e1061ac02e614810730686fa06b7a2067d41d01c01d41ec1dc1e406fb2a43a36fd1b4069ececcea43fb6160100d985204036e148106406f0670700019ec0ba642805199a8818ae974a63b0405f423d280065f819b05bf2a466b062cca981a6c671)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x15e106e12700ca643041a2c068811e8fdbfb190e416697af0fed988050e8365d4a01975ba4b04185ca590681635a64c31b0765bb0ec12c0068e1ac9cb819767b61207e2007642005dcc19e3007632005ae0361cca010d87428043c449cce01994e94898f803298d410b00f906cd819ff0feca9804fd019436e616010650fc00ca313054fec31090763ae5a8100db96407aff2a681230d8feb6a06d93b0ec10036ff0659de9c3c4cc1aad346d46164037299010ef0fb0fa3d90103366fd06594ce1aa516ab062d41aa07b57234eb067d41969cba65390729950e4133533946b46943d069062e43fb262011c3902e594a010db96580659328ec1652a31b04f8bfb28c641010f9bd0193c77c0e673a066a81a71cb9643904ffd5f436e5ca01066f03b61ca010b45f5d8eca6a07b28c42410b8001a216ee064d9dd8bfd9e80372a50167b062959dc1a703260e066b00eca940403b6a5010b80bc0b9cba643904be41c50e8037299810dca658050aae3729a810629438c26ed064ccc84c9545565c38180b157165a6dc01b98192e76e0b872c065c8197c66c66e0ad0e32f400d87540438d7e50c41af2066ec18bb0d85108042e038e6168c6c1eca32090438838c39039439839c3a03a4063f067f019fa5c192906406b91c0ad12d0b21342e22e32fa7275af98a431a0402a615410656f36f1737 (cond (Nat.blt j 15) 0x1a74c62b0407f46e25a6067b9cf0196606cadb8001d509c1169700150840107a98a742a06629d4a810098524072d908641cba743904ecd29c036e9d01067c059818b2dd50e410600727b5edfcb7a05d76d92810ed752804072f064e5e8419e90b8579067841835069bf2e9886415e4069a8ee72e99524156d241afe6f972b0630dca94804372a4a014f17e306be97bd7ad7944c59b59c41a7d069c41a3f068d43729ca016b46b26b066e00d98240448c25d08201392d3719082416e9a75c64b04eec03b0777066fcec81b7806bd9c94192f6f106de9c8db4eb7bd0fd07b12e0ff6819354e70ae705941a6b068e5aac021d48810ba852805206e11b95ea51e4ee199dd5298ec10604cdfea17192c1001a347b86a406bc5c80192a6ec772066e861c50d98528052ad1c5fd72e9d4e41ba5c64b0491c07b46a0068c01aed6fc06499ba036ea0a0182a541a041ae912868de019b6cba543906636e96810dba528043b660a0100a75220767b29e81ca754390406f2063f1d9019ac1c19224b407b13206898032e98c106b89aec372a0a01634feca63907b2e98e410fecb980403770e40620e66ea0dca95805cf419a57a306ae9b85f4030e495a642a044a83e01a30119c1ac03d406bf73b0668c1b3e6e9063cde8419f16e75109d28c36e606010db982804036e6081481981e44984b436590a01 0x10875208051b44cd5b15b8019480c1ca6520904e1200c1b2a760546c1d6e992814331e7069c53fc38c006cec186c06af018ba06bd01be61298ac1849752a05ad819346e62fb698824197da65a053883f81cc3fb65e010f3529241c007ac4ec4d5c03e83a419be0f9061981ab6062d01aee06e8d0e47d261698ac16af2002150841a96542905af4498361d5201cb96219047914f54fc192b6bd00ca623052e83d81ac39c3b148a13658a8106801e91390b5680f26a81ec066d8288183e069f01b7b06df41b20008542406a59086414220db964807299086411bd00ca865054d75fb29a81064887bc0361d481edfca8a043fb5d601001af877a4ba0e707806db5df019a67687ee068d8183406a9018a206af109c032e994106f06e1245bb00a6320057901a2c06c0608002e98cc100ba63507f2e98e413b2e8c4241301ae006af81aba1bc0e276c15aa01af06fe0bf85a742a0418539c36e9d6010ed9858045d531744ed556140772065f0187806ac8021d50810d98548053f138018e0a75c62b06e9718ac100a75420436e95201001b3c76b065d5cdc36ea16010dba84804fd1eec1a233f606ef05c9d9d29c2d0186f06aa418216ef852a31b04684d1626f206af81abc84a752a066128cac10690db9848052dc36e9d20173a00d9842043b661201edfcb9a043fb612014bad8eca7a07fb188641)) (cond (Nat.blt j 17) 0x1642a31b0418a917a0dc9648046d03721d6012685b97b506dddcc49a9d6e5928187b964a051d09f55d76ffb22811ee00182b068d44ed7b41a3b5e71b6792d849c1c818e306ccc193106dac182306fe81c2006b9d2ddb563181ac2064d48981b75106a06bc01b80a10d8541805eb4006e903728ca01b9dca6a041af0652c46c4029950c106b87b2950e41b9dca5a0418211a906fe12bc78c18bb06bf6df729a815e2064a01b62065d00218c8017fb2325ba8ec1066836ffaa68147a0fdb74806e3729681b8dca3a05d2e0ca812e206dc5e94006dd81a3206ad9294186c06ad129d2a158836e152010db874806e1728ec1064943614ca0106db363b25681a6542190655328ec10b954280401720db9758045aea5d50e410670666bb06ce45b05cc8a9bbdd941b2b011e43a957ee067e018a606bd9fb01be352c0735b0067f84e93063e0186662e06ce01aac16616b591d16896a81e45a45bd952e8ec10ff28c42412276ec76206ca00b9eca6a04ea019fa060f01aa416a7e8b9fca6a07aff29a811d3ebb7f2a681edfb98a043b6592010ed8718065b6e8e8173700187a06ae018c18e806c88193446d0fed878043fb5d201163d8eb65a05d3618a810d85428041b3376701ee93e81855f84a01e019ec5a200ba765041aa31264660b700654270418e006be8187206ebcd06c89d82a59486411f2 (cond (Nat.blt j 18) 0x129ae52a836ea1e010a86428072ea19641013b418bf06aa51c41b39cb9543905b901b32066901be4cb9521905d941bb7064ff2e190e4142432100b9535072e54c6417e63e8cb9310904006fb93f41c63065e018e4061c8187006ec81b2c069f07e13fc294183c0dca8480596256fb29886416b00f7189a93e1fe8183806f91cd84ac68837261201060fc21a2063d468d4061944ac063084ba62a044a43f6e12014c007e1674d7fd46b506bf58c41923070e9df49e41be57f3201833301b270e706ecdfc49d8183124706ccc2c42dc5f4db09f7b29d0e41dbfec7a07b1d50e4100dca7404371d4a01001c34078161357e4e273063f5dddabc1bbf7ed0b8742804182c143801bac7ea26f060a81b204ef062d81afe4f1072dce6a426d061901a6e136177176063a8fb85e04c8183a27617e13112d167001c340618c1a6d060bc3f6e62010fdba880588c4cc18e7001cc4f085f424183e1e64be2a3060c0485ba64a0450fdb858040157c41c0183d0699c4bc18e317016f00dba94045c06a01832001b235fd16d1a7dbfec9a04006c1354e4062ac1af34e6063c44eca642907b2994e416a16771a00ae7bf76906ec400709c1a4182000dca84044c418a706bbc1caa060cc6ec1835068fc18ed06cbc1b3d070a85957d4372992014d7d89dc1a642aa6150a414b906eb52bdeec2c12dfe9908641 0x51d436e4ca0185db93a043b614a0106ac0dedfc98a043fb69a01015dc196906ccd3ec1be37650658419630659de7d7f1fe4183106acea16e4ec1a54b93b04e2178018837150a0125edaecb5a076bfa6281ecbf98b041aa3dafec5a07153a4ec10048836a15201465581aa50190db5428076bb25681b54c93b041aa1013b01bb4568064e0dd48455480567066ed7fc1d26067fc1c3f069ac193906c8c192378c95f0605660664eb06ecc19f5064dc1847ed7f5c0db953805db6e56810db954804036e55012a906ac4dc32550c641c9542190436d4ca01952c31b04990019508810a7542804a42fa7db95a0419e45bbcb53109048d470eda76804369d8a01daec98a04b7f200da8540402a14cc10036950a015e776a542a0436e9ca010ed762804035d890100eda74041bf1da5ec3b05ca94c681001ce3ba6c53b054ac1cea0678c1c23068bc18fd06b9c18e700db97404ba002dd944100ba65704032e95410097653054972ea59641063cc036e61810db8718049d02e01ae7065dd6ec036ea5414a606db81ce35dbe81b682375917367b6060a01bb606ea81a6a069981a6806990014c40c15b4a76dc5b06e9bb16c1cb95109043fae9e01eb9fc5b049642951b061ea592812cd0da8648076bae62810feda78043b69920166aa6db53a04087a642a0451060018e406ab81966072cd3c72ea54e41))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1114b64c53b04bd088949190a4c6c101206ce81b3c00fc9550769bf16c1da6ec5b058cc3f6a1b716c107a766071c83b61920186db53a0400608c1ca307598036e610133f062881bb2424ecb865904193f2e19641061e01d650e300db870041bad074b83d836990a010fda6480520ef1b50da9648045947cbfb258e41b96c53b042bff14c424106ca43b76a7f16c1d86ec5b055ec1bf3001b7c06e897881a3667a076841a7a072e81ae6066d01b7e065f82e4e802e82ec19b27d0066c02fd5981c2e7b007d07ea6db95a041f9f07fa76b95b05f701ab434369d0a010a60a70da7608041a01b60061e81860063e01b2c06ca81b2e06ca03698820106be69ae14e810dc853805154db93a069d2e4ec13e0edfcbaa041bf03cfec035d51814363ead7ec95a041aee4364aa437a6b842a040075ac1c41bd6d019a606dc019700ab47206691100dc9840419a10b053706ffc1d7206985e84025d954107700a7544041d429d4ca0106fb029d082015fa638c95420904f81094372152011613b476b00c9755072e3e56c106b9c3fb2ea0174db93a050a03b5d0a01daec87a050222edfc97a04fb01abc001cae5a5065dc1b6100dcb9104036e548100dc95604181f065c01fc1a3a071e94981bee075841a30770065c819f6005321505284b00da87404196a36e56810630a85328057a50e04c82e32e148641 (cond (Nat.blt j 21) 0x51f40076c01b0ea818e5435076c81bfb670076e81a7d174068f4187d0738c1ca342e671420360001daf06b3a94342fe076c41bfa099bc5cc18ae060907c41aae06388df00076b81a84d4ea01db006fe41bfb63716b06aac1c7b0c1bf7682064f57c05bc18bf16940d8d30b800206fd9906ff81bfa076b41a45a91b1a071e98d81a26077dd8d41daf06fe1b70e9c18e2144b41b05bc186a063a81976073a81cbe072e01b7e18ec4775e1390682c1c41b7c061137001dec076b01a07a81b3b06fe45a4021d90410076426041cff4695d8cd8c84c81a2312e077d01dac06fd5864e9018bf0db8708044c04a41a04b85841866063981938065c81ce6072e81cb406de8014c40413ac6e400d7653044cc036e9c811002ea58012320690e887a962a058070ec0071c0ca08d84c8ff14e1506806dc01a87e3b5bf16c177f0ed642805936d4e81001bec628077a41d7f6c4f10f9d701c6c069f01da106fa8e06d9018aa073d0498de43fde06fa01fcb294a0192e5e1b95c53b07fb254e41062b8fd84e0ccaa36e5a810db9628043b6a1e0106c1ef061d8ec96a0403b14d41962c31b04be8006efc02ea1c4106f981be2075d5113243400cb865041c61075d81bbf06ce4187f0e55fd378067b41dbe5fc00cb95504032e54c136c0629c4d0182f062bc1caf06d8c3ec4d6a5ad4ec1a64b53b043f0b 0x418e15e7729531a04ee01d6047c0e87f2d86fc5b043f61ca01001daf441c81b35079884d8c00dba5504cf06880372e84187a542a07b2d50e41fcb5439046fda901838069a8ec80361c8813f5edfcb8a043fb5ca01fec5439075dbb16c1001da406700ba9570402ea5401060f9fb19f01e2306b806dc1db3067a82070e1fa8183c06ab908818e8327075b9af419ae006d81df6067f42806c0d82d5328ec106490196606d901d6206aa90edf88e9c0075fc1c6b3bf135067ed9e41d950a013702e0077e41abc1b3a98421904eddaa5abc1d2b008542604df41d6a065e90e90f50f0013312b0719c19f736d073dc1ab906adc1ab506acd9d57e59d01e3406cb41ce1138174641d6d06c8d59c183d0d75428041afc1a5cbae98b072ebe62c1344fcc9802ea15413270a854280402a1488100da850066150c641852931b05bac6982cc3b550a0100ed85404f122525fc9310906ebb262810f0d7eba5a052a80070e019e8079073a01aaa66666516528182e177060a81d6c5ea0a65428042941cb70ff00ba867051ec36e98a01078881caf06bc449c4a04994d41aeb0709c4841e3e1240f907698384388480036e94012f613c0ec130cb5431904029d89c1074b04c5afc193e074884985e84d2976e4e8100663e1d8f402ea54c1060941db40701f206d8c1c21070941f00edfcb5a075fb2d681)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10b41aa76a854a0402e9d8010dba76804029d8881072fae9f256c1065cc5841c2d074b41be716953777016a5ac0a900ed874046e45e05e40077d42301d7106ccdbbd9cd1062cc2ac1ec4bc2c81cfd001d7c074e81d3667206cc818602290b6068881a3a0698831823c1db6065e819324b54e3001dfe074d41d396710b5069841b3106884183f228068e4329d0a01101a6e3e446f079b41d3606bc01e2f060cb2b6e5a8100db96204bd1388bcd39108c0079981a75071fc1a61224078801ae7074bc1cbb0729402ea5481060d8ff41afa062f81934064b818f8074981dba076a019f200a74330419b753f06cf402ea0881b85ca4b041ceb001dea06c0ad19bec1e65079841b28069c018361ff6fc071e81dfb068c0fadc6b887b542a0402d950c1076c01daa067d0329d4a01081c7d060bc18a706bcd19cdb0006c901d741fb078ec1a623a5066b01af0060a0fb528419e24a64a7001e76077942a1afd98daf81ea01ba06ddc1ab106a946881db7071ec7d47d01a7b00954200418b6065a02a550a013ea0db9428041d224360769019be27b2e50e41250b4e071d41aa30a872080436a1ca01daecb8a04400a8722043b69ca01001aa7071c41a713e2066dc02590c41b94c53b041b27a7db96a046ccef818ac070c01ba23a05b2416530a04eadca504281b94c31b040075d86a86f82a590a01 0x42994ca01072dc1cbb57276b853a04006cd47e36bfb1e814bdc76e95b04007cec02a1d0811ad067a41ca101d8c98c1e7b06967227506cd81d2006c808ed7e41d81f3b07c8c1bf20db7548048ec5d81bfb078ec193106cb41b2f06ccc1bb7503c43c81b292f8066fc19e7279071fc882936e4e81683fb59201183fb692011e2229071e2e9324ec1701d3f00cba750402e9d00106b066c532141e118c5c006cb81cf806fd01e34066e09c819e006ca01849b43a81efd26f079cd9a8d065c0192a06c981b2c06ec09906f4036a19010da7648041dac0da6538045e8e8891840d6532805bd47cb8531905100196a072901ca606176a853a04022d7eacba5319041ca174a532a04037a00cba87043594c601648531a05d294c681cba853905d2a14a811af185ba6c93b041c620718038ce22e001af93a41b177dfc95409040d6eb85a046070fae9724ec1b76c93b04d958e94b7b2be62c1d6eca5a040d6ec95a042e7f2550e410feba6807aff262810019306fb06ce018e4072d88b00075f4192f6fb06bb41cb706dbcd07bc82062fc8c08d018f36b45ed001e3d6fa06ba85a018e831d945b81ea306bb01cb606ad87c44b41ef107ae41ba86f91f907aec1cbe0e32af00cb857046d86dc2f41bffcb54219056c86e018e05b65b922952e070817a81ba0074ea9b6d5281075a42e86c6ea3256c1) (cond (Nat.blt j 25) 0x101ed81ba8075c81c6e07ab942722ec06dc9007ae01eb6068ca136e4a810a8740805106be007b306e941d6f449bc19e72ec741d77066fc1c6b07aacba41c2718476c07ad41a2f00d8742043b61d20137e13001ec01ba2075b03881fa7389b0b9419a8077d94aa9db6d6c10fe06fdd2ec4bc1a3712d01eb81c2206e801d6a309a819e22e76ae07bc59cc6a41c6607a98b901a28079e83801fa52e3066981df4fed7639075fb25a81d76ec3b041b12946b06a12dc4764068cc02590881524079c8361c82010ee0f501ea01b7a075901c6007a8062642be06d9036e5d20107aa41ea30688e936e4a810d8740806e4b0c6c106ba007a306dd46d81d3f073fc1f2c0789419b70a907ec01ea707a941e7f070fc1f760ed764804035d908100d76440435d902010d76418042bc35d042010065400042859074f1700a7640046067f419ffa4d762a04cbc36a1d201064f41bb3ecb953907f2e54e410e00f660007b06da01d3206cc89b41ee75b462b066a81c2e079b8196406d981bea0095327041cb12ab065fd4a76b93b048c41d386c7d47136bf2628106c7e7176bf2de8127d1b2201ce2072f091e8008b819a5064fc1be51a995fda4a046c06072f81ce07e41f6bb2de811e54019c00731ef06d801d2a070981e662a422b06688193c06ce01b3e06f882801f6507ac72fb262811fd4b2146969b725681 0x11148c1941af1069c41ebb07bdc029d09017ad1fea7db64a04cb0ae4ff41aa722e1fe001be4076b819a4064e01c3822d01fc41be3076b448c1fe806f2ad326067a41e37072a41ee9327081ef3069b4184192f0668c7e81c37007e919cfe8032e5941001ef26fa0f710c82192d4ec1070d6192e4ec11cc98506ba801fa064941c311f4014f01dae7ea06ef01da6072881ee20682a6320069901eb60fc07f84bfc19e2066981c3e07eac19fe2c3bc19f632329ba8c901ae844298029d91010a407bac3c9e8881e71c3b618a01101c30a86db5b061b6d52812f801f941bb7076843dc1fbc0632a12fa066f41e2b3b12ef064ae1f6e52814f0069b01eac12b13001f8c1849fc1bb5075fc19f706d06e8c58912ed01f881bb4075f81809f819f62fb070d81da60e700ba87004807c07b8dde81c7907ae4bdc1a3b07ab5db6e4e816e02fa06af9efcafcbc4032ea14107bd9bb41f226a45311ba06907eb43c41fb62f4066dc1e251282281270da862804036a1c813a9069972a190e414e85ac1b91bbd86ec3b046f12d407ba0bf52c06eb01d76071c81eb2609d8bc0212306223b068d87f007b9070b41bab075d57275067b4bc9ae41d7d067942f81c7107ac4bbc1a3307a943ac1fb02ee066c41dff0eda74804606fc019be065b018fe075a01c203bc4e44250ddc54c802590801068fc3f01e7f0fe123))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x45d81d6507bf41a7900197a38b075c01ab607c83b2e58e4126e1650a0a81833060c81cfb0729c19e9067941bf9006521007b6550a41072ec1d33074841a2b5a3068068a4600c532705cc14a81eb8079d8487db92a041ab70ac7e807ba41eaea70cac106fd81de8001baf475065cc4fc2824066fc1cb7b96c54b0402619041071fc5266073edcac1a2552506f9d4e0182a32a07ed0b9c02e58d41075981aac07bd90b81ef217f0097213042981d41f293387e20778c1cc1bf116e00da870045bc5d0006acc1eef16806ca4182753406f8c007ef41eba060981bf8077881cbe07bf8290b88cf01aa007bc84e01ffd33b067f81e6c06094c95db6e9681067847d8c801fe6281bed067b41dbfcba951904c80cd3f2ea5641cba5219041e7a73c44fad4c01c81b281f606ada1d294ac13282e742507c8cc9c7dbb7f2da811f764db93a047dc1d3b065ce1ea4ca8123aba9c53b0407fc12e07fcc1fbb072a81bee076e01bb82f30ba2f406eb81e6c07ac01cb407bd01e8ae0cc81a7607ba0cc419f40798819b80db9718041fbc1f9381a7922b00da8670451f6229064d01c60075c88d6d8f142c106be5c658c2810a871080407f606fa01db2072b81eee0742b232c069d08984a01fed07ed41ca406ec8bb42d0bb81ba8079f95c41eaa07ce5aec19b206f981c6a07edc1f7b079d81e6e86db93a04cbc5 (cond (Nat.blt j 28) 0x4dd2a1ad4ec137607bb49a19c800a0a580f0061c8cb88ec1ffd061c4dc4e8c8bc6919074a81f6a3a806bb01f3e0a1a4e9c1a6a07ae01a2e36d07ed4e583efb2e5464126e1a847b06a95ead8a54c68166837607be3b2d4c6416693a15ea27726b2a6062bc6df6bfb1a81da6fe5b041b21c64e53b041dac01344186b070ac5f520e93270748c1f633a107eb81bed53200dc986049f41f6c07da81ae60dc874804ff82e01c2b070bd0d8c184943c421b807bc41a7d0a00f200e0e6061a0c905e8f33a0fda748046c36bfb2281fecb9590402818640e21e61762c1be6277320073f01f3c37a06b80fe41c2a0a0ecde41a3c07aa81c200be0618c032ea441362070ac1a2b077f529cdcfb2ea564106ad075b40769bfb2a564133746e0dba6480699314ec1001ff510183e0bc181bfe17014be81cf607cd8dd01f6006ae82b50ac7801be02713f3070901bfa0b806bc0ce4183decb9659049e16bc1d01da123d07bc5d254ca815360b50fd1a50e4070901a24077d8db0016d081bbd4a30a0c8187207ef01c7f37606dc4187307b941f3b56206bad2898898c00078d81df6070b019a8060e818ec061c4dd4406dc01f7107ce01c6c06aa8016b425065dc4078d41df5070ac19a7060e418eb00cba6104186f37300ba942041c6706db41aa707cd4007e85088036e1c81065ed2881bb74fc5203d7f02370 0x107dfc1af90ed4321fc0718c00a0cc188187c10ddc187b071901e3637807bd02ac6b818c1bfe2af0fa338074d01f743b206bd81f68069901e41b746b30a1cceb1ed81e86841f303b1069d01ee2068e09b4283d26506ec01c625711fb3a30774655aa5a83a2feda959041ba106cbcd849c01f09c89cd936a4e81067b81f81dbc0028301ab0607c3dc1879335074c41f713af06bcc1f650a1c0eb81a7107afcdd0283a061e01841c393c9881c3f081c61069845f81e3307606eb4dd4ea5856e3a07b35eb5a537f27657566929e959e0adca88401e061e03d8cd0e261070f81801c381aa7c1d3007dc0eb81af207d90286f3ad069c01ebe073b075ea0af07c8040725a447c2b308784e88de41d68060c41b200e207d803c06f479001a9781bf94bf0a1b9d0f5061dcccceb01a6f07af435a306d0712b2349801c3d182b81f2b5e9061d8dd8ea1f068cc1ceb0a0e06fcdfc1aff060c0cf7fb14c64110ad01ea601b061d43cccc4b23e070ec40ac07bf41f295e7061d0dd01fac7a37469dc074b41f6d3ab06bbc1f610a1b0ea81a6d07aec1fb873a073a428362721e437f1be089bceb4eb89c0ebc182e06dcc2e02e9994acc9d09d49d95bc02836818740f233023d070e82ac1efc1e337e1bd1bc27107ca018733733a5701c341a66c1d2c07db0ea81aee07d801a302650a0d4286b7ae141b2837c33a)) (cond (Nat.blt j 30) 0x4c26b6f26f307a901e7c07790bf58d81d6406ad0f064eca14032e1541fcb853904cc08dc193b6eca6b542a041fa301307f84197c070f018b80728819a6071982879062dc1c2227c06a80fa4707ce01a7c079f086ee0778099c1e782f9632075801ab02c193718ce01ea800fcb850419a3075bc1faf060ec1f230a1d81d6506a95cbd1ac036e15010699bf214864106480cfcde69f72168100e065dc1c37060dc1eff062cc1c7d066841c610a1d018b206ff49dc1a7b3e4a86b95b041f32069d81e76fcb863905b9dfac1a7ff95310904196a3260db8538040241c3c065c81c32062b81a72079c81c78065f0183207be81a7c262f95431905184c8c0101c2600606ff40141c2a00407fa000c1fe900207fb800a0f46e0287d06d06c0629849018a53a136206988e94eec1a7e07bb0e07ec4188a3b7201fa826f0a0c41c6c2630bd0e807cb988440a100eda8504bbbfb699641104b854ae3aa2bb2ac1ec06ce01dec00283a0690628c484cfc507e949b01c692cdf828641b506a0a1e888bfb619641fcb9659044aff2e546414aa7ba3a66700030650fd061fccec6c4198707ea9b074dc1f773b5070ec3e41c212b206bec1b3143413b1270ae071947a03bc2d83a07f81f271eefcb96390400a0d051af0640630fb061f4ce41d3507dd4eccde0187c06ffcac01c65069941e3737907b07bd42b02 (cond (Nat.blt j 31) 0x107b881ce8067b028bf301af609efc773407af81e2633f678001e019e10728418fd0739c19eb072ac1ae14b20788cbac1fe907d8c18a107da41d71066f43733734060dc1bfb00c95350442b47fc001d81ca9066fc1c7f063ec28bc063e81c652bf06b8d0b01a81f7b075bc19bb074944c21ae54e8142cfc953190418b2001cc19bc071f018f8063dc1c6207298af01ae042906af01ebc0dc954806eb255281221076d036e90a011d0aa14681001b81db3066dc1c77063cc1dab07fae14ae46c1072f019e0072801ab60be223063c41c3c2b606ae908c1eb6061d81f3e066c87d0566d33307ac87f419a876a852a04abc1fbd3e162a851a05ed6e17246c1076b40069066c81c72063b81cb8066f028af071f01ab207ac819ae061c81f3a1f07af724077d940a0dd34a3077d02e87fcd9c18ed070e01dae1fc6682550ae46c16ff0095423041a62fc9421905db6d52813ba06e981b6c07881f89ef81ba4078c9d36d4e8107c96e9f252c1a7db84a04cc0eb80061066a81c6a063981cb0066d028a7071d01aaa07aa819a6061a81f321e87a76fd301cf0854b93b041b7b0085422041fb03b40a7620805ee98a1506817a7628540a041e33075fed53242c1b84c91b04dd58a104281068d3e5504241017071a819a00718018bc0a1f418bb07098a801aa43ed2c1f3c06a801ea00729819aa061801f28 0x1068841ce106bdc64e8078e5fc418b707dfc28f2077841932071f419f30c9847d8206cac8d498c19a73a376b07dbc1bb5779079a400ad067d81cb6064c81cfc068801ce006bd857e75819a6002b019f5072d41931073ec1930071ec1cbf2f506be5188b8019ff06bd53981e37101ef5062d41f7d074edab0306d09f98bfd5066941ffd23c0679d6b0bbd084189fd818c1def002ac19f4072d01930064bc1c7a072f8bd01af8461062d01f7c067c01b2823c23223b002a819f3072cc192f073e4192e071e41cbd2f306bdd180af818b307dec28ee076f419fd06bcc036e1d011ec4260a0e41ef23be07798282606bf01da207a8819ee00b865705e941fd38418220787632e2079f4b8419783e3078d4194c82012b97fe076d019ab2e43e428bc8bccb88ff0876a832a060cae42c10029019ed072b41929064a01c73072dcbb41af143a073cc19f706bb43d41de10a08418ad07dd428e8076dc1af7079f419e923a31e852f5ff9ae0026148c12bc065cc3b5d86013f71a62befc9521904fa81ba8076b8af01e3c06695536e0e81831b90b044234ba8c93b048c5daa0c681001f019e5072941921073ac19ef1018a507db428e0076bc1aef4b5065b0f969f6e16810098543041c41e6f0a1a01aaf06a063f81c69072b4b8c1ae743006b8c1ee307bbc1ebf3a9360001e41cac067881ca2063f81ae2))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x106574286e07899ffc19be06fb81ea00a4fc1ba007cb82c018620649c1eb407ac81ae03e076db53a057907a000e3073d81a2c073b0196806cb01f2c074c81a360a4a5607ca0ea4206c6e2060a41e7077e003882fc1cf5068ac1ceb0659d507c9cea01d71063ac1fb307cdcfcdf0a1c81d3106cac1f2b3f7068d429280689c1def06cfc1fa926900a654604182777d4419ba28283242e2750a4071907e0c072903b698a010a1fed9109069b6e1281a6d854a047df24f646c1ed8f95b041834f954309058a10c281002e019fd068841ce1063841fa906cd48fc193d2019b1077941ceb2c1efd37e0749c1a2b06c853c81e6307c841d6707afc1bf906efc2966079cc29d84201060c0307607de01e32066ec20780a2060d01bf206fd81c6a76e07a902a81ab20745b73b5002d819ff072fc193b074941a29062fc1fa70a3e81de906ca53bdc06698ffc00b50a18c1b32141de2073a019fe072f8193a201efa37b07ca92064e41ca42fe06c891ac1afe07bf81d24068981a284213a30ad066e42a0ee81c6876b531a07fb614e4107680037215813e1002c41ce4067e81cba064d8407bd8ddc1efe074801a2406be894eb078f1fd018ba07e8828f5077907d01efa067d81f2276e00cb755041e3506fc41bb707ffc1e6b3ed060a5dec1f41f7176706fcb7f95b04fecdf400ae067dc1cb7064cc1cfd (cond (Nat.blt j 34) 0x41a64062910a8c4281060a6e8f246c10018ba067e41863062d800fd077a819a62ab077e819a500b9856041ead064f9c902062e12d9f800077a019a40a5941de4069d83cc59402a1908101407dd910a3dc1a76060c81df626b077078e8287a066841fa600cb8750402e1cc810a5ac1fa000b87420428f27bd07dadc801c23061889b81eb707ac49ec1b7f74ba52a054c0029484c1832910b072ea442417fb0659694b246c1ba2c91b0418ac067c01a6b27764dba2a049dc8e00241f7700ba742041f3607db002e1d4010a4c81ee5076e41975077a48f81e2d0a1b4293600b86550418f807f811b01973076c81db400985330428e67b107d9c032e1dc10a39c1f3e7ea5260619dea0c9c1d018641f21f31f506fe32ea4c641079e48c41eff063f428731f50629019e826000dba8504bf89809a88f400ea068cc1cfd068bc1cf3065bc196e0789c1d3906ccc1cb93330a19c1a3d07ccc1894901b374a02028730a1c41e2b0a5901beb06fcc182406a07a9419e30cec01f2f5b82fe27a74a853a057a418661ed0618c00e8068b41a31073c4196d078942865074dc1a3b073ec1b3152218286f06fa41a01802871078a4182206784287807cc4ff41b3b077841ff523400a7642047f91dc30bea6db85a041ebb221003941a2a068b81cee065a81e220a1881d34068e01cf806cb93fc30a1b01be6 0x14f7060841f3206480197e068dc013c07f95d2e14e810a6e428e607ee01cc293913606ae018e22419680a0c019e4076c029a50640a0c802e1c4810738df06ad44c802ea14c137064a853a0418f71a23fb069dd0981f2ffec9519041cb4063e83b13caeb2592814e5004d428e60c19be2c1f7e739076a8297f07ed01a8297b07ec81b4293368282406c2001d8c9010a1c4283f0a2a41a77062c8306ac41aaf12c36b1b9063ccee01a7306288ded24c18ec2b9001fb20680a5e41fb0701fbc7819f3079d81de00a2f82826073c819ee060bc013200ba856041fb00660a5dc1a7407eb81a4292f07e981fba5819b90a5ec1ea2078b818af063b46d8df819c6a401950c0106ab4192e079ec1de57f40668c1965061f0182c0a2ec19720698819e86f786a954a0418e6068a81874072d81873001fab0660a4b01fa307edc1ffd077ec1df700a76330419b600a64310419b4079b41e29730a76b85b04ae428ac07dd1f00cba7005d06a9c4063a4183eecba91904d8018e5eca853904197b062c018bf061d1bbc28b3065a8012607e91f0a4941aa4077d019b02b50a5c41ff60a5f818f0077b81df007e99c0a5b41f20781fb000b974204297207decea8183f06994e0a2c4df4287b2818ee06285bb41874062f418e0241aa1cba843904db06a9db6e8e8100a86220418bb26e2a80b862a531a0402a10881)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x428403ae540100e98510403ae1501101af63bb061e949bfa14864100feb850400a4a1e06bc419c2b0182c764121071e41c7b5b30a3ac2921062f418a8dbfc98a0403fa5541151f41f6d2e807dac1f3d7428b1064df25b94ec15294fcb7c964a05487b2544241001cad063dcfd0487257a4ec1079995e418f8066c418fa0689c1cf6ec864390437218a01005bc5b029b60a20a1cc1c419f43b906ef4283b079a5d07ab428ed1b340196e52607adc1e2106aecf3818f3068ec90819ab0678c18f40689019ae0a3dc1c7173a141926062941923064f418a6005b819f352506ae81e2007ad81eac0a3b06c81e68069941a660c18f3063d020678018e5062c028e0062bc1cf2001c71071e4307cac18a3062bc193b0648418a40019f106ae0283807999a07aa828ea06f801dbe064959f01a3c0699c90eb071e3fa54864107ca418a10608a15324ec1064e019a3dcfe98a06db721681005901e61069067b0ec428335429ae07a0a1ac7181a3306ed53f82920eda7659041ab207a9028e406ec01db6076e000000bc1181a38060981a3e068fc1a350628002dd9081064bc1ae007fb0196706ae8ba003729d8152d0609ca8c013f0640679ceb01bb04f906ed81f3807cd019660608c006484197f068e0013d0620a0b01fb22c19e6065a819e50a69dd8530a0c8ea81cc1fa6241bae0a19018e40818f9 0x1008bb6e7f16c1008b01c29008ac1c2e008a81c67008a09a802280798c022707ab0022607afc022507bd8022407c940220061f801ffed9543904022007ce401ff07da801fe07dc401fd07df001f9ed952190401f707ecc01f907fe001f80a094012e0feda8804012c5a4004ad994012a521004a418ba004a0cdc01276e20049998401e9060a8012400feda604012200feda40401e6069b001e600feb950401e400eba910401e45ba0078c036ea4410078089001ba1fc006f8032e61c1006f11a001b87ec006d802e5d4810029f54ad0029f4538006cc02e61081006c02b001b000b98220401ad7f700293e07a00293d069bc00a4f4024c85410028265e60800829ee078d41a630a1ec01a656b079d029ab060b19b01b7a073b81e60078982936070981d640a1b9dc5f8801a71a556a079cc29aa0a6b01a2d0d78c500a98530419ad7fd66a06de81cec078f81e240a4d01c2407588286c76f7e0001ef10a8a95a01da106c842e1cc60106de01c3a078f0056607ffc18a3071e41e3b06ddc1b750ec9858041826a985219041ebf0a3fc017f0a6fc2e818c290286e0689c29e952307b801e7c077e01df406fd81d4fb002e595410a3fc1bef0a1f5306be53d99c1a80dc4b8c18bc069eeddb216c1081a7306be8efc187e178063ed4a83fc1f762a61212ef2e632a321005f01af767e06ad41fe5) (cond (Nat.blt j 38) 0x10a4f0297e0a6a01fa60a7818bc2a750b431f070a100a01829e847f85b962a041d310639658a8c6c1fea3209045073b4287584db62a046002a7006c981b2707ccc29a307e8429bb62a0a9a839c1e21060c81f418ad0a6ddab41b2c061d428f7078942e41db30a7c429ef062c2135d4a8100a31030418f10a1c75d7a8ec1073a2d8b286c107874db62a04006ba41f7b0a6d41b7b0a162407cb42a6406c801b25068e9ba429bd077ec1dc18a76a7975a63b04186e07be01efa077fadf2996810a7a428e774ba62a04007ddc29b11c1f290a5e42a60401bf706fb4293b87b962a04182c6710a6b018e80629400a9901afa0a4ac1afb07ba402e1950107c9829680a5d97f41e68072b81f787e606bf829b8070b8d06fc81bf00a4e002e59501061a1f9d3dc1ae80a295fa81a4a061a418a7063959d19b800a4983ec2e41ae006bdc2a6107dc81f24079997ec1f6606be429ac0a5d029660ac0b27fe6b30af101f3207b901cac07dd8506bec292a06bf029b6064cc1af82c1bf07e9077d81afd0a4d829e2ec96219059b1d2e58a81063899b47001e315f87fb07c8429630a8f81aae06bc41d7b0a78c1df16e662607cf41cb30a3dc1aed638069c838c1bed06fa4182b06ac18ed8f81bf3002a7907b801aee0a4980235376008d1fcc016b23322e061880233666008c81ba1008c41be0008c36e7f96c1 0x41fac1a00a3f01cfc0af069c99abb2a19641062ccde41d6b0a7ac2d029210ab996b819e2ecb765904293e120182876fe53109041de94aa0a7f40dc9fe5b04b9ea3725a8106dc800829f9479077d41c6b0c0075b01e26cb6e53b0429f5071a69f190a8106db8b8cb840079ec1aa236d0028f00a9942a6336e06a8418a80002e150c1cb854390402e551c10a3b01cec0039c1b2706cf81eb166206d801c43cc706c07ca5a841b317630f70a8b43902061c01c81b370639018650658c182c0198402990cc107def72990e4107ab81b81f680a9fc2aa572d07d061882dc1829063f01960063f818e106c06b0fc078d81c680619c2c8182cfc964390429eb061a81fed0fc97280418e3001b2107d9429a70a6d41fb30a7b58f02aa206ce0384296906ce5f0875328041b33101d853d40a29258b286c10ec965804a141c2e018e01f610a9e01dab1829f10e2078bc28fb0ab0719d607cb40681b2f6370a9f429721802a58cc10a3e41f2b07194007eb029e66350a9ec02a588c16c1a6a0619418ac001f3c0a9cc1b2f076981da80a7b029f8078a81e2e0a6061f9ad8054293f07cec2a7206cb8584b962a0429ea0a7d81e28078b0290187c6b4001af54c2a7606cb0293d06cb41fa70a7858c01e7b0a9c027818a86a406ba018610bc0b65dacc187b078ac29f7601da706b001af407ce12677070c81b27)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x659314ac10aa98287406b429531a042a61a8b942a040077ec2a6d4293e5213a5c841dfd12907b8c2f82aa371a9e58b146c1065c15fc00a5a42963063ed4f01f6300eba85041cc1aac3be075883d41db20a8c83e81df80a9a81ff21e606ae03bc3ec4841b7d1620f200ba9630418f80acf9312c00feba407f69d96413741233908c36a1c2010da871805385a85be41eb9079fc1eb1063feb530904369c820100feca4043a43077c95f82a780ea6428059ec0125064c41ae5ea6fc5b0402a589810a8b03c61d2e4ac10a9cd6b59de9ed90a815a7579daecb6a0400ff0a4c81d320ea0aaf403b6a0414b6343802a6feafec8a041de807cb8c9000a4bceac1d2f0e2075fc29ff0e7077942a370bb0a5a44c029230aae84bc2fc18e606bc8b0a9b42a6b0a99c1de70b1076ac1da1254ca813f23220fea74804be82ac1f2b6691c18bb4b2a7ecb6a0403fb1541fec5109043c428a6b62c51b041d69a4db62a0401220b62fe2fda7dc96a041c7e4140a28800a4ac2925062f53f81fb51a9074942e01a7b075d42cc2f84942d41e750a8742805b819981937064c023675774a8568077d028a8001fb31a70a48c1d230b6069e59c418bb0fe0af0a3dc296530800fec51042c6a3b2da811029fb00a872406a2d90a81077bd590287f001d6e0a7b84881dfc829531a055d45562074f41a6500d069982af9 (cond (Nat.blt j 41) 0x400a4b81b62301b630a8c03901be91a507fc8283e0aeac880283a075c2e372568106e9828e10abac46ac0a3c41ba2ec54219041c390659c28b80fdc548041af8069e01af500292a07a802ab20a99029a00a8b01c3b064901bf506bd01bb4070e01c6706be0dc4006cf8ba8282f064abb254c6415bf068b81e3e079801ae406bc82ab00ab981a7f06df41ee262a931a041974070d437298a010659d92a4c681426069982e19060106f9c1f7a0003254c81079c803b255410a484006eec5d4036ea1016ec00dba8204192b076884ff6a7b16c1eda95390428fc079b000a0ac7fc5ec4ac1bb617207dd429bd0a5ec1d7b13413312e127077ac1af10a9ac2acc07dfc1d7f0a5c5c8cdd81c6a125123064a5a98182037700a97220402a5d0811dcd41e310aaddaec19a50c28f9ec53109041e685290a9f000c4ec18e2066c8dd41e9b842a6f00d8724040073bc1cf35ba6a787b642a041ea20a9e000778c2a630c18a40087424041cf00a9d948c1ea05ea6a4001de10a8bc1e213720a3c5a8c1cef36e3fc36f13a7ba002970075c048c1de00a9804a01e260a9e028201f406b983f04a429aa1710a6c828640aa905c04801f7c064a0e13f062c7fb14864100fec5304190a6731316ab06907398506b00a8744041ebd0aed82aa90a84108042ce1254c68121a9c29310029fc4f30fe7260788a59314ec1 0x11650fe0708d542806e068c8607fa8287826c0a2f02afc1bf0af948e8507ef81daa06a0aa8802ea19810acd81b780a2cc1fb323d06df1f0aaf4296f6c1be00a3ec2b250c1c7906ef01c74066881c73a86c53b041c6206cc01b7406acc00a5b41ebb0abb42a7f0a6ec2a67071d8193f070c01b2f06fbc1c73072881b33066801ab10029ba0a9985843e81bff450901a81a2e00c853305107f9428732670af8002e19441065e4196f6fc2f1070941ab31c1aef0aba8273506ce01bec068d4e071fc1a2f06890197d001c2c06af98847318982aaf07c8c1b29db6fe5b043a01e2011ca4036e9901a64b63b04007ea41fad065d819aa003c81fbe06ffdbd819697ad06fdc6f05b01f02a6e0aee46068b81ab9b86c53b0460aaa41eaf07aac1efd0abe5bdc1f231fe06bb9bf5bfae325928172700ec963047e81a26e96fe5b0429340029ad0ed06fc8fdc286723b06cb41be12403254cc10dba86804293d06bd4013100ba852042a350e9641fb50a29c2ae70aeb802e1d44106fb46a419690a1882baf4c1b6307fe81cb407e881b6640a06abc300ec957041d67075a419f30688c1aa20c1af1002a3212d0e60aeb560a1801beb1a70a2902ae407ec9106d841ff8072c8196707e801b6438806ab4287c0aa9888829300cafc1a2206a841bba081abe064a81ab106be899828e41c0079c41c610a48c1ae3)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x41d320aa0a0981a6e0a2d0aa08906d02ab65ad1b81360b08418933c37f573e081bcd0a8a10855aca800079cc1b79079d41f650abcc1a750b0d02a7b73f06c801a42b612660aafdd95dc960a7fc00a098282a074c08886c82ab4066e42bff07fe01de400ba86304b2bb3fe281e710abc47073c1ccc1cf3073b436e9c2010dba7180418a407abf6e3f96c100a87020402a1c4810ace81f7807cf81f2c62812436423f23d73e27a001e6b2220ac8c2a310a7dd9e29ee192811b30a9c81f2e079b292e18a810f60acc41f690019af1ab063675073a829f4001b6d0690a5fc012c07c0698140a2989e82bf354207fb01db8071841b6c1a90610a5f99cdad429f253d001ffd0748c1ec1ff70a2949e419ac0afc81c3026706689cbc1c380c1a6700db864041b6a76406cf1f6716390a7c0186253b3f127001d998cd94d8e01f370a7bc2af50e0001e01ff4070b47c86882c828a22760a3982b2607ff82bef064cc1d223fa7e31b6098102aa85a262d0aa001ffd0748498e9f6e1a81069886cc1b667606f56d9b5b8029ec537001aec55a0aaac2aa507985cf99a58a82a670a7ac2842a29ee59281002a6f16a12307307fbc2bea3019a407fe41c280a78da42d181cef073f5ce9dd597be065e9c9d4ba1d2a4ec187a931a041e7106fd42abb0aff0024c40c16fc282b282ac3e7642a91b0400a6f82a6a 0x10798c2a6372306ab428f30a38419f91c1ab5075cc28ef00db855041e24077e029ea07ce0029d89010ad8c3070d81c2d0ade692e1ca8100b077b41c7b0ac8c1eaf067d52cc2e03a0296b0a5b41e3907f8c1c29a4b532a05bb10c82b760a6800241deb071e42b2107ab47c01e3d0a8f428ed0b0e82c2a5606fa0a2ec19f34b10a0cc1b3a6ad465060b829e76f02216747622241ee1bb16c10feb878048ac20a5f41c306e9481fbf002b780adc81efa070ce93614a810a69f617a4ec1003077941c730a4ac2b6b0a39c19ed3fe0e9070b0032548c10add01eee002ab71b216b0b0c828e52b90bb0a0dc1a4283948306eac20a8c5b6b20a0ac78419e20a6d41f250028380a0f01d620a1802c310748de8d989cfdde07dd6e9ce42c800aad46c019d000ba857045a0283a0758029260ad982e1bc828e22b62321e20ab916ec79859019e90a0f82c2f1e500ba95105ab8ef02a2d073f58fc18b60abb47d01bad2e0242b7106eb01b3f06cf9dfc2b397a4081d2357806cc90b98acab4b881b6506df000a2d829ba00c95370489c1ba709cd02a19981b6b06c981f6906a889d9fb09d406fe0da83280436a10a0153dcba8319041b6006ea3254c4241002c261bc3b40a0c41d370a0d440a6cc272e6f976d53a072ec00a3f02b3c0a2e019a90a174a952a041bfc0ad940073e15b508d92a14a81004e8282c) (cond (Nat.blt j 45) 0x42a7936a0a3d42c66074e41b270769d1d829290b1d9ac01b6506dd81d6b06bac2994c201078ebfa54c241002062078901cb20a5a82baa0ace81ee6229079d82a767360a4982c730b18d5e5ccc28f40b1942b32068b13a819b707699ded1f8186706ba08f48e81b730bc0a880181b70999d071ac29b806d72407fe800610ca764804300cba77041e21072bc29670ae9c2b3707b8c8981e730a9cdccc28f1068a41f2d38e881b640748c19f4066d0601e078801cae0a5982ba60acd81ee2225079c82a72732068a029d902015743429b507fcc1fe90aea4c3a006d88806ad1c904073e81b2d07486e0b246c153ea4db82a048d80681dfc072a829620ae881a2407ca08a81e6023207cc08b029b20ae982c3b57172b0acc81ebe0a3b08f5dcc03724d81234a4dc32a0540a6c81860d85ec3b0429f5073f40581a2007cb01f24077e01ca60acb81eba1fd079a82a6a0a4f82b7e070a82af20a3a01d029f22b695ec92a0419aa073ec8e40324c8413829aeb85ec3b040481df4072882b2a07ad87e41e660a9981c260abb828e4067f01d76078a01c000a9ed1077cc1ca10aca41eb51f8079942a653e70a3842c32074941af3075cc1d2e0a3d42c340ac8419fb4b90c032d4cc107aa02a81ab60789829ec1c2b7c070e41d3b067fc1fe82b26f24380a69800a9e4f077c41c7f0a4dc2b770ac9c1eb31f6 0x1073ac29a30af8c1eff2625292e14a812faec8521904bee9b72168100a077078e41ce70adbc1efb23e07aac2aab0a5fc2bbf0b1e16b9da029250a49cdf1bfc0369910177508f10bd82c3706dec1b24074e96815e15fddd80075078dc1ce507acc2939068fc2be10da4208041c7d0a0b01d7e001e350738c2ca20a5ec2bbb0a79c2b6b07bdc8e8ca4b752a04bc81e6c0041c1c41e33073842b6907bd48e01ea50aa941c650acb41eaf0a4d42ca00b1c96a1d8828ff3760b0b90cc187587db85a04ecc03721d810a8bcf841b7406bf55d41d333752686f757157776f00406e078c01cbe0a5d82bb607ab029320b1bd695cfc2b6607bc829200a8b15d0206cd8dd0edc99c1a237a7001b42b6507bc429272790ec073078bc1cbd0a5d42bb50a3f42c6e075841b2f076bc29312340a3fc1a37076c41a220fa6b8141bbd071d82ba306de02bb907ee460dc8728041d6a0a1f8183d001ac1e2d072ec29730aecc2b6307bbc8c81e7f0a3ec2c6c074fc1b2d076b4292f068d4e6692870fecb480450e9070067fc3de9ee54a8106ee41c720adfc1b740aed42bb307ed692e54a81068a6d321ca810759418380a1e40189066078a01cb60acf81eea22d079e82a7a36b0a3d82c67074e81b28076a11dc292a0b1dc1b77075b01aec075b81d6f078f02b66075c40105201941e27072d42b3d07ba48b01e79))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x132e069f419c1cb70afe8008a3ca982b42ba50a4fdd077c41e6f073f41801ebb0a4f42cae076841b6f077bc1daa06eb4cbc1ba14b54c80afe4038a942b0ec42ba40a4f02cad076801b6e077b92f4a0a4f9c077c01e6e073f1f07ae81881da90a6d02bf4069d81ea8081bac06e94cb81caf541bb0501ba0002ac1e6d073ec296f07ba480a9acfc0d2a407ad4a99e3b00ae8c293b0b2b01d7f06db41ded4bc076c4293d6c1def0a6cc2bf307cbc9c81ebf07cb4706ec01d6f0abecdf460aff42bf774b532a041f7e0a8b01efacb5e93b041efb062addc2936d4a8137d06de2d4b246c1002981e68073d81ee40a5a81a7052e072bc29fc076c1da0283e002941e67073d41ee3082a6560ea82b7d0a4d42ca6075e41b670779d2d81dab0abbc29690b2d01a6f4c1e7f0afc41d30072b829e90170a43a90adf029340b2941d7806d981de64b5076a802e994c1079941cf307ac5907c9c2b3964b853a041bf05a90abd02a3e0a8f01ba7cb6e95b041e7d077a5da02b6106dc2db214e8101507f3a40addc292f0b2801d7306d841de14b007c8c206fb5cd02a3b0ad843001f96d41e60073b9107ab1da0e8c2b760a4b82c7f075c81b60077812bc1da40aba01d7b0a5881f22069a08da6e95b0430afa41ca6ec85319041a6b14bf80381ece802b730a4ac2c7c075bc1b3d076f52b01da10ab951075e01e3d (cond (Nat.blt j 48) 0x10c183e00d7c1c46bc18ae0798c1ba3001b01cc1e6e6a76aa6a801607240191706b0085435069ee15281071dc1c630ace4ec82bff664079ada9c060f34184021d4cc17e71aa00b7544041db100ba751042baf3ae7254280032fc0052eb0066c1f2800a681f3900a0acd0029d009543304021b2e7007062072980242c6300a1429f800b2ff00f29cb0039007cac0382bb200e07ccc03429b800c0a7ec02cc940282d200090b4840201d3e008181dbc0081402995101008402a610082af00b072f40281d3800a0addc0242b780080af840202c3800a07cac024292a0080a4ac01c292c0060a4b401429b60040a7a400c2cf30020b3d000ba0b2ec2bb2079f01dae0a5a81f3e074a81b7c0b3a429f20a788297e07be01dfc0b0882a2e07006d07ba0d0775e007fd02aaa0a9e82a760a9d036e8ca015e006ef81e2107acc40b0941a02b23076deeb1d4e81bac853a041eaf06e981b65061ad78400b60aeb81f3a079e01d260a5e895bc0a9c82ce706907b901b01ef40a9d96f41bbb077fb21ba56c107abc1eb30b39029ed0a65108042ab00a9b829640b2d41da806dd81df6076c41a7e0a8b10add46810dc8648042b2e07a981dbfb4c853a041b3f0accf73fa1e8107bd3a1be56c1001842b8ecc2ba60a4f82caf076881b70077c12fc1e70073f829b60afd8297207cc89d41a78076d02af80c2 0x42d7d7abfe83209041870061cf153a0ec1061cc00b30720ae0af07c0b806f0b4b94b12ac1877061ac1879a76b94b0418ba0ae8000b00a307acc18a8475368001d42b829c1e42bc1eb076b0aeb81e685ba0cda1a81de01c79777002801b82c02a81d01b42c42981cc1e41fc1e01e280748c1f6776a771078f0ad4507da418ee42407a8c1bf80799c1afb073c01a6700a54330437290a0106fcc1bfd074d5dc0283d36506fb01c760abb41be4ca4e93b046001f028c2b01bc1d42882981c02a41ec2a01d01f6541a00ba64704036e98013602c976b078881e36073f5a76400a5420041f60069a81e3e76876b141ce9067e41b2c0ae881bee06fe01d30079f01ea64a20a0e0d801be7071c42ae806efc186ed7eca5a04186b6b3dbfec5a0403729581061941860001a42882a41b428dcfc1ea476076dba4a04036e950133a06199da9ddc1868769071ac007c0750a60cc19000ba7450436ba01d06f1096a2062f9106fa0007c0a06ba00ba762041e7d06edc1df5001c01841c41cc1c819c1981dd70751877fa0ae902b6a25faccb90a9d86810a38c28a37ec42a760a0468c1e2e0654208041ca7330077cbb614c641465001e41801ac1c81b01b9a07100a7422040299080128c07cb41c612471360c2b7d0ad8e90ae46c17e33266b106ff4283c01c06e06fcba4219041a3400ba7470402950881)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x418ae181db3141ce472e066ec1c3a0af8c187a061901c2e063ad5841cf7a7dc95a042960073c02ba89543109041cfd628310a0400ed0ba0b40f2062f86e81e7e003d02b039c2c83b02e43d47071c428880a2d02cea7af0b3902ce01a2063bdfa76d95b042bbd3a40a2079ac18bc66076da84a041cea46f002f02a02d42a43c44071b81fc507e841b6c0a2c42ce77acd86e95b0428f80a3d98f42ce0079a29f618a813a0002cc2a43942bc3a03b82982b82d03a43842f02c8bc01e63074f81fa2701eeaa86b94b0453e40a3c5eb028790db7618041c6e0b3881eea0a3d01e6346b079a9ed02bfe07ab002e1c8810aed428f1a7b852a042cba002902803983802bc2a82dc2b838c3a9b5c1ee54ff07a801e3e074e41f7d07a7a7079c81ead062dc2b6328bac02150cc137054187e062fca501e3f072b508c50aee82bb2201fac12b062a90902a7053aa7b542a0418a7073cc2cbb0b2dc1ff30abc5cad4c681070a02bf8b76c84b0400b207a91bf9ba9ac1eb1bf1da94ca8162a431a042cb8002882ec2f81e029c2c82d02e02dc1f02e8298b8c1e36ed85439041c42b3a39df81e69481ebc4f634da01876062dc036a15812c1ca4062b4dc81e6f25dd82bb10aea4182a062c40369d801079b42b6a0a1a82868372076bc182c0abebfa50864152f854e93b041fe607ee0187edafe85a069ae0ca81 0x44901ac1f34071f41eac036ffa5e81066902b72c74e93b04012112c12b1350f51281277018fe07ff01c7006707fa8607f901d28071d802dd888107cd42c670fdb62806db1d5281077a01fe3072e8371d8a01065f9bd001271260fd0f35c18f907bbc18819ed52c0bd071c42f802e9d9c1004944903f84803c44a83a04895063dc1ff5073c41c690600affc2bf74c1878071941fbd070f81ba8062b81cb6301eb6728431a048c421c5074a818fe4f4062c0efc01221230fe0f90ef0fb0ec073bcecc18f50aeec1cb5073e9baae3b256813be3bddaeb87a04187e061d4b061ec2c6b004803ec3b038c3fc3e02b320b3f01ba30087213055dc18f107fbc1ceb1a600c9315069b6e0a8176db82a041d2607488edcee01dbe0749418a8063d01caf061c29d2d4ec1071802c65003883e83dc48438c2f43843e048c3e550afd08070e8a070f81c330628c1cab07ec818ec0054217040150c4410ac81bd02c6200d75440440a39428e3cb84319041ca3073fddb6e12813b1061c81c3a0729c1ca8003bc3b43c43cc39c3843d03ec2f42dc2afc0b1881876182cb61018e60739cf0afba9ae1528107eac1c3c0af941866063b558c1eab10296318eb82baba6db83a041d20002e82f43902c03a83b03c42f82d0c0b7f81c760a2e419f3068ad581ed018e707ea41c2a0a70b3bc1d3f06dd01cfa073e493a1) (cond (Nat.blt j 52) 0x1072d01f2d060e01dfd07dcc1d3eb7dca5a041cab005284f3aa150e4100312c13a0b600212f13937601013f3c5ac4e05c44dc4b84b44f84d8c073c029330b5a42066b81f63072b81caa06eec1ea4074f8ad41dab0abb42cfb076b41efe07bbc03c716d16a13709dfc2c64060b5e9c1835072a40384fc4acd16b16213516c164169136060b029310a8bc1f28066b12b43062f07fc2d61081bec1e007dbc2839072a00242976078a8fe01925004a4413d16a1671340a8b419aa0b0e4197d07cbc1832072980084a01dff00912f074980210a80204b0193900712b060840184a81db9007127201f2d00712c13f954ec3b040144a84f41be400413b13c07bdc00c4882bb9002163127076c0013913613213413e1310fc162138074069071f41d250c2c330b0ac1815067062b01eea0b4c42d2d071e41ff1071c89987bc035d0901063842926073a566c1d3e075841901ceb3f4071f4012c13713612d12312f13a120067064a41c81ff507bfc2ccfc8c0a3ac2067f54f03b41d277740ee063f5de5cb01932062e42ba10b2941caf004d84b04e44d44fc3fc4b8b0a3a8198192807bf95f41c42c01f3c07fbbb25086410adfc1d310b0cc62ad57307bdaeb1d5281bac854a041fed072cc20ea0748d5f81cab0b284012313213112d0fb062064902822071d803a5d54107fb41f3b0ee0b1f41ce20c0132 0x10040c5b08852c31b0400d7074b000c1a018c1bad0031a307e980086881bb600416b17e072f400c680032615810018c5a1164816316906240180184b3c5d05d8a7c5f4286b101d3d074c45197e81862075a030b1f42c6d0ed063b8036ea18107cc4193b005d0f1859c5841801845bc9218745ec598e7803b254810a1a01d3a074bbb2150e410dc852804183d0758ddb72168143107cf4183507cd8186e074c0193f5f2064f40085d984b800207cc80085d01f76004cc60c5b05c04e85955584e44fc5cd8444f819b44ea06cb41db606fe41f69))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v310 : CC8.value h 310 = h 1 3 6 := CC8.value_turn h 1 3 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v310]
      cases h 1 3 6 <;> decide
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
