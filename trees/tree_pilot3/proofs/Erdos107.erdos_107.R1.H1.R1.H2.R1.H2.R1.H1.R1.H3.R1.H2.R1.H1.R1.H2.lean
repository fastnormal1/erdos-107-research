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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,true)],[(564,true)],[(310,false)]]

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
  (cond (Nat.blt j 27) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113d00fdcb404013b00fdcb204013913800edcb404013600edba504013400edba304013300dcba604013100dcba404012f00dcba204012c00edb9704012a00edb9504012900dcb9604012700dcb9404012400edb8504012300dcb8604012100dcb760400b400d98750400b200d98730400b000d98710400ae00c98730400ac00b98750400aa00b98730400a800b98710400a600a98750400a400a98730400ec00edb65040540326184101300b98650404402a6194100f00a98630403402a6184100d00b976104007700d876304007500b876304007300b876104007100a876104006f06c009876504006d06a0098763040068009875504006900876550400670087653040062009874504006000987370400a000b432404007e00a432404007c00a432004007a00943240400780094320040076008432404007400843200400720074324040070007432204006e006432204006c006432004006a005432404006800543220400660054320040000001f040261c54100000003c1008761304006100c63150407c0298c54101d00a63130406c0298c44101900963150405c0258c4c101500863130404c0194c5c101100653120403c0190c5c100d00643120402c0190c401009006321104010010c85810000002fc1004320204000000cf04018c40c10000002bc10042102040000009f04000023c1 (cond (Nat.blt j 2) 0x1270a96310904026e1be98631090402720fdcba80402700fdcb9804026e0dcba9804026c0fdcb8804026a0dcba880402680dcb9880402660fdcb780402640dcba780402620dcb9780402600dcb87804023e0fdcb6804023c0dcba6804023a0fdcb580402380dcb9580402360dcb8580402340dcb7580402320dcb6580402300fdcb4804022e0dcba4804022c0dcb94804022a0dcb8480402280dcb7480402260dcb6480402240dcb5480402220dcba380402200dcb8380401fe0dcb8280401fc0dcb4280401f10db43280401ef0da43280401ed0ba43280401eb0d943280401e90b943280401e70a943280401e50d843280401e30b843280401e10a843280401bf09843280401bd0d743280401bb0b743280401b90a743280401b708743280401b50a643280401b308643280401b107643280401af0b543280401ad0a543280401ab09543280401a908543280401a707543280401a506543280401a30b432080401a10a4320804017f094320804017d084320804017b0743208040179054320804017d0a9210804017b0d821080401790b82108040177098210804017508721080401730b521080401710a5210804016f095210804016d085210804016b0b421080401690a421080401670942108040165084210804016307421080401610542108040084d0013e138043210804013e00fedb5040 0x403a436233f9876319040270edc531904033b98743190402ee986431904026aedca21904037fedb721904023d37dedb621904023beda6219040239dca6219040237cba62190402352e0a98621904023332c329987621904023aedc521904032598742190402b8986421904022cfec321904022afea3219040228fca3219040226eca3219040224cb93219040222a983219040220cb732190401fea9732190401fcfe632190401fafc632190401f8ec632190401f6cb632190401f4fa632190401f2ea632190401f0da632190401eeca632190401ecba632190401eaa9632190401e827298632190401e6fe532190401e4fc532190401e2ec532190401e0cb532190401bef9532190401bce9532190401bac9532190401b8a9532190401b698532190401b4f6532190401b2e6532190401b0c6532190401aea6532190402ebedba9090402e9fedb6090401b0edca6090402e5edba60904027c279d98760904027a277a9876090402bfedb950904027627398765090401a4fedc1090401a2edca1090401a0edc910904017eedc61090402b3edb61090401fca9861090402682659876109040176edc51090402abedb510904023f98751090402a2fe631090402a0ed6310904027efc6310904027cec6310904027acb63109040278fa63109040276ea63109040274ca63109040272c963109040)) (cond (Nat.blt j 4) 0x1012efb6dd96410109bfa5d964101093b25d96410108b2e5d964101082ea5d9641011abb21d9641011a32e1d96410119b2a1d964101192ea1d9641011890ffe61d9641011810f7a61d9641010f90ef661d9641010f10e7261d9641010e90dee61d964100da3b7299241010d90cf661d9241010d10c6a61d9241010bea61d524100f8aa6195241010b90ae61d95241011cfb6ea4e41011c7b6e94e4101096a61d4e4100cdbb7290e4101086a61d0e4100ccbb7190e410119fb6d90e4100ec2a6190e410118fb6d50e4100fde61d50e4100fd6a61d0a41010f7fb6e464100c93b72a4641010e7b6ea4641010dffb6d864100bfbb7298641010cfb6e9864100bebb7218641010bfb6e1864100f9b2e1d864100f90f87a61d864100f88eff661d864100f80ef7261d864100ef8eeea61d864100bb3fb71464101087fb6d464100ba3b729464100b9bb725464100fefb6e5464100ec8ebe61d9464100ec0eb661d9064100afbb728c64100fcfb6e8c64100aebb724c64100fbfb6e4c64100fb7b6dcc64100e86a61cc64100f93fb18c64100f88ac3b718c64100f80f97b6d8c64100efbfa98c64100ef3b698c64100eebf298c64100ee3b298c64100edb7298c64100ed32e98c64100ecbb258c64100ec32e58c64100ebbb218c64100eb32e18c64100eabaa18c64100ea2ea18c64100e98bdaa618c641 (cond (Nat.blt j 5) 0x1012b1cca986c1012a94ca986c10178a18e946c101298ca9d8681016f98ea5468101288ca994681016e98e90c681011f94ca586c1015d15c61da546c1015be1d2546c10148a192546c1015ae1ce546c1016b93fa18e546c1011c53f218a546c1011c20ca546c1011b9cca546c1011b18ca546c1013d21924c6c1011a0ca1d4681011994c9d86c1014e661e842c1015fe62884281015f612884281015ed528842810139a186542c1015d18c6542c10138a192442c1014ae1e54c281014a61e544281015bdd2484281015b552484281015ad5208428101598c5944281015a7fb6ea6410159ffb6e9a4101597fb6dda41010b3b729da4101587b6e9da41012b3fb65da41012a909bb725da41012a14efb6e5da410129bb2e5da41013c3fb21da41013b8ffbb721da41013b14cfb6e1da41013abb2e1da41013a3faa1da410139bb6a1da4101393b2a1da410138b2ea1da41013812f7fa61da41012f92efb661da41012f12e7b261da41012e92df7261da41012e12d7ae61da41012d92cf6e61da41012d12c72e61da41012c92bfea61da41012c12b7aa61da41012b92af6a61da41012b12a72a61da41012a929eea61da41013bfb6ea564100edbfb719641013affb6d964100ecbb72996410139fb6e9964100ebbb72596410138fb6e5964100eabb7219641012ffb6e1964100e9bb71d9641 0x1017b372ba56c101c876eba56c101bff6e3a56c101bf76dfa56c101bef6dba56c101aca1dba56c10178372b996c101bd76eb996c101bcf6e7996c101bc76e3996c101bbf6df996c101bb76fb2968101baf6fb2568101ba76faa568101b9f6faa168101b976fa6168101b8f6fa5d68101b876fa99681019e21db716c101af9db72d681019d21db256c1019ca1dae56c1019b661ed96c1019ba1daa56c1019a661e996c1019a999e1da616c101abf6fb2528101ab76faa528101aaf6faa128101aa76fa6128101a9f6fa9d28101a976fa5d28101a8f6fa1d28101a876fa99281019ff6fa19281018ce61f292c1018c661ed92c1018be61e992c1018b661e952c1018ba1da952c1018b18a61da552c1019c76eb98ec1019bf6e398ec1014db71f98ec1019af6df98ec100b86eb1d8e81017f661ed8ec1017ee61e98ec1017e61d258ec1017de1d254ec1016aa19254ec1017ce61ed8ac1017c661e98ac1018c66290ca81018be1690ca81017ae1d254ac1017a61e550a810179e1e58ca81017961e54ca810189578e1e50ca810188dd650ca8100a8551d8ca810188a98f706c101882d8f286c1017fa58f286c1017f298f246c1017ead8f146c1012f98cb146c1012f20cad86c1017d298ed46c1017ca18ea46c1012d618aa46c1012d18caa46c1012c94caa46c10169661e986c1012ba0ca986c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42b4ef568fa990c641074310804047c21bbd780c33677737e1700620fda87807b6a196410ba8628042ea18e012704fa4240b7632806ddb256c101da91d56b5b883f6e8e010fdba78043f6ea601000006f05db0025d94c1376cba7659043f7262010a7632804cc53beeb258e81bac863a049a4cccfdc3f721e0113801fc7b6ff2ac101fbfb6ff26c101fb7b6fea6c101faf6ebb26c101fa76fb2a68101f9fb6fe62c101abb72ba62c101f8f6eba62c101f876fb2628101eff6fb21e8101ef76faa1e8101ef1dc66372de8101dbe63729e8101db6636e9e8101c8b65ff9ac101db361ff9ac101da9d9e61ff9ac101ebfb6ff1ac101eb7b6fe9ac101be3a5fe9ac101ea76ebb1ac101bd365fb1ac101bcae5fb1ac101cf361fb1ac1019ab727a9ac101dff6e7a9ac10199b723a9ac101def6e3a9ac101de76dfa9ac101b9365fa9ac101b8b25fa9ac101cb361fa9ac101cab21fa9ac101ca1c9661fa9ac101db76fb29a8101c91c8661f71ac101c89bfe61f6dac101c81bf661f69ac101d9aa372da8101d91aba6372da8101d8a9f72da8101d81ab25f72da8101cf9bda1f72da8101bd21f729a8101bca1f6e9a8101a8a636e5a8101a8ae5f29ac101bb2e1f29ac101ba9b9e61f29ac101ba1b9661ee9ac101b99b8e61e9dac101cafb6fd96c101ca76dbb16c1017c3723a96c101c976e3a96c1 (cond (Nat.blt j 8) 0x1542761b05d9404366f87eb5a80096435041f819cee403faa5014383c1d41cc3f6e0e0157d13f133344b43fa6160100b8654056fed3258e81b5c964a042e14ca0106085bca17258e8173ba9854390432150a01a6542190400724296eb6def95ec181da18d4ea4a36963963f00fd98405c0c5c85c019c2b41e95c9dfc3fa9960112112f5b5063064065433005d0cf9ec54a13991b108a61298ac10682277396b56e1b8ca74a041ace3c062f3a376400fecb6043fae62017703777600fdb98804d80c0fdc9780403f725010a30fd980805148fd459cb3a516b2f723f0650feca98041993d90a803b29941333461984ca2b047e14fa6329d28172d6b5974c63b05d0a986c10b9742804062562b06c000007f0400000fc171ea0fccdecde4036a60416b47003f6a50100fda840401950dc10fd9838043f6612010fd9828054983f60ca014d4f402594d412c036e0c8100b832405cfdba260a986c142d194cd4c43f6996010e00ee574b7c965a043f61d6010b7532804fbc03e26a4146672b8ca64a0407755323e06a276b2feb8c963a042e54a661298ec100a64350402e10d011beb8c974a059de5d298ec101be17dc000017c13600fdca98047e4f96d97292c10fdb65805d90ed59dd29536fa5e50b86328066298ca8147346d0fbb8fda6a0403f699010fda648043f6e1e010fb8748043f58ca01 0x43ac18680c480bcc3c4abc1ac381cfd7ecfeed325ce810018e0061c18b429dbf5c9dfe98a58940298c8c100a65310488d7ac4f803a94d411b2b5c963a042a213258e810a80fdb5380418a807777926f26b7e32290aa0ac0ab018a018b93402195141fea86590402a194c10fa4630bf0be4f343d339277b7ca63a045b83f6dce01016d84b1af9b91be9fb4e0bc0bb061ec01d949414a14794391651630ff2734690ba8748043faa1e0100ca872044cd1908062bd7f80194c80100864350448ed3218e81b7c864a06a1ba56c177573de95320904af805750ff0f0b7ca86a055b805a97e06ad4210a23e16b1060b10943faa520174d0b9732804863353f07a973a60b04ad25298ca8100b9844042e610a01428730a042e508201015a03951e1ce8385aa1edc78040ea1786780c02995141683b0e015f83298ca015650e27b46a51bd0e71756750076320042e1cca015230f17b852d4737356b500ca652048e83f7196010b87528042e1d5201523527310a04b82d718ca810db52080444a4b5da64a04150c42010bf0002dd50410b5420805bfd09cc42814760b874280403e80fea9580504b90ac7a266f3e30643a36736a56af6c198ef4e84eb5c984a04032610810fe984805c903f72120116bea6543904e916a08980321d4810c87548049ca55298ec100c975606d321ce810c9542804182b)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10668018291f300dca950772bfa6c12ff5734802ea1d010ad0ba754805dcc192600a7651053a93a0e064edaa8ef86c592e98e8117954ca63a05ea85d03fb152017e321cfe9521904db212a54e81377060a42ea10a0106198c9944281842951b07fa544241018d018f900ec9510429c7a436dd8a011869cd2c05fb2ef00ba87205d914b9fd801d94d41065b018f41a30ba63280402dd94c176ba85a04ef2152a4ec1853a91b056805fee1b256c10fecb78045b4e902ea192011b2dba56c1cb8e95b05dcddae1528164b853a05ef40fe9543907fa54c6413203347ba017a41838060d9cb5c9dc8c3d91dc3dc186646d0f500fdca40441c5c831240638d3aaddb296c14b11ab5711620743a9017f01833724720474090f02842881f4ca96d000f44331650fdb848052f88e802e610810ff0ec0018f50636fc470732060bd0e0d4ac1f053c062f403fa99415a7fea64390419200fc62e2f0137061ec03990d4100b874407fa99524143700e654505de8ac89d04b42e1d4e010fd3bf0ec0bc463985a63b0429c2e6152017ab0fdb5480615298ec1279018e018e97576f046473019dd055344b81f00f257c061c4186f1272fa43006a0f80720e76224222418b77b47667f2327610a04acffa984241842a61b04063406395900b864405dbd213d6f572b7fe17713a3018ac0b86548042e194e01 0x106384af6a6148641065ec19791aa0f716b1ad0b8520806a5d482411ac3700dc854804a9f73fa62810092e153f7e367732153d62b6a5065a86a802150d41065f402e614810db985804da0021d4c817f72634a766f0db532804be8be050db875804aa4abc7f152e18e81720060983e00065887d94531535665282dc6c8566b54bddb6711037261601854963b0406b2064fc7cd166252e1c2d373faa681454c46b999cbcd766d6f31365337b766b2f57bd2ef12b49316c3715155b91671767a9064d0f0fe954806a550c6410043102055258ca810660600610630650670681b0160007b4d6ee3859cdb0f416d14b9ec9998bc003ae988163b00feba504689e89ed81937254a8192d00feca5069bb28e8123200ca6310436e596016306642740db97480436e5d60150f69361101a8c19301e4a9654390437259601006543505b880194c8c113a33f08753280401d50c415a51227754ff7a36372e17a94fd064805e98ccafcaeee72996810fec98804372612010f4636849632a0418a528f8f995086410b9754806a5d4c641c97e65b05094c42810dc97480421d08201749632a0400b954280421508201087542807a550c241a97543904010c40010dc97580421d04201ec9741907b25cc6411690f9019958bc18770629818a806716a064a02c575bf56353100cba93055f95913a001948481) (cond (Nat.blt j 12) 0x438419650619419bc27a0ad2280db954804fe02f41b82ec18320e70e30e501c8419e42780b6302dc19bc5b9060f56841ecd3828dbc4dec18633c01950cc15b66a46fe069941a67069b527a06f46f24a67b270aa89ec2c4cc0cb8f2e06ba6b66ec3780bcfeca31907fb284241964ca3b04029840c17948836e1c20187b964a0418018e40b30c187c061c1b642fc391509842c100eb75ca3b04e30f4770e001bd819b15ae060c95d81c02ea1520100a9857041d9b90db81836066dc02a58dc126a0a80aa5a9677066b01a3a065d0bec194036ea5012fcb9c965a05a95a9c02e59481061a157018ba4c1a3d068ec02594d81009763004182276e6a86a67a073a2780a72fe0db73280480618c36dd5201b74ca3b051ac36dd0a010b31b3427610a06dcf246c1009610305ee406e607632080402e5d401b75c93b05d52e8ec10a3061902b029429dd2d8ca8174b932a051924ca842c17af008d41d419a1073060603064fcba0b995d9fe9ab8ce0498e54b963a05ccc1863204d40064f4b98b91bc08cceca1ee596815f57770609489ee32596812240db8548042e150a01060e8b986f5d2e18a81063ec0064dcb80af98e8021d5181061fdd2e58e81060d87f834b80fa0db75380419a02e3001923064ccaf02e58ca0100edc95054d15980372a5012b72e92265e1065a0e00b532404036dd501 0x45d82fc74a01650eca65806df29968128b0db9538042986d81a723bd060e6a5508641954a10b056fc4f819e70a828b30d3a138f001a3d3f81371700699cbec4e44d41984d8032e59c1cb65439044e4183e2a70679819e46ec749532a0436e1d2013f60700722c4e4361d52010875408041a693b43ec654a10b05cc4186d481f16dee4b286c184db92a043fb61201ed7fa6b04dd43b5d520175db63a040068e4bb44ac49f2e7e9ac1000002f05ab835d4ca0100d7654048180361d0810fed748075fb25681d7eca6a041c0306406d00194eeee5728ec172000d9fb7f2e28187db65a043b61d2010019c3843a57fc18a37373e1062a4af83f9d94b883fc2dcdd4dc47065125066a464e7c654219049ac18c36e99601b97c65b04ee0365d520172d3752fb2807785fa061f9cc8ef0391d80af4dc0036e60010614b90db8728042c0da818a2cb9ea6b043618ca011f906884ad43cc1a43d02e019f706a9449c36150a01202a449c0361d501064984a0eb03bcec32e5d0e41725061acbcc3fb6620136c0d9732804365d0a01cb97319048800065a0ab50b329950e41a65431907e9950e413a73a90db9728043fb2e201729431a07b27e9ac1183b61ca01d8eca6a0763b256813a55328ec11461c037887db95a05af72e550e41b94ca3b04025508810db94280400b60ea0b75bc06181bd0df836e61201)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x100cba910418a5061fd6e418a100a863204032a194100ca96505db8196e00a963204372a1e015fc4f2cba951904006d8cdcc1abf06ad5ad1ac9ab9cb86c419387ec476064f85f85d849c6c81abb07a4281740fc0b6061c01878061c89c51d11c0190594794380be81b7b00d8654041aea429632a30b050a981ab1ad0bc0a61e61e44c6d8a0e557657087b542a043c03c83060f55d8ecb5a04d3f418e4000ebb9eca6a050c8b00eb95204b3403b65581edfcb5a07b7f2a68138183400193b00db872042c4032e15c15650e830f2ffb28c241060c03890aae7f29a810fed87805536d8e81edfb95a043b550a010327b29a810b9060ac3fb2d6010b6b54ca3b050ec50a600db954054e82f4006bf85e41a623a33ed0609c02e595011261aa0db542807b6550e410b613400dc956051f5d6e58e810dc5428042bc5d848ccf76ffaa681dbfec5a05fef153a8ec1010c41a7c33016e16f069e0f941a74671063d58e43943985c19a5cf5edc1a7206638dd4f8c64af0ff6f3061d4af8c9419fd00b7654041ae77223e81250dc87480580fdb74804fb8dfb6ffb22810a7010b0480197e121064d853ea07958361d4e0117f5b71a10d8532804f9a16e58e813790f9001a355c36e18e0100db842041a7d84b963a04ef41ab8067bca94ac838860018ee420069bcc8c5841a6500db984044f0036e5d0113d06c (cond (Nat.blt j 15) 0x4f881c019f567d0ab57b06f00a76320402e9d94100ba8700419ba0087630041bf20a07ab067942841b41b81bf042d2ab06fd8c949dc36ea1a012ad3252b27f24602af06dfe14aa46c12c306fe10957ac5ec95319050ac0062956069bd15b5527e954319040061f419e1067fcee1e9419bf07b2a506fc1d2ea0e8174b853a05494ac09c403fb254107d0feca6807b2a0c64100187707c3b33b24357e76b7067841d1085d9418c9fc1bea3f7dbafe9b04aad3fb5dba56c100ec95304495db72568120182b48776dca5a0695324ec10ba542805dae95281068fc18753f34589e94f246c14c196050c00186d0723a906a3f773b00db7420431d8ca0106ec9ffd3c443ef061c550ea46c1068e9db295281001868007643704021d0c41209b84ca3b057f4918a064dc021508012950a442c1015e2e3255281068c436e10a0106198f91d2e94e8174db83a057dae0f246c1648532a04192e07642080610a442c10018355eb45ea40060e019a654dcdd80197a58032a59c10c963280435d8ca0106cc02a18ca013af0f7cba86590536fd1149ddb6a56815f8239540372a5c17bd065ec8fc006df4dac197ecba931905cdc1971350cba9509052cba954907b2ea56416e600a9537058ed5851ec36e992010dba8780419f900a96420590e546c13ab874a53b0429c2fdc803e83dbfb2a564100cfdcb01966 0x10604a4281841a6600dba700418ef703da99324ec1062d82b01fc18eebb262814b7d7eba6a041906b4195d36a0e810018fa0ff436060881a3c322071b41d4500cba63041b72068fc1a390dca648069dae56c17f51f05c3e98b43dc1ae7499840063d81be90fb4320f34317fe068e03d03803841c630ac7e20715150e22320617ec00a9732041bf42fd071a1fddfec1a630be071901a2b6eb0f95e90bd06f4bb483b100098645048071b41c6b6be478062998f802a10dc12d300ba913072ea4424148183d832910b0585d92a0ca81602d41c02d81f402a10881062981941880063b41a03c90a5d98543190418f206af1889daa15281c95431905c0018e90ee425068dd0902c9afc3b56f4190195fac18d2bc36e9d20100a8742042bc2f802a190810fdba68041c34cba8319041841a2e0e17ec068983882b82bc1c3107a7b000ca7650403729c010ae1fe2ea070d5fa0f62acb9531905db6e568129db6e1681cb8531905143254c82417bf254c6410085322051d436a0ca010feda78076bb262810018b700a763004029d0c4106f0076430042e4fc0af01c270b10a07b647a76dba5a072e94c6417b27b835daa6168106fe11cd1e76ffa628144b96ea3256c175b64a853a04186613f0658ae9324ec174dba3a059294ca810dba42806e8f246c106f065ed0aa442810018bd06bbc18a70ac3e3)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x48bb5dbb16c1002881aab1a04b7061f41c7656107908196b1691720b6001c6f065e819b0177435061e101666662b6062881abc061b8e881ced062814ac1c750f506c881ae806b80189ca8290193e5c2e8f4fe6e20b400a8744042a1d020141131db9db05953cd186a1b6d6c1a86dc5b0418600a84208041a73065dc7d8ca544281749510a05ea6e1f14ec132463a870a041af100db967043658c20184b932a041cbb064a003018fb38bfcd3330b6065847200065b019a22509c2a1cca010e61c1b33065bc01d0c4c10a874280436a1d20173c1c18f624be8832e0b1064f03b69d201a7db96a04006594032e544106bb0c064a01aaa06cc82fdf2c03b2e4411c1bae0ab064ac5ecb951907fb2546410fecba804073513912c60036a1941064c956b603fae59641feb951905413500193a0b506ca01ae200ba6310418fd501aa7ba6431905ba01a7e3018e01c3b69c2010eda6480402a1c0816b7a6db53a05da01a22b53c10b040edfcbaa041ebf2e54641fcb51090436a1c20176400036a1c0106be81d05841d436a192010da87280419266a21ed063fb63b25a81a7b964a072590c641015ba9f6d9281cb643190400648ca12843f1200ef5ef07e101c7a06bcf2d50c6415a9dad52c10699c00648018224e6068c03f52a9fb83b0182806988ca01c73060981ec1c753a766a06499c801c6f 0x1001ce1068881c34067b149c18a66e046f073a4fcc1b365aa0739c1a6e57546a06ee11ccfd01d3f46e3e057d0095215040254c5417e873e4e4070b8facfa4fa01ba843a538b8c964a0418b3062a7fb2596415681eb064eca8659040072ec1b26069a15bc1cb75785215770601be0ff6ba1ea7e44e074a963a0540874318040072e019e34fe57406c8dd3eb074d818b9065cd5dc0298c8813eb00a6324042a58ca01515c818a21b80f90dba32805acc02a5d08174a632a046c0785fb4a0a43108055821d298ec10d8742804dfda9019bcba4c53b044c00299080142a310a0509944281ba3c51b041ab1006b9d0e546c187a964a041b7c00400a6544054881d270738c1ba03b96e6ba6c95b0439800728c19ae1291b34ea4e953f00a7653046a94dc5e42d01977065e40329954106af1cd1206bb0197c186b81cf9143241d2306df32950c6416e16bf13d12e1a36330019aa3b2073f53941b761a10ba640805bcd59deec4a81a7b1370019a8071f538d4e41ae8cba9659046a41cf4065dc1ab7065cc1971065d46905cc1ca206dd4edc417e063dc186156573967b76d5221aa3ae061c6a1b256c1526066dbfecaa040066901ae44bf1763ac073df2990c641a64c53b04295498193a130090945e9ba958048c006684ea41cf40668d9ac187d874a93b043fb2a20123822ffec531907b7f2a281) (cond (Nat.blt j 19) 0x1134729310a0439ee4f146c106cdc006e80b071810e81b7c133383ec19203c5d01bb600ba9410483c3b6a5e0100da9440449c1be926ca43c51b0761bb16c13c0064f002a1d18106fec1bf3068dc52b4471064b41bb3001daf06de01b74a7b984a044aae9d0c64116a843951b04032e58c1ecb965907f2e59641063c81c3287db94a041beb06f9c3b2a36e528132642a0630eda878043e76a7b16c123dfec51090763b25281942c51b040073e54fc18fa064e16d41dc1b6407e07406fc01881aa65ad073d56d88087f04f5be019c8a01c400688c1cfe06a9402194dc10ba8538056a81bed4a8429194f0192906d8c7fc1925066c41abf065c418bb5bf59bd50a12901b6b06894b0709c1f10bd084890727346c471851a90b04fc8eb8fd81bbe47d422843a91b05aa5bf50ee1468106eb80067f41a33073e01be96c1a7f5a647b4250065322054dc192406cf87e81920066b01ae85c1aba065b018b65ba062f9ec1bc0fd908d1fc1b6644607742a1ff0eca878051982e1882013ec062e8ea0fc001948001151d9db4d8d797fa54824106de8ff59f90c8006a9fb254424173e3f606ff00068ac1c39530063f41b371f3066941cf00dca638043b298e013e53a1ecafe9b042c91bd0816f8fdcca4ff1d2e98e8106fdd5d4fc41d733f3861a90b059f90ae1868100db644041b7c06dfad3298e81 0x13801f831d071e1fd84e45a018e813e281bac073b882c0065b5e84db63a04d9df060892bc1cf2001da206b8c1cf5076a0d065dea1ad96c1062a94b928038819aa066d01bee066818f402a5510100a9524049071901cb4201e01c72071a9fc058858ccad8c581356ee066901ba606bf81c2ab92c51b04bf612e5ce81065b818a443a13e742951b041ce5a4db92a043fb692010658d487db63a04cf40075e01ab9073ac1aa30a951080419a0066919a01cf92a5071b81d7d27000ba86304196b652a429aa1b2d6c106ca81be6a86c65b053f4187d579077c82d94851cc2d419a706f858c01bc5e1d2a54a8174a953a041c01c41c81ce162113e47e0b626e5314ec1dc5310907f14c4241ec5310905d8c492a1bb16c1070353f05a0eea6fc5b04ab01c33d8ea64a040064ec6bc98c1acdc69f6e52811c1820070197ec036a18c106a1bb070cc192ffed86590613718e810ed8428040067104fc52a4070ac1a8023c06da81a03e6e5bb16c10650da8428044f2a12d4ec12a00709f63ae5281001d3e06ebc1867563076f8183b065c41bab064f5690193f067e41b355fa075910c5942c155816164689a71d064b81c6e070a01c2412933746800ca845040361910119c74036e510131d06fd50ea5468113406fd89e76bb2d2813ed0f146c1700076fb2e508641cb94319041d687bb0db9328042a1c8201))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1063bd68002a19101072e07b818f65f20fd067d81a20070e819ec57a4ec12e6a9077cc18f036e3f64aa0db9648043a5a0eb0ec181b6b286bcde01c419f1074d4c3e7077e8507c0c18c1a03b618a013ad01efe93714e813ad0703ab001af3077a1a9002e594c14fa0799419fa06bd05d41b787bc772b96fc5b04eaa936d8e81edfb98a041ac006c901d3606bb819f63ec0e04f6079844941c301c85704e2124067d01862060d81d32193bc029d91012ae108db6bb2e28100ec95504606dcc006ba81b20074c819f23e856c4be120060f81d2e4eb0bc4f2078f4484183266e0a74318041c2b00dcb910437254e015f6062f41de2101b2e1314ec10bc07322e37d603b618e01001ae44ec078dc19ea06a06ba76dc5b0403f25541db6fc5b048a54edfc98a041c40076d01af50749c1abf072ac18bd5b94e70e4078c83d95852cc3d419bd06785a941d362e20679c1c21066cd9c01dba5fa2ad7d4061060066a41b690774c90b200cb965042c82cc19a406cc85fcef0eb43dcca94b53b04600da874059886bc5d418f2062b0183006090369d0601073fd8fd2f019c1f018036a50a01061da9fc5b04063f06616306ae84001db25c19a12a506ff6a2e592811af071d81c7e32a7fc070d8cdc19b0001bf73b30db973804e8d19818b016a0c2ad90803a4060bc1ce50002a61041071c41c6b582065bc3 (cond (Nat.blt j 22) 0x1074c54f41ea86dc061ac1d255bc1321a86a7077781cf56e66819fb3a9072d41a2f65bf41a271819f94f9078c01df4067f45b8192d0a8620807b2588241068c41a356f91eb37d0ad068ac1d7137fa4b962a043f6e9201001b66075e01e2506cc01a32069901d2c12d6f60649868d4e01ea3597061981d206a207200a8634041df65c1ce9063f4192d6e05019f51c4009843704192800a8322045bc1e285af5211635b4581ced3a1072b41a274419f7627068ac19255a66e2072a41c73248981d6b073d54b818733879429c0078841a60074a04a41a2a068b9bc81a326bd078a53a76ba61281265067bc1cbd264a4b963a041ca66bc6bf063b85b00077f81b2906cfc1d71068bd6ad3f44fc1927063fc1a3d074954c41e7c3d0060fc1cf95b012617c67b06b481ce96ba3819ef37d072a41a2335bc419fb0789019f3068a5bad88c1a27068adbbc18f7064849c4294036e9c8100dba420488292e18e81a4b862a041ced074941d63061add2e18e811bc072981f93a019e8b7c963a055f045240608c1cb3622072c50ae5468142b761a044cc1beb067bc192f43556d001a22068d01cfc0fd6e66ac0dc84280402e10881477072b019ee5fd060881cae00af8df81dfa061c53f81d61001df106cc81d6406bf01a30073e05bd4901e6f00543170402550541060c01cea66c0f7701de100a9646041cb3 0x10feda880403b6a5010eda8280403b6a101066cd18928deedefc1c7906cfc36d8ca016ea768070b81d7e0ed9828041c73731b60b060a9cc68173dba7c63b0406a507891be41ca5067a4036ea081067901dbb001e3c06df41daf06d9c193d07989be01c335e956f069ec1a6f53b07ae81d63072a45f41b45901a3b06e06994187d074dce6f1334571102a81b3b068b418bf0096322050d44a88f44a5ca5442811f00718418ef12b0ae12a0fe001b6406de81a78075805841a622d7fc7e81938078fc193a6bf068b81a6672a076ecd9ccc46fc53321b7112815b01eb717b069b01ca64b407ac460c18ac1ec1fc1fd3e562d1ef7a8201a3e1f006bf81ce41f784b632a047c018ed070fc006d881a6a072901a76074f84fc1a601b5243698ca01064dccb81e3c32fa86b95b041a62726076dcd8c6ed2c02072995a01eb3066067061d81d30074a1b908e4ce80065bc1c71ecb9509041c281ffa8db96a07fb254241134daec96a040078bc1b70076881b3a064c01a6e074d95881ead060061061c01d2a5e11ad6ac068f04ddc805c56f14b85c01a606eb078d4192813f064e01f018c1cfa7c1a203ae072e81a34781a2472248f12c2c1df9173c96e95b041a211418ad062841d7d07153aa7b864a05a6e62a93a400fe9550721394ec106ee80078a81b3506dac1d7d068ed6dd4a45ac1933064ac1a69)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x7617992c1382614c601077fc1db398ba75a05d5298ec1b84c63b0662dd5281098431804025fe76dff9ac125ccca2c3f6e0a017ef2cc340074981e2e0fed858042a82a4036e08817ea82b731a0428add318ec1241938073f003fb19417f1dcafe6b05cac3e6082010f9842805f9a0add028198ba74a07b29d024102176dd28198db75a054941a41970004c8032e9941074c01868001c2372907aa1df41d29069b436ea16010dba8480436ea0a0107985d841af8076e9ca9689a941f6c061981cb207a8c1f656d8ca8100dba66041e2006fd81bb0eda654907b6990e4100a632004192997a632a05d821298ca8185a632a0418b8063c8890361cca014b0077c436e60a01078895e41daacba3109065d6d8ec1069b14c5d82c1431760b060a94c68182a431a05a00cba7307b2e9da410610630da732804029cc581feca76907fb69da41da7ec6b041cbbfec610906e9718ec1ba4c63b0436e952010dba52804c9550a9c6c1a52c61b069318ca811a176e9281d8eca5a0426150a0156637296814c046a00d8522057bc3fb54a010d543180757b292810036e9d60100dba7405dc5d698ca8148a6e10d975280436dd4a0106798977077e071f81ca4cbae63b06dd718ec1d8ecb7a040ecba73904e0fecb98041b3806cd81c7c7b477c77000d9822043fb60a01001ba962e2dc8c1caf6af0689c1de6 0x418f67f506eb01e6e7be06392d9718ec1065bc18ef07d9818bf073dc19e1062f41f3a062ec03b71841061a803190d4106cc41d63069a41950f046340bf1220c1ec1ce9066e42841e2707806ab85c64b041e41d01e72078075076002a42a96b83c9dc4007ecc1d30068e150a986c1064acc06b076004c1ec818f206af8186407d06be83b65460107c801f22074f42e84b4036a158100d875004036e94c100d975304709753180401d50dc1531a60b06635d528184ba53a041e2e00495e9c1f267fb0769c1aeb068e41a6f0f24ba0d6cd4bc3f61520165d881860077d95fc1cb8070066a0007ac801cc8541548732a045481e7f00954240656dd0a8195ba74a05df000ba852804e3dab11060e02550c601077b41caf95db74a04198197e001c7577b7ef075ec18b9071c419ad06db41e2f00b643504196c078a01c2e7b577e00b653504192f065fc18b906bcdbe17d652d8ca8107498b632a043a41ed7d01e7b079cc1e6b06f06a8c1cff069f4183b0ba732805cc6982c107584029d4c41428731a054a1cc6810a60db8528058181823302f1c0fd85280528c036614c1060a6e1718ec1074d01dbe601970567569066c89d82ae16e9d2810036610a010d985280662e95281985b64b04754a632a041e235f51c03eb074c81cf206e078e81bc1b38077e81ae07f80b1459281d2c66c065a361798ec1) (cond (Nat.blt j 26) 0x1061c01dfc063f81ca27fc062c9717798a732a040062b01b6207cf5e063f81cea068a81ef0063f02860076c97178061b81dfa064e01802b00261458107fe9fe41beb07ab419234419eb07a9c3901b6b078ec18347fd061066bc18ff074dc1a21481f6a064e41aab06c941da106bfc02e9d181581e70101a7a0a448f0a607bb00261090198b742a0439dfc8007db81b2f00db856041b66078da52e9ce8100a7437041fbd0730e307bd81eac079e152e9ce8184ba73a053d01e34475542871b05ead0a1d46815fa6aab85c61b05d46982c10d8510804007bdc1b3207cb4e064a01af0201d72061f018ee072e819fa07b8018ec0a0c01da21c5a0183e077a907ea06ef01e7e063d2d9318ec1066ec1e7706cec1e2b07d881b2306091fb51065fc18ef0749c19f10db9518041f39065081d9746d001ef107bac19462018819e9062841dad001eba06cb81f29281b38063a81f377e607d94183a077981b2a0e1061f05804cc007be81ef2062061dc1b2d07ca09063a41cb5067d41ebb0639c282b075f6dcb186c106cd81de2078997e4b0648019221627e4064901af006ba83fb65201181ee794b732a0652e9ca8194db72a0419e2a72c61b041da5061cc2b0007bcc4f1ef818fe06ba81b2607c84036e608107cd81af700db852041830076f018fa0a08b2e98424107abc1b2d076e57c003726081 0x1064e01c3a4019ea072f01c787bd084310806152d8ec10619c2610820109afc5b83c43c006b77ec753a61b05bac007d8c1b7607dc41c8196c06cd01b01c6806fd8182e065b81b3a06e801e2c079c01932073f81a3e07c9198c1d4196a072d81a34064c01ff906e701ab006d0c1bc1cae068c021cc4201077cc28730fa0779418e106f001930072d01b7407dbc1c01a32065a81c6606df81e6e06fd0182c065b01b3807fdda06ab821cc8201061fc1e2b072fcd7a1062f4192d072c41bfb07afc1c31067f41eb90f6073ec1a3b07c841cf906853a0778f6ebf9ac132a610a041d3b94ba32a041a24001f34062e41b6f07da81ac192b073dc1a3707bf419290a1b41dbf06406de41e69072bc1a2d065941f780a4301b2d08194184007cec18b8064a0286c076f81f7506fb81826061841bf607ae8192a070b002d9514106db41f68069066ec1dc1e4193b07ec98e81b01961072b41b770799c1e3b0788c1f7e06cfc2ac1cab28c009751206dd7186c195b731a04196006ca03fb65601065841b2d061d41e21067076ac19f307abc4a83b01cb50689c1fa006d941825071941f720af4a606e534081ef507d5a907c7bd062ed7e81d330688c006fa0187406da01f6306406dc81e6200ba9420650a986c1062c01920072901bee07ac819220709019f007ab03a402610981203b9fe4007ca41e41be4))))) (cond (Nat.blt j 40) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41968071a81a3607bc84bc1bb6079881e7a07a981fbd06df99e42ac19a0065e81ff1073b01dee16d0ea10907ba84d6636dd28100a7435041a640ee061701f800658c28a7077e5407d9418f30739c1c3107bd419650719c1ba907e902941a3307bbc4b01c290618419a106db41a81eb9065fc1c7b06afc1b67077a41bb3079dc1fba06dec187c7419f7073a41a67072953995e01d03bd6b03b41b6176e12810fc0085422050a14c6817fa005310305be41c80077981c2c07bc01960071881ba407dfc2801a2e07ba8594197a071d81c24060f0197c06da0f07d81d07cc01de4063b8193e0738849c18776019f2061801ca00a906d0fd6b90e807ab069d61260a8068f8006e8c1f7e07f07ed01b754e00708c183b07ee818af078ec1b7f6fe381f3f065e41c75061d81c2b07bbc193f071857067c4183f081ee11c60a86b8001ba207df41f81978071d01c22060e8197a06d981c2a07bb8193e071801a2c07ba261358ec112a1c3001ba007dec1f01976071c81c20060e0197806d901c2807bb0193c070f81a2a07b9818735019ee060f01d6a077f9ad1ad4307af86129743a61b04006df81f7907a07ebc1b704bb06ff8183607ed418aa078d81b7a6f9065d01c70064e01cbc843a61b043d82079b401c1f3806df01f77078065c81c6e06ff01834065d01b60062a01e34073a0186f070901ee8 (cond (Nat.blt j 29) 0x10a0a01be707f8838c19bd072e4f06e941fc1ff806ee5ad03981ff4062e81c6f07ccc19a3072941ec1a3506fc418a30a0803a01d2706eec7b81bb516b0768403b20d01076c019c0320c8c16f91ff55bea576e128140d38f5c1e34001b81f7f0718c187b0a0901be307ef82fc19b9072d4b0788c19bb06e9c1bed07ac41ebd07fd01bb5062d81c6b07cbc197f072841dc1a3107fe818ef079ec1bbf07ff0197d072fc8601842b9eb50241ebf07cd471260a998ba73a041f6009431080557a9543761b0550e186c1078bdccda8d20ac0ab3cca144281001c3d061d41ff4063a41e7506ee41bbd07ee02e419b3072bc1a01f79065e41ff600ed63305169e98907ae01be607aaa56ea12810718c1f27062b8187700e65350419ea07fec02a184c107fa81bab071dc1b41a27073e41a77065cc806bc491dbb850954208050a0c4281428610a049078980070d4186d07fb018e1079b41bb106ed41fb00b1066ac1ca706007dc5dfc02ea108107ac01aea066b01b7807f941ba6065b81cf2072c01f818286787280ff78f001bb307eb82bc1fe406e94196f073cc1a7100a8730041aea0db8328041aeb7c1c3907bf41c31061a418a4061b4196b532610b041aec0788262e94e81b83c61b04260c4201001f7906eb01fa70a8066881c7e070b01864066901b705c1f68065077b018f6065981cea070d01ef8 0x1064e81ee612c437610a0419e7075ac190197b260063942864070a46f86ff2e990e41073a2616992c1854a73b0402a1504107eb41f7bba5c64b05fc2576e92811f685a732a047cc2614820152a430a0400728c192f07aec18bb063d81cab07dbc19bd072fc66819711c1d61236066fc1ce10708c1ffe0ff06ab41f69cba743904283906ff86cc6d019f8075b81cfe0a2a4b1c1ba2207b87c0900a75400430ff7e9547610a041fa43df980073ec1c7f064ac1eb7062dc18f20729c1f6b066e41cbb00c6545055065b2e9f196c10a0d01bf91af0a292129d4e8106df01d3a84a532a0479e636e968109853280479c196322c84a732a041dbe067c3f2e9da411a806fdc1ff20f3070841ee500ba9520419ec07690282706fa019e40a0ec19b27e007ee01fb2954a62b0615298ac10ed954805adc2615020113d54a610a041b790798c1e61ba2c61b06576e8a8194dba2a041fa20e4852b61b041bad62085db73a043b614a01001bea07f943981ffb06ef019e0071a818a20a08418f607a881be6072f01d41fa62027b45c1ee67a30c1e41e68001fb61c1be907f9039419bf072ec1c690628419e106eb41d01fa50a2064cc19a30749c1c7107cd419a50729c1a7307cbc5b01bf3079fc1ffa06eedad83a019bd066dc282e06fec28220ea06a0781655b0001fb5066881d261803b18c010719c187f)) (cond (Nat.blt j 31) 0x419200a1fc1c641fa0600610dba518048d87e01da5066d49e9e07ee41c670a18858c1a3d71d341eb70688c1d2506bc41fad07aa41ffd009852204188029484411c1d9f00ba425048c428e525088894720007a0738c196f07bec1ceb07ebc19fd073fc18fb0a1e81c3f1f56dc2321f40768419b1276681fb50718c283e13f068e5864907acc19ff077ac1b2b07fc72e9c8641071b01f3006d074801aec07ea01ea400a732006569cca816cff81ff40ed952805bba3c61b05852a310a048a87f94a90c681005067d41d79072ec196707bcc1c819a926e063cc2872070dc7b07b41ce307e9c1c3b0a0d84dc1a31401cf7074dc34524c1fbf50182322a594a984281580072e418f1064b01ce107e9419f5073dc3b41c390a0d04d41aa71ddfc29370c1c0196507bc419f3075dc1d3507eb5df81e90a9842813f952b225001cb7063bc286e0658c1eef070cc1b87a8192a072fc1fa3067cc1cf50eb070dc283213306a941a2d067c41d75074cc4d4907eac77b2e950e411262950a8100a542205de81fe05270751f722101107fc41cb3064fc1eeb063ac1926072ec1f7f067b41cef581a819a15c1d2f0629dade629d52810ba003072c4193d07ba41c310a0b04b41a2712f3c18e906490026151012250b86b4001c2f067ac282a12b0689402e984c1073f03981cb607de81cec06ae01f74074a81cae (cond (Nat.blt j 32) 0x41f7500a95130419e6314f1cac00799c1e310a5b0307ddc1f6d0678418b3077841d392eb062ddb07dcc19e5b95c51b054e800a5c8a84282300cba4506e97186c127e00a851304808b9819680a39c1f01cac0a0f098c9cc00098517065690c68198a431a042a550a010658e55318ec142357800029509010a4fdc46606d90031d84c107fdd1d836e98e010e7b43c61b0550f186c1007542405fa429d50a010b7542806e9b152c1007532004021d44c107f9990dd46c111cb402dd0c4107f881fe006ca8cb0193446c076a0ac91a8031944011c027806ac01fae9f256c1e65431904031945c1076542804032544c12ab001d70073f01cf4068b81fe0064b019a0076c81d300659c28ab07cb01dc1c700ab2270dba8380419e1077241fe70c426006cfc02a10c4107ff81fb02350610b30076c1bc282f0a823f078177266001d6c073c0197c07ca019280658c1cf807ef01a2a074b01cc29c19be0740a29c1c6c2221c1fae07506fc01b83e158c60085426042825541ebf0a0b41dad07ac72e94864123a00a5320050a94c68142a22c3d0c80071ac28661670a1f01c3d0695a8068941da9073ac197707c8c28819b927e0648c1a630750a2881c671fc068e428b0066d41881fbd241e31101b3923898dba4a041901fa81221e3070a99f6136dce81376001fc1ce8065d01f20073c01fb4068881d24 0x1460001fb7068ac1da307ef4cd41b0b00b9513041fba075e01da0078a82975569078801e22472525a8db54a042a190a015244e3002a01ead079dc366152010a1a829b11740730a854280429a22670a2acb0a6f8907eec1fb507ec41a25063dc01d949c1061f01e24075f0cb81d72063e801d508010a7981fb552b0689c1d6757d078872e5486415b2cb9510905da9d800255080106fa81bb8072b81ba676c434067d02860432436510a05ca50c281001a829a80a54af0a185380abc25419a907c077c419be185dc1b63132060dc00a1812fc1c3a326066a01ec19bd145d81b62131060d8007c6c1a028a12c283f4be06a2bd609f8a070e4c9528419a7067ec1e82ea54a010a494292307cc81cfc0ba066edde402ea558100a654304036a54410739cbeca06cf49f803b6a581060c01832543760b044a80365d50182a430a045b41a652b407db49dc1eb5001cc28363c36950a012b324197d067c428fc073d402a615410b006fe9dbc1ce000da95604e2f32eb0d98208049fc9d7fb65464195d871a07b2e946412e882a610a041ce806980aa4b940079bc1e390a5d12b019740a4d018bb061841d3f43600cba95058f189818be0a6ad6a9200a86360419eb62333dec9541907f2550e4172e57c0679d5d819ef57e32e57d001e6a078d0296f07de81f700679018b6077901d3c2ee062e802994401))) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x4021909410a1f4307db53a212e54e8106a919f4007bc41de307ff4dd41ac1bab0a09429b606ea418e9064acee0ef8283d0a1a41a66063801aa51c1ef50708c1f6707da41b6bc86e95b05d3218e8106584371d0a010a1a373fa1e8106f87a1be56c100dbc1db70a6c1bfc1d7d060b8193d062dc286506d941bbb001eea07fc01a64076f01ff636e076d81dba0a6bc1ffa1802a151010a1cc40a7a01f353401d9094106206e896f01ffc3e6cb843190428796723b407ad41a790a0fd2f01b7f6fb075e4182a064e418b30a1841b6106edc007ac01fec06980da81ff606990c5ba078f8007abc29bc07fac1a3f369076c41db50a6a029aa07fbc1ff552200ba8530402a1d441101e3b06df56dcdb81a610770a78875bf00a764604287407ac0b72d069d01b364b7062b81b7a060943721ca01001ee007f981a3a076c81fec36407fc0611aa7db95a056cc369d8a010029bc07f8c1a37078dc1fe70629d3c828ab533ba8431904007a941fe1068d41dad07f9c1d797740a4981fe50768ccfc1dab078d41feb0054213041a386705ae06dc18c9456377dcb54219055901bb95630a1cc1ea95492119430087426041bfa07a981e760a1a94f55d8077d07ef41a31076a41fe333b07f9d6ad107f841d7f0769c1e3100a8722055dd7a51dc3b69ca0152b3bd53a4ea07adee5b14ac1009642004006fe0f (cond (Nat.blt j 35) 0x5be93282a2c07de53f01981f331418f70a706f9d8850ac28bf081fa7522070fc1abf778001f2c077f828383b00a606f9828600a7bc1ff6077e029f106f9019243f30a1e01aa1063ec2070f9d80188186f0a29018f80c1ba2001f2b06f8c1dfd0a0dcebc2941be50a0fc29f00648cfc8287706a8018fa06afc29ee07fd41fa107e8c1ba506e85c42b751a05c0a288180197c07cb828a4741bfe79f001dfb0a0d429ee0a3ccfb81dbd090064841be30a0f400a3c828f8077e8283407798eb04881fa2a4b953a041c39079fd7896c15e96a9dc818a3749320a041dea07cd9096936e4e8146b079d5e981bb97a8001eee0ff0a0a81a7e077d82830063d82a610a0b81dec3a80a0d1584182a06a89ae8eb97e01bba2c1e7c07562e5bf5ad7e700db98605fad6b81c23062ae1254ca815ac0a2f01ee0cb53209041c353f55a600864220436e19201c96421904eb93818c0eb01e706b507b821b6d4e8177e0ed864804007b942821069d41ded0a09c1db9063b42a380a0941de337f077ac1e750a780282b538482a3e0a8f01e77068dc50748c7bc1a690c1a795ef00cb953058901c2c5fe57c57d5780029f00a7e13a018e352e0a83208055b82b11e118c1f6c001ee10a7b81ffd069c41de90a08cdec1de7063a429bc0a08428270715eb3a2069d4fd429d90a0100a8646041f614e400863210428a6 0x42ab00a1fc026150c167107dd818350aacc1873070b199828a60a2881aeacb85439072e190e410d6b19f0506c88007ce4292d5ac1380e306345006bb5c94fe45069d02a34065841e6d078fc1e3b3f35365ad06bac489c9c2aac5a9732eba62c15aa06b990c49f5c94036a19010a48c1f2f081aff6a006f67f072859dd9f19e01af1017d9adc19650728019bf06e07cb1e88007dac5981cb5067c029295a80a6b0372952013a6069c01ae40076546041aaa0a7b829ec071dc1aaf061882923069cc3b3d9508641063c41db23723e63be373063a81c28cbaf65b072eb996c1367076f818e924eefb7f2e681975a63b04c83b2bd96c13ba7eb1a0d9eca7a041b32a75c63b041eeb004ec28fe57d1290b450cf72e90864137b06ad41f7d241a6506a8029e40a7881ead070edf901da90688428f3360069f802a108412fa17b1b00dba738059819cc029d08c13777ef07de01f7606ca2ebf196817ecedfba7a041afe0ed742805d36d8e81001f370a8dae990864107cf01bc1fa2068ec29fb066881eb007898ee93f41dfe0076547043a1bb419a500cba850418036a18e012c1df70a2f418fd0ad0d5bc8063d828e500a7544040c954219041faa525fc9510905fe1e06b859881ab377a661071869f6e12810a380007bdc1f2d06a8c296e0a0f428370a0cc1aa7063fc1ea7077fc1dfd3b1077d42839)) (cond (Nat.blt j 38) (cond (Nat.blt j 37) 0x10a38428b90a2f418037258e01060e01c2007088186e064fc193e061f01863074aaa5d08641061f43fb5d6015f107ba0296e00d7644075fb25281060edeec18ab0628a50b286c10628c0102aed5f90a688d07ad01e3e0a5d828e200a643104800ba435041a693e6001fa31b42c1b3706237920297b00a854204a8002950d415cdcc02994c0100a65370419a706aec1b2f06bec18ac06bc01c750a2ec1ae2069cc19691eecba431904fbd737ad9fba5a04a9c28a33fe6000829781ab5797801ac000004f041eae07aa1b0a5a8ebc1aec3b91f436d006a980aab9606ad41b29681af00a2d418a83b03ae0065427041c01c42a7d00a5423040299084100a642304d9c19ea00a6525041ca406b941c6a0a4c0193e00d87440450a5ac7b4d9818f00ed985804036614810738c1dff3e2fcba439041881fe237406dd801a0301aff0a2ac187e06aac2a3207fbc36e58e013a007f8836ea560106fa402e950411bb00a5433041eb1068fcd9dd52d8ec13bb00db7500436550a013e907ee81fb800d975606e9ff1ac106da0182d06d83b7ee968177b77d002a77079e1d840299500106ad4007de02936286f818bd00ba8440420678c1c390c19e707fd40069f01af00a7ec287c07780007cfdcac1ae906bcc18ba5b213e0a8e82a380659c1e67079941e61070dcfe56cc1e2d0086547054f4021d51c1 0x43660c601008e836610201008e07a8023700dc986040235138008d0036e60c1008c8036e6041008c003661501008b82b4022d00d984404022b00d984204007fe01a2000282d069e400a0b001d9080100282a06abc00a8ec02988541002a3a00832130400a8e0020c8441002a3600532110401fc387a819829673c297b0a7cc29e70720a78c1c5188297f00a6437041cfa0ac8c29e407be819a32643bd07907bf82ad080ffc1ea2063e41967079e0206abc2b6c36c0aa8c29b406cfc1c660bc078d09e018b372306c8800a6cc1d2d071941f6d1e82c33ed0bb277fcba61905c84bb8067e0718c1f6b0a8f97d07981bed0a0e440a68c34301f63b2d2814712651e6068c90d404666fe0bb2eb183111c001f507da02a3b5f11e32ec06cd7b2e986413653b546e068bc9c3fb298641cba73190763b29e814610b600ffc1b41a2b0a5ecd84b9c064036e91010a5b429390a8d18c01fad0a6e429b7070dded01c2d06407bb5d76e92810a3f802ea604100ba98304c06c94361d42010a9f02a7207edc1ee7079bc036ea1010639c29a8064a81938062d81a3f201a7da984319058d41b3aa96431907e990c6410a5c41c29070ad2fc1861570d8fcb4a041967061d818a8b43ca1b065d6842c10628818b50189029ad601ebf0a9a82a740a6ac1ee10d87528043b61d6010abd828bd00a310504028c40c1) (cond (Nat.blt j 39) 0x10a7e02b6d073e0c00ba864041bb707ff41e6917e0a0ac1f7542a651a0418fb6ec07189ce800f47f000ba74504029d08810a7cd2fcb0ba2764aa0afe429a10a5c47070a538c1bb30709c4e109d9468106fb41f2a066944a92b32e99464152506da41ae3075ac19740654a9101c77081a3f2e8064c0bf400097543041b6b23012c002d460ed0a7b9fa50a9d86810708c1c2112506d941bad06fa028e3ec6543904be0b8c1b682e1129a54c63b0767b29681003a02a210b00a426c0b10a7f5f9029e90ae982a750a9a42a670a9943d01fa107df43cd390b9c1f25073a41d7d12e06899c44197c4a34a2067a81efb0a506cc82bef3ef06aedd06ef82a290fb0a3471071cc44b54b64f84bc4b9a42c61b0763b29281002a660ad0a9883c039429fe0a10f1075e81f7e12b4a02690a7982b829fa0a9c93842ba30a9901f7a0688cb919391fc1f22065e419e707be02881b2f0afb0fb01ab8681bbb0a8983e02811b81c700a2f02b230a8d01bbf313b1e8c2af306e8819a1064cc6cd1c41c3ed9ecb7a04296bfecba69071d398ec1d9fec7a04027606a90027506abc027406b90027354d982a0402710649c02700fd985804026e0ec009b41b7e009b03b661201009a879002690d985380402674ea00286b068e800a1a82e9d8a010098d0940262423009843660ca0100282e06f88023e0ed981804023c 0x1cb753190419e1069f2125d4e813b70ab9800751242e013c060e02a3d06a06b2d18c2064071cc4067e41c7106ee45d4eb81bb500a504ec183706906a0a3e84902a705b00aec42cc1d3c07006500a861204296106fec19af5c1b670a0ec2837065801929064ac1fb7004e42a3a060d419c1a109d50681005421104d814b8bcc01d508810fe2ba150f5e071b41bf717c066070c93c419c1976076c4d8ce0b30ab84a520a06129d4a81527610a0402c4c8182e0600610a3c42a3300cba75041a83e4ad53a4c6d800ba7610580719cd8c1d82801ec2a41bf106007be41c31070981842929076ac806eb43e8de8c98036dd5813be00ba5450418f314292356a4a629cc681063832dcc4241063a5536dce81005a81ca916b0639418e7001c25069e0c841969336003c0ab04a018240a8a53dbb2e99641074a1306fa0283c0049818225150a3943bc2a3b57b536065ec03fb2d010fecb480418e407cdc3fae92010c2be80a0b0029d84c10a08c1be307a064a02929063cc1b2f07dfc1fff063c4068485ff42a3a0e90bd00a6422042a21541c37ba7ec6b041be0070d3b190864106fe819b232a4e406684cac1bff2f60a3d41b7bb54c63b04bcc02e950c106384036e9501003e9fd882428b94c38829fb1c4cba7619041c3006ee84fc1bf54b406bb01b81bef3a8363c65431904bc0c9400bf27b0f77f3)))) (cond (Nat.blt j 47) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x10054312041ae20a2fc1d7516c06ef41ab4068a01d2b001c3c071dc1d94ca010b0e01ab60028320a0802afa07391bec01780aac42a795ed061d0580bf002990c011330780a4e02c1c0e957e060d49070dc2bf71261250a2b028225b67706f92e5063a8019508010b1b818ff76d07007fe402ea11411fd00ba87705fbc18330aae42933068c030abfc22310a3c418e606dfc1af91ff2a9001fe207381c8c78c1af806394074a863a059e828ee060ec8bb6ff26281004dc2a145754f0060b47b95d85bc2a702f35270aaa04ac1c30072906d41c6b0aeb41fa8078e01e240688c6a14a8b06aac2abe06fa01dea071a419f306af878c1ab328fe81eb2070b01b6247e426068ac19bd0e456607194794ff829fe096902b01cf65284fb0a59801e300cba550419740aef42cc2f41d700c1c6e06aae6294ca815610a5841ceb10197b065e8006aa0899d36d4e811ed2fb5ff1ac14f50a4f801e2073be9d318ec10a2b000709c1c6212e07f2d5b139cbaae9950e41077801ab4066945942a7e121077e8021d50010b106cc01c79067e02ba20aacc1c3e069ec196b06a815ac19fe060882a654fc0ad81bd849c488d811ac2c6b067c4214c420106ab5cb329d086410a4ec4126128081aa03bc0abac1c380ee0ad06794196e07dd46e401b91019a41bb0a70a0e3b7f2de81065bc196e015bc1af307dc819a1 (cond (Nat.blt j 42) 0x1002b2e079d028720acd01cb67b70acf8287406b901ffa161074902930076f01d2c0aca828a800b8752042ab906fb002dd91010b0942a700a9b82a76075c81d6e070f03f6dd601188075e41a33066b40064063071f02c233c286e0acc02bb50aca81e70381dba0aa881cb27b30aecda3440709427365c00af8018c1881c7b0a1b42b2f072c5ec82b390a1bc2bb4341db90aa840361d4811ae017079b4286b0acb41caf7b00acdc286d07ecc2be40dc8758042b3200a6433042c380a1fc2bf40aff9ee41cbe1a62c69c6941daf076c59961f2592810abd81aed067f1bd41a2a068b031ac1ab1a2735068b81eb81a9943ca1b041a3c001dac06badcba1f6e4e8107695be4287307ad6e57292c12ca314a4c42810a89480185c2c650abf81c700a1882b240aea41e64eba6439041dad0a9d4f0afd802a595c107291e942b2c0a1882c790ae955c9ca1bcc2c3b6f525ec2990c42416f3076941d7f4610953108041ae367d0a390025cc4c1067901eadb93ca1b0436e54a0108752080429fc952a10b04077d0b1c41bef0a8ebb68c4241075f41d7700dca330419f7068899d80078dc28350abdc1c7977a0afa8206fb02a350a8ec1d31070841a2e001e360a0d02af60afa41ca9171074c01a2d001c61078d428330abd41c777780b0f82aff0a0d41abe182bbe0afa001d4c4c1ea65319072994c641 0x107fc8292e176ff9968106e8419e90728400ac060902ac1ce4078901ff00a4b01cfffe65439042aa9ca7e65b041b7e071f819e6b8c542a0419ebc54e63b04006aeae31d0a815a3dbfec7a042aa313b0029028c1cbc0b0e597f3073d4a076881dfc073dd7bd1257b3fb298241b9ca74a06e729d681072d55e425d0820106d9bd9508241542a60b049bae7295281001f01ec1cb40b0c517eb073b40365d101077cc1fbf0a3ec1cee0ab12a0ba7428044a1d0b186c10649b67b1d281071b098fb1fd96c1b9c754a040075074072b428270a3d52c0c8828e700ca61307b2984241fca6109041c6697ba65a041ca0074941a2b5bc12e075bc007006f072a0287a0acf02c2f0aa801c660b0e450b0942bbf0af842be7681cbe077982cb37bf0a9e82a780a9f02aae0ad901d7c077801de20ab8216e5928185b974a055f01d74067d87802a74301aa1076e01da00610a3fa176e5281069fd5b42941d65267268001b01ac1ca40a1d82b380aeec2bbd0acc81e78581cba07789eec2aaa101882070b4a73e7c006b06a0728c28750acdc2bbc0acc41e77541de10c1841ae4328201cb97ba0ad8428770aaa42c787e55cb076ec3729960106c851d96981bf606be5a61cf1c9dca02c6f07b91ca5b65c0a8d800acbc1e750a1cc2b35072ddee02b3f0a1d42c620a2a41ae5081c2a073a06bc1d730ac8c1bb5)) (cond (Nat.blt j 45) (cond (Nat.blt j 44) 0x43d0a0acc81e6a00dba65042ae50a5942ab30b1a829bf0f2074ac2cb20ac8ca898842af90a80acde5d2d8ec10b1bc1d650a3072981ee4079a828360ef2af6790a1982b780adb82b6207df15de10ad86c100ba852046f41ba51bc4af5b55f90a4901d245e007106ad41cc1bb6142be44661bb1ae06dbe14a986c11a6076fc28710b08c2aed0fec95806571d0a811a3013cd7906c178c00eb0ea0748c2caa0abec9e82c68074f81f01c7f07af42d690a0f42cb40a00b2802875cb96109041cf562706b901b63842961b0402a6114143e3a50aef0fe818370aff81d39075801cb806dd83725520106b881e3700cb97504283200cb95704dc01c41abd142aa50a08c1de10a4dd3d260a982c11a10a8c9a0db8208044f979ae5318ec1079c82b7418706ab9c5c1cf6061003843801cf9060c01d3907acc2d3f078e41d8c94ba63a0402e995017eb0adc60a50c68100d9544042be71c217a075c41ffd06c06bc01cf1718943002f02ec1cf40b1c41c4182b074b41881dba642a2a002ec2e81cf3060a81d3300fca65042a260909819f6168079c800b90b8073c42939074b01cad2a4428ca7f65b040060981b1f8d52e98e810b600fdba5042d330b4073b41e2d074a0182d06a8418d0ae98681381ce84c9da7fe6b056c0036dd1010db4208044e654209043c819ec75da74a043e000ae0ad073981e26 0x1072897f82be40dca8480401cc40c10a1e02af4971a60b057e50ae5c681b4ca73a042bbd004c84c41d6a0a3901dee0a1f01f240e70a3802ce70769418a107dc81da365b974a042ba50acdd3141bf507484fb81eed1f6069b402150c4107b54b973a041d7c0a6865ce986c11fa5f4004b44b01d650b3883881d7e00b9744042be00758402e5d08107bf42da90a1f42cf407a8c286f0a2e429ab075f81cff2f606f981bff06f9c288be821d4c60106efd49aa5d442415741f506798188706dcccc81e350aecc30b7071c8183297ca65a047881be806ea80127126074fc28b5562074ec1fe3074b870ad841eb594ca53a0470dc9428042bb106e9c1f23ea7f65b0400ae841a7807ae42c41c94f81d3707efc2baf00b9422043729d2010aeac1eafb4ca53a0400a1a43fc3f81d37075c802e5d58107ac0ac41bb906f9000fd0fc074d41d700ae072c41eef0b5ec2af10b2f02b2d0a1bc2ce6079d428610fa076a42c742ac62b0ac8d30addc2b6b0acec2b33537079cc1f3b00cba610429e80aaf0283a077e0296e5ba0a9a94dc91b16200abe938c1eac22552d8ec1146fc1b3f5f2985a61b04f06f816817a87ec79836508201564428510a0559400f70f6074bd1b550a186c11f42ab003d43d01d2d079b428390aa0a4bc2be90af9d1ad6b87807d53b01d295f55b9060e19e56f17e02c295ad002d72) (cond (Nat.blt j 46) 0x1569070b400a7a45d85d01e2b0a2dc4981ba856875ba63a041c2b0028bf1232b05661ae070a81ba6ec75319043c000a2f45cc5c81dab07bac28b71280a5f42c3f0b7905c02de00a49429f3077981dff0b6d00299054157400a6515041f63182a99e96b070aebc1d7c6ae0db9808041be906da02c2207b803bc1de898a610a053950b02c63074fd4c3d950c64147706da42c81c62dbaf65b043902d81d7c078842c88a8026d06d982bfe0a3da50e986c10af95694016a169327077d81da22c1d2b57052a062e41db726b2361028b406d9028f407b802be40a6f169252ea0e815a40a0841c48d94ce60e986c1008167166075fc1d28062d81fa757356d076d08cc9a82cfc0fc076e028b90a3cc28f50a3e42cfe0b3d81bf5072841e23077fc2be3072801aea07ae41aa80a2f422a20a6dce06ed428e9070800166165075f818b5076e595298ec107cdd6c03e8297f0a7942cfa975a61b041cae5c1c2000ea842055074dc03a1d001069f94f36179d2c15a60028b216013f075e01eb80f50a3b828f20b3d42cf7076cc2dbe0f1073d019028e80a2a81dfc0a2e8f0b0d82c344b606ee02bb00fdb858041eb106a802a2700eca63043b01f7e076bc1c7a4c1d730acf02bf2075c8029d5141141d81d6257806eac3729d60161a9325398ec1dbfec9a040139138075c41eb10b3b88f0894036e1181 0x10a8c46bbb2994e4107e881cf20a2c002e1d501076b01cf207fbc1d672b8073b82c69077f09ec2d660a4a42d6000b9846042c6207c98293c0a1902868073e10ae1c6810770b0dc28ef26594ca73a041e82c3807e881fa60a4b82922070ac1c2e006ac6a81de307c8c58029b50b1dc29390a4f42d600a3f4188193e2cf070e42802c3f1c2caf0b1fc4f82bfb06d07bf4192552118286107e061074dc372a520107e8828640a3b02b680b0dae329ce8143b971a055e01d0ca1c4281001e620a7d8b841bf406d070942928006946901dbd0b4e84e9c14907b0b08c1c330a3dc2d6e07bf428e91a20a4cc2a25077e018f40615664ae07ddc1c79071841f3700a975704dcc1c390acc83081ef606be41f42c200aef81bee07190f941eb0070982ca4073b55d40076ec2935078fc4131006646886841dba0a88958c1c3e063c41df5781f740b4dc4dea5d0c6410760b0d57782e97b09b40076e02d3536f070d42932078f05f42ded0065103055c021d442010b1f9b077acefc29ee2b9072dc1bec065070dc29200140b5985f45f01db507bd428e10a69c2c6917a0a4bc29fd077c028e72c29ef07bcc2bbb076a01b7706fd81eed0a3a43a4b8c18f70a7b44a82c7d074c53cc1f6f12d0b1c418ec0054313054f47f0f071c01b36da7f65b0403729d810dc7548045076a03236079dcda9b9329d4c641))) (cond (Nat.blt j 50) (cond (Nat.blt j 48) 0x4296e1750a7e9606cf41cff0b1e8e06790c2c2182e2112d078b41d760b1a8ab09e018f0074a81c620b1b0293607ee80285d06fc6f81df70a7e55182c3d07694b981b3c0a7a42cab0a8fc2ab90b5f81e2d30192e07ba41ee30b38c1e360acedee420b1ac1dba0b1a5eec18ed07bac2bb306fbc1d27005cc6f86f41df60a7e14073f42c78241da42e52c1ee20b5f42ab806cec1ee8078d42b3a074cca27707bd3e99086410b5c8cbc1fb907ef6a610864107ad9ee81c310061701bb1ba077cc29f54402e1d0810b0e01b370a8e82ab40b5e41e2d075b820b2f8307ef81ee407af82c66078c42b36076d5ed02c647b6063a01ee60aeb81bea0748803c2d6c0aff47071c06e46e01df10a8e41fab075d41dad071f42d30066f42967064a04901da906bd41f7500318e1b81b7077c029660a8e02cbc0b29ad72992810b08c1c390a9e41d2007fdc1cff075bc016b1b61b5077b829f0301b33101f2a079e81cf50b1c02d6b075f0ca0af41c76070d41c6f07b981e230c192552c0b2a8016a1b51b4077b429ef2c1b320c1f29079e42d6a075ecc9caf029670708c19ba071d7a990864107b9001b31b2077ac29651680a7b4906cc0ab01e6f0b5986c02a33102a7b07e941ff3075bc5b41d6b0769c2d81c770c2a231610dca958041cfa076882cb6006c46c01de90a58c59829eb1c1b2e2aa079b42a79 (cond (Nat.blt j 49) 0x10b794ce8287a0b4fa5ca986c1079f01e730b4e43073a02dae0a5dc29b9b8c972a041d680b2a8006406c060066079c4ce42d37079c0286333b2ff079e8bbf65f98ec132f0a5c81baf079fcbb41efcfe65429041f290b6d8cd595298ac107ff028740b4e029be0b1881bb32270a1a829bc29ef428e4638076d9b82631cca810a5ccbb41c6d0a1841c230a6cc1f7f98ba72a0662dcca816fe13c0a1842bc1c3814d903072f02bb90a38d7e663294e813f33f67ad01c601e723282e70a5ac1ba80b6c0b9829b90b0f5ea31d798ec17a82bb2b90329f98ec167c3f4078c41cb776d5f301851a0a68c1e6532f2f30b4a41e6e2f50a6d42c3906ea8ef81f790a6cccae6329ce810a5881be5529cec13cb8e61698ac10b4d254a986c11c1bf70a69c29a35bc0a585cbdd8a1298428108048e079a0bbc1ba43b807dcc293f72d0a48429af0b0cde8877660779803fae501feba769056ab63ae8a8101407dbc29a907acc1fa973f84b952a042f41d2f00850c441e68ec654290429a80b0b01b7d3b1079841f6c0a9d0293857806ffdc995e41bee0a3d0297e2200b1b9dedd8252e94a8173b73e98eca5a05d8c042a6150a410a4a0bb836550201007064f401c2dea0070b7ac01c2dee0070b7c401c2df40070b7ec0202cff0070b4800182d210050b4880102d230030b4900082e62007802d371bf077e02d77 0x107cfc2bbf0aef41f01942bb910190180d3690a7e42dec0b3a41d286a91270a49ccf030b084296f0a4ae529d4e816600695f207ff90ec1aa37f527e43e002b42902b028c2a4280299e36306fd90a81ee007ae8cb81f3d06332fd97e65b04184a0a7d82ce694ba82a054b8d942de80749029ed07f842dfc3265cdb829b106fb81f690b7d8dd4188283d0a7fc2ca307f8c1d2011ec0c8029bf6b13220fec948042cba0a49019e531cca8117e0a2843c4007e0a70a407b0a137207aedf0a0e81cfd06fc509429f20b38848029203353640a7f02ca00a2a1fb1fbdfadecc27fb0a489bf9afc1cac0a2885f41c79001f81e828c28029fb0b1fc29f10b385a865294ca817b207accd802de3073fc1bef42307ef989419c29aaba7c61b05eb5dd9ece1529c6c12f23287b8241baf001e81d828c2881f0bf8f07ac01fbb0a7d429f70ab8c2dfa070f402e608813429ac071b41efe07fd02ce4301dee07fc829bc0a58828fc0b95328042e94ca01ca5e63b0480a78450a685e9d0a0372a1601125a54e63b04d73b07ef4c841e3a985c63b04095ca73a06d729ce8107fcc1cb4001e01dc1bc1c81ac2ab807a941c320a6882e5d4e010a4dd52e60a810b2e01d700b2c8bc4355042010a78c2dec073bad3260a810a5f02caab8c975a06d725ce81072d01e2f072b429a8075d41ff02f6854a61b040067063)) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x107707bc828e507ff42a370b8f01c7f076fc29ef07d842d212c2d270dfb41d2fb8ca75a0429fa07a841de736873a6310a4f8286206c073fc00e20ba0b90b60bc0b8e82a3507bc01c7d07cfc29fd0b8e0eb428ed0b6c41d429ed241dbd07bd81e828752c1d38472541db7101d3c0a8941ff716a681dbc077a2532a0e810a4eae365d68120db81e7e0b6c46077907dcdb1e986cc19000e00b70bf0ba0b3076d02e353aa0a3a82dae07207bb41c7a0a7a860b4881dba0b3f01ef30770a1c88074d51bd254d972a041ac2a2d0b8d829e707486d325ca8106c0a7d0bc81e7bcbea85a041de006d361002ec2cc2bc2e330a8b81ee9071d81f380a7d82e313a60a3982daa06e0a79952e5ca81076d433428bb07fcc29fd162076d01de00a7b4282fb5d972a041e32079dc2daa0a4d01dbd07b3650a6f06b1d002c02b02e02e2e2c036a5c413a207bac1bc286a0a8b02cb00b8dc02a584c1070809d01ee40a8a42af70b0b42c2b0b0a429770a4cc293f076e41be10d9753804369d4e010a79c4c97e42973362665141c6f076bc1f310b3c41daeb8ca53a06e3254e810b6f118f727d96c1139074ac29f4002a02902a41ebe3333740a8942ca90a7ed98c032e94c10a0810f50f01aa57f743e46006fcceb41f722a10aef800a60a20ae0a50a707af0cc4cc02a230b29c1bf826c42c0abbc1ee207ed41f6d 0x4447400307d880081eed003b43a42eab3b90ad802ab8061a819ad0b3c82aae282c32066d420b4b12f818ab076c158028a04e00b3e82c60076f800ec0e60e820ee09066d02c312b25ae066b02b3f0baa92c8be840b0fc2c3b0a1f41a21076f41f3a0a5dc18aa37b067c4187fdbfc87a041f64c86f95b0400e30e90e80e5066a52bc2aa610abd6ac2b3c0a3d12f01c2d061f03bac953a0419fd067b42973002ab007dc818640acd81a6a3a506fd81bf40aa8800e50aac42ceb3b20bbf0186306ba42b370a3c4e981c2a0039439020b0a819a52ab0ba8c2cee06b841b762b3003902f83a438c2aaf0b3a42a7b066902aa52aa0b7f8ec02efa061842aad37a067ac1ae01ab07ce41ab1a76c95b041ae6068e828ee068fc00e00e50e80bc3b3070c81efc0b8f82a3d07bd8a98280287b081e37074f429256e3074f82d234780a8cc1d650728c29f3002fc3a039c2f83842ec2e3d3b20a3c82db607a07bec1fc287a07bd4da8eac2a3c0b3801c314650a0802b2868a074401d3d4770718958440c2e650a8c9ed82d220b3d82bf81601ae0a5802e8dd58a4236c077addfc1bf37ed632071a4182f476070ac1faa0afd9fcc183b062002e82f43981c304640a8c42d2113f0a4fcdd028e707ffcec5cf58d029617b86660a7ac00bd0b90e53b0602e3b07be41f42878381d3b47507181d5298ac10a3bc2db3) (cond (Nat.blt j 53) 0x1062980112078cba75190400ca6b5002781b6900216b10d9000900b28000c40a0cc0103091b40101a41cad00406a072c40101bd846800507255ab401419924f90044818b10054390050650610060aac40181806a401922f200613713d079a801c4d84fc1eb1008065073f002818468c0242f7e009069060c00201a018300070680dba948040141981d260066dc42f00569b43300465a776003642b690025c1afa004b1879b0621283c25c286b1c4073bc2d710b2a429f50a8fc28a7078dc2fc2a670a19c5cc059769b282b660a1a81cee0a8f830a7d02ca20be00a975504012955731912b3de125614402868073b01fae0a8f040b5b81da74e1076b83081e383b62c1e3567307bbca805004a964c4904954559078942867073ac1fad0a9ac8f02d730b40ad842865068841daa365075cc1d42a67004a449d548e4dc1230a1981cea07eb212e98e810b5ac8e82d7142a0a18ee3299681b5ca63a043b26120107ba41d6706dbc1e2f0a2b02a6a0165493849052125c3f91346123302e3e5e6073d836ea4e0147a7fb2a17684240739002a54c410b1dc1e2f0bd9c2a73075f8eb402150081061bd2dc1e2b66942307288bf4be01b33668060d801530a2e4024ea0020fa001cee00303d802994d4100a0bcb802c2cf800b5c0283d43c41f2b0090a9ac0202a6e0070acec0182e6f0050b9c0014ad40 0x10020c1e8180e8000c288194e84011307c66e0041767a529d4a81004062))))))

theorem ok : empty (outer blk 54 700 55 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 54 700 55 CC8.ok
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
