import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,true)],[(564,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x421d502010048c21d4c2010048421d48201004a0210c820100498150c8201004d003f72d01004c84c403b72d01004bc03b6e941004b403b6e8c1004b00372e981004a403b6e541004a00372e581002c0036ea5010048c03b6e141004880372e181002b0036a6041003f80372dd81003f00372dd0101100da9710403c02ea5c41002e803661d41002e003661cc1002d803661c41002d002e61d41002c802e61cc1002c002e61c41002b81d802a61d41002b01d002a61cc10039403b6d94101007000a986504008c00d06d00a98630403402e5d841001b00361d8c1001a802e1d8c1001a002e1d8410019802a1d841001901e40261d941001881dc0261d8c1002c40372d58101900ba9520406402a615c101700a985504007000d875404006e00d875204006c00b875404006a00b875204006800b875004006600a87500402c02dd940100900a765004014000017c1005000006f0400c00000fc101a000000f04021d95410140098745040480261d0c1013008754604044021d510100f0087542040280261cd41008009873304024021d4d810040098727040000001f040261c94100000033c10087522040200210c901006007432004010010c850100000037c10043212040300188414100a006210304020010840c100600321050401000c840c10000002fc10032101040000009f04000023c1 0x40273e652109040271c65210904026fa65210904026da64210904026b1f66542109040269fe32109040267fc32109040265ec32109040263cb32109040261fa3210904023fea3210904023dca3210904023bba32109040239a932109040237f632109040235e632109040233c632109040231b63210904022fa63210904022d653210904022e0fdcb980401b622c0dcba9804022a0fdcb880402280dcb9880402260fdcb580402240dcb9580401ac0dba9580402200dcb8580401fe0dcb7580401e30fd87580401e10ed87580401bf0dc87580401bd0db87580401f40dcb6580401a00db76580401f00fdcb480401ee0dcb9480401760dba9480401ea0dcb8480401e80dcb7480401e60dcb6480401e40dcb5480401a90f875480401a70e875480401a50d875480401a30b875480401ba0dcb7380401b80dcb63804017d0b875380401b40dcb8280401b20dcb7280401770f875280401750d875280401730b875280401aa0dcb42804016f087542804016d08753280401740b8432804017209843280401700d7432804016e0b7432804016c087432804016a07643280401680a5432804016608543280401740dcb41804013908754180401370875318040135087521804013c0b4321804013a0a4321804013809432180401360843218040134074321804013205432180401600dcb808040125) (cond (Nat.blt j 3) 0x100cdcdb0cd2a61d8a4100e97b6e94a41005e72e9d4a4100d98cbaa61d0a4100ca3e9950a41009b7b728ca4100defb6e8ca41005bfb2e8ca410099fb724ca41005af2e9cca4100ce0c82a61cca4100987b718ca4100dbfb6d8ca410058f2e98ca4100ae0be2a618ca41004ff2e94ca41009fea5d4ca4100d97b6e9864100bccca0bc2a61d8641008c7b7288641008bffb728241004cffb2e8241008affb71824100ce7fb6d82410089fb729824100cd7b6e98241004a7f2e982410049fb2e9824100afcbd0af2a61d82410048f2e9d424100bc0ae2a61d024100ca7b6e8c24100c9fb6e4c24100c97b6e0c241003e72e9cc241007c7b718c24100bffb6d8c241003cf2e98c241009a0aa2a618c241003bf2e94c241008bea5d0c241008cea590c2410078fb71882410039f2e988241006ffb70c8241009eaa60c8241008a6a58c8241009ca99504241007fea5cc424100b8ffb08424100b87fa88424100afff288424100af7b288424100aec2cf2e88424100ae49a2a608424100adf2dc8424100ad7a9c8424100acc7b6a5c8424100ac7f988424100abfb588424100ab7f188424100aafb188424100aa77188424100a9f2d88424100a97e988424100a8fa988424100a8729884241009fee9884241009f46f6a5884241009ec6faa1884241009e729484241009dea5484241009d7d9484241 0x1fedb7690403effeca7690403ed37dedca7690403eb4abedba7690403e927ffcba7690403e727decba7690403f4fed97690403f2373edc97690403f04a1edb97690403eeecb976904042dfed876904042b36bedc8769040429479edb8769040427ecb87690404253affea87690404233adeda87690404213abeca87690403ff3a9265cba87690403fd432fe987690403fb430ed987690403f942eec987690403f742cdc987690403f542adb987690403f3428cb987690403f14263eefa987690403ef4243ecea987690403ed4223eada987690403eb4203e8ca98769040101d400cf8401950dc10022be00f94fe8f8aa61d924100ef3fb19524100ee8c87b719524100ee3fa99524100edbf299524100ed3b2995241010a7fb6e0e410109ffb6d8e4100bd7b7298e410108fb6e98e41007dff2e98e41007d7b2e98e4100eb4f88eaaa61d8e4100fefb6e94e41007bfb2e94e41007b72e9d4e4100b97b7290e4100fcfb6e90e4100fc7b6e10e4100fbfb6dd0e410078f2e9d0e4100ec0de2a61d0e4100ae7b7190e41006f72e990e4100cc8dcaa6190e41006e72e950e4100dbaa6150e4100bdea5d50e4100d9bf9950e4100d93b1950e4100d8bad950e4100d83a9950e4100cfb29950e4100cf0bc6a5950e4100a87fb718a41009ffb7298a4100eb7b6e98a4100687f2e98a41005ffb2e98a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1985a32b0404fd975a32b040570984a32b0404f9974a32b0404fd964a32b04056a98a752a04056898a652a04056698a742a04056498a642a04056298a542a04056098a732a04053e98a632a0404e797a632a04053a98a532a04057c53898a432a04057a85a432a0401ab547632a04037bba7c21b040379ba6c21b040377ba5c21b040528654c21b0404b5973a61b040528984a21b0404b1974a21b040520654a21b04052298a631a0401ed547621a0401eb537621a04056d321ca0b04056b321c60b040569721ba0b0404a1975a60b04047f973a60b040563921a60b040561821a60b04053f721a60b04053d521a60b04053b321a60b040539521a30b040537421a30b040475963a20b0404e298a630a04053121a430a04052f421860b0404f752d218750a0400f552b218640a040529218540a040527218730a040525218530a040523218430a0401f5543760b0401f3532760b0401f1541760b0401ef531760b0401ed4f9521760b0401eb4f7421760b0401e94f5321760b0404f3521740b0400f7547630a0400f5517630a0400f3417630a0400f14eb217630a0404e9217430a040163547620a040161417620a0401a34e3217610a04046c541630b0404bf521630b0404bd421630b0404bb321630b040464541620b0404b7215430a0403a7fedca690404b5fedba690402a9fecba690404b1 0x406fddbe975a0406fbdbec65a0406f9dbea65a0404edba7c65b0406f5db7ea4b0406f498dcb4a0404e7ba5c64b0402b7b7c864a04027f95ba84a0406b0678987a94b0406ae676987a64b040674985a64b0405fd975a64b04067098a754a0406e1edbfc3b0402aaa64fc3b0405adedcf63b0404b1cbaf63b0406b9dbaec3b0406b7db6ec3b0405a5dc9ea3b0406b3db9ea3b0406b1db8ea3b0406afdbae63b0404a3cbae63b04057bdc9e63b0406a9db9e63b040577dc7e63b04047bba6cb3b040479ba6ca3b04026a965ca3b04026ab64ca3b040268964ca3b040624654ca3b04046fba7c63b04046dba5c63b04046bba4c63b040277b4c763a0405fa654ba3b040634987b63b0401ff94ba83a04026f54b763a0405f6985a73b04062c5f4987a63b0405f2985a63b04057b975a63b0405ee984a63b040577974a63b04063ddb6ea2b04063bdb7e62b040529dcae32b04042dba7c62b04042bba5c62b040429ba3c62b040427ba7c32b040425ba6c32b040423ba5c32b040421bac752a0403ffbac652a0403fdbac642a0403fbbac732a0403f9bac632a0405e6987b62b0405e4987b32b0401af95ba82a0401ad94ba82a0405ea85b432a0405bc5a4987a62b0405a2985a62b04052b975a62b04057e984a62b040527974a62b04057a983a62b040523973a62b0405ae576987a32b040574) (cond (Nat.blt j 7) 0x16f25f83e20fdb98805becee43f660a0127842e0fd984804e857e6e1f292c10e86a64ea3fc1e21e02700fd974805ba5aed7a5cca982c1d97e63b042e5cca0101fefb6ff2ac100ee5fe7b6fea6c100ee773faa68100edf6ffaa68100ee5fcf6fb2a68101fc76fb2628101fbf6fb29e8101fb9eca6372de8101ec263729e8101eba636e9e8101cdb65ff9ac101dd5eaa61ff9ac101ccb65ff1ac101f87b6fe9ac101cbba5fe9ac101db61ffa9a8101dade8261fb5ac101ee76ebb1ac101edf6dfb1ac101c9365fb1ac101c8ae5fb1ac101d8761fb1ac101cfddd261fb1ac101eb76eba9ac1019ef727a9ac101ea76e7a9ac1019df723a9ac101e976e3a9ac1019cf71fa9ac101e876dfa9ac101bbb65fa9ac101bb325fa9ac101caf61fa9ac101ca721fa9ac101c9dcf261fa9ac101c961fb29a8101dcf6fb25a8101c85cda61f71ac101bfdcd261f6dac101bf5cca61f69ac101db1ae26372da8101da9be61f72da8101bde1f729a8101ad25f6e9a8101bce1f6e9a8101bc61f725a8101bbe1f6e5a8101ab2e5f2dac101aaae5f29ac101ba6e1f29ac101b9dbf261f29ac101b95bea61ee9ac101b8dbe261eddac10149f2ebd96c101cbf6eb996c10148f2eb996c101caf6e7996c101ca76df996c100ba5c9f6faa5681017d773aa168101c8f6faa168101c876fa6168101bff6fa9d681 (cond (Nat.blt j 8) 0x11250db541806d3218a8133762d011cdef1ad0036e610106099aad2f46fdcac61b9291dbfec8a042cbfa990e410ff12d6af011bddc81d403f7298106f06089abcd0c91bb1802990cc101dbd9d50fc1fdde50dc0372618106f00fdc84041cda941d8046a4694b41b672200b7644046a43f403a90d41066062011fcfe5da5fe856e167755610e942e1cca01234759a81d42dd8ca010f9010f99b10d99d19c01d5d99fdc3f6dd6013f53002e60d814306bc6a873672c0b83218042e4c86013724b6222b4c973a06d3260e815a62a64fc00c975206d5324ec10fdc758043b57acbf50004310004e5a84fc0b873180404706786b200b87340402e1cd815661ba4f822400b7634051943a506e7008430304e47e0b87418042e1d0a0125c981d8c8601547321a07a98c824100a63230505cc82814e50b5410806d5328ec100d997f98b89f8ae2d725d2810b542180406f93715fb189cc042566600b8744051a6e329928146e6f4ea6430904db57dc2e1c860126e00fed08123a962d7233bd0fd283f6e1201fca6439050bc916b3dae403f725011f43b0b8c974a0403f63f46fe6243ee39ca0f98d3a462800fda940403f6a1010fd9858058cc46390fdb838048b8ca73a0407283b20b07a76a06766703300b852180498c8d5694ae4adc2e14c6010b854180478d19c03a98d416e65e600fac3f72a601 0x1013dd38d7bd6add0aa0eb0076410043e1cf11776062b5e36833a5a46ac0b7621804ef6df725a8112823b29882411f70fec9880418837261601ec962090499212588681ea641090418404610e81019203eb6e70063201040298c101120014a1f9038039885a8eca632906df729a81012cd4941e82edcb4036ea10176614ce0ca81a95d003a9894167b43963d3ad00a3213042fdef82e952e98e817405ee4a8061e5dc90883d01830728076060c8e0e73d0e10c019bfa9842417cc9cad42e6152010b00ae0a137e4247ba7b00a654b973a0615298ec132ccbea85a047d41a83f6d52010a5192b804bb5e706e0bd0b03fd0b84218042b8184182872006e76a3fa73a061cc3fb2a6014a300db9770418818c1b43fb6ffb26810db5218052a1c38b6fa1c2e1c82010ba0076200058e98b5c972a04bf403725cc10dc98480402f4c87ea2b0536656274233770b84108042a4dbad7261281000372a10146bb5c872a04c2ee5360139cf7f76ef75c4130ef7215c47a307f54b873a07fa98ca4127b00183f6e4062e4fa819c36dcca01279cb7ea3b07fa98c241fea320904fc0bd029c04bf77b07754b863a055c00b5ca62a04efea62090436d502013ee00e0703bd00b874204036dd1010db421805af83f6dd20130183000db75405b81ad1bdb2dfa9ac11370fecb48043fb2d6010dc874806d721d281)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100b984005f914d89d03fd7f84e8f8805715af061a5784186b5f55f91670619dc0b963f16a1690a90eb00a6325049d82e9946010dba658058b89c89c0372996011b17237a107c7bf7a90fecb88058a837259601006521106e729968126984b973a0612e54e81854ba3b07b258ca41060ce12e58e81ecb9629054e588681060b88060b02e5d5201ec97529058d03725d201415320a05d25886810874108040060cc18355b74234421504201974ca3b07b25cca410b97418044c40574063bc18a677400cb974043a04dc4a91dc1f01ec700cb95705eb03fb2560100b854005490308182c1280ab5ac3260620ac176011d43c8c94599cacea4e8c2844d85d51fc2bc056e7761ea1e60f20b047473a0f1324014bd78d5b41d4389efd1bdebded41dcf247a48cdb0f179bac0258c9411ec1dad04ccdc9b883326754963b05cdc1827007c03725d6011bbb5c962a061f258a810740b8267206940528201c003b298c122b587947ac2e84a43f11a41b9edd19c025d09410097525041ce1325ca8112206f0fec848044889849947956fc2c85ff73fa6281014857e42d048c3d918c1a018b87b14611337a1061bc18710694eb6c594b1260076210051b9ad8da8d981c01853c88903fb24e01eca630904bc802e1cc810be00b97360518038dfd9d5298ec1783fa9d6010dca858059f529e4f29ca81 0x40062bc4f848426150a0107d00e9f2d398ec1cb7e63b0612e8ca81062a10adcc68106600be9bf93c98c262e8ca8147d3a17f7017c818226305f55be13a00ecba10403ae99c10bb5b2063a818e6063807999c80194c9c1060dc1fcf8cfa5d07a5e107749c6c036e61415e60775a25b2ecb6329059fdc060a6152d8ec1eca732904d0dca758048e8366106012230d9854804f985b63b04214c86010640c03f6e5010c0062e903be456f01b5bb819ee5418be66276c2f23c9062c938006756ed237dbafe6b04365d4e01429062bde9d2f4bbc36e94a01016ac18b50aa3b9062bceccd06a5b1067316dc1a15cce2dba47f19c402ea10812e2067a0f062e018eedcafe6b058ecba612e94a8184ba53a052dc18a919d8e1298868153a621a04261042010629024a00be79b0018a1481e95017d018ac84ba63a04ebc02e610815ac75998ff0ea021cc860156784ba73a04029cc8c1673066ec2610860184ba72a05ae52a469418a900e6325069cf98ac138365d52011bb2dd4a41063ac7e4371d52011e4c75e62b0767fb1e81014ec2e9d5201061f212dd4e8100b754205d4e98ac17fb0b53218072d798ec1014d1d52e8ec10a57bd98ba75a072fa9d681cb7e62b04261506017f354b721a04053b7eb1a053d0e30fecb980436e6120156f015d94e018b00e600c9842040372a501062a14b2e7721281) (cond (Nat.blt j 12) 0x402614c41ecb953907b2e5ce416962e82ea00fdb840418e337dec96439048ec97539053dc58c196f4fb0618c37254a01141a700659821d08601ec9543904186c0b954280406a13f06f62a05fe01a805c44ed4bc93ef85b974a0616e59281509f49b9dca6a057a02e5c8601c97e32b065f28ca810619772bf8ec100021d50414419325b4ec97439042e5d0a01019d19ec8947b42e994a010ba64280616e992815e65e82c193a5204e212c0036e5d6010db9528052fc182b064dc066d66862a55381c061c819e91b00f10fecb78043f18fcda59dfb2990e4116967c5b40f30087212042e6086014e44e85be5e0064c92eadd70cac11cedc215086014f6122b8c754a04a257ec03f98d41278060c36ffb1e81c75e32b04000b98520436e6160116b0fdb858046918b000f90db7548057cb6dff9ac126f015e92a0021cc901060bd0a49a80620067ed8d018ee5785f60087320042ea0ca010db83280402a60dc100b843104182f1c036e11010db842804187f0b50087420057c0cb97f95b86e45f06d6d324ca810b85e3b4c972a04ee99812d8182e00183962e5f50638c1a3e06c07662132f0b200cba65056f3b2d90e415eb663731076062bc1863525843a60b05cc6982c100ba8220402ea14814fb403660860127028206098084a632a061698ca810707ed142150c2015a0985b64b0426148601 (cond (Nat.blt j 13) 0x43dd8bd9ec3e03f91854ec3ec48818fd002f42f019346b032201bdc1abe6fa1e26b912663b0e20e50e70e406a4f100b8434041afa0648819ac4ee608f81b8026151016002e15101066e80215098106a9255298ec14d8c8021484817ce6e90ae57957b063dc18f3063d729f98ec1142a8695fb8c732a06e329d681dc7f63b047cc5906b42d9f6a70af32501bc5bbc03994d4100a6435050f019aa4e66a6cb9e65b0403b2e5413271a800b95420725f98ec11ec064f86a05a8caba9fd8ec101b9c18f0065e818f816d3ea0f16787ee0e30ea1675e2332754a32b07b2dd4e4198b754a0406e306a9c19a600a98430402a15101063a81974622066b06063c859cf919c9fa02e9cca010e35b900a753104029509416fd98ba54a0406bc06394196f4b10b97528059c81aed6b067400cb97504bbc36e606010db9828045a95ec183553fec631090436e08601062dedd718ec1b8c752a0436dd4a01c75e63b041c406ae6b16b30bd079062e819645f21f6185e452e3062e07062a018a20676726ea063a8ed01cc8063881a3f1bd119a8361cca012ec7c025d4c412f020e98188b48c52216e065e9498186e44d069f0197238f061e9001ab9aadac05d82e81d803a98cc12bf062907c803b299c100ec63704187c06166c6e43ae00cb980046d818e306c068e018bb062c418b3064f59a41aa1069fc1a7d 0x518c3fb662010be066c81b2f06100a975504b0fb425201a610688419ff064d5bd61f6592813f012aca6430907fa90c241b95ca4b0767b29a8100eca430407714be7e04720668028def01a64065d9789d658ca810659ee5b28ec101d9ddbddb92edef51bc197d0b30669d67b906894035d91013214b800a9437041a3f0659c1b390075433043fb6a60172d2fc2402590cc1062a9b981a325ba641960064f8193c00cb93306e5328ec15204eaec9fa3b05d76e5281d7ec96a043fb5d60101cf4196d06c91d88a945b48a01abe6ff069dc19a106200eba63048d8ff91891810f83fb20e010fec85804196e00c9832047b80326148143800a983504b8c706ba019e1066e419ab065d402e5cc8100b97420402e5d4810c1b267a487b964a05ebc1a2b061e5ad419330688485a924192d01cd72e7a9ac1067c5d2e58e810097431041873009653107b2e50e410a911ea41a276af064b419fb75b932a0568b2e7a8ec1064940067d019be066a019a4063e0ff0ea02b1d2e54a8174b962a0418ea0639019f600b752104500b954004197ecbea65a072d7a8ac15e8061f00a95410906552886c11e6061e5d2d88681cb6ea2b04072355d2e98e8146f066f407216e81e76be12b6600e70ea0e90ec06f4d3d91b87066f13e0647000854330446f34211a406095abdafc4a262e9d281064d9d0e982c1))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1759642a0450d4d8183c066b01aba162067a819bc749632a041d80068f069d2cadd728ec1061ec07fa069f16e003298d41066dc1ab53b1749321a041836ca63209049f81aa327c001b2a06dec1981a78063f0197a73a170060d01aa2069b00195054100654250419a426d066804e09b9888196e01ecdee81c418528c1891c5df4db01e4182552752506ab41a7336e06f066d5f521469067e551818fb065fa64309061f2592814b7ec9fa6b04ff03b24ca01067dc1fd18d83c1a7f01ed5eb9ed81b1c47e751b10060801a6e36e68032dd9414695213684ff06906a9c19af06e841a9ddcd981cdbfdcc436dc8601069f2df24ca812cfd50fca9ffb290e414b0b7ca42a0473b03c1e45b7ca32a0589bfb28c241076421805aa807f7069fc19a3065fd58d59419e1f6d928146e01ea93dccf93d5f7f5069f419a55f7065fc197d52d06587b932a04fb819ea01e85ea5fcc1a3f701a7b7ddacce819c4e985f947f0db965804197e065e81b3753c06206506401e993cdfd529c19b5060ec1ba70d9732805fc01a784a0b97ca3b04f065edbbd7c4365c86010d87218065ee8ca81b97c32b051cd3f4196f01dfd3b1fb92805801b2b066b8ccc1b6c7ea541b681418aa064f1b81bf04c81a28eda43090492d1b4037290c101dd41ae977c4e97eb47d066accc01b697e7481b650097541041b664803b698c1 0x1778214a01bc18bc068908f41af66b806290036e9c01182062a419736b97b1001820060e4186a4a406e91fd883eb0f8feca639041c3d5392e60699cfd9eca7a042fd1c90ebf298c2411e57ad01ff01835070801af0061f9dc8361d0a0152106800ca6330419fc23506b881c3806bd01b7e7f000dba8004f903c7f29d0e41ca75439040329d14168ab66369d681469061841a3d0b6152bffb190e41fec630904032990417a21ba001828068c41abb15da4298294365d4a012790a6141ae4764068801a2a0d9e1ae0721d9891e30018210bf0af4f10b04bf0a406f06b8dd8c188d068dcab47a72e5d0e41cb975390428ee5f18ec10d9741804365d0a012737601019fa068919c9ac8361486011bc85d974a040060e41af506bc4fc4fc818755f52e20633f501cf980d93218040365cd01001b71060d4b4fd00ea765043a9cca013713023eb2630638d7a407f24fa4a20b00a04e20a14b0067a98c25d6ccac1268103a98ca012f8067e036e9d6015b301fb9fd418640ea6428042ac1ee98eccac1064b1a89cf1da81c86b52b831007eb7f24f3061842a41e52ec1e92a41af306b9c1ab307091cc61769928106d3680fed85804193f00cb735052a819e00d87318058956f41b4192773700032e98414e74ed067ec006a98ac836e5d2010db9738045ed780025cc8c1301ab100753260401d4c841637) (cond (Nat.blt j 17) 0x40070a0187906fcc187d06efce06ff4186f068b41cab2697fb5770679de954060f4aa81b357bb00a6405057f81b6c00a860305fb5ed42e9d0a0127e1b2b84c63b05efc0062b41874062801af606fb8187806ee8906fe0186a5ae572063e81ca90ba852804d1c1cb8069d41b3b7e30ddfca90e06cbc1837b85c64b04ab01b6c0018aa061c55d41beb061d41bb7182f95bc18f7066a419ab4f5329d7192c182a541a04029d48815ec2e30018a707190186d06dbdeb41be7061c41bb300db972041bf0061883e520065427041a631019a50dba848053c2129d4a81066ac0061a0187f071f436e14a0106da5ddddcc9e036ea0a0106c883f6e0a01060a76ebd96c1b85c63b042e9d4a017aa753a60b041b2b06a840294c94106da252e94e81001c35071c01c6206cc81b3806eb83b660a0127000d98220509c6808b1df1e804d1ec1ef81afe1e15c1b240bb068f81a3a1f20084212040261094100d984404365086012ff2dd4241b7ca65a0422f4060912c86cc573c001c2e06bdddd4186156f06adcd00ba94205aa0e94a752a05cfd3c41975feca60904196c060d8eca7a0436e9d201a74c63b040069c81c3e00cba75041aeb06ad402e9c88100b972205cbdd2e60a817381a8064f15901966edfcb9a0763b2de810fed828040062d9d52e82c1cb75409055064db67b2de8100183b06bf01c26 (cond (Nat.blt j 18) 0x41a7e0098625040218848106ea97b81aae0749801508481854b62b04014c84810075325041bec0ec4af1bc0609019fc0b30dca948054fe529d4e81262068917f019fc56800dba74042900063801a74073c8ac018622240085210056241c390638d78d6fd6f41c25068bc1d08fdafc4b17e4182500ca6030419f8067c836ea06012958c3fb6520100a8211041a27069b4a060cc1be385a321a06536e8e8100ba32504006bec18b7063c0e069ac7ecf073a4a9c18390709c3b66160132307b452841cbe486b87063897c01b2200cba63041a27067c419ef071d8291af42b436ea160195a632a042b50a81be1060ae169cca8106bb08e9aa003190d410a10f5062007069907d0807388a801832068901ce02aa2a952c06c80d07f5e85e63f40ec9858041b29061ec03fb2541062c17f10b50c01b3a0c18264a36b606bb11802e18ca01577001bba0073212050e019a70018aa068f87b802614941072ec9e4182b29ed5eddac402a149410637ee0ba8548041be7061adebc18a347217f1c036615010d9521805bdc1af1062c49fc18735214f800feca50418a27fc28187e06ec952e9ce815ef06cbd08ad72a0a810018a17ad7018657e32989c1a35072cc9c4182300a630505aa1eb818a406f9888018ac06c881aec208d8029d094195ba74a0425508601548732a05fd0029cc94106e8e52e9ce81 0x132967200643030418b90639418ed1b677d06fff2dd50e41096f0dc019a20018f9a7b752a04d00a72120406c196b064c801d4c9c136462f066dd6ccc881a7f2b42b62d6c69d718ec10ef0e300a75240418f37253a40e684a732a05ab01c26081bf62a206cc0ecc00075427041878754c63b04029d080176e0dba4280436e8860172206190006580192740ce96a58941a752aa2f8661069e41d3c0b5070a419af6ad06fec193306da47fc1ca9063f4aa43260860163e063983d4032e9c410ca752804183400a753307fb294e41b8ca52a041ba784b752a04400754320418b500a7545048e8033743706bfc9c4e8800c1cf700a98270400c18fa0ba821804006ab022786321c300192e1c906cdc1be160186b06aac1d292e7061e418e557327442e72300192d064bd7061a81d2b0d9852804706cd41bbf06aa41d272e5061dc197d0699d9f5bfc2e0183d0818b9068bc2d02d40064ac18f4181d3d06cd01bbe061995061a02bd482a531a04196b069a4298da0006a981d242e2061d18b01a644c18665f007f06980048186506ecd7dc1bb506a944fd89d8ac1bad00b982204040186306ec57d41bb306a8c1d212bf073fc1bf90650097325042158904ec1b743bb00020c848106fd0d06180182c06a81fc9fe09a402a0c941062e5bb49ac1b6d063dc0063a81ca5063f8b060f81cff06eb818e00a4))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x58b81a6a073a019b4070a84bfb69cca411cd068063ecf801ae112d062d57e10ac1d29065f419ab065843b1a072c5ed41cb506fa49fd8a41ba9cf18ac106e626feca32904c0ff4c673a621a050fae1718ac1491e81c2942084b731a0401ad7ab4333f0002a419f25aa37107488197606262a0e98218058ccec81b3d06cec0358c9417b20e61758ec11a93ec42f002614c6012000a336b6b406bb019a606f981d3b2bd3ad67806ba19e81aea073f01970076b1521c86813e20954108041be8b83c62b0448d060c82810db8418040065d03b836e1520142d853a62b06e1728ec146806fdcfba12dc8681001e0d81aa4e897d41aa9065ec1bf10f60f5061f41cf1065941973064a42d2536e0e81069e105f85f066c07680186c538721a0418bf753a61b041b3006ca108d30098534053098310805dfa0edc8681001c49062f0ce4197406fa81c6838014c8441071bc006f3376a03795ec068a19901ab466606ad87065c81be85e8b75c62b05d6d8ca812e775ba72a041b270718c029d48413be0063213041a2b071a448c0069074e41977331065b01be212d37363e065f83e6086015e95e10658d9e41c75200194c1c106ac0d006520105d941c710709c1ab9fe65309041b7c07190efa52dd4e8107ab73c62b05a81aca536dce815bf07e063cc0061064e01971074bc1d6d0e6070e8dad8d819765ba 0x6129d4e817e5064e72dd4ca410dba41805000a54120419a612d130111961294868184a531a041820063901baa00197941a320a041b600608000678c3b019fc067e8ed1bf41a6b76b072f4fd9b841b312019a798dba5a05ee85e428c193666407088193a072b00294c90184a532a04d8c029484810b8060a4182b06fdde9e6371d6810b4072f0cc8015084414620019f50e53ef6ba06ca8eb5bd81b2e07d064c019e806ff8ad01d3e066c8cf81a6466206bd81dc1d4e063b850a8521804fd1d8d1ca636dd681072d1d698ca810bd0aa06fc41bef63977914fe04070fc0067c4384ea5bc8fad8f81af22818ea064c0197206ca9f81ad81b266b806ca01a6073e072b019e406fe8ac01d3a066b8ce81c24074d0813d141bf006fb9de09070a0036e1481b8ca32a04883b2bd8ec11a51a7160138064ac4e4085b632a06e318ca81070880066c44adf3e785ba32a041be8770002e019af06a0683a06e93e2635069c41ae9073bc1b217b76ad06bf419bb070c41d31066941dbf072f41cb9072dd0c5ef44d83884d49433620062f41aa30613d5201b7306cacc097310804c69882810849c47000759c2d4df5b981afe066e01bf8075b4bbcefdaa81afa6ac06bf01d2e066881dbe0e450fd5506ff1061882811375c0611905a12841c3042784ba31a0400b1066a018c1841cb03796e206be9ec10a9a3bb) (cond (Nat.blt j 22) 0x1063f818fc25ee802a150c1854a61b05eb836e9460100a75100419ac421698868185a741a04186c066b0a0b5074e98da552d8ec106cac0068a81a631333fb068d81c6c3220ac6ea181bb4390f5ca01ab000c64240419b906fb43a9abc1af576306ac5ebc1cfd06aac780ff090687a71020749c3063c41d2f066ec0066d019244a57b4001d25060063bdf06c941821001a3d12f069e0fdc1a32071a0bf82a1b9803b1894106ebc90065303041d3843772206fa019220e5065e1e7c18667fc00c321307fb18ca4162c001a211b81654bb361066b418fd47e52129d468150197e063b82614420100a8511040126068d819fd1240be065c4fb9cdc1aa57a3073c50c1bec1b6f06dac18819e1069fc1ae97f30dba838046cc5a5143500a8521045a81973074a41d250748d5c914b51458c306efc18f9063dc284e00a853104e7f2001833060d4d54a321a040067dc480fa1cc41b697019bb16442a6f506d95fb42e0196b310c0598196f074955b818bd7f198dba4a046b59e019fa075c9cc84ec3b650201066cc19e706ca41ab30098402043b615201060ae129c828185db72a06dcb182c10019ef064f4698b060ad1b01bb3063b418eb28029d500106bd036e95201001a250f5067b11066c068c2b41ab83ff6ea06ce8ef5c981b3e065801a7266e067c1ca0b7f67e476a281cf6073d01cf243b7fa (cond (Nat.blt j 23) 0x10b973080436e102010ff069861298c281294c03ec1a7e7f4072f80081935005e41dff4614a316b077c9ea81a7476e069e01a66074067c97068d01a2a06af02e9c86010fed9580402a18cc1061d403725481241d6a1419fe06da81d7a075d93ba55318ec15a500a7321043cd4841b3e418630a0548d4e03d41cb91f5001aa117106ea01a7f141d663c1b01941d7c281a2c2cf841abc4397a206ad04a419bc06bc1fb81dea068f8fa91edd981aee069d01cb40b0064c13fd2851f802ea1401072dee3190a81067d8ff07a9d298ca811e8005b50d5df8b06ac01b26068155298868154a631a041ea5006310704006e801a77169431077881a36079c819019e20e80ee067b07741d740076300041a230ba730804edc1ab277806aa81b200ff4716e073c0ba540804ee019b94ba4ec0a54ef067bc606ced2b01e7e3e01fb75a621a041ce284b751a040163069cc1a3a7819bc0fb46d73806b807c5b801b2624187284a721a0449c4c818a1067a457b71030679524b6079e9f94018c81c1064800160069c1b46a73506af419b96bd18186f125130061fc19e70ded429508601074d10063f81d3c067a00068d44f99066dd1a1aec4061b4029c85011a185a721a041c85546066c40068c84ec1a6b06a9108ddb01aba7b807499195ae01ab417f581a3e071d0ca9cc01ab8071f82d1bc9cc81bf6381bbc 0x52bc7065e9294006c8daecc32807385992dd7292c1065e2dd328ec1061ad0d036dd0a0185b932a041a210688cb95282176dd281001afd078dc90c1cbf077ac1aa76763a306bddf941a2d119cc1aa1727079e1b90ab41cfd064c52a9f8c1cb777972937f332333001e3606bf01dea06a999d4e88806bd9f9002a58dc1068ac2dd8c20107aa15994a5c901d2e00b874004890aa41d2f7bf7bd62b07485b80192d0c1d8c82016b0639072e9294186077432e32d00306ea58cc2e18c20176e001be306ae81abc501aa34c2801db70653ee062acf065841829381a3506c069e41dad07b90aac18b166e37b1c021d5001076804c01a2e4ff0c1a6673806d901afe5310a14fd53400ba840053c01d2723f001ab706f81106a80193e068c81daa062b84075f81a2c4fd076c95298c2810610629ca069d4a9d9a8ddc1f01db306807b80197d2360b3382e83a610201061d9cf81f4006ad8e069f4d064ec1a2f0769c18ab06607af81dab3e8064d41a2d065e42073ac8d053e0301b29221181dddec034193a068b81daa5b606507af41978066d8806980036e9941141b7b076ac1ceb00b98020538d4c54d00281a79064dc1a2b0768c18a70769c8c079885f00d98408054c82dc007898806edc1a7764187f0b87308041a6c27e66136e064d01a280768018a44f80ba630804972b06cdc1d018f9221))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b61060bc1d3d078d5454d95380182b36f07494197f077dcec0dc8007a801b6606cb527706fe06a075b81c81b01d2806d80182e074f01e34069d933d3cc1d243ac060932e590e411134be00db97404032e1d41065ecd801df33ac001b6206ca5be81981b81b3c060a8e76c4ea2c1d20065e0aa803b298812f6078bc1aeb6ba3e7074dc1a7106acc2841e3146d2403fae9410feb98806e7b29e817a806ca0be403b18d41a7c652a04032990c1a7c642a041cf0069d92c41a78077a92ec5066c15dc006ce41b200786f1741941b330608457634e1a6eca3a041cf6065b8a81d06c9ba9bf0ec16af4ac073ac197d4ae069cc1a754b80779c19ad4b7061c538a9d70cac1764001e6f06cd5bb59074f4185b073dde0788c1abf6ae3bb06cbdff41d2b0d76308048fcb91fe1fd81d320894a872b675001abd6ac3b9078a4cc52b036e4ca010dc932804207784de8cf0006cc1ba019683a8073b81cea3a9cb9fa3b04ec436e592017ec062b81ea5074c8ecbb7f2e2813b2001b2c079988dd849b901cee55e804074b0eec2076f019643e366d061d8006bc868c1a67069bc2e594a0106dd000798c19c1aee06ca5cb4cdc1dab068e507a533e5402994c411b533f2b823339b801cea0b3077aadf294a8133f14193b36036decafe3b04d81ef1ea01cb8067a019ea2fe063a81db646ab75ca2b06dd328ac1 0x42b40372e84177c429fec3209041cb0066063a215370ec17ed060bcde49e8c9c00bf102b14841aa432d067909b81bb0003079dc2ac1abf070bc1e3b0619c183952707bd01dbf06eec3615020106aa0006df42a42901e6b06c9dbd908d406af43d1ce01e39078dc1f6c06ffc67a72a832d1a76b90a77f9076941861075ed7e830689d7858981d7d06aac1f436dd0601001b6006dec28920a7079a41b256f442111e94a99addfdccacd73606ff41abb078dc1927076941e3506eb43c81f6a126078f41e273a006ad41db1622429067fd0f81cb9072d6d8f28ac1064e836d8c201001b3d3d5b01ab4078a01aa829390025d484106adc1e3106ea41e3306f841e650a32818270ee07d981b216f03fd06dc4183f075b4ee0dd53c32e58ca4106ed03658c201078d41e21549630a041aae0db9548057eae5728ac1067d97e01cae00ca21305dcc1ca93e0d96ec2b040070f41b34078f41ec6eda632905ff81aae078a01cc1af86e73f406da01836075903e41e300be06ba8183033032f4f6323fca6329043e9dbcef1ed4365cc2015a3330cb9732904ccc006da81b310a907606d901832075801c5c881b8036e600155dcd3c447e50c182b4753273717e70749cee0197f76b2b173306ce729bf0ec1066b92fd2f41cfc06a993a41aa4066f81df84f34e8001ea106d9d37716ff06b075bc1cc1b41d29) (cond (Nat.blt j 27) 0x1076c01ba007d8c1bbe07be81b7e0607760ea0621c1dfe061e01936075d81e343eb06be81e6a06be039dc7b746432306bb8029d50810da75480418f617e00da7650579868c4c419aba7db32a059075b818f6da6ec3b050dc006ee01ea469dc1c07ac0390029d8c0106b9cb078fc553f281b7106cac02e9cd41075d819ea3fc0c03b718c10608418612cab8eb4cec0076981b7606ed03cc1b7b59807ab01eaa201e3c09a9901c1a2a067f1db127ad43a36f078063801d6a134300072841b6106ecc1eed06de82fc2e5576b075d576b0076ec036ea08107aa81ae207f122063a01be8061e8186c061a81da8076d8361cc2013f736f00eda840419e407e075bae1f28ec1001da006dc01bae06dd523a07e241d98c7a743407a981ea40ba06af94d9a8042a706da01876061d0192806ea8cf81d6c33406788e98fd1fe8cb0da4bb4006dc81d7f06dbc1bad06dd03b0f0688c19f576544b7a643307a941ea30b9138079bc1abd0075431041bea06f981bbe52512c341be853467e06d981874061c81be2064981ba833c067c81d6a06ba819e04f03f21c47e032b00d985204a929d30cac13303283a2001b370e80098524041f6b30a8c1ab807088197400a75120448c1ab3137001d7806da03941ba606ad8873e0b2281e7e06f894b8186e064801d64066e8fb01ba2079f19e26318ca8198b632a041b3e (cond (Nat.blt j 28) 0x41dea077a01de4066e81e665793fb06d983060881b68ca7f63b0418e75f8077d4a001f322b5541be513d06f8c1c7406eb001d94801249ac1de70798c1821077ac1e75077a419b75763f8075dc1de1064f5d770ca8198dc32a041b21069941de3065fd3d0824a076f43a8b00b8634041f3f06d98bd436e98e013eb101def0cdfc3b6612012f106890192e07a81b80aa995784c013607384193906add79c006ef419b056f4ef06ec14895f949c192c5a1079f9af8007ca4ab01bf513430d0083213040260c90106be41a3d00a9737041db47f60e100b9831041be5077e47068f43618ca01073c018b8077995e05062a818a800dba62059901df33add8eda6a069970cac10bb062c4006fb04ac4068e01cec062d01de20d7632805fbc1eb97ed37d062b418af0b9002073b0006fa41f6e0f506d06b7a1481f7d079d41e3f078a41b233f6061f418a367006c9402e98cc106f901e782c1c627fc2b6367573290dc1bbe141d7c066d95a1d2988681edfcb7a041d3a1dd76d8a81001db606f901f69068341e3a3f106c801e741c1c3e7f8190cc199df03c01e24061f8193c075f0188187a3790b100fc6350418ffed7fc6b05d76cca810ed7548040076c41bbf07d908063078d4fb01afb079bc2070e4ab55a8185ddc3add077fc18753e7075f419f75f6061e41bbd3740609cdac28d4fc1d75001b6c 0x1078e93fd5a94cc196e07af019f806a981dfe078801e224b806f91ecd3801aa4069077f01f3a77856d5e57a713b7a40dc732806df298e8106ce81b3cec7f63b05d91e88706ecc1861066aced08c402e4c90106bb81af6b4ca32a048bad728ca8107af81e32079b906e9828157c54b921a05aec006fe01e2752a5b907e90196707ae5488ad42ff67b1d681b95c63b043654ca01001bf22e416c07d841901b33069ddc077bda6c1dfb07a9418310fc741c21501e3507dc81b7920e06aec1de1073ac3060bc1b75062ca7fc3b0418f4077e01df46250788970018c1886301dbf101d2b077dc36e9920106391b065a01e2eed8fa6b04006006fb41f3c2bf7c1bb606fbc59cc8c3241ab8073a818b455606cb81a725c1dea060b03dd83c1f6d06dd01df607a801ffd6ff521069d10077c01dec074d019ac75dc63a04fe52077f513ad40c801a33064f41eaf6ef2b9068538062001beb07ce8af5d785953501b2c069c15077a0182a0f558d07dac1b72077d01a76079f81eb6079d81a665391418e0074981a72077c01dee077a819ac454dd8a41dfc06b91000ba603041801ce90ed752805d76d8e81001be707cd8ae4584f401b28069b110779018260f1481bf6078a81df0079e81b6a5dd6e98e81077b4006f941f342b713f5c1c7634e06c981a6a3c1de2060903bd01c1f6506db01dee079e04301dec)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x107ab81dfe06488192c5b2cb96309051c51ad1a10ad08818b5429001c31070b0bfc6ac1bbe0604ea06fd9f953c81e3a07b901ab8078d01e32078c019ba201d3406c901b2c63c07988234b6a930bac1dc998187a001f7f070ac6a81c30070c8c881bf906dc41a217ee06fbd5ed590197f07bb41a2906adc1e31563078bc1e3907b8c1a257d3a41bf57e44f106ad41e81e2d06f9c1875066fc193d5766ed5be37626506db41b6f5692640b95218041e6895ca32a058a56c81fba07bc57a94e9cc552e4ca810dc954804196507a8419b9774b5c932a040070941c2c070a8690bf01b6b067edfa01be957506ac41e29078cc1ebd067fd4f994e306fbdef93ac1aaf081be1061bd5c1b9cdc08fc1b67563241eed5bc0798c192923e3e206c940070a41f780709068cbdcb064b01e3a06ac01e28078b184e206fb9ef53a81b6a06ab81cc1e26078c81ebc133b9ca63a0446a02e2061c48f4f801afb06c8c36e48601b9ca32a040070941c2017f0709d7a01fb3539065d81ee85310ee501b66067d9f8c1be40f84af078d81aac078901e284be06fa9ee53981aaa078b907282ae729d68100ca733040070885f01bfd452ec1be77b64e306aa41e21237078adc95cf4193b079dc36d4ca01769b5ca63a0483b806bec007db81bfa17907084bc41bff2ed381b60067c1ef41bbe064883c92a41e2807ac9a 0x1527181f790ff07ddd10dca638055e41a3606bb019b45b6079a01e6407c881a24068a0ffd1c9080476807ca019b685dba4a05dc51dcff4ff09e41b3f98ca32a040071881c3d1bc071081ba306b9c1f75341ae9079941a21062c53b0dad3ec1c277f65230a506f9c1e6b07bd41a376286b45ae429001c611bb07ec01c3c071f02cc2d01c13e81c267f552206e881ae60ab078f81e6a07bd11201d7c079a01d7006590182037e3018a63a77614b67bc063e018f4063c12a81ea4181efe065807079e81d726231424a262706bc89001eb1079edd2e4ca81754b93b056f41eef078a40070f46dc1fac1b6071e02bc1c380b0348079901b13d81c227f14fe06288e8dee018ec0b96328040258c0c1075b1cecde018ee079f8193a079d12901ef87fa063c80298c0c14af4ac06fc41d6906dec1abf0a4078dc1e6307bb41efd0d6f85cc1d7b079d41bb952c07c940072c1ae17d41e7406de05d05d4007bed6f01d7906abc1bb717407c8c5cdd6e8ca81079c80070c42a41953bc4064853801d71064e41e6706fedfa93dd7e42064c51b10bd09818b942d006bc1fa4070c01c700a8070dc2075c019387e6079e01e66078f02981913b81b7606ae81fc1e325e913e072b819a8064d13891e01bb4078b81f2006aa00070bc29c1d6f064dd7dc18d3b7b698c241063f92f41e64078e81bf87e74f40a0881ee4) (cond (Nat.blt j 32) 0x56fc9c81eea0dca958043b2a560107b981ca6738071a02074f01d3a7ec07c98183f181b76001981ac1a01aa16fb06a9c1af106bf5fbc1f25060f863210019419dec81aa665306dd077366f900b98440418f307bf56981c3707c8d6f818bd10300ca623041aee06bc0bf9fac007995e8019ad060b1fe41e3f064e40070d2d729ca81078b41ba17f5462070fc19ab7f700185f00cb623041a7f3deac1c7d06afc3081c37070d51a53400221066a92d10076a81b7e00369c86012f606a99aedc94069f0a199c1fe61b069d5bbd9a9e9c1a7b061941fa95655f206f84286007ba41ebf7ea72b071e419a707bbc1eb943a0a0b96c0a0e8065b4196b98db72a041ff600edc61041e210c1d691add318ec11610153303310ed941804eb6529c8681070841a7f4ab03fb1882410789c1bed06d84bb804531f5071c01eb00a09569c197e77e069c81c68070b818fe00d9842043fb61201101c26075f01d246f998ba72a041b6f06ae5ab8ef0ba43655060100c07a8c1c3f391069b5aac1a676e177912f3f63ac4a36aa2797b6074e41bff6ac0085412041a6406ce9ab41e2407882616d8ac1069dd1d436e94e01d8eca5a0694f18ac1004071c19fc0181cbc006073cc0201ca80618001c1f3d00607cf80141f3f00407d8000c286d0020a1b80071841e73071a06fc7801ba706bac1d53fc1c2b7fa (cond (Nat.blt j 33) 0x419a276d0a3cb97529054cc4061d698fb0ac11f5079b07d87901bb2b9ec65a057d478400aa16a0ad0a95730e684d963a043fa99601d9ea65a0613654e810ded57bdecc6f32e54ca4101ec81bb0d96ea2b041e650028c29c58829428ab07ca9ad58f418b007cd01d6807fd16c13078a9df419f207c806064d1a8dac8036e6081524075952f92ec1d7107a8d395df83ee9960106ec81972064a891ea5770a1f403fae9c1065bc19730619c1d139e1365ce811bc002844f04f41f8288280e06381de01f2507cc418ab07fbd6affb2dda41061c58dc1c26060c5abc1d620a2941f2e42f7e932e061913fc8919f4036e5c011a80649c19772018760619952e58e8106380197a078d01be807cabfb288241067946a01eff6f80d8541805ea763b2d681062ec1b2dcf28ac184db73a04007c0770678801508581062d01ba54e4079e41e7100963270552e58a8177807ccc1f2d7b2066f54a81f2106494007407307f901cba072981d4187e07f895f8186562b06fe818250a195a8c1d360a1e41f2206ad81ab47e068282007ff03b65d60100d9754052e81887162100372994100eca65048063f9795d8018c1cae066f01b7e064e01e683ef4e67f9071a1bbd1e81981852e819600a1a4006e07006abd3bd53298e817f20dc5418041f2b06decb001ac1a41cb206d06ab1ff49f4032d8cc11802615001 0x7fb298a41ecafe6b041db525dbc31c1d2f7e17a4073c41fa9624b8ca72a041b7e070c028245a907be81c32149b8007d941d210e900cba53041a60feca52907b2bd96c14b507bd8ce000e8073f4ab83a41f6507dfc28ea073cd49418e85f52fc6a00a0c662e94a814be070b0307ff82e0ee000ed0e6073ec39c19028e8073c548c18e65f32fa67e0a0bc306c8ddf41cff225066841d27068d41a3b072d41f7d4bd46053a620a04f882d8f840073e41f3d0e81a30e40e60e30e20e90a3981cef521063917c428e872b0a2f01e6b7be064981a3307d850476060c0dd418ab068b41a2f00cba33057e41f7e06bd9eb81f7407fd81faa067b09065b819be0b700b965405fa1f941e7b7fe070bc1ee70691f0963ca2b06136d8e81b7c965a041f7c5f411fb4010c40817eaa953109041dfa07fc8006f9d8981e7d06c8c00ba0b90e20bd07e8819f80a28c1fee0689168d5815b41ff219fa55ac1be6077fae4f28ac1b96ca2b06136e4e817e50ac07acc1eb5065efb5fe9ac117a17f017f81e711eb7b7005d01cfe0b40b9078f01a2407cc803b2a501065943b25960100cb96704253406785ac81f77075dc0073982d45c02c428b3072f01e38068807c01f2e063cdead3b818b15be0a2d5be028a94ed4eaa63ca2b041d7f56107ac53cdeadeb03ae996017af076e0193807f99de96941fe207dd8197e))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x153b122533068854d4d88012f075884d04b81d76075e44c44b44c170eca9480530aa0690a4c1dcc18b87ae06dadec0de1280286106dbc6f019af0a4b81d37569064b18e419ed067a559019fbfc65319041df233f06ae01aa0532531004b04b8287d0a8450a819c1b6d5019bb7fd075ac50a1841bbb7e80818c7f419f9068f46e80074f84ac4b429d042910286006ee9f9cfe802e9d5c106506dad2066e5fec1a770a4a81d33565064a18d402988101079d83e019e2067d86dc00a1e44a84a119048cbb029018c1b69009842604f066d9fe01d6607ef252e94a8100ba75004a42307fa81a7200edca304026109010085213041f2d071941f2900a5213047ff2dfd96c1079b40329d54107b926372968184dba2a054806ac3bd4a000fd0fc07dccb803f83dc1e1706cf44066adfb41a69074ec1b3f57f00ecba505488032e9dc1066bc40ed1a80eb0619d4ac1fbf7b64fd0ec525077c41e6906ea41c3b0a0bd7901f25070f41a6b180074b01d650f92bc07dc03e83ec1d5406ce81b3c6770a3e41d22534063dd8901cec5b51c032e90c100ba7520402e990010618c1fb30c1fe707ec419ab4fe6296617751a45760739549d3e061dec81c37076ec1ba55e024282b97ba52a041c38010c01d3e0f40749c1f6b0f60ef0700a3d01cfd52f063c97fc1ce700cba7304e06cd002994d416a74f00a44f4 0x41c7500dcc1ca4006ce128c8681001e41d7d006b01e60006b01e6b006ac1e6c006a81e6d006a41e6e00690ee001a307ad801a207adc0260065a0023f07c9c017c07eb0007795a8c0076c93fc017b664001db0567008e036e18e01001dff0b763180404b472d001e72063a8017a066f0017952c005e42e8c8601005dc1827005d9fcc007abc2dd842010028bf00edc95040652fc007f881e405c036e5d810152aa01400db9710400a2d88d800a49402e9d94100292300ba7630400a3e402a5d4c10070f5001de200b7632040139060cc01360087412040081ff50030769002dd9001002136077a000759c4d01d7b1361391321351330b00a4d82934779074f55bc193263f06f06dd418be7070678c1825075cc1aa1650c81ff90c1e29078ac21e21257b453f12606dc54dc1a257b60768cd98df94e52994e01abf001d7a1331350a4f44c44c82bd84310a1917901b81b746c19e2060901aa0081f34060c42868078a060699019ec079901e326e94a5001d65075e44c04d04c576850ae0a4c81d3b56d064c18f43069941a630a3bc3ec1da30798c03fb19416e7077d928c1a81abc001d63075dc4c04c84d44bc4ac4c44b850ac550b81ff506b06dc58066fc1821075bc30a4c9dd418ba0a4c01d3956b064b98ec19b11be1217b07b306db5ec8de928827ec06efc286507cfc1f3b06aed4811534) (cond (Nat.blt j 37) 0x11b74b40a0801b70701ab606eb1aec19b70658c008a0a69c1a2272f0a8b01d418e6076ac3501af10a7a01982ec28e306acdf8c6d81bad066d819fc067b86b800a5f1bdc2981e029e70029a506881cb41f41cc1da92018e40e30a8a830a6ac2f02e46c829b506ac56c81df5078bc206906866b062d8b0a2ec1b7d06e841bab77c06a06b069ec7d818a2072bc1d3107ffc00b806ac16c439d8ec1fd206ea81afa063066cc19f91ab0029a3067f9cac1ec1b230c1998e81f803b299015af001b210a6bc1bc1da51018e00a68419fc7290c187e082dc18ef308638001dfe06ab16b41e2a07b06606df01b7a066bc51b812d0020a5fc19fa727073069d018e64bd063b418b006aac28b5077bddd800a5f819f97260ba0b80a6981df20710702c1e81dfc0b50a2c81fc1f5bbc1d403fb18c1060063063ac1ba5061e4187a06b065070dc1da10aa1119d1811841f330719d1a01fed074ac00e21ac003846b800e01e700ee508c01fa430007e529c00bc673002fc1aa5002f81abc002f41af1002f01b68007b55a401ec4b3007ae536d4e81007b01bf100eb01bf6007a169c01e85ec007965329ce8100792612d8ec100790fac01e3060f401bf57a007841bf6006f52dc01bf854a73b0401bb06ff001bb06ff401bb72f006e81962006e41924006d54a000a206ff0037898ca72a04037698b752a040374 (cond (Nat.blt j 38) 0x53c8028e07141f0c2e948601060ad3ac1bf10a9064b81e21003064501a8906f7429ae366064fc029d5101079cc48139c2bd38c1ca70ee077f53853ac3bc192c00a4c87505180701d90686cb242a7f07c9839769f996c100a752504029d4d4157c0e112d4620a753907f941f6d527076e59ac1afc0a509853080419285376680649c38c29300a1991c11bc00c1dfd003442e0009e0e30020a50020eb0067c5840183f0018d0a30057803725081006777006682a8025e5e20080ea0090f700a0a2f002428e50080a3e8021167e008079b00202dc02d007e00a3c1c7300906eb00201e7d00806b0070a7cc01c29ff0070720093803726081008306d001c3bc0182e00182c00143bc0142bc01439001029a900406d8000c1b610020799000a6bc1a2a7374838490a8c060fc0a70a50ef7820e5699981c81d418fd062b01e6b06de418ad0a3841f210bc06f063c4009c2029ae068a5cd81e68078b01aba5bb0a9071075062fc28f2064c828e4078d01b740b462d13b072e829600ab075b85854f801070a6b41a287350a7d029f20bb0b40b106c0af0a48428f1fec610904282c0a3a02d01db00a10731698f186c10a08c1b7306ae56b9af81aeb065981bad066e80105342f029aa06895cc9706bd01af00a7c429ef0b10eb0690be00ba636042ac28fd0a3b428290a3942c41ab50b3076b5d5298ac1 0x100308401407d06e1e900f0a70a5076201a81b81b5c0a6066955d03e0293b0f157757617f5752a601b3419c1d62077995c828a6123080303346141d81d15b94edc868100206b0e9004641c360053419d5840141a8a06cd40241a45fea73290402019d1e00201c4189abc01c1858f001d107526f007072426329d6810056c38c0101bc3d000c2d40084ec00710be081e7b072b44a04983a061000707dc6581c1c42f43902e9d0601530270001a185d6141bc1d93b02d0029d048126e0ac073b4196d))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
