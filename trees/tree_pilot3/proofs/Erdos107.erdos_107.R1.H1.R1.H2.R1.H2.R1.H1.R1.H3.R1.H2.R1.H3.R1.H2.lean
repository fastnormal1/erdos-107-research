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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,true)],[(564,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f803b6e141004f40372e181004e803b6dcc100d00ba97104034032a1d41001ac03661cc1001a403261c410019c02e61cc10019402e61c410018c2a002a61d410018429802a61cc100700ca96104020032a194101800b9865040581f802a619410024804c1ec02a618c101300b97650404402e5d8c100f00b976104007600d876304007400d876104007200b876304007000b876104006e00a876104006c100261d941001a8000007c1009876304006200ba95204006200a985704006000a98550400b000e87540400ae00d87540400ac00d87520400aa00b87540400a800b87520400a600b87500400a400a87500400a200987500402c02e1950100900986500403002dd940100a009765004018000017c10062401400001bc1003000003f040071000000f04021d9541001b8021d9401001b0021d5101001a8021d5081001a0021d4d8100198021d4d0100190021d4c81001940390c9410018c0310c941001840290c94101f00a4321040740250c94101b0094321040640210c84101700743250405401d0c8c10130074321040440190c94100f0064323040340190c84100b0054325040240150c8c1007005432104000000cf04021d448100000037c10043213040300188414100a006210304020014840c1006004210504010010840c10000002fc10032103040000009f04000023c1 0x1009ca99084241009c07a595084241009b8987d0c84241009b08ff90c84241009a88f710c84241009a08ee90c84241009988e5d0c84241009908dd90c84241009943f72e601006f098c372ea601009843f72e201008fc372e6201008f43f72de01008ec372e5e01008e43f72d601008dc372e5601006b836ea5601008cc372e1601008c4372dd601007f03f61d601007e83b61d601007e03721d601007d83ee1d601007d036e1d601007c832e1d6010088c372d9601005e436e19601007fc372e5201005d836ea5201007ec372e1201007e4372dd201007dc372d9201007d4372d5201007803a1d5201006f8361d5201006f02e1d5201007b4372e0e01007ac372dce01007a4372d4e01006d03a1d4e01006c8361d4e01006c02e1d4e0100784372d0e01006b021d50e01006f4372e0a01006ec372dca01006983a1d4a0100690361d4a01006882e1d4a010068021d50a01005f821d4ca01004b01d94ca01006b4372e0601005e0361d4601005d821d50601005d021d4c601005c821d48601005c0361d4201005b821d50201005b021d4c201005a821d48201005a021d4420100900fedc50401c03fb7041005d403f72d01005cc03f72c81005c45c003b72d01005b803b6e941005b003b6e8c1005ac0372e981005a003b6e5c10059803b6e541005940372e5810058c0372e501002e8036ea501) (cond (Nat.blt j 3) 0x100ddfb190ca4100dd72d90ca4100dcfe990ca4100dc7a990ca4100dbf2990ca4100db6e990ca4100dac9e6a590ca4100da6a550ca4100d9ea150ca4100d94bafd950ca4100d8cba79950ca4100d84b9f1950ca4100cfcb969950ca4100baca8cba2a61d8641004a72e9d4641007e7b7188641007dffb718241007d7b729824100d8bb6e98241003fff2e98241003f7b2e98241007b7b725824100ae49c4adaa61d8241007a7b7190241003d72e990241009a0ac2a6190241003c72e95024100896a5d5024100a97f995024100886a5d4c24100cabb6e88241008fca92a61c8241006dfb718824100c93b6d88241003872e988241008d09f2a6188241002f72e908241007eea590824100bae990c8241002df2e944241002d72e904241009ad950c424100bc3fb08424100bbbfa88424100bb3b288424100ba82af2e88424100ba32dc8424100b986f6a5c8424100b93f988424100b8bf188424100b83b188424100afb7188424100af32d88424100aebe988424100ae3a988424100adb2988424100ad2e988424100ac86cea588424100ac32d48424100abaa548424100ab3f908424100aabf108424100aa3b108424100a9b7108424100a932d08424100a8be908424100a83a9084241009fb29084241009f2a5084241009eaa1084241009e3d9084241009db99084241009d319084241 (cond (Nat.blt j 4) 0x50ccfafb261da41010c4fa77261da41010bcf9f6e61da41010b4f972e61da41010acf8d0a3ea61da41010a4f8509baa61da410109cefd0936a61da4101094ef508b2a61da4101293fb6e92410128bfb6d924100cc7b7299241011fbb6e99241008eff2e99241008e7b2e9924100fdcebcfd2a61d9241011dbb6e95241008cf2e9d524100fa7fb19524100f9ffa99524100f97f299524100f8fb299524100f848a72e99524100be7b7298e410119bb6e98e410088fb2e98e4100f84de4efaa61d8e41007ff2e9d4e4100bbffb718a41010f3fb6d8a4100bafb7298a41010e3b6e98a41007d7f2e98a41007cfb2e98a4100ec4da4ebaa61d8a4100b87b7254a41007b72e9d4a4100af7b7290a41010abb6e90a410079fb2e90a410109bb6dd0a410078f2e9d0a4100ce4dfaa61d0a4100ac7b7190a41006f72e990a4100cc0de2a6190a41006e72e950a4100dd2a6150a4100baea5d50a4100daff1950a4100da72d950a41006bf2e9cca4100c94daaa61cca41009f7b718ca4100fabb6d8ca410069f2e98ca41006972e94ca4100d82a614ca4100adea5d4ca4100ec7fb10ca4100ebc9bfb710ca4100eb7fa90ca4100eaff290ca4100ea7b290ca4100e9f7290ca4100e945cf2e90ca4100e8f2e10ca4100e84cb2a610ca4100dff2dd0ca4100df6e9d0ca4100dec9fea5d0ca4100de7f990ca41 0x11b3547621a0401b1537621a0401af437621a040535543621b04037bba4c60b0402a1b5c760a0404ef534987a60b0404ab974a60b040530983a60b0404a7972a60b0405ae921a60b0405ac721a60b0405aa521a60b0405a8421a60b0405a6321a60b0405a4521a40b0405a2321a40b040477975a20b0404fc98a650a0404fa98a640a0404f898a620a0404f698a610a040576321860b040574218740a040572218640a040570218540a040237542760b04023553f432760b040233531760b040231431760b04022f566521760b04022d564421760b04022b562321760b040560321740b0400e9527640a0400e7517640a0400e553a217640a040129547620a040127537620a040125437620a040123517620a040121417620a0400ff317620a04052c521640b04052a321640b0404a1543620b04047f541620b040524421620b040522321620b040520321540b0404fe4f1321410b0404fefedba690402bbfecba690404fafedb7690403f9feca7690403f73a7edca7690403f54f4edba7690403f32b1fcba7690403f12afecba769040424fed976904042237dedc97690404204eaedb97690403feecb9769040465fed8769040463375edc87690404614e2edb876904043fecb876904043d3b5fea876904043b3b3eca87690404393b1279cba87690404373effe987690404353eded98769040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1ba6ca2b0406e9943ca2b0404b5ba7c62b0404b3ba6c62b0404b1ba5c62b0404afba4c62b0404adba3c62b0406bda43c62b0406bb743c62b0404a7ba7c42b0404a5ba6c42b0404a3ba6c32b04023db3ca92a04047fbac632a0406af843ba2b0406ad643ba2b0406ab843b62b0406a9743b62b0406a7543b62b0406a543b972a0406a343b872a0406a143ba62a04067f43b962a04067d43b862a04027967b43b762a04067943b952a040622984a72b040675843a72b0405b95fe987a62b0405fc985a62b040573975a62b0405f8984a62b04056f974a62b0405f4983a62b04056b973a62b040665943a62b040663843a62b040661743a62b04063f643a62b04063d543a62b0405a15e6987a42b0405e4985a42b04053b975a42b040539973a42b040633743a42b0405775bc987a32b04062f43a752a0405b898a652a04052f97a652a0405b498a742a0405b298a642a04052997a642a0405ae98a542a0405ac98a732a0405aa98a632a04052197a632a0405fb543862b0405f6538752a0405f45f7438752a0401f35f5543762b0405a05f3437652a0401a9537642a0401a75ef437642a0401bb5ed437632a0403b9ba5c61b0403b7ba6c21b040572985a41b0404e9975a21b0404e7974a21b04056c983a21b0404e3973a21b04056898a631a04056698a621a0404bd97a621a04056298a421a040 0x407ad765987ba6b040060b3b6fd96c1017a72ebd96c1001828db9ea5b0406b7dcae65b040060936eb996c1017872eb996c1001820db9e65b0407fedbec95a0403737fcdbea95a0407fadbe985a0407f8dbec75a0407f6dbea75a0407f4dbe975a0407f2dbea65a0405afba7c65b0407eeedbfc4b0407ecedbf64b0405a9cbaf64b0407e8db6ec4b040677dc9ea4b0407e4db9ea4b0407e2db8ea4b0407e0db5ea4b04066fdcae64b0407bcdbae64b040579cbae64b040669dc9e64b0407b6db9e64b0407b4db7e64b0403297b2dbea94a0407b0dbea84a0407aedbea74a0407acdbe974a0407aadbea64a0407a975dcb4a0406fd965ca4b040563ba7c64b040561ba5c64b0402fbb8ca94a0406fa985a94b0406f8985a74b0406b16f6987a64b0406f4985a64b04066b975a64b0406ab6f0987a54b0406ee98a754a040621dcae43b04076edbae43b0405fddc6e43b040529ba7c63b040527ba5c63b040525ba7c43b040523ba6c43b040521ba5c43b0404ffbac643a0406756ba987a63b0406b8985a63b04062f975a63b04066f6b4987a43b0406b2985a43b040629975a43b0406ae98a753a0406ac98a653a0406aa98a743a0406a898a643a0405ff97a643a0406a498a543a04063d879643a040724db6ea2b0405b3dcae62b0405b1dc9e62b0406fedb7e62b0405addc6e42b0404b9) (cond (Nat.blt j 8) 0x6e3f65a81012a1ee9ba92803f6e62014630fdca98050d9bb11a83e03f6e12010fdb858053c13892aae329d281b8ca75a04ae07a87b07f06b8bc82e5d0e016e12ad08532180421cc8601087421805d4e98ac12ad6b16ab0b97538043fa5ce0176f975e64b040063fbb6ff2ac1011c418fcedbfa9b04046fecbfa9b04046fdcfea9a04046ddbfea9a04046bcbfea9a04046dedfca9a04046bebfca9a040469063bb6fb2a6810018ecdbeca8a040063ab6fb262810018e8dbeb98a0400639b6fb29e810018e57bba8dcb7a0400638dfe66372de8101fde636e9e8101eff29ff9ac101fcb65ff9ac10018397f1987fe6b040062e3b6ff1ac101edee9ff1ac101fab65ff1ac10018b2edbfa6b0407e6e97fa6b040062bb6ebb1ac10018acdb7ec6b0407abba7ec6b0407bed97ec6b0407bcb97ec6b0400608f61fb1ac10018217b9987ec6b040731dc9ea6b040061fb6e7a9ac100187cdb8ea6b04072bdc7ea6b040061e36dfa9ac101eb365fa9ac101eab25fa9ac101fc761fa9ac101fbf21fa9ac101fb5e9661fa9ac100186cdbeca6a0407e987eca6a0407e777f987dc6b0407e577d987da6b04006195f8e1f72da8101f861f729a8101efe1f6e9a8101ef61f725a8101eee1f6e5a8101ced7e6e9f2dac101ce57dee9f29ac101db2e5f29ac101ecee1f29ac101ec5da661f29ac101ebee1f25ac1 (cond (Nat.blt j 9) 0x1532063f018244700a20ad33807157e0fdc9880469405307725280619003fb2d810feb98804186c202a5dd018600feca98053c45fcb0a90aa315e54cc03b298c1308c8d38cf803fa99412a50a4b8c943a058a003fb25811f700fdc920405237694ff060e403faa5010fea958041bc03f725011d3a03f6e0e010a00fdb8280402e60c8100b98520402e608810780018307604f60784ba76c063a9fc1ed802e5d58143b37f0b95218042e550e015716818f100c9850043fa6160100c9650043f72160112f0fdc658052e062222ed721d2810b87428042d50c6014333b94dafe55298ac1013fded5cfc18c40653776f50649c8fc2e1cca01b5c873a050c56013f14c97d001d90c010b87438055c01d90c2017af7357396fdea64209055c14dd086810043201050b7c643a042d4c42010b7320804c5d0828157c0b87318040062b1de8d9137301f05701019285ee5e86f40e80b5421806d7259281013b418a9777361407b5ec4ff4f2e52fd7f1062ac3f6dd60173c7a272c0764318042dd90e010ea6a838e81b80f004321104f57d0b5321805592d7190e81414fee3f71a810139529c3f660a0100fd984043f660e010fd985805cacc061f4036e1c817a477676a7307fa3f03340e60b85218042e150e012ee2b61be67c5b600ea64504dcdacc2e14c60107642180616590e81536ed96429042e190e01 0x41b16061cc191dad3dffa98824177606e6fe1e41b60b41c689ef801d0848106e009742504a900571060a4eb41a13cdbec5fea640904029909411b10b86428040065c4197d060a4032e984137a061aad3298a810609418f92afb8ca64a042bd389a0653ac2780663b6016841839423063e4196d0a50a70608418f707556b4c372616015720fec95806572a128110e88ec8e741893a0ea3b29902412a9b8da64a042a544bc01b9d6fd6a418333fdeca620905da003298941007620005cc163be3b400a321304029084c10763218043a7b298ca41eca642904aec9fc2c42a13a50e4150c42010018e73753a54154bb37beda6409049f0607d212c0056f6a906584a531063b5400dca94055894a03f3727f9ac15b95736af4d4d4dc49e43fb2160128d80b00b8744041e10fc18310076210052a8c72a0b8421804cc84e62b048f837210e0137b0159818bc2da530062e9f883725d60100dca84043c96c15a9a994b0da09c02e1c82013370b87218041bc0321d1014350609d0e528432108601b4c972a04cfc36d086010b98438048ccdc4053c061c0186e7aa77e0b7394d0f0b6061e93e14b0d064a0182e06047a0612c1932064b82a995304f65b200c9852040325d4810630640fdc758041913ec3144b5c870a059e909801878478da52501e9018680fdb508043f6d5201420b5ca64a044fc18c0)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x42e590e01ecb96290404e66e60853108042f7b25d0a41ec97329044f02e5cc601017f59c58ac3c419e90679c1973063bc18e1062d4187d53b47f00db984045b05b5b009854504c8d084ca5aa50e5bc42849bc3fb262012857e672016c5c2dd886014bd7fd1a916c16d13c16eb7dc96a07b2590a41018901876065b06d019345e600dc9860418710678489c8ac3725d201dbfec8a05bbc4d84a08859dc02dd91012c18c18240019bb062a51cc58818e352f066f41867061c42d85fce2291fb1f724182367b13116800b864405bf1bd002e10c810b8431805d85c964a044b818b3643a21b05d0a171e899c088b2d3a8ac11200619c2b9b9f73fa62812e41e0017dc2b85dc183f3c4f42dd90a013dfc07d9a2a800db7540570db521806d7250a81017c8fea6fa4b044ddf940061e919029c1888d818c5c1a14bb83dc1a2467a1200977ae5384a80710019bd00a6545041878462066b01836274382b904b2fa992813bb062940065897b028c5b15e019aa060d0183e00a964705173b3f9282dd90201181d90820112ffea420905f884b09e87a2df250a810db7208040661fea6429042e1902011bf001e4588186c43606680182a060d1c98d1ec1be1ba0bc26012b3c36d50e016bf6b77e50f4b7c964a046a03fb2d6010b74218072dfa9ac16333ab0e4061d5aaf2fa5d28101be5b9c182d06b3a1 0x4186001aa41aa56b76c5f480792fbca6e64b0729bb12c1eca6419044d0032991410065413043a87e14b019a2eca420904187f5c0069f94068141976065a8019508c17b97af06dc9ea65a043725520101006406aa81a31345062c01a81af32b00f0cb9ea6b047fc7f84e41cc1939063cdd6e5928173b962a05cfdcade9c1825061b41d00067f9bb9aa01818e02f801d908011ed0b974280418a0061f0025d50411e9c95ea4b072e7a92c10e70dc95280418ea061a9d6e50a81065d406a000a764004029908c14b4540062dc3fb2e6012e667a019b59ed2a47858c41a20161665483fb2de0170af9a983c16d8021c84810b98218052d1788196c4aab75c42b04c1ea4ef1ee0db753805892e5f10ac11e1db7fe6b0403f99141dbfec7a0436e60e01839721a04183a0db8318071d790ac1b8c753a040061d96e329b90ec14b5001a725fa00ecb95046ec53ad4e10f71bcec97409041872c97e43b055f42e5cca01001a6d3a5064b46f1eb7b25d52415ba306e11e00635679068c5cec01950cc1063f05a04a0019509c106195af5aec3842b41f85a81aa80d8643804aa8a98a91ff8187a6418a60fecb8804019484c12a01e2064c86c07ecb64290616d90e8187b643a046b86bcc1b26bdec975290450dc973804026cd8fcb6a0418a1001a36064a018ea315420a049bc21cc420141ce588681) (cond (Nat.blt j 13) 0x1060b919b29f996c127c067e49dc41a00639d4c5882c15e0084310804052252c2760019352761ea57742508543180402e5d5012781f91818bf2222770854218043729d6016310ba74280418feca7e64b0405aa5b21750ee431620b0406e21ed16d2696be1006eb6af07d6e3107b036e61601064f899ccf36ffb26816ef6bb17c16a01ba01ae407a6e000a654105aac1a310658c1a7a1ac06aa5817a068a49d5bb4ce41973064ec2dc02e610817bc4c7067b019ae006540307fa9502417fc7f213dcb9ea5b072fa9968100b9542041973001a646ee06bb19f04908126234063a051321390fd6f60ca6528058dc19e14ff264565260063d58e7a9bd0ec10ca6328040678065e01932146060c8323e4fe73b942a04488df40063d98f90b019b0001ae5063ac4901b2e12b748e88ec1975064bde7c02e5cc8100b9752041861062a5d9ddec19b7065e42c4be42c9ced8868156ecb6ea2b04186b001a386e20660f84240085436041ae977d06af43c1f2e91255e16e50e81167064a1706bb1ef818ba1f60a51889a50e886c10a373b0619cbcc2807064a4601ac1bd01a72062674067e8192c0698c690842077206b9818ec77e06c804f0c06690c90c882dc19240a05dce81f0b88b98489416c1650649a16e58e8153b258ca417ba2f607d85c643a0419a90649763fb1a81c64ea2b054f763fa9a81 (cond (Nat.blt j 14) 0x4073e3ea7e400ba8420569418b9727069941a390669418a55ab3f598ba54a0436610e010f9843804261086010098434042610c60132f33784ba72a058c818fc064a9988260c4201cb7e62b060edc86810019aa00cba6304ed4ef419ad001b6006af91c069419b00db97580436e5ce010db97480402a5d5414704bc060f01a280668021d0c201008743404186c2e06ba0db9548055b4792e729968101cec1b3707146717c6ff22022f06a840372e4016f66ec06f06bf11a1500cb987045803726020151559763e5a84b2060b81978008743604294ae49106f86fde8c01948041063b81881a60068d1c6b412b0874108045897a4006cc11805d4446497ca65a0419fb16006184182f0b50874318042cd7e818fe007b5736397ca64a056c818fc2b0757d80065bcac14fe54e98ac11240dc95380436d3156be57299281232010ef25f996c1067c8183e0173d6ad522fdcafe6b07257992c106094072606c89ba9c6d0d0806ba01a6c6b86e24321671fa3781de6f80dc98180437260a010dc9838043726120157247c4787f806db019620db8438041bc6b8a88643134a99ac5db4a80a94006bf036e1520106995ac5aedbd50ac5803f6e06011fc27a1fd00b9812047f5fc47fd1dd1cc1ad5b41b65064f46a89f8242d24a89ab5da49f0a8407f006989ab9ae019f0067902e5d52010ba754804192e 0x53f662e94e8100a532705bc41af915496616d8ec10a13cddcde81a246f298b753a05385d6e90a81001bf21a6068ed1ac18657a9069ec462514a6290e2064ed127498c743a04237506881bb92f91001bf0068e46911a418637a7069e402ea5081622009843604662598b743a057e8185340186c3b298ba43a04cec1b8edd5066b5601ee018ee068b01c3207b341911901934060f9e881883aa0ca982c10627bd26d06098ba74a058802e5914db4306f854a62b049019a826150e010f60720700019f46e24b283ba42a0405fa0b30985218043366067c5afd2be16e90a8101eb57ddae402ea14815ec4d40d9743804183d301dc1e4985b743a0614e98ac1ecb742904254c820137f95c743a04c9ce9367fb1e81065e71d398ac10036614e010f9853804de4e841b81975010c6982c11ad599010a818245e80a1006431504029d5041062c818f8766411006421105133206700a742105d0a982c10e1060ad14140bc1a749301de109018f4762067b0260c860183ba72a05a8818ac658b1ff1a5be00ba83205b71f36d375b75c64b0418a600ba756072df992c14720ba5438060edd0a816e46002e108c1842a60b04e065895298868143a621a060e98868185ba43a0560b2ecb62090440ac177985b64b042614c60102152d8ac1754a62b042615060198ba75a040cb4e62b04d068e90edc8681))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x5ca97c81a2c01795cf41aab0db830804fb2e325ce81679001868071905f95d0aa4182c06feccf04b849448de06180182600cb9750489436e6120117d3e00db98180436e60a0100fecb404acc8cd6f56e419395716b333616316500eb9750432220db832805bdd9bc19f92e9001860064d86b81aa03e1334101a747a07e0069b81b346ae2e7172b75e64b04ef8f8c8847e31d7992c11fb00183d064cc6ac1a7d3be33150193d3e016c20b901a2b0dafc2d85a85c07fc7dbb1d50a411f9001b23b8c754a05c8859058c1b3acb7532907b1d4ca410db7548047d00060d8ca9bc819fab74c62b06d5318ac1101afc568065a04f0ec99aae31d0e810db7438047bc7b41ec19f20018313256b30bab8c543a056b89f8ebfb2950a41dbfec5a076ff296813f5c54e62b0419ec001a6f060adfdc186f2ff1610f10e80e600eca6504032e99c1535069e41a711bc06f9d285efdfbc187b065c41ae306ad41a7d0a106a0b834cf568e56990e8185a643a042e9d0e010fa194d1e854a60b041c02ac2614ca013e87a8ecb7549041e60edd4a81601e457607dd0a43a50ba0761fc01fb55eda8c1e51e41969061cdeddb682b1d6990e81754a60b041af57a307583a642a059001a651b00ac67f475060fd5941965061bdecd4a41c650718c1a3d063f7b2d8ca4137e4662e9ce8157900a732504029cc8c1 (cond (Nat.blt j 17) 0x106dc97a85ec5f93e819ba06ab06b5e980062ec1cb90ba6438041afc2fd0ba6538042e9906010feda9804f061d45d25ee9928197ba65a049d41c87b8036e6081feca629041aa300ca6230419aa5e20fed988044948847890d0473577b0d97548057986f12c04ca7532904406ec46e8006de06f5dd83c92bb67b29e81fec62090729d50a411e16212ad77100183643852406bd000729c18ab061dc1cac3702af070f8784bb16dc190cf81bef06fb50e41be70628c1867060f55061c41b7506d941b3706bfceb4eac4ec7983b0eb1bed89588402a611c1066801c6a5b8073d01aea1741f842c42b2418fc063dae7299281101b3b00b95400419b606dc06d56e1d6e9928142c06bf4be41a732fc76b1bb2a7001ca206b987d109cb9c797b2d4ca41fea6329041a702f9081b6c1aa76c5f01ae06e906b407255b31b04281b77673be00183e6b46b21751eb00b9734041b3d00b94300402e54c012f106d941b3d375fe653290549050dc80e90eb46b41aaaea7f64b05ef46b8006d916c019aeea7f65b0405a6cbea74a072fa9d6811a33fc3fb3fd06ab16a01b6c001877070c1006eec186f060c4ca86b4183b33c0fecb38049993b13a0ca819e0066e018e2062d0026180c16795bd2c2e60c6013740b9832804036e0d017a00db3218058d6cf25ca81766764318720a0436cc4201b3c971a06cf248681 0x12ae08dbd1f49b81b31001ab23223232737e006b801abe51aa836d90e01001caa065e818f216707398cb94d0da81d202341e42704ab00b9650054b41b7b7e906ea42e54c601381d304a532469299eaa54e90ac1feca4290441852ffb7ca43a041aab28187743e00a6203047180064b518c8b01a2b280a643109050c6882c12f9feca209041aa5b74ca2b06dcf28ac14360db731804006495366785b964a0419e0068896e10e8ba49941d3026606bf81aae46ab64ca2b0400698003b298814654819bd33e36c330064a4da1cbc2e9942011bd37b3b006ff1591cc81b664773f377866247306ca0186c2352360018ef073b590673325fd602e990a01556074e81b3050e06ee18801a86b91d41b664a83dcb7ca64a0481617b3472074cc19a714d901b0456106d8e16e9928185ba63a047e8bb4884042142a7b206188dec0064fcbcd3e42e819e77b11f837a85b974a041b3e53c06da90a13d018600b86218041a6f001ce453c5f432906ae81ab400963250578d3bd5edafccd41bad3b506e954ee58a814670085434048dd7cc1b393665374eb3f2b4c962a0418243a7001cbf5ef324074c41d2f76506bdc1b7b1e9466071d819a70749c1be3191ec03fb2941394d01b6e1fd066e027aa06ad01aae4f04ea0ac268101b7e001b79071d06c07ac19bd1ea00b974204cd41b6e4eeb7ca65a042a40760)) (cond (Nat.blt j 19) 0x16d3c0d06df8b0019bf073fc19a900a6432041bf007598ac03bc032e1d410759c1d6d069ac02e991415f006f804c8b881c643bc401bb4424076b81a6606306175b643a05d6e58e81068e82c13dc1b68340372e4410db9658056f99d01d3c071e01bee061e01e850a04e806df01b760dc9428072dbe92c1406d7ec96a04b00197e209d8ecb6a04933e0d8621807b7f2e281067dd3841b7506dbe1ae50a81cb9fa4b040072801d66065e01cec0d7643804cd950bf0a80be4f3101bbf074dd1a81cd6af5fb2da81074c03fb5d601001c7c0758819745ba073a12acccd20bc0a500cb76504206f956dc1bb946606f00197252056e4bb067b92e01b6c06d98eb3b27e92c10019a6065c16d8cfd29d5c0fb81b3406cb036e58a0107b07c75b962a0588802590dc14e006ed4ab81bb35b106efd3ed5a7b27e9ac14b5b7c962a041aaf0db72180418a600014c85017fe7e006cb002590941001c6e074d0196647d5663250708040ae077075981c3806fe92f4bc52e95e968819e8b75ca4b041bf32a02bd3c1b29001b7a065e81d32071b003b729c10abfeca649047bc1ba006888c841bfc4684b42beb95ca4b041c81d6937006dbc7bd6ad4eee5b292c12691f01f10db95380402590c816b0073c9d6590e810db9438052c01c36070b9ce590a81953a20b041b3e494e508681b94ca2b040064dc1be5531 (cond (Nat.blt j 20) 0x10ae00db75204ff436dd4a010db751804de89f18d53d46c01f41df706806142507906ff41da7070ec50ac1203be06aac29c36d4c6010d85318041f91d82901f01d81c3f27d06c00db964058c018706be0b806dd83a94c81be606f81098307c07206e0780019eb074f41d5f577061077070f4eb18bc1a67071531cb7fa4b041bbe0019e9066ed8bd3c40290c141072feca409041aa906a95b5fd00fca94041da0070cbb7f26281071001aa875f62e06ff81dec585c01c2c07688bb020e3180067e419e306a9dc7865fb070ac1da12eb62d06ff45bc1c712fe579077ad5413e41bf146112133106e8d356d23290c424106ee94f17f81b6852812225cd036590e013aed96ec2b04eb800739c25d7d520019be5c1c26075f0b981aa2658a01bf816a2fa077990068075e01c72070a81c280a268806a082f56480067cc19bd06a8566189c1bf7293cc1beb43b07794cacda43c21b041bb406d8948ad93b0ac1068df2e590a4137bd8eb96a0763fada815600019ed06fb55ac03b6a10100cba77041cf700a643004d06f890c81dbc00feda507b7f2a281069b8f87f298ca41080074981cb8066c0906fe01d6e2b80f7281d70075d81a742d7e81bea13c2ec070f81db800a642704f95906ef4700edca3056f35fb29a815b95e3071b41c3f0790759c1bf907100b7531058d8eca6a05136cfcb9649041a26 0x17a1062cd6b81c630669fb1bd0ec1a7c632a040068a818da89788fa03b2a5601065a418ab13a16e172070e41c35071a4365d0a01ec7f64b056a05e44969d7192c10f677a95ba64a05d4f18ac10d954380767b1d68101a073d41ce9070d41b33060ec36508601b9ca54a0767b29281ecaf65b040077f41da200ba765042e9d4e01066d99c86d402a6114106f9c182b0ec071846cc1da40dba64805c9019a45a03b100fca65045c41bb9073ac1cbf070ac1b2957aca7f65b0478ae729d2811e4060ac0068e01df0341a22070c12801ae6078a8f841ed4e01bc1cbc07407d66c070f0a16037006f881c96b019c1841bfa32b13f06ea15a298fb0ac1101d7ccb975490419d59cfc818b6072d0365d4e0163762157913f001a34067f89078981dc636c06fd95914d018c1ba406b881e59a01c04f16a04edd06b070b11f01b81bbe2ae2af141cec072c81c6a071a1d65886810e100ed98405d06000db9660439c0664137070d18c98d95d01844e9db1a3e76cfa00101abd072074663078841aca983e0500313f002073e40067981cf613e130001de3075ac19f5068ad3ed4b17d46d920a306ae41b81c18fd0aced01caf52b0708cd0b13a010036e1c0162c62a638073f803b72841070e42c0491398f898bc2ac3bc1df15663e5567061ac3a00075a01a28077801afe067c94a57c8f3b1072b0a))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x13e0075bc5894e590a8116701bbc1cbf072ac1d6b066dc1eb73325f74211650ceb8cd436e54a01078e018b6071b01d78001a61079d81cb90ae06a8c18b100cba4304cbdba1bb019b407ad1f888247ac1c7c072a01d6807bc97f8ee45d04f831a41a100a6421052b037e32f64f40739c1a2d6e54e700cb53a81e256e407398bd440729024eb06aa019019ea075d0187a5f7063e17cc1ca8067b0ed4ed8067f6a142a0db732805f8818b2740077d4ca819af0753a00728c1d6307aec6806d1dfc1c7b072bd7d07cd7c0c5f3074b5bfd4f52f40068e81e6f077d029c19ae07437f07ab9ef0021d0c010ba84380478c1c74072801d6007bb06e52feca63904b1aa138281967741a60b05dd85ec6bdde836e50a010b87418041c74072a01a24068b0a1ec5e80b97528057b019370669419770db821806e3290a81072e45e57994ee98a815e807489bd2d7290a8147e001ec1e636ba072abfb29824112eecafe6b04193c1711a506cf81c6c730ecaf64b047f2e7290a8100a98250436e48601064c8007785ea4184197b36c6b35f30eca43804dc40329d041070fdea422f72f806ebc18693a05bb01ac17c0fd81ca00673c1c6a00ca6430403190801079aae5f10ec10869d8cc400190365cca01062e419755b4001db806b601a66fec640904032994c1065e82e994a010ba72180419a6074c29d718ac1 0x142737f6620648802316ef6bdea6fc4b041af4072881cb80b04afa75c42b041dbf001e620e20e3073c01db01ed7ec073b03b02dc8b800798419fb0e13ec073bc1f2706584a46c0739c2dc8fc2e767a9d68101cc41d21076bd8e8182b073e41cf3073bc19fb3771fe0a50a76e95323fc068cc2e98ca01001e3d06adc1cbd00ca76505ca8700eca9405bc43b29d6010ec9858041e77075cdd4e90ac1060883a14ca01001e360e900ca644041ce136a072d418eb0738c1da3067bc2d4f80c81c9dff7fb2952410f6ecafe4b04029500c100a6403041ca3067d41ebd56a0d87218042e5c86016fb6edd97e42b041cfc7be5a97f8081d64073f8fc4fc818ea3ef62a001ab5067c53803629063a41d018e7076a419ff0669c1e6df294a8106af05adad00067bc1cbb067fc19a73e9b7ca32a04f9c5a5ac80069bc1ea40bc1e233e6fb073ac19e307b8dfc57607e81cab072dc1d7707c84d298b4fa068c9758a1d7290e810deb802990d811b14d6b86d5bcc1cf5001a6c07a841aae0b906ee819be072901ca21bf067801ee07ee5151f7120072c884bd00fa645052e031d90a0106491a9bb1fe9ac16ab005321605ca8d0bd066f97f44ec4cd4cc58400b41ba7ab06fc5fb4f8834b81646a3001a66079ec2cc1cae075b819ba07ae97e90905a06e5fa0e3c7c4cdcce05a81cac00a6433052d81bef7eb) (cond (Nat.blt j 24) 0x141aa81881909b1dfc1d6f06bdc1aef06ad4898f2730e80e7063f41c2500e65450490bb3b827d064e0643d1f9060d252e98a81131434009542304494493fa9d0a4100d954404eac1a40064ad6e418f70779c182d6a406af5e9d0b03729d2017a067e075d0762606689098a9419287f80788978c19fab4ca52a040077901922064c9fd036d0c6015e0438721a06d329ca81067cc006b98cec8b41eba429629001ef506b94182567c53a77107584ed0ef8ed9a8c8a418ef571424076fddad5dc1da5075b56f10d0ce88b1fc41eb942827e628065ed7fc023d074e08a41f62060901d2c068e0507d901dec07ce18941828272075b8308ecdda88a8ed81d6c33b2310aa004c0bb82dc1cbb067cc2a81f2d001e7c23b074d889c1f6000ba642041da50064213041cbc00b63250402e98d810ba3218041d250779418217fd068c43a1d0a010f642176872c6a8072f909ceb80298c9c1060e48e19c03a03261073d40329d141001e7306ae449870f307c8c1973007532305b47d07a73ba62a0402e9d4817f61481c1a2a401e54e1d0a8107c0ba8538048ec1ea82bf1e66a01b8004801efd07bdc600ba64404029909810ba4218042e988201075201d8ae88d8006bc03ec1ef8473636086bc180c001e6706bbc1ebd3fb00a5423041db44716340e60e707681ce01d2807bd8182e6fc678073083c03bc1c36 (cond (Nat.blt j 25) 0x126526687db94a049d499801a700a94330418bf260079d41e6d262263273264001ea206de967e4076d01b3c1ed72455d4a3077b08071d13a05e418ba062f02d02807b16a41d72074e9df01fe16e0068b9bb8d40015084010075423041e6c172e5cca41cb9752904365cc6011776a4068ad59c017f2ca071b85cc18b47be076b909509018b8079981e285607b056117b1bb341cfa380079ec1b736fd1e64207a17a97b7425423078941f2d076fc1c61062dcb17206fa41fab071c41c69075dc36e59201cb9fa6b0435d086011f600d7644047ec78c06f806f9033fb77c4200e87438041c3b001e7406e885dc1fa206fd81be2206fc77b66f64755a976e5b8076981c66ca6420907f2990a41074a99c05a4361d0e0137d062ac28de94a1b03fa3f906fac1bff078ed4d54d85c1ce590681073ba993086c1001f34078801dee52577c07180007ccdebc1d7f5780618c9f01809f41d776ba45bbc3b2992014f42f146d070b018644a44656b7189981d242a306bb9ba8583f194ca410c1dfd2a4278b97c65b04016c6eb066d418632a43f1cb9742904007cb41b3169ea4b6e9468060fd1801b2100db986050c8bac3b2a5201060edac95c002e995010ba6218041939064fd4220244b80365d1012c9f9cab67b29681073be9d318ac1a54c62b0767a9d2813a42ad066a8016007c8c1af307ca01833 0x1068a91dc18e8064901ae4067c0cb41ab0077e8dd1cec5fd2b4aaae729d681081a7973c4e82b83a54623a81b906d94c9c01f1077901ab417a17b00316f06ebd3b81f795bc078dd1c8182932f4764774750097423059077a81de807aa81ffc074b078d3f41924738067e01dbc13d001fb61ee077e41bad3721794ec07ddcdc06f56e81e352f400a9421041dbc2b3201d6c2ba091c11bc2f01826157001fb41ec06eacdb86ec36e602012fe3a906af019e43252a5b94c62b04007ec41ff4071a01c3406ea15b8546f470069a01cac5ab47f931a20b04ad19b9ca43a0401e607eb81df11e406e94da06d41db54e407dbd5ac02a60d415b1078b01eee2eb00cba2304a889f802a50c41066f019381b7632064d81cb6065d11942c9ff019c1e3a46a46800db974041cad32e5b28ac107290ddc1c2c2af06e477d8ecb7a050e588681075b850fed85806177252814b3754962b041e6b072ec1cb1468467001c2606807cc7b5fe9ac17750ed743805d36d8a81001f2206eb06dc9ad0e50f10f88a9bc94bc9f5789c85d07e994a09b09b836e54601406a81ca9074a41ca16837259201688fcd073d8b1c1fb6759421a041ea7005310005464c828127d140250c4810db931804007ecae4f28ac126c75db93a0499c6064881deed7ec94a0489c8b401ab074a89e01a24951a20b041e7d006a41e78079c01e32))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x5eb01e35078cc1b65063dceac7a478c1ee1079edc9d5d819a10799dea14ee50a817aa07b9018b61e4661001a2906f841bed06ff54d90804988c41b6506aa419a900e65250418a4062a881c406a99ca82079e1e89af01a2e6e8127129067d81de2001bef53406d8d19216e9d28107f894c5cc4007ded4c81b6107ba54a149c1d3300a975704e981a28063e01f2a07c89b8e54a982c106be419fd12107b9406ad52806a801a7e52406898007ff81a2106ce42e50c601068b889018f000b9840042e610a010fe07a982838067b019eeb83ca2b041aed06ef56e4eac007fd01d320658019fc064918e5abc1ab46b71704fc06ef01a6a069c81aec069901ef21250063213057a1de9de41ef95220689c19ff3f25fa4fd06af5ce988681069e1a96e329ce813a75b50002550d8195ba43a04943a620a041a274b30018fe4284765ea001f7600a862304c61882815adb8c643a06e3194e814ff4f44ba07bac1a2176f95ba74a053c42550c601069ac0078b01bb400854230419f30974318045cc282a06ca019ea3b23f93b595b743a050ec40db853806e17292c1430079f51ed0ed1951f41da3065ac0425538721a041e35095310806e0f18ac1318420a055f801f47a1d9ecb7a043b661601001fbb1f306da01bb23255bf5784f124dd8ddc1e6007df05f81f6f185c879842a71703263b117a063981934 (cond (Nat.blt j 28) 0x49a81e293b30618c006b98ef9ac99f800718c9f1a7fb065bc1c3b3fe074e54b588419bd07a8df941a73522135069d4cd8ffc1aff57a065c56c5f90eb84b81f2b56a501d757e74c9a123b1009ec1c3a7fa3ad06fb8183c3b03b5138067f84e914be075d01ae4493001fe507a949e84b10e41e2900a964305fe03f41fed065b01a764a209f8c942f06080183a1373b3004a81e73079ac1f333b909ffc6b17e1f8c0171ca7f64b041e637e50a1cceac7c0183b07884000dba740436e9d2010dba758041a6f7bd4285f209ef01e6d079a41f2d4b2001a6442447a077f01dfa060d8e9bb5ff1ac1060942e02e400a0c81c3626f35fb88b81c2e3f1074b15b419645a45f4066c01e767b752932606589481ee01a664f5128069a0ca4fcc1aa6677066b02941b3e7b03a107db81bbe060bb6ebf9ac13a33a8225074ccee0296e5f192c1b95c64b0418b5155910b81b73067bd5888d367b1d28113112812a4ae075901ab4ec7f65b06e71d5281001f652682b00699769f992c147000dca7604dfc371d0e011237af079801e3807c8036550a0122522622a065fc8a0007d801e6e07e981fa4263064d81c222f636906ee01c41f7007da81be60f44e6071e01d6e00dba63041c691ea481de91402a1d1c100a9747041a3d5326b7068e5e9dea81beb06bdc1e3b078bc1b2306cdc1efb5be1e2064dc1a771e1 0x1067b002b40a1dcdf01c73078841df738ee8388da0e85bc01fbb070dc18a33430a28c1f6f07d8c1f335a17fe0a3ac01950d41076c8282d063b028be074f818a807c981f7a63306988ee8ef01b6207cd81e6c6200028750729cac9fb428ee062841823070d4d98ee16cc1afb28a981d63076941d7d00ea545057f41eee1818f60a3a04bc1d28007542505df401d4c84137d954ca2b041d2d3ab0799d52e58a816e20649818fc061a8400ab018e75a27b3064e4df81ee700db8500418e40ee07bc818a6060b8187c00fec9504cd0ea41a6b0619db801e6307cddb88eb81cf5734137065ac1d6d001ff42a906bc9884dbc1cfa061e01c2c33d3af6b41f81f666d7e7338061e81e6207bc018e207b91dc4dac02a833c3ae07a8428b527c1ed1b9001fa42a7071f01fa6eda62090418ad07e9c1c652ee060944d99c81eed1295e9075d44078ecee89e9fd4f8019bb3bb12200feba505cfc186c52b52a073f01de21275b37e07ee079c81aae001c630621360c1deffca620904de89cdfc800a1941c6907ab41fed071841801821424074fd68019775b76270678c1ea97ea065d54cdfac02190c41244941ff542506ae04cd180ecd0909804e9aa41a7a06c901a76069e14eccec1e300d8321805498cdc03618d0142007fdcb44ebc5884e4988657746106e995d499d52e98a8113a16410256c0dfa41a21)) (cond (Nat.blt j 30) 0x4bdcb07ca019380799019f04f92f007bc04954e400a4953881a390d9832804007c841ceb0a2e4bd8807c941935079841cf907ca55e12d4ea81de5075941e2d281ce50739cdd4ba81b635f90a30dba7380418a2068a81c60060f9ce994a81070cc1fbd06b8cbac3062e50b50ba9cf18ac10109c3b660601072f01b7407a80724aedfcb7a04007be81ce42ef072b81b0a00cba65041cf1078e4cf81dbf074f41e2500ba643041cbc07698db1be81ffa07a061e91c17ad1c41b70068901afe079f01c2c07ed81abc57246e10183506ce99b4b919b07fec4209041e77065c418b175db62a050803001eeb070ac19f306ca406690ed753806dd718ac1078079c00302001cba49c981820083cde07fb00072e428a729106b8cae019f95e506b941f737257ff17f07f941ca30618c63f6101b3108fe45808f81801e6f77e062a418ab2bb56a078857c81abb060b40072e01ae27ef070d8183266307388675ba62a049ec1c2107eac00a2901cb61ce06b80ad41ca0061816fc19f86383280eca428049bd190fc83b298a015e006b801f6e7207fa07df01827067e01ee007af01be856427227410fd0182efca64090729bd0ec106ff81afc00af018a126c3f6001c6e073981c7a07fa0036ea1010639c36e996010e75b707c80286607dc01f6213c06ef801d94c010769f2994ca410d8521804aa80214c901 (cond (Nat.blt j 31) 0x14f5088f8d163001cf10a38d7e01a3318029d08c1578075f84f6e1318ac107ef41f775644d6a44d01be75bb07b8d6f41aab00cec292c341b41f6a065e93063ebfb190a4157a572074c41f710a2fc1ea55f4065068bc02614d8100fec65041d3f0699c1e63068ac1f6b0a1dc1ce30a4bc1fff3266b800b7532044ed69d48002e94d81b85c64b041ca022c07ed95c8029cc9c14fa06fcc1c395390e16dd0a8156e6f46f55b21255b407ae81aa2001d79067ac21d08201fe6420904006107cf8196e1c036e9941079dc1d35068f41c7d641fb107e8c1f6b062e402e9cc8106b8828e2753b62b0518402a1cc01853b62b05353c4419ff001f34072f14067f1b07ce01968079d01f3c5ab4e80dba8380436ea12010dba858042cd20b40b5062cc1b2153106c8c187157f5b75381b34bc6a6067ec287c3cd43b0ed982805506ea01eb40b1241f2007be01efc07f801b600669819f00dba52804455d75dba4a05d7719281101e2907fac1bb306fa40078b819a406f9036e90a01001efa07ee819e475db42a041ee5001f283c1f3057f4bc07ab16cc1f2c064f01e680619d3f41fac077d81afe079d81ab4064f95d5afc1f7606580e16516674db52a0418b107adc1ea573a521a041a76001f252f8067b469c28705b0301f29064e41e6507cb55f12e4207ed41fa907bd41ba9061901ea906bb42a948c4980 0x40075f436ea0601001dbd063cc0076f01922001df1060e400788035d88201001dfe0b76208040076d9fb803e04e60028bc427001fe900dcba10400768403b6a501001d6d00dba8004007f8c032e9d41001fe100cba730403b407d0028b000edc6304007ef15c0007eec38c007ee98c800a3ec0369d9410028f93790028f800ba763040074f16c400a3a402a5d4c100296c57e0028e600a97430400a39802a1d0c10028ec7ac0028ee6000a589e9c00a5859fc0074c002ea0d81001d2e5ba001da5061d400a4f001950dc100293a0e50028b900a87270400a384029d89c10029356b9001e727ef0028be00a860304007a85ef8036d07480293e7c1fc1f7c066b0194192c07e8028ac073e01e0a00ba734041fa30a3c41eb76260698540ba7328041c745a80925ab52d501e76068f829626eb26b16f69707fb16a96a56bc1c2a5a61635ea5b45ec07bc81aba0028b836a0759402a190c153306ed94e190a8100ba83004cd45ac1fe875a642a0520a0bcbf41ca5070fee3194a812e700293507607dcc19a3701d6b069cc1e6f06f0dce990a8106ec018ac331072b94b0036207407dd428a1073b41f7106685a075a41a712bd62952451507aac192147c2c1e6d06d068d41ead07de48062b48f94c01c01c216390d3d51062b0fb81f370709419f1b7ca42a040068d401d4c941071915901a32)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x41feb6e306ecdb9401750a1d829a2077b8b72c1350a1c81aa213b13607eb01a2206a0b007db828b20be07eb81c3c070b82a6a0ea0a1a01c60075a83ad98598d6b58f1af9cc41aac6a0241d221dd4a982c117c5f31428b5729b85c62b049a8cb5fa0250c4201318520a0400a9941d656b906fc448daec28bf073ac1d6107f95af41bad6bf002926072901cfe72484ba52a04000a752505ae01ca1721005ac2868069e04c41f640a1c029be07e91bcc1c240a1b02978077901fa6071f050a9801c36075808dc7fc8e02550860100db854048ec1d3a061b08fd52e9ca8123d073d401670a1b029ba0a1901a7407e81bbc5801b2a0fd12712d12807df819f4702881e3c06d901f6006ca01c200a1a0297407780ec17ddbf03c83a83ac1d3e6720ec583a43dc1d3a63a0c4b0cd0287000a7425059bd79c3e41cf323a008dda803fe16e9ca81074cc1cbd0a2cc1cf16b107ee5acc0399094106e801ae25e76375e4073d0197b010c13c8042f523010b09bc042d4b7010b3b1bf92c1010a771bf92c1010a3b1bf12c101098ebc04253e1010901d790108d2dc0422077f404215340108039c03fffec63290403fd07aa803fc3a300fecec803fa53400fe44b803f8fec61090403f607dc40076e949000769c3faea201001da50fdba880400768c3ac0076883a400768439c007680da40075fc36ea0a01 0x10d9821805a1b80738019e9119cc62ae2e42800a2cdc883c0032d88c10b00b20e20aad8293a0a4f028ae06af81b726671a832c0aab828a607d9829f5b63c62b0419e64606700d9851804036614812a985a621a04506794286e0c5ec1d3e1037290a012bd4800a2a01ab80a2b1bec1fa607eedfcb9a0512bb001c6a2276a02a20081a80a3943c428a506ad41fe1071bc28ad079941a3507e845a41b690e307d082aa50a1f4607be419be1c2a7366826b074e49d019e0071cc1c6927967f6292a10069c28a406ad01fa0126079903d81a341c29320a2a029b40788028ac0a7e98d58f460ba752805b9828730a1c41d69074e41d7967906dcc1c17ee16e8ca810a2b89bc1e41d6c076d0fd6e318ca8100287807cd8254c860106c8499801a10a1f81aae07ee828a20a6b81dfa17a06d8859c1dbe068b81f7a1615cd2fc2ca072e19bd9c01d326e13a5638076e826ac075a893f10c006ebd9841f356ae001b028ee00db83204fbc4a03fb60e010ee3190a811250700a4cc1da9001a8283c42b064d8eca7a0400ed66a63106be0283c001aa5068942cc29330a48428f507e9428610719c1aaf6e16be005dc28780a6901df00a1d01aa413d079b01b740cf81cb01e45c01b386fb344dc1a2406c0b207dc01fb0070c02a6a0a0d8021d08011296e2070e59917dc28e50748c28f35fa073cc1fbd) (cond (Nat.blt j 35) 0x418596b60083216060ee946811740a5c469c6f03c400670acb829aa0a5f9ef42b26179075f81a3a0b00a6d9efc00661a10ba7208045e20a988281072dc1971079dc36e082010d872080402988101074c9ba5ba81e30076b1cec2af607d6b116f0a698f01b13506017b072cc196d079cc4bc1db90ac9ccac3fb6120107d0fed80804036a148100db85204036a108100da8320403660081072f212988681729069ac036e600100b985704573006ecc26be078942aeb6a60a5ec40029a2078078881cae09841080404c1dee6bb06e078981e226f86a50120abe4180d0985108041df20ba751804767c725009853405cd81df47a70ba731804581ce9882816b6548730a04ab01dff00642030419fc171001ba500854310616950e816bb67100a754705f072b0a99ce00182aed074c43941a3b1436604201002aeb074bc1a77069ac3a6042010e281a620a0401bb0a2f028b872b06ba03e41ff4071d1b0a59940ba236237238068d81ca663f1840a7fc1a720d9c42ab80a2c00298c941067c01bb930d2b538bac28374911000a2d81ae60a2e9ca41f7607ef81e7847b076e018241c6f819ef06ef8c2b42ea4003e4333076dc1b7907ef400b8079d81b781ae067bc28781a50029610a2cc1ae307fbc1c6f0a2ddc983d02ac50a243507eec1e7500c6427041db40a9f818203e106eb29d710ec1 (cond (Nat.blt j 36) 0x100cb63304a07da437194e010dc64380470ed9848041ff40cd901da0236070b01c68060b4f0778818b7270cb754290499c00add029f00a791b982b6c0779018260609429fc6e475dc63a049943b5d5201002ece001c2416b13200ec625044ed994c0a58c50a7d49079d44e5f8dd2984281076aa9d3086c10d97408059980661070ec1bff0adac1d750708d3b999548c1db76f4101c3d0b136f0e53b90d8731805d0e986c10799c19a001cec1bfe7fd063c01824018f42b670a7b429b70a6941e6d1b2076ddeec50e166106263e00d9842065d6d8ec107f8c29ed7f77f6001bf8069bc4902b6407b90cec18aa0608c1df8071981bfa070d84b9fecee829ea0a6d01e6a62f7b83b9a74c61b058e98f4007b07807607ca81e72070c8207bc8007a077cc20a4c4ce0b801aa1001e46d01cec61a0f406fd151ac5819a607ab170ad801ee00a5c0293817c0aa981cfa95a621a0524c1bf5213b81a41e35076ac1e390985308043654420106600d98540428c1b221750a4e040c2b2a0b41366bd0f23250aefe43109041e6506ff42ac006e0731ae3c2b2c069079907ac2b1cd4bbc1f3e002a7f06fb45ec3e41c86b41ce5065fc1ea57b41b33220fb2f3001bee06c1660711ac07390197e07a902b38346920a9886810aabdd698868100a75430402a1514185a620a0429e707bac1cef0db85080546988281 0x5dd036994a010a9c04003d86e88c47c01fa107c07ecc1d2506200a6524042aaa1b41ae32a32b32c06ca828fe00652030402a084410a9b03ede1d4b0286a5eb07fa828b256f1bb1b52b2072c068c28ea0a4f06d81ae4ba6ec4b041d7d0768403f1914107ff81da20b006d88306b854b52bf67ae9e816ad06fdcca49e8ac40075e81ca8853a42b0418740f007cd406428f607ea86982aa200ba623041ced07eac7947982bb30719d1dc029909010adc82ba4067901ff80728850c1ca40d98548043dc28693b506cecffc1a01dff07abc19e801a981b360aec01ab9081dba071a15a01dfc73906901a941b350aebc29ff0a7b5a987e81dff06ce41ffb0aa0a8dc1a818600a0b41861001c62472067841ab91bd1ab0aeb81fa0341c6407280186507fa836d94e0124f27e601caf0a0ac70a7f5a077f4183f060f82a350c1defcb631090400db631807f18c42412fb75db63a057002ba7076c47060002ba60a7d9be19c41df66e8060e1bd818370a8b801661ab06cac3bc1ae1feda629041f245360da64380418e907ef4fe429f367a66e3f800186137007c883b00070e614e886c1077b1dcd4e018e1070d81ee0060dc3b660e012c1ca12710a0a49e5d76d92810002e989410a2f81f720a9a81ce61af13d072d81ce407dd06b82b7c13c385a0031084c100c3213041db017517607ea84f01fe013d))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x428a5003601bf40a7904b52e88dc18d695ab0dcc3b2996010af941b2506c8d7e418b2073940581bf20a7884ad2e07c42bf2088d5afdaa9b8029ba06c901f2606bedb95cd4287006d077f1bd02ac1933078f80541bf10a7844a92dc7c0706e9c23e01b007cd469001291ef181b7206e9803a990c100ec647046b82ae2492d098838c1b36b7eca6a069f194a8153e486b82a7e1ed1b54b857b077e81af50a6a81ef61a92003c1beb09af860048c1f2e06ca86a420ade82a3a73c0a2a81eee6b4060d02a200a1b9acc0342ab106ca4c8c2be606bc81be91224af07cb46a05f01b791e41eb0b98538042be8077c8c855f4287c063d4192907af828340b85308045e40281be60a6d8bb43fd2b0197372b3b50a7b87a50a90dc1eba0c29a80a6901eb0062d41ef0060b01de6a6c632a054e4ba86894ec1af506dadaec0201be40a6d0ecc19710a7b10a018e85362eb0aa982b7806bb41aee0841fe573060a81df206db10c41a3f06bd0c85ae908401c1be30a6cc3f12a468c6945f69b194a811bd077c029642029700648c2a74076b01922060a5c900141be10a6c4ec0196e0a7a509418e51e44322e80aa8c3e82be108296f1bc42e06bc5adcff8bf81a3c06da4182742407fe40101be00a6c0ebc78d0c4196d0a7a1090b9c2aa00f94b7076a819210609d5dd5e01b666b606bc01f6afeda649041f7f (cond (Nat.blt j 39) 0x1468d8eca4a041bed22b0769436e90e011a707682169086810019d70695819029b8077f02c60061f0187a0ace81fb8070983fb656010ed950804296607e9829260098502041d750ed843806169c828184db72a06dcb182c100184f7ce5ff07bf9ff98802c2e12169d0a8185a743a042c2207a9090a1d01a6d061d01df20a5881f3007cd04fcb01378b70a9818f407ed402e9d1410a0f81cbe1028640a4b08d48bc1f240a5904f41df817b533075f029ba0a6e00371914100ec645041bf806ef05b401c1ce585a642a041b3b4e50102290629828bf0738c04971150afe01e7c0a2b8286c06996636dd28117217485a731a04293807ca80347f40307f402c7f40287f80247dc0202a200070a8dc0247880241f6700907f980281bf500906fd80201f3900707ce801889c0148a00102af1003230002230004c42bf826c1f7701bf84be1c5239102ae007cf01b381b733206fd06ac7cc1ba806eb94b819e96370a2b020adc81a21063a818a606e9829f60788819ef6b676f0a0e02be20036c1bf71304bd101f3b06cdc6d86a81ba70aafccc47c94b4623826b1f606eb419e86360a2ac02e590810a8b87e149828680a2881bf20afd828600afb82bec0a9c818ad6a80648c19a40a7c829f40a1d01bf00a7f81b3a071886ac19b1067b41e6476d00211906fd429e50668818b43e40a7f41ced4395aa 0x1077801e640b2a89c81fbc07af0d98029d480107db4186d07107dbc485a321a041981de607792176e8e81401912a419c1de707ff418c18bf061078dc00a61e91ad07ff0e06607790f001e41f7507dcd91ac001e82a82ac290f07ed89bc036e9d810708c2c390a1bc62f2141d2bda7ec4b049888d89949ec1eae0a8801d6cda7e42b04533d52a721a046061901a800750a50a60a407307f281bff07ec42c350a1ac02a14c410670b1982a6207cf01eae07ba828ba23f0758836e946010dba54804029d448100a7540041ea206abc40a6909806fc18641bd1a11ea07fc1468c8281641db795dba3a04006b07dbc1f7317e06a001e01d41ec1f41a82c2c0c18600085325041e793a607a85f8c297f0a7a428b10a28df958ec1f6d063079f45f0287d068781f7107b841aaa001a01d41c01d81e42c2a0b1a82aee1c02dd5141061cadd710ec1cb753190428ef0a8c428bf23468014c840171d0abe01834070d002dd49410ec1b31b20a6c51c42c6706fdd956c0a7941df9001a81cc1881d42c64064ac1fec63463307cc81832542c6c0a7901df8101e2a0a1d81cf61a80c2a2474296407cf81f3c17585a721a041da30a6dc297306fd41c311a6009941b75069b01cfe001c01b41b019c1981adf0a7842c69098542804a9d24c1f300a3a07ca176dd28195db74a047077e1a0d84218043900361d101)) (cond (Nat.blt j 41) 0x400fd07c801f62069b419324b40adf81efe0a3d01db0001981943d43f03e83d03a81bfd0a4c4bbc293906ff02cb10a5b402990dc100a743704029d0c0100a742205c076941fb700a74120419a51c1e2610293654296c07bd81eaa0a3b829fa0a992129d4e8107fa41f391f384a531a0400ed0f20eb0e60f4072241d01ef5066801f390a98c2a3b0a8d42a3706e881c63071bd9c767ae96817e007181054db62a04e0038c2fc3c43a83b03943c03accda5529cac1079c4e00dba540436e94e0106c00ba75506636e968107a94bf4197866906ae41f3143a721a040365d5010a8944a53c62b04183553e7b607fd3b7f2d6810c40039c3982e02a280a8a81c365c1c6454db72a05ecc3b550e01edfba5a0400e31829220a7c00294c50100a5430042cbc0adb0014c40c107b84029485010a5e81968075c81df207c9018f00a5f01c7c002dc2f8292f0dba41805a00a54170402950c810a5c01ebc073c01d6e07a8818ec09843080418ef07ddc1c7707ea50e9486810a6e01dec0020b18c00c2002d01d7f0769428f30a9c4aa400a40b40a60b50ae0b190287a45914b0b2b029f607790300642070495fe4c2c67441d77002c82c42842802b090a8881e661bb1bc5c1c2c271081d364000a00a30b00b10b207f0ab0a6581c2b270074cc1d01f69202a21061d429a1060ac2a711fbdb7fc6b0429f2 (cond (Nat.blt j 42) 0x4a80282500852100400af13f1641660b0071981c670a5ec1ac3f083fb07907b00a75300580a5b01df0077c840c1c67067cc2966072379078f01926061070c40214c481072d41fa70aa9401630a0882af2101de4005881e7714029508410778819ef53a742a041fff002a44c84bc4d5d13813d12e0640f5572070fcf079c81e74141de200c6425041f63078c419332018e083a652a048079d170a8b028340a088b31a520a0419730190818ec078e01dee07cf0012a13312960029d518100a842104192d00a8321060e9d4a8183a742a060e950a81079ac1ff107fcce83a521a041966065a81de631a420a041fe7001ec480f5802a10c41070c0f081de12019710addc1de30a0ac19610a8bc1ced004b4293a076c86073b020a4d82abe076f019bd00c12c0fd12e32607cccfbc1e210da75380429fc24698ce01ff683a721a04ca769bb12c1079a0bac0078cc292f2b92fc0aa8400f812207ca83c8d9018f907898cf418fe063a818ab101ce60a8a02a6e0a4b81ff407da860658019bc31a540a041ded0dba3180400f507c9c1e230d98318041bf183a541a041c7507d942a650048c28b4074e02b6a0a6e000fd0f51211220b384297b0a5e41fe1076ac19b00a4b441829bf0a98c2a65072fc1c7d064ccb9fadff1ac1082b68076d029b6074d800f300a9541041f200a6077f19f05e367add681 0x1003106d1f95dba4a0400cd33a0041c1eed00408690196e004065065bc019b0a9c80146c82b2300507ed0019c254e908681005681ff30050ad00a754204010c601ac00c80680031a41290021a30bd0181763d21770a72ca065884e4026151010acec19bb84a752a0428640659002a148c107ae42aa50a28428730ed0b10021a507980008a0a6f40082d6c00d442805c05ecfa41fa713200a75320402a150410b3080385d45b85bc7285078882a720760a9b028a207ac8197400a852104188193b0a1d401090ed9538040241d380080a3a402038c9ec01c3888c8018384197c0050e0063c80102fc02614c810020bd064f4017216b342b310acac2b290a0cc1e3118029cc901181e36101d2e078a82a3e0a0e8286a00a7212041eb50dba21804016e16713d16c13e242b27181e310b5882b2d078b4282f00a73220436e8ca01078c42afb07d842d6d7d0b4a902be30a8ee0a94c681531640b040169162067102b240ff0a1b82a7807de02b22078a0282a07cf8ff81f8029d4881))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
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
