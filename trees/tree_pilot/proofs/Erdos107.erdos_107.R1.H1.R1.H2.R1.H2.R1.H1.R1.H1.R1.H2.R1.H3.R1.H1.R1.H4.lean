import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,false),(1709,false)],[(3038,false)],[(291,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x107653180400fa07652180400f80c765080400f607654080400f4076530804013a00fedc404007300fedb50402803fb2c4100b00fdcb10400c194019800574014a0042c01060032c008c001944a803b72d010018c03b72c410018403b6e94101f00edba304012100dcba50400ff00dcba30406403b6e54101700edb9304006600dca930400f800edc840404403b6e1c100300dca8304029e00da98404021c00da98204018032a600100407600ba984040000003f041cc02ea608100000033c100edb750400e300cba7304038036a5d8100c00da97404006800ba9760407403261c4101b00b98710400b700cba6504000000af04036a598101d00ba9660404402a5d841001900361d841001880321d8c10018002e1d94101e00b87630407002e1d84101a00a8763040604009876504058000007c1009876304007d00cba530401802ea558101200c7654040000008f0402ea518100a00876450402c01d95181009007654404010021d894100000003c10087623040000002f0401d9488100a0064322040200190c8010060054324040100150c88100000027c100543200406401cc84c1017007321104054014c84c1013005321104034028c814100b00632010402c014c404100900431050402001c840c100600721010401050032105040000007f04000037c10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x1a93210904026e26f0b1983210904026c26da73210904026a26b9732109040268269f632109040266267e632109040264265d632109040262263a632109040260261963210904023e23ff53210904023c23de53210904023a23bd532109040238239a532109040236237953210904023423565321090402360fedc880401650fed9880401210fec9880400ff2300edc9880401650feb9880401630fdb9880401610fcb9880401600fea98804013e1720fda9880402240fedc780402220edc8780402200fedc580401fe0edc8580401341a60ba98580401fa0edc7580401640da97580401a00ba97580401f40edc65804017c0ba96580401a80cb76580401a60ba76580401241760ba98480401ea0edc7480401720ba97480400fb0ba874804016e0ba96480400fa16c0ba983804016a0ba97380401680ba96380401740c765380401720b765380400f01620ba98280401600ba97280400e90ba872804013c0ba962804013a0ba95280400bd0da85280400e10ba85280401620c7652804016007654280401300ba932804013c07653280401650ba43280401630c943280401610c8432804013f0c7432804013d0b7432804013b097432804013908743280401370a64328040135086432804013307643280401310c5432804012f095432804012d085432804012b075432804007b0ba85180400fc 0x40272eda65290402742b9fedba19040331dc876190402702b5fedba0904037726cecba60904037526ddcba6090402afedb96090402adedb7609040262eda7609040323ed87609040321dc87609040369261dcba50904023fdcb9509040238eda650904036323bdcba4090402f72e3987640904033f234ecba30904033d235dcba309040277edb9309040231dcb930904022aeda7309040271edb630904022bdcb6309040224eda63090402e52b19876309040220eda53090402aa98653090402ab98743090401faeda62090402ff121fda32090403231fbdcba1090401f4eda61090402fbfea31090402f92fdcba31090402f7ea931090402f5fe631090402f3a9631090402f1a9531090402ef0f998531090402eda6531090402eba9431090402e9a6431090402e8eb921090402e6ea921090402e4fa721090402e2ea721090402e0a9721090402be26398721090402bcfe621090402baa9621090402b8fe521090402b6a9521090402b40bd98521090402b2a6521090402b096521090402aefe421090402aca9421090402aaa7421090402a8a6421090402a696421090402a465421090402a22a3fe321090402a02a1fd3210904027e27fed3210904027c27deb3210904027a27bfa32109040278279ea32109040276277da32109040274275ba32109040272273b932109040270271)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x6086582c1012a9c86582c1012a0bd6086542c101299c86542c101290bc60864c2c101289c864c2c1012818864c2c1011f94864c2c1011f10864c2c100ffe1e594281011e1485d82c1011d9085d82c1011d11d4c85d82c1011c9485cc2c1010b11c085d94281011b885d90281011b085d50281011a885d8c281011a085d4c2810119885d0c2810119085d842810118918cc85942c101181485902c1010f94858c2c1010f10858c2c1010e90ecc85842c1010e08590c281010d90854c2c1010d08550c28100cb0dc7fb6e9a4100dbffb6e5a4100db7fb6dda4100c8bfb69da41010b4c9772e9da4100eb0d9fb6e5da4100ea8c8772e5da4100ef4d8fb6e1da4100bf0d87fb6e964100bdbfb69964101084be772e9964100cefb6e5964100bd0ce7fb6e924100fecbcf72e9924100cd7b6e1924100ccfb6dd924100eaf721d924100ba8cbffb6e8e4100cb7fb6d8e4100b8bfb698e4100fb4b8bb2e98e4100facb8f72e98e4100c97b6e58e4100aff72e58e4100c87b6dd8e4100adbb69d8e4100ddf721d8e4100beffb6d4e4100ef4ad772e94e4100bdfb6e54e4100ac772e54e4100aabb69d4e4100aa3b6994e4100a9bfb690e4100ec4aa772e90e4100bafb6e50e4100ba7b6dd0e41009fbb69d0e41009f3b6990e4100cf4ca661d90e4100c9261950e41009e8afffb6e8a41009e772e54a41 0x4056e76ba93a04056c75ba93a04056a65ba93a04053f874963b0403e1854963b04053b874953b040536864953b04056b537876943b0403b9854943b040533879653a0403e5849653a0404a0da7e42b0404e7db7e32b04047cda7e32b04047ada6e32b04047dcb9d32b040479ca7d32b040373c96d32b0404ecc8da92a04052887ba92a04053f87a432a04037f854972b0404f9875962b0404f7874952b0405294f5876932b0404f3875932b0404ee865932b0404ef874932b0404ea864932b04036f854932b04037d849752a0404e7879652a040379849652a0404e3879642a040365859642a040363859732a040371849732a0404bb879632a04033d859632a04036b849632a0404b5879532a040367849532a0404f34b1879432a0404f1333859432a0404ef759432a0404bf4ab876931b04032d859731a04032b859721a040339849721a0404a3879621a040325859621a040333849621a04047d879521a04032f849521a0404b04f5327651a0404ab876ba0b0404ef731ba0b0404ed431ba0b0404ec4ed321ba0b0404e9431a60b0404e8921a60b0404e6721a60b0404e4621a60b0404e2421a60b0404e04e1321a60b0404be721a50b0404bc4bd321a50b0404ba621a40b040471876a30b0404b6921a30b0404b4721a30b0404b2621a30b0404b0521a30b0404ae421a30b0404ac2f9) (cond (Nat.blt j 6) 0x72eb65ac101ab721f65ac101aae1f6e5a81019817af2f6a5a81018fb236a5a81018f31f6a5a8101a8e1f2e5a81019d9a861eea5a8101897b6fd96c1016f32e7a96c1018876dfa96c101b8d6e32eb996c1016db2e7996c1016cb69f996c1016d72e7696c1016cf2e7596c10189b236a5681018931f6a56810129f276dd68101297276d968101ac569b2eb992c1017af6df992c1011ff25f692c1011f7257692c1011ef257592c1017d31f6a5281011df276dd281011d72769d281011cf276d9281011c727659281011bf275d5281015b1d72a5281018be1dae92c1018b61dae52c1018821eea5281017d61d6592c10189d7ce1da552c1017c61e595281019b72ebf8ec10119f69ff8ec10119769bf8ec10118f693f8ec101687b6fe8ec10198d4e32ebb4ec1015f76e7b4ec1014d32e7b4ec1014c369bb4ec1015df6e7a8ec1015d76e3a8ec1015cf6dfa8ec1014a369ba8ec10149b693a8ec1018c549b2eb98ec1015af6e798ec1015a76e398ec10159f6df98ec1013f369f98ec1013eb69b98ec1015876e394ec1014ff6df94ec1013d369f94ec1013cb69b94ec1013d72e768ec100fb725b68ec1017e53c72eb58ec1013bf2e758ec100f9f25f58ec1017cd3af2eb54ec1013a72e754ec1014f3236a4e81014eae36a4e81016861dae8ec1015fe1dae4ec1015ca1eea4e81015c21aea4e81 0x5bf57b569569dbe4fdc2dc2c51acd8cc4a31b91b116f57b57153563723134e3dec4db514bfa98c2411204a5698ca810694c2543f4358db405d836265a36ced975390400765645a00656c7981903a83f2e16016d6adbdd79d68403aa58c14b800ea9330403b659c12a800ed937054bc8ad56f16ef07b4613390ba7328051e06b85915c14a98b08982e9c82010ba72180616e9ca817a30076210043f214a01ed97109053a83c20ae5c681a95e62b0580f23654a8114000b9754043a48ed6530904ce000b95218042e54ca0132bed95309042e5d4a01333ea97539040754acc0fc8328046b12814a0a0fcb828072369ce8152a0b9732804687b932a060ae4c6810fc872804607a6872aa5f98ec14af52b28b304ad3bc0503f2e1e0100fcb84055a10e05e8ba94a83f2086011f1c8da72a0529a1ee486810fc8718041c9200ea9750529c2e5c860197a632a06a5f8cac11204e401a8fb6fea6c1019fbb7ea6281019f19ff6faa62810034f10cb83280406786ac637cbda98a040679dbea97a0406a8c8da97a040630dbafe6b040737cbafe6b040531da7fe6b040733cbafd6b04066dedbfa6b0406e587fed6a04072d622cbaed6b040667db7ed6b0405fcda7ed6b040663db9ea6b040661db7ea6b0405f6da7ea6b0405f9cb9da6b0405f7cb7da6b04067e4efc97da6b0406b1c87da6b0406f95f1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x13fb3f5561ed96109054c030f30f23b282b961a053b4062a62c37672a631a053a55960ae986815c3b828006270e812157900a9723047017a43809ad79c5bc39019148498c8f47ecee57cd7856e5be4c8721f4cac1965a32b051c43f21d60187b965a0405e40b66b26200bb2665e26220e10720087212044e43e50fc49439403b6984147e00a972705b8c18c03fa9941fea6439041c01896bcaad44721f656c108753280460fc8518043f21520185b921a0616e9928133f4b3017d17d85c15c021d486011365f98ec12201e5d698ec1017c17c803a98dc11d6a55fe5d68cac1d97e32b072365d681036578cac1115e803f98d41017a17a81f41e0ef365798ec14eb5b30b3016a97982848b16a17a1ef40254c8415bf5bb00954250612e54a8187b952a05b87b954a04d0a26a1382ed0002d96917802941edc07d5a607e0615ee2265a20a40fcb848057ad7841c52b51cd0ec4e44dc4cc4b4025d48c136800975310403fa95410a2c8d932a0428803b64d4156e40294a7b100d5321040354c8c15b25ae00d5425047ed084b932a041d43f210a01076c8d974a042bb21f552c1974a53b059c805b16632b300e6533041c43e1c860100fe535043a02a02d14f90bb5978cac197a652a0405ab5ad3372ff007521204dd32365ca814755234b1d97e53b040394c9410ba532804007b196cc706106a5b1 (cond (Nat.blt j 9) 0x5b98689266e3d9f9ad93e0182f0ba63280432e1d60144db8ae85f1a8003aa594173b3abea9653905488026194413770b965480432e196014794e113a0c7521805da088baa590e41a95e32b05d6e5928163176f26dea65439071f699681019c1aa16900258c0c10c76328055d878802a58d41498f45b44e83f6e1e01005bda8d7b5084025c84c15ea428060fd553a5e26ee1725720076212047858fc321cca012e25ee87b963a050f402e588012d6c83f6d8a0116b57319cad8c6810018266ef16767b06447b671009762704c00b9722044e9bbd06f3303f6dca017fb47c4be1785320fdb858050d50ae16e5ca8112a1d9eaa5f94ec112dea96309059818d9bf02e58ca010fa17dcb9fe6b043f95b1445bb83f7aa54c2414214310ff12001b904f1b99ef80261c8410cb872805fc54a10883ac02a5cdc112112e4b342b0b9720804186e0076100045ac5c508c32e5ca01660065fea650907fa9842410bb97a653a0402a58c4163a39fd83c82dc815b883c654e986c13f50f306b0b75318050906abfa94c24100025d4801009752704fc01ac400fcc3cd8d58dc1918855c44529631a042c8321486011af00fc03c3b65cc2410e60b03eb00d9755043a000e11a97c388fe401245f273543862e63063a0f30ea0700b00f20e90af63c0aa0eb5f40ec06f069283bd3a05a12885b003b698c14870f8 0x56d018b953a57c23c2c03a98d416e5189948956dd8bcbdde5216bb0b74218044f8ee01b509d8c28117684ba62a04321082010060660cb7218041d0ebcbb5ad407781f81fa4c18fe0b472e52e7243d0062cd589fa8e7e037c0cb8748054c43f6e120110032e1c410610cb732804ff0ca9bb00063ec2e5cc601061d82e9cc6016fd6ff2371f75a90bb41afd50b974180432e5d20100742110426e86e63381291651670c06f96fb3f91e50c8421804b90595aa04b0076b1eb00986310402e18d01062914cdeed5f49eded403990d416e03f04d422e1ee5a01e087ba64a054ec01e6063b0289bf13f1e7402e5d4813825cfb5af4be4bdc1e06c0cfdacc07204fa39bc1bc8f408a87a94c08b803f699417b5415ee5e990a81975a64b05eec852314021d51012b2c87d65b07f5950e4101ea65d298ec16b85ec749632a052f4b01d2e58e815de9406ee4ee4002e5d081062f5b8db95ad54bc18666480b8721804321c86011fb1bb5211ff5e52e17a7ed96439059e82e590a01465d28cac14b408742180406ec6ee15af0021cc9011721f68ec10b700fda35059ac01ae1ac6fc2221fe3df061d1d90c818e99e9537c01b84ef54f548c3f6dd6010fdb74805b67728db49ce1ee50a811735ae2ae2a846a66e6680764218061ee8ca81964a32b056a432e5920187b964a050accfc321d060174b921a0401a0)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4406192e3994e815819a8654e32b044065d407e12f57b14480620ff1801950c410764318056af1db652c1ed94309040638a964309043dd69d6949060dc065c911a0186231ad1691698183620027b7b92ed6018e77a93a3d96ea3b0403a90d413a752e17a92c14803ae18c1061bc186900ed86706a5950e41060bc6d65ea3b06a594c241c7d654a055e831d0860100186e060b9af1dd8fe0e060d8f009bddb52858841939060bc03f6e541061f1eb00398c881729367db8fe3b076e7f8ec1d96fe3b05b7301a8603f1ce10e803a4c88100fe935055c76da4b071f6e1a81060e003ae19412518402a5954110186206089ac1da8fb259294ec1060a71f65928102d97a8ec12032d94a01cbfe96a04000653260596e4ca81143915c7db65a06597a8ec1dbfe96a0402396e16e30cb852806e3a996810018fc7ec0e50bd666534008d5cfddc4a8ca943218ca017ea0e3b86ea3b04ebc2e5bfd08c06ec72e00ea3220403fa8d4176814ff8fe002a4c84100a93230402a589413a927d0bc00277a27c063c9f882cdae000eca96e53b05ca9f982b50931f6596815270b0008a1cc9d91cf04943882e8192c07b0613d5f82e1bd0610032e1d8107148cbdbacc0a80a63f50cb752804022572f73100cb872055b89b0281fd01bc0223737295e418b073f07600a963305b0bc0ff72c72e063b5fb0a7f2 0x402eb00eb93505f85ff4c0c02e8c8c17e4474486bc0064bcb00ca7560419e087ba52a04dc43f19c61ee98a81065e094e06aa28f885d5bf8fb96a96996a1ed85d068ee5f8cac11754e91770c87518059c2e5b8cac10db975805d658868100192600ca87604197100ba870052e1a88ee818e43680f366812c6aa87ba42a0419b900c8752045fa1d6e92c10ded45a9bcd0f55fdfcc5a5e062b45ad9528cac116c3e02803f32050018fa0a23e01059c77b200bb5ffc39818f9060a5416e0feb87804a7e83dcc7db96a04cec02e58d41b96e53b06e5ba8ec10e77b27e87ac4b606293ae594e414e1314ac5bb1f6e5681b95e32b0656e8ca8177e3b6013cdfbdffd1953a402590dc106299ef1ee16f0eb81fc18ba00c754407b659424136846e954a63b05f9cd4eb22300af93b99b819a6061f01bc4fdfa9fe9ee98d0196b13e06e4c28402594c4166134cb4e16d7a94af4ab085902d430624005ba0a417d2637f400aec4f032e1c6017e67f63620b2ed963090765b8cac15b64f62771f91048c036591415bbfd943090401213a15b50630754218071f655281954a32b04016007c42d47f77d01cf1fb0c80583aa594a411b777b2ab00ea323052811f12135c7db85a0407b84a61365b94ec1ed9653905ea8186600aa4a9c183f4a30629dcc41c9f94be4191cbd1ccd76d065fd2e41f9f85ba40290c4c1) (cond (Nat.blt j 13) 0x101bcdeb52fd9f4187f0ba652804193a7280018a73e1535063dc1a386af330533069a0196d7336fb3a1062a418bd224975a62b04c1b92ba0a22bb0cb9758049cc600a632004dc1ea19e87a079f1765d2810d975480540c54218040376069f018f0068c5aa069018a037a23e061885f9ab81a610659818b6009632304186d1a14bdc5db84a0616e4ca810659432e152014f60019a2371529066069d4187b061f41b4365c86015ac5aa00ed9750432e10601065a032e14601d75e32b0450699c18660619154b657056e264066c85d64b0419616c25d50a011c015084c117c0066bc7760ba6428049f45a999c21508601179547632a07235d5281021698ca816c8e9c0018b5065c4d841972061ec187313a065b4186b061b40261d0416c032a1c8113c3a33636a93a7c87d64b07721d0e41067e12179064b46a3b590c24100d643507593b4ec166cd64fe3b05bbc18317f72ec7f31714f54efd64e32b05ab19d8d814e05d65e99528132c4c497c754a0401d50cc163d1bc22d38f00183e061c00329d481c75d32b04663a754a63b07f9950e41009754406e5f996c100193e37100eda6504192a2642aa16c025f1d4e810075431058c46c0885d698ca81c8da75a040326068a818380ff064c81862066a84806ec5c0325c8601061d54d5947d7f12ee1129d4ac18e97fb435b94e63b071f6e5281 0x17201fc063e0fc8ad90c90062a1391388af4d275097d82b019a0001927063dcfc50c4f0629d38cc06bdc8327067adeb41af5063e419b723006bcc196706aa1bfc7ecad418b91a31a40fe97480403b65dc122706ad819bb0b34bf7bf37e06bbc19270638c18e14488818851f85ed6ff2e30e50a1c8db95a0419e0b95e63b042e40254c9011130018bd063c4fad0ac9062852f4606bc431d4c601320063c842ff3bb06c3250712be002e5d52010a1b97e63b047d979c0066b018ec3e642610187c4b822506ba0193c069f5bd07c12d8542a7b6375381aad066c818ee6a6183f1d4a01199c74fe3b041866062d9ae87ddee8484b22e1c92f2063a1c57006120000c87530418e84263e24227b2064e01a796f037106b9019a8281aa9066b818ea063e95d0189a882e9d4a0100a9757041862787fd4062d018b26b6c74d63b047c9ed43f0622900754270432ec06389656a6c3210c6010018e206390bc8365d4a015af0691ea381d0006af001d0c4c167b1e600a7424042e5d0a010c9742804365d0a0197c741a04025d04012db9418432e50601062d832e54a010aa2ae57992c10c94318075d798ec1065f91b01e8006abc192306991aec6dc9c49e0197337f2295b30a57736e700c97530471b90ba741805d0e982c174a653a05ab418ad0750c7532805b753a60b05aa401f01b574a632a072369d281)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x117c4aa43e065c00063c401950dc1006542704025951411ee1e30118529c1aeb209067063adcfc19690be5bf28192d064ecb22c0d96328041862fa963090451099c1a4321d4a014a2065a01824436963ba0b045cc062e1c00d9652805ce128036594e01065842d9d6e98e8100a6303041839733060d41a271f41771b911cfc0067e8790186c063b9cf831d50a01754ba3b040067dd6e41939067bc6fc6d8027c06cd8b9c3064b0192a87ba63a055ddfecaa9ab40430069809e998019ea00a943105ef53d4fe04ec1aab13c06acc4ac4d48a4197f228068ec196b63587a632a044b5e88aac321d0a0123e007642204025d0841b94e32b0435f817a13c063b8a8c182c576064b21e94ca817ab12d6b50689cac0c00fc51f17d01934065a00321d5010c8754804677c060a94aa1ee58a816e1063a45b951d8868127ec5d964a04321506010ac5f8004ab176e5281754932b042a403fe22612327b4721f7064a8193a06b91d721d28112c12f13016a1c18e1062dc4b89d8c969978cac11220d9654804a81ff50cc591a9436e5d201749621a0403f8067d88801922064d10f0b7b80ddb13ea1ee99681062d4cbc3980064c91f819203fa06bf87bc1a2206488fb09d8df8fac025c84813fd0d9521805ca832e4860100ed95506e798ca81b9e532a0403b54dc1331062b418a90be0e3001af4065a01aa9 (cond (Nat.blt j 16) 0x45721066ed89419bd453f419e3061fc47b3965ba0b07ea5942411ed4af012068f14981a01a72066d914f6066e819b862206ae81be6a96510905bf4d4f9066fdfbc1bb400a5435061ee95281069f5d2e94e810cb7428053cc325cca0197ba53a041ab7066b45feb9659065ae94e810eb974804bc004fb1e136d4a3a96f53b04033e87ba53a04187e00a650305c9ddccc80bc407e45e606280c99e8004a54f5799065c59c450076520059c8eb002594941324065ac19690659c19257a59768ec13361b847a5a6066b11ad3a8bb004a14f14cc9019b9511f48e81b3a4bb54196d68f40aa4867338a706dd1e491c1a7f3283a9a965209071f61968106594196328b22ac75da4b041a7622806a808ac015080410c7420804047b4eb34bf819b3391dc8d01b344b500db8700531d51b04720fed878041abb1f0865ba3b04cfdaa0a808906064907ec36194a0152f00ed8650418e61f2064f0193a00da435048808b48881a6544047433b6a427c965a43b04193b062d5efcdec7b0197f069c47a87bc04e21002994cc17f30819397bd379065f41a6f1e81c04e000a965304bc819a7fea6539051a889c1b274a8965a93b0419397f7187e402594d411c41a276006ac01aae4642a51e3065d92d1b2b6064990d45fc0061b5ede5968c2c16f6065d1cd85b92c8ad004b9fa96539061d6e8ec1965ba3b049 0x4f06bf5d721928170fadcd17a002a50d41581a3f061bc18e5063a4f0ac864ba1b0470c8621804019084010609019b0fa943090650ee82c14f60db942804006389db0186886ba32a0419bd00fa935057d13d21b6cca810ed865804006cb4a61940f2c1a35068cc1863068f4032dd4812730e31c1a725645622e316192e8ec107e66f0c864280540678019aa654932b0498004f226f062a883780649818ac06aa832d952017f7671369066f5b94006c993c0326d062a11481a2c060f02adfe8dc09204068b802a58dc127b0a8279066ed39c1aa739fd4f3670786e314006c913b863b56f43d01c032e1c01068acdb81a290609c1ae906aa4193906fb019f3067c419eb754853b041801bb906af19d032e1920186ba53a04add4e090614e2001aff28b068941823060ac0372dd41068f8032dd0815ad06adc306a8c01950c01067a9355406ac00067d54e41b7a187068841827060c41b82801f92fd2f40372e44152e5360ed8758041a211f3c8db96a041aba0c86548049ac04e006dcc1ae006990ae81d41a30066f0dbc8c0d854d18d01dc18e0012fd4bc1c49e9b06b8c1abb069ec1a6506fbc1be9064a41bbe0678c19bf2c02550d417265ac06ab994fe2e95fa181b643a52e600db970049b02af1f69928100a64350419b56e123106bf43fb65e011f07f438052906b541a75066e5406af41be9)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x489c3b65d60197ba32a065f6cca81069819e00008543506152e8ec127300875320402e1d541001bae00dcb63041b2f06db432150a01008754605952e8ec1c8db65a061f2d968106ac001356b50618e172592813ba06ac96d0006006e941a7f06556f0db9658042ac187c5c1878064d01c67069a81a68069881870061a02d252e98e81961ba0b05426a06cc1bb973740bc7b613c060c818344213777b81842274a285cb74a047fc1aad7a3c8db97a04f00187307198654ba63a040742e994e01749653a04193f3755a7282d80069d1506de81b6c061c8d064a9eb8182c36feb7f63b04280186d069ac02994d4100f6535045ad6dd1cc36d506011290eb7548057a5d52586c10c953280478cc97ba63a0436e55201549732a040281b6f069a4f53907f0760619c0372dcc1061881aae069f81c9d72e528174ba63a041b2e06c81ae9898dba1f2e52811e40f23fc069ce16e98e81068f03214ca0173f16a95ba63a0400c186300306fa400c1bbe00352e3b4003069ec0081a703b0001b02014a81b01a66063c0188fc5ce8306898182406ab09a41cc1d036e59201521001b3e5280603ef73806906a061701a66069901874069b9b0e3481b205ec1819f4081b266f83ae115d819c3854800527068069069b41aff5eb07091f3ee7370698c18ed060bc01508481209066d93f8a0149419819c1a6b 0x10c96548047e0c46006a2c54220ed9748043975ba3b04bb018e40019b5060fc193b07107206ac5ba400e4432749652a05cc596e8ca81068980063d419b106a8c18f10ba654807e994c241653ba0b057d836d95201001bbc063c0193206df8a84206f0725f41f01400b606fec2ec18ef465064d589c19ab060bc18ab23406df419310725bd0780649daac1bb50605bf063cc2b81baf20b2ee14f806c821d50a011ee87db65a07e9950e415f001d7869418e1001af00b606698182a064b1cd018ea5b8072460064c18881cc3f56e92874ba3b043b61d201008754704e14325d4a01262062825d2e8ec185c974a041afc4b25fe7e242417e062b000af28192572d0638c1ad0e4192906c065fc206bed7f508c5f018ab545f4006ba01b2c0ae063e81b76065900261504166b00c9650041b220f300cb9560419c1a01921065ec032e140185cb94a0590b6062ed3acf34885cb64a04192000dcb61040065d81820063f10a4f069c9aa8006afc29569c18818fb063c59d41b7f2818b906142f063fd7c43b16a4197506de5306e9d9ec3b61f6e528187d964a042c018b50628d394aa4424700b9633061f6d9281063e40063d88c0a33b67e9ac1069ac03e98d410018f3063a59b41b77964ba3b05be818b0426063d8196c7f6759632a05d6590a8164ba32a041a6906995367d87db32a0400659dfc418ed) (cond (Nat.blt j 20) 0x418a313a0e8065dc1bf30678419a172175db94a042bc4dc2190c601064df21b692c1132018c419f706284197d067b418275cb8050bf52985ba32a05c06bc9ca80121125064e589c3852bc029d8dc106bf8197e67017f628065a019706f406ff81bc1c240ed8548041a0206fa47a81b316fd17f06fdc8d03a4006cf048019364ac065f19b819787a02e8298904f81af80db9328045a01845065e58e402e58c41081a48d1346923147846e003fc19334a9065e59ac19750606f906147746d4396a5ed8ca81063f0c90006cdc3e01c3d0fd065a5bb5d47f06cbc19314a7065dd9a4197377b2e31419350f0197fc59188440a006ba528090a50ed8728041f11d027550607994365c2a018fa322003ec192f4a5065d599c19717792e10c2e019eb30a248b14f51a419231e9001b340fa0f90f5070e9a06cb0192e4a4065d199819707782e00c975480419310ec0cb7548057f04ac1cb35fa0b513f067a01872ed7fa6b043b5d52013871489c443f46e4641e4063f94e1d6e8ca8175db32a041ae06f8001c33066e431029c19e3061b419272270ac32e06a9c1b3b06afc2adbdd3d49001c32066e1952e8ac16a700654250429019e0061a819240659802e5d5412a5ee9968152a32906a8829c1aba0c95218041b356f1952ba0b04292176cca810c852080400e9063f51cc1963635064fc19b96e3 0x41b6b06d94c804faa57d8ec113e6f60058d9bcb17606cc41b3b066ed1b88c419bf065b4196fc8da65a05598eedf06190bf4013e0728d9b45845885814d0187d065ec4d86841bab2419af070ac19f93ac00a96450464fc06af05b9a171065c1b16c001bbf13f066b41c29067dccb1bf4700fa965041974066d9cc1288b070ea993e8ec124de4021d5041334fa96439041b29064f4196f4e34e03630d87218055f819720e836f061e82b8006dd59944ec19a70708c19f1065bc19b1068ad8fd8f46883e0b070941877061d43b614a0152b72a070d02fdc906070b81c2c73447c6f62211aa06cf836727227990ee82c107e064e5fbccfc1c3b065ac2e9cbc187757b001b72138662066908061c94a5ca01c32065b04070b11e86a01c20067b81c2a6f4070898e83d419ae0bd72217ffa6430904193733d0b8061d4272d32d579065a40136730070e11fc1fc9a80131130071d41a25065b44a019a106ff4196f06ffdbec029d0dc106cb91a418aa6f8065a0025d0c411280c973180419ac67e004b01c7112f63b1316330ee635065f41bf90679c19691240659419a7068843b52ec5b41b27345bd48918d2f07881b79060d4186172b060a403b61d011fe0af0ed75280419370669c90e2c85da4b054c03007654104e901c27064dc2c81837004b04a44ac4a819fc065803a12d85a01b223002e50c41))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x11710c29c1ca0541d73071e12c0191f066c819f426506ec039ccacac96e83949c42f81ba2067e04853d9ba81b6a0a60aafa97539056fc1bff066953ac9a406a6177072f01a6c066d05bd34ae063c0196e4b1063c81c70068075c41c76062066c0a1c8068989341be80f318206e801b7a1381ec066e96f12cc1c7c40506fb806a515224c06f9c1a6b4ad063bc19f17f9071bc18419af525361567067d419b16e70c1beffa97439043acbcccfc196a01a8c3407281ceb1e1071b41952ac3add5258ec1071e006a1172072dc5d419af16a0699ce4a9063ac19694ac071ac01d50dc100b75310419ff00dcb5304021d5141101bbf0ea073946ed9075a01c6d5c19e97f17c1b7947c23f14ce419ed065bc1b3f6bf3790ff0819a93a60e5071ccce09a82f51e0085b964a0539ccd8197b019e85b874a25819e60c5a96fa3b04506ced3c80678169072b81a3e0669858454a00638819604a3063901c6269406689af19f019e84f806db04aaa5fd8ec1066ad2900676068f0347e06380193e066814ac9c08e4998193a06dc15b8187e019d45a419e1091f5fa514742370679419676b94bf005a819e0764082d8a005901ca96731691673ca066844f069d4e93d01bb1061b4773f061c41c6b0b20948c50058c1ca81686724f319cf81c6a5390cb873805ffc1b79061f4197f13a1a506ebcd065ec18777f5 0x10ea5ec072a4193f953a60b0419bc067b0aecac80071ac7b419c1a3b0738c1ae13b87e7061e419edfe6430907f590c2417a3d97e64b0403995141072c5dbc19650801e4076c47981841abc00a96030419a3068d41cbd3819e3075e41afd00b643504029d80c1061c5ee48f419e5943a60b0550e982c1063fc2550c601073916fde8a1d6d92c10f52ae066bc06ea796c53c95ad0a002bd00c87440419ae4fb001da6071941bb56e7070ec6dd606cfc18ef4b0071ed3f00218c981076e401d8c801676063bc025d8cc13a5072b0d0ba74280425d08601069dbe9d0c241a74f53b04cf01bbe10df02067a1984df80381863fa75439045a4ee001ad341cb5245d97e65b0425d4ca01372fa753090419e000ea86071c419bf0071a8065f8029d094133685ba74a05fd0dc41bb6372071c82e9d5201068f5cd419a9fe65309040181be100606ef00141bbd00406fb000c1bef002072d001a3681c7706f181c65532066e44fc4085a53c438d3ec06ac1a21a0068063066d99071d81b85531066e04f94b04941b6e1c38c19e86ee0aa069c92d018f6065d07f419f807090acc6a97f53b044b41ba93a70719c197f0e301aa86805f819818419b45c1c7406c0d4bc19b613c52a12306db038419e66ec0b90718819f64b27fe0096534049ac3f82fc197b067dd3dce9438c4ac2f0ac006a8179072f85f019b6) (cond (Nat.blt j 24) 0x41d3836306fd15f1bb41afa2af42e56c063c058cfa80077e01cb722f0a8075a88a42b41d818018e759706a8ddf5cf721f58ec1dc87309041d2742c06bb41ae1070bc03b58cc100ed635041bf308c955b4fbccfc1b633b7060ad5dc1a27068d59b41bef5676e81b1063acf9400a8071e028c288193e77806af9ce01b28070f01aa872a5ee73a67606fb8c073f95dc83b3067e8e8c5009875107721d5241c97e65b041d29079001cfa007430305984500753030400719c7f41dab00fda730418e20666bf001e81933072fc19353aa068c45a02068ccffcfa40079062b8fe86d50900074e81c631ff1f907a07872d6ff064c41a73073e402590d4176c5643fd7f8062a8fac03b590c13ec3f000fe6450419fc0964218041bb36b8421062dcfecfd0fe41a2d3fd56663756500192a06ff81bfc2f4061a81aee57d066800077881ca106fc5c8c7e418b1538781df606056d067d492f306ff4bb4192b064b41b254ec19fcc18a553b067e442bd32d067de9950c241653a40b041cf906bf50c402e32fa27d5f8067f149d0c68106bf41b71073bc01ee2f25d4c41bb006908be4be0ee86a402b7327427531a041b6a001c791f11ed1ef1eb06d06b6fb06a6e66ea565062a41c230098731041a3206b91c99c88c281976065c019ac11206490192884ba72a041bf106fbceb0183f3a6632073ac187d3a8 0x50e80251b03009c43a8fdc192b3fc074f400e90ee77e0728b59798ec15b96ab1b63f73e2069fc0076b41cb226a076b03b09a03a039cc00dca7305f301b610a9068fd8b1dec1abb0758c036e98c15b27a806ad01aea071b0197e06681db01d2a63077c6b806ef01c300064313047068e4329d4a010c18f81c1d3e3f35b7068e8f902c8fbcfc01c7c0bc00ed653042e16cc2e41a4fc400e10a54318041a7900a7547041f0fad0cc1d3a002f90b518c02640bd060f81d641fa5af5ae002f08fc2f48f55081b3707f068d5889dc5bf81ab1074e41aab06b841deb7770628c18610718c1c270610648d6c01e9c801e01a63008f08f935ec07188206cf018a2068d1bf402610bd0bf76b23b497ac1e642b15a3074d53258802901c3b068cc1d2d00a7435061369ce81063e71769d2810fed848041c6f226074e41b39371063ac0361d5013f50d853280616e9ce8101d8c2c82cca5e3078f0aa55ec1a3d070e41e3e0ba6308041e7006cd9e99d981a2a06de81b3c5a41fd17936c071a99d0cad9f0552b22f678230074e10f3236dd6816a0076e99e8ee019650d0c41bf90b754280400ae3fa14ff15c800ae73e0b00658216e98a816763ec3e5063841d2f01cf02ad4958d19c90d8fddd5298ac1001df922c22a0a90ae081dc4b41c34070a97bc1aa477e73e074a81af006da0ef018305723f4068b01a3a)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x12bf6582bd2bc13d6caedfac2e9486010fa419f81abc069801a7c069881b6606d90029d49c1c5db74a044d11c82b419ae77c4770019f7065c58c41ab900ad934f307be15901aea062b19e81b74630066a807e52bb51954ae44d84d59e8a5fd00a64070402990141066d418b387ba60a043f21c2017b0068f41b7900a6433041aae06db98a93b93958e41a3a0698818b263856e071e98e95f54a41a201139cee945d902810c8510804034f9d3b53b94a802b07bc1302ad2c1dee2b2077b5350c12c684b43b00298c1410096300041a360cb870805481a817858e93b41a7b067a419b3066ac19a700feba504029941410094303041ab463d067e96b8183e6626b4062b1b941c706f64ff065b819f495ba62a041ab94f062006cad48400c19a000406cd40201c7e00806c94028700a6531040201cb6009071fc028a801bf400927f63b00827e5a900727f0096536040149f43fc0101ca200307990025d8dc101e8c21330ba003c83d03c49d01a9706db01af606b99ed02d01d6e069a98dde9962c3465075b17942075e01d744386d0a8ff5aec1aaa066919e80076d49cde843c43c1606bd41a41b6b0b3069a58d9e941abf55ecc1ae5075b4ad64e63b0518c1d6a181ca821781ac9ae818ae2819fc064910bc5c45069906899e11e8181afd1c1d4a982c1077e1ae001d50901005420304fd019a15a1 0x13270af1a107a5786b2067fdae18a765bacec167bd96ea4b0403facd41fea4309041ce706cc55d81a6b005f02a8182c07b17d32032262657462409ab419fa6276b33ec002845fc2985ecc845f82a41e85f15cd88c3fb1d601070e9ae434ea078d19d01a3a3fc06ee01eae526063c14a41dfac7eb96a04a900060a05e02981f45e4bf01ca66ef285070e258e8c2c1963a40b055b909d8c6810709c1c213f9267063ac1de906bec1df55e25a700182407e07a2f8074181ca26eb076c00194c0c1741af506c8c1b293f5065dc1dbb06ec41c25063a41aa706bc65928c2c106888342c532654a30b041af100f8cfe81ae46f8001b0bccbd4bc4bbc5c5ffc1b8c00a7607041f3200a7101041c396b1071fc1c7b6e400642120401d08481009642504021d094113262c067d450075210061d6e86c13f23f16ef081ae906dcc196b06fe41a7f1617ab0b04a64a1067b40166074071168070994f92c8fd12800065070071fcbc01af33ff07094fc12c4006806b2e62e806a0642ea6a968498491b64e3e67c1ba23c18ba40fa0412c06ae801d900811110819ef241af101fc81a0b901a4b98198188591f2e86a75c489864c74d38321d020174ba60a04488f901ab612966d3e206df8f41efc1a6c63a5f54f5669241a6800a62050418eb417620a041cac0c5410804321042013e9068b8f9c19aa407ec0062) (cond (Nat.blt j 28) 0x1732066d419ab075dc1d73081a7706e0630770706c3f43b52d01b4007cf02c56d090fc8748041e9c841fe3730066a41d7106006506d841f21ca8c2c14aa0074213047b9cc819d2f41af7543a94fc19840645105d48281652a30b0404ad4ac541720b052c000a96fa781e41aae06b801e01c3e5418141c1d6463e4576028c1d74075a9ca43d1a072c96dd2a990a8c2c106ce545d0828106bb83c401282214b60048d4b801ff53b007f95a801f857d00de47f16f001f6062ac01f5063a801f6064b401f573000de47d19ec00f24ac007cd4a401f163d007c51f401ef5ec003b5ad40372065b000f2065c401ea0f806b007a43dd7f801e87b60079d78001e67b7003965ee98a810038d5e000e10698000e00698c00bf069980365069a400e952a002e91a80360962a30b0400b707d006e01bb3006dc1be6002f81c75003906d96b8006195b980061919b00339272002d9bdc00b44be0018605a700cbdfc80060f8182d00183d63a00cb15a400b200da6350400af42b00cb82b8cb02d82946b116a2069a10a81be6068c84074801c3a6b24801d9080106cd4021d09014f61818fc5646ae06b900060d4290cace67f0c1f2063d07895ff9ab8ac01cfb0cb9658041976002a469c2c4288690ca4c67d0698d0941be1068b41eb752f4f3078f4806cc43063e54c81e230eb965804ab400798c18310a01a2 0x400c21c28c01101c830b5d5381b000c40eb975804011128183000631520198019006aa40153281a0010206a940102c0014f07100507698018c06ef40181db0008181c7f00706e006700142800102ac0101eb400674015d0040790030790020a3002dc201c9c2981abb101e81e418819a90c1d71075d41bbd00a6545052a01d990029020770669c1e01ac1e82d1c95407c06d669628717ec18818c1d970ae075fc1bb962a075d41aff7819800a30b37242d2b86081cbc733068b81d7e06261c07a56447406d4b500a0c1f02c92b457367230670a206ba42841c6707f941b63)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
