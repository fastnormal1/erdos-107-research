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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,false),(1709,false)],[(3038,false)],[(291,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11350764218040133085421804013107542180401300ba321804012e0c9321804012c0c8321804012a0c7321804012808732180401260c632180401240a63218040122096321804012008632180400fe07632180400fc0c532180400fa0b532180400f808532180400f607532180400f406532180400f20f30c432180400f00f109432180400ee0ef08432180400ec0ed07432180400ea0eb06432180400e80e905432180400b307653080400b1076520804007500fedb30402803f72c410030630054c011a00424010600324008a001a82f803b72d01001a003b72c410019803b6e941002dc0372e941002d40372e8c10018003b6e54100e00dca930407c03eea401002b803b7210101800edb850400c0372a0c100b10036a610100900000af04036a608100600ca98004011000ba984040000003f04d00ba9820406c03261c41001e803b7190100400edb6704000000cf0403b6d94100000023c100ba9640403402a5d94100c00b87630402802e1d84100800a87630401802a1d841004140261d94100000003c1000001f040261d8c100600c76540401001d94d010000000bc100765240404c0150c80100f0074214040340150850100c00a321004028018c8481008006321004018014c848100414010c850100000037c1000009f04010c84810000001fc10052103040000005f04000013c1 0x401aeeda650904026c1b0dcba30904026a1abecba2090402681acdcba2090401a6eda620904022322498762090401a2eda32090401fc98651090401fe98741090400a9985410904017aeda3109040236fea2109040234077fda2109040232174eda2109040230232cba210904022eed9210904022cfa9210904022aea92109040228a972109040226fe62109040224ed62109040222fa62109040220ea621090401feda621090401fca9621090401fa1b898621090401f8fe521090401f6fa521090401f4ea521090401f2a9521090401f0e6521090401eea6521090401ec96521090401ed0fedc880401660fed9880401251e90edc9880401690fdb9880401670fcb9880401660fea98804016413d0fda9880401bf0fedc780401bd0edc8780401bb0fedc680401b90fedc580401b70edc8580401381640ba98580401620ba97580401310ba875804013e0ba96580401730fc76580401710cb76580401a90fedc480401a70edc8480401281340ba98480401a30edc7480401210ba874804017f0edc64804017d0edc5480401610c765480400fc1280ba98380401260ba96380400f81240ba98280401390c765280400f10ba86180401350c7651804016d0edc418040131076541804012f076531804012d076521804013d0c8421804013b0b842180401390c742180401370874218040) (cond (Nat.blt j 3) 0x100de5485842c100af0c9bfb6e9a4100c93fb6e5a4100c8bfb6dda4100dccadf72e9da4100cbcbfbb6e5da4100cbbf721da4100cb0bebb6e1da4100ab8be3fb6e964100bdbfb6e564100a9ffb69964100d94aa772e9964100bc3b6e5964100a90bbbfb6e8e41009fffb698e4100cf4a8772e98e4100ba3b6e58e4100b9bb6e18e4100b93b6dd8e4100bcc5bb725d8e4100bcb721d8e4100afbfb6d4e41009bfb69d4e41008e0aebb6e50e41008e0ae3b6e10e41008e09a7b69d0e41008d8b9fe61d0e410021ea008d4b8cb9261d90e41008d4abfb6d50e41008ccb8261d50e41008c7b5950e41008bf71950e41008b6a5950e41008acad261950e41008e4a8ffb6e8a4100a87fb6d8a41008cbfb698a4100bc08d372e98a41009efb6e58a4100aabb65d8a4100aa3ea5d8a4100a9fb61d8a4100a97721d8a4100b908a372e94a410088bb6994a41009f261950a41009affb6cca41007f3fb68ca4100ae87fb72e8ca4100997b6e4ca41007eb72e4ca41007d3b69cca41003af725cca41007c3b698ca41007c37298ca41003977258ca41009a49aa61d8ca41007a3b694ca41002ff7254ca410099261d4ca41008fa6195064100a80787b2e8c641006fbb698c641006fc8a7fb6e8241006ebfb698241009e06f372e98241008d3b65d8241008cfb61d8241008c7721d8241009c06d372e94241 (cond (Nat.blt j 4) 0x4ef212e54e8100ef1d2e54e8100ee9d2d94e8100ee25d298ec100ee9d5298ec1011961d658ec100ec918e1d258ec100ed0bba15258ec100ec9d5258ec100eb10f61d254ec100ea0be2125d4e8100e98bda12594e81010936e7a8ac100ed768fa8ac1010836e798ac100ec768f98ac100aa325b68ac1010b21db64ac1011acebf2eb58ac100e9dd32a4a8100e95532a4a81010921dae8ac1004fe192e8ac100fc5d6ea4a81004ee5928cac100ff61d258ac100aa215258ac100fe61ce58ac100a9214e58ac100fd0fd61da4cac100fce1d64cac1009fa14e4cac100ab2125d4a8100aaa12594a81010965a8c86810108dd28c868100f9e1d24c6c100f961d6486c100f8e1d2486c100ef6192486c1009b2152486c1009ea1259468100eee1e590681009da125cc681009d21258c681009ca1254c681009c2125c8681009ba12588681009b21254868100f9ceb61e4c868100f94e9e1a4c868100f8c8da164c868100f85d64c868100efc98a124c868100ef5d24c868100eed51cc868100ee5518c868100df21dae82c100ee6486e82c100ede086e82c100ed5c86e82c100ecd886e82c100ec5486e82c100ebe486982c100eb5c86982c100ead486982c100ea5886942c10029590a8c2c100ad089210e582c10088a106582c1008821255028100dfd485d82c100d9905d9428100d90dec85d94281 0x1da6fe5b040572edbfa5b040570db9ea5b04056edb6ea5b04056cdb9e65b04056adb7e65b040568dbea95a0404fdcb9da5b0403f0c96da5b0405b54f9cbad65b0403ecc97d65b0404f5cbdb95a04052cc8da95a04052ac7da95a0403e4c9da65a04053987ba95a040524c8da94a040565879654a0404e3da7e63b0404ac3bac94da3b0404acc84da3b0404acc74da3b0404aac74d93b0404bdcb9d63b0404a4c84d63b0404a4c74d63b04047cc4db93a0404a074db93a0404ecc6da93a0404eac5da93a0404e8474c4da93a040472c4db83a040470c4db73a04046ec4d973a04046cc4d873a04046ac4da63a040468c4d963a040466c4d863a040464c4d763a040462c4db53a04046484db53a04043ec4d953a04043cc4d853a04043ac4d653a04043e874ca3b04043a84cb93a04043884c973a04043684cb63a04043674cb63a04043284c963a04043274c863a04042e84cb53a04042c84c953a04042c74c853a0404ba876ba3b040428974ba3b040426874ba3b040426864ba3b040426954ba3b040424854ba3b040422754ba3b040420654ba3b0404aa876b93b0403f8874b93b0403fa754b93b04047575ba93a04047365ba93a0404713f074ba93a04046f3f254ba93a0403ea84ba73a0403e884b973a0403e684ba63a0403e674ba63a0403e284b963a0403e084ba53a0403e074ba53a040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10cb864804df800770e50e36775680cb86580431d44201474001d08c07f832e1d20110d94007200cb8720513631fb0fdb84804006f4e85261634f0583f21d60100fc87404c22f2293ac5200fc754804af80254c9c15720b90fd3f24b61e15640fdb87804df81a032e10201ea9632907aa4c8241ea9542907aa594a41321546320a043f800634b64be2061c51ed0ca0fc8718046e0ad0fac04b44b636d0a557ced963290407cde4cb43f2e12011e20fcb8780403f2e1014b736ecb9642904eb0cfc1ac1dcd5723ea0fc874804781e3a91f0973a62b042e5d06015690f21f58ec103b58c824100d63250505cc828146c0b9410804a82529886810c84108043a001eb87b964a04cc805f8edbfa9b0405f6edbf98b0405ebedfa98a0405e9ecfa98a0405e7dbfa98a0405e55eedbea98a0405e35bc5a3cbda98a0405ba5a1cbda97a0405b8c8da97a04057cdbafe6b040637cbafe6b0405f4c87fe6b0405e0edbfa6b040631572cbaed6b0405bcdb9ed6b0405badb9ea6b04056ccb9ea6b0405b6db7ea6b0405e5d97ea6b0405e4d87ea6b040567cb9da6b040565cb7da6b0405bd438c97da6b0405bcc87da6b0405bac87d96b0405b887db96a04057453bcbda96a040572c8da96a040570b8da96a04056ec7da96a0405ae87cb96a04052b5ac87ca96a04057b5aa87ba96a0405e9cbafe5b040428 0x13e05b100ba86405bc5380029d80c14673e62e417884b921a04036e10810fed84804606854321d4a012b43723b25a10c85218042ef61798ac185b973a047f400f06bd3f200a963304aac1f4ed56990f8aa469761f996c16311ea621ee54e81014a4029884c100ea965053c559c00e953c5623fb3b70a754f950e8fb43ec3e4abd880a941dceec1e8600c8744041a465e346f84b972a04025cc8413603620b70cb9748042cc6ac2c402681260e847326a27a4330ad0ac5f50af0ae01afc38d4f0ec49fc1c4ed41d099ca84025d88c1245540321d5012a10c85418055b4cf951d886810a74fc002f89e81b09e002e1d4c162013fea6532904787ba65a0438c00ba2766c1a16ed4ccfb1931a232749621a04c4f627316f74ba62a057ec38254e98ac1fe65329049a04d800b552e56c1a90644c19d5a818802a58c4158fa03f6e1a0106a127417b81b00258c8c1963a52b054b90e10b3fa98ca4122623c0e65b13c3f6dd6012270c87548045921ee59681875b93b057bffa94ca41a965329044997f48f88e9d2e54a81953a20b044993cd1ff23f6da815a0865ba2b0432194e01002903e0032e1d815384fc3b53ab1f71e70fdb748050a509c02e5d0012fd2a10c87418041c803b953a07f5361735200cb841804f2f837007c00a93250432e1d601592bcad86ea96429054009864104218c8201) (cond (Nat.blt j 8) 0x14345e10875418042b8c95e005b1cac70747644387394bb6893ba0ef2ee46e6a14660703320710065213050c56f85e7b594ca411f42f653a621a04f087521804d00753210544f200599c9434b506e73e43273350ed03a4ba1ce98868142b5fc23952c0d19c1dcc858901f8398c13613334072316442a5fb23852b932a60b0402a4c8c146467772f43c0663280670742fe62107a16800a960304fe41a5ce50b56d05bd2c15e95e04b9900e632504cb88a07a920e31312e22ec0043100047edcc6982c1531a60b0462821d4c601c87d65b042f0321cc601128873a62b04072543a06a2f63fe5ab085320805054c8281c85da3b041d803fa5a77214a300a962304cedd4e98ac10c85318072369d68101bb84bcfd56890c59904f55a03f07dd8a9bf10a532f55019c4d559950612ed5977273fb5a45e64f6611f861330f96600f72293365f996c137a33e3be3ec00a73250616e9ca8137c85ba73a059259b06ec8d41d406e912a5a16f742c70ba0d63f42438bc0f13856300d6525046ccbf4fbc1844bd5813c17807f42b4edcb942dd17213f557e4786ed2c0372e4411f493ba72a064ee94a813b63b80c9721804dd765f98ac1d95e62b047f48b420762bd1b966606d00b88e8032e5d601973ba2b0406be0ff6ec42144af4021504816333f800a965304b8c0194c9c100e652504adc2a4fb432e15201 (cond (Nat.blt j 9) 0x52ad0c522334350cb851804fa1be401d8c8014e74e93210c87108056bd584ef0e0fc12f0c875180432144201438432517620a043e99996c8029880c185ba74a0616e9928185b964a065c68c2c11f05ab3ea46a0cb971804325d0601517420a065d2e8ac1006bcb4210cb871804888bc94ce5968cac15a04b94274ec3b90f36b4652a30b059528cac1265c8d654a044ac5ed05d4828100400a6325042e9886017b501d906942b5dc95b13d129d1ac6cddf42ddae97e11c4d84e3ff12832721cca982c152f09b9ccf9706f505d49b16171556f4066e1a376231ab860097323040325cd010a977946d3fb12432352c009832105ab5db51e8290d991997cc6b93bceb9700c8534048ac1c0d8c1b8017e1cfe0485dad1e0288d912802c0ce91917c46b1595abc43ac54021d4d812270633290b60fe532a60b045b45a806ac10fd5da11f42b4cdd1857b9ac06a53a9af8cd4238fe43b859459c5a01996d0b16c30d005e9ce4289dc919833f40fd2fc4600b21a076747c0ac3386af4b02364aa13f98c82411059cfdc501cdc5e10f98bc9b1d951e82a8cd8281dc119139c1994fd654f983ecbe8d1854ae5234a80ba7418042e9d52011643f4085410804017443a62b2684d3e5d851d8298cc04894ed2241d4c8201875ba3b05384180f3e05e515d087410804589d2988681c8da74a04073b4700a032c 0x1251b51c5d218868100754120402a4c54100a9211059919892c58f1ab9bd81a721b68ac1637065061865ea2b05ac003b61981226015a08b41ac181da1fcdd80bf43b16c8dc46c95b06c5dc862770c19d60694ad5de6ae865ba3b0431b563d46a01fc5cf8bec1a5db834ab0f66f0349e7b7ea5a816ab008a5d903a16b8db46b95a1cc1bf84156a018291b42773736aa216b006b32285620666dd8dfb9cecbe039d6b4db06b559c6d81edd85daddb5034026194412e11b24a73710c754180435d506010609445a86226a667a1b1f659681468ed9642904073b73d4170c8641805a89058c82815e3fa93209064cae82c11f275db93a04076156121bc5b8439d7fd7e4a44d67d00d8651047cc3b615201007e5cd1efdcb0ba42e15f8cf45f94e069dcc81d504201511e31f5952812b167800d965307ea594e4157800ed964047b321b68ec1fed93290403b619010c865480619764ec1007b94a5ca5ed1c84af82b55cccc85f018216e7fed6529054b99b9989b89ac8a9f1db68ec123ac76d93b07b6594a4100da325057980364c9415f30b35f707641080508e592886c10c74108071f6592810078d3f9fd9af1c990f50d5623711bf854ef327524ed652090559c01d95001544d09ecfb43e85886c9900781c43a1633666eb12f56f37e37a2202221201330601217d0f801bf6d0e4588d9584336ae7b7)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x100fd61d28c6c166b00aac18b40770e97e87ec062f818b6061458c1e06276273272c7201e32a74002a484c16bd6b96b77270e36b1c85d93b046dca23700db872052a83fb61e01141d361ba8ac13a8863ba2b048c31f6e1a817695eb01b99b900218c941d8ea96a04e8c02a00fc7e17e312f0c021d50811f21a62e1758b8027e0fa4782f2062a5eedefc781afc0258c9414a11a46ca62c1ee2b92b517c30027c0f80687b90ba0629d200a932105880e49bc1c898c1ef1ef818ae4b74bb2291a212a643d18a8af47b86ed51d8c681754921b0469c32150201725186e802588441009621305abdacc0258c54185b962a051a0aa0ab05cc301ba1be97991b71765ce8167f669973a21b058c6882c1547310a04026e0ea7af7b167f4aa4ae1fc1752e20fd33ea58ca4100fa965043957eda9cab86fd0b06b9be578401ef46333d72e009a8398187d7ab5bfb58ca41c85d63b045d96c58adefc18730a67a57ab26426023c07800db86204183b531293ac02e4c8414a24a65e71f40ed8748045b01b21d76cec143e85ba63a0616e98a8185db72a057c13a4a8c321c86011b31a267b4ea26c87db62a0406b513700b932505532e4a81c5db93a05bf8023a5fd0618c0321d00142f74cb82a051d12f99a52f1d320868122bc8db92a0402350737fb061a1cb818647707683250f41b95ba3791e31ba574 0x4bfcdcc5c95c4183c2a463e060982d4295a90da4a064c9fe018647bc7a043b6e2668104e44a03130203d0aa14f5cc168cbcd976e4a8100bf5ae95f4aa01e40061e8bf1df5994d99ee50e0183f1c03b6994133d27936f2a063a0cb7548051d05b55b1eac27ef0f26610762a501af0183e1e4243ec3f03b5952012ec65db93a0406312f61340e258706399e9cda8d80cf8be09ec32dd06016344732790cd8dec9dd90b50c5ae18f83b18cae82c107072527d27f53263b12e7e91bf018b818f37b800c7644043b65950424112d00bc100bc061212b90f8888aa5467f2ee33227143827562f11dc71f6e168100c7544043a44a86e407a84ab0a178026150414382e42e0583f21b6e568163000865420402e9165624242d4182a060b87c029d9e0cac9a92941f4d1c6d048c4945632fed653904b80af124c3e18b7236e5a8100d8653043dc027e76276673a3af2a6d63ea2b04485bac3fc00777b8224628c8d965a04c2a3737004f4b842b5ff818225c2bd880998cd421f307f47f1e800b802b914305ff76f26551ed4cd189589c9ac18b467566f2fe32200cb754047fc32d506011ff5fb47c42c277072a96320904036e140173922d19d8c3fb616012f5c5d874a071761ce810c5410804501880aae58ee8ac10db96580403282a2417630a061cee8ac1963a20b05a98012c00ba634058d00298c8c1) (cond (Nat.blt j 13) 0x100b962105ea8adc036e7e166c7f12fe4b2062a5addcc5d63ba21a057ddde0ad54f4036c1e8063a867bf00feda504182400cb842053c19a1fb4be92b818a52bb4f437c66a3aa47e062b47e5fcc032e14814b76b21f51fd5290db9758052b89a46dccd80367065e818600629818aa072064c5818183c6ae6ac2f211ac19959d558c18704b90db541805ba5fc8db65a05394a9948d50628069d2a4ba9a905b8580584196516401ee4184800d9652040063819f41b403b699c1489e1ef818a434684182625f89ed83fb586010fed648071ffb5a8100ed965040365848100d964204bc15bf1d768ec15247377612251751740018b7062ed9d0ce4187e0640648c0372d8c11032d952014b374de45dcaa81808065a81830061e9be98d47986a8b956a4fc458e596e8ec178ca81c05c191675ba12b5742bf0018b333518181b377063fc1872061e16d59e8298183e4a73926f867e6b83f5153cd3c53bc032150012e22a77f752ec5db63a049d402d8c9415bc003941ec0062b8cc19adb063e163722ae7e500eb7650418f9061b1f80e8c688ad003ae1c015a066d060d43902d1acd037c064b9fcc3b1d92016c4a0031d50815ac47ef96542905952486c100ec876042f1fb1af8036d948100fa96604c87175d8e8100c7634043fb59601ed7fa6b043fb15201060c5b94bdb17b5ce8173db92a05690063a (cond (Nat.blt j 14) 0x55a61ee58e81075063bc187729ab9088f8bfb659641fed962907ea5cca410b965480459d2d197f71281a97f65b04365d4a01c8d975a059d0b9003b55713635732bc061f862a508ca51ac500321d4e012e0537621a059c1fccb804fc03b156d33f061e83101926673145c8600ec14e819c186956c33e061e5180bc0c93ea594a41fa96509041923670fa95209045ba1ee54a8100192b3ab4c3f018b472e00dca3305bccbe4a0b74108048e479435d0420152656a4b800a93270654ee8ac1060a455e62ad853ba2b0539d0d7236e5681fa9532904ddc07656267b316637647000e8490f2062a9c91d906065c418323f53f33a332f326060916f5b81cf11858942a05a0183e3ef06684186e7f20c75218055f9ec4dd3b7ea5e8175db92a043b5d4e0101fcdb9439c3b418a56ff06c1306e1370061849d71f6e5a813eb060e1ff85890ec00819a100de418bc4c192b7fc7ec3293eb6e26774bd228062d03b61d601084b038cdb0ef803771f3111060c1fa8e4fd6773b74ab6757fa3274bf6e0062e9484eccc2622762270c97548045975ba3b04ac401f037439f9d9c9fdcc912e018af06499ff4c4e217b060b4b4fa737062d7e98c82410a037f1003721ee063c0c7e520182b253e19c1fd4c892d818ad2e34fc3a44ac06491feca4e0179061dc7ac18af062cdd258c6815ed13412176d8e816bb37c 0x529c042c0628caa02d17a0f4241e806b0db963804c91dd0ee5895fb9ab57a4cc9bfc70cb95380570649418e33fb6741533707803e995415ef965ba2b06596e82c106481ba4186e1e83c04262a20657e95e23b46a80624687736fe4818d9d98d9b900061f02b5094a84190bf9db9784ecd7fdfa1a9d78ccb02857009532305ef40254c94107e5c032e55814e1f6e56815036c1f818ba0b853353b53f5a793ba62a056060ed76195f0060a4033f20bbc03fe0a675d9d6e8eb17e1f85a816f0c941e818e76f21b3203721d2013363ee08d07a07b2ed4b31802780a41b1066b002ea54011803ea55416640cd80e5e006c06d063cdaf018611bb87ba52a0402740663253380676b6060ccc986dc03f707f273063806b019a759ee96cce959e45fb95329043063c418af3e7490e1d8dbba56e98a8149995895acc03f427007c6e80ab53452e57a5a06f47ab4a847c216e803f307b26f062f06a1273c5b12fa06f0db95280436e54e010db9548051f802594c0106d549631a07e994ca411d1f418a60a452b52757353ba62a07e98c424106098214c4201549621a054ee886815b87f1001bcf9c98c67aa5a33756697305a52ee0630dc853807236e5e8142797ba65a05cc4025d48811a26a12f1001a818a93e200986310432e18e01066d1aa9ca55f0db96e9e8d9895f8b9dc065b1ad9aa0ed0036e5dc1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x418ed4394381e906684192f56c0f2063e47bc18a706294187f66a1e33ba0c762180401d884810fc3e90075402048d93c54ae1f6596810e9062fea59502413ea065b168619764ac1d65ea2b04a8b23fb5a8100f1e05b7081a231e91e8011b83d8e1f21bf5b63f3060a5eb49dc93753bd065dc19255620e8087945061ed5e83a807a83418ee2a76a96ab2a917cc7d864a052e803b619411a7003c98b01a06ec197328192153e0e4062fc18eb1e1061e4187d2a30639f63aa568152d061c018b42a5d85ea2b05d21486810019b70ee1b7065bc18fd53a0e037e062ec18e70085435056cda9418761bc061d01878461061ca14f64ac1063845d86a8186b0c75318047854e1886811bd5641661be0649c6fc04611b208bb49a97fde80384f98bc56a40066bc1927062dc18bf067891803a06c419697e34fe7347a90b60096435041fd7f57ec0325900107f3652ee063fc1a320ba72807d337501850d89947e9300fda63051a51f4498a47f063d83d15dd5c55cd7a40372584133b7f3ed9fa6b0436dd52010e54e2753ba2b057fc92836d9460197db65a04bf00194c4410ed9748043a004340bc77d3e262e60db4192f42508367e3240af0b100abdfd9ad5bc46360379002e9dedfd4192b2d7e194ee8ac187db65a043b01f8cf81fe176d8a816b901c89fc4187d6ba66021bc07bd687db52a041874 (cond (Nat.blt j 17) 0x15e4066b546aa6f6346064cdea10abb65842413673f0436754961b0419f37a0007521304196e062a818f65bb00973250404bf33b1676a5063b19ed1b5cbc6425575875ba2b050c908c03aa554113e4ef064eb1f6e56810638c4df657a8ac15e5012e8cd99d91a018e76b4063959e0f8419a342d3fa3fc3e8063ec9e499c03698941063d93d53c4ee16cc0160334063942a002e995811336b1102e94860100ea5250418bc064c8fb0fe8fed0a0fd4fdcf8cfa89d003300648c18fd3fa83ba52a04cdc19e000c873404032d2e8ed965090765ba96c1066a1dc418f82700b787ba62a04187d524762063cdbf365b94ac101f9d2b04d0186106c0658d6c1680192d064ccb988c11b0fe5e43a5204653fc063b47c019290609cff4c4e600d87420569c7c8035d91c1147cc5b10804062dc18b11f56a41f93ec5001cc808112f5253fc0d87208043f54f8ff018f33ff066856d9800c8c4bd3ecfdc182287ba53a04183d060e4183b28b848b4c3f93ec53c654a21b04325952013fb065eea54c424128edc187a5291ee0cb96480404a11294d0bd3d4fc5ff10e818fe0614613ba4727730c874080519c18f54611f1060d4eb07983fb61a011f93aa00db852058a97b0fd0ca873a81a58e886c184ba21a0488c1d8c4201061c8fb94c6882c11c19713f10018a6062807919852fc01204ec431063d47f018b9 0x400c1a370041800c9f400818e0006c81a650065323041b2b014a019ef0e8066fc197d065ed1801aa107d1686e66e462816942f3b44b606bf1e2d1853e5dc01e1bb893a143e105d91ed1a1ba11a8ac419b5061edc88ad988818ff00c753104adcae031cc420101494e846b5db418e66eb6e14b36bf46b5bb479653a21b06552886c153f075310805db032e552012b217c063d80065fcdf1fc819b76a62be117f802994d4142a5fb0e346542b061d848418ea013f8de869818eb061dd58148818ad6a487ba63a0419fa4a0068b8e067d9db4cd0187a6e34633b615394ab418aa064f018f60873108050f94c5882c11a63e0a9753290404f93751a167f47c7734202b753b061c97b5cfd7cfb65d4a416bc75ba63a0450d0b4192e12ca93e62b04fd17f15e98811800371370164063b84b0c5d88281013f4e0fc854807236dd68100db0029484c17ad973a52b05bf97a0f84193b0ba65280418be5657af064c9ce765f94ac10019b24eb3671730ab06688181a9d1e5ef57844ac4b01abf6a93773f25eb42306990193e06580196c23c067d018f8063d859cc8d6ac19e64bc2018b852d4efc87da3b052067ecd960ee98a8173ba62a052c019f55e0c8d973a04da76dff9ac1576063f50c0f8d7c1cc8f91ea1cd9706c85e91ca3f99442416f53b8005b1390d81a88fac18f11606a04727b65ba)) (cond (Nat.blt j 19) 0x43b5d88aea6310904206ab15a4ffd84e1001b95e88881ac1a314f8068bd6c19c819ef5b26744fb060e8967a0eb76052877479a2e947b73b962a051819d56d56cd1e403fb6101738753962b043fa1d2014e9561fa99681a6531090400693ef1fb06706e901841890e92e4b890561015c818c1a41a01994817993cdf2b60602bf439007e55c418819419f206df81976633069c01a28478065f87b59f4197c73372d065c8021d5041874da2b04ba42068816f49f407c1947d949c19eb126065d43b258fa8ac10699363a596814e3015ac1891c819f03e4067b9285a062a8306980ce52b018ae4ec00c865605c996d0aa000601f106ae8f955a5a06490f891fc19ea063e019ec3c3cd6dcc3b20658079450065435043912bb236996814f5437723006531305300f847b590648019ba34e192f018a994c82415fe0d965480401d4c4814e3ed96209050a14bdd9c04558145c19b5067dc1a377260be7224ee4e10a306080ee02c6a594824163f068e12bc1c4048ee879905d88281352f856ff5f71a54e886c14b3068cc048edc78d4ecf066f01b3f064d8018c80c12819ff0ba65480569c02a595c1112bd7c93992e5cc905d4c281064b994e882c1014d4624b066a819ec068b1bec2ccdb1bdd8d538d2daa58c42412a1007631204fe80061b464a5472372473541620b051cc192c00406d94010c4081 (cond (Nat.blt j 20) 0x4011a3a3004069bc00c1a7e00206dd8015d625004622006269065e00182dc19710050b6065b8014b0b2841ba0b0400c7768002437761016e82b9440827153d069cc18745fc47a065fc00c1b3b00dcb7304014b0628401018aa003063f8008197700d0aa5b3185290bc8ec29c1a6a068a01a2657306680192c5f55b777106589ce42dd4d81ae40087412052d418720763819a3066ad0f53e15e9285061d42816ab775ed9750904010187b0050a36f600406dfc0101ba20055fd0045aa53a00306c98032a1c810108c1ed69d494472f2b3066a0186753559d952b82068f819fc0a86a776d0f8016981e9088372c52952472e2b20669d57644a95340619819691e5060a05f1505d82c117f4f876b4eb0a7001dc1e16908b01d41a27201967063b41927664069fc25325254d7e1df818647621e34ab17a22017e76a174486e8ce56c15f0980eacd811d05c85cc00775a322b074061dc18ec065981a2652176506690abdcc464aa1ff151cdb97e94c4241531ba0b04031d04815fa069cda980227063a07e98bc7f07f55cc007307257e0756e6523062f418b657473a0639dbb019a1069ccde418e52b0529068ecbe9ae97a09b818e3001a3807107257d224067f822b273b6eb06680c6e5522062f0de0abd8bd5ed4e0007357c06d0702243f8067c41a33064ad28d2066a47e0c52a4fd060f0b67c 0x1003081a43a8e9c00c1808c4009f5e500a0e7310144278707618d8cedca99e1ed824744b506c846e13c4bdcaa5ec006c1a50249ddd1bf87ca65a046fc8897e80482f9a6c506c06d6676f5002274609a00197aca8c01896fe006303b610601)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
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
