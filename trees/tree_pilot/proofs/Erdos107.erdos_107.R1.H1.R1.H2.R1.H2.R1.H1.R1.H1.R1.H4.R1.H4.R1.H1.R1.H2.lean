import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f829484201004f025484201004e821484201004e01d484201004d829084201004d025084201004c821084201004c01d084201004b815084201004b02cc84201004a828c84201004a024c842010049820c84201004901cc842010048814c8420100800edba50401803b6e8c100300edc910400fc000009f0403b6e541002b003b2e541003dc036ea581003d4036ea50100298032ea4410029c032a608100294032a60010028c02ea6101002a803261d41002a003261cc10029802a61c4100900dba640401c036e984100900cba610402c037259410140bd00db965040482ec036e58c101006c00cb9650400cb0023c0301a0032e58c100a00ba9670402002ea588100500ba862040400326184100e000006f0402e6184100d00c97610402c02a5d8c100900a97610402002a1d8c100600a876104011d0098765040000000f05a00987630403c02a614810160098757040500261d541012009875304007100db947040000008f04032e51c10000000fc100a9842040200261d1c10060098743040100261cd4100000007c1009873304006100b54340407c02950c8101d00954300406c02150d0101900754340405c01d50c8101500754300404c01950c010110054322040300188400100a00521040402001484001006004210204010010840010000002fc1003210404000000df04000033c1 0x11a1edb431904012becb4319040129cba4319040127ec94319040125ea94319040123ca94319040121ea743190400fffe643190400fdec643190400fbea64319040226e9872190404bb71886410069c5a7b6d886410028399508641007fa61cc86410058fb6e982410031e000976030401b023913fedb960904013b719024100000017c1edc6109040176138edb610904006fe6541090401e40fea9880401e20fda9880401e00eca9880401be0dca9880401bc0ba98580401ba0ba98480401b80ca98380401b60ba98380401b40a985380401fd0db54380401fb0da54380401f90ba54380401f70b954380401f50a954380401f30d854380401f10b854380401ef0a854380401ed0d754380401eb0b754380401e90a754380401e709754380401e508754380401e3681d950e01005d82ea60a01005d02a614a01005c82a60ca0101207653280401b90b543280401b70a543280401b508543280401b307543280401b10a543080401af08543080401ad0754308040000002f041d948201006a0150c82010180db3108040582e0c42010140a83108040482dcc42010100a731080403821cc420100c0963108040282d4c42010080a5310804018214c4201004075310804000000af045bc150c4201005a82e084201005a02a0842010059829c842010059021c842010058825884201005802d484201) (cond (Nat.blt j 3) 0x1ecb876904032beda8769040329dba8769040327cba876904032533efe9876904032333c2a2ed9876904032133aec987690402ff33832ccb9876904027dedba95904027bedba859040279edba759040277edba84904013cedc974904013aedca649040271edba64904014bb0026190c10032ec00976430402bc36526bedb9649040269edba54904012eedc954904033f265edb95490402f0ecb9549040128edc854904023fedb854904023dedb7549040174fec6549040172120edc6549040170275237edb654904016efea654904016ceda65490400cab8026194c1005a0a80af32e595241008b7b6ea0e41008afb6e9ce410020a50041aa0032a600976330402762ff225edb96390402fd223edb9539040221edba729040082dc0186d40149e8026188c100327a009762304026a2f31f9edb96290401f7edba5290402ef1f5edb95290402ace9875290400b8edc6429040128ec65429040126ea654290400b2edca3290401e9edba3290400aeedca6190401e5edba61904014980026184c100326000976130402302b91bfedb96190400a4edc65190401bbedba4190400a0edc94190402b11b7edb941904007cedc64190401f11b3edb64190400eafe654190400e8ec654190400e6ea65419040072edc93190402a31a9edb931904006eedc63190401e31a5edb6319040230cb9531904012d 0x40175329641a0401fb532861b04016d538641a04016b328641a0401f7532761b0401f5432761b040167537641a040165527641a040163327641a04026f54a960a04026d41a960a04033652a310a04047f53a210a04047d43a210a04026543c875960b04026343a872960b040261852960b04023f752960b04023d742960b04023b832960b040239532960b040237432960b04023542c871960b040233841960b040231741960b04022f541960b040121759640a0401ab422879610a0401a9859610a0401a7759610a0401a5549610a0401a3839610a0401a1739610a04017f539610a04017d439610a04017b729610a040179529610a040177429610a040175329610a0403ea879410a0402bc759310a0402ba529310a040423759210a040421739210a0403ff539210a040163328610a0403fb438210a0401e1532760b04013f537610a04013d437610a04013b527610a040139327610a0402a4527310a0403ed537210a0403eb437210a0403e9527210a0403603e92effedb96904033e37afecb96904033c3781b2edcb9690401b0edca9690402e7edba9690402e5edba8690401aaedca7690402e1edba76904033efec976904033c1a4edc976904033a3b52bbedb9769040338fea9769040336eda9769040334eca9769040333fec8769040331178edc876904032f2afedb876904032d)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1008e60ee5ca8100aee8ed94a8100bde1ea58a8100bd616a58a8100bce12a58a8100bc552a58a8100bbe0ea58a8100bb5cea58a8100bad4ea58a8100b95cea18a8100b8d4ea18a8100b8d4e9d8a8100b8d5d21d658ac100b855ca1d258ac100afe15258ac100af5d5258ac100aed5b21ce58ac100ae614e58ac100addd4e58ac10098d59a1e590a810098616590a81008fdd6590a81008f60e590a81008edce590a81008e54e590a81009f5d658ca81014e21e54ca81008bd4e190a81008bd4dd90a81014ca61f186c10108ed0f186c10108690f186c100ffe50f186c100ff650e986c100fedd0e986c100fe50ea1c68100ab612a5868100aadd2a5868100aa552a5868100a9e0ea5868100a95cea5868100a8d4ea5868100a84fad0ea58681009fdcaa58681009f54aa58681009eccaa58681009d54ea18681009d54e9d8681009d53b21d6586c1009cd3aa1d2586c1009c6152586c1009bdd52586c1009b53921ce586c1009ae14e586c1009a5d4e586c10099cec610e586c100994ebdd0e586c10098d2ea1ca586c10098614a586c1008fdd4a586c1008f610a586c1008edd0a586c1008e550a586c1008de0ca586c1008d5cca586c1008cd4ca586c1008c50ca586c1006fdce594681006860e590681005fdce590681005f54e590681005ee0a590681005e5ca590681005dd4a590681 0x4066cdc7fe6b0406a5a87fe6b04027abf71a81019cae7f71a81019fe1ff71a81019b9bdd7f76e7b1ac1019b1bd57ef6e7a9ac1019e6a1f71ac1019a1bc6e7729a81019d6e1f29ac1017cf6eb996c1012e3727996c101ba57bf6e7996c1019eb2e7996c1012cb723996c1017a76e3996c10179f6df996c1017976fb296810178f6faa5681017876fa6168100bd69f72d68100ceeeb66168101ad6e7719681019ca61f196c101992e72a56810198ae729968100df6a1ed96c100bdea2e5d68100e861ea59681011d372b992c1016af6eb992c1011c3727992c101a8569f6e7992c1016976e3992c10168f6df992c1018ea61f992c1015ff6d7992c100acea372d28100ac61f72d281019cee7719281018c261f192c1012ba997192c101882e729928100adea2e5d28100ad696e5d28100ace16e5d28100ac5d6e5d28100bfe1ea5928100bf616a5928100bedd6a5928100be57f21d6592c1015876fa54e81017e261f18ec100cd6a1ed8ec100ccea16d8ec1009fea2e5ce81009f696e5ce81009ee16e5ce8100cbe1ea58e8100cb616a58e8100cad7a21d658ec100b8d79a1e590e8100b8616590e8100afdd6590e81018897821e550e8100c9ea16d8ac100c96a4ed8ac100c8ea0ed8ac100c869ced8ac100bfe14ed8ac100bf5d4ed8ac1008fe96e5ca81008f616e5ca81008ee8ee5ca81) (cond (Nat.blt j 7) 0x1122679623985e64b04afc86b26aa1fd243ee9ce0147c6803f146d69ba41e50ec180ffcfdcb4615e83f507d0694354654af6b44965be1f3280150c8011fc0ba53080560fda538056da5e64b0509d1df990c86416ab6a32244acf214a815693e10087530041a56c538ba6148641674011902a190e016a8289ed8d5db2d7260e81b5c974a06d72612812ba2ac2aa0610670a84328044b7990c824100f84a6b906942b40fbd94250fdcb58052810c8fa906285bd2a01680657c42b82f4b5c973a042e94ca0162c27400ef464a763a2a755ad419509cc42134f9c3f72ce0167d6731eab3c872a043ee94e013f4bafdc8a0403b84003f72d010fdba58043f6e9e010fdba8804fe0400fdc94043f7262011c047e6b73bf531463ba5c62b06e9f196c16345ac1370a8752806eb25d68127b00eb0fd11e51bc3f6616010fd9838043f72ea013ed241cd4a53b50ee60f18ac1ba8c63b0661718ec1ba8c65b042dc2a0c82010a85328042a1d4e0136c00ec41bc3ee5ce010fb97480499c2a1d0e011b00f26314f8ec64219044ec78c2a1cca0101cff6ffb26810198f6ebb26c101ced9876fb2a681018ff6eba62c1018f76fb2a281018ef6fb2628101ba58e76faa6281018df6ebb1ec1018d76fb29e81018cf6fb25e81018c76faa5e8100d96a372de81019cf727f9ac1019f1c976e7f9ac1019b7723f9ac1 (cond (Nat.blt j 8) 0x14c1dc1e0c07518ce42e14c2010b85328051acea7aa5c864172bb3c972a0406e46e02322ac7f70b47330aeb5ca94a07aa5cc641a97e64b0578518c2902e148201859432a0402a833042833a72d6ba5ac6efb5ca93a06d724ca81ea932190404687725350b172b0710b2621251f3b698864107439ca1c99c909fcf4a749a26b853a62b051a9ae0190ca860b87538043e1d4e014a01300fdb8380578ee0f18ac101185dac4bd7e82a9c911d486fe06e72027925284c2654652c036a59c14f883a652a05bd81a02909bdbabb194864106aa87c65b042e1cc2016cff90f9fb3ca92a04043a0a306777077f4645f36fd46e06321780cc82ea1ce0100a9732042ea5ce0147706643b0fda83806ebf726812bb463677b8c973a04043307c06076977843d5ec6f6467702a5cca010ba73280556320ba8758051c03f6a12010fda85805e9cbd07678619330eda731904ad6e32a5e810f80fda758050b55869d7192c10fdca780404280f60716eb43c441a4021d0d811e51bf0087546056810aaa17192c1b87c64b042ea5d6010fdca88042e1d42010b8752804bb9088f81a8ed72a4a81eda92190403fd0eb0fdcb78046e0691eb58bcbe04008743404aec6e59855d50b7c943a045b84f01a403f90fdcb88059882e1cca010f8732804bd2e1f196c10e152300fd11c1d65190fe82817ace5044e8476 0x5ed97b1a953e3fa9842411774694b30db850805bee16e99281013886c84b03ac4ade941ec1a41a8600eca93059e05cded55dc6a41903f6e1e0112fb8ca65a055c43ac2d13b54ddb801925d6992c1012f54f4499e801d81901943f819949c4b13ad00a9643804a1c22641f851bbc4fc183e0f10a4226168012ed5f8e12477e07406206306452512a7e15ff0e41256bc261153dee1f18ec100dba8505c0a1b8ca75a05fed38004b729ae08f43e0481de81c1e7c1814844993945081ccc3eb2390c2a0037e3ec0f26e3012d449138c3f84b43d95cd4a53e52ec5843d43b802e9d501012cd68060fc77606c69b713f4489ee58cc4ac2f03e03f5dd1dc9dc1db1da8aecbac1c8add6cc1c4032a0c014ee0fdc838053ac3dcdecab41e54844f5aa14ec39c306dbac875a0529838807ff2bf0e773a012b92f83dddc419d55974f80fd7b45600b70b30f34b24b06734018202be26a2360ba739060fdaa42e5d0e010b8743806df2a56813652bdea9521905cf4307409d8492d8b869000ad3a101aeea5f996c1658ac637d0bc2650b100b873404c9d506810b83208058e4c9d0428101cfdce60e550a81b3c952a05490047f6064a10e87621c84e90ee4ad0a80e96a0152ec1d03f6e1601ea9754906e325d681011ec3911fd8e9400fdca4051f1cf403b7284100eca970538839d2982e42f402e1d501)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x68ee1ca8142b015c02d018ef48413e56426e36872d0dca538069725d281018848ad5b41f02c4e6b700b97420418ba061ec183a072077601a002e9d1816fc6fa3b74210702dcc035771ed07456d0694717fc37506a1371e95716f856385ca74a041b07f01b5ac81b80569539535227741d1be8ffdbe01829061e1e0bc00db8520436e14e01b8ca74a043fb6160136f53d7f66f246b56b0d84328042e90ca016f63b292813a86c05f556153152d1ff06c06085fd159418af0a5007643004c3ac065062fcf061bc025d514100b975405bf5aa0ab802e1d5812ab56976473e720525463972a61b05fa4c80c91ed4e0ea00db832042c01d03fb60e015326e7560a95c64b0510da9528051534952c61b0763b25681007d5ca14d54947cc181fd5fa01864062d1a840299514162a79aec03aa5d4167900a7545057340369d94112e369d68179cddcc53e10d82b5ef4be0372e0e010bd0613c61c8007b94b93f87b196bf3e47ee67a6f30dcb8580470db8438041fee32992812c032984c1dbfecaa07fb1842410079479d49d649f9deebb698424167241adcef1ad5fd0c00ba875059bee36992810b84328050a5ed0cb42ea14e010ee1a0eca610906172992810dc8538046c773faa281666a85e64b0404fc1dab4ec9aac02ea5c4146f4b97220b843080616e9d28100b8744045524013dc6dc02ea5cc1 0x465f41c8017ad6dcaa5aa0187412f065a82b42b8900b985004ba0cd9fbd6c929077a57a1061ec1e81d8036e8c81062d588c3fb68e0123efec6219057be14f18ac1daec85a040244dc1d17c006775e30f2061d049c19620770650659001d94c013ec06090f0ff14aa899bf994c641ec75329049d2eb71d681019c89f16f96b97d8488b32a7e35a6478064f41c81803ec186f3e80619c186b07f7280a01cba1e94cb01981e08f97a802ea1c4106d06c0fdba38047f08809b0037261815b77230bddbfec8a07217992c1016e16a09d83f0c91ef56815d81b0193707a0dcba88047d036ea0e011fa83a972a04c348ac2b805b45a463e2720f8064cc1d81dddcc026151c146906190ef4186006754c8ddc0372e960161ee5de5ddddd402a1500156f57900a86540402ea1541073063916ec29101ec0dba75805800dba5407b2e9da4153a972a05d904ec97219065cb186c10a21ff016a09995d03b159ae325d2811b3bac974a043fb2e201d8ecb5a0436e90e0107c06a4b983dba2a06e8b186c1018d16815c039018ff2f00645ac51d6a5d28106116d0605731f737300ba832041c04b03cc2dc8b95e95d9b981d8372a0e01ca8e64b04057b62f2390aa3c2fdc6e585a974a06617192c107800a85320436e94e011f3badc98a045d0891af805755650b90638e96e1d281bac985a05de0372e8e0153a) (cond (Nat.blt j 12) 0x10668aa1718ec100c98550418a625daaeb190e813a7975c64b0421d0ca010b9753805590708532080654f186c1432610b05ef40532641b054bc2e54ca0101bb0376d3b52ac2ae37d56573f0034ee0034ef002066880635061ed895884bcd31c5e484e50e9594ec1863060d81834502f0e84291227000dba5205c0feda580599caa17d4466d2a912c47547b4a1daec94a043690ca01018801876630174454d8183e0b974180401d0c4414be060b4de81f4388182f0b52d66622a35f04f637823c4e4066b42c0284010c8441bac984a04372612010dba42804192062842a871a05ea6eb25ce81570ba7c61b0436e8ca0132a710a0406245f4168154a8182337007300b9744042e50ca01066843902d87c17d89e91f9d88382eb72528107c5ff018817c04bc590197f0b40a20e20ca9758047b418b0062a1d29ef065f32776f13f752d63900ba53004d0dcb538057ec2b88a772bfa6c10db5408058c4bd405ea2b86b7069064d81b42908d436ea160162d53a872a052c81865ba7c62b05d9d1063b49b46631017d97997884e819750b80b950d0ea061fc18a70ab0dcb74804bccd85fe9ec16cd6f52bd22c032e1c4162062200db85405eb083b9198b41a83726160106c1fe063a039f6bb2d6817715a92ae0b186c1a3db82a0402ac2640ec97580439819405bc5b82aa6a92ea7a307b101e85626262 (cond (Nat.blt j 13) 0x1b73c61b0421cc82011b60a10029818bf0a7432804a88f12e01ddddb4de028ffb18c6410f300cba8506ea318ac132100ba837041921063a8c8d6b2e0f186c10691ae073ba8c64b041e0b88077037167f064d83fb262010ec0ec9838041960064f8193a4b9a73c62b05392e8f18ac10dba73804c8839ae9f192c10e683a742a076bb262810f60da873805af806a9073367065a46d0196f3c0290c881141939064d436bc2fb4aa3ec064acbf13a02a5d4e012f64b93a906489c9c8e8bf51c43b003647632e30f12fca83c62b042fc076006e6a4362065d002e988c1240298c801065a01962cba321905900ba9350439402a4c8812f557b6ff4ce84f8c18702f279acc18029c3a968db00ca83506a3190e817e8cb186c106017501ba4ce41961064ec19245101df94842926ea710ec1155f846ae2b70e52f000a983005be4d98c653a05e00cd4b98bb0fbcde478de8c06e406033400ec64505efc1d90ca01ec43219050845a85c43b041e9a98b94b9d3f14e95f86ec6410904b9c6fcab0294c82013f400cb4186a062c4af7b194c6412ba36e2ab4cb93fb19064100183f599b0ca85067063d4193200c65450493af36d36b2caf8183c0064323059f89ec63219041c4a98a0669452bf56d1818ab40b30d16201bed2668063063c4192e064a1df1baaea7196c1369bac653a041827060ddaf0e67a06e 0x1a3b742a04c47247642aa3b942a0418fc942c61b058808d5b881d5082010854208049a85b94b04a0a8530805bd007373f5123064a8196b627401c41ae86f96792307c36a0ca0107383b741a04a8ff990424100e6545051acffc18f26a127fb75c64b06a36dd6810db753804df9ba807ec3ed0fb6c1a7500cb641045a157ae430472063fc3b50e018f51b6063946066fc598c643a0696d90e81064942f5b88ca1d0681224068003d1f9c3d8fa05911538742a0550e95c03fb1941061c10f296e50e810659c2e14e1d06810ea0631ff01eddc943c43b8f8c19e50679d100ca947048bca067d002e98cc11819e907b00a64300402a10c81060fc186b00ba845041941ef290c8641066b006fe7bb0ea3bc066f88a4406d138141b02061a02c92b18a819382bd5f001ee8eec3a5bf5ba41b03b260a0106c066f089c032a5c01135974c62b041a1780de836e0ca0106000dba82043fb6a2010ff0dba87805dd82c00325d1413eea7192c16650f18ac187a943a0616a50e81064aca0ec18190036e9d01ca73219069f190e810db732804e002e0ea9bb1db32e9cc6417ccb4029cc88132a741a0418b6182a07882a9aad7b42ac06e83a60b4064a9da0032e5c010a52002e9cd8168ca018b30a50a75ea0a953280429c2a46fa5d3186c10a753a741a076bb256810da532804077d37e063e83eadcf18ac1))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x15bb069e595b9068e01a3c060bc3fc1a66069bc1a71069fc2b580096430042b437250e0122b348f2e9318ac11660b9068a4196d66e6700fa0dca73805ce950a8173a942a06e97192c106d2322a1a5c643a0402a54c8172200ca95705c8c361cc20187dc95a0421d4c20100183e43f77116d16b060846ec3cc7ad4ec89426635a306898fd169ccd4197200183d77043e1ba0f21ea00c6425041e01a220614b37018c1909e1be5bec36a0c2010a87308050a4076c060e45a10e9df01a3807822b0c6d828c19ff0818e63f013052a5aa066d819eb66e67475589aa01a2501dec59c19e143976b068dc1dc3fb2ea010731e40dcba78047a08a02941a392a400dcba6041a8fe03b2616010e75418bf4ab256853dd8a41b81a280dca8580419ba066daa1f192c152106f3b80db8758040250c4c1c943219056e8cfc18a4066809ac999be9cca16e4ca810a8520804076f060b04ed0b41a0d062dd28c1ec1ab50621a90760a93019f8635109a16dc8a7b943a04eec19a6625cf186c132c0019b2006431504019040c112a16d92c1065c0196a6e912da8b943a04ed40064b8ed402a14d015f2325410a04ec80064dd08819e7490c019236284781c847c248f5ba8a2d331535c800060804bdd8c193642106f06aa5617d06a06799c07d97c643a053caa2d90e810b9732804a3ad626574067a7f9908641 0x112c06146e9f18ec12743819f206100a7541041ae000975410418750612336f100a7313046c84ac1dcaa036e94a0107800a952205b9821d4ca016af75a943a041a3c6e606dd6176e8e8185dba4a06e8f186c1064d4bc1d690ca8177a08752080407e07e44b207906621af0194187406aac1ab456c067ddb807068b91a4361cca011376e5293ec1881c469c3f48f41b121ad0da73280419b373a541a06553186c12e97681b432a540a046b47a804ac7be07306ae11b84f826b40f67c39c3cc1aae67e57c068981936522302843f41d83e44d40062a92adef5ee41c9e2270e606adc4f41dc885f06a901d81a7e069f01a7a069d97dd7e57d588dd06dc0e4b9066b06284fc1b48dc032551415a6095901a819b55d86407b706a890e8fa8dc97a05000da83204ac001b41b26aa5ea069b43a1d0e015ed954c62b061fb25681066d801ae7b406285289ec01a7306a901a550bd50192c4f800ba943047f555f90652721fb1fcdaec97a04369d0e01135134641a7206d93f994ca414ac00ba95304197e5e71f35eb069b01a7606989a8d6609a5a953c62b04c2b70a32019af0d8753805d7725281d8ec97a043b5d4e012a1d7ec94a060f5d0a8101e8d4bc6066800361cc81d7ec95a043fb5ce0101cbdcc504a1f6e9681001863061b818677a117d46f583fb25e011ea0ec9738041a3e5e5456dc78c1a60) (cond (Nat.blt j 17) 0x597af6ab688a44066e569c3f8ea0d94bb5b066b56bc36a1d6015ee5f82baecba96904037d4fe4fc00fdb8406e3725281001837241ba9419cc1afa5f90d1c01a6e759432a057892008c949c1a3c060e57dc19b31ff67106be1be41a7f06a857f50cd406ca568d5f7257992c10a60fb1770f02bb1734b4cbae98b041b81a2e0fecb78041aaa32df254e816f772f0d85328040521060cc1bb366b06bc9ca5bcc1a7b5f1381b2313c066ad5dc284772ff643219045c43d7b27d92c116c0e9bac943a0402ea0d4123a00a8322040060a418f0226060b53ed7ac4d819a51a5060ac3fb61e01068fc1a3d33a2f95b4d85e64b055c763b2d2810e71c361d4a013707af77732d3320d85208059f216d0ca81007fd3d02ec2a09a829c1a9bf818c50ed875804361d42010627aa06732d72067c2f1d8ec94a0407fe0b706bf12c9f0bf0688c290199be89981ae90782ee2002ea1dc1141a6b4a6723068064e44ec036a1481a75b64b041b96bc369d4e01069c1b8807f91f64eb0da0b207310507e2613f70605ab202a1d42016747a23250018be7fb7f71f44e9602c01c403fb61010fe875804b941edd6f107a17127313213306860927c201a633f3008753405b87dba4a061fb2528100a753305bc4196366dba5c63b04f2fd2107a452a430a0401ee1ec7ee7f2062d538029c1cc5a89b01d166ea12b (cond (Nat.blt j 18) 0x10670b937100a7311041af63300b90bc060e02f8eb4027c27d06598f8818a357107e06dcd1f5d8daed9841ae906d8819fd75487dba3a042b0606798b77e067c81ab506ac4762a5600ab067e97a85061d836dd4a014f4b75c63b058b98e0beae97252c1061067b42cc1a82b5f84182f0b93a80018ae2783bd061e81af456c277061f91e0f5ee63c067e21f7192816b506cf0677913b066fc1e019ed87dc94a054e819f4d87e64b04d9c1aa85e700db85004206c8c1aad62225ce81ae2301b6a3b50b613b76862a3cbd0bf47f8006adc1cc4e5bb41831068a4027225ce01abe49ac01b37636112b56f17821ee50e8100db870040563061d4ed0687d943a041be8066f98c819ee73406f062f81b6406a9ca8c2a50ca015fb5b71b000875360419ea2eca85b43b054bd7fcac13910941865132014f89a818a0269061c0ebdcc01ab800a7434058b419e96a706cb81a818b906cfcea8d06f8402e5d4810b97528048f802a5d4812cc0dcb75804183f00a753104bb418c7ba9ee10e812e8085cd6b419e147e5273fd2a8009881abe261064ac18685362e25f625ca01aae00b743404032dd141624067819f81b25124762066d819a806a912909a8dc64a0419bd066a56af2df992c11210fb3ab36812479ff1ae0db4023c5310618d9ec1b22621781b3344973f066cc1a763714a15eb0fd8758040361d501 0x54a1042817adb84c61b0519cfdc192e00bb0bb5ecc186b061b47b87f13b98ec36e1ce015fa6360db5328054ee106810018ed2e936c3ac06b06cdc3a019370658cdd3b25cc64132b6e26a006e941b3c06081eb95a80063ac18fb2e52e7072901a41b350e606eed098690b06095ee418bb06394280db83729d60123026e23f00a743004ddc40fd53d3701b25f992c1527410a0479169ccf0ad5af53f01ba000b881c7f52a741a041861ec97419054a9042810dc975804806fa01a720018f12bd06ec47f81bb306b883ccee5f0bc3fc6da0b953406dd9dfc19252f952e33c5a14002a50c8122036e06cc9e903d85bc716937a00a7530045a94ea50a814a7ec94219045841be3084ec1a6d02e93186c11400b5381b777b432a541a04b90a9eeb254e81068c02840062cc1ba73712b46bf00a7532054ca906c17f900da755041d81b7136400dba7604d8933aa1b2200062b968149418f632d06accc0054202042a401d509c10ab06e801a2019eb018260043207041b6c005320004183e83a542a05ac48c8f06f2313671ee7f1346b363b2de810773a33b533b33c0018ab2a7062ec19712a50629d5e53f818ef4f856b12e0688c29819fb2e30087522052ac18e60db8528042841b793e40a97528041aa90075425041b790b937f141af11604b806ae01ab62771fc0bdb85c64b058a88303729c601769))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1dafec8a059c03f69ce01001972071b81962064f81b04f41c3247d06d8c1e10847e8ef0591e0bc0b90bb5635b50da7528041bf6065f41ca40b92c1bfe06fea0e9d4a81a3b642a068edd4a81067b08f40372dd815f90dc7528049d949f6bb2de81da7fe6b04193822cdafec7a071d7992c100ccc1c63331064dc186a1ed92c132606cddfd05a019bc405b0183032a2e54e8106de4a195a84310de0ad9068130182a5b10fa8328047fd7e48c000adb8c643a04426900cb0182a1620f9102aee3254e81328541a049980064b4ca41b710083211044f819b20609802e54d010dcb828050b002e60c017ff5a62241f55e5062948a20add06812296700018236e97eb53c06de59ae16e50e8100193546406494dfc6f4e90372e92013e3072f42881b6e060f9fc818f400752030418fd0b62f463d06ad8186d0b95c1881c295e106acc9dadcb186c11018362d68002e9d041a74b61b05a1fd6682647f86b46b606dc1091000192f43e067b018ff2fb063ede070941a7f5bd06bd82c82d4bc01be006ef01bb876f3bf064ec606b9836a14e013e87324a306ecd081fc07c20edd0a816650baa3db72a076bb2e28136400bcc18fa2f6064d8ffdba0ffae1318ac14f606ea8885fac007090bc89b8032d90c17f3060ad5d4206d9c7f08841a6f63b0018f62f02ef7b8853b61b041afc3f91429d04201 0x143f57a060e5cea50681062a05c87b96e8c908bd6f08e50f07c3fb250641064b4680ee8d84ca904281065983d12dc006ec019ad06c73506ea81cfd063e44ac021d4dc1372075941c651d7a3b852a051d402e14d0146900dba840402ea0cc15fa00a873004ca8006ea41cb207195cb81ba30b036c124071d8c197e0ca4036e9c817ab00a873204036a1d4116500dba86050b82cd6b8006684ded3801c3a070f81c6072906df85f019eb4602393fb23806376d6b96247b3070d09cd9858fc03f6e9010dc983805da7dc95a07b2548641a3b952a041a2467a4fc06c800068f41ca7067ed9a41a68065ecdd403a59001070cc1c3972206ddc2905d41c7a2a82a33e400fec95041af12a8427090e0fcdb6b126b5fc070b1eac006deccf81c682b55ea1fd2fb07094883fa508641001b79065d81a63664070cc1c3555bf81b7333c074bc3d01c66071a09d19c99e01b6500dcb86042983721ce015a0c87e65b051d60ee54a810649872ad3ec6ae5e41342f53fe3bcfeca969051e821fa073e07e0ffc18651f606ff80065b1be01b690ee06ee818280075310050a47ba94f186c11e9d7eca5a047a8006dbc196c36663a065a11b89a99a01b3b070941c2b6f406da45b2a1ee56c12e42e67375ee2f277d06ff8183fa3b542a05ad852210704733b30feda78068f6d4a81674b52c61b040065932d7992c1) (cond (Nat.blt j 22) 0x172056e0b9520804f841cc18e90dc95380406bb3e9068dc1bc8060c41c786717fd072881ca006fb8a0608c4b00067f0b101cbc52706c881b7a06b981928060a81cad071ac183c063d0dd82a5c8201065ac01d480010019f9067a459c1c331e4072e54901da2448301ca6072901ca2005321005ec03073b81afe06b8818ea063b01826060b16c402a54c0107198dfcda928418ef4627bd4a6637068ac06b43e23e0068c01a0182a66a06b801c79005421007b25d0a417f61230d874380440019f26b006cf05801c2c1bd072c93f56c4880cd83dc18e43a206be01ce81217a40c1d5042012ad7691f701ab81afc061fa1f71968106f800067b9ab0ee86146e41a28072b93e418b6063e8df81af407391ac01803725ce01062cc3e8ae03dddbc4d98abb25d5241c97e65b059ed4dc1af500ed1aa04e06d41a2463d118fc1874063d8de81af0538073818ddc062c0006ef0ecc19b91370708c6d01a2337f078074a5d84d00732110418a21d0c9bc18ec02a1cd0163c0a87208041870532061c81bab101b690dac9ae01ba50e7064d17894d12e18ce0cad86c1013cc1aee06da59c94c96631062a80066cd3c81d2373b52f061bc1ba81311ae067f419a5065958c1eac18a94b5556fd9c43901aed6b50019e206ed5a81ce81be5062b81baf37813006ff06b41ca24ed37c2ef62406e8c02a50d010f2334 0x13f4073f888c1b0aec361c8201060fc021cc981072fc19220a732a165c87e64b05c9dcb41bc1bfa13c066dc18ff63706eec3821ed50a813654a47767660db5208047ac38d2d80070ac1a286f6223069c919d83ee0601a6071c81cf8073e9ce10073a41ce506188e13d1673429cebc4ac4e4c4a24a3060b07a85060e002a1d4c1069633072c99e4ad12ccea9ce948281066c82d94bf2e9486410b6001c2706891080ffc1cf47143ea7341ff1a2071b8a13916324eac1a6e463301ce5060f849c847e073851fc18281e6073c8f83a942a042893b41c750639c1c2423f277060e418f1072e01cac063d418f316700854260616dd0a81b7dc94a06177252813200ed853804bf45cc00b37e32390729818eb001bff1f7069990ec4072f41836071b85e81c66084c44ec18e030f8942632d9ecaf4182c063a01ca700fdc3072d0b21db47d8025d0dc1789f97133072b41b7213e6ba2ee46f00fccfd49187d01a6307b063bc5281c6b0c01d0c881063c18b5c13100fc41ce51ea771928176817467b2346e817a2f13e6063c8cd8afd0b8006fe0fc419f51f0068fc1dc18eb3453bb7251c37190e01766433063801e07b569cad4785dc64a06a3719681063b01c232ed063b989caec4ad1b04c41843b08a006bf3ed241c2c1ec068ec1b6b406073dd0c1ec41c63141cae063a4192d00532110543b05b312d)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x4187a073ecce1ea01932073ac02950901064d41937071981d6b06f941d40214c9011674fd33d00a5321053f4bb296e10a81a5b742a05e9d4aee1718ac1087d9bf018306bf01cb41a3b7a7307f0d80bd85941a2b068d55a12a04f8590006cad0e81a6e0761bc072a08e41aa847d5c1bbe3c9e8e0739c1ce3061f86060901c35061c81cf30c5cc5de5d718ac132f42e6fd6a8060bdfc53901cad068cc18ff336001d68068f10d8c073944060881ce1348dc1aa647b06c1661ba0a00c1cfd6ba00a53240419337fb6e0069fc4992e90ac193767036577f005e41874061d84f5ae4a840068e50d41a35433241ce2281c3a0691b7234074a52cd1c4dda16a50a81060d87e8717107c177061b81ced008542404192917b85a742a04aea9f7252815c68d48431bb1aa425b75c94b041930335073d41870009c4a9c192b061bc1cf4001af406bfc1a3267f6f24ac22d069f11c42072ec18722c1bb2074c8d80c901baa072fcd84add3800069841a3142d069089b48b01a7b470061074855b0196b063f418ff2f21e676b1704b44ab67e16e16a3b56f132e13e001a30070cd0a8180fd81a06b88ac1a7a0748018607b8072ec32be0b40a9520804184fe5cad2a4cb5d9c2a9ac81e5ad16ac18e907c001a76068a90a01c3142a068b81988a41a7846d060f81cb9063e978489c19760651c6b12902ec2c1e 0x43074fdd4e98ac132c2fb067841c2d52d0019761762b2001b68069ed1dd1d47e41d6b075b42ac1c7c2ad5730d3d5e076841bfb0b32b7065a41d206ec5353260097537041a01d234b2062c01d2f065b0194ff93f51a8ad4a901be8011d41c7a2ab06bfc2c4300a875405ec81f000768d6d91cd1c41a77470071e0aa41afd69cd429c684cc0cc8e4fa352f81c3e57b101bef1670c1d3809be97b01abb06acc1ab54f657c3af32e37c066a50e0dd09001da25b5069d81d3765cd01bee0a61a01f4064c19cccc9a8019b23732868d0dcfe8ded3d405b406d891bd8075ec1bf57330a50638c5f0d9d7a81d280629c006d841a7446e46f070ed7075e81bf40a41f226f06af9ee1ed895325330c19a217b074b46957a5ee818a6a3b842a041d260658c0075f96c51ad1b157300a217c1f0074ccc073890cc19a21a21802ea1cc113c06ab41aaf5763280d184ea4196db8c943a04073d068d4ca10428157717d0119dbc1bc819275eb001a6c4663251a34ef07c4eb4a306ac0f84fc01d2d6ef065a0192623d3b4477016a81b38069acc9002a1d4011a10a232b07184d075c01bea72807a061f818aa064d81cff073bccf1eb9eb050629002614d41074a8f064fc34e83e33be00a8320041964473239001d734610771711e57fb371064fc19636ec437132001b334624615a506998907e32706299c901c3d) (cond (Nat.blt j 26) 0x12310767710eb073b818e3074f880788c197f6667b51e46bf5b52c1d7012e7f7241da3073f41e6e067ec01d440010b9710804025cc44106fc802ea4cc17ab071f81837073a01db5070bc1a3f0699402a50c013a453c06688ccc1d3b017b01cb006ab529c60bd47322b07076b0e5073a018bd074e3f9948641077f0197863f7ae1bd6b85ae101d691277f083b942a04321482017aa1371387a6071e418327e213f72d0698018bc3a0074f4197e001aa90e10819f10e00b9227073cc3c83e019735230f47e1001ab806dd41b6b06aa12892901ac1dae06fb01c2806ad82e01d785e33614148938148cf94523d6fc52b1bf5622b842c3fd1e085a743a054d41cf932c3f553a941a041d33068881bb8065e10ad4e9d0a81075891dc19a12764b03ec0f8069dc7ac1c350178c1b7106a912801aa00b4075d0c4fe3e14bc075d81ca52b657c0bc2e0067076a81c24762222073b818e6062e81972074e41d2d074a4197637606d06289bd41bdf989994f90a0cbc36e9ca013e4281c45087420804021d0901068dc1d20070c4029c84c15300d5b07d41b4fcce84f9018bc065e01d61001b6b5be06db11ec1a7b069fc51fd075bc1d710af07280ac55dc74f9062076941bff0b72bb065b41d246f053932a181b41d284b7062d41d34065c41a908d48818e173d3710f71b0075fd0b48959f15ad68e176e8a81 (cond (Nat.blt j 27) 0x4bc189419f7732a61b04fea7f64b050dee329ce81072e403b29cc101fb1fa93e01afc067072cc03fa994100a9745041e2e078ec1cb9066f01a32753a61b0578d2e4fd88060f41cb606c859897ec18f1076d81a2d4f06c182122b53ba61a054ee50681071fe506982c1013bc1b257e37e56344f14e64e5ea9741905a9821d04201101d65068ad2ccfc06a97c64b05ec01caf231625f29928100192a062c01db1725001aef7bf5f15f30639c18a5076b01d614e4724ea64109042e990e010139939574e87bc07a8c1da1075fc1d7d063f9dbc1b2e1818ec06bc05073b419226ea974a62b07aa5d0a41fea6209041ca0001ceb7b87b64e24e14c1d3e3c1bb56274ec076a41d79075ec18fa76b06ca82ea10e010639c1aeb072981921074e58f01b235ec0c87438044901d7b06f881be4006421204019509c1075cc18f487da65a061eea568112487ca65a041d6c5ec952a61b0654e986c1070fe12e54a810799dee82ea50e014aa5318ac1dcafe6b041c78005075f40101d7e00306ae00372e881001cb95f506e8c1ab6076981da82340ee079c41cf10e647c079076f1dd01c363c1e26065b818e6060f829d44201075801cee06684a6687b17b707290799b84d075d093f052f7f17272774385611650c1c651660b133e43a520a04ced58819a833907584006e801ae35f2072d81ab31d4b4c0e3479 0x41b670b20698c2ac1ba3074b01a3d47f07498de418ef5275367ff0c7069843b0df59adbcdba8192973c0f8078336ca9e64b04cd99b80060cda914958f6a57992c1074851842a8006dcd4fc2b94f418316a276972d068ed2dd4cc1a3f0a76b806dfc1d28068e51ec1c69432a61b041cea079981a340e2077848069a81dac7c180dd018ea4a60d488f060882a1b941cff0e763a0ba953804053a53c06d802ac19fe6b506df14c1d98dc81be6063a01b90b0a00a7413054d8dd41c6f0e406485d6e90e816626e12f47334afeca9419059940536070a4182c06ce029d4e01c41a2e0bc076ed4b1ac5d881da636e06f898442ea5ca010698dc9419f906ddc5e418e3073cb63aa5e817f4060fea6219059d58c18958bd888b073846067085410804025d04c185ba94a041c6a943a62b0432300ab0769c1df2067e41a2d36b4a9421010c41878101df5077c419700aa435942a61b05d6ea5281001a2d068a41d51d5c73b941a04073ba61a060ee98a81471077a81a25014a01ddff0cf81bb26b066fca97549041ce200ea64307fa990241fea6419041ba2073941bbe0064100041a29068bc2e994e01601b7e7fc013fdfd41b357f306c95485a067dc2941da467a06d85cac1d6f4f500ba976042e9d0e01073881ce84f47213c1cba63f973a61b065d2986c15f63f23c6075cc193b0638418b7077881c7b)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x12430b106d76d069841bbf064ac1a7f069ec39d3dd1bd5e8ee44a019656a77267b87787aa53186c16aa6ab015ed5f418710e806e841a731210788019c1aa976b7a7077adbd95c4ecc19290b40b5141a7d069e5ed839418e5da9e64b05dea94109041c036a54e014e212361a881874015e01bad577061ad5e4186d0e406df41a6f0fd077f018c1aa50b075ba64a054f1bc41bb807907ac01a6c078f41e394a4066e1998547d6ba19dcc183217b078941a6a1d9f9ce9dc4183c06df88b11e4824a265015d81bab5755770e6061a43881b7b0600b0069b43ec1dfa56b6f07a107794eb41c2107707006106a8c2ea5c601009721105d8c1a3706ed46dc1d81ead069a41e7d071fce078e81e38078d928419b5066fd98c2e9d4e017fceda754905db8b181981891e05d8182d078801a6583b752a059e1cd1dac183606de08991cc03729d81dbfec7a04371d4e0123c001b7206db81bae0a70600d9d19a1cc1d9d9a41832d8eca7a051b8c01abe0eea4a810e5062cc18e146c073fc2d6a4b186c1074ac056906db41ed65d82e807285b66f0e3015995a02d01b6c060e82dc1e70068f83b01deb481a74736068a9b841ba853c772074c4df81bf2063d01a62069a01a644a40b04e028607a4385958ce8bfaa506410f0064b403fae94166e6ed073903fae160173e0fa538b8ec97a04c1ba6700158c1835 0x44a17c41d3a06498006fc418b1065fc19a1078ad6cdcfd2c8381dc9bf41d78001bf0067f81e3f065a1c7bb0f55cc0ab76a069e801d504c100541020421d44201371101f7206bac014c85414a836b0075311054bc2c01ab37a5016d81bea062a818a81256f906588fd8db8fb01c605b13f013f065f01d36074d02e990a010ca6428041cbe068c979c1cec063f14a504281074bc2ea54a010fc6ae075cc0069bc1d740819f576832d2ef06fc5ed8006ed018a2078a802e1d4016b7069b42dd042017ad07aa9e8c1d71060d99a9ebdecd1bddb8bb0186206b99d95cf840094315042e504201764063d038405a8061841d6e0738c5a87e64b0418f6063d03f6dd6016bbdbfea8a041aa80620f001691ba82f11f56e9ae41869073ecdc00061e01baa181a64075a41d6f064c82fc1e6b0799c19e4067b8182e0dab9cd5e9d4dd042817650169018780f306ea018766e70bd075b41e65067b0182c064c047a307a801d67079a419e26b77a4141dfa3ba6e607332307ab01cae6aa076683f818ec063e91e81d384b10ee0feca88041d6406ef59fda7a5067753921b041b6a435016855fc18753b7070ac2e81a777ab5756fa125077bc1be1078902841a6307a76f06a2c506e0c1e66079912b419eb66fea6421905b88057d57f06e8c3b818710b83b5070a41fd5cdbe1ea41ded069d448c1e22078068) (cond (Nat.blt j 31) 0x41dff13d0dcb878041827b8ca95a0419baca941090418304f9064fc2d818fd12573c32d72306485c90ab805f1069981ca0063d81e79076bdca5506810018e612d061f0206bd0313c001bf7073065fc1eb8070068cdbedecdfd005f2063901bf612b061e81eee065f9f9c1c92c90a01c7c7e006bb845ed42c17b066e1be8190182b7f33ac4b30608018a8062901ab600ea945042c01e3bea43219041db12c1932001ce00638c18e15ef13a13e732076e01ae906f425065edef44a018770700064217041b2006c981aec3a14667ae0c87538042c41e3b87da64a041c2c87ba64a0496e76fa527075dc2ac1dac062a44d42f00062f818bc13906ff81a81aa84019767e912345206569de02e4c06b061c9cb01cf4069a060ad101afc4c1b220053213052e4df135be0075211055803841ae47b6001bfb06fad79da076a9084b94df9fa4e843e8b076a01820064bc1933064a4b9adf290e815bc52e768017941be9062e44d018b77280fe065c4195f9018150b41c199c9c1cef0b70698c1ee17ba061b52941c752750dc8758061f29928107698fe5dec0250c8015f5079bc2ea4ca01064a419374b7075d53b84adf076881bfb6bda93c61b05f88f06ac81ba2420001bf3062cc18b15bf12e722065adf7be0f868f0ae069f41da2101a255b47e106bdc3074fc1d3d006432504a2c3c41ce8075fc1a3c (cond (Nat.blt j 32) 0x48063064141fec078e801d5098107ac9ed01ee906c80372dce0106ca5fa5cee14a8106cd81efb018d41eb17b0060e41ff807ccc19e3065060b0183c4f800b8752041b34069f018ea7e60630b74328050802ac2a40070e01cb607ab8192817f777060d83e01f6c00a9657041df4071cc5d8182c2e3078e01c1cec2cc18441bc5f44fd076cd407176217d06ac54d1998197b018c86845ac1df3064a8594032990c1066ac18337ff441d3b161eea528106ab8488372c07f0f4173078d5e06cb91a8232e018bc588183106e6623fa06f066951bc1de306fc41c000788419f6064b81e7c0779c3018b58ac581fec18370ad079ec1e3217072907881ce550681064b01de50018fd078c85906077b030818b35f5060b0183b0ab078c00063f18a01c6a077cc1a725660d7b8182b2fe5fe06d0018fb060078b89b41839075a4007a881c3c077c41a7007ba41a6a07aad3c81b3406da019ea0f24fd079db2a5cc641005d41cf7070e81ca407cb81de907cf81c2c00dca6505ff81da9072ec1db9060d41e2a0a576c06098ef4031905414ba06d881a6807ac400709cb338068fc1ee606bf43994fee3290e81017102841e26001c2407c98037298c17651d587ba65a041f81e230018f107eb81e75201d6900ba9560418630c58baa54c64173b076d8006ff81e21169063b01dbd07eac1e7206b81ea81afa162 0x40073dc02e61581001cf500b9852040072dd0e8007581c9c06a11ac01a812d8007a99684007a959a0007a91df800759802594c01001d64521001ea0280075a402988541001e7d065a81c7a1e51ad295dc19b8066f8025509c118756007eb41e3e0e40ba9428041862071e84d41af2064c9a9c1c8186d42207477a07b881e201ee16807cd400659c1e7a0729c1e661aa1d5d15d419797b20c007bb01ca65d4f01aba068d01f3307b801bb206de159c0079e01965671071d41ca5079901bf30a0c85f058c1aef078e8019505c11a753b00a65150435700609419b7066c4db9a881b41ee506f0653fd87b952a05dd01ebc07bc47a05c5d9c1f2f5631777ee6637b501ec0192f1b70dc9528065729928101eb4282b85b952a0616e98a810cb07dc019b01b25690199c193b071ac1e280a0a01e2a065fc2d8b1721c1fbd285f94c859c55687fd066bc1e22063f5e9d4a04e418680ddbe16e50a81001c79665064e41e280a0982d08530145f035667fb07881e9418fb0b97518041ef107d3e073d0c07a6663064946b4e985dc0071d819361ad7a566200a9755041fb70789028220b0114b0584186017863616ceda9749041f783ae36a56810607a176e07d9c1abd1a95607f50669c5a0cf81eb500306db01aa207bac007ff849c35280064215041b68069f81ebf018ec1c3f0ff07ccc1ffe06ebc1dfe))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x4298de41f3c0a1e4283978286b382ac1bf306bad2076b58e5006a9428418760ba852806d7290e8106f94026148c147207ec828b468193566f06b98007cc81d43cd980385106a85206a9c3ac02ea14010699002ea15c10bc0a2981d690eb0e80a0cd8201fc1bed072841afb060bc1fb306fac19a4009532504532ba41a054b8297a57d92c1b3ca41a041ae707df4007fec1ff906dd0ac81924072069e018a507cf41ae200a98186300187976f00a9019e100a8c19e400a89fc80061d49f00061d019f3001873067d8027e068ac027d069c8072d46a01cb08fc072b26501ca88b8072906ffc0728071f007270729c0275074b80274074cc026f075a00272075a40271075d0072123c01c832a5d0a41009b41e2801bf48b806fcca97419040067b87dc0067ac1e390019ec078e80067a41e750019ea079d80077981e79001de5067a0780007793b29886410019e3065e40067905c4006785aec006781fec006784182d0019be6b00019bf222001cee0f2001ced7f1001cec4a2001ceb7ed001cfa6bb01b8837210e0101b8088406e01e401afc183a01af81967001d63060a0007388372d4a01001cf0474001d7b0a96528040074f42a590a01001cbb0dcb328040073a56a80074e02a590601001de20a96108040074c81d904201007ec03b2e941001cb033c007e9fdc0065f16dc007ef4032a59c1 0x10a0e428370a0d41bba84ca62a0419a10ac07f07ce800f60a1d01fa31b50a2981f71071d830b95308041d6d0b8070fc1be326a0ae062fc0064a81a760b60f40a1c81fa11b30ed0f8074b98bc20a70a30ad06cf81b6006d881f3706fa01fea065f819317720a00e8063f800a28c1af70ca64380418bc0a4a41faf675772074d1dc0bd01cb20a0ec00c20f10a1bce1a22bc0b0003c0286e0a2803d0293913b0ae6630fc178062f82bc03c40a4e020ef0a1fc286d07cf84982b59883ec5dc18bd0ae0030a4dce079f8194207cfc4958677069d83e0008d07407007da83881dff5c0301fff0c28aa0a1a81bc287c7c2e818c1dbe2ed06106600ba852041f6406bec1bfb2600038ca0ee07cec784707ddc19200f31a9076c81dfc3c02a55141073e41cff0e63a70a0a8372142010db8308041d634220b40a0c01c3123c0818a407a0760a006cc41f2a1ba063dd8fc193d6e7071ac007dcc2cc1c300ef077e018fc077a81e767418b506fb0193c071a8206ad9e853f0bddb99da58f800b2070bd98c1ee91b806cbd8f5b94006be0ec01d43954a61b041f3e069ac1aa507aa5a001b41e7216d062c028400e307d88dfc507dc81f2c0c1c294e5076a42a41c270929ceb4196e06bd40106dc3881f3b07dc4026148414e3067f48a0500b8526041fe3071c199c1f03e800bf07ce00255094107ff402e54881) (cond (Nat.blt j 36) 0x1081fa30771eb3250f9010943a428bd0a3e429720a0e41fe407f981ff80779ea5f196c126b066b853280a5b459c1ce007ab32a54c6410e90a288790c881bfb07ec03fd3d019ab67fb8dca5a041a70eca54190400e40a2e05207066901faf06e901abc06bc0282a07be83a0cc44ccc948e8286f2a4eca9319041f631fb739542a04ca504281731001d3e075d8a808ec4ac1f6c0ebb8dc65a042841867063f06bc00be0a2c82ea1c201065f4025504c1ca95419049ecbd81a650db870804012213906cf44c8193f077c449c28eb7c28fa0ad0f05e64470ac1e820019440c1071c87e09f49fc307dc72a5d46410c197d01807ad81f41d662a05ee072801bf40a0eda905a41af6009e89f01f250998179d6e81d3f67d271725062a41bf70bd001c7406fb01b720a08828710b64ab4aa062a01ee45771fb1fa5ec001b33070cc9e000e512807ebc1938077a848028e40a3cc2983a56fca12b078d049878419ac075e8e081f6b07f0af0b40ba06db01b6e06fd81ff87a01a4064b03d801290e2125078941eb107827b0a00709c7f002dd51810d9f81f2406fd01b6c97a643a05df43cc1929007e41aee06ba01af206bd82e50c2014a40db5308050e98428153b942a046f5de1ba8192400283a0a0e01bbb06e9c1f019a30770a20af068bc0281e7a0f80a1d89201fa5064b86dc1de0074e03d57802f03 (cond (Nat.blt j 37) 0x41ffa0a3b03ec1a621ab0021240020a5c000829600051081230f20f316606dcc3d5bec030293e067e4296d06ea8480cd858c1caa0020fb00733b008079bc0201cb000716100616600516a00416b00407fc001039800c3d00083dc007ee86141ba322e075fc32e4070bc28b0081938078dc4dc19b72670779c28bc066981c35001981aee07700306e84407ee01cb5072dc1fee08006b06bb01d40081fb6437481cb307fb0007eec28ee0a4a829b31a1127175381df80e70678079418ee2b6177281bb206df81b283350a1a81ff12428b5070b819be00b87320419ba5260ee066e401d4c08106a901aa200dca8607b254c2414a247f0818624a006bd818690c006ac42f43f6dce01b7dc95a040081b760a084607ecc29ab1790ff0bf066e06f418e62ae075b0ad1ad4196a073a07b8007ec829aa1780fe142f819eb6b407eb01fee1f7101cbb070bc1c370a1d87d83ec19a10ea5318ec1001fb00a6a05d9ac81fec267067983f01b3f0c2f019b51ba0638caacad86e06c400a3f82077b01faf0a69c5d5ac43ed58419eb078986d5588007eb829a61746b00fb0fa0a6a02f81fa807e985fc1bc1ebf07ee01d430a1d0287206fe46b0994216e2b717c0fd06799a981a7b2a62a56e62230b6222001b820a1cc1bf807af81fb70e707bb03e0bf08881f7f2212a50b507d800328064f83dc1f7e001fe7 0x40102303068fc01127a9004073160004381d6700306155dd000c1b4185da800c292d00306cac00d10647720042819ec00324193200217b00819b06a40f1c1a5a06685ba73a0616e9ca810a2d828ed074a01cee073d01aa7075e0292183ba52a045e41a21067a01b231337600045c1a32004065073bc0101e7c0040630739c01028bd0041790040a298019f070dc015e06ef0011d06fc4010d0669400cc2e0003381a27003641bbb00206ef0044b5955d00a78028660a0d028a706dbc1cbd067ec02ea1c810a6c81c6a1650a3c41ce4074a01a670ba8328046bc4817e81cb70ff00ba434042872069cc2e8c82015210768c00849001512c606ed41b690a1811b419f5072c41c65))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
