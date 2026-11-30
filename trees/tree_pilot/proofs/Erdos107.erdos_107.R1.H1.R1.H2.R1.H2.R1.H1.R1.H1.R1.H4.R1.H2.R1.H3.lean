import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,false)],[(2203,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10058032e50a01003c01d950a01004f032e4ca01003b01d94ca01004e032e5c601001b032e1c601001a832e14601004c832e50601004c032e4c601003801d94c601002f81d9486010018032e1c20101e0cb85080401260cb94080403803b72d4100c00edcb30402803b72941003f803b2e401003f0032ea5c1003e8032ea54100000017c100edc850402c032ea1c100900cba80040240372610100800db98204018036e60010040eb00cb98404000000bf043a0032e608100800da98404018036a608100400ca984040000003f0402ea61010019802a61c4101400dcb65040480372d8c101000cba640400b000db9610400ae30032e5841002b002ea588100520032e184100300ba8620404029802e6184100400000af04032dd84100d0a100b97610402c02a5d8c100900a97610402002a1d8c100600a87610401050098765040000000f04000007c1009876304007600cb95604007400cb95404006d00b9653040000002f04029d9401001b4032e5101001ac032e50810019002e590c10019c032e4d010018002e58cc101e00b962304006000b4325040780250c94101c0094323040680250c8410180074325040580190c9410140064323040480150c9410100054323040380150c84100800b961304028010c85c10080043213040000006f0402e580c10030043203040000008f0400001fc1 (cond (Nat.blt j 2) 0x400be17dedc64290400baedb54290400b3ed65429040177edc93290400b4edb9329040268ea94329040266fe643290402640b0dc64329040262ea64329040260f65432904023ee65432904023cd6543290400a8165edcba19040108b400c6cc02dd84c1006bc28c583b72d8641004fbb7254641001efb6e50641001ec4ebb7190641001dfb6e48641001dc4dbb7188641004d3b7148641001b3b590864100897f90c86410088fd90c864100887990c8641007ffd50c8641007f7950c8641007ed950c86410041f400317400b7603040170064121edcb6090407bb6e48241007cb990c8241003efb7144241007bbd0c84241007b390c84241007a990c84241007a150c84241003fc3f726201003f83fae6201003f03f6e6201003e87843f2e620100a0c03b718410091803b6d9410071003b6d8c10051250050b50040b60030fc0020fd003b46d0372e6201003d03faa6201003c83f6a6201003c03b6a6201003b8372a6201003b032ea6201003846a032e616010069832e5d601002e832e1d601002ec68832e612010068032e5d201005f832e55201004b829d95201002cc5e832e60e01005e032e5ce01002b032e1ce01005d032e54e01002a032e14e01005c032e50e010029032e10e01003f81d950e010028c5a832e60a01005a032e5ca01001f032e1ca010059032e54a01001e032e14a01 0x10069cc85d82c1003dd0dd8828100de90c9842c100de10c9442c100bc0790a87fb72da41007889ffb72e9a41009f7b72a5a41006ebb6ea5a41009e7b72a1a4100ba06e89dfb72dda41009d7b729da41006cbb6e9da4100bbbfb25da4100bb09bfb725da4100babfae5da4100ba06abb6e5da4100b9bfaa5da4100b93b6a5da4100b8bb2a5da4100b8372a5da4100afbaea5da4100af48ffb721da4100aec5f3b6e1da4100ae7b6a1da4100adfb2a1da4100ad772a1da4100acfaea1da41005d88cfb72e9641008c7b72a5641008bfb72a1641008b7b729d641005abb6e9d6410042ae00327400b8653040275169226edcb659040167224edcba49040222edca94904013fedba9490401feedca84904013bedba8490401faedca74904018a9801498c02e190c100326600b76430402621361f3edcb6490401341f1edcb5490401efedca5490401ededc954904012aedb95490401e9edc85490401281e7edc65490401e5edca8390401e3edca739040189cc0148b002e18cc100322f00b763304022b0ff1bcedcb6390400fd1baedcb5390400f91b8edc65390400f91b6edcba290401b4edca9290401099800c88802dd88c1007f83c86bfb72d8a41003c06b7b72d4a41003abb6dd4a41003a86a7b7194a41003a869fb72d0a4100697b7250a410038bb6e50a4100687b7210a41002fbb6e10a41)) (cond (Nat.blt j 4) 0x1008b0cea0e588681008a9ce588681008a14e588681008990e588681010d21e54868100cc20e548681010c21e50868100bfa1650868100caa0e508681010aa1e4c868100be2164c868100999509d86c1009914c9d86c1009891e10c9d86c1006b549d90681006acc9d90681007b54dd88681007ad0dd88681011b90c9946c1011b10c9486c1009d6a56d82c1009cea16d82c1009c69d2d82c1009be552d82c1009b5d52d82c1009add4ed82c1009a650ed82c10099dd0ed82c1009969cad82c10098e5cad82c10098654ad82c1008fdd4ad82c1008f650ad82c1008edd0ad82c1008e550ad82c1008de4cad82c1008d50a90cad82c1008ce546d82c1008c5d46d82c1008be506d82c1008b5d06d82c1008ad506d82c1008a64c6d82c10089dcc6d82c100896486d82c10088dc86d82c100885486d82c1007fd086d82c1007e8df21d2582c1007e0dea1ce582c1007d950e582c1007d1d4a582c1007c950a582c1007c09c20ca582c1007b94ca582c1007b0f910ca582c1007a9506582c1007a09a20c6582c1007994c6582c1007910c6582c1007889ca086582c100781c86582c1006f9486582c1006f1086582c1006e8c86582c1008aa165c8281004a0ce21e588281004990e588281005cccd21e584281005c488a16584281006bd50dd82c1006b50c5d82c1006ad485d82c1006a5085d82c1 (cond (Nat.blt j 5) 0x5ce594a8100b957890e594a81010ea165d0a810119a0e5d0a8100bc159a1e590a8100bb918a0e590a8100bb1ce590a8100ba94e590a81014fa1e550a81010ea0e550a81014ea1e54ca8100ca56b950dd8ac1014fd6b10dd94a8100b854dd90a8100dd2a56d86c100dcaa52d86c100dc29d2d86c100dba5d2d86c100db2952d86c100daa552d86c100da1d52d86c100d9a5ced86c100d9254ed86c100d89d4ed86c100d82a4ad86c100cfa9cad86c100cf25cad86c100cea94ad86c100ce254ad86c100cd9d4ad86c100cd290ad86c100cca50ad86c100cc1d0ad86c100cb950ad86c100cb28cad86c100caa4cad86c100ca1ccad86c100c994cad86c100c914e10cad86c1009bccad9068100ac552d88681014c90ca986c100be94e9d868100bdd2e21d6586c100bd52da1d2586c100bcdd52586c100bc52ca1ce586c100bbce8214e586c100bb52ba1ca586c100bacdf214a586c100ba5d4a586c100b9cdfa10a586c100b95d0a586c100b8d50a586c100b84e820ca586c100afdcca586c100af54ca586c100aed3c90ca586c100daa14a506c100e9a0a5d4681007bdce594681007b5ca59468100e820a5d0681007e8dfa0a590681007e1ca590681011b21e55068100de20a5cc681008a5ca58c68100cda165c868100d8a0e5c8681008c918a1e588681008c0cc216588681008b9d6588681 0x4042956f859643a040427759643a04067b879543a0400f7b84e62b0406eea5cb92a0406ec75cb92a0406ea84cb92a0406e874cb92a0406e654cb92a0406e4a3cb92a0406e283cb92a040374a5cb72a04037285cb72a04037084cb72a04036e54cb72a040434a97b62b040432a95b62b040430a75b62b04042e975b62b04042ca94b62b04042aa84b62b040428a74b62b040426974b62b040424a54b62b040422954b62b040420754b62b0403fea93b62b0403fca83b62b0403faa73b62b0403f8973b62b0403f6a53b62b0403f4953b62b0403f2753b62b0403f0673a43b62b0403ee671943b62b0403ec66f743b62b0403ea66d543b62b04007384ba62a04066943ba62a04036d97b652a04036b74b652a04037ca9b642a04037aa8b642a04037897b642a04037653b642a04063b943a62b040639743a62b040637543a62b0403af84a962a0403ad74a962a0403ab54a962a0403a973a962a0403a753a962a0403a684a762a04062943a952a0403a15b1875962b04037f5af874962b04037d47d854962b04037b754962b0403795a9873962b040377477853962b040375753962b040092b403725f8478843962b0403705f6743962b04036e5f4543962b0405f2743952b04046a854942b040578873942b040474839752a0405ea439752a0402eb572879652a0402e946e839652a0402e7))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1a7cb95a040060aa1f2e5681012f2a72dd681012eaa32dd681014a6a5ed96c10149ea1ed96c10148a1ea59681019af72fd92c1019a5c9b72f992c101c9372b992c101c8b727992c1018ff6e7992c101bfb723992c1007e58ef6e3992c101beb71f992c101dde61f992c1018d76d7992c10198e617992c1018b3597992c1018cdbc372f952c1018b76eb952c1018af6e7952c101da661f592c100796e36a528101ef2a32e528101eea9f2e528101ee21f2e528101eda972e528101ed2172e528101ec9d72e528101192a72dd2810118aa32dd28101182972dd281010fa172dd28101382a5ed92c1012faa1ed92c1012f2a56d92c1012eaa16d92c1012e29d6d92c1012da5d6d92c101286a6d95281011fea2d95281011f69ed95281011ee5ed952810129e1ea592810129616a592810128dd6a5928101285bde1d6592c1011b9bd61e595281016dd9d372f98ec1019cb72398ec1016bf6e790ec101d929f2e4e8101d89d72e4e8100fd2972dce810059a97210e81012aea5ed8ec1012a6a1ed8ec10129ea56d8ec101296a16d8ec10128e9d6d8ec1012865d6d8ec1010d6a6d94e81010cea2d94e81010c65ed94e810118aa6d90e8101182a2d90e81010fa5ed90e81010f256d90e81010e9d6d90e81011aa1ea58e81011a1a9e1d658ec100ff9a961e594e81015ce165d0e81010ada861e590e81 (cond (Nat.blt j 8) 0x17fa56500942110419820c842016eaeda921904bdc8d5e843f720e015e35e10fdb83804321d0e0183ba92a044a87b94b045f83f6ea2015a001de96f432a1ce0100a8732072bf6e2810fca738040060f1decfe1499ead8c97ed7a168029cc8201061b0186a76e2ea00ca86204a7730612e3314d014c842012ec0a87538045e6e1f996c10a7543805a9805a37642ed0fdca88043f728e010fdca78041b42a1d0e012ba15ee9e81dc0498fb429d082010a7421804025080415286e81c7e4057b7646630e6202a1cca010a87308042a1cc6013e2320739421a0470a3210805ce4842811f26a8002fd8f15d1df4ad46f4187e6b36e207321080429cc8601e642109045b90ad99c2a1c4201719320a0406fbdcbfeab0406f97b6dcbedab0407b4dcaeb9b0407b2dcaeb8b0407b0dcae98b0407aedceba8a0407badaec98a0407b97aadceb98a0407b7daeb98a0407be7a6dcea98a0407b3cadb98a0407a2dceba7a0407a0dceb97a040061d2a32e5e8101fadaff72ff9ac100186bdb9fe6b0407e9db7fe6b0407f3a97fe6b0407f2a87fe6b0407e16a8cbfda6a0407bf6b3770dcbea6b0406b1dcbf65b04076cdcae75b0406ad76adcbe65b040768dcae65b040766dc9e65b040764dc8e65b0406a1db8e65b040760dc7e65b04067ddb7e65b0407bb987e65b04073adceb95a040060baa32e568100182c 0x10e26a5d87e65b05ce504281238e6541090429d50601003f6a0a010fda83804cfc9e4c843c1dfc2a80060d9ad4026108417bc63e060dc025d0841061f81d9086014f60a942180428018fb6990a41061961ee992816a66250ca871805fbc7cda8c2a40063bcdf84c1fa1ed42d418786377f83a17f2064ac1872060e01828eda940904193c5b24a4eda932905cac192f0ac00ca76204329d0e0107b0cb42180402e109c16960fdba58041b41b07e4032a1c010fda87804281c57e0ca730804d63b1418ac6690e80a25fb0fca758047f402a1d4816c4e8da1cb42a150e01003f2a1e010ca8758049a87e965cda8b8032a14e01da8e65b05c9e1ed50e810ca543805bcf2bf6d68100da1ef8d1f46ed45200854210545402e1490112600db85505c81bba9ed50e8100d8c18635f45802ea1c010cba8780466696e60a842180405ec33f776076060e4ddbb6994a414655f77b83616575e300cb87004182d7b30fdb878042e9952010fdc878056948d8799afda0753218041d5086010c84218054ee98a8154ba62a04021508c100c854404032d4c010f26ed00954300432d50e0100c95330418b3016dc522808732080400fdba7805527950900182a5bb5b30cba73804bcc05b50cb74380432ea4e0187ba94a056a821d0c201087421805d2e98a8156feda62090407375b977477a3235d07aa4277ba7e8)) (cond (Nat.blt j 10) 0x50c04d1bc837210e010874318055e04a04944a44aba98842410842108050e4842813387f400183e403062ac46ee0668c036ea141065cc01b9060f08a5e98ffcc9c5b019e87bc16e142800060ecd2287a5063f9af418a6062d818a80696eb009732107aa5cca414630f91287b17c18ec6a71ae769928107c16a00642130448fb698864183ba62a0401b1ea6421907a990824113e319420a0421cc420101c906b07f08c1f81ac4186c061e818aa7f47f00670629922fa2fe0087324043ad26a00c8732804186667b1d61e6ea6540907a995064172d329540a05ca550681062c021c842012a57fe01aa4186a0875438051009754105885c9c187401be418241240639da981861061bc183717feda9739041bc036e50c17b376c2231ef00da94704197b69086414c3f6a1a01074060065903c8c7e47e05c18760a9643804ba4bb42ec2e1cca01eda6549059b832ea5e016690ba6438042e994e0187ba65a07b69902410875328054c9902c101fd19d8183f0c49819a03fe2bf08732180400032104044842f424c842010ac3e4782d0183d6b96a083ba42a042f807ee1bb73877f062c59c01839061a5a8050c70fe00fdb8404f859f4183a017d83f82a1c86013f101eadcca506c12b40f201fa19a8182b3b4062ad9e83b08fc03b6a1417317780609018320f70e33bb753942b042e83f61ce010ef (cond (Nat.blt j 11) 0x15e51c63a60699d1f81a0192e31e99cac7d051eb16cfe62109051fc4dccac3b94e62b044840452601a68645a1626101285c8c190032a1c811210ca8728044c51c0de81978736a3992c100da872043fb61e016831eb06494df41879062a818713a3112b95e64b055c5206480516157f33e23a2000648c19b337b58f8d3b17b08061dc18a8061bce841d4842012ee5a10ca952804a0ca85280548d4ca506c13390d85328043214ca01248cca13a2c0066b0dd01a3546c1b913af642109059508424146c068dd2d4490b98025504c12e70ca953804361506010c8543804fb88b363ae5681132eb9f64b0773faea8101dd42a190e013696f21730119c1966272ba9e64b046e432a50e010ca843805baaea3992c12e81220018b97a42ef52e0098741041a2f061d419fb3bae50c6415666a47f200b974504a806945c49a803995141062c50dd0ec6c45a40321cc810c8753804590b843f71ce012e60feba8805b807f498eea7996c10c754180431d042010ca9548059b00777066941a06061ac5adbb418ae437062a0e063b818be164009643005f919a14e82e440087434050b05e59dc3c0197b12e0f723a26e7e5da9fe6b0400668418676e90629018aa43316706400fdba404913f0b5062e54d9f8018e9063dc18b30741260cba948044a9acc4d5bcc4cc26731301317fa36601ae90b8785b9818a7 0x53cd3bdcea10a81228065e03721ce010dca73804dfae1f992c126b2f7331a3c842a04369d020100dca320489c3fb68e01dcfeb8a0769f996c12210666f60670659c04eb76d0c2a01b07d85b01b45f440679028c1b93912f0f98dd9ce41bc1c06436789c86c4bc06d0206a957c5cbc8c40064a1db13a829c372a1e010a106a1f416a06b17b4ba3e43740ca870805cd819e106b06c06d0d0cdb26f1ae2ed1b100feb650418fb0a55234e00aa065c01b819ddb48b46b8199388db85e802796264bf06aa01aaa0a92c69402ea1c8106791da53065b82ea50e012018e1063c818b9ea6321904fa81acd5b9065e01968065e979e16e98e8106e06f0772a10781a80feb878048b3fa9842413254a986c1b8ea95a0402707615fd0a000ea6430488868c2c92de52e98a81065898b616e9928106906a0c85428053f436150a0127795ba64a045f4193c222953a62b07aa7d92c1d8ea95a040266737066c81d89b0ac01a6d5b91f96f70a917b46046247017e285f032d0c2011a2d8ea94a04ad8b6bb1770ba9548047efaa7d96c1012b9cc12b419a706b4524c580ce4ea4f4a70712692ad00ba84704fe01ad0c83290c201201a666e06665b20753208047c5299bbc19320d84218045cc5c802ea15c1d8eb94a04ab4fe45b84f9ff65430905ac7ae7d96c10648407274a5062063065f8824a1373a0476126)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x106e2e41fd0ef0a853280419ed66c0019be566069ddfa419c19f03723f407d2ba069b42ed3b037290e011293631267a45dda83d81afea8cb42a06a32d0e810da821804f382a0c86015a00f1314ecaa45a7cb43a04032611810630643650651ee2b71f443bec9f64b04522606653a1c801f8019a00679c032a504140180184189d6a50e812b71f02230f20a85428054d818419e2062b85e64b07217992c106d0dc8538040066e8190198ac01ac3b4006591ec10dc9d4006bec19671fb0fdca58049b4bc4ab4ce4fbc32550a01b97e64b042e019a52ff2673bd26552f4370a5321804193f01033b3bd0662a352306c8031d086013380c19612680f5330a7c943a043c89d549c0065a5ebcd066d8ee818c03b590c13650fed988043b8b90ac84068cca90cb032508601feb94290429dd0a6619a419ec01ea94a01af8066c43721c601503721d6016666784ff4213b10a326d1ed1ee0a4d94e62b069f650e814ff249fc50da853806a32d52812ed4ad47542901e8c196352132c3ae5c9d03913d01abb4a836233e0da843804a0a84318059ac876323b1bf33e00dca72043729d6012360feda78046a8a8c9dc6c0e9c1e47910953c46ac1d9c98197707700fecb504f0fec878043bb21398ac100196f4f877a3a5391fccd42a10c2010b70b9065a8ce17f4c889a82e93a9bf41d08420122823923c5f0 (cond (Nat.blt j 14) 0x1069a1090182312d481a2e1035e338dda5e64b04043046a068e13903065d46944e06900375461469061883065d17801a3787a954a044d868c5c8024aa8e52bb54e62b0763ae9681feba96906ea798ac1dcfeb5a05532a4a81180067e16b1bce1e950e8100dcba50419fe00dca560419ff0dc543804b2f527612c5aa0781c1a683f23f47f308542180436150e014e0d8eca5a05eab2a798ac187a921a04006a914c049c66fb00ca943072a7992c11360690feca880404a66ab065e81a2e87a943a044e84fc5ac0067e828c1a2c3ae4300b92f6166576163742b99f58d5506aacbf0ea0e90d801c819f614aec1c0af02ce97250a812e50a5210804197e679442a1d4a01290ac057e067d84fd0b02d4ea8bc9944be01b819f206ad85881aa733c00ca953041aa40f252364dfc188e8c032a104107d068995c02a18bd9dc82af2e31ee5a70a92b0068802ad0a02b02c7fae506410a9410804500b9544042a5506010f4f65410904057b0fd2ac3640019ed076067fd08c2b0e84ba5020bbc03ae50c1dcfe98a0403fa5141133062067d04d8cc8032a14c1069e8cbc196f065959d032550e012b00f7472067d8196667512728296e1790ec107f0689c19e56665610f801fc44c8db03721ca0107b06966256753f0a7210804acc3d4029cc90166c62c065a5988c251cc37214a0106e0da832806172d0e81 0x42a5c86015ac2385b25023fa185a00065dbf9950a4168f80dc2a1f196c100a873404de09180062e01b403990941066ecfb8fc81a81a677ff3bc1b26f9095410807f990424121decc5d082810da9738042a4c42010a8310804793c641a06a3724e8106e0018ae23336d232a87d65b0436a4c60106bda9e65b040064cca9802a5d101009742304c8c02a59101062ac32a5ce010ca931804d948a8321cc60122887ca54a07995082413bb001a76062acec81a3d4605a62e247206c952912b06fd7e14801f01be1066d49fc18a3069b91c15a10066c41a25067d84e4e98d94798cd8d9c18a57710ca97180432a5d60187ca93a052eba932904d943e1c4201161f2a568187fe65a07aea55241066c53f80069d40261cc41008753404e009753104feba95390432a54601001a673a3061f0acd3c419a6270061d01a3f5391b04615e947d3ed1b3da9e64b061f2d0e813a70da9758041ba57bb6ad87cb54a04cc95ddfc13cdd650868146000954230436a546012b14740d875180421d4420187da93a05464c828153c0018663e1191c4aa82f81dc3c430bf36b7246205bd4e51694bf161067c8256b16270681cd81a31128173068cc5e85fc5ec0067fc18650be4be0f04e4067c4aa96f82b02f5c8caa4da85811b803721c811675bb0755fe0b7a87d64b043fb6a20146d1a34333bda87cb4b041a78)) (cond (Nat.blt j 16) 0x137e065b129c325d0e012e8a97e64b04a0ba25eb80468064dc19612211f674ba61a054ae986811f5529741a0432d482011fe97ba64a048d41b2387da95a0418bb2e00cb752805d6e99281010fd6847d81a62010f81ab906ad4ba3a9bd0ec1fea6409042e98ca01321640b040066c42881bfd064d002ea51415ee00ba977053d4196635cd06071914e5d0a810ca7428056841834085320804ca5d028102e9d08641732063d8029d08413237fd3af37f6785fe83ca72a04cbc243b3f12304f30018fd16437f00dc832053a48c43fb60e011e2064bc8b8006c9c1aef2382f30eb7ec097421804d817900321d10185ca74a0419390dc8518040063d41b2242c2f14f02ee33c0d94218045a41c2c06bd4193806df85a19e930a933f06c9d4550c5723a42f17f5e306a9070c29cb36f06afc1ad19c02ea5d411d6f8006ab018f22ee0a749106c9555e11403b594c17e506bc8193506dec5957e818392a01819119365f996c13b0068781a4199d0af060a8d973a0406b65e132243d42706ae40065d818f706706f8825d50e010cb7548041a215f4a9cb54a041ab50ca93080418f51fe009430204bb3adfd96c10608767add28100197106bc81ab42e14e02be32c7b90942108044e41c322a62bf0098751053b10d8ca5b6690095421041dc19ea6ccb41af500a9544040325510133b00742120402ea55c1 (cond (Nat.blt j 17) 0x100a65450550762108050c818a0060981af706bd48f8fe4e988f549cb8c4c81c2c4b91f6251affa988641ea7f64b04906f8c8f616e98a8107d2a9066065ec8f81a41bb295ba63a05d903654ca0106ebb67a9d681339752a61b04ca81b01b404ab073881bb3310a81aef2bb4f5072f08d9ee01ce006ab8197c06ca92d46a03254ca0106c06eb1d2361af06eb937ed066edc012a419a20738015084201427061d4fb9ea41aec4f24fc072e48cc1aea06aac984206eb0e72d1019804a723385ba61a041cc8d0197100197e065d12950901b737f40cb7328041b647b1072ecc23a23806f881ba806585f9c8c89e5673ba61a065d698ac11220d8731804d01bb5280196f072d41aa3072bc197106fb01afb502d4c8601005321204ec802150d01068cd7948c41b3f00cb850041bae06e8019af369060ac036e1481008743604af4a0fed85804ca819aa0fdc858050c063e26fd0d87428041928273542ea50a0122f06d9363aa5e81973a62b040473065b0196406088ad99b41bbf064e0ef818342373b92266e206da42ea5d20167c065e48bc0471069d0306bb0ad0e959ad6e41b3333e0c87428041a019353a600fb8990183c6ad3e206cc4cf0046e0659c1c60069c50a0193f06ee01bba085321805a00853240499899418397bf06ac01ae706ab819373b21f627c0eb0852108051dc406bfd08c1aea 0x1381c819ba431620b041c3e085310804eb418f437f06b754ba2b04006ec419f84ff1bc32f527525071c0a8819f000cba75041c6a074c5ed5dbc48c2e9d52012bb06f95d6e98e8106c84be4aefa9fd96c14e52833a7070dc1c2b066c818b61a56e98a810019f24f97667b00fe08753180421d4860163fa988241065531620b0550d886c1084310804006785cfd3c819eb3337a90f7566071ac8d54f0019484c1066801960005210304cce132d4a81064b9badbf4acc32d0c601110e10e50d1d85be81bb4d9ea74a0500e9439751a049fc1be20019ba138232177175062a8af4ac49f804ea0678c19bb0689cff1793fa99424123a9be96c1421650b041c217a0fa52109050c10b1d2e94a81001aa34e44b806b8d4b94e11f01ae7066d41c304936e02a02419a37352a210fdbfa994641fea65290418b97614310019ba06a8138419b03d00e675ba62a04d06ca81ae542f47327f32f73972600db832065ee9968106eb82cc1bac36a06b0d87548041a40069ed2f019ab066d419ad1d1d0a2cfcd2c01abb06afdc901bb02700709801950c8117c20bad384fe14d4fcc036d4d010c9c41bac060ac9c90a51b4ca5c80036e0c0106ea42b8d949cccdc19e007a12a0dc8c0066c5dadda509c1bb80628cd9032dd4e01335078001a75066952d819af06ae41ce74700669c032e9dc1070841cec073a81bbd))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1069ea1ee952810f9001a60567068e1806f981a6806da8b128142a81c2d7b61034b1434477071dd1e818f4064994c4ea8e81d84be91f7236e52815b853c06d940068f9ec55952ad1dde952c043a73a83f10723e3015901b237b07b1068d5506f8c1a6506d9c81250c97548042981c297b24fd06db82c4e9caedcf5e8cec402e1d1014ab4b5c9da65a04fb41a723bf3a27b2435210a0613254a810709e54ae86c1001a3653d381bbc068f81b60068b82a1e941c312f1072a4032dd48100cb754042945800325d5817a406495fc48dc1bfa0ba975804ce82150c201591d4bbc1a3d0f6c8db95a04325d0a010ed4a7067fc192b107d91b8184de41bea4a5437210a07aa5c8641100067e001d084c14a10609e0f25ca810019ff530068a41b33068841edde01c242e4074fc1d6107c5244e806cbcb5a4072a49cc1b419cc341f52287c0df419f532c3730fc0a0101e9de9d4e98ac106fbc28c3b436550e010f92e507080052d06efc1a26067f003f72d4106906cbc19fd07777407080b8061ec067c432dd0a01074e8c9f6dfd92c1071d819bb0b5070c13881841dc1ba5074ec54fe06ca4f0eb087542804ed50e41c39070a41bf900db87005db8be8ae40527068801b2a067e01c9dbc1bfb2bb4bf4fb06c981d38fea63290418c1d357401950dc10065427041c46085431804ccd4a51801abd43b (cond (Nat.blt j 20) 0x1ea63109050d81abb06584325cca01072ddbe405b865c99ca1b1c021cc881468008532604014c84c116b0065324041c2da65e43b04006d916c930076430043c15a41c3006ac85a01c65501da706a890edc841cfd302ea5ce01071f803aa5d4167f2c60c9753807a9d4ca4100a753504583a9cc8641016a99cbaa5d4a414be007521204fe4325c86017ad01699024f069dc74306f46f6063d4183313a3f73f8201cbe101ca0ea65429043f8c55082813e73f8064e4006bf968dbc41d90c601076430804188c3e43f5064d805a0069c41b3a073b01ba30eb07106ffc1aa10641617900edea65329041c796796e914423a9948641206975ba2b041c6b0718dfb0efd398878fc4f8019320018357fd133071a99b0057b06df83a01c7542c4bb065c81a68ea65109040579673071cc1cb3065c8db82e002994941ea65209050a01c2b3ba0c4b8ee599d0c5482c107190fa8192b01f89f910dd486811230a23bf317520a04325cc601015c41a6a06dd01a62544c81882f1ee41c653253fc0cc981a4ff52841c714a4060894ed5f4ca0eabf994ca4169598056f069a01b7a069801801bee069c01b724c4c0d0b2070d5ef92d49742ba1b052802e5ed81c6206aac1cba36b0054213041870062e39950864132a070d15c95e95d8f4a906ed82b12ed3fc1c2083c952a05ec403aa55414bb070eba9508641 0x41ca506c9c1b9d981ce6778065852d01a14c9906c1066018901afd0a5774772081b81bd5912d41cf406bd574b04af4ae1e90c79d2cc6e92c819f37681e4001bb5623581af40a44ad773073075bc5065c819f4074073c7fa990641063165072d96e81ca106c8c6e41d7aa5d0641067b0c9d042811ed017fc2801af0492a801950c4176c073b92a91f12a1db86c83061a05841862127073b018ab46f47000a6425041e91c419b2176460001ca106eb97f01f41b065b4071ec1afd1b300fcba30403fae9c1071edda86b81aeb4a4072e81b7ae5d0a417e3062d02a11a91ad4dd086812340f8017dc1b7206bc01e1d9c6ac1ae8282e994a014a000ea645041b611bafea6429041d90820106280187e062bbfa908241073815844f1d6e90a81134521640b0425d48601001ba006b9d7b81bde53406afd1e17061b5fb890c1cf66e807353806bbc1c6d5a634bf542109054f0006ead7b151c186d072e9fa81d3874186b0076520049463464071fd68c1c6a06bb0325d4a01064ea975490485d50281327541a054d805e63c186306adc19d1c1cd11dd4989073c8357e071941ae739c981ce4191881c63321540b041cbf43d01793fa995241ea6f54b041cbc070a005e106588193cea641090419cc950428106ab10e01cb9016f9f72c46f1c183b72efea65390402994d41ea653190495730bb070d01c3a)) (cond (Nat.blt j 22) 0x1072edb840070a01b6506dbc1c43881a611e0065c42a5d4a01067888559a4929dcc19a05922cc8c1d6f067987196843745fe6541904006c07595cd4193a87a953a056c819e10ac07581ce8035f94ad96c4ab819e0001c2206cfc2a4c8201065d819bc0c8320804e662076320807f98c864176a065dcd240372a0012f9066f01d3d00ba83505ea1e88196f072bb994c86410da320804036a4d01daeb93a04aad0e42a550e01001db7a8cb53a06a2d50e8106f8406819b2066b81a2e073801b621f86ff38d06fa81cab142a0c82010c2276289dc006edcb5e306cc9395a941ca33e201743d2a8720066b5ec95f805890729c1be629cd41cbc066b819b0189cda8d7841b3046643c063f1bfcce999f994c82417720ca932804ca504281329541a053ec0101ca2068956fc1971097919072069f53e95d58f80068916f83072841cb67a57ab071ec1bba32287c953a040068881cb406cd87b019a872f725156f189d6e40067fc1cb306cd429c1a211eb5b4096e1899bf1c912c81c7e0019fe5b3077e41cb206cd02981a201ea07f066901d25064b019a606cb8329d4e01081c7c4b072810006de0a0a9654805be81b234390084ae6f76f16214255b306c880201bab00ba643040181bed00ba623040101c3a00ba6130400c1ce4002076d8062606bdc29ddd12c01cf6652c52c894a4112dd59835be (cond (Nat.blt j 23) 0x1101a419a36e20785f932106c8436a50e0170288197a001e9ab81a2b076b01b6d0f66c400206214768284058c0f21c1a2b076b9a0fa06be54d81db2071841a29076a819e3068941d4bb8ef19915c9a80182c4ab001db106ae3f99502410722fb013243bc407bc80150854158207006594be54c01e54bdfb81db2002b111c3b42a5cca01068941da8503d01af3634076b01c9a983f81a230769019ab066fddd02073d95b0bb5fc83076c14b81a33002a9dcdbed0d13852921ea54a8143266c52c0da73280419a23bc0dca72804006e982981b7c0a80f9069e07dc19a82d9069e82a5d0e01381b1a8019fd075f819a5067e40214c841067f81da17a306ab8197452a77362b00875260549c3983b1db01da8a8db97a054941aea0da952804cd81a292e332747b72a941a076bae5e810cba72804369d4e0176a001b7c07c075841b72141a6e1ed066b81a705e9067c01e656e57612a02b02a74b506a98196c76906ed02fc3941c81ae606df81a20281d3d0a8210804b00a83240436a4ca01741ba958cb80070bc1e019f0069a819ec06000a8634041e66081d3806106de5b809ec1b4a89d90006dd81c2f06db01d819ea41d67145277b066a1e69332b7790cb32080419ab072c81a671e6067b41a695e214e1ea5f192c16bd06e90ca5d068127e0da9538041abc06589cecacc007106695ed2a72d0e81 0x1b9e654a049001bf30659c3cc1be9069b41d647e40607f42a107589de83a81f3706b9d98019fb0689c1a670bb63a424069a5d077a0ea1fa81c231400f00f406fc83c81be8201d7607cd81ae663f067e81d637f30087424055d01a6b7e2799fc1dee07581df01a2b0cba43805de42ddbac1ae2261068f81b36101df57e70a9742805ce01bff069b4e901d5800a842405f84006f8c1a6f067a7f994424106b3383a1003a43b43ac2c9b994ca986c10cba538041a61068f41b84076a93bc32a5ca017b10618cc082dd5a82d55ac182b075a80077a019b307b5f16f6001be606ef03981bc1de70ad6e1068f81dbf06ae08dc1a6007638307a066d1bcdbfc2a58a8036e9c0106cc50f8cc5206d066ac2cc00e60e406ee82f8c0670747d5a41b41f2d0ab6bf137068f01dbd067901a3e077844b41b2c29cc41be006ef8036e9c81a8dba7a040372a18143a3c613f990824132272a641a05588196f003802f8abc1de3061067c81a3272f3650087326055814fde7a63637400bc42a3e30699947a5001bbb0bb2ac076c0032e9c0106ab99a16e15eceb0006ebd466253e0620a06b4068c41db2067ac19ed068b41aad07094507898db8036ea08100dca8205c881ed994fd9e067ddd068f421200f82f966a7283a933e001db706a06691b8c18315fa66906c882f800b5065781db607c6b0068b41dae068bc3))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x14611a72f206a84371d4a013d7a61f2e968187db95a041a3000b9537041a3106dc453b737d5610a95328041c2a068902a837294a0172a531a051004b5607da41a610ad0b57f60be5af077b819c012c07089fcddf43541f68069801aa63a20629cff4ff1fd4ec9be42b11ecefc1971525528069d81a2c43653543852c01df01a3f06bfdae5af8ff4ec80070801a3e06bf81e773bf074087077fdc8c1aa06b86bd061fc1d7577b3fc3b1001c29129481f6d06bf59d81a31068f5dc8183a7ee09753280419b4061ed0d5dbc1873067f802dd4d41075c81da922e7782e406dddd72d0e81068a01ab2a8c752a042ac006fe81e713b906e34a0075324042075b8187a061b90c1da8006fe01e6f3b706c2018bd281af607e070b81ea046c0feda580403729481241a34771d97e64b0518a972d0e81a8d975a05ba80294c9014293f0428069990980101e2e072e81a2f06bbc01d4c8010ad070060d418615af07594cdddadaa1ab4fb0e840075ec1be7061801bc00f60fa06fe01bee0f807cf01aec665068801a32241a72077d41a6606ba89a4e075a41d67075f1fe5e85e8da98606fb01b3e08eb41841ddfadfbcb281f9d841a76003dc3e41bf707cec1aeb664067fcd075a01d7b7f81d5e81a6f077c0506fac1b3b19caa546810797eb0da7428041a6f7e60620bc6f0077c81c250717ec077e81dc1a77 (cond (Nat.blt j 26) 0x41fc1af0079cc1aea623063b418bd1e836a4a30ec3e73ba33306a981b6e17e0075322041c6f06f06ef5ef1ee9c80199dc018be3b74b83fbdaeb95a054aa506810da532804190187f005c41a01e81faf07a801ea406b941e76079981e3806b9c40639818b4063a82d5c917bd899da9ed018ba062009532204183913d0f81393bc76be65f43b0448c1ded5f15f20019e2071901e6306b901ae8079ac1aa206b881b62076e41df0076ddefdf941903b5d9d38d16e83c1ca620cac7811e9a2fe0dc850804bf363ae5e815760d5dd69c372a160106dbc016a16c57957c85a943a0432ea1601001c67167078f01abd076c9d76007cd1ee01db0078b81c01fa306b841e64069ec1ab332e157b17f2dd7992c10614dcf55c373fade816f00719c329d4a01060c51f5ce55cc0066dc1c6316506af41e60076b9ee81e3806ae590e206ab436a14a01077901fa606cd9abc1a6a141c9794bc1aa43e1d0e010d8743805ae81a41f7e079bd5dddb447b1079957069d0e3c02a1d4417ac3bc068f4f068fd3a01b7f0b84d1ccf94ead5bd0070e41a330b9452062001c34160078cc1ab4076a5406707df01e6d57576b0cb5328041ab7078e9ed1eb81dbf078901e62501a7106ac4183600a87430769f992c10b446f401fda88361cca010f87328056dd6f361f992c187fe64a041c6f00c874304b95ecc03721481 0x1071e01e6d4737bb5b7437079ec36a552013e4065c1ad4ed01db73b73bb001caa1aa07fb81b7e6f706ac82845061bc1cba068d82132063b41df57fb078b03367001ca91a906c8c2804072e43d81a6f0b206df4186e063f0df5bd84dc5dc1bf3001c7e072a06a01fec06df1bd41ab00c186d27a072c01e2e60de42c41fe47f13b3061d41fc1cb8072f81f71072d01f264f206af018eb139077c41e69072a96cda88194f069c01aaa36bd9eb75a0449cc8418bc001e380729869963770af06de84882b91077c5fdd3a41e2e53430ca8706ad092f70a41402e9d5c15a106a9431250da9728041e018b96270698001a3078d41ca34c2ac2b060a157f2f400b9757041aa20a7532804732500b9737041aae06ad0b077adfc41af407706dd03f138ddbd2ad2c41fb8078a14b84f01fbe07abd6dcdc41fbcda9e63b04fac5b05883d8017e071f8e103d01a7006ac89077a5fbc1af207506dc83e9385db52a52bc1de76eb0789850a636f0a707f881af8079ec1aa4975b43b0418b63f54251307604234d3d474b133a52a731a041a7e06e101fcb001c7b06abc607799fb01aef0722c1b6f0f74be76a4a64ac07791ba01e23eb7f64b041a640a20a307ef81af4079dc1aa006bc01aaa18facef81d1cf50836badd6813c885a973a0616a50a8106290daccd01a45fc506efc0073d41b6a0f2181a6007e06d)) (cond (Nat.blt j 28) 0x41fa206e069c49069a036a1ce0107881fd56a028304a243e77400c8734058c51b01a60063e818e006a63363415ed5dfc1a6a632063e022b506dad8d52cc01f806ac818e1c7da95a0431d50a01007d54edeaf1f6a5281066c400699c1ea506a1f31f5077e5fb81e7900dca91056801e7a0a0a0c066f41f7956700dba9305aa431cc86017aa632469c7da93a05eac18f07290fdc758043f71c60100c8752040321c481063a81bb1727066a01a34c8da94a05c9c19a96fd0c1df84ad5f2066bf236e9681007a1fed2817c01a60001eea068ec79de07a981f6e5d306ecd8064a836a1c601604068f018ab0da9718041898d99f589d0ed4cc321c4201060f5e881e3e001cb9079dc78da3c192607fe41ff53818b400932120436a4860107fc4e3d9f1500da962041fab07da54a933c1829073d8f901ce807999eec1de6060c57ddfb4a066f4193337b00953230402a54d0100d9534044079f81cbf5e86b7065f8eec1c355e15e009754280418c18a9586c9d4ed0ac1006e818a3a9cb42a04f99ff81c31066e0255086013e3066840072b41ea207ae81a2b386dc1cb707fa436a50a010629c2a4c8601063e01fe50c932180403250d0100c9744041cba078e1eb41db85e906e800260c8410c832180403210d015e33ae0739cec036a5d20107390364c860100d94340599c1f354f62a9061a4186f3bd (cond (Nat.blt j 29) 0x419ba1ae6f9064c819fe06bd401950cc1081bc1ee6060ec51a17f66ba6bb002d88fc26786e436f601d776e5064a07b9c7fb11ed59060e81b377b768023e0b507bc01fe5065064f51c018a90c7543805fe7f99086417b25ea060dd9dc24b8066674676008ec192467706bd4bdc006ab81eec0b123a0ad06ac13891f82dc1d01a2507f856bc1ef70a1c01e605e8060d41ee0141a41a01aa706b881801d727b23ea68372010fd41aab441aa564f342067c5ec0a20dacb46c6b5067dcc75a8c007bac1aad0b0239078fc183407afc1a1f4e147d0a1bc2b01aaf067075c5ec41cc1a243e985ca93a0580fd853804fc81aa8381aa2281fbe5ac5e507bd003f7290154b06a8dbf32b6a4e8100ca830041abc0b13c1a2106cb19bc8e65210907aea54a41009752105ce5486813616ab462e6431090419ec67848066d4aa06a99acc022d4605ac067a81a7463d77d6790028c8b1fa0ba1e88192d223063fc777c678667eba92190400a122a739542a0418f24a51b833908753080447e477e539210a060f2a4a8106bf802254ec539421a06176a528106780007ad08881e287fd07aa01833075069e10069bc8074e803f721016e77795af0a0dc036a5d010da74380529d9067a81a6a1108419bc87da94a042f9dbd1ec19bf6a30feba78041a75639073001cdee0adc1b6e77207bacae41afc001ead0721fb 0x4007cc09f03cc1d72703bc1af20b60699c2f5a1e9069dc46be06ba54ac19315f00ad060d99d42b825ea0c027b065f1ac9fdc1868061902d14e41ae47b7065e8193607d902b97f988c006bb89e8197b6b10629c192f6e252b5e9667065e5995ed8ecc1ae3073c01c3c068c43c01af206985589a8c0077e03c09e571e6069d01b23643b01aef07a07b4bd5801d0c481070d0c076c0192d1397e87e9068e4406fe0d6af0096540043b41b3b068b90e544281346ac19018717ec6e207bf1fb81b6e0a5071001f29075d41ae90ec075ac9d41f2b7e20af069802d802150d8106b8c021d4dc185da93a04021d5081064a9fdd0809064b10854bc186c5eb6620fec75806dd398ac1c74e62b044a87001f2126d0e006b8cb1ba281ff407407d90d4b10ae5ee7e76a506ad019345f0079060d9a9d4ad7d40286e41a670bf06b881b41b93d01da4064856a44b5ef1ef41925068b54cc1ab7083890c81ae46f1001d6126b061e01a226a7439521a04183fd8eba7a04371d0e010fed84805d32d4a81072f1ac5aca136a4a8106cf40068fdafd2dc1cf4063e5ab4007d982e898c1d390d3ad29c2d81f41a2e4ae07c881934068819e9cc92c81c294ed7f97a07b45a9062f018e05b10dc75180539dbe9191af4fa5a77e072c04ac192b06584196d3f11f1372780077dc2e09853a52942d01ec1a2c4ac21a8819b6))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1741be01e873b141bb02018b31794fc46677006aa534b416d0b9560060f81b2923c06c9d7d41b600ba07de464751ddfc46e3070066b419a53b70abf6542190402ea54c16a5001f6906ca41db512c2b512806cac6060bc1ded060ac3c41822681bbd1e57380097211041bac1018af4f846276c06cf0183a06c8d7c6172a4a81470fe65219054e81b234230720f35706e16ee1ff0a506ab4196d16d405b8007cdc18290e00ac001f6407cf8ac049d507000ec643054dc3a41a7a0f00a0d819b0381fa60b6632065daa1f192c118282a00dca84041de5c8da93a0418750bb6e40fd56a6ba6bb0720ca9428058cc4841d636be6e506ff418311750b406bf03e1d4e01066a4006bf44801d7f2a90a0c019aa202c019707610696e0062d8e5314ed6f162a00c874104193d531064941aa306ec87d4281adc19716e323710182e7fe06be41a7d063ac361d4e010a01700a14a306dfe0f6a4a8100a941d7b0fc2254e906ce41a762819418f652d1220bf069c01d39073f5aa01d3b1dabc613a46b4343b651d72d0a8143f0dc7538041af4001d782a20f91c18818f30bc069b4282906f981aef067dd4c401cc8401060ec28b767a0d87218041d32073e1a91a8c1d385b25b087cb42a041b3707eb03a98a419686ae066c88d47fdae81868074d5aa57b819ee7ba06bb81a745bc6a885cb42a0436148601 (cond (Nat.blt j 32) 0x56d81aa23f40758d0e5c868101ae419b806ac96d002ec077b01eb227b06aa433e9066a401d9080107eb0300ba85844066bc4901ab553506b9c1a3d4a54bc06fc81d260e77643f1001b3d07df41e682e913f06a995d01b610732780d3b419ae00ba973044884a428b30a1bd8f41e61077a92dd395bfc18a4004f8b9c1de706cec4e85914ac3a15bc1b3d0a7064e01b18475061846a1dfc1dff06ae01b7b289075ec1d3f6ea075fc61c28f507fd04c819b86f66eb0bf066c099d2b41d7d3f8141fa80cc062f818bc064f1bc41aa06f22bd47706ce217250e814a1001b3913c2e50c1fa6529591cddf4706a075f44c019b66e90bd066b8295bd01ff2064d81d3d73cb42a044dc1b3a060f9bf8181bbc00778c1b3713a2e307de549d447177b141a01d7b12e066d1b9c2ec19ac07fc028c19340e4160075dc369c8601074ea9f2d0a8106ac8413406cdc183b0f05af183fb29e01718e8006ccc1dbf136076d4afd48d046d77706ac0032e5c0106d984c41b34060e01df6060ac18c1be61ee17f070b01f82fc3815983e81864060d1d841b2d06cbcb5fb26206ed994ba3818b91c3b40372a4c100dc97405a0c1d1bac8a41ab7065d419770085426051e0a7a26f73ba131070b40066bc19a706aa5bc58f018e77a1a7cb54a05cf81ab8001dae06cb01db812f2b812b06cb89060c81df0060b83d01825 0x106352d065c84061fc1ba906b885a828f407fe05fc1be356206b801aee0952108041c2a534065b41be607fa41832078a80329d501001dfc07ee8c981e2606052a078f019eb065bc5801af10da93080459828f00a2b99bcc0749c1be9067b80254c001249c419f5201d7c077c1ca1084fd85a436550a01078ac19f007ea44726065c8216316b07f901e2572e2f91aa074bc5f400788850095210041d2b077ad3a0032007881a065a4526d067c4472416513a1c1ab700953200419e806ca01be113f470219540a041d28001ff02fd089a81aba067b84067997068b95f419e213706ba05999a13fc5b14e41e25063e01fa300bf01dfc06dc03068c41ab358196513606b9d59c1b7e060fc1de606ee82cd4a10c41d34319520a0402fa077c01b6e501a2b06abc4d01ae50a2859bcf267165281af5076c81af70a3f019ab2029c2a52a44066f41e2e00ca973041e2b06d5e87614fa077fc1ca9d8ec94a041d6c6e306aa4006dac1fab2f7077b44c41ae20a64a6441e2d404e028e20a1f99b0036ea44107edc1df80bf081ab5060cdb84ee1b8d2981e2072100bd41b694f9078ac1aaa39cc018be077fdcf46a5b881db16e00749e1329ca8100bcc5a4826006bb802e55141301a230097430041aee13c076a41b6900da9540436950e01078941aa420287607fa9984372a062e01df962c064b019b25b5)) (cond (Nat.blt j 34) 0x50941aea010901aed0108c1af4010881b3301085b80042006ed403ff06ed803fe06eec03fd06fa003f8754a62b0403f6070bc03f9073c403f86b600fdc1ef300fd81f2c001eeb6aa001eea73e001ee97ec00fd01925001ee72f1001ee657f00fc4aa003f00cba7480403ee0cba54804007ba97d8007cdcf84007cdc2a195201001ebc76d001ebb5e100f9832ea0e0100f90192d00f8cbe4007b814c403e12f0001c32060980070c43ea10e01001c2f0ea8438040070b5cb80070b1fa4007adc1924001eb64b3001f340a964280400709dca4007ac832dc86010089c88402266e2008946fc0224065a002230619002226ef00885594022006390006ff03210c201001bfa724001bf94ba001f6a4f9007e8193a007e4183d007e018f7007dc193a007d819250028346f800283200edba704037d00ecba0040079e42f0037857c00ddc2c000a0a1c9000a0a46d800a4b8032a5881002930063dc037300cba5204036f5a800db802ea5541001e6c43900283057f001eb900a865404036800ba94304006ee402ea1081001e6400cb74204006ed402e15181001bb300b854404006ec402e1504100282f5bc001baf00a843404006eb539c006eb0021d0cc1001baa008743104007bb4eac006e9c380006e9802150cc1001ba4008543104007d8c01d884010068c2b001a2003210204007ef4680ca41e29 (cond (Nat.blt j 35) 0x10759c05c3a81d240675ea0aa903ac1cb70a5841fa40a7a81dc1cfc0ec072e45815c43a0196d741872627241c3f07fd81d6a061c070a7185069948bf657992c10618e8f654a81068ac28d407de01a3706abc9bc1d3e06acc1a610a97538055981b360028ec066f81ff0523001883960ea54a810a1073a83941cb10e20a7801f7c069dc1fee106ce8f254a8106ab81a3e0678819ef068d800a9f0186a0659438c1caf06a8419e10c1f7a068ac0321d50106ab000e00854208042a790619c1962069f81868181e7b073b5b0f60a8b925fc0e0072b0385f801aa253e00d875404ef07d818e106cac483a972a060e9d4a81074e01da80a48c0187066cc1f3d061990c41f65072b02922002a740a8cc197e5ba0bc072a42e83dc29402dd500100c7545041da800c875604292407dbc1f61061c81c2400ca83204372a0e0162f0029bb0e00a7fc5b82f9541f0bd12f0b60b40972108041ca2073841d2d7a512b072ad03e2164070a059485b3074ec1af4101c260dca538041f3462b62c067ef236a568106bf1fb4016a304ac2c01cbe156c01d3812834ec01ca80a6dc2c81c7f7a26c02ea1541067e1db01af2008542405bd97adbac025484c1069546a0012407290913d13e1270ac1665c1c756b706fc5bd13f0f6e9379068061e069d4010ad8f4042a6e5010a41973010a8bd80427069c00426060d40 0x1077c41fb5069f037e62a906db01aa4072989b81a374253727eca3d872a041a770e3004a41cf60a68849c1d3912507efc1a74a3c872a041fb0068c81aa1060b89adf8402c0361d401126073cc9b83614c2010618048c1d3d623124073c0297a07ef42a230b0074d448437e02a3141b6606cf01a7e0a0bc1dab076a49a01d311c1fce942f82be8f5d4a81150857070f5c001fb9069a8032a1cc106dac19a7004801cec0a5d81fb90a7fc2b03fc1d31121073b83f5ef09fc1b6206ce01a7a0769c1da5264074b41af63a10c2e82ae8f65ca813fd4cbf42fc006a0ff073b03f41fb97237ef83a942a041b670b9003ec1d350780fc073a01ce0061dc206b982e01a6461ff01d7b06af800f8072fc18760779050b5060dc021d51c10fa07398297007ecc3ec1ce8263064dc3e41d335f9074ac19f82a0069a03088f81a74069d81a25069b00061c9da81abb003d41cbc061cc1de1a3d852a042c43dc1ce327d0699419f606dd43e01ce52600f6074c17d81d2800ca734068f214a8177200dc853048e09cc1a6e01f0f2074b17c82aac0f3072fc296907eb029f207f00eda91041d230f3073803bc8d85e64b048d43ec1a6b062ac28f6062c01b3b07de01ffa069b419770fa8538042a14c201069841a71067ec19fa328f25ca810819f4072c81b6c061a419f6075b41aae003b81cbd537210a042932)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x419287ef73d063ac03f6a10107ff01d35072e419aa063f4ecc0078b4296907fac5901d30165074c85843d419ea0760a0941ab6069bc1dc2841c01e01de30a1c41a6a06c98186400296807fa85901d3116017d12b00a854504282306ad01d01a6d069b81d41fc1d81a68074981be0062f41a6a077841b2201fec500eba870402a15041124004f41d7763d0abdc1d63075bc19e00b0063959e81dbb10a888b2e97992c1ba8e65b04a0f80029c4ec1d270a6c41ff40a8e839c1a84e81ab5063e81ab7081dba076075001af85aa069901a31cadb95a060f294a81004d81d706360abc01d68382a2b0f26b10718428f51819b90a9673076d20f694a81089e85801ab0063c01c01ca2076d42801af4004d01d6e1350748429ab07fb82a340e106c181db406bcea36e568107e0bf83a542a05da40242a260ed6ac13307481fb82fc4c41d6b6310758c1b7406da81db9076dc227613c06ab018ec0a4dc1b01b7c07ee418c1916a01ab4066068e01cf63a0062b41db1004c01d3e075898c028f5075a84c41cfd0a69c1fea0a8c02f44c81cff0683b283d952a060f65ca810c19313be082f41b79061063068d41cf337d062a81dae0117610b9004b81da80a5cc1cfd081a33410ac2e00077a4de801d48401076a80629129074ec4a81cf612b073e049d80619872733c50a8e419af2b0068c01cfa7c2970 (cond (Nat.blt j 38) 0x11a1075b429f70a0e81d6f0a7ec18ec144b1a806801db206becb95e994ea50a81084a01e250a0bc51f5626078ec3dc6c42b390f20649ccdc18a006d897f91f41bba066881dfb0a7981d7016027d3ba3bb003ad9f8025084c10788c5fc813d17e075a829f40a0dc1d6c0a7e018e900dba80044a0282c53a972a047c58881e370f3079a45ec1cc1ae4137129061f018386f687dba5a041baf06ecc1ca55f90087426043b0293875db94a04197b6b583d752a041df30798c29be005d81db00f36760acc01da8178073a43138077e8b0fe1070ea1af6b30e9081af12bb0f106db41980285d59d42b2f177073a002950c01136077e002a50981076b43c002a551811029b306ebc1dfa076803b802a5c90100a9524043e039018ec074d5ab438c1a7b069e84060176003dc28b20a1dc18f50ca530804ba0016d075fc28e716f074f080a0ac2801a740a2002e45b81cbf16c076999b02b2616d074e429e30a0982a6c0f907c075f828e6074ec29e70a921080561710f63cc2b006b982971064ac1ff30a1d41ae82850639defc1d301030ba069da9725ca8114282807d069c41fc00a1881fe3067c01be4005a05a9d80b8c1d390698019210a08000b4168074d029be0a0842a670f407706b88192706b90296d0a1c43c85ac39059c1d790a3845a41e31077945a85c64b07b6a1524106f80c069c01fbf 0x10a5d01b6c0819be4419a6062e8a076886d81ae962e001ea2078d82a1c82010a899ca544281076b829b406b9a1d3146c1070e001d084015f2006c82976a87c62b041b2d066dc1e30006cc29b90a0ed8a86c02974143065f8717ba84c62b041d6906af4282c006c429b70a0e58a01cbc30d07a8d7b02a20078bc1e3100a9526043b57b41983ec1b610a5bc1b235ec18bec1c31066cc19fd078b0286c0a7f41abe0769800fc2c6b029701af77b0a1d41aba2faa83c62b0419fb0a1a825ea101c2f067b81abc078a81da40a7ec00a1a41978062b3b6a10a41075cc69c1aba076897fc29f9078a00079e579d3070b000f7186a81db0076f06ac1d77220066942ab50a7addec32a5d2012fc3241720a9d81d7f12b7751311732fa2780097213041ae02fc078c06cc19ab0f8730804bf10dcfc400f3081d6f1a8075d47f18b469c1d731b91b616613b0619c1e62075944b42a730a0803f8192e0a0d9df8cf81d710629cbe401a7075d07ed8b06981d72405941e610fd143070903f8cc0193dc7dba5a04193e003c06946901d700a7e8283d075c829fe3818ef204bc28331630758802ea14011b406d84206ab41ffc77a075cc29fb6cbec4a8bf000ee1a2075b829f80a0ec68c1d700a7f0c063b4612d16107581a846841db306bf0b99e9c30789c412a08183c06ee818a9060f800ed1a22c5801d3f)) (cond (Nat.blt j 40) 0x44fd2f45fc28a31371f407780b9c18f41bc2c1b6e06f077e41ebd2e27bf84a952a041e720a9841bb5077a93c019f7067d41dbd079b82a39004f824bb17d13d241b6c06d1f1077dc1ee362c0a980b801e717bd12e004f47fc2b3f1b9201b6b06c1f0077d87c47c82abd0a1c870ca754804407b858a82a3e2be075901e6f7bb73a952a0419741ad0a1a01b31ba7e65b0469419782b7064f001390aae4287c066dc18eb0768c1db30a1981901de236006b985d028a484ca92a046b801370aadc287a066076d41f3a7e2066d42864076840065076c829ef0a1c41901d2e0c1e27076d05b81f39069b01a73a8c975a0498819b31b106bcc286a076a400a7b4286f1e9076d88f59b87a01db41e51e717e62c078f4584b36f065fc19a000c85300419a0076acc0658829a91c1eae0e106bc820a9ac4a828721a306ce41bb106b94007ab4321c82011e5076c418e50601e4079802a31076e8306af81ae307ef81ea4071941c3d070ac01d0800138283d06cb01fe53290668800aabde00dca8104283f06ca1517a06df17f401e1076b418e17019e30c7210804031d498106dd54066a418bd0a4d01da51b706ae18c400a78c28656221371bf076b08cd9905d01e331bc0a4f591be076a86e8297e1bd0a1d4cf41ab50688d8d142c2aaa06ba01ae7241ae4076890b01939074c81e3d00c9530057e43f714e01 (cond (Nat.blt j 41) 0x419380a9542804187f133066f888c7fc28a873a942a04ed4192f06fc0bb41fb52ec5ed00e3c5e41cfb2242621a6072ac32a086010af847dc1db6079841d201b54f40aa908806dc1e3f0aa81ff01db80a295f941b365eb06e993f00345dc2aab26985b543a041aed22023e0ae881bb6181d7e141a2e7b406bb01d2456c1a30aa807f828e3101b2806fd02b86d433a10a9f9fea5ed50a810a3b9f881b335e806e8d3e402819be066adf8c5f41ba21aa06cc819b70a3b40241aea0adfc02e550c1074808e802dd50c1068a402d50d0100b75330401d50c010a5ac02e548c106eb498c1aa30aa8429305640a3a1ef47c81b2e078981e3a0779cdb9eec1f640020a0c4007a0779c9081e3c0759c1aa106f940207f46d03141dfd7a8079fc02dd48c16640a5987dc18ef0060abd41dc1d7a07a941a2000754320418f906f941de106ca0011106dd07e81de60a9c028b30abe46987e41dff1f70c1d34065d4ba01ba67a0b97e65b0418eb06d947807cc18f906d9c18211b30fb064079d01b2666b0023c1b720731f7078a42a6406dc01ded06c941dbe071e018f62e133c06e8018690608001631d38068828a61818f5076f44065c83078d18f82a5d520106b941d30077ac2a62005842065c01db91018f31f4145812f868028a4138070076f599019f9076fc2a3b074dc1e704f0667005803066f87cc4 0x100a753204ea7dca5a04286800dca76041d76373007841dc187a071942afd0a2a82aed0a490292000b9755041de41ad0a97318051ec9a473240da52180456f80d85318043694c6010f10a29c18b632176e5281076c42828060c400701ba0a3f41fab066f8e0c6f06001bc2ae50628d1e5d064bc28b87be001b83c54ea4868100b972504283b001ac1ca9441de50a1815917e01dab001a86d028f723c0a5b402e551c107785106080b290bc18ad00542120478a16a5d2810cb52180402e549c10a0d05061a019bc47a06ad08e41ffc076dca666068f42072c41da517c5f2001906b82ab65630618c1f7d565066c81caeda9e62b047fdcea486810018429e44ff7fe0749c19af181fb8662178068e41cad07de82ab3006a828ed7f70833a2001e70077a42ab1006a1e0a3ac28a74ed069846e08a8283300b74260428727f426c070ac1860066d11c8e0a9888c4193c076bc1dad2fa0a95318046a0be2972d0a8153a0729c1de507fb15ac5c819bb0075203041ead43e1d0fc01a3649a028e62a90a1a8282a0669c2abb0097325041ca443e56816f00a9754048ac287e00b7525041e75181da60a9521805fc819ac1a107fa02a3a074fc36948201061a10e4295086010a1f019b31fb437005f120aac01cae06ce01aeb0a09c28670aef4406dac1c20067981c34064e5fe41bfa06ff06ec7b1fec1835))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1002b7e08292b074a81e6a06e8801fd0769c2c6606288fe5d72a4e810c1aaa3ec068fc0250c481062d108000b02ba07fa4b068f41e2806dd46066b81ba70c87218041e7306ea0197206fd48d43067f41c27070a50ff1f6e528100186ab87e62b041ca6066c50f000ab2b52720a5821f2a52814f37b706de13a08e01c22077a0efc19f82272303b974ca92a05388efc00a80adc89e9c901e74102b2a0abe82aec06a3fd079d8889cd41a3e5fb0a4f41d220658828ff068ac28b306a80337b85ca94a0428bc063ac01f00a6226062a41bb906efc01ef0a5079c42b6f0a4c81cf1061e86f04e81be507b9018e90a3b81bbe5340659401ee0a427607372007806eb15ad2dc1bfc22d0a4c5b0abe820a89cbb81d7857d27807add5881861067c81fbf728731079c82ae8077c81de4401864007b428c1dc1c9bfd2d81bab06fed5a88b1a374066849d418a6342af50abb41e76109dcbb92e2169d0e810b0b41dfa3bc4e50a2dc1cb8072d01fbb2c182006dc019f03b80600769216a486810a1c001ea0a02720ac881882ae4071b82b260a2cdcb82af656722906ea01bf86fc079b88f9cb52e028ab07eec1a780a8f819ee7851ec08d062d12a81b828750a2d41a2037a0aca81a2737b4b9001fc1c6d00a5424041cb2ca5e64b041d79063063a4286c0a1c89f5c3f7065988e55f01ce757e001f294f18ac1 (cond (Nat.blt j 44) 0x42b2c078a178428610a4b5db04068d82981921754e62b041e8a901e2937606db93c41c6f0a5bae5f98ac106fb81923061f419290a2dc1df600a07ab42b290a5b82aec078ac5070f41c6106fb72b6dd6810a4ec1b6b079f0022d0a5c09882b418ac009752304fd9dc02e4022b182d42b3f0abfc2bab0a5b818b607aa41ae31020728418ba079062a82e01e39003808a830abf82baa0a5b418ae2ea2670b400b54250428b207a941a64066f418af47442d078848f81b660c02280be0abf02ba80a5ac18b307a981ae02e826507a901a6306cf9d80bf02b3c068fc2c829e1076d88e018e600ca954050b48f41b64069a81dff36e07fe85851c89a49a01b74070d48c41a2b002f02ac2b2206cfc43212fe07df4c901ea6076b81da6075b08e0cb8ab02c6f2635a206ed8031d0d01264062b819a70c87518051b0c3ab070802931260062bce07fbc1a28070c81c3446a072d0d06fcc1e3206384192823a0088c2e42a01b3c7350abfcb942c2527f2ab22e582ba300dca970429370a594293d44ab0ab43074901e26062b52fa1725ce810a4b81bf7266074b41e6b0a4f82976068fdf90296c060cdfb01b710a48000b6220076a82c690ae80aa02b380aca02b2006a9028e707aa48dc1b2d0c28ab0a3ac1bef068d82c3f0b1842b600729018b94ea064fc1a6387a942a041bf51c1a3c0a5a81a3d7e2 0x1078b41e7b0a2e828f25fa109fc18e40a0c00401b2252a172d2c10738c196307994006df82a14c60107b8dbf800fb0fc073a81f2b302b620a6cc2bf92a606bf900afcc02ea1dc10759428f00a5902930069ec2ca4066a20f2d0a810b2ac1f250ae9019a9273579073b81c6a067bc19ab2eb087e01c700a6cc29af075981e682a762a57b24296110bb4fe81ee6066d000f90739c196b00a8754041c230659c293f0a852180429ac3f6c87e64b04fd83720c60106cc83fb21601066b828fd0a494bd01fb70bd069ec294c4201a5d973a041c3e27f003c450adbc29fe076f41d6d062ac3b81bfc101baa08b801f200c1c2a072c41960003c01d6c0c1ba90a3942c79076f0b944631065f81e7c072f81c29003bc1ba80a3901efe07c981c280a1d01cbd064f9ab0fb81b2c003b81dba0eb082b6c0a7ec18a806fe41eb20e207ad100a2a41b6e0a3841caa078c81de662e062a41c2026d062b8282f062c400ed482ca807acc1eb9064c84332076fc1de50c1e31072b4206fd4ef819f60719418fd0a9c09e018fb069cc0443077901e300b29c1eb80087536041dbd2c2fc2a640ada42962072d41ea3067c81b6d06dc82a6e06dcc6c41c6500a3c1eb0069bc1be60819e82273bb072d02961008cc3a42f4e2c28bc07abddac2ca407ad42b670a5f988c9c829761d8a41e2d072a41aeb07ac401d508c1)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1079ec4322634078ac02dd08c10a3cc02dd09412b70aa98292a6828687018fc00e881eb20aaec1d74072e0be402a113732607d987071c019c2b7d0a7b82c342e126406b201c3b06006edc1efd125101f23078acca82aba072bc2b3a06bd01cb10729c19f547f075ac1eaf14c0fda518042aa500a851204287a00ca1807c89b842b7807be029bd070fc1ca440027d13306370532207d883071b029340ade429ea0b0c0af498019c1eff0789cc982ab6072ac2b3606bc029b8072b41ca35b1229725ce810aa841c650a1dc1c64241efc2003200a4c81842b770a7a02c2e2bb06ccc1942c285c1d7b073fd6481bb107bdc1d310ff3c1c750da8758041c340a8751804b070e81ef3068bc1a20070f02ba920af16b426bc4c012e07be8c841dfe5ad7697650e81a5c943a041cfe0acbc1ca4102b70079e945cc82810a8510804283d0a1bc1a78067dc0129064c0283e067d81a77009c81c74064ad5ac1b770fda7580419f0dafeb8a0401250b0c8dac1ef8079fc02a1d1010adb81d622ef06ed419e25a20a1f41c7c2b1069c81c70077f9f0a6ac1a29062ecb9028f5078c802f2201cf1101ba307ba43c41f320a9e973f3071e429e006fc41e63081df3079f41d3f07584ba168429bc2b000488bc47581f310a9e4fc81bf0071e01e622200a6dc3d81cf006de802d509c10a3d022c1ba1066ec1d61 0x41def07aec1afc071a400862ef00236b0023bd01345710b841df500875460419ad0ac842b23064f4193f2ff0020b2fc050d102077c819e30abfc197a073f80245cc736207dd81c7707cd42ca02aa071f82a1d0a0106f07d9429bb33d0708c2bbc7a34bd0a5941cfc178060a01cbc33200717114d801f74071d41f330b1f8aa02071f01b8eec1f6433c0abd02bbb7a23794bc0add85dc0185c1024433f07dfc1ca9081c7407cd01dee071f42afb4ae073e81d280abcd0d41cb4073a01c7a00f16f34b0cbeccd41c6b06b8432a1d2012b6076f81eaa0798019bd0abe41aef070a02af1070b01ce6073f81c6300d2862f93b0078bc1eb7076f41a8cec2af800c8534041cf6073f01a3c065c81a730708c2aef0739000ca07afc0102bb60042fd00807b9001c1f3c00607e84014ec4010ec800c2cfa0020b3ec01610750b0e01c473a40788c1d6f0b3d01eb9a8c943a043481a418fb07ca82071e42b370ab8d6072e170ad8c28a50aabc013f085063e828203b106df01bc1a043a2711401cc1d6d07adc1d7b07ae42a6e0ae9429f60b0f0ba41d2d06acc19ae067b4bb10f828fe5bd0a4d12004f81c843a1075e81eb80b0d41e200ab8d0b81cb4077b8cc01eaca8c973a0429e20ad801cb50ab801d2b067ac2ce60a4c81c2b781e7d00a8534041e2c004ec1bcca81f6a0aac8b071d0542b072c41c29) (cond (Nat.blt j 48) 0x107cb82afd07bb06f5fd82a610a8e4cf42bb71c1d2c37f06c88292d00332e0023670020710acf00746c01a01c01ac1d3a08fa0dd8fccdec1d782ae07498dfc2a6558dc01fbb0a7e41c61061981ebe0a68c29a1060f8296507ba1efc6e4197332e0a2fc05cbe41946bc19c1d65074e480b5801fec07e881f290a7e02bf9a8db74a041efc3370a8ec19772e522313a07b986d02bb3073b842c5064ec36908601daeb74a0400627bc1773a40a4f9ef401aa0a6f4297d07daa932d4a81068d400612f2062486a01990074c81a78071fc2a3d6e23310a8d419716a1064ece081c760a6f41b290b0c85e58c8d91a9c1dfa5270018510602f11a7067074c41a77071f82a3c6e13300a8d1a80d0afe4197006d8c1b6d1c1caf073fc55266a6081af5060e028e46310b084038180bc107c699d069d81c7d0a8edb80cbc2a3367f301b6c0afe01b62181cae073f845256a533607eacdb52d481c03ae9d41171077d41b3df652109041af001c6818cc1a32ed468181aa200b95250429350a5c5ec41b7a0a2ec5841af016000d0a88029f806fe01f3701a2818171a0302b29071dc2a356ba32906cf0406bb0d9d2bee5798ac116b74a952a04297106fd52d829fd4b4072996dc07471962e717d06d8d950c424106dd0182d0a8a59d420ae841cbc67b073c0e913ed2c81aea461079f84e81a7b0a5ac4ec015917b 0x1003089066c800c29250030ad55ff000ca1ec06ce800dc2560026d700207fb0008edc00c207a8c00c1b5ab000c29167fa00336d003141d6100432c0a9bc010f0fa94380400c96b8003211ac00c18c0081901f2a001a018cb306ec307b0643e00b0b41d317e42149820738c1d33181b297ea0a3d01bb3009283075082a3172e52a4ee33900306306dfc0081881caf006ddf064201ff407ea82b225220b0841f250ddb418657e832e065c4ec058dfa4dfe65209048ac1d2e0a9e41cbe00606d0702ff1b507ea02bff07fc803994941))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2203 : CC8.value h 2203 = h 8 9 11 := CC8.value_turn h 8 9 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2203]
      cases h 8 9 11 <;> decide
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
