import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,false)],[(2782,false),(889,false)],[(2782,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400e90c765280400a60ba94280400e507654280400a20ba93280400e1076532804007e0ba95180400bd076541804007a0ba93180400b907653180400760ba92180400b507652180400720ba92080400b1076520804012600fedc404012100feda40400ff00edba504012000edc9404006600dba9004030036ea00100a00cba8004028032e610100800cb9800400c1a000d000270011900ba984040000003f05600ba9820400e900eda740404802ea5d010019c032e1d4100194032e1cc10018c02ea1c81001b803261d410038003b71981002f803b71901002ec032e98c100000023c100ba9660401c02ea188101900c87630405c0321d8410154002e1d9410133802e1d8c101100a87610403d700987630402002e1d5c100600b87530400a400cba4304000000bf0402e1d0c10040087647040000000f04021d91410040076544040000002f0401d95081001c8000007c1009873704006f009753104006d009743404006b009743104006900973250400670097323040600350c94101600c4325040500290c94101200743230404001d0c84100e0064325040300190c8c100a0064321040200150c941006005432304010010c84c10000002bc100432030402801884141008005210104018010841410040042101040000007f0400c8404100000037c100000cf040000005f04000013c1 (cond (Nat.blt j 2) 0x1fed210904026cfdc210904026a0beda92109040268d972109040266fd62109040264ed62109040262dc62109040260da6210904023ea96210904023cfd5210904023aed52109040238dc52109040236da52109040234f652109040232d652109040230fd4210904022eed4210904022cdc4210904022ada42109040228d9421090402269742109040224f642109040222d642109040220c6421090401fea6421090401fcd5421090401fac5421090401f865421090401f61f897321090401f495321090401f265321090401f01e5f4321090401ee1e3e4321090401ec1e1d4321090401ea1bfc4321090401e81bd94321090401e61bb64321090401e41b954321090401e80fedcb8040703fb6e201007903b72e201006fc3fb6a201007803b72a201006f83b726201003b83fae6201003b03f2e6201003a83b2e6201003a43faa62010020b7003986c03b6a6201003903b2a6201003883dc3eea6201003803d43aea62010020aa002f43c836ea6201006943fb69e01006983b729e01006903b725e01006883b72d601006803b721601005ec3b6a1601002bc3902ea61601003882ea5d601002ac3802ea61201002f82ea5d201005d03b715201005bc3b695201002e02ea55201003dc31d95201005b03b71ce010059c3b69ce01002c02ea54e01002b82ea50e01003b41d950e01002a82ea5ca01 0x4032a325dcb87690403282b2fda87690403a1dcba6590401eefda965904037ddcba6490401eafda96490402f0dc976490402ee1e6da976490402fa2f5db876490402f82f3cb876490402f62a0da8764904036fdcba5490401bcfda95490402ebcb87549040278da875490401b6da96549040362dcb9739040360dca97390402e6270da876390401b4feba62904033ddcba6290401aafda96290402be2b9db876290402bc2b7cb876290402b5cb875290401a2da96529040331dcba42904017eda974290402adcb8742904032bcba6429040178da96429040176da95429040174fda9329040320dc973290402fe16fdb973290402fc16eda9732904027ddb8732904027bcb87329040168da96329040166da9532904017bc9853290402e3fed43290402e1160da943290402bfdb843290402bdcb843290402bbca743290402b9d9743290402b7c9743290402b5fd643290402b3ed643290402b1dc643290402afda643290402addc543290402abda543290402a913f98543290402a797543290402a5f6543290402a3d6543290402361e0da876190400feda964190402aa0fcda973190402abdcba6090400f8fda96090400f6da96509040225cb874090400f2da964090400f0da954090400eeda962090400ecda952090400eada94209040269d643209040267c5432090400e4da9410904026e)) (cond (Nat.blt j 4) 0x1011a21e550e81010f9da1d0e81012df2ebb4ac100caae9bb4ac100c8aa5b70ac1010c6e1f58ac100bfaa5758ac100bf2a5358ac100beaa4f58ac10129a5cf58ac1011de90f58ac100bd2a5b54ac100bcaa5354ac1011fa5cf54ac100bbaa5f50ac100eb2a1f50ac1010a261f50ac100ba2a5b50ac100b9aa5750ac100b92a4f50ac1011c25cf50ac10118710f50ac100afaa758ca8100fb6e1f10ac1011a25cf10ac1010e610ee8ac100f9e1ee98a81010d50ee94a8100f8e1ee90a8100dc21ce98ac1010bd50e98ac100faa1d258ac100b8615258ac100f9a1ce58ac100af614e58ac101094afe10e58ac10108dd0e58ac10108550e58ac100ffdd0e54ac1010a9ce594a81010a1ce590a8101099ce550a8100eb1da1d0a8100fd550dd8ac100eb4fcd0dd94a8100ffa5cf086c100aa610e486c100fe9ce59468100fe1ce590681009fe1658868100fd1ce58868100fc9ce54868100fc1ce50868100fb1086982c100fb1cc6582c100fa1c86582c100f99086582c100f90c86582c100f91cca502c100f8086590281009a61658828100ef08650828100ee885d9028100ee1085942c100ed9485902c100ed0c85902c100ec9485882c100ec1085882c100eb8c85502c100eb0c85482c100ea8dfcc85082c100aeceb772e9da4100cc3f721da4100cb8ca7f2e1da4100cb0c9fb2e1da41 (cond (Nat.blt j 5) 0x1014e15d15be1eea5a81017b72ebf56c1010eb6a7d96c1017a72ebb56c1010daa5b716c1017972eb596c1013caa1f596c101586e1f196c1015b261f196c1014994f61eea5681014ee1ee99681014e61ee59681010aae9bf52c1010936a7d92c1016cf2ebb52c10109ae9fb52c1014bee1fb52c10108ae9bb52c1014c21dbb52c100ffaebb5928100fdaa5b712c100fd2a57712c100fcaa5b692c1016872eb592c100fb6e5f592c1013f6e1f592c1012aaa1f592c100fa2a57592c10129aa1f552c100f92a5b552c100f8aa7595281013c6e1f192c100fd6617192c1013b6e1f152c1013c13ae1dae92c1012c93a61eea5281012c216ea5281013961ee992810138e1ee59281013861ee95281013911ba1da952c1011b21e995281013a21d6592c10139a1e595281014d0e9aa5f58ec100e92a5758ec1014cf2eb50ec1014bb25f50ec1014b0dfaa5f50ec1010f2a1f50ec100deaa5b50ec100de2a5750ec100ddaa7594e8100dd2a7590e8101482a5f18ec100e9e61718ec1011fee1f10ec100e8e61710ec1011911ee1eea4e810118a16ea4e8101181d6ea4e81011d61ee98e81011ce1ee58e81011c61ee94e81011be1ee54e81011b61ee90e81011ae1ee50e810139a5e990e81011d21d658ec1011a91ca1da50ec1011c21d650ec1011ba1e594e81011b21e590e8100d8e16590e81 0x10065430044001b821d48601431520b0769d4824100380df019d6911c005be0bf4e94e732907158efcb4ed6dc7538cc3af5355395d865a353d4c8549c210c42010874318042150c6012a82783f437842c742e9d52010f10b96538054c5882c1da753290421d4c601016d42d93812f8c801a0d3b600874360538d14934b9087321804e914a94b8c34e3c214c86010fcb8280402ea0881a8d642a05398bc93e10f10d9d4e58ac16d408742180542e02b23f6dcb96090438d60875428051f805aa0ab4b54b32f5743f2e12013aa4b80fcb8580402ea1481a85d64b0402150d810fcb8380402ea0c81a8d643a052e4b955bd2f53ad0e58868100a962504fc772e58a411ea420431620b04214c4201753921b042e9d4e01a75d64b043337a96ed5b054f90a800af0b965480421d50e01543621b04007347d2b74bd00d9623069d358ac122f0ba743804063fecbfdab04063b63dcbfedaa0404b0ebfdcaa040637cbeda7a0406355b7b8eda7a0405b5b8ed97a0405b3b8ca97a0404a6ebafd6b040061ca9fd6b0405a0eb7fd6b0405b087fed6a040629cbaed6b04057acb7ed6b04057ca97ed6b0405a8c87ed6b0405a65a1b87ed6b040620474baedc6a0405fe5a287edc6a0405a052aa87dc6b04057e579b87ca6b04057c577b87c96b0401518c036e59c100546200da9650400d180036a58c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x43a88426ed64209042e590e010874208042f8ff4cd56cc1d5d6590e81754962b04294c5508281004e55843ad5bcf8d59d1dc01d884010b9721804ed41d9086014f22ac2a60b96218056af72e59241759642a040631132654f14e8df03902a50c81f82b82bc2a82acdd1580ec15e92f92e00359094100d642704d6b76f6a85d43b047cc7bfb59042415a4296a8d653a044e45682e9d4a010b1759641a05d658ca8107c476078360004a69d758ac1a75d43b0421d4ca010644fe33a0734722ea018904954cce8c1d9082016ea52c36e0b607307400d652006a3594a810fed5280435bd5aded54109054985e81b4b9000ff3a7ed6540904b801ad3e8ceb59790ec15b500019508410c1c049c05f90fa5245223640ac0713fa06607607707207306906a53033c52856206b078074293f81d41a019cfa95d15c1c112992801941b0ad8f07f0a932c0a04622bc00d6525069f5952811244ea06d017d83dd4953fcd842a41cc1d01d53ec190f9d5b54841b8fdc1bc1c01c41c8594824a3392c1b42e9086015a000a9427051d440ba7518041e5d6588681077463076075017c54813e8cf02901b81bc1c13d9f5be52c3e256806857c528cb9d64b043f2e060100ba81206a35906810064211042e50860123834ab8019484c10064311054c81c01c81acb8821cc4201ed631090450f400d653507b5948241 (cond (Nat.blt j 8) 0x49d0010dec7fd6b0460ec74080401741e80cb753805d6e90a8103b1ff52c1ecafd4b043b1d4e0175ca42a0401a21a467066e5b25ac1365be4223ee5ba0fecb8804900ed965045b32e7b5ac11650fed978043fb6620162d5f95214a50f87218043e1d0e012f1229463a96ed4b0419d4e0017b12d5b15a35a9287bd29c64617558c1ade2ab738521dcb9659043ed037223046a0b25f07c34201a6075421805600021d51010e175e019d45d969051ea595f8f804a03c83cc3b83bcee0fd16f81cc185cf14c81a5bf4bb01a08e88e08d97b024fc07207b07e3fc06a06e0a306b0fb06c06d0e84e20e43ac005d568c41e954fcc1814c5bf08dc7b558d8a4bad5f4efc49c2996ad5fc574184188ce43895c500c2ac0194c9810b20781a0004075005c95f15e8ef04903a51c828ced16810816e82f81e51f91121061b8d621a04600d6524058d003b595410714ff6235fba74d52b04035509415734479c2e8f331005b1b073315d95d0ed83f838d1b02e16890a0288a0a71540aa1a264cc021cc82010b80053203055980194c90106d005a1707e1828d5d8f981bd1d01d90c60157156f3b10f90be4670b357d6fc42d24018c84c1249e02d039fb594ca4133d62507d30293b5950a415f00198858d25713f106a46f007643005b8403b5914156b5693ab0f30b84610ad0bd0be577545b401950c4107e 0x13a600ed525054a54ad6ad1cd7a43b1bad09cff403f5954100da657053849857b5eb9bb57aea5b14ac16771f46642c40848c6ad3f8b9002375a7471625009642404ac00142cc2a3b2bf56c10ec743805d3294a81007e48dc32dd0e0174ba52a0401af96ba52a059233008a08b1ae0035484c1a65d21b05bb9398019480c12bf749653a04fe85b058059c02272230a44af6e70ba6538045b4032994c100a65450729950a41fdc6529043a46d84e98d8fdae5bb4ac1a64d21b055f0000c652507719482415a513c3f5135007f32e14ca413b37372a58a411ae01bbd8a479dcb46dc6fda0772efecafd6b0772a4ca41636007c81cc8b11a038c8a83b2e5e01a65d42b076994ca411a3fed42090432594e010fec9880725bb52c1007a87b07b91b14e8ff82e43b590a0100d9647056b99f802a590411bf00dc647056a1dcc036991c15a94356bd1b72bb5fb21cd066bf5f9398a031790635168ee1750ec176f00191aec0372e0010642224e25a2c85d43b04cdd2446c401e42b65f6106f06eae1710ec11441771881d88801e276d1b028b00ecb83046e46dc3fae1601fdc96490403fb2d01172feca6490772a592415fb006ec2d84a56e4fc49fc9ec2d58c42c02c807251f651801d9216e90e8136400cb852043b2e16010c87218045946843fb21601006cd48c214c82011200063203056bc0258c901)) (cond (Nat.blt j 10) 0x1673505cc03f591417660fa96ba42a054e43fcb9c2e594201537642a040194804112008752080401292a86b806085490cc0019508c17215693031529d51e32ef5a70ba17276b20afc928b01b9caa849ca99e81ae82c5ba5ad90808a96a0ed173a431ffd488cb94c9c815a0ee002a5084128186463a421a05d65086810763218055f02e58c6012266bd2e15a10b4a65d43b04ae02e99460108751080545908281018f18e839c00fc17c16a0ae63963f0e6060a8e8400fb7786b056a4f433c16967c57a63863e1eb0e5060a4e80027d54c9d678ee49d4900dc96505ba025622e42c06f326d009864104ea83a190e010fe8738043a1cc601e8fdc6a051917d006b22752f353726b4f176d2fb00da94504c2fe00da64104c502a825392ff545351003bc9c89a13b8fa05bc4f42858c329bb52c1a96c42b05abc026f0ec26b4f70096524056fae5b10ac162b060a04e03d54cc019080c1dca642907f7190a412fe37a0641fe1b767e53a06a6e05e612f06b1b443e1b21a2003989a402a588c124ef9df88e13e8e88a6745e400654330538d4a4b94035084c1131dc6420907193486c152a52843837436a17c6ba129083b04acbe06b8000754230771950a411eb26f008f15c0ba88c13c95b99b0af8023b23f3a92e56eb2bb2f51d3ec99d5cdc8d7c4bb57b6e5b14ac1260674008ec8e48f47a803b58941 (cond (Nat.blt j 11) 0x43f1d4601178273753c62b040733067063ac18e45671bd062b17dddf4180f0b123f206c018a42791ec275084bcd63101d8ddac68c18bb0663ac6240b3fed632905a3bf3773737bf0edb858045b51b3690c424169d650c681519620a04280032073d17d063919208e02a818bd1b672c56e00a965305384ec5f3313b34869d2cc813fb594a413283ac632501d50c601509fc087ed64a04fd643109058d88fc0060b5fbdca5937f4f14f543b259fd9f5ce0afc4885dc02f217572400dcb6705594ea42dc182b7ed72737d0a122f87ec65a048fed654907f5950a412ba1720fdfec642905ccaa7190e81dca942905ebcc650828101cb05b0c84036a554138be21fb5968137bfed64290695358ac13b5fed620905ea0c658828100b9059418a517e5b873e062b083725f800a64250699354ac10964318046a99bd2f41bc7f45b8de4be45b4b771224d54310907fb54824187ed54a0407396fe2e113e2bd36706e0098741041e59b18c15d02841e0da81b8191ee9bb0a0096434042a8dac32590e013ee12f0064213041c81fc8f85e01ddbd48a89b56b43b9ccf25bb4ac11a16380bd4b01f40cdc0bc059369950a4100990890025d5041539641a045fd681d8006f47fc1342b77ad6e70be6f60097627048d98d8025c84c142b56962506262157b32f30a0c764380401d900811b017e0e266d6a1 0x153000532120440ac6ed6a133d17f7af1f50651a00697b662306b7ed060c5d64c8681519320a043d007ec7b1062e418ee00875360402614c410b20097623047ed4ecfdd9bd1d43f82c8f84efca8432e5d6014727a84b83366f606b43a621a04150c420100da51f59f4fdd6ecffc4b9dc4fcd9acdfd1e50841d4c860166446c0883e23764a03fa4fc007a0281ccccc47cde8e55298ac1cb9d65b051f5a9403643681e57743ee0620fd49af0fc9ab16d8d3fa18de8ff050f20c1f5cc01f07c35950824101e8c78c1e4035951413bb06b36f07c3f307b52b2b276956b42f7fb01581591cb1cd8192c3ba1fa52a01e80cfcd8dea1dbdd34fb5a9c83e9064a5af5adc3c018b01ed1da954fd58dee5cadc8c192b3b53b1cb7d64b0418ed1f87c6adcee90a812e40edb73805d4e506c1b75d64b046d0077a33933d7b51ba7a207e1e70a57695c73e76a100a9603043c418f107c3e20e92740d80710733f43ae3aa3b24a47b264695f914c6582c12a52ad2202a973f01ec8cd818363347660640f60e487ec64a055ec2e9cc601da6420904f859ec029d80c11e0542760b041d81f418693bb6a90ea063a8182b7652fb6ddb46cdbf7f5908241dcb9549044f3fb18ca41fec62090418ec2660054212042e54860176e3fb27cdcb94090772a54a412ed7a3062c94d7729cca417b400fca74042944cd4e508681)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4885e8803e123e6bd065a018b77f122606081a9dfb52f458cab9195fe4ff407fd3be3e03bc23d5dcb1fb11987d98c950953218041d0cb5af53a44e9ad7fb6592410fe0096427058c45a803690cc147c4a2060c81876975d43b045292d52f52dc0298c941a63d42b04a99d8dfc4b9cfd44e07a14650828100ecdff08d02cc03698cc185ba63a047fc32e142011ff0b15e036462e0eb2215e44f2c8ed97a047fc07ef3b27f73ae7be438247a189018a87e21f76266fe0f213f112a2172a4e810cb8518047ec2b5698d818a9ce87f57814e0df07f003af6fb7bb62110bf0193446b0ba3218051b8183c06291ef87cdfb58899d018a87e000a93270549dcb44883e49e1db44b87b003ac3a87b27aa5e2060e11c11b07060897a0a8c18641293e00ba652804ba56fc03a63aa22706281ee9ed93064ed5b92e8321cca010e8732804bd5eb9e9818343cee865e47a05e6006540504019500c1da65409043e0ee456e906a5ab060060ecb191b4dadf93f59502412221ad00dfc881e84ed51a5df418797b3060ec0254c8810ff060e0eda1f29968146bca9d43b05efc21845aa0618803650b31fdd65f43b0469c01fa777ed6f43b07fb5902414fb5b101fc8192b4aa53e2e777843a7f023f0bb2242750e25b6539642a05b9c182101fc0dd07d4186e7a87a40b80b9452a1df1aa04e508818ac3088860e0 (cond (Nat.blt j 14) 0x16e647a064265672060fc1d45ecc43252c4341330b522e063804188bc03b509412fc62d77b4af0638694f486c167e1734fc00fe4ff4035508c1229064062c13d9a90da56f80060e0fec1c9d9c18274a123166d0706f91d49c2c1b844ec6a0247f10be003fa063c0182a23f060e5ce8182643617b060c8019084012e62e500fe018ee060a08f418376be17b764060919a81b51c99b018f247c6282e317a0c9721805eddf94d925ee90a81062a99f96e08840060c8fd49c81b1d84182147b22b66706a063ac182523a060d04d596696bb4931a227f065b19f515ad0a3362065e1b956dc186b62910ccc321d4e0133e10192f1824781622f12bf2237b47ae2b41632660018303f327013306a6677ff4792296655cf73f0685ab0a13606e3061a5d4e50ac127c065a59e96d1898cc0cf0197500975210430e875380418e6060808d4182f34e205c47fd7b09e4ca003eb7fb631374567201877539621a05de1d6e98a810db7538049880372ddc13a1c75d42b049a0994400fa4f95fd5a9d8acdb818bf7f922e060a18f5abcaa45e48f90b48c018212672b42b67a32b5a75d42b05dcbb3f69e8175ca62a04984006088f949891adb8d3bdc7317f11fb63768581aec18bb7f522a0609049496ab00da9430403659041062f5fd45c0cc44065a9afca8c308590ab96fd09c5b403e26366a872e4665f22ad 0x133f0e2711c800c19b3002066d001c2067c98955c4600187d4e61ed3c036908c10604bdc64d42b04182800d642304196f3684a301d151a8b0678d2f8bc8ea42d5ed10b818e8513063d19e0043b7044692819e26b77a74b54a366b060216e418ef5bd52b6e30b60e87218050b319750ac1457ec18f13a6675010e191c19bf4f83f4062b8193e4fc7a22e22801d500c17a347f27c5b50628549c33a467366d33232ea75c43b04cac04332b2435584066f13d4fc4727a061fd1f56cc037108c12be066adaf01ddbe9e812e89a8193a6b05b05f6a73c42b04fb599c18b927037127910694ee00064bcabd0c934286ae4b800a87430462bb066a1ae4326777d6f747932e2fc2607ef47346f4711e1066e8298187052126e27637e37f061ed7cc68d994ed8dbe9d710ac1002d826f33003d2b02d40319094116d4b73fd73b1e97b553d5336250628cd94bc8ad80352a92b85b16f9ac10e8b152d8ff1ce80371954153b73d062dc7a7719502412b27f45ee377060a199b19750ec10638401c26ec4600df880423737537212a4ff50ec40964218057a9fd8dcc18ba0609828a99710ec1661062f4042073453414feb2990824113c009fd08833f867e4a823876e6e847c46a2ff2ed2317e07f0464066ac18b60774364f26aaa65c42b04db978c0420060f4ff09f4581299bf94a818f6060b0183007723676c)) (cond (Nat.blt j 16) 0x1067069c509802150d0116c06137c7e5537063a59ec2d4c86014a45aa5ac5ae0eb8518043ae14a011b12f50edb75805da5547f499bdaa4183b091ed46800620640724b24612fd0ecb75805bed2a51b418ffb5c743a04a1d08edd318ac10eb7438051c3f72a5a41ebfdc7a041830c74d62b0404aadca96090418716adca9d64b04193a0019c18f143ba74c62b05babf72582413f8063d4186b6a985c942a07727d92c10144a27360cbb51e90fbf7258a412a843501ba10c0ba8bb407ce47f0c8743804321cc601639060a5fb50dd88681317620a044b8047a47625a7e072e00fda65058d59bdff49aadd358ac13eb060f99f12c8192a0165d1dcc46500a964305f89cf1ba93892f9a98790d84aa41836060d0321d02010639c19fe461a85c43b04ac418a42bc2b9062cc7d57b95a8390afcb8509001418e9004063b000c197700673e00573f0040618800c19f0002067c402d1ac19fa067e07190f4ee0186d061ac1869063d54bd4ac19710638420648c50632a17b70e06a16bd362061dcd8109d1e4d9962b0062d40291991a8b9c19f714edc1870063d8186e067e4643c067a5a9818620618039418439818f22650ca653805edc6c4fcd1dc18757ad12e66f063fd4cd4c6a7194e810ee0e50629d0b89c4b9801c19f4008743404ecc1864526062f0186a32b067d43a1d0a014370c874280418fc (cond (Nat.blt j 17) 0x41ae02f33f406af9ffd2a418a97bd061e4186146f4f72ed067b5f94b060c418cc88197533753d2019350ecb84804e992a612e58e8174b963a051a43b6dd20146d13b46fdc75329051b43b1d520113d002d148818724fa4be0a2329065b12db29d4ca410feb848051a81822468463002b42d53fc2fc2c0b8c19e37bb062ac18370087432051883ae10e014a84a5291f8bf419290feb978053cae3195281dca652904be52b800a70b80b94f50a83760af4f906ac0b8cf901aae7ef479061e598deb4186906294183141d853852fd2a419f30cb754804ca43fb2120100cb8420420b143a4a10cc90bac187223b2ba326066e9ec804f50b50a44f13726e13dec4bb8c8c2e995201528087541805505882c1087410805d258c6811298f486c1da6310904186a43162667401d6e98e8184ba63a050d50b90cc00aa0a94ea4e6079078192e003b2e1814b54af06c007643205ad1a91fe1e911a0e2e1061a0bd9d0e486c14fb42c0c8754805ff80064a81ed2cc3ae14e010eb854804780c91ef59edfe5de5ed418f50620654af001d41c12f81dc19270784b0069ed0c05dcc06c3a77f27f02deb031c03b2e1014ad4a71c6f9dddecc18c0072075560063c91f2e17192c12e900ca93307f724ca412fe471012e01c5fb018e81159216e992817b92e34a185b943a05f9018f23ea01a324001b81981ac18fd 0x17264f906688fa0fc7fb299641435063cdd3298a813363bb1a2063b13d800fd567779064d5cad78401240f40fc0f51265620f855c9019e67224aa53472006a6fc061f81afd0a507d0ec8648041aa20ec874804d98d063b818ec00a652504947b15cf5a8ea5718ac10639819a14fe092807895d8dad4a0f80008efd4a549c1a85d403693b317b7800ef065f03fc3c49c93b818f7063d418f35003b59501562064c12c42e4cb819a8ca9d65b04197c4f9caed65a04ee8cacca8ebc5d818e04ea01950c42414793c18019c7062b06063c94810e5486813b70678cd883065e000ee0e70f85346f447c5266f271bb92ddcc138c19e247035ea9c654a051d81976da6520907f59482410620ca6548053e8cf4ec800e90e20f36ef4776e906bcccadcad1c91ac00e00e23af0e40e8532061a91e01c5480bac18be062899f057e27e466c4c193e062b818344ee06098ca0ce419f6065f1fb8ca920d2f51c5846ac65d21b05c8c00f00bf474473329478dc65329051e54f400bc0ed3ab52e0ee0bd06d581ae52f83f906b8c1824678061f818ba061993f06062a8c9019f27ea143a51c92e40150c4c1683b595201321653d21b0400ba52a0b9526065bc19624aa062a9ef8187a470060c8190c8c197633853e2419360cea12ac4151b464721604741d1cc8164002dc2e43a02fd4a42e1494196e068441961))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x12eb0f785ca64a055d8ee50b8016e5af13d5ab066ec1aa947a061d41a3b36852f063fc186306184192f40bd4ea824f74f9474062fd4c43d53d0013d16e13c538754921b04981df439d3e43a1d0e014e47a0094c11c54bc3d83c4013b5a7067c019b70087532054bf69d50a41e8fda7a043fa14e011821504201da6410905d6e992810f23fa1ba53adc7542905084ff86f4057e3ff0e8854ed2b04e8818fd016804fc4b8ff55f11ac18f0335339060c8183406198b0c39948418b0066e1ac1194b8d4c13a8ec519cb952e018fc7743a1001a7e13f13e13113557f12d3fc46a061953c8c068ac2f82ed3e0183753b061cce94752924192b063bce98cd019e9066bc32a16e592810e0062b0cd518d4c93a019b246537e4b6063e9dc8cec012d12bca854290729d50a414e0520537621a050fd3f53f00060cd69c01d50801338004dc4ac4a44b44942d93a4186b5334ea2440b34e152143d0854218057faa5318ac1063a418fd43c76d4ad004c848c49019b112a1341265740b30ab401ab106cac18dcc1cc948c19f42a73c1a3c068e03b594a017350649c037195c1062e81924313943a74c52b054b419bb2000ff1305701243ed56c0097421049c41b3172b4b3065edef4553733f360fed510904ab1d2e98a81a62d51b05ae13ac19f6003e83ed5ad59c1a61065ef72a59641066a419767ba26c (cond (Nat.blt j 20) 0x1fed960907b67d92c17ec225069e801761a717d1a65e55e746417a17b067cc19ab7af0076320041baa06dddea8ce05c4400d9643041931060e58fd4bc18374a532f3f41e923b7f95231f51f7017886885d85e979068c5e118c48c3ec2801b21071069c0186c7a638d56e281a235a018306dd5ea0fe0cd802a59141064bc183762f32d52d3317f70668d4847cc7d4197f065f4cc90d401700689c5c978819ee066a9ff019a8066ba5d7592c1064c5e53312f4375661f7cbed97a05598543e43b1fa064997e9f901a72005b45bc5d419eb06e8c1af506bcd69419f743d4ac0648d5814ccfa1e8def54c5f8cab019a5564069c72bb592815645f873ca42a047dc1a61438c75d64b0405bb16916b0dfd419a5132064ac1a2552da75c64b054fc016f1785b916977d32b06495884ff94f9fb419770688d3dc6a8016e5b8169065069902066a9df81b7c06181de83dd7a98898b8183a065d819a073c77c06b9858cf8c19e45ae5e61b81a05ec065c97c0016d17616b5b71775b30f60640698c183f77900653210418ac0ed0735294a1068061f1806ab019e6157a1af99a818ae00754300401d5088100954300482f9068f4b9d79c8ccb8cb815e419f24313bc005c45c85985a05816b81aa8067894941911f43a43b94f0476876a5244780ec8538053edc6396f32e10649419f04784e97a9064ec1935 0x71bb64a815bc3683f65bb066b65d7192c107700d9213041a7b0ba7508056cdd65882815b14f21ad5af4325b0006f86ed8b06f17a189018e4064d1fa10941a78066e0197c4331ac1b1437620a041a7543012a064bc5a15c616e9d2817f408543080401e86286241e7069946e86e06dd2941953cccf4037190c100da6430418ec57906aa00259500100a6540040319500106a8c1aa1069fc830c9941e5f195281069b85068b96f84a0032a54c10e5069ad35b07e1fed952907f7254a415b95b3120001a3b5fa5fe1ad1be47b32167a06aa1312b97d654a04036a54c106aa32f595281625062b4ed1edc3a54fccc9cec38c19b1066bfb67d96c13ec7a43eb0ecb43805a006b06e06a17d91d57e06b86a97d02a81ae006af1f91ee819aa53c5a72fa00d965307fb6596410a64a806980cd02b5d81d89d916c81aa0068882b15d418645c19a03e70aa006906d51c869c6ad7d52066e5ef502f1216c4406e99ee5d00d6430059b9ed803550cc1061ec1a7f006846886917c91bc6a0f156b819b60ba7428041823168064e45068edecc037194c15a9f19528156406784046b5ea17c17e5ee1a4068cc19fa201820066d81828066d3fb59424163b064f4c90036994c153e7325710c2064c0ac5fa9fc0ab01a7e2ad626668222066f95855c8abd1462467348991a80066c420f82819bd560017a119c1a27)) (cond (Nat.blt j 22) 0x54d8c5ba0fb2a36f8067d1ec8066f1fd069ec1b694285ef066fc19230648419ef1b70ba6438042e9906010e10ee0e32b95ef5f15f0019b07ec1ab1069e01bed060a0196a4255ec0648018fe067b1d986996c5bd0da46d019222ba1ee007e47e99ad8941a77063cc19a3006543504694ae020609908c19f6066e818fe063f17d45842ad7e85cc5d05f85d401fd2291f96696650668c1a750fb5ad5f85f4067d419f3067b418277f95f77ab06ba41ae706bcdea59b44c419fd43b43a0aa00dcb75053986f8a890d801fb6651f62271f54e406a916e83e41fc72018237ff2a408743080432e14e016ed0f052b5ef543960b04197e06b901ac1a401f56611f71f21f106a8088c7cd3802801bdc36f5b60f500fed63057f8c07afed962907fb650a4106189ff1fe16c89f42e9c86015a35ee06ba4029d08415bd0679819e21b95ec06aa01b625f6122ca9d62b0729358ac10ed7538045e01abb06c86e17292c17f8fed92090439178dd5364ac1007d92d01d018d488db100835f1007947907b07d8193c07677c57a5e0066f178401e91f44b21e71f56351e31e56315f107206138d8418bd52036a3d6a039ca5790c1a7f36543c0f906afdfb569c1ab55b41725ba7f3066fc5dd6fdd5298ac10bf007c87947cd8cd2c078c785f3018bb217895dd7bd8ac1c13f8da0d063e56981b631ae066ec037188c1 (cond (Nat.blt j 23) 0x41bf50e95ff5770a553413e1343e13b83f206ae1b81adb2df596c1064f519018390619d7bd1f11f41a3f09fadfb45cc1b35008e49a949c18665ee3e1068c018a25e23e262c06da1dd0023c6a723e23706fb88e08fc8e41aee26923d52606b983981a1a071897dccf87d001d4c8011c1b780e00682ebfed932905d4a582c133606188183c061a8036a4cc12275e963477b77d0b85208047c825f71360652e106cb988c1a2c068a18c88b58f11d53958e87cc06a15202392e60619c2e81a69008d53fc8c08c48e1a8931ed3375f00bf06ec8a06eb01baa064e818ea063a02f4df803718cc12ddbee1718ec1b75c63b058e4bb41ab10eb8508047a87ad2fc021d408100875120403fb2d811fa06f5a9060dcdac7a803190801060f81c232254b7008e08a13d99d41c32086c8197f070b0e3752e4008ac8e08b93d48988b41b6e06aa01aa432d5e67ae1fb1cdd25d758ec12e50c276d15fc5284fe01ab6001abb67622c63006ef47893846f87902dc18ea1fd060e8022523523406ae87e0b8d8bd8901aa15e856000a7423041932081bbb1e04bf1bc1e20b51fb008cc8a59bc8a13c1ea401d8c88136e2bd34af9da12ec19247b643a620a04ea0022f22467066c4ed1ff2301fe0ad3c1f178d4ec4881c253a506598db01acaec1a4df1b381a7c67a2865fa3b86e606be051f30e55b42be0818285e2 0x40083265066f800c9d44a800c1b200046a50036b000dc96704023f27052d2666b02610ed21b884071d01a74758742a048081b63061d419373bb725064c418710e03e46bd6bf061cc1abb23a4ba014adaa9ab82183ac1aa01680e20e30bf72a6e26bc06d801aba062c819f2373001aea26c26152a6a96ad26323c26d15afcf80021d5141)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v889 : CC8.value h 889 = h 3 7 9 := CC8.value_turn h 3 7 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782, v889]
      cases h 10 13 14 <;> cases h 3 7 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> decide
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
