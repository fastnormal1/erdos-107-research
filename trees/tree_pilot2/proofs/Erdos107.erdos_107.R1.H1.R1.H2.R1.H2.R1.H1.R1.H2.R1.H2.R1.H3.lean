import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,true)],[(564,false),(2492,false)],[(564,false)],[(888,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4006800c987304006600b987504006400b987104006200a987504006000a98730407802a61c41001b402ea5981001ac02ea590101500c98610404c02a6194101300d97650404402e5d94100f00b97610403402a5d841001ec02e1d941001e402e1d8c1001dc02e1d841001d402a1d841001cc40098765040071000001f040261d8c1001b8021d9541001b0021d94c1003ac02995101003a4029950810039c0299500100394021950810038c01d9508100000017c100ba93204007800d873404007600d873204007400c873404007200c873204007000b873404006e00b873204006c00b87300401402e18d01004009763004008400194a0087635040063008763004006100874350407c021d0c0100000003c100876230400a0006542404060021cc981016008732404050021cc881001d40210c8c1001cc0210c841001c401d0c941001bc0190c941001b40150c841001b801950581001b001950501001a8019504810000002bc1008731204006100843150407c01d0c54101d00543150406c0150c4410018c029084c1001840290844101f009421304074021084c101b00842110406401d084c1017007421104054019085410130064213040440190844100f0054213040340150844100b000009f04010c85c100000013c1006540604014010841410030042103040000007f0400001bc1 0x49c832995201009c02e995201009b836595201009b032595201009a82e595201009a0361952010099832195201009902e1952010098835d952010098031d95201008f82dd95201008f029d95201009843fb70e01008fc3fb6ce01008f43fb64e01005d43aea4e01008e43fb60e01005c42ea60e01008d43fb5ce01005b42ea5ce01007903fa1ce01007883f61ce01007803b61ce01006f83f21ce01006f03b21ce01006e83721ce01006e03ae1ce01006d836e1ce01006d032e1ce01006c82ea1ce01004dc2ea58e01005a436e18e010059c32e18e01005942ea18e010059032dd8e01004b42ea50e01007a825950e01007a01d950e010049c2ea5ca01004942ea58a010048c2ea50a010078025950a01006f81d950a01003f42ea4ca01005d03e1cca01005c83a1cca01005c0361cca01005b8321cca01005b02e1cca01004982dd8ca01006b829950601006b025950601006a81d95060100588321cc601005802e1cc601004f821cc8601003e01d8c8601006801d950201004e0361cc201004d8321cc201004d02e1cc201004c821cc8201005d819504201004b821cc4201005e403fb7181005dc03fb7081005d403fb6d81005cc03fb6d01002ac03aea501002a4036ea4810029c032ea50100294032ea4810028c02ea61810028402ea6101001fc02ea6081001f402ea5d81001a803661c41) (cond (Nat.blt j 3) 0x403b0ea642190403aeca642190403aca9642190403aa32387642190403a8fe542190403a6ed542190403a4fc542190403a2ec542190403a0fa5421904037eea5421904037cda5421904037aca54219040378ba54219040376a954219040374a854219040369a943219040367f543219040365e543219040363c543219040361b54321904033fa5432190402bf270a98760904026ba9865090402bb26c9876509040337fe43209040335a943209040333a643209040331f54320904032fe54320904032db54320904032ba543209040328a543109040330a94210904032ec64210904032cf54210904032ae542109040328c542109040326b542109040324a5421090402f9e4321090402f754321090402ff0fedcb80402fd0fedc980402fb0fedb980402f90feda980402310feba9804022f0fdba9804022d0fcba9804022b0ecba980402290dcba980402ed0fedc880402eb0fedb880402e90feda880402e70fed9880401ff0eba9880401fd0dba9880401fb0cba9880402bf0fedc780402bd0fedb780401f50eba9780401f30cba9780401f10eba9680401ef0cba9680401ed0cba9580401eb0ba97580401e90eba9480401e70cba9480402ab0fed8480401e30ba98480401e10ba97480401bf0ba964804027c0dc654804027a0eb65480402780db65480402760cb65480402740da6548040 (cond (Nat.blt j 4) 0x101381085d82c1012d10c5942c1012f1085942c1012d0c9950281012c8c5950281012c085950281012ad0c9442c1012c9085442c100ee7b725da4100edfb6e5da4100ed772e5da4100ecfb6a5da4100ec7b2a5da4100fffb721da4100ff7fae1da4100fefb6e1da4100fe7b2e1da4100fdf72e1da4100fd7b6a1da4100fcfb2a1da4100fc7aea1da4100fbf2ea1da4100fb4dfbb661da4100facdf3b261da4100fa4deb7261da4100f9cde3ae61da4100f94ddb6e61da4100f8cdd32e61da4100f84dcbea61da4100efcdc3aa61da4100ef4dbb6a61da4100eecdb32a61da4100da7b65d964100d9fb25d964100d97ae5d964100d8f2e5d964100d87aa5d964100cff2a5d964100eb7b21d964100eaf721d964100ea7ae1d964100e9f6e1d964100e972e1d964100e8faa1d964100e876a1d964100dff2a1d964100df4cbba61d964100deccb3661d964100de4cab261d964100ddcca2e61d964100c9aa61d524100dccc92a61d8a4100c8aa61d4a4100dbcc8261d94a4100db4bfaa61d864100bf2a61d464100bdea619464100d9cbe261d9464100d94bda61d9064100f83b690c64100efae5d0c64100ef2a5d0c64100eebe990c64100bb2a61c864100b9ea618864100cdcba261d8864100ef3b710864100eebaa50864100ee32a50864100edaa610864100ed2a5d0864100ec8af261d08641 0x69ed95281017c21ed95281013fa61e952c1015ae1da952c1017aa62995281017a25e9952810179a1e9952810158d3d21da552c1017893ca1e595281016f5d0f28ac1016ed50f28ac1016e650f14ac1016dd50ee8ac1016d610ed8ac1016cdd0ed8ac10139261e98ac1016be50e98ac1016b610e98ac1016add0e98ac1016a550e98ac1012ea61e94ac10149e1da94ac10168e50e94ac10168590e94ac1015fd0e9d4a81013fd2c21da54ac1015ee10e54ac1015e5d0e54ac1015dd90e54ac1013dd2a21da50ac10129a1d650ac1015c50e594a810128a1e590a81012821e550a81015ad50e18ac1015a50e1d4a810159d0e194a81015950dd94a810158d0dd90a81015aa50ae86c1015a150ae86c1014f250e986c1014ea10e986c10158a50a986c101581d0a986c10119661a946c1014ca50e946c1014c210e946c1014e250a946c1014da10a946c1014d190a946c1014a50ca946c1014c10a9946810129d0e21da546c101489d0e546c1010c618a546c1014a190a546c1013f50ca546c1013ed0ca186c1013e10e188681014810a188681013d50c9d86c1013cd0c9d46c1013c10dd94681013e109d94681013b50c9946c1013b8c9950681013a10d9486810139d0cae82c1013950cad42c1013b1086d42c1013a9086982c1011861da942c101399086942c101391086542c1012e50c9d82c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4063698fec7a04063498dcb7a04063298dca7a04063098dba7a04062e98cba7a04067b62c987fe6b04072167987fed6a04067787fdb6a04067587fea6a040623d97ec6b040671d87ec6b0405ffd97eb6b04066dd87eb6b04066bc87eb6b0406695fa987eb6b0405f7d97ea6b0405f5c97ea6b0405f3b97ea6b040661d87ea6b04063fc87ea6b04063db87ea6b04063b87eca6a04063987eba6a04063787ec96a040635b87dc6b0406335e4987dc6b040631c87db6b04062f5e0987db6b0405bdc97da6b04062bc87da6b040629b87da6b0406275b8987da6b040625c87d96b04062387dcb6a04062187dca6a0405ff87dba6a0405fd87dc96a0405fb87db96a0405f987da96a0405f75a8987cb6b0405a5b97ca6b0405f3b87ca6b0405f15a2987ca6b0405efb87c96b0405ed87cba6a0405eb87cb96a0405e987ca96a0405e7578987ba6b0405a75e587ba96a0405e3574987a76b0405e1876fe5b0405bf876ec5b0405bd876dc5b0405bb876cb5b0405b9876ca5b0405b7876ba5b0405b5876b95b0405b3876a95b040562987a65b0405af876a65b04062ecae654a04062cbae654a04062ac8e654a040628d7e654a040626c7e654a040624b9d654a040622b8d654a040620bac654a0405feb9c654a0405fcb8c654a0405faa8c654a0405f8b7c654a0405f6a7c654a0405f4a8b654a0405f2 (cond (Nat.blt j 7) 0x57f18e9bdcde8f9818d398dd16818a17801e4032e61010af1a7cbfea9a0492e6327651a041ec7a50f52e403e995417830c842013fbfea5409072e3e9ac1c3d862a055bb61ba96c100306e6ed06f17e5b64bc36a66e5b807c3e607256ccb8da6b0406bc7235d2e8da19b16d81e8ce16f93a95d81ec1a5b84025d94c13a93a51793290720756f96335fb5b3eda9509041d7b6a54a41075da9ea5b055f96d14b0032dcd010076322041fb72e19641cbfda8a072ffaa281732950b05ce544281223639542a048a032cc8201da9fe5b07fa9442410b8643804ff36a7952c1d86e54b056eacf618a812bd862a51b041d88420101290cc98d96812d020654cdc1d6e40c04a333163557f0630cbfdb8d40fcb7380404d7addb96b56dd2a5284cbd8cd5f41852c55ec3f2e12010fcb838043a402e6108117000b983204036995c11a6eda5219051dcba65907b6994241983a52b043da6e54b0508d19c5002e990a010ba643804ac89e020c84201013cbda98a04cf55ac0000002f05a8178d4942e1d5201cb7da6b044bc03699541eda651907b695024126c1700b8742804020bf8ae094b200976510449f72dd9641eda965907b6a54641eda9549052e45cc8d42dd90a01011cd18ccccbdc00000fc101ce7affb6a8101cdf2ffb6681019bf73aea681019b76faea68101cc72ffb628101cbd8e263fb5e81 0x10fa4e04b806f36626acb9d54b041bc1cc3ec02a5d1413ba3240fdb838060ee50a816c3ad3b03a8053b5fb56f53f3ed6f163b0ff0bc0a60f17214653f53f37706a967566b060b01e8eec6a4188181bb4eb448c1b41f02e5d5201a97521905b083941b844af009987f82e610e012e300f81b3a86e843a0ec6ec6360fa5530b60b3210807b6988641b3d982a049de60e98ac106e0b983080467f4982a51b0660a986c1dcba619056db69ba96c10e70a77006e262c0f00ba73d6f20e27bf0b984180432e106010084302048dee3695281437650a04384a59f5ecf65ca81972a51b0406ba6240e8218650a04e1006b86220e60b4008321204c0b982180404af2ff0ad0b97438048b82e02a91328651a042b000b266a7ed62c6b25fc0e01050cb9848048a42d02d429c29460a80ad4ab3230a914052e645a1bd93e81942c19a1fad8a93f8eb1ac17e82f92d10a080a41c32e60a010cb98380429430aa4a83200a698a643a0400ac6304ea3380a498a642a0404f47d3e0e99aa97d02e02a9989f954a136f0b86da5b041f49859ac2b87f50841d944201eda510904bdd2ad7e402a194c113e62a3aa6b60715ae6a23620b8cbfda9a07f2e996410b974280769bf96c1974a51b0518421d04201d97e54b041dc2e990201078079006410104ca4bbfb69842412821c84201972a61b070f65ca8101388d078)) (cond (Nat.blt j 9) 0x5f909d8a90a981ebb6e94241edba519041b7b6e55241076963a50b0402e5cc8173b962a0402e58c8106e962a51b043f6d8e01531062a36db952c173b641a040060957a9722473470e00653070401d94c010c87538058e56fcc26576b6bd00a8657041cc1e96d05a9e9802a615c14b572b6ed66d53b16b0cb754804541980f36234af05b54cb2e7696c1db7ea5b061ee552810647f300591ba1dd0ff832e55201276e7a96c14f652c18ad800715b500dba63048e81a4fe96f07d99f96a95985bddf1dc15918f98f03d323f6da816a7edb650904ac0321d0a010c87438053c0cd832e5d201a965219072e769ac1631016b01a16910c0313823665eddbc1b12e061cc2e9d52016292af26771e74cb407a67ed5aa00dba67041955fd6c4591ce5cdd6f5ea83ad1ade6a767f0b0edb965905be9b899c9e137007630207b6d8c241eda63090402e58d81380372e04167d67500fcb8405de08a88e08e8e00a9633072ebf96c12c32e58e0100b973005cee98a81060da6e52b044dcb954905ce550a81060fc00f92bf0effe5210904072566d1324d5b4fa4481ec44a83f6dce01676edb7659040574415b0fe04807f9ae001d94081edba7690418390ba75080451f7edba619046752a61b049cc8ac32610e012f0003e5ac4183467367d77872956d2558c3f6e62010673b224a2fb6e996415769bb56c10f9 (cond (Nat.blt j 10) 0x56b000fb63500edb97053905b04e45a129801e976376d5376336f173172f0b874380403f6e14133b5b35af5e762b1ea1b117517b56f6e5178d86fa5b040060d58dc3d4506b62f6616ed1f47e97e766b060e85ed3ec672f00fdba505dc93c0bc980dcb07f07886812887b85ec7bc5f069dbe9aa0e99691cca546c13ab1a91a87631aa4671ad1714211740018321f17e472c2f06340f200edba705f943fae62014ec516c8cf99a1cc8183513b13d63c4f6061a14999885d9999bc9e00edcb6058a5b9caecba53dcbac19c1a3b6e94a41cbaed5b042c83fae0e01eb952190402a540c143a37457c57a00ba832072eb552c1290832a51b060ee90a814381a0164065c3d962a060ee58a81d96e54b0772e59641839642a041dcf94dde1ee9928107500aadcf50d4916e0742c687b964a04701ff418646291bc4e373b1687af6f72bb060d53fc58d8cdafc2f57dc01950801246a5bc8aa0ad94edba54904f3210a63832e5ce010c8320807f2e59641327640a042e590a01964a50b0401ae1b06f016500183a5ed5ff062f818bc061e5cec019484011a24b87a46b462a060a9cf1bb001d8c4812af006321104320c8601839542a0402a550c11a9dcba549045e4a99b880060c97dd7bc191c2312757617357296b90a4069085ece6ff062d007ea0aa4345ee5f61a962207813006c6e86e006706d 0x418e13601720a20e06ae53a6ac00986530418be0c9854806a614864100865260467303b636e0c98428045912950cfae9886413ee0cba8480772e9da4117712416001cc418692396ab1690790b76a55316a30818f64441605406aa5ba4a643223c066ea65219043fccc43f41e0ad401e4093210804ed48d5ce5ee5a9c5941d42eda854b5ac5cf418f20fa13c2eb2e55e7da6e65b048e0d1ba729651a046ec65f300fe6550419b6dff9ac172b651a070f6dca81008b9a804f81b9aa8b908c91f81901bc3fae4e01327062b84de4e9d0a817c184006722b7af5fd5790619d9f44ec1ac2a59dd48c02a594410f14240639c4c46087d0c019d548418e61305bb2297a36a562962337d0ee008742604af88b08806d11e8021cc80117b0c983280402257a96276714fd6a1065a99a52b6a610424137800874160439cae47e485d9428117700872100432608601004bd9c5f0a56c7fc183b07d0e63f95d395c85e8daa5c9c6b47ef0f6e0a81253e002e6088110388dc42e579c2f2e5ba96c1c7db96a0404f412a447e9df93f8182a6762b62b0ed96519047f04c05a05c91a45cce9c5d44d05fc5e03208420113e5b8c8d972a04d019a018284e61f677a7ae126581f19c83fae56015802e594412ee0feeba65190402e995410dba83805187ae95064183a742a04d8c2cc9ff236e9e81db6fe5b06e9f952c1)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10095215051c4af818b17f93bd72b5e5060f499419246f97b7062f5fdc48cb9cab49ad5b4ae49989c9f95dcd9bc3b51dc9d49d0182f27653327923d4ed26000af418b07f83bc2be00a951304ae3fae946412a93b67f200aec4a5bdd68caacea4192a605d4377d4233bbfeba619046c46c12800063dcae449dbd5684aa4182d062ec19283a7585cc02a1d5c167c06906a501a01ad0a1e81ea97d8187c00feba30403f6e9c100feba505cbd537fc7dba6a042153a89b86ac2800063c508c18ca8c18271b30e56ef57b6ff7ab43100a6525051f11e81e859c6a4ce01f8a988847c48c08a13c998803b2e4c106f0b722900a8018ff062c06c1bf1ea3fa9886411b6db9ea6b04ce0cd036e612016ff0c87548045845818b81e0bd97c97f93a019ab0087421048a488c36e5d2010c87208065cae86c1972a10b07b6e84241009d5fe418a5063d0dcffae9da4113e00a975705995dd5fb578418af2a30f10619c68c2d403fb2c416ee6fc77a2c4e7fae9964146b36b064b82a41a46954dc1b4036e600123a1fe6f2c3d982a0471a6325060d44d001d0c0813e212a638543a10b044b365ba96c1feba109041c42de58ae86c10018a500a9653049a03984bd188180192517c0642645b62327e23fe1a13bc0eb9838044b01b801766b80a60ec00fdcb60420028018a00c02a59541640062c1ad01874532262 (cond (Nat.blt j 13) 0x108751080400608de95dddd9d7cc8ac4f42d9c1927b57a977f063d4192f2fb6fd66f76b5e7065e9ff45e41e0511fa51dd1cd0ac029944811c2f8884807f0065211041a262019b63a92305a15634ab4a92a70bf24c28d2c02f8061f111274f26e846c1bd3ae2fb2fc27227101877b2f7062bc19762273818f17677a5064ad78d9adbe5ec44e403b2e8c17625ee7727fe314814891a8b46e42600a651604326106010b81fb00c9844041e13dc1a2000874220419af5360c9430804e842dd5e50dd8428127eedb6109070f6a0a81a82b61b04035dc0bb018a400a5415050fc7ec03b6e8c106391ce85a0029485414a17737eb066061b5fdc18bd7355e17657f1ba652190402e994c100a6513053808fd4d819a30be1ab1ed37c3760f90e2da6eb5b043e49cc9ac2c7fad442416a40b9a72b51b0769f952c1c3da72a040062d07c04881bdca9cf1fa1a2f06c4f962ef06389fc9da1d9819356e663a6265f6060c8182a23b762065a0fb81c17a13493e928913ea1681691361241b51644362458858c46a22aa0076210044a1584687ba42a040065944fcee45b0c26b569621a50b044b21ee98a811370c872180485d90281013c818660658148a0ca546c1327641a045ecabc4ba1d2946c1641a50b04c9d0428100193a00c8322048e43f44d19c43fc4853944885d85d53b419e07731f700192012e 0x1002a023a2064e81abd6a4060063f019b20ba59b00ec018296e52454ab063a400a600fecb60403f72c810ceb418266e21b72fa62c14a70639400a237c066b1a899f91e819fb064d018f66da07606adc1dd90b40b200a751305d4a946c15324ee4ceedcba590418355a509c54eb4b1296f946d23e001f99f97476072066891a1188ef18e9907aedcb6590539c3f720e014ee0ca741804329d0e010098436041aa45bf0983218069cad86c183ca72a04036f6676272c325d0e010a95bc0019250a30730cba518065ee95281067060f5194298032e60815ba34325d0a01621006fc32e5ca01973a52b04ab019242ec7ae012f51d49b14ec006a666dcbea9b04d8c18e7065cc19e26690fdca9805181c743c1cd088018fa069f41864062f3b72946416bb729964100a6517050bc3f7262013720ba0b30b553b72e8241edcba190654ae86c12c306494840e33fa9946412fe2b301f5ed7695b12fddcbe54b04032d0c81dcea54a043f710e0100873ca52a045fea5219040060cc18ab062d576fb73100ea65507727a96c1063b771fa9ac173c952a043f71ce0101094a3ff6f3061b7ae7e96c1dceb98a0403280669d09bb729da410ca75480418be06984197f7f87f647e43637b72e9a41edca6190772badac10cba548048a3fad946414f77ed228edcb60907b72d8641363a51b60b069d6d86c1)) (cond (Nat.blt j 15) 0x1064ec1a350ef3f8069a019a1065b418eb067e5bbc1b240a80e30e41777bb20029484c1edca2190430a8112dd4ec2a9ec42e02e42ea1f2552810bb069c00062d4be0388bac03f36ea0a3065f01aff063983a82952c87f55996f83f71d2011ad0b6001a61067881934068b82f02f419663f100a54250465352f40a21d2bd6ec7e80060c8398180f81b992f81a3f065e01fc2e81afb0bb347c7ae948641067533061ed5ec3423068eba75190403bd068f038db8c1f12ec2dc2e0029d48c107807d00a6523056d4a812bd9f7ae9942411e806500c983204ec05ba6e54b0432990a010ca6438059898a0ec80064bc19397af7f33b1002e946b60723b4064e019e4068cdae81cd2c82b82bc589e989c8196c06bbc02e9d541082c8fdc1a2c0761e20a34ad1f91f4002e126b40703b2064d819e2068c5ae01c52c02b02b4581e909c0196a06bb4182400edcb5047c42b41d818a34ab0770680746690a10819f106717a064002d906b206e0ac4aa3207623b006288196806bac1934067801a2f6b606f4ae0aa0ab13e7a226e0750760670730a05241a93c1d09d889c1a95d89d43e1d0e014a567196ba54a05925ce590a81a973219041ae11631018a283c962a06596e82c13a6636006dc9ea6b05ce594a81171002b063a6064801970065918e81b9fb8fc8cb3a99442411735f7edc96590432590e01 (cond (Nat.blt j 16) 0x46d83fb2e201067e9e98006ae45bc3a82a83f72e201063883f72e6010fdcb38043f72de017630699419b7066bc1f41aba3fb7bf7ad7a17a7577573128067d5a12670388032e98c1256e88124edca529057f42106b9ad41b0006dfc5a1e9175707aa125067c875b819b6e206bb81ba76ea00431070519d2010a8dd90a41a2cf218a812eeedc8659054d819a001edc18631635653c1ae7691a819c4c81b746e96af75f9cdcd0001af33f77ae06abd0f002a551c1edca549041b5588c06cc9ab8197c5c1bd6e3aa5502417e7edc9549046622624ea9520907aa548641181d484201216520a0405f5b3c952a042dd886013676e301f99ea818361365a6184538b76ca5b041ab943c64491aeda84f365b3c762a040069f44cddfd0b4193f76f0fdca8804f89dd03bc2a54e8ac1689a7e2007642607b72a56417a4060c0032a5581edca509043a3b7254241edc9519045c92170301b390c76418042dd906010c96418041d908201edc765904c00a9645043d650a942c173c962a05cf250a812acdc9e54b04f98183a001b32101aeb643950b05a9818be3302a9b3c962a0400b76438041d6df2a5a81200182e0c82013ed13f162161001aaa3ae2682763b40ca54280432590a010b8321804193c0b0964a51b044e803eedca5419053d4192fdcea98a05bf3aa55064100ea9550419207b42e50019e9 0x15f3064fc53c80fecb3807b2e946415ed06dc41a73068ac1911fb2faa62810787360ec0f8660001b784ab00632130401d8c9010018387304be06b801a3006ca81a28060815597b01d81c481c407065df98eca95190402a5cc815b82fa069b004bb06af41a255e90608c5ed78c1b65069a419fd00cb73604037261010ab07e0e362f001b284b806ae81a227fa3c18200d1b81b2d07006b06bc84141a36067e885e006a178001b27060c5ca52dc1ab906885fe4e5e506cb01a294327ff0fec98805f8018205019e846c06e06922a22006de90f0c06bc04cfb2588641fdc8659043725ca010dc9738041a30067d0fe0bc3b2a596415b90dca978041a60077705c5fb0cd18983ec19dca5506816e3ecb965904ca7b2590641c96e54b0596c04ab06ab419f55b91ff6ed0688419fd06bddfb43fb2a201eca765904185c1bb72a524100ca963043729ce015a2732a51b041a3501ff9bd8489fb8372e620100cb9630528819b406a9019ec5b01f61ec06d99ec018fc6944c372dca010dcb738043fb2de0100b872205cae5468172ba51a05cae5868132757700cb95507b2e55241ecba54904032e944196a541a04ad02a17d372bf96c1068841d90420172b641a07f9504241530cb6e54b0404700dca988041a71066e55f478c700fedc00435ec5e400954150546e17c19ff01f99af81d81d7b2dd9641))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1069e418710a663d06e901aa14aa061dc1e81839067bc1a614e50e70e20e5b76c95b044801ac397b25486416818696ef6f13b006eec1a734f70ca84380460be1ed0b81ec063b1cf83b6cf210a811a80a0dc8e54b043725d201379069adbbdcf4d8a1f299281001b7752706ca41a71061a41f98d54d5fcc186f0724bd0bf0ba0fe07706b00dca8604372a0e0106a8c19e97650699e0e990a81070060e36ffb2281422b7dc96a06df729a81dc9fe5b0729b952c1062fc0581abc4fe06c801a68061801d58b01866069068c019240b60b17aa06fb9206eb01baa069981fc4bcdb8e6cc1280f02ce84193c7b4073eca5109044eca9509072a7952c177f069ec006ec41ab637a070f42b04943ce58e946c10faa96e54b043e8dd037258e0112c23f0fc068e42e1c860187c942a0403780c2ec29804f306bd41a3d621060ed9c59a7b2a552410a40b90b75fa681a34013c41af3068ed7fc182f0a700ecb8504f0fa060919b81a32fea95490773faa281001b3d141aab4ed06bbc1a37060bc190183706b7fb065cd28c19670a506cd57a57dc1827060a57e5d00cba5304196a0a307407e0783740a276e06d37873ba42a04f9b2eb952c1062a8006ce41ba0060cc19d3a4196f063bd1fc5064c4c85942c14a3069e17917c8182206090196607f33e6e5a950e810b9632804006df0183f7374e506b9c1a2f (cond (Nat.blt j 19) 0x41a6d6f393a652a05c93b2e986410f98438051f96fa0edd4a81fe65219072df996c10019ee6968c187a0feca980403b2e84106ca81cad06e903cc372dd2010f35af00cba75041c2000ba7420402a1d1c118306981b98ccc36610e016ff001a640679886660ea53ecb9ea6b060e594a81334003ac3a81bf9ecb8329041bf6381aec57706de95d8183406b8818f073c0da854804ffc193906bfc1ca2061a41ba3067843fd0b8c81d85ced94a81ecba659058fc032e60010e25360af0b753b3f127c0b013b2e546413ff2188589f2dba96c1188c4057006df41af9071f10a1cec186306b94025944c173b951a052e32e7a96c1522064a373faa6816b16210d8743804006eac19b553b4f1062941b3d0b906a941cde5370c2f02f41beb06fa42b8ea18dd9941e7b2e94a413e96f4524001ba906bdd4e41b3b06a8c187b0b06674ef2820c2a41f419fd779001ba206aa14e01b3a06a88187a0af0f00eb070a15941a01981d4006e9c3bc3a81bac53706ce41aa94b20e91f806e841aa706dfc18a9241aa1665061d53b41c6c063d418e1161183069e45b01a848bfaa596416fe067e805350e706cdc1aa706ea83b43a0186963d0fec838047d0032e0dc10f4001ba20719c187a07d060f13a01ba70ea0e506db06bc1f81ec1fca009652705d941a736f728da8006e814b119818a20652108054bc1b31 0x12eb6654a800feb650450076522060e994a817e42a80cba83804381ad5ce49d40eb65219041d01ab57212eb0dc843805d4ad86c17bd001c3406df01d213a606b881abe17e179241b2a42b0eb83280403ae0d0100fecb40403b2ccc1062a8032e0c01402b910c1e0eaf723a9ac166206c8805326b936f2f95f32696daa40070b95d17b41bf073e06ad81b601761710607b83f7062881a30062b870753019fc1003b2e0813003b72dc1314bdad939888c894fb018680b9001c29070ac1b3d067e55c57a818e106937b0628daa4eeca6509042f018b80619948436990a01001c2856e5e706fa97981b301e92241e50db83280432e0ca01061a8187c66e6a4ca65109041a235ad0609c18b15290b983280400708dccd5a557ad3ec061dc1aab16b16606a14372e0e01edcb9690549018ab6abdcfeb9a04ba8c23a67a001bfd06ffdcbd59517a93e85be062d5d36f061dd9f43b03fb2e6012018ac4fc113900069fdc94dc9385cfc372a12012a61e82a701cad6e81bbd062c59061e41b2516313e35e9418acf194a813e308743080436e60e01676269eca6519040372a5010a27f60dc983804187bdbfec9a052cae3729e8162fdc6fe5b07f950c2413b3ca7e54b0406ff069d41b37072e96b81baf137132369ca65219047dd8899b8edc3a419205fa0760019f706ebc186f3e559200a983704372e1201)) (cond (Nat.blt j 21) 0x41bee075c58b43b49e002e948c10feba88059a3fad482416f7c96eb5b040070b41ae706ae58c41bb50688d3bc1bab06b841c65070bc2fc18ff066941ae5071d41aa906aac1aed1e91e400cba640403b2d8c13312b9dcbfe6b0402e984c136743a060bc18332e97a573d5caec02610981070d99c01822063b9df0485de91d032ea0a0110cbccc022ba06043d0620b6074e83e032bb2bc001a72061d082b72b29f996c12000ca752805f9e0e9d4a813202b509832080437290e01069b018b8738098210807f994424182a651a040072b071b76fc07190862f778070c01bb4074ec1c7f06bc81cb2071a86e06cd4c8325d5201062dc372612016e80c2069e001b51b03cbfd2d9703b2e9da410a34e552101bd81c3e00a7653058a01c2b063fc29c18e70659c1bad074d01c781b11ac00cba860418e00a706b063d81b14ac3001c675ad626070a418fd0a506394196506eb41d3206bf41c761af1aa49c9d7e08062ec1a690c18bf06a063d41ad4a949d88681001c63071956ad8901c27071d107255f61818b90699c18e500eb87504ed01af200eb865046ac698de018b576b06b941ba9074b81af70627803b2e00110bb92ac8eb752190467e7201e98dc0070f81c601a81a35a6071bd7fcb720375062c97c41ae20708818f607e062f81ba6074ac1af43b043530d38f062e107c2f7f72dda41 (cond (Nat.blt j 22) 0x16fe0e98218047d1cdc1b276f70d97438065f2d5281132e994241a65b50b041afb1406a0064b11fd7d8365c8601ba6c54b041af8367edcb509065f2d0a81063e0006bfd9ec1bff063069adfbc1c33076d81b29072bdaa41aed0b300eb65507fad94241379eb6fc5b07adbf96c1062061c41957c018e7068ec1a3713c0633b400ba51304e80466e08c959c97a819220759806a906b9c1c6b3ac06c8c1ca906be59b03c5cfcbfc1aef0659d29529ca25adc1ba500d983204006b941c696a906bdc19e106c941cb706d840369d94100dba6104369d0e01198e99b3fad8864166683db62a0439c1b7e065b363ae9e810afba7c54b041ae6001aef66b06fbc1abd06a9c18f7eb6f54b0436d90a01001c7206ea86c0006b841aef06ae4bb01c39070fdd85ceccfc1ba9001aee66606fa81a367ba06ff81da12a8081b3873a2ac52b06180006bb59941bfd076801b6906fa41ce406be41ca906af41abf074bc1d311cdfc1b317bd56c098420804193c6a80054203041aaf3f0edcb76904d8c03fb2d414fa752b60b050001cf500eba65041ae663e06fd81d7906ae00218c981073f01d401d9480108193472606aa0b98063b2a72a42f74362a24695af074ac18ad0639d8dc006b898e81bb400ba65704ce1cb41a39073852ec01f01eb5ab07a0b4064c82a4063706eec1a277ab060c43f01d948201 0x4183c06799df1cc13f81b3a28183e081b683733463f13f300182fba5c61b043ae90e01edc61090473fb001a6306fb41d686f8076fc1e2436e0fb2568848cfb4390006989bdc1cfa6f63019b4068f01bee071881ae8064c8183c481da51ad0da843805ea4942106ecc1835060fd3dd7b85ec02610d01066f9dd1ca01b32edc6519041835060b4dc8029d0c813be0dba43804ae0182506cf7f72d8241fdcb61904f902d41975832a61b042f00068e41ca16ee070e41abf060cc1a33064a44dc0150c041073c1bb003b6e8411a277f075e8428600531010401cc8441072a4006cb01cb006cf818323e116eedb651905dac006ca81cae3ef06cf1ae01c3206ae0182c068b0192217d77a0dba548041881ab506d941ceb6e54af6eb241b31361edcb51905e800372608106cdc3ba6510904ed01968726071f913294888c006cddacc1c2d06ac41ab30609c1a27063f45e1dde5b2d528106c918ac19243ef0d96438058d96eb5b05c891f8d1fe380cba6519072e944241626001c26070c01aa806bb1aa0006bf4ed5afc1b2f06d9418673390608cf99aacbc418a52f7075bc1c2506ce41cbf6b9141aa306bcd8dc18fd631071d57fd7c4e00ba64305a887e01b2406176437306cb1bf070d9732804797cb43a04c0648806bb06cada9cbb418a12f306be41c7d06cd41c65357c5a8cd8803b6d8c1))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1098310804483a751a04006a9dcf0d06a941c27074fdcec1c4f46706294183d06fe41b7f101ba73b206d0788c1e68076b01c3113f5e61670648c7841a21070e419f9067061ed4f5b43776106f9c19393bb1a9771061f41bf516006cbcef05894fc4a06e01e3c066d769f996c13bc4f893da72a04006df0a610d01aa473906a881c24074f1ce01b8c464436062881b2c077f81e61067f19064e0193c1be0e7067f9ee1db01c36edc621904196e9f18ac1061a83ae906010eba42805c078b4029d080142a610a04193a066b1b4f0ba2c61b064f6e8a81001a7b730069e41bfb074cdcbc1943481b73074c41df7078f10841a5ecc1ba37731c1b7b42c172d948641063e81f4187a07301f8763ae9a81070e807bbd8ecb6a041c38001a7572a074ac1df1078d81d7a06db4fec1d2d7293018deb41b7d76d0d97548058b1e071f80372e8c137e00dcb63042c81cea7e20e072c3b406ba05d01950c50cc186c00521030438818f141bcc6f1bb86b9eee94ac42c1965cb1b07b72c4241001a6d72207495c857101b6506fdc1d720779c1e2a077a41e2e06efc1bbd1428d0b58a818230c18e90629436ea1201067901b6c377124496ac4b00281bab069adc801d236ff077941e2800edba6041bbadbeba6a041fd898187f4290619cdf4df93075a197ff06eec1b61066ec1a63257d868c2610c201 (cond (Nat.blt j 25) 0x442ed062cee729528142e060b87a06e87f01a22fec6519041d377bb3e20ea1108c02129c1ae677b073981b6c063801ae0066d88c5757a060b96941d7e77a770060901bea5f5060981bee631061801866075f00372e4c14221019ff074d4f8036e5ce014200e73fd7e47fe43142ddcbfeab04006b89ddc1d7a77606af019b2115801ce206da018bc62d4d5d8183c42c3e4651ba0b0772fa9ac1070c8006afddd01ab9066bce0ba7438041de362e075d9dc81a30078841f802a611c106ce41cbd06d8c18b71bb57c06eac1c35062ed9dcfc47dc7b19a81a3f7f17a57a9068ede9c1bb1668edba609041bae43e068a01968065a81f9e8036e10e01136062ac18a713f0db7438046bc372e0a0182b741a060edd0a81741a60b044e0c067c0e13b751a60b076df996c183b751a04006ac9d9c1aac066881df5072c81b32075a83068a01d74070f81e2e079cc02e9d94156c4e45650744f0062bd3d99ac7ac7801a337e577d06e941cd8e959c1d41879061b43cc7885b0006ac1d941aae070c01d68764068881aaa070e81cb0076d41e2c079c41bf006ea01e98591c01c2206ff819018ae061985a5180196606588f91da84ac6c8d06ec1de8eec5a01d41d818a65ef170064b01c01a418a40dba82805594906df4197f57f1330e60cb7438044c20a9d0681741b60b0419e60043101044c1d46d82c1 0x16e27fe2c3f0006cb5f8819270778c025d0d0106d9821d082010087424041de27be7b4675061981c2c5e9061a01c2e07b07a981eeb601d6e46b3f2466072d96f81e81b402a5d1c14212740f9061a41c3106ac41ab5077ac182f7fb072fd1f8036e0c81d9ea54a04a0b77a94a50a842c1429510a054d819a911652e2250728c18a1061ad9c91a4a83b652a041868b65ca1b04006c881d2c7b7076e9ed81a74074881e7c07afc1b30065f09899801b7a079f81ee30db954804186d66596e86c1065d08a47061981c7214186e57286c1300060901cb4301d6206bf9ecc1de0079e81ebf1f0651a10b04c0618d4bbb7284241071e8ff149699484241652ba1b0436e5c60177b725071ac025c844183db92a060f650a815ee4b286c1065e4372e5201001af37a8076ade9c1aed076a41db5073cc1b790678c18ed5b255df4183106fdca0cfb81d63068b4fd6a59442414fb071c0006bc41cf106ddde981aeb0678418eb5b0076a5e95377b060bc1bf5201a316e456f4b223c069f76fb2a6811f0060d90da5f295281069dc1a61078c82bd306dac1b6fdb9e54b0432e50e0143106184cb01c775ff2e22f4237b7ca54a050e53db7ea6b040312ac1aea77f073a81b70063901ae4066e88d5b57e060c96a41da277e774060a01bee5f9060a81bf2061a95a01a3c078b42a8e06d981a760768036e50e01)) (cond (Nat.blt j 27) 0x1d8eca6a07fb284241001b6e075e0182307898182206b801d6e07ba01f2b06df019e82ae6ac06f983725520107b076cc1b6b073b41cf1079c818b72fdb8dc96a041d2e0d8754804ad81d37d8ec96a06e1f296c16abfec951904e97b2e886412b0963ba2b0418e20030b65f906d95fe81b630739c1d6f281bb54bc22c074b418bf073070bdf9c5077f5fe5fbc1ab7075941ebf07c881b73066fca95a8c1bbd06bb41af10789c1ee107c9899844bd00dcba1041ce04256b16232af26206288186a57e071a01cfa5750697419418418e00624a8062a00076ed3bc006d881d6c1c1bb0775070076981ebe07c8d18044ee001b61075ac606ed403299541062d81bae77306ec12ddfd41df87f47ea062801c6807ae81efd1c806e076901df6078881ebc07c8419e006da1ab41cbc072e8a0caf90fb727e9ac14eb00186030cbffb288641002b41eb807bf41b3c7f1077c81a81da047d424301df47f07e6061f01c64ed97329041eb507be00299454100a6211057b418b9077ec19331292019b906d85a996a49883f65d201072d81cb4072cb67b29a81d9fea6a07b294864153c0dca548050ccfd0aca5cf28ac1001b327e7064b01de8060075da5ce98ac10a25e5062c41de97e57bb06ae41eab07bb81ead07bc97c09f10a4186f070d455a147eea62109050c14c9ec97dfae594641061ef6ffaa681 (cond (Nat.blt j 28) 0x14f0063c0accaa89f0af84e8390182c06280b9c1d601bd0019c1d23074941d273c1ba9060f81e61060f41833063a41cb107c8c1f660700710fa63d064a42dc1c31078fc1d3107c941f6a06a063fc1cc18ef469241f2e07bf41a2906ec41f6006add7e4182b062a54892a018af00d97440403721c0123037c074f42c8192100a9845041bbe062a20f65ca81376972ca1b05607f0b8420806e365d281072996ad6bc18f45b13a64ed001ba10768419ab060d81e39060d4182b063841ca9073ec1881ac18f70669c70f2635064842bc1dab07bf41f626606ec062fc18f5063ec1ca500cba230419ae0d3b528803fb294112f3bd22f3bc060842f4ae80701cfa073f0187e47d5a71a14e73730bb0b01a2b97c54b041bebdcbfa5b04e800641b7b060c01e33060bc18250ec62f0a9076fc1e31075ec1da507bdc1f3c009732505f681bee06fa81c6406f6d3c5ff01bb4101cf8066811e98e4b949e01c418b80638818a0063816d1e981c7e074c01fd6ac025c84c15a25a80a00a3073ac2942e8372e5e010154c3a18ac1b77060b01b75073e41da1701be74ee23e074fc18f106fad8063b41e2d5c1b01bb1078bc182b0608418b7071fc1ef107cd1e7c1e3906de5894af8aec9651906597286c13661018bb07a542a10b04fe41a81bb687d964a04006dc8182706dc01cf2078a01dbc074d25ce842c1 0x132807bec4c99d41e25077ac1b33077841f3b07df81bef068ecc85bfc1c3906efc1d6306da41b6d0759c1d6b064df5fb29a8114ff8ec41acdc0b84ca91854b4a9c1da8064e818e84a107d33367f83c952a0418fd064ce54a842c107388fed7bf2dfa9ac10be2f0064e5484007a06ef01871079c81e7e07ce01f7d21ca41a3c079d018700619818fc073919a81ea01bf06fd818875f500d9732041d750e90ea16b060f44b19bc1bb9074f41b63076edd5282a20768c567a3264b3063e41923063841cbf075c47ba0f5d0a810b3060dc2dd4bc6a35fa95281062a57cff6e8424106a0b90b6064d018fc4fc001d41bb7061b01bb5074e5952427e075fc1e7907ccc1f780dc901a37741e6f061ac1861063dc1cbf665079ec365cc2015ef2fd07bc01de006ca01db607cc01f7306f901a302f66f4070b819b04775f0437068366062001cdb06ed4186a079b41869060fc18f5072f44999a419350e306ecc1d35074dc1c3d079ac1eba07cc41f76074cc1d31074bc19bb2c1e63075d41acc80361d0a0116106ea81a3406ef01f6906b89891280af41be077027b4b3d8fea6a051ec192907d0d8720806cf61ca81075e4e9949a1f2e96810075202041d3fc97ea5b0594a842c15b637e5ba7c18ff00cba1304ec02cc3b41cfe001a41bab061801e63060fc1835063ad5b02e41b3707c9c1f6c0c03299441))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x1671068904d01b7806ec81c20072b81db207cac1fa207f9cce8d068f1b07de81aa606cd3b59486417e118f241db5073e6cf6a0a8106e9819e82fe0b98428042e50c20107ecd6e6a0b186c1540070801f25062d59066d82d819fe07df01fe1075b01934ec652190403661081063d01d62002ec5b803b2e9c100edcb3041bfb062c14067e41f7507ee01d7366606e9c3b2a5201068c14b84acbe41b7e0dcb9380449c1ca1381f6d06c9d9ac1eb1062b4f068cc3729d20107df41faf069e14f4f32c066b81da407bf41f7407ee403b718c13c03fb1941066f8c9e4ee90a8107e80877e7a0dbae65b05d924ee9ca8177f93ba52a069cb186c10875208054a9842810c00fc06fb818a3071d8307d881afc66013f141b7a32207da01fab1c1d66639067b01ea606d901be81a306898ca069c1b685a507683fb184241172171001bec062841b7807a9018a000edca1054c04f003b2e8010c19e8075d81f2d7a432406db018fe062c01cbefdc65190419bb066c44b06b1dc86b4013906fa0187d07a80187c06dd01eaa077c81f6407ea59f01872065a01b81f2251cd41a681c032e98012e700dca610429c0372d941070e4fa419bfcb9651905a8c36e58e01064843d01ce7002801a01be2061dc1e7a061d8186c064881cea399c01ea6201d7c0f007cf81fa307a903c45c8186472f069888cd965cc681 (cond (Nat.blt j 31) 0x1078067d418e6077ac1fbb0a0806c01fb907ff01ef7641bb333906f841d3306eac1db716d06ed41e6907edc1c3d071bc88452aa0065325041abc5a098a653a0468c19ad572068a4032d94c12f71392f83315be003e47f41fb507fe06e41c3b07d8018f0074067c418e20779c1fb707ff06b01ef3541baf33506ef41d2f06e9c1db32a4068e41db11692f9076b4032d88c1201f7d3741fb7e73691a006ed15bc1926063e81a26077b0dac19fa067d8430dfeca609056e95b0e06b9c192393d742a056e9aa8cb41b3c729003d41c3707cf018ec070067b59881b7f07de8bd819f5165068d47e15b0d981ef96762e7063e4ea8af819f983c752a04371d0e01dc7e65b0400f11a406c076ac9f01faf07fd0bc41da5070cc18e807ce01dbf07eb41ff007bacd06e9ccb41bb7067a41a3107bd59c85841ba9072ec1fa7069941b61062d5a9432e332c72100b983704ae4906ab8accaa0db16d018f633c003bc4fc1c31063981cb907e941b3f6a307ed81fe807eac1fee1a206a076a59f01a6b07cd81dbd07eb41ff207ba4b06e94cac1bb3074941bb50769c03b29941067981a2e070abfb298641feca76907b2bf9ac15ae33eba7e65b05ee032e9d20106a9d6b4d94791336106e9578a4edd4a81076f1e17793db72a06dcb186c1003941c27062f01ebf062ec1801d7b00eda65041fa007f8c5dc1d7e 0x1071fc1dbb5b93ff079ae1f6a5281068f01ce800edc5307b7148641739420a06a5b14ac1839621a06cf658a8129ce484281a92c41b06a4b146c1fec5109050994428177d1f65bb12c1edc541907fb10424107bd80161064e16a4fbc1ef9074bc1e3b06ed41bbb779fdc540906a5b152c1035faa5a81067b41e3907eac007dd04f01ae6064cdc070d81e3a07c981e6e064c82d01a320719818ba4363efea9fe5b04dfea9519041aa007ce81de6067f81aea07ba81eb2079a018fd52c06389ff5d836fb2a281073841e2b076b418f9b76dc5b05082df6a5a81edc51090418e4079f81ba2063a01834a62c51b06cf698a8100192a07bf41e65068a424c1c2d3c1dbd06b84013207ed4192907bf01e64068a15e8f803d86078f00321d10152e0c84308041c28fea950905d0e542c1076e0007d941fac3c4b4192407bdc1e3f0688d5d4eeffb2a56414a60f00076430041b65073e401d90dc106bb81b7e060a018ee07fc42823070e01d7406fe81ef64700708018a8067a819fa3bd5b266606cb81db4060e20ee5ca81060d8d801dfb070b76faa6281078d8007e9491270086430041fab06d901b3c063b81ef0076b95b81e3806ac8ed019fcca9521907ea548641952a51b07b3ea62810eca98807fb294641078a019f0001c61063d82001c3e079068f82065d0184de81abe003f41c3f07d9018f4)) (cond (Nat.blt j 33) 0x4c85502c1070ee9b14ca810ba62180401be07d901f700a1b019b507ea01ef006ad01e24078b01eec06ac0182f6fadbaec5b041aa100ca965041ff907bd818ff062b81cb607c818911a81daa07e18192a729641a06993146c1075070d8ca544281a9c543a041f26012e01de70ba6328069b150e81001f6007ca1ce5502815ef541d400a0c419a9073801dfc681f7c07b901aa80ae06cf01cac07ac01cb40ab0a0a0282607d881f3607ca9ecc1f7007a91fe9cc6542c1064d019380feb738042e0c42015a4583b7ea96a041c55989001fe50a0b01930066901f7707afc1aa30a906cdc1cbb077dc192bca9631904db76ec5b0765bb16c10b76208055872a5882410dcf658a81481ea3002a0197d07dc01eb8069f04062901be006f8835d90e01ca95419041aea00197a07db41eb5069e41d7106fdc1bfd0d76428072a55024106b9c01a0065dd7a10b81d6e079e8d5560c187e06fd01bfa7b8fec540904184017e0a0065d41c78079f01f6807ac01a745e642c079e01bb86b006ee802590c01ca9510907fb15064107ae5d073cdeccf5c007c17a073e01971072a01de400eda91041f6307aac1a6f07506c8c1c73079dd78509c1e7326cf5d0a81b3d762a05a181fe5079cf5dbb16c1d7ea94a07fb148641073b09b3dc52a04724a4cb30d38f7ab55045207c9c0074172b3da92a041968071ac1e6f (cond (Nat.blt j 34) 0x1dc9f54b040220122067dd9a12b81aea0ad07fa81f3206bd8032a54c1ea95109047e4014c40c1241a6f06f5f2963c52b042001f01f2f0028320a1e43f019f10fa441cfc07dc8197d07df818627fb07ea8286e0a1c01fe407cb01af00f606e901cf407be0283707cd0193d077a019780f306907ee01eec079b8182906b00a650704d281c6d075ecf07fde9ac8428100b965504495b320a0418f4326510a05fec1e8000b8322041e802cc85c100b83120400a1bc7c019730629819e7073a81eee0a2a18b030630b9066ca96309042c4c071941c675e40610700760019e507ee01f2006b903a81b785a65e006cd01ac1b81c2a071981c685e7063b01801d40067901cfb078dc1d43b52b7eca6a042bd6901d819c00ed067881db9066b019ae066b41c25070f41c3f7418e9072007a83b019e10a09c1fb407c90192d632478076e01e3807be01e3006ab81abc073b818bc3ce421101823066ac19ad066b10aa0ee98a81436510a0428e50b40a30079c19be07ec41ef906af41e2d078d41ef506ae41825060cd8bd1d4b00fec5304183706aa81ce007b901be20818a9622075c82a001e5066f18b51cc1cbf07b8c1ef306aa41e2b078cc1ab7241faf07bdc1abb0608c1831060d81be1481ab128282207bfc1928062dc1f2907df4287307ddc1f6b23b71502410a2dc5fe4b053f41db3064c771790ec1 0x46841835006801cb4005fc1cb5005f819f0005f41cb5005f02cc027973d009e0ffc0277739009d81d20009d5b9402746e6009cdbf002726ff009c5be4027012e009bc1de3009b9be8026d62e009b3b7194241009a8cfc02692b0009a0d9c0169066a0026600fedc104026467c0098c6ac026200edca30402601ac00287700976550400a1d419bb0028bb5800a2e84c400a2e419bd004edca0013a00653150401380065215040136061ec02330a2c81a2a07ff41f6506ca41d39074f41a2967b4e1133dceca8a041d2c12e501f3c07dd81f3006ef01a41d340a2981fe207ed81faa060cc19b5643e83dc1f2407a9803faa10107cc41afb069fc03fb15410bda63c52b0480818eb50282f07aec1aa106efcc22a2c19f2063c819b7067841db70ea067bc3ec3f000a1988b84c01a256764bc06be02ec2f1c074a01f2c07fe01f6006c901a24066b01f62068815c038c2c42fbfb259641739621a061fb252810eb06de438c00c8408107da039038c1f01da20f50b90be1bc0e606f881dea5bb12c16270e807ef400a29c8a019ff6704b606bc82d41fa0066ac01d94dc107eac01d4c481061b81fb60a1e81d2007c901f6a07fc01f3806bf08077d07060b17fc1924071e828be66208b07ce8c0e80780a8071f8007df41fbd069dffb255241fec9509041b6906399c86542c1071b97d01e264f54f64e9)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x166806be43981965168066dc18370db942804ca504281b94c51b04024800292d06bd01dff07d8c19e53a6741e2153407db56ac1beffecba59041be06a10a3a19881eea0e00a7e41cf8065cc193572fb9ca64a06df2992817169d4e828763b2de81067c0192e1b407fc429ea066bae4b146c1364001aee5c28e363d077b42ec193a733066b0dd80070f01aed078901f6007799607d91bc0193a060a470758018264600db7218044079f41a76eb952c1b7ca42a057c58f00066d65e950a8107fbc04028bc63607fa81aa206ad0196706494193bb96c54b041e7d001ae50a2e0282006f90e57c0bc1e36680a4ac2828068c7fb2996410a2941dfb07cdc1fe70a58c296107fec18ee6360fb1571e607fdc1fbf06eb41bbd5ae00dcb3204807c0a0660dca52190419360739c1c6d079cc19237c1921b3ca42a046841d34065841a7c001ae00a2cc1ffb06efc95771be2ad0ad5e357c1b0070bc1f756bc073c41abe00ba10a802e747900b993c002e55ba00b916e802e35f100791ad802e172900b81df801e106a8002bedcbecab0402bc76200aef73b2a68100ae41ab500ae1de002b76b400ad8ce402b56f600ad12f402b376e00acb72bb16c100ac372fa96c100ab9da002addcae54b0402abdc6e54b0402a9dcae43b0402a70e6006a296d9468100698183d006951ac01a452a651a0401a2072800 (cond (Nat.blt j 37) 0x16b70799c1f3f1350a88429ff0a48c28f70a3a428e70a39428e30a3842cc1f650a6841c35079cc1c61070ec1c39782bc1fb70ad125741d69062b41d41d6f068e436dcca012419b306894a141abe1b600a641307fb290641b9ca43a0441b506c228001b630a4d8287e07188197b0ac5fa0a4e1ac81f7a062321950b041f7b0e30db9328047b9c543a0471eb140072b81d6606cfc1c340a4c8287a070f82a17d88f5b8829346ae078f84b1d89af41947067f41e836e5ca011e90f8ec5fe4b05a6a007cd81ab40be219540a06e728ca810db921804006ce4292c0a1d01c380a25f02376bc0a5fc287c06a941d8292e6a8078e0293007cc01bf019aa802e9c881101aaf72b941a05ca9506813b46b6018fc1f6e66166002df290e81b7ca63a042bd8ca942c107bf18f58f0006cc029230a1ac1c2f0795e712722e6b32fd0a5d82873069f01b4292567f078bc1fa507e9c1fa906c0a5a41bfd070ac1e3b078f5d8c03ae94c163507df95bc1cba00eca570403fa95410720e60eafeca5490419fd071ed976700a9647041d2c5c29e20a39828ba0a2a002dcc801edb3209041bb800b972204036e8d4100ba32204ca94428132a540a04ca950681321a50b047986b41abd069e6ccb146c1b62c51b0419a000cb9350402d8c80100963250402e4c88111bfd767a2a5941a50b059ecde4cae506810018828ee 0x45dc50a4dc29290a49c29250053213041fbe07ac81c7e071f04a879c032d4cc12af00b532205e4802a7401deb1730aab81ba40a5dc28bf0728c3b58ec28a7174326521a046370081c7c0a7f028b6067d83d819f76a6002aac0aab81ba20a5d428bd072843ac29776f107a845b439cd759541a042e5c8601007521004006df85b001d4c8810aaa42a6f1730aa9c29700a2e01c7c07ac0a981ea01bdca953290428a307a9c9b402550c010699c292807fe028e2a95c54b05ce54868107beaa5710ac1074cc4cdce403715141269001b760a5a428b1071d42fd8b42ec1ac2b8006dd42f98b029360a5a028b0071d029bb0a2e01ae10a5a9b901e7407fb89b01ab316c0b22737236f80660dcb32804d19b982d42e839c28a7070f41c6d0b912d0ec1316f1143123062c02e590e01776001c6b12f07da41a79141def07794606dc019be0698c19bf07f8418ab079f59b81d3587ca42a041f220ee001b700a58c28ab071bc19a800b7323042e029646be07d9828720a6885069d836cc86010aa901deb00db73405d06542c1068f41fbb079dc29e90b40678019ad07c8c29c006dac293e0a2981c6a062c01b6a0a2b829a8eda7659042cc293f6b9079a41f611370a1b4197906295adc28713f206aec1a280b207ee6e369ce81001b680a4ec28a30719c2c57fc999bac1fe10a6b828ab06ad0295bd8293d)) (cond (Nat.blt j 39) 0x57a9ae3b298864106ca41bb000a65200419af174071f818b356f1795a41676400a9ed7f428310a9e41bb30a4b4297107fec1b391710a5f41fe707f85ffc293b0a4fc29e30a794282d07a94a077a41af91c29466b506c9c1bae0d98328040260c9015fe070fd6bc1eaf13fb8c643a051c802ea08811650fb66b62200282876b071e81ca872c002a7306eb429270a5ac1ff506ccc5ac297707eec2a757f90a4d429390a2c41eaf07aa41e675fa0b97328042d01b2072c6ae071f01c6c13897ca43a042a070743d0ec0071a0282406ea85945985f028ae07ab06a9ab8f96e9b296c1b6ca54a041c787f30728836d90e01725071cd0e81b254394330c1b6b2f6dba96c143613b4677264350063a106fc59a5bc01f3d6f3071a5be84fc1a20069c80141ffe071e14fff72d96414f9071b4197e001ea40ff0a9a01ba20a3f0296007fa81b281600a9a9fb829300a6d01bb01741a206bf05a01ba57ed070f02824081c767eb062f13ac008292f071dc2a670a3ec293f07fa41b2713f0a5ac1fb507ebc4f05cc59434397f4060ec1b654f113b064d80173738004fc58d0dc1c7906de8183500db98207a9bd52c14fa07ffc1bf7001b7c137071e8ba418290a9918ac3065dc1c6606f83fb2d9641073ac00a4901c2206de828f40a5901fac0a9893bc29320a9f45ecae13c018b400aac1ba80f1519ac1def (cond (Nat.blt j 40) 0x41cb050287a0a1d81c664a3552bcfd8006fdc297b0a0ec1efd6a50a8a41c251b30ab9c1db507a8c283106fb4029940c11e3fec65090663719281b8da64a0428750a1c41c6147e069ed04aa062a4006fc829aa0abd47cccc15d55c41b66079f82ae2001ce53a2080161064a800773210a8841bfd07aed4a52b41bef0a69c2af21f06829690aadc2ab50a6e429ad0a5f429790da83280558c28200a0881ff80a0d81b741c791436d00ecba5041c750eba5480441ec1a398a652a041a17a6a2d94e811a05e00019235320648419803428660aab81be80a58829a60a0c01b6e1a60a6c81ffc07fd82ab053d060d029720a5d06906e81ce607bb829f80a18961bf676071b91cc3b295201072b460a1a5606ced5a8032990c107383b1bd52c1763070cc4bc365d0a015343e20b617e06ca89cc032944c12b60029a01a0071c01c22170a7c643a06eb190e810ba732804029cc88106b8436e8ca0100297a17a06ef02aa4060a0296c0a7b81bea07a881c740a0a81bb407ae01b3062901c0aa8c296917e0dc83280429781780622ec0a7b01be807a993d11e029a407f901bba0a4d01fee07fa029660aa8055ee17507af029ea13700fdcb50519f6e7d52c1081ca8071e018205c18f0061c5f695f81cac01f06edc2a360a2ec5e01a701ad07c9429310a5d41fff06e845d429a107fac2a7f0608c1d948601 0x41cad073ac296d5ea003901c3c0a4f0a064241f626ea06e22e0a783b1bf16c100ec65504e07ff8cb69cf18ac15eea72c51b0436e9ce016c1b610a58400be070d82858847561a52cb1b0428af224002f01c340a4d0207f07e882926311bdd0c1bfe008a81cf33ee0aae4296701721ba429240ba0a9901c60070c81f4a070981c35073b028b4224065a8029440c107cdc6bd7a81d255fccba520905af87ac29b407ff8032948c10768d5e4031948012f30699dbcffb1886412bc073941c7d0a2ac293d4b8066e20f658a81073c819e30028fd0b30a8f41c39070ac1d8306ffc1c2e074941f311a91e60a694cf5a91a9c1b654b6073ec1b6d0a2a519b2950c241073881d7e0698c00aa0b1070a47941d274f30ba7428041d220a3e8d07cb83b2a4e016b51fe647902a39070d47887e429ab076fc1bfe0eca52804186667f00b9834042e60c6013f5075e12bc2afe068f4292e0a2881cbc072c1a881bfada6ec5b05a88c5d942812f507f882e4c4201a74c51b04193f06fe24e99068106e801bf90064103041eaa1ef06cd01ba43a8b3da72a0400a407c885e96d5aa87cc1bfc386e429b40abfc7f42a2e070a819c6e029a00a8b0cb81868060b55c418ab0d83218041bf70aa9c02e10d013385350a9f8283e0a0f02836072e9400ca6530729484241062cc81731c1cf2072e9dd8206db01bf04c1cb2))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x106eb0193572d071e8192807dd41d6307db5ab828e70a694036a0c8177407cf8723a00db83605bf819721390698c28b52231e62c98c720928523c00dcba606eb72ce816e400ba8300400fb0aa94a07d841c730a52300a8ac2b762743b106489aa1dbc29f707ddce941deb72707d9c297f00da93205be41a3e0a2c07f88ac2af1076881c736a606e941f6e0a3801f38075c08d0196d188f8029d40c1218750a0436e08601b8ca42a042960071f01f3a5a84e5076f1af5a908b8037f0f5071b42aec075f41c6e6a106e801f690a2ec1f3352d07f22a0a8942b7026e3ab063f1a881929074dc293d0a4fc2ae60a9fc1c7b07ce569c032995c1b8ca54a04ea93881db96ba6a122b003c81c6a0a5a980c3b2946014a4269001b43c01f6e0626f623f071a01e88942a200adac9a4de82a7a071d81f345a22232240a7b02836076f1cb52e420aafd9f4e99bbdd90c068d01db00740c1a67003bc1c672230a7ac2835076ed2e0889cb140a59d506c07db4795bd41fbb06f069d819a1481c3e6e3074c48b028e15e62cd0a0ad7a890819a91c007db1bd02a78071d01f320719829ea06fb0021c84810a2841ef10da821804282a3190a817600eca8380400e90718429e507d9dbbc29613c1a7b1bf96c10a080d5bf681c87f42a72071b87f01a3f06dd81a2c068d4197f140236d8eca7a041c7e0a5b97ac0236 (cond (Nat.blt j 43) 0x60f590a810afa82871069b258b286c10dc9648041a69233004cda13a0ab901ce0072c83f41fb422f501ca9072981cb5075b02934142b3e0a8d8f902a2c401f7e76c06da828a406dc1da41abf0a08028a20a1f028f60a1e81ae10668c8ec1a67071f01d360c1af3dcfeb8a041ab60a7cc1da7009ac2a34229eb6fa5b0419a627623007abc29f107694706999dd02901d230a6fc0584d81fb022b409081c3801513507ebc8a8f201cad0a89cefc02150c4100b85300402d50d41072842a2e202abc072e01f7676406d88287c06da09fca801843d499429f207dc13f429ba0d2999a81979065ec8cc1d2a76f077fa1f2d52810a1c429eb066808a80404c01faa2252a632e0e810a7bc02e60cc10729829aa2670acd81c606e600cb73204800ba833041c7b0a8a0ed829fe0085433042ab5072c41f6f73d06cec287506d848f829a57700fec73805fb47d03065cc8a01d2407498fa029e406b9f1fa952812220a1a41978004844a01ca00eb0a890286a065bc197f538009d47c81bf263f075e59a019b9075a49900184982ab0541f6c3b0072b01f6a5b8071f88e429f807e8002a10dc100a983305de002950cc1261077bc1d6b06ad1bdc1d691fb07dac1ae36ea0ecb838047dc7b598d8e801210aaad007d9c1c790ab2360a8c42b7c27a0729c1f656ad0a7f42af8075dc1f7d3ab232077c41da93b7 0x14c02c1b45b41ce50f72a20a9a4fdc2a3f0630abdc1cf307ec5dfc1b7d0a2dc29e90ad9028331c1db5060c0507994021d5101078e028ae0a4a028fa066d725ba96c1072b41bf90aac4286b7704a1061e81820076d418a50adc42a292680a89418fec87ea5b049b5f81f841be1005883076c4182c1c6060fc1a45a41ce112c27c07f8c282f06be9e981daf075fdcc01878538072cddd9e801cb8060d019b0ea52109041b2d7a4072a8182c076900160144167072fc9ec1881af10670766aa27a0a98c1fe52a5ca6ea5b043993e5ce428a8eca5209041e31072d01af6739072bdcd81fb373a06fac1d6973b73c73e0a1f400a4d81901cc2ae807ee81db612f77822872f0018c1c858c1cbb0ed2780a8fcfb42a35642aed073a41fa777506dcc28ad1266a62762ad07ef4282923806de5d772072c81ae8072bd48419f3072f82ac1d750a4f44076d660ed4ac106ba428aa063f2e9484241078b5480292b23963f0728ddf8aa5a9c1d7d074b58a860a7a42b80160072e02a3c3ea0a8c960aba81ce607e91dc81b700a2a81fba23506dd8181a76f06b949f41da2072bc1bc48c9cc2ab81c1e2c06df41dae0819a7652d08a81823004fc1cb7272078ac1929073fcaa44881cae067bc29c1b93f53f8a9ddf1f0aba41ce5072ac1cba075c4293976e0abcc19a8069b35ba9528106aec1d3606bdc29e60ab)) (cond (Nat.blt j 45) 0x41cf812a2b5101b7a0ae801ffa275077b82a7c073d0293c6bf066b8196b2e306dbc196c065c81fa4065bc017f4290aca41d2507f8d8c56d41cf71292b40c1cf30a4bc2a7b0a4edc061e0187573b942a056a4007d0ac17d073d4580ac0ac4b9c1ff56da061cd14f1261ecbfa9b044079a01b2d7b9077881db200dcb8205d88297156a5b7073941cea068ad4e419e20e316c5a216e4ff83b642a048c82c270a88836a5001e42a0d23d5c5e42b23073fc1cf12ac2e30a9d42aa90a0fc1a270a2ec29350e1067881c2f072ed3f4306ca9ed81dbf076a41daf075c5d80296fb62ca1b042a2056716b6a300298b177073bcb842aa7068942fd3ec283d0a9cc2933072e42b21073f42a690750a1b428b70a2e428bd07723b554061b50841b41fbb7a906e9c28e10a7bc1e6fb96ca5b045076f01baab87da4b05cf0032e54c10a5a81b39181bab641db2d7ec96a042b710a7fc01720abf01cf8072073a82a6e0a2d01c2807690296c079a81a7f0a0e0292e072d028720fc2a70708019bb1903fc0a9901a01fb67a406e8828bc2a50a7b82b780a8c0186b0c9d41925b7c954a042a2b5aa26e579062ac29f3236001fc5c01ce82ba0aa8019fe0b84f40fa2a50a9b0292c06ff82836072c828b0070234076e0fe82a620660abe81cf607ed1e881ba00a2e829ec4f6ec9fa5b076fb262810a7c029723b57e5 (cond (Nat.blt j 46) 0x1074984e0b8d206ea02bae2e90aaa81d220a5a819370aec82b82f45c4b842a2a0acd94889c81df43029a42c19f506784517906ec818a70c4c47feca509056d56d179800c4d86b02b340bb520074905bc2b09c09067cc19bf17706ec018a52e14019b3074819e4297e13306e982bac2e7064d42bb0077c8a0a6884a82ba8077902aa80a583b2bd52c10a59caf82a2727d06c8869d6cd79099d6c89a4bbc1fa50068c2e53f86a81d222f40aa26e1c1ce616d067c44d0afce06e902baa2e5064cc2bae077c080a6810d02b34074c01fee63c5e0073f8293a0aa98293e0a598196e0af98af42a7c0a0902b3227f1419bb5af1029ee068f1bcf72fe9ac12a41a30a297fa99424127a0068069c1cff1312bc2c1ba10ae9cb8819300aeac29c2d89ac1ded14297d065ad0c42b31074b41feb6395bd073ec29370a0849f032e50a015ab0acb82a784fa1690c19ed2f0073882be2066dcbd1af81dee1429a00aa88293a0a588ae422e21a0066d02bee67b07ea81d706a6002d13e46941cfd2ef0a5269081ce1168067b02aa112f2ba241cf90a4fc296106dfc2ba5672067f05e801a4073f04b8ae4806df82ba42bf064b42ba8077a80372e0010a5e41deb00dc98004297c0a9f81cf60a4f0293e66f0a20b11652b52b60a7f819eb00eca53056a41d735ba1365a80c9f029e508182e077b41847e84a801a0 0x400830b1ac00ccd00082bf2006dc1d2f0ad842b3f0a0c42ab30aaa4c84bac5e81d3d1612ec0e66c2bf3065ec19be06ec41d2b0aedc29730a5ac607eec2bff0728c18310749d4077a41c029b1141e230c1cf31b3076a45b022ac2f3067a019e50091b6074b8580bada064fc2bba0e5065e819bd074a8507ee82bfe072881830077f018e50a8c82ab20a5a821b24ec0acf85e5306f067a468418af06ee801ae1b5074b44fcba9906ebc2bb50c1e210acf45e01d290e4065e419bc101fb90aff41ca1060bd206e067a08077f418782e90a0bdfc5794187c1a0c97e54b041caa006cc1d2b17613d2e85c1d270e2065dc19ba081fb70afec1c7f060b5006c077ec2aaf0a5b5a802cdcfdbc44f001ab1b2074a82aae13c2e7581d260a5b0296e1300aeb81bac0aec99fc2c83845d5cf8b94282c0ace84d5dc41dfa077a8f2f606b0679422dfb818795b6071dc5f57881dfe6f013b00413b1b1074a45d0b995074942c4381dc0e06a13412f0aeb41de92f5067dc2a02b3906790193a0aed41df7063801df9061d02c690aab4296d06eac2bb12e40a8ac2a2d0a0acabc1da54e746f061e13c7ea64a04aa0ab0a941ee6eba64090419a5077f41dfb065e8bac01ae))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v292]
      cases h 13 14 15 <;> cases h 1 2 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 2 3 4 <;> cases h 9 11 12 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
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
