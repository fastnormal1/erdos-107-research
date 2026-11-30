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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,true)],[(564,false),(2492,false)],[(564,false)],[(888,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1005803fb50e01002b82ea50e01002d835950e01002d031950e01002c82d950e01002c01d950e01002902ea60a01002882ea5ca01002802ea58a01001f82ea54a01001f02ea50a010029031950a01002882d950a01002801d950a01001d02ea4ca01001c82ea5c601001c02ea54601001b82ea50601001d81d950601001a82ea50201001c81950c201001c019508201001b819504201003c803fb7181003c003fb7101003b803fb6d01003b003fb6981003a803fb690101800eba900405802ea618101400ba9840404802ea5d8101000ba9740407402a61d4101300b87630404402e1d84100f5c0261d94100d540261d8c100400ba956040000005f0402ea5501006008765504010021d94c100000003c10087647040000004f0401d9508100d100261cd4100b000001f040261ccc1008008763104018021d0d81004008743404000000af04021d0c41001c80390c941001c00350c941001b80290c941001b00250c941001a80210c941001a001d0c9410019801d0c8c10019001d0c841001880190c941001800190c8c101e0064321040700150c94101900a43150405c0250c54101500743130404c0150c54101100543130403c0150c4410120094213040400250844100e008421304030019084c100a00542130402001508441006000009f04010c85c10030042103040000007f0400001bc1 0x1009cf250c8641009c6a50c8641009be610c8641009b7d50c8641009af950c8641009a7150c86410099ed50c864100996950c86410098e550c8641006f479661d94241006ec78e61d902410078661d50241007a06fea61cc2410069e6190c241007906ee61cc8241008d7f90c8241008cfb10c8241008c3f90c4241008bbb10c4241008b3a50c4241006be61c84241008b7f9084241008afb5084241008a7b10842410089fe908424100897a90842410088f2908424100887e5084241007ffa5084241007f725084241007eea5084241007e661084241007de5d084241007d7d5084241007cf95084241007c715084241007be95084241007b655084241005a260c8424100797d0c842410078f90c842410078750c84241006ff10c84241006f690c84241006ee50c84241006e550c84241006f03fb72e01006e83fb6e601006e03fb6a601004983f2ea601006d03fb72201006c83fb6e201006c03fb6a201006b83fb66201003f03aea6201003e836ea6201003e032ea6201006983fb71e01006903fb6de01006883fb69e01006803fb61e01005f83fb71a01005f03fb6da01005e83fb5da01005e03fb65601003982ea61201003902ea5d201003882ea59201003802ea55201003a02dd95201005b03fb70e01005a83fb6ce01005a03fb5ce01005983fb58e01002d02ea58e01002c82ea54e01) (cond (Nat.blt j 3) 0x100bcf2a5d964100bf7b21d964100bef721d964100be76e1d964100bdf2e1d964100bd76a1d964100bcf2a1d964100bc4be7e61d964100bbcbdfa61d964100bb4bd7661d964100bacbcf261d964100ba4bc6e61d964100bbb72e5ce4100bdb72e1ce4100bd0baf6e61ce4100bc8ba76a61ce4100afcb9e61d94e4100af4b9661d94a4100bb0b8ea61cca4100ae4b8661d8ca4100afe61d4ca4100ad4af661d9464100accaee61d9064100ae661d5064100b80adea61cc64100cc3fb10c64100cbbfa90c64100cb3ae90c64100cabfa50c64100ca3b650c64100c9bb250c64100c93aa50c64100c88a9e61d0c64100c809be6190c64100bfba950c64100bf3e550c64100beba550c64100be32550c64100bdaa550c64100bd26150c641009bc9de61d88641009d661d4864100bcffb10864100bc7fa90864100bbffa50864100bb7b650864100bafb250864100ba7aa50864100b9f2a50864100b9499661d0864100b8ea590864100b848ae6190864100afff950864100af7b550864100aefb150864100ae72d50864100adf2950864100ad7e550864100acfa550864100ac6a550864100abe61508641008d88b661cc8641007d6618c8641008861d8c864100a8ff90c864100a87b50c8641009ffb10c8641009f7e90c8641009efa90c8641009e7290c8641009dfe50c8641009d7a50c8641 0x1011910ee61e94ec1010c50e61da54ec1010bd0de1da50ec1010f90d61e590e81010f10ce1e550e81010a5da150e81012ae90f2cac1012a590f24ac100ff1d6ea4a8100fe98eea4a810128d50ea4ac10128650e94ac1010b108e1ce58ac100fe50861da54ac1010a0ffe1ce54ac100f9e18e54ac1011de10e54ac1011d590e54ac100fbcfde1da50ac100fd61d650ac100ff0fce1ce50ac100eee18e50ac100fbe1e590a8100ede1a550a8100fae1e58ca8100fa61e54ca8100ec61a54ca8100ef5da150a8100fb1ce150a8100ee5da18ca81010ed0cb246c1010e50cae86c100eb14eea4681010e550aa46c1010cd0caa46c1010c190e946c1010bd0ca946c100ec61ca546c100de618a546c1010b590a546c100ea20ca546c1010950ca546c100dc618e506c100e961ca506c100db618a506c100e861e55068100dfe1e54c68100df61e58868100dee1e54868100fd50c9946c100dc8c995068100fc50c9486c100fcd086e82c100fc5086a42c100fad0ca942c100fa10c6942c100fad086942c100f950ca842c100f9d086542c100cf4d961da482c100cecd8e1da442c100cae18e442c100ca618a442c100ee50ca442c100cee1e55028100ce61e54828100cde1e54428100ed5085942c100cb8c995028100cb0c595028100ca88595028100ea50c9442c100bdfb65d964100bd7aa5d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10b14af3233270ba8548072f6a1e81da8e95b040394ad2dd1943dc2e1d520157dcb7da6b042b7b694c64100da6550404f8000002f04025d94c1201832f6a6281eda951907b6a55241eda9659042d90d9217a01094fdcfbc8f400000fc1360268230dcb76590489cfdc2ea1c6010ba8728042ea1d2012bc0ba742804e54aa95d94b076a550241da954190402a551412af4a9da94109044905d802dd89010b76218042dc842011e9005d82995bc2dd90a010b7643804b1e017c0f6073210804022ea7d954a069db656c1cb6d95b042e9d8a0146800b6524049dce842d884201010ad0fc7dcefc89489fb6548641ed953290765790ec1065210804194c86013a00159b2ffb6a81015932ffb5e81012e61f725a81012de1f6a5a81012d61f2a5a81012b12ce1eea5a81012c61dba56c1012be1db696c1012b61db656c1012ae1db296c1012a61db256c10129e1dae96c1012961dae56c1011f21eea5681011ea1aea5681011e1daea5681011f61daa56c10128e61e996c1011e52861da616c1011de1db652c1011d61db252c1011b21eea5281011aa16ea5281011a1d6ea5281011b61daa52c1011ce61e952c1011a51c61da552c1011e2a1f58ec1011da1f658e810118e1db10ec1011ca1f258e81011c21f290e81011ba1f250e81010d1d6ea4e81011aa1ee58e81011a21ee90e810119a1ee50e81 0x4a803e0006106c641db2e7552c107713a16e1acdcba5290478c04c1a019c18991b46311c6b989c83aa62f63f0fd4f80bedcb86590452b14734a90b86428041d8c86011e728e4b5eda950904c27c53800e7141af62a63a0f81e11e362ced95319046a188403b655413a34f10ed076210804fc09982e190e01176a5442410b52b04ae07632080463b10ba8638040308c48ad3f42ea18a01da9e54b06a1b552c14a800260aac02d2a00552a40512a804d2ac0492f00453f40415b00404b403cad0038ad4034ad8030ae402cb88028b8c024ba8020f8401d5c0025d954100556e079004574003575002075001ed3e93a8ba0af17956904b0ed90c02b004652b328abd1ec807a5774f95613bf2e70b975480402a5d5415e236b00743060419adf65528100b7402043f2d02010118b2eb656c147f43d2ab0fcb98804a994d14c11c81a959cac0ab83d039addb656c147f0fcb878043f2dda01069cb7d95b05b4a20ec7950fcb628043f2d8e0100b76220402dd8c811762ac136320294911b01f43fa9da01150b4ffc2982dd50a012aca75d94b042e9d4e010028462f33a136f0ba7528042dd50e01a75e94b0401018c8420137036a0ba843804400fa0f882ea10a01da8e94b04032b32f30a001b984b632a32e2c9003fb2d2010fecb68043fb2de010fecb88049ad31cd0b730f00da953072f655281067) (cond (Nat.blt j 7) 0x146347b23900c76340431d8ca010712f7326410a06a5504241003903b43b17290e97897d85c06d95b06915b96805e04a4e2782a83aa00a94230432dd8e01fea4209043d7617a92c1564c3d852a076faa6281852ba1b071b6e1681002c43902f02f438c2c038949d4f55dd5cc8bc7c5aa9ae940ed1adc76d95b044ac036a54411b1561067784ddad0ffccacb9cfa432e192010c321080431d88201b86d95b070f654a81c3da52a04019480010edb87807aa548641952a10b043faa6201edba10907fa948641862ba1b0761ba96c1c3d862a0400ad07b07f07e0aa1fc6776a74f456000a96510772e9964166d1bc52806e1633f023222ecbad54b058bc19818c59c18032e1c2010cb872804bc4757f10bd4b8c2e990a014019c02a591c160007307756a1f466f67f13d22c62e228538134249f8031d0d010fec7da94a04007e0a50a60701f166c67c13a22566e0641eb1b3284c50d4aac1b47bc31d90e010fda9880532d2fda52090432cd0662f41bf694424126f34006b6676771352200c7320804031cc9012f02fb654424126b001d819c1f47a198d9cd8ec6a8b992a12f88b031d90a010635c31cc86012b1db696c1231f658e81eda52190658e94ac1001b81807cc7d448560c72108049e8031d89011bdc7da96a0765b952c1962a51b071f658a81001bdc13e1aedcba5090772e946415f9238 0x107b0f1004dc5a45a84d087c29c7b55b5be0ac4bc4bd45d888c78439c18c2fc32e1c6015e2ed9540904edc31d886013680ee0f50635386efda5e42b0765b90ac11fb2fa321540b043a83fc3b03b801631601300a05a6232236dcba54905b004a84b84e04f85804fc5844c44c84d07e11a81f96932eb65ec15f3cbea98a046d03e10cb8d95b046998f48dc025484411ba33b6a48641285a869c02dd49011e2334185f45f001cc848117607b16e2e52afc3d752a045a72ffa62811f3467d75e94b0401241261271334ed4e10b85438045c92905a45d4fe92e99817dbaa504241004c44c84cd5d86a01c03b0417b22a1604c00fe0ff00edba5047a84c801271300fa1201e71e31e41c8d95ed4b04698ab8ab18e95f86e83bc93364a832a0b8632806a1b50ec10f30048c3e44ac4b03d878c1a56944e0032e1d010a01e42c6f86ffb655064100d95450468002a550c12a72a56333f90a51b30e8ed94109049b9532e3200ae0b50ea2ba0b300da54507697f92c1fda4109053a658a906c1d96e43b042cc00ee1210f10ef0f81ba1b8796887a9680c1f85c32dd8a010cb760804ef0999098a98ce83188420113a13900c6524052d128b1b6a5681c6da85a049a3617a52c1eda9109071b614a81852a91b0400f60e356f5134631795ff10684a850ae50a842c127f2e84241003a9180019508010773b5175))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x55f95c8fb1ab88909c4832e3344bc56c2f064032a10c176c843a06db2a16810fdc76806a17a52c1dcea87a040707806f86e0f949a928d5dda954c4e3cab50edc8659041a81a02dcc82015313e50f000c863207a550424144f0171b41bb1490d7f17e8c85942c13253210632530151a71b95be7690fdcb68043f72de0114d7756ac32218a9101c44742fe0b6321805d92db210e815b41c01a2406d03f726201edc9549049fc3f721e015b616c71d33c5b000e954507723a52c1dc6e95b058f210a810fdc6380401a41ab3f477f5bc5b663a2b8dc9e54b06a5484241232328b76c95b054edc950906df250e813bd734006950c0017116d1a31a277c1a41746255e70651e70e1541987e44f4191dfd6d4010c41c1248987ebaa550241a95ed4b076a50c2415ef3ef5732e74210b8621805ca6a5750ac11fba86d42b06a5750ec11603312fd644dc017a17417b6703e41f027427222e224264781a94d97e82e150a01116e4c85902c12e00b76328040167165102b402dd8d011e10b73218046ccc80016a16416222c4312bb0c6321805cd5c846b9d855c81e76a4842410791f1b614e81004f45c05804f8598e0ad5bb3eb5f100cb876041905ed6808a199052660740700a50712f63282b63a85721ad2745aeeda9209041d032e14e01225853a92b04016b241802a17907b95b9be4bd8ac820a9079 0x5d6e90e810c7532804023e08ec86bcba872fe66a3ee017f51bdbd46b8026523d3340cb8748054edcd4f84c2d1a5a10ebcdc54fc01d90d8161aea951090564b33e322500b90383aa550641a95ea4b05da91996f84b03218ca0186ba43a0554381fd6740faa95e43b043254ca01008e88c08cdcac03aa55413280f143c2e42f14a2ea5210907aa54ca4128df07c8ee0b86ba52a04d0c86218054c1290e802d000b022123423222d343f72e201edcba5904c84032e1c810a107307f0a0dc9ea5b04b43b7254e4137a52a3ac37410ae87a91e0ec032190a010cb8638044008919b50c47b032190e013fa86ba54a0432e18a01002907ec8808a01d8a07206e24dcccd473a72b35b742d07f2b21a40a1edc765907b72546410fdc72804fe8cf82800321c88100b732404fc0aa8007e1f51f92222210dac440682b9070edc9529045a4bb9b071001f07d47c07cc7f47dc8807c772fa62c10652b652847e00ba8760419c3f72ce0106700cb984041a81acba4032e54c107406b76650a988dc2cc842013a54b7b3c652a06cf1d4a817e40ba763807b7248641a76c95b043f729e01193e53cc19f723a56c1dc7e95b043f7192013cd89db21528127a007b878b72ba62c120db44d9ad42e950e01b6ca95a049edca91904ec03d4e9acf214a81edc85490400641e81e71b61e01b85972b56373aa6281) (cond (Nat.blt j 11) 0x4de4bf83a57ad5fc3b07e036dd8e012f30eddcbe87b04372d8e010feca78072dba56c1ca5e94b043fb2ce010e40ed0eab6dca5a0520fdb63804edbfec7a0402b72b12b42ad2a52a72aa1344626773fa62815e512877367967fa54ca415ea4703ba061cd5d0ae1fd0baceb0eb9d9018a16266ba6b2ea921090418642f373c842a0403e551410fec73804b0b30dcb7680440dc75380540ef2e93b73fa9e8100ab71dba56c11293b71fe56c1c75e94b04371d8e012e2566cb7e95b043ccbb43d002a52a42752772742786ac2e637a37c5660dcb868045f032e14a01139dcbfeab0489852109044e3aa3e52c13f50c75218071faa1681009fc9f09d49f89b01e01b41b8db81bc5d43bc2e496625f042a3fe0653208056cd4f432dd4e013a40dcb0dd06cd153a0bb2b967c6ae0ee0c75428042ac01e300a95230402a551c1061b402950901009d89909d49b49dc9bc1c0194198d9819c39c2e42c4a0644c932232f1cdb86ffaa548241060006521004014c80c13b906023708186842500bd9567666c86ba42a04ffc198023e27106a7c180d80e5680c7dc7a8bf059c5c853f80af670dc7e94b04026d26e23c23d23f26f26626c26006877b72e924174cf5e0be0a80b06ca1645f92ab24ee483673651a400cb76204ed0ee82ad5897c9ab02b4dc82f8c9003aa114112007b5755eb98532190432dd4a01 0x5be82e9fd01d90901a10c0ed58b8ce8187642e7e66a81b40b9064ada99da1a89a80e84dcf21ba56c15f316026c162a76e95b041e32a3a56c16b72ba56c1242ad60a8fdca919042893dc8f1db295281b7ca54a05cf214a813b90b7430807723e56c16ee0dc86480400ad16b07eea8f95b0403262ff1a53292f72f92f52fc4b463e0676ec0ac7e60683f6690817a18f018f567a1a60ab0639c18204e442e06500dc874041e8a0d794d91cb5c9dc941d4d9da07f6cd846f4188185f0a2784aadf2a168107800c8cbf8bfcc98be4bd8fe4ff4ffdf8c198ce02dd8c601301f4036e1d01006531004c181e3fa54c6411b6ffa62811c1a4954cec8530904017b2ff2f52f82ef2f06d2e9fd92a98d1f81d6e20a27bc78fd8fe18c99c05f0284f76ca95a04d6fd62d6eb33adcafe9b04194c42015b90dca878042dd8c20156a17252c1006530006db7256812c2ea14e01853910b07b7244241853c91b0402ec2ef2e816e2e02e22f22be0fec76804d4ac7e8062bcf6b40747ae40ef83fb21e015af2f3060bcc98f9d1ed88c18bc661c85e94b0437214e01b6dc85a0485aa3296f268cb0689db2a1681ca8e94b04edbfecaa069d7252c10fdb76804c86df7216810062f83ce00afcaec584ae0af0b88b9418320ba542805eec18a20fec98805a98199e83b254ca412e506084ee51b58cc4fc190d397c4e9cc)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x432e58a01274075076008b4ec4ec0dfcea4df88b87ad8a8b0ef07806d2fb6fe4fc06694a73c5b67f27667607240dc8438053e4c35e3b23aa528138fc86e54b04be949dba6a58c86413670dc96380488c33f343b2e9464117a57606f4ea00ea4ea1122726cb86c95b04fbc6908915d869d0c002243a83763a13a73752251e26210dc8728043941b818cbc4197b390c88cdeb17c07fded9ec837210a01535527c96e54b0772b952c1c8ea54a05100cba4304bbb23aa5a8132bb7c963a04f989884ecba509045b96c818e1ee90a8100df51b25ae952810600cb963805e007d8de0de8de4d9c2e07ddbad4953e419660601213c02a484c134196d6e62e11f1ec95219072a5486414a42e11b13b34644cb8c2a3b7288641c86ea5b04032e88c10dc8638041a218ee8ac16af076420804fe8015080c11e92b93b6232ecba109043a8f4832e55201007a4d90ce8db4db13e13b1300a95250402a508410f20a967e6bc1e8061d0186252695a542a0402550881ba5c94b043c003255141a95c94b050d5da59ec9c90cc372a62013fc3a12af17fedca109041d5884ac09edd00cba13042ef217a92c1952ba1b05db2e5681c76ea5b041cf72faa6c10790dcb87806ddb216c11fe3a2006dccc4ce0cd4cedbf82f97e81e46e0cf854c03b2a441dcea97a05c0ab069c7ea95a04033132d1b3328327335337075 0x13fc066ed8a19b12b807b1060b52b4027d3f13ee3ff3ed13f06138f764067d4da42a09f868de062b93916981f4d5a23e5245f8394800ca9530443e1ecb8659051942287e84504d9a009e8fdcfa84f1e2cc7610a527b4a9667274453063c596351351000a473a5d05418f0062fbb2a54641eca9509058c97c129803ea3e74bd27717c1770be3be4bb12b28eec1b4b0a8300fea950907faa54641632951b05285ffd8b45063a402713e53e2762522067a5533d062895e91fc4cc1c52e003aa54c100ec95705cd81e819a71b1066a5c53e270175066bceb8ed818347a06643b31b25e25e83b9062d3aa7d52c116f0b62048c5b8ca96a04eac192a1b952c17773faa28100ee89ac500ca9430451242641c83a7b8dc96a0402673b73e9062b04a418780674ae2684ac524ca9e54b049843fb2a201120b7dc96a06a1b152c10fdb8780418613a0edb8659040a96e54b07aa58ca4152b065f0023d3bd3e03e1068065d5cb93b85fccc8196423e1630ff0a807dedca6590480f14ab4a187ca64a07f7294241fdca5190772bf96c15a56fb5256194f14f3963a51b057b01d8c4201008d4ee4e9ce98ee03dc2801d48d87ccc8c180196d7264e6177065bc01d9098152363148837337b56b7637f976d76762924de15597fea51090402a544c15a15a35a54f596ba43a050f037218a011b252df290e813633f9) (cond (Nat.blt j 15) 0x14754761418b75e136f062b46d0bcd58d587b2550241c95e43b0443311306294402a1c8810ab6f600bb91c50fd0f91c91883e4bbc7d06c13f4bf8a064061f41a305bd4f536b061d41a205b942d2fd2d7fcc4363418676cbc492346e11ef061ac41202068d4fd4f4b87b729524112d3803b2e9410a81a74b76f339bbd3b0bc82ad9c4295130046e46d1f1dcfa98a04ac0282a57f92c1239a86e42b04183d00b9d0ed0e11ad0dd1a5b903c93d9d061d81a295b63644ee061b819f95b24262f72f65f8508b418642e81edfea95490479cba5ae43dcc860100f763405dbfb168100ec54704183b42a1a40f44d99c75bb258ca415281291019bb2a552412b307c17b07da86c42b041f818be2e507f011843f81c8b90ac86e42b047060c8043543f43e0dcb98806e5b10ac1063e55eea5b10ac1a96e42b044803e0182d1b72bf92c1b86ca5b061b290a812bb00ad10e10d90dd094ad46e85d83fce889c83d039bf729524100cba5305486ddb296c15241660dc8718051e83802d0bd803a95141fea5409043d8182b6a11e50f5963a42b058c82de5ae90a8100aad0b90bd0b42d819e33b53a82f64ba16d2acdc7e54b04371c86012819eb0fe5428071f950a8157600fec54044e92b403a550c1a95e54b07257952c100ec5430418292604f376c543a044d8f803c16c82cc00ab095b41904062062fc03fb 0x403b251c1060fc03aa514106188d809941e898069c75ae76dca5a042a47cced5ae44a4312f0750f4076a86e43b041838021b290e81c86e43b0429018a7005902ec334032a54411406265e80054305041d90c20100cd12bd2dd2912e12a12d9156f42063547806733523a1f63b127932700c9543045c428419e26beec94109045c9ac41cd1f03b87b5ce6a1b10ec10f05323a8b86dc5b043a599f717f92c1c96e43b04182900cb51f92c12c4a06013832e2331ef1782eb0f116d069bd7f14d0ea8efc183a07b5f807c57c0076326055fc7844a91c031743724f6081f0033a3382f26fa012b51ed2b92b0ba0fe0cedcba19049805c05b832e50e01954ba1b0419b66b2941ba0b058f5a943dc4a84d81e01829fea4109043d4e9c3e003244a14a74754a85c798c9418e70639418bf2ef0638d7bccc4ee4811bdcd949d18fd5449b4c86e9710ec14ed57636916b23a16a95ba43a0459c032147e4704a44724a55018e65f037e063917b0bb0ed8cb878cc891324eba540904bf55cd3a8d985a3b72e8241166954ba0b0458c02fd47a47f4a14018e05e82e800763240418e15eb1be2fd2e20c186f0076212043e5bb95b0b011dd1f91ad1f11f4d062f5794b9429d8ca01cba76590418bd5e7375062c418b30ba72180461ac0c8721804498262f3372f90693e4011e002a54cc123dea5f43b04f8402f2)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x56fcecd2b4192c064a8192606491f98600c7534055958ac8e0e13e108d88a5db214e8123aeca920904ee405235204f67e200b75340565f937f2a41eb26f27c3242731fcb7c853a04ed8037c4fd5204f64ee4f04f3517dd7e419af1a737d2a223e062f42b14e445ed2310d6ad6e0eb019253ab53f66766d06b881aaeec85409041aed0648818fe063f07624225189c0accc848bc9e47a09b004fb37a4fe4ec4ee4ef4f54f14eb23c4819ad0aa5eb22f062ec31d50e01536069a8cc57d17d8de89fc18a853a24e999919a818a606288193c062808be152442c16215b310888326d2b02fe27922c27b27d2781e5426fea910904038ddc91004f94e5357c0dd89ec8bccd08c3723e52c1231232013a89e4ca8a1f1854a90b0404f54ec4e54f317c0f3257b15fdee16a019b237227700653200418696fb0619fa54c864142937e4b71beb7ca95a04cd6a1b656c117f42300dca8605506a42c1fdca9090404ed4b81026383e60c1a96f0017306aa83ac3a403674e94ea4eb081901e85c88a4da15b8f90fe41dcda818745b84353256321fc0ba165705dd2ac5e5e060f86bcdd0eb4d914c404b74bf0791710e836726c6900a12670ac095b44061cc04e97685ba530ecb95490404b43634be4b74e74e54e606057e5d0bd99129c19a816e0e534aa019f23b46e24ad62e0766ee0d763280489003aa50c1 0x1feb951906546e82c100b95130763ae5a817bdedcb5190436190e0152d86cb54a0418bc1f7005cbaa7e52c173c068a005661873bf3bcfec95090437250a0177b00c84182067057f065d000c1a6f002069c001e7074067bc206bf818f7065c57ac03bb53f52d52f52c1e613d0736365e96383bc2e127d0600b16a66ac060c99809c17063a818e4063895f09c4e0670caf03faa1e012af37d238014d14ad4b4ee54f54c07901c58d1e0af7fa6a454197c38ee819ec06388eb818e63199031d5020136b0dc76280418625ed00b632404371d82017746321375e3277060b18e89a9a989ac18e4576062f01848ff72ba52c12682210d754080403b71dc15ed63b2b5735faa16816fc43fb6ca43a04ac15e4cdb2faa1e812a4014b148d4814894c94bd4a432621b90666294c2919e4a065c57a4183b062f55bc18b5062dd9fc18a17ef535069c58ac19e13af2b45665692a90dc752804dc4a90ac004fe5203ac53052752d52a521526064533069bc6dd89d10a267720196f5e7060e55a04b96e89b8182363126167d062d498818bb56d062cceb4ac8db0c6403b211412e50dc85280418a92b176f1099162710b75328069d710ec1014adf22e163260eca9109050d003a54fa4ff4f75264f9529068c06c1d620281ed9c00250c141675061dc1a310094201044956c4995fe98a08e01ae906bd41ab55b2) (cond (Nat.blt j 19) 0x41a7e0668019a473806eb47b95f82a110c8e81e86e9ae9af803721c01078069b405ec0ad5ed0ae1eb73600a96450419754260c1e06e01ddedd5f1c8edf658a812656727b8002ad6dc2a97a5091ee48ddef49a403fb29411e70699036dcca015224c610036e1c010db8708041a65060b41801a405e55b16b4724edba51905ebc00a407a0fd86280525b63e50e8172058360c82017ef016a56f81970065d036a267e181a3e068e9c0694f90767ae28f016a16a96f403b6a441a96c54b072a54424167ab7da96a05ebdea41a39068d41a7b5f6eb952c14f300ca945043618ca010db862804193737a016881d96d7fb2e8641ecbfa9b049cc9d0007207357f06123664007157eb86c54b04e9c9d0dfc0070009632704706586ca54a07fb29424100a950305ef9886542c11720d862180405a6153d94c93d005745a55a606706806ae81a6800fa9410403f690c1224d8ea96a053c87b9dbd4d2df690e811ef96ca43a0419fd1f1d8ec96a052ec993b27e52c114992e3250e81015b15d95f5e7d5ade8db9c1929b7d963a0419f84b72836e0ca0111d9ee3290e81287fffb2e964101a566644cba51090461fc015955bd5d985645775cec5df0192e6a46214f306899b80192a064b019221e2feca519045845887ec0372dc01067c12bc36e10e01b8ca54a043b2e1e0123600fecb507fb2e8241233231 0x1d8ec95a04e018943d18cd8b18d18c98903d54062ac1b7343e00edca304d064e19f41bf9070a4014840c10b6510805af1ec0aec1ae072a728064c8192e3370eb763805988cdd0f32a3e56c1a86c95b07aff29e815f10feb638058e144281061a2dbb25681a85c91b07fb244241017d57fd8983a039d28c19b2065e0182c066f819bc066e1106eb1dc01ab67341cf95ac41b08a01ae26ea181b7fb254641421061dd7a41979c96321905b888f81aa406a802976fb262810bb0db8638041cc05f06215fa5f20e25ed0e36220609ddac19b3065ccc0eca98804199b901abc06bc01a6206edc19b872e26a5e16ab066b01ba63bf06ac019ae066c1fd9fc08b01ae25e75e4235061c91e3b27d52c106322fa9ec54a0403fae941fec5109043fae1e01962c51b06a3b25a81233b8ec96a042f01a74064061f36fb2a281017857dc2e17917d82dc7d419ae7245733f1068e01bad2605b76a106eaced44f419a4066b1d801bb51f65a63c927620197a06ae08990c591dfa9f9899057e2964a51b05699cb5cd41d90420126f005410105f859ecfc8a077069bc9814b898c1e4adc1e8ae000b45f35f12c1f9af819c60dc8708042a41a71060e55808f000b25be5f1066a01aa023c07c1bc6bc6e0101ec1a70016e82c02c56f57c0197decaf54b0471ed06699bf15acfa41a3006e948e16bd9e41ba33ad)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4f2fddc7ea6b05ff18e1591ff8607e13812906be0244a943852dccac3bc1afc76473c5189c067566667b13c668063941c347e562b06cddeb4ae82c475b6069fc1e833200ebedba50904bf818ae019e04ed9a4bcae3250a811351c6019959c59893d04e599c1c81c3e071b81c3606aa41b274f07f752453f063841c307a5258cc1aa37e1627401aa10aa2f772206a9cb0bc341af307521ea43b258e010d87218065b2952810ea0eb062a2086542c12f70db82180438ae3290a81004c98ed3b44c59a99c41c370719c1c2f06a881b204e906b062e81c2977e0076434058adfc773b262812fd1c03b2a5c10b2069dc2801a7d0a60096323042fc1aec73472c117dc066cb76da5b042c83bf694842415f4018d99a18cd9a44a418c1c2f070fc1c271fa069063801af431890d0095215041b67009541505f99fa09a1dd0995bc9ec1bc41a74069c02b01b2272a0f62403b7244112ddb716c127eedc5219044012fd9841abe07d06006b881842d03e838f61bb16c1963c52b07b1484241004801803ec9cc187606cc80601bfc063ec3f19e81bf00699400fd63c62762e63d63b62d0fe7418b406df0b5c19626a70708c1c3306fed19ca5e0009510304289c95ba81aeb73573306aec1ab9064f41a6d67d36237c363468463ca8521904edbeca7a057f81aef638210a06cf614a81b3da82a06a0b246c1 0x11af6ef1b06bf072d41ce50e906e77a061b9e8dee01b6e0a7127067d1ce402a1d441feca75904032e9cc1728066a53dbfa9d9641061d81cb74f2ecaf98b07faa54a4100fea9507faa4864106dd9f81efbfa548641060f4183b0678dd90fb003aa1c015fb425d86e95b04ec8ee8eec19fd4253b5dbea87a050ed09402dd088106ddcf94ecadb29528100b6426054feca91905da5dc419b8862a91b042ea19201005f5a99aedaa1af1ae85f14e01ca2072c82d9b767060eddc1e941b3b6f8065e41d03d04813d8713520b3782894347ab7a73bf0eb3419bf3018ff067d5fa44a05aca8c60ec95480654b286c13776230054201042dd082013686bd067d41b33442d401776a36b56a16b66b717806f00eca9304dc81c7c072b02c15761060d5da83e8036a558100dca5304036e94c17a26ef065c1df13b403721d8142a3b5fa95219043f45809e019b47be77c0dc87480419e92f96700e84375fc4b7fec952906e3255281157a01b6306ca6cf618a810630b7620805cd818eb06694294e8618b246c1019e1aa85ac36e10a010db8648041c7806794ce035d90a01842910b075dba96c107e06cf2e0b246c173db82a0406736726a067b66f16366c1626a16a20669dbb002a1944167fb2996410b807a071981c76070f818e906ac41aaf06aac1aa9070e032990a0106cb9eb02c5ca7a9bd52c14f65fa) (cond (Nat.blt j 23) 0x106273273173773a7240601fb73917e301bbd06ed41ba72cd066dd8cdef43074c1399fc41b3d0639418e30638401d484817bf55d90c946817c8d381a64068884e4bf536818ec01cdc7e1c88181e06217c06eec97bb06a955c91b01bed6a221f887067d578c25e40c18b75b000185d7ba1819f45e27e1067e81aa8064f95e99a99a407207351f7070fd7894f418e1063c41a67ca94209059a998418341350698bfb28424106ecd9b214b286c10fc016ec1879073801abb06cd5db8065bed71f27301f173106ed2db6a568162906df419ad00edcb5041baa00dcb7205ce4be83a85d5f8989579f657b12c1feca54904032950c10e800dc5450418a9070d41a35067cc4aaa5b14ac1edc410904197fa96c43b041bf42018ba0096322042e1c86010b87208041bff729631a06a4f106c1065bdca4c428101c80197706ff41b6d065f41b7b0649c196b7ab5ac065bedf6a4e8106482a4f10ac10b8710805c64c8281007061980181bbd00506f800101bff0036ed00654300401b66bf6f46f1071bdb85bcd5c46d5bd41cbb073ac3bc2b44b41d1e81cc41874061c019b27a97be06dd0713952f06068184190ec402594dc10098631041bae06106046b06ec002550d417e17bd4790627ff06363e13e068ad980684cedc2b96b207c0f0962ca1b043b8eb81b6c962a10b0429819406e16e06ec6bc6b96ed 0x177a7a926a7a80af7a70706e33549c36e14a012c94c187f6a15018771e20709c1801f7294842411a7572ca954090419f50669c7f888c5941f859c00ab7a4265774060a01bbc06f81988193a7d1841a419802a500c1069821940b041a44c407a10a876e7a27a006934187967b3818711bc0708466ec6f02376ee96ba52a0400738c36dd8a0147c002901baf06494193706e8418a301df1dd5dd028ddcdde8191adc1d73529060d07073881ce00608c036e19014790648c036dd8014bb06df81c2006389ff81bbad7ea95a0418320d75418041a380628036dd4e0101dd9dbddb81f5d8c8e1d91ddc8dddd4182e52379ac56c5b84186eedb7659059bdfe7b6e9524106de018640748c18fc1af3418bc62f06fd0197829cc0192242317314cf08910e48994438066810da56e90a8106a84d8b72fa92c16e186cb42a047a8076976807723277073d76f66a060a13f419819c0329514117006daea5710ac106d9003b15141dbaec4b044b13f0794007276376476c76b4f80608dfbc1b6f063cc35d8860176db85a0589036e1c6010053211041ba506e841b7d06dec1ba30659c1c271eda95c43b06a57d0ec106ce508841f51ec180372914100dc423040730224763fecba49046c0af508c07382217f806de372b90ec106dcc7941b7db85c42b0479402148481edca409043acc86902c1b8ca32a0401fa))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x12018ec76da95a076faa5681075564071e036d50e01007632104032dd5c107706cd42fc35d50a01063d807bc7ec7ed7ee0f40f72ae0b572806de49ec1b3f61b9c187106ddc193533f7ae341fea57292c13b44a91ed1eb23806d80ca1ec0292e17292c1628541a05bf8010c4041431008631304326e26fb83ca1b0419fd4a5003b4aa0ca150281328410a06552842c1b84ca1b042c007e27e10e87e0301b33061941b6b064a4ccde89aec2a5bf01a6100db872041c60300329504106d84747cca95419041ceaca941090419b92290c19e508632080489c197023a17c0b73b837806e9007a8066cd08ee1b10ec157f06e981bc027a7b836aedca41904e8002a504c1223066cc07b67a80bd7a37b76c1f9bc54d50698062b9ac0183a62f06306ee818a60759436e1ca01063f46064dddc41bf306fa48ec523c0802767b40bb450954a40b046d3fb29024101df9e8dec49cddfc9c9ec82e01e5bb165302d54c18a9060d41bb50758018f962a08193376d06fbd7b1d6ab7818a11ec12152a2614762630714755764731fd33132d66f065a4077d7a27b07af77e2717b10b72725eb0786eb554bca5127018a86aa7418a01eb120060d01bb4074fc18f852906943f1affec865904837700ecb80048f91cc6d09811c9486e82c146f00b954304cb3fae55241fecb5490419fa86cb52a0419ab222240775 0x12fb162160164060e85994060c01837060a0182b060a802950c8106c9802e951410649c1de400edcb707b2ffaac1ecbf98b07fb2d96413eb06bfdca832d90e010cb632804192900ea94704dbf6dba92c10cb7428041861731db7e94b042d0197b069a41a67072cc1933334fea920905b856a419f406394186906bb1b881c325ab070902d8186cea8fa4b04197f2f80d75218040081d69003060a41a7e002074fc07f17f40608418240609cb9c4cdfe09ac3b82ac1b3030032ea1c1141829063fc18fd063e534eedbea97a054ad5949072a8bd772baa6c1065c43cc2add72a528106dc950018217ee2e37ef2e2060884a0706c0e973c63c76c6fb062942b818f106d0622b14e607284ac8acc9bc3853946066d4183e73006eac19e34e3065a4ddcde01dce8c1d2d7e2379067f51bc9b4326ccbd862a057943065c007fe76e2b53ee46c06bac02bf86cb43a04d802b01b7d01ff1fa8af8af5ff448c24e14e02ac26a6370e4737745b019c2841aba5754be3734bd06890197c062a007e61227fb2bd7fc1230660a00e3736260069ed3e47060e018a706ae419a7065ed4f01b2d063cc036a518106da0187e4a516b0749019b67274b71fbecfa98a0439c037290c1381c82c039c035d8c81d6ec85a041cb001f81fa5fd4ad9fcdfd84881e81aff6300bd730069d561652e64f30db7528057dc8e41b66) (cond (Nat.blt j 27) 0x1061f06901ca1062ec1b3b5a46b71d69dbb885fa853c92b0495af074801cfe28b071124067b801a6061ac1868061c41877061a8ce8cec187a1a2067841d6d06e94032508c100ec9440403fb254106d981b60066a819e406f981c22072d81bfa062d0192e06e80857f6b20ba852805ba3b23e52c1852c41b05db7216815a7073e01cf6d7ec85a076fb21e810a307d065e00060f8186033133006fec18ad066dc1bf3072bc1be157638ce4aa1db290e814bd5ee2a86af1ad335073c81b7600dcb6204192033b335001de706732e32d061b05cc5ed8b9bb07063c10918bc1d7806cd8806e884f01b622a500eca420419f3066cc8e89b01827126166a95c41b04192e2fa0b10c0372a081072e418e12b1073949cc2d4ad42d81a39060a80061a4183906bb0ed418e6060bc19fe068e1c98182900186706216e329078a0f1ca809a05629a95ec4b041ec1d72fec410904032904c100c941864060c818340c9f01df0064f4193b0eca878044c83141bee06f9018a0180168061885b01830060c9c321077b8fe41b2d064ec19393a0063b03b2dda010c1bec06f881a2806ef8187e10d9c5567069f0653032976ca94a040060fc1835060f0182d060bcbf8bfc5ac1938063dc187b06bf81c64070e81a6c070d8187e00ca8450403ea1141563dcfa87a07b72a42415ad64da818740018252fa0609c182c 0x432d4ca01eb8f94b041be70eb7528041aa0d7eb85a0419f70d753180401e4062e818b937a0086434041e2d06fc81c803b72cc106c066c419af761078067fc4070f41a4a00ca9840403b710c14c01bf1e10629818b5062ac18b2061fc2bc6ecdd86f5cc419ac1a4076a1cf81a22070901dbe0094203041db507a88193e065b018f006dcfb6484241072d18801cb256d066d1500dc92307fb248241156ec03b26101074d41d332c1803884e419b7006e46ec187d0a6062986d418ac061fc18a006294dbcdc06ddce019fc06ff819f617e064e41c3a070801cee070c81c36070d018018ec0ba7328041965568066bd6d9ba41bb75b9699918c41aef101a6d5bb2a776dc94a056dea3b25281074c41d2f378702f82e019b30018a8061ec18791b31b736c581bb417a075f9cd019f276dc43a069f710e81074b81d2606392db6a1681074ad80b4066bc35d50e01d7ec95a05527f852c91b0401b0062901872061d01875061e8d94197b173075ddcb419f1067ac197d06ebc1b6d00c942104b066d8032a48c12cc06dc44070b532418bf5aa756b41dad638008541305892a13246c106b849e401ab061fc1875061b4186f33f360065d85b81d72728067b01978063f01937062edba81841ca4071b81c7c062f845a574da0adcdb2df290a815fd4436dc8601074806ec0061e4186a061b0cf0cf4186d)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x15a808698bdc19e91b22f82ff06becc892ec40018e6063e018f21cee8ee4ee03cc18e3247fc18e9a95e94b041cf706a952bdddc1b67062f12a9698cc1b80c43d76706a8d1a9cfde90be02c8f073a5ae81cf16750708dfc5ae41d73531963c42b04ded2e003b659411f706bdf58f90ac1065b01971068901d640020eb6fe00306ec000818e93ff00b080063c03a8ec47d818ee06ab5f8c606795dbc2a870719dad43074f41b6d081b3f7ad47206a947b003b0063b4ebc18e61f50e9063bc18bf25f8819e44a63276b70d0d1cf81e6e778081d6a528142a4607199ac01dfa0aa06ab019a6062bc6fc8065981dbe074f8706dc01aa2065b00062e418bb063b07d0ebc18ba76a063b83a087e10678d294c99ad803b29481432fec954904218c86010a500fec45041c616ac07f0b52ed6ab077d4295f8c1aa71762e7066e44d4de4bbc1a7d1362f2a96e43b0418a9076e258b106c100e9c18b4062e4ea07bc3807b47c418e71f30e1062f418e4062d418b8062dcf078ec1c200a0382c4ddc6982c82cc2d003fae541068951f5ef02d019bd0b87fc7e77e81b5068b41a33069b41b2106bfc02a50d8106ed019ea3eb0b9db6e94b05de19805a81d6908197c064801ba3779073a41ce16626680648d98c1a373b00ba0018b1062d018ba06380032e1501776071b41d21071959e032e10e01065e3adfe52c1 0x4192f064d81908f09884c1654192623e0649dec8fdd3b41ea376a0799c1a2d065a0caccb6eca5a041c7c068b83cd8f18f81e6a30d076d01a2a063d9f801db8077a91c7697a52c1077d47060ec507295cecbf6cf694a812f9a52c91b058f42ad8fb6bb2628132a01e23a0600648419ba06fcdeedef1dcc1b370618a6150424101e063f81ae9638542a05ee418f1072d2a1b252c100fac8dc18fb658231125064ac8d418fd3ec23328b6d3881a22066d41bee068901e60eda765904036a1c01076a1ed019a6079d9cf47ec1dac0bc73e262076f8983fb2a52412c9a9d941dfb06bb41832070dc5070bc19ad066bc306b8dca15068176a439060e40156181830854a91b04182c06cb0bb9cb001018e4066d81abdb6d852a04182a002063e419b90018fa4418fe22b0648418f4063c418ef3889c8a4f84f3e2074c9da08067e819f8067d019b4066ac1837064cdeb019af7f77ad075f9c8c1aac06af0193f663074801cfe07489cda9dba52c166f141da30796285f60be678ecaf94b07fb2a424106cad0a5db290a8106db019a30018ea063b0a3018f5063f089893bd0c19f306699d8de9dea01aa7073f69db252c1073e18ec19f407480193a2e223933367a0018e50639c18ea3bb3ba22006399dd818fa3b90f429de42d037f34b16bc6e206da41c25073e4bf4cc99dc1cf3381aa743f062f8f4ac) (cond (Nat.blt j 31) 0x4da401113b6e3a56c1005065fc2b1eac01495ffa54c24100439af8014a850f02c00110ec490014196c43977b0083102b60077f310dd001c196f67f0082c186b0080c036e1d81007065c81a3b0083001c1f99dc0181f419a100507c062900101edab4018196c067fc0141968068f8010196a0698400c1969069880081e25009b45841981dc19dca018af06db81ae6067c80064ec1965426074270064c01941cc9c9f881d49b909c1de934df8cd1ab4d988e14a01e7707aac19f0065e1fc4192733b2c1af106b941c77071f475f0201e27069bc1eb10788c1de342912477a072b5910cf56953c42b042f81c70a85ec4b040063064b41c09b4193826f42326b06589090188a37b36307798cc5aa8806bb81c7a079a03079b80250404123452406b84307ab5dd819ec071cc4076fc1cb3769077dc3b0cec1c7144f400064e8192b06e060064d89b5084196026b06f064c49a419327bd4227ec07a98192220de419eb36107790cbdaa0606bb01c78069a83fc1e2223352306b832e54864107aaddd01ca74d08c1c71a76d94b041dbc666668ea8541906953246c16680b666934cd8006a26606c268067981bff7e77e877f22606d8c186e07aa72950424176f001936134260064e89881a01a81dbd079bffaa596412724f0077d01a3022a7e4101c68078b01ae4eda941905f918ca506c1001934260063 0x4008434ac1f94014443faa15241004065dd198af000d194ef000cabc186f004496)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
