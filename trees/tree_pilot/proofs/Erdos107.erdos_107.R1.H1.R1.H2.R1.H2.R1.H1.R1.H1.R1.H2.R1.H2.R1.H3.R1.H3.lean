import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,false)],[(855,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004e832484201004e032084201004d825c84201004d021c84201004c829884201004c025884201004b821884201004b01d884201004a825484201004a021484201004981d4842010049021084201004881d0842010048019084201003f815084201003f030c84201003e82cc84201003e020c84201003d81cc84201003dc03fb7101003c403f72c4100700fdba50401403b6e941003b83ac0372e941003b03a40372e8c100600da98004010032a60010000000fc100ba9800400e400edc740400be00dcb750400bf00cba630400ad00da9630402402e5d9410070a900a9761040180321d8c100400b8763040000000f04000007c1009876304007f00a965704007d00a965504007b00a96530400720097650040070069008765004007500a964704007300a9643040063008754604006100875440400660076542040340361cc0100b00b8730040349008763004040025d4d0100e009753204030025d4c0100a44021d4d010083c021d4c810065001d94d81004007543504000000df0401d50c0101400a962304010021d49810000002bc100875240401801d949810040076524040000002f0401d9488100b00843210402401d0c84100000027c100a961304010010c854100000033c10043205040200148408100600521000401000c840810000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x6a54c8641003ee994c864100986a50c8641008fe9d0c8641008f65d0c8641008ef990c8641008e7590c8641008de990c8641008d7d50c8641008cf950c8641008c7550c8641008be950c8641008b6550c8641008ad950c8641005a7fb6e8241008c88bf72e9824100883b6a58241005f42b3721d8241008b08a772e94241002ff6a54c241002f7b594c241002ef6994c241007d2a5948241008887ff72e84241007f772d84241007baa5944241007b2a5904241007ec3fb72201007e43b726201004c83faa6201004c03f6a6201004b83b6a6201004b03b2a6201004a83aea6201004a02ea61201007ac3fb70e01007a43b720e01004882ea60e01005e03b614e01005d832e14e01005d02ea14e01005c83e82a614e01005dc3b5d4e01005d43b1d4e01005cc36dd4e01005c432dd4e01005bc2e9d4e01005b4365d4e01005ac325d4e01005a42e5d4e010059c2a5d4e01005945b03e1d4e010058c5a83a1d4e01005845a0361d4e010020ee004f8594321d4e010020ed004ec5882e1d4e01004e45802a1d4e01004f821d50e010058c1d950e01002d02ea60a01004e021d50a01004bc4d821d4ca01004d021d50601004ac4c821d4c601004c021d502010049c4b821d4c201004b021d482010038821948201004bc1d948201003d821cc82010049021d44201004a41d944201003c021cc4201 0x402ee220feb87690402ec1feedb8769040086e802e91fb377dcb87690402e71fbeda8769040085fc008ab802e31f72a7dca87690400c6cc008ab002bf1f3370cba87690402a3fedba5904036c369dcba659040367dcb9659040338fda9659040336eda9659040334277dca9659040277fedba4904036033ddcba64904033bdcb964904032cfda964904032aeda96490402a6da976490402a51b4dc87649040331dcb9549040265dca9549040263dca75490402fefa965490402fcda9654904023ffedba29040328fecba29040326323dcba629040321dcb9629040270db9762904026eda9762904026d17cec8762904026b17adc876290402eada965290402e8da964290402ebdb843290402e9ea743290402e7fe643290402e5fe543290402e3ed543290402e1a9543290402bff6543290402bde6543290402bbd6543290402b9a6543290401f7fedba190402e02bddcba6190402bbdcb96190402acfda96190402aaeda9619040227136dc876190402b62b3dcba5190402b1dcb95190402a2fa965190402a0ea9651904027eda965190402ac2a9dcba41904027afa96419040278ea96419040276da96419040274a9654190402a227fdcba21904027ddcb92190401b1dca921904026cfa9621904026aea96219040268da96219040266a965219040264a9642190400fffd532190400fd)) (cond (Nat.blt j 4) 0x10049dd52986c10058614a986c10048dd4a986c100ced4ca986c1012850ca986c1011ea592946c1011e258a946c1011da596906c1011d258a906c1011ca596886c100b8e14a586c1003a60ca586c100ca54ca586c1011bd0ca586c10038e0ca546c10038a0a5d4681003820a594681002fa0a5d0681002ee0e59068100bfd4e590681002e20a590681002da0a550681010a8ca1d468100f819219468100ef8ca194681010dd0c9d86c1010a50dd946810109d09d9468101094c9d94681010bd0c9946c100b954c9906c1002a5d52982c10029dd4a982c100295d46982c1010950ca942c100aed4ca902c100ff258a842c1001d60ca582c1001ce0e59428100aed4e594281001be0e590281001ba0a550281001ae0e54828100acd4e5082810019e0e58428100abd4e58428100fd818e0e48428100fd0aad4e48428100fa50c9d82c100eecc9d94281009f54c9842c100f8d0c9842c100a854d908281009fd4d90428100f995188428100f909ed4d88428100ee50c9442c1009bcc950428100ef90d48428100bcffb6e9a4100ef3fb2e9a4100eabfb6a5a410051eb0041ec0031f100223e00e90ed0ec772ea5a41008cbfb6dda41008c3fb2dda410021fb00bd4eb4eab72e9da4100be7f6e5da4100bdfb6e5da4100bd4e9372e5da4100bcff6a5da4100bc7b6a5da4100bc07f3fb61da41 (cond (Nat.blt j 5) 0x1014d519ee1f69ac1014cd18b21f65ac1014c50f61f6e5a81014bd0fa1f2e5a81008c769ff96c1016e72e7696c1016df2db696c10098f25b696c1016d96cf2eb596c1016c72e7596c1013972a7596c1008dae36a5681016af2f699681008df276996810169f2f659681015e2a5bd52c100ffe1fb59281016872e7692c1015ff2db692c1008af25b692c1015f95ef2eb592c1015e72e7592c1015df2df592c10088f25f592c100fd321f592c10079e9d7592c1015bf2e7552c10128f2a7552c1014faa5b552c1012ecfb61dae92c1006dc7c216ea5281006d5d6ea5281007b216e99281012ccf9e1da952c1007b727694e81013ef235d4e81013e6e35d4e81006be9d758ac1014bd50f58ac10129cee61dae8ac100f8d94ee8ac1014a550ee8ac10149dd0ee4ac10149610ed8ac1005ec6d216ea4a81005e612ea4a81005de0eea4a8100ea61ee98a81006b216e98a81006aa16e50a81005d5d5298ac100eb654e98ac1013ce50e98ac1013c5d0e98ac1013bd50e98ac10119cdee1da90ac1005a5d6990a81013a44fa10e58ac10139dd0e58ac10139550e58ac1004e60e5d4a81004de0e594a81012fd0e594a81004ce0e5d0a81004c60e590a8100dc54e590a81010ca1e550a81004ae0e550a81012812cd0e1d4a81012952c50dd94a810059725b686c10109cce61dae86c100d8d4cae86c1 0x5667f008532104021cc9815b95ad5a957d271542e9d0e010b974380769d086411801d950017f6a5d524113a48e889701882e594e01729641a04db802f700ed655058ad4d14b821d08201ed5420906a5f552c11390ba9728054109b1ca5946810b9643804ce803f3ed6510905ce594a812bd53d00c98cbcbb062f94f22533623361ba1b4ed65219055df6a5d4a41346b025ff5225caf802ef384a55f4f00c88cb0cacba0bb83f2e62012f44ed0fcb8480402ea10810fcb8380402ea0c81a8d653a06a3595281a97d65b043802ea5ce010ba97480468094f6da754190769d50a410fc570ed6421904323757757583b962a04433000f97b5904241739642a04aa549c00075433050cd7a95bc21d0c20183b952a04a9f6a54864101993b2ff6ac100aafaffb6a81015d76ffb6a81018fb2ffb6a81012eb23b69e81012e323b65e81018d72f6a5e81012d3236a5e81012d6e36a5e810159f6ebf9ac1018c32ebf9ac1017fb6a7f9ac1012b36dff9ac1012ab2dff9ac1015dd29b21ff9ac1015d529ee1ff9ac101287b1ff5ac1015c51e61ffb5a81018832ebb5ac1011fb2dfb5ac1015ab25fb5ac1015a51e321fb5ac1017e559d1c61fb71a81015951be1fb6da810158d1b61fb69a81015851c321f6dac1017b72e769ac1011b97af2df69ac1014e89df25f69ac1014e2e5f69ac1014dd19b21f69ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x13b95b206f56a39644fa126764c6c04b0f2622605d4b8d953a05bfd8dd8a5f3095e30a0975a64b07b65d5241d95ea4b07b69906410630764108065ca906c1fea410904023d467d9ea54a0403fa954100f8cee818d4f803fb69013bb6690fed988042ed4e05a84c003b69841435623fea6219042dc03b6a4c1b8da94a048c2e3650e8100ed943042c8e9403fa994157d0f7975a62b05888a00e974105ba57cc03fb69810fcb828058c43fb2e20100e75410769b952c1cb9e54b0569ce0b94308046015cc1c6e365d281264d97e65b07f9948641025e995281d97e54b0550d842c1b8d972a07b6984241972a61b0403aafda6519060ee98a810ba6438057e4ae403a137800fcb84041e0fec3f210e010763695620790ee4f62c2f3aa5d4641ea9752907aa5d5241a97e65b056a9ab15c16d9093aa5c86413e0ee5ca8184b972a041a17bd78caad2ac2e5d0a01a97e54b04036c33206f0e44ec34e80d8c2ea5c60106007428feda954907b6a54641eda9529076a7996c1009754104025d44410097521055895f19f8fd96a32359528165c01088b98983b6a486415e11b100d80da8da4c98cb1380ef96b1180180ccd4b018c1902e03fb69e010feda88044063065741982ea54e010ba9548047994e8198589a1f206a37827e0695bc00d91585998ca0c9cc852ecee569d0edb32e52737f3fd0b34ad (cond (Nat.blt j 8) 0x14f05a200ea54205b942ad7a495eb1abda6fe5b0488003aa5cc100ea9750402a59441b8da74a0403b65dc12ed4e51723f9ed75219044e8ba830ed4f0011c43d83dcbadaad3bc4e6e3595281010ed6ed2e5a9c7b490761770690fedb7804c1b26382b26b45cb0cb83080483bb1968d3e51e43e4ea4edcebcbb4a94f0bc34595aa4c8d9b75d64b06cf5d4a8106a0cb752805ecbfed7a04073f4345b44b26a01e60fedb88041b85bc1858c4aad00cb832804bb0021cc88100cb83405aa90c9b801e43fb6ce014731a71f91752a92403699141eda6409041b519cc9d9028106d2a027e0cb320807b690424167a66e527641a041acad6cf65ca8106601bf8190aed7cc4ccfeae57592c10cb95380403f07c58188935a41b6624eda6549052859bd170500da9750426f918017116b5e575ba64a0403e55ed1650097543042f42d438803e93fd23957d47b6691af604e4b27530ffdab41985d458da00d97520403b65d4123b5d50241d75e64b07b5d506412b03704a00954108058ec32e0820128496e369ca813003e05744726601a63c4c3b69886411bd26d3c4e7b69d5241b8da73a049a59acfcda85a169ed9541907657992c1477fe6421906e3590e8173a642a05888e925e990a810fa2f962b62d72a641a072369ca8100842206f0ba65380599cca403ef3e656646463217813e410a8399a0e90e7 0x117416c179011e9a818d14c9c80998388cf85e4863a1f81257ee7266f80c25f873416513b13856e008ad8cc31321af17d371001bc4dd4f04a402635fd00da653045b8f12f00c8434055a45e44cd0d4580320c8201011cd1c88958b538529059459859c58c688025d44c10098521054f5b8df8dbbc025c84411a016a1a32cbe05a07f03f210a01012a11b98a1499bd08e88801e81d838c7902d9ef8cb81881b8cc85b4184456806cda9e54b05c9c2ea50e013a6011ad2912951c838078589548dbc48dc2cc83def5ba5e0fc7bb32f16a32b7d29dcd43b959c7f58ac3c8c84a7250743bd5e95bf0f312a16e06ada7f54b07679952810630ba6548045f82c87b1ce994a816b7437fe6510905ca9946813a50b76bf011f91a9ebdde5ed0c9186f0438eda7529046c1e2fb01189e9d1ed1a11a51f17f13e9ba08b82dc6e02a87881b25ce98ac17b1321543a0bdd88540f247d72b0e4325b8d954a0403b655415252f9b8da54a044f48b87c36e148641eda521905eb8029d48c16b932121a17133332313e57b6594241ed96519052843e0fedab612e98a81063068fda510905b965ca946c1742a51b041a0c843bc000e654304035950415b0b97e65b0439dba432e5ce010632680ee0e3fda6109043a8046842e5e84e66b41fa0a31a407677e2f212d2ee0cb843805de2e35d52817612e64686f60af1be)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4ec03c80210c0814e30e30feb83806e3a952817ad060a019123b33fae148641060f9da92a01881bdad86d86d46c9cf90e1e8b0f6a4a817b0f694a81eda510904827727527126b54fb83a046b7236dd28100db9700769bd52c174ba62a065ee992813af013f13a418323a20b617900fe655041f0ee56964a9946811e317a5283ac0a90ac76e00182f37f00a65200428c6c8da54a059ec6886989a45d004e20a2ea7521907add48641fea5219072ffa9e816b6012f53e93c5ff03803842e59c55bdcf4a8cc5dde562c8d402a5d5c136a22a77657e954a62b05bb5da466bb37b4e20ebb95e64b0420ee372121009fd4c438549d49d9028195ba62a0519404f366a108b854064d5a1cd89f1dc8f22452e67a13b128127060902f44a9cb84acc9d906810e076512bc3d972a0404f04e74ad6675657332790feb98804c76e2dff0db028088003fb6c0123d67562f5a55254f94bc2316b31ee21f982b42d03fadce014663783e037200edb770468dcfccc4cbdcddccdd0a586c11ee0f5752961b044f8b970f5d4a8117a1b20e81a5542960b05b8c04be4a41f84b56ac00dba90052b18f54edca49bdd97f69886417f2362076245edae86802fc5cc04e44a163b53972726326d2710fdb9880537644b7edb62190403b6e5c14a90e60fdb848043f6e0e01320ed9621905a8426b56b30b30b80ee0f21f9 0x156e565531061c14c9b9578dec4bdd89c2802adfb5fac2849fc2a82b8187b3eb0ff07f2a907661022d7e57a947d22e00a974704f8060b10b36a86a05371240e3da7e54b0432e50e015fc2aab9e654a0420e24f77770b424a01198389e805e00061a94ac89de8defd6f5eacbc42901c0ee5cfdcf44f45b85e04fc5f1cadc9d4c85944ec5097e43dc79d9cd3ac59c2c8de407642257ae4284240c1c45991bb235d4a8177d00319dc93d00060c85c91a45cddec07ba57e732a61b041c72369ce81fe64109042a93bc052253f560248e9ad96d1e88ba01c41f1ef81ec1c09e819cec0ab86f55c09fa0e990a810dccceb5ebcfbc4bc5a036e54e01067014cd4f14f53fc62376b35b177f2e506e0797bb0781ba56183a652a049e97b018683b80ec26c0618c1fc182d11e913b02d83210c201264c8da74a04eb803f91ac3bb0e5014dd4b94b5ab81a09c96b1de8b801a41d1ed81cc18643b40e806a0772687b46be060bc3d83f4706b19e3e83a672c3ae4e820906199dc993ba0ee39952811a96711ae7a91b00661b1013e14b14d54adab0af8a905d836b017c156a9de019c1c9ed01c418623b20f4103edc3e63a472a4e61c18647704ae066270741a01d4998b89af06a4ee83b02e80369954176546125e9c2f0706440052952a5336aa0650702645a87762bc7b206f06426e0f968f90e89ca0ea81860) (cond (Nat.blt j 12) 0x117c062f818a860183566716513c0064103048b418200874108044a88c403a995417e44e6fea5109050ee5d2946c10169d5a5c9cce4bfc7c5895fcc18c1847c818bd42d0c5bc1fd5845d92060bcafc18784334f9471eda6509059804f849489c05aa5ae5a556756b062c15c9c94cdcbf47bd88dfc4185f1f0062ed0bc9a90ac4fd65a25c7b90060b4af4cb524d99c1829603a03c83d0ba4594b1418e926d06095fe5fa52f5ba5b849b889049018d969bb58fc1986ad3b5d0a986c1125d7e654a059c8d742a05299f8805635aa5ab063cca95d495f931ea7213332f91eb5ff7ed6c7b0ca4e3dcc48a01c1ba58ec019485c1fe65209053960ca986c100651030418b74297f915f847e65cad86c10b5014f55ed59d72b36fb32d2f31e55f97e75479818b14211350e8062b01876323218f5ecc7514d45437610a052cbfad842411fc7f9975b61b05189090057c5a057756353d5392ef6f73294cabc7857d5f8d11e200fedb605ff839418ac42023b13652c7aeeda7519050062981870394bc9c4bf403b6d84100feb65047c0fccfe44b4380029d44c163697ba54a0403fb6d0156d00db980046e1fcc3fb262010c9743804365d0e01c97e65b045c420bd0be1f23f762543500187bc8d754a0489c4b1ab4fd5fa4052a6e82fa2e01b25e67b41003fae9411b2061f4fb5727a60f94077c3f40e60b93c0 0x10a6135060895e93c93aa56e99281741a60b05ca005a15bf5e807b0705bc07122835ef5cfc1a821ae1223233712f733722963d060ac1e48a9efc6f47e07f1e9c794186736706c06d6791771f92675696671321e73f9016816f96a9cf8dc0cd88a18f0182a07a07822906906198bd9a8066781762651a653c67e3220ef4380dea91a96c549d842811b95370f3017955f96f1cf01e0bd0db819c1864105d0cd08998e818280762276762631a453a67c32006d5b906e22537229ef3b659524146971f7f37b95ff975a41b047dc6b47e86c47ec05a657b73936b331223637060941d41cc89077b7431060cc18ec2a22f1361066067591ac4060ac18290085424050b0fa17c90f0b907aceeb6a7992c17a12fb228016fd5e018fe4b2060c9cd8da0cb88818d0182207207022111ed10b818300675b30681ff2ee33e06306406176647e4a0063b91883ddfe87d03bc8e8be97d83e51a8036e0c811e8062d06f43fb5ce01016f15d55e56cdcccd94cac7f58c5ffc1bc1b47f818e943916d0645b00651fc2eb33b06006176343d2783c5ec6882ad4d55b4d1272f7224063b5fdc4063ee5d6986c12364ae7ea060b82b83ac8bb65fa96c10b62405b95765725b073006c2e83623281fa62e7fc06a1fb063990d85a90e89d4a1242f43032e0c6010605ac0611f83655aa54eb83a0765b952c14b71750a5)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4700a651505ef15d36a7d52c143f2bb00da64304029905410623203263252fb0e56243af74390d9c00695f6639635feda65905edcbeff6995241499f0c90c8cbedfe9fe1884eb1a0e1364018d8198197552b4f9648a72fb69e8106cfeda54904ca550681b9da53a04400ca5906815690cb932806e7594e81017a9d063ed7dcfa9fc0526118be7fb5906412f2018898ad7a1480b98fa9eb1da95998f018bd37c0ed6538049d8d563397d0f9dfb42e55020123da95d64b04c9c7196dc18350019295d7f989d7918e018f5062e4187e4fc2e22e60618bfb59524100d654704dd89c485ef7e81ff2396642f13240eca97804ba9cca586c11ff5904241060bd6c400648c18b97fe5be5f8621061e019604f62bc6261b8062cd3e05ccafc18684e2060a0029d84c152f2bf060edcedcc5cd6a75952814207a014dc09ac3b2e6201ecafd6b0579ff59482412bd209c802d6e3fb594641ed6f54b04ca59468152fa9d643a042ea4ca01016c8b84bd0b88b9bf594424106085684009e8000978805ed5aa5f15b55b47ee063cd7a0186c76836007b66637a370232075060d029003fb2d810780720a10752ff5e4061bc8c81e48c15063e9f9df94ac0794029d50411f524ab4ab818661b5060d8182a1291ff32a0ac2230a8063b5ec1eb83ae54e011eb1d2ad2c52bc2ab697992c1c97e64b047af23694e81 (cond (Nat.blt j 15) 0x16a763523944a061ddef5ecc28818216fb6bd52c1b9da43a043136072b9d654a042a02980066818ec2b818f57b957333923533d062e59a0cfcbd0da8df4edcdac1f032dd0e010a4062aadf5952814396291a546982c172b951a040065ec193163d6796360a9318b086aa0659c18f007a5a833900a764105edc19b756f1ea56d53b337062cccec2a94d467f7441941cc19c5662060ecab0d90ddcec4cf81d8183306d062951b48e189c3b6dca01941a60b05cae506810029099c1901981a41889980065d58c19cc28d9bdec96b98983b6e62016a30658018e956732d331062b58a4036a554100da543041a81981901cc1818941943e91b41a727b69e81269060c00065c18ac18e5066b558cca4cb418a94418650618c3638060c49a026b333206733a77b33b2ed49527f5a7001f5fb052652a1060a0e980064918c18bc1f0f061854a418e306d57b32c07e066ad5854bc19ae23f2dfaffb69d641feda60907fb69924100eda650552604732e707fed64319051d818220608021504201500324c90143c418901f4187a92b741a043b6e4a010019646626265ff062e419a1537235065141837060e4c84187d6a71002ea5c0132d00b975604cb48e041c9c55e4063b06f62b32323536c060810f03a4ed1a5069d5e09c000658018f606e5fb63e63a062d4197d5351b07d5b4bf4187977976f7731b4 0x106094ea0ea8193300dcb91051b1280ec1f98183e7aa063d99e3b6fea6c1063dc3b6dce0173b952a05ccae86c1952a10b041835003d5a89af01a20064c0193c0647767018645418bc062e91062a8f9072bf2f65fe10af4d9018a07f2065d53882fb1d7592c10b037f061eccc16e7b3f69e81778019fdeb769908641255b8fa0df018eeda95419059bc0062f019e167c6a20ef6bf3c18b4720064d9e77058183e062d8b00ca97004ef4ea8df418f97232cdf01925060a54da654190429c02995141a65d41b0432594e0137f3ab0639d9a769904241fed410904dfb25bb52c16ea0fec978042e4f8c06b5379077061e02e19fc00e46712c1833765a6d651a042e99460137f07a37e6eb0018ae066cc3859b90201830762370063b0dbc18f8064a1fb1f9889d2d075660d9ecdc8df0df4ec025e837e37f6b801dcc33a163d062f400bf062b1abdaad9b0192639d80d36d063d9fa8894518182e0b211dcb6994424132b062f58eceec18bb13837f4233ad061bf6a5d46410019ae062a5ab1aa02f02bc19232dcf4a36a063cdf9c88b69948641560feda6190418297bf4ad7bb064ad93690639418bb5e13290c9643804688ed84ccff84d2e5f552c10cb972804dd0db725bb56c1a64d51b07fb544241002cdef87e47aded02ac2a81a56e8c880064e98fda882c818f90a30678559d6c55e55dccf557e1)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x120196d75ba41a07fb69064152d759641a07e9904241641ba0b05f0db6438040167061d1c79d7c0064cc19ee731166066b4606888183b1ec4e70724b306a06b7f1060e52ec029d91c1060f078018644b8063c0fcc197c061b06f25ae95281b9da54a042ad7dc9651904186f7e13419396cb5e9130064fdafd7658680066d85841b52d018ec4b6064066a018cca59a01926061b0a9c183416a5cc8641069b4193d0c974280432dd0a016bb348a514d895f1e46d2061ad455600192a066c81a276f16ea13d0694aa008632604196d0668de6637d2bc18e73240648418672a20f000a621107fb6886410618d2bc18eb3e8065c43a90a818330ae35b0cb954804b20193618a3fa5e0feda109054064bc025d48c1752ba1b06e5768ac17b42400648419a94b50605c197b4a7062fcbf018f9060fc9e9663b3e2065ae596e86c17fe38192c01bf5abda941875dc9610904325952010019a46e36bc12f6d28819763ff060a028edf6992813c2f91062e4bd818f3060e49d01821418d57d43f06d0192b2daac3b6e5e01fa65109041839edbfa6b05946e82c10db653804000a51030436a43e80649001266f64a706195e9594a842c10a4b9da64a076e5946411a957a00d952ba1b0418600018ed6ad065d5bac480c46d0659c36990e0162600dba63051c418a92e60638c182926400a651307fb6946417ef 0x419f85280e52019ba1ab0e7063f0453e47b57a062a9cee50a81731942a10b040060f76e59064137c23f4b0db942190590a842c16fa006d819fd0e20da653805af85b018b40065431041979567527064fd485c94029840c1063c81f18f9cb64da1b043f2d4e017300cb64380418f5067063c5d6e59281cb9fa6b055371673001a7f068d5de06b42e548019f406d0690629048418ac064e13e90f019b806ae019e8062802c42c8e0b34fe46b462061e99a018f0060f01862062066b02d16893e04066a9ca81974065c8186a2cc72c0cb65380449818f156b72b641a040065dd3d50e019e1061d42d93f41935067c4aa450619c1971062c6df695281b6da54a042c1ced90a81013c401950481007541406d97692c1b75da4b05ced94a810a900196d7701a00679c1a32061c42b13d419314ed42e066dd484d8db06594da8b183fd3dc1fb6e548641b96da1b06e5b506c12f6e5506410e64200652c19730780b543d6fb065e40065a05ed3f0600b9613055064fc19e1061b5a061e42993b41925428066c5fe7fb6d8641754ba1b041981c02bd94ae86c1290e1bd8197401d985d82893ac192744193b360066f41a280619cce418695818754e3164754961b0402594541065c42adbcc70f3b95da4b0403b69141feda409042a9946902c1b95d41b04196e2ab005b938418f94e3063fd2ec187b76d) (cond (Nat.blt j 19) 0x1068b95eae5b696c116c4bf008844b55d01a686c1d5c991067f819ac56e5a25a00b965180460649c6f419e706795694183312756b0c5e81fedf694e810af732001af01fe601c819ff06ac04a95ad2b41a2917572b651a06546902c107a0ac001aed06a8c7ed5e95f0512756e06989506f7202c19f80bb0b7063c85bc1ab75684aa068987f57e019e0423063f0192016b5b45ea12210d941a50b05cac5dadf690e811730158c1c01c45c81b80069fc7dd106b12356a068f82dc2cc18ee16b063d9591bc851819be06adc18fe0d5d92d5ab8193c062b83f08d03f9d2d9468156157d06f067001a3c3c1a43066f018fc0b5063d0485598213d0b26ac06280006b981a7c1f4068ec2d01ab0063a49e8e06800654170419ba063e9bb80219500106ac9bdc19ef06c983f959432dcca015660ad063a09b14f928019fc11906942c106497fb6942412665781394ac007b9ef819ef0043101048a819f0749651a04025d04c15740f000eda5505cee946811367bcb94d51b0459c07b71e7068b829c18e60f353a065c81af206889351bc019ac1859959818f40619a592e86c106f0c2f01fd90ae86c107d4bc76406788007bfa6421905d892e819e0007881a290ee39bac28818e10ffb6e5a410e847f061e001e00ecb9da65a054b01fc1a262dba0029904c1073531065a6df699681069e418b2062f01ae8 0x12e4116c56bc3fb20e0183c972a0402677fb4c18a6069e8723e66e7681b04f76e0a74d62b040265447f87b81afb5286ba0102646b70c19b31ab1ed6f5101a79b95d62b04038182e2626b5067cdff90a14fd99caf3fb5886415a601fb41830068c4980c7f31bf52f15c8dce41b6f116df6e5d46411a66b2066bb69d4864142401fa81a2e23d25c801b6c7367260053211041b2c4e752b067bceeaa5d4864117f063a01a32066a86896d83b6e0e01832ba1b054d0197816400406ca8fbc00c1b21008632204006889f88182523506d8138c1a7c069c01a6c1615aa5a85a206780a1d491ce861b45ac3b300b9732056944f01e019271384e91396ef063fc19770e96b9068cc2ccabc6a2dd7686c106bd419fea974219042a83ed3ad50a842c1008c04f169450c97328041a76060b9ef9890cb830db973804eb01b84d44bc18e5064b53b0022d1395a2069d018ac6b672c2a806080182c066f892a4067c81934001afe06ad1ff08b04e168419bd4bb068dc1a730ec0e8064ac19232a75824e24ea57d1765a31ab060adffc82a3067c41933001ab322b7fb06507f0eb0e7137578069c8b147a3b6bf56c122c0e7063e419ef7fd00d5435046a2e5b552c1001af9069f1fdc89c4cd5e15f019b84b6068c81a6e00dba530438c192d067b419eb106941825975ba4b06596e92c116e4e1001af512f5744b2))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1b92d61b04006ddc1a7a5af060d8007d1c18a42b4db97329065cee8ac1231063a40101e8025cc94100206dec02ae07a281aff06394183d060c5adc1a3706b843068fdc8588dd6e98a814a200ab01e0520182f0638c192b06bf65d6e8ac197ba65a041bab26306ad588d7fe5cae86c1068881880060d41d0186f2a81018bf6b106aec182b06be55dc1a3b07b0e81af065b6a5fd96c1fa97549055e81a6b5418fd067fcfb17fc8fc0060c8a955d16068e0b0c19f4063994e55cc1ab8069abfb594a410646ab72953f535001830061a940701ab421068d81b7352e5721c1ba406af1c981aae424097d86001b8a881a351e922a793b52993e93ec1a6d06906af550a986c142d3f1f65421907b6bd96c1001a97e57dd7bc19419f7572149009f454b506edbfb698a41069ed7bc60689c58c500182806727b301a068cfe41a2e06dad4995a97888067a88917d97d17b97b018819f40689a0f2dca8156e16a5d48241b75da2b041bb113f069de5d6886c1009d81881b7a06ddc1a6d06aa41aa172fb72da1b045e84f97e86815c00060060ec1a27060c14e01b75069ff6a5c86414eb00cb832043b2e0e01255b807fd06180183c71106eac7bd4fc1b6006bd8182a5e7062bc98d0cc1aa3db9621905af0210c42012f6e5d4a41db9754906e5f596c106db01aa4068c01a76db97219046066e41826430567 (cond (Nat.blt j 22) 0x4c83cb52a05ab1af20ed94a81067bc0323067a019a222a29a880063a418ed66b0ee32279567b069ed6070981b355c19e1341af90b167506ab41be6601b633019e7dc9621905ef9d72592811b5067b7197692c183b642a060f194a816bc068e8019480c183cb62a048c81830726068e879258ae86c1b62da1b059e03b6d96011ff0018be06db198018e70e306706a2f74d9a81aa2299c01a702c1bfb06ca8c066d8d06ce07e92fc1bf806c8a0f1d4a810a5206275065d418f517f83ba42a07fb690a416b5c75da4b05db96a44c01b7112f1e9069e1d76d9281001841b6663a062902e819018b80bd062f0bc4d66a069a8281795989a00a754304ab60f258a816785b006b999881a7a00dca61060f298a8106fc41b2000a62130419ab754ba2b04015080811ed4b206fac1af536e4b506c1b92da1b046c44c9d8f725906416a8526410a045d47fc006ce98062b018b554b942b82c41872061b0036e99c126d22b26c06927d06e881be106bc50c41b7a73f0a45b45ef5ed5a5fed642904036d88c100d652505cc01a3a069b19b01c01a14be0ee94a810618c8fc606f841af906adc1aeb52a610a04025c84c122dcb586c12079466a266a1225b8952a61b055a1cb41aa10dad41afd1003429caec1bea1a576c07906bc87754b62b05acc1afb942a61b05bd99f91f20f2e4a817fffed6109041822 0x43c9cf06d41e41ba4068c01981d9082017211a806822b06a002401c69101b74062f01c7876a5f606d881a20060800064c02b4d802c8630afcf071a01f1ac43cb6e594a4130019484c106dc418b97a7009653205d2594e810694ff0a81ea526001bb006489a902b4192b12512706cc02b8490cec72ba288941dc1b9ad01ab406f0ea6ae06b988f81b6a0096325041b18b81bc029885416aa067e08802888953f088402594c010628dea41c41c00150c08106bf08801b5cc13fc69650e842c106ddc187d17d062b4182926f6f71e5001baa063f0484288cd4ccc40716ae06ab8391aa01ae0238066d0196c064d0881cf81841b6c06da018930676296f66a67b00cb974805e8c2801a93f01b7536417217022a85db64a040063e428818bf0fe0a50fb06488cc81b9aac1aab0e1070cc1b6b06ca41b3d075441af721899e8da8d6f87e81ec8c60f254a816e6066b845f222dfa65219041a6f1f91ba0690db654804ab8894007e063d418f90fa32e063f81a9a9c1aa70bd118899fc1dc1801c2f06ce41c47b5adc1b2ffeda529045901b89e81920b92d51b04aac0063c99d018fb0f732b062e019de6a406a91f070bc1b3e060067a8a06bc1ce01b220ba7e423024aa83b6d52010bc6ab6af6250c7cc183f2350065201041bbd5b4061900063bc3d01c2c06cec667306d842de58b686c13ed4b686c1)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41a2c6ec072e83a5db8dd02dd8da90b586c1063c43d000fb0601757d0069c8806fa82064b8193a6a606cd019ae57106090ae400fa065e0196f41a064d4ea05d1f3c1a711c1be957237b138068ac19ab7bf212b8182383b742a049632063c818eea92d61b043c0429d85daddb58fe0ee50a8106cc36a50824177d0019732d9683d41930065a85bc4cdee95b4a069b1d5258ac106f8e0ed50a810d8b018ec069901af237406691ff0ac4dd5af9d729928106c9c0065bc716b55637206689fe8abc19ac06ad819ae36800b9532041aeffd64219043b2d4e01370b5ca64a04008196a06eb41ba97a3066dc19b336d010081bac063d01c7f62e067800164064fcf069859b049c4a0406cf42130064a59d41b23065f47a80403a858058cddcc6be67c13763c11fc99fbfb65924100193c30584d064883a04f8dd4a068f99a44f0494491f893d9f9988538c567212d6bc135973d62b059efb67d96c1fed96590419e9380236a7d96c1065a419e73000818fc63f0050e1137da973290400c1bf00046b800306ae40081bba01ac44d0da02901edb85aec1ae106bcc1f17071c143896e9201f500096213048b81a280f0103b6dd201070a01b2b7756600b2231068c41aa50b96548046cd6b40064adab44c0d9130a06b706bbc56e5284060847e5c85d6e50a81067e1ce01d9af01abc07707806888f6ae 0x51943732c9ed65a046882e803419763819751393e913c1b20a01b529806ff01ab2060e99d5b954981ce806fd04b06a44cc1d8191bc041a1001e8f065d4d065d04e0c3e813b1b107f1b425706fec1ab1060e59d1b914941ce706fcc4ac036a54c1060d9b844069898bc1a3e7760750c196c7281a71310740626ee83ca92a045f80077065c819b5066b01f09069801836671060d0ee05d5dc9af40201971241ec19701341ad137066ac6c019b9071e9a941c6615306fdc1aad060d59c1b814841ce306fbc49c40ed654805c93f59486415fe1723b67f906ccc1aa50019a8146065b44c41cc1975206a84d0196e0791ad3e1078066d81c776a2401bf406aa81830671069890959e81cf0005421104183166c6bc4fd072fc1beb123060b5585a8cec95b02ea50a011a6429610a05fd44a1900506e880101bab00306eb80081c7c0019a61a544a06fe8806fb018c5c4032a0c810819b946b2cc06d8c01291a00668c197e1a306e12a3b706d201bf8181bea06a80f06116f0e91665f3431071ec19ec6785a162500da6230698b506c11756f806d80957d060c0b90bbffb5086412eda65d42b04192a5b401fedeec029084c1069c00122066067071d1fbcfda654290419ea069e16c0192a001975067197a9bc4da99cc00ff063065d01905e4193a3ad14019084c1585904ecaf17a15d9e955d0036a5141) (cond (Nat.blt j 26) 0x116b061e4187b1767246b67266723aa84c952a046060173007c45ed009ba4356e769007c05e82f41bc2e5ba0db41b621730ec0130bc0bd1f22819b30b806e06d426009654005ac4e946894f5ec0fdd5ac59959c1aa6069801d340748818741716ffa52d61b050e58428116d003243fb2120100ffc51ec42000edc80041a62766c83d62b041c311be002067906b000c2d4ff02ccb0ae066c01b751b406985d8dc841c2f1bc06b946dc186b6ac0020679d1d40082c42c0806784284197f6f706b8d498186757057b0019e9067802847942add16c1e2061066982bc2c071696353ec1a90ecb848041ff2e588641069e819ee060b81866061a136b81636a333d062e1bcc32995201073d612e54a8107081e884e1406ae0fa41b660040ab068f40101c2e003070bc0081c3001550197d0a7160067801e058c6e4299f441c2306ae4186167c6ec67406f9c908f8cc0679d4d9ac44013065f1413f0a51bb0a60a43ef1621b8210781c2206ae0186067b6eb67306f9855350c1864067a01f9bb021a77366f61af07c00197a1610a448197b4c4f819ba1ba0a53ee3dd070841ab7060fd9e9ba99c81be51c4534da6520904186206799ba919ccb81bee067a94a81cec06fe04c03fc8338a92d51b04ce4007d48197840f0a23eb066dc6dcc681bfe06ad0183c6776e714183a6e5069998cc1a6277a07c0796e8 0x10030818503a60037c8985b000c84393a60040ef06c8401030eda62d51b0400c1c6800460881a880101d39004070cc0101a260050e7069dc0103981ae2003096d400c19ba6b90031400981c00701f6382f01c81c419b706e0e1258410a81aa50668ded41af3)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v855 : CC8.value h 855 = h 3 5 7 := CC8.value_turn h 3 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v855]
      cases h 3 5 7 <;> decide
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
