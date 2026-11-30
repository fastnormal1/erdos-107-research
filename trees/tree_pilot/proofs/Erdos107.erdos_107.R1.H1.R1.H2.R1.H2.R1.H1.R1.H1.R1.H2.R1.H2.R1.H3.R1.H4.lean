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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,false)],[(855,false)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100600da98004010032a60010000000fc100ba98004013400dcb7704013200dcb7504013000dcb7304006200c987104012f00cba630400fb00fa9650400f900da9650400f700da9630400f500da9610400f300ba961040440366184100f0ef00a98610403c0365d94100d0eb00a976104007700d876104007500c876104007300b876304007100b876104006f100261d941001b4000007c100987630400eb00dcb550400e900dcb5304007c00e875404007a00c875404007800c875204007600c875004007400b875404007200b875204007000b8750040140321950100300b865404006106a00876500400b300dcb430400b400cba430400a000a964704007e00a964504007c00a964304020021d9141013007654204007600a9635040000000f04021d8cc101a009753504060025d4cc101600875310401402594d4100300865310404000000bc100765320403401d50c410018802a589410018002a588c10000002bc100875260401001d4c94100000037c100753230406c0290c94101900943230405c01d0c94101500643230404c0150c8c101100543210402802a585c100800a96130402c010c85410090043213040000009f0402a580c1004004320504000000cf04010c80c100a0062100040200108408100600321020401000c840010000001fc1000006f040000005f04000013c1 0x49cf72e98241009c772dd8241007bb6a1d8241009c09b772e90241008f36a588241008fff90c8241009a899f72e84241008dbea584241008d36a584241007805d661d84241008c2a5904241009843fb72201008fc3b726201004903faa6201004883f6a6201004803b6a6201003f83b2a6201008d43fb71601008cc3b721601003e02ea61601008bc3b71d601006f83fa1d601006f03b61d601006e83f21d601006e03b21d601006d832e1d601006d02ea1d601005a43b6196010059c32e196010069432dd9601003882ea61201006a82e1d5201007dc3fb70e01007d43b720e01002e82ea60e01002e02ea60a01007bc3b714a01005f8321d4a01005f02e1d4a01005e821d50a01005bc1d950a01005d8321d4201005d021d50201007843b70c201005c021d48201005b821d44201006e02e884201006d832084201006d02e084201006c831c84201006c02dc84201006b825c84201006b021c84201006a829884201006a025884201006981d8842010069031484201006882d4842010068021484201005f821084201005f01d084201005e819084201005e015084201005d830c84201005d02cc84201005c828c84201005c020c84201005b814c84201005bc03fb710100500edba504016a16700dcba504016816500dcba304016700edc8404016100dcb8704013f00dcb8504020036a6081) (cond (Nat.blt j 3) 0x403aa3a7dcba3290403242b9987632904033ddb7532904033bda75329040339a97532904032836ea965329040371fed432904036feda432904036d2ab987432904036bfe64329040369ed64329040367ea64329040365da6432904036398543290403619754329040225fedba1904036a367dcba619040365dcb9619040334fda9619040332eda96190403301f9dca961904033ddcb7619040262eda761904026ced9761904026adb97619040268fa97619040266da976190402b0dc876190402aeeb876190402acdb876190402aada876190402a823dd98761904032a327dcba419040325dcb9419040323dcb7419040321dcb64190402f0fa964190402eeea964190402ecda9641904027822d98764190402e8a9643190402f82f5dcba2190402f3dcb62190402f4cba62190402e0fa962190402beea962190402bcda962190402681fd98762190401fb98742190402b6a9642190401f798732190402b2a963219040279b753219040277a75321904027597532190402affe432190402adfd432190402abed432190402a9eb432190402a7fa432190402a5ea432190402a3da432190402a1ba4321904027fd94321904027da94321904027b9843219040279b743219040277a7432190402759743219040273f643219040271e64321904026fd64321904026da643219040131fedba09040276 0x1432760b040470537640a04046e537620a04046c537420a04046a537610a0404af547210a0404ad466537210a0404ab437210a04047e432610b040431536410a0404a5546210a0404a342d536210a0404a1436210a04033afedba6904047ffecba6904046bfeda969040149b0010a8400caa0008aa40465477474dcba969040088e0008ce4009c00327100233800dc11c11b772ea1a4100dcbfb69da4100dc11b11a772e9da4100debfb65da4100de3b6e5da4100dd918f72e5da4100dd3f6a5da4100dcbb6a5da4100dc0bdf72a5da4100eebb6e1da4100ee10e772e1da4100edbb6a1da4100ed0bbf72a1da4100bbffb6e9241010d10c772e99241010bf72e5924100ffbf6a5924100ff3b6a5924100fe8b8f72a592410109f72dd924100ce3b65d924100cdb6a5d924100e83b61d924100dfb721d924100df36e1d924100deb6a1d924100de0cb7661d924100fe8fdf72e9524100fe0fd772e98e4100dcb6a1d8e4100fc772e14e4100ea7b6dd4e4100e9cfb772dd4e4100e97ea5d4e4100e8f6a5d4e4100a8ffb6e8a4100fa3fb2e8a4100f98f8f72e98a4100f8772e58a4100ec3f6a58a4100ebbb6a58a4100eef72dd8a4100bb36a5d8a4100cdb721d8a4100cd36e1d8a4100ccb6a1d8a4100cc0b97661d8a4100ec8ebf72e90a4100eb772e50a4100ca8afe61d90a4100ea772d50a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405e443b762a0405a6753a62b0405e0943a62b0405be743a62b040565178876a42b04057e753a42b0404f6874962b040169854962b040167853962b040576753962b0405b0164843962b0405ae743962b0405354ea876942b04013d853942b04056c753942b04013b839742a040137859642a040137839642a040135839542a040131859732a04012f859632a04012d859532a04012d839532a0404ff768532a040574543762b040536537642a040570432d61b0404f7876ba1b04056c432ba1b04052e753a61b040568432a61b0404ef122876a41b04053f964a41b04053d963a41b040524753a41b040539962a41b040537964a21b040535963a21b0404fc753a21b040531962a21b0400e7852961b0400e7832961b040530432961b0404b746c876941b0404f0753941b040468872941b0400bb852941b0400bb832941b0400ba829541a0400b8829531a0404e4532761b0404fe432761b0404e0537641a0404af532641b0404ad532621b04047f876ba0b0404f4432a60b0404ed961a40b0404eb964a10b0404e9962a10b0404ec432a10b0404f575a210a0404f374a210a0404f164a210a0404ef43a210a0404ed41a210a0404e0432960b040074829530a04006f859610a0404e506d859210a0404e3759210a0404e1549210a0404bf439210a0404bd429210a040474532760b0404ae 0x72ebb52c101bcea5bb52c101c832e7692c101bfb2df692c1019ee1db692c101bf5beb2eb652c101bedbe32eb592c101bdb2e7592c101bd32df592c1016b329f592c1009ff25f592c100a82a1f592c101af6a5b592c101bab2d7592c1009df257592c1009be617592c101b932f6a528101b8b2f69d281009bf2769d28101afb2f69928101af32f659281018e61dae92c1018de1dae52c10098e1eea528100985d6ea5281009aa16e9d281018bc98a1daa52c1019a35d790ec101ac153b70e8101ab5aab2eb50ec101aa32e750ec1008d725f50ec1008daa1f50ec1008c725b50ec1019c6a5b50ec1019fb2d750ec10089661750ec1018d31d750ec1018cadd750ec1018c29d750ec1018ba5d750ec1017f699750ec1017ee59750ec1018a1d76d0e81019b32f690e8101891d7290e810188a5d6d0ec1007ce16ea4e81007c57f9d6ea4e81007ea16e9ce81017e9d6e98e81017e1d6e90e81017d9d6e50e81017d1d6d90e81017ca5d698ec1016d47a21da90ec1017ba5d690ec1016f588e59690ec1017a9d6990e81016b558a1da50ec1006d6165d0e81006ce16590e8101789d6590e81018a589b2eb58ac1018932df58ac10188b2cf58ac1015fe1dae8ac1016e1d4ee8ac1017c9d0ee8ac1015e61dae4ac100695d6ea4a81006ba12e9ca81006b152e9ca81006aa0ee9ca81017990ee98a81) (cond (Nat.blt j 7) 0x10f185b962a054f59cc5f149d906810ba75280403a04e47305ee5cd0790fcb53805100b8532043fc8bd86a02e501a843fb2d6010fecb8804ec418988d7d4400feda4043fb6a2015af1803733a84a642a3bc06b45d4a586c11be754962b059911c802d509010fa00dd0dd8ea97b9c91b57443063e2654f81cb06d1aa17592c10f80f40ba85380402d50d012c8882d4c820132700dbd642b6394f33a56ff5e92600b85438047f5998f8803b59141469ed64219048fd9b82e14ca015251b01364bf1c600da8d9514266344ee3be3a00ba9748042ea5d6011ff1fb0b87438059a43a14f46b92ec2d0c9d906815200b87328044c007b5ecbfdab0407b3cbfedaa040679edfa98a040677ecfa98a040675cbea98a0406737a8cbda98a0407a6cbda97a0407a7cbafe6b0406a9da7fe6b0406b3a97fd6b0407a1cbaed6b04076dda9ed6b0406a1ca7ed6b0406abc97ed6b0406a9a97ed6b0406f3c87ed6b0406a5d97ea6b0406efd87ea6b0406ed87ecb6a0406eb87eda6a04076acb9da6b040768cb7da6b0406792f5c97da6b040677b97da6b0406e1c87da6b0406bfb87da6b04073ecb7d96b0406bbc87d96b0406b9b87d96b0406b787cb96a040736cb9da5b040734cb9d65b040732cbda95a0402bfc9db75a04072ecbda75a0402bbc9da75a04072acbd975a04072bcbafe4b0406f7a96fd4b040727 0x1d95e64b05c82cf654a81952a61b04042e42d0fedb88043fb6de01790ddd46373f0fed9880596620f16780600fcb848041815ad38c4e2e36a528129bcbf69886412acb8d943a0403b65141193c4aa0daa54e98ac126e369d6817230b95308049fcf97b69c864100fb8da95a043999b44b91c5586e36a5e81060c9c81aa0d956e01987d6e1750ec100b9756041ac2e54ca016eb1ae3590e8195a643a04036991c1eda6419053b41d88c819004f65ea975a64b0765f992c1b8d975a0403ed4225204a44360ab2a52396f45e6327da9e64b042ea50e0100fc0fbcfc4fd4fa83f2e62013fa0720750feda58043fb69e016260746225ec5304a84684606b657006d7674220fcb838043f2e160140f4b84b627d37f32f2bd00ba754042e9d52010fcb7580428018336e72b8cb7ed6b04150c420183b972a076a5c86413a60ba5308044ed64319041bd908543080483a50001d90c01246073da9742905ac403bc3be3e23b700ba852051dda954fd0bd3fcf9dfbdaf5994c8980ba7438042e5d0e0100a7541050c02e94ca01387fa97590e811fb0b96438041b82e5d4a010fb975804f008532406e7fb5a81da9741906a5fb52c167f5693aa5f50ec1ed64109042e5cca01327410a0403a53b07be6346ac7bc5a062a5f592c1a75d64b0402150d01008542405f18214c82016753cdb16c403aa4f83e4))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4f971765ca8177f00036991410660bb527640a041d9042010cb520807b6904241b5d972a065ca906c1012c04a82e45c5be1591dd06fc1a8cfc1ac28c6e53f1b8860064215045904a021cc820177836936f00a96410765f90ec171ab000b416c6f35e73ec1b41baed96419042b820672e92e76780b1012a42c85a9bc5794fa83a82942842adc67701e902c45a5bc14f1db1ae86c41f06dc188cdc18c1ecc9c5009543606e5750ec1b95ed4b058e4047f4774a400b9856042b0591bad6fddfcf9039018b17277756b51ac00fda65046c5e4ee061b402614c410c9532804d9cd94254c8201b9d975a043214ca010cb832805d9803b65d41359ac4a803b590c1202e990a012b213e0f307100fe645043c7b69d0641677fd641090769f90ec10e50ba732804007c1346bb17c4bf6a5eda6409041db69bf92c14240ea6713f222c0cb8208048011bc1e04c1add6acec02c05e07c01c18f50c369f992c1d75e64b055c8da75a05d4a986c1754a61b06e35d4a813a46ff011a01c44a5ac13f1cb05dfb65886412f60cb8438059e05bda00ed965052c56854acbc8bc0b88e90cc832e14e0107771cf9ce81801b0cbc4adb211a832e54e0111cd5cc5cbf6e150a41eda742904ad01f0289b42001509d86c10ee2feb95d64b040702e550e015655298ac13f83f472ded9721907b6984241fe642190616e5ca81 0x616e5928173a66c6660feb858053c93feb761904d7680fed8580763add281c5d843a040060a1b990060b04d47b5dd1ba8aedb9003b6e54100a76400418e46fc00ea64505bc5bac03ea514116e1ff34ad96ea4b05cfdccc8d0321d0e01306ec7730c5d973a04314c8201477174726874ba1b040060884ac78dda819307a67fe063ad680cdc4a25d6a52c1a97321907b6fea6c16b96e172bda6ea4b076e7a92c122487b943a04321cca0101fd86bc216901fd4192d0649dfac1ac0190c54100a642005c063ed4bccb216e98a8113d7e016f013bdc85cb43fb6ce010fedb580438c3883846b14943f018217251b40e473b5a72221fc7b70ad0e73a20ae0e63720ac7ef06c0c03650c816a60e8003c5fb43e86c9ce5695ed5c8c7e83954f43bae1f50ec138719a0f45280a05e0706961ee98a8167f32475eb432b20640c97528048b57004f0eb93cdedc8952a41b0400f41ac7330e80eb2402a5d5c157e7ae1f90a43790a5063e1ef36e1086416257e542a76d6fb1f20bd0ef3226b96b7b87d64b04021d09817a50c3b84a4c913b44f44c032e54a014a77b00ae0b300890365d4a011461d74a50ac2c1e8c7aa0138c18f17b57bf0ec1a472b5777a76f51ec0b71f252f0e000a9753044f130ea2210cb85280432d4ca01b5d973a065ce98ac1008732405077b1a5e990e8147d0a4ed96109065ca986c1) (cond (Nat.blt j 11) 0x4d063a169c2881b81e418a31ac2647eb7b5061fc025d90c100a764305794ccbfb659241130518f1ee1eb1cc12e50cd7ab2365d681da6e43b04186212287ba63a0616e98e81eda6219042840321cd010ba0bd00c8322052c01d40314c981060f8057b076186f81881b418771a02387e5063b9efc18732782766873aa59da46f5327e063ec3ed17af156ecca0c98b6336b942a060ed1e21ee58a81060d03982f8183c527631a052b11c82d616e58e810018e2061bd6577072789c927651b91ba00b975204187217b2337e0063a49cc032dd501349e0b7a900a764705ce01ac197e06189bd0192a7321a40667b8007642404183314398025904c1778062efb6e5064107207306e06906a327640a046f12ec1a9db802201e4071060c4687b963a05ab0aad1adbeb17658a81d96e43b0400619c5c08a1ebd5f41a4bda1ee90e816b006c1fb00186516e2267ad77f77100cb850055e819a16e90e812f26ad1ac1bc060b4006190500dca6305594186116a2227a9060f4a1c02990d8172c77a76c85ca63a05ccc1846d52a044f01a101589d248f4183e1671ff7a6060e9bd9300fa64004376963d7d0baa5fd92c147d17e014b4183f060ec5907f1e8c036e98c187ba64a0436990e01063d819667be00a6545054ed60cb9758048d5e9018ad060c9be8196223dc8da65a0500c8543805be91d617699281 0x4032e14815b94818bfb6dda41fed961907fb658a4126375ba64a0418b40db7528049b40064b42f818e81f12a9060c1fe81870061a0182c0e356f00fcb8407b6e48641435062a83064b5e0ae0e013d1767a077607c06937706a07a0ec732941b040061b018e41ed2a5060b061d095d6584281732961b05ec86a83a0ccd2e41f40064f17942dc18e11ea062f43802b002e5d5011e006a33b6e59241edb961907fb6e5a41edb962905b009761305fcdf9c187d4fc0611fd0c789ea4fe89ac4fc38b236a56811be1bc0018b54e84e61e227a06085b13d3f87a932c0be85b943a04021cc9810cb8508043d818745391807d6e42d07f02ac18b51be2767fd7e70678c18a7062c418fc4ca6c39c18732067ed7e16ed4f61f7083fc6e45944849a88b9d9448c890187b12a1250fd016986f49d5ff018b0778067801f06008743605e846e950a085ba64a043c825731250af0b30ae0018f61790f70f84bc0f9061dc05b4062c06e49c5fe1ac02c844a10ba6438053c1dec7c41d00066f018a0063d4c0d8062b86dc9bdfd818aa15f99abbfb69924147e0754ee0a800019084c1061bdd0018f15018aa1b326b7f806485fc818a64108c687b964a047bc2913a802dd0c417b0edb761907176dce815670a3016a42914062946b8999fb4032e1c411b8063ac23818e91eb07a0628019620fb079680063f818f2)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1feda61907fb698a410ad06e25d2e9868152ba61a045a43fd5981a421d042010648018f4261061c2506982c185cb72a05cae50681001936072064c88ec3e42064060f9a07601898192d0712e37fb064c48e8bd1a2e41272f2061e41a3f0648c4b0f903e5fcc18234726018691818f73d07ebc5d943a044d36dfa92c1ed94219044cc2a44d1cee50a81018841928064b08d4bb4187406c2be7f61273bf4c18647ee066c06c018ac2bf7403b6e4c1639752941b042f8eec1cc4bca8d0130776060d03f2e3aa5e81d8ea97a043e31761ce81124277732910b061d2e46c1feb91090405f8063fc192322c2e4061ac18cad5fb43f8ed8a060ec194ad818ab5aa791c818e70f9068c418f5063a40314c901c5da43a07b690864111df14876faa5e8176107a0ba73ba42a0449000638c18e7060d418fd2262be061857061f4186562b0a82750b5c5d872a04036e14811720ed0b1663003f02d03cdec805ee0689c187d063d592ab7e3063e4888af032dd0e0100b754104aa8ae01865065b8183f060c4182329bdd9e7fb6e52410f82bfb6d52414e843e064d01975062e5dbc9b418bf0c19af7e700fa64505ed90d5eb10842c0c0018f70ba0688418770bc37e2a172d0e81289a09d96cdfd805e6063b512a37bb2a40ba97380439818f01f92b1060f81967067f81874064d49c8da97a0418297fb 0x174197f2a8360063b419f6062c4197b40a8f69bad2c122e060d0182e12114036e5d0100edb7504c47d250dccc56fd4f419662f500975220541b6064bdb5b8019d0197a6ac066a1426b066fcb00da64304036591c1065d0a8418aa228060a03ec2e98ca0127b062bcce018bf0fb06a9419691e10784fa064ec3f45326410a07b650424147e499407e43e86d56b0193b0740f0105ed4d9197ba63a040065cc9f0cd018e1067a8196f1e617032873ba62a07b6dd92410ec0019bf2818a8065c09e4cc418be0679c1a7e06588196c0f00e20e50f64e9096c43a418780ea0eb63116d019a419be66f065bc9e0cc018b7069f419610ef0e40f51a1064b4196b06a8c2e990601006431107b698c6410be060e84d19f8197a188f418a4250063c0ab459c7fc1f91f42e4365d0e014a81f11ef2e12b41ff220c8db95a058ac193495ba64a048c47fc883235d4a815a3063f0010b0659c9c0ca018b5066f818af0658dd9d8c860bb07b53847012fc8db75a0569c5847a928f236e5e8118063b200372e4410658c9b0c9018b1066e818ab064fc187d061bc1d9d8d8b8a2ffb698e410b607616d533069d11ac197b064b168c1e8dec1acb9878cb12d95ba63a065ee992810db9528054a5d0681018c8193d2662fe06294193913307d2ef3200609c198c066881b419bb062ec187500cb5220589c19ffb698241) (cond (Nat.blt j 15) 0x1061f441f33a2732ba1b05cca902c107b1664f20ea22b066c5888016e873ba1b058ca902c11019b2285d149cc4281631a40b0405fc5a8066ac5f85f406b906c84196400ba6140402ea450106390e635942a10b0549d84281355cc321482011e50668c5e858c1821420632a10b0402a504415be061b56817d05d819a31750001d9054100a641304029905410c7643805feb1f6e5a81964ba1b0418b800a6103058a0c9d8428116f1ba016b1691fd418b54626220076414048a4262516716d1b80019ad0763208046b41838c5d963a0406a0066c82063a0ed41aba17b175066b8adcdbc18fc0689418f6066a8187217717617c0fd1a9061d17bc18b67e857f66f17e7ae1ab17f0639868068868406a7067f1a8819ad2b636e063d5afc19bb066a41a819c18e527e3debdb94506afd6901a6b5ee5ba1022314ec24187d3fe16816b0f70f81ed065ad8c03f42f82fc3b06cc0066c0036e9dc10662604b64e43fc061ec06a46a16a5067e5aa819a631eb0029d84c15ea2ea6e10699c1b419cad8db819a96bb066dc18c9e81981abd34036e5d8135c8802e5d4c118322b2fd2f0065c48f4823c23123a13f99042412332f601389390ab0187300ab418b6da7fe4b048bc183301a88197e57906ac019262fc212ed5dc6f41872061c0fcc8da56e90e81696f819350019ef6a01201a92f94b92fa019d9c063 (cond (Nat.blt j 16) 0x1974ba1b065ee90e810c9732804dd3e9904241641ba0b07b6fe9ac10db6438040067fcca0f801967073181aa3426064adcd52b8196d069d84cc4c819fb0818b752a1bd137368378067a400720da64180419fd3263be06594406a8509019297334ac067e5ff57c01a23065a41a6e144a81ab34f8ed7fa6b044ac3b5d4a0136437406794006e0be067e8c8ceec1962067d81aa2064d09f8193842106d06ad018ec53911fe9cc17b52a418c190194ebc8806d418b2edbfa4b047ca1f6d0e813b3064e806f1067cc1a81ab1062e54c89ec18e953606b067dcc80ee0193f72906894192f2e8101a07d019f17698e811f026d632a41b0418af060dc3d529098c98406ef067e1badbb819f42fd3b5064f01a0192e3fb278067c019c18e653306ab818b652f064b1c981a222e50620b80b20c1974069f019321bb32106c8819e66511169c19b80818b2062b928c7b9d36d7819ba186b006ed067ddbb9ba82dc2c419ef06606ab418b50cb9438041b200679019f22fb3b3064e8bfc1986e4192c3f9064a9c901a202e3276063914c54b4180f942ba1b0569019b5069e4192f594a036e59601962ba1b04247e1aa3a41f501ba019f26e56e9067a819ee2f73af064d82c82b0bec1886d419283f506106aa01926720067f0afc9c818e052d062c14a5c2c1a76064b13065b8193c0699418ea060c10bc02a504c1 0x17bb1201a6da94109046c0076e06b881a6f06cb41935224064ec19657ab42306c941aea0085322041b3f1bc068c0eec1a3c0e85328041af32f506bd41afb06d881b373e70610edb988051d51c51b45e564a13b6207fcedc88091fc2b11d4853fc18b4065b018b26a166d0b96328042a2d7698e81b7da63a043b6d4a01214ae586810b86b8001ba53e30b1065d151091461c86bd2c006e901b362d70edb758044fc1f018ac4d3e4f84197200431010421cc42011432dcca01b7da43a06dcf686c16b61001f73b26b1b74da1b07fb684241015915b12a018a3209672060b4e520530931a40b043b6dca0172b931a04046043a2260cb9728055eee5b692c100eda4507fb690241feda41904182406ab96d43b044b19a1ca58c6810cb752804214c420153b06d01ca01b3f066d41a2d068c4ce8fc8197f065e41aa80f50ef0a5434601ab5438462064f41925060c45958918899c8b4c1f07063a5906b9c580e9cde819fb18192313e0d96438055c50ed9fa6b047e900ed9758049365f6d0e8137d280068c07cc7d458c3b5bb4590310ec00068bdc883bc3a5206abd0f01fd0c81937060acd07642e0689c1a2b3343ec065cd7f19b05065e41aa213f761063fc4f87c94d87a458ce84dd019f5107d03b1bb036e5d601961ba0b04eb40068a0cc4fa41970060a17e59a4325d0e0173d063ec18f95681f2))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41eadd3586c100b9522050cc6986bc4fae5f592c152b941a072e7992c12ab0019af0692314aa01ef8d881b6e06cc41b41bab228069f109c1aa806ae9fd81b08c8598ca019f2065e8c00ba7520418395e25e65e8063fc491d4a906c16bb0abda63109076a4c4241113fc18a85a35ad0a72c3b69ca0100a97220407b20fecb780490ecb72805eec1e802e5c8815752819667f43019ea001b227a87ae67c069dc18489c19e7064c41aaf2fd065bc4ec990197b06694cdc1b6306c9918c1b6506ca81881ba01fd069c4ff01a7d42906fb81b3d0a306c06ba150c192171d5f44660908cfa0ff863f57b901e9deb489819e6064817cd195b06c06d5d615ee108407b17ac06d8c1b287f3067950a90ac500da9750418305a33f7fed430905ed50f43b2e62013e301eb5e8909c19e106cddef42ea5ca01729641a05fadf9c19e1210ac3064f55e95f87ecfda7a04000fd64507b2bf52c1ec7fd6b056943b1d4a0101e9002ea5c0100cb974041b3406be5f9019b6cbeda7a072faa5e813f701dd07cc19b3065c41b3906ee81b43b2dd6011023f77e452d431063805d42c807727751f1066c449418eb1461d6f90d17430218da97319051b41e4006ba9dc1dcc7bc19af12322c0658c196d06cd401d8c80118fcc18e8fda64190769904241fed6419056e10b8f9d0a83fb262013e146707001da818e5 0x727b5d681a95d43b04ed4006e88182806cbc1d81c6747c06bf46d01d56a16912a41a2977e63e06b7e4064d41c65123060e51d430e800b752205d4b6693940060981ba006cb41d01c6547a06bec6c81cd29c1a270697e2060dd1cd6a81c3d070fc1ab700d654505594fd53ed67f106c067f01c687af43b77b062902fc1bfd27a06bb9012d24dc43069913ccc66197da43a055b800608c036a50c1a95d64b0490ba9528072fb65681952d61b0407fdb5da43a06d7650e81edaf64b07b67d92c1068e32fb65e81475972d61b041dc006dc018217f606bf47067b419ef477067dd97b2462070e41923064070d51a81aeb1a20630075320049732960b04ed48c2a5f992c1470068b81a32ea7f64b05fef2fa9d68120cf407f606da9fedfc01af7781c2f46406b945f1d471067c537ac43c572063f41c2d4e606ee43ac2b18d18f124ae360415c0806086e729d68143c4693fa46c974a61b05cca986c13fa0eda958054add068152d7f40ab337b5da73a0407ef06d8dfd0c7a5435070b1dcc3902941af01230cb93280402e5d041329610a04ca5d068131d06982c1b94d61b04ca504281001b3b7e17e706ba0f070810d41ab616d382f14f518819e27375f70a5b7d643a041f2e7590e8106ea18ac1c227693f500a760305de92d003fb5941063a85807c49e0290ca44d6d7590e8100b953707fb584241) (cond (Nat.blt j 20) 0x116406dc01ca8071854913a848c2dda07098af87d48d4b988b01beb06cc82d81c7e06980183557f5754a9da63219042bc649e89da88f51f84a01b0ed01996a81aa7536460061c48e5a902e5482015ad4b9752a60b040061a01870061941b6c072901c7e06bd065204e60b3241c221f1581be70b22e2069a15ed5c7fb2dda414a45e4068ec1830060803e82ad2c12c4036584c135cf418747650c1aa20ee4e100da7430574e7588c1806365a3ee00186713c0fd068232501e40060f418604fd13b06d9c1a2f008543605a9c1a327ab621066803b6e160152a066941ab1001863060f418684fa1380f9071d81aec06d912f82aca2ba27f068d01829121136069c1ea52a52a85889c4186e56d00db7430500c28c2908a8e887fc50c95428040060f403b69941535069e03bc186c4fb00183b00da61304d3f83ae769d6810ecda7f64b053dc0060e81bae060dc1b3b0a2071cc7802856c12d44bc3c01a35060b14a81941ddea83a81a2b06081fc002e90c8166907a4a02670edb438043d84adcb0186300db741041e47147fc83773bd3b7001836060cc1baa060ec183006cdd4992c4185ff01ddca81a27068c41cdfb11f01c737ba060a0398193d071b5e981f81c6f4a406c946f01f44ac3b01c6906afd6c0916a06806ab9d743a06e7690e81ed7f64b054069b02e12ae9d3586c14b11fa752d61b04c 0x41b98e869c806f3cb80b858d8dd01aa9071945c0c073ac1a29b7d964a0447e54e17e306a881afe43b3ef4ab3b10b3081aea0b227d0617ad01bda9f64b04456b0c007394ba09e8f06b9c1afb6419b93ec56a3ae0fec8580723b65e810018a206a818841aa2069d019cbfcdb819b27a70018aa06290717f16006eac1ce3072f41b335254f80f206de41808c01a790f12b86200ee2b962e3f0181a7b061c0306fd81aa557adb9610905fe43a9ef5ae52e459c5f03ac453206b88de42a98845ac2a058c3b89e85a93f80072ec1b3106ea41a772b62b762c3ee17d2e416617bb7da64a04206b802a11d1e8c9d82985840062813f41ab153e52f003b42c0bf00093c9506dcc0061f018a8061f41cb606de81ba4481beb061dc4a05069d1b9c1c64067d9894ca480a673b06db01a262424bd063a94d94f4197667b67d52253b5214f506dc9da4006ff82dd90e012c18f6cbed98a040062901879061e01ba0681a6e4e538187312400da745041be6072c41b2706dd4b0a100d9745041a624adda9421905cd01b65067fc02618841181a70ed6f64b0403f590416bd4b300fed43057901bf453c0cb8628040061c13b65d7592c152d00186e2ae0767a800da9410528c016706dcc1aab53806b941bee5782eb23e070d41ca976e6b67a40699c1a633fc5e8073335b8da43a04e00186a0728c1af918025d5041)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1932a41b0489c206cd58881b7b0612f21e706f955cc0067a01c7e0e17258a817bc6e00018eb063cc18ed072d01a3a22c06bd16ac5b46a51e019e6473072d8193037d073d01be206ed8bbc1ba61e66e91bc72b951a04a58600965200446271241e2b93d41b047894a4c428122f001a3506bbdbd97c9ad0e806e1fc06d850018e7068d01aee6f50e842d951a40b057c1ac81ba137e19d6e4c6817ed1b3526310a040214a5042810b965280509c19260018be06381d51ca81ca90648c1ca746b06f9c1c2e070b10068e4db01aa7181b331cbf8ea4dc18c01e419b96e26b40b80ba652805eb43801bb4529631a0698f506c11d4990428143306dd4192d355e805a506262d6b3066d000639418ba5ce724064855f1406bfc1cf306edc1ca1065778070a0d999881a33062d01c260728c18fd746d41be124192f5bac8edb7a054c8eda7a055e10bd5c51c3fb504241066c00369cd41a32d41b059ff21f50ec16b06b40ba3208055c45814ac1ba877f0018b200da945041a7806ff41bf706cf04067f98847c019aa6a50cf886e4d814a41a95bdd658ca810018af56f2f606480bac03746683bf56e0018aa062b41ce606cf1006ed0a06e06a88b84b881a7c06f1a8073b01a2a06aa81aa806a918ed8dc9071981c0dd45c4d0c67e74e3095e540ac0b50018a9062b01bb3073941b3b241b41aa106a9c1a7b 0x16fd069b81a680eca95804026190415a83b70086436041ae1341caa199881a6d328062881b75241b670699c19225ec5b72e16dd0e815bf0ecb85804afeca61904196e06e921f2992815f1001a6622c2ce070e01cb300db8620432e18e01071897ef6a4c864106cfc1a3f063e82dd842015e3069c2d72a4e8106df56dbb3f6a28101981b89ec03b2d0e01001d6106edc1c2f6e876006bd40064b478c03fb6d0143d0feb988040064a87fc7801d3d06ed41c2b0a107876e073b41ceb06bc41941b635f03a306ddd8e003b6e1010e606dc0ddc5114907dd9cf2e7b52c167a1f53eb63e276401ae5072cc1b73965da4b0461c9280063f819261fb1bc07d0709c1d1da81ce706bb41ce906106cfcdfd7b01b736340e337400db94305d952a819f84a5241cf900b965505d81c881ab106b8c1ae10c7632804adb9fa4b058e01cad06db7b3f6e281ed9fa4b071fb65a810fec758040063f47c86cc1d3006fd01d01bfe06b761072f81ae407381806cd8dd978c1b6a62b0ba36b1ded41be662773d07a0cf801a640608c22697371805683ec6203ae5797fe06faceb40063ec1c81bfc06973f072f01ae21f0072f9606cd0dd17841b686290b83691b106ae81abccb9ea4b0479c32e596010018f8063c96c019eb1ed1ae074ac1bef06fe41cb906afcd9b6e5086417af06f801cba064d0e85bfc1a3e2307fd) (cond (Nat.blt j 24) 0x57b07981d2d071b41d610ca64380419b23237e3622635066b939c1bb85f1ecafd6b057c54b00065ec1978065d41c7c6f106dc09c01bc1c87cc02ea518106b8c1ae1074dc19a57be066fc19b9061e819bb06ed43997b87061072a419af070858d4622a5fe101b33c96ed4b06d7258a8107194dd17d98c019e30019715e976762f00b532404dc81c63007d01b2c73f0bc06506f80026906806b071d509819f17625f906cac7cc0065cc197826806706a1eb065f81c741fb1e3074986f1e95e8d09dbac1d3006da1ec5ee46ec19b8066c90941bae7611f206ca80065c8197726706606900fecb004c7ad1e9065f01c7206ea98dc5c89848fc03b2e0815c1b6100feb84041bb466f087dc6e1dfd08de8deb5ed5ea41abc1b73e807800196e63406f841cea263062065541ba7065c479819796360fd674066d56f06d8cec4c01c3d7ac47a6ae1fd0ecb52805b8d4ae9068100196b071d062607c18878c1976071b0036e90c10eda43805dac2cc4c5de4196c0ecb328058b9a5a16f406eedae18c01b3507390cadd06815ae66d17433300193d0659c1966065808eda746f81c6706cbc2ea10e01075d8186106c9802950c8100da54504036a11416b067a52c555edac8357200b9432042ad306de83c0cb46a5bc400658019372355171b8071841b29075cc1c37075ac1b27061d002a55141074801cfe (cond (Nat.blt j 25) 0x402590c0100ba430057b5cb82981d5cf81af773406efc18fa065e99b58bc19e907a07b0019ad066c0aa029c2a818c1b9fac1cb4077901de65e30690620613098d8e18dc1ce2067a01d62070e99a05b827f706ea1cdd9898f998c1ca0065e44b80066c81de5072a44dc186a071ec1b352a70a60a922a066f41cb306c9420688548d8c19b09901c7f62671b06dada0019b106c901de4072a04d81869071e81b342a60a50a8229066f01cb221894252262f263071f9b681b6a640066a819fb067dd9a002dd890100b7634042dd8ca01071b02dcc820133c23e3a8063981c79b5c872a040076f41ca112f061881cab23606cd5992d721ce8123a6390019a7072a46074dc1bf563d072dc58c1b7766111fb01afb067a42663662067ec19f707806fcc0067b019e806f89387ca43a041bf10766687706ee06cf4006de81b76c87d64b05c903d81bef0740019a3065f419a8076d81c7a128060ec1c6c06c985072fc9e01dc1e87ec19ae070b01ca4073f419b806ad01a818e94665ea5fe5f11eb071c81d66117dc363b7e906de01b74065a71d7592c10f40fd6212235fa1fe017e13ac1b760019a0065e81ca1076e4c989d41d01dc7e019ab0639979c698bc83ec1bab06dd58a44638066c57c01bbb5f5154c00065fc19a4065e49d01cc1d87dc19aa072801db800ba74605bd01ae906dcc46335f9 0x4506c893a41b302af06bf81c2a5ef5b306cb93ac3214c2017b446c06f9590a842c13b2066cea5d08641001d69067ac19fa067bce064e41ba86ad06cc1aec1c62063ac1bfc071a01d7106c98196106de81ba662d063941c2e06ca1cd432d50e019853219056d41e2e064f41b68063941b7c37006e898f939c1bea4e56335ad070901af83bf2b116db5da64a050803b6d4e01437620a054ee58a81065940141ab700606af80141df0004077c400c1de20065323040077ec1ce9071c4af42f02fc22707a20c1baf0019e70759c346b11ab41c3a0758caf02ec2f82b81c20067a88fc19f2077e81c70073a1abc5d81af86ed63522f064b4ecced06a41cb65f262e1f44f36332765a27617271f707b0019e608aec2e82f48f819f10739dfe11e9cf8182c06eec006794ae82e42f026ab0ac06ff88f419f0073981da8076988b50f81bac17443326d73306cb91e41ba62b347d7ff060852a03b8007394206eac4076940066f4ae02dc2e8900fecb4041ce35f212c06e8db0700019e02b60b50b8073881dfa077d01c6a077c81ba8063d41ba62802590c81439641a05de41df606fa8a26706694019040c17386390b74108041f85e04cf6a1d064106eac28d9d419f10019b5066e8ac02bc2c81cbc077b01ac1d8900a94310402a50cc1063b41b7e0095432041da100ba93405f841d78077b803659001)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x10c1db2422eda642904fd0fd53c41d3c064e50fcff1fec1ab00648d09c1bae0656ff0705bc068a40076e81e41fc1a53f04e81c770728c1ce1077d5dc81def39aa01b3d06d8c321d020100c8744076dfa9ac1066fc1bbc062c5b062d41933008543007176dd2815330c8430806152e8ac185db74a0590e842c100c5424070f614a81071881d26852ba1b040068e41801c9c068cc1c6a765077881cb4c3da62a041de712c069acc62e5382840689019fa005310404029884c106ebcf074a41bbf064a01bab7ea069fc19fe06df5ea943e75ab065b9bb80068d9c06e67a07791e005310004c853a42b043214420106eac1af185ba41a0419397e5066cd6880067f01bb5367067a81c37066980068bd655206807181cec1db8078a94841d0c420152e076f44881a6100db9800588c1ca8063bd2a9cc47ea643190590e886c1db9ea6b05c981ba3201878853ba2b061d2e8ac1073c510679019ea481c2f33f1c18ba32400d0688ca063a4186b061b432590e013d3d819f2067a372588641062cc18b1073f019e1ea6421904e720070af0f65ca81972ba1b040181ae80074c1d8c4201006073dc0141cf8004073e400c1cfa0020798c0067bc1d79075b419f3067f92067e41e34064f4706eb01baa06594196346437606cf9ac58c41b7e06db81b2006cd018e9063ac1c326bf06cb01c665bb063bc1c20 0x43c15b019802e14dc100ba75605bcd706ae0cf50c9436b373441b6006bc9e941eb4075e8193753a642a07fb588641065959b7fb590a41063e81d2f060a01d6983cb72a054ee90a81feda21907fb690a41101934061a9bb81a72437610a06dcb586c12ed001aa506ac02c4391d8dbc52e402a5d1c1b74da2b041d7c0659e50a986c1b97da4b054ee50a815767fe002982b00298c54153ba61a054b4ddc00a806ca41a72074e60ee98a8100a6217040069f01a7f077cc2982e02c81aa4078b832dd5201079954cdadc1cf3076841cf9072bc5c9cf0cb81ab16ac072072d59d1756d523065c100789d0f95bd3a81bbb06cd41d67065b94a5ae42ac192067a00b8547058ddda4906e906068fc3254c201099a81b75075bdaf9985b88006a83257992c1632095430805afc1a3d001f81eda981caf764edb7219059d91a418ef063c41d66075a0193b669665c3d952a0599800ae0784ec5a553ba62a07f990c6410758832d4c201db5e64b041a2fc3db52a058f50fc0075e01e360d4ed38d58432150201064f81a3806fcc0069b81b8299ac909c3076853a62b053d81af7001a6c076fc2901a6507106e076d53c0193d6b0068dc1a2d06fc13d98a8193b063f54f5c8c18274bf854a62b041b7173407585d0a986c15b56370649c19d9d40069a01a42841ac1a62077dc4f01a7b718f81c790738c1aa5) (cond (Nat.blt j 29) 0x41a7b4f23e33eb060c41ac1da2075004ac1b2412a0ee06b982981b27b8cb75a041eb2075e073b93e108182d4ef2e5067f5af41da0073070e81e01ae1364004a44ec1afc128066d1ee83b01ae406c94032e5c015f10d3b59b419fb2daec03720d0100494182d0608c3b6e0e01180136120123066bc1abf070881aed536067cf0f6dca814bc06ae9cae98681075e1ba0032e0c810608a0ee58a810dff43e17a400fe13107a841e81ea72c1d3b5ad0a706206ffd3901820060901d7583c972a04906ff01b7e06cc81965062ac1de0067a48643d8385c974a04fd5cd81aba003ec1b7c06fe92ee5d2e8ac10779d2fa642190590ae86c1c7db64a04fd8012406fd41c6f4275f7426003d41aef123128079e01c594bb7fb075b16901f9a06fd81bc1f24079f8032dd481074c432dd42013a33ab7f7413ec99cf0c7d460778819bf0628c18a1cb94219041c330669019f2076d404b77f507c81fbee5b68ac15ba701a7600a921104006eac3563076c41f2f064d98e41c610699819f00b964080400fc0ec4f40b162dcf68ac17432dcc201076de0f1d0a810074302041c6bc7d964a05cb258b686c10a43a6003e019710f15af7e3003943903c43dc1e677ea074ece6f9720db7431906172dd2816fc06aa81aa007186dcb686c10ec3a100a9103041a30743910b043ac32e5d2017bc001abc078ac1ab70bd 0x10ec07cc0fc41c80314c081068e0192a00dc535041cecfdc76290419b400fdc52041b2f06fb803fb15810fe540804017b168070c4507bac3901ef106cb81b240739c1afc114bc186a061b81dbf0b206cfa9721904243d6316683ff0630a706add09c006d80186a13f3f607194017816507acc1b210e1081b6274f9c19e16f9076f01982bc2fc1c66060bc1b2f4bc3fd06bf42d0e80007af85dc1b3816516407b9c381c07bb41c97ccf983841e63075dcff01ea44960789419f0067b81a2e7f643216b06ea41c7906dac036a5cc13b306a95fe4819de822fe060dc19cb001b6116206cd81b630aa3eb2e7067ea9d358ac17a1063dddec2bcdf02c29cb586c152c0aa066d01e292019fec8ed95a04ccccd8cd00077ec1df966fa97d62b0418270a5004f45bc1b3013c067a1fb81b637f206e841a283ac067a8210c4201077f01e7b072c8480036988c1072b4288bd4182e060b03fb20e01075a1a77fa98864169dbf2e7a9ac16210d0c13ddeda64219041e230369d0c64106bc818ea76e001b2707cb01d30072c01bb807dc81df60ba6108041be1065e81f617e4072941901ab8004b81eab12c06cac2b41eba0ae07bc9f5e006cbb0f69ca81182e53067e8025d88c100a7621041cad065d81bb306bc81ca106ebc29032d50201068c4ef552e58e8170012b07ab829c1af106b9c1caa06afc207c916)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x15b70bd6a30789c1de97a2062a9daf0f61ca811401d508411a36aac5d874a043150c20106db06e4806bf81daf001e7e074c3176592810e600c5422043150820100c742604019080c1078fc1af8872ba1b041da8001db9060f81ee80740748d6ec1ded079a4c841c3d001eff1b806de41ba0077068c41a2f069bc1837060b42e14c6017606700619018627ac06fa41876060f32fb6a28106b950b0182a001efc06dd86d46882c10903fc1f2b0fe4c4076d41ee2070074068b81a2c069b018341a566e06f9cfc81938068a81a6e079cc1b769d086415ef068e41b37061adfcbb5908241001b7a1a01b217a06de5ef831a2166171068a44b85a01cf2070801c2485ba61a041aa242e62a0ae005f86c01eeb06ddc6ac1f2606d8c1b39161073f01a67669341a290689c1a2500c8534041e6d0c831080420699d7e819295ee06ec01dd0ac9f4a001b74064c01b77073f59a0542a25583b6bf5ac1069b7f590864176f181d518a0ee906810639c0071d41b6007f5e407e07ad11d4183085db64a043b614e01001b6706db45cc1825423070094e5ae4495ea439c1a2b001870061d98f001a406cdc1efa069c41a7913c072c81ce463f063fc4b41a3d079881cf4001b641a31700ec07bccd778081b3606cb09073bc18225a106c9019fc0779c1ec1ae00ba4284300b000c7c1dfa07bf81ee107be01f01dac 0x106fc01efc0789067e1079981fa207d9c1c7e07ad018f1676069b41823070c81abd1a500cb765041d65853b62b041f7806ff83f214e0117a627001bec1ed448807a81c2e06ae418ed07880ea41ebe061ec1aab065b41c7a07ac19c81a697ff06adc1dfe073e1ae418616337a107ad9f8c18b316c7b506e95edded05c9ee4006f807fcf06f99006fac7b01f7d07d881c7907abc18ec671069a1ff81ab60ba750804e9cd069dc187d070b01ab70064217041cf506c06f9d7f56c04c91cddf9f84192647a07fec1a2e064f81e610e707a8e0edd0a8183c952a05cb9ff81bed83cb92a04407ae05e41827065f4196f060842150820183c942a044cc1b71420180069b0025508417fdb94d62b053c01b6c439610a06e4b586c13fb003071b01ea2062fc1fb8074f1ec81df000207bd800c900206eec488006ee87a86d81bb51ee1b51bc07da01f663fe068941a2b068dc1a3f074b81c60071d0680a06cbc1ae106afc19e5065a41e7e079f01e620953108052a19981b34071ac1c610764308041de4070e91a76e54ca410cb9548041b3f07981d52e8ec15ec7eb1a6007906c87a01ba506eb84c90ddfa038999038c1df2519c41dee441fae07eb1006f99ef41ee2061d41dfc7710cb8548057f81a68072bc1b3800a94210402a484c1071ac1d250658019fa069f81e75074b58dc1de1062e818b807b369) (cond (Nat.blt j 33) 0x53bc5101eff3049c4992841806d000a9061e400a80659000a7066dc00a606a98023f06a9c023eb3c972a04023cb3c852a04023c06ac8023b073009b41ae4009b01ae5009ac1aec009a81aed008d81aee009a01b21001e01c75001dc1ce0001c2b0739c0264dc85329040262073d8006ff81d29001c41d38001c234b6001c2547d001bfe062f00070a0183b001c23062c000709818670089c3b0007dfc025d89c1001f7d0f5001c2106622206fd88d41fb307de01caf06406ab818b4391c81ce9060d01aec6ee0e0060a81f212f00708c1ee50718c1aee641fab070c4606b80187607ff41ebf060e453b3060d85a92af20f58ac13f50e90ba95380438a54f58ac1001bf81fe4700c1c23060d001fe06fc48c01bfc22c06106fdc7f41fae07dcc1caa7c1aa9062bc946d07390182f06b9c182507bf0bac1aab0e307b801fa6070b01b8183a0c594183146f0ecb838041c21060c8183d060cc3a000607c1bef22e06fe81fac07dc5d06a9c18ad1d1ac1ce2060b41d267bc07b981ca806b942e950e01060881aa8a54d62b0721358ac1c8eda5a043b210e010191f622822406fd01f7e070901fa607dad706a8debc2ec1c3606b841ca207ae018f5074801f20078a0ec59e81a710609c1abf281e6a07881f9457a90890667b67b407b8018350699c385fb80dc8542907217592c107b8c18a0015224 (cond (Nat.blt j 34) 0x43072ac192f06707da41fbc0690be0680641670730729c18ed07ac449419640819382fb07b84cfc03030bd063072062c9707024196b700441ee733b07fc16001eac064e50d41ee6581fef00f07ee818331c1df90a0dc191bb01df7077d4181f06f071060d018f4341ca3076b4196a4e8071fc1ca7070c01ead064d83e01eeb079f419660ecb53806d729d28106d8018370648818fb85ca74a041f3c0ec8538041b7e5c3fb2ce01064bccf4193b063e83f00241f63081f35077bd906be8182e063f81ca106cf01ee500807d801d2e07d88187907dc10a01f7806f077c01d280607c1d24074801d22073e8fac1ee407ae01a01eb6070e4fb01d6e33b1018ef074c001c1f29070b055c2c81fe607f90af01ebd07b8c1def7c1f79064c01c2a060074841878073e47f41eb50ee06333a063b840074213041f6007cf81d2e074b02d50c2013e8070d80101c290b853080530ae07f881eb9064b01f252b8541f39007642604fa81a23001ffb07fcc1fe0071e571d60ac481841c75079fc1d818724ba07da4ce02068801af207cec4d43a9ae1507e9818bb1b30f318ba418e9001ffa07efd70ab441801d52e5b06106ccc1af706407fc81c78008754104311e06b071b4187f07c944d0021d0901062a018a4001c8186e07d941941f6d1632c1ff707ef140a839d4b661e06cc018a033407ca53481f5a1ae 0x10020c94ce9400d306700310f0658000cb5c40e500358b22000306d06588010284010f06df8010a072e800c9073dc00c1f24005065c00101cbe00307edc0141faa005063061a0010290010284014600406f00306f0020a40160a10e707fec1ef2065941fe7062b418bc078881fa407c37306f6ba51be50901a3d01b0c2881f6506c06b07b061819072cc196407bdc18ac073a45881b6e07e8c1c36064c0dcbfb590241072907ac1a250633fe4404ca24306a079065d018b9065802077401972063009281f6e081a41e01ce606d06c063c84a81cac07ad8c80400520907db41e7d077f42dd882016f306cc41a373fe0151870a2945072b4193107ef81981941d530738c1966070d01a8193ada64209041ee23600041428a3))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
