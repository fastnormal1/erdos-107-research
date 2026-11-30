import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,false),(873,false)],[(565,false)],[(1385,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f42cc84201004ec24c84201004e420c84201004dc1cc84201004d418c84201004cc10c84201004d003fb7101004b803f72c41004b003b72c4100500edba504012b12800dcba504012912600dcba304012400dcb8704012200dcb8504020036a608100600ca9820401002ea61010000000fc100ba9820400f700dcb770400f500dcb630400ac00fa9650400aa00ea9650400a800da9650400a600da96304006a00ba7650401002e1d94100000003c15c0261d9410039c032e94c101f00fa9550407403aa554101b00da9550406402ea544100900d98510401d500a9851040180361d44100400b875104000000af04000007c1009875504038036995410028003659541001f802e59541001f002e594c1001e802e59441001e1d00a9655040084001d5a00a96530407c029d948101d07100976520406c1bc025d940101200a96470404002a59141001a4025951410019c025950c101100765460403c01d9510100d00765340402c01d94c8100000027c100a962504068025949c10040076526040000002f0401d9490100c00d5325040280294c8c10080095325040180150c9c1004005432204000000cf040150c80101500cba1304010025944c100000037c10096503040300288408100a00a2100040200148408100600521000401000c840810000001fc1000006f040000005f04000013c1 0x1008f7f54c8641008efb54c8641008e7e94c8641008dfa94c8641008d7694c8641008cc78ea54c8641008c46ce614c8641004f7fb6e82410098c98372e94241006fbb6994241008c3b6594241008f48eb72e90241006d7ea550241008a87bea5950241007b76a58c241008d72e94c241006b7ea54c241006afaa54c241008bc8b372e88241007f878ea5948241007d7f94c8241007cc68ea54c82410089c89372e84241003ef72944241005f7ea544241005efaa544241005e76a544241007b86cea5944241006c6a5904241005cea54c4241007e03fb72201007d83b726201003e03faa6201003d83f6a6201003d03b6a6201003c83b2a6201003c03aea6201007a83fb71e01007a03b721e01007983fb71201007903b721201003982ea61201007803fb70e01006f83b720e01003802ea60e01006e83b71ce01005d031d94e01005c82dd94e01005c01d950e01002d82ea60a01005b01d950a01005a81d94c601005a01d950201005981d94c201005901d948201005881d944201006842e884201005fc2e484201005f432084201005ec2e084201005e431c84201005dc2dc84201005d421c84201005cc1d884201005c421484201005bc1d484201005b419484201005ac31084201005a42d0842010059c2508420100594210842010058c1d0842010058415084201004fc30c84201) (cond (Nat.blt j 3) 0x400c6b800c6d4008a800370335275dca96590401c6cc0186f00147840107a800c9ec0089f0036832d377cba965904026dfedba49040373370dcba54904036edcb954904036cdcb65490402eafea65490402e8eda654904033aed96549040338db965490403362fbfa965490403342f9ea965490403322f7da965490402f5fa964390402f3ea964390402f1da9643904060cdb72dd8a41009bf6e1d8a4100ccb72e54a4100a836e1d4a4100c8bb6594a4100c8372594a4100bfb6e594a4100bf0b87ea594a4100be8affaa594a4100be0af76a594a4100bd8aeea5950a4100716d00616e0051750041780032b00022b100b9cbb8acea594ca41009a661d0ca4100abea590ca41009c6a550ca41009866150ca41007affb6e864100bc4bbb72e9464100bb372e54641009abfa994641009a3f69946410099bb699464100ae3b659464100adb7259464100ad36e59464100ac89dfea59464100ac09d7aa59464100ab89cf6a59464100aecae372e9064100aa89bea595064100adcad372e8c641009afea58c641009a76a58c6410099ea590c64100abcab372e8864100aab72e4864100987ea588641008ffaa588641008f76a588641007ffea548641007f7aa548641007ef6a548641009c08d6a5948641008cea5908641007d6a55086410079e61cc8641008b6a58c8641008fff94c8641 0x10128a597686c1011e54cb686c1012b52ab2eb546c100fe21d6e86c1011ea596e86c10069e54ee86c1011bd4cae86c1010e6592946c1010de58e946c1010d658a946c100fde54a946c1011b10c6596906c1010be58a906c100fc654a906c1010fd4ca906c1011910a65968c6c10109e58a8c6c101181096596886c10108e58e886c100ee61ce546c1003ba10e546c100ed61ca546c100df218a546c1003a210a546c10039e0ca546c100dda18e506c100eae1ca506c1003860ca506c1003820a5cc681002fa0a58c68100fc90dd9468100fc109d9468100fb8c9d94681004c0ea654e902c100e9e546902c1004b0e9654e882c100fe8efe596842c1004a0e8654e842c100498dae14e842c100df654a842c100fad4ca842c100de6546842c100fecece5a884281002860ca442c100d9e1e50c28100d961e50828100d8e1e4c828100fc4d861e48428100fbc3c94e48428100fb50e48428100fac3b94e08428100ea0c9d9428100e98c5d9428100ec4c950428100f8d0d4842810038bfb6dda4100ae7fb6e964100efffb2e964100d83b6e5d64100cf8ee372e5d64100c9bb6e1d64100c90ed372e1d64100ccbfb6996410022e600cbcec8ebf72e9964100e87fb65964100dfffae5964100df7b6e5964100dece9f72e5964100de4cfbfaa5964100ddccf3f6a5964100dd4cebb6a59641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015fea5bd52c1015f6a5b952c10178b2e7692c1017832db692c1016fb2d7692c1016c2597692c1016eb2df652c1008eb25f652c1016e56db2eb552c1016d32e7552c1016cb2e3552c1016c32df552c10159ea5b552c1016b32f6d9281008be1f2a52810138e1dae92c1013da1d6e92c1015e2596e92c1008be1eea5281007ca5ee99281007c21ee99281015c14d6596a52c1015f55eb2eb54ec1015e32e754ec1015db2df54ec1014b6a5b54ec1007ea61354ec1009dee3594e81009d71f594e81007e5d2ea4e81006f25ee98e81006ea1ee98e81006e252e98e81006da12e98e81006d1d2e98e810099e12d94e81013de59294ec1012b61d254ec1011d219254ec1012a61e590e810129e1e550e81008edd2194e81014cb2e768ac1006cb25368ac1014bb2e754ac1014b32d354ac1014ab2cf54ac1006c660f54ac1011861dae8ac1011d21d6e8ac1013da596e8ac1010ee1dae4ac1011ba1d6e4ac1013a614ee4ac1005b21ee98a81005aa12e98a81005a20ee98a81012b658e90ac1012fd1be54e90ac1011861d258ac1010fe1ce58ac1005d210e58ac1010ee1d254ac1010e61ce54ac1005ba10e54ac1010d61ce50ac100ff218e50ac1005a60e5d0a81010be1e590a81005960e590a810058a125cca81010a61e58ca81004fa1258ca81010961e50ca81004ea1250ca81011c10dd94a81 0x100ddd6f43fb2de010fecb8804ed4cddb5794313e73ad36a46756953b00feda4043fb6a2016a34ed4f90e9148856cd1eea1f54ec11720ba87280402dcc9012a257000dbc2e1cca010ba873804ad56c48cfb550ca410b8743806a1f552c101b87b2ff6ac101aff2ffb6a8101aeb72fea6c101783b7ea6281016fbb3ea6281016f36faa6281016eb2faa6281016e1ac32f6a628101abb2f6a5e8100eb7b1ff5ac1018bb25fb5ac100eab6dfa9ac10178721fa9ac1016fee1fa9ac100e8f1fb6da81016ee1fb6da81016e61fb2da81016de1fb69a8100def1fb65a81016ce1fb65a8100ddf1fb61a8100dd99d32df69ac1017d8bd325f69ac1017d2e5f69ac1016a721f69ac10169ee1f69ac100db19ab2df65ac10168f21f65ac101686e1f65ac100d971f6e5a81015f61f6e5a8100d871f6e1a81015e61f2e5a81014df6ebf96c1016ab21ff96c1016e369bf96c1018ab65bf96c100adfb2bf56c1016cba9bf56c1018917a6a5bf56c10188b65be96c101881796a5be96c1018b72ebb56c1015e321fb56c10169b69bb56c101690a9f29bb56c1017db25bb56c1017d16e6a5bb56c1015fb69ba96c1017c365ba96c1017eb2e7696c1015a321f696c10159ae1f696c1017d32db696c1017989d325b696c101792e5b696c1014fb21f656c1014f2e1f656c1016f968ea5b596c1014e21f2e5681) (cond (Nat.blt j 7) 0x1547432a05cac0481a03fb6da01b64da3b0759394ec10cb6428072ffb5a81011dd48c014c84414f87326222f8932a51b0650a946c1b7d962a04dfedf650a8153442ad94e53b0578caeff9508641432650b0765b952c1234011b8ef0cf57a43fb6e2015c2b8fa59a9b0ba57c0fedb78055d569c3f45cc1b6e1f54ec152a420130eda530907b69442410c8732804021cc9015b44f25f007100e54350769b94ec15419369b952c10ba6438041c01a65d294ec132d24036e5c411f400ed97504a8f5d394ec15f80cb842804caee1354ec1b8d742a04210c42015be3723220160b9742804a326c4d972a057ac03bf0687cdf0a5640a206b00feda6043f2e0a012de3b13fe0e6632597811b04d3b69886410f90fed988056bbfa9442412392355f75bb3214bd972a51b04dd97e53b06e365ca8100ed8ded63733a453746f4253eb12b6e957f5b94a554dde1ee58a810be00fcb84043f2e0e010fcb848043f21ca0183b962a0612e58a815ec5e02f64b62f4ed54219042e5cca01c87d53b042e9d0a01c87d54b0421cc8201114c2e36a5e810e5a97e53b053d0037a16d0feda78049a74d53b04908743280403a23a13f15ab47743b5754f93b75670f70fcb98804dbc3f2e1e0106537435122d5bf4a700d543504d1661620ba8748042e590e01228432651b056bc2e10ca012b0a84d53b042ea10a01 0x16f14a21736354f34ef1b723722d1276b56b153d4bb1eb0650f36a1673fe5432904cf0ca02f432e10e016ad3290f46bdb3d972a04fc365f952c133f0129802614c410cb853805b99ba970620633383342e04027886b05264ee078017b7d954a0432dcc2010095435059a17893d9ce1502816b7b85d94b04401711994afd3cc036551416b4ed942190404f80065435050bde881d90c201013c93cc2982f04cd1b9bbc3804fc29d6a465f537752b0053101046a06914555e0ac8b0cb7438041d0c42012019c1a14f95e01bc1a50c9442c163b2b553506b42706d016902842dc4b91a5ba82ec4e82899a0ef080cb832804021cc8813aa00b873505d00cb87406df654e810cb73280404e566157d07007a0b01274626e30b413307b06ab8da93a06e3654e8100ed953057ed952190555710750feb8780432e1c2010cb87280432e1ce010cb87480402e1cd812ef27d359dcde41fcc00fe9550403fa954100eda5106e3a94e81b8ea54a046e0e77736243fa8c864153916950c864156593a8ec1672ffa5a816805ff2795793d04404b206606507b0f242d00b743406df6a52816ac07ded9510904d9d8d403b6554153c538581941f2df694e81b7da54a0403694d811ab335b7d963a06df65928153152b076320806df590a81246a543209057c89b15b3657a92c1005410007fa90424101da41d90ca01))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1537edb9549048d1a138036e7952c112f87b943a048c44d4052357a4e230d4ef7661255fc060d9c9867340084324045d212e54e815f0009621504fe5455a94025944411666f2013f95d5d844817dc1831060f95c418240f72101bb6590e4100964330402590dc12285fc12c00763200404f973c4b80fdb848043f6e62014b24e37623802e590811740fdb6480455a6edb651907236592813280c843280405694e543843612213126ec8da97a043fc49c0060bd589fd43a1cc92ee1ee54e81edb9519076e7a96c1db9ed5b0418305f65f243032216087b964a04321d0a0101581ccd2f06b59bc3f6e1e010a00a10a20a31a876b5a062e5364fc6ba3206f06ac63e5bc3f83743726e47266fa00c732404031d09013fc3fac7da93a041c43fc9db8e53b076e3952c146562f287fc2eb1f6992814fcea6421904ddc05360fedb38042e83ac3a84805dd2c9ccd99468c49070e05ed0656637737625774f32335b35e96b14256a35e56350e93f506e07707807907a06b0703ef2f7369072b8da53a04299af1bc3aa4c86410ec0a63f10bd0e043f0f71f943db8da64a07a99082413714f526b0b2e5432090405315305334ac17d060a9bedbdc1d8c42012819c1c81ccf368534009653007b654c2417bb658c641402954d59e549dba56bd7738642a06d97652c1b86d94b0432d94e0100cb8640406e76eb 0x14ee3e063200c8744049dc2d43fae12010a50018b77a71f50604a3b65ea4b05980983ba42a0405f9060b5fb1ce9ba116b05284f24ee4247267e47b84dbc9ba8fe0fd9ea1e919ea18ae86c1465c3d652a070f618a8106d874ba2b041bdec17fbb6908641fea421905d82197692c1d65ea4b0432194a01c8fed6a0405760619d7b57bd7b97c43fae62010b700edb9705bd5c8c1f82b41820302fc02a54cc100a953505ae76e54c2410bd6a06f04f84be4ba00a963105bd4bddecdebc2ebb6e486416b86aafea631907fa94c2413e4873b92b048e5dcd17c3f6dd20166449d0ee8ac14994dc517ac972f015a57914a0a7f507353506755ea1e99e906ebb6e4ca4100b95300571dce818b76b2edb520904187942b83b652a061ced4ac176763346343ded9621905ba18809c06a92201e0b54c0e135ca2196e92c10158418355bc35df9e814803f6e0e017ec06a06294029944c15f84685f00735e66e462826c07283b952a060ee94a815e83ae0fc8738048a5d8cf635fea521905ced94a8172bdb6ea5b052bb23f6da816a90c8653806196e86c1014d56b137c4dc010c84c162d3f92818795ed4315e50686b95f126100b9532041996f8c88321d0e010fdb538045887f8c9d5068187b954a043f6dce01edb5419058a9ced50a81013c53dd1c86c05846bc1827a943219045e54321905bb802595041) (cond (Nat.blt j 11) 0x46a93fc31cc42010c7320805ce1506815b0387d805ff677063bd9e402ea49817f2061a17c4b8801d8c8814a96fb4ad00a95230402a54941009521704183c00a942104029485c167429fa9ac1aa1df0ae0cb218ee4ac1eb865190402194c01205b9bb447b9667060a5ce150a81079b85ea4b0401755a46700c74308071f65928100193e7657397732af738652a048d0c8ae1ba96c100183400fecb50403fb208100fedb5041cc03f6e5417a05b36818fa7ea2019ce76c6a05fc6b67ac2330c8720804652d007320704182806089ff12a88db0f658a810b30074302059322fe5430904f001b07c8f0f42c06384c18f37e376177377900edb95055e8182a5b32e636633c0f032c2fa66e5ec22412b7b27a443a1ef7e02270c2d5499b99b889847cc7f88da5d298ec123c0018207f44a2131c3d972a042e5d0e01132003f1698d063b5ef4195ceda33b6e542410ededb9529042c83b76e7f96c1063f818fc062e5ea9df07f92c054645644fe00c873404320c82017f822647a1292c292e1f952c1016cc3d55fdf0607347667f21e40a96b687b963a0439365b94ec17bcc4d962a0400838831e001be5a9c18fe7b57a13ff4b7677016b58a06579060e596818e07b67b047207c07f12b77266c5b80054210049f43fae0e010dfa07f084aac8feb6a0599c1d01a4007f07a4a637866601fac01d0c881 0x44b0ed4eb48941833153dfe950ca411e10fc8438049db236952812ef27b2f0062a82bd3e08984c0adc5f0186c2b301b899e41970060f419332351b60f50a43a9066e9ed4197d061b44a0f8dfadfe5ff58f818ad2635b177576d5a116e0fc83280402e59101c8da53a042e50ca0127626d08298ac85f45dc18672e42ae27d2a500ca8032e1c811fe22000fc874055d13a11f03f1d0e01060fc1875105266001e83b01edfc028c18ac6353260771f91fa1fb1fc1fd5e60f306406281dc11e86061d18060d05064a8ee99c0e808b1db0182a76426957226b060f91f85f05f4b9b1f694e81c7da94a054809bc99898f1f650a81001fdfb14060c001d0c981061bc187b76b62830b84b8026713ed060844d00064b0182e06299f80bf0dc03177060e15b0600a9513041bca8406b2060b01878768007632604183b171f654e81205c86d418347fc728651a07ae195241007fd5941831c7d962a054c94b07e898c7df1f69528101aa1f801971308a5cbb1f65528106246b1fb66b6f746772b0c8642805581ed06e40294c4c10b8060affa8c4241c7d642a07593a8ec101a8818755fe2ef061a5cec69003b6e1c17a46e26ba1b12ea1b333e00eb8630403b619c110192d7ec0c6c888031d0ca016ed60067e061907dc67260c067d6bd7a95210618db8c342bc7d963a042adc907e87d56d0067a6bb7a777d)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x569cae03ac072806199fb1af0a8c3a96b1da8a905b04d45dc4dc06a772724182d2c4b0183f0d3943fcf299f0db4183b3e1061943b819f15a91e07691bf17e47b2bd22a126061c5dac5ac4901d50420117506388a884d44b44cc07230fd0ec17956f063b45067bc182573b1be1bd2bb0af7abc4d963a04310c8201635327510a057d95d1fe006a10f917556b063a46f819b9062a4900fedb10430e7671061e17a97b018b02b60f41b81ba0ef2ec7a857e0f50f6019fdbf03dc19b70629c1825060dc183d1c03fae9410e563e063b99dc182a3aa42a1b47326b03fa3f23e02e81ef061d818684fe2ea06290bac39d7a85e5ea9e98c94adcb88be8398c8401403b6e4c116628b626feb92190420101340679018be1b37ae1b2003802dc4a4182d7ff06395e1053b30c19e372f1b23ab1631c8623130088d84cc6c41e9fb400a00a90744be01bd82d4182b1270638dc00fcb870403f6e0c13af7fb00fdc81042ed8d199418e4061b019e97e4066b0187c30e984f972e90fc8708043f21d2010fc7538057ef1f6e16811274ee0fd853804522c06c06d07700ed855041b418b20fc732805de5e85c4ab23d4575a30a406294186f76d06006776156b7f760a889a89841a31f68ca81234002c84961d2e4ac1062b818a277e1651a1001861066f9ee419a1061c419bc0f90a87ef0609d988ccc193767d 0x418e8069941860068a018f8073060d1c91b2eb062063c8029440c1c7d652a0438418645f21742ea0fd8628045e803b6194101badbc5da1dac1cc1c0193b6e43b50602a96750710f406e6e03b100db872043fb61e012aa2a9061f508c186f1306ba068cc18695eb77f2222767ab25ff5fb549c3a89e04279062cc2e550e017ac67e2e41ac2e20d8653804300398b8c3f5ec807622720b40ea089a09d42ec39407641418ae36d7a867a06198b81ce190681d86ea4b040761777064a41925763573577106c03e9efc3d801950c01062a8da5ce018fa2687e0c86d94b048c801ae865ba2b041833062cd8dc0061e85062d01a31060b019f40639040648018f856e0f5636fe95209041831d86e95b0458058806b9062c41a2e060a419f106384186d00feb950403fb644169ac1fad88d3d428418ef2cd84d80a25d8cbb0c8c52a0062842062e47dc7e02982a405f60a6feb941906196e52c1021ae952810a60d86438047cb61ba96c1062c82800066941ed6b579428818b101b88fc8af4187c2bb01f841861067c82b55cc289ebc1d028d0acfc49f4be5ed578cad8ae418af075001832061903cce404c484ea1831a75f8007432404b8418e31e201aa8406288c060c0e12f0618864e867b1e61220678818b248d67f370060f8f9018682c3c41a21063988e44c43061d08b46847903e4bdbf950c641) (cond (Nat.blt j 15) 0x174db53a04006184ba52a052ffb694864101cc1300dcb9104197c061a032e54e010689ffb6d9641064a8186a951ba0b05eec1aa4952ba1b041a757a8068eccb99f01a736ea6ec06681be01aa5062801a68064e1ca4fe819e8066dc1822060f836e58a0100a54350592e94e8196ba53a053e8787ba53a061ee952813603ad43674ba53a0418e344032e100167284ba53a04193d22b00196e0e82e52e7062f17a16db236d9281fa6321904193c23863e53a36401e81bf819736fc3ed6f416a35badaf7fb6e5641edbfa9b05bb9ef4186b77300dc9630418f8064b8187a7f80c388b80b8418b65b253e5b006590193863a36022508bf48d1cf88cc0737063a5eecea443a84b301deddc01a3606499fc1cd818f00618018e8061a1ee88d87d445e81f242a062fa0f258a81064fce9fd50c86413a54b000196337e66774b953a04cc036dd0a01425663062cc192f84c962a0406f777407f07a6ec3bd13e07c0600616e80659dbc0f8418ab061f50c41b02e4ad8adcae0e3cd063bdc069b02902e81867068bc18ff2018e10819e54751ba43b2682e73635a15a30b8064bc193b06a7ff3a03233a15bd0018ee069ac1866068b818fe0a306832b20186c17c0fc8628049c86da5b049738651a044b14e5d2194a810e20fc73180419350b5064a418f30b71280e5068b9fc4ae8ae43acbb83b006f0 0x101d8019f477d46e3640ed8738041ea1f6d528113b06801df1ffc182173d7a9060ac18b906bd818f106ae419a906bd01fc1b81cd2f41873064dd18d22702c1c836e54e010db9548061b6e5681063c818240628003b619010ed863804dcc19660054202043b594e0163265db94a0650ae82c101fdddc81d477fb0644b3064b480c86438049952b0193a00c8732041aea063941aad065f419e576e43f0db95280589819019b86ac0cb8628048dc388193d33c01db5ff0196a06b941c1f06adc19ba7ea062981a7d0603700635b2790d044aa0db9648052b500649d887236e5a81066a059c187001da9b43106d7019b70628dd0698de0659c18a77dfe41ae206006ad1f9c1a7a36d66772b066fdda10e43084c4cb8cc0192562b5ff0669daa4b3af1c1aca8c1a4a061f5501da41ab37e6069e4db1fe019b6666964b53b04196506b8818bd06a941975962ba1b05842e06a6418a0681a606c18a4701abf75ca019bc257f018c19a4feda54907e95086416a44f2403b610a010c96428061f25928184db53a0590ae86c1063ec9e41840066b0187a410983b614e010689dabdbfc19b372b73c42d3e60ed87480456ac065e0998361c37800cb842051b418fb01ef5fa98e019b0728374061b93a0606987db53a0418f937546b01fa18d819ae7264646fa0cb7428055061afb5fe96c1edbfa5b043b5d0a01)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x57925ee94e8146a6a70d9732805cb819fc4264247300e0425429c8d742a05de419e372900388d065e13e819bc06ce4193406bf019ec079068d1ef52b819a2065a81a3e42f14606bbcf881a2c6bc07873006ad1ae8197c3fa1158818f40ba3a33a56aa62294ba53a0478f1f6e5281007e08dc78419f15ff72b2fe0019b87f45b61b32224f20648018a20678819fc7306e86f672c37f3f60b6001a2f066dc1b34064bc1af70679c806595aa5ee12a59b4ce47004321705ca02f019724f4068e10a4197c066b019a864df832fb3f40b572aea543190419f953b1ff01e9dc985065882e81a2c7b5065a13a14fb236e5e814fdeda542904f9cb3f46743f5067f11900067c419ef66363b2ad4234e501ecc19b006cb4192806bc019e006cac2d82941a287b14a27a0063c018627e07740676a2148c819f0067b80195054106684183d0cb95480429d9a8181998cc01acaa81fd38837210e01001a2477c4bc066b01b290649018d9f8325d0e0176f7bb060f418eb06bac19bb06c982c5306a941aa35a90680a20a306684197d068e1bb550ae86c134c008742604a9419b74bd065c4a365ee952810db972805ca5906811419f04380cb64380432590e0164ba51a054ccf8007a347400cb832042b49c94c41d0078dc54c019ea0ac0019f77a0471367763101f91a45813d40632067a90c0dbd7a25ae95281 0x4182c4419ec6f200da51204036e95c1edb5109043f4cb94f41a6f7f8069e41a11a9df4036544813ef06dcc196e06cd81a266fc0669019b2066f13a1ba1ab12dcddcde178819802e9050176718029040c15280624780874108050d65d2d46c14356b44a4068f007fe06bc9f903dc18819ad52f069a5fc81a73464065fc19b7067c41b6e065a41b3106884ca138c1a670ae4418a50608d5a54dc80678c76e36a74b23723735bd06176309495f4334345f34a36b3068ec0067c01b6d065a1b88bb03068f01a3a068d1a908e8ee109d7d1ad990a946c10019ee06dac196606cb819fe7624a0432a51b050ad8de1ee90e814233b31660018707f806bb0b7fd00a65430419bc06bf4192c00a6503043bcc814bc1a3f561064e4187d6819a552706b85b9c19e906d98196106ca419f90a606985fa81a6b43c066a52ec1a393ef73d063f418f962d4782109d1266198bc7c500988d894ec1adc0061f0192a190a5ac8cd40321c901643a51b0419ec37d734631a50b0407384223ad3295fe736632a51b041a216af001a32736068e9f8c1a644d0d419700e84b44f64119908d1b57e9cc9aa85068810a90a1cd18810a50b4677e067a1cb800619839d2065f53fc19e106cf8193906c8419f107e068e5f881a63434065bc19a74b3065d4a06bd0b3e7068c5cd461ab4f556b3c192552beda643904ff018f0) (cond (Nat.blt j 19) 0x106ac0183952a3819f64432e18e0177d0ef06d8836e58e013419be06590ce90d436e50e013ed941ba0b041a267f2064800060d818bb404e44a018f300cb96604ec0db08067c052c036e1801063d5cb55bc19ed4fb0bd0e006aa4183252306ba8fe480e9062f419fd6eb73c942a044a4f841a22062c03801a72942ba1b04006cbc414b738063e1d9019242fd0638819b613406a98182f52006ac019ac0638019ea4a156c063b1ab98b01a2c72006881ec0ca8f988ddba0fd8321cc20112c278543a10b040060b81aa3060b019bf2018e513112053f56f066e5c9c18bd001aa2060ad3f01a7a065981b77062a81b3d4306720cb864804606aac19e70818bb0d1f018e70018b0144b9c90c80384bfc006ca01b740629c1b3a42d069dc196311ce418f52f6062ec4b41a7f060a13e419a5062e5e8c19e70678d596592e8ec126522e66c3ef091908bc491ea80062ac1a752377bf064cc6ac6a80060c418a906a801b2512a33b069f018254f606a981a2406e84197c06d901a340750679019e0477501b7406689bf00294404113d7a97a177f38b00a530505ca093fb2c183456831906cd419f4201a72428776064d8193266662a4b106106a00ba314050fc9f8028c40c100ca31105ce5c00c731205990031d0d013b40645a50ed46c16366ea3e3001828069dc1afc7ee2c19fb065e44d402e94501 0x41afa087310805d5f3661db96219076950ca416450673ffb54864106722e5354ac17710098421041ae61227fc0bc06ae1db1ab0a38f1510018ae00eda55058881a3e0629d5b03fb262014589c6cc0062cd906906b5ea1c187b63832606af1c00da5130694b546c128d973a51b04dd0b383b6e0e01314a159818a10018ae50191794036e58c1061d56061997e1afed510906e5f552c10cb97380432e5c601973d51b04025c8441c8ed97a06e4b546c10fec838060f2e4a8100860c999e61f29528117306ad019f45ec0a639ce8f0018a0063e4606fb019e900cb984050e9bb81aa2006321704bc5d8c1be81250650ec873804db001d8c081320101aaf01300fedb404ef00063c418793d9c03b2e62010054307041bb31832e58e015fbda542190459c18fc5e007afed540905cb6e5b552c10019b3064d5da419fb531063e4b0fec7380458e58f68ac122456bed9fa5b04006d884181bb3330064a41923063dee57686c1063d019f65325a4063f10a1433c57613f2ab47957fb684241003061ac3b6e6201001ab4060f54b858997724819fa4cf738555e86067e3fb6886410c1aa906a9dbec26ad068b49063a43940060f418e206ac8183b52c4019f835310206aa1be9716012f063e893b83742818fe736578067d94903983a418ba0ea069f0c0018e1062fc4fd631cd55dc19f5065e40194c581)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x107a156ac25d0ca017230a213a0cb972805ca50c681002fc2bd698025d0c4100b973404325cca0162bc9eda7a0418e80018e90ba0aa57a1f65a25a11f700b9746047898a32fb69e8106394066ccb7ed5b047c86fd5f87cc00b50a5065dee5354ec1137fed5309059a000b2065cc288193942173306a9452ef1000a10b10718019b60608019b0066901aa40cb964807fb68c6413feb94da3b040065c819700ad47c06ff4bf0306ce93c0183e067e002590d41066acabc0065b42ac1ec18ed07f065d94610067b96070a1ee9e881af80a8060f01b2e1dad99c028bf550ca416c1832e7b56c1b9ca54a041a7b6330678df0fecb3805992cf258a81001967063bc294197048e29077c067a1ed0288183606cb01ae2070881af2079078071352a83807f0029501417e7b9da54a0440c2638606fcef000720a2079501e957a506bec3c40063ac1c428432e58a017818b206c073060c41b2706af419e306ff41aedb9da64a05b8018ac3b8069c94062ede4568298b546c145d9c1af713b060b4195df418daf65cf54ac1780062f01aef46a061e4192f065943250c20100c96440400638c1e419419641b6e50ca41070b81a2b121cee8ac176e47adb9521904183f061cc0064dc1938062fc1941d418bd070ac1a280610680658002e55101b9d954a04b8819d1e0cc1cb01ae67a206b801c01ab0060901c2f 0x418a55704750a6577964da3b05ee1ed03b61920116706a9418f300dc867076e7e96c106baf19368ec13fa158e03b21d2010608c1bab069cd5dc3b190a01574ecfdb6a040670303fb1d201c8ed96a05d3218a8136406e941a6d001971067a049c1969573069a81ca406dd01aa023a0b20f306a893ac1c326bc070a01a2c0658c1a62738069f8036950c106d8c18b76270a70096432076e5442410bb23e5f36e10d5fd881aec1b83fb21201062c89c41b7e0019640b96bf23d87c963a0549c3fb21e017f5c8ed54a041b7c478061f96908f800658019680fe07206e9d7d543219054ac99dca01ec3c020b306bc01a22064e5cb97b17f86dc2d1ae80066fc1966070e8192c0fc0ec064f819677270ef06e950cccbc1b694d0a0183f16d06ce57ac1f42ed5f03d2e53546c1432d51b045a5e85fec3a1cca015bb06d9085ee7690e81b9d643a07b6bd52c1ed6f54b041ae8638064c475f61ad0ac0ba9728058a6a5f50ec16000e2009632004ca59068116ba64d51b043b698e01329410a07fb694241641a50b0400ba0a3feda519042a01abc06c9819ee0019ad064c818f7066a82e0192a0e800b984605b06dc01a6200854350402e1510106fc01a3e4ad0724b4070d42e54a1506c8942e8063f5ad02e02c41a3c1fd45fc9fc00250c88106cfc1b2f4e80cb93280418725a33510ba0a207c2818e6) (cond (Nat.blt j 23) 0x47aee3b652817eab8da94a055c139c19aa0668b23ae528166e06e005b01ae527f4ad432951b041cb30680bc06ea01a6a0019b4181b4d13606fdc1bf3101b3d00eda54041a24da94329041fc1bbb061dc1cae062b5284183f7a956d0019b1068a44dc59c1bf4068c87dc1bf00748c4ec313e06a284cc2067f1cd84fc1bba061d81fc18c3c94ed2806fc183e7a856c001a2b068a44d85981bf3068c47d93074893e81bed06fbc1bf1069254d41cb613b0b7062ec1cae068bc5a54d8310183d131001a2a066bc1a28135165068204c47534072d46074841bf206fc01bee06fb13e41a301f548413a6e60b6069d018ba072b41a2e06ce05a14d6e5768ac1943a10b04183a12e0058819f7731072fc1bb5061c43e01baf0ed53606cd43c81839da94319043d95991e9df800689419aa0688458019a26ff06cbc18c3b2e52016f40cb94380432e50a0112952c072b56a41ab806ad81aa0521270072e81c68071d81baacb6ed5b04806cbc1c3d070b01a61065e01a77581ab306de418ed63d0bd00964270589df273603c89d5706aa9be03258ca016e7da632190402990d41081bb506ecc18272a653e589cdbbd6cc06ec0639818b60a15bc33e276612c323a9928100197f067d819f812513506ab89a0036e54c1070e4cb15a96801a77072c41ba10bf1200ea7231296b50a50b5069fc1b2f071f01a6b 0x1174071cc2e9d0e0100a974705fadcb54c5ad419e8067c819e117b0ecb838045f1ad80067f81a761a41b40b70761a00780770701226ceedcd5eae1f2e528147017106ac9e881c26067941bf00ea16513e1721c1d6f071801c3c070e818e2943d52b0418a9009743004025d0c810874308040365d14113d066845cc5985d019b1176175006b5cb9df003694cc16c1aab0616743c80709c193b429631a05c00974220421d082017b000cb97604ac418257fb2e55f506c9c398886e4f546c1429310a040067bc5d469469dc981aa4064d858c19b7505c4eb13b818aa062bae5f54ec11ff632d51b0432e5d2017fd974d63b0402a5d1412a50edb848045919881f419bb6a0005b85f802a50d41a94d53b057a97a41b6f06fdc2e819a906296e7698e811f6001a3f067901a3c068ec1a3d17a16a583a01f5d785995a41cea06dd515e606bcc1abd12c2ad073dc806706f9cf5bd7ff1af1c616f00cb964043a81ae4964d53b05fe419fb5b406bac03694c41064e19f81a05cc1b3206646206706d0696a006a061b01bf406af17801aed9354ec106b001a371651750e3069d1d9040ac1ef5e3061a81bf20019be068d81a351741641765c906bb4a9d78049ae5754ac10e15c4fd5072ec1cb90e4131069c9d8ae5b54ec1066901baf0a906f1311ec0619decc1bef5760edb8780418f0942d51b0418775f5))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1071d802548541063e5bfc1d7f071bc1b3d068b41caf064c5c841a3e0df85cbc1ca500ec98405ef85f05ec1a5ca9c85ec05e0006b881d3e2221f0069ac1cad06bac1aed0728c1ca7072a41b41a27068e048c7d07dd013752c061070f42ea50e010b943180468c6f419ab06d846c018419634ae075ec18af062d418b3063d41c6b070fc19616b928025d08c11b9062072e08073bc1a39060baa5f552c1a92d51b041a2d6e90ba97380590ea4ac117d0c1a24cbed98a05bddbcc5c9ae418079801f91e71b3081ce9068a41a335fc063060e1be15e46f86f001e606fa5c941a235fb7690198c1c72a94d52b065d294ac17245e674b962a0401f31e1074881cf20a97b67200cb85480454ad52c763075b41c2b063fd4a43a1d0e011ab070f1d81cb93f13d41bf4066b9ee87ba0f2d8a81b62da1b0401ee1bc073b5bed7c41f03b2e1e015ee5ef062f018e2066e81d6100a9213047b6e1768ac10087521041c370758c1b2b06c941c350708d199bbfb2fea6c10669ae1b696c11e50cb861804ae002188441862da1b06e0b686c172b73cb82a046ec0073f86c01a290718c1c67071a41c6d4ec06ff41d7a075e01b75fed520904029485410648c1d3b063b4d061ce50e94ac1062d01c2a3906ba064819e0032e0c01153d46a9fe6a1f652c15e06ea067e419f7cbeda8a07b3f6a2811330019e71ba1a8 0x49f065f50a206ee81a2857b0759098fb5be96c12650a0065e459c4f819770ef428651a0456ea642da1b0723b592815bc060a16b4006c908c81d7d069bdaec5e818e34730b964280419e02b06e65f1001aa623034466e3aa5ff16b16e3690e811772b0001d7922e06a90b066fd1bc5d849843219059ad7f2e3695281001b20075d88ac8066f11b05cc02a5454106ed45d41ac1bb3629076a99f41d0c8201062f81a2026e00a9103041cc8dcca194681b85da1b041bfb328510a0402362240a1073841cbd072ec1b2106bfd57f30708cb065181925064ac1daa06b8445700e46370688c1ac20729c1ca306bbc1b01c27237001d6e4a306dd158c1c2600eda530419c06370087434053b4193f008c58d13b01dac064f81c7c155ac1855a1db83081d3006da879002301fe076ac1c7b071a41c21641a3b1ea77f53b534070cc19ed0f322d061062001d30072801e5db94e94cd4ec1b6e7f8fda5219041bfd001a637f01a31e107706ff9b981b66001a6b069b0b7e906fe5f941cad072cc1cb7077981dc1a6212d076c01ce7068d5ce5cdc1d2b06cbc1ae51bb0719c1da7071f4193906fb41c77257f9ca41b650648418ff0729c81f8060fc7d1bae1f299281da942190403b294c106f905f89fc2e50820162f7b16f4fe54209046f05ff25b952c117f001a6c069941cac73206ca01c6006f981abe) (cond (Nat.blt j 27) 0x4210c8201069f11a41a3e066f01c60001b652742a606ac5fbcf0716f006f9c1cbf066cc1d19dc6773a643219041c682a0b7da64a059dc7764732ba1b05cee54a81070ec1a3f001b60076f49bca841b1bac1be2066b82c5ef81aac7ea6726ad5b6077f03b01ab776d06f9001d908010087424041ce8116a41c621b56726b515cfc3b6dce0173b642a04006cec9a81aaa27c6fa0778039c1ab276806a9df9419db981bbd066a59b5aa01a2b67611acadb69528128cc9cad946810618c006cf099c9e4190f846885e99981de71af1ac066d8ba041c5206001b3b06cdc9989e018db881bb9077cc1ce306fbd8f838c1aae1796650779818f9216c97dc18b300b8743041b68060e81e2406fb01a263ad063d8ec5adc1bf406d985e4efc19b8066d0b9818a606291cac1d9042010719d9c01cbf941a50b045f9cae50681b7da43a043b6dca01009c5c0bc06a9d1d99d03fc2941bb847e073b09071881b7406aac1cac770070c85c019ee6f420217373e06281cf4006ccc8f81d6006a801d3e0bb06a985c58f41dbe077d1ac51cc1af53b699086415e6c8ed94a044dc3060ac5b81c3bfd5421905fe0006cb08e81ab506dbc1ca71b82290ef0fb0ba942804023806ca9506f842d56c9bb87806d8026906cb08dd466c06ec11d81ce407d0f746e06f802d01a7f636076dca63e062d999886aa3c18ec 0x4400facf072e41b220ecb84805f9878c2c81bea069d81c1bac1c3e132061f08f5d8198802b406cbc1db606bd81be9064bea5f54ec133d0ba974804a9e5d354ec100b881aef601da8072cc1de1070dc18b506bf1e80fa447a7c74d53b048a057b4ecfda7a0402ad06dfc8ac1c2c22700fd65505ec5fbc18670ec742805d3294e8100aa41b7b0a6081cac076e81c30070c84981af142534fd81924076d089c1c2823106191eb8006df4ae8aa01b7b0636be0a512506bc1a9c1e2806b941823060ac4e956fb7a049ad0f08adc76f4501c234c006de0ae4a9c1ae4060a84e418220a472306fe81e34074901c3012406bbc19ea063f85b74d53b05ac4efe54b686c1069901d3077184b952a0419f7061e47b0006dd0ad4a8c1b760a06ff06fd81e30074801c2c12006bacb06406498ffc7061e07ac7a019f6067d1da599c1cfe248001b7306b88a88ad01b75073bc1abf060944d1ff41fdbf81bf5078bc1cff073b43fc1aea2ed429069cc02948141067d0193200b962205d99db01c002e98981073e81d2a2fe073b81a3e2b23b800da52004192174b963a04c078b419ee7818f466172b931a064c6942c1001de806db0ab09e81ab77f57fd12c11a981dc1c230f7078e56d81c6f06df47899f17d189cfd88e460edb74806dcf686c16bf2a7069a4006da81d03d01abf4f6068e01bf2071b212e58e81)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x45a01b3350182a6ea079ad373e06e882ec1dfc071c81c20077ac1b260c1d761c1aaa0af84ca53a0500f2062947ec006ee81bbb2e906cec3981c68267481b24060a01bfe06aa9fd41d36072f01dfa071c1d941c3c079d81d66070d01c3a069e01d76067b87b21f294e810628cabc7d818b5466001bb8401b220e4060981bfc06aa1fcc1d34072e9d8c1c38076d1edb21354ec10c7a43b210a01067a81a74075c8006ee4b901b3d341823077981b26065843f41de46e307990c737a64d53b041bf8074c01cb606cbc1afe0e0071b06062bb23b54e810c1aa1069c487e4065d5f8c913ab7ca64a05f94006ec41b390bd25ffc1bf5074b41cb3069c41afb06a85fb1cf01c3106cb01d6d0759c19e5b4c832a05ef037e7137001baf2be06cdc77fd077801b20064ec3dc1af90bb06fcc1a7f7ea074ac1cb173a070bc1b2a2a00c1a6d075ac1d650678c19a17bb0fecb4805f944d402bc06cd457fb076f81afe064e43d47bc44f106ca01bf106bdc2e41c650759def81a7b0a37bd0b87428044cc196e7bf0b743280418ef0027f806fb82d84d81b211ed7b8063e9edc00b513506c811072ec1bed087b1edc18f97b6001ba82b706ea44d01aee0b4401cba06fb01a787a5077a01c3e3ff733070a81e64074d01c2206c8c1c9bb41c622220f8077c81aff7af3c8069d81d627a33ec0dfa079422351fe 0x15dc64195636b62607b981db642606be99a01df0158c018a800ecb63045f05ec068188e33759d369158901ee4076d018e806ee0606ac0025884c1201c7b0c1af7665077b43fa1ce011380629005df2cd9818e506ed4032e1c01077b1cfc1cbc6e026b7bf062888076b805532513322cd901d7f5ff076d41ebb0b37f83fe07b983b6d8a01076b03fa1ca010779c1af173c17fb690641feda409041aab06bcddd5cae546810ee01833e064fed97692c106288391dc43b1cd801018a5006541bae00744ca10cc018c9c1b64006401c7b009325060f00241d23009061880201d25008076c00241b7f00b065c8028cb81ba900906ea80201bab00706eb00181be7005070c80101e6637c003079c40081e72004074d000c1be8007543004006f9c1be42f26f12f6079c85bc1b3a6c1831077c9a76506ea438852f97ee062f43288075f5fc82dae3299281001be106f941be22f006d883b437ec071bc18af64bd0bdc18bf060b4182f6ef079c1876306e9ddb01c63079f41d6d070ec1c2506cac1c79120060a418bd7f452df2592810d6075d819a206ab95001bbf2ee06f801b60597060b41c23074ec1ce10eb76a071841e7b075ac1c3906ca41c77064adfb81a77209b01c6d062f418ad060ac40fe0609c18bb7f248192db4c962a042dd0c601075cc197f06aad2001be006ef4bac5269062d83a01c6a) (cond (Nat.blt j 31) 0x1002ac2901f81dc2b02a0e801fdd1c1e39074a45070847a9ba07983b2dca010ecb53805cacad8182a063bc1df907085cad50681136066b81af406f001c6f07f3ac0a737c07b078d41d255bf077e4cb52fc1af5b95da4b041b40071b4eb01e41f41d4ea81e82981c6f5d7e511c8069d59e46064ac1da537876206a9721b692c1db942190403b2190165cb94a04900dd4e9c1e01c68074075079073071a82857d0c0edb6380402e58c81069b99c83b6d820100b9602041b663a4063801e6b062986ec1a2e065f83b2e1a011b600ecb64059f94c43b194e01683a194e01c65da4b07a3f71a81001c3d06e0680610765e9106d051b0181e216376abdb63219041bec0ecb63804006a070f019c1981ccdb07fc1a6273266674007106a064741c8d981941be71b01e21ac0ecb73805a898c9a981de86c1ae05c00676c1881bc1c3606c06e364063376061a003fb210127433a063d1143006f918c01de61c1f22074e01aba009521105d901c79501ca7066ac19a9532074e4ef0dc44327641a059c01df8359dc18b0b65da1b04058dc41ac1c34077e1dac1ce86ec2772fe062b9ced9068150196d729001816501a41a0cf4dbcb62a0778018ee06ef81daa1cbfccb019fe00da516044077d5da01ce56e92747e8062ac1db70c196f4818b30f5fed9549043f1d98064ce9336c30d06adc1aff7a1383ec0 0x4020518383b951a0401c50c8310804018ff8ee00183d81c6c00607ed8018c06eb8018195ab40143b48880143a4fac015a06e980101e31004601aee006581abd00706ce001838838250a906c10053be0bd0b10040bc3bdfeda429040082e8eec2b400e13c9141e3b081ae10c1b35001ea20e00bf5973eb0e5204078e81d2c24b1f44ba3a53e36ef064982bc00bf0b80e00b73b80b33ea0e40b458d0b61d6a10c8f9c02908441073e801d50901078dc1d2900765410401d90901078c4db9df19889d2e1b692c16b41ff064b0880ef488888c0079ece3e40ad441ca70be3b20b10ae4070b000dba4304021d5041067e5f949c1de0661e91bd01bb506df5ac4efc19291ff3ba220002b440b70087321041e657e26f9067dc0081ca062c001c7f3be0ab0b80b42890b60aa0b73ac5ef079951060dc1e29074dc1d35070b5ce5e809b0607e066fee17692c10086541058a150681328541a04ab9ebc1b9edc0102c8ee42a4280294c070a01e60074c0183273426700a9413041b2306cf5d91eb40082c9bb80141f018ed0040a7062f000c1f803b72001)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v565 : CC8.value h 565 = h 2 3 5 := CC8.value_turn h 2 3 5
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v565, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565]
      cases h 2 3 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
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
