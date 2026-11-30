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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,false),(873,false)],[(565,false)],[(1385,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013c0b3210804013a0932108040138083210804013607321080401340632108040132043210804013300fedc40401c03f6e94100500edba504012c12900dcba504012a12700dcba304012500dcb9704012300dcb9504012100dcb870400ff00dcb850400fd00dcb8304020036a608100600da98004010032a60010000000fc100ba9800400f500cba650400f300cba630400e100fa9650400bf00ea9650400bd00ea9630400bb00da9650400b900da9630400b700da9610400b500ca9610402c2cc02a6184100d0b100a97610403002a5d54100b00b87530402402e1d441003400091005180261d54100248000000af04000007c1009875304007700d965204007500d965004007300a9650040071009865604006f009865104006000b765404078025d9501001c802a59141001c002a590c100194025951010018c0259508101400765460404801d950810019802a58cc101b00965340406402594c8100a00765360407802a5894101c00a962304044025949810000000bc10076526040600194c9410160065323040500150c88101200543200403402a584c100000037c100965140402c014c85c100900532150401c014c84c100000027c100a960304000000cf04014c80c100a00421020402000c8410100600321020401000c840010000001fc1000006f040000005f04000013c1 0x1005b7fb6e8241009d09c772e982410098bb6a582410059772994241009b89af72e90241006ee61cc8241008f7f54c8241008efb54c8241008e7e94c8241008dfd94c8241008d7594c8241008ce994c8241008f88ef72e84241008b3ea584241008abaa584241008a36a5842410089aa5904241008d43fb72601008cc3fb72201008c43b726201004e03faa6201004d83f6a6201004d03b6a6201004c83f2a6201004c03b2a6201004b83eea6201004b03aea6201008843fb71e01007fc3b721e010078c3b6596010078436e59601006fc32e59601004fc32e19601007d43fb71201007cc3b721201003e82ea61201006d436595201006cc2e595201004cc2e195201006882dd952010079c3fb70e01007943b720e01003b02ea60e01007843b71ce010069436594e010068c32594e01006842e594e01004842e194e01005c01d950e01006d43fb70a01002f02ea60a01005a81d950a01005a01d950601005981d950201005901d94c201006982e884201006902e4842010068832084201006802e084201005f831c84201005f02dc84201005e821c84201005e029884201005d825884201005d021884201005c81d884201005c01d484201005b819484201005b031084201005a82d084201005a0250842010059821084201005901d08420100588190842010058015084201004f830c84201) (cond (Nat.blt j 3) 0x402f6da875490402f42f5d987549040279dca65490403a237fdcba639040277fedba2904037e37bdcba629040379dcb962904036afea9629040368eda962904036626bdca9629040371dcb8629040000000f07721d8a4100af36a5d4a4100aef6e1d4a4100ae76a1d4a4100da4d9b72e90a41008f372a50a4100d8b72e10a4100ccfea590a4100cc76a590a4100ab4aba61d50a4100ceb72e0ca4100ce372dcca4100aa3661cca4100c9f6a58ca4100ca3b654ca410022e400c94a80a8661d4ca4100c8ff994ca4100c87f594ca4100bffb594ca4100bf7e994ca4100bef6994ca41009d661d0ca4100bd2a590ca41009b26150ca41007dffb6e864100bf8bef72e9864100be772e5864100babf6a5864100ba3b6a5864100bd8bcf72e94641007a772a54641008ff6a5d4641008fb6e1d4641008f36a1d464100bb0ba772e90641006ff72a5064100ae3ea59064100adb6a590641008c88ce61d50641006df72a4c64100b80af772e88641006cf72a4864100ae772d8864100aabea58864100aa3aa58864100a9b6a5886410088888e61d4864100a8aa5908641007fe61cc8641009faa58c8641009fff94c8641009f7b54c8641009ef694c8641009e7654c8641009dea54c8641009d47b2614c8641009cfd94c8641009c7994c8641009bf594c8641009b7194c8641009ae994c8641 0x1829641a040427879631a040470427651a04046e327651a0404a5532641b0404a3532621b0404aebac870a0404acbac750a0404aabac320a0404a64a8bac210a040479532ba0b040477532a60b040475532a40b040470962a10b040471532a10b04047a87a210a04047841a210a040074832960b0403e43e5875940b0403e23e3875910b04006d843910b0404373bf879650a0403bd879640a0403bb879610a0404683b9879210a040466739210a040464439210a0403b2758430a040460438210a0403fa327650a04043c437210a04042f532610b040438546210a040436536210a040434436210a040432326210a040425325410a04042e435210a040325fedba6904042cfecba690403fafeda969040188940148980108dc00c9900089cc03f3423420dcba96904033ffeda86904008ca0033c3fe3fbdcba8690400c3ac2e9d4e0100ce8fe8fdf72e9da4100bbffb6e964100d8ffb65d64100d87f6e5d64100cffb6e5d64100cf4fb772e5d64100ceff6a5d64100ce7b6a5d64100cdcaff72a5d64100cdbb6e1d64100cd0f8f72e1d64100ccbb6a1d64100cc0adf72a1d64100cb8cbf7261d64100ef8eef72e9964100acffb6e924100ee8edf72e9924100ed772e5924100e9bf6a5924100e93b6a5924100ec8ebf72e9524100a9772a5524100bef6a5d524100beb721d524100be36e1d5241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1874963b040536854963b040539874953b0405af537879653a0405ad1e1849653a0405ab749653a040531879643a04052a859643a04052d879543a0405b9cb9da2b0405ad953da2b0405ab653da2b0405b3cb3d62b0405a7953d42b0405a5653d42b040260876ba2b0404fc875ba2b0401aa87ba92a0401a883ba92a04057b53ba62a0404f4875a62b040577953a62b040232876a42b0404ee875a42b040571653a42b0404ea4eb875962b0404e9874962b0404e7873962b0405694e0853962b04016f843962b0402224e1876942b0404be4bf875942b0404bd873942b04053f4b6853942b0405314b9879652a04052f163849652a04052d162839652a04052b739652a040529439652a04013c839642a040531539642a040138839542a0404a9879432a04052b538642a0404f0437652a040527532d61b0401e2876ba1b04047d975ba1b04047c875ba1b0404fc962a91b040478875a61b0404f8962a61b0404f9532a61b0401b4876a41b040470875a41b0404f0962a41b0404ee962a21b04046a46b875961b040469874961b040467873961b0400f1843961b040463872961b04043c852961b0400eb842961b0400ea832961b0404bf532961b040439874951b0400e3842951b040435872941b0404ab739651a0404a90bf829651a0404a7729651a0404a5329651a0400b8839641a0400b7 0x406f0da9ed6b0406eeca9ed6b040668c97ed6b040666a97ed6b0403a8a87ed6b0406e6da9eb6b040660d97ea6b04063ec97ea6b0403a087eda6a04037e87eca6a0406ec6e9cbadc6b0406e7cb9da6b040634c97da6b040632b97da6b040374c87da6b040372b87da6b04037062f987da6b04036e62d987ca6b0402e1da7f65b040627c97ed5b0402bdda7e65b040623d97e65b040622b87e65b04062087eda5a0405fe87ed65a040675c7e965a0405fac87da5b0405f8c87d95b0406a86a5cbad65b0406a3cb9d65b040579ca9d65b04067fcb8d65b040575ca8d65b04067bcb7d65b0402a1571ca7d65b0405e7c97d65b0405e5b97d65b0405e3a97d65b0405e2c87d65b0405e0b87d65b0405bea87d65b0405bc5bd987d65b0405ba87db65a040631667cbd965a04062fb8d965a04062dc7d965a04062bb7d965a0406295b087d965a0405ae5af987c65b0405ac87cb95a0405aa87ca95a0405a887cb65a0405ffb7c965a04057fb7c865a0402325a287ba95a0405a087ba65a0405f757e87b965a04062bcb8d94b040629cb9d64b040627cb8d64b040625cbd654a0402b6876ba4b040572875ba4b04022087ba94a0401fe75ba94a04022175ba84a04056a875a94b040568569875964b0405bf567879654a0405f3cb9d63b0405f1cb7d53b0405efcbda53a0405edcbd653a04053d) (cond (Nat.blt j 7) 0x10b8543805950c86410743208042e10ca013a0a84d63b0568c2ea10a012ea00ed938462ed1c03b55a66a60fecb3805a60fc428460feda8804fa92f90f82d81888e99901807985884e1e6382e2b3c872a059dd4dcba76a7996c10ba953804041a8133ec4e4467162660383ee1ce0100b87340418065f8b8fed6a041889a59d42e0c82012fa327510a07b594424100913b42367930f9560756e03928d1fd4bc2972bfb5a816760ba654806df299681d654329042dd50e01004d46f76a1cca4152866c00e959c45139686ec347752700ed965059a8646900e8d1bd81b94d9bc3fb2e20106a0fecb58044d43fb2de011301200fed9880402dd4d010b7530804d8fb65886411fe22200b7524042dcc82015fa33c2a456001cfc6286bc8cc700dccde15b9080eb08807e82ea5ce010ba853805889cf08076143f2a1e01123ed653190451aa22e0b873280403723ae0f00ba872807b594864122400dbc3fb29e010feca88043bcea42ea1ce011a21f24ee63201da3b2ff6ac1018f76ffb6a8101d932ffb6a8100d93b7ee6281019abb7ea6281019a3b3ea62810199b6faa6281019932faa628100ce9cd72f6e628101981ccf2f6a6281018af6ebf9ac101ccb2ebf9ac101c836a7f9ac100ca3aebf5ac101cb32ebf5ac101bebaa7f5ac101be32a7f5ac100bfeebfb5a81017ef6ebb5ac101c8b2ebb5ac1 (cond (Nat.blt j 8) 0x12780e10053101042fc2dcc42010b9732807b65cc641da97319043adda4046300ed65505ad4bf5bf7b55086412fa6e82fe72a53827c6ae32e0b974380450ba9728043b8e88bf82dc21cc8201432510b0406a9e543219065e995281a97d54b051f98cb69b952c1eda6519042e990e01432651b04052577f0a077c77a0cb7538042f060086542059b59a48f402e15101cb7ed6b052dd3ed6530904ad89b1b801dc394bf007a1094956d42c1bf42d42ad2ac2b00676291e02ac8d804300fcb988043fb6e2010fedb78043fb6d2011b9199c6d3594e81b7d653a051c43f2d0e012c8b88806a801950d410a2010a108c3f2e1e010ef1af0ba974805ce41b43a86d82a1f7fc6f06ec301bd4b12b11c1ab1d0e58ac12ab229eda6219042e1d0e010b800b8732061d298ac12270fcb73805ae06802dd50a01542961b07995086410ba95480419c03fb4e70753108040194c5410e17b44e072e1751a70ae589fcaa47fc8a55851f41d0c42010065211059fcef43faa1e01543621b05a851fc1e42e14c201276a10c6410d2b078daa7b650864101d6e10a81ea8421905aa42e10c201ed9642904ed48ac072700a8645047ac2e190e01075430804ec403e80b07a34af6fd16417806a0fed6580558cccfb58c8641566334071ed96419054b4b385cc1e82ea1d2012201ea2681f400d6435059eea17592c11b6 0x1772b7da53a043eadf650a81dafe65a07f98c4241d94e63b040062a54e64321907657992c1015bcdbdebd9a44bc01b012156e7ae36e0139d389e1a1402e49ccd6b32710fedb38045ec321cc2014c9cc6b72ffb6281cbfda8a048fc3f09ad7a55a54b46c5eb5e9de8c5b42f8d956c4e851e42fddbc4bbb6a486410c8743804fb439a1d2a4ac1b3d852a0550e58ac17760fefe6421907617992c1012d92e818672f10b31272481a3233eda9549042e550e01012cd2dd2f0f1720aa0ff060996062396a98ed643290418616fb2ed009643004f0ba943804032e61010cb87380559149c7bdcfd670591827f36b3674f71a577773500a964105ca990681d65fe4b0543f4fe43219042e9cca0172ada7e43b06e369ca81004a06a44b5eac04a907d0f107b07a7f80720608951ddc1db836ee27857c0a412707656b12c0ab56f00b873004015db064ee50ab0d9bb5950a41075420807b5908241011fce00d6545052c5895b9cae56953a46dcf3b32a7d65ed4b07b5950641008732607b50c8641075410804c9d506816ffed64109052729641a058a97d43b065e994e8166deda6549040060d1d841bd7e404754710674a40bd6626a827c5781aa4f8cb9ed6b04ddcbdd59cf7216e92ad12632d32b73972b5e938210c82010874328043210ca012acb74d53b072365d2810b97428041a83f2dd2013b6)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x116b23601590183957f22b167063061e88c403b659c157a66e5ee7c7c858c7d8591cca586c1060c405615667321380bd2207818e87ae77a77636c16b0bc1a35a0061a07a1b37e6995f757e2a27f2247dcff8ff0182a0cb832805fed65777373cdfee365d28100ed975045128da6fe5b052a91f9ad1efb5d394ec1b8d742a0405633775f07eb1f04270ec3f57f53f70608d5dc32e10e0166c00ed65304ca5d2994e812280ba742806e369d28100fe65505285aac6b369f94ec11aa0ab014ecfadee4fbdfece0ba7438043903dc3eb69f952c1b8da73a0431a70f90f373a652a043c400f946e0f87ae5720a772a651a04053452b33600ba970044a83a0da42f4052912c20da07d81b04a54f805282b72b906d1cd9c7d44a0ad405fe2b8187d32e3f9ac11765f900d801897f07c8ad84017d428078c3ec3f1bd41c858cae4accad46ac1bc18e406306200cb8760432e1d2010cb87280432e1c6010ee2bfed9632904cd11a8970a151c1aa84fd9c8816030d27c3607bc162b95d64b04d8c590f9c596e5358ec14e40cb942804e400063d9f984a4e98ec06944b0300d9645044cc4b9ee4032233a1364e6017a432dd0e0152df6a52810e4b7da95a05bb0ad1199a819e99a19d04dadf69968100743260432dcca01b7d953a04cc9eb8b1373ba1384b8ed9610907b69842413fe3ec943a61b0650a986c1 0x1062d89ec4d0795880ab84903f6dce0162f2b33e96b323e07a0178c18a847c3ea06e0fdb838041b8ec4eb4036e58c106e0720e3464466061b8187a27307636c3383ae0fe87ba54a05dadb8401d0c081543a60b0654a986c14e0ee54a81016ed53e20660772237a873850d98d1019791b40095435047d1cecd78b87b954a0419405b85b4225735062a418c7e8010c84c134480c0ff2a02875fb6e592412eb4e73bb00da653041c8306160e89b6b613a954a61b040b8d653a04373301fd8e81cc9ddb8e65b0405af72c681ac18a0064f1ca93887a4de9ad832e14e016ae36a568101ecc7312fc05b824f3243ec1b00cb9738050739542a040065cd6d418f923a12612967243d0c4060ac61405a74818d6d07bddd0181337651742a060d061360e83322fc2e223967146043c161061b0182a1251280cb95380432e5ca01729541a07b6e5524101688d38dc4f425060bfb6e586414a444db03f6e12015ad061c4a6fb432751b04610ca853b687b953a05bff6e7996c1015e04cd9bc8b8eccedd0cc321cca0117712e060c8ad8491390584047d4e55612e5ce8112912700c8744047acc8c7b005770fdb988043f6e1e01364edb962904fdc182100db96505febb6d88641db9ed6b076e7a9ac10fdb8580418b3060e81836743b62b050dc3f6dd2011ffea65219076df996c1edb732904baccdff9948641) (cond (Nat.blt j 12) 0x418b827800c732404031d090142ac7da63a071f6d4e81c7d953a071f6a5281161dbfe65a045a058bf98c8641273c7d942a042e50ca01164018b9bed8a8d7fb68ee5b7dc0602e7063f49d81867063e418f7063cc18ed12c245bc4c05ac01d4c081143fae1e0117317b00edb87057c8bd0bc0ea1dc9cc99d8be92b92c13a9be818b8063909dd4e05c08c70f614a8117016e26b0138973f84260740b60ba2d3a12b12b818b6063883842f85b8dd0fdb6e7992c119ca60ee50a8113701899bcd36001d50c01436769950ca410bd0a81cfccfbcdbcfc42c43fae0e017244a6068062c019c06225fe7ef38eb4f4d050183b066941835429c8d654a0489c2842bb6e7e9ac1db9fe6b042e058148928836e1d201062ac6063a418bd1fb4e74a91fafa65219042d43210c2012733655bd6fdc3d972a065ca986c101dd01ec6a50c9de1deb6e7d96c136384b953a043fae1201017d43fae6201157fc03fb6c0114ab08edf80196216a6e620183842c062892b01cc18b806c3fa0ac0db84380420774bb07900fe06804c86accb005f007b0ac00edb9704200226c229064f405ed0673f40780a97ba4c18b8062c929826e60cb01afc9f81831061e41e51bc05eb5e70760a7622062c818b6062f04c8794513a0b873080462b3339950ca41776543960b048d07b802aa062e04851b9fc1cbbb6e18a41061bc05e6 0x430f01f466a57592c1437061fc7c404221a844486e5358ac1542a61b04193c01a99a899dd02a24e133145e9dc9c1a39529064cc1a332f30ea069a018ef4adb9d654a047988d021d0c2012a342f0679818bf4251aab7d654a043b6dca010edb738047065a0196673b952a04fe60f2e4a811d8e10e584281b92d61b07fb584241019dc1a282e84b277c068f418265ac136432961b047f08e432e50e01063f08e4fc9cae546812406736786770edb98804ff52b4cb1acc197b06194feddddbdc1a294f90648c1a232e30ba4af6bb067d51ec1a385796b706084ffc7fccfc325cca010ec1e41393ee42284b952a043b6e0e01064a82e019381f80e01bc26c46a2360c97438043d088032d0ca012e4267951a60b043b6d0a0142b951a04006298183a2f006d3b607207362e074019c51cc18bf3b373b124fe651090418e04a44a222000541010421cc4201087410807b69cc641fda7419046e84c8ae54bc7d0066666a063a11b0a8db992f818f2068b1d994e818b400c872404fbcbd8bc84a53f53ed1f44b41929063ededff9508641084c04b44a84bc6dd6b14b0adc7c4ad806634692a06e34bb063bcbd13e4032109014fa00c83240419250689cbb91dda85d8418a91b2369ce81c8da74a044bdcca986c11232b11fc1ec1fd016846b418b7c8da72a040063cdea4a840259054156c5645ec476)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x15ef62762927b3630a222197ba53a048063d818e200cb87005b94807f609d83a1cca01061c99801976462644072224edaf65b0418e7a97d64b041a0abc5b8000b972205c16c1ee01ba9fbc1ab062133b5ff5e746506006ab1ccc1a6d479385d21ee94e8152a224d6432190418c18e13b5da5e64b046a079ee3694e815f50edb8780419686ba0b2063a31f694e81001a256ec6b8062d0f8819b8768069e95a8197472c06998029d90c13782651ab57f57b26c1af066ac1969327641a042a818382391af01b95ba4192d6b5062c4efc19b5765069dd59c19717290698d3a5494de9bfc19e73670f73af10dd8997597992c11a857c5782671ac066a01966fe641090418352670a72361ac01eb94882f5c981a604e6762069d1f881aa3061b10e11b1300c87340459888559579419796968c19a50c8320804990c9d042812006bd6b9390d13d01a6a722068f1389ef81a7f061a01a019c5e6e7594e8127a3675cad4f336390f4c5ed17723e27b1e7064fcacc98dbfed64190484341ba0cb932804188ca550681329610a05506982c170ca504281b94d61b0406b01c884c85be41a334b97b5060fc4bc7f529c485cae50681237941a60b0406ad6b14280ed653805b16c2caa42e950e01068f002550c0172f064cffb5886415cce1eb81a60530064e8be83c5bc81a2c065d01972739642a07fb590a41 0x4601ce019fd7b95b30ab060e41aeb5bb067945f064354af0aa066f52c438020780755fb0649438c2c82b019ed0b101cdd2c0ca5091df01ab6067f17d9ee01aea067f96f819f6150d13a01a61066f0187a954b62b0419f3ed64219049e9b726065b8ee30f654a8126c01ccdde01ab25383ad4b47b406b996d819e0060d03b2e6201652ac9ec217617f0b37019f901cb5ec81ae4060c81af337e4fc664331067e16e0073172c4637b106b8d6cc19bd067d57a4a4ef063fc19f75b73e676d77506abd4d4ea81979068f01a6a3e24d0b50a508525c3fadce01414fed4219057c470ba952806df2a5681dc95219050b2dfb256813bfec9fd6b04072043b7a906aed6ac19b5067b5787719486414e676c06a9979819e8060a003ae98c1068c85aaa57b52c1774063d818fe00fea6504826936d0fec98806cf254a81c95e64b0407ed6fc0fc7a106acc1a2c066e419b55a52ff7394eb3a057b101cc18f926d7b801bede801ab25a2066b019e45b83b13fcfd652190419e55a50659c1a2a7e22fe3a04e9ecafd6b055e018f607076c26a5e07b5d6542190419b101bf019642363b1760069e9480dd49e91f12a844e626a2fb3e40ecb73805bbf2fb6a28101be028c7ddde41aab57b06695fe44f01bc4f4f8429899d29407e46f76f30f342a00dc653052d418e547b0a573b069d53ecdc11dd1b5fdc1ab8) (cond (Nat.blt j 16) 0x4ca0fd84d0337cd654109045f8394e85adc07ba5a824e80f9488c0069d418a1060841b33623068b541e47e506bfd2cc036e98c106aac1b76069a81a64069818a98e18f8210c42010784300a100d6525054f11e803b6994100d642104197006cd654319056846067f43065cc1f8fe9ecee31952813783ad73a01dd15fdeb418a3a9c654a04dcdd0e546c12e33750f372f5e9062dc0771182ea5c601370009721105d0e54ac13717ab3f20ecb838041d5798196a062c807a5da972190419680733b806db3c972a051c4076906af9ec81aec061b81b2f3ba3736a05b80096540041a3774f940060e1d9ddb1ec01aea5700c7543804f90599fac1afd5f33f6061ad7b419f7852a61b041b2b4ea5c73b636f534659f18a8da032dcc60100cb73204da41a2c068997b19b819a643443a06880ff43ae1ce012b5c7da95a04aabf59086414f34e106c06a3a573913a065f4aa84ec0763451812e82d5ea01ae256837c066b01b217e4067a01864063b96f82d881ad06d0bd0065413042b06bc010c40410b95428056842801f52e43e0192d0eb0a40e80b40a64e70cb9718046d8025cc4410b62fd7210e3b93d61b042a42902a00060a4183d7bd06bbd6fc19e91a0290e44e1e841abb5613b64bd2620688c1a21067ed78d7ec50db952804a902f1d2e54a8133c067cd09c627f06072b00edb95041972271 (cond (Nat.blt j 17) 0x11d2fd7a41a2b063065957e418e306e913d41aee46d3be27d5fd4713a13717fb1693a246232fdc65109043941ac19ba01ef179c1a290610658d7dd7e41a35061841b73663069b418e106e8838ff59442413740620d1a8eed9e9d0e586c137d36d37e01ef424ba0ac7ec7819605f6062f81b7f6e07fe3663a037437a43023f36b001ab17e174193f060f41b6f63f069a418bd06df9afde46e2ae1840c036e9c013674a84761707ee066b8013fb594641066990b57801a2268193c5f0062e81b7b6ea7fa08de4de03ec5f45ec05f136736827e17b001aac7bc7b77f860193a64183806da98e81a644692a937a3600688018b806de5ba17c00210c981069b57b4ce1c85bfdbddbccca8db49f41a3173a651a05f909ec5b4e9c3f025d0ca01097431807d50c424137a11e8fb5bd52c113cb9d643a04047c065f11a85ac07ae3c19315e57f306cb56cc34ab32cfed654904cb8dfcba0cc51e839c07ac7a8060b418189cd064bce943fcbe5fc41b2b5b13e532b2418ad06db9af578ccb81a2f7ed06ae01ed0b1eeee7194e8118da8d88cd0da4cc8332f228fd6410905fe42b819a301e945202b41a419a20b931080418e5062f42ea4ca010f201e8877eb06c956ac18a706da01ab232b261fd65419050c02a5ee8197e0018711419275bb5bd062941b666b561fa41b235a96a7064bdef6e3194e814323f5 0x41aaa321ee54a810ecb87804006be5d06495bf42e9199857d5ad067dcff419a35673819a5062941bb76ad4ed27706da169429819f90a906d915ec1be672f22b3201365b12650ecb72804ec8874ba53a04798032dd1011b1b4da73a0437f12b6068ac19edc4db72a04a981ab041cb80063fc187f06ec5a841aab2625d5d41be0721066a43b6e12011af3c6a8eac1ab44701b01ae00182154187d06ebda956953949bc1b6057d067c42c8fd54bc49d6ec19eb5a1573063f41ae33701a83276f543e065ec02a5cdc1127932a61b04e00ecb93042069f0bd48804b44ac9fd69019e67ea12817832a001aed07a067b41f510ae3f106ed01abf434621571063e5bc402950d4156e00ba532041977065d50e12fc187706ea59e41aa306ef40150c5c10b45a606edc18720087324061ee4ca812ee00cb8720432e1c201676067c81aaa7200cb84280612e94e8137fc8da54a043f419ed4711ff1b5006564061b818ee2690cb9748047ce5d298ac100a9745041a6d06a8cbe9abcbae52e94e8101f91fa0182d06d9d7b418e906ea93ec18290696f9065ad7fcda81a6b15b00c6545077195064136a36bdc6410904db0e8cdb8df1fd02d0edd3892c990ff32001f91f8018e506e98195bd419675fb3660699c1825253842cdfcc272f72337b3a236d0084e04f606bbc409fe07066f030e706046301ef83))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x10b74328041b2300b754405de17a92bd3ac5b7b2bd96c1fd632190613294e814ab0ec84280480018600619534604ef07d0fa063941bf76e706cbc1b2b06c949f0ea17f65432905181ba91a53e57c912cec89e81b6052c739620a057b52bb6a7d96c100c8732043b21ce01167ecfda8a0529c3fb1ce016a6b3c752a071fb59681fed6209040060d418390720ef06c909c418ba30843506fb10d81b206e037d43f1c182a1e4064e9af01ae627d06bf96c17989e879cde83a1d0e011b527d83ba52a0578969950d842c15af069c46ec6e06ea94b586c17eeb9da54a046f00060d13a57896a81a2047d5be47f3744fc2743a2001ac3a018b306f95ad41abf6bb064cc1b725bb2764fb2a506dd8606bf41af906bdc1af126a6b9973a62b04e816f832a85aa276306fc1ab406088b9c8e01a6ac3db72a045880060bc1a039418b0543a62b041be16b96b75b74f72a106dc95844e57b419fd5b35a55bf06ce01ab3065c4192f5b50c6e46f5ffcb90b841a67067ed2c455772332347ef23500182d062b81be06b60665b64f62a006dc41a200e34265601385ec067f16c9690192e06fbdc991bc19ac066b97570196d04e65ee952811b71b81bb7fd2e21f02c1a37067e71369ce81c8db74a040310c9013b906ae9b7386800610be46a064a5c856c53c418a906eedaac1ab506da09b1c5a11401cc84c1 0x41b6506d8c5cd8948d2132e4a81061908b88bc8c000629818aa2038c187b235226063ad1b51a03b5952016b0066a81c6b7b86c021d09810874208041b2a00972130435ff3a722e429610a048b08a81b6a2292270018a0066941925070ddc9c1b31081c274aa2e80bd13a068bc8948b518c8d51900061fc2f04e57e98d01924070d819a4071951f01c3f07252e06077c7b64e506888cf93c0306a881a704bd52662e2b632906dc95b86dc18c9ccdf8dfdae1ca1eb9da031d0ca0106cec1b213b72702733b200187d0ba13706689e77a0ab47a0688138c1c637b47b25f8061c8b33e210c174e42e206ce8186407d37d0b01b97b0061d15f9d9ae3654e811b70b10fec87804890c1ae0b176a069d10bea5354ec1c8ed94a042ea50a01942d61b040061d82cc18fb070b5c8c42ed06ef97ec186b1305d2f0197b7730694765f1063dc1c23070f1aac1e4dd432dd0a016262c1f41b300ab0084324040061cc1878065e01c3951ea93902c04b51c019f64b9770066473063e01c2a7200085435057b589dbe418f306ffc1b73062bd4fd7cd884036a54c155187b67d96c14b8cbed98a0486a40724b10b87428043b21d2010ecb748057fdd0a586c15f0481b224f60fecb48041aefb4c872a05de00061a0186d0a5065b41c2e25dfd2e579c1a65122465067ad2b9d941c28062c41beb67106de001d0c901) (cond (Nat.blt j 21) 0x419c1c2006ff958158c036e15010cb8548052981b3b06ed568d3f99941a23663062bdbcd2d81c76068adbad3e01a41a99a4788406db43b2d0a0106b06a80187c0b4320805580473f001ba2068d81ca2068881c6e06d881a2000b4324043066ec1a7d079061e41a54fad321ce8173c0018b07e77bf5210680740670770018b4062bc1934071983b11070d9ae9aa92e53c5988206ec81bb0063b15f18f8ea12c98f018d2bd2c01b7e4ed068c818a80731bb0760660018ae401c354b80eb29ae58a4193307195cd41b3f73b066cc1c747b5068f4c94eb41bf663f63318506df5eadf8c7982c50d11995fc206e8c18a306af41a7f12463d2b233106cb4ce07cd1881ba17ef2761f40e42670a85250e30aa2637e906d8c0062c418ad0ea064c81c6473a32406fd58c98a05066c8406df1ea82c193daa0985ae0eb18f81c344b7071cc8f07d52902d43b6dd201637068bc389906d9c1892b03958e58a41aa51bf3e1b4da53a04ee82c80062a839c192f07185cdcc841bf262f08c6b53a963b066bdcc41b3b070c52d0bc98fc1bb806ccc19f1071c1ec5ce4cc1ddd2acd841b7306db52a91895ecd9828098838c187f62723c2f30018a9062b419ae064b81c6073006ce8b070c12ccbc439856b45e01b866c069f18c81c6f43c23c008743404fb48a4ec98dc8a81ae706ae41a79061f48dc8ac8b08a03 0x12d2ac1aa306ccdc9d5dc1b757397374af4ae0a973b06edd3f0a00da655041841a7606bd0036a5d41064bc1a2b18192d1ed5b51fc1018673e50c97428069d354ec166106acc010029944c116256d0688d7f4898a980063d53d41a264ac0618b699442414ad56b2b04af4b1018b18c04b00063d818f2063dca84ec81be1073841a61072b41ba1072d01a730a1072fc1cb6066d9a9d50ae67728192f5bf67300b8742041c2b068f9385d2e14e816fb7795385374ed06eb418b706abc0194c4c106ae8182606089ff15814e53f59b8036a554107e0b2da53109041aea07e07f5730aa0ac0ad0b4ecfd98a054d403f65941fd63109040063b5b063a49e19d0c00b974204ea01caa06edc1a6907733f29bcd3941ca8069cc1a6b068f5ae5bf43a0fa03ec8902894bdec6e369968106e9018aeda6320904606afc1ab17fb7fd7f93a75370fb06b0aa84ba63a041d96811e41ac0321510106cc8ed65a049b148c1b6a5358ec106b007d3fb698241072c4183f061ac7ece840441bae4723be6fe6b0069a8006389026d66937e06eb41cad068b41c7906db41ca20668802dd5001078483b6d5201159841c41a040c1ab53e8068edbd4eedabdab7fb699641069997d1be83d00301bf20689cca9d8daacee40062f96981a26062c9d887953ed9b00066a418b8062f41ba70729c1a27071cc1b67071e81a39)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x5bdd2d5188cb97a41ab57a37a7061c7990c824147d06f90cc8cb800b2074901d22070bc1a24074bc1ae1073a41aaf0054217041d90ca01073e41bed063070cd553b4ed221073f81ae906b8dbcc1ab372f5a90096435058a8ed10f12c10f45c4ec9dc818263ed0f70e05a406fe8031d51010648c706cfd5ed78f1f65928132dc7da65a055e91ad4f3b698ca4146b7b494ba63a051b31f6e528143c3bf322002a01c25073e0d533073d81aab06b85c9db070ac1abb5a162343576b0f006fcd5f45a41b3b06ae41cfa06b8c1a39edbf65b0418b2542ba1b07236d52814e784db53a045061a418651670ed8428041b4cfd7cbe98c8641b9fa65a0400a04c1abb073c0552b06ff41cee06a8c1ab96ff0708c1ab35795fb42d763575063d6586e82c106bd036e58e01edbfa9b04007c064bcf06fe41b617355a556c4bd06ad4196b76906e8dd9dd941c334be4bc0b757206bf4edc1be500b874404c664662668445881afa061d81a2c7fe0d389680b94ae65cee86c1001e41ab45a221946e82c1edbfa6b0436d9520103b67e9ac1064bc03e99541fa65109041abd5772300d973280400648c1c018fe0c1bf306fb55e41aa97294b173d4fe064d41af573b0ab06ee52c9580193d070941913a0f881aef5a5061ac183f069d52d01b7d3e1c8d742a04f88006e063f01920064941beb2ab3bc06fdc193f 0x1071d41a018795257a57b146753226dc7db95a04653900a410307fa90424106dd3657a92c1952ba1b049f8026f954ba1b04ddc1b70061b990a842c10018be06cd1f913f0bb90cdea0bbd4c8bc04001d660619418617e3071c52a0bb50c8bb818f75ff2ef651a40b069950424106ced4bde9400660f73f553306a836994864156e22d06fc4186147a071b419bbf543219055bc1b7ada6f54b055b40158070c19060c80066941842ea10e0106dc01bbc075d8fb41c60070f01c3a071881a63060e8a527eda6529041ca5072d9af58959aca7716b714025885410065213041c2b7ef06afd952886c106fa1e98196e4283a401b060841823070ad2fd09d0cd5ece8daa46cc193f3a4972ba0b0418a80c872080400e9071b1da04070d01c32eda8429041c7d5fd081c7966343306885ffc04741a97fe064b8c00398197454d070dc1c3d070fd1075c42e994a017645ee071a01bb02539836e1ce015e663f63d00edb85042e0c4201072a81ca8673067ec19bf67d3a9367062dfb699064111fd9bc003fad94153957806ffff990ca414b5061f96c8da12dc04b85bc060cd5d407f606080025885c10094213040242e8519ce578c1b395ae061f4187f06bbc18b95be2ae6fd3345bcc8d953a057b9ea1eb1286990c864195ba64a0400b6142e994e017345be06d981d3c06c91950c82415a0061e418b3) (cond (Nat.blt j 25) 0x156b33d4a20db9538044062d018e433d53c181822063d818e806cb81bbc7f6654a10b04c9d50281002d45981b7f060bd1f8ce559c1c3d0e8071b51881de36818dffe1ee9928106ca8181fc9fc15cd5f033390779cc9d842816c18e306edc0062e1306706ed800b106b841be107395a076e16e9cbc1afb6bd06ff41cf567706fcc1c2d077ac1cbb072e41cb35fc062b567fb06bb4fc4a563060ad3dba994c641061d1ec1eb01d230fed8780431d4c2012a806f8819b8401ab17f606ec81cae06cfa18ae86c1fea421905ce190a81c3d862a0761ba92c10019f07f206ee01cbc076bd6c5c981af2073b19b81dad00a65110402ea1c017b84690c1c76061a0183a069fc1b287e496ba41a04196d06a56c002901ab47ee44f9018a006ec81be6070800294844147b441b25073d81af9874ba2b061cee8ac106ed5efdef41c7d52127b34ee100629d580206e95458ac55a13480416653a10b041d904201062801c24dc9641904006ab14811a12e8eecf91eb819ae0af06ca90dd84281437520a0418aa652a10b041b7d0019bc078641cac06ea01bf4062f818585c183e071a13073bdbe9bd9a918f834b64fc0c8742805ea50f018a36ef071e5d001d81caa54183c0719916f863c073b5a881ba66f4062f01bb806fc9f8018be3b6a6542190402995141311b194a906c1073981ae906e9ca071f41c7b (cond (Nat.blt j 26) 0x5c9c467b56166e063b41ceb0dbd16b4182b060e41b7100a7411042a0193a0b200187353e066a4006ca0186006a99c901c640729819b2c2da91a041ab36bd46d06be81cf706e9c1db7070e41c73071edfddfcf0b6586810686c1a419ac0688019e40678802a440c100a9403041bf806fa01a018325a6081cf606ef915c000c7322045c3d962a041a018e506706dec50690709419801a10f006c801d24070c81c6c07906ce81d346fc6b6070f119986aa060803b4032e1d0152d5a15fc06cad2301cf9073c54d018b90638f0f6a4a817ee7ea0779002a508417c18019f706ddc1c21fea62190763a99681425101aee060cc182d073ac1b7b060061536420a0418a50a842c106006fb5d003a0b883b01b280c74308045c419f9852ba0b041b740c752080400e41750e10778c1b2e6f07f457667e06e919a41ba6065d0197606dd81b7847adb8f65b0442bd7bf0e9533624067a60ee98a81231f6e0e81001b3e060a19801becc7d963a0419ef14016f0be06bb81b286ea7ee4fd0bb67807398021cc841662065b4400c753404ad831cc820106ce41823067ac1be7002e85ac1b246e67ea56c674073898fc183e0b7065a81cfe6a006fa81bfc7b60e02b952a63a0ab06de019e0060e82d4cfd4cc2cc0067f42e41ced06206c8db941de006f9c1be9075bd789cdc906e8c1b770718418330ec47c6b2 0x71f6e128106dc8187c32e06dd11d06f8186406a57246e06dc01b81a24069981804070e0006d8c4cc1d67071d41caf0738419019ed585101dae076b01cb70729c1833060bde7429429819e932d068f41a21068c41b734731317c9841a651bd067ac1c37070ef0f698a81852ba1b041c6546b066067002075906240069cc1a7706000ba706043bc1d6206aa9ce802e1c081076901b77067ffb69942410f5001c6d06294021d0d810087431056941873075b5bbd1fd5b81bf312106c066001a6c1b906ce01b37128641d3c070e01ca47215ba06a98183a060e01d6e6ee1119ca06d9019340ea7a6066f13d019ee47006ea81a2c068e81a34062f1481bc42bddd93f19a02c036e5d201070ae5cae86c1064e11bd3ac1d28006d81835074e41c35081cb1061bd6a4f95e8c1a370e0006d41a6812406cd01d381c56fd06a881d6a6ea060d01836077b01c32070d01c664645f10b12fe7a2066e1690ea13b56a019ea067e10ec1ba600a6403042881bf7073fc2bc2b97895cd3980259050107e0064103042c17a01c0e981bc1b0193106b0709401b1069904801b2f074d1be41a7e07599b981830070c01de406cf9a819e17b401d90c01321073f5df568c2a93a179c1d27074841e0006cb81a64069886bc19b8070b81cac077a001d50dc106c801ab906acfb69d5241061901cfc6e2c2da71a041aa9)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1066902c81c2a6390638806402588481075901e6c4ce4802280629d8a5cc480c1c23075956f81967078dc1b78da94219041d74005d48981ab45418a5627063e4b9cad05c81961064fd4ac1d7f068941bf1063d45bcfb616e9928142e0c8543805c8c19e9070bffb65864106eeb23b6568176b236005c05b9bd41eac075e8cd8193a6e006ff0006aac8805bc1cbb063ac193d5c1e6e07aa48729061fcfa96b5884306eadb6bc06eb420729c1bfb5b66bf007fc5b8e072e818ea079b76e18ca41641bab062d4193b07984187d2e00699402a4854100a9213041e61feda6290441e3963da2b0441f3074d418bf19b947068e41d4006aac1aa406de05a08401ea26b3063901e67064d90d8d06e881bea076fd24c1ca050abffb68864106e96e1b68ac1b96da2b0418ad074c41cbb962da1b052903c7fb6842416bf643a10b04006a90242f560001a7d069f01b70160071c01d743802610c41062ef6610ca41064b06078f5c901b28079e3b650ca417696a8117ddc995f968c1b73074ac1a675ec06294182b474069a56f5ae43653a21b051f01bbe0629818ee57a007b04edbd4186b5a057906ddc0069d81b6a1eb13a075b88064a01b247660729a610c8641074ec1e2f062d41e38071ec1cb5072b41839060d42ac2b01a6300a621304196e06f881bba071b1cfa18ee8ac1843ba2b041ac02190c01 0x1077e01df6077d01df200963250419e9db65219048594c45e002e995812028c89d4b41c3f06cb93da2b0419260cb930804e07add6941836e548641067b03675006543704192f669061ec80758d2a8006c8c29019aa076d09a4186057e06789007e00a652307b69486416724ad64d2f2654da2b0594b686c1075b01f950e842c1001fa52d94e8187cb94a051f01ab8439520a04c163079006e81af907a066801daa23f060d818ec060c95d019b8168070c018f85214fe181d089dbe8183a079c01964159a818fa00a9547058f51e42e950201062981ab40054301041d3513947c075200076065f01da623b060c95c019b41646594a886c106f442076c41dad065f436394754a00628c1ab1141d3307347a1801b4074239060c15b89b94da2b046a91fa50f68ac1104f818fc6364720628250e842c1074bc1bd1dae4b686c1015a831d50a011c03655141062c482b22b11cad001ac0094325057bc0250c081469a654309044d4e8d592e57692c1062b1598ab4ab01930ecfdb8a04abb1fb656810018ff065bc1c6f076bc0235064596ac18b41a13ff636381cbcb8da94a045065bc196d539076b47f01c65feda61904884cae98681066f432cc8201063c0fc802307c1ceb062bcbc81a771c1e750678c19e171b819feda41905c1f7b84da2b06e1b692c15320cb8528041d750085421041970) (cond (Nat.blt j 30) 0x173d06af8006dfc1b7a079941d25066d4183406eec1ea3075cd2b018ad063ac1cf51c1bad7350778c1be55ea3ab07884182d06eddcf41de1077bc1b6b2c7a01bf96fc3018af7fe725feca54905cee5f294e81a97d53b043b25ca01074bd1c803f59541008d41b780f55e4078fc1cff066bce941dfb737076ec01d0c8c146623f6995241da6541904029950c11be3e8060ac1be1472061dd4801b614a0da64109057bc1ab26faa65d41b0725bb52c160006db08b43b41f60da65209041a2c6bc076e07a7550c864172eda9f54b049d8182406ab81aac73546b3e772ba9d643a05cb4ef13ec186f001b6b0e82284f60a52ad062901ebe7419ee077e0291ae8193a062809d579dda1c0043215041cf1073941ef55e555ca4ddc1ded06aa49c4d3179c44f24f16b6db96109050c9842c100890390aa418a05be334a543209041daf1bd0043103053f4025cc4c10d2aee4f686c12c2f81ae4002fcca5502814ac168b94da1b042ec00bc266feda519041d36e55064100eda4507fb69024106ca06c41ab8fed410906e7694e81b95d41b051fcca544281002cc7cc9e0186b07aa41cb15b1381cbd5a0061bd6b419f15f12911a1b96da1b0510750b006b17a5ad739520a040254808117c6700cb9208041d7b4a950c86414b92fe007b49f82b49c818ff23a72d061a418655a7061b419b3076f4036e59c1 0x41d76064a01db60630c2076f018b007d001be2101fbb06cc41fb607be81e0bbc1aa1060e41871073cc0162076901e2c0c1fba06cc01d78fedb869041d6d0738c9bc1ab5060dcb84aecaf018c0072bca801be416007cd9e07aa81941e6e07a075a81d3e078a01e260789019fa061e5e88361cca01061c4fbc1bff07ec81bfb079941ee7076c5e063324078063e418f7075ac1c25455b8b998f654ae82c106ce997ba22b0ba6d4d01bae0db9438050398f450db6438048283b654a01765fed96490401392b4fedb64907e990424100b964105d80013595db64a04196a641ba0b0596e9068173c0f5c96da4b04006ed01c7f270130079e81a81d3a077d019ea3e0078d8186206fb01df6381e3e061a41bf007ae01da23d4069077e3fb6e5a412f4063a54f9dc41d3b06cad42b629eac7f02072c41aa306ee4b2ac109188004b81bf406bc01aec295a65ee90e8197b543a07e90c4241fedb5490403e9914197db53a04a983b65ca01004989981bb0077c8907906ba0df836e5ca01001ba8071cc4901e6e074b81de8066f8183606f801dea0076326041e31060f01be307aac1d75dc962190466c1ca4fa6541905952e86c127b0db65380400fe23e077a89ddd84006e848f41b7c0799c1d27066dc183606ef41ea53ad0788d2b9cfc01d0c841075d018ae063b01cf6201bae73208b077a1273f7632a8)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x58a1388508c8c2a18bdec01ae407bc0000dcb61071f6d9681067b41e673e90029594ae86c17ab06afc1eeb00688b889101ca4079f05f01d2406fe818ee063068f09881aac06ad81cfa7202fd068b0036e580162111ca259368ac1101ebe1802bf17f072841d210600798c1e33066fc1cf75ff07cc018e12f41c1e2706aa41ab3962ba1b05c9402e59141964ba2b0650ae86c107ae40073a41cea06ff45e8ae81bf2063981e26581ff606095b5d6a1317f073c81a7e074f01f2b3c69018bc381e2e0788019ba63d5fa2670ed8738043b61c2010788819ea06ec0fdd4cffb648641ecbfa9b044ec8b03073d01d661a207ac1af6e1364ac1001bf71745a2637067994bc19ac0cb5438041beb062fc19fb068cee3659281b5d964a052ac182d1706b8c7edb5a041bb016e3b7b82da1b05cf2e0a81001bf0072f45b46069c7fb690a41075d81eb4201fe87f717116657a06f9018b8077e0d0a51651686b3078881df6066f88e41a3252773e079a04c2e0f68ac113013307a9432e0c2012201670084302041d39167068a45a0007af81beb06fb05a15d81be900dca83041eef076e41bbf062cccb01f77078bc1e2d078ac1a21063fcbd028018a0739665068941f7f0661630e2079d45841a6707280029084c1067901fbc76d26b078c819f006ee15980072d060076322041bb2076981ba6078a81e28 0x107a079c5edc75a01aa27b0c015084c1076d11069b003cd1e347606fec51a0079a41b55f81f2307bf41d2606f4fd061fdca9d72e0a81070881bf2b82d91b07fb6442410091bf7b1081d61334101e67001ae406bc01da676507ef81cfdfa94219041efb00606b881ff046f06fd06c81d7e7ae06bb9f76306006106207be802fb187146ec1ff1074ec186b0768c1da700a6215041e32064985e4e90dcd5d41d3c32f741e620053aa2e60043a92f50033a80689c008e9c18b0001c39070d01c38201e2d07db01d2f079f41a6f063b842b107b941abb073a01ab7072ec1834073b9e981a737a7068cc01d50901da65429041e7f068f41c255b3001f28070e81c311b22f2070d45078a80372a5c1071cc1f686a007206bb41aeb06bf41aef07be41eeb720062fc1b7f07294cdc1c6547c7b9da742190419380bf078901e7cfea651904395fd9785f94193f071854c148418e9001f241ae2ee06f070bc1c26373068063e81f36078801968541d30072c01c3835e801a2006a882801ebe181e7a08ca8c06ba81afa06bb01ef65e010485098007c8c6b4bb45501caf0709418f931dfc1aa107af419ff07f372070b819c1f35077fc196706e328fedb659058cc1af806ba96f836e5ce0197b654a04007bfcba46a50072ac1c21063d4877b069f41eb9071bc1a27070a818c1f31077ecb00dc967041d2a069) (cond (Nat.blt j 34) 0x1061e01ca9008542305efc8f00078d41aff0054210041e66001e3d7060f807bf4006b0a3c0207307006df970ba06484006807edd8642a429c1e6107fcc19bf06a850078fc1b7d301cd2e12dc1c01aa54b65fe4b9064fd2e81b3f4bb4bc7800be22f002f48ec02703e5002ef23699681002e509800b80659c043c3a6010ec8dc00b206ce403a8060bc00b0070dc00af536410a040264072f00263feda6490402610f6002a41db4002a01db500df81dba00df41dbb00df029d1f4037b0a6064dc023a076f002391f8008e089c0237231008d98b402355ab001fd6f0007c078e4007b078e80371072b48e40370f64321904036e5e600db4d9c007736c063c40074079ac007536a368008a489c0072ad8d800715e2001c1294006f7a3001ca3062b4006d561001b1fd0007294193a001c7f063c000728c192e001a018a000fb81867001c7b57300194192d00191ad00071d003fae941007dc03fb6541007d403fb64c1001c767e401c4a401b5a101a0638c0641872001d3e66d0152f1001d3c663001d3b32b5560a0e41efb0a1941af11401d50d4140187707599da02e1d0201064d401d50081076d01c300079d3401d3707bdc1aed07ff41af9081fa21be07cec1e3f1a4076cc1f6707bd41c31073dd8f9e9ddb81fe7074a06c81f250121e6401ef606be01aec07fe88e81f7d0eda658041931 (cond (Nat.blt j 35) 0x402ca20e1c634f068981aba079d8197e06de82b5ad0197dc85d64b042e83b214e01071b93f81e6000606be401c1aea0080b7008081b780080a80070a100606b00507e00407f00307ab800c2cc0081ff6003842fd80be0ae3c19f7079dc1bb506ecc2f02f41fe718e301b02841e18d419a006fc41af70600fb23f5ac16314ef07c98a1c1a22002fc2f4d067d41e7506ecc2e84301fc197e582f02b01bb107f941d81bef07707fb41841d42eca63306b0a9075a42dc2825075ac1975067858a81a2dc95ed4b058818ab6a548641002f02e8a067c81e7206ec02b42ec29818c28264c1e740668c19b006cb81d7c06cb01da007ea81d72079893ad8c53b0180184197207fab6a504241065cc1c61002901d640a20b6067f81d76ebfca8a06dfaa56815f7002dc2d45067b41e6d06eac2cc262b06bace0b40a406ea41fbd11906d0620630a1075842bc1ffd0a907bd57d98802981ae75fa068957ec19b95fc002d82d04067b01e6c06ea82803062068a8184287c0b2063c019e80649419f8cbfea8a0400b40b20819ea079a81ba80b007e6c1ab006a898a58a00282cc2c41f2907c0780ac06e9c1bb107c8428b1070841e65079a41bf306fdcbc41ef50657419cf26b241d81dcc76006adc9881f2307c9cccc29c7064e44263128fe96219056d81d0021484c1069bc4b53884b80071f0b98019080c1 0x10020de067b400c1801af300306dd800c60020b001f79b0ef06eac0299054107a981ea407d881a360b27e007e0e40b107b964ba1b041f710157530f807db06067b42f02e421c3a44071f81a344f90a2842c407120bb0f707dac5067b040c1a334f800fda91043c806137bb2c1f072b30116570b807a0b76be07b881a3036d7ba0750be07306bf80418282f8407b8430e70790b47e1a95f64b045b4059551120707ce41fc2d41cc1ba1281e7b06894039329540719ed8387236a5681071d4ab4807600ec984041a220b2fec9619041e770c9643804034287406b))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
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
