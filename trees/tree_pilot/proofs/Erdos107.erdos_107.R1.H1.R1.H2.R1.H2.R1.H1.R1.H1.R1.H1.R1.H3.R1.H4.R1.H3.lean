import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,false),(2220,false)],[(1930,false)],[(1434,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100edcb40403003b729010048403f6e501003fc0372e4c1003f4036ea54100400edc86040000004f0403b72101003a403b6e14100000017c100cba860400f100db9840400ef00db98204018036a600100400ca980040000003f0402ea6001002f0032a1c41001e003261c41001d802e61d41002cc03b6d9c1002c403b6d941002f0036e590100d00da861040340326184100b00b98650402402e618410019002e5d841002f00321d941002e829002a1d941002e01800261d941002a8036e55010028402ea540101600b98550405002e6144101500b97550404c02e5d44101107700a97550400a100c875504007f00c875304007d00c875104007b06c00a8755040094001e01a402a1d4c1001d850098755040091001cc000007c1009875304006400a965704006200a965504006000a965004007400c765404007200b765404007000a765404006e009765404074036e51010019c021d91c101200a95460404002a5508101a008754704006200765460400600076544040000007f0403b6cd4100000037c100a873304000000ef0402a54d0100b00875330404c01d94d8100000023c100db92404010021d49c10000002bc100875250402401d949810070076524040000000f04021d85c10000000bc10076516040280148414100800521030401800c84141004003210304000000bf0400c84041 0x4016c0cba6580401370cb96580402690ed76580401610fedc480402360fdb94804013d0edc8480401600cba84804012b0cb98480401370edc74804013a0cba74804022a0db97480401230cb97480401a90ca97480401320cba6480400fd0cb96480400fb0cb95480401f70ea95480401f50da95480401f30ca95480402270c765480401f60fdb9380401220cba8380400ed0cb98380400f90edc7380400fc0cba7380400e70cb97380400e50cb96380400f60cba5380400e10cb95380401bd0da95380401bb0ca95380401ef0d765380401ed0c7653804013f0a974380401b30a954380401e707654380400bf0edc7280400af0cb97280401350ca97280400ab0cb96280400a90cb95280401a50da95280401a30ca95280401b70c765280401290a9742804017d0a954280401b1076542804007b0cb93280401210a973280401750a953280401a907653280400a10edc7180400710cb951804016d0da951804016b0ca951804017f0c765180401670a9541804017b07654180400ed0a973180401610a9531804017507653180407c32e48601003942a5c8601004e42a548601005b41d9486010170cb95080401330da9508040167076540804012f0a953080401630765308040161076520804013f07651080405c03fb710101500fedc20400fd00fedb50400fb00fedb3040088003e0e) (cond (Nat.blt j 3) 0x13b1f9521090403afb9521090403ad32398521090403ab37687521090403a9f6521090403a7e6521090403a5d6521090403a3c6521090403a1b65210904037f965210904037dfe4210904037bfb42109040379eb42109040377ba42109040375f942109040373b942109040371a94210904036f974210904036df64210904036bd642109040369b6421090403679642109040365f542109040363e542109040361b54210904033f954210904033d654210904033bfe32109040339ed32109040337fb32109040335eb32109040333db32109040331ba3210904032ff93210904032db93210904032ba93210904032998321090403279732109040325f632109040323e632109040321d6321090402ffb6321090402fd96321090402fbf5321090402f9e5321090402f7b5321090402f595321090402f365321090402f1f4321090402efb4321090402ed94321090402eb64321090402e954321090401b60fedca80401b40fedc980401b20fedc880401b00edca880400610fdba880401ac0edc9880402a10fdb9880401a80fedc780401a60edca780401a40edc9780402790fdb9780401a00edc87804017e0fedc680403c3f6e9a01009c43f6e5a01005e03b721a01009b43f6e5601009903f6a5601009883b6a5601009803f2a5601002169008f45c832ea5601005ac3b721601005a43b71d601 (cond (Nat.blt j 4) 0x1b9854290404ae43d98754290403fc9865429040478fedb329040260fba932904023eeba932904023cba963290404a9473a8763290404a742f987632904046cedb532904047c42b98753290403ea9865329040466edb432904022eba943290403e49864329040460fedb619040470461ba8751904043cedb651904043afedb31904046a3f99875319040220ba94319040434fedb6090401fcfba96090401faeba960904042efedb5090403e7eda750904042aedb6509040428fedb4090401f0fba9409040424edb64090401ecba96409040420edb54090404303bf98754090403fcfedb3090401e4fba93090401e2eba93090403f6edb63090401beba963090403f2edb53090404223b198753090401b8ba943090403ecfedb2090401b4fba92090401b2eba92090401b0ba962090403e4edb52090403e2edb42090401aaba9420904036098642090403bcedb32090401a4ba932090401a2ba961090403b6edb51090403e6375987510904017cba9410904017aba931090403f5feb21090403f33acedb21090403f12b3dcb21090403efeb921090403ed170ba921090403ebba821090403e9b9721090403e736198721090403e5fe621090403e3fd621090403e1ed621090403bffb621090403bdeb621090403bbdb621090403b9b9621090403b7fe521090403b5db521090403b3ba52109040 0x40571879310a0405f5421760b0405f3321760b0405f1421750b0405ef321750b0405ed421730b0405e0317650a0405be5e9217650a0405e7217640a0405e5217540a0405e3217630a0405e1217530a0405bf217430a0405bd421650b0405bb321650b0405b9521640b0405b7321640b0405b5521630b0405b3421630b0405b1216430a0405af321540b0405ad421530b0405ab421510b0405a9215430a040560fedb86904053efedb76904053cfedb85904053afedb7590404f3feda759040568539dca87590405664f5dc987590405644f3eb98759040530fedb65904052efedb6490402f6fba96490402f4eba9649040528fedb5490404e1eda7549040536527ba875490405344e3b987549040520edb65490404fefedb6390402e6fba96390402e4eba96390404f8fedb5390404b1eda7539040526dc875390405244f5ca875390405224f3ba875390405204afb9875390404ecedb653904046aba865390404e8fedb4390402b0fba94390404a5b9874390402acba964390404f94a198764390404f047f987543904043e98654390404bafedb6290402a2fba96290402a0eba96290404b4fedb5290404e44b5da875290404e24b3ba875290404e046fb9875290404acedb652904042aba8652904042ab9865290404a6fedb42904026efba942904026cba964290404b9461987642904043b))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101a961524cac101a9e1e594a8101a961e590a81019fe16590a8101a861e58ca81019fe1e50ca81019e61650ca8101bd90dd94a8101baa1d6d86c1019de61ec86c1011faa52c86c1011f2a4ec86c1018c2192886c101ad1ac61ea5468101aca0ea5468101ac1cea5468101ab9caa5468101aa61ea5068101a9e1ea4c68101a961e94c68101a8e1ea4868101a861e988681019fe1e948681019f61e908681019ee1e8c868101aa18de1d6486c1017da196486c1018ce1d2486c1017ca192486c1018ae152486c1018b61ce486c1017b218e486c10189614e486c10189e1e590681018961e58c6810188e1e50c681018861e588681017fe1e508681017f61e4c8681019d90dd94681019d109d94681019c8c9d94681019ee486d82c1019e5c86d82c1019dd486d82c1019d5086d82c1019ccc86d82c1019c5c86d42c1019bd086d42c1019b4c86d42c100fbaa4ed02c1019a5886d02c10199d486d02c101994c86d02c100f9aa4ecc2c101986486cc2c1018fd886cc2c1018f5486cc2c1018ed086cc2c100ef2a52c82c1018dd0868c2c1017c61e8c8281017f96b61d6582c1016ae1ce582c1018bdc86582c1018b5486582c1018ad086582c1018a4c86582c10189d886502c101895486502c10188cc86502c1018858864c2c1017fd4864c2c1017f50864c2c1015d61e588281015ce1e4c8281 0x101eee61ed4ec10178aa5ad0ec100182f7f9876a93b04006099fde1d6a4ec101dca196a4ec101fce1d2a4ec101dba192a4ec101e92152a4ec101ff1fb61d698ec101fe9fae1d690ec101fb1fa61ea54e8101fa9d921aa54e8101fa212a54e8101f99d2a54e8101f861e994e8101efe1ea50e8101fb1dee1d658ec101de61d258ec101dce15258ec101fb5dd61da50ec101f91dce1d650ec101cca19650ec101dbe1e594e8101db61e590e8101d9e16590e8101eea1d76cac101ece176e4a8101eda1d72cac1015b2a52e4ac1015aaa5ad8ac101ec21d6d8ac10159aa4ed8ac101cee61ed4ac101ce661ed0ac101582a5ad0ac101ddea1eccac101cce61eccac1014eaa5accac1014e2a52ccac101df9dbe1d6a4ac101baa196a4ac101ba2192a4ac101bfa152a4ac101d9e1cea4ac101bea14ea4ac101dc9d8e1d698ac101bda15298ac101bb10ea5ca8101cf61ea58a8101bc216a58a8101cf1ce61ea54a8101cea12a54a8101ce1d2a54a8101cda0ea54a8101cd1cea54a8101cc94ea54a8101cb61ea50a8101b8216a50a8101ca61ea4ca8101af216a4ca8101c961e94ca8101c8e1e90ca8101ada1690ca8101cb9af61d658ac101ade15258ac101ca9ae61d650ac1019e219650ac1019da18e50ac101abe14e50ac101ca5ac61da4cac101c81abe1d64cac1019ba1964cac1019b21924cac1) (cond (Nat.blt j 8) 0x1001929064ba1f6e568100192786db95a040063fb236a56810018fcc7da95a040063e8192687da95a040063e21b6a56810018aba7db65a040064821f6d96810018fe063bea1f2d6c10018fc062ae61f2d6c10018fa063aea1f256c10018f8063a6a1f196c101fb0187fa7cb95a0407ea063d21f2e568101fa21b2e56810018e4063c21f2a56810018ee87cb65a040063b21f2996810018ea062eea1ee56c10018e8062e6a1ed96c10018e6061d661ed96c10018e4062d61ea596810018b0edbf64b040678ba9f64b040062b3b6fd52c10018aadb6e54b040062ea1d76d2c10018b386db94a040062c5db6e52810018af85db94a040062e61db2d2c10018b0875cb4b0407a475cb94a040664a96b94b040662a96b64b040060ce616d92c1001835987b54b04063ca96b54b040062a41873876a94b040062801871875a94b0407ec865a94b040061b61ea5928100182085a964a040061b0186987a954a0400619e1e9952810018740608e1d6592c1001821879654a040060fbb6ff8ec10189aea7ecec100183aedbf63b040622ba9f63b040060dbb6fd4ec1001834edbf43b0405fcba9f43b040060c36db94ec1001831a87db3b040060fa1d76cec100182da87d63b0405f185dba3a040060ce9f6e4e8100183186db93a040060be176e4e8100182d64db93a0405e8a96b93b040060ba1d6d8ec1 (cond (Nat.blt j 9) 0x418be061e118d9f57cc18b0061a110fca84806a12d4ec1141834009742604ca0210c860146d72f94b632a046c0076b0a312b552fc18b45bf16b5b543d062a94cc18ba5fb061a9dcdfda5d2d4ac11421d08601009732605199b824ed90a8113101d98499db81f9052e4ee4ba062d418b3062bc182f5f65e85ba973b52b046fe5d2d4ec116408732180421d0ca017340019e1cafdb9a040063e3b7ea62810019bdcadb97a040066ef236e5e810019b9066bea36e5e810019e387fdb6a0400678419aba87eb6b040062f2a7b71a810019bd87eda6a040066ee1fb65a8100193aca7db6b040066df21f6dac10019b5065fea1f6dac10019b3064ee61f6dac10019b1c87d96b0400668f2b6e5a810019a1c8db96a040065fc18f2a8db96a040065f71f6e5a8100197b064a29f6e5a81001979066961f6e5a810019a3065b6a1f2dac10019a1064a661f2dac100186e064829f2e5a8100186c065f61f2e5a8100197b06596a1ee5ac10018fbba7f95b040064fbb6fd96c100196e87fdb5a040063d769f996c10018f8b97e65b040063c729f6d6c1001966c87db5b040065901935a87db5b0400658b21f656c10018e9ca7d65b040064fb21f596c100193c064b6a1f596c100193a063a661f596c101bbf236e9681001931c8db95a040064bc18baa8db95a040064b71f6e568100192b062e69f6e5681 0x765f94ac13bc26e2380fc8318065ed8ca81c8d973a053c42b42bc0060994c83fae52010feb938046b95d019b9067a5f894b1f99fe8cb0bc0ba9be819315b60e4132bfae68106b07932706c6ef3ab3e36b507006e06f00fca64041c41ccce8191de81d4006799bdc192e5b7060846ad4f55c419b6062a81872060741d1700953210418bb6a4ca41064914009653005100a963506e54c424150032a5901062b832995201b95431907b6994a4107431080723f69a815703c07fb067c9ecd3f5edc193f061a8182a00fdba405fc9fb9f99ef9fd15914c05f81b81ac03f6d9010b70b50b30fed988043fb6a20106561b9dab418fe06a5a72bd2b75c1ec187a061890064ed953290520fd65380402594c8100d96570490c86538041d508601c8fd96a06e5950a410fc874804187b562b954329041d0c860101bddbc432a50a01da9eb4b04073a7320ca9328076a7acec102e594ca41eb65329045a76a7adac10019b87a57794e355eb5df5207b3c025d49c16764ca99ee1ac018e752a7b27b4060bdec1ef90ca9db6b043f21c6012bc3606a466a378a6fdb2a04036cc941c65db2b0729b6cac100fca66072a76cec10fca658043f194e012e8ba6532905c9c1d4c860100186e2b55c3f21ca0100fca8404013453c00db655056f418e24656230f87218049b0077113176d7a57bc0a96d4e53e56ec18b4)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x7ae54ca41b95e63b06e57acec10c75308043c41aa47ee7e8060805b2596ccac1db5fe3b048a069bb6a58e4106d3f90018ff2201bc1b80feba8804a0663e936b6637316ef2e346b3431d4c6010c73108054c6482c1001875743fae6201067b8280186006bbd90a400fda84043f6a12012419a1064bc18f71b41b00095201053dc3f61ce01eda920907b6a4c2413682b800c75340431d4ca010c7321805fec006b9c186a060a3ae54424173f06588fe4dc43f61c60113a2d490ffbae5942410fda728047c99e16b95f85a82bbb6a582415295257636794bbeb9530907ae550241063e819322bf064a80194c9410065425065ed94e8197b654a04192c063b93d4f8c2f4006a060801967405c03f83b9cf8597b652a05cad100036ea0010fd0ed1e366f3d3ddca41964b97e52b0400657f75610609419fe0678819bb5651e3176bfae681185903e97a96a95d99b0c065c41965065bc1929065ac19214f47266b272e6a467606584e00e54250418f82212651eb55097b642a042c54813f82c82d02e0ee82dc18e50179419fa063d05f5cac31d486010019b106206353f066d419bc7f153b0fda828043f6a0e016eb30021c85810c298e063a46c1bb0321c8601006e019b769fc01dc4f04e03b98c178168198b6dbf96c1065a01966064e81964063f93a5befb65442416a6678064d40394c941 0x10710781a322d1ab06c067f01d41b41d81b83d419aad97fe4b042f0182206e130001a3e0689818b90639772594a4100b965104032e59812340cb653804389194f9dafddaccfd94e482c10770019fe0688018b5062fda946ccd148c402e5940100b9657042f86fd184f8c197e6bb7a9653921b04ce81e4006bb04d907a5492dc3841b81bc02d94dc11418fd27a00eb965058c51acdc7ad8c82410753208040586e01af00679431d4420100965130428000629418b3065c04bc9cd30096533046d019730019f0067c8400feda2042b01c418a2062c1b919c98c89b09a878001d484010b067514f22b06126f065b04ac00aa068f01b819ef082a06909a99d0006af81b419ec128067b818e10a906e0628c18ad0f106f06800b952506e578cac17750097213043718b0d88ca18a0199889c91aa02c09a8f895890b0a0c76218046ac00a40690680679c18a806a063b95e62b06e5790ac1eb95209041a03a419e6062e41a350e8064c839418775e1061ec19ee06588cc4cd4014c80410690873208046a403ae58c1eb965290403b659c1260eda964907b6a58a410fa2ae3f400fdb650598c71e3161eb973290419b128210c4201437521a04193d070ed6542907597f92c10e27b400fb4321cc6010fc8738040321cd01317520a043f4320c4201ca9fe6b060e588681764002bc1865061bc18002e54cc1) (cond (Nat.blt j 13) 0x590076210058b17998c98d18b98c01834feb6509041a26feb630907fad9024100d652004bd83fb54a0106b9c19e4066985ea0e594a810620cb842804f00ed651049e8b068d401cc84810c87328065ed90e81063fcef56e41d50ca01ed9530906552d8ec1c8d954a04ce4321086010c87428057dc00087323057cc2d8320c860101a6612d94e810fb0fc0689c19e95f04be1b800d069d818f76610feca8804b911067e72a7adac100feb65072a7b5ac117d4ad063dc1968068f849c99c8fc79403b594c1060903e003f99541767feb653907fad952417ff06888f8459019fa32f1270fb33f2e512a0fc5fb5f91b91b31b71b2067812d46bc310c86013acc4d973a046a849b2bfb66810018f90f50ba38d067c07ec30e700b9655057a018220ef43400b301a6a06a00fdca6043c82dc1965063a18ca12594a814a12b500965220432a10a010ea067a019e45e316fdca96090772a58e410a1dca964905ce15e95d8ea0c8019bb5e85e422a0e1fe6540907f994c24137e0e40e3066c419ef4a65b81a00020e90ae0609c18257ff2ad2a92270a9066e1cbd5e55dd0a4390006bf5f743a02b41979062f98a018e2063b01a2d068ac59dc064e42a0e0feb658041aaa1caadcb58cda9d98d5d4bed184e8c3b08f499c19c18018419819403f6a54107cda9fe6b05ecc19a6375009532604de1ef0024c84c1 (cond (Nat.blt j 14) 0x59bc1a7406aa81e01e50d4197707b07a07c3b507d07f07e671001a612fa065b05c402818e13676a77f73b7062ecbbc7ac18bf363068c819ea00652130418a6065f0bb019a6067b592018b06320095213054a4c86810688cbd85d0187000a93250431d50e01c4da93a0550e58ac10a501385507842b12c001c2f060f01c2a062b01c231be065c1ae81974065f819e5069d4a81fb9651090429920629c1a724b93c01d4c801007632004021cc9414be5b64042b826e23e061f818367e21a26ec23400b9513059a4187b06ab01a760095415041ab51763a436017767422e22d068ed4c08a81f50a01f889c68c1fc04b3069b01977069b89e428019be06cc05f44903f29ce016d9981bc1f418764b8ed96509040258c941067ff13658e816e107866752bb96540904321d0e0166b068e0df6e550c24100196f069989c50078061e430053212048a843fa012a41a6200b9653041d41d01abd064f9aa01a41c212c5c9b3f80095325041a70b96530905989bb10a8fa019b7dca9439072a7acec14a636cfeb31090401d50d01b965439041a780698a552cc6c1670370640321d101001bf51a2064e08d8899ea9ba05a98c99801a67fe53209041a7e16e3a3001ab906dc01bf17fe06fb01a01ab1064c99f1d064d19f8032e6181064d4bfc1b01a34068c01b81bc1c1d7d794025d8cc13f6009764304db5c 0x4ee40259408123f17b0629001944041536421a041d94c5882c1062bdf94b543961b050901cc0068b819f336506a1f44f9062fd7bc4fd5b55dcd9c3fb69e013680fed878041a7006be83e41a3800ba9330418a8226feb93290763ae5681386ac6d80254c4415f7062bd6b713614e811aa062c0310c42015f1a93eb2b0550e486c100d87320419c3fb5ce01060ecfdcfac015040010629818780ce98c7b6516420a04006fe994e506c1d7ea96a041aa100186347900531000418a2009631304406fd71f6a5a8106bb431d8c60111efc037c009651205eed458c8281010066e41c6c08cad21ba43753d061c403cc06bbc1af9066e05065914f06e4b06fc8cd0ae840c6f821704b84b637806d986c85c87f0006fa0e2c1aee10196353b2821bd5233019690a6066dc6e0ccc193b064f48b0fec7ec00819b634a06bb43065894e86dc1bf02b8066a0da81d43981acdd8030906bb002e54d4106580014c84c106bca56d4ca8106bac1af31f206c8c19a46ee0af066a002594d413710cd94bdcbbc2c75978cac1169064b8006f8019af194cc6c0cac01d484810053211041ae4009753704193e07b1b253e4f8065881964da9e63b04fcc7bc006ee8197c0668019aa3418e40638818be6ae6aa36a3662f42f0060a1fe819f71ed4623ba103062d01a7f4e64e82260b91b006099fe0025d80c162f6336a1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41ba72e36f21eb5be06e0c87108059e41965953b62b041b234f24f6287b11c87b43d80069fc036ea08133a420060a800ba064846d4014c41c142206989b3be06e8c5a8797b6a586412ba216dd13fd06ab9606bf93b454f106cf11b420f10ff1e8066002dc1ba1068d8e98c93b594c6411e7ed65209048cc8d01b7306c847b0794790027d1653fd068f563b92b600feb630403f6d9c113a1bd46bda9ed6b046f41802c41b7b068c002e551410096542047075420804a84197d0c8f4df759790ac11bf065c805e357dfe64209076a7992c1004e82a41b73feb652904fbc1abe5c1a2376d0689e552d8ac11b8feb62090403ad88c13740065203046dc0484d254ed86c1539610a07fad8424100e07007f067e81a28069bc8a5fa16b16894b89b018f46243c5d04071f818e0dca9329048f41b3406ab0e9419c7907bc42603e726e1e5498b5fdf1361ce8143612b0a5274001f08994ac18f162117157f31f949a55ec1a6c4a31e208f946a01b6a06b801aa834007b22552a063c18805c1f909a1f981a7157e070a41c2b284b01a24070e85a41ae53260670a8eda9429076a7acac142606398031d50810c754180654ec86c100c854606552c86c14ad4290c84318042b18d00072067ec1a6206cf81ab4069e8dbcdb4a1fc5755715210639d7dc025084c1166211e06dc212313f2fc06aec04771b6 0x12fa6553b106adc2c01cf13b90bd1bf06aa41afe06cf138c025950c11663234ccb41bef1cbbc2e0197c065e90ca9db2b048f16f43ac32195201c4d653a0723fb5a81d65eb2b04012706fc4d00653210418b306a941ac1c612f244d3a94bb16d13f06abc2a01ce93b106bd94ec8e801d8c481144f03061c0806bec197453e965b21b042c9b94012306fb41aac0a507398eb8eb965209048c88e4384012106fac1981c3c2ed06aa828c1ce43ac06fa46c81af1963b21b06e58c4241065b8196cc75db2b07657acac122dc4d953a042ec0069e83ec1be5060070d8b9c6ed9652904df52bc5841b2806ed01aa307c072f4e948ec3ac1a7532a0609d4871d76cec106bc41f01938849321a05054c82813c00f606f81b070c4b88b8c1a7f0783fb0a50e71a7069d50fc888884be12bc1bd0f41aee408e41bb65370963218048c4c941d4c4201feb63290418a25cb854e590a813b906d065dc019084c1feb6429054e588281849621a04b8656d90e815ee431620b042150c6011674a01680c874180432104201417530a04006fa41ca11780e706ec50c01a700693ec30ad0ba41810b81abf06ebcbac981be87cd799706991eb84c81a6614032e1c814233b5461ed94e81849653a051381b68001c7d0e306eb482b028014c40c142b069ac190f9c8edbc401d440010053216045c4b89942506adb1f6d9681) (cond (Nat.blt j 18) 0x4363163363b17e14dd0cc461c809652f673375069c40061063d81b3236420928b30d390069c01a6837b4c0060073881b2b071893067bc18f506cc402a58981067d1cc940d8653804dc0037219c1c65db4b043b194e010703a50ca6538069976d2c1c8eda6a043fb21e010ec853807b3f69a81c85db4b07f6a48241085421804215082010094203041a3736ada9fb4b0403818e33c3e4d841bb44fbca9db4b040319c53edbcf72a50a41a94db2b041c62070801979951b20b040201c2a06f901bacc8da96a0419fa329339070c41d8c4201062e51bd7dfb7ee6281066e83b618e016f5003071840081c62001aea06b805841c2b1320f00e307491198fb02981c7c32e32d06c241a0f9142019b000b4213043b41bfc1a5335054321804cc818384ec241b750e6065e018f4839421a06596d0ec1070c41bff539420a04c5508281570273271003a4d0ab06ae44e81c2407f071d4c98194184ef41ae30bc073f4f96596d0ac127a32643e12a1ea070cc1ab47fe1bf70036d0941360134c75db4b05f2e636710bf01ba732c0aa32afeb4209041a2532fca9eb4b0589807c1abd0b6073dcefccd01bf613406ff81e4c850e41bfc2f22f34c014c80c1181ab2071b8bfda3b60e21241e406c8c0150c401005431206e59506410bd327065f41d0c82011bd0b753a19780c948147001aad12e06fe01cc1c69 (cond (Nat.blt j 19) 0x1c7ed86a042f01c2d0fec74805ebdd3214e810b83f5069a019b61402a50d41068dc02550c410e11801950841016916a01d90c601071a06e400b70b10a0075002d81c660065427043941c630768437214e010c85438041f803214c81581aeb40196b0096423054e81a41ab40758d2811e3b7ee5a815c2b3b3ee62810ed87380590fec53805889988838f8031508601579c5ed64a041a2600a94250590f6cac10af068f832190e010a3864db2b05de029000a6068d419f500b9213045c002e480c12b232c3b607f4e57750a1001ce60a31c0372d8c147306d8d5ed5d4ed4f9c193f677070a01f81a37539641a04c76e854db2b041d504201067b9906c82c1001f558a176d92810781c007b064c01934305bc1b7a4be06a981aa20c8521807b6bed2c1a96fb4b0617690a814200ed853804076866e068a80a9db64a041a81aac539421a040064aaa5b6d2c1316420a052c819ea0c8531805adc00ee007532404ef001d4c8810b81a7223ba4310904ce5a941b2106bf57e56b419a36e5060d40069073ac1b3423b0fa36e06fe4df85070dc7a41b402d0c4c1065a4308196d5f13b8060a41afb3376e5014d0e84de81a760019818b968ec94cd6b4880ed81af900194debee5952411bc23626b061bd08c1d63073981b2f06cd41935060dce901da877b6bee6c10eda838046b41a35071b01a818f7 0x106fa3236d8a817bf0629ea5b6cec106a88016257757900b95430402e951c17ed5a307a901aef06abc2f002d480c1931b20b044d9fe5fd41d7617b5e71c5b002cc80c10f1954b32b05c9e56d0c6810638819ae00b62010449ea76d0a81061984a00138063841d8c82016f60688019b8060bb236d8e81631b20b04011aa43062fc206b8def59ec684f1ff0ff56b001d751330ec8708041eb2062ec187f0ec873805a983b21ca017350ec8718043b21d2010f8076c01bf9076c81bfbc93db2b04032e4d810cb3108041a2c1c3d86069d9ab19c88d4d2720758c1c2a06b81fcbfb68ca410ec86580721b68ec112208632080419f0001ea61733390b2004941ea35fac85db3b0559d4ec03721541085321804214c4201008653106a4f6cac106bc868e54ed0ac11af0ec8638059a1ef0197e066c93910d72976cac1c8db65a050ed0cbed94ca415a30ca5438076a7edac143d0a91670a50b2c54db2b069536cac10ec543807b3f69681001d360f3073dcf57c0096517040258858100b9621041971341cfa1752fe071e85c4025884417e2075840372e0c100cb980041bb2dc95319054fc1bad0085321072176cac1c83db2b042d1b10fec38d2c130a72bba65db2b0429cfa82bcd810ca0e988681000254c5410095211041cee7b7009531304024c8441067941e267276b3865db2b043d83b619201))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x100dcb53058941c772ec070ac1823079d802e94dc1070998f819f2070e13e81d730748d8c81ba826726607298bc5290183006bf019f46f8068a01c68060c87068c801950cc1068b4182b0819a34e7006cc1826078069d81bfe071a96fb3b041cb15f553b384e43b61520185da32a04007a986bd8b01ca06380098651040150c98136716706791a999801afaedfba8a041a2513d0864308043b6196010ed871804197a072a321b6d2c10628c3218860177286da32a041bf1edafb3b040077986901de7079901901941d7062d072c18ac032e610162800cba80041c6300b963304cf5c885066b802d90d410ff4e50db632804c990c6815fd074f04c81b710002e590c11f0675070cccd80142005e96a54dd49c1e2406697fb594a41fed6509050e41931075f801770755ae5ba07ae41de416106606806706a06977c6ec66c3b506da802e548c12ac478076801d78060bc0214c5010085312041d4021484010ec8318045bc1d83b208601135538412e867a6060a01be6931b60b041bc1a77a53db2b052bf14f6cac10745f70ec5318041d01e81d8016c5a377106cfc1d76077b81c375af06e061ac75f500a9636045bc48cfb019be068b81bb6138ca6db3b076a7ecec11bf2ee46d0ec6548069976cec113300598186576b46457b57d18706ce5fcd6a6a5b6cac10f906180b066e04c86ecc8419a2 0x1072ecef9ea4406cae176d8e8107306907806706cb1c98197c0da93280402216aa199e9e88d8c1db300c872204187b067ac1b396f9076881cad073c58dc3214ca017b0072d8ee5e901c7c7206a2076e41d2b00b960304192d065dc1973060cc695c86176cca8107206d01a945102077a81e57007ec1ca8067b81da1954b60b04806c840078f07e420b9068b01919a01cba6a2068d818d4f81ca6075fc01f86a1074901d66181a35081e001f76ec076eda801d65141afe0c1ca60778cc067b15d81a3477868d2019b8077f53b5d258ca81074d0067e0758c30768c1cae6ea57b074841eab749653a043074c80078d85c94e17901cb4007c81af9067f402dd80c14af066801dbb007c01c6d6f1074e96941f6cdc63209041d3b4db901d3d076cc1dbd076ec03194d4100f6535059897a81cae5f253206bd018fc953b60b0419ad06784b56b31fd4e001e2e1eb07cd99d01d373db801d39077941bbe0763283273220054211041a7100b5324041deb0d872180525674c02e54dc100b6535058ce56d8ca81634070e8036d940106bac1c65071841ca55f1063cdb972a758ec10ca7218069f6cca8174a932a043b69d201006f81eef667074abfb6a5a410eda54805ac5f841831060dc1baf261070fc1c392f300eda8405af1fd03b61d20187db32a06976d8e810639c1abf001dfa1b70768d0cc19fa) (cond (Nat.blt j 23) 0x1659432a04007d881eae075b89ac1c603a229e901ce0062f9c909079d418ba06083fb614e412ef2c036e148117c3a6079a4b07388c341aac0b46b8693a81b58e18c01fa206ea1dc1d983845853072c819aa073e81cb000eca8404192385b432a072a78cac106ae4882176d0a81a94d32b0419ab4c007ce81d6607a9898c1c38079b4de80214c90177b072dc18b100d865405dd01cb20b22e600dba86045ccdf41e600098537041cb80cb83280402e14c4106a802a1ab81d2207e98e07cf00372a441074ec36a5860185da92a05adc2dbfb68c241edaf43b041bed074a41ca3073a45a99ec8c818730b226e0c8651807fb690e4186da42a059524cac1065fc32150a01659421a06176a52817fe008c01f31074f1ae41d3a541dea075e1acdaa50981d21667341a6d209072941ca1301b77069bddcc19fd0a50738c6dc62818a30c85418041fe176d8a8107f083b12074b41c790aa008b41b6c06bc019707f8549621a04022b419a9ab9ad07069a82803b61ca0176d072f418a7074d8700b9637041c7e061d81de33ff06dc019f64f3069f01f2a074cc02e98dc1071e59fc1cf3069955b41daa072d41aa56e707a001f3c53a07643280419f5069fc187f002072a0a67e7a606280d9c6076dc0224241da6072c59f41cf563b198f5a9dab41d300a47a5366076d85061fc19ef072841b3d6fd7b5 (cond (Nat.blt j 24) 0x401cc84c10087324041f025fa2a27fd77b060b51a01d6300ab41b7007288f901b06a81ec1f8fa81eaf3e6074c8e67411a9837f606391ff01d22068b1f904904881be277a0ca9438051981d61001daf2ab07c07280fa01ead3e4074c0c6720c8632805a8c1df00679c1bbd073d41b6d07ad01fa9062b402ea4d4107481ea01cfa063e03f84821b6d0e81074edd09c7752625bb73d0738c800a9c1da61231221210ddd21b6a52815b9181ce100025884c1070e41bf11fb069d402590841864db3b0432190a01001f770768c1ee32a0071d4ef41ea2071073ae597ecec106d8883b6781ea93240601b2079fc1841cf806206306b883a9bb81d6007df818a2471071a0a8e596e4ec1965ba3b041d30073c81cee4818ec062d17a41deb32e0cacc3dd6c88dd1a94fb3b041d7b6250f80f30f7009ec037218c1274ed8f96b04d0e9233063b0007dbc1d7b07aec9e01c6d3af5c1ea22fd646aced41e78681cf16dc06aec38db9c1d39079e81a5ec41ced0639c18af85d932a04800854240418cab064f706ce41ce1965db3b05787b67ecec16f1c8ed96a041d640ec8548045bc0668638075880071941e7a061093c4666707584007d981d7207ac89bc1c643a639ea01ce406389ca0d062981e792f440688eb01e6f441ce849306ac82e9af81d3006006cc819ac5bb06e888a6a76d0e81a94db3b041d20 0x57a4032756206b801ae4069e81a30068c86c04b81ebb064981eeb07ad43b690e0100b542506936dca810d78f2b59528107b94406ac00322f654329041d666fe0ca4218072b6d52810001d90801739642a040190c9c107af41e775ba5e316807c841ea906ae048802fa074c41d2fca9d64b05e91cea50a81a7db42a043b69ce0100bd41b7606cc8de41834665001fee2f47790097547041ff20e436a0c87408040321d081749321a0401d50081078a40254c9c1096e1ca4dc03d41bf500bb41ce006989cb01bf613416200bb1dc4192b062a41b6f06db4585ce44cc02eb2ed006543505888f06ebfb63edac113e1f076e001dec07cacba028273e200b9531041b2a132736076a01b6407ddc032195012fc2002e4c8c106ea8ea01c6642c00b9325041ba7139078c81c79654db3b044e8188321906011ddac32a592015f62c93ab263fb9542904c35bec8f41dfa070bcf400064c82b0324c86010b076700c963404306e98006ce41c3d0c1ba5546321a04823d00183f060f42b0485c85be46f0e9c1c6900ae41dff07795aa08a9924c86810ff070e4ffc1c6d06685952486c13a1239c7ed65a05906482c1416320a043b1d060123074c863a041c21863db2b04007e9c1db307bccac01b7307294f9c1bc6b419ed06f8c1eba3350711e33ed07ac01c81d2907307406bcc3edbfc1d7107fe41c6b))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x17ae00c854404b914d047ff167549652a0568402a589410a14f03af4ea4be063ddab003737ec07991fd81ea907bd55941d7673a07cce12994a810c8652804ba9cf1ec81eab2b20a11e6ba6f95b041cb107ad018b9062ed90ea4ac107cf5a9c1dfc00db8707ae81eb60618c6c8cb01d616ed7f7065ec19773a200ca742041ebd07a9dce19fb96539041fa007cebee54c24106381bc01df206ccae5bd4ec10a963280400a0f4da001508481074f81b6a00a753704329cca010da731804e07b912c81ebc074cc029509410a1c82a508601181efe0659c025509c11a52ff19fa994e54ac107ba9cacc06be4010c858106bd98b96b879a1329ce81079c8033d07adc2879074c01d2e7e077c7382b01b200cf01ea807a9018311a0074bdaedf941965074fd3066f4033b07aac1ea307a9c1eff07cd4010c8481075dc5c5094c8681074b12e018ae6be06598706cf05f4bdc03729cc17e100ca732041eaf722b96f54b07ee5942410a96428041af900282d07dd8ccc1ef706ca81cba075c1f881f2d16a075d01e7b07fec1b3400dcb73042837009754305c6fe1c32dc860106ba4416013300b65050490eb6548041fb600cb41c3400b650105b9dddc1c39074b44066b4300cac4070c9b99dd81d2c066b0329d0e01a7db54a041c36068e81a3c1684c0328068d41a31481f2e1677356e36b3074941b33 0x41aa42b82ba115b818ba00964340401d90d816f25630f80028bd1af070dd20643218041cb400ef0282106efc2941888804060e41ead7ff36306f84283907a8428bb07d81bb01f785b207ec0fdc1ca52256d08681071c02071d0e4af001ebe3ba1fe07ffc0372a4c1060d81eaa7fc07c941bbe06ef0289f3600a2e01f755af3f40728851aa07cf7ee54ca410c193b6f06ef326072a5ffd5062c5bad6067e419b5071d41d2d5ced0cac1967ba64329050b1a2b236200ed9ff43987f41ef03b267f00ed41ca60a0c81e7a1f917a060c81ea60a2d01f396e57fc07c842829060e17843062b8c064e032e1d2010e10e9001eb73b340187606f881c6c06f808a129c0190848122a1436d88601069c81c6600ba6270402e90841001c7f3fb00a96450725b6d2c10c9631804cec007ab8ea828a917b6e2060b47b81e7b7ed07cb9ae81ef61c18a36bd381d3f18192f4f44ab17c00a9623041c2c073f9ac15258c6811c7f51f6e98c42411f733a85da63a04007aa4e94187e060a07a41e767e800ba96504bc93b01d50c6010679019a0069c1ef81c26073e3fb698a4132407dc81efa1f700c8712040321cc81069d4192fba6410904fd217699281279329001ee92859019724e70d85438040075c81d705401d5094100854250428ae076421804b0095425041d6a06be81d684bc07be5fc01d2c079a0196a) (cond (Nat.blt j 28) 0x16dcdc04aa4e0952b60b04197e063e96b15f83210c201437520a0404222a90a4847cc1801f21063edcd5c0a5981841ceb7720a3fc3b6996010a2bca07fdc1fbf07e9c1f6f5f77314b34a626754b9819d2941ce4072d81ca25093272fefb65429050191d851e5536cac195db43a041dad075b50c6c82c14e846a00a8ca88ba407321dccf23b65681065f4bb403f90a3e07a9da41f7f47d07edc1dec5ef47e07d9d2adca5bdc1fef52807cec293d601ce200da963047a869c28cd9801950441070b9541090538dcb65536cec1351b41da412b065e0021d04812b074ca93a041a32749621a05af01db52fbed9fb6b07b3f6a281c7ed95a04cc800a3b46fc80a4c8d072dc18e7065cceec1a2f06c0758caa81d7d4b943b3a1463065fc03ed0a3b06f870a4c4c072d818e6060b01824234265360065c01ae4065f05065c81a2e06b066a01d62fda962904aa11841c6d677075ecb9c3f614e01643b21b04dbc007bb4fa428e81ba72147b10cdc8e54cc19a4076c81d3e2a5071a950d886c1074ddbbd2f4ad0dec798007bacf9c28e61b800ba963041c2f0659c1ea70648c9981caf2a45bf0708c018c8481072a01fbb07ccc18625448656cc868107ad46e01a377fb1b60028ba3e30a2f028e21b42360a0a089cb060a8186007ad08733070b8196c06590192a070881cac238076321804218c8601239 (cond (Nat.blt j 29) 0x419390ca94180509c3aced840a6c5ef4377f96531090493ff0018e407cf18f4183207fb418ac074f860a1b419b83e636d011a818ed066c401d50d8136b1a2077e01db8062a802e884c1941b20b043f61920106bc41d9042010018bd07cd4187b636060ac18e7074dc1a3d47a077e46ba5950ca4123577b066c85f004621802594dc1b9431090419e90679c6d5ec10dc1daf3bb3bd0640a1898c6482c1074c83218c6012b51b7010f42968073c84010f01e81f3b101925063fcfb418fdfda9649041c6e071a01cf0061909a402e508c16e50a0c01b370a06f0061e4007cf4287c4384390770740a3b41c3436c0a3bc1c360a4e08a8193276c481f2a4b4062d818b22671650a38da981d60074d01cba0719019ae26923c06af002e588c1067d53c818bd7bd07f98192d2b707db9edc1ef9066c5ecc4c8283e142860069941b6307ec858c227706195f8c1e356f9010de9ed94a81a7db52a041e2e060c804342257af543b62b0419a87b862906ea19c4af8f2bb06ce81cba061804066b9a8c1f6f6a2a73b62b05aa4329cc601001fbc08743180449a5d2d8ac1431520b044941fa90873108044ddce58868173a921a041de9ca9d62b04007cb10a029271f906607c9c192173b0627780630a2f01c232af0a2a81ef31c8db72a58a41074b81ca8070c81a66062b1ba81f7b07cf49b55c8207ea41f6f 0x41df4012d0280bd01bf9077cc04b32a4075d81efe7ff23f06788bd03b659201071ccbd08fcbc4b012c41afc0a1dca8a592d4ec1fb96439041f3a46d0a1f58bc1ca4138964b32b0402590941075c01ef8079d9fe48e401d8848106b8592a4ca812ea0e87218043b69920106188d8c8d819a0a7d932a0418272ea2e90129c9e0296f072a0036dd101076e41cf900b7403052a46d02873065e81c78954b40b0404a30a7881f300a1c49d0283d063f018e26751c1f7427a061a8406c801a2e07cd81f342fa236066a81db600b9403041bbf06ff61b6cca812fb0128018f907dc418b72716720619c286800b9433041cf218bd84bd2d49a41ea226c4261f008196c06ac9ec81eae011f818f707dbd9c018650a0e0025949c1069a88c49b01dbc00b9303041be306ff61b6d0a812f50028bd47a0a0d028620a6e46d01cbd2e5063a41f3b06ba418bb0a290eec1bfd06bac1bb9dca9309041db822d06591ecc4881ea8001f7c060dcaf818b72f006dd5c0db42180402ea51c100ba4270402e509c1063b41f65062ad9063f5998183b0ed870804ae81fbb07fd41f7206dc8506ff84066e819b8066f9380db9eadde8fb91a8193e1e80fcfb9431904ef55ce5950c6410789929c1a64062c8ec8037206be41dff011bc18ae2e706cc802e8c841074c41b6d0639c1f3f06295980183507fc0d06d9c888193b)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x147e778278013d8b9ca995396241d6936f08643280450096545059e6e590c2410854328041ceb4bf0a3f11e5dcc9cc04ef4f12e26f8073f018b00a7c0a8502514eb206992bc3b6a12016bc0628c03b6a18127207d901b3c66f0cb4328041d613673750a2d00219500107388cf49d8307b8028f747462976e7bc076c01f3806c889e4fa8036a4cc10f127927a005d41af206781aa59c8024aec228dc42a680a3f828ec3dfb18dc1a3f06fbda8800a4ac292c4e900cb944040372d0c1074e81a53ae56d0ca810a943280428b306bd029f400543220402950d4100acc1f7b07dd428724e663a0a2c01cb50029244e107ec8197e065f0ac9ba01cec460062d01fa6064f8a9818b207e88187c0a7802a3f2bc67b666141f365f700b963506592e4ec10a3c40258c881066bc307294186462b1aa068e41be347c17a320067cc00a4812f428a32b82ae6e4073a10f018b007e881fae064e8a8818ae07df818780a6f02a3b3419ae0618c60a3c428bf0a2ac014c40415f97be07d9c1f63629068dc19e106f84329d0a0117706ef8584bf69f6d4e810779c02d940c106fb81c722f92f80028fb4b80a49caa429b7066a4bfdafc1ce3437062ac1f7d07ea4193527d07ef829a8062a41f79061cc02d94cc116c637073e91d41cac060d857380a3841eaa06b80be403729dc10cbd41c6f071de596cc2c14fd 0x147d2680a3d5584fc41d6437c066801ff20819ba33f72b078e01d3e074f01a2a23400297353037b065fc1ff1064d47e828a80eca7380428eb0a3b5a9d3b139d3b7b2bee6c10a7f08e43fb1ce01181e60965db4b054db1fb65a81073a3fb655241369a7d952a0400a5acdcc197707fa4192d965b40b041c62073803ccd9800a5a529418f707f9c18e10639429306a26a50a3b06c019fb1ec062946b01b2f5c7f41a7f06e9c18a100bd900a6f450a3ad4ec30a6e5c865b93b05a901d7507de41cf90a0e81b7368292e07bdc03835390a284a07ea0292d06dc80194c98107de41a6b0029645213029b92f2728074b128018f207f894d56c8b0a2e4287f063e81fa6278069e18dc1f7606db8bb8920292b0a4a5fad8f41b7000b652505cf82a237ef23b2ea063ac1b354a70a3c068050a8e41e3f0689c1f690718c1c6107ec4de81bbb2b565b432a072a74cac1075c424b8013f41d7206ba8dc8bb0dd01c640a3013f018684b608dccdc41d71068941b7b07eb404fb07b375070d09dc1e2e06de89d01fae0050a6c8badc841eed07bec1aff0a2e8bec18e50a2b004f91030a1dc1f7e270069c01fa60a39cfe8ba98bc1f6e2e6063a029ab07fc81dbc07d909a8fd803ee4d4147f4f407bacbbc1afd013dc293a081ff00a6bcba1bf81d22476063a01fb8581c59f066b14e4067913ac28b507ba82921) (cond (Nat.blt j 33) 0x10a9a41a3f175637062844981ef9062881ab5874cb3b05ac11ac283a07bf958c1c3457f4aa4a90029ab568570077f4288324a061edbb41da1068d419fb068955a95914801e3f3e007184056756f077f3ee594a410a5b88b4010c84012c1f6c56618707bda596e52c1653f01afb07dcc19e16a038ca54e0e8d4881ae306dd418e90bb26d063f49bfb67ed2c1a7d942a0400a691584d0a5a4fb01de83ac066c028220659819b20a099d0a88419ea1262281c0195090100954240656d50a815ef3ff07db41ba1219e81ae706b94df418ae17d06e9c1e271cdb028e44611a70c19bb061b81df300b654504282e060b01f7606ed06c138c00a5fd2ec484015084c100543250436d94e01066e0282a43f4ec4e04a44bf06ec800a5ed4e140fd1ff0094325041ae00629cf881dbe3a2066981ff8078f81db8075901c645bb95b642a0428bc0a2e81aab37a062ec8f400a5e14d510a7f41d362240a8e82aaf07cb1ac41f2807cd81cfe07ce1498c868107ccc1ebb0aa89acc28f20a3c019bd066a41aa90f9362378079b41ff5062e47ec29be078ec1d61068b48ddcb01b6136407da48fc8b819bf22d2250029765333c29f7074c9198293d07c9820a3e4e1bd074f819b873a3b2066f01ff40f81f90029755320a4f01f2539ab9ac41aa7062dc1b3f0053210041e340a9d45c028ef7ed0a3c42aa17ee (cond (Nat.blt j 34) 0x14fd150f03b618601068a81af25231419335f9065e818e10648d6b01e41c52d403a1d10106e0e84318040682a2f0a8b4352a079c57d805bf57d016f90cc05bd5b9016f01a67016ec1ae2016e81dbb016e7fb6a5241016dc1de4016dbfb619241016d0dfc05b3feda9290405b1078e005aefeb95290405aefeda4290405ac079bc05ab07ac805aa07af405a907ba005a807bdc00a2acd0029e84240028a91e00029e73ef002a7a3f60028a600ba9450400a29002ea50c1002a3800a86230400a28029bf57c06a701e01a029a44270788cf9c19ed0a18419eb0a0f419a1595062c5700fba9504307d902a7a070a01c381818e5061fc24b40a7a829e83f04e5078b16c400a6f55e81c27141a1a0096525041f62070d81d41c787fa078f140650a6850901e203e4067a0283a3c2aa6008741604efd2e419bf06a9d4d818e8062e060084314041b2a0df9dbc00576064581f2507b956cd5b829ae0018bf06ca019f67e54ae0e8743804192b0029b65730a69c1857e0291306f7c297b3fe077e8ef819e40a0e019e20a0d0197834c062a0e06bb212994e81953b20b041ee04aa4b1064a169c3a1952010fe8748054e118819ec3f6dcafb9b0428a2e8fdc6a0613194e81062d4056b0a6b992c19d70a5ccfd81df23b6066f02830066e8282c065c051018a00a3ec2967078a82aa07ec078b80372ccc1 0x42a2b18800c3b00a4b03f0197077c06d9c2a2a07b941c6f18fa802cebc19e8067b819f80a4ac2ab10fb0ab9c198036dc98100d8722041c2207fc01b82a271518f63ae5a817c1803265065b01b6307b841c6b659321a04f9400a5f818320685bd06fac00acfc1c95d81fa857514ea419e80a4fc29770f547146056c072981aee06db88d97c5aa9b982a5b901b82a31073811c0cd03214c2010c1c7f009641304cd8dd88ec1eee06e801cf00659d9901c601fb1b91bb3701ba001ae3072ad5e06c000f10e367a0e10a7f52801941c81a660699028ba0a2d819fa0b56340b0061d81a82bc2b8192a0a7c429a507a0ad9c707e901b82818c9b8a596c82c10a7a829e806ba41960581b3b43a065912064d02a280a7d8288290021d0d810c79d50ec86c1073cc79cba41ca32ea2fd001b81a600a2c819f60618078d4c6c82c10769c1b6b1e0432137002f42bc3ac2ec29f747a7c1b01a600a2d01a3e0a2c019f40a90a806490297f061c01901dc1fb80aa62e0abb8c07206fa8029949410da621804329886010d86218041ae200da964052841969301b3b064e8192a07806d9c1965065bc41be060e86fcb85ce988681a74db2b04bcc006f8818361b9060f9d0e98ac11b6428a73db2b0400690acd82c82903802c029ec46f501841a350a2a41a330a29419e907e07d063e41865641fc2ae3064b818e8))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41c79072bc2a720a8b8a9c1ee70a3d41e610a8d81fb506fcc06051c2bab06aa003b619016630a1d4bbc2b7d06cc41f27070cd6f41fe132007fed7b41d2d074dcedc3b594601660066d594f6cac166a0a99800d4069e8024292d0090a4c803c297800e0ba00e0a5f803429b900d069d40301a7a00b06ac40281ab200906aec020297f0070a6e001829ef0050a8980102af10030abd00082af701c0ac0689c19ff0a48524168d09c1c350a08c2a3a34907c842b74141baf081c7507c8d89d8a406cefc29751002590cc15a7067f4e5a106eb50941c330a0842a381d9a41eff47506c8dafd00a4e929419605a837e653942b047c0283c07ea1c856fd9e806019fb311cc1b210c19630a6f0507bf496bd1284a4074ace3bc18283b07c8c1af906becaa8193f4a33671edd8fb96a055e54989856b000c1efb0adb871265819f9292881d29471301a210a3ecee81a230a662c26e065880150c80106dd0d894ac1efc622014067dc83ff070b41ffb0a8c91bc1afd6b91244a00749ca067f428f33b806884197806ec41b6f009432705ba9db8283607ef0262926b064fc1ea407a88193a36056707a995a02a23073c88c878c00054321041efc5bf010067cc446b06be5ad55dc1b79120fb95439049b18941973fb94329041bab00d067e82975067a819f80a4b42ab30fd46706406509db09a81ff4072 0x4cd428a862c42e069a8994292a0ca6328051c5952a4ac1071e028f60a6b53cee9be4ec10e500306a0697c2072060ecda019b9266066d01b2a064f819b60a2910c4ee81bec06fc0ec51cc29bb3eb06af02836065ac1c70001a820717326b6061c90c0007006906b8085e0282be50a0b83e17ed7f01d6a0c1b6a06db88ec2a7b541920b04006b067146202be30a0b17e4036d490100b5213042aa5073a8187e0f407dc81de467d0095403041ef90aaa8006a0640840aefc1af40f7070801c245f40a9ec00610640bb081b6707cbc1fad072f41df50aa88006870181e7c1841882e92f43d418690a8f42a270a79c28ba06988bf429b10aa84e9c1ce6071a01f3c0a0b01fe806f801be27780a9e4197e063fc00670635019560610600f40add41ab75b767344907cc41ff30739c1c69008642304282ac84db2b056c41d3f0759418775fb0ed64180430aedc19e366e07d982a755a15b1679fb93109041f3306eb42a225bb7730018920ef0618c1d380a9a41a3c0a5e41d3c22d061d01f6206ee1d7210e8107fc610e486c16b95b80a9ac1f6807bb99c4050c3840a5f119450c1bf708287d2f70ae941b3907bb41f2f070ec1f653286705f53bf019072c86071f82a770a8cc1fba07bb01e6601200ed874042979082baf1430140eb06c841b392f30a8c028ad00f695501aaa666460072b802550841) (cond (Nat.blt j 38) 0x162643e430323068bc1fb6071a000a70af06030a8c1b67062c11b819f04a84ad6350a1cc18ec07dd44854d41cab1330a0e4a88db828e107ebdfd5be5cac19640d0f4632267007ed4a859650c68142d4361362e1002b5e74a2a106d9418ae46c4a64ab6330a1c509802a5910175c864a04fe58f03902863002901e028876c2a86141f7427e06d8818ab469067ad28d2a18c0286e0639c1faa7263690a2f1fc01f700fc530072984b802a508c1071c5ab82b64278437fd86429058c58809804c19b84a98d21b690e81278279003134002135001c42901f1506e80c289621060dccc42be6201b3c06e9018a5463067944067981ca80a1a190e486c1063818adbfd0c6482c12720a0881b660f4528001b81bc2852079141b390628918019e2069d49197f82be306e84806df4183406880717a0a3ac28bf7a00a2f50c032990a010a1901b64653a92b0549429b80f1ba6f94b04006a075101b79142060c019fc5fa0c5d89c428bb0788ddf01b6507ed428610ef072958dc0309a45c81b340a3c09c0007507207b06ddd7c01c297f232b06b942a22001b41c420a490293e061841c28001e41c8a066241b7306dd528c1862211e4187a0096547050dccdc28aa62e072e824740c18aa0a0f0006406f211d019b906fd428e10a2d41e2b42607f9c1b3b0e94fd001c01901d87063181b91d81877435 (cond (Nat.blt j 39) 0x59f99f53a92cc5b81cbc078c14e588681001dcf1852d20e10b309a801a270e90a884292e0a4a99e84e85ad3e01e22079a92c59f000bd08189113713f06e851d02929001d42f0d0614040be56a6b61360e706e801b7c0a4a01f227620020b06a50022c1d3a0040e10720b50b9782bc1a604e106389280e80256753613313807d9428253384a5079bc1a2d0a6841bf9002ec2dc2e81c430ad703808068fd38018e147f37f0a3c99d8abc2974466111bc18310aa853c09cc4e81c260a5901d2426d0a7b821671352740a6801e70074b15a44f12ec00ba0700ac242b82e420bf0b67018300aa813bd2fcab82973063811f91941c250a58c1d2337e0a3c59d50fc9c89b95a01e6f46a0789528c59429a1467007282d9a0be06f0b90ad19b071d81c60070d06dc1f620e73b413026b4be5640a7b02bec27113a6e74b9567079b91a41e2c16500906d0c292707aec7e41bbd4bd0a0cc1a3c071b40182a52e40182c0361d0a010055028f30045428f80030b00a4a40082a028f8002d419819522a906db4a062d91d12b92cd8ec2879076a50b83423243b818f90a1b401504081002cc2ac19100c52a706dac18b44724ac4b107de44954e58e42877072bc4dd1841d3300643240418e407ee01a31071a8007e0b10a90620a03832a506da418b24704aa4af07ddc48d4dc1cad1353700a38d99c21908601 0x400830eb6b40032874e80030f707a8000c19c1e37002414b00085f8008775ab000966b10020ee16800307206ec40085a000df0a4dc009e0a4e80083ad176f003a030bd0bf06b3c2103a8e06f881f2e0a0e05a45881ee86aa6a66a54f2073912eca176078e00103a41a2e0030e9063cc0081ba50020ec063b40092a800bb07b4ca0b70b906524390800cb86604ea01a2a0ec06e8456a311d9c32d90a010a0c05841ee0))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1434 : CC8.value h 1434 = h 5 9 10 := CC8.value_turn h 5 9 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1434]
      cases h 5 9 10 <;> decide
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
