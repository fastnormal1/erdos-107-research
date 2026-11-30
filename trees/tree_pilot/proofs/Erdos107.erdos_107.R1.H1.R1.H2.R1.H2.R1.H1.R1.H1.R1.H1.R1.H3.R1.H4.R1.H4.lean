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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,false),(2220,false)],[(1930,false)],[(1434,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001ac0372e4c1001a4036ea54101c00edc860406803b721010018c036e610100184036e6081002e4036a6081002dc032a6081002d4032a6001002cc02ea600101700db9720400b200da8730400b000ba8750400b300d98730400b100c9871040000004f0403b7190101700edb670405403b6d94101300edb6304010036e598100000023c100db9640401c036618410019c02a5d941002881e002a1d941002801ec0261d94100400edb57040000007f0403b6d541002c0036a5541002b8036a54c1002b002ea5541002a802ea54c101200d98510404002e6144101100d97510403c0325d44100d00b97510400a100d875104007f6c02a1d54100244007c6002a1d4c1001e9b009875504008e001dd8009875304007200a965604007000a965404006e00a965104007400c765404007200a76540400700097654040000003f0402a6108100000037c100a8745040100261d14100000007c1009874304010021d91c100000003c100876450405802a551c101400a954504054021d514101800765460405801d9510100c00a95350402802a54cc101000765340403801d94c8100400a952704000000ef0402a549410000002bc100875250401001d949010000000bc100765160403802c8414100c0052105040280148404100800421030401801084041004003210504000000bf0400c840c1 0x1009eae4c84241009e2a4c84241009da5cc84241009d3d8c84241009cad8c84241009c258c84241009bbd4c84241009b394c84241009aad4c84241009a194c842410099bd0c8424100992d0c842410098990c842410098150c84241004f83fb72a01004f03fb72601004e83fb72201004e03b72a201004d83b726201004fc3f6e6201006dc3faa6201006d43f6a6201006cc3b6a6201006c43f2a6201006bc372a620100516c0041710040e9003163002164006a038832ea6201004843fb71e01004a83f6e5e01003f43b721e01003ec3fb71a01003e43fb71201003dc3b721201002d032ea1201002a832e61201005d836a61201005d032a61201003b43b71d2010028832e5d2010028032e59201003c83f6e4e01003c036e60e01001e832e60e010059836a60e010059032a60e01002f43b71ce01001c832e5ce01001c032e58e01006a031d94e01001b032e50e01006901d950e01004d832a60a010019832e5ca010019032e58a01005f031d94a01005e81d950a0101e0cb932804017607653280401280ca98180401720c76518040170076541804016e076531804016c076521804016a076540804016807653080401660765208040164076510804007100fedc40400a700fedb50400a500fedb30400c50022c00a106900edcb404007f00edcb104006500edca4040000005f0403f2e801) (cond (Nat.blt j 3) 0x4c906b2ea5d424100de0cd2ea1d424100dd8cdee61d424100b83b6d9424100692ea59424100af3fb6d024100aebb6d90241005faea59024100adbb6d5024100d945eaea55024100acbfb6cc241005daea5cc24100abbb6d8c241005caea58c24100aabb6d4c241008a372d4c24100cdc5b2ea54c241005aaea50c24100a8bfb6c824100a83b6d8824100592ea588241009f3b6d4824100cac582ea548241009e3b6d08241004f2ea508241009d3b6cc8241004e2ea4c8241009c3fb6c4241009bbb6d4424100bf44caea54424100bf8afe61d4424100cc3fac8424100cb899bb6c8424100cb3ae48424100ca84a2ea48424100ca0ad661c8424100c9bb588424100c93ed88424100c8bad88424100c836d88424100bfb6988424100bf2e988424100beae588424100be2a588424100bdbf948424100bd3b548424100bcbed48424100bc3ad48424100bbb6d48424100bb03a2e948424100ba8acea548424100ba3d948424100b9b9948424100b935948424100b8ad948424100b83f908424100afbb508424100af3ed08424100aebad08424100ae36d08424100adae908424100ad2a508424100aca5d08424100ac3d908424100abad908424100ab3d508424100aab9508424100aa2d508424100a999508424100a93f8c8424100a8becc8424100a83acc84241009fb6cc84241009f2e8c84241 (cond (Nat.blt j 4) 0x404a5eda95390404a3dca95390404a12b6fba953904047f2b4eba953904042a2b2ba9753904047edc8753904047c438ba8753904047a43bb9875390403e4edb6539040362dcb65390402a6ba965390403b7ba865390403bcfedb4390402a0ba974390403b8edb643904027cba9643904046527aba9543904046642798754390403ab98654390403aefedb6290404263fcba876290403aafedb529040439eda9529040437dca952904043526afba9529040433268eba95290403be266ba975290404323eeba875290404303f1b98752904037aedb652904023eba9652904036fba8652904036fb986529040372fedb429040236fba942904036eedb7429040232ba9742904036aedb642904022eba964290403f722cba954290403f83b99875429040362fedb329040226fba9329040224ba9732904033cedb6329040220ba96329040338edb53290403e71fcba9532904032f98653290401f8ba9432904032b98643290401f2ba5432904032cfedb6190403bbdca95190403b91eefba95190403b71eceba95190403b8374ba875190403b6377b987519040320edb65190402fefedb4190403ad1e2ba954190402fafedb3190401beba973190401bcba943190402f4fedb2190402f2fedb6090402f0fedb50904037feda950904037ddca950904037b1b0fba95090403791aeeba9509040 0x1017b1486d02c1017a8c86d02c1016c4f9aa56cc2c101799486cc2c101791086cc2c1016acf82a56c82c101781c86582c1016f8c86582c1015a61d2542c1016e9c86542c1016e1886542c1016d9086542c1016d0c86542c1016c886594281016c086550281016b88658c281016b08654c281016a88650c281014d61e54428101699085d42c101690c85d42c1015cd09d94281015c4c9d94281015bd05d94281015b55f085d94281015e885d50281015e085d8c281015d885d4c281015d085d0c281015c885d08281015c085cc4281015b9085942c1015b0c85942c1015a9485902c1015a14858c2c1015988590c28101590c85502c1015890854c2c1015808550c2810149ffb6a564100cd51d3fb6e164100cd11cbfb6dd641012bb72a5d641012b0cd3eea5d641012a8ccbaea5d641013fbfb61d641013f12e3f2a1d641013e92db72a1d641013e12d3eea1d641013d92cbaea1d641013d12d77261d641010fbfb6d964100c8beea5964100c83aea59641010e3fb6d9241011ccbf2ea5d9241012bb721d9241012b128aea1d9241012a9296e61d9241010bbfb6d5241012f772a55241012ecbc3eea55241012e4bbbaea5524101190bb2ea5d5241012e3721d5241012d91caea1d524101083b6d9524100dfb72d9524100b8aea59524100fd6e619524100fe3fb6d8e4100fdbfb6d4e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1013faa6d0ca81018be192a4ac101a921cea4ac1018ae18ea4ac101a821ce98ac1019fa1ce90ac1019f21ea58a81019ea1ea50a81019e21ea4ca81017fe1aa4ca8101ae19e61d658ac1019de1d258ac1019e99d61da54ac1017e619654ac1019c61d254ac1017d619254ac1019b61ce54ac1017c618e54ac101aa19a61d650ac10199e1ce50ac1017ae18e50ac101a8998e1d64cac10179e1964cac1017961924cac1018f61e594a81018ee1e590a81018e61e550a81018de1e58ca81018d61e54ca81017f1d654ca81018c61e50ca81019cd0dd94a81019a6a576c6c10199d1f2a56d86c1011eaa5ed46c10189e61ed46c1019851daa56cc6c1017faa1ec86c10188661ec86c1018ed1c2a56c86c1011baa52c86c1011b2a4ec86c1011a656cc8681017ca1ea48681017c21e948681017ba1e8c8681017c61ce546c1015d618e546c1018b17b61d6486c1015c6192486c1017a61ce486c1015b618e486c1017961e5946810178e1e550681017861e58c681016fe1e54c681016f61e50c681016ee1e588681016e61e548681016de1e4c8681017c509aa56d82c1017ca1d6d82c10108294ad82c10188a486d82c101881c86d82c1017f9486d82c1017f1086d82c1017e8c86d82c1017e2486d42c1017d9886d42c1017d1486d42c1017c9086d42c1017c0c86d42c1016dcfb2a56d02c1 (cond (Nat.blt j 7) 0x40060821d76cec101cf7236e4e8101cee1f6e4e8101ce5d36e4e8101fe21d728ec101b861f2e4e8101fc589aa56e8ec101fbd892a56d8ec10188aa52d8ec1017fa952d8ec1017faa5ed4ec101e9aa1ed4ec101ea661ed4ec1017e2a5ad4ec1017daa52d4ec1017d2a5ed0ec101ef57caa56d0ec1017c2a6d94e81017baa6d90e81017b2a6d50e8101ee1dd21d6a4ec101ed9dca1d698ec101dc21ea58e8101dba1e950e8101ec1dc61d658ec101dbe1d258ec101dc9db61da54ec101dae1d254ec101bbe19254ec101db1d9e1da50ec101e91d961d650ec101ba619650ec101d861e594e8101cfe1e590e8101cf61e550e81016b2ea794ac101b936df94ac101b8b6db94ac10169aea790ac101afb6db8cac101af36d78cac101daea576cac101db21d76cac1018db2df54ac101c92a1f54ac1018cb2db50ac101a8e1f6e4a8101a861b6e4a81019fe136e4a81019f5d36e4a8101ce55baa56d8ac1015b2a52d8ac1015a2952d8ac1015a2a4ed8ac10159294ed8ac101592a5ed4ac101bb2a1ed4ac101bbe61ed4ac1014faa5ad4ac1014f2a52d4ac1014eaa4ed4ac1014e2a5ed0ac101c854daa56d0ac1014d2a4ed0ac1014caa5eccac101aeaa1eccac101af661eccac101bdd4b2a56ccac1014aaa52ccac10149a952ccac10149aa4eccac10148e56d94a810148aa6d90a8101482a6d8ca81 0x1001872edbf65b04006485cdaea7d96c10018ffca9ed5b040061b36dbb56c10018fbda9eb5b040063e72a7ad6c1001866db6eb5b040063d76a7996c10018f3728ba9e65b040063d21fb5968101ef32fad96810018edca9db5b040061cf29f6d6c1001876c97db5b040061d2a5f6d6c10018e8c87db5b0400639818a2a87db5b040063872a7596c1001867ca7d65b040061ab25f596c1001868a97d65b040062f321f596c10018ba061daa1f596c10018b5a9db65a040062da1f6d96810018b487da65a040062c8186ea87cb5b040062c01871987cb5b040062aea72d96810018ac87ca65a040062bc18a7a9c765a040060c9aeaa5ed96c10018a60618aa1ed96c10018a40619661ed96c100187fa95fb4b0407ecedbf64b0407eaedbf54b0406aeba9f54b0407e6db6e54b040061d6a576d2c1001876875db4b0407b3a7db94a0407b187db94a040061c21d72d2c101a82a5ed92c100186967ea95b64b040061aa1d6d92c1019eaa5ed52c1001822a87b54b0400609661ed52c1019d2a5ad52c1019caa6d9528100183e7fa875a94b040060f1fe21d6992c101fda1ea5928101fd21e9952810018367f7875964b0407fa7f5876954b0407f3879654a040060b6a57ecec101debb6fd8ec101de3b6fd4ec1018f2ea7d4ec101dd3b6fd0ec101dcb6dbacec101dc36db94ec101ffea576cec1)) (cond (Nat.blt j 9) 0x4cdc1a003219501c8fdb6a0407f47e61625220fdba78056dd5b54c59c4036d95410e40628c187d062841873061fc186f47c6b47246a667a98b721a05617f2792662d90a814a86e9d2d4ac10cdcd74a97a998b632a046f000cb7438056f32bf6de810ca74380405bd161076421805d9000ca97280432a5ce014a5ced4ac108732180407b41307e90608418777aa4ba0feca8805eb57d52bc38c2c5300fca84043f2a1201065a0e0655a35394fd63d061c0186a061b81860061b0183c4696a16f16736670a97218040354c941984b53b045ab2a754ec1202a4c8601084321804cf42a5d0e01974b52b0421d0860146e73293b642a044b4046e76e97b632a0468400fc8708043f21c60142e33c6a00018bfcafdb9a040064dfb7ea628101eaf236e9e810018b9c8db97a0400648765fadac10018ffa97eb6b040064eb21fadac10018f6ca7db6b040063e725f6dac10018f7a97db6b040064cb21f6dac10019300649aa1f6dac100192e064a661f6dac100192cc87da6b040773c7dba6a040771064a21f6e9a8100187fc8db96a040061f71f6e5a8100187b0648a1f6e5a8100192087da96a040063f818f4a87cb6b040063f018f7987cb6b0407ff063ea1f2e5a810018f887ca96a040063d818f1987ba6b040063d018eaa87b96b040064a72a7f96c1001927ea9fb5b040064976a7ed6c1 (cond (Nat.blt j 10) 0x418bf2ea701b03198d15a9ce5486810b301bc18d8a1e0e58868106760185db41810940641a8fc97903faea2015e936706a7f900183e0f8062e4183c065a9bb9ab98d17a87815b802d949c17b5359061941e8d9ca066943b58dc1d0971d063839651a044009873104b86a5facec10647f4065001840321cd01317520a04320c4201006dd784fecb7610018340ee6a41b67ac401c4cf98a91067ac196056410183c12a5e00f006f060c8186d0c2e43f21ce013f946173f5fd59762d1092b906218721fb5e0018320ec6a21b47aa381bccf18a0f067a4193e56200feba404183962f1275bd0ed06c060bc186a2cfdd0fdcf57ed4558ac03aa594119d7c32194e01c7da65a06997acec1ba6532905f99701d8d0df25b6cac10c9653806d97acec149f893001dc32a5c6016761a877e007521004188cbd88d7ec31d48601c7d865a0419ba0f95af6b30c871080401d4400172700952100432a48601483f6a5e01c7da96a057dc900eb65507ad944241739651a04321cc60123727f00eb53507ad94ca417b10753218040c8feb6a0763fada81dafeb6a04321946010fd87180458ae9944241016e002594841719520a0402a58901eb65209076a7adac101ff019747e800fdba405fb5fc5a061f81870060c9fd480a30a107f0feda8805566a5b00ee466009852304321c86012bc72e0628cfc832148601 0x17fb705ccf4127510f2061f40066d81a750ff066bc18e25f213a063917e019c18e675cb9ac99998b17a08a07f0025d44c1009752304025d4cc106800db52304182e7b837800d65270419a00bd0096523041a73ca9db6b072a7b5ac10606b67f2260236067881935064941e03fb66201839521a06125486810cb841804f16600eb9730403b65dc10ced65fe3b04388186d0212d94e8197b653a04bf02a5cc60107d0843108041f42a4c4201437521a04ae3235d0e8193b621a044ac03b5d14136d501829557001d03a4cc90fbb594ca410018bf068d818aa0638c18b82402d94881065b81968064e01ab977f7f316b1e91e70ae00eba550438f2bfada810771af0ca65280418ae062c02a82e2a5bad6c10d965180529802619441067a42bc4a00062e1b062814066f5371d7b07ec47c0a407e09a5c0065c41a300ba061fd6cc032e61810628003f6d9416771ff1fd0610ca9748043b99b98897a06b8cc1d25486814ab6c025d50c10cb87180461e512797b654a07b5950a41d65fe4b041d5086017f1002cc321d060107d4272f187b654a04bf8014c84c10743218079950ca41007c9366800300eb9650419ad2110018fa1650a13d8f401ecc9db65a04d0c95218058e80061fc186912300b952704b0feb98805dd518403ae55417b00620a306190187f281f5df87063a4312eeb96529040)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4d884898b12a8b721a046f83210860162c3ec1a4c8db74a046e564f55c6a002ba97b651a044d805f80611a97e66e02b85fe7eced65309047ccefc18c4897bc1900066067f41b68061801b61065c419e72201001d884015f5061ddfac32a58a0100196b070065b818c19e41fd4018819630668019b0067d05b81931661064d45c8021c84816722721ee1e01be2280ca821805b85a95f976dbf96c166a067d419e7067cc19e3061d83d1fe9fb85f80394c94136d2f1a8b642a04cc85f97f2a2d8ca814231ae5fd839721a06125c86811730ca83180432a10601a84b53b0469938aa2dd0e81174b74e52b072bfade8100ff8ff03803a3ae594e4163d06c8019ba0ca963807ae58ca41b96e53b041d8c8601063bc03819af6c1920064e49a8300d9651041a741236377b30e15bd3f513c001aaa2682819790678c1b2e07c839652a0529c32194a011390fc8728044a0485ca5946811697a66a05beeb6530904dff23594e810c8732804320c86015ac00192b00b9651049d09c91f82d858c4c5df95d000678c1926064a4192806a88e00ba5230402e548c100b7523044a418ee622071063b018f000b65230500feb658049c09b81a29067c819650a8064cc2c1273a6726381fe281cc18620ea0ef0cb521806129486810a144032d9501481b4222d0ed06b001a79209a003594941d65e32b07b5948241 0x47994cc18ff0e30ee0fe001a7806cdc19a66ba1290669019a80b6060060b9ca1bb9aa8ba8025d40c10e512c641ae4314c46060e4ca419ee0630cb8428042068c48c989878c0147f19a59941b7b59502410f00f112b0a97328048818e54ec7fc0066e42c0752c50197e69ba0dd0ae1a901a610bd1bb6ae066899807e46fc8ba5ed94a8172f6f3070069901a36427068c8dd418e5061a48887cc7b4f1f297b642a04f00feb9404f66b1610fe9738047d07f65d394ac10741fa1f95350019b2066cce065e146e236e2b267e6fc0608819b50aa068ac9901a3b0b71b56a8065f02a772a596414002594cc10096543041a18dc1a3c068b81a2a062f47c018611e506942900b964304de802e588c10a9642804d8802e58cc14bb6611f40a9632804f986c59887988818bae5f94ac11f100eba95072bfae6811ee1331e75290680843208040065ac2a83fad4a0106af01f01a2d062d06ca9d52b05fcc19a6067f08d59e4196d2270af06c80025940c162a1a94644b212600b962506e5b94ac1061e018ae53a2641ef1bf001dd20d9652804300ed965041aa40ab225001d0f4f0066c612594a81067801a41981973067b819fc068a81b75068902805f8196167106597b5944241829651a05128681a847f47bc7b487f56f16b54a065942815ea067de12594e81067c8cd418a50ca8108045886b103ec476) (cond (Nat.blt j 14) 0x1069e8acc1ab0141903a07bc186f2f3da9e53b07fad482410ca932804566e0e8001801ab00678dbcc8ec19e7068801a28061b5ecdd9dcb4d8cbf4bc4bad184ee4abcd24a94a844a44ac1b7a12807c06e06f06ab01aa66a5069f01a78062f4192d064ac8908fce52d261ca9d54b0765b94ac152f52d66b6690e5232963b52b06592d4ac1c4d963a04eb8310c86010c87438055e00601aa8066edbac8ccba45067e0ceca9cc85cfdeac1afe06bf0f67d107f03feb6529043fcd816068cc0069f159c192106346d5230670019b86be319e88cd506a95ba08c0b9803fad5417213ad2bf2f1066ec19fc26729ecdda5cb41aa0069e81a70069b018b10648418ff23323c00d54250489b21f54ec122bc87d54b0592296726a42372362355700690c432080612a5ce81c4d973a048af65f94ac1cafed9a04006d8419ae6b4099c08a47ac4d01aef7320f02f44840eb1280fc1bd065a0006a841b601ea13306bb81af0066b5bdc4d9cc43bdfe43b4bcdacddf418372819af6e3132066c7fad942410653320689c6227208f100e9084983e86ec1966001b3e069fc19ad6e1130331067d819ab77b2f16b1060d5fdc3adcbc3b5bd44d052263c19250f50f6068983d039c18e30e906acc3ccc9c3b019af0fc0fa00ed975043fb5ce0100d973204006ce8cac19f01469d8ac1921068da12a5ca81185001b380e6 (cond (Nat.blt j 15) 0x162f065b40060f068c1c63060b0197226663c06fe41afb0c7510804025944c10659802fb27a068fcbe41a7e00dcb61041e02dc1a7706bf41aed0cb65280419ab325109e9a5e700ea5220419a000fea55042841a633631b723f001aff071a819620718c1960064c81af906a941ab5124065b1be0197a00c87240449018ed0c96528043d003210801487f58b52f5c8401cc8401b65310904906485be5eed2dca906e1abdd2594a8196c420a0401d08481301c6672a426b6541090402550801729541a0432a50a017ec063f1ca00729531a049ec18b8778470068881d50ca010d29cffdbc6d950c241000321d1010c87428043a9aec006a844a84c07bdce594a811302756bb062c4006accb808fc1a242be068f49856b8247e5b60c3d018b8680063bde841ae62277b5001a222bc23f5ac06880ae0325c860106b9818f92bd23c2bf165068e81a6247b5b30f15dddfb6a5964106fd41ab12365bad6c1149b01829c7d964a0525747d6d836ec067b83658ca0143d003f1c060d1b01b9c19ad0d9642804ef805a376f06ae96ac1abe4c1c91feb532907fad502414eb4373bb1f217a2675a75a36e56e3193d4025cc841749321a058943fc6847d11f51c5c64c82811a3432650b04006adc18ea068ac1a33c4da93a071f6a4e814031cc86015a7569407dd595ce5086810c74218053a71f6a5281001a24 0x40062b192e2065f0a904981d80068a41af23752f407b07806ae4dcc3cc1b241790d2b42c83e83210c601588a48ec18aa001c6606adcdc4025d49c1072dc19e6009721304bc84b8dcc7e41aee3712f0077074071a16dd2c7d965a054e932bc341ca7259831f6d9681066ac3b41b2e00654350402d95141068f48ec18bd0d95438041b819ba654b21b05ce550681839541a04bf49d4187f0018b6d96eb4b041d908201feb4209040070ec3881ae17f4478c75db4b04bdc18b100db4250419a02ad066c8866e739510a0400729419b467e067d01abd3602bf066063070dc1aa433e0be2a1064061d98897c889cbd019781d4a9d2594e810c8730804aa838c01d0c0812a8475543620b052470468062a8197c516420a040071fc19ae067b89ed7f0025084c1621342dc186f2205eb677741bfe06ad8ce4ae1f701c3033b1e1069f4cdc3d8930365952010db6548051bf65bacac122606691d2594681653b21b043254c601381c6e4ed065dc18af516320a040060d51950f4150c8601061f818b4536421a053d4a001aab32e2ad5110709419e226f5e00659819b4071cc19a25f60093213041bf2060eccbc6d43a81ab20c754180431d50e01546321a0550d886c106294018c80c14e207532080431d4c60100c75320418a5531620b0403254d810c9310804310c4201c4d953a041d3657acac1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106807d06e063a81cb33be26417906d844c01a2014193c32b576c75d93b041937d93eb2b042a41a28749510a05b94017506cf5d254c6810b80a40b906894013444bd41b333b63350bc0b9077067626072b4ee08f81afa3b41734ee1429caa418b8572064c81802b7facc82416fd546320a04bddc6550281001ca506cbc1cc190199e3b23310b80b506306bd8ec01841cf706898188ccdbc17e01ca93b423a16f06bd12101d4bf9106f07f073a41a2206bc95db2b05a8432550e0106a80192027e001b2a12d28bb9b06cb01c01857d4ebccb82d42c81ca600ba96504ec08d81af23ac16b57c0738419325742fd064b8b9cb943067f02c369bacac14d8cc48c0063f01e402d084c10d9531805bd89e3657ad2c12ec4bd065719530a0418f6536420a040071e5206c8ce98c942b02a419d7601aea3a4541ceb067e963276e45ec5f6071f4ea08b84901b35163060d818267d9d870098741052f418a14a1063bc1a750fd273063d71f6552810a6067c802cc84c1070276007531006d950ca412ed56f001c73061a818b606bf418523002d94d413a122713c0a512637137f2fe0a2401ae337d381ce4067ccf3205ef066ec1a330fd06cb81b3e06c90021d09810bb26e123417520a048c8321042011ca9818f410bac3c818fcc7d953a061254c68107c067067a0006a941a77849632a0765bacec1 (cond (Nat.blt j 18) 0x1001cfd06e9d0a8ea44c04b5588f6419aa009653605794bf02a42f419db8c1b6d4272aa06b95d3aa06dacc932765968177a36b1a606f9cac4025484814292af1e4074f81d50c6011dda0ccc021cc981334317420a04c5d50281b654209041a24839542a040073dcdb001cc40815e9b6431090594ed0ac15e90b600b681b793fc37b1220ff073cc1b603fa06dfc48c5e81b3e06e852f8bd82b832d952014af2e22f600c952204182e0053212040314c941067d8031d4d8152b16d0c7542804031d51016b306bb71361ce8116c1786ae743952b045e00401b6f3f23710f80f5073a41b750f906cd042ec0a40cb653804bb01b270609c31d4ca01067e96a80073881d69349c01b6c3ef36e0f50f207398fc49dc1b333ed16d1ac06cc45d81aab3e1761009521404ba401d484812bf0d9721804cbcdb40194c9016e106d575c95db3b041af606c901a2c6be6e4634067d0ca4ac4d8cac8ae801d04081521541630b05952ccac1009541005ae032a506010639c19f70ff526430a053e018e4001cb606d80f8cd883a4398f949ac1b273e1072074a18cc1a370733640a407507406f065081aef06b85adc1b4016074aa41b81b3f0a30740749c1a3606c98f80d073dcac859c01d50c81743921b04400c5431042fc314c86010ee064f88004ed82a406ce8ef4cf038c3801b213bb20ab42a44b4321d0201 0x1061c0025d040100e1ec481cf5064901da70718cff88ec32a59201064fc1c74069f419a9071c12dc1af70698c186f4bd0739cfb86c59bc6e4fb06c80412d819220718419a8071bcfa49fc1af4d54e52b04193d0719354f94ac10768cfe8fc41afa06980186c1e806ef01c2906eb01bae43a4381f61f73fc087431805a850e5c868127f00972120432a50e013ac6a66e0061d90a418623f03f52092fcc9d743a04dd0324c8601319420a05a9432a4c601005064cc1c3a065f41c643be27406ba49d569c18f7075e81c363f1071a01a71071a81a7d3e806bc41a370618c036d94c1073846f81bb206fbc1bff06e90aa0182c2645781fc3a642e6ba6bc061c018724232af4203ea73c3ef2f6cafed7a075d394ac1001d301bb1fa06e841bba071a90f50ecef058c5801ecaf81b01881af97af37e38e80f18eb00254c8010649988b1d7acec1009432304de4c844ac010c84811aa321064f4c9c294ca41cd5c40074ac6d81be707613e741af42e243a2e01f51bf42a0672b906ed50e0edc4ec1b7a43206df01bbd20325d06010c9743804bf72365d2812ea0ba0e2843952b048e06e2d94c82411e3417320a0419aa001d24070f81b7542f06f137581aed7a300c8712043fb1c6013722b037006eb10bceb84c86b47b0bdcbfc600975410418bec75eb4b04025509c136b3e0719420a04cb439cddcf5f5)) (cond (Nat.blt j 20) 0x163206a99df864291e1001c2150be08955a50ec1baf3cbd59c41bbd56d073bccbcdb81ac1d2c070d8790ddc7941b731b820ab97fc4bc1aaf6f7062f4dbc007080e2244d5a0db50e4bdc1a85072a5bf9dd06dc3427062c86ec1dfe1bd081aae062b02fd9a86f01ab8066a018e4001cb906ffc88d211bf4019509411b91bb30bd5dc90941be6063e8da4456643806eb0bc99b81e204370685fc5fe1bd1d4c5902c1141a7f1bd5a3001cb606ff0f2f322056443606ea8a2f066c06ee01dfe36943506606f9018f8367181dea0cb8728050882d41b35062dc18b506aa41a7d5f95a1749532a046e86cd950c424106dddca50c6811b35f81b5001bf728bb87ed4fd0c41ba514bad99c1bb3077e4d90ef01848e8fe9dcdddd7d41aa55e1db6fe3b0418b206debfacc424106dd5bade859cdfb4d8cef82ccfd02d02d82ddaac1aad0710b8542630b04197876c578007dc653b42d360236741cfc00feb65041cf906ef0192a52646800ed65304ca0d8bf9950e41e65f43b046bc1bad0181f23f106ee019b0069a819662a73fb4be071dc1876071b41afc06c90aa0b5ba1d190881099ab0e3ba09bc018a6007c41c225c1a69061d419af071d8fe81b23065941c6c06edc64634bd3f02a606beca1ff4256ab2ab068a41c7e06aeddd419f1076c81cf42b7d63e52b04776e43209432180721358ec15f60f50ac (cond (Nat.blt j 21) 0x49b41b6723d6fd001c622660755aa3af3391aa0ac071b41e2d6f606cf01afe00db625044a07901b371e77f723b001c600735ac074b8db89916a11e8cdc1dbd0aa075aca8db4677b425790036d914106b841a31063e5ed421a84314303e7078a9cac1b3917e06c8c1823077f06ac6887a40070f9d0953218049841c1695088cd1ab54c9902c111094021cc54113a0e323213b7c1aff009531205ca01fc0060ac18311b172506e9404d0fd767e3b106b5a407491688643d27b0a20758419c1c3b7b01d4c054742346ac23300c743405950c82412350698023ff060c0182a1b406ce9bc0023906857d3fa07f288b0681bbc1af1001c340675a0074815f8036ea00143827607d074f0188e43a7abfe65429054a81bb03297a6459e0eac1daf2362c42300c7431805dac1b3d1af009543005a905ac1c46001c2d0708c8cc1895dcfd01e4036e9981070c48b44c41a3811ce9a881b34fda6209046ac5e01821719430a04fd40795dc1cf933922f57346507526e1743fd1682283b36e11b306b9c1aff541620b05ef9ce504281008b1b570462072070ac1b62006521305d9ddac1b2b2253f92262246bd001c26148a9956e4602fd07006c8801cc8481077cc021d09411ea0be1bd062f81ba206a99ce550a815a7001c22226555a90f10ecbe41d7f078901bb040bd99c81bbe09780306f901be2674 0x402e580c1062a9d8a596d8ec16ab3205f95f75f50f8071060a599c032e600100cba80041d2807ab41c79071de4c6d82c15b60ef4e33f76be063b82c41c6c4b10d87218049a440874328053c4025d0cc1063d5a9c990051aa018b087ca94a0598e1f6952816a40c94328046edaf65b055b01c78c9db54a0550ed82c1063e91b1e8aa76cca81070bd984000f653507d950c241070b018f677e468005074d80372e0c1004074d00372dcc1005064fc0101960003074a80081d2b001c732770bd0a636a5bb077c0f801c84198c44f8fa49a479424680be6b36ab727069d41b3d4c7a01b69161060940071c89d82956e8efcda43158c09f46e88d88a4fa04f56f81d3e5bc0604772b50bc075ec2841a78fe65329045855a4e725401b2d347d0006f2740a35b84aa4730ba3bc070e819e25a44e6465fd6532904e980071b81b49c82856d90cc2e0700b9535059f59ac1afb069b47a8400b43230402e4c8c10608c7882e4186512c067d50d04b4efdd8c1e039c00690b40d9a01a6a1e7069c10fdad98d09b81f56c90bcab403acc94113b06cf44f1fec4a84ac1a731e0067c4183713d432001c6807b5b4074d16c9646d26c5b03b533f2ab0b2075c41dc90788c4ccef88b09cc01d500811371fe1affe65409054f836fa141b22749310a047a002680775ac3b106323a0ae071bd1883e1d2588681))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1065c13f2a76d0a81001da96ec577641caa2eba9db54a04007a941de70ba37d0f0062a01f40372d8c15e5073e43254ca014aa5aa432007532204325cca015e0073d01ea543407ca8af81d3d849532a041c40254c50122e072e00254c88132800b65330418a21a20d95328041a03a1c86012ec5fe06246f12978195a073e0f301f9b821f2d9281204679a96db4b05f096432804b813553ac1975065e565000ac06df81a7e3c1822065d93a800ab4710054212059d81da5069f196d0ca81002a19258ca81071bc019509c16b246c070e86e138c1c7a4e4065200560429531a04acea76d92811c1c6b002887f01ca6072d01cb2a9db43a07b5bd0ec106dcaa758ca81653b40b052f01968001f41ea30680764328041a3fb590e41a94d63b06a7590a81fed6309052d81960001dd2feda64904fb65f43b059ec1ca52a7fb65439041d616a4066a14bc0073981cc1e621be2e996d0ec1072901a64c95db4b042550ca01181d3d6a0066914ac0073881bc1e3e1ba067dd7cdbbcc97a632a041cb6072801a62feda639049fd8c9da65a059f2e9950e41001e35072f41a8cb41e391b53e4065a89ec5dae994c241fb65309053cc1bfc0da6528057afb6bedac1072b804be27500191e981c3800fb53507b5becec1ed9fb5b065f58ca810ed9748040796076f41db706be81a3e067d019b4066bbfb594e41 0x4606588321952012219768ec10049d89dda5b06dcc0078cc4981d6e0e906e63007591c06b89dd01f39074901d20301af442d636075ff236a5a810904a2060061b41cf9004901f39075b0b06b881c2c077fd1941cae06bd1f93b7eea281181b2107cd01df0068dd6b018e70ed8648061976cec186da52a041bfc0c862180419ad066f400065434041a3365da94a041c26001e28075b83ed107cb81cf9062edda41cf576b073fddf41d2d07cc3fb694e4100da650042f41aeb0bc061623074dc1ab5070858941d395eb07ba0036594812633ee3460a610ca9c9325b6d2c12fc2d9768ca81073a91001d6807b909801aef0ab0c9542805c901a285af001d6607b888f801d50801ba654290432595201749632a04be325b6cec1a65b32b041ce5003b12ac2b81aae067b0ca0182e181ce01c0077e01eb6074f83ac2b935f7074ad6f57d41d294653ae1216d4641eba00d9654041db923546800ba937041ce3402b4efc5074c403b6994107d0a0076067a0584c9129c2a8182a97da32a041cbbedafb3b0400e507ac01df20e3062cc2a0d5f107494e4b7feb653904e9c3e96d90f8e3d7b81d2207acd1881f382ec075ad00a05b2077f83b61ca01292069ed6dd2884f080800e20c1cf4073c9976d0e816fb06ecc196d0640b5066ad3fc00e03d56aa071654db3b041cb706eec7c402d4c0c15019a8) (cond (Nat.blt j 25) 0x117107d8990a707e981db9078071e44d02e59f41db1009742104207d5621250fa001aa3062ec32508601c9da54a040076f41f3416c009854304f00ba654041f377b807591ee81d6e07ef81bb6074f89e403ed8d410a40761242c6f890da632805bd9bfae98c4241601de0066a48071a57841a75001e7316600dcb4304ddddc5da5cddcc41b3d071bc1dbe58b069d41a7b066bcc062b419c1d3920280007c9c5901f3100a8651041b297f57ef061071943dc3b61960100dca63043ec3d9bdc1a6f534076e818a9c8da65a041d345ba07b85da32a061b68ca810ed8548040261504107d9c1b3607198db9da01b340864328041a6bc86db4b05c004e41da106f06bdd6801aff7f77eb7e55c3b4307c99b9c3699520106eb09327065e01f6306cc81bb4321001e6413706d06bd55f81afd55fd48dc1e32181d7f07da83e81fd9841d754482c19a30659c18a5241ba329e841db011d9c3b59520106c9003b619014553400769c029950c107cf01baf2fc06cb43a4fdc9f81f22004c81a01f67075e9906bc01f6568d232579078b41af87f040c0c197e062801b7e09707406eb8bec0131078f8c5780f407963b075bc1d7906706bbc1af73c1f66619231078b0b0ed8718041960feda3290403728cc17780769c1f61065e81c6a0ed874805976a4a81071e01f3d0788dcf1054c828106be41d904201 (cond (Nat.blt j 26) 0x10ab006a0182a076e947f6076881b7a06d98613e0bc3ba075f01b347ba0a62418c1d00077e069c02e99441074e81abc0ed6528044ec300690e0730ba06d881cac06fedfba6a043073c41a7d06a8e996cc2c106da01c7e0a07e40e0001eae07da46841c01b0b0b707ed01a41d7f06585fbc1d7b7f1076941de91640e96ab076fc1b3d06cfc1ca96ad077859ccef47141b6f6b1edfa96a041df95f97b207c075d01e018e806390036194415f707d0ed852804017d079a81ab17ad33e638fed9639042a82c4007aa05ec2c41ca3079a01aaf141fae063075e4193b7e9075d5fac1d7f0778c4f838da941db906cdda9c1dbb66d009653504ee9ea98d42a14e42bc18bced9fa6b041d6da65fb3b04007a905dc2b5fe5f076a437e5075c5f9c1d7b076fc4e82fda841db506ccc1dfe06da41b35071fc1faa6a3076dd9a41f68505069dcce4180ecc4ac48402a58c411290a8535005d41ea27f706d9d1071f402550c410659818323a6069d1d997b4007a805cc2a5f85b075b5fd41da5076ec4d82ed9f41db106cbc1dfa06d941b31071ed9fc1db3401a73081ab763707113d7a5062dc1d67001f35172079fc4d42e99f81db26640a8071e99f01db006cc1fd01b6406cb81df9076e9a07691f801d6c3c1a723ae07cfd07e2075d91341b6c1c18ba08dfca9079d591bf95942c01aa0064f81c74001e7e 0x4e001e661f32c1c6b4b607f88cf9891ff41ef000dca90041e200c95308040254c08100543010432a4c201087430804025d0c41a94db3b04bfd0654c281110c8cb018f63af06fa96f001e9078ec1ef61ac1316e16f30789c3fcd073c4186b06e941ba106eedd06c85af5dcc18297b32d9d16a01ce5071f41c350679c19311f020507b918981a335a9652b30b058982e44b01a7a13e2fa7f26a30874108041e106548281064c0be8007ed81d79069d4fbaa76d4a8162206aa9952cc2c107ac1fb41af767e001eef1e2078d01e350f81e8581822070b87a819a2060c802d8c8c10618c1bb37ab009543405fb81cbc1a31286ea077f81b7c6b457f6b806be003b6a10107dc3fb654e4100b9533041b7507395ba41dfd281eaa06bc599819a10bc10036e580100ba9670460ef26707ad81ba92bb0e91690e7001922069a0036a58c10ed9628043b6592016e7069d589e592ccac1078bc1eb16b8069982e21b6d4a81001f6300da65105df69976d2c100d6545040259504100da9670403659081001eba1ad0e3060bc1b7f0691700f56b7077ac1b697fb06dac1fe007f89ae41ded077d42d01f01d41dab076fc1da7065b595ca07b654a32b041fb5072d8607a9c369486012b7065b41fe6073dc46f90fc065d41ba513b3bd57e06cdddf418f30a9078901d7f06a0e606606e0ca96180429802588441))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x16f666407081bd42881e78062f019722f2086c01c6e7a610e0150ad82c106a064b9bd81bd2bcbf819742ff0099c1c002d509417a240026506afc1e2b1a90609c026407c081af636006689fb8cd81bba6a2066d86a01e2a06098026307ad48ed506dec1ec0194c9414c1fee071981bfa06f89dfbfb54ca415ad00b6521056b802d94c410b5421807d94c824100d6533041aa67f67e47bc5fe5fb6e807e5fc63612d0ca741804536f94b521a04182a060a188803b69d01183b5d0601001839065bc6f654209061ed50e81062f5c2ec2eb00da0b9c8881b90e5486812e348187b064fd806600183406293d950ca412c007cf48c01abe00dca920419c1ca700dcb5305e9976656b95ed601c7a00b32050580a1d5541e37e06021edcca4fc81ac1c69095310804025500017f51ab431b30b0432a50201095431805e3a00943208040226781c7e5d9078d01c2606df0192c064d019327fc069c17983294c20146c0954218058ff72950a416b1062cc36be742d1064c8281064a8cd80641e2f071e418b987cb54a057ad50ed8ac1007f8758824a7766aa6352c585ea2a76d4e8106ff502b40648c02e4c0c1319520a057d41a6566c0873108058d41866001e6c1f90db521805000b53210402cc81c100b520304283d07185db5a856d01c6d4b807f90d81899ffc3653b30b05df9fd81bf4328063e8f5b4 (cond (Nat.blt j 29) 0x4d883a9bac1b2100b9325041c22062881afa06199ce0283d0a18fb63d96c1078dc1f320748d5b8287a3f66bc066bdd36d4e8167536f0ed84380419ab143b61ce011e617c063d0196e069c818b207c8550ee4ac1079df236d52815a5021f6d4e817322f47c7aa1f6d52814b273e06d8c027a2a208183e060b09a81ffb07b80998182000a842e41cf95640a1c01bf1071b57fdeac1ebf00a802e01cf8741d7c2c1bf077463f081974077a01aa44652b906b90f88cdc3009fca06fbddcdcad8f9c075ecea81ae963f67908cd914a73790a66ba48027e0b637a072e8186806fb9dc9ca41eac1fe182d0c984653db2b046a9d654a0538cfd1ca81962009ec2ccddc1cb7061941beb76f72763a073cc1de30769d18050700a9431b20b04fc81cc027906fa5db5c958e1ac02c4cfceb493aca93db2b041de00769109994ec82c10a5009c89d828270a0c41bae0ae060c8183006080ad9ab58d5c881d32073e01c760b8069b8197c06b818d99c059cd3aa32906428307a066894cad82c114027432b17b5fd96c17026b76ae062e4db48f0032926014c881e418ba23b00e952e81c1ab02ac8fc032700953100453690766aa87ca93a04026d0a5073941c717a9511060f429c010c408106bf6531090419772a4322009889a9fd01be0061801d26073b01a626a76a8066f06067071a8197006ad18b01824 0x5807cdc1d675b20a2f90e9c80187d2aa2c187b0719418e5076ac1b3d073bc28203818a977b070dc283507cbc2b81efd06306c3a477d067eccfc19f9143079f41b672e074db52a04af5ea41bae07af93f418f0001f602ed581f3507ff8c3a412507beddec1d655b00a2f10e1bf8187b2a8241879073b419f3075bc1ae5076a418a77796e706cdc3d01f83cc1ecaf81b3f45cf694a81001f3e2eb123501f330758d6b828ba4366fc061e4a987061dc1ceb07be41ffc070cc283107cadf3a0067dc1a1de419f1075b41ae30769ca06295ddc036a5c816a9141b626aa6e40d95218041b330b207aed9f65b0403b65d01001f3907fccb982e43f8f07cb81d3e5a90a2d50c5bdc18742a1fb653290418710739419f3feda6090402a580c107fd00372a4c1061f1db41b7876e6a1feda6190402a584c107f63087db52a05cf6d4a81079b1cdc1b0abc1838343b5cc60100dca53041f3b743961b05cc6582c184ca53a05990007ca8ae01fe50f0074c15ec02e5950107607b94286806fbc28720a1b960a9601e6b079a41e65061c41861060dc195fccd762075cc2a89f01b2506cbc1b6d283d0329c86016f4a7db52a041b290eda7480460ed7408043b5d0e0106db1d0ea4ac11a5769066be132d4e8172907cbc182a001f222af0e707af4e0be06e401e3d7eb0798c1839075ac1b2700b532507276d4e81)) (cond (Nat.blt j 31) 0x107984da52a041afb87ca52a041fab0c1de4064a00150840107be40067d81afa076c01f20c8da54a058b8007e8428f632e16607cf01da62090a3bd522206799be47fc1b725f10a3f51e5cfc19380a707707dd8283f06de01b3c068d17074b81cc7501d76067d01dae4a687ca54a041fa6c8db65a05e98307a981e7e85da62a04b98007df428f21620768841428eb447ec1b6e1fe067897b428f947573b064d01b724fa078e81d0c42014fe0028f007de4ca05801da00098533043b614e010a39cd1f706dc01a64075889901fc1bc1f6e0a0dc1c6e0a1b01f665e90054213040150844142b541a041ebd07afc1aed00ba54707b6bed2c1063dcac41ee195da42a0617690a8107b9e1f254e810ed953805ddc1ae507dd92bf23659681004cc1d735be0a3a9b85394192707584007db41f6a2fa06307d88282b644c81d725bd0a3a5195cac2e45062a0ad48cd61818b40629877316b97a6075f01cfa06bc81a2010c00dba56041c79060d7fb694a410bc07a981b266b86f20a90689019a00a80e7001f6a2f712f06007cfc1d6f5ba0a399189ca018a52b24c18a3071b418ed073dc1a25067f41d7906bbc1db30a0a16062c5e8dad9e89cb80194c8c122ffed632904036d8cc107c8819c2801b6c6b46ee06cf822e50a5068814ec291e8838c19ba003694c60187da53a054c6d82c10f7001f622ef127 (cond (Nat.blt j 32) 0x418dec5627f06da41cf5001ff43a26996c1ce60a3b87901cba0a2f80372a1810e000feda50428f000dc986041a8f0618c1cfb062cce0a280287a5a207acc1f2936900a5325041b6406ac01f2200fb95507b6bed6c1a96fb5b0418b333b7323694e814267ba00dc9530428320a0880321cc0100c874205d067bc197507e8dd8ae590ca410f63aa5a81012181d280a1841f627fd06ca036190e01010372076881cb60a2f86d01caa0a09c28e27428ae00dc8730402d94941076a036194e0177d3c9afed94824107b801da40d96538041a2ffed962905dc1da00082933065005079c801c28280060a0e401428600040a19400c297c0020a5f4007ed41fb60a4acd8c5ec1dbb07dc41dbd6260a4c82b52b9dd02b01fab0a1d01cab0a2a41fa340287f347e4c281fc03ee5941ed8fb6b04bf3b7ee6281c8d865a07276196810d86548041d6f0c8543805dd52d1dadc9c1fe574c953a04033a0c7071f828c1fa20a1ac1e45c818f6063d08e1dc5f981de007590187806e91cd03f83ac361c42010769d6880338145c03dc1eec07b9818f4061d88d8033711fec280287900ed984045b81dae075f81cbafed95490418f52334a4063c5b43107bbc00a3f01fa733407d07df0286507ee45b01dac5f70a48d1fdd94e0f307d88f0a3d5b0ad272228064f819ec6ff1c1ee007af81ee207180fe4c941e2a0ac 0x4b061b9e89309f1c186c2b7061f818e9274201e2146f476074d55f57b11cc1f771b100283507b481d22061b8b0a3d403f2a5c107594900543270428ad2ed43006a99a9327e59681061b4d073c7ed95024100283007407b076069d41d61067ac1de707a84564186606dc444703ab4200a0d95a019ed074bdb911a41c7bfb964290418be0c8643804af567a607f8c1c7d067cc1b6300282d074f819e85818632803eea54100fba93041df600fa943040259084100964230403e591016bb00fb967041d25fb654290419e20028230a0881bcec41cf1060f5dc0183c063bc1d35076ec1e756fa22c0db6538041a34069c802594181569076bd1998901c67060f579cffc1f3d2dea5fcc6d82066e4df45e81ded465010f8186917c23f46106ad8008296e0020620a7001ffd0693ab0a39c1cef6c28f71ed2c1ce30ea0dbd01967065941a6d2a9060dc361cc6015e1076d018e87a407ce003a9073b428f51eb0738428e5243a082a7076cc1ce97e00860a7cdfe81bf307100ea0198181f061076c81d2c066d81cec0a3d07a81ce00a39080e7079b01ce8060cc1c6437206dc84060c41b3c60292a701cfa6af4347e80719828310d86218051068fd5643952b05dc41fae071a019be06cb80079a41f6f07194196b5b400e901881ce80ca881e680a3c07981cbc0a38040e307390182f07180dbbfb619641)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41a3b3aa86db32a041abe3230028750bf07942307b8402e540c10a3ac1ce0064c0287b06490c9028af07899db81e6c0a8c5cf9fb41bba07d181a01bb6062ac1fec0729819e686db42a0400b94200bc0760a4cc1ee4078a81d660a0f9e065f819720a6b01ebe1e0062d85fed542904800d6543041a2e6e077b6ef0689828ff073e0d4428e7064b019246ee072f02877061dcbbc192006e901c2a320073801c7c73a06bf81bb60ed86380403fc0a4bc1d620a0e9a065b81d7c065e828e90cb54280402d950c1fed65490419690a5c0006e0a1acfdc2c4180bb018fe0b700fdb6704292a074f42835541975078841ebbfd654290428b949ae1dcdb9c51c1bea0c1ffe07482e5bd4ec16be00fd02c02927074e82832481966077e01d3e0a1d5cc018ac66d84a963a0400a1941d7606881a5ee5bd52c1061e81fbb0019828623f02244a00087434042922074d4282d738074fc18bf061d8d06584297b077e5db028f0fed520905af81eb26bf6b02e2063d01eac0a4d0282e00dca91041d250a9643805acd90ed42c1431650b041cf2a7db64a047c018a40eda73805d2a58a8173a921a05ae01c640029b03bd0a23e50a30a3e01d2b0a08c30658c1d697a6079adcf41d2507aa429b406a9dd8c293e074d59dffb594a41061dda80287f0a1bd7f15f818723af07fe800a0d990a10759c19f10748c1ded 0x17cf77f07643180402d4814100b5207050c5482c10aaa81d8c4201963b21b04043f0fa0a2c5ea170c1daf0699c1b23079d500a4e81ce1003d43e4296b0a2c10f81a6e7a7076b8e9819680a1f0192e581d381a900b530504223e0a8f81a370a4801ea70a9b01af50a7a41e6165f50182818e2800f30a2b829690f743c0f80a8f41a36069b1e941dac3a406598287a064b028ff07a982a6b06bd08bc1f620a7a01efa07981e501d36063bc69d84dde018276b534a009643004407006bfdbf418e90639d3b9a89ce590a8106dc81b740758990ad42c16a84f02604ef0028aa0f44387746b15c1ea20a99c1a386b27710da9638041ae506381ab81d6f063942821073dc1cbb067edcea50a81a7db42a041b800a5850d028a677d301d2e062b41da40db643804dec193d0a1c41a01af706fedbd41b69061dc02d90941062f9ce588681072c400a4f428a20a60a8bddf13d46a0de0900643250590ed4ac1068d81d3687db64a04dfc1b632fe0a2981c75c8db64a041cac72b84db62a0400a4dc287c0a1f438d0a89c01a3a77300b6503041d23075e4dc419330a19c28ec0a0c4283f074cc1caf068fceba592d4ec1a64b53b041a2f6e906a8c1bf306280fc4de4fd61f699281701aa433f073c8286e06190fe800a1dc2f90942f01ec1ee3101e6f0a8d028ee064cc1ce30a1f819273270c282d0a0ec1cab) (cond (Nat.blt j 36) 0x152407f80052307f840522fed650904052007fc804ff07fec04fe0a0a804fd130013f0283a006d02923006cc2926005bcfb404f00cb874804016c3f5013b432e19201005a49b004ea0cb87380401660f4006b458001ac0da65380401aa1a0006a418ff006a018f8004fc98404e00cb843804013c424004eced8013a0ed84180404bc0cb731804017c7fc005ec1fc04b64a6012e8036e1c010029e842300292d32000292c6240029e52ab00292906080012b33800292800ba9470400a49402e550c1002a7c061c8016e00d653404016c00b653404016800764300401614ed0059801d50c010059401950dc10058d8c000a3d9fc000a3c802dd49c1004f401d8c881004e07c8013700b53230401350ff004d02f0013300543220401310054320040132007631204012d060f8012e00b530104012d0e73f60b70a29ca7ad075070a400a38839849c4b152710a3a4293307ae82a7f06ca01bd32829390a4b428fd065c81d2e37209ef0af01d0dbc1c2806ca9eb0fd428a6004a828e11280e54c1b8186427930d073b41cf50095200042ab6060e41c721990e546c107bac594db18c6482c186db53a043218c601004942fc50af221b6d5281201b01ca4003f848828b94670a5d02f448ca1e51e000db542041a767af076d8eb819700a29019b8064d9e075806c4a0a4a41eb00a9d41afe741831201a66 (cond (Nat.blt j 37) 0x7236992816a4062f83dc8001bee1280a412406ba029fc06ba829fe06fa02aa10a0a02bed0790aee868cefc2a3716f16c0bc0e0c96db5b04cecce329b6d6c10f74081c1be407692a5b6d6c107fc428ab07b8c2a230aad818ba0a59440f30e10e94ac10669400e007b8c1c350769400a58a136d4a812a50a4ec18001af2610bd0668403300c964380432990e01201bb3a6db54a0721b6cec14ad0086430041d43b210e01c8eda6a0400a9a82a3a06abc308013c0afa428e00a3e059000670b70b6105842c83b218f6cac10a3c82b618ec86c10690eb001902cc2fc3218ca0113e0a6b419722220af9029330a3cc2aa2643921b061976cac127d0a8631950b041e3800980183b0068fb3eea28100685683b7ee9e81015f94e4057ded9fb6b04017c57b3f9008cb1fb65a81015e07f40577537007a95dbb5fed6c1015d3b5bed6c1015c81aae015c49c4057006e98022674d953a04022b06fc4022a87b653a04022894a653a04022684a653a0401fd06ff801fc06ffc0222070980221060fc02206fc007ed4c6c82c1007e01e71007e0c5508281014f01e74014ec1eab014ebfb699641014e3fb659641014d81eac014d5380053407ad0053313b014c81eea014c41f31014c3fb698a41014b81f32014b45a8052c07da0052bfeda42904052912b014a01f740149c780b9c052607ed8052507efc0 0x1c96d65b0729b596c187d654a04036d8d811360aec21f1952811390a9dc1c81a93e81a428ee06180199d067a403018028c2bfe06fdc1c2d1670e316306c9c2a3b06ca42a3d0709c2ae00a19c2c2c0b80aa0f10fc0abe01ef70a6841ab017f1c1c25062fc1c7906aa440fb0610c96428043258ca0107c8c1f256819e6001c220aa9c5f01ef40b5087d07ac19e512007a801882ac4d41a731ee1f55e82300e1071e01ee60a9881a385ee015f879c1cbd0096432042a2e06a99aac183f1bf074c01d3207c8078018676af3ff6ae006682903ac2af20a5ec5e41c271610bd13d06c842a3506b9c3d81ef136200ed655043b81b220a8d81c200aae428600b0942c725b552c1083cc7c46f81802a2b57a002bc4f4036d4d0160fd02a6c0677de001c2213c0b813806bf02a3006ff02ab50a0f02c210ad0bf3429e006d9170f9069ec19bd3910a0e0192b06c882a6b302a3a06cb02741a01af4002a390a9a81d90c2011ac7950ec82c1543b10b04c0f10f31300738a9936cac10778c1e21076843f88cc037219c17f1936cac10fec878043b190e01ecfda6a0400a0b402d50d410ed066c42866fb54329042c82a81b9385b22b1a1074f61b695281b54310904292f0f4125077fc006fc84b02a04a01aee0a888606fb02be10a9bc1bea3e1f2592811281c1ff7ba64329042a390a8a02ae10aaec29c28f4))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x47b81b37070b41aef13e138963b41b041da0065ec1a3c07fd029f6061e80079ec1dbb0a6b400aaa070a4e848801cc8501070d47946d82b201ab0acb01b3f06d9c1ff10c1a2507f9c1c65070ac1aeb12b13a06a885ca996d06c1005cc5c84a05bc2ba10a9f429fd0a894206ba418752240a7c559c1a37132075ec00a3c81d780a7d83b003ed9141142fc6002b7e0a9e87806c42afb1a60ac9c6a90dc1e240d95428042ca70a7e45d01b391c3fc980186506cadfa01ae506cb42aa1141f35061d41d750a7cc3a403ed514197da42a043843b65ce01009e2e99502410b7167006e41cf906fb459439c1abf130062a1a8c1ea107bd41ae1002c330a1e8d1ae6a71b91a9073e058430aef84943fc3844a86bc19a0070b81c2c3fd0a7808d46945d4010c80c10a9bc1baf6e406af4fac1a2b00b0a1e12846a89945e158058c2a201ac1b70043213041cf506af44f4699a902c301783ad06f841bbf00b5423042a6e0a9b048c1ba406e81b84816027d7250a7882c42a76a97db4b041ab806ae464340818746e44313b60ed13000c65502816e1654b20b06a536cac112c01edc1a227b6073f049003e21a50a1bc4903dc3c81e7d079fc1d2d074bc1bfb0618cefc1ab30688400a1c02c350e10aba41c36070c05c03b05b01b3206cc02a660a99150690ade8a17717106590037194c100db65104036594c1 (cond (Nat.blt j 40) 0x173e00306ea80081baf0051b00041b00030b2a80102cb40040730030a3ac00828ec002b6e1440aafc1bf306ffc2c2d16e16f2a400b6541042bf7d5eb64a0401e106ea01c3a0a0b800ada8c201b7d082ae506e94282f13a06cac4fc297706906b0032c8942b69222071991e41d6206a0b3a81b2a062a02aae329541a057ec18f000506e8090ad9c5ec5bc30a0b04dc1b2813c0a5d1952d02c1067002c67066c6e5950241344e46e001fc1ed7290ad8c6906c84cc1d3c0a0a07902970066bc1ba6065f458c4e02aef1b71069c206de15c8c071805ac01ac865db4b045d45a41efc076c81f3207af95d81efe4e0001e31077bc29ab0a6fc4d81eaf1b500f1b10aed82ab21f81e97250acfc413f06fa056e20c6804bc1e28077b01e2e077c82824076c029be0a6a81ba21671350abac1c3c1b40aae95b81eae1681a91a3865da4b040342bb40aac06bdced50a8113c06f94325cc6016be071904e4680025cc8c10aae41be10ca7318047b02b391b006dc85070d85b45841daa963b42b041dab873b42b0419a372147107ff11c018a2652b40b04006da1ae01c3e0acd42ab006dc01ffa17e062803068b82a3022f73a642a055c44cc4f05e83001b66071b01c3213213b179a65b42b0400aea02aa40acc4b1b20a4f84c44981bba184172085062801aef07d801fec00293d12514317106da41c3912e175 0x428330b0c42b2b0afb02d370a8b45383082b216b66bb6b73c006706a77206de01ebe0659deb41bfa06006e942ab8073901cea06dd8ac4192207fc829ba000250c941075981ba01ef002b6a0ade89843951b041d642691ed1bf0043210072536cec157701c0ad982b760a0ac2c290ac8c1e2d077ec6f06d8417a0a4fd3e41d610acac1beb1ea1aa22406dec29371a11270a3e429b384c963a042bbd07ef02b610a9b02a6606ef85ac1b3b87da52a040742aa206dec28280b0982b201a606ec802610c4118021d0d811028ec0a481e840325d10107ac43250c6010a9c01a690180094324041df21ad0a9f01b75077881a7906d99a99da8193706fa896200ac8820a3c02bb50a9902a3e1651634292c040c0adf028210affc2af90638834e027836cba65209044ec7ac01ed06be831ea13a1a80a8a402a588c12a600c00a652506996c86c10a8b429fb2a306b9803c94e67620a9d01b6d142b7507fe82bf80abc83b83903c04f403ed95411b44b84200a90abe44e84d1d3694a8174da62a042a390a8a42baa27f0a3941ae21e500614b38c07fd82bf40abb88a9c8c2a7eb965429056f48908941d7306da02c7c1e0085ccad0bf1e902a61068ac1b7f17a1307607700abd430a3bc2941b391b00a64b40a216d7644b1009302a7c06d9c8a089088c1c661be06d942c2517c0097423041a6f076cc1c29)) (cond (Nat.blt j 42) 0x11e874db63a05710906bd00365d001070a0036a5081002bc2ab600b52130501bb0a9e5ef41c61964db2b043b21d2013b91b61ae0fec7480400a50aa06184025d05c11ea2ae066981be643f7b80b1d88a81e62076a01fac74d962a058f41f7373b849621a047cd8cad42c106bc723b65e814b80ec8418041e6184ca93a0400a20b0802aaf7b8064d0d3097b5066881bac070d402a591410a7d0a0a0b01bbf1444730750c1e3a437439621a048841fa3007d42aa61681ab0ada801ac1a20aa941ba301d36d8a81a74b62b051b45fc007507a27207bc41bb50c843280488c19312f5070b0025908810a7ac1d770a08c282506ed98b407bd06ae41eee0a7881bb207fb08859941d70001d90e594a816e306ec06dc7fc1ab70a7801d6e07fa998c00700740aaaca9021b506ebc50a4941ded06ad82a3f1fa281efb7a752b24720006f07307206e0a4b01a737a2070981bfe06af81dea0076412042a3d964b21b0400730700aa9cfbc1bae2a03a40a0ec2c390accc6e41be5581bab1c025d0dc115e88196f5264e0070882928439651a0590ace41de50a8e47d01ef5651b20b050e5442810019898c6b4de4292477a001a81902aa127a401b7b1b37b006ab01a7a06f84293d069e02b350a006bcce816170220001b01a428340b0c82b2c1b206ef8a07a9820aa80fa1fe01ba7064a15f40068782bae (cond (Nat.blt j 43) 0x41d7322f26e2612aa07efc1e77081cf1073cc1cef06cc01bfc0668018242300a0c41e41bf8070b0f901c42aff07fa538088129000ea0ef0ed2a226d07f802ce9225074a8ae89907b82c2b0afec19a822f06ff9cec2ba6003b03bc39c3ac2bf00e20b0c88d41c3f2c1ce14ae0a8c4297706bb42cfb26d26223e23c23407bf42d3e269267181abd0709428690b1c12e89cc1a3f142070a82877068d8da0ce1bd02ba5003ac3982c42d3d1428684b93019e83a30c1c2607d88d85ff81bf53a63a506f3a757500b962704ea01feb009c8282e07fc87f461d2e400e60e30e80b4ea596d42c1008643204ddcd8802e58d41067841a2f2a90a1c09b82b6407fb81c231f974a932a069f6cca814b3003888ac1c350a2b42cab0ae941c370b2b42be807a065d1fe01bc2da80b18018488c2065ec1c20071d41882a3506b0a1b400bd0af947f42cac0af9c88801d90801303081c6b0b3d02cf24800bb0abb0b9c2a320610a0f129c2892a81bbb0af841c38002e42e02e87fc28a90b29c2ba1070ccb8c19bb7ed0a8c41e77076f4283b065f41e7106c800365d0c16720a1aa98ed4ac110036a58412252270ae991e069149c8f019a676e07ef81e7887db62a05806ed82bbc070cc00b30b55fc84da63a0613298e812770aee51070d82ab406ece1f698a81002d42ca00aeec7d8021d0c810ab84af1d3694e81 0x400c226c0032eb0030758000c1cad0022e50020aefc00fd1200f80f30b18d00b3b829a2074f09981c78071c03073c92fc2a6206bf82d2c27e27326f26d2650b5bc9e89e1706bb83b6a1201070d428790b2801ab24ea2a3069bd2070e890a29ca06999da8da02bb5003e43dc3ece074e89901c760b094d0b1e4a588f043203210ac89d277060a81cae0729a5936cec106f4270b4b81cb7ecfda8a048981bc88c00f60f30f42c297d1190b08872390b5b13282c76074dc9841c7306ab8dd0036a1081060980361d1c1619003d42bff1c2c790aab04060f41888074d08f81c680b3981c330ca7428041837a74b53b049f400f2105074c48ec1c650a2f42cbb0aed41c670e80b0e02e01c41f030874208042aac0ac0ab7600aea9cfc00f00a2ec2cb90aecc3074bc8e41c65081e81c6306f0b0a83a4197c0b40770a8ac1823003c83bc2bf90b0a428ba0b2e02bb2081d2e2380719029fc0ac981f11b81baa060942cc1c2d066b988c00ee0e40b0d028b90b2dc2bb10b2e42bf40caec1d2b2a3))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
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
