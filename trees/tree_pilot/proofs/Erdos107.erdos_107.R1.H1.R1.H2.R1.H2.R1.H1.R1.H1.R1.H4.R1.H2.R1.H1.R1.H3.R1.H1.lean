import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,false)],[(1726,true)],[(838,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10f300cb7650406c0365d94101900c97650405c0325d8410150f000b97610404c02a5d84101200d8763040400321d94100e00c8763040300321d84100a00a87650402002a1d8c100600a8761040101dc0261d94100000003c1074009876304007d00f875404007b00d875404007900d875204007700c875404007500c875204007300c875004007100a875404006f00a875204006d00a87500400a700b96570400a500b96550402c0321950100900a86540400b600d76500400b400c76540400b200c76500400b074021d9401002fc032e5181001c0032d9181001cc02e591c101500875440400a600765440400a40076542040100261cdc100000007c1009873304006600b963504006400b963304018021d4d81004008753404000000af04021d4c81001c801d94d81001c001d94c81001c402590d01001bc02590c01001b402190c01001ac01d90d01001a401d90c810019c01d90c010019401950cc10018c01950c4100000027c100cb6240401002e589c10000001bc100b96230405801d94881001900390c9410018802d0c9410018002d0c84101e00a4325040700250c94101a00643210402001d94481009006431204050010c84c10000000bc1007650204000000ef040190c18100a00b210304020014840c10060042103040100108404100000033c10032103040000008f0400001fc1 0x1009b436590e01009ac32590e01009a42a590e010099c36190e010099432190e010098c2a190e010098435d90e01008fc31d90e01008f429d90e010079421d50e01008d81d950e010049832dd4a01006fc3e1d4a01006f4361d4a01006ec2a1d4a01007c032d94a01006dc21d50a01005e421950a01008981d950a01002d42a60ca010079832d8ca01006b421d4ca01007f81d94ca01006a4361d46010069c2a1d46010069421d50601007d81d9506010068421d4c601007d42590c601007cc1d90c601005ec21d48601007b01d948601005dc3e1d4201005d421d4c201007a41d90c201005c421d48201005bc21d442010019003fb71410018803fb70410018003b72d4101e00edcb30407003b7294101a00edc970406003b7254101600edc9304006f00feb940401bf00fcb940401bd00dcb940401bb00dcb9004006700eba9504006500eba900401b500cba950401b300cba900401003b721c100000017c100edc8504006400dcb8404006200cba8504020036a610100600ca9840401002ea60810000000fc100ba98004006000dcb700400ee00d98730400ec00d98710400ea00b98750405803b6d8c1004a0032e9941004ad200eb96504012900ba96704012700ba96204012500ba9600401ca00eb865040143f0032e19410018803261841001803f402e6184100c00000df0403add941009) (cond (Nat.blt j 3) 0x4eb7a908424100eaee908424100ea4496e508424100e9e6108424100e9449ad908424100e8fd508424100e879508424100dfed508424100df69508424100def6cc8424100de6e4c8424100ddee0c8424100dd65cc8424100dced8c8424100dc658c8424100dbed4c8424100db654c8424100dad94c8424100da4dafd0c8424100d9cda790c8424100d94d9ed0c8424100d8cd9690c8424100d84d8e50c8424100cfcd8550c84241007b83fae620100cf83f2e620100cf0372e6201006e83faa6201006e03b6a6201006d83b2a6201006d0372a6201006c832ea6201006f83fae5e0100cb8372e5e0100afc3fb2da0100af43f72da0100ca032e616010069836a616010069032a61601007803fadd60100c8032e5d601009e83fa1d601009e03f61d601009d83b61d601009d03b21d601009c83721d601009c06b032e1d601009b83ea1d601009b036a1d601009a832a1d601008b037219601008a836a19601008a032a19601009883e1d5201009802a1d52010058832a60e01005b83ae5ce0100af832e5ce01009bc372d8e01005ec32dd4e01008d03e1d4e01008c83a1d4e01008c0361d4e01008b8321d4e01008b02a1d4e010098432d94e01004b02a610e01009f037190e010061ee00516300b86470400c5b802dd91c1009d48d832d90e01009cc3a990e01009c436990e01009bc32990e01 0x13e4437b987649040337edcb549040335edc9549040478fb965490403bc42fb987639040474fb9653904032dfedcb2904032bedcba290403b4427b987629040327edcb529040325edc9529040323edcb429040321edc94290403fdb9874290402fdedc6429040460fb964290403a1b9864290403a23f5987642904043ab9654290403f1b987329040436fb96329040434db96329040375b986329040430b965329040475feb4329040473dcb4329040471fea432904046fec9432904046dba9432904046bb9843290402bdedcb4190402bbfedcb090402b9edcba090403623b5b9876090402b5edcb5090402b3edcb4090402b1edca4090402afedc94090402adedc64090403f0fb96409040331b9864090403323a598764090403eab96540904032e3a198763090403e6b96530904027fedcb20904027dedca20904027bedc92090403beb9652090401a2fb642090403bab9642090403b8b963209040271edcb1090403b4b9641090403b2b9631090403f5feb21090403f3edb21090403f1fcb21090403efecb21090403eddcb21090403ebfea21090403e9b9721090403e7fb621090403e5ba621090403e337eb9621090403e1ea521090403bfc7521090403bdb7521090403bbb6521090403b9a6521090403b7fe421090403b5ed421090403b3fb421090403b1eb421090403affa42109040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40329873b42b0405b2963b42b0405f7543b42b04037464ba52a04032187ba42a0405aa96ba42a0404ee876a92b04053f873962b0404ea53d876942b0404e8876cb1b0404e62f5876b21b04057e965b21b04057c964b21b0402ef873b21b040578963b21b040337943b21b040336843b21b04033864ba21a0404b6876cb0b0405b3621cb0b0405b1421cb0b0404b02bf876ba0b040568965ba0b040566964ba0b040564962ba0b040328642ba0b040326641ba0b0405a3621ba0b0405a1421ba0b04057f321ba0b040538964b50b04057b421b50b040534965b40b040532963b40b040530962b40b040573921b40b040571621b40b04056f521b40b04056d321b40b040526964b20b0402e5943b20b0402e3941b20b0402e6641b20b04056321ba40a0402e264ba20a04053f721940b04053d521940b04053b321940b040539219640a040537521760b040535321760b040533521740b040531321740b04052152f217650a04052d217640a04052b217630a040529521640b040527321640b040525521630b040523321540b040377fedcba9040375fedca690403fdfec97690403fbfba97690403fa36fedc87690403f846bfb9876904036bfedcb59040369edcba59040367fedcb49040365fedca49040363edcba49040361fedc94904043dfb987490403e7ba976490403e6ba87649040 0x1018c2a1f25ac1018ba1f2e9a81018b21f2a5a81015ff727ad6c1017a36badd68101aee9f2d9681015e7b73ed2c101af2e5bd52c1015d772fb52c1015cf72bad2c1015c7727ad2c1015bf71bad2c1017e21dbad2c1015af72fa92c1015a7727a92c10159f72f952c1017c21db2d2c1017ba1db252c1017b0fee1dae92c101a92596e92c101a8a5ae9528101a82e5bd0ec1014e772f90ec1014df72790ec1015c31fae4e81015ff1fad8e8101ac2a3590e8101aba97590e8101ab217590e8101ae2172e4e81015de172dce810199e9f2d8e81019961f2d8e810198e172d8e8101a8217190e81019f9d7190e81017ee61ed0ec101698ed61dad0ec1018fa596d0ec100ec61ee90e81018ea5ae90e81019ca1e990e81019c216990e81019b9d6990e81015e17ae1da50ec1019a97a61e590e81019a216590e8101999d6590e810199152590e810138f727acac1019b550facac1012ff72fa8ac1012f772f90ac1012ef71b90ac1014971fad8a81015865db2cac1015821db2cac1018fed0f2cac1018f610f2cac1018f21f2e4a81018e9d72e4a81017ae5f2d8a81017a61f2d8a810179e972d8a8101796172d8a810178dd72d8a81014b0cee1dae8ac101792592e8ac10178a58ee8ac10189ce8650ee8ac1016fa592d4ac1016f258ed4ac1015ce61ed0ac1013f8cb61dad0ac1016da596d0ac1) (cond (Nat.blt j 7) 0x10fe985805ab8dd0db1cc57bd5e95b17951c8025d50410a50f8521804db83f71d601985b42b05cd40325d40175c963a065d6d0ec14e3076321806ea58ca410fb2c3f72a2010f253606a5b73a20764218051ed1cdd7250a81128019dfb73eeac1019d7b73ee6c101abb73fae68101ab19c772bae6c101ff19bf73b2e68101ac373fae28101abb6bfae28101abbb7f2e28100387b7f26281002ff6bf26281019c3b7ea6281002ef6bb26281019e98ff73ae6281019e36bae6281019a18ef73aa628101a918e772badec1018dfb73edac101b821ff71a81019ff63fada81019f6a3fada81019edaea1ffada8101db5ae21ff2da8101adaa1fb5ac1019d58a772badac1019cd89f727adac1019c76a7adac1019bd88f723adac1019b76a3adac1019ad7ff71fadac1019a769fadac10199f29fadac101995a8f65fadac10198da8725fadac1019859fea5fadac1018fd9fb61fadac1018f59f321fadac1018ed9eaa1fadac1018e59e1bae61fadac1017af71fa5ac101ca767b2da8101c9f63b2da8101c975fb2da8101c8d9ba1fb2da81019aea5f6dac1019aaa1f6dac1019a1aee61f6dac101beea772da8101be6a372da8101bde9f72da8101bd58fe5f72da8101bcd8fa1f72da81018f21f729a81018ea1f725a81018e21f6a5a8101bad8d6a5f2dac101ba58d2a1f2dac101b9d8c9a9661f2dac1 (cond (Nat.blt j 8) 0x71fad0a8132f07c0c96218053e8ca0b8803a908c11bd85c943a04214c8201085321804018c80c15690096324048b0076d64c75ba42a046d13f001775a10780f70667b20681790a40ad17d0c1d83a41d1ac01878ba9650904be95e1190017557f0760f50647b07e40fd4c1985dc2882ac5edd07563048a0d5dd0061981c61f2d0e8167706240062eba96409049a96b54b04907f52366eba965490432594a013776a475cb42a05d7190a8118694073cb42a04656dba96429041d908201feb420904681cf190a81010d0f88bd89b81d0053737352b63246728073816456e0650e44ddfdecc3b03f71ce01505941c01e45a4b00cb73204032dd4810617b84d084f946845f50ecfadc06f00fe541053913b8183563d1d588e91cee90a8175ba43a047b869821cc82016600c96538054c9902c100310518736420043917f17b37d3f93bd53ba96b43b06a5ad0ac187c963a043258ca0173c962a04cf821cc860101e8d8442e9ce17e40372190137f079004c15c96d1895153a76d76b1b819de403b2d0c116516717179d7250e81a8fdc6a059812d4a8d7c1b471864cb2b0405ba12b634620302add7258a8147875c621a054cd5e402dd504137800cb750056adee8700feb4504f91d72d0e811b33a900c965205d6d086810fdc658051f07b801217310bb0fdc988042816ec025d91c16725315234f3077 0x498dcd1ba8e341dc3fb296011fe00ca75104183e663dafec8a043f69d601a7dc96a044c06009642304025909414a05680c1854dd906810613692eb53d009f81ece36e534002bc4941d82c15fc2a14ca0122c063b41e406be1a11406af17212a6ab1fa00a9647042882a81f92e44841c81bd5c7727ed2c10750775be3fc0bb0be011d57c41a6a5b2d2c12a875a963a041875308074275103f55dd5bdd6a50a81ca9eb4b0401f193acac11c786996c82c1a65b21b058853c54944f42f9aa00061ec19ee994ca41eca64290437299601016c15f2a72d0e8168066e7e616a3c18af7db00ba947045ddb062c802e908c12f670a4e022422242a3e84b84b4096a8fa8ed88c02b120a94c79940f65495d8019ac18b026b2f300b9423043a4be09063753942b05d4e90ac10ca9758043c5310f382a14c6012bc537621a04de4062439f905900668062a098c57bb13f505b515830e270bc617258e8101999ee44f4371d4a0166f00b6423041ac18e04eb527641a059ec187f2e83818a3405a0c57c327641a04884371cca0122422256e56807c85c932a041e02a1486011b4a8c965a0438c032a4cc10feca8805d6a4ca811360dca75804013e0fec85805eac4bd989cdd6a55ed1d508cfacf94cb4accabc7b47c4eac2d4188371c860153a6a31ee60372596013ad6ba34371d4e010fec758054dd90a81270)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10feda58041acbc00277062c88b418b406380bfc4064a8192c7ba67f4895b9753cb2b04c1dea42065bcdf98d9b0fb6787c6889f00275064a0031d4d4115cf418af3c9299f16d8d983f88a818b11a23818bf061f1af818b777d76907736e16b0785e2264079686a01b42a1c860107d75c921a061f2d0a8142f565009c018ab2c51889803fb21016a5063d52f4ac4aa599d98d58d4bd3cc4dd6ad0a4bf4ea42a594a0100eb427043a4c479064f0d7a22bd3800649cc98ac14c000648325b90ec1ec96329040325914163252c1733220099dbe17bc193e13a0fec988047d80325d48166d0ef0628018f8063ac72f316f1610f70e166b5394e9dcbfe4b0402d900c137d5bd46b0763208041931777932b40b04ac5d724ca810179ccc599c3a4193062b5bd5bf16a06e009632504da08daa3725a815ab00cba2505a8001d8848163d23d0d87218045982c21ea50a8123f06d005b9bcdea94cb2b044b1be9bd8775cb21a06172c86813ab73e0fe85180616a50e811eb00ea8520406ec5d8e42ec86691e52292270fed858045912da9932cac12a956b61b88b97593acac1a8fec6a07abfb1a810fea8580469d9b4017ed8fec6a05595f004f0bb1590073a063895ad4bcded0c6c82c1076310804007d7e71ba07e060a06b018266bf62c0ae061d4371d42010dc7518041bc1fc3fb196010648818fc0604a5 0x116ea7cb32a045b802f5064c14b430958ccddbb58e54d56d55e4f9c63a142f14880800bd0ab8192f52c00dc9800419ae7b806f3e55658f2cac10076320047f1af47b440fed9880403b6618152f7292e30018fe77f6ba1ea06684df1ae0025d8dc100975310765790ec1d96e43b0436594a010db856f4cdc29d2b53c5d72cca817fd01acc78dac418a2061dcdc47c6a5ed0ec10d87328047b42a5d4a012b86365b83320d952180529e572cca8101adc8ecdac3e1cca010018fc064a0d9c032191c17a368ed1e9dfec19790680608c18f9065c5c1ec666066d46c47106e819af63cec9fb4b043b35fb25a812b46418f3001961065c0032d09413ae3f43681e516c1366a46725b232a0096403041e9385fb80660066bc196b065ec01950d014fd2af0bc1337aa6f152f2ff365066907ec7d58f419a8fcb430907ea594a41066a98ccaefb63ed2c1183b690e010eda75804036a104175a843a04073c76000fb64507b63edac176c00fb84507b6bee2c1edafb9b05bd036a50e01a86cb4b072a7ed2c1edfca8a0405e95e75e52792677fa062f1afc3fb5d6011e400cacdfec64290403b25801065e998419363a952d062f818ea062f0c1760661260a5321805d8dcfda886b0a986dbb2bee6c10c1c4cd4032a148127c6e26e00621b01f4116e80273d8eca6a05ad806bf6bdda8e96b06a3fb5a81) (cond (Nat.blt j 12) 0x4dd0a904c5af1ac91806d829d88601133069d1a8d2dcebd29c03ad094107b6240edb98804192872b6215c8e879c02a594811633a027c1a60fed65804f873cb2b0493663300dca858041b0bc45139da6eb4b049d0369886016eda6c942a0403f93fb0853108046e99f29cf2cac161b00aa1df9e902a1cc6010ed2a90076310061f250a810e66776e50a53108049a8ed04bc00a73218048a0029d4c4187c943a041a2f6e026622da64c92b05fe8fac2f400892610c0067c16acddc9f5dcc0065901a27066e819bc0680698c1a337247206fc6f04e66ea66e6b43ee3e224372d0e0137f62100db6350490a7631804f1ad2637332b91fa17e1a2531fad0e8126616d1ae1a824a2ba54be163ba1bdecfb98a05dac0066d019ff0dcb42805184ee4eee5b2d0e81061cdc2373831d8ca011a7063a01a3a6f96f32b36653bd377178007631204032e914123b72b1f2308fc5986869f2d0e810da731804ac4c2ef34ec46d09bdd9404819b90c2067dd180ec88c4006c5a90a16fd7ea5730019341f3066b18068cdbd1bc1bb1b818f8ef8ec819031d8c60100fdcb704aab6dbd0ec116e09be4bd4eadd0019306f03ba6e00a7632805bb4ec419a56b74daedba5bad4fd7cd58cdb52e538dc854947a032a596010da9658048cc50feda8804b902a1cca010a93a587cb32a04989ce002a3da9e43b04369c8601 0x418a6a7c842a069f250a81dc8fb4b0449018281e3c86eb4b040672069f41a736f01b11b066c0628450dca83804eec2a1d0e0107e162664317420a04280000a8734050bcedc2f81ccd8c1dc006d2ee0fd065a0197300ba977058941a2830a9402a1cc0100a8732069cfacac107400a863404ec403b69d8122a00dca84051a69d6d0ec17ee06b00dca6604183908af4684795b1af13101cd9cb1cea50a81743c45bc05fa4361805f9064e4ec5fc5fa4321c860136232edcfea8a04186a6372b7731727171ea9fb4b04006f7018bc067e0af441293331bb1a71ff43f1baca6eb4b05cb8037299012b3060bc6ec0643a500c19a633a08ac9cb1c881a7b06d3ba0e81a91a51661a67ee1a81a7009e05d418664371290019bb7e00c85218040372a181324a85db2b069f218e81067843b29d601001a2f0a807706713f6ea73c4a66324b626b06a8ddd1dc0b91b81ac97e1ae1f91ee91b82addf913819a23be1794e61620d7621804f1e32a73373a117a383f41a76318dc88040f81838075021743b106100b89ee0dc85fc5843fb69e012e37bd42d16b2a77216f7742f402aaedfb98a04dbdec400678c3cce0bbd7eca6a0440b9c94eb2b05bc99650868100aa0032a50c148dbcb13f427069a058dbe49fc007c2b87b8065d81a2306b6dd91ab258facac132b00dc7520419bb7ac4787665ea77027a)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x17e540dac18f2127001af16002994c0106a8837294e01201927b954309069b255281a7c954a0418ec06dda6eb5b04973a652a04b763350c5482c1001af46e5a65cb4b0418fd0da653804029d5041a75cb4b043ab69bacac1ca5eb4b043b29ce0173a621a05ce990a81087310805cecc5508281000194c8c1331009653405fdd8cc18f272700fe1980313396cb53a04cb9f9402be3fa32d3346b801ab65932cac13323f8001a2d06ad1206ac84ac3e83a9ad4789db429019af67d66d6e700fba9504c0a40b2266064ece985e87f44b41af914196133032e3f67fe068cc6803614c60109e94cadaac18e0062f078468418611ef3fb4b30b700ff003726101060e49dc2a45164001aad1260f50e51bd76807f6780a017612920e882b419af0ae6b46680e62e90fedb78045d9cdceec573500fecb504cc8cb018363f02741fd060c1298db018b76a63267a00dc9428046e4186175a863a04cc87e800688c1a252e452f1b800976270419af73c06690c81d899c81e831d8860137b0a6170d7ea96a041a0ca04844dc1a3f0aa23a0a66ac66006a940194c9c10065213040258c8c17237af6a506a90026191c10a30a0c93eb2b05600a7637043729ce010a732080437298e0130bdc9a1dcddc5d9c5a81ae0085c8dcc60f3060b493e712d2320003729481a5dc93a0697250e813fb00db8da83b83f69ce01 0x1060ec3062c41a6e77d97ba65a058d01924140ba9754904cec32a5ce01739642a040064ac1aad431326064a51f56b5d7298a816367f47764ac0129c192b06ac419296bf4a50651ac4310671b51b84350d97538041aaa42e323064981aa622206da419715819b54c19223fe7e247a06cc802d884814c1b6d066ea5d72cac1009752304f4213b9064e92a4b4e53361384b775ca42a048064f4193b759642a0508765bacac10dc973804a077078a65310906e99082416270cba65805da8006cf81966063f41a7f4232f8063ed1bc19aa336061f5d72e928133134182000192a066a061c19ae063ec1a7d4212f6063e51b41b2517576d00b4212065d6d0ac12ff235063b5aecd061e41bcd85ce588681000194c54100652110419a8a75cb2b041b35064f5d532cac1465061c519c29ea572cac124192d46ada9eb2b047536421a05fd8a876a7ad2c1eda940905fb06d0bfd4c5902c173f06362973a921a04023b77b063f8189c0617c0a96cb2b04fa54e5886810da953804006606bd41af0065fc19730659c18e80639818e40638818e006c8c1a6e46267c069910e10a0ef00372a0011bf2ed77f0601683ed0da743804369d4e016d5ed5c48915ac18211701a80f600eb52505eb9af0cb90e12891d91a01862239065f4197336c4663760f0436a63cb2b0447650065313069f259681777073542c53) (cond (Nat.blt j 16) 0x14f7a96cb5b042d0b44707c739652a04186f068b9d4b2c2c11028c3c0010c40410e40679019e2b65410904c013060fd1940974cb2b04b0874218041b6d0019ac471065c5395c8418f3065cdcc54cdcb4ffc1a01cc44ed0a9743804797cb54a0470628419e80018ee0643fe72400196f06bc51d4da81bf4065b5384182306bb49a41bb0066e1245bf418ef4f1243063b5bfcff419a4723fba64290418818c0065f019a646b066a0196b4bf72b065b41aef47336807b067e81b774e70a97538065d72d2c10a306b06000b64250418746819fd090e1fe018320e10730e00019674bb7b3067d81b73065c45642cb0b041c42fc2f80065d819654b97b1725067a0b0659c1ae946d36206b9419f40e50786651dbb419fa3780618d3cc8e1d7710a810c500196506b9d1acd8179c19634b77af06b8d984182ded7fb6b05d7718a810ed75380404b37ab964cb0b05ee92d8fc0006bb52f41be4064f52c5fcc193f06b85194ce81ba0066a1d532c6c1066fc0194c94106aec8ddbcc7a4193f4b907906b9419ea0780097633041b7906dc47ac6fd1a1190365d0e01501e4ef530609ca3ef11d6a58a8173a962a0419ec0ed060b538c04b243822e0da9738049fc330b9b2a5902417a86bc674067a56e0006590c84183f1fa539421a06a572d2c106d0019304a4064c818b04b642e2019e5005421005adc1827 (cond (Nat.blt j 17) 0x4fef65bad2c10658436594e013ee3ef063c01a390019bd06cf4ae54c419bf0e62a457f46b3f83f4064fc006db019ed067801b66066f9dd14e83e83e428c1bfb066f01b3c2b8070689853983f03ec19b84b4061e019ba5203e6069ac1be830d0a9631805a471173121070e048883a90639d9a44f0d88cb4a887c03f14cc18a9067c0498cd04a44ba1e9952810689dd29886810680874108069d324ac174a652a04186e16c06191ce99068112212d001b640f1111a819b452e07b06fcc19b806cf819b676c5320f206cd0ac01a122394be0f3066e94a03006542304c06ec1184006d8819e3066f83bc32a58e0146700a9632045a0190f066c14a819b406ce819b276852e0ee07706fbc1b302ac388d52e83c019ac4a8061b14901a2d00b654104025950c177eeda95490452290608598c02e500c16e40698dc81cb9bb9cea54a81235161a7cb52a040068881a260f80fb0f913f0f512063f1e41be0018b0062e818b8da9e54b0559c5ec4f69f2d52817f800b650305aedc9e9f2d0a8122e0019a90668d3dc19a576373373f56506494812343118cd02a594e01110d13ea5b2d5281965cb4b0418b2067ec052f773062b419fa0018fe52442efba9649040065f8197c4f072c520302063f1cb90b019b3440066b0b0629d4066d91ec19b8065f4197b4ef73b53d068b81a387e773706bfd28cde01ba7 0x44f549cab4ff0546d065c419650658deb41a6c069a818a1754ba0b05d532c2c107c061ac1869065fcab8a894ad3fc3944e5286ea550241001bab57b067dd3cc18b70728819fb56f062c41b7b2f7067f5eccaa419ff579139067d41c271380e2070e81c320af441a210792ac2a05290e30f6401aac068e01a36068d13f53ec3f0bcc4dcd06fe81a78069a01bf66615bb28025cc9410f1064982a4025d0841363065e444f7063bd706ab83c44905c4599d4ae82c1ba6520904186557b001aad07ed96ea5b0765bad6c1063904d5acaa52d4ac17b1065d40067a03d02f81fc19240649aa5ed52c197ba54a0419727ae0019f106dcd3dcfb019ef563070c002595141068e42cc2076067902e8d0e37b2065c00067bc1b714f53ea0fd068a13b419ed561069f01bf90638c1aa20ea0eb0ed0ef0fe065b42f93ac3e01a241651660f16f7571060ec006df15b019ee7a427a1290b3070ac19ec06db0ba02801a89f53e839c19f056a12a271067c802594c0106dbd3ccfa019e74e30629d4fd0eda964904498e1c998183e5aa5a600eb420058bcfac1a36068d047ad065aea56d0ac13f90bd0e60b406a9c1c194ad02c10196e90a815ad101b419bb01698dd419644e20ca65380443f6069e018bb0c19657a77a15ad063dc1a60068f16ae5d6e92c106a066e003f1063cc1a3e068e8fc82d81a42dc01f5))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x11ac071072881acbcc1b6a06cd81bac5b906ce11e4193306706a192f5aad2999068b45067a403fae901064a82067b83c5a2ff001bfd1aa06cd01baa5b7065068112ec1b3647706f072801a4bc41b79068c5695aa57068ad9bc54a41819e906fad5dc4d07215d418897c1a8a2c1b223019313fe1a717e2e906384f7ad41106cb81af4493a93b42b04006fec6a01b3206ea16d418c198258c86014b806ccd1d01b01c7d0662ee06dd81a2e5a26a6501a2866c00b63250528001cc8481067901be657212f0c7321804031d8d0156e6c365c86015c18801d4c8c10053212041af8009752105780192600eda9004906784fcbb2a5924117a171062d10d836a5460177f632b40b0479dd6588681063e41afe06b91464c828187da93a06a4facac1001b3406c8918c18fd176dcfebaa044063d0052322ffea9649040069854cd9c4fd41b784a087ca63a040298c941a63b42b0418fe2f92675f40745e64e00d9621804193796ca42a040068ecfbdfe56ad586a5ed0ac14bc066b93e8192e064d178819ec0728e1f290e81001b6500da970054e403721c015a62bb0ad002a5cca010d973280568d4d42e8ae00065c858c8070e402594d412a92e02ba0da975806a56d0ec16630da9528050c4025948817ab7a9759632a041ab5001baf57f13c0e6070f81c2b06a881a230688419ff067e55f41ba37b7573 0x49dc196116c5a106aec047743b792bc19bc001c3f06dd81bec5f90b11ec176073b818436ef5c2b05dc025d0d0162a5bc16133f001c3d070ec7a89073981ab506dd92dc2bc1ce00a933106ee41a715e5701a75070cd6d41a6b1747c6068a41c2b5b706ea01b7406fa97dd2f13902881837085e58a41a2d130076481969001c3c070e819701e9201ce506ad01b754b60ae072fc2a0cc01bb8069c1791b069a938c6066d05cde152ec1836102cd7242a51c12c43068b10f479aa4f2cac1061ac18ff28ff16fc1b323f206f7297eb001c3a070e1c5429c79c60738c1ab206dcd2d02b01cbd0a632e06ed81a6e5e2641a684b90b11c025cc8c1065b53803170007632204183212c641b6f06f957c94e0ce43006c14d4db99a40070d01ba106f0658878c02618cc1072f81aad0a7072e0284ca41bb1069a56f540698c19ad191a56e52a8fd83001ab0060a1fd99983e418f802176a4e8185d963a0560e32b6001aac460066995f81be33e70d87318061f298a8114196adcafb4b046a0197b4e7001aa843c16806198182047b52a6128419a206f85d973a04ac0fb18bd6be1f290a813e1001a2706ef0025d90416b86b60755f4ba9742906ea5cca41ba974090419f51287f557332647a06ab168d1d05e4365cc601066808e94dd086812b2015d9c06acc026190410018a42a9538068b8006dec1a335a7) (cond (Nat.blt j 21) 0x100ca92304a67666000ca87105eeccc41c580768819af2019776b906284187f373062dc196b4fc753b42b04deda8036948601114ea58a81a5c962a048e8006780182e4ba317620a04cc004ef4e04f5001c7f06ef97f43c48b06d81d2e06accad02064fc18bd062dc186b06ce13b95f5684fc019f744fe17d57e41b32065b418733fd3797a12af067bda940071f81cad5ee22b1b5067066c83c01a7a5b606ab1d801a01d79067d819a61614e50ac14ec4b40dc853804196c4b4061d019ba4bf85c962a0405b206aa01aae5b406ee57e02065a9ab01874062a8facfccc016c41aa706ab56cc1bb85f75e94b93ea2cfc8bc818af06594cb4186d3f7001c781be57e0ea75a973a052fc8906b81d260a973080401d0c081441abb073a05d81bac0668c1bae4ef066a41cf80e1063d41977063c499a5936cac146b06cb437258e01070e419b1a76cb2b055d90ed5d12a8197e964eb2b04785a973a04be98f81aa42a50ca98c94f981b23063ba9765ce815a93e8021d324ac1063943721ce015a400be9288594a86a3659681b974109069d32cac133d0da7418057840071901c6663606df41bf35fc0a97318042b82dc025d4d411f117b073cc5941978401ced06af0025d90c106306bc01aee06bd16d56cd6dc372616010dc9758041a6f6ef13f081c705f9336063f5eb4182d4b64b0066f5f2f0 0x1161075c84ec8075802ed9841b7c4f100a963404a5360a9321804ddc025cc9c16ba06c818999881c77064a81b7f32a068901ba5065a82a0c86016655e9983b42b052f8f901a62068e01a3a5fc2fa59bc01e00067f418f9066943001c235ee63a3bb009d01ab711ad4dc402a6140185a963a05dcd398006d801bf7136271073d54b08063a051c6072a7c963a05794de803ee51410e30818ec066b97817e818b6068c01af04604620018ff6f35f9076001b6b7706300a0001bf2fec964904193a06c5e001ab49a84bc1d6012900ec984043b2616010ec9658041ae67682ab1ed0a46ec062b8182a43843a068a066b85ea1c1ae4001cb96a906fc01c6666f673076c019bf067b44ac9987c01d84881d47fc2896fc1d018902af07806707906b9c1ca3964cb1b058e1de028918c1a302480693626a606bb17b874f84291818e8065d018281eb062b02a5c860143597cb42a041a24c96fb4b05acd7961f710a8106af803b442c631065001be9070fd9b019a26e4062b018e24233b342b6300640125260668418ab001abe06f9c1c3d6663bd075b59a9442b4ff5419a06e2fec76490418a7062fc19733b0398b433a4a8d975a053953c5399e80183e017ff6bb1d6810a962180481c183b26277b001caa4c3f019cedc1d671f05b0513c88dc7843cc1cc1981be1070dc1be3524066f97e91cc032a58c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x419e8004f4182385db63a053ad3d5ae00071a81ce06ed4342a40619448c1aa74f473f6b74b34ea001c69072fdbb10cdac04f81b7812897ba42a053c81aa56b573d4e84b1001bb1060984f55fc8e41828062a818ae0717be56822e0cefc4b4d980074bc1c66068f41cbc071a16a41a632bc1a1076c85ec9981dbe07706806bfc8444f04c25cf2cac106f151954bc1b94c01be757d5760bd068c1494bfcef81a6c0ec9638042ed5941bd3d827da9cef0af0fdcd8c39804214a56e4a53db2b04d80ef4f802f8d84006e984dd4f65ced0ac153d06cb40070070fc1cb517a06b901ab40c1bb57b406967a3fe97cb43a05afc19373fc001b81ab206b88acc5e01da91727c1af6070f41cb31149c652806ad0192056e776067d8369cca0106ef99fc23fb4316bd2373fa01685df81b3263c001ba406e89bcc1c3a072c019330679d2c402dd00c1063f16f82a58ca016711a80e03f6859632a05ae01d2f06f9558c18ee001cfd6ef2ac171076885ad8067424070d81cac6b9068b41c38579068cc3ac49802cc848157346f00db32506a576cec150ff4e3f14756b4a85db3b04c96976d8e81a5d963a041bf2a5c863a0697258e810ff66b66706c942d9e97b6590a411a818380f8819ba4a3062984a41a60d96e42b049c2165886813a60a8510805fed45cc828102972d0e81076c5c897b81a60001ced27c 0x65cee8ac146f00b620105695bacff05a83b4006fb5cf0a06fddaf04adfe81c6f06ba0010c84415e07f762927400b6213042ac18b206f885a81bfb6be06de0606fdc1c216e2077dc4060b1d4e55a25a13f9a8dc75a042101b3b0689c19b5065a51a9b9ca85a0060dcb218041c7e073d1bf5ae49a048d0f09941a2337d0699c9c9a9c1be101cd9fd81bf16b600dc982046c84f5cc49f49a1b8d19800818a0006d4a06cac1ce5072f4506ccdcbc206fc1fcdbfc6c00732241b2a073901cbc102068c01bf572006dd9cc0fb01baa072a4484bbdc981d67068881c25064b0306306bc019a006fdd2b81ce20f01b45e133307e5b15b701cc4806ca4197f06fd92b41ca8120725075981a2107090192b0d85218058dd1dc1ce2072e80372e90106cbc1bf86ff2ec0ed072dc1b6d1b1064cd4dd902814f50d8530805fad4f8cb94fc36a58e01126530a9dcb4a041ab306aa53cc29c1b6f66d006b0b9c1c710739dbd0c0fc072ac1b2c06ca819f8065b8193a062b018f843b06881ae0306be019265ed1a406fe65f290e81101e81b3d062bc6a81933001d381aa069b0a06cd83e81b2a067d819a4065b1db81c6f07395bc819384396b62e526f0779c9c09072e19c01b70074b9ac01b6606bf01a64072941b2213f1665ad070f5f9978c18ae2b15b0064b149c7184062d85b05e01b3cd96ea4b065ee90e81) (cond (Nat.blt j 25) 0x1072dc006aa419fb00b5203052948b9c893e0006fd4c865d2d4ac12b0067f8077d070e1bf41a41c3a2ad2f44ae4a272b6ff2e52e922d01df01c2d06a53a4c1bfc770069c01c376fc068073d41838069f01e390718dc90371d0e01072b81cfc00dba90041cf706df01b7a06dd01a68067d819b8066a8196a4ab06a91ca0b88bd506682c1df5071cc1c652446a82f100b4213048a0032d0901001e3a06ff41c326f7060cc1c3006c8c18b52a6974ca2b04be0a36e363652ba0b07fa948241749652a047fc0060063f818ec23b06ae1d32c8681060e4077078182c06fc1d901b72068f8663e070adbc1c06681285bf8bac19ec073b41b6a073c41bea071fc1c29077bdd52c86c1754ba2b04a98884bc0b949d818f82bf367366739641a04be018e7d96ea2b041ab2001be5071b81b3d065e41c361ee01da9806fec1c256ea139060a16069a94a02ec55e96785ef0d853280402d0844106cd01d7d00b641305ced6dc1a3b0711e11bf6f506da51e0197701d981bf7501c216e64818220708c1a66071e41e2300b6405049f81af130b6332870819bf7377312ad16d01d9120b56f44ff060901b7806ffdb904cc1822401bfd070841e214756f27222acfecb209065d2c86c116a6e44670e55a90a85308055a54dd04281064b0073f7ff06dcc1bfa6bf12e7fd2c1cef06d841b37066ec196f0699c1865 (cond (Nat.blt j 26) 0x13b62ab063b4edde3ac073d81aed002b03064b81abe078f4db8ec0fd026ac43206d99bb01af05b03b72aa3b6001ba36792bc2be001c6d0aa06af01ca3764073bc1932079e55e81c77061e1cf01cc1cf7073ac1cbf070f01c366397b006ac01841d7f481b86068d81aa836c260067a9aa8bb0bc81b680ca9438040372a4012ed095421804025d4d011c401edc2941c31341a41d7a073a8192f070fc79c1c7873b070eded4dd41c377ab072e81ce6073c81c727370a3061cc1c74064b41e744e84bc7657392ff33252f6bb32c323183539642a04cb4dc9a908ec19e4001b61327073a8ccc02550841323739421a04dbceacc8ceb01bb3337731071a800a0a94b21b041d74061b6ea508241114e59068106336b3a7ba9542904e9c007b101c6472b06eb4bf55dcda41ab5539410a04197801eac1e41d6e072f81923070cc6ec1c6c72f070bdea4da41c2b77f07199cac1dc1867071a01921079a01e26071d81b7d199e4f06cdcae844bc4b073972d2f31548c7a64b21b048e01c61068a9ca2a72d528106ea40061901b7a676079ac1c2e070a1df01a222ad001d41e22079901cba063fc1c2f1b7071a1cac1c2b7a5365071c950ec86c1061881b78674281b322b5079a41c2c061a01c2677a07185c981c63063f0bb8c84025d08c11d937d37214aa92a9c9d3f436a55201232ba952090402d484c1320 0x11bf0ad77f5aa002f1fb93066d03075941be67e20b81ac06bb01c28ec96409041cac7ad5a80ab001c7d0ba4419a0066c8197206bb16a81d3306b801aba06bd01abe076a41bee67b2bc2bd0e17224242d7f999021fd0f907af41bb80744b36fa13a3ed001c7c0b9150065c41ab906fb59e8aedc856a41abf066c41af3065fc1abd074c81da80e02bc423297f598c1aeb072c9dcc1cb40dae58f13c41bb773cb21a05ec938d3913bddd00071e82dc338196f06adc1beb6782b96ff5a706af419af06bc4197d06aec1d30076982f8ae908485fb661064e41ae9072c1dc58e52a446686f717a56a07113567f4a3a5dc73a05f981c2c57173276e06b981cab00c06b8c1ab36f932a1a5002d01c7706b981caf2c19ac06bb8196c06ad01be86752b66fc5a406ae8197a06ae01d2d0768c2ecadcff855f863e1a5064d97b81ea306be17b4f9c3a86901d33138ed964090434ea56e7ad0fd42a4a74aa17542b00962030469c1af0002c41c7420196906ac41be56722b36f95a106adc19a906bac197706ad41d2a076802e0ad0fec25f563b064cc1ae35eb072b01ea076d3a24bd1ac4294a212f47d7e10709dcb5da41ae10729800b01c193252a06b881ca976a072ac1cf5079fc1e6e073c41ce5071981c6263f7aa3244e776c3773a13a2141ced072b4019504c106ecdc009654405ab8aee9b2d52813f5)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41f21065d1a89cf9ac1ce81ae4060f01ef70ae075f41ce1072981d396e1734065f01c286bd52a52916f4b667e4c00f34f1074b01f20065cda85cf5abdce44132241ae300a763404183aa76cb4b051074d819790070f0077e8032a5d811a976f4ed072f01971074a01efc065bc5e01ca12231714f8317640a041a24628065d13952fd79c5b29761ce814b97fd0718c272d0a7064c56bdd9c79001705a77687a406ab01ce1008b84a93901be9003a81f2006bf01b20074bc1ce1065c818559019e206be0f065c13ccd06c90c1dd912941c3a0c1e330748c7f95e579d3955857e7fb250241003a01cab7c19a02c1ae806ff1aa45762070e01820730281af64a3075841db7066b81aec067801b225b806bb81efe06bf8d065b93c55881afa074b419700738dfd1fc1fc99075ac1af207ab5bb538d2a93957dd2f0700fec9505f859c7fa58ca414fd1b69fa5ac14f1003901ca719b065f0706b901bf86a5074f41db3066a81ae8066f01afe5b406ba81efa06be89065a93b41af253e06bd81d29065b01cbf076c41af4072ddde81c347fc72c140372a58172706bb52f92947dd2ddfadef544fa75a943a05df99b13ba9f250e81003801dea7ea1e2073e44001ca25819b7081af95af06b94407bd41af55204e66fc06ef400be7f05419b60759c1bf606fa1f902e81aee073dc1c2a072be5d6c86c17af 0x10c3b5e0ec6ff076841d77772071981a2c66a6fb06ba95a159c6b53d01c5af018c1c819b61710a73108058f801301c1f27075a41f3d066c1af81db906da802d880c1064af2f61ca817786ea079d41eb506b917f41ae6065d0197206ee945d88281071ae165086810d8510804006112a0758c1f37066a9ae01db3073dc19ac079c41d2f07ca41a6412d072f01eef627441eb1069f01b3006bf01ae006b8818e8065c0756019516a1aa52326d23e0730c1aaa7a4087ac7c47c8006aa41c67078881dfa1ef1a75bc0dd06a9d7901c7f7a5001ceb7c1e21077e5aa01cba074841a3e6b91eb7e26215bb1a6073065b032ea16015e2a87b42b05e881c7c014d01971762001ce50739c491b074f41f3106691ac81dad2c1aba6a406ca85941872621079ac1d2907c8c1a3e1271be071981c3473d77e071d21f2c86816320d871080403fb2941007410007fa9042410c1c33069d41877068d5cfd7e002908541065c000fd501d3607ca8197d6ab076981ab3079901d2207bf01a371201b7070fdcd9ddc1c6d07a901b276f987c962a057d41a32068801a780ca9728040443e81d3307c9c197a6a80768c1ce74f8206068c075f313922e00d873405488c065fc360c42010d8ec1c7c983b21b05dc41c675b90b16e4737070adb8000f6074bc1f23065d81ca852c63a1716a0001a75061a5dbc1c65003d01d2d) (cond (Nat.blt j 30) 0x157e1e6072f878d4d01878001cb90749459c187907e59fe49a01eae075b01f6606a845a81cf907cb0d06ce4192506bf41da03199018c6a81aa36bc07999ff45759948b88b57e81b6d36e06ae41cb700db873041cb200edb84041e342af173063e46b81a7b069a5d620062f4025d49417f806ae8bcc1c7806b80007484187507a16349fd49901eaa075a01f62069f45981cf507ca0906cd4192106be41d7c21981f1a6066a5ae01b6936a07989fe41cb32dd46502c15a146502c1062e41ca7068bc406adc1975071d44e81abd6bb1f92f04777f5227063dc7c8ad85ec6c80074841cfe160077061c8f7f226107a9c1d6507cfc1a7a163073c81f25181b32063f81af6075e4563d7068c19a66b500b7423041b65078f9fd49fd44750dc8518054063d018ee48acdced08681068ac6b89c419b500186e073e8206bc819a26b12dfb9dbd8ac8f41d7507a8c1f3306dd81938381be8411480061b41c84eca078e9fc41cab7ed23c075d01f68066ec1e240729c03b66101073b01ea1538066069c04fd45d9028163213f3c19635fb064a6616c86c100b9213043c41c61853921b05dd9c8c1af4469ec96429046881c694f16fe56b1b0089a54f81a019bb52c1b30695215f006195eb41cab001b6e060075e45cd9819861ea58e8152a072a45f5ead7b80132075ac1f3f066c81ce4073fdb801dbb241b6c 0x400b506ffc00b40709000b3070dc00a663f002c1bf800a97a600192b2a100192a2f9002b03b614e01001f5e90007c1ac0028c37214a01001e5dc000a00b3001ddc8000a300eda8504007d00dba8004007200dc97004007800dc85204007700db852040063d803261481001ee87b4001f232e1001da17eb001da200b654404007680f84007af402e18dc1001f3f008653204007b99c001d7572c001d79736001d781a1006cd6a401b307d006c97006c46a801b0161006bc02d48441006b459c01ac00b32130401aa00b321104007598ebc0075a07a000bd00654060400bb00654030400b900642050400b7006410504007ab05f893142132c02dd89c100b7213045d41d6b062d08d1ad1f903067a0dd07e95a018ac63c63e06bb99ad6fd9fc6acab98ed086811e90709c017a404d01b307ba0a6002060cc0101eb0007062a56dc0181ce6005073bc01c1e6300772f0070789c0181e280050c03b6e1410040779c00c1de8003060c8008187100187c16a0a107ac41da365ff09ac2071d01aea4d206000187b074b01d270a01693d8079a1ffc1cb9060c5fec9a9df01eb0075b81f6806a8c5b01da207dd819e9078c81cb5401cfb07cb81abb06cec1aff062dd8e019276e96be859642a04d6650641ab06a90906ff81bf419e66622f6f422e1ed5fb085846dc19bc1b606af86c81c7c6237647e0)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x6172d0e81069a41a610698c2a42d874280b8063cc6a05de4ed08681065c81a2a4200ab423077991f4306599ba439d8a85b43b041eec6a532106becc8800fb063c01a280a9077901c2c43f21091d65086813f607c8909800e70bf0b40a10778818aa06184bf419600b7003d17bc1f81ef40a30b06da642c82cc1d63074ec1d39065b4399d7cefd8ee90a810633fa060a5084be82941a81b8ff4193e07781685dc93a050c11d90b01ae17298e81064e81dbc0d06e1064f90e436a4c6013fd3ff3b107bf1080007fe41ee367c2f80602f9004f48ec013c267004ecb94012e42e004e44b91c801384ad004b12d801375b2004d5eac0134060e00133061a80129065d00128065d401310668801300668c012f066900122066b40121066b8012b123764004a819b8004a419e1004a019f2003e61771ce81003f09f8012587d963a0400f7667004841a65004801a66004821cf50ac1003d2176d8a81003c01a75003bdc98026376100989cfc026193cb21a04023f1a8008f81ae0008f6552c86c1008ec7fc023a06b80023906b8402381e5005b94e590281005b01b3f005ac8e4016a166005a41b68005a13e4016706da8016606dac00e406dc000e306dec00e206df000e106df400e00b8fdcba490400be06df800b02bb002f01ba8002ec1bb1002e81bb2002e41bb5002e01bb8002dc1bf3002d81bfc 0x45901f81f09064ec1bbd0709dcbc20a2881f22064cc1c801360096541043b13dd3e93e58e401771fc0cb421804aa82b01eea0be06281ebc3e1c86010fa074065e018b307cd44fc5802fc1ef75660a19402d944c14fd952b51b043c5c8c19ac066a15e56f5ca13ec5101dc1d42a594601064cc1c98cd3cc1a802a5944107be57ac0060b12ec007efc1dfc0660e10bd00eb524041a63076b41ef607bc84ad2d3ad7e92c1075e800a3a01ef806488fc01de913c07b903162070941efc07be821f1063cdb882d03dc18e31019773e7372321433062066941df90ea0b8001de807b8c5841c2407be41ef713b00b6313041de30b90e80668d1bdca877c30f5759631a041e284712ef72f0bb077d800b70e6066841de507b804f81c2107bd84d81dbd07000cb324041de00ff07f062d4365d46010b8975a43b041df2191b800b30e2077841ebc13a06ff41ef207bd1bb1c8800a3941aa81230a1f087f41630a2fc607bbc18f93e7121076f01da807bb402614c41102c4380384197b0f63f385ba43a042cc1dee46a72709ba5bfc00bc132551a11a91b01bbf07c8001028780ff1818e66b50e60bf062d8beccf438000dfbc4f81b231028b3073421069b41a43942f42b42a878c1deb0a65dddc18ff7fa0679e16a58a816a200287533806a9419770bd004dc3f448c4903ed7d82941efb0a2dc3fc70f1) (cond (Nat.blt j 34) 0x4040212612f13517b067c17896f403c1efe1c19e307df03e57f44ec1f700a4e01afb0a48018f4141a3d0798422bd5a9434067bc4d04895d01e63004e818f31a216e09742180480658cbc3eea552412a8065b801b21aa17f2c1efa0c19bf0700a39c293406bdc28fc56e5a92b92ab0075421058d18d40243d4025085811680f70a4c41af40a3e41fa5078d81e3a0ad56b3b42b600974130401d5098100754130440ab73c1210fb0c01d4c98156c0058ce98be8ec06a800858819c287307ae1094006612b0a2f4292a06bb428f206dec18391a80a491d0f3062e01921483dc4904985ec19e11c28e600753250418b13393bd061d81ae0070c01a7843f00d9734044f83e0f80364c8601078c91941c7a00a9730052b0de199427343b2061d818a2061dc2dc5b4012f3b2079c83d81a2c061dc00a4901ae70a3b018330601a25c3b418b20a2dc18fb303c448019bb0a70a90fe07cf01eb11275a80a0dc285cc819b75ec5ed081e2f0f40f0069cc1a770ea064ec1de1469076c41f81f2a32d07d881a7507a8c3b14d400ec063e86841b6607eac50ea63c5bf6240eb076981f615b606cc01b26a75b42b041ea11691670cba738056d578418f4da9e42b04280017d07ab92f8207cfc1f3d06cf969949d38419aa5e4005f03982062dc19a906d8c1ef407bc818b857c52f57300292f651b40b045b01bf9 (cond (Nat.blt j 35) 0x107dc41f2a0fa145c1eac1a3066667817917807ed429321370f83e10764108041ea7071bc193c0fe0fc066efb6a50a416ba73a941a059ec5859f15981d3500b48c2133c296307db47b41f260f617c07ec4292e12f63207f8d9ec015040016791f0103cc3c1a881ea37a60f7064e01a2b0749c3e8369d4601066da9d7252c10f46b5061c55ac028720c0a4a81fad17862e67767607be04c8196c32f3322e85b15b400413300417700507d900101fad0040a4e00147940149c4011d8801029740041e9003160003077e80086a400a30a3e9e17e07cac4b419f02c1fa51af12f201f73152b04064f831a252313957897cb52a057c400a10a3e0607dc42064f0296506ca0292d0d6d8ba9c17c0a3b41f6b0a3a4b915f41e70077e81e221315e54ff07b880078fc1c7b07ce86e001c1fa11ac101f7b00b5315044a81f6206d5f80a5881b250a4a85c019f913e13512c12d569079b65f2d4e810b50041675c1f1806ca418ee0d9752805e941e36067d81a6475ca43a044e81e67072a40501f233019e8141b264e3069881e660819f4139127065d81e68071f000d310ed85cc4881f760780a4f01aff0a4901bad5ad4a12e106d8513e01a3137062b402d080c17236aa060fd1c4db80441f202419e5081b234e0067d41e3d079dc5c41d849c4c84c44c02fc4d85f45f01d25067c4fd12f5df8cf81e65128 0x4008307b1ad00351ebc01084fc00415a53ba21a0400cd30ebc00c9078c40106d40101ee3004069d80101ee90030a18c0106e00183158281b8e8401459c0106b00101ef500506c066b8015306c0693a4004481b7e0030f700206de00068086944a80381a81a1e06406b06712c07af0197116b063886b46b8fd450c23e713d12a07581aec4c000657c1a8d7419c18c4c819ef1300669ddec4b5ef81a6359eccb9819317797b212900b30806478199f086b04c419ee4b8534063a84e4de01930066991fdef41a627b27787b11aa062cc0062062cdabc5b04e000601f117216b7754b60031432d4c20100217c0031e10056c5b00118007543604008296101e7576944d50a4e41f311211c6f41fba07de87d828f213f164144f8025909c10fe074e01bba07ab87ac5e0196307f8d6b04940194814100965210448019e0677074b019bc0ff6a26737af576068d1b819a59d006133915900c29280a4916e01f761600a4d41f642ff322068a4282a0a0981eab17c07aa41ea317917416c068dc3c81be75f10f133333d076cda84029480c167501154296807dc8617108ce0bc403145904d73c2967))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1726 : CC8.value h 1726 = h 6 11 14 := CC8.value_turn h 6 11 14
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1726]
      cases h 6 11 14 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 3 4 6 <;> decide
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
