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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,false)],[(1726,true)],[(838,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100cba850401002ea60810000000fc100ba9800400ad00b98750407003b6d8c101a00eba670400b200cba650400ea00fb9650400e85003ae59410039802ea59c10039002ea58810038802ea580100700fb86504014a00eb8650400c288032e194101c0ba00b98610402003edd94100600000df0403add94100307900cb765040542c402e5d84101300a97650404402a5d84101000d8763040380361d84100c00c8763040280321d84100800a87630401802a1d841004680261d94100000003c15c0261d8c10019c03e1d501001940361d5010018c0361d481001840321d48101f00a87540407402a1d48101b00a8750040000002f0580087650040100261d1c100000007c1009874304028032d910100800cb64204034021d518100b0087544040000009f04032d8d8101900b96370405c02e58cc10000002bc1008753404007300c643504007100b643504006f00b643304006d006543704006b0065432040069006543004006f00cb9260401002e589c10000001bc100b96250404c02d9094101100b64230403c0259084100d0065422040340258c94101d00b43210406c0250c84101900743250405c01d0c841015380190c941013300190c8c101100543230403c0150c8410060064315040100190c4c10000003bc10064303040100188414100000033c10062101040000008f0400001fc1 (cond (Nat.blt j 2) 0x1005843aea6201004fc32ea6201005a43fae5e01009dc372e5e01007c83fb2da01007c03f72da01009c432e61601004cc32a61601009b432e5d601007bc3f61d601007b43b61d601007ac3721d601007a458432e1d6010079c3aa1d6010079436a1d6010078c32a1d601006a43b6196010069c372196010069436a196010068c32a19601008d432e61201003dc36a61201003d432a61201008bc32e5d201004c03fad9201006a03b2d920100698372d92010089c32e55201003a42a615201004a032dd5201006943e1d52010068c361d520100684321d5201005fc2a1d5201005d832d95201007dc32e5ce01003e832dd4e01005dc361d4e01005d4321d4e01005cc2a1d4e01005a832d94e01003c032dd0e01005b421d50e01005ac21d50a01005a4361d46010059c2a1d46010039832dd06010058c21d506010058421d4c601004a01d94c601004d832d88601004ec21d486010048421948601004801d948601004d421d50201004cc21d4c201003e81d94c201004bc21d48201003d81d948201004ac21d44201003c42194420101c00fedc50406803fb704101800edcb50405803b72cc101400edca50404803b725c101000edc9304006500feb9404017300dcb9404006100eba950407c03aea401005b4032ea541005ac032ea40100000017c100edc8504006200dcb800407803aea14101e 0x100ea8e8fb590ca4100ea0e87b190ca4100e98dffed90ca4100e90df76d90ca4100e88deee990ca4100e80de4ce2e590ca4100df8ddcae26190ca4100df0dd4ae61d90ca4100dea6150ca4100de2dd50ca4100dda9d50ca4100dd25d50ca4100dcad950ca4100dc29950ca41008a3fb72c2410089bb72e824100a9aea5d824100a94aeee61d824100883b72d424100bf3ee594241007f3b72c8241007ebb724824100bdbee588241009dae6188241009dcab661d8824100bc2e594824100cd8cbed90c824100bb3ee584241009bca9661d8424100ba2e58c424100c9ed90c424100cabfac8424100ca3b6c8424100c9bb2c8424100c9372c8424100c8bfa88424100c83fa48424100bfbb248424100bf2ea48424100beae9c8424100be2e5c8424100bd89ae61c8424100bd3ed88424100bcae988424100bc0aaae588424100bbaa588424100bb08a26188424100ba88a61d88424100ba3f948424100b9bed48424100b92e948424100b8ae548424100b83d948424100afad948424100af29948424100aeae508424100ae31d08424100adadd08424100ad25d08424100ac8a83d908424100ac09fad908424100ab89f29908424100ab19508424100aa8ab0a9590c84241005ec3fae620100aa43b2e620100a9c372e6201005a43faa62010059c3b6a6201005943b2a62010058c372a6201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1010b10dd94681003ed51d8c68100fde1db2c2c1012d98872c2c1012d14872c2c100fc49c61dae82c1011aa596e82c1012a590ee82c10119a58ae82c1012aa486e82c1012a1886e82c101299486e82c101291086e82c101289886d82c101282486d42c1011f9886d42c100eec8ee1dac82c1010d2596c82c1010ca58ec82c1011c590ec82c1010ba586c82c1011ca486c82c1011c1c86c82c1011b9886c82c1011b1086582c1011a9085d82c100ee0c5d942810029d51d8c2810029505d8c281010f50c5942c1011810b9085942c1010e50c5882c1010f10a9085842c100bdbfb72ea4100dd8bd3b725da4100dd3faa5da4100dcbb6a5da4100dc3eea5da4100dbcbb3b721da4100db4e8fee61da4100ba3fb72d64100b9bb72e964100b93fb72ca4100b8bfb728a4100b83b72e8a4100afbfb724a4100cfaea5d8a4100cf6ea1d8a4100cecdc6e61d8a4100adbb72d4a4100ad3b7254a4100acbb7194a4100ebbee594a4100abbb72d0a4100d96e61d0a4100aabb72cca4100d86e61cca4100ee8a9bb718ca4100ee3b658ca4100edbb258ca4100ed3aa58ca4100ecaea58ca4100ec0bfccd661d8ca4100de2e594ca4100efbb690ca4100ef3b250ca4100eeaea50ca4100ee2e610ca4100edbb1d0ca4100ed369d0ca4100ecae9d0ca4100ec2e5d0ca4100ebaa5d0ca4100eb0bfe61d0ca41 0x1009c61ea59281009be16a59281009b5d6a59281013bb1fad8e81017a5d32e4e81015929f2d8e810158a1f2d8e8101582972d8e81014fa172d8e81014f1d72d8e81014e9d32d8e81007e6971d8e810149951d94e81011c3727acac10168a58facac1016c96ad90facac1011ab72f94ac1013ae1db6cac1016b210f6cac1016a90f718a81013961db2cac1015d298f2cac1015ca58f2cac10168a50f2cac10168210f2cac1015f9d0f2cac1015f15d590f2cac1012de1db24ac1015e5cf2e4a81011f15d90f2dca81013c9d72d8a81013c2932d8a81013ba132d8a81013b1d32d8a81013a9532d8a81013a1cf2d8a81013995a10f2d8a81015990f298a81015910f258a81015890f218a81015810f1d8a81011ecbee1dae8ac1013d2596e8ac100bde1cee8ac1014993c258ee8ac1014da10ee8ac1014d1d0ee8ac1014c94ad90ee8ac1011b4bb61dae4ac1014b949d90ee4ac1014b149590edcac1014a948d90ed4ac1014a148590eccac10149a10ea4ac101491d0ea4ac101489d0e98ac1014810ea58a81013f90ea18a81011be1d258ac1011b61ce58ac1013e210e58ac1013d9d0e58ac1013d150e58ac1013c90e1d0a81013c150dd8ac1010f13b90dd94a81010a4aa61dac86c10128a596c86c10128258ec86c1012fd90ec86c1010850de1da486c1010d61ce486c100ff5da108681) (cond (Nat.blt j 6) 0x58fb25fadac1018918f2a5fadac1018898ef61fadac1018818e721fadac1017f98dea1fadac1017f18d59ae61fadac1018cf21fa9ac1019cb5fb2da81016b373ae9a81018b2a5f6dac1018aea1f6dac1018a58fe61f6dac1019a2a772da810199a9f72da810199188a5f72da81019898861f72da81019817faa5f2dac1018f97f6a1f2dac1018f17ed8c661f2dac1017e6a1f25ac1017de1f2e9a81017d58ae61ee9ac1015c3b73ed6c1015bb72bad6c1015b371bad6c1015ab72fa96c1015a371ba96c1015f71fae56810159373a61681016ad58b73add6810158373a5d681016a14fb73ad96810169b6bad9681016931fad9681017f2a72d9681017ea9f2d9681017e25f2d9681014cb73a5d281015e94c373ad9281015e36bad9281015db2bad9281015d367ad9281015cb27ad9281015c2a7ad9281015bb63ad9281015b35fad9281015ab1fad9281015a317ad928100b8f2ba5928100b871fa5928100afe9f65928100af61f65928100aee97659281018e6172e5281014f2172dd281016caa72d9281016c2a32d9281016ba9f2d9281016b25f2d9281016aa1f2d9281016a2972d92810169a172d928101691d72d928100a96a325928100a8e9f25928100a861f259281009fe97259281009f617259281009edd7259281009ee9f219281009e697219281009e6971d92810159661ed92c1 0x13c3ddab56ed6bdca21f29928187c963a043a421cc86010fdc738043f71d20173c962a05d3258e81ba9620906a5bacac10874318052fceaea5ac86c1087310805cf258681004a51ac80b37275f55e957d75c963a051c803f721012c36150e013b20700ba07c985b64b04d4335313c321d0e013f00048c3a519518c3f7262010ac66c5b45685360a80fe9848043fa6160152c6a13e06fc5be42667b2ee1e400feba4043e150e010fdc758054dee6150a411be0b00ba0a54218043f7216016eb00c76440478d9bc032191010c74218043f7296010b60c8430804f84d0d874380432a5d201b974309040668edcfbab040666edcfb9b04067bdcfeb9a040679dafeb9a040677660dcaeb9b0407a5daecb9a04063cedcfb8b04063aedcf98b0400a7dcfe98a0400bfedfc98a0400a3634dcae98b040632dceba8a0400b9daec98a04066562edceb98a040663daeb98a040661caeb98a040633628dcea98a040626edcfb7b04066d624dcaeb7b040639622dceb97a040620dcea97a0405feedcfb6b04067ee97fb6b04067cc97fb6b04067b6b1987fb6b040660dcfeb6a04063ea9feb6a04063c67587feb6a04063a5f0dcaeb6b0406385eedc9eb6b040636da9eb6b040634ca9eb6b0406325e8dc8eb6b040630da8eb6b04062e5e4dc7eb6b04062cda7eb6b04062aca7eb6b040628660d97eb6b040626))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x4e802150c2010dc5438050dd8828154c962a04ef805bf47f7e707a3397bf1696d33212f373cb42a05c973ba2b04efcef4f8d8ed7f4215086014baa975429041f59fd4543921b059b998194ee8ac1953ba2b0490605a4328652ba0b05ab432594e01431520b04025d48c112c0780dc953805cee88681c95ea2b054e404641ae6b43c017d4bb5af5e907c12706300c96440418d90b4061065618817d1db48e84c01a81ac2800325cc8100c9740048f99c064aa06e0087434041981a6ea5cca41973a52b055956ed50d886c142e34be1ab101c69804b3482b5e5e1091bcbec442d012c85d16981cc3f905f876512807823866a69b4667ae06200cb730041897ac8c50616fdf0641c1806206b492850cba978050a9090bd1cee94a816a72ffa9482411a0012b56845bc1b83e4b5f37601230732336655e722d7818021d0c20154c963a043f7152011a6b65430904325952016165da1c2893068411a96b52b06ea594a4167e73c652a07fad482411720128c207d396d4a6bb0b51253eb43d3c1cdd005912895d84a818c3b8a2c1bc3f72a2012231617676272270670f773426700dc86404294c86010ab42132f2bf53c762a042a150e010fdc438043f714e011a5171569062063004f11e95b9b0e600c9642043f7192016003fae9411254755730f757b0e10715a90ca96480432a5d601065431 0x42a0c42010dca43806a3258e812700feca880403a01c6d86019cc5dd5ae1371ce816e00fed848046fc07b077d6626606361685704b67a66a26763aa37e1e67ef060c181b264e9961440dc731805e2750693e55eb42d14c5d8828118062d4c2ea5d20177916467263263e4b23a62ac060b18f1e88789454e8980e737a3a056c36e42e1ce910dd8868100cb74005bd8210c420165d258c681631ba0b04ba401f46267b71ddcd8b18e15984f99b12b0e80a98182663677c1bc38f37c48384da10a0019484c16fb5cdd4b1d9ddf9069dd8d8b537c39c9ad600cb75204aa9d4ae82c16e706f07c0e70a8072739621a056ab25ba8ac10188060ba973805db04dd9958958c5294de49fdffd8bddd46d4720dd4b0ba6717be1a147f53f73d6277236f93bd739652a05089b8183f82644683421d0860145d2e94a811f807b007a57edeb1da18858b5284dd44cd9858addc46c43fb2160127e7fa0fec84804032e100136e008543604214c86012760087436042c1fdc3fb192016667b31760fec988048c51cd4cdcc57ec5f4b0fec738043fb1d2010fec75804032dcc81063331441909d41b4fc53b5acc2c41a1a8c371952010dbc9ba01b4fc87a9cf2d4a81016c65ea2b0575730af973a21b0403373633e122f0dc742804371d0e014273a54e530cdc3725d20113e06b654ba2b047b47c4371d5201) (cond (Nat.blt j 10) 0x11204c6c01fc02a5d001154df1dbacac11a862c1b24707213258e810a84318059332061b41d88c0027707a0b72330a7621805191ce8325d5201277ba97529041c86888b06b16013fc88c6f5cd4fbd4cd1857d4150c4201071009c42c45247000371910100dc74404ad8888791698183f57c12d2b41ae1ea008a47dc2e90d418c0325894162a016a51ac372592013e47b663607252a786d1b888b0e8028d888cb10f82e84843d402695a9439063b81b1eedfe42a5ebc88c8943fb10e010dc430805b06f6336310096525050b90882cc32e9d2011ef0fc499c55f43710860139ba1af018352261f807e07d84c962a061725d2810a84218042e002a191012fa0b3060d5e1f80dca748045dc5b47f59e7a9fedac1c4ea72a057fc365c8601ba97209043543720b056982a49e0072f0aa2fd00dc7540402370771f30a41e10bb4e31e71a71776f91f51b34250097545045909b829c5b8e0a93f413c48bfb2ba5d2811002340741f00a11be00b6545049b49c434bf1e31a317d6f51f15a94211614a50a416b2c298fc44e4f2fb27f0feca58040663062c1ad5aa418221f31e506a0a085c963a04ff81b42854f258a812a90fec53804022d06381006d1e95b14ed4e94ab6651776a51ef3713630fec838057a97916a1099d0e486c1423421437610a041dc4e11c86d0588032a58c183c961a050ea58681 0x100ee1799dc8990063722d2a3066b04bc88c192f3b73713777e77716314f12692396abfe963190509030dca758048ec8bdddc780aec5180266063f9d6a58e81a85e64b07aa7edac1dcfea8a0405ed2f173b79b13213d3694e96a76fd0dc73080401d0c0810f306a064cc3c8187f62b12f2ab17331f767739421a04ac049cc27672ea94cb2b049ec9430907253acac10da9438043ea50e0167b26f26b26d1ff0f8743804928eea9f7192810fda7580402e50e8061d58840372610173c2a60fd85ca64a049adc8dcb50352ed9e5bbe177252810fed85804a847ba1d32cac10a74218069f725281183fb28e010bb00ca73104ae83f69ce01739dafec8a04000eca8704999cd0e9805f90c743180401d0c4811bd0b926900ad16c0f063e03d43d09c04e129104c194191106273872c062949d89a03b42e0e23eec96529043725d6010dc9738043f837250201749653a056f51ddbdfb258824114f74cd1cc6482c10ac00b94050402e480413e1627017d02a83e42d0031d4d412e7b65310905ea802a75a30e80e726312b00c76300418ea00c7435056543710c60149ca018752380a8007631205bec9942f02f42980325d1810c94318056951c4fed9b42bdea4d8c2150c601156b9bc82817a890aa7640ef33a62e4f4061ccaf81f97b08e04deea5942410ca963805d2a58e811b57c05ba27c5bc0bc238)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x49a08a868c073a962a05cf325b94ac11fa0a96548042f325bad6c1061e403fad54176001d729928143c2f22f87aa00da5a9c6b06ac6a44818fcc946d9f1ef23d0097431059d92a11a99a9ec1b903725060100964120440754318043d0ff56641b20b045bca01a84d8c68cbfc6c03e94cc2c42d59c5eac69528dbed4ac2d98e42c859818f3067c1ab6e994ca4106188182636016000eca75040329d0810e42ee7a02e80ca654805d3298e81541620b0698ec86c1087410804598063667833a17a2f61a70a90f14062eec73eb2b04d22d5296616670a77a177f0ab6eb102e819e66a31a8377ec753290594ec86c1060e406326743361762f21a30ed62c30031d8d012e90dc7418044fd0a01c5eb037261601061bd9de1771d2810e1072ec73109058c6c82c12f06ac0d87318061cf2cac100cb4316d0e100c743404194e90ac9491af8032b16b2e70619c5b01e01d440c5dce8dcdd48c20641612b145af4032a16a2e60c03725d01061941961064fd900ca01864075072066e45a45a0b906b0ac88f0d1c9f0f90029d08810690dca42804019084417316f537d3711701232b9323063d82a1d0e010dc862804fbc9b40322163060f81bc1b0ab0588af86988d870c9743804490972d379a97b64b045ac9d803729d0127700b9745048d8dc1c8032a50a010031f9063acac05a0dd31d3acac14f36ad 0x11bdca6e92b050e90e9886811b901ae02c81a6378d9838d537e1f6064a0307631080479458d3e56c5dcc03ba70d902c01a610e14cdf07cd1f04ec6f47e8dd898098d8541862066bcdc827247222a40e42f201ad4ee5bdc2bd70698140618419ae3717db3630e048dec7c91ec4e81a662a92ad5a90096521059f0192452c00b6521059e47dcdcc8f4025cc8c10a236a1b9062d8894e287e0a9d3d92b1d32d4e816af73127e931b20b054c6c82c12ebeca93290552a4c681062cc3729520100a753107b294ca4101bac1a3a57d0763eb3bf062bdbe6e54c424126374a953a04990032a54c127301b9c6b01a85ac7acb84f9c9c9bd498898000dc87480442f167700bd003b2a14167536700c873204014cb418ef068a81e46845c8e8518c19a70619c2950c6014665701e56620727f02ec0a8731805b95fe41d02a15020126c6fc5f65e401af4dfc688192f6bb1bf33b1360bc0ee6757f736111ac59ac9a90c4381edcc9c19e57376fb7bf5770e70743108045f01bcdf1d658c681061e406ba37c1bc3380eb1330688c1c88885fc192c6b80631be1bf504c01e42d4890de8c885e9c00ca732040329d48140187028ca1ee9d32a4a8132173974ca62a047c5d88372552012226461ac1a5ba6520904187e1f41f526cc95eb2b05ce594681726a65b21b0403721b232e0681f81750e00f41818a85ec22d) (cond (Nat.blt j 14) 0x50aa586810618fb2a5824101d84d0974218041a2d183061e0ec0da8ca5c983210c60100ff84288d01a36160221066b9ce88f8ee8f812f0ba4ea003b259413a516c733060f45947ec43fb1418f9061edd650c6811636fe13713f00fec7231181a3313d1fe066adcdc8ecedc9fc18655f37b153d14ef52e4b98e94e8c5a8183b1631f90feca7804fe29d7192c1063d41877759421a044fc4cc4ec4c84b8de9ea803f70c4e48dcecc9ec19f9061bc8e84d0e9c3fd2f404a84e2061b8d8007330eb1f806695cc41a7c07737f2e50fc7e16837a56737792e71fd2be0f232d3f7547cfb2988241460607c00066d8fcdcc5807537d0e9069e83e81b0ed48b12d4b8defc325902012323ae276326064f89e08d87d419a272e44af878cba0214c42012e82c1a617a976d4ff7af5e9973b21b04b958e018a006188ae4019040411e5753921b04c98215042010ea00b753404c754b21b04fb418e11e92764372a21e75bf43a651a07b2994a41ca6eb5b0418f407d7bc00f9cc0bd069b81a4dc43b8180addecc89ce8c9acbec7a8197772373cb21a053f1de07b82b93b838c83e87a61e473ca92a04294bf41ac573a621a0729bacac100f89c807069d42e01a6906436c0e96cac9eb8888df8998bd879419726fe060b1af16e0aadde1dd0be93e02d53b13a8372992011e92b70fe9648042f5cf2486813e177b 0x10da542805498006be81a418a3061f41927066c419f707c06a060f4187b069810941af62bc598f41acbe7b1fd92c14300698d1b9180cf54067911b0ea01a200640dca8580418394ff34b061fc19675270ec75380477be10d4fc85a743a04aa9a062fc6f2e5fd92c137e001af4061dd3d4190183773a942a043edaeaa5b2c2c100187a063f819a8067b86a093cff8a90369d0e012a44f5753a62b045c0006b88192b20015084c106188006bb018757a1061bc1b81ae82eb330063e419a3067a5d433068d9c060bdafc795ef43d03729ce014f00da742804fdc3fb6a2017b0372965cb0b047d802f52733e81ae010f41ae677b061bc186906806b88b94ca8361d0a013fc628063c8197c067895060a1ae1ba003726001068a8fbc187b3243e338b17b85db64a049d89dc5061f90f86f04ec18240ca973804c8c9b8600a652504371d4e010f94ef0619c192f001abf0618818ec3c18226b20619019e07a897ba64a059a598418fd0629c9a9d4e58ac100b65250418fd063e5d6e9928106188192a01dbcbe81871060f418e7060edaccd841875fba960906ea7d92c167f133002a5d0a010d9742804f983fb662016ad33b061bdad40081968010a41ab2060ec9a48b019b90ff541aae24019084c1060d1aa1fd1fc91e130a8742804abd094bd0894bddcf298a8173c942a051c7b25842413ac6740ff)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x14e606906ae51f83d4c81a065c019680ab06afd3a14d1280372a120107b5cd8090a974380402a5d08106b6b72a94732a284a962a05a905e552a58a816e30da431804ac948149836950e010da7548041a000b956b0ec5716a932d3743b507b63174c962a05d2a58a8146946b22e1f6754962b050e588281439621a0419b200b620105be5a97fb2c8241fecb5090436a55201a96cb5b053dea572cac1749652a0418b3439521a0400be85a974a041e59e87c8efd1c8006aa81aa80638d2c500bc2e706ce19d53e4026188c1009762305cec1d42951a41a280fedb88041a34069f51891c11faa36d928106ac419711aa26d67b56567536f27685d974a05588bf47b1546c14db29761ce8140fdd3d50f4e9c3690860166a1782a6434a4c962a0404a81dcd10063d85d90ca1f258a816212652fa53a872a0488c37210e013ab4ee610c641a5c984a0404a206cac1a7b062d1cb81a01a714364640043210041e818ad721061b41937060b419e10689d106ca018a5062a418a76f3007421304bb01930009760305fd5aa5a8c186366f063b5fc5fbc025cc941239063881d1fc90e0eb036a5d2013b51d1b4fa41aa1065843fb69601543761b069765ce8133c33a522853962b043b214e01001b20062a41c0186306bd818a3063d58475eda960904885a963a044a0ac818a526353a972a052c037294e01 0x418a1539061fd7a61f72528187dc64a05a852fc4ec4994d41901be0d96eb2b049e018f60a9431805cec0060f818a406ce51493c819ba06de801d9500106eac0194c4c106988b009631204af45a9bd418e74eb0da931804876c7a41c187a4294e6065f94e82a5cc60140025d4c411e0069d01a36536060a818b8a95cb3b06a4f2cac151464c8281014f94f01970062a8006cb94dc18330a963180538829d8c6014eb0c96318052f888a1658c6810098633043218c6014e1066a431d8c6014e413b6bc061884386d0361442010da9758041b2c52a528065b9f992d94c8fe4186a004e1ae41ba606cf01b650097541041a6406898371d46010da7518054921f6a52817f37e1065b54b4182d061954650c2811be0da9518041965a95cb4b040130060fc183706ced3d6a17592c1068808517430a0400fa522064d0183a062a81b797ae0e80f80a106c9819fe067c819a01ff6e45e0264537421a052afb27edac10a85318047b519c29c3fb69e010a33be261142a14420100531020545cc8281062adafc99c5ec0859421a06165886810c02d884c1003b803fb2d41062ac18a7631d94eb2b0697650e81001aeb064369093881af6066d8ed1b800065dc196f0b206b993bd1f529c931abc02a588811a3300369d1816ed30406794d754a62b040369d501001cad950c641294b407760698dd069c0192a) (cond (Nat.blt j 18) 0x58c569c1af3064b418655dfdc69c5c818a500ed965041f818e40ac0019eb0670b26a10618d68c0101a26181af2067b819ea06f9819ba0709c032d09410622ee06bbcbbe9f72d2815a006467e00306bbc18e352b066dd4ed3d53a418770ae2ed00dca72059c00066ec1bb806f841f818bb29cd418e1064c419b5599dd4d495a35690a106bac186106bfc19ed068841b390628c18e506887da64a051cceedafb6b054bdba4b9c19e7a95c64b0568aa5b2cac12b90da9538041f81dd4e5086811ac06a941abb17006b3e006a85da93a040179399bd5fc18b306ee401d50cc172c062e019ac06e8019f620032e88411880ffb2e8a411019e27418780018bf066cd59c186900d764404d005cc1be10e2064c49b1dccca801418301819ba0019ef06de46667577062c41b25725247066f43fb5d60100fba9507b7f2a2814a6ca9fb6b0419b5005b018ac066801b7a067d019f24b84e04bc27e061801d4ad98c0016a062ad5c54dd9853fc2067ad38ca88a84016a6fe00cba250419b506c8418ad068f41a6b06dbc18a9065f58bcac90f01c835d086010704f8d7ec94a043614c601066b8481aaa16a50e815692a10601760059019782ad2ae62a4f6061f81e018a653e0629060678803b6610100eda86054b81b700eda75804ab17a5a97b67edac106706f8c527c063e86760004fd8953c418796a9073 0x106b889f5fb00064fc18f9065e5e064dd7bc18b11f35b706a0618d2c0506e84192b0d97418041801a284320728c18ec1419b47f47a8062d1ec018be0cde89f0bb8d5bc00d985204cec0064f02062e9b0c19b27f2062b8197606cf01c600a02eb0729dfa1090800193b6802e9d081064c97a818ac1ee5b2066c1fc1ea0197406189e9018b0068f1eb018ba06ce81a2406542e071fc1c3e069998564069f81a7606fb56b8369d06016c807d2e87ed07290193b42122b15d52486c17e4062c818b40e90cba8480568612a58e81001ab31325b324fd41c3484da73a053a29cec86c10018ec064b8369d0201068cc1b7f36d2350d9731804369cc601476200150c5017ee071e44aee9d4ca4106bb48e69f2d4e813ac5725220ca6318052c93de98ec82c106389d258c2810018e2364068a87e80150408185da74a042d8c902c969018be2b66b4ba873290432ea1601001923068bc1a6b063ed6cc18751b7064f4e00b7640046845956c01aa40a874180402a1d101741b20b042a10420111efa1258c6810a541080418ae63e0018f3061b45e96a41a7d06ef43fb692015aa1ae572065c1ec0193406be81bfe78aa41922063f0290c4201068a48e29365ce811e7547310a0400678018e61c32f60a7430804187f7f9067ac192f016c818f406fa8a144201a2a67053c2a0063913063b1690029d9101)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1001a36068c818261be4620019a366523d7f11c3d42c8197d069c41bb106ab41a7d63f63d28ff03726120133206490196a071881b241c0361d10157006a8c590183153e0d84218043610c601065bd8f455664691e55bf567068b58d568c1905f079836a10e015a800197d63f237064ec1a6b0ac475073981977141bab06a9c1a776396373f632d06f8018ff064bc1c3d06bfc3b61d20156b13f06eec182c330539065b03b25d20100dcba404ee95856e81a7c0e256257e6387c7807855d80065e419370699c2a11c41ce2065d58b5a0728c02e50dc17e67ec7f0072801928063c819b6067c818ee069f818a606280183223006ea13b57d0ffc025cc8416c02a1d08106588196413b00ba8750432e9c6014d157c00a971205316f4419393c1b6306bd57d50dc0372108130be850da964804edfb6a4ca41060a1d2a4c68127727e001be05bc064a90ecc84bd50ea13298e8184da93a056daa4ec86c1069b4025cc441549310a054845d01c6c0f100975330400659c82e6282a590601216d0006595ecc18bf069ac1d019a3061b52e89064cc02ea5d4116000974330419290cba7580402a5d481062dc192d12606d9402e59001065b1bd02a16b818fc0da9418050b2506c82c12e60019395f1062cc7d56e41b0197b061952c819b77f7071d8186d1c1ba3062fc192d3aa0d6d47806917be9765d281 0x613298a8154ca62a041ad48f63b1d2810e83eb003650c60142a069066b439b63aa52813e80019e50756a312322b061bc006791c06806ac83cd2f18c95bd6f920dde018743b0102066d0186e070a81a725f24ae06c9109da91dd88e003a223f071e18ec027c06788183006613406ba01c34067818c15b56f0b901801be61b006ac03c52e81d2b060e01b7a06da01b66071dcddd8e8a57823e068d0187ca74cb2b047955e41a35262069bc03ad49412bf52dda9eb5b0769bacac1009654005d2a54a810da6548041b35a65cb2b041a7606e980066e49cdd06cf41927066cc1c273c1b3b63b47d0687b906cfc1c6e6311ba071abb1fedac118182612a06af81c2a066d989958d6c8ae9ec90061a9ee818620ec7418041a654a74a106e8528c943b060ccff5d298c681eda9209058c6482c10019b362153e5ad1d8bc18fd5c6b81b251af061950dc606db41b390d97548041d230719ee5d4ca416290da7538069d72cac16b306de41a6f0019b2066b97f14e56a018f81aa43200eda95058a40365d0811a7066981bfaedafb9b0430669c1a7912d009654504183a0d8b0eb0784fb45ed1d01a3800d0b8064ade856d4b940066a09881c68063c868d7d94cd6881a760b74a0073c419a25651b91fc66806ba16d97f16c8192a064e803fb254116a33b5e5dae974a046fc34700a8621804fd819e946c) (cond (Nat.blt j 22) 0x1001a2418d1335e3072d59e94c95b96e81a765bc0610b4061c82a05d81b2a071d8187a00cb525041af14fbba974290436a5ce014f406ab4db19ac1b2322d72322e22f739521a041ae00019ff2b9061d41f41c231ed12e216d418b9069cc1816f81cb067552d069c57b9a855d1c0af072a99dc186d0a317106c9419bb077071c419fd067e41c6d16b06bb53dc19fb6b306ab44f56cc1b2106bfd7c5bacadd085d3294a8117d85d963a04bbd4dd886812a806d37406ed150d882c106e8c3659520100ba657055d01ab306f940067e0ac950a8070067c81c66061981f05a81afe16406b9849d3c01d61062a9fe9406be81af85ea18fa18a81b3e06cc81cab3ad66e141aa65ac4e24e806f882062a11a50ed2fcea4eb0fe99e802b1067dc19f10a707b4c1af714f9d8a41b3d072a99b419f36ab07194186516906bf458c1af95e92af673062a55c81bb106de41994a01d68679466753cb2b052e88f01bba0a542a531620b05fd538402ae067d019f06a8067b81c62061881e05981afa16045006bd9798ab19c02901af400feca504f8d8f418a5071f99ac1b61061ec187d5e30c18918aa5ed96c106ef01ab200aa8aac183f07516306bdc1b6300ba9770419be62222e067a81b360728d96667f27f446300dc7400419eb6a32a766b00d9746041981c6006af1d765d281061f40371d5814ff152d81a78 0x16f20ba0e6068f01cb006bc14c81c2c1018f206fa02a5d52016f3975cb2b04b8d5bd8d00068fc2dc1aed0c7621805ad0c5280e24c1c6406d805f018600bc06cb05b54d81da7068e01cac072d92bd284dfdfc032b22a56fe63c632069c01b784b718fcd494e8000e12c183f482d41a39068b418e767506bad49c32e02a46efa5dc74a041be237d063b00068ec2fc1b2916a533076909068ac1ca166706dd4fc02cc18e506ba549435d886013c1c6006cf05e018ec0b8068d01ca8499d98b81a6c4b3962cb0b041835307982a594e01141913fd8c72c2c106fecde5d7718e816f60ed754804aa418e57e7478002b0206b893f82e09070e81b361724a55200639048c1bba22e6f4001a33201c3906cd42ac2c42dc1b2116252b068b41ca1062a41a2f6225f23f257d5a85e9381ce007391bcdb941daa06a965d32cac16a82a62b55ea299b98981a642dd3718a814aa463963cb0b0418f852316e7e227e56932254af1d532cac106f9d5f0e925972cac106ff01ae6063e1be1d3714a8100187a0b017e06cc81c7e06be84ed4901a26069557ed7ad5d97881cb96ae072f41a7e6a25e453a387009742304a20780b2364fe062dc1ab706f8cdd88c19d55901b2d42185da94a050b3b5fedac11650ed743805d3698a81001a20071d018740aa17806cb05c81a226ba2210d9743805b8da841b272bd5f7))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x155976b332077d0bfdbd4032a5801155c50f818f01aa068906ac006fec32ef2ba00dca9704bf00074c0317c56e080518e8197806eb01aba0135f05bd06eac19ff014381d3f7667266737ba2b80c96218055b5bbc494488192b001aa43087643d232b4a47b81237246710086540054c5df5f06cd41b2f064c4192b5b4092804801bbb064a4afc18b1065dc197d22c27a06cb5bac2dc019006799bb14816d59a2976d92812e67ab2b82b90c032a5cc16fe06fb9ac019262bc00b8d9b5bad9dc18fd53b0027300040738c014800dcb47040181c7a0073640067a000506fa40101bea00306fac0081d6600ca9ccdbe41b3f069b5c943d418750e9066071dc1b6f7217c1923061cd39028d526d4f5413b8e0648433292b82626ed136639854962b05081d99af168d69407314cc4fc383cdd061c41a6b06406db5bfc3b41a69072f41cef06cf5aada8d98c1aa10ee3ff4a0063ddabd9cc3b610e0118ffc9fc3b6146010eda858048dea371d281064cd3b613718a8100c883846063e43b57061ac186d4bc07b00d7545041a62313d41cb663c4796a866c06eb01cf706000ed754043b550e010e4069e1a881b3457f4a954dc62a054bc192d00bf52063d834e1641c6a069801b626f4209813a03a01866061a12dc1d85cc1a3e072c81b32008754004323463757211da41c2d06c8c0190063d01a3e5c1b60 0x11b21f0a4dc53a041a631ee0708dbc4006807206c36b4e476436908184c8c19f63fe06be9bb8006b37b06707120da938dd8cda01e2a7f778a073adcb44ec91635324220633281c5074919fc1a73a85b64b041bf24746ba5a733406c93fa58824177f13b06fff6a3a5ac10019c1a7b06af4d901e266e96eb06fdc1bfd77d091c53f56901b2d619a06b1adcadc006a064899a86f01a361bd06f88186e069e0006106b3644bd7f10c4f44073942068f41c276e706fd418e106cec1afb280064078065a81ae0068f01bea001a5f063067081ce33624bb73b6a87ef060c568c1aff068ec18fb067e41c2506fa5b941a3306fcc306efc18bf068dc1b3928557118ba871ba320068e5b9c1bf901e06277a068066072801dec3614ba73a6a77ee060c12dc4dd1a01bf20dc8538059d41abd2c1afd063e418af068c41af506ef402e480c1067881a34853921b044137067d55b4294c42012e5a5d843a046d0be81a336e106fcc0701818062063d01a2c06ee01a30062a81af033b4b47341e10e482c1843921b042950c20152044bd9af41bef068bc5f46c212a5ce812bf061813901a6a46257b061a9184049706ab5dbd375b43d06acd9ad2b01be75263364af29cbccd01df60d87418059ecd91ca15d93f4fb4e2f36ba06fb1db0408183e1d5cd1801868063c91841a2606ba81bb243f069a15e40) (cond (Nat.blt j 26) 0x41963063e41c3512d069ec1b3f06bc43694c601070986fc79c1a7e06bb8ad5ab1db9be8306dc12cd52a58e81062f50c800a83a1071981db5776070f8f7a0074d81c3833f5f60799dd071e819e22ab1fb068901a38002b428c2ac339dfc1d355e11ac71ebcccc1de30728d5a02a1506011c18fc067812bc1b3a00280290285a53e31df56fcecdddc89d79c18ef0c1b71081abd37e7ad077841ca143e06c9c8a41c2f3ee002a42802a828c1ab80a10a807f0a42ddf01d32070d0ced7c81e633b27765be5e684d973a04036e1001065881a7206ff998d08018ec06db819b01a7063e01b36060a003661001065fe136d8e810043102051f545380cb4218041e3706a907fc036a10011e2eda962904ce0a9c36a5c60106bf46901ce1001e81aae06bd01dab07e3aa3c1db0071f81c721706ad0d854180480076530049c0197e06be819b232206e881b34069c0193e064c01c2263b6fa069a05c01c28241bf4063981a6c06cb01b68067e86fec96290421fb0cf807e0181bdc6ec1c2d069b400f847f261062b00071b47dc7e69361ce81066a0006bb41cc1dc1c6b201da96a6065e41a6b6f50708c18e106c9c3615020106d88197c547610a0419f1067fc19ed067a5ad81af306fec1ab7064a41a6106fb41a656b70dc8548045989a01b7a63316806bb9ef81c745795a023b1b5531760b054f258681 0x19743109041a2d3a706dd41b770719c00e50ea0eb0f00ee07f0717e2075e01c7a3a167907ac41ca6077cded8fe1ef1bd95fc19f2066064072a0f8c1df7061b1ee0cfde1af671361181b7e065885ad3bc1d2411eb85f01c627aa065e83072c9a074a98c01c2206fb25ee996810019f05019e85720b916a001b3d067bdba07b402a59081066f1cd81bea43e62c064d81d261ae5e0066e168869c6a06a400eb0e60e50e90e006be41b3b7cef81ca3077c9ecd933c06c7bd075cc1ca1077b9ec59b0fcdedc6a81cb9073f4185bc419ed57a065cd19c1abf065941e81c7537c67407ab0186b0d94218041e7f00b72030402d880c100b520304365c8201074b0025d48413002dd8c01078cd39dcc6c82c146222915af878cb81cb7b6a54a411e306ba03176139072b01af2074981cf8953b20b051851a48a96d400e00ba5e04b6060d12e16d078800bd06785df491558c4ec1cf3753ba2b0479c1aa8070d01aeaba95329055258c681337002e4196f6a606a941c31002e019bc063b01cfc073b8014c4041135072f5946c82c111dd8253c065b1a8c1aa2070b800b5071e4db65d6e8ac157506a801c2c001b2507899ac02a59460156a6fe068a16a01a3a062f87e800a80ad0b30a90b11ce981c6b076e9dec90625666b951e941d3b070f4eeddfdd76d9281066c81b2c06cb818ea00da756041b67)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x587ed0be0b0060841db7072e4f81ae01ef0072941865198bc187b1401d50c016b10085434051bc2332060ec1afb071fc689f9c1c291b4010ad1c4706ff8012012b098adc4337f76e8070bc1c29068ac1a251ea3e11aa003fc1b7e06de81a2c6d0c9fd8bf06f81d221e93a5070e81d646bb07400a9525058c41bfb003f44884a049849117e6642a5fe81db0072c8ee59c01cbe078adfb82dd0c1fd01d2e6e26ed0087432045cda95cbd9d51a48071f4183d17632c1770a7101c2500a9625041bf846b422063c01d2e6e36b1073f8e845f826f06f106be81d6e07590e89bcc1c30071e01862179013905f03003f8484490295fd81dac072b8ed59b019a6667069c01c2036d4bf7be003fc4841cfb2f206f9d38ea56c86c14f6009751105eec1d6b071cc1a8abc1baf003d43e90a43f8285fc81da8072a8ec59a019a20af6a942806e901aea06b9372ffaac10699419b1974ba2b0599c5cc1cf8073e9985d52e8ac10e8074945cc1cf51018c5d12f365ba8ac165ba21a041be7003e01d62074e1af41a62060e9d32d4a81003b43c83d43e03d9ed890a70797ea076801ca23a96a1660072b81dfb7be4207e406aa01aa40e3185919d818ba065e8dac02d881417b33605787b136c4b2073ffb6988241654310905a941ced1ab081b79068cda8cdcc00ee3a563c071a8182a5a84b1372003c50c5d82c1 0x107c981d927602657af101ee507b8c1d6d7396e7641b756650b4065a6a36d96812ff5a0437063b019243a6062c87c81c623b467e064a81bfa0669819ac42406bd01c2a06fc92981a6853a961a059b01abd001bb213f1623dcf5eb038c1834077a81cec3f3390d418be3eb0c1a320a9620804ea99bc1ac19bf004f4d0710e1060c81de8073a81c3e6fd525081a7267a0699819a8070a0006ebc1b6d13913f13b13d0ee0e0060c41de7073a4fc1ba01f20301c01c3d6fc52406dbc3881eb21f3074a41ee52d0c9ce9ea48fda9c1cf50798818251ed6bd063fd0c060769c1d7d071ac7d07c7b6a5424152572b0096503041c6306506ba76a794ac106f99d91cea4868106aa4006ea81b681380e90bb060b01de207390fadb8c1efb1c1ac1c386f74ff06da82f41ead1ee07490642d7357a406f4ac23a078801bf24b56ea07976273a951a052a031f006f9c1c23951b20b053e01da4004cdce9946811ec068f07a41bfa001ba512b13506ea4273077f0660b60609c1dbd072fc18373b7074ac1c333276f2004a84d01942d41826076f01cbe0e3101daa427060d8ed81e6a074aa5aa1ca81727543721b041c2a004984bc4b01883802c81823076e41cbb3e26ba4397fd281a330c1ded06ed41afb069b419e366b070bc1a77068ac19b9431066d41cf35fd074a4187d6b406ec550dd82c10621ef004bc8) (cond (Nat.blt j 30) 0x10030769400c1f6d01c081aad001a156869ce586b173c1f782c37351418687f03ff068e01b6c071a1ca98ec1d6806a9a10e586c17eb42c21fd59f51bc1969006a8188198906b881f286aa063d9cb41a2e072901836edfb65a046d46d00062e921a845629327706a816a077b6159e81966081e66072881a2a72606a890f90a45c51b007c18b945e2551a7063406489d81a7f5a77b5119e4196506afc1daf3637e946b428065a41aa1628725975b64b041a28edfb97a041c7f1ee060c4794071706043206af01a24071f81e62060c3b7ee62811aa1a6010062d15106891341daa065b0ea9d658868116f060f5685888ef019630dc851804fac19686ba6330166c18ad06cec1cf17e100c3418b0445f8907698196847a07da0325882011f2060e55f6165882810dc850804196306f62e4bd06cac008b555fc0081f320021726e0008428007071d0a2c2011310323fba9629041ce67b6003060e400cd066e800c1e74003073e80081d250018a0296f5fa9ec81b2e001bbd24506ffc695ec58d8006ef01f2716c1c59819b4075d01936079b418324681e14776b407c955c5d9ded819705a8064b026a606bf15ed2b8187c432430001bbb7667b55fe62c065b5a890bd3f4187b0030738001459c1beb00416606bf000c5941b2900216406cb0006ed44ec4fc5944f858c3d03981837077b41cef3f66ee 0x400832c1a5e9000c1e9fec00c7b1fe000d619cd000c506ba800c567100211db401818a90060780060a6687f0014289a752cb0b0401097b1003216b000c1e20003140086073d0007b07107d15007f06c078841ae506bf5d843ac1ceb00fb6550418fc22a22622b001c3107d07c06eec89018256aa0021e06e001410a341e81ec1c2f0778c1db777c0c1cc1ac8edee9bec182942906aa4bf8032a48c1068a81baa6a700c486dc2076d5de9f8c19331ab06adc187973c001d06f09078065401c2c2c1cba06bd05072d81e7a061a3b7ed92812237ff1fb068847dda908903b50c60175dc62a059fc1abb06acc1df32af073a4192f0018480661c1d01a3a068d1cd81df206ae81ab2073981ce8075eae5fd96c1064b5fedcd80081dea005201c08c00141eb10050638c01941e20057dcc80101da2)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
