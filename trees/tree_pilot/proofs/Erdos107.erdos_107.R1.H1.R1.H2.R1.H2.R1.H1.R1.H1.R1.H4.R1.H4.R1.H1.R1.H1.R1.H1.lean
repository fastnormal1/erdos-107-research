import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,true)],[(2493,true)],[(855,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4398036ea5c100390036ea54100388036ea40100000027c100edb870400bd00db9840400bb00db9820401003aa61010000000fc100da9840400b400db9760400b200db9740400b000db9720400f000cb9770400ee00cb97504007300c9875040000005f0403b718c101100fcb650403c03b2d8c100d00ecb610402c0372d84100900cba640402803f2594100800ec9650400e400eb9630400e20b700cb96504008a002fc2d0032e58c1002f402ea59c1002ec02ea5881002e402ea580100f00c98610403402a6184100d00d97650402c2c402e5d84100900a9765040200361d8c100600a87630401050098765040000000f04000007c1009876304058036e550101400db95204007400cb95504007200cb9530407c035d950101d00a765404006c00cb94504007500b964704007300b964504007100b964304000000df04036e4d01001bc029d4d01001b4025d4d01001ac025d4c81001a4025d4c010019c021d4d0100194021d4c810018c021d4c010018400000bc100765360402c025d0d0100900974300401c021d0d0101b00954300406402150c010175001d50c010150065430040000008f04032e494100d00753260402c01d4c9010090075322040280150c8810000001bc100b961304000000ef0401d4c08100000033c100543020401801884001004004210204000000bf0401084001 0x48f0365d0e01008e82e5d0e01008e02a5d0e01008d8361d0e01008d02a1d0e01009a037150e010099836d50e010099036950e01009882e950e010098036550e01008f82e550e01008f02a550e01008e836150e01008e02a150e01008d835d50e01008d02dd50e01008c829d50e01008c025d50e01008b821d50e01008b07a81d950e01006dc36e60a01003b0372dca01006cc36e5ca01006c436e54a01006bc36e50a01006b436e4ca01007ec35d4ca01007e42dd4ca01007dc29d4ca01007d421d4ca01006d01d94ca01007d02550ca01007c82150ca01007c01d50ca01005ec36e5c601005e436e54601005dc36e4c2010079429d4c2010078c21d4c201007901d50c201006fc1d4c820100e0a93108040302a0c420100a0a731080402021cc42010061750763108040106cc1d4c42010000002bc11b305431080401b80ba21080401b60a921080401b40a821080401b208721080401b00a621080401ae09621080401ac08621080401aa07621080401a809521080401a608521080401a407521080401a209421080401a0084210804017e074210804017c064210804017a05421080401780a32108040176093210804017408321080401720732108040170053210804006e00fedc50405003fb6d4101200edba704013000fcb9504012e00ecb9304012c0ea00dcb9304012a0e800dcb91040) (cond (Nat.blt j 3) 0x1ecb62190403a2377cb96219040375cb952190402bdcb65219040371cb942190402b9cb64219040173f654219040171e65421904016fc65421904016da654219040365cb9321904027bfedc609040261fedb60904023fedba6090402e2ed976090402e033bcb976090402bfda87609040237edba409040360335cb9640904033e333cb9620904027bcb64209040267edca10904022dedba109040263edc6109040229edb6109040271ecb6109040330325cb96109040323cb95109040239edc41090402ffcb94109040267cb64109040121e6541090400ffc6541090400fda6541090401ea0dcba880402b10fdb9880401fa0fea9880401f80fda9880401f60eda9880401f40eca9880401f20dca9880401f00eba9880401ee0dba9880401b80dcba780401b60dcb87804027d0db985804027b0db98480401b00dcb8380402770db98380401ac0dcb7380401ac0dc97380402710db97380401a60dcb5380401a60dc953804026b0db95380402b90ed75380402b70dc75380402b50db75380402b30da75380402b10ba75380402af0d975380402ad0c975380402ab0b975380402a90a975380402a70f875380402a50e875380402a30d875380402a10b8753804027f0a8753804023e0a765380401620dcb4380401620dc94380402270db94380402620dc74380402600db743804023e0ba7438040 0x7261d4a4100eaffb6d0a41012a7f2e50a410129fb2e50a41012972e5d0a4100e8fb6d90a41012b12872e590a41011ff2e550a410109261d50a4100a87f9950a41009fff1950a41009f7b1950a41009eceff2d950a4100feb261cca4100ea7fb72864100e9ffb71864100db7fb6d864100e8fb729864100da7b6e9864100ed3fb258641011c3fae58641011b918ff2e58641011b1187b2e5864100f93b65d864100f890f72e5d864100f876a1d864100efeea1d864100dbffb71064100db7b729064100ccfb6e90641010c7f2e50641010bfb2e50641010b72e5d064100d8fb719064100dcfb2d90641010c909f2e590641010972e550641008a7f99506410089ff195064100897b19506410088cd9f2d950641008872995064100fe7f2e4c64100fdfb2e4c64100fd72e5cc641009b7fb18c64100337400986330402693fa3efcb96319040269fca5319040267cba53190402653e9cb95319040263ca95319040261ba9531904023fcb8531904023dc98531904023bfe65319040239ed65319040237fc65319040235ec65319040233321cb65319040231fa6531904022fea6531904022dca6531904022dfec431904022bfc94319040229fc643190402272f3cb64319040225fa643190402bdedca2190402a3edba2190403a1ecb92190402b7edc621904027dedb62190402e5fcb62190402e3)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405ab327651a0403e0654a10b040437729310a0405ee53d879210a0405ec739210a0405ea539210a0403b6542610b0403b4541610b0405e43b2546210a0405e2536210a0405e0436210a0405be416210a0404bcfedca690404a2fedba690405ab5a0fecb9690404f947efedb76904047cedba7690404fffeb97690404fd578fcb97690404fb576ecb97690404f9eda97690404f7fca97690404f5eca97690404f3cba97690404f2fcb87690404f0ecb87690404eefda87690404eccba8769040250ec037261810082700072a30062a40052a700436600343f002460013853894ef2e61da41011c7fb729241011bffb719241010d7fb6d9241011afb7299241010c7b6e99241011f3fb259241014e3fae59241014d94aff2e59241014d14a7b2e59241012b149f2e5d9241012af6a1d9241012a6ea1d924101087fb6d5241010dfb7295241013f7f2e55241013efb2e55241013e72e5d5241011fb261d524100beffb19524100be50afb719524100bdffad9524100bd50e7f2d9524100bcd0dfb2d9524100bc7fa99524100bbfb699524100346a00986530402eb4f04e5cb965490403fbfedc6290403e1fedb6290403bfedba6290404e84bdfcb96290404e64bbecb96290404343b9edb762904043ced9762904043a4b5cb97629040439cb87629040437ba876290404afcb97529040434 0x101bc2e7290e8101bbae7190e8101beaa6dd4e8101be2a2dd4e8100bea1ea58e81008899b61e594e81019ae1e590e810068a16590e8101bc599e1e550e81019f28f6e4a81019ea0f6e4a8101b95aeae5b28ac101ae2e5328ac1012f195328ac101ad2e5718ac101acae5318ac101aedac2e5b10ac101abae5710ac101ab2e4f10ac1018c21dae8ac1018be1d658ac1018b61d258ac1018ae1ce58ac10058a14e58ac10189e1d254ac1018961ce54ac10188988e1da50ac1018861d650ac1017fe1ce50ac1004e20e5d4a81006c04da0e594a81006b9ce594a81017de1e590a81004c20e590a81004ba0e550a81009f17c61e58ca81017be1e54ca81017b61e50ca81013814f6d0681019b598ae5b286c101199953286c1018fae4f286c1018f2e4b286c1018eae57186c1018e2e53186c1018dae4f186c1012c2d4f186c1012ba54f186c1018c2e4b186c1018e58bae5b106c1018b2e57106c1015d2d97106c1018a2e4f106c10128ad4f106c10128194f106c10188ae4b106c1011f254e986c101091952906c1011e254e906c1011d994e906c100ff9952886c1011ca54e886c1011c194e886c1011b94e990681002c2152586c1011a82ba14e586c1002ba0ca586c1015c61ce506c1011902a214e506c10029a14a506c100481ce594681010f94e5906810028a0e550681002860a550681) (cond (Nat.blt j 7) 0x40724edbfcab0402e1dbfecaa0402e6daeb98a0402bddbfea7a0407baa8db97a0402b9dbafe6b0400608dfe32e7f9ac101dc4ad76dff9ac101bd3b6ff1ac100ac76ebf1ac101fefae7f1ac101c9bb73e9ac101ce7b27e9ac101fd7ae7e9ac101fcdfa32e7e9ac101db21ffb5a8100a8f6ffb1a8101da21ffb1a8101b836ebb1ac101ce5afb6dfb1ac101d8765fb1ac101cfee5fb1ac101cfb61fb1ac101cf2e1fb1ac101ceaa1fb1ac101cdf65fadac101cdb61fadac101ee5ebb2e7a9ac101c9dab36dfa9ac101cbf65fa9ac101cbb61fa9ac101cb21fb29a8101ca6a5f71ac101ca2a1f71ac101c95e82e5f29ac101c92e1f29ac101c89c8e61f29ac1019ebb6fd96c1008df6ebd96c101ddb2e7d96c1019d36ebb16c1019cb6eb996c101dc32e7996c101cb2a36e568101caa9f6e568101ca21f6e568100a921f65968101d9ae5f196c101bae61f196c101d8ae7299681009f21ea59681018fbb6fd92c101cf32e7d92c1019cb72bb12c1018e36ebb12c101d86e5bb12c1019b371ba92c1019ab72b992c101cc32e7992c101bb1d76e528101cddcb2e5b2d2c101caae572d2c101ccdca2e5b292c101c9ae57292c101aae61f192c101c8ae57192c1014999aad97192c101bfae729928101a8a1dae92c101a861d6592c101c9aa35d4e8101bdae5f10ec101c89bd2e71d4e8101bcae7194e81 (cond (Nat.blt j 8) 0x107d2829403703ed06e00fdba5057b0d8d8d97881b903c5adef57f98a8e061e002e1d4816e96b363f3fdcb75419072dd50a41b75c64b042c5ceddac1e03f6a0e015350d2941f81da0ea58a8106276f01c85ce590a81739641a0421cc8201ec6410904c950428100d9daa43fb196015be7c1803fb2de0106513e0db87080436e1ca010660622ea236eda9219051007654105badafc851313e873a92b041bf2ea586417621b8432961b07990c864187a943a076a7992c100ce99c061b3ec6430904bbae17192c14fe0db853804a987c95bdb8d0c9842c101ef86b00325914146a3f0076410805cb0a10aa07e087361c01a95aa3215f412977b5e83f2175b75c94b05cb119c183b25086411a51f50dba87805ccaea3196c1532641b05ae42a14ca01326410a04a83b250424100ca43fb2ea010fecb8805cc83fb69e010feba38043fae9e010feba8804be97bcc0fec98805e907b87c65b06eb194e81ba7c65b0436e1ce017fa6a463a6b01612717f343453c536410a04063e3745e800c6545051fd0e4f842a594e011716f524bec64219044f091e86fa018e8db8dc1790cf8ea03c59d98d1ba43a51b0d28019509c10a86528042a594a011be006432506a3fb1a81cba964905bcd0c05acc9d506810a873280404b9ec65219069f6d9681066016e03943ea1ca010fa8738046fced0585bb7194c8641 0x100a754105a9c183613412c00ba970069d7992c13b8fe64219058f8ae50a0fd036e0ca0153a642a06e3294e8100f9838028818ea23d0e657000db874059eedf29968130187163c0ff0c8f4222700981db5d84de16a49f1f9850a70002a590c1eca964904fa98d00061b2a57992c1b7ca95a07b2a58641ca9e64b041f82ea50e0100ee549dbec2cc18bd0b90772ac1b20b80740b20757f00730a8341e5d8dcdf2ea58a410e707a07f2712310ab7bb0a00aa07bba9c64b041f006f85240af0bc1018ba22d56053a00ca652041837142d070f047f3fb258b5ee1ccc393190c864122d00ecc183b5210ac0ad0b61722403b21941060d003b29941dafec8a076bfb26810ea0da87380436a58e016253a4ba9ec6b042a803ab4f93f50a50ae16a00dca65057f9cf94b93a002594c01198842ea54e010e3eca954904dd1ce5506810ba97380403fc6e60aa46a77f0ac5280ab6fc4e207d373342cc9cd87a5102d0037e3a36e507c07d417ecdc81ecf0a931b8dafc18722029b2e1d4a417730c29d4993802d45fdbe82b09ac2c5e8d60b20a973280405eeda7ec6b0450fda738045ec02a1cc8100de17a87cd489481ffb6a7b1ac10f407a1f04f74650fda87805df6a36d96810b106e002061f07bcef93f01ddfe806b93773ef4c1c0d998e4eedf818b47772198841f41c41eb2e1d52416ec63a0f14fa07e)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4ac803b298c15be1fb062f04e407ef77b51de5edc3e5f644cc3d4183e497fd13cc084fc29c298ac807f04354387b6060f6610c86410db843805f88014c858177513522e0f313800b8746044ccca4ab56a2990c86410710fe77db7ca64a0403b2a441eca6109041d254a986c1010b9400feba40449eea7a9ac107712c07412f010b52062bc18b800ea960044061841d439007bf060b8018c84415ee7a00e453e23d0f614dac1941e019d6b018b50da962804183e0e101098c1848038add7292c10b50608030b026846b0e3128063e94ec490be09f17c418a72ea5a9060a01b43e418b27b10640fb062eca410904d9c04230bf0b37fe0b20b42403fb298100feca4043e83ec19250af7776ed6e506f4ab1e03f817c7ec1295e70c1838062b81802d4bc01f4182264fbae3194e816740f4077532011dc0372e841676219c8fb403f2a5416bffc9754905a902c14c84ac48c2bc3c1ff403fd3fb4730f40f50b70feb98804187e66600ea9670403fb68010630b34c3ed2883e1f8ddb9ce1b916f818b53ef10182f3e70dba83805ae47b9d5258ac1060fda81fc5ab029c2943f82a94b04943f42a43a9fdc03f50ef0f847f7e01b46610b106288182e66d3b61306ef6af53b298864121d5298ac17ee19aa42902883ec29d4e590a812e106e0da953805fc893be00ea95507a94c8641663250b403ee6e8 0x7aa50824106848d16300ba877076bfade81a75b94b05d980110067bd352f061d08f3aa54ca4106e6f8fea62190404be52c5a6066b8d8cc8cbb418ad060a05b45b9df8adc04a94707335a51ac3019eb11cca586c1062a49063861eea56816f57e74404a62419e81a94797284f600ba8320402a1cc01136bf2e281343d9f8ea1ed96c10075f54684b51331241e227276d7bd2e4014881867664133a83b62b0546e70045f257a06284361cca01532961b049bdfc804627257fb066b9caddbd2f49a16a54c4be0186e060bd9b4025cc4410f5739542a056fdaec4c1f9cca5042810019bb43e06381cb5c85cdddd53e4183e2264ab5732ba009754104287b2dd5241065e5ff52dc1870dafcb7a04182872472c12a0a3539610a05d6a592815a6ea6421905a9e9d6d92c175ba64a0402e984c1a62b61b05b9ceabb2ea5a410dba95805d6ea52811ad943a62b04281cf49d804681621610e606e00feda20419cd15ee5e85bf428c18b04eb22616723e060c8196d733729131064910d90d1afdaed0a14e42f9d85c858941eee1718ac14a4060d5d4a986c132c061981f54ca986c107e0118c906906206313d79fb5e8cb16323c166162080082a818ef00af83f03f44202801f0ae911293f60a527cfca62190654e98ac16ef00ad4032a594107a6b13a6a653219057d0183f2bf2f500185b0a90a6) (cond (Nat.blt j 12) 0x1736004ce0f6a4a814adcba92190405782271b34b36e601481fac19bc7e77e9060fd90fed988041bea0ee4ac107fa83b42b056a01a3700cb6210418e6fec621905b809ec5f09fded9ec81944942ae0f658a81063d1b9ffad086413e7d96eb4b040067f01a2b0da84380436a14e017bc7e0060d0e4b10fe00da832054b57dd5fde062fb63b2de8127727ffeb6219054e6a16d8ac1a84b62b0418be06391509d86c13bf10ef58913f949d90681d8eb97a04eccb8c06b9fec642906a16d92c132417a7fdd8eb95a05df92ac19310018fa4e76353003fb2d0100fecb604193d063d178559d3e52b01adc648a81930064b9e95dbc4f47a01a0e66300dc97605ef1de92ddd179778766063946061b018247b07ac46f0720ef225feb921907fad84241062f4d8cc0f934bbcec75e64b04f060b50441e0189d1734b6bfb1e814dde004b84bf4a67695bb581898063807892c9d843721ce01064632493c94b8c858c87e65b05fe5e2ae65a160704b84c004bc62a0755b852c4f04a37660621346304c6fdf4af55cf818bd41422163a10bfd6b87e65b05fddc2ac5d813e6b6bfae28112d012e503511fe4a077900a975505d896d1b4418b91bb4ab73a4ec16d78192176e7b053a06181fe1e91e8118c19838c7e59d1bb818b3339742b61b043b83fb60e012e3d87e64b06dd7992c1d8ea97a05ffc21d08201 0x5d1ee20029944c15ab3b61a500a951705ff99f9cca506c100a9411040572062cdafd7a5a9c019504c1069d01924063982a81cc19732272642291e83c2e994e017ffd96ea4b0765bb12c15bffea410907fb1042412fe2fc47c0609d30db732804025d44c14e273ba41a0421d4420176d651a40b0405665bd060c54e83fc1a22062ec1aa9069a418f9062941fd4881a1d00843210419650da832804193855ef5ead5f4ed911b021cc47679288dc8c436594e012c1b16bbfad04241da7eb6b069ced06c10da732804053e062cc1aa10774fa061f4ec0b1aaa8b643a0418285760698018f0007321105e187a851f1327641a048b8365cca01a8b653a04b8d6900538061dc18ad068ec1c5a39ddcae07c1fcc7b95ec7b1f840061d818ac068e819a51c187e7e07ee729641a047aae9d506417741eb1ed0019b900cb6430478c38c37ea016a418a7069d418712382256670e011fa45fb6bb2de811e10169c18a5069cc186f4fe7f1573065e1f9452362236650be0a964380402e9d48117a00cba75046f40061ad3e9fb55bded4182b0b6101a2f062fc18a123a1ed1e10b07bb13b3661b1fec641904006581fd53f838dfc41869062c418d39942ddc53e018297eb0b456dcba954904197183a952a05ef482363f6081c962ac1b878016f063b47a0e9c41ac36ea718ac183dc62a04eb418e37b44310b2)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x52c21ed90a811ef064b019e10668c187018536133d062f0187c0ba6428045a988cfd9bdc1927061a42ac9d0029904c1275067277375ca641090406240b32c05bc0f50bea75c64b050a4fd41928063a0594025d50c1329541a040365d50100b974405d52986c1d9eca7a04dc7fb2986410042a606480ff405b20eb0b406a9091d28019b214433c332feb6419057e0ca5906813fa063f40068d0447b065c419241bd060f81f418ee062a8186a1395f26e6063d81e01e805ae068cc19230c6f0183d47c066b81f039c2c0a84b942901df67b196816e4062e805ac068c41e818eb064cc3942b9de438999419a632c6730619c36d94e011b553d770016a9ffc03fae941060801a3506ab0193c061b81870064c03882adaf99916e07a3faa5924106683fae99241772467065c5db164419a7066951bcc2aa25b08183606aa14c5bb82ec3c509c2b9385a7005a60bf061acee91b8b29aec192d2a976b661065f8187106989ff5598183f068c8186d063942a0e80791fdc664c6d0d10da98b106c1065c41a7d83ba62a05d4a906c100db830051a03b030ef001868063801a350a8060f03af2a5d52410ed015fc28403a9914140cc82943a007284bf33314057c6e95f3637065d0ec02d41f87cda34182b3ffb108641a65c42b050a0cc01966feca4190594a906c101b91fb819af0618018ec26a4f7 0x1064d86cc1c2ea7196c1a9dc65a041c01b33061b818267246acd9ecb7a0419f02b612c4764784b0066cc19b5067e16884e1505d82c14f50a83208044065c4025cc8811ab5273cc9d84281011ad49d4c9842c1060c405ff063a81abb065d01b62064f84e04841876061d16fc1dc18b806e06bd5d3403fb1941134064141b30062b418f1063bd0e0192b1a806506706800c974405a88ebc1a4ee4032a5dc1067985c41a4186f229067067d93b08c819fc426432a61b0418d19c196801d9c4cc4c0187106a981afd066b418e1064e419a15b627106bed6916b1d844801a62062bc6c0aa84a059054f400a961305bb06abfa990a4100eca660444818ea4d285400197d5a0065ac5e868c19f6fec6109051d54840065a41b37065ec1b3f10b3c19f44f4474017cc186a065e81b3e06bd819a6062e018ba064c84b03d4dccdc4dbcddc18ee062b818a81a413d17d6361a9061f0aa152019f34731018a257d1d3cc18e6ca943090650e842c106188c00029908c16ac425067a7fb290a4118e90073a062c8192c065d09915dd5fd3b5ec87dc19e715ee0e8ca2090019a5065841b2f062c419730043211046e2a50c8641ca64219043b190e01062ecdf990b286c17b206ffeca10904ff190a842c1061d14e5082810178c1ab9062b81a7f5a3061f0193806c9818a8062b0192206b983f0394bbc02590881) (cond (Nat.blt j 16) 0x14ee01ef81a712cba1f900254c8c11f44620619c18a7767201c763ae4e810d8320804000853210436a14a0106eb84a01a6b06206b91ad851a4069fc400da87204af0cec3fb61e014e545ff0ad468128c197c063e06847b5d80006a81abd19079971818af0ac1ec061063dc19794a201985ed068188c1b6a067b819bc066981932064b819fa06912200fdba7052062cc03fae8c1601abe24af01b6606d900254c9417bb5f606dc1eac182917306ab0e909b818f96cbd41a3e0c1a641e8133eda961904017b1e3162062a4c8d113c742961b054bc6ae0e9d0a81176d8eba7a06e9f192c1018f05d9f0f82418aa41a9019203b3066c81ba006d8019f0064a0197c06dbc18ec064c12369068d418284fd0689c58d3941a2934600dba8004df19cdcf4183f7a3432094a9489dc45bc06386a206ad01a3b0c02a60c415c19e76819a760481913006647453e0a21e25806a40fd1210a932c018d80261484100875260419f800feda60418a220197416e5f130b997f41934063d86fd9e002e5d44146eeda954904197a12912c0fe068cfb6a59241121019e0187e3eb0dc64280437194e0124b804944a0c881a2f0018f13a4063e419b51675ea10eb0ed8fa018e30fea8380442b212d0fc068b4006ba1b9c400edc6104f943fb6a2012ab2af063846e0062906cec18fc062e05897944ad9c04fd18c193a (cond (Nat.blt j 17) 0x14b0261076068b41a691f70609c7d003190d411b30096420054d01a276ebd7eb95a047cc3fb5ca010d85328040361c88162c5aa063d4eb406b60ba068b8183406cc1c89bf8182a0a95328056a8dcc36a1ca01233063f02b8192c064a91fc4b42e94ca01093a93b86a97f84b977255f60be13c01ab819f400953220419ff5a6069d01a3d06fcdb6f94a8067e41a310096541041a2a52d17c069908d069c8dd34ff5b737b0638806ab7fd6af06ac029c1a991e96f74a6064e41a2f06be01afa06ca5bec2cc190c8c036a5d817c1be1064f8af819a23089c5c4594b06988ec4c848c8d948d589c5d08b510af063d819fc0a8329610a0419250648c2eadcf186c15b15af067c88d4ca544281fe65109051d419b6113943cd506982c1063bffae982413006a312045bbd1f8193162017e4b073a641a044ec485cae906812418ab160014853ed2fcde05ec067f068f41a3b6fb06a90014c84410b916031ba91e4192c06bac02594581062e56c15f02a802a58541062e8900db870061f719681587f418e6078063d9dca1ee996816f1262061cc037299814f34e7062a819ea5ff08ccd59c8904992cde900329540a052c5ec803729141332062d40674678009875105afd1b81921193b8580de871fb062fcb327510a041c1cca442c1875ba1b0418ec00a91030418a3001a73366074169192b40361cd01 0x122e5b201c9dc99c88b2600e106e81dc81941c485610b076e4fd066c168c1aba3a112a5f77e8068e0de4a94196e120065f93c41a3200a541304197b428068cc8a0032991811ad00ca6530767b296810a6a54c62b07fae98a4122706b940767236141af85ee1a65345ae181aec096f81f01b2201bf979d084dc4ff93ec9f419a033e0659a0ee90a8142c065d5ca418270a11a700186a6fc6c1b767680b7236066b0dd052331f300ec645041af45ea1a25305a800ca42305e953a42b04fb41afc5b23fc36c2734f627842806584006e841b7e6f80b34eb0b1066a01a285da1e767353b06a881a76068c152c019040c1075410804025504c111fb5c22e301a292d5b9aa818bb5b05ae3bf22206be0efa16a5928122ca95321904196f064ec9b4ed4006689984a810e5842810d853080419e4229feb9419040060f01b776ee3500a9531069b0b0689938419f0065f8d9819fe06da1ce88a1cd81c3d0649818f8feb6209049c96901af006b9169950a586c13ef33f00d873204fad3a09a83fb5ce01065b01932449990f60e950a81061c6e97192c106cd7eba5a0402e988c1feba96904a9c8fc006ba41a700085322058d14f818fb3ae00182e06dac1f47f19fc0218c98106aa818a74c1c23069b4c06e992d036d4ca0107926410032590c1522538068f4ea818f70ec62e5e82363b2d681001bff078))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1060c8183006ab958558c1aa846dcb8542904180006a88be05a9ec65a05c801963064d41b6662601da81ab01290f82a81727b6565067e1f06ec92bc5006542304182f2a46818e1060ac1ca0069fd7a81a617d1f895dbd9ce5502816fd2735f7739420a05be019a31782e467806da17a807661250f42a47b25616d2ac19f406d9425e72f247b01d94f1240f32a37b1560692a819f306ac5693fae5524100b9545048f81b52907b915f6081b6a6260dbc042801844770a87308058c1ce548281240062dd6e838119d8e1ca54c281100062d47dc197f1ef4720be0095320058d41aae0a87208059d1b90006d841b3b6295bda3dc42a0549904281677065e0006f9018a9309d418a50f6067ad4b94a8ecc3d0800c9647041fc8c418002590c016b41e0068b5da4032508c15e54752715fb07c0feda38041b285f242b0a85308041b3343aa3d852a0419736ac01cc01b6706ef5cd148c2f89b9df14ac1b7f271068a94b5bc4031d904107557606af41ab1069bd4910bb6bb2e281daec98a050c4fe10d0073172c7290eb0ba26a778527066e81baa77c13423312806f5418a407b0718c1a24495ac1a62068f96b58841ae42733a37f23ab2afda9e65b0419770da9438044a019a64f9068e8900ca54504032a51412c19a0121f299681064859c01afefeca219056bc07fbfeca6290550a986c106bb01afa 0x162e4ba42f0699dffcbb8af97c99881ae933f06ea86c419ad0669c1a2f13b57c062ac1ae30b101ed8192462d0726a106e8c19a0335067f80259484106df0d073b81f41aa94b842d06994bbc2a5482010d952080494b1086ddfecba8ae8d1ad5ee63e068accec1ba657e066a41abf1370ad0629c0060a819207b267d6294b542a069892e41ceb3909c031948c1068a7fb14864157952d0ba5208044cc2e990e0100a521307299486411be5633340a363301eb01823063e588819d9d81b78065d4ca819f30eb6538041b3e063c93ac6883a1cc201073881c52c0b8cab1c00feb6504442efe6521904c07a0819eb23d4224007a6063d03b194e0106dc81cb2072f81b41a795fc4a83fd068d42c018bd32d065e58b01b7c06de198b2ea50a4108741080419fb0097413055b53fe52e9468112500a52110418e207753701dfdfdc1ca746966a07385206fc84e81aa33f20ea873805a06f881be07273cd06de4a5b95c18b6612ec196a06863f66106da41b6f0659019666c4062d080634a5171a96dc4b0594b106c1066e0077c2b527e5be4304ab00c6423041b77221a3d952a07657b12c101de0ac49e818ad46b06dd1aa3d962a047f48a807750638d1072f8fa11e04c0abdcc81a255683ed0ab7280ac064ed8a837d1c15981ab15b8062ade951a42f01b72a3d752a0400624b04734e0063d402ac72f) (cond (Nat.blt j 21) 0x114806f8419b8253dcca818ac066f8c9c1d95b42e81a68476a95b64b04ffc0064f01b300749c2d81ae20c19ba6b9181bbf066e0406ee51981a7c6653280a2062b819e2066f8c06a5e7ec9f65b05dd828d777a068d41a251fa36c3666fa46006fa99b02f42dc006190193a06e991901a7c101bbd066d1adc19b60076521041bb6119881b7f064cc1d240b306afd3c8c948880190848106f941be106ef41beb062a9a9d9d4806bb81aec2f177352b36956f5671e2068c8cd41a624702e92ea001937074882c41abd461069e5ab19f819b5066bc1be406f89de818a90629c707e01fa418607e8064d9acc1d210b006af18fd3aca9cc88bac5b0206f851f419b45fd27c6ab26f06ee49c09c8527101fa01935060fdf9d8f93a93b802ea594136006de9cfc5a89c89cc1a3e07191ac50f81a762a53202e9062898a4476f00a921104197f6781c1bb006ed8f066b5a0610a2d9eca6a048348800060ec19317e363a4e606ddd0ec1a734ea07f1819ab06ed001d50901ba87529059da1d698ac1875ba2b04187d0689d0e90a01a37060f4197916372400192c060d9ef98d41b72064981e93fc6d966a94e14e506ab10d8be0a06eac1ba5066a0cf48d41a26065f8921a464460652ca1b04fb4369cc2010e9ced8ac113f538068cd0c0ad12e01ae9440ca652090594a842c156f1f401edc1925073c01fc1aab 0x1074a01ba23644e34e16f55c7950c6e57b12c12b00b06b84be009752304193e0875208043b000609c197447e06ad8d80ca41ab0060f08181ae25a7093d0d2fd661001826065cc747d06ad4cfc1aaf062b41bf0328141ae15a632c6ae06fc86061b59c01b7322400fec6304183a074f4207094baca0d8fc06ea6f433763efc64109040060881879065bc306aad6f91e41ab152833b3245f80619418af061a44b01bf25a2067a4015085c12e8530070841bfd6e96f1067a81d4294ac8ad8a0a90ea0a8001820061dc196d06aa56f11dc1aaf526339322064fc193706584ac445f62418670698c7dd682a365ce8106be8b9818b6064b81bf5327410a0419f11fb6ee01ff41b3e065a91d01aac064d0193c2ad06a9818a406f9c18fc067f81d350e406bc01aea3362ff06ce81abe06ae07e55f418642f33236676a706da81bef1fb32f6ed06ff49881ab67bd069d1fac1a642e51fa1fc3a522972101ff018312e23352fe2640954108054a81b68006410504183d668fec6409041ab4579001aa15ee060fd1f55d036a5ce01069baa5ed96c101fd4186c065891b01aa206a919acacd3eccb8bddafcd301be5066f819bc24737cfec95490444a8064a50cca9dffc9e81a6b973c42b054841c63068e8dc51942b81c360e277b0af0760bc0b7068b82d5c8dcca546c1001868064f91a01aa00cde18ac1928)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41bf9060075c819ad2419a5065f41b773f006e941c95d924fc5a63e423d06ab4506af442f70669de901aab0a22ee0c385d88a85fa10ca842c11eb6b106ec80062ec19b1075f04ac1b374bb06bcd5a81bbb062ac785ab81bb11b73ec2707680018ba066c01d7b12a06cd95a41936069816b56fd6949ac197e065f1ab58b41bb006db86d86e89bcfadd9c0062e419af4b906bc4197906dcc19a1075e84a55a2a6d94e8123a062a01aa44e61330da9328072ea506413e700183e062d419ab06dfdad01bf16019a54b506bb4bf1590ddcd812e19d19e141d3cc1a7d33400c64130402d951412f14c03b291410feb978041d87d09f419a56e992815695b55793b706ac08c01aa03314be4680018af060e019a5392bc1ae76ae06fad24b266e33aed97319041c7d065f9ebc025cc4c12f453c36f4752e92eb1dd99da1da81ba30cbb1598021cc8814eb2ed5752f21aa2fd069f158c1aac061801a3a2e62ef001832066841834062adaa81be739eb0db4a2f23362e72e97662aa0097315052a81ae27630097511052b018ef070b0ae1b801bfe1fc973c41b0599c032904c153646f075a03dc1b23069b41abd7419776fa70af4ae41afb06bdcba47ec1c302e1570d8ec97a04019440c106fc0183922537806984025c844106a907f0caea4ad86c1001978060b12881aba6a106ef854a5063a01c25665 0x4bccbd00076f03007432204a90ac52510b5bb41bf2025d50424127f06d881aa40018a1061f5d0689ceec1dbf0729055a45b25384d0063a418309854109041bfc386b01bb20c1be0509f42e5d4a0106a84006b801ae43fd22206b989e01af6669069f01baa1f6001bbf061e4187d32e066cc1dae07685be9bd9b8019b506fec1bb906cb59c19b93a88d95e168dad84073ff63b1968116c06ec1fa41ab4567070a041aa5663a9cb854190481a806bdc1ae33f553d001bbc061d8187a075f9bdc19b266d23332b066c1bcdaf41bf84e706ca8698ed04b459c85650709a614c86411a7c95321904ff5588e94196ed8ec95a06e3b2568106ea83fae1e01ba8541904684fb81abc536001aab2a053677806d9c038eb01c265293f610306fa01bb2189d01d7027f271754c61b041bbf6ba00186c3aa062e0c1fa6631f36670679019a806fc01da31bf3f706d909c89c49f41bbe7753f9001870061bc3a1cca013f252557f571070881c7128dc57bc1b2a336684099845067896986f8006f8c1bad26f754961b041aa400186c06eb4bf019a136e10b821fb1968106de01be0066880254c84106ecc0061a41bb6767072ed88c9804067b8e88dac19ea5a006ef9aad994f9d8f41be64ee06ac0acba9319041abf5b21eb2ec067cd97290e810a30ca8800619819b3062f4dfcda12f41bbd3246bc06bd41da9) (cond (Nat.blt j 25) 0x106f9c7ed781df07f15981cbc22cd7ec65a075fb2d681cb54219041a645fa653ca2b058b81ce20feb8380509d4cdaf50fd0f16f87e14d402950541439160068d46d81b31001c2078dbc19f44dc841c6809cddddc187306a9000758c1bff062e418bd064d4fdc19254899dad01b6707094db819f37200719dad8ed0eb01e4b841a3b741a635e0281da8068c419f5077c01bef46506ec402a5950110f8dd9c1caf181ab206ab10d49803c01cb90c1b342b606c910ed4bc5e06b01865739610a04694ba1ce9fa006a5066b81be61b400186e061b1ca00254c081070f00062dc1aef06190b816e81caa0097421045b01aac42517223aa87b64b0419a906bf41b2d5770018b43ee061c491675b70702b8068c8fe803fae1010fe8738061fb2d681441df3075d81b616a406ee4361cc201b54c61b041df82bc061890f4ed819a5953c62b061fb25681001bee3e633d3a3063d0ac0c067881a01869070d01bec06de0183f069c85d97541905a88180bcd2d81cf206cd57b019e3072981b615602a306ced388de41b6506c950e8bdd5b41b232b3065ffb3fa9a8143c00ea643040062a41bea3e2064070c0183b3af06dd01d6506fa0ce4dfc83ab076a01b6806d901dbb06ce01cf7066a199403b65d4106dec19bf536ed7541905cc41c793b97770729c22a46eb6f927e06bb8de01afe0619c1b602ed2f2 (cond (Nat.blt j 26) 0x4032d08c1653c42b04ff8bb9a8aa3b25e810f53ff0e9077e81ba206ea1bbde843d81ce50018f8075f4ac90c418b4113ac1b3f06dc41bbb66e0b3071fc18aa06f8c1c37071b4b3fa36b4a806ebca3fe146072e891c1df706e9c3074ecbb5f9aa2d90a81073dc1cb733b061d5cc40075ec18f6250bc2c41c7d062a0ac018b200ecba2053a01c3406db8da12941bac1cfecfdc1b3c06f80032d88c1a87b62b041cb513b65d5241077c41ba177a072f83c83b8192b0719c1df72e93fe4290854108043b81cf13ae3357633be001bbb070bd0a418ac074d81bab06e941933070dd8c0eecb9cf98ef40063bcfc59bcb889840063b81c2f3f037e0688c1b5066e06ea42070b41bb93600a2064c41daa62e06ddcb956895bcbf01ba547c47e5af06d9c0070b818ec3c1d3f37d068882a01a7272f071d82072dc1cb306284187f3bf765078d57bc6a1d77f46b26f06cd01a6e53506d918dc1aa6270060d40063b018eb0658ce06b078b429c1a714253ee06ac5e917b87068fc1a23077f81bfd06fe5000d965404cfc03b65941069ad8849069a41cea7ba06af41ce0072f1e801bed06faea1f596c146787db65a04afc1b2f06a9d5b46e85901b3f63200ba626049a81ca3069c86f448c00709c18e520195df97a19b1de81cb6376067edca01c21076d01bfd0789c2841a6b3ff062881daa06dd5ae1ad81bed 0x4906e903a053a036b463076e41e30073801c6c072881810bc3dd69c1d7376706f881bbc3344b10a33354bc068812f80064b1194806e8c39c437f36a462072cc18be43206fdc1de8063b01be5076e01af1078bc1cbf06fcc1c6b7c18e842e0f80c1e29ed97329056954d41d71765074941be006ee96eccc90e42851d52e8cd92f0ccc19fe001e2b06ecc1bb96e676415fe94dc0064a819a04620e4072c018bb42f065c04941aee2e352f078b01cbc071f8a068f8b72f357f18b0ef81d29083e41e2a06ec81bb8064f9bfdec44981cf5001929461072bc38c1a3d62b2e252e72e3bd060d81c7d5fb074a0406dfc1db4567064cc1bed73c3ac064d418ba42e06fbc1bf10fab8ec97a051c419ccc8e901bb600ca62305c800064943801cac062dc1bec06fc01c6443e0638509c1d3b0c1dbd06f994065a01d6b06eb99941bba2fc3f40749c1d2542552e432063ed1bce6a9064c90ac3de5cf18ac1001923064881d39076b41e26072d8af41bea06fb81c62072a82f81aa843c062fd0942063e58c418f12e862052c376070881be42fa5774ad484b0fd04d01d695b80748cff01bb83f93fd5b346d431001923065e4af14a003aea4410bc072a018b306b981e24072d01bec071d90e818bd341b684f4064e8a0096546041a35730064b4025909c1a96ec4b04025508c10064210057bd7fce88ec41cfc)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x11302a0233d7eca6a05a941af45bb2ec7656e55ee06f815e05e8007aad21237e409ea9f803073c418fc06fdc1b2d7a2060816d01d6a001e3b069f01a2263a074fc1d6906cc8182b0100797a87be063801cef270063e89bc1b2b06df5ff93a81d68001e25073f8f07821dac025d90c17a626e0075412041eb300742150401d90981074ac1b260def5ee5fe44e01d6306fc13940190c54106ddc9a40064f8909d95e841c7a078b41c766e106fa01c83e81ae4478073c99856e5b944d81bee73172f2746392755bf07b06b801f9aad2956c5ced2f58f16cd2e01ab4062941bb023501b801be7201c51dc03b1910106ba803190cc109df9ed09981cef3f15f112000193a076f003b2510147306b9c03250cc1070b030f4069b819f4065a18b01d31074ecefc1b240607fd0ef63b00eb873042982940064e03c91c01cbe072b01bfe2f153d15aed284306f9818e1081a6c73d62a63a074dcfb1edc187100206f944481cab364564001936064d41c740f0072f018e706be90dc36b506fc14fc1d2f070c12fcbbd4ec1caa46eb9ec65a044adb3ba001934071c81bfe077bcf06ea818f3070b15981bec2ed539072a01e760660ee46c2ce98dc51a4de48074cc7079841e3406ef01c2606f89bbee7b29e8137776c00feca504dfbd90c8641378ea5f64b053ac1c7cb9ea53a040064b41ce6081d2d363466 0x17a9438001ce3074b41da67e47fa081cff6a766c12606ee4ba818f001f8dfe41cfe5ed001af5063801bf142800197f065f877fb4a16ff201ee046606913a4b80b953280418720d9532804ba1eddebdecd8e8894fc41b2a062d4032d0cc10617e24317f40738c1ab167f23a0e87208048f0ffea1ed0ec12fd06f85bd91c81bf1001979065e11edbe4207ae918018c2b04d01afe4b2074b19ed3f1aa44ad7cddad3ddebc1aec06f80ff4b90bf11c5bd41bf0001973065e4188c842ac4cd2c5457e441d2b19c101c2709ee8a890b44f018b062d76e070840065c9006132013206bf12c01b7e06ab01a327ab532640b059a41d6e62c075d8ff01f49f0182476c075881bff2781f76b6001976065d0e67757b7c4c01afa06ba1d9c880aa9dc53ccaac1bbc2bb072b01a347b7101d6f6a3cba4219053b49ec0065d01972319d4f579744b81af80c1ae67651fe2a876f4f12a906ee8ae41caa7b5875ba4b05a81dd81be9001971065c019e8077e4a67335b12c06bd91cc407206a99e950907e5991dcc3654c201075b01be306488032a59c106cd01afa1f92f22386eb6ab06f99785dad3b59f41bb6007602844a5ec0267d6a512012400196d065b01bfc5debc2809dc1ebd2cc0075426041d3c06ccc0150854107af41ca2078dc466d1c4991b41d6d075ac1d67060ec18391f37a106dd9cf654a811f1) (cond (Nat.blt j 30) 0x41a78067a9f8dac01db5130463076f41869953c42b061d710ac1071a81dab2bc06e89becaa89d8a9019632772640019b2066d419b9078fc9073509b02905d53ccef41b376bc4ff12712806885ae41c3b3637b00718c3b41d6d6344fc06cfdff19bc1cf12e40784b0065c0c2e307ca81e5fd13801bf13e607006f071a5eb0a9839c18e4076a94f803b61c0162b12c076e5ed54ddca54d1ad81b602f0ba5e64b04cee0ee94a812f1a52c61b055df5fb2968187ca95a07fb2a5a4100c07c0e54eb065b857f42bc081b25064b01e767a42bb2f236a06fa4ef81920062e8be8bd00066c419ac0e407b11fccaecce93a8b067e1e9c1cf83b44b30629552ff075cf657992c147bfe64109040066bc19a9075955e41db20783374e72019f57a4070dc1cf52605b416906ccc1ea206b8df89ed04077a003fb610136513877f06c801b7426706285ea54ac3fa1ca015eb06fcd0c1ae8cbc1c23066dc00669819ac148f56c5ec41ae0079fc1d4cd139019f27a1073c8598eb81b28d87e65b04206bf4be4187e073dc7268064b9ab418be43f001a20065941e6d073c8ba44081be643e063f418bf2f12eb001d3307b9d9f49b0187a1050019fe071401ee6074c8f241afa073c1de40259488133e141abb119ec9a81878007520204361c8201001b4c2c506bd9dd4cec2079dc4f92f01be0063dcbac49d2ec18bb 0x1337001ea6062067f4032a5801066d53bc1dff077f44073a0372a1e01060f8032ea1c107691be819af6fd06f8018b301e07aa019b47f6067c01da16234fa001ea174ce81b2e068a819fe181efc076801d38073901dac7b315bb01df9081ea74f9066cd8883067bd401c060b019fb071ac1a291dcc01c6f726070fd30719c3b6a0e01a96db4b053e81aa7001e7d069b19060a419f8071a0cd819fa07bac19fc06899bed1ac472d071b1c8d007191eb49e01cb606be81a380649c1c7e065b40074d419ef069ad8060a019f70719c1ee806abc1dec06efc1eea00b6541041a2e067e81a2437c062d41de3104b01b7806ef1be41869062eff2a59241076941df272a071a5c80d07186a5f6d6c127406bd81923065c419696700019f0501a670d2b81866fed964904c100079d819ed4019ee06ced2281ee206aa41de606ee418ae076e01bb30608819f1071842801ee4067d419ff06dcc2a01b6f0f56f02d5c41e6d00fca65051cc03b6610129c911fd9d81c630749dbfc563f73a962a07b6bf26c10eda7380403019f900da96305bd41c36edfcbaa040079b419e424c9819ea067d8edcd9c1fc3b61ce016e6edfcb8a05b8800c1c77003065f4010197e003077940081de60019b8066f819bc066d41e654f617806d8829cd9973e0068909bc1b3a7b57b35e307198c0766bf4ff52212a12b10bf81af2)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x16e17fe7fa067e81cb1072d41f7f2a5d641cba975905de01cb70028c1b7e06de92d5e9c03e01e207b001a3806ea81a3c075f82841ee573f077c0c901d303e6762061e437190e01062a8183273b06ca41da9073941e8e065801e56d0182e76c6f2061d97901d6d6b61be001a3607f07b8c1f4f901f7e07dcda9ddc9a060c5ff41ce407588307ad81ead06ca01b2a354cad86c15be073941ce91ab061d0ed9ad01ded001a3407d07dc5877006ef81f7c6a5061061ec1d741e028eec9075b81d6ca8dc65a07b63d96c1081d16d418b3071f81871073996ec19316f806c881cae072a9dbc6001a31068d41a3207a07de57fd5841f6e76d6a21bd6ff1daa09062c81c41870737ba8c64b041ce400ba87005c956e0d841caf76cb8ca95a07f2a58641001a300756fa15be4606f001aa7068ac1a2f07ae01d1807dcc5d14881d613491b767c6f9061a81cbf5b400c9613041afc141d6e060ac3b6a1e017fc0758e177192816f50ed8538041a8006a06f75dc64a05ae81cbbedfcb7a04007b801ce9078a81e28081824076bc1d67528069ad2768001a7e06b72d06eb05ac1d380a96428053e01d29073c41868076bc1d61066e81beb7018bc781dfc7f673906181dbbf1908641001b71069ec1a01eb2066f8c4f672a6777ffb6a4641681ea206e901bb41bd94c8641532a91b07b6bd96c10dba538041d28 0x112506ba0012306bbc0123fed954904012106cd8012006cdc00fd5f1003e5da400fd06e9000fc06e9400f95bd003e81caf003e41cb0001ab37b6001bfe0da863804006aa437214e01001aae76c001aae0e3001ebf00dc9560400ea00b97570400e800b97500400e600b875704006bf07a4006be403619501001f2a368001a7d7c007785e940077809900069ec02614c41001be96f3001be8009643704006f98d80007c80032588c1001aed0f1001e2c009531104007bec032580c1002cc2d42c08076c024b8074c81d3007afc182d721068a41a76073901829068ec1ce07a90ac562073a000b40b21c1daf077dc1f73081a750c182c06acc1a28074c41ce3060a01a3a072fdea02ad5841ce7002cc1ef7181dae065062a41b3c073f81857cc00789c1ef6078854cc1d81db5539073dd2901fb13346bac943219041d60070e03073f01ba4088070e81cac721725723002c01dff531074076cd4dc1cf506ceded01fb126a5e4724722002bc1cd9e52a01c7606719ecc0069942b81a6a0723f3062b100638836590e013460c1cf8060ed7b429bfb65864107d002ac1a6c062fc1dfa06df8187d371776069a81cba0db99bf01ca62650db643805eb800a95ad7fd141cb477d0a0072f14f40068fc2981a600a8281b018bc201a694a8077dd4a418a63ed0098541041d7619de85772729541a05af01da9) (cond (Nat.blt j 34) 0x4197da62c61b056ec1e41db52dab9afe9ced0ac10c1977081e7c078a0184187d16700306ea4590197e6ba079ddeb8192c078174001e6a068ac1921074a8016212b0ea07cf01f3a068a0d2c1fb50a307e06b07f0e3067c820030a0841cac065cc286b068a41e2cb54c62b0419e2078fc1f2a06c0749c00e0077982b42bc1a61181e76078881bdd841877076f01881f3100b8730041de7fa6421904196306e066fc1c01dac081b2b6b66c4fc0075edabddf60ea50a81001fc1924b87c95b045b98002c44981eb9079bcc4b207d078c45b6e1f192c1580067f01b41d0d08010196f07ad01df407f9c207c9c1bea076f02942c9cdc1abf073c80073e44a186dd76d9281076f0007ef01eb3079a460a0c4507c901cf71265640ac581c898c1d7d167ca9fc6b05638298036a18c1075fc1e3b634ba9fc6b058f8f001be30c18f800197d066f41ab9073a80078941c4584b0608f2e1d0a41073d81ef900288197e067c81e3506fa41fc2079843941be538f23b13f015a01a01dbe07db401621a100584ab0016046c004f04f57a80160060d0013f136004f84e0013dedfba8a0401373e5004e83b80139060f40138ed8fc6b040136ed7fc6b040134060f80133edafc5b040131062bc0130edfcb5a04012e063a001287790049d9e4012b069fc012a06a800129feda86904012706b98012606b9c0 (cond (Nat.blt j 35) 0x11c1ea200812b00812b008592f80203c4020e065b001ce065b40181e2900507b880101ef90030a0ec008283c008341ce8081fe70b4078066bc0307e01a68102d839c3b61ca01080183153d0aac1cf307e0092040850f44b9067b41d1bd04d0aa81cf207d004073d401c1ee200607b8c0141ee400407bdc00c1f6f0020a2ac0171401fbe07dd41b2d07ba01df2083a01cfa073e019e1078f01efc071d01bfc6ef7fe07cec1cac36716507ad9ff5bc5ffc03c1b2c077c41e6506ed41c610a2ac3a4207da1bb0182a6e0077dc1e3b06e9c192e071cc1e7906791bc859c1efb0b57fe061e01ea7066c9f881eb52ea6f0003a0e06f981f2d062ec1c6006adc1f69067fc2d0407fe420ab0b112c539066073f01cee0668431c2886076f800c1ff8341be5070fc1ab607da019fe0b30e7062e840af12b538073ec1ced082841dbd146072e41ba50a1e0c078e41f38067c004e807e07a9002c1be3070f41ab407d9819fc0b106cd03945b038059c4f41e7506e065f82c8400a06f881c3c06acc1f65067ec2c018b707fd44078d828750eb0e8072d81cf8073a83fcba969041db907d4e507b07a840201be0070e81ab107d8c19f907c9c1d2206c941dba076a0e99b88607a801e2c065062845ac01c1bbf070e41ab007d8819f80ad06cc01de1168068b81f260748418b406c902830067a81f3232d0b186c1 0x400c2121003079c800cc4c8a400964819270020ab067d002c51c28cd0af5061fc1ea00ca857076bae5681065075981d6400ba855043e418e500207f0678400c2a818e600216100306d9000c1e62003401e2b00412b00406d0720a426500412c003067f80081cfe001ec1f81f470a014a2c19c9a01a60169062c81dff06cd818bc062e8300ba9420418ab07ff418b8001e41941f05203068f9ecc1a24120078e4adc998182fca9f64b041e3c0ea0060c5078f4a00ba87104008506ae00084cc00c400207ac80071074073166164068801f3b0628018a8077d4007006313707ac0f00ba872046a46081f3906ac819fe061981a81bed0e30018019c1cc1c1a103846b83b69ca01066a002a1c881062b41aab06cb41b27077d81df0062b818a3073b81a3101706e06fa419b8068c0aa40069541b41bd406300ba85704032ea141cba754906e9f10ec1074901d2c07cc3f10c86410da53280418a500fc54504388197e1a300180188194e72d061cc1df60819f122f07cb0301f54185cb01df5066a819e2062f02bdc9c00633431727f677a078921ee992810e700d39e2818418018c282607ff43d83d03dc3ac4e41ab106ace1d6d92c187b643a041ef607c989e81873432b60b050ca582c10be0a9079d81e7a72f0669ed07182c10bb069f83b54ca0100807aa4021a66500865c940))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v855 : CC8.value h 855 = h 3 5 7 := CC8.value_turn h 3 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert c8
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
