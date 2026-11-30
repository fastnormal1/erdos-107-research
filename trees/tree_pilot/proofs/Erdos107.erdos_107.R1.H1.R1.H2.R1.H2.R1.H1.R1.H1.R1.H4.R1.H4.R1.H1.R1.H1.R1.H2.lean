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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,true)],[(2493,true)],[(855,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f828c84201004f020c84201004e814c84201004e010c84201001a403fb714100000027c100fedb50401c0372e981002bc03b2e541002b403b2e441002ac2980372e4c1002a42900372e44100288036ea5c100280036ea541001f8036ea401001f0036e6101001e8036e608100280036a6101001f8032a6081001d0036e5d01001dc032e5d41001d4032e5cc1001ac03261d41001a402a61c4100000017c100edc630401c03f2d94100800fc9650401803b25941002e0198032e59410023000b506300cb9630400b300ba9620400c02ea18810110af00b98610403c02a6184100f00c9761040342a402e5d84100b00a97650402402a5d84100800a87630401802a1d841004140261d94100000003c1000001f040261d8c100000037c100db95404006100d7650040000008f04032e51410000000fc100a984604006e00b964704006c00b964504006a00b964304064025d5141017009754304054021d504100b00c654504048025d4d41010009753304038025d4c4100c008753104008c009000002f0401d94c8100f00954320403402150d0100b00000ef0401d50d0100800654340402c02e58941004005432604000000cf040150c88100400b9615040000006f0402e584c1006006310004010014c40810000002bc100531000401801884001004004210204000000bf0400c84101 (cond (Nat.blt j 2) 0x1007d32e4c8641006b72d8c8641004fbb6e98241009807bbb2e58241005fffb710241008f07ab2e590241008e87a32e58c241008e079b2e588241005dffb704241004c3fb6c4241005cfb7284241005c7b7184241008b86f32e584241005b7b7104241006e32e504241005c72d904241004a8372ea201006b43f6e6201006cc3b6a6201006c43f2a6201006bc3b2a6201006b4372a6201006ac36ea6201003f0372e9e01003e8372e9601003e0372e1601005ec36e61601003d0372dd601003d03725d601005d436e5d601005cc36e61201005c436e5d201005bc36e60e01005b436e5ce01005ac36e54e010039837250e010059c36e50e01006dc2a550e01006d436150e01006cc2a150e01004fc36e60a01004f436e54a01002e037250a01004e436e50a01004dc36e4ca010069c2950ca01006942550ca010068c2150ca01004bc36e54601005fc2950c201005f42150c201005ec150c820100694364c42010068c2a4c4201006842a0c4201005fc35cc4201005f429cc4201005ec25cc4201005e421cc4201005dc258c4201005d4218c4201005cc1d8c4201005c4294c4201005bc254c4201005b4214c4201005ac4fc150c4201005c02a484201005b821c84201005b01d884201005a821484201005a0250842010059821084201005901d08420100588190842010058015084201 0x100dd8c93f2e58a4100dd0c8bb2e58a4100bd8c832e5d8a4100bd72e1d8a4100bcf2a1d8a4100bc6ea1d8a4100bbcbc3261d8a4100bdb2e5d0a4100d98bd32e590a4100d90bcb2e58ca4100cd325d4ca4100a87fb728641009fffb718641008e3fb6d8641009efb7298641008d3b6e9864100a8bfb25864100cd3fae5864100cc8b83f2e5864100cc0afbb2e5864100ac8af32e5d864100ac72e1d864100abf2a1d864100ab6ea1d864100aacab3261d864100997fb7106410098fb7290641007f3b6e9064100ab32e5d0641008f7b719064100be8aa32e590641009f49fa61d90641008dfb728c64100a8bb2e4c64100a832e5cc641009db261cc641008bfb718c641008d7b2d8c64100ba89e32e58c641009db2e54c64100ae329d4c64100687fb10c641005fc88fb710c641005f7f290c641005ef6e90c641005e7f250c641005dc9a32e50c641005d7ea50c641005cf2a50c641005c72610c641005bfb5d0c641005b7b1d0c641005af2dd0c641005a725d0c6410059c8c261d0c64100597f990c6410058fb590c64100587f190c641004ffb190c641004f47a72d90c641004efa990c641004e72990c641004dc9eae590c641004d47ea6190c641006dffb708641006d7b7288641005bbb6e88641007fb2e5c8641006bfb7188641009b07eb2e588641007e32e508641006c72d908641)) (cond (Nat.blt j 4) 0x100d91d0e986c100d8990e886c1011d1d52586c10109e1ce586c1002da14e586c1011bdd4e586c100ce02ce10e586c100cd9d0e586c100ff61ca586c1002b610a586c1002b20ca586c100fde1ce506c101185d4e506c10029a0e5d06810028a16590681010e9509d86c1010e54c9d86c1010dd4dd90681010d5d4e582c1011a1d64c4281011994a4c4281011add6484281011a54e4842810119d0e484281010a54dd84281010f149cc4281011850954dc84281010fd0dc84281010f50d88428100dbbfb729a4100c9ffb6e9a41010a4edffb2e5a4100dfcc8ffb6dda4100d9bb729da4100bffb6e9da4100e97fb25da4100e8ceb7f2e5da4100e84eafb2e5da4100dffb6a5da4100df7f2a5da4100defb2a5da4100de72ea5da4100de3fb61da4100ddbb2e1da4100dd32ea1da410092f300dc986040207a001c7e401888001488c0108c800cbd0008bd4036936a372cb98769040323fedca49040321fedc6490402bafedb6490402b8edba649040326fec96490403b8366fcb96490403b6364ecb9649040338362cb97649040337cb87649040335ba87649040333334c9876490403ac33aecb963904032e338cb9763904032dcb8763904032b32cc987639040376332cb975390400cc90026194c100da8e80cbb2e594e4100afffb718a41009e3fb6d8a41009dbb6e98a4100b93fb258a41 (cond (Nat.blt j 5) 0x1016b9d6e99281015821daa52c1016aa5d6992c1016a14f61d6592c1014fa9f6e4e81014f2976e4e81014ea176e4e81014f6e5728ec1014eee5f18ec1014e6e5718ec1015ee5d718ec1014d6e5f10ec1014cee5710ec1006ea61710ec1015ce5d710ec1014b6e71d0e81014aee7190e8101399db190e81015add6ea4e81015a5d6e98e810159dd6d90e81015965d690ec10158dd6a58e8101585d6a50e81013c93ce1da50ec1014f53c61d650ec100682165d0e81005fe125d0e81013ae1e590e81005ea16590e81014cdd6590e81013921db70ac10139a8f6e4a81013920f6e4a81014e539ee5b28ac101396e5f18ac10138ee5718ac101386e5318ac1005a661318ac1012f6e4f18ac10059a60f18ac1012c21dae8ac10058214e5cac1004fa15258ac1013d9d5258ac1004ea14e58ac1013cdd4e58ac1004de10e58ac10128928e1da50ac1013b5d4e50ac1004ca0e5d0a81004c20e550a81004b2165cca81004aa1658ca81004a21650ca81013854dd90a81011ca1db706c1011c21db6c6c1013a51dee5b286c1011d6e4f286c100e8990f286c1011c6e53186c1011bee4f186c1012c5d4f186c100dea90f186c100de250f186c10119ee4b186c1012dd196e5b106c10118ee4f106c100ff2d8f106c100db990f106c1012bd0f6e5b086c1010eee4b086c1011f5d4e986c100d9a50e986c1 0x15210a8752804cf0ee0dd0cc95e1698fe91e1d658ca811e25b7ec6321906e1f18ec10a8732805cca586c1327641a052c0f90c9d8428117c53dec64329065d0c8641b87c64b042a1d0e010052eb0dc87580400cbc036e1d601005a43f4fe99a002e94fbc985429056803a4c910c3b19086410764328047856902a14ca0112c00ec64507b10c86410169fb6ff2ac100aff6ffb2a8100b93b7ee6281018dbb7ea628100b836bae6281018aaa36e5e8100ad76ebf9ac1019f58af2e7f9ac1015dfb6ff1ac1019e7ae7f1ac1017eee5ff1ac101787b27e9ac100aa76ffb1a81017da1ffb1a81016c372bb1ac1015a76ebb1ac1017bf65fb1ac1017b6e5fb1ac1017aea5fb1ac1017ab61fb1ac10198d7c72e7a9ac101796a5f71ac101792a1f71ac101786a5f6dac1017821f729a81016f579ee5f29ac1016f2e1f29ac1016faa36e5681014bfb6ff12c1016ff2e7d92c1015c372bb12c1014a76ebb12c10149f6dbb12c1018a6e5bb12c10148f6eb992c1016cf2e7992c1016a21db712c1016aaa36e5281016a29f6e52810169a1f6e528101692976e52810168a176e5281016817a1d76e528101799d76d9281017cd686e5b292c1015fee57292c1015f6e571d2c1015eee5f192c1015e6e57192c100882617192c1016e2dd7192c1016da5d7192c1015c6e72992810159a1dae92c1016c29d6d92c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42c55e15f1681473b6326386aa06a6e157007b5244343ae1213210a62eb2e72237695fe4e6087510805cc616e99281154f3b2e98641319a838a16ea52814b8942a61b044e96bc03b25ee47200b6435053f6a1ed8ec1a87b64b0421cc82010874328050ca582c1e643209055e44c8053c426ecba76907b2ea5a410dba75805d6a586810020683bd334230565001ed9d9633f3e037e0f95d7c8984d85390019085c122e56356100ec97504300c7640041f50c51f57dc53e5531187338533001dcd99c94ef17b93808b436e10e012284c8a94fcffcb917f4ce920f4504f96a48c875f3b84c62b052f00372994152d0d4bce3340a9743804c2f74b8018c01f802ea5c8132f001c0cfced579d2e4888d2245393f92be5f7334303b8af3b1d086410074213048b04d12cd584532e52907aeca621904cae54e98ac1b8ca95a0400ba9758060ea5ca816260dba8380400683351958ce3ed3a93713672fe5bd5af483fb2ea014ae4301f35e8107dc8ac36e14e01069b85c64b0400640625002a1d50100ba872057a419c55983fb1b247372ea3192c1710c9d86c15730a843280562774e401ccb873190502bb3c2a1482011fc01b5c2a1d420100a87520436a1d6015275234ff2aa1c3fb2e2013ba3763343f62711e91a9496f8c2c9a55d04d43f69d601dafec8a076bf2e281c87e64b041a50f804904f94fd (cond (Nat.blt j 8) 0x10970ba63f3b0011e07cdaa84c001760e53f05e53ea378443fb1d2010ee5fb12c11f053b27a12e6770641313782361180120b5634c7432190404bc1ed59700490fcdbfdae82fdcd82a5ab5c6f242f3bc1a00ac66d0f00e03ea00dba80043fb6a20125b802c5c916ecec82bd1f53a402a584c10f62293636642ee329ce81732a61b04029cc4c12be4bd0db852806e1728ec1b8ca75a059a8c9403e93fb42b7a667d6a35b50663ba0da975804ceda964905233a0db83280436240fd85a974a054a46f803f647c67e0b8b8c743a0428803b1d1414aab97e64b046e83edd2202640a9732804d0e9327410a07b190424100ffc2a5d4a014306645363ee47485a962a0599549d906814a6182a590a015f70ef0ad1b2078003a41b99c9b902916c9b3ad3f61670a563244ebd2d0a5702002590d414ff1e44465a3532ea586413616a592810853208057c90c9842c101a843bdb94300388fbd8ad2b4e981f8f948d83a11f4690cc8463122418b6a00ee6e4eca96190400e048fb58a52adaec1ece901f0e98f8d6a41959a4be18bc72340e61a2ca432190488480d9f43adb87b2a59241015e09cba96490616a58e81002e968cbc98a569cbd9ad41d4c37e0763a013800eca6105e6624f04ec1b50b5b8ca97a055432961b07990c8641155c436ea1601ba9c64b0616a50e81019c02f82ea50e01ca9e64b040 0x508176756193fc2fa37e011b002a614410624e36f768bf92adba4b2a876e4344a15273ee0a9532804698aa5a80025d48011192662ea1616b30d49d8428117616433d01e62348ed83002c45cdbd0cec067724257537423628800cf40250c88113f67f3ee36c0194a26e0fec6319049f9d910a91dd3f5e90298e6731cf905b85f54c5100a9644048f4b844e1aa82a50ca0116d56f5fb288c0eb8db83fb616010d843280763b25281008492cdb9ca456e402a589016e273d4234f66f86f43210a853080436a14e013ebdaec98a07fb1842410feda3804d98b88047e00a9654059851e5dd81f0a4ab6bffec6219056c1cd4fed1a13b81f1b801f548bfb1906410a122e2306736610f46391e61296ef6ed953c62b060ea58a81d8ec95a04036a0c810fed83804076e1632e82e46e76bd073010c1c6f32914c3edc9d2a91b9199449ad9aa05ad6a14a97e8ffc90da962804a882a58ca01dafec9a044a4246d1a8341c04fd3dc1c41c9ad4062c6242674ae6e4c973219044b96ac5f85f29f6d8e810f87328059dd3f401395096ff2858d7c9bac3ccb0fec97805cf81ec76235ff53f2264a92aa6bf56b569c64321906a3fb1a81ba9ec6b042c03ea1d6010feba88042b004213ff35b903b03fb262016f700eca95044e97a4fb803fb2d010feb988050cd2ec3e05e04bc39cfc8a0e62c36b56b32f20e5571)) (cond (Nat.blt j 10) 0x17267681351bc1633ef1dc80cbcfb4cc5cc00254c4c1f6432190403654d01ec7f64b0767b1d68101ba8f946840254c801329741a04ca504281370b74c61b04182b26f0db5328043b436a0ca0153ba61a0529aa2dd0e810da9438059e44dda951f18f42e9d0e01741a60b04056e43510186a6f41231241e02ff009732205bb4043506b7320682ef6e601f855ad0c9fd0980032990c100cb64304aaaa16d92c10ec6704a167c473104d5e53e3ef0e132d0974328043f03f4ca5842812f76e6012b43885ecdf8ca86dc685bcc07ba4ac6c19dfb41fd481cd01dccec032d88c123800ca62305891ea51bd2f1589e9dd91d88e84db5a0b11783772d02a57f76ae23b0770badaec95a04c241c10e109d842810db5308043694c2010854208054ee98a8153a972a0694ed8ac1359c94c11cd9b804a10744b373b378454e53d5ca41b1ce4727c77e0a836eb74c62b057e8d8c5b8f6df85dfd1948b4032984c118a001c52c1ce0dd4e5364f2726069736109e5ac12e9be1a2b75f877d46320cf4cc5b8856a60650097430050dd8428100182d36a6a33f832e72701a99af9cc9cd1ae9ab19f819c1a41acc94e9d09c025484416a172332c0085424040255084102a16dd2c10b1334635729466742a61b0598216e9d281436011b9399be97b0195dc50dd2914a841a667c0dcb1ca0da4cd7fb190a4155626c (cond (Nat.blt j 11) 0x152e1fc1b57fd5a27b66a83ed7e20670612a92ab5605e64ad4257e67e46ac83a942a047e01f83c43c93809c1a8c3d68f65ca81014b14a15fdecda94fa9efc191e2a62a85e3009874104365d0a0185d974a0401d908010e60d8532805a90a9d2940361d1017bba3d842a043b099c3a41d4581b913d4052452371627e060a15ddead9f4ac16ec1c8bf0b387ddef4f987c47506a03614c20127b4b16ee09ae8900182f071061d802a5d101a8ec64a053c03aa14e016be06f013f96d56409e0bd85207c5ed418a17617294b2d8ec65a059c83b60f65ca810018284fb4fa56e7a26745b24cd2752f30d974380441ed7b33bc1e77af141a5ff83b1fe12f8ee0bd8a1a07ad0b80074211049e519e8f61ca810bf0bd0bc0681336b74e801de13dcf249c4bbc365d06010074311057a0365cca01d9ec64a049bdfdd6a9ce1cc03650ca011fb85dc64a057f1aa02bf63ae528143a0af01ff13b94a9da1589dd8385fb52cc9ed481699fac2a82e4c9cdf42a4182f07d06346d6c2e9e2e765a982d50e51841c067c4a9ab92fdae92c4336b1e242d0ae07c00db852044882b0f882b8fe004e97fa4ec12871d6ac4bd6b84af009854104b99caddac6e44e00254c4411710783ef4274297222404ea2760bc5257630a53220a4078793ed4f5dc42d0de160b5502c01ada850f0b896851a0182a7e60fed98804187c 0x53f19bc2a4300b764005be1ce1ac91c428879d9886f0057957a57b5bb0ac5ab2f617f0b22f47dd781dcc5dfe53e99944d8506a1a906b1b206495fb59b429c99d7b418216f3438060b4c996d460076430042819803a5ce15a5d90bc47f729908641ca64109051b46e078c05760ae0a82f02f262d2ad13913a4f45282b8060adbac4f41a805755765740a72f117a5b60ad2ef698641c874898818e40fed65804c80599acdaf403190cc116f1f7674060a0badcf81a2a5ed92c11aada9ec4b044e0680196a17592c16e5133522015c15bcbec28403b2994173567d5af0a62e84524cba85cd6a5f9d5fca901f5189acdadf67ad928100d9746040365d10197ba64a07fad8c64100feb65059ecb81a9401d0c881732074a97b63b058e45f93db6a7992c123c1745405b77eb6bd4267fd57f7bd63f5755a51603e6062fd8bc3e86a98dce89fb5ec4b436d7e963a07a5bf12c12db8c3fa5d60197eb63a04056053f716801dc1c4ae40365d4810fed75804365d4a012b81615777b56375af7e36b556d24ff9fd460f91383be062dd89c02a591410f112f62e3796bc7a8fc43219075fad8e81eb6fc4b0400619d400c9647041a0ac9987250c86413210f40f3066014d14cd69deedab4fc9f9c1b0198ab95955d5ecc8852d06e97fc900b97450402a5d1416ad16a109a6a365d68117c160da9ec6b04052f)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5cca506c176800a941304ff0698da0b091b1accbc17f4fb1e9dab48f002f772ca643219047889c61ee992817a433d2627b000187d6ef41f94025d0c410649418e73691f20607bc43912a87a943a04fb0369d42010b2060d05759320a048b09b1cfcba0fd1aac5fa1ea5928133f0d874380406e8435060d9ae10cc369d4a012bf1792294607656a7327640a04c99042810da732805dd1cea5068100e975fae528107a016d56d818360ed66c6285f6060f1cb839ccc4cbc6e81e01e81e42c8e76c0c1968477072061b9fe819caf85c8389b801fdaa028d0cc01d0c4c1016cd6c57d03ac394cb40365d5016692dda55803654c20133d06477832d624060e1ca9788193c060c1c0af0e853080418235306ad0a06a30064103046f82f36bae56812b71281fa53a962a0528c1f8794cac446b37985ea94a04183f727729009842105200192b7ed344bb2a5d06410b0016a17acae829418a63340ba6ddbc032a5dc10bf3215e863e30193a064a1fa9f91ed1ec8182600a8654041d80361d5016a4063a46d0c9769fb1ac117400da754043521060e82a1be018285370087424042a57fc05b252132d5e2638060e83694ca0127317c53a961a042981c19986dc21d0420173b20d0ba643805da0bd4057d57c4e60795bd0b40ae2f67c180184be06857bc18236f55ad061e10e8182f4ec78e6419277fb7ef (cond (Nat.blt j 14) 0x4bd4bc8182b2bf33efeca969052dddb10a43b61d6010d875280763b2928175a432a05d880062f4db18c8032ea1416f46b0367063882a1d06013677b31665a6743962b04cbdfc0187e33f36200bd8ad0c889cc187b5ec061d5eb4cacc8418ef019a02fc3b190e0136c2f400fc64505bf1ac818e4fc64219054a818ed0fb4721ea2746fffc64109049d12d49fc006480196436c52efca961905ad9fe80066f8d88d81beddedced2a018a90c42b3141a2119ea5cac236666543431cdce0019bd3614216fa73a4a7062a00194c5c1006510304ac0025d4541067f4018c84417a4064bcec5c98197ccb4321907290c82411c56e663ea87b43b04cc56a0a0629cea2a16d0ec11e500da8520407f07e4279cba94190418a357a00ccd8887d418f137b064d4b30a061d8025cc4410d098ca9688406284e8a16e90e811bf134017fccc8de07c819a50669db94ee0a721615d9180361cca01061f8183037f0096520046f04c50ca17710e8185ba63a054b1ed51526410a04bf8600ca8cb018e8064b02e98420100a961704197f2cc6bd3b000a941104c6f82fa4370875208041827529410a054a584281fec41090548405ef322062ade7f341fad1a8186b6ed00984310418360763208048f1dc4627c0087436049e497ae4732633e136726187ba43a061ee98e816b2632a41b0402fb5df91fb0025cc8c1 0x14ea472060dc3983e43fc0064c9362d0fe061c806b23e63e80679802e1d0c11ab0603e15396802ea1c013a53af3ae0ea875804eb002e9d1c10773c032584c1061a1d99d90bf8df43c864babf2e281283fb69e010fea7580460a743080598c1826571065989060b12fc03bc3be3b8edfcb8a05cc81b21f7192810019b90ea514b69fb19281311b9cbdecc3fb69601759430a058f1ffc9c15a94f0294c82014b70019b43b637d62862c37e37f3d4a01a29009621705d6584281566064ecea4bf2e90c86412fc3a7062a11857976bb2e281063bc3b69d60100a7436069f7192814ad060c96840066b019a91eb1c186732700a8743042f4183a272ea58a412e42f732d53e4f0064ccbd00066a419a83ab2401d90d81063c5dcc19ac066f02ea1d601060d8032590c13230d743280429d0ca011e50b6ba7c64b051ac196d061b02060f8af56f56ec8c81a3b48bd8006684e88e90df81863062b51b018a300c764304e9c193f201f130e875280436dd4a015f543787ec64a052ebf2a4c641778060d88994a50c2810628dcf55a95c0da1ffc8c990e842c107846d27b6f60018eb37a37c064e21eea52810629818ae004321604192306898dadd650ca817727765a3774061f10d50cd0bc18306f4161201b0e9fe98c8641632a10b048dc4a4ed5fe35fb25281942ca1b04037237436e06490182d)) (cond (Nat.blt j 16) 0x41822062f9600da9550402a594010eda65804c801969181a64a96dc1b040369d841062c7b5ff1ac1103b5d4a0142301bed0c4193c06590bccda818a0632c10b04a062b5292a36d92813f1060bbb7f262810bd87db63a057cd0850900065ec18bd40025905010076434041a717775019715ee7f3066c4bb15b0187942007a2f03380659dfac30109d0a5ca92e41b42e00060855b8196f7f1519d8ff818b1065d59a8db0ff03b6a160143901c95f9caa80069a9ff95ac5ecec5f81ef95dd5d55cc18ec06599ea9dc1f9819a2333061c0ff17a4cfc0067fc18b500cb64704a063a802a5d4813347a772b7210721436d90e011774253ad76c065f8186c5e5066a039827ba57156f33b06588fe1f88cbc06ff2a466e52c065a46d6976d0e8147f00196d7a3006431504183013d169f6d9281064ac29d0420126d7b03a7003060b6976d9281064a0192024b8c19a0015a8a068fdec6a5b712c1065f9fc14f4193e7e02b906198f380067d1b90fd8fd06bc7f0ad84c0bcde062f50a0ed0ef4f98718197d14b1b02e0062d54f15a1bdc193d7af07641080598def83c4193ed96ec4b0697658e810018f907a4aa7eb0168c3060e19d40063fd94a87e9001a6b006532305cf569802590c0153f06389ce81836065b00067a869419733f12b61a653e85b643a0418e05317a4064c9ed0ef0183a0e976d8e81 (cond (Nat.blt j 17) 0x106bb0684bf03f4fc036a4ca0116d1243ed064872ea4c641064b1fb85f418aa4eb060c018f45770f7065c83d807a54704722c6b0196106ba4193933266e063dd7902901ab9060ad4c819f9061ad6e019b9060ec8068d8d2a743b96a641a0402a5854114be51d803190dc157716b00ca43304196d07a0096522054fddc05844dc599d90182043e1621651a21733e7001ab306194698193316912b011ac41a5064c96f41ab2061916c419b2060d0182407d32b7e82599c1a25eda961904cb02060e45995f05fc1d81a383a42fd3ae4333b476d011a421a3064c16ec1ab007b1c18ee46f4f31e7479174432001a6646877b19991fa418ed06be488419f5edfcbaa04491ef9fd9f9819207d1ddc94dfd0c036a5960172afeda94907b6bf26c13ae068ec183b3b0061cc19b121ac800698419b263f7e4063a02841af41fc063d01b9bbdee1ee9fc92d5b6068c8064a81881a2d7e87a40b36bf0d761080419b7062a46061d41871a9db64a04198f06723b7f606088fb4dbc18662b343800db7420419710a9430804197285ed74a047e05f419e55ee01d640068e90f01aed6380677b37eb063b41e9ec52b9ef5445fd598018795ae061ac1a330819e37ad5ee068a818a33c19b10eb5b001db819aa068e41aec6370667b27ea063b01e5ec12b5ef1341fd16b4186a068c8186e4f900c6435040190c441 0x17232c031904c1063b418e93a40e54f247c0ac012e4f201b6d064c8ded1dc19b406dd01934101a60064a1284712900a96340419ef4a806c8420669d2b52b1ba819f55b637e6b67ad0e300187006c807c42c9eb019f437d019881a37668666065f5ed47c19e85c419214f24ee4e285db64a043b614e01012cc90a96108041b66064acdd01b6d064b51c11ec40d1ad2a92cc2a590e013647aa013801aa94fa363065dc1a7e6625e2068dd2dcde94e9888015b9c0190c881470063a418bf00a8644076a3b1ac10019fa0698d2addd4193006906436b1e5060a019726960af06390e227061d002590441061e4a00dca9704183b6a50641181a2f372066ec19b3066bccccf87697b12c106280600da85004cc93d0246f53833946806294087a963a04182d17447b0128dfd18d42cc1a71063a819b4336067e0ef11b1fa0372a160101ed12851fd0686ec196806995c46a37f081a286330b1063a019b2067d9f918a5fa01960064b8ee4193a7fc06388fcdabc0067bdecd281b37e069911a4f2c0258c441061a1833ffec6439046e01965065b59a01923368066c419a920187753832a4ec12e46f063b4500ca64207298c86410938819353b4064a4fd0182716c473011e4fb4193a17d060885ad1c80062cc02a5900100a6435041875122064bc18f90019e64774750064313040298c441068e50f818a8))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x41a6a437068f9dac18be3b642b1b542c535066a03f4006be520c19e32367ef57056e34031d91c1064b8192a3e506bc94cc2e02ec3d4e98fcc18f42b7001af52d006ad01c03e01b6d06d95cc13bdcd01a67099a863e4475001b60063c98fc1a600638827bd43b001b3f063c58f81a3f06385fcdfd419310609d4a819a54b27fb7f14fc1bd1bf1e01e80f21e10da8528042c4e8dadd59763b25e814e8620013d41adcac1a622c1824527665225064a0192606490ad003b6a1013f11a352c87db64a040064e44f81a67009421305a9c0181aae066069dc306ceda88488481ca819290648c21d0c2011ff468164065f00069cc1a751019b5060bde888a01a637e1064d5581589906cf419ff0c19314a54a30eda83805ec429c0068fddb88e51e01837013ac1852a52c819e6081a7258193213706981d84182c066c8006c813a8f4ba4b14a84b24b306015cd93bc4224066e419b14bf73c4be009631705bed2e81a2609b3f03b3639004e03cd799b98006b941afd7b54e74a574025d84c17324eb7262c036a58c14b54ad4ae27efeda969044d0806ca418f77b9062f58d18a83bbfb659241068a81938061c803b6610100c940305b845c2a36d8e81282d02a0c8201066b92cdcca502c10136f506c998b418ec3a74f547f0af012f11e819b74a549bd0b06ddc19372870698d385bc01b720a85108043 (cond (Nat.blt j 20) 0x1014e55c7b63f1ac10661e70019e8067f90f5fac9c5fd43c4006cd0032a59c1615ec2067f10ec9bdfbd4f40532142a81b7f6e66a676e06aec196b3fe23e4af0019ba115dc65ad00ca4120419f900a410305a8c19b26ff001b2b52e5300618d306bd13e43ac2984b81b77063a4187d5f028192906abd9d9f069dc18f944fc09a819ff067dc1ba77666e2069f41ab7525601aec0609c600ca965056ac19e6067b803729141062fd6ca16ea4e81220063f88c24ca906c163a4fd068c41a2b2250e07a022072a228014ac1b26060f94a4e0e6144a4284c265067c9d841a7806bbd3d0187806aa9a6bd06ac819fa5204c18223eb06dc81924671069c8afc19a210182c5fd067a96c47f803298cc128ecc8982fc01904001014a01b23060ecb0e300a9643044941f48261067b9cf41a7406bad3c0187406a9966b906ab819f64fc3dff81aef0db732804f981b6d063fd9b01a6d5e6062fc193f52a132466141a671f60c8886b73c41b0598419e801fc81e87148f819eb73a069c4ca81b6b063f59a81a6b063b54a84c55ca17658e813af0148088c8916a298f106c11fd0018335e07fb0bb066c5fc42e819b7463fca96490419b85270143c50679418277fd23806995fc418e75704300818b73a20f962a068fc18ef07b128001b331019e42377f056f0609822734a9062c90bc1aa87fc07360e76966d66b 0x15e2063dd6c11e93c419a77b2069f58a01ae926a432a61b047c47d48801a2e27400ca947049d5dc10b801c032990412a100ca945047b41a2a00406dc4ecc00c1b731ee00206f9400c40027fc001afc431001ba6060e95b95c1100c641704395e9c18130086436041ab3064dd0071445e909ce06eec1bb96e07a82ea73c064fc50689d6d0406fe01af506bbd0e01f53a47a196c1a255ea00ca6120418019ee068b18bc029840c11f1069ac99c994006e855a5c34c385dd0902068916c43841b8b77b0c1bb67a56bd0b617b066c81f41ae02756f3779066b00061f55a81ba006d6cc2cd1764232856bc065e4197d0e077a0854108041bb47a306cb54c84910d4343306bc02d05e41e06f81ec1ae6067daea1d0a410159c1bb430d06cad4c138878538019f44355a127f06580df07bc8c89809840061e559818775dae0197506cedcd019790bc06ec5e801a41b2a52f121067dc48018b9060a819fdca9fc6b055b419feba9fc6b046e7b7eea2816f50ed8658041ae9290b12f40068a119cb5bb27b067e96955a419f87fb001b7644025d90c10a67617ad6af06ab00061c4182853e0b406fec1b4f0098641041801b215260f87752395632c19f42019f64291c1baa06ea1bbdabdddc1ae4065c0196c427a95b64b04fa52dc6d836a54a0100d8644052cc19e7428574089c819331e23e12330e77ae0e8)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x14f54f80e8069a93dea16d8ec11b62a5176468001ac1a418ea06e8daa41c2e7f15b052306ca02d81ab006ab81c3c06fe98f532a00e6115dc313a1b52a400cba87051985d000672a15250699949005b60629419802e1d5c13b8069e918edcf186c1064ac30f3a9dc64a046bd484006206994fa45b93fc00610628018da841bfe06dbc1bb3542060ec192e5e7063b12c419be59fa5fb58fdd941b2052e2e406ce8eed94fb2a106a98ed0b43f0be016c0f06db81bb2063841b7a6a81418281019f900a9625041b2600a921305ce019f101d06bf9f061f04e81978062f81b7731a948bd68036dd4201069c5067c07085d801b352436dd0e0100874340549caf6df29928106bb0ecc4c057e15a01f84f306be02981a7e27e73ba61a07b27d92c13aafca6109042cd6c10d005c1874068b019242644e20b24e143327a3a801459691ce01b2d67c069a418b506db99d01bf17e023c066ac1a2b0648c98c1ab906ac6176dd2814f7431069902c18844ac4a8006bcc187141218906fbc4bc196d12c35ec8e068ec19e36fe73606cacc2ad009743305ef41ab6065f1db41aa6068904aa50a842c1749632a0421d08201015f41b3b06dfc30679802a588c106bcc18b77262a8066fdeb0006bb0186a57b2d5f4d577068f01b39223066981bec06df4036ea14106fa59901a7b12706595ca9cb81afd06c8c44ee 0x41a3e06db0193c064f83b2a160106a8d4bc9ac006d9018bf0a50a30636e3064901c601a0066f9e9c1b7c21cdd2dc1a641585ee3fd22e2f55f032606cd989c2069e81976065c94c04814bd4e54fc7bcaf8aa06bd28400a20a00a447e6e20719c182a5e953c73a961a041b6006b994fcca41ac7b76bb25e81001f41fd7bd7c42811ec1c3c06c901afc06be11f14a819ea53b6ab6a92a4095b09b0c857ada956e8984980007e06cfc2817c1af818ff070ec1c6332b060a81ca1071fc1a75065c4196d187a88e18881967088d09fc79179179cc7b82c1a6f017b419765b35e65e3001f01b3d07e0797a0701aa76bc070e45e419b7301b0ca418282a40679c1a73065bc196b52606c841af906bd5aa1a981aa9069edb890b040eda52804500a7522056f405eb069e01bb947e1a55b4477ba873190419750f55e12ba001be7062dd7a489c1c78063e01c3c069e878c8c4496a5b6c6c11b45fafed961904193c069981a6412600b9103046dc9d5cca442c187dc63a056e000715e106e5e307244553e23e5bd081a7e069c1add4f16b16cc8c89ac8cc19bc677017881c01c81b72069e49c01a7b23e52d4fa56346d7fa066ed1bd9e09c4361d4201271272d8ec64a048b49c9ed91d00062a41b41bc1b66341a7806dbdab418ee984321904f980190c8c11f62bd068b16e0bb81afe5ef0c1a62064f8193a) (cond (Nat.blt j 24) 0x1202f9dc401c63a80060bd7a30050be0dc64380400c2f1d900082edd9400b7541af36a6366062c81ae32c306cdc2063998d01ae50f6063a818e406ae48991a800b962b081b36297d1406bc9bc4d9418bf5e153406f9c8955d479418ef002e018f40b725306bc5bc0fb8d9018be066bc84bc1c1b3b0d7816d84fc1be65eb069b4b841bafba8c65b0578078c4f400b6441aef181b751da88d8818ae06afc18b406fc9bd1bb819ad070d018e263006b843c818e6165a9db75a059e59f41ab413b06bf8197c064faa0ed8ac16ee06eac1af75e7539741a041e50d400b2063c42bc34b65bf341aeb67e068edba8cf95d91894b418ac06ac418e206af400b1065901b78069a9ba419a876d7b35e406ea8006dc42c01c202c1ae933c062b8196306ddc1bec6ee6e80669c6b6a36dd68106bf0567500da8730419e5065d41a6506381c988f9df01b3f060e01aea36dce8106ce0186542f07307ba8db74a045ad781ea16fc1ba50018e706db018ea0ab064f81b7206991ea41b7e6e33e1337062a418b1066881be706fb42a1d0a015f700a8744072dd08641335076066ed4a025bc5bb06e85ea96d459d6d88f80064e81b6e06980197e060c5eb41a7e06cb17c005f80a75f60a806606ea01ab106abc4072801a3f064d4193306db4187c4e9064ec1b29097856fc99c186e2292607fe068d48f1db0a9c00a3 0x400c206f9800c97fa00320c46d0032444ac00210846d0042c2c0014c065c0010b066bc00c18e50040e66fe00337100406be40141afc00706ce40)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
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
