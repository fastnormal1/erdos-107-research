import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,false),(1709,false)],[(3038,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42c42ea1ca01002cc2ea50a01003e81d950a01002bc2ea4ca01003d81d94ca010048c32d0ca01004842e90ca01003fc3650ca01003f42e50ca01003ec2e10ca01003e431d0ca01003dc2dd0ca01003d425d0ca01003cc21d0ca01003c42990ca01003bc2590ca01003b41d90ca01003ac2d50ca01003a42550ca010039c2150ca01003941d50ca01003c43b6c8601002c81d948601002fc2d0c8601002f4250c8601002ec210c8601002e41d0c8601002dc190c8601002d4150c8601002cc2d0c8201002c4210c8201002bc150c8201002f803b729010019c0372a4c1002e803b72101002d403b6e10100300dca8304029f00da98404021d00da98204018032a60010041402ea61010000000fc1000008f0402ea608101f00d98710407402e61c4101b00a98710400a200edc6404007c00fda6504007a00eda6504007800eda63040107003200089001cc00002bc100da96404007000da9610401402a6184100500a97610401050098765040000000f04000007c1009876304006700cba4504006200da63504006000da633040000002f0401d94d0101b00da625040300190c88100a0064320040200150c881006004321204010010c818100000027c1004320204028010840c100800421010401800c841410040032103040000007f0400c8404100000033c100000bf040000005f04000013c1 0x7b698c241002efb594c241002e7b590c241002dffb588241009982dfb6988241002d7b68c8241002c7b58c8241002bfb5904241008f02bfb6884241008eb65c84241008e3f9884241008d81fff5884241008d0297b5884241008c88d369884241008c3f9484241008bba9484241008b2a5484241008abd9484241008a3994842410089bd90842410089255084241008899508424100883f8c84241007fbb4c84241007f368c84241007eaa4c84241007e02de60c84241007dbd8c84241007d398c84241007cb58c84241007c3d4c84241007bb94c84241007b254c84241007a994c84241007b83fb72e01007a43fb6e201007a83b72e201004dc3fb6620100c1e60edc9880401391e10edb9880401370fcb9880401360fea988040084fc01331680fda9880400c4b00103fc00c49000c4dc0103e800c4e40084e8012a13f0eda9880401281290dba9880401b00fedc780401ab0fedb780401ac0edcb780401aa0edc8780401a50edb8780401a30fedb580401a40edcb5804017f0edb8580400f60f70ba985804017b0edb7580400f30ba97580401770fedb480401780edcb480401760edc8480401710edb8480400e80e90ba984804016d0edb7480400e50ba97480401690edb5480400e10ba95480400be0bf0ba98380400bd0ba97380401610edb8280400b80b90ba98280400b70ba9728040) (cond (Nat.blt j 3) 0x1853960b040231843960b040239832960b04037823d821960b040376721960b040374521960b040372421960b040370321960b040223849650a04036c219630a04036a219530a040368219430a0401fb849620a040364521760b040362421760b040360321760b04032433e217650a04033c217630a04033a217530a040338217430a040336321650b040334521630b040332421630b040330216430a04032e421530b04032c215430a0402b917dfeda7690402b732ddcba7690402e1fed97690402bfdcb97690402befed8769040322173feda659040323dcba6590402fe16ffeda6490402ffdcba6490402b4db87649040167fed65490402f6167feda6390402f7dcba6390402acdb87639040161feda53904013feda753904013bfed65390402ea13beda6539040273ed96539040137feda439040135eda7439040131fed64390402e0131eda6439040269ed964390402762779876439040129ed654390402b8129feda6290402b9dcba62904026edb87629040123feda5290402b00f8fda6529040239ed965290400fdeda74290400fbfeda3290400f9eda73290400e7db973290400f3fed63290402a20f3eda63290400efed6532904027e0effeda61904027c0edfeda60904027ddcba609040232db876090400e5fed65090402740e5eda65090401fded965090400bffed630904026e0bf 0x40471875964b04046f879654a0404b22fada6fe3b0402f7d64fe3b0402ffedaf63b0402f4da7f53b0402f9ed6f53b0402f9da7e63b0404a62f7da6e53b0402f3d64e53b0404a5cbad63b0402bfc97d63b0402bfb97d63b0402bbc95d63b0402bbb95d63b0402b9b94d63b040425b8da93a0402b5b9d653a0402bdb4ca93a0403eb84ba93a040429875963b040427874963b0402ef854963b0402fb849753a0402f9849653a0402b3d64e52b0402b3da7e32b0404602b1da6e32b0403e9d96e32b0402abd64e32b040279c97d62b040279b97d62b040275c95d62b040275b95d62b040273b93d62b0403bfb8da92a04026fb9da72a04026db9d652a04026bb9da42a040269b9da32a040267b9d632a04037f75ba92a0403bd875962b0403bb874962b0403b9873962b0402a1853962b0403b5874932b0402ab849752a0403b1879652a0402a7849652a040277859742a040275859732a0402a1849732a0403a7879632a04026f859632a04027b849632a0403a1879532a040277849532a0403b537d879432a0403b3265859432a0402a1829641a04026f849731a04023f859721a04026b849721a040371879621a040267849621a04036d879521a040263849521a040369879421a040367879321a0403a8921a60b0403a6721a60b0403a4521a60b0403a2421a60b0403a0321a60b040225)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4ccc9a42e5cca010702d5cc0358c8413b300d64250765f98ec1061b8d974a05298400ef4eec19460e56c1acaccf9c9fc74bf4bd4bb38f411dcb943905132236236e4e5d298ec12ed1d5973a62b0534803b93b70610fcb8480438160662ae3283e227a0fcb81805400b9744042e5d06010b97428051c88e2a5398ec10b9421806a538cac1312c6e34c8681076321806e1358ec184b973a040358c9c12f2332ea9732904cf612e98e81417320a04aec2e50420194a621a04037836c94a632a042ec03a43a2303f2e1e012714712ab44eb4997aa5d0e41a97e64b0528d1a403990d41b87d64b061ee992813702fc27222c97a632a042e5c8601012f3b7ea6281012e93bf2f6a6281013b72f6a5e81013af236a5e81013a6e36a5e8100e8ee32a5e81014e72ebf9ac101384df369ff9ac100deb69ff96c1014c0de369bf96c100dffb6bd96c1012df65ba96c100def69f996c1014b2e3b7168100d9ee5f696c10149f2eb596c100d8725f596c100d86e5f596c1012b6e36a5681012aedf6a5681012a61f6a568100cdf2769d68100cdee769d68100cfee32a568100cf6df2a568100cee1f2a5681011a61eea568100cf7b6bd92c1013b72eb592c100c9f25f592c100c9ee5f592c100c8f257592c100c8ee57592c1011bee36a5281011b6df6a528100bf6e769d28100c96df2a5281010ce1eea5281 0x10ee4003118cda50fc30ed0a50e35274330e100d64350405b243b0e542b0cb83280402a58cc143f47747900cb8740582819002e1cd8123f2351b516b00b7434050a8ba13e94b891623ac12494a653a0655298ec1432648e365798ec1016a56990e0cf8cf10c82f10d11c802a58dc15bb5b93ad37932717516900d963704a0612e6242f0380f4032e1d2016c58c32dd5201443f023fc107f8c002849ad6e7b64c824132e54589b6804314693f74253f3954a32b05388f32cd95e32b047f4984af404764613a43324282fe64af82e99060113f16b36f5af42d3330b146500a97250402a5d1413002a4c8416170c74218042a032e1c6010cb872804d23f23d0098751044d0fe8fa002a5d5410754218052d81c06a86a255298ac12ff42b231c7d954a047c123acd95e62b04abc8cc05643fa0a43fc00da32504f94dfce941b5058c8281974a21b0568cbbc2e1d06012f60cb8758061e995281128546321a041d50420100fc41ecfccfdcff41c5c2b52e92e10a14e12fb5d6cc657936d2e712937727d0ba6428041d4ee01dca9b65f8cac10874218053974a32b04042558fe803fa99413ed3eb07506b2bb4bb583d41eccf4fdcabc83f11c1a41c41cae365ca8109765b27003b65d0e41d97e64b049dff990c24100b3eb3e73e506f0fcb828043f2e0e011373b1b8d932a0403b64d413ab3ed2a5061) (cond (Nat.blt j 7) 0x45912f0ae81a03b85d64b050e52014d18bd3c120e807116c4ba4b81624284cca01e945564a00a02ba0cb842804e84ddc189e0a93ed0076320042e9cca0157d5ab282e9d52011ee369d28174a632a05d2994e81097421805ab8d654a041851d58007b08d8ea85b9299b33c566fe653090405286235a24ac1360742ac692b974c1f8e90ff95d0db151d8ca81754a63b042150860160cbcebca014917fd380298c86010b706013b4a94a71313f700a960304bd81a2e358ca8100ed6330403f98d4146b23d2e306b2a344e281d55ada3b136300d7640047a08c35d38cac147b0f00ba7428054e0d90e9832e4860138fb8d752a0434bb5d50e414cce404f84cea81d90860147b125180261d04106c47c572108e0c00654210421d50a0100e9cfd54accc405225ed34e802991d8480cd91e11f194945240af0b007657a5600f90fb0fa46a36036c12a1b03f697a654a05d0ad43d2750ba72180432e14a011fbb8da75a05d698ca8110021d5101568b87d65b04dfc0db875490401d50cc1087521804c9c05be46a0f446c4705fb57053a53853633a00d964504cdc1a42e98ca012701a0ed94309050bcbfc7c42e988601013c5294036e5c414640ee46646a3701c0261c8410b97208043a53c01e4025d094106100742020432e086013375ff26b2eb3e93bb0e30a7529016d50f83a1180d1825620a61bc (cond (Nat.blt j 8) 0x10754b64e2953a62b044ded3654e8101bc46a551cc868107201a90452d1b70f563b2ad06f6376395335c1d1d3ed52f07a0c1ac1890a4191207b4614cc00a962305380d8805a752b3eb07852d1b50b60b20fd46157f0d2105187209291bd3852bcce4b30d01699a854a86d03c98e0aa81b02d42c5b94e634636530501c5a52c0fc46057e4680b90a1376e14ca41400365d4c1b4d753a06e35d52810b975480401d4c8c1753a62b0432e106014664b84a6330537621a04c5d88281085310804057a67562c5204fe1a80e627e0600a90a56b90874208050ec2b01d1246e1758ec14b000d6325040576520113e86902942843b13f0c46427c0ac3765f996c10af4b9019b55d18c93f803b65d4179aa93dc6842881f83a42b908402a190c14243b64f807500d8640042e84e09ec036a108147c4a862054184035d5101400369d081380194c9c10065213044ed75329050e49c4287b65d4a410a4015a59913b45dc2d57ec9b4f0780740bf4ef2c214c8201db875390616e98e81087541804ff5054c828174a621a0421d04201001c16b53ac9a5542117f5e147d017c05e8f806905f01d4c820147bfe65329056fa12994e813fb014f18dd3805a82a070770a54685ee2600cb8548059c84891ccfb5e4e106a0660b13f55a737f5951d8868106d085410804f8fb5d042410ba74180406310a20714ba 0x197a653a040359494157e1327405fb6f612a5ff5a14d5fc8a459d79ed765d2816702fe0e0b8d975a065d698ec15f0258d8a1e163e12316e07532180472ff4e512d00875340421d4c60130789ca13f54954c5882c1973a21b0421cc4201017c5bb17a49575120cbd974a058bad365ce815b31300cb9748044e87f03e45917c95e12b88c372e5964166d52b87b963a065ce94ac108732180406e413556d1f756f5730770b40763c2bc8e45119bcbc402a594414e44a84362263f66681e552406bd97e52b04df405e656c56a1f40f50f113c4bc63242a5703f253e3fc0b62ac1ae4e03660ba0b40b801795b815a47cc4c55bc1cc2c01c8b0ab0f40f013b42956b413c403594d410fa06d1c2d44566e653209069d4c824166806e2e8017855ac1bd59d5947bc3c03b04dd2dc21d4ca0128fb14e06a35d798ec133f782b405be6b95621ec12a56806c0a906b102918e15903b43a44d12d18a801d50dc1532760b0450c2dc3bc05bb56153f1e90ea0e61314b15652bf0a76670ed3e75333391a3007d0a83f98c8241016e14f94f079839c38c4b92b8ff02a0f91990214c86012bb181f405b66b112253c53a1e40e50e112c4704ac3fa5605ae6f56686666642ba07c085420804895007f3401d509410af3bc0e71ee291ea12e9ce8185ba73a0432e10201501a80215008136e00854120551d88281)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5ba3b67d92c1f6431090460754318042150c60133a16e0b87528042e1486014a80019c1c550e582c1f65430906e3655281380481a4ac4a8c99dba40701a0ff2e325ca8100b872404a88ab803c19591bd2320c228a84fe4aac7ec0641a1bf09b89bd580030d0664970640671bb00dcb8204be1ad13f2e3690a8143d0e31614713f93ed56b19bfdbecddcdd44e47a48a8b8c1eca9c6a65d298ac10650ed9748046ad6c56cee3654a81ed9f65b0407c1817910e8cbae368ca8100362600dc64304025c4f601143d01362300dca7304045898036e9cc101073f00a96530403dac8039cf002a590c100d73a1ab00c73800a76330402dcdc2d4029cd4029d88c100a73413800973200a7603040211e001d2840192900152ac0113a000d484009488062f5fb5b55b323d16a4bd13e13a6331a54ab354bd3ed2a4bdcbac89c7916b55ed1a59accf52cc71919c5a65d698ac11150d97548042d508601126018ad6bc8e44e84d868494a55b14a74f72232f35a96674af87ba65a054a82e994a0146116346d43913a2e55753351644b71be4637350763208054c96c82d86fb5d78cac13bb3bd0cb8518042a616e992811380a4121754a32b0406236fe5a95a723113212e1794f96275ef5fb16f6c7b0a0d974280530f067842c6600cb421804e9cc953b4d972a0439882460063213050d54dd3e65e994a81 0x550e982c137953126e075b8c954a05290fb806b60ec6fb0e30b80ed0bb0e90a53296e14e70618c1b99c4eedeb7ca32a0579002e6104173f73d4e942167b58b76352d3ad0eb7218041c2a53d8ec1291fcb3236bf3e90ed875806dfb61281c84d63b06df2552813ab84da32a043210860163976d0b7542804984db000e00b86aa0e10b70b167130183706266540ebd24fb552ec1e4bf5ad5af4fc4f06787ca32a051da1f68ca81b5c874a043b61d2017612f7ed8f65b052a95f63b043614ca016be3644b6754963b042dd4c2010b8754804f94067067f0b507c0b60b20a60ad060b1707719d881b8bc9ac92c18e8e9072094fa5bc2c036e1cc12f90691f952d0ea1247390ec3e73d0353ae1768ca81063019b59f02c81e42a42cc28c2bc2a81829518dc03d94d4166207300b821205cf41a4bb5ab52acdfc03728cc1b5ca32a04036d49014f25b44e80d973280403725cc14b06ec50a9aa5fd8ec106b0e02e50d9532805cb8ef03b61520185d972a0441ec0f70bf0d9752806e325d6814bc5400750a41002e1d50132c3b2953a60b0538c0079078072442e14ca014b747d3d384ebc063c07607707060036e5cc143342f11bcc2e10860147c4b627f4840b87428052fceb4007207606c07b07c06906a06107342c6be42e50ce09cd00b872180402e1d10147e2393aa0ed9728052ee50e982c1) (cond (Nat.blt j 12) 0x11f31e5b8ca75a05de019d52588681549721a05a99288013c1384f7647bcf8c06f812f13e13b0b30f637a7660647ee364298d833a2b87d63b04ce068806f612712c13913813c0620f5062942fd3902c43d0de1d91fb087f04727f246c7300eb874805f46917318036e14c13e23ae1bc50037254410cccd70f7f653209043e0012d12a1361372f477776953b3c2f59f51f526a752d3a507c341ec01216f012676e12c1291331351360ab7e6b4c973a05946316d4b57eb4652f251d94187e0b84bd00b85340402e14c8100b9831042e0c86010b93218054c0025cc9c15330b535d847675182dcc82014acb4c873a0721f58ac13b87f21ae070191c8767c52237a87da52a0400fd12712912a749621a059bc02dd4d813b21aab4c953a051b5d25486816764fc37400a532506df694e81003b9c8c3cc3fc48048c743113b2b67b94332e000b874005cc8186b0a54aa2fc2b62fd0e01a40b7321804cb6df654e810b8410807fb654a410be4ea66e003b43e9edd0bc19c1e81942e1506017201a12f700385b903a03ec3a43803c83e82cccddbbc18714f507c5f30bc67f53f06b00f643504fa1881e981acf00db72404d00db84304ed0bbc7f3b63d92c10ab00654370403d9514107c15a955363b7da54a043008754104ee47b4284c529542881e52bd4d41f000f10ee00b874604cb5b95dec02dd5101 (cond (Nat.blt j 13) 0x4216a2c01761a91a317b1af1b0324b8da72a0568c1c88b4980aad78d6ed5cd4ddb8dad53c4bcc325d5201975d62b04bd568dbf65f694a813fa005c9f8c5c069069c5d86ac1b818cf8418273a54b506200a743105980181cb0800985310428c0214c98146042c060b8ac427fc4be6387382ec1f754076116c1a01a11a61a31a716d3bd0608c1a803725dc12a62a8298d9cd8ba8aa87d5136b2a767e167c75d63b04be6e31d5281005a05fc5e85f05cc68c5a56f4199b3b97ff37d00965300402a54c4172f63162d2e51f038a84a96e36952810d4c94b19e05851f0bd2e325d281005e85f45905f9fe9d0e982c15770605f120d883690860127d00a5427059cc4f1bfd5c51f43ae086014681290b9521806e3b6568195da32a04017513c13916f17256e6ee1322b120baae17192c12b67fd27e005d05c05b45ac4f45cd7306ac186c5ec3480f75ac4fe1001d508c15bf272753a60b04016716a16d7e556f2ac0c02e151412b17f8279004fc3f82e150a015bc4a0005b05905b44f4ea5da559d69d4853ed3c5995bc51a568d0ec3a2d725d2810fb7f00b947e0e4005904c84f04ec4d85adccc5a05a84fad329ce8134036a5c01062c818237fd36f1220ec47b47f66100cb844057e003718cc12c6b0d88029cc941732a60b0515393bf4791c322cb85c63b041a48bc1994a14b1299aa0016012a136 0x401d48481b4c972a04029d480116b73d00db424056910e9df03a0187c2401e47eb1eb1b61bb1e84153d3ecea0936f4277f3060fd484ab59ecb37e4650ae0638d1b53e418e50a31714240c2061ec88c2dc9b4f9839445315b7007a47a9791db84b12e001e81e95bf739790dc01b31e71e834183c4fe0ab063819803a83b6106013f300db840054ca982c10aeb4da53a050c801e31b61b77296f75ab417620a0439001ba1b81b11bd1a81be1e01e118b062ec2901e4dfc4f85bc2e1d4e013fc5f67e816f57210ee81b418700e40773b30ac0b97308041e9ce9882815b26f23f7520006cc6f06f42060c56ec70a0062d418735ff5b77611634ab0ff006a86846cc6b06ec6f06062d81fd1e05d458d6d93b030ea4a22b616a5f216b57856e1657605fe4aa3f597da32a0401a51aa1b91ba105852893a81f418b206190256a1605fc0ec16c0d0a001a91a41a617f1b91720c581284391da53a41f018b16b117a73d32d1280e842787da54a0401b31b017c1b17ef1b71a01ad3ed060cc63418730619c02dd0cc15b65e000ba74605ff4182366b4cd3832b53caddd942e54ca0146e43a060e8af401781af1ac17e1b30890618c1d81acfa4182f3ad0609d3a598dd8cbdc88818001781a21ae1ab7ba3ee326095905cc186c16b4e40ca98aecbcc01b11761aa1ad063a5ffd99dee4fb4bc4aacbc818392ba))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1062e0c5264f27f46e21690c97218053bd2d54475062ae1ee95281061810c6982c154a632a05d658ca811a1f2e5281105a87902550c6014fd4f137f0cb9528058f00787e07e888c8d08948d42062c437eb4e70628dbac52a44fb3ea62d5a7369663667761539007dc7fc8d07e48cdd222230062c13f1ae2e1f192c17e94f719a062961ee552811bb08a853813e0ec418bc008854fc01d50c4137867e00895b1f61f422e633623061bd37e5157cb9d64b0418a00c025d0c8166f1b63bb008887f47f08a088d8c0186c2833498c22ba33453c4261d0b599001fc22b2241f25c7c018391fb2222211f422a240194c8c12d7f8e7e05786687364e06a036306290cf8752c0cb9548055258ca810d9818c0cec32e50a010ab52b6390088901ef3eb33032785ba74a0401fd2230716344aa0b3007dc7d888c7e48887a8f1fd5f71dee589c186363f729009632004bfc8d14a8fd432e4ca016770079cc1ff1e91f6220624061802e9d4e0100a9757058f85f18e9c917cae329ca817b34750ba53280425d4ca010686a7471cb9d65b0432e5ca010067f00057f50040608800c1831002062f001e91ea1e37580619d7c425a75a317617962b635177523006e0795fc86f47887a47c47c97061994a1a8923a546c0b5063a91d15b1481c66a0ed821804036e09c12b251480dd05d10b18a1fe05cc67305e4630 0x10c187400dc6530402aa549d5ec1ce9bb9780193e01227f2742a60b40649548d0060fd68c7063a418bb4e76ad60c08cac18393c193d00a98a9c9e03d654e986c12256f346c0cafc014c84015b43ee00a9102a567f060a5d2e8ca81572062d08009fca80a88e2a34fd28183900b9755051f0ae402e5d081062c463232b90a20b75328059e81824cb7d65b055b432dc8601b7da32a0400a72732760e984b953a04192f6b5060ad1b8ab400a30a52764be0fc474002061844cc00c9e1dc000819bc009a88fc9989d8183f0a223d0a12752723733740685d6983b5cb0037290c12430629d2b52b9bac182bb8ca42a05266c375439008e08f89bc1fc9cc98c9c873145a352721d2594e8146c227437722069061d81828681e42fc4081adaf818a81f0002e550a010c023d23f5351b73b76bd009a81dc18f83a93ed4fc009848d898c9b09b48f4da8dace0e472357d11d258ca810097433050c19cd98c1956f55bcdfdddd9e4023a23e26923b23326a2663673682c385c815e9c376061f0aad288a37e5bc5e066277653c0657f4372062d0da5be8eb13996e825d486016af008e48f89a08bc1cc99c96819b3437630a05d0e582c10ea00743050401d08041770061dae329d281972a60b056e1fe11ec025c84816b73750088c8ac9808b41a48f08c08fc8b88948d97c120c8721804298c8201066d818ba) (cond (Nat.blt j 17) 0x5dd43dd0cc3fd885cbd89c6b818af12500b9c18b82f52fd0a92fe1290753207720ed9548045e0eacff002a5d4817322c02a5c9c16ed1019b9066bc018c80c16f4061f8182e5e8c75d62b059b468c5d90b468418af1200048c280bd4284bdc28cbe2e1318ec162b062b4e9ddb43bd0ad7e4181bc4187b66b5e500afc3fcbb018e42f61212f32f507f2e9064b0fd520075426059bcbd8025d48c1009752504029d494100a7521059b4eec192b0648d4d402a549416f47ba06299b88036e94c15e952d47407275ba32a041a9f8019a25fa6870e6074cb9da3b04dbc6f8c964ca982c1b75d63b04ed818fb3b874b921a0478b2e758ac1060b400712e55ea630009753104182d32153a621a0402bb063ec2065e4d6e3001bcb9018b2062b43c03c43b5b2e3063e9af818685b2248d58e21ee8ca811c3b61ca01061e14e8587d954a042c02985ac3a0029509413f400a952005ac402b5062b01a4af818a70ea2bd06754ad1ae018625ac22fb8ca32a04187300dba33054e1bd92bc193850025d0c4100b9756043856f9c0e20b46be6e2751fd600aa418900e42b8533535065bc196d065ad7a41817956f51061bd6ec3816cd4c4254c86012f90cb9418042e8c860184ba53a040294c9c10f06aa0802a62b30dfe5f9c6ad0658828137f00ac17e46b0df8010c4001419320a064c6982c15f80cb9318040 (cond (Nat.blt j 18) 0x1065fc32d48601b5da32a04032d3614d8897b802e5d5010690019341700f1366064bc5c8cf5132b33f0ef365760063a98d0adc2a818fc0ab19ae8d77c1c547a0cb9758057ec19bf098959a47a5ddc033a85cb94a044f51b5dac032f34192b16e3390ed362064c05b0d84c9c3acc33e73c063998c029e16e8ca812b20a5063dc87770c852180402e5d4010658438c9997bdde44c9ed419b153263b0d4e419bb066dc5cb7da4b04384033453e85c974a05dd1198016432b33a5ff66b2e477d0050097522042e5d4a011237ae002064ec033132613f2fb3350e10bf33618532c975a64b04025d514127c0097543041973577069e819ed5ed737063a5cb418b762d5716210b60b7064d41983951ec3b9ce44803f8008c817e003213270bb0a613a3310a83300ba066ed98c5065dd0ed1b03841aa173972906296e1f196c1065d17808f018e6941a60b05a855f44d836950a0146207826063276000bf4ca44d84dcc8cc802d8cb019b763f30025508c1009542504025d50010097542052a0025d09c172e4bc5b65b072c470008754604fc4321d5201062f12541960b047955957fd58cfc8186b064bd2a82a19f5694285bdc1935066e5524c86816d9b9c84cb93a0402eb0ab421345d4ec17f851019b60973218058d401d4c9c100bd42a8bfc18e812b0a80762fe6f97290628d7b49c19cc18c18b5 0x100309c3af0e500307f78643300306227f0033aa0775a80044130e00041b6716cc00d75aa00207406500f4163a15c1e0df093a87fe1a01419b2c8da75a04321502010c854180509899818b96e9004b4b3154c1d0de057fa17c6a284c973a042842479478264063a5b94012b58e84d24b3cdd8e89fe03b0025d048167f0a123d1e00f3062d5bac008dfddd0010a00a732704008df4186f0024039c0084919d401019300073725ff00812167c0080ff1a20a10071a133f3f20061a06a1006370795b801818cdbd1f0014d89a900141a230040689000c1a25002068a0036c0f836d064ec193617936474d99d9c18f163b0b22be0b10648c65087a337854ba32a072f69d681)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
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
