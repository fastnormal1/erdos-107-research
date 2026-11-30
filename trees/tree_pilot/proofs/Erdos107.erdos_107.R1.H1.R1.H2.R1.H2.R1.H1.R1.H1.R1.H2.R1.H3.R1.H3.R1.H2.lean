import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,true)],[(1129,false)],[(1178,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400a900db8740400a700db8720400a500db8700400a300cb8740400a100cb87204007f00cb87004007400db9640400ae00ea9600400ac00da9600400aa07000ba9640402c03e6194100900e98650401c03661941002a402e1d8410029c02a1d941002941b80261d94100406100b98450400c1880081a00081e8007e06700987630406c02ea55010018002e1d58101e00b87540407002e1d4810028c035d940100284031d9401001fc02dd9501001f402dd9481001ec029d9401001e4025d9401001dc021d9401001f0500ba94404009b001e4000023c100ba94204007600a97450401002e1d1810000002fc100b8744040000001f040261d1c10029803e591410029003a5914100288036591410028003259141001f8032590c1001f003259041001e802e59141001e1e00a9645040076009764704010021d91c100000003c100876450405402a5514101300a954004006b00965410402001d9518100600765440401001d950810000000bc10076536040060009643704006800edc2404000000df0402a509810190096427040500290c9410120094321040400210c94100e0074325040300190c94100a0064323040200190c8410060054325040100150c8c10000002bc1005432104000000cf04025905c1006009210504010014841410000001fc10042103040000005f04000013c1 0x4012f0ba86480402720edc5480401b50ba95480401290ba85480401b80b875480401600ba65480401fd0d765480401fb0c765480401f90b765480402620edc8380401ac0eb87380401aa0db87380401a80cb87380400f50ba87380400f30ba863804017b0ba95380400ef0ba85380400f20ba753804017c0b875380401240ba65380401e10b76538040104c402610dc10021bf0078c5b02ea50e01003802ea10e010038c2e9d0e01005b42e1d0e01003d42e990e01006c81d950e010059c3ae1ca010059432e1ca01002c82ea18a01003ac2e994a010031b10021b4006b44d82ea50a01002a82ea10a010038c2e990a01006801d950a01004d43ae1c601004cc32e1c601002942e9d4601002e42e994601005d82dd946010021b4005e848c2ea50601004842ea4c601004982e1cc601002b82e98c601005ac1d94c601003d42e90c601003dc2ea48601003f02e1c86010058c1d948601003b42e908601003d832e1c201003b42ea54201005883ac2ea50201003a42ea48201004dc1d948201004d41d944201005f803fb7101005f003fb7081005e803b72d81005e003b72d01005d803b72901005d003b72881005c403b2e941005bc0372e941005b803b72181005b003b72101005a803b72081001b0032e61010000000fc10aa00ba9840400c032e9c010019c29802ea5d01002ac03ae1d01) (cond (Nat.blt j 3) 0x13a4fa521090403a2da521090403a0f95210904037ee95210904037cd95210904037aa9521090403780b798521090403760b89652109040374da421090403721a5f9421090403701a3e94210904036e1a1d94210904036c17fc94210904036a2749842109040368273974210904036633f96421090403648642109040362954210904036033613d94321090403610fedcb804033f0fedca804033d0fedc8804033b0edca880403390edc9880403370fedc780403350edcb780403330edca780403310edc87804027b0feb8780402790fdb8780402770edb8780402750fcb8780402730ecb8780402710dcb8780403230edca680403210edc9680402ff0edc8680402fd0fedc580402fb0edcb580402f90edca580402f70edc9580402f50edc8580402f30edc75804023d0fb875804023b0eb87580402390db87580402370cb87580401a40ba87580402e70edc6580401079c026195c10022200098489c2ea59601005ec2ea19601009cc3b5d9601009c43b1d9601009bc371d9601009b43add9601009ac36dd9601009a432dd96010099c5c82e9d960100ac03fb7120100ab83b72d20100ab03b72920100aa83b725201007b03fae5201009883f6a5201009803b6a5201008f83f2a5201008f07943aea5201008e878c36ea5201007a03ae1d2010079832e1d201004cc2ea1d201009d83b719201 0x404aadcb43290404a82affe943290404a62aded943290404a42abdc943290404a2dc843290404a0db8432904047eda8432904047cdb7432904047ada743290404783add9743290404763f29874329040474ed64329040472dc64329040470eb6432904046edb6432904046cda6432904046a46df96432904046846be964329040466469d964329040464467c96432904046237198643290404603f3876432904043efe5432904043ced5432904043afc54329040438dc54329040436f954329040434e954329040432d954329040430c95432904042e177985432904042c177975432904042a176965432904033798653190401b6fedba090402acfed9409040229fe94309040227dc9430904032d986520904037898742090403fdd96420904032798642090403f61fdd9432090403239864109040321986310904013c96531090401f5f9431090401f3d9431090403ed96431090403f2fed21090403f0fdc21090403eefda21090403eceda21090403ea3eccba21090403e8fe921090403e6fd921090403e4ed921090403e2dc921090403e0fa921090403beea921090403bcda921090403baca921090403b832a98721090403b6dc621090403b4da621090403b21e3d9621090403b02b598621090403aefe521090403acfd521090403aaed521090403a8fc521090403a6dc52109040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014ea1d6486c1013ae196486c100c99952486c1014d21ce486c10139618e486c100bfdd4e486c100bf994e486c10139210e486c10138dd0e486c1016bd90e486c10149a1e54868100ebd0e548681009c5960c8681016ba486e82c1016890caa42c1016a9886a42c1016a1486a42c101699086a42c101690edd086542c1012b5d0e482c1015e590e482c100b81946482c1015d5906482c100dd20c6482c100dd18c6482c100dcd0c6482c1015d0e9d086482c1015c8e95086442c10138a1e54828100dad0e548281015b086150281015a885d90281015a085d50281015a3fb2e964100adb729d9241013ad2d3e61d9241013a52cba61d92410139d2c3661d9241013952bb261d9241012b3261d5241009ebb6595241010efe6195241010e766195241010df2619524100adbfb6e8a41012dd283661d8a41009bbb6594a41011f3661d0a4101487fa590a41013ff72590a41010a7e6190a410109fa6190a410109766190a410108f26190a41012951ba61d90a41011b261d50a41008ebe5950a41008e3a5950a41008db65950a41008d325950a4100fd661950a4100c83fb64ca4100bfbf6a4ca4100bf3b6a4ca4100beb72a4ca4100b8bfa58ca4100b83f658ca4100afbb658ca4100af37258ca410119d0c261d8ca41010ba61d4ca41007f3a594ca41007eb6594ca4100eee6194ca41 0x101aeedb6a528101ae5db6a528101adf176a528101ad6d76a528101acd976a5281011929db252c10198a61f152c101ab6e32a528101aaedf2a528101aa6db2a528101a9e1b2a528101a96d72a528101a8dd72a528101a85972a5281019fd8a21aea5281019f5899daea5281019ed89216ea5281019e5889d6ea5281019dd88196ea5281015d1d6ea1281019cd8f61daa52c1019c61d6a52c1019be196a52c1018dd8821da552c1017d1daea4e81017ca16ea4e81017c1d6ea4e81017b9d2ea4e81017b192ea4e81017a952ea4e81018a61daa4ec10189d7c21da54ec1019d6593b4ac1012b2a4fb4ac1019b91d650fb4ac1019b350fa4ac1019b659370ac1019a290f64ac10199a10f64ac10199190f64ac1011a258f54ac10198290f24ac1018f990f24ac1018f150f24ac1018e990ee8ac1016aa1aea4a81016a1daea4a810169a16ea4a8101691d6ea4a810168a12ea4a8101681d2ea4a81015f992ea4a81015f152ea4a81015e9ceea4a81015e18eea4a81015d94eea4a81015d18890eea4a81016ce1daa4ac1017fa10ea4ac1017f1d0ea4ac1017e990ea4ac1017e150ea4ac1017d990e94ac1015c21d254ac10148619254ac1015b21ce54ac1013f618e54ac1017b17bd90e54ac1017a90e194a81017a10e190a81016a17990dd94a8100faa58f486c100fa650f486c100f9e50f086c1) (cond (Nat.blt j 7) 0x1014e43fb6a2010feda78052e9b755dc3f29d6010fca74804dc17d8f76b00d965504e8d34a536350ad4ba43c41d90c201702dd086013ed2f1b7c864a042e190e0100ca86706e3f29a810fca878053fb6a1d5241075420804bd97c36550c241ed54309055ef2a7b56c1012a03fb65a01cb7d96b04cd1bf568e9d7652c10b7543804eb804a57383714733315e56380fed98804b00ca64507729082412a0076420804052d00ca765049dc1cdcc8dad1b56fc518047e63f0feca68043fb29e0127407072f36846a5bc07642180772990a4101edbb2ff6ac1014dbaffb6a81014db6ffb6a8101ec32ffb6a81014c3aff72a8101eb76fb726810199fb7ea6281019976faa62810198f2faa6281019872f6a628101aa7b7ea5e8101a9f2f6a5e8101baf2f6e1e81013b369fe5ac101c86a1fe5ac101be3b7ea5a8101bdbafea5a810139369fa5ac101be761fa5ac101dc6e3b71a8101bbb23aa5a8101bb2e3aa5a81012eb29f65ac101bbf21f65ac101bb6a1f65ac101b93236a5a8101b8ae36a5a8101b831f6a5a8101afadf6a5a8101af1b8e1f6a5a8101b86a1f25ac101ae2e32a5a8101adadf2a5a8101ad1aee1f2a5a81012d3aebf56c101cc32ebb56c101cbea7b71681019ca1aea568101b9f23aa528101b96e3aa5281011da9db652c1019d261f552c101aff1f6a528101af71b6a5281 (cond (Nat.blt j 8) 0x769ba52c1b7da86a06df6996811f6653a92b042e194e01003b418e192a4ac13b25e50079d5ec186b43542f2ab53b63000d9525041801e52cb8d95b06df6a16810b8543805e014f1b841d4c86014bf07911b0cbec9075430805b9d198f90d01af92f4025084410e20760aa0a707643180721b652c127a4c32194e0110e958a19ed50e482c1009f4af7b6a54a410743108058f94c6482c1015a43b4183f290ec2e19520162726223e865a92b049ac3f2d0e010fcb63805b832f6952813d3a15864a52b041ec9cc9a53aedf699281da6e95b0402e2524eda9509057e004a80622a82ee0753108040060b0b893f01801d508601854a92b0405390bd07ccb7d94b05de5ddd7f43f2d9601429cb6d94b041ec65c6a0c60029d51413e9083a40b5da74a0530cb54380400c2d90860133a48fa8f91794f013ad3959a76a3a52c1019d5db11dd126b2b50b751080405f03fd36717d1b1342dd90a010b76318053a5f0d1ccd2792b70543108040874a92b048998b804eb4ed6b02cd30ddca00eda9504de9e84d06739d8d8857a4f3f63703740b54308041a02dd5b36a3a5ac1cbda75a072f6a1e811721740b76438057e0a95d4ea4ac1eda92090404e24e46a70fecb4804db43fb2de010fecb5804a24815b0bb68dbd4e57c32d7652c136200b5436042d4c860101dc91a4dadccafed9a04bb03982dd88601 0x10b4da9fe5b04dc95d805e37680a9385d41c49ac50ac5bd5b3565738642a041ec02dcc90107c07d1ca27597a52c10099c994a17106d0864218042fbb6990a41078654a92b055803e82e4ce8e9832d94e010b73108072ffb5a81b7d653a07b5950a41018dd6e17c05d03b06061b4036594c14a55a74650ec0fed978044d51c8ed9bd84f87c8fd04986fb2e3b5ac10fa00ed655043ed2b018dbe08e0ff82c805b35eb16f12d79185c00feda4043fb692010feda58043fb69a010f80f71e91a96786270fea878051b102418a953057832413672a12a0ac143f81db6a190a412ef6b662e14cacfedd801d8c42016f04e2431520b04047c2f23326770095213041d50c60173b4b2ea86529041e001a066f4646e44341e05be45cd54829d364ac11818ad4772ed27557d672301903cea1b656c17efcb7d64b041d124ad2270ba54380428295364ac101bbd5f85e99a50f801d90d813e98f64ac172700a9325056d486bf0ed0b7a64d92b06a1b652c10f61236a45fc28b852f48c402a5494107666b4a65766ad6f0a65d94b0405765785b00f2426cb8d94b072e365ac11320fedb78043fb6d6015783e80740fcb748058803f2dd60142a1f22241f6228076321805551c813acf6b30e16476e76b506a4770610b84218043e198c82b2da8e95b07b6a14a41eda8429054b50e1486816a8007bc7ac7539075)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x12ec1b6064a54903cd99803b6a4c117a46b44a12c63316f5e5245fc01d90d011bf0fc0f42f2863a92b0596b61ba52c1b7d865a072f619681681a032d4ca01537642a0402e72bd1766ea002947b05c53a83a58f07905950e8b98af002d951816b37706e816717c536421a041864cbfed7a044e9fa032d4c6013069ad75d0e815add74e92b04007e1e516a6390e14069418f87774c3898d51dc021908c107647057016e0fc0087427072df69ac15b8647062c4b812803a869c398ae9db9a00b752604ed52cc02d4c9015aab5d643a05906100cb864041d32ffa62810655a30019384ac0751bc0b96ad0e70cb8658043a32ffb62815ac166ed8642904eacfc41f82d4c42013a6b5d863a040176063a539018f8063d9df1da9c8c01d50d8152b2276f813a0fe4b31ad0eb0e23670bd0f20b76f652501889d981b46d02c03fb6da0162306184a848847dca8c02190d0108643180402190c81135007643204218c86014ac47a0a91797667236740cb84380432dd0e015a2758643a0432dc86010cb753805576f73db7d654a043c5915e288b64d92b055c4600d954005b9c3fb552010e25a93a101cd96061155db6a794ac1543921b05b8c2fcdf9689698db64d52b0460c073249dfcbe0bd0cb032d90e01738421a06df695281cbfda6a0432dcc601b7d643a07593a4ac1d64e52b054fb6bfa56814e76b8 0x46b8186d01ea15fc3990a46b9ec9cdd6b56cdeb87e003b619411f2ffa5a81081823556fc006799ad96a97a0d91200cb654058dd8f4790fdc1ac6d06ef6bfa5a813680fda8780406b85a65ac7a71f17a15780bfb7da84a05084699ea9cbdef819e16b156548f5e3358cd8e58bcfbc2f4036e10413bc00ed845043a9d610868137e0ec2edd750ec1b73d92b06df550e813371741770c73218046c214ea4ac1c7d853a07553a4ac100ed8550404234350cb751804494cc0006085e882d019bd1a3ed653290468418353e462c1e6176015d418e357722357b776066cd4a4fc48e5aa5026507d0a02631765357b477a00e9545072e3a56c12419b75b17a417822252fd86e95b041831b7d864a072f6192810a93f21766261e000da925050a45c97d432d0c6010f7863a21b06d3618e81015ac9b55c4623b52d76c1b60669d9dc58451e0cbd875a072f6a16810b54218046c93805e4056726956d0cb8648048d819a267200b8644044a9d986c099559d5b419a31a017fb5d864a06d76a1281b5d874a07b618ca415330b8631804a1ef079117b97a85b54d92b04607b171b75d84b04006080fe46b44fd0dc05ea5f05e6b74d92b04e97613a4ac1537421a06d7610e815400cb76480402dd91011a2177002c47e03d03d59a19b019418c1934572064c032b0cbda95a045b807e966466a0f20af1f6061) (cond (Nat.blt j 12) 0x55d14c08ec8d76dba52c123366312501fcdcb819f35ee65691ef4ec0f88ae07815b023b43e61f31ec01ef191be6848d69c07f15c19387bb3ae0c764380421231203bb13f3872372b501e881936edb8649053131066f95cc4cdbe48a4ebc07ed7a9061b019bf4dca9cd019fa06280186e06094ca888cac85b0800db86507b6e18e41406cfb6d90a4100864300403a5954173d13712962513adb8e54b05fd44fd7e80067cc187972d7fe3231fc2ab0619d8a5fd838001950d8100765300448c19f37252711e44631be1a8c7da86a05fc46c988007e221ccdbfdc8dca41a275f35f15eb4676f71c298aed5cc7b1fc0036551411be141a2e6286265fe7fb1ef7f3241e56803f6dd201c7d864a04ed031d086011be42101ef5be97b1cb979b6e3a5ac10a02b500edba505f948bcb901a206f05ec72273c1ba1cdf03f6dd601db7e96b042b07e81834c5da74a048b4315086010c54308047e92bcff48bc05be5e47bf2291b70c75438047bb1f6a168101bb5c85bbdbe43fb6d20117b0ec17a13700fecb0049f429819f55bb5b96e52672b957b065064ac036e18412ea2e01772675607f17b37625aa0f1303fb61e0100da870061d7652c1875a93b047986b045f236e721f550e816610751eecbfed5a04a60863c0168c9d50b46c9ed818297bc5e51bd6e1f69928112a3fe0cb6548059947ff6d94ca41 (cond (Nat.blt j 13) 0x100c75340440c8c807a12819a106090fdc1acddc8fdfb4187c6d43fd2cc6a1062e4c95dbc6e4517d17f3fb2750a71bfc7da65a046e5be0ac89c53c94fb1f594e810c7310804077d18197d06080fcc19cdcd740fe4721e95edfae190a415aec7db86a0459c5936ffa62810cb65180464e76f10122cfd03fad960100edb67041825457e81a2177e48be8193129db1dd9ec0ca07dd780af053ec2e73fe201808d05916a05817e036ee2a84f0534062a07849dd3a81b4d3fa0c53108048993b40768764063e489c899b8019aa3ee1a27e2172c5d643a057acc01d99da01821305357d819fd1f32b8068ad898c90bd8192d19eb0187d7f52a22695663f212c13c7e0272eda8649049ccad5fa04bc18f65ef6bd284cb175d0e810018e87637657fe2403fb6c01257c819f91ef2b42f23205b8064a403f72d810772fd77525db5e9cf8caf8fd572eb1f322a73126d6e31220643f11210b86528071f619681c5d863a05ca031d486010c5321805180484598006081fb018e073b76f7f673d76777106f06600edb970403b6e1c12f35e9067c1d061f4029d91c144f80834bd8794790aa87069d8885cc9cb9ca09919e9ae81a3e067b4a0f90fe0f00c7641805dae10e81063647a03f6dce010f573b642a071f618e810a401cd019e973e7682cee83f6d9601186f8a8c19f65f12ef73710ab88d09b42dd0c201 0x14f407367e00d654504019509c17a46e67ee0a20608064602ba0eb27e0d85438072e3596c14ba12d062fc4b1ce148681c7d543a04194012c1bf16b06dc5d843a045a499c485e060a8015afdf9c1e41c81ed36a13a306af5eb5ed5fe401d50c816720087545071761d2811350bf2b94bc0018743c1ab97a94f9061a81d41b81d98fc1a6633f4dec5eec1aa3063d418ae062b018a832c3b10cb7548049f418a16aeda6f95b0454e14e94b1c7da64a072f6992810b312c4b31b24fb437521a05dd0006f06824ce5ed418a63ab5ff4650feb64805f063b93c89dc187b6aa062d59f0187706ad18a8186306f638068fdef01c1ea8183b72c2e61b9159a0187123527b865a93b0449019342781fe0c431080549b13618e810018ea4ee06284e989cc18777281b52e2063f01ab82720c74318041930c7d654a043ec006198183c067060068631068e1ed41a4cc457a37ad241a73063e418e706280187e0a107a26b1a52fe3a300eb863050808b418a51a727b00ed8670468878869427231af1b0061c89b86f14b5cc400618ddf97d10f003f6e941064b929528c2946cb1f6d52811b44aa0edc7d643a046d46d9bcf6ffa568167c061b49a46dd4a1cb00063f9de418bd7cca587a54213d03819a506281fc418283fb06f37b13714c8c989dbdda5bec32e10a011b9231db8e94b0493f717f1b623d0e8))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x13326ab2e0063e803fb6d0106ca8bd4e9071b8258c849c1a2413277e06b908ad0c0b903619520107613c0019347f87fa06090183e101ae20d18163ba3b600c5434044a4186f0bc47d67b2210018b9064c8193c009543204f3a300feba50419b900fecb605fd418391b132a66977733100fea9505a897e819790f71c7ac9fcad0ad8506494186c57447e4b211b995f0d3253bfa4c4241d86e93b056e05fc0065d0ae0de4d84ae47a56e499829d5bc2c8020df0c959f9dc9991fc1fd0021d51c12fb5656ad46f36a1644734a52b20019717702b518de8ca9988193247400fedb605fdc19f7063c81863061e95a458558d1b4588ad51c528d6d4bac3f4ba01eb1f6d968107800fdb6507f5950a4101fa4182d06289fec2b4298ddc2b82bd9dc1a7e06706bcdaf5aedad418b63b532065bcc419dacc955c43150c6012f90f4c5d864a056b45f45cc5d0d889c84ec183d01606ac81aae6f006406bb9ef9f99fc0182a42cc7da95a04e843c83d4183b629010064881882a0285446a0780796a46ee3726b6062c5ac0bec1aec7bc6b8061f42a59c81a797e47ee17a33f1e94ea0ea1d3e8472e23d0b843180519f2e3592c14e6137060e04b40065c0295f6ad7eb4519c1d5a941ae97b935f84187a07e0a666f069d8dbdad5acc18ae2f8063fc5dccf079939c39f1f6d9281dbfe96a05cd59af1f6a1281 0x473f00637ac062068bc86e44019763e2060d8187a0087641052d47e4196a06388cfc3bccd87f418b63a36bd2200f80f00018f5065e01834067dc1b01801a2d19b881ae92bf7c53ee0616e022b40f80183e10e904a0db87ccebc24b81642f00f433e4e21350018316bf06b981ad836d13e12734ad4b8cf3bf060f4187723b241aa60fed658043a4ee87d4cf03d44cc3cc7c00063d018f2060bc1a5c067d003fb2d013ea75af01ae3060c1c068a72ffb66816bd2b906b90b066f9e94898fac9065b418c2c4eed4060e4187306cddc85be44f81827063f36a3e5ac1ea8f96b052c4af878c780ea04e08d48c8032dd50100db752054c43fb5d6010d74218046f75faa12811f153e5380730eb0037cecc19ea4c1827061ac1b2d6e56e35757fd06bb01aea063b89c98e48a418f41fe2b26f32f93f53f32f8076731134074754a92b054c0cf8cb4006399d3b140a060941829060bc18b6301b3506ccdcbdcb41af5064881920063e9095a9c784ce9e9cd84bf81af949acceb58ec1aba130068b44ec800dcb8104abc3ecbd4b9dbd95b16b15f1ab15c818f1fea95290419e4066bbb6194a41066ec192d009510104bc3b6a44241275079863a91b041e400638563aa060a05728063e4ff88b120a0065e018e56bc0818ef2eb2395a87ae0018be06084406cb5c9418f267f0609dc9c18f83fd54ea41aed) (cond (Nat.blt j 17) 0x4bb0bb400679419e6066c018740628018760ae07b0aa4220722fa070066d8406cf802a54d412fc06d840255088107e5245345bc5b4065c4196f32433c4743a936d7226f03fc17a3e216b3ef57c0b5065ddb703d40064d0187106d06f5a5068882acffc1f81e0187d062dc1964701a7d063a49e15e5730032e150137957c18dc05e13d92c09e879c8b9bd06f41fc4d55d9fa3176d0e8100cb844076d3a4ac10cb4218040064f961832e14a01060c81a76063e53b018e20a4071061d8186406180183a0c76428043c83cc3ef1f6e16814e812c758642a040064a4192b066dc1866064e4c066b13b81a2b441a740fec87804196c063067d8bac1fc1ec3a41c81b0186b061c41ab44e94fb4eb00865410432150e010ab008543204214c8601c8ea95a07236d968126506e25595bb5edc3a4a801a671771b4101839060b419b527eda6f94b046bf236996810eb2f900183c0870658c1a6868186833c2711b02740a756a1ad001920657181a67262563063a92f419620750710bf3e90620619c1b6b76776373b060e41938064d032e152010ae3e416243cdb8f95b0558c1f31f6e12810ad00edb65055ccc842e80063ed2501c01b02e9d067ec1901838060f01862068c5529b981aed13b2f8081b66762736060d01935064bc4bc2a8ecd5c82ac8f44f94f8008be440018f7060d12067941b818419f9 (cond (Nat.blt j 18) 0x7aa7f56c12ffcbfea6a040068b699314ac153a00cb865051872a7f56c1b64c52b06e3b29a810eb64380418f7ebfca6a040068cc1b2b066981962067f41b89ac1bab0ed06ebc19be00dc76505389828b7be06db54c018ea547ac18f877606a066dc1bc1bf476406ed95c8198da41b1c0619073aa3383370dcf18c803f72541060b5a4f9061063cc54735313c006ea1b7418f212e325528152ffdc952904c470001ae9063dc1dd19c006706e901ba8066dd2f1258181ea9e9976771fe5ac1063b51b4952b4e7063d41d51940064e4197d068a0194d1e3063c1db9000d965104037195c106f901ba056806e916f0183a7c19e12ae1314ac1b8c654a05498186e069a402594841fdc65290772a54a413418b9465ca864290418e423ab84ed2b04cb8ed94a05ff1df9888de00065c81970696cc1831feda959046dc18e4b84d52b05d84036a554100da953041b7353b06adc32e18e0152834190a202a3aa548241a95ed2b07fb654a410b27f3062e43b8ed96a04db9dd00066fc19f506bb4d065e9206eddc9c1b790af62d1cbef23b65a812f95f400e062f419fd068e99c58b7fb548241060f92c88012dd1cc3210c6010c864380589c0062e019f8428676fda9529076a7e96c184ba52a0589418350019b4067a81ae206d88025d5041065b8606eadbec1b6d5290a35bf0086431057db6a54824133f 0x1da8f95b04077b4210ec86580403b219017a50ec6438041a7a64ca92a04d9018b7002fc1bfc070817901a31068bd2f14d01c600aa54b10ff1291dd19d9dc8193c0b83bb0ae7e4062d9ae0ce02ec5068f6a1b252c13a7064e42854f56a51c83b218e011c00bc06fe41bfd4220a7068b818237ff679067f8ae01b6d0b5063d42af2fb6628106b8f6a194a41ca8652904193407c53a538064f91b772194a41ecfda8a043b2192010019a9067b42d41bf206fd81a2552a07d233065801a42801c81cc57f87f46720700ae063b82901abd0a5db86529043fae12010c86548052e42901d41ad4bc0069802c56901bee130060896d81a684733ee32832706998ca83ae10e0157352d4f930192d41cf6e3b25a81081f81f41fc187006ee59d800ae00ca95305bc9ab828418ba062d11e99ec9fd5b0529c0065fc19e3069b82ac1be806fb019fb520073229064d9f0760680690755b04a8070b019fd0672ed0c8421804a9c032191011f6701a99981abd06ac418b6062e8e20ea4192a081f418b0500665068ff19354ac11edf190e81b8eda6a06dfb69a810eb73280419f963c002881a3906a064c44a64d52b04c9b2fb69a81327001fc1a81cc18a600ed955076a7f56c106f58007c06ee5684ee41a3306ff41ba606c9578d98ff6990a4106f06288183ca64ed2b045064a419274d3fd49592e94a81))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1063e13b05f6d7298e813e98f486c10b200e00eca8404c071ebfdc8a0772190a41001be5068997067f5fcf72a10a416fa4a2066c81b20a75c94b04012d06f069cd3c983c1ae61e7065a9f909d9689f8819aa4bc7bc7e006b901cba063f8192441aa90fd0f8ed02f8a8d89803ae1901682dd486013018521818f8063ebaff66281caed98a043fadd601b7eca6a0407bd26f0ba06af50420c75d92b041971fb69a8100eca64043fb1d601ecaf98b0401200660a14cfe800ff7b62680b35747b4065f12b90f1385eb9ec81ab6061e81872061d90fce8c1a67063c018f6a64c92b059ed0c0037299013a406ec89cf2a3656c10eca8780495edf2a1a81092b81801ecd3f4001ab0ecafd9b0418e5c64d92b04fc574800f67ad23f56b4a54334b84bb7a506ab58068f15d4b00fed9304206ab90d4de48063b0fbd9c909cdf09ac3076392a400f4581a3a7ab23d5692528d5cd0c52e5e8c1aab0c18eb0638d9c5099094fb8dec9a97b7b6be62c1241d000f27b700da933041c727e606bd7fb6a4a4100da92307fb64824172b3b86e1069b17c4edcffb2fb6a2816e40d0f97e004b15b77a347b56b42977f07091ffd1d920ecb758051fd7910f8cf08ecfd98a04306a8cfedeb418e106780fe8ecdb85443bfda920905c98077f425069fc1863060ecdb01a30062fc18b524fe8f8880eda86807b3f69a81 0x1068cbeda7a0419e9141aa6069b5db290a8175ca83a072bb65281282e801a6635073a71d7652c1c76d94b041c6e069fbb3f69e815380fec65806d7190e81b5ca83a071bb65281a83d92b042c4017d066f818a263e068802dcedbb6be52c1068dc037290c1668b5ca43a040372a441073bbfb6a42417a5001b3b067a85dc1cf46564707f8067d0187c865c94b041a2d6795732bf525066fc19bb066dc1cef06cf6197652c1071ecb061c92b9a804068e0bac4c0036a10c1448271fb61a8106c07257a572302a41e8017275c843a04037210c1dc8f94b04032dd481ed8f94b041d2dfb61a81141955cc016b7ec067a0187066e7e866606bcd09036d94e01a65c94b0519819fcca8d94b041bc19e900dcb67072f6a1a81c65d94b041cf6a3e52c10ec6538043901f93dc0162066d41939064ec193562163357f5750ed6538041a30068e4183e5fa5f647a2aa75c643a056d41a23001b3747b72c53c06cd18d000a006a91fd4a9d1ed6cc23a93a63e56bb064d4f89cac1af7265639004f5489fc819ba06189fd0a996c93b11e8dfc1fc1aa30687c1af6441b6173606e06bb8206fc81a33381a2a06081ca12c0c9d8d8013c06d81485fc419b906185fcd3ad1e41cbd060c41af363f07f42546c0eb86580419b606f7325390609b72a48241fdca92905dd908d2a8e9d9906ca9ed2b07fb2a4a41) (cond (Nat.blt j 22) 0x106be818ef063f53875c94b056bc4e9ab81a720c1bfb7e2579060b1459082810bd0668daf56e40061b01a72063e9ad9bd01866061a802a19141074b019270679419eb77f0c032191c106616a06ab9242c007c819e96f1061a41a6f063dc4d43e01a7706afc186712a1b64ac14ec066f819e0061066901884dc19b256872c6ba0fa5a6220c86e94b0419063b04235721c01ef067981d7c061981a6c063d04c81a6a6ee06af01bf90eda8780509ffb690a4107657706aa01cf21b692c10ffb5c863a041c893fe7f23ab516320a055b00068f07a5b90196807598186a061a018666ec069981c7e063b81d01aa00ab075d819ba0a80736be6aa06ef81b7306ba5fb018e607189489687b6fe62c100b5434043b6d96016d5919610868167c103fcffadb6a128156e069fddbc3dd7c84d92b0401e26b706b901c6106b801a790f03c1b73063a430ecb6580449d8065999c0006e941bea070dc1a63b6ca84a0772be62c12403650941ca4d92b054d01a77b5c743a04189bf2dbb69281b7eda4a04b895f3aff71e81c74d92b0400668c19a50ad0ae2bf5b2b6ec84a043b001b4062fea1324ac1a84d92b042e0197f06684036484c1cbfd98a043d819715276790b95650fec86806d7210e81c84ed2b0401ac062c59b41a2f06dac19af6a156706ab81c61067d419f1067b41b7363b0650b2402e8036a1141 (cond (Nat.blt j 23) 0x435d90e01ed7f96b057cd6801a3b47713a3820ed0e95018715fc06347c064001ab6263077817c81aa8070b07075b418a2076177875a92b045e01be86e163247a06bf57e84b41e16801b230c4c44eedfb65a811be174539001aa12cc34186d001c37073ec8fc1ab273a061075dc197207706206006a8003e6114107707906a8c1c2706cd01aa51a106ae729b652c1a86f94b054dc1d66061ed5e002e1958136f069e02e1486011204a556a066e41db700b654105bc01a30597a11ad4f91b0c5725f175b863a043b6dd6011c5ac5b5ad989c1af212206d57506be05126dcaf94b07f72a424185ca42a041861008cccf04b2dbb652811af16552a008c41a7817406ab01a76074ec1a720ba0b6864a90b04183d0b6061e41da5b7da42a042d92ac1aea5ff001c2622e069bc1a4036d90c1ed6f94b041da90e764380403b5d9c15666e1068841a6f4627af53906ec0a0edb5380455fbb7ca65a041aa95a05be0680cb5218044ec2c02b01834b5da42a04022506999bf9c983ed80ae0aa060c84008901a77069941d6772343d6fd06bc57edfa87a041abe0f90ac0a8060c02a41d7875da42a042a43b5d4e015b9063e00220069cc2e190a01074dc19325c36e196010b86518051a14b41af3006542305bdd7e55e8319086010064212055b50d81871061adbe5bbc2e1886016f20b75318041a75441ae5 0x4006becaa0655ded4f81ae9076b9ca41b2d41106be41c737a3078adc941e2506dcd48d784721dfcae4af4906ccd23b23b69a8113012c062d1952a42c1b8da42a0418ec0cb8218040071ec1af62a341dd94e41ae4076a5c901b282cc06bd01c6e77e07899c801e2006db93f96f14e190a810cb853805de0ac8adbb6fe5ac106cad6f01a77060941b2f00f95450418e0071a08e0ab8ad7f6a44241ecbf96b07b2fe56c1b8da65a054d12e594ea46c100676c52f06b801ba50c485ba9be81afe009e01bbe15dad4b81abd076881abf06e9018a70c864280418382621ffb65424126626806bf479c8bc8b5ceff7254241119f0006b9c1df1076141db9070fc1be60065426059c12941c7b06ae81ab8062881ae457806ee41aac060b81bf123f1b656e06bbb72a5424173d6f11b606bcda8d783f6a542411a51bb625001d2c06b8c9c01c81da80668c1ded76b582a0e901b665a04bb13607306ab5707106adc1ab106df13542a5200b6434042d8c86010658c30f667f06bbdbb57f5db5c9c1b03b5d8e01001c64070c01abf06ac41c3506d881ab31af06b9d056706ab56a01a635651c1d327775a57f157b06487ca65a041901af006bb16a46a4317f0eda658057f8a806d0026906aabfb6992410f10edcbda65a041874061062001c3e26606ae41aa7075b01de306aad584b06ab46a41ae1063))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x40072f81caa06ce4b981cdee55f01b81bc1b37072c58881abd5bf06cac1df006c9c1b2d0798d4e94f85f81b79100194c9c15f406c897f8be1581fb81bac0ec8758042ac981cc45b45a41ba5063c45a82c402e306cd920707b657906b06c06cd01cae06ca01ded06c90d730070dc523f72816c16817f063c05a6e3194e8183ca42a042e0c8601001b1ec95d419c1a01b30072a9ee83ad94e014c1aff06c8c1c79070d01b6587c653a045e7aff71a810a70a887ca42a0418e800ae803fb68c1ebfda6a048d01b3f001b2a0647aa56d06bf01de1196dc1b387c1801b28072881841b3c0ec873804037219415671710b7321806df194e81001caa06c94ac877de955a1a6c1b23071f5eb41e3506bcd45ee06aa41db8071ec1e2f074cc1b7d06d841b3752d073d97ad1060dd27a92e32e74c1b3d149acb84ba165ffb2a42415d5a832d4c201653a90b04006c84ab9b7a156406bbc1db4074bc1b3359706bfc1c797a9078c41e2b06de54a579cd39e94afcb8cf06ce58094204dc4cc18bb24a063d4b001b202ad69e8158c18ec5c1af2076dc9fc7815581afe078c01e2a06de14a1798c35e90af81c7806bb81c765aa0c1c350a2105001aff2ac65dfd5894541afd071dc1e2f06bc41db6063ac1aed581c75078a5ca41b775275e52cc7a32bd289f86fc55a900da643041c330a0653d92b0723b59681 0x1073941d307a12f81b9071d990aa42c1064e0406ba836a25e7073a01aa200f9655044066205001cb306098182e181ca95e730032c3c187d072c8bf01ab1078c82b8193b6be56c100edb800440738d7899f4c5508281060892d802dd4d014d788700c062902d90c601061dc18b79543109061f695281b8da54a04e57c738621a058896f01ba327d004074ac01019f5004066d800c1b6b002079f800769cbf01b6f0a9076bc02ea18017ee7f0482956c41b6006cf01e250788530a30a406db01ce606a5fb06ed81b7c24036a19414003b6a00100eca86041c81d3a1a117d064945f81e6d17fb7ca43a05abc1914bd6a41c7d071cc3b61ce017f787da65a061f690a8106f073e8193f001ceb06d98bcc281f996a41ec1f01b64072f98bc1b3a06ffc1ae406ce01dfd077fc193206cd01cbc079c17c01a41c7b0e820032990c10b606db5db41bbf56d62b071653c92b041c7306f82a17252c1dc6f94b042e150a016f506dd4afae3b59681220064001b3f2ec0797bf5a206cc41d01d41b3d072dd7a41cad06ca41df66d7b01b6d06e9c192b079a55815901d7f7e10e51e22f9071c81bb35242bc6a41ff1b75e400bac1b3e0787be5a106cc01df5697ac1d2906dd81ba60730d86428041b2b077c3b63e5ac1101caa06f0a006c982c01d2917216e063d85bc1e3e85da42a045bc3b614e0167f066) (cond (Nat.blt j 27) 0x41b77065ac3add4601061e17c1bc93f41c2a07098ffc2064f15a01abc66c06bf83e41da72ee2ec0028028c1cb006dd5aed7d0dd4dcc3e3faa482412fd066e9bb819740749769950a41074d58801ce23ef325065f41ba3001f82801df2071881a720eb75380418736ed070ac1cbc00a86570418f653e6310eb8538041d31063b420649c35ff2f9001e818fe074b8c460064d0bb95ad9cc18f006080ba019366a106ed000793760649c194192506484db57bdf9c18ef33e2ed072f32369528106ba01ac0079901de04682f000ec86705a09c8c0372077077ecd8842ee641d7606cf7193a4ac16a0073dc27c0073370077e4d8003fb65412eb581d7306ce81d2600a654504029951c1c8da64a041aab064a401950c012e2eb8f96b0599818e3581cb07f306fd41abd3e57bd0600a21f314c065cc0299494184da62a0419270ed843804006ee418ed06c94fe54e819256b0652a90b07197a4ac106f96df1952810b10b74318042bc1a75072804861cea4ac1317520a041d3c00188ad818b8077c818b2062c018e6077a02d0c4201437621a050e188681073c56d53b98f019c1bbd6edf210e815f5001d3133a7a300feda50403faa4c126906cadeadea40258844106f883218860100fedb507fae18a41001c376160709cccc02a1900100a6425051b418ae0628818e0062f818bc66030ca036190e01 (cond (Nat.blt j 28) 0x141bfc1cf406ee4c075ec607bc01eee06ad41aa3fdc64290403725041070f5ccfabf72681066981a3806e801ca4366b8fea6a0400bf072c4ef43881d740ad06ef1adde88183a6316fa11df9af4eb41c7806d88bc003b649416b9067e41b7d07590218c42012a7066c9cb18a58d8a981ca87b9060d81c36002f0ee82f42fc1d20074e9dfdbdc1d71fed9539054c4ea41b76066801a7806de9cb2e1bb4ac12a10ac3686337b6072941c33060cc0073bc2e42f0edd8b81d6c62d77c6f4779075b94d41c62077fc3b61920100db86704c801ce706eb18e41ef4073ec3b69520137f1803b2e0017fc32f060c0183a333327dc5430904c881875070bc1ab7b8ec94a04c93257b4ac137f06dc4dd81977002c41cf56ec075f01c363200c19ae3a8a95dc2b04d9c182b3653717b536606dc41cba065dc00b10b2075901f3c06ef84063d0cb58c8cb0cf8182a0f6ca9d52b076a7f16c1070f81bb633700ea82bc1f3937537e06ec403f6554132d060b0d88cc4cd0ce81bb600c521305f9faff65a81a9fdc5a0418e506da40072ec1cbd0a8181e24077f01c6c072dc1b7c065c07061f9be01f2c523070c01c2c425072fc1ab8144074f03b6992010658419a156d6716e706c8c1dac073c0bc76994ca412f20768dfa873f66e70748c0072e01cba0a50eb86480403b2e041077fc1cba06acc1df70719c1cb2 0x41db9421681abf781d2c773503d19ec0121073cc491f81f91cf1f841a41b7607595bec02a549c136e0698c19ff3a3070ac00ff071c0480489f8803ae1941b64ed2b05a881db23a2061919c5ef41e7a073981ca80696746763e0734678372063d1db8021508c100c85440723a996810a56f237807d747076c723b65681c8ed54a041b6dfd54309041d3b37e37f003d83e4fd01ce80f80f7076ac48ccd0bc81f2407481ee5d064adcc41871cb8e96b04af01e2f1c1e25071f99b833263e307bf5ed01bf4064e81bb000ed52504399efdd941d3806ac41b69076ac00f3071901db40f60f43f172a07c841cfd7b6061b89e41da81206680769838438999dcb8036589416ea6f036c071c49e4ee038819f9074d82077c01d7807d0e5078e01bab0e47636a8076a41b630ea0e6001c62728006543105bf479df807dc3881ba7001cf10ee0f0071801db23ed0f2076901df106ef8bc0df49d4183252907acc1d73072e81cb23235627747b05f610da04e82b41de90c8c5b9dd8cda41ca827626d0bf63b317420a0403eb070f81def077f4bf81bb83bb2f406b99e81e8c9ac00ef2f4c64ed2b041bb6b8fec6a04bc40075d8f9c3b03a8182c060c01ef700c9433041b6f1803719141c43d21b041c7907184606e941aa536b7371c1a3d072a400e50e70e63e30e8075e9ea0cfc4e4182800dc64704182b)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x13753740bf081aa015ed01a3a077adbf0f0e83e4073c92a418e032d38d84037a3fb062fc032a48c1328fdc9209041867005845881eb607499ae839819384367b206c801cf4481c36068b81d504201076d01a2f0eb7318041afc077d002995041064dc1ce306085de41a79069cdeb41a33538641a041de36f417e0e41c3832fb65a81073b46841ce9fda54290418b6cb8da5b04c801cb917d1a6dc65429040436064c41c2f06eecda41a737a7068b41dbe1792f4ca6542904bc41ce817a2fd001ea07f9089201f80074dc4d50cc4d9fe1dc0e06fd019fa07cf508c1cb82a1f190e81076b81cf385c643a041eb200dcb85041e6e072ec1de756c0798819a17b73630606ab63907bd02e14c60100ad8187f062bc1cb301fc8308042c0f333d079d8187f123004b41dba42b7f0061d01c204aa07da01de4768181bec067c81f353fb07de43067d01f37074f4e9ccf5ca01bccf81db3073d81a6806889a99df0012c12f42a7ef767141beb067c41f343fa07de0037084c1067c81f35061b8e8cccc18be00d5213049e0cec1a29078b01a653f73393f3c6d954a04e8daac1de072406b076bc1cf2067f9a89de0012812b073e81db51297eb061ac186f3fd7637e8076f4193d06f064fca0628d44c0319094132fc64da2b04032190016c1c2006800eda250403b219413f107cadb801bbe3bf0c02550c01 0x15b877c0ac074dc1cfd6f70cbf0fdc1d696ea1e90608c2c44f01e78005f51ec6805f81e3216b472068063b018607b8076070f01a6207e951ac1bc1ead3ae7753f732406a90182a067b819ec078d01c81fa106cd81c367ee16f6f6537621a041d656e877a2fa074d40076bc5f85f1bbc1e3007bc01d6007480fa946f44f9079f44808071a8197237c7ec067e002e15181101e317f4730cbea65a06e3299681074940177178076ad1d45e81d69401e79073f01e2c4f5101efc067c9098507180de01d286eb3e6067b8fb11b01837067881db90c8b9dbcfd41c6200ed9210428c3b8183507606fac18bb07f076e8280ff40076a45e01bf2076fce079dc1cfa078a93cffa990a4107be419ef423ebfe96a041c3c6f86e73e207be83ac1c3e08dec31b6001ce317307be41ee707799b98f84b067a5be14074ddbadea418357cfac1cf5073c5dc01cff0f6005d01a203b00fffdca9590403b2d941076cc1cfc06f82e3295281dcaf95b04016c16d16f6e1077fc182f7a7078840372a5c1075d41d28073f81ce607de41a32064b01801d30073c0406b88187006799ef01c2c3fa06caa99370ac1078846bc1be106edc1dae0be0018ba681cf2061c0046643d0c1ea637700dca930418b6063981cea002077f43802b8016516646307ae81d2a6be0ea064f1ed81cea43a060a1e80193e06c901cf8581c3a) (cond (Nat.blt j 32) 0x1075d81ee5072c81a70075a15841e37070801c24079e9ed419bc57b174073f9ebe95324ac1fea5429041c7e0db5438043ad50e01060e41d7a00ea65004036d950100eb6560403ae150123a133066c01a2e075901ca64eb57623f7ae42a773edaf96b072fb696810759ae32992817b6dcaf96b041d36ebfdc5a06df150e81c54d92b0401b4181f28077ac1be41c1a2c62c074e01d78381bf6075981bb606fc01bf4077cc19aa2bb133074d99c7723e5ac1068a418b74212f2a365ac1068e9d72a1281b7ca84a041d703ac3e3565062b13d401b11af07c8c1de606efc3add0e01068998984ac8069a1e9c1934068a01bea077b4032e18414223f900c8652043b2d920100cb65604ff81c260608c1a2006898fe31fae12817f9068c5d7219281075a0e914f418a44ed006a4186947b0df301a216c36d90e01741f280069069d28818676f97bf078e41f41e41bc1c633e2069a41fac4721028270708401d50c41077b44c1ded084bc41e9c941aa2a6d954a051bc01a147f1a4073c868818647bc07a071801a6607ea51bc4c41d8efc1b1bd41e3607307ac41ea33b2071a9de6993a4ac10c1efd075a5bddbe5eddbec4b41977b8ea65a05fc06067f00076805f86851f01cef16d086d05cc1e3316c473069063b418617b9077070f41a6307e991b01c01eae3af7763f832506a945b8182b067bc19ed073 (cond (Nat.blt j 33) 0x17f600ed927050ec6981f30073a41f28061b07ac186b16e070ecfd01e6607992a1f256c10609c1da2078bf72994a41b4ca63a0400c28402e19081070f04a0052207f1a208a070f41a7166f06e941dad001eb05212245c1e3b070d06841f81c66076d9680283e201cf4073e01934edfa95a0419730f30ed7438043b550e01076a41ca1edbfa9b041b2254db92a05d36e4a81061b99d81dc19ae076f80077841f7106b941af717c7e8067cc04f9078c4f07dc01e33070b01bc5e41da0076070f81dae06ad81c3c0a1f81c7807994c06bd9f98183c07c84b4680ec42a6771750edb648042dc1b310eb8318046079dc183b07bddaaf2994ca411746a90eb6548041da847616f23e076901bbc065c9fd41eef3bd075dbf64c42412391b2c65d93b040070dc1da706abf6a54ca414ea4aa065bae3254e814b34a8063dc04ef43c101d7a06dc80070cc1da306aac02a484c1073901cb60e043c065da196e8ac1074941ef4005ac1a01aa8069c9f9c19746cb071983ae15201068fc443b00eb844041aa80eb4318041d257f2001dfd1ea075b959c19059d71c1c66078cc1aa47e3078b41c3aea6f95b041c3d060e4286d070ac1d7b07ba81cb7068c41e26069d41a3f43dc8ea64a04207d981d7447e075a85ad6b00078c0f4a4ca6d95b0771be56c1063a40077dc7907993841834069801a7e7bd07e841c26 0x107590197886da95a046dc056b073a81eb70e806ca01f73076881ead3018b1072c01e2007dff72548241a86c95b041de40a7060ec1ca807adcc981b2c06b07bf81d7c075f81ff60db864804e85d901eba06bbc1af70edb438061f299281077af21b656c14b0101de6065d821e247962c063e52bc0564267062c4fb48e98b41b6f56cb4da52a0402655620bf06bfc1d750729c1df70678419263ea0649418ea3753eb23806db5d3694a810098d5801cbf07ab028e57c2f41afd071fc1ca3066954c07dc1c771f252f22c00c6540041dea07a8c19b2294a81ea5072c9407dc41f6306bb8186e472074a81aa4381ef424183f077803141865b8d654a04c2c0066881cba07a9c1cbc07aa4e3d087c654a047b41de1008f81f6306be9d2194a810759c1eeb063f6a1314ac1b7ca64a041db3076014dc2d16071e949cc07da51a81a7c06bd14981c761ee2230778819aa522079f41caab86d95b041cb507a8828bb1a41e31c036994c106bd3b5be56c17adb8ed64a0405320a2dc1cb1079f8186106b8c1ae106ae41caf079f01c6506bd42832079c01d6f00a65230699764ac1c65d92b04bb86b03b1952015f83b7feda529047c07a0023052c0a906ba4b071bd3f13ec1c6b1e31f8076dc197f4f707ab01c7107784037254c1eb863290419730729c1e74072a41e760a2bc3fdd00ea923050ed2941b26))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x405b027c016bd2ec02b07bb001f3c62c00ac40219094100abdfb002ae00654220405a7124073b01e3c07eac1d7806bc81ee706cd81fb9442981ce6073a81ee9201fa9b5ca64a041aef00dca61041eaf0ee0f7b5ca84a041b2f6377a1b8eda4a055cc1ae44b600a98a91688c0ff073841ce5075e52d12cc1b7f061c02150c6010b54318041926069e6d7219281069b06067b03c37218ca41b5c874a041cb023c7aa091912c019a433d476015f0a8060f906de4186a069d4192207cd41ec1cbf06edc1f7a77e56c4f8074841cb9061e41941f6f101bb1077fc18fe00ca871041b66079a0027b27e069cc1e43dc1cbf078bc1c7f078ec1dff3a40799c19f5077d51851881bb5469063fc1f78473dca6329053da17299281072d402785770760f4072f01e2c072e81eb90a3f01cf607ba41ee361dcc18bd071d01f772c18be4bf077c81c8a4bc075b92a01fa507bdc1b7406d901fad5ec1819f60659d0f81c6243f079fc18bb23a062e8186107306a901b6ab4c863a052fd1943fadd2013354f2fed91090698f646c1015c81bc1cf14c18b807ad064b976e062e43bc1cb70789c1ee41528d2983ac1d6906dbd2dc1ef20a3dc1c6f07dc81ff5077cc3b2dd201064941df6dcb652905d2d94e814b8062c92e818b34b94a700fd8197f067b41def015b41cec3818b30ea06ca81f75060e81da60c1d60 0x100da8610418c707be01ebe07ad85f297219281a5c874a042fc2946a81d6c07c981b32a75c64b041a3f07fad4c42829a74c92b041b02852942aadfb6128107f9cfd81b79079006c81d7806a881be40a0e42fc1fee06cc04d028e607ddc69c5078901e2262552c3fb065b020a10689c19a91c006cb54b4fd029c1f8206a8c19bc1c2e019a807f001f20539073b32bb65a8107d0ad006b81d7407dcc68c1a7e0ab077c01be00bb0a50a5b828f1064944c0507c0649ae3b696810659c19a4b7ca85a043b6a1601068801a7d0739c1efb01906eb02a02c42a81e729b64ac106edc407447b46a43f47f875a64b061d298ac1061e01fb006100292706e8829c1ba406da92c0ccc18770638c181f07ebc1fa506ca8032d32b4eb00cb13b003294f700ca9498032952c00ca14c8032732553700c994e803245fc00c84c881930017f848805fd436017f14a805fb0689805fa163017e4cc405f8068d405f7edfa85a0402f543a00be53f802f8063b402f764db92a0402f54f300bd01b6c00bcc192000bc81ba400bbdeb002ee061cc02ed7f3017a7fb6a1a410179d3e002eb4b600ba818ae00ba56a002e8071c802e7071d402e6071d805e00758c05bf468016f93c402bf065b002bd0658402bd063e002bd5e200af018bf00aedccc02ba065e802b97b000ae0192800ad8197600ad0187d016c803fb6dc1) (cond (Nat.blt j 37) 0x41da75ac0b707ec83b21d2015b906b896f41a28007bc1db5381a620e50bc0fc0a4f81a640a3c498c1abf07ed028b81e400dcb75042922076c028a30a1d4c28807ebc1f3e5774a407691ae42824141a2687ecb5a04500ec87604574ca92a052e15dc1e3b0028ec5b34e40b0064f8007ffd68c1e394b6064f43b1d0e014e9001bf9076a41dad06006ae419f13a757e0eda7480419fe06a896cc01e50769c28f5101a7f06c06fbc4881bf7076ac1a3807ea81bc2802a9cc419f60af06fc6d3698a81068881c70003c02e829a30a498193a1e306fd4be828e523707694b42006d003bc2e429a20a494193907e9c1ffe06da05907881daa07be81da807c8039028770a1a41e3620a07c9830b110197c00b8654055634064e429c007ba01f241e00bd078881da807be02867078d01bf20a1d43b45881d68076881da606cf11b4292507fa41f30065e81abe854c92b043ac1ebd0ad1ae068ead729d281530067a14e82ac1e02d12a4214c42014200a306c06e8617290e81006ec1ef90bd0b8077f41da307bcc2862078bc1ba907df83a02c8297b0a3f8193206fb4bc8287c07ba41d7d0650a00ba3e44370b9065d41a300a9478066c9ab81cf7062b01fe207cac1a7906f9c1a07945841c6754da62a0401b9075fc1aa9076841ef10a1801e2d06e9c1beb0a1b83982c029790a3f01930075ec1f7e2b9 (cond (Nat.blt j 38) 0x10050f10040e400306e880081df5001fef22a077c81dec07d884dc286606ec0606c98a80032195016bd1018a813f06af4297807d9c1a7e12e0f712d075941ca907de43b61d60106b982c41e7e54da92a0419fe1ad0b40021a8226077a0d801afc0f807cc801320a1841ba32250779c1deb07fa950a3ec1f2907cac7e940a2b0a0a3901f375be068f13066a01ba146e0f4066fc1c27067f07ac3b2a160107a00dcb5705bb85079cea3f65a815aeecfa85a05532a4a811000f60a6fc2962065d819771f1ecfda5a043b150e0100b0a2c4c1290f30a6f0293f065cc5f87f01dbe077884061ed9bccd83883c01f2a28036e18c10a6081b770ea06ff41973067e87a0007ee41db0063dc1f680619d5d82c81a01bf606f8018f6007e48070ac28ae076fc1fbe2428ef07bfc7b81efd1260a0d41b77076ec29290a4b4197c00dcb8305787b2fe62c1061dd1801f82f438819b114bdd6b81801ae94e90a207ee0282b076b41bbd063d00361514106fd32fb616810e1067d31fb6128106fd95d838c7a80081bfd1301200ea0a6cc2936065a87cc1c2532a0c1f7806fa41ef7076d41f42e10c1cfc19f20bd061a81bf5403881c7f06dbcce918018f0067880083fc7c81db8079b02bc183e0a4ec1f6207d816ac1ae45a9003f87c41db70a49428f3409941a6406b8439c2e43079ad6983cc1c71067e8ccc1caf 0x4010306a172f6e1a81004069065f40101843e400c293200312500324008d07ba0064191851f073a428a1097884b42936181f711680eb017501f6a097d855a213b06fa002960610607d80a3c84a020a5b41b6d0e86b15b50a29c2834068b8058184979f1290a3c449c1ce60a5c01f721280828330ee6e66b963163762106a84054181e7c80a3c049819700a2941bef064dc3a83983ac01d407390286907f841cbe0ec076b84e428310a290f9c041b49655779c7460a9dc1ebb07b843ec3f03f419e607df419710a0c01932101be30ec0a28c1e65079841e3d0a0c97bc3b2a1a015f007da96900372d9410ed6240e4069f03943a039c4e806cd0d348f31a07af83e59e01eb80f807de83e95e92c57b819f452a0ec083d5991780db90b16a03d003116582c2693381ebd0f95795ed0f86775bb07adc3dc1eb507acd6f96f57816fc02cd297613581ff52b856d17806ed0193000cb866044c01da7065ac287d0f6078fdbf851f8181ea907dbee1768ac1b8da95a040219484107be828e9008486151255a01baf12c173064ac1da30a1e5ab019ad072cc28e812e079ac19ab01212007ac81ce40e80e20ed6438043b400c1de200307dfc02c1f3800c342cc0303f402c3f8028490024286d0090f30080f3007128006129))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1178 : CC8.value h 1178 = h 4 9 10 := CC8.value_turn h 4 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1178]
      cases h 4 9 10 <;> decide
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
