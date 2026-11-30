import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,true)],[(326,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013d064210804013b0b321080401390a32108040137093210804013508321080401330732108040131063210804012f05321080402c03fb714100900fedc104012b00fedb504012a00fdcb404012800fdcb204012612500edcb404012300edba504012200dcba604012000dcba40400fd00edb970400fc00dcb960400f900edb870400f700edb850400f600dcb860400f300edb750400f200dcb760400f000dcb7204007a00d987304007800b987304007600b987104007400a987504007200a987304007000a98710400e200dcb660404402e6194100f00b98610403402a6194100b00a98610402c02e5d9410019c02e1d8c10019402a1d9410018c02a1d8c100185c00987650407da0098763040600261d5c10160098755040500261d4c1017008765504054021d94c10028403b6d0c100c00987470403c021d91c100d00876450402c021d90c10040098737040000001f040261cd410040087637040000000f04021d8d41001a80310c941001a00290c941001980290c841001900250c8c1001880210c941001800190c94101e00643230403001d9040100a0065413040200190c5c10060064217040100190854100000033c100642100403c010c854100d0043213040300208408100a0072102040200108408100600421000401000c840810000002fc100000af040000009f04000023c1 0x489a61d88241009d3f90c8241009cbf10c8241009c3b10c8241009bb710c8241009b2e50c8241009aa550c82410059fb728424100597b72442410099fb6e4424100587b7144241004ffb7104241007ba61d04241009803f72ea01008f83f72e601008f0372ea601008e83f72e201008e0372ea201008d8372e6201008d03f72de01008c8372e9e01008c0372e1e01008b83f72da01008b0372e9a01008a8372dda01008a03f72d60100898372e560100890372e160100888372dd60100880372e5201007f83f72ce01007f0372e8e01007e8372e4e01007e0372e0e01007d8372dce01007d0372d8e01007c8372e0a01007c0372dca01007b8372d8a01007b0372d4a01007a8372cca01006d036d90601006c836990601006c02e990601006b82e590601006b02a590601006a836190601006a032190601006982e190601006902a1906010068839d906010068035d90601005f82dd90601005f029d90601006b8372dc201005e02d904201005d829904201005d021904201005c81d904201006842e884201005fc36484201005f42a484201005ec2e084201005e426084201005dc2dc84201005d429c84201005cc25c84201005c421c84201005bc2d884201005b429884201005ac1d884201005a4294842010059c2548420100594214842010058c1d4842010058419484201004fc1d084201) (cond (Nat.blt j 3) 0x4033d338c98764904033b336b987649040339334a9876490402a1fedc5490403a3fedb54904027dedca54904027bedc954904037dedb9549040277edc8549040379edb8549040324a987549040271edc65490402e5a9865490403232fe98765490403212fca9876390402ff2fa987653904036bedba9290402fb2f6a9876290402f4a9875290402f72f298765290402f52f098764290402eea9873290402f12ec98763290402ea98753290403382e89874329040336ea54329040334e954329040332c9543290403309854329040331edba9190402e12bca987619040229edc95190402bd2b89876519040225edc9419040327edb9419040221edc54190402b098754190402ae98753190401fbedca2190401f9edc92190401f7edc62190402f9edb6219040269a9862190402a72a298762190402a0987521904027e987421904027c987321904023f98632190402e8fe432190402e6fc432190402e4ec432190402e2cb432190402e0fa432190402beea432190402bcca432190402baf9432190402b8e9432190402b6d9432190402b4c9432190402b2b9432190402b0a9432190402ae98432190402ac97432190402aaf5432190402a8e5432190402a6c5432190402a495432190402a265432190402a3edba90904017dedc950904027fedb950904022aa98750904022d228987650904022b (cond (Nat.blt j 4) 0x50ca4c6c101299ca590681012914a5906810118a1e55068101281ca190681011f94dd90681011f10dd90681011e949d90681011e0c9d90681011d9509906c1011d14c9906c1011c92890c9906c1012865e884281010cd0ba1da442c100fc618e442c1011e90ca442c1011e50a21e484281011ddce484281011d58e084281011cd0e08428101180c9904281011b90c9442c1011bffb6ea641011b7b6ea5a41011affb6dda4100d97b729da410119fb6e9da4100ee7fb65da4100edffb25da4100ed5187b6e5da4100ecfb2e5da4100fbcce7b721da4100fb50efb6e1da4100fafb2e1da4100fa72ea1da4100f9cf8bb661da4100f94f83b261da4100f8cefb6e61da4100f84ef32e61da4100efceebea61da4100ef4ee3aa61da4100eecedb6a61da4100ee4ed32a61da4100edcecaea61da410108ffb6e564101087b6ea564100befb729964100ff7b6e9964100bdfb721964100fe7b6e1964100fdfb6dd964100da72e5d964100d9eea5d964100e8fb21d964100e872e1d964100dfeea1d964100df4de3e61d964100decddba61d964100de4dd3661d964100ddcdcb261d964100dd4dc2e61d964100f87fb6e924100effb6ea524100ae7fb71924100adfb729924100ee7b6e9924100edfb6e5924100d9fb21d924100d972e1d924100d8eea1d924100d84cf3e61d924100cfcceba61d9241 0x405f1dbae94b0404ebdc8e94b0405eddb8e94b0404e7dc7e94b0405e9db7e94b0405e7db6e94b040577876e94b0405e3db5e94b0404bddcae54b0404bbdc9e54b0405bddb9e54b0404b7dc8e54b0405b9db8e54b0405b7db6e54b040562987dc4b040565876d94b04053e987ca4b040561876c94b04053f876b94b04053d876a94b040536987a64b040539534876984b040537532876954b040530875954b040533876b93b040531876a93b04052a987a63b040528987a43b04052b526876953b040529524876943b040522875943b040520879643a0404fe879543a0404e1869543a0404ff768743a0404fd768543a0404f6987b62b040564543a92b0404f2987a42b040560943a42b04053e43a952a04053c43a652a0404ef4ea876952b0404e8873952b0404ab863952b040534843952b0404e2873942b0404a5863942b04052e439752a0404bc879652a0404ba879642a0404b8879632a0404b6879532a0404b9768642a040522437642a040520543642b0404fe432b91b0404ec73b641a0404ea82b641a0404e872b641a0404e632b641a0404f4432a91b0404e298a641a0404e092a641a0404be82a641a0404bc72a641a0404ba32a641a04043d863951b040476872951b040439862951b0404e2432951b040475470876941b04046e872941b040431862941b0404ba432941b0404b8))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x765fb1ac1019e6e5fb1ac101ad761fb1ac1017f7727a9ac101bff6e7a9ac1017e7723a9ac101bef6e3a9ac101be76dfa9ac1019af65fa9ac101a9f61fa9ac101a9721fa9ac101a8d9fa61fa9ac101bbf6e3a5ac1019fe1fb29a8101baf6faa1a81019ed9da61f71ac1019e59d261f6dac1019dd9ca61f69ac101b92a372da8101b8a9f72da8101b819c61f72da81019be1f729a81019b61f6e9a81019ae1f725a81019a61f6e5a81018a6e5f29ac101996e1f29ac10198d8fa61f29ac1019858f261ee9ac1018fd8ea61e9dac101aafb6fe56c1018ee1dbe56c1018e61dbb16c10168772ba56c101a8f6eba56c1015f7723a56c1019ff6e3a56c1015e771fa56c1019ef6dfa56c1019e76dba56c1019df6dba16c1019d76fa59681018961db716c10188e1db6d6c1018861db656c1019ba9b72d681019b1db72d681017da61f296c1016ee5db256c1017de1db256c1017d61dae56c1017ba61ed96c1017b261ea56c1017be1daa56c1017a261e996c1017ad79a1da616c1018dfb6ff12c1018d7b6fe92c1018cfb6fe52c10178e1dbe52c1018bfb6fd52c1018b76ebb12c1018af6e7b12c1018a76dfb12c10148f717b12c1018976d7b12c1013ff72ba92c1018876eba92c1013ef727a92c1017f76e7a92c1013df723a92c1017e76dfa92c1013cf71ba92c1017d76dba92c1013bf72ba52c1 0x10fd8628051918e83d83c83c03f61ce010fdb738058c1cee18a8126dd86ea4b05ac949807377d6b41a51ecf94de4ff4fdd99c6a589c28c02ea1d814e80ba8748042ea1ce010fda87804026191c14a60ba7438055eda7659043f69ce01111fd26abda8e94b054b02ea10e010143f20787381870ba86280569c44eb4ed0076326042dd8ca0166b20bc52ac040fb81d1cd3b6a196410ba8638056896e1a89a819e09f29cf24ac100c9525043f729e01b76c95b041b02dd8c201b3ca82a04ce3b6a08641011b88d99e93c800ba7638043f69da0146b233da7e94b059d93b8056b37956967f1870fdba880472002ea604124a3e116d2cc5f746322166742716134e3d0457f524d4125015999f1a883fb6a2010fdba48043f6e9a010fdba98043f6e9e0100da9810400001bc1000004f04ee05932e9d96410fdc988057b10e07d98f0ff04dae9b256c10fdc87804029951010a654180429950a015ed985410907a5508641bac854a043c80771edbfcab04076fedbfc9b04076dedbfa9b04076bdbaec9b040769dbeca9a040767edbf98b040661dcae98b040763dbae98b040761dbec98a04073fedbf87b04073ddbae97b04073bdbae87b040739dbeca7a040737dbec97a040735dbec87a040733dbea87a0407326be98dcb7a0406bc98dba7a04072dedbfa6b0406bd87fea6a040729db7ec6b04067b) (cond (Nat.blt j 8) 0x5cb818621ee43266267467eb3ca72a0474bf2479d4cc2e1d4e01537642a0402d4c881766ea6321906d7298e81014adc9c183b7ad3a597a642a05bf8072d5297254eb6e100db765055e05a05e01f53f818340ea6386744b84b600ba626046f5bb42e1d4a015704f82340b7541807a9948641b7d865a042e194a01b3c652a053d4037219c1b8fdc6a043f718e010ef06dec63219061cf28ac1730002f58ad8c58dd99dcede0e87df85efd3fd1ed1d518eebf726817200fe06522657000ca8720432a1ce014680fea878043a1a9d66af0fdb76804ae9db094fc72c72a722720520b3c752a0445270eb25ce150a8125388ab3c852a040d76e95b046f43f5d8e0100fdc740406a62b262a72e5685b00b6543806db2a1681ea852190441b31bbb6c852a043f6d8a0101a80ab003a551410a400b7634041e02dcc82013bb326541a07a550424102df2a1a8107a86a954a052a801000000fc1000007f051841842b005ec6fc4bc47e3fe3fc0a76b80fdca980403f6a50100fda8405fa43f660a010fd983804a46516d0fdb8780542880cdd14f82e1cca012a3012d1ac1ba1b992f260e98ac10fb873807b6988641b8fda6a0404af6ab7bf98a642a0403a991414ff46f671000005f052882e194e0100b8624059da60a906c1eda410904036991410fda438043f69960152dea6532905af006f54a367f4f5 (cond (Nat.blt j 9) 0x13b639fa76e94b049af6ffa9e81dcfea7a043f6d8e010dc7638049cddb2a168176ca54a042d403aa15415b00038838d495acd3cc036e5d014f073636256a00ba95304aa46cd68de9d69c02dd8c816f21365a07a22ac061885a521315f83b23ac46e7a8fe94219052fea8219044d43fb2ce01cb6e95b072dba52c10b6541805cd05afe550424176a854a07aa3e56c101ed1ec9af9aa1a899f803fb2d814ab0feb98805ef12904d44c82c803f6e84100fdca404b182c44ec2c81834060c95c93b93a003aea4414b50747731731710b800fea95049e17881d01d52f04f5bf02ac1ddf8868bfaa1964107e1207a177737b575077fe95219041e407a96754a3551c59e59fdfad68d58d4aca061cdc84187121dfc2e5d0601076430805400a97450545fc4f41fe1fc1350b2334fea4309042e4abc6d450e601e919c11f9046c67467a06a7e656453e5264a27606fc0fea948041873061a44007632205de0f5f8413c07e87e04c42b8cc17a82d8ab06cadf250e810e201581cf0187006199f89fb9e819b11e8c4686706762c3f6dca010fdb708042fc02e5c88100b97020534224ea5a61f41f2b73ca2b043fb262010a676e328330a9632190578725ba92c1b7c963a04053673206198183c4f86ee7b87766624700fdb988050f599469447613f3242e5cca0132097a643a041fd3847a404f46ea1a2532 0x4f0aa00dca7604f06b0a1639fe85209071dba52c11352f3441f80062f0025d954100e9755055c1ed9890182857e224341a42936ffa5e81004fd68038c03b254c113f5a172f56f07e56d7b33bf5e707f32762106094280cac7a002ea1d011b9a76c95b069dba56c10feca78041cb2a3a56c10730ba854804b96615086410b654280407605647aa063817e1ff19a95c87e10741eb6ffb1e81b3c742a071dba56c136d06d004c4bc8bf95b86ec18e500a8732045d018002a18c8100a7430047c4acc36e98e010dba438046e478029950e015fe004a84ac1acbcddfd7b5fc4ead7adfb559c6d17e46f44843ec8601f8195042013f43f24ffa50424116c00b762405cc87a9ed32eba62c1391ac1af6ffb2281b3c872a055d405e67ea5640a75e47e6560dbfe98a05172db721681203acfc96bbb2508641377a85c94b043fb21e01ec85219042ea14a01a3b852a046f83003edb2e35bb7bd53713e286f4aec3f6e8e01ec95219068ee54a8101495dacddd4cc18770f06755f9ec95419042dd50e012b527ffe95419043a773fa62816290dc87380400f00f15336e1521413fdd94dc55e512b91e35b7154b4187317a7f77f5186c46cc416c3c37e10e6629a86e95b0458407f50ee0ef5316bf4ff393f5d8cdbd5dcf2b752b1afbaca87a045a42cc032ea441dcafe9b046f96b9ec8d5ac7ae1753bc)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x72ea54a415e64ac077062ca1ea58e81632951b0401be06585a9545c02a194415fe16167e062806f899ce9802ea1c810727b31e46b15e5dbafe9b076ffb2a8155ff436e14a011c388d4a463a952a0402a190810609036dcca0173b2e196410680635bcb7ca63a040674061d81936b86c95b048a036e18e017d1fb2e3a56c1124006bd7c04cd7c9e819c01872064c86c08e56f097fc5b43781f30c032e54c10c00b647a4781ff061f86ac69c2e401ac6736c36dd8e01064b19b0186e6be0db75280402dd944176ba85a046a4036ea10167c852a91b052064a56cdfcc192f6710db7438056a8db87a55c079c8857a1dd82e88bc7ec1a9ed81b0c63228187673b952a05ceea0a8116d0f70054217042e15eca82190419791508aa3255281060842ea10201008410104023017806191ff9980017c36517d5bf76d0b1063fc8985d9ad47bbb2a19641179382a42c4074b852a05cee14a81060f418691726b1854a91b047a42e150a01174229016d83e582fc1eb63b852a043fb2de017a60b9018e45c96cc3d85cd6d5d8c29c03b2a4415a2063c98c818346a433e063d07ec2c568018e27e60b300db874058ccfc401d90dc1060d97e02c0ce0988280372a1e01079060fc1839060dc19510a02f90b75208068edd4a81777710f4a0dba87804f34186e0ba75280403fb29010bb00fea850769fa56c1 0x4187f1fc590e41a4000ecb95058fc19b700a963305ba9ca01924068e019601fa064e89f437258e010dc9838041f4c839642a05d83b962a055061d936344321f500ef4183762d00b985205981b9019a4066c09dd7807aaa60c86410d87328043e1cca01008732404ea018f45616e58e8100853260418fe5b85c464ce8eb07c3b2595241242e594a01407dc06bb062c418bd17fa98ca41632a41b072dfa9ac12c187029590026aecb654905ad818b8065d819a2975a63b0494402994d41cbea63a042e594e01061c0cad9468153f965a41b072dba92c1fea410904028fe56b4b00e91ff97d1ab16a06ddba818e6067e819f062823fecb9649072e7a9ac1578859642a046ec18e95a35790b9752805d6590e811b73faa681fea6549042e994e013f05a408753280402350dc9528043725ca01ec95409065f298e81ec975490421d50201eca654904f9c06b8062d019e853022b062980065cc196b063c45987e925d8f58ed8c4ef58bceed8cdfac5f95ecb95290436a1ce010e90a87318042a1cca01627ecb765907b2e55241ecb9659052f36bfb22810608d1cc18ab23b00b9732053e1cee58a810619c19e1335739542a072db952c1ec9621907f9508641a7dc96a07727f96c1001e07a47a9ee1b148b436e1ce013b15ffecba959043fb2e20100193e1e5009765304795ecf2ea596411b2ea54641) (cond (Nat.blt j 13) 0x106ae1ba1ba9bb81a3a069f9007e3a83ac063f8288192029eb9df92e819b02a80f4b7c865a0518d1842983b260e0100c9832044945ecfea9a04398fd8fc0a9edf259681a9652190406e32fa2340fec83804384388fe8fc07dc06ab2418f56e53a32f806abc9d146b14390fdb838055730dbfec9a040372a5010e60dc973804076077e065e81aae066d89c019b06e2062b0bcc1aaa6be06880a2d2b0bb0f0db983805a94036ea5810b9753805cae5d6992c10019ad7a173b779065d41aa9066c49ac021d4c01066a019aa067f1af018a66aa2ed06a91ac90c818e80fecb9804032e98c1cba6549072e98864100ba93205284b864e990a810d875380421d50601720fcba64907fb2992410dba83804acba7329072e9d524100a7530064e9d4a810dba53805890196a0659a61698ac1ba5c62b0436614e017b33e500df836e9ce010ed98380403660c810d9830807b7f2e6810fed838060e9882813a3d8eca7a07fb188241a73c62b0400659c196967d0619dce419353f5ecba7690461c18aeecb62190446713f15370629fb2e99241064b24ee9ca815af019e018620658bb2e8ca4100ba6300418a806591bd018f6069cdcc8192e069899b99c01866ecbfa9b04196b1e0201b8683b642a0402e60c81063983a42b07fa9082410019607346ee72c064a01a3c065907f818e42a1061f802e1cc0163b (cond (Nat.blt j 14) 0x7fb108641ca6532906997b12c10d865380763fa9a8100182b0689c1b3f7ed067bddb48b96ec4b07b2908641a42c41b043fb2a601fec4109040b96ca4b04920ff0a0e72cc01d94d4234b5767064c403b2e9410608819fe06cc81b287e4067981b6306a90bc0032990c13755734754a129afdce590a81973a42b065ce98ac1068c029bf29082410aa064c52af2e5886413f40fed988042fb65ba92c183d962a04006ba9ce803b290c13f74a9069edcec19257297f7067cc1b27061a4021908010ba84280402a611c106be8da41b20069d81a280f7062a8187e067a836e50e01365d690ec1281926161f6d968156500b9641065ed90e8167f10007f12ecb9754905abc36e5ca010db6538059ed4fc02e590c1013c662d94e811286aa025fa90e81069a1f9819e206bd81aec2b433a43a06be9ca818f47a80e975280436e5d6016a097ba43a0419e552bcba4219051c261690ac10730db9858043b66160100d985205be02803fb6160101ef019b806bc0cc5ec836194a013c37194a01c65ea4b0434634652f7290864101de4197b06be1bcccb03b61ce01336d8eca6a0763fb1a81eca42090428c5d8ecb6a04032606af5e8cab5ecc19b506795ee419e3773065a5e9c1a3f00cb76504ab65ca4b04a965ea4b04ab60ed94a81427063fc4a518c03c193206781ed1db9eb019a806af019e427e3217a2 0x1061e01a7406ea08125532066b0183a068f01bb955616c60ca4206e06eb1ee81c11e14a8f736064885e599807bb066941877069cc1ba71c4914c41839068ec1bb851516b5cca0506eadee5acc1a6d727101bc03299041311d803b191410aa4b9001874069c01ba46b0069a9c91ee019a2060d81a3806ed51485a1406ac8412152e066a0029908817b159752b52760c886c05b86d85bc1aa5731063ecd808001874069d96801b347b6066801872069b81ba200a6420043f94ac1833068d41bb238f16544c881aaf06694f981ba573100a542205eb8db418c600ca54505356fb97ca5b0532fd1ab4fe169965ca4b0531746a7069fc18c1a6372b063d5bf4ce86c25f290e8100186b0699c1b7f060b41a2f7ad063064065066001aa2060b0186a069981b7a33c068b81bab7ae065e01a223bf061801a7e061c9ea01af806a80187406eb41d8c420106ddc01d90c01069e81ae40d87438042c8f9c0361cc810f662600ed984041867573069a43c53fc19790ba138161cba4209044e003ae9081cbfea9a0403fae941edfea9a04bc43fb5ce0154d00ca6450403b290815f500feca504bacc8c5e4533933b0a2839652a0763f2da811600acb8dc96a042b46d419ab4ef012a0d07e0b387b965a0436e5960100b8732076ffaa6813b5001833068bc1b677f5067a4ea018297752c032908c1335fb29a81))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1061f41a7f06ff01a717fd43006bcc1aef06bb44c0eb418e31b7232e5952410b75240a00e40be10316a125075141d82abb7f2a68107b01ff019e6062e01ab406fa01a05955c8199842c15488036e608106ba44b06cc19eb061e41a7b06fe15954ac2cc0062e17901abaca6521904006ba018bc06b981aec5018b406ac01be4064429062a9fd81b62303fd0d094b407f00db96406a594ca410a60e8d8eb96a043f6d97a92c1fca62190763fada81ebfca9a040062b01aa806ef0186e06b90df81abe104f1fc019ba704e55984846a01ae0062d0c202d95902067f86895881a202280fc4b43750018ab06a9c1bbb061b41ae337d06af4313b062b41aaf06afc18b32dfbc19b96c4e159419bf06ce402e1cd0117b0745fe12506cc83bc0061ac1a61062a41aa506ee5724ff53e41a6d06ef40290854100a41030577e37e95315394fb00db877052892985a7b298864100db832054c05d419a25f8b62ca1b060f6d8a8101f9419af062841a7d06ec5112e53b066d41863069941be278f068e5efcfd85d5f06106afccc8b0096541041d8906306453806532f3671bd17b0dc985804753152f06c1f6081ab706acc1ab13711f317c420067c53bd4d4e37000fcd21af53636506206181cf0192676066c96ca43a0661690ec13e80b96328042e14ca015301781f800183b41cdc192117a66701ef019a6 0x528ddd1c9ae57292c106ec4183f065fc4e04e44e819e3061a41bbb000002f04192e63606cc0b0fed8780549d59d8fc3d84e436e54e011a500cb945072e7e92c1a953219053066ac1d94ca0117865db43a07b7f2da810ed6528040064901b26064881afe070c82c01a1bc019ac0e5066a01ba6061981a30060d0197412d12e12f066e02882c86bd6f01a36070891dc18f806ec1017d0b6168d8ec96a045b531a1ee50e81b87ca3b04032e50c1cb9ea4b049ec80018818018fc06be01c2c0aa07c470471063c8fed5a836e0ca010c865280419a0066901b7e060f81a28060b0196c125126127066c01c20068d1194032e19c1b8c943a06e3190e81169ec9fa4b059a036d94a0113cdbfec6a044f0006ecc18f506bdea6148641062d01aaa063c81aee070882801c919958819be0db750805cd4021d0d0159af8197a6a8060d019fe0a017d5aa068901bf66e60ed065d81b740608819620fb0fc0fd066995a01ab4070901a41a81bf0060c87dc2ec8842e93c1ec81a2aeca321904b0dc965806e325968116763700b8522041cc1a22069aaa614c64185c943a06d7250e810dc85280436d4c6013395bbe96fa4b0403ae00c9643053b0eac9bffb284241ec6fa4b06e1728ec1652ca1b043614ca01d8ec65a040061fddec021cc8811bc06ec00062ec1ab706fac1a5b42f7ff067a41ac5a15d419ef) (cond (Nat.blt j 18) 0x5780365cca0116b1ab1a265ba43a05ff036594e01172004b459d7f9fe85fc0064ac2bc1827149b01b3f06c84196906d941c790f70e94bd5b926a0e45bd5f34b50ad2f706fb418ad069dc187b066ec5d05d45d819ff0629418ab06fdd2f85dd5955a56cc6b45cc036e14811ba85b943a049b01b690608cc84b087883ec1cd7ddaedac5ed509c1ae1009dc4c018282a6001be9062a41a73061dc196506d841c75066dc5c05c45c82ac19fb0649c1afd0f30e54b95b50f51f25ff069e41c6b73373b067bc58835f700db87005ac0194006494196306cfc1c737a70740a9731067b5bec18a7069c43cc7c17f41a77071a5ce45801afb0f10e34b75b306084bc41be7061d419b516e16f170067e551f3084b9abc1907401aab56b42342c6ad07600193c507c801d94c010ed8758040361d48106484193f06cec1c6f7a30700a572d067a5bdc19e506bdc3b42fd2cd6bdff4bb41be30628c1a6d061c419b116a16b16c067d43bc7b17e41c3f0718c1af54b4064d4187d06fb43cc02594d41426245b1f75b943a04a06a943f6dd6015645aa3fcb7c843a044a01982e18ca016a8fea321904de037219601c86ea3b040069a9969a88f00db9840436e1d601b87ca4b07b7f2e2812b00fed75805cd7ec96a040064bc1b2b070fc2f41d5bf419b500fa645041872068f02f86ed7a01a62070d1c9019b812b (cond (Nat.blt j 19) 0x52a81b01bf0061d801eb97ba65a049e09a006fb6616db8c197706db418b3063e41ae33c19c1cb306dac3b6606012731f6060a0a9d31f413913f06f98187606ed81a38085320804bcc186f36d4dbed5661071ec995760aed7fc6b05300fc645041aa5001c6c063d01abe1ba1af281881cae065c81c32070f949496478402e5d0415237236ff6311c1ae366923723bba6ea4b04980186c068c9af03a994e0100eba4604186e071d0bb101bb1e60605fe00d9743046c47b47ac1bad0619cd950edfcb7a04d2c1a2a001c65009764705bb98d018ec06ad8032e91c1641ca5775070ac18b90669c1ba3072dc19f91b21b31b47ad065a53f018e10ee22b1e827a1e706ee41ba9061941a2b0618c21cc820136040032e5d41346ac3b650e0100d97410496b198a653a0418642e275ba43a06dd710ec100eba41041a730719fb5ff12c175db43a043b5d4a010018bf06aa53c089ff2995241628572001c2700a9643053b1af9891888a071d9d997a85fcc205d8501af588d884977b06db41c75765062ec1aa5064e41b3b06fe436e5ce011ab174972a41b072d948641cba410907f29042410d965280436e90a0156817717600193106ccc1cb0065bc1b6b071fc18b3069f41b274e40ff0fd12c1fc62906a8c3bd38d6fc2d4182d2c9c09c97f43a81b6500db9800466ba6200b515ad05c819f85fa566174 0x58c10c0acc06bb0b10b0064841cfd7ed067841c31062f55ac192d125067fc1bfb074bc1d250658c1b2d574064e5ae4a481b632ab2c19af06fb43660ca0195ba42a05cac186967d06ff41b75067c418b9b8c653a04fd818be75a643a04cec00ac073e0193e06ca0b289f81c78064d1ad05064a01b6a181be893ba42a041865070a41b7113d183fc00aa073d8193c06c983fa90a012c81c9edac662e90a81101c7400ba647041be30648c18610fb06db6e3290e81002944de0ee90a8127a2e700193506bfc032e90c10a27f406f981cee067c01bec074801cf698a643a0662e90e810a506c880070c59dc1fdfc41be3073adeec193106bec192d064bc19af5627331f700eca410536781eb00edc4305c061ec8801c6b063e4f0feda980403b690c11c7bd106ec4183f53d63d63b0fed82804aac8b00366088183da42a061765ca8106fdc1be70628c1e478c88c1c9cb662994a816722700019e306efc1cf3073a41c670649c1af1063d419fd073b41d999d98dddc9af69ba92c1734328741a04ca82ea0ca010dca82806a3190e81001c3d063ac192106bac79c6f019bd06ee41ced0738c197f06dd418bb0c1c18f57d49941969061eedf190e8136a014c01ce77216670616e926c063f4372a4a0106c072e019ba06ed81cea063f81ae8065f06062fb67a90a8106e84182f0c365d4e011f2))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1068b41c21070be62dd4a8160d181aec265ba6c43b041a43aa6298ca81458cb106c126d067cc2f9d7718e810eb001ca907b25a9c9ac306b94399d7710e810bb0e9002cddd42c839c3a00073903d01866070e019a606dc01a24070983c03b89dc1d60060c019200bd069881c3e075c81d6806fe16dc1d6e06dd94b8d38b986b0a8c2fae7190e81062d6629cca812a0341c62063f0e14bb019f076e0bf2f106488bd89d0e80036e9d010d9752804fe02fc1b3406cc803b191c10ad67f26376f0ac0e10e201bc019ea0b8067f818fa6ea07289de019e4dbafe4b041abd26106ae6e5f10ec1da7e43b043b50dd244dbda642eb67b29e813f22eb468003a41d350609419f9071a418f5339060ec1c2d06fec1979072e56b1906dad48c36e606010db9828045fc9d818a92751e02c03a99041070d818f098a752a04800b76400453681099c2f8032904c1366eca4109059b88a888c8ac00e1074b5b8c9b480e3003802fc1c74074b01cb023d0ae149acfa1b89dbb6dff92c1066ec1aaf06aad0acd158f4e2e043d0002e991410bd0bc071c419ed063a4182f070841d2923c062ec981afc9a419b90bf10d87b69d4e41190a0371d4a0100196a57d00ca653042b4dbc8b48859a7fb195241001a25070841d35074ac19e706ef5d6d90e813be664db7fe6b046bc03f9914106a901aa0a75c43b071d790ec1 0x40077a41de2065d0f48196e401cac5f306c8819f21621f42bb076b8187e3b15fc066f836e10a01342c83845065ac1cb12ef0c1d390679c02e611c10b50b7540066ecbb8eb1ab41bf30fdb85805d881a3a33f32d32c22e06788024196f28b5ee074bd9dc1bb9066f41de4076f4d0729c1afd2b62b72b806d84196913d076a418793ac074b4ae818af1ef57d0658c1de2008752004025d48813e40d98528040254c801074e419af22c0db9328042b4ad0214c42010ff0aecb43109041b8b0630019610659c01d90d010076537057904cc1d7f061bd7b419af66d06ebc1db8064ec01d50d81076e41db20076424041c7b064dc1c391326ff066e5ce41aed06f8c03190801181d7a0c19a0068ba56990a810a3071f51dc1939001d20066b856b633240c741c7c071a819381c029d48811c9001a3c064c819be066d01bbe00ba952041ba77333240f3072ac1afd064dc4ac187d071bc1a79071d41da9075fc1cfd066ac1c3d07c0ab224364066068a4cacc8c36ea0a0132b241c660b20ed9828060a94c6813380af6bc33b22206be09c41dae9710ec1a72c41b0490dba52804700a752006569cca81064b41c710019b406df81a70071b1ca8bf419aa068c8192e446064b01c7232a2b22b33322b46b63351fcfec6219041af1a75c62b06e9f10ec10dba758040073b43f41d6927a725066bc1b79) (cond (Nat.blt j 23) 0x106cf99cdbf41bf206fa02c59d01df6077d01b6e06cd01b2c0b006d56966406dd8021d5041008753504192206ce81b760065310041d330065320041a1ba559c1ba6070981a81bb8066e81bbe06ef019f80653108041ba1062bd9941c330639c18e90639418e17fb0719436d8ca01b85c94b041901c2b00ba913041970065e9e72a06291dae10e8134036dd8014e00fed76805ce5cef5d7a52c1c85e94b055e08072a75e94b069d7252c1ea8f94b05cc32a3a52c12e40dca868056b4187457a75ca43a043d40061e1d6e10e814b5061ec029d49014f400a732005c9c36e8ca016ba203698c601a6b743a041c346bebac843a06eb1d0e81536781872fe931090548c3af1d7a4ec1029b5d4a81a6dc85a041ce9dc8f94b058add0681b6c843a041c6800f00db876069b6e16813d14a31694818614e20d6daecb7a05313f7fe16d16c015581bff5c05c1aa8629076a81af206b88194c8201062e41bbf062841bff06ddc187f6296b2062a41ba7065430806ea50c2410628402e5514106b981ce806ce01b6e06267f4fb06a881bf6068d81db006bc018c18a406de81aa000dba95041d2f75db94a046b158e9b6e56814b800dc9840458c36e10e014770dc8438072e3e52c100cb845072e3a52c1b75c94b041b3c4a912fec8f94b043fb69a01daec87a04369d4a01a75b43b05d6a10e8106faaea3252c1 (cond (Nat.blt j 24) 0x41a5df97a81ac19a100b953505bcdbd002ea4cc1065e41c3b070f4282ddb252c10a8072064a83d03d81881c54e5ba7db85a055f81d4c8201069e050a806a99694a07393b7f2ea81a76b95b043b69da01035fb25681d7ec85a07fb244241852c91b0407730f300ba760049018070dd96e407995b95db819b9078fc1c2f060070cc1a2d070d41c801d9500106f9819666de656ed8adaf5ae81cba009410304186f077076541f03801df5072854e41e03a019f1072fc776ba43a0418818f60615770a75328069d6e52c1072d002e9d8810eb76a843a040078f54481cb30716bd00763240429d8ca01641d7300a7645069dae52c176db85a04029d5041072ac18efba5c94b05db6e9681070ddddd4b5bfd6da106a42c156662b841a0418e5073aedb290e8100032e10c10b40b653d0002610c810708002a611417366ac078b41baf6a606ff61d6e52c1072881e2e06fe8192e00c9545053e48b81e3e06f857c81bf56a1060dde008754305e0087545056801c6d875c94b061d6a52c1065ec1e2100e984505300d76550435d4ca010d7632806614c864176b853a041c7d0a60db75380418bc7707726aa17a52c10dc853806db214e810ca853805daa14e810ba85380418b0072c9ce83729da0173b069a7c843a041d2e00a7322069add4a816c1c70bac853a0400a1077f81af206bb01aea063d018f2 0x41d7c06790fd01ca27b90789019ec0e207bb81d625ba072d9d881cea00b764305dac39996b15bb16f0768c1d7d0b85438045a802e18c812f1072841d8c82010ae0e606bc02c01922074981d3ccb5e94b043f19858ad506815be5ef001db95ba7b3064e4182b060cd9bc1e3d6b001d901cdee41de4076e81c3c0ba419540a055e001504041068ec9510907f2544241cb9510906ea5442417f80608819200db9548069ee55281064917c44f01d327f200cba740459f2e1086410feda780436a10a01daec98a04007ab82a41ca80aa73573607bd01ca6074f0188191efc1ab60096432049a81cab071f403e61141071f82bc02e61141072841f2816e07ba01bf9067ac19b7066e419b3071a41c67074a41cb17290a972363f0a754380435d50e01067ac18bd062ec39436dd0a0157a6c1d2c0e76f70db76080436dd8a01cb7e95b072dfe52c12ae06ac01cb8070f036d88201077840298c9013c38882b2065881ce8a6b843a042f81d23068dee9f256c1b7ca43a05db419395b96280cb76a852a058a8e7e8018803fb2da01102f9bdc056a4c91c30fecba8040cba910904757ab7ca85a0425b41c4ac18807e05647680bc0048d201ee81ab2316c4369d0e0112e9f252c11260dba76805c001cf22802e9d8412c007ad01c66073f32e4c8641065e41ceb0718c1a75130065d41c73066bc2a41a01c67))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x44b81d2100954300402550c81a95b93b042f5e984981978065c838c193c076981da41635fe060f02c41abe119941d32064c945430b85418050064d4e00589f0f7067980061bd00f960f0f868183e001f2407e841af406bb01cfa073f01db20ff7c1b2c0780602e1074881cfe1207ab073d01841835068069076f01f2e073d849c1a2c068981a24074a9e884881da24345fa07388324876ec94a04067f07cb01ce27a35f9064c0184183b06cf029cc8201a7b863a041d7c060d03061aaa1ae16c167a67801e997f98ed8bc1c7a001efd07de81aed06b941cf3073d41dab0f8601b2507164ae81cfb073dc3e5e901ced68182e0610625d8c81db5067f50b41cbb7f2078f41a250fb07c9c1d7b5f3073bdb0678ddec1d23067fde94481e0eb1230e76328044dc1b2c0ec76db94a041d610bb075dc4e01ab13068c3b036e18a01b84c91b044d58a1506810a8543806ea3256c16330748019200ba543805506a42c1a54c91b04ca10428176dca5a04cec19ab2620019f80ee66d06091db819b0063f8f24183a76dba4a0438c36e98a01ba4c91b043818a95068106096153246c132a410a05dbb2168113617713901dc17a1ee98959c57e41cf2622667066882f42fc2f81da8001ee707d901ab706abc1cbd072fc1d750e200c9845041aee68032591412a20738c1cbf0e176c072d40325d1417f5209 0x41fad069f54e01c7106db5fec1bbd0db853804182353a00ca655056ac196362b001d28069f8187806fc2ea7256c100cba95041f70072b81ca2070b81c2a070a019ba066d99805fdf9c19b0077918f01e3aa9b863a058f029402a50c01062a818b02c1d6a6e1061e002e98d8115bd59801860077ed1cc1d21062e95321905bdc3f254e016e700fec9705bbd7fc18aa001ebf732001f3e07a981b660b2139074e01d36074c01d2e06cb81b2606ae81d342fb13a077b05841f6007b7e5061bdf981f681220b10a206fd1b079981e3c078e01b601244cc073f9efc015040c10a70a80669c3e1db6e5681066b01dba076e0b0e506bc98caa46c10d8c41e2f081d617b968031ad818a47bf060cc000c9513042802843fb25201061e41875fec510905ac429b69bb16c1ba6c94b041dfc001f3307ec01fa9407e41e7306c8c1e3b0f9078b41e3106bec1d29074ac1de112e06e06cec29c1bcbc01d31074b44bdee81d23070061901dc1e01dad241be97bb6ef074944d81d07075cc1b6f07d07e065f41fc3b819a3076c41d79076bc036e9c0116f06ba0207a07b061d0187e061c19bc6e828879828429028c0b8c954a06eb2552816ab074e41879060858dc4919a4495bb019e9077bffa544241125065885a401280749c4a5ed0029d94c106bf03c802dd94c107cd5ecc1f710748c1db90bf060f01cfd) (cond (Nat.blt j 28) 0x1001ee306496ea324ac10ec22700a8320043c030ed077f40260422832910b043981dfb0bf01dcc1ddbc1c92a3250e81eca841904ce438c007becfb0186c07e941f7b07de41cb9070e41c353a943b070a41ebb301ff506bec1ae507bb49b97e01863397e5c73f066841c233d0c1d49056f0690675a306b066c419ad078ac1e27066ac66755e100b6320041e76cbea43a043632064cc19a56377f25fb00965220406316285fe37f079b5edc007fc078d2dd8c019626a015a74eb659690ec13ec953a42b06db254e81747981e697b306cf4dec1a63624001e7606df81938523001881831060c0186207dec1f7107dbc1caf070bcdfd0c41ff97b506ffc1eb107a941bab00ca956041fea06bc03255060106ae41ee12625ec060dc3a1cca013dcc8197406fd802a615c14223c032615c1560615d1c066881dfc065f019643034ad626081e7006de019324fd012b189419376753c57b106cd41e61006de1fb256810ec953805890ef801b400ecb91049b96e94b0403b250c106988deed97252c1965a42b04fa80071fc1b7b36f07eec1aab060a5084321cca0106fa03720ca015332cf065c41deb7a23001ab06f83fb25924100fec95051f4032e5cc100cb96105bc97d036e58e013700649402594dc1662b7c953a041e2d77772b941a04cf819fe5e70068819bf3305f106dcc006fc803b2a5011a0361 (cond (Nat.blt j 29) 0x107cd29ee0ca81079e6eb258e81081ca87772690e906ef00064b0187c7ae06c8c1f230bf163062881cbf6f632a951a041964267002f01b2f0c1e75079bc1e6b0799c19290a08c1d350738c1ce1072f41a6d072e41e716f30698c6d01e7707bdc029d8d011e66ee06c801db8061e5bbc1dfe06591ea9bd418f507ac14a01db60f80f7070c8187a002e81b2d06f7fa1e41381e5063b47f4d07cdc194187e064a1daa61681061f82820072e81a3e0eb762064a018f3068e1db72568176fc95a042b81f4192807bd01e6e4c1a640a0b002e9c081068f402a1c081079c01c246e807688ff4206f801d76546004064eea1ae56c112300a862204072b063881cbc1c007fdc1b231f3068bcc068dc1e6b6e33f8061d429c1a3d483c9dbb256817230638818e9079986e838419200e2072c06e41f2c0f7632804032a50c100a9432061aa50e812418ba7256e8062f01df206eb81bb61840f10ac09da02e01dee1407a476fe95a05c8018686ee01db87bdbfdd95e8800f1061983c019ee0018b5061adc801ded1b806be46c01f23062dc1bb106ea41d3f1e906894032e5441068b01e60062e0183006691eec7f5d8adb250e810bc07a843a86dc2943b82c82d01de7067ac3b4007290192a0bc73c0095433042c4042bbac943a04186500cba93041ca007b91cec1ae40778850818ae0bf1c3eddc419ea 0x41df7066bc1eeda8b943a0478078836a10e010da8328072ea1064117c002834063cc1d3607b901db42a1493065f4a9418edc953219041981cff381ee7341e291c36e1ca010c1b7275e072929ee54e81169001e26071c01ba2074c81ee007dc01f6612c6c88c6c81ba4731070b01e6c07df8700a7324069ee58e81001c6d06dfd2aa1ee54e81601b6c06e801f6c079a32e504241b96c54b058ca506c187b963a0400a09c18e6074a41eb76f16ff071841aa906d9d3002826063949cc4141cf20dbc019296fe07180032ea141074dc00a09018e32710a8753804021d944100b8655041ced065a818ba077e418e10748c1eb17f5074841df74403b2a541065e818630eca87805dd0032ea1c1cba8659041cf3cb85419041f2a0da863804036e1c81b86c54b0468c1e35fec5419041b6c13afc954190725504241cb9541906a36e5681065a81c6646617c12cd86ec5b069f618e810028290a1841ff1062c1bb418b16ee07bdc193a062a9ef01b3106d941f3107c9c1e2b0ed064eca17100ba87005bc4707a9ae3258e81471001fee064dc18a70779818ad073a01cee062b81ff007fd81efa6fd00b86340402ea58c107bc0196a065c0399ed9edc1b2c07cb01c260e80a9732805ad5bd45ac283906cfdbb20ca546c10789002a58c81c96e54b041af463e060b81e2c06bb81ebe841950b05cae10681)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x106a74d801ec1cab1e409e06806007be41ef707bd4361906d22f22d681b336dc0028a40658c1964077b0d81fe41da607cd1dc0806a0a82498ca06214b07be01ef600dc5450403b15141a86dc5b042bcf4f32730028a0064fc1da207cc1db08fc1de810824e2724f256c4fcb95ec4b0495f6001b41c38065942941f340a1f8193d06fb019ac075b0a8c1ff62bc2a41f7076801f2e075f8193e0679c28ea06ef818c183558ce7f2e5524107795da41ccce41ca37f21bc388f1b32a1ad0ec10d86328046b96c43b0436e58a01a8db96a04626a4ea153d17be58b106c1001eea07ba2a1b712c1d86ec4b043b6a1e014e5265001bb22d5347f01ee607b8a9db712c1147e4606bfc720006ec0a982870064bc1d70075cb2e9d92412c5d8848a07b841ebf00ec94506e57f12c11f71f5edfb98a041afa0ed8628061b6d0e81009fc193007bfc2869064a01bb7065dc1d3726e07f84a9c9bc7885988f01efd170201c6f1a8142a18ca0186b943a06e1b10ec106c801eb80028650649019250759c1ef5060e41dab00dca9505ed81a1ea5ee5da819befec95490400a18819ab7f9064841d6407bc81d62064898ec9410907f2504241066e819b67b51e80641ea76da85a0436a18a01a85b94b045f8000c954304283b063e81d3d07bac1d3b063ec18260650660670095413041dfa066d04dc8b69db716c17ae 0x42c49e08a76db5b043b69ca0127400a8722054d828428a1b6d4e8106de32d4c864107b941ca5b95c43b040078a41ba726f07b969f6e5a8106d0028e5066901de707dd41c3306481ebd5894e41ee5076edfa43841b67074941c372ea0a0f4c8cbac8f8cc838c3901a2e06a06b401c3987b543a042a72e550241078ac187a081801b3706bc41ba306a07b8400a3e828e2066841de407dc81db26737be068ac1c7c0a96328040258c8810a0c82a1c82010da87280402a595413b4729631a04036a6101316540a06a57712c1729310a041f3ab93c41b0400a2d81975076d818f9076e01f663230b40b507bc81ef007bb81d2a0ad06efb2e7d52c106b8dd7818ca9d49c38d4c46e0b00dd01cf40708818ef77e07098ae4282c2ba0a2d01973065d01db607d9018a83210b20b30a5a41f6a0a30bb0db871804197a23a37607acd607fccf0738c1c271af07bbc1eed07bac2ab2e3952c1cb8f54b04acb86219042e00218c80107ef41fb7073854c41ffd5340a100ca947041bb206081fcc50608c2c81f6226da7b962a069ee50e81101bb455a27e4fe0ba5281af962c51b04006891ec3b27d52c10028a80659c1daa07ce01da8065a29f6e1a811e60729489c8a48a01a2122b067f5ff08bea2e5528123022f00807f941d01c3f0ac07cec1bf32aa07ff4b8caac7f828a5065901da707cd41da52bb06b) (cond (Nat.blt j 33) 0x1067d0087a943a045067c819f1560071f029ac001c7f37e0a79829330a4c44bc19f00a98438044bc19f0078c81e30078b03f4196b3352a9336068f8db8599fe828a8077f8297e060e9e07f981f55e01ab4077f0283c5735c1ca407da81f68076901c3c070e0ac2a6e10e8100ba9430610a546c10749c1d2b22217e66117717800a6320041aae3b1063809dc60a4fec9509061b250e81143b218a011bb23d52c1001c33078a55bc807db60c6542c10c1c3040b00ecb850418e02e4069ac1a6f0002e10d015653ab07fe41fb772b831a069ee10a810a1bc02f3a6b954a041fb30699436e9ca01073d32eb952c1062e02869061ab21b952c1b7c862a0400a3e819b9077e81a7e077f158819ba07ea818ee077d81a63330079802fc1e620b8c95ec4b042d8ee018b02ec07bdc186b0b9a86c43b041cfe0689037218a01069e41a3ddbfc98a0418b1c95fe4b0721b90ec107bb8007184192e7bd0a3cc19b2077d41fa3570077a41b751020719defc2c5fb4057107cb01f2acb9e54b041a5fac00a3c019af077c81fa0070f8192b7ba56d56407bc01b72077981d3007188bd4286832e2f6269077c0c0a3f02a50081f2c07ca81f280759039c1bf8709c8b073b82cc9e89e14ec1ba60a60a70028ef066b81df107dfd5b158c1eef06dc41de500cb957041dee068dc1c642c2cc1c81e36062943901cf4 (cond (Nat.blt j 34) 0x1068e029b90029ae076e002190c8107eac026191410028f52701b50800640800c1dad07ac41cb307a9c1801a320a08436ea620106fe88002068c0907abc28b10029a4068c01e6806fe01e6207ff86061a41e3406ae81cc02a5c88111fb01a372227ee06de41e6506eb428e1061a5ca550681075905dee9b152c1001a2c079901ffa06fd32ea55241681cbfba9c54b041fa60143b6068a01ab1068e95dd8a41ff30a78c1ce95eb077dc1cb30a2ec4e1f98a6f306ddd3b13b94fd2bc1f69101b7377106fcc8d418254e80769c1b6506bfc1eb9cba721906eb194e813eb3ec0002ea0c8100a9837058901a353b1dba4109064ca906c143947d06de01e2a079b81bec22e0609dff938402ea0881075fc1b3d0a0d41eb14e20019ff56e0a6e81caa5377bd620077e01dfe068c4eb41da0077d01de406af01ab81019a923a4ee22c081b6c0c1a306e606c999c15dc056d072fc28b1077e41a3007a95fe18f1fe47b80067f41a2f07df97f81df20b983280662950e81077e81ab8228060801b6407a801b70077d01ab423656a072f028ae0a6d8293a0a598ea41b6810197f67d7f67ed06c895915cdfec7a25f294e815b2532a41b0403a67bb5700799c1d657f8c97e43b059a41fa6dcafe4b04007780293000ba873055f4186e081d6f067f440c1e3b06ff419f507ce419f4071fc0079c81c6e067cc1e3a 0x41d41941f403b255414c29330a2c4fc32e5486410769819ac06390293c0aadc2aaa0a39a8ed90a814f90a5ccbdda37b1f2077e68ee18a8107b9888829ea063c819e906383fb2e5641ec9fe5b04bef6bb2e281fe54109043b69ce010748c1bf9130b62c51b041eb6a3db62a043fb68e0101d067061641cc1b7307ad41b6b06bd01924001981901a01941c5878292606ce888428a6063b429300aaac2a7e4ee0a5a02aad06594182a1f406681cea58a8173a862a041d78629541a044f819b52e906dc45992b72e108241001841b01bc18943418d306d0a3f429210a4ac29fd07b8c1c7300a8643042878063a4283f2ea564107ab41b33075cc192206c9c182308731080418e0062fc02a5cc81739541a041ebcfeca9590467ac6fc630723d76ec5b05cc3fb148641ec541090698f14ac1075065d00601c3206fa81fa00740065419b3005581eae0055c01570a9743804024286a00a0a4ec039007aa803c1c6300e07ac00341eb100c07ac802c1eb300a07ad00241f2500807cc001c1ff90060a798192c0050a79418a90040a7b800c1a6b0025fb0092ce069a01af15b70a0cdfe1de81bbf7adcba632905fb00076fc1f7907b9429e70699800846bb0020a8bc00886b800507ca401c292c0060a4bc01429300040a4c400c29320020a8f003e914800753260401d4c901076d0014c84c107adc1f6b))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1005ba0e550a81005b5ce190a81005ac1b73004c6d4b246c1004bae4b146c1004b2e4b106c1004ac19fd002f610a442c1004d81f360049839c01200fa004cc1fa1004c83d0013112f066e0012f07e90012e07e94012d06fa0012c2bb004bbfb5d9641004b01fa2004ac197e004a81fa6004a41fa7004a01fa8003d88cc00f5065e80123163004882860003c8adc0120cba92190400f00e6003bc1aba003bbf2548641003b01a6c003ac3a82a000ea0699400e9cb852190400e9068a000f40a38000e4273003a5ff800e906af800bd6a1003dc3b5d8e01003d41a71003d03add8e01003c819a9003c4369d8e01003bc1bac003ac19ab002fc1a24002f835950a01002f019f6002ec1bbb002e81bb90039c29d8c2010038c1a7d002d819508201002d019fb0039c2a0c4201002a21060002b93fc00ae6a700284036e5c010028c196e002c41a3b002b419b9002a41ba70029c18a6002d4035d8c81002cc1a36002c89d400b100a763204007500754250400770095215040075009521304007300852130400710659c007a006510004006b0a9b0007c06806d0a60a7941cc1f41b0291b543d8026190410a5902abf0aac9488297c0a4e950a3b828b8a3b972a04fd88076b418eb066cc42ff1803b724c13ac387a818f707f8828a21f9178a3b962a040078c02cc2a1c42010aae0007606607f0730a0 (cond (Nat.blt j 37) 0x106df02a1cc2010a0dcea5b1f70660a4ac1ea91fa065881f449c02364e9009809ac1aaf009a88fc1abf008f89a41b35009848f41b75008f49901bab009949888ec1bb6008e41d3d008b41d60008b3b2fe62c1008abb2be62c1008a32ebe62c10089c1ba90089b6bfa62810089bb7f2628100893aff26281008801d36007fc1b6d008801d36007fd4ec01febaec98a040223a86fe5b040224077a002231e8008881c36008841b3700880fd401fc327007f8db801fd077dc01fc077e801fb077f401fa5ae007e4f9401f847d007dd6a001f6360007c81aab007d01cb1007cc1aff007c81df8007c41df9007c15ac01ef077e401ee06ab801ed077f401bb36b006eae57152c1007c9cf6e8a81007ba8f6e4a81007b28f6e0a81007b1cf6e0a81007a9cf6a0a81007a58f6a0a81007928f61ca81007885c401e1a3d762a0401bfa3db52a0401bda3d852a0401a01bba3d752a0401bab83c92b0401bba53c92b0401b8176005e06d60ee5ca81006d1cee98a81006c81c2f006bc1af9006c01a77005c86b41aa2006b9cee90a81006b1cee10a81006a41976006a5ced90a81006968ed50a81006920ea58a810068dcea54a8100685cea14a81006818ea14a81005f45b5ce994a81005ac1ea0005e60e990a81005e1ce950a81005dd8e950a81005d01e7d005d01e7e003b01e7f005c41ea0005bc1967 0x10ac1b7686d02c69b7256816211f31e21e10f00ad9c1c331ad23a45ff850121ef0b40ab802b82af40fb1fe0aaf82cc7e07886e1f0a6b02bb00fd281a93bffb2486411a30f0079cc6d82b82af96be069ed713a06fa41c2b206afe55086413b2e3e56c100cb855041e6ccb54219041b340a1ac28735fdb82c91b042e08cdfdc1e3e1ac76db54a0401bd1b80fd139079e81f246766b606107be88c43e038c5844e97e800aabc5c82ab5247982a87b802a1cd811be1ae347b82a82ab60aba83c42a150a6882ba60aa99a5bf06f882bf41ad16eecb8319046a42aef069c44c01bbf1060fda638076bfb1e81064075177002aa2586a56ec41e10a60aac910a5f82ba217e075b9dae1528106cac012b1b00f5131079c95d19b81bfc0ec0601796a8002ae3085d8edc3a96e05b0034297a0adfb255086411b20a69c6a4ef42aa51680aaac5f4198712512812e175172074a8032508410a007ffec4209042aab06d94182e1a31e300da874041903b698e016a76b1173075a488818650b6d85ec4b040060182a7f16206ae41ba11c1ae906116107b07ca47f45bc293916716307de45e06b8283d17507fcc500a76240429d842010acf47a01ff3081ac19b60ab060e87f800a4b82a6e1fd1280a0001a0df4292d0a9bc7f04a41fc00a9e84f42aa00acb02b220751b116a0a4d04fc1e83e85cd6ac1ab4)) (cond (Nat.blt j 39) 0x10fc0da85280438c9887e062c03c1a87ac48c1bec0bb0e50b0ec1be9408a879c2c6d0aebc2b6706706f915f802e1c0816c19be0b80a3805d46805dc69c9b07db2ea08641117f47143983947c03fae9e0112e0bf1f5bae1681002c418650f41fa017e430e1d6ec95a044a83007067070bd9e83b81aa42391380fed638075bb296810042210b91ad1e10aa077d09f01d6f5661fc17d1a30a50f2070b1b814c41c6e083c43dc2b3c1aa13e007e08dc1dfd077dc2b3d6ad0ad073f00082cf8002d240afbc2ba90a7ac06c0255094123b1be23f06ea88dc6ec3cc2cf51e90710600ef0bc2c3b07d08cc2c39077b41df7077e41eb10ace42f95841c330a107f97b23e56c10dc854806db215281076dc2b6200b6424041eaf0aedc2a33122272102c01bebda8e95b041c6c00dca86041f800dba548041bf300ba6510459400670e11bf0b3ac8d41ba0424406c43a42b2d0abe4d00ba732044b05841da812a2c2b7c0adb81d9082017396390b90bb0b20054203042bb20aad8021884c100a6213045c15ba2c91b04406eb01bea0e757a13a065d402e148c10750db85480400a11751b70bf065ca14aa42c10e9125079e4014032e9d411e10abb5b1b322906dd06942f41c3a57406e986981e73542a91b05dae95281002af80ab8848418c29b00aed160b51f30b80b70ab906f07f051eeb7ec95a076bb25e81 (cond (Nat.blt j 40) 0x4a0a8101c3316e12c122621310aa14681067ef2e14424106b001c81ccb1650adc4c07fec2bfb0b95408058e492ac009510304372552010acd17842bec225269b7c954a042ba71ad0084213042cc6bedb2552810ad9c2be512e07b0b95428041ec2be61210ed0f4579d7ecb6a048b428000c1ff20afa0213b0ad989e078878428362ae0e900207fc49d88bcab478400a322413c082b664ac06ed000a222313b2c2076c81c241bd1f00ed2295a95740e8007f82843ec1dec2146061bc22c22800eb9520403fae5410b1983fae1e010b1dc22285701300e52380021bb0f707d110508c0e00184307c1f30f606223f1f90b3f01ba1070e89ac3e01c3c0a7c41df5ba6c85b0519829f2071dc3907dc1c6301f0601f707a0a85428046f57a41b7e0a7b09a03d499c29ee4640e2071d41c611f501d787d41e07e44c49b1a06fe87bc3086f001f40771f813006fe47b821b51b207788a38322a0be221231129001d87dc4bc1b7b0be0f20709400751f612e06fdc8307c872200c3841bf24a922f1271fd0eb077e003b61d0112222901800942130440721f312b0b18c1bf10e106fd0525823223522400ed953043ec18f0087ed0077a86a81c310150095427047e81bf2ea15241508b88c48d87ac7bc49c3a83b01beb2281206b11f600c9423042982a420a70ea7612a972e13d1fa0089d8844883a46 0x400c21b30037c1e2900326900217101c0ba5da40417927c082bb1078981b332691af22b220277266337069bd4b07b8edc1cb600d6516df30b0ba06028f585e003fb154106f26c2724fd06fa43d09a88d0c88cc01bf55fd0a0bd8906fccb803900c42a700d97320429e1068f400b5497342bac078841b2e2641aa2261fb27226333233f06b941a35065a41a3c00c5866c415a44b26e4f906f943ea1ce011320ef26517607bf85bdce5502812fc0aaecc999e86a028290aded290ca029bd1b932a0040b122c0050b01f10041e40032e0003108e00102be300534612c00517d0042620042b4005241cbf005201be700623b0070b19401c8cc01c8cc0242bfc0080aff40201fc7f401c1f828a50060afc00142bf10040afc800c2c210020b4b804828210afdc2bf50afcc9ecbdc8b9166516a0add57a100cbc4af48f8032548c123b070d42930266239078d81b04d99a019fe130178001d81dd007ffc2bff3c663e38ac470afd45a02b731690add42bf322c2702f50afc49217a42baf0acec6cc6e0029084c1))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v326 : CC8.value h 326 = h 1 4 6 := CC8.value_turn h 1 4 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v326]
      cases h 1 4 6 <;> decide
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
