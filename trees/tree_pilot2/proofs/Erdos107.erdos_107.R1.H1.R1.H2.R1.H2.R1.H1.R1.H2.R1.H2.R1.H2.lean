import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,true)],[(564,false),(2492,false)],[(564,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4016100fedc204013f00fedb40405403b2e94101300ecba3040440372e94100f00dcba104013100ecb9304012f00dcb9504012d00dcb9304012b00dcb910400f500dba940400f300dba900400f112500cba9404012300cb9870400ed00ba9860400ff00cb9750400e900ba9760400e700ba9740400b100a98750400f700cb9670400f500cb9650400bf00ba9640403c0326184100d00b98610402c02a6194100b00a976504006200b876304006000b87610407802a1d84101c07b0098765040681e40261d8c1002fc032e54c1002a402ea55810029c02ea5501001c40261d5c1010008765704038021d954100c008765304007d00ba9440400670098747040065009874504010021d91c100000003c1008764504006300c654404006100b65440407c0299510101d00a65420406c0299500101900965440405c0259500101500865420404c0219500101100765440403c01d9508100d007654004006e00cb9330406002ea4d0100000007c10098723040100195098100000013c10065422040063009432204006100943200407c0190c90101d00643220406c0190c8010190054320040000005f0402ea4581016007421304050019084c101200542130404001508441007009321504014024c84410030063213040206004321204010010c808100000027c1000008f040000007f0400001bc1 0x43fb72e01009e43fb72a01009dc3fb72601009d43fb6a601009cc3fb72201009c43fb6e201009bc3fb6a201009b43fb66201008cc3aea6201008c436ea62010099c3fb71e01009943fb6de010098c3fb69e01009843fb61e01008fc3fb71a01008f43fb6da01008ec3fb69a01008e43fb5da01008dc3fb6d601008d43fb69601007ec3aea5601007e436ea5601007dc2ea61601008b43fb71201008ac3fb6d201007c42ea61201007bc2ea5d201007b42ea59201007ac2ea55201006e836d95201006e032995201006d82e995201006d036595201006c832595201006c02e595201006b82e195201006b02dd95201006e42ea60e01006dc2ea54e01006d42ea60a01006cc2ea5ca01007a43fb58a01006bc2ea58a01006b42ea54a01006ac2ea50a01005e831950a01005e02d950a01005d81d950a010068c2ea4ca01006d836d0ca01006d032d0ca01006c82e90ca01006c02e50ca01006b83610ca01006b03210ca01006a82e10ca01006a035d0ca010069831d0ca01006902dd0ca010068821d0ca01006803190ca01005f82d90ca01005f02990ca01005e82190ca01005e01d90ca01005d84c81950ca01004c029950601004b81d950601004ec2ea4c601004e42ea4c201004a019508201005a8310c8201005a02d0c820100598210c8201005901d0c820100588190c82010058c03fb7101) (cond (Nat.blt j 3) 0x1a9842190403aedb742190403aca9742190403aa33f98742190403a8eb642190403a6db642190403a4ea642190403a2da642190403a0ca6421904037ee96421904037cc96421904037aa9642190403782b398642190403762ec8764219040374fe54219040372ed54219040370fa5421904036eea5421904036cda5421904036aca54219040368f954219040366e954219040364c954219040362a954219040360985421904033e9754219040335fea3219040333eda3219040331fca321904032ffe9321904032ded9321904032bfc93219040329ec9321904032732bcb93219040325ea93219040323da93219040321ca932190402ffca732190402fda9732190402fb2b798732190402f9fe532190402f7ed532190402f5ec532190402f3dc532190402f1fa532190402efea532190402edda532190402ebca532190402e9f9532190402e7e9532190402e5c9532190402e3a9532190402e198532190402bfa65321904023a279a98760904023827798765090402bdcb9530904027398743090401f79864309040163ca54309040161a95430904013f9854309040269a98720904022826798762090402adfcb91090401a7cba61090402a9cb951090402aae9421090402a8a9421090402a698421090402a4a5421090402a29542109040279e932109040277a932109040275953210904027b (cond (Nat.blt j 4) 0x1438eb87649040436475d987649040434473a987649040432471a9876390403b3dcba5390404b5dcb95390404b3cb97539040469a9875390403abcba65390404adcb965390403e9a98653904042246198765390404a7dcb94390404a5cb9743904043ba9874390404a1cb964390403bda9864390403f64359876439040327fec5439040325edc5439040323edb5439040321fea54390402ffeda54390402fddca54390402fb36bcba54390402f9fe954390402f7ed954390402f5469cb954390402f3fa954390402f1ea954390402efca954390402eded854390402ebeb854390402e9db854390402e7a9854390402e53f198754390403b03efd9876290403ae3eda9876290403ac3eb987652904032dedcba1904032bdcba6190403a63e5a98761904042bfcb9519040429dcb9519040323cba7519040425cb975190403bba9875190402fdcba65190403ffcb9651904033ba9865190403743b398765190403f9dcb93190402f3cba73190403ada9873190402efcba631904036a3a998763190402ebcba53190403a598753190403a398743190403279864319040273ea54319040271ca5431904026fa95431904026d9854319040377a9872190402fba98621904033437398762190403b9cb952190403baeda42190403b8fe942190403b6ed942190403b43b1cb942190403b2da942190403b0 0x156b5aa876931b0405a8872931b04052c862931b0405ef842931b0405ed642931b0405eb542931b04057e879541a04057c879531a0405e5429531a0405e3428751a0405e1428651a0405bf428731a0405bd428631a040531768531a0405b9428531a0405b0532761b0405b5427651a0405ac327651a0405b1427631a0405af427531a0405ad426531a040434543a90b0405a9421a50b0405a7421a30b04053a987a10b040538872950b0405a1421950b0404ba864930b04057d421930b0404f1530876910b0404b4862910b04052c879320a04052a879510a040528879310a040571421650b04056f421530b04056d421510b0404a8edc97690404a6edb97690404a4564ecb97690404a2562dcb97690404b9edc87690404b7feb87690404b5edb87690404b3dcb87690404b14f0ed98769040090d804ae4ed535cb987690404ac4ebea987690404aa4e9da987690404a84e7ca98769040429edcba5904052bedcb959040425fcba659040527fcb9659040525ecb9659040463ed97659040461521cb9765904043fea9765904043dca97659040474ed87659040472dc87659040470eb8765904046edb8765904046ccb8765904046aea87659040468da87659040466ca876590404644a3f9876590404624a1e98765904046047fd98765904043e47dc9876590404e3edcb94904043adc87649040))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1876ba3b0405b2854ba3b0405b0854b93b0406ee85ba93a0406ec75ba93a0406ea84ba93a0406e874ba93a0406e65a654ba93a040671876a93b0405a2954a93b0405a0854a93b0406aa987a63b0406a8987a53b040667876a53b040578954a53b040576954a43b040574854a43b04063f67e876953b04067c874953b040620864953b040639678876943b040676879653a0406bcb9ca62a0406bab9ca42a0406b8b9c642a0406b6b9c542a04066c987a52b04066a987a32b040629668876942b040627666876932b040664879652a040662879642a040660879542a04063e879632a04063c879532a0406a363a879432a0405f9768542a0405f7768532a04067d5f5768432a04067ab93ca1b04067b642ca1b040679542ca1b040670932ca1b040675842c91b040670b93c51b040671942c51b040568ba5c31b040666a32c31b040664532c31b040669842ba1b040667842b91b04062e43ba91a04062c66342ba91a04066142b961a0404e8543a91b04063d842a91b04063b542a91b040632632a91b040637942a61b04062e732a61b04062c532a61b040631942a51b04062f642a51b040626932a51b040624732a51b040622632a51b040627942a31b040625642a31b040623542a31b0405775b6876951b0405b4872951b0405fd842951b0405fb742951b0405f9642951b0405f0632951b040 (cond (Nat.blt j 7) 0x1cbfea9a040060eb2ff6a681001838dcbea9b040060eb2ffb6281001838cbfed6a0407ab87fcb6a040770d97ec6b040060bb2e7a9ac101db365fa9ac101e8ee1fa9ac101e86e1f71ac1001826cb9da6b04077dc87da6b04077bb87da6b0407797b8987da6b04077787dcb6a04077587dca6a04077387dc96a04077187db96a0407367f6b97ca6b04076db87ca6b04076b7aa987ca6b0407bc76987ba96a040767876fe5b0407f0cbfed5a0407eacb9ea5b0407a0987ea5b04073f876dc5b0407e4cb9da5b04073b876d95b040778987ca5b0407beb96ca5b040735876ca5b040733876ba5b040731876b95b0407a286ba95a0407a076ba95a04072b876a95b040768987a65b040727766876985b0407acb9c874a0407aab9ca64a0407a8b9ca54a0407637a6b9c654a040761b8c654a0406fb876b94b04076c87ba94a04076a76ba94a04076885ba94a04073787b654a0406f1876a94b04072e987a64b04072c987a54b0406eb876a54b04072d98a654a0406e7726876954b040729724879654a0407276e3768654a0405f4d54e93b0405f2c54e93b0405f0a54e93b0406bb876d93b0405ecb54d93b0405eaa54d93b04073cb95ca3b04073ab94ca3b0405e4954ca3b0405e2854ca3b0405e0b54c93b0405bea54c93b0405bc854c93b04062aba7c53b04072cb96c53b04072ab94c53b0406a1 0x100b984006e36952811726fb6994e4132f0765308042e5d0a01eda5309065d294ec1001bc186876558598186a45712c32a5407fa3a566406466c6193f43e207067200cb87605667f6a596416f66b8794981bdcf10f01c95914f8b8da71b1c49c07f73a20fecb68043fb2de010fecb88043fb2d20137a74614df0b0d1481a5351bc5acd952106a73743706d53f5392be5575b2f6a1e8112100194183e6e316273b28bfda643904bfc4ecc00dd836673cfccfa42c0186073928513a1202c92fe0183751403b6a5416650fda98804fc0f982b4183d7361c2e1d52011360fc1c52fa014371373cbd984a0467418366bb13a733cb7da6b07b6994641eda643904bd44c42e1d0a0101f90dbce000002f04025d94c1632f6a6281eda965905af9a8064ee5dc91091a52c5262ab0ba864807b6a54641da8e96b043b03f6a1e0100183c6bd009632107b6a50e410b76328046e4036233677b63962d6273672cfbcec4d3a962f0ba8728047d4fc094e40b9420805adc79aa5354ec10ba762804e00ed955050a15e002a551011241eeda9530904a426530a0403396245fe33e000003f04dfc2ea1d2013a6624dcb765904f8d8b4ca9dbf2db652c1cb7d94b05bb5b9cfb46982e9d92010b76428069db656c12bded95319040760dcbfeab04006199cfb2ffb6a8101cf372fb6ac1001862060fb2ffb668100183c)) (cond (Nat.blt j 9) 0x47ec3a01abb2e196415f97f106acb8d54b05ef8e6fc243a01a8ef76a54c6412e22a266b0608ea1354ec1a86d53b042ea10a010b8632804da0c9944281da9510904042927dda86439043b819002a54d410ba862804fc018c1936a4c424136d002f3b6a54e410b927773870d8c03f61018a96f75ad6eb0eb060fd09c7a1b9c37b70b307c13600da655041dc1e81e000e906389efd2dd095b94fd002e5d081062987956a0186877c6e86f41e91bf1e10af5ea00a5423044d04c803a9954157c6ea472e3a9ac1cb8da4b0765ba96c14c2e108201b7d964a06a590824101bcc1837683e802e590810f874280460bd062d9dc4183d3f94a71b67b3a96431905ae01d0c4201328b64da3b07b68c424101bb135a245ae1b902891f10faddb656c142f1706bb4b90fcb8780402e1c88127a1b400cb865042832faa62817a90076426042e190a0100b862206d9364ec123a0acea9531904ebc194c4201076210807b64c424132a00f85a80ed5fe9100cb765043f2d8a010fcb638043f2d9201060b1c9002dd888100b76320402dd90810fcb868041b0183a42816126123f061986841b92d9a997a16f94f15a0036551411f60a50ba7428072df656c169da69d364ec10b7542805aad6b569c2ea15201da8e95b0406703a5070341e818736f87ee7707c1841869171766dcb74390402e5d18128eac3f2e1201 (cond (Nat.blt j 10) 0x1195f5aa43941e0ce8da1add6acaa0f06c012c48e4695d0cb87180432e1ca010cb874804032e1d0163c0cb742804c0cb7648041c41a832dd86010cb76380402dd91815613623304662f86b70692e42e000cb8440432e10a01060a4e88de8191a11093b6a14e412b90f300cb854059f5e0128dbe9531090550f10018f6064895f832dd520106c17433413d1341367b51780b3222238164eda9509044dc1f4183e4353bf643951b04bc0fc0cc032dc82010ac061c3b54c4241b7d642a06d9354ec10cb6428045ef2dbf96c1d64e53b07f94c82410018ea129063e05a45b43082a07dd5801c88f418340018e9474168063dff2e196415d3832ffa62811721261287e5063cd5bc495e8c7e85a84b45857e57d57cd4ac8e88c32e3652c100e95450418297fd13c342ffb6a10e410ba8538042f018999d78d58dc84ee02ec190c4201eda9319072df616c1fe9310906614c42412a527f3d89d4c6810cb5428042d8842011b0b6d542a048cc00e8b6da84a0490cb760805ba4ba908032d88201664eda910907613a4ec133bb6d842a040062c90f43c418e00658819355fe5b8683d07846ffb6a196410cb7628042fc0062bd0e9c8dcbdbe50b9c841e83f2dca010fcb748043f2dd6010fcb7680585e1062f418550e9062e43a95c538d2951cc1a51dc02dd94411b77220c87428053fc1a01a72dbb56c12e1 0x46d41d94ca01349c49bc7ac523d1c18a26764e34e10c87328042c4e8adf61928177ed86ea5b040102aca008b1fdd78c6b8187d26ccb8da6b042a432e14a011c0536529067e42e5d52011fd065c418712fa2ba63b0b98428065d6986c14a8007e819f3063c0784bc418e6065b84c47801c12d46ac6a4053322a065e48908a1fbc1823008752405ed1a98eccec402e1d441068c5cb5cafb6948641fea521904021d09010074206044eb2df696c12f32eb0cb7408044bdef44c431c842016e6c7d642a042bb593a8ec12270019791f81fc4f8064f46dc19a51b863f5b15656215330ba754804029d94410721ac1b70cb8708041c81cc32e1ce010730743b47376af0a10750cb732806df6a5681b7da94a06df6a4e8106b2e4b7d954a051acea418ba1330711bf06892ddb696c1b7da96a0403b69441ed9521905d4b9482e590a010ff4a21e73683663080614203fe943a51b06df699281b7d942a0448b69bf96c1d94e53b07f94c424100014c40c10e4076310804df7b658c641001bc32dc860100742020508d09944281ed95109040ed96439051eda53190403694cc1fda53090403694d410fe00d9537052abf68c42410fe0fd962a31b05092df658a810b721080400095320040254c9c16e63e500a932305bf4ca83faa6201eda510905ace59294ec1062a02ac03a94dc10bd364d96e53b0404f3)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41ac3f21d201001879066ec03b6e941061d818aa1f70601a2339001a2b00edb95041a09a09a57cbb6e596416840688c5797ac366d12a2a3cbda97a045dc00689c997b6dd9641068803f6e1a016803b6dd41068c1ab0cdd7f098c1aa9065b8196626d068f0ddc1a3f38ffda80f00a9655041a29332c6da95a042a81920dbea87a0499c3f6d82010fdb6280402dd80811ee56746343116aedb84390461377296717abdb7e94b048d75e93b06a13a4ec1064e02dd4c60119bbc4884e00c6d754a04036dd5c16601fe0fc12247ddb7e95b071b6a1281668772dafe98a042e950a01137660cbfda5a04022e0cbf42064e8d8d9b19a052f95400fdb76804bed5b5017b0932f729a905992dc0067b58c48ac18a922c067ef6faa6281edb8659045cc8ac32e19201009864105cd7aa590e410c76428071f6a5a8100ad8bb21ee592815ee0bb015888dc1a30063ac18b56819b7066ad5c4192d00a96570499d891d90900eda63076dfa9ac127327d0fdb7480418ad16c6f71375fd32c063edcddcd4af05c61ee55281c7d964a043f6e1e01726db8ea6b045fc00689c192422e0668bfa990e41fea651907fa994e41ea6fa5b04c8539457a2063d86e46ec07ff5340609c1863060f41835060a449c8d1d229068901a220649418bd0629c197d5653418ff069a48f019bd5f7a98521906a5d48641287 (cond (Nat.blt j 13) 0x1170191e118002a54cc1fea53190403a94d41249816bd7b5112e26100a9313044f85955a090fc00fa419e07ec6ae73c067d019b20076436071f655281c7da64a043092a82dd6a94a04c05a407e8066bb1f69528113822a16822b13a13cfea5309044f08b17948e88e55844f83d71f658a81017b4b881abb065d83941a625fc066e0bcdac02d42b8c84cac193c243fae1e0100edb870466aa3b9066a1f894b418acc7d864a047f42f403b619410ae064e9ed088c2c089036e1ca01fea310905da83bc3b43b802bb2a31655760bc72b064dc02ba06ad4321d5201723065b42f01a390a47e738bf0de80321d1011bc0feb848049895c9ddea59442410c842080509d44281017ac18ab067b42ad4062b419f55818a95be062c418bd06395534acc1967064c42d81a330689c1f9f849403f6e12010a34002e610817710fc842807236552812aa10197b089d07989d48f15a88f48f88fc9800065e8ab81a22146b879ddc871b2c74d53b04bd9ffc2a08e803a507b7b033500aac1aa4066859e419ff068ac193f0628c19e53018a5067b4e062856d818b55bc2221f623d00fcb74046a82acbc478c02e1d0811f90648ddb4e89dfc3f1d0a017aa0781e60018a1067a4a061f49c43065f4e99aadaa4cf07c81e09cc7f8036a54c11a833f001a31061fc19e72702418a35f9061ec500dcb81041d403f2e101 0x106b9419e1069dc1a75064f4bf42d403f72d81064f81aa013e0e7065801aa80e9065e03c002a615410679c19b3067bcd9419ad3312b37676e94203fe260cb8d95b048a8da8cd88a1d91cd1ff8036dd801069bc1a3122a065ec3e41a2700ed7530403b5d5c1242e14ca010c36dd8a0123c0f72fa2e32e5061bcb90067506c941936069e01a6c064d0bd04d82fc19707f04fd062881878463d85e93b071b615281061b12d71b550a81c6da85a048223064909940670064c41a730699c192f2ef0a700fdba5044c02e4196a0638018b80095323054ca442c1064a88836a3e56c1061bc8b43b8bc08b95a08cb1b610a817e60c621080400f5060a832e18a010c183f4300689c3dc3c71f6e1a81001ae77632f906d9031d50a014f34f77307367b8c76d95b043b83cf1f6e16816fc73a1f74f90c8542806a54c42410c76218058a14c6815a7c85d93b049f407ec06706b80bc01aac3bddcb86590403ae18c1182ac6b403b619c10db74280434e772a00a954304689be4006aeae1ba96c100eb86504ed5b88182c3fd067d0f065aae3aa5a81232ffa9a81dbfea6a0435be7e326ec7db64a0528c19e20019ef0bf1b80e0b64e53b048b76a7f96c10619d38004e1fea943907faa54241fea951907faa54e41ea9fe5b04197f5685624ba5e01220618448c6c807b67fe3ef23f06799ad0ae803aa5941)) (cond (Nat.blt j 15) 0x51065d81ab80ff065e01ae01216a9065f019a876e06dec6881b3238df81b387b86f26f433222822723622b2a143706d0a10a00c0195080118187f001b2806698197a065c81aaa332174065d81abe0ff065d01ab60fd6a776c06de46801b3030df02f4f6f22256f033022943506b07f23427f06ab03a9706bb0e84029d94c16bf2253660ff0641bd0ba642804580d841d699394ec116d3aa13e0a11602392ae063a5588006c901e158cde1cf1fa81926363065c01ab206a98196e32e1700f9065c81aba0fb0e606688186067763b1d3fd4855841aa206980031d91010b007e0b3db6fe5b0418e61bd084f419e23655ed00196d06abc1aa3065accac5b43d8196f06adc3e0197f362061af1f6a52811641bd1e51f65e55b3c7d942a0469000a52e50a61f3001a7f0659cc9c5a42c8406a842fcc065a41aab0f2065ac1ab30f4065bc197b33b7a3068942c032e1520167feb8fa5b047e4186f468001a7e069f019643240bc24196606aa05983bc196806ac03c41aa4065b019786a114436e069a82b4c801aee73c00feba504ed02cc5b8af419e77374660618c1a35fea5419044f0aa800819690e8069ec1a7906584c842e460658c1aa51630ec065d41b2512b230100065a039c196406ab01a7806580c805883b42e01a60068f9bf11a7f6e1924133576b08390006bc99fc19e406bf9df002619541 (cond (Nat.blt j 16) 0x13af16875606f847a01b780098543041d01b7d00b865105e98eb019ba06bf058c5941af8067b09b09ac48803ae1d010629c1d43add0a011c41460c19c1a403ae99c11ab0f0001b6a066d81af806bb019b43741b613f067a0e0be4bd7a2171db696c100eda530419b606bf8e9c5801ab213f3a31b00ed0019e50689c68870018a01a006467d06a8831d08201562064fc2c00194c881426310a0431d8ca01060c8006b8c19ab36b06bace0f50691c8f850b54b406aac19ad06bbc6b44d819bf4ce90ba83818b15802cc3a190a010001d90901061901bee001abf0669cd9c6a4a00edb830403b2e0c106afc3f41a81aeb067841b61067f402a5518116906e8402a59141065ec1b2d42a3ad2380eddbeb87a04036e1c8146400feb950436dd820106b066e48d99f8183b57a568779065a41dc18e3069dc1be02a2156c01d80066801ae206ad8197e33e1a01290669819ba0e96cb069f81a7606e85cd129c1b6f46733c7ac06ce050a876ba54a045884c8a9018b7062c58b15e18db8e95b049cb1b6e12814f4001ab2065e8ce85f039571c1a7a73222d06689cc0ce01a7206dad28d29dcd81b7d065f01abe125065f81ae6127066b819b6181cd0f44bca849e803b6a4c15745626780639c9ed3d93c96c16e09d08d402e1098156f23600854270402e14941010d8285e9dddc880006ab019743341760bf 0x106c9819ee3ae1f017925fc8571ef01c41a862a27d3dc02550d417e706284b883b81a2906806b941bbec6db85a04192427f067c01b38179067d19cdca14c681061a4dac3bd4f83ac0067b81b3606c8819ea3aa1ec177141be1067b01b2e1757ee32b43b069b81b2a06d084d02a1fb0cc81941a81a2406627d27e067f8fd01bed06aa01b747be062896bc1aea067801abc225064a1f884d87904dc18ea227226001b7f067a4406f8019eb06cb41b213a91eb1747ed32a43a069b4025d95c1067c10ed1ec19ec06cd05d41a3646f4a71bd3f206fb41aa606d984e81920063d0183c7ae1e1d97ea5b04bd5ab1ac8186113c105065dc61ed064f47201af5001afe06798e981a41881b2013e0ab067a01b2a1e8171067a81b3217306c99bec19ee067e81a340600f04ef06fb483f01f312f06dc01b644e90a427a1e31bc43142f439069a84e0bd0183a7ac6ab6b106180025944c113aa965319042194ca01060c4197387b953a047a01938327510a071365ce8106bb80643a53a01abf06bdc19bf37f1e106269b089c9f067e56b86001b7406bd819be37e1e0067881b2a3b316c3b2068c019e673c061681af81360a3067801b2246547d47b1b07a0060abb6e946411302eb56e63a06aa5a989e612e58e81963a51b04006dc01af406bc819ba37a13207f6ef06cd140e44e33e906a7281bc066f81b26))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x48981a71b76dc5b042dd902010b762180402dd8901060c41a4af400d7642804035d89010d7621804182d0d7210804190006fcc186f24efd094fb7dc85a041a720fcd7ec85a06ddb296c1ecfa98a04fbc03c29018e8061b8186c5f55f3070bc1826535071f01a3a071e01972063c81bee06d881b260618019645ad060f801d8c90116b560520061a41bfe0dca9880435d50a01620932a10b0773aa6281466edca319041a60060f159fb72842410dcb87805db721681b6dc85a05894de81a64069835fb2d6811ec56400db8560436d50a01001b2006cd81a320688019fe06d88ef88806a42841e9900a543504182154ac14066d41ac4726067cc7b57b1fdc300a95370419be340068dc1b33067eceec7f41f81d960819f106ad50481dd32ae5f00688c1bf2067f41b3f1a67ff33c46e3b94be1b03223f95f24f6002441b32067e8ee87f01f41d5207a068d01b6016407b07606889506fc419fc06cf8695ff8ced1b4ee01b341720bf068d88d4d4bd2b13212fa7f4062d97d578dbe41af20f2064f819e40a02fd62d0f1001b31068b419fb06cf419f93b91fb1a451ff500670fec768041ec1d100cb87580418352ab0639c01d5098107100c742404031d490100c76240429f1f6e12810f15ed5bb4fb56b064f81960565c7ea95a057a01929008590c281067ac3c56e0006bc01a22067c01b32 (cond (Nat.blt j 19) 0x72990c241643a50b06e3729a81edca5090400a5482060d114c1a7267f001c650b20a442e4528c1ac1c7300a8651041ae04a3382e550a0167c7f93600d87218054cd5a54f418b4062aa5a950a8166c0b9621804300dcb82041ab303b6e996410ba62180402a589c1edba50906486942c10db9218048c000a4062bc18b35604e007e0028c1d4ffc01d884810638c4b434af68414182f06ab51cc1b2d0608c2e1c860166d062a98ac18b2197fc18b0714ccfc81d41a703f6741ab806ad1e07126946020b06206377124a44006dfc28180d8542804021508810b8542804182a06aa11b81b28070f81bc18745a30ae062a018a61a4627062b802a55141068ec192d5fa062ad4e1752e07036e3240734b8601ab3645e8187b076b86ca5b054cca80fc1a34fdc1841a6a06b2e043a06ab898c36e10a0111b71daa0864c2c1b8ca42a048001b760095433056cae1328ec1d8ec95a048610c281fec94390436e08601b8c942a04006f07e0c6b019ee1728ec116e0a10cbc45101aa101bc5bccbc036e18a01b7d862a076e3a96c1069f40069062a83d1fd81a7443a00a9856041ab752e681c660098541041a285f35e7061c81870061e01876061d148c036a54414f869d4a200dca53041a7cedca43905e4fc061dee17292c13b80dc87280403721581395ffb728c2416002a4c0c117c7376e31ddb6e1681 0x17240740af2723e21e63a10a36018a72e34f80db97280436e50a01064bdbd037150a010b10d9fc8650c281079140133073061216530a05ca54c6810872108040082b0efdbec012e07c065bc6e42bd4ec1c2b0e60b10b2063e41d6a17e062ec1b39073bd3ffb72e16410dbe41936234064f9aac193c47e12106d8019302f50b30b44600e2008643105ec82e09a44900061a44ac1843f418818d3e8196c1b60ac538070a018f60759c5ed3f03901cec07b06ed94a42ac1a51f802e1c901275062c418af0dcb728041b320f93c3f6df2a5a8106bedca539041d3b729464100dca550432990a010ca6328048f4eb61d294ec1643a51b04da885d0c28146d0b82108058c6942c1829531a060a58c6812999000fb0ed4801d48081064ec6941ed49c1bf7063941871ca95209041ba6009542005ca50c28106eb13cbb2a50e416b6fb2a2810feca88041b270b833a53b714c641dc5ec3b072a590e4146cfec310905ca590681a94c31b050594c281729410a04006fa83ac2f401d949c10075420052e01a81be6064a85d12e82881caa641962069f80150c0c1436510a041aa206a990f832190a016b2009542207b72196413740640b87208048b82881cf706de01a6e1b716c106dffb714c241edc510904987ca64a07b72996410b2060d6a5314ec106da9ca50c681a93c51b050c5942c1729310a0400b8)) (cond (Nat.blt j 21) 0x59b01df31f3872a51b0400758c18ef7a26fa07b07706b95ad81cad7627436e192015a006ef85a01d700ff064f01bba604981cf80dc954804193d601cfb0eda9880436e55201063fda073cc1bfb068955f9cf21f6e5281072f01be2201bfe6dc6616f300dca5105de12f81a41b754337b006091fc1fe04c59fa12e98e811a3071c2e32a5281d8ec94a07b2a59641fec9659048015d41bb3067f41aa1069fc182262806dbc5f92e2e1b14ec1b8ca96a043618ca01eca95190763b25a81dbfecaa07fb254641001ce3009642204196e42500db964057f901743d3b80074b018b856a06ea04c81d3a0e9064981ba400edb94043bc1927073843f726201063a836e5d20106000db97404036e61010fdb97805a06aa19e41c70067b01b285652be063d17dd8b4ff43b46d36ebf96c10dc96480436e5920100a95030402a544c1069c41ceb062f5ad9fab6eb952c1b64c53b054b09c81c2f15d061c8183a407e836d90a010e1476fb29a81724feca4390405ec729631a04987ba64a047d01c39087420805af4025d0cc174ba63a04ee9eb5ab419bf71442410db932804c429310a05d9007c02a591c10a37a46a82400618d886942c1060c87a870a7a64c53b05a95bcc80b7001ced52b0f3073ec2a81b69062b41925065ed4b07942ec1c370a83018bb062e56f97d02dc1b610b417bedba539076ebb16c1 (cond (Nat.blt j 22) 0x418731c2e9cca01008732005498a653a0663294e816c498d629cf186c1001967229065a01ca400ba864041db72b562f0678c1d29079bc02a194c10788c2e6152014266ea008752605ca50c4021d0801063a81aa57a65c1c710659c1c27062e3b69d4641341df5073f019fa0789c1d7e4300c9754804192e0dc984806616986c15e90709d9b01a67071e4186206cedc6109069d7186c10dca738066329ce81edca609042e60ca01751a60b04ca144281001d24209060e401f6071bc1c7106effb7298641b8dca7a04372a520194a653a054c9842c1073f821cc8201b4da73a041b6000192d5f56f20db9848041d386b13f9062841c68075a01def063efb6e986413f73f900192a00a651304029d44c16ed6ad3f5061f40064981d7b1e866c06b941d7306b9d6f41d77078ac1d335b95ba06df49d419696a46a2376070dcdcc18ee064c7b6e546411612283b70dcb848041860962a51b041cb80087426042d472ea52f0a073c74b963a06dd314ec16682250ba233431931a50b076e794ec172b931a0401be060d16bc18a4060e9d2e58a81220070b8372dd20100db744042e58ca011fc064c41c79060a01ce91ae0fdb4ca63a06df298e810dcb4280436dcca017ec327610a06586942c10018f2063c41e81ae86b9072c0bb5d94196006ef96901be27018056de95bf41f98116ec36e1d2013e6 0x1078c9cb5cac1aae26d0dc8748047e01b3f0b742080402dd5101141ba577607642080402dd910106db48f83800372dc8143507280072cb7ca95a04372dda01009a41dfc077e89073b81d720098657041b7f27e06e85a901c6f0db8548047e89843f72e20143cdcfea9a044850fc192d74b652a050e02a436dd5201b75ca3b040065fc19a0261078cc1d62072f01cba074e81ea8681a38077c1b07994bb81e3d6680747019fc0669819a4765725072b81c6846107190846d62a741d267818f50649c1ae245f8c18ff1c1b41b837f29d4c64106b48023f065f4197e072e98077b8bb1999d8c606a981d6007a999078eda43f7236d1adc141c28427610a058f419a3072dc1a81b019f9064901abf7e0063d8e0748c1e30074dc1a35079891e8806aec18fe94a732a04214c82010a800197923b065e81cb6501dea2e866273f467541e375819f6074f01ea243b6ff5d8064841abc2c18f900b9844041cff065fc1aa106fb41e2c074cc1a31078f890ca754807b729da41066061e2529d4e81636063dd4c5d82c10085322050a0c42816e60e986c1001970065c48c81cad2c1de12bf639736078901d2b068a41e36076b5bd90f818e643f44193e4819ed074cc1e79301e2e350c8e3c18f806acded018ea985a63b0418ef0639d7e81901c3867d065d01c34071f81a7e3c19dd4e986c16821d4ca01))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x42a9db82a400ad2ed06aa019b3281a2e7296be075c81e6806ee019fb62d00b764704372d9201066b41a304fb299464100a6515040298c4410768c1e6f4ba06ff41deb07cbc1eeaa96521904c80c854121066bd506aa8214c42016af0d875480419fd73d2bd65c07d73f01ad41d7f079ac206507594bf910684800a300a6535041901a019802e10a1076d01a262419ef06889bf5ac81d7c078f19dd3d45f4361d0a016af678974a63b041f300d384973f737081e8e07580181e621641be8001e652f814007d078e019eb673675079912bdab81d62071aba94c82415fe0644b074b953a04f84007a2ba067edbd81d5cc019e8670067ff6fb2a6816aa075d01e604ab06fb81d3e078d01d94c60173b2994e41009653306a594c241009653506a58c424172b066eff7294e411a3352b1298ee08edc953906df2552811a800b972205cad8c6811ca98fead9728ec1db6ea3b041d23019f01d6607899c9659728ec1eca31090418fd972a31b065f2952813002a66e2061077dc03fb29410610fec98805bfbb2594e41001899cc1d3d0678fb6e58e41db9ea6b051f7a994c641ea6530905a425310a0419a50dc972807a98c424116c13501a66b074d41e2146c06ebdde91c01ba3db9ea5b040068c41d753e3470060eb6ffaa681dbfec6a041bb1c64ea3b0400778c9d01d7d00cba5305abd9e89a81e34 (cond (Nat.blt j 25) 0x52b8025945413c5d5eec3d85da12e54e81079a41e2100d874405ec48d091ac1e900c965104e965ca1b042d0cc3fb19464100a6103054ca842c1db7ec6b045fedf294e8117d003c4cc41db6303b4d52b5250ef17c36e17db75c91b04025840c1edc9109040069b03b4cb41eb447f36606e901db007bd81f2b1283f0072e81a6e7696fe07be01f316f617c06dfb6fb26281525ec96519059b54946ec1cac0e71818af0fdcb480473c1e37367003a41a6832906fd81ef207c9c490fb1be94ac1cb6069b01d2c067adbd81a6a76507a901eb007bd001d90881067c81f2c075d41d2f00dcb4205de5bc0d06de01df218d811e55e11ed9b41bee127edc951906df254e81b4c953a042dcc4201078c01ba23602003220e20768612594e81062dc4846068b4a071d3a9944241b4c973a04cf01e2c002f8bf81a6107485bbc19e06eb079e41be9078841f6507c801ea5072bc85291a94ff3801d4c80107491dbdb982e1cca0100b8744041abe06de819e3335a65310904607c075e509cc428177bdc9ea6b058f83e01bbf002dc1a3a073e9ba019b96e476b074881ef9068f1dd4032994c1372994c6410feca980419bcfec6539041ab47370d975480400b12f106ab019b76e2066cc9281e6c06ef01a3272d07bcc1a36067fd94fc205075c81cae7729a814ed0722e8066e25d728ec106ac83725d2016b7 0x4e89ec44e2df295281079c5d3294e810dc74280773fa9e81dcfe97a069d3a4ec1072f00079e41ab84b437b0ca5428041cae061fc1e76064ac3294c6015e9064997a9dfc183006fc41f390779cbfae32952816bd067c52b026aa6ab07aa0192777f12606be85001ab476bea86319061b294e81dcfea8a0437219201001ab007b801afe075f01ae207cc01bac07cc81eb81fe00db976044b8494d888dc1ca54aa069e818766ec079b419221e2089b03f8bd8182a36a012a41b3a1bd073b08f4193f00db8d89dd41be75b71b55e53b10fb269004b41c3a07ce01981f7173e07bd01ee806ac81ab0068bd5bc1c6a070e01d7073a06f80691f841d7828032995410770718c28f29944241073c036e99201077063b957ae079082c841fb06efc007b901db6075c1eedcc81b81bba072f0e9ad365ce81079d4006a982bcea05ec7c819e5ee94e8106ed41e750d9732804e88006a8c490d91cd41a2617b070c41f2f07da001d5088107cb01f6113e426071e01aa477f07af81c2e701eea071815941aa87e57e156e6a31ee1a86c2ac8077901de00e40746a553d06423e073902fc380400dc967043fbb7194641603f018317e1078b1ca81801bb2005801cc1825f294e81ec97519041e6d0b9732804de800fc069eccf1ee9ef81f2507ce84dcffc1ce9074173069f5de1cb41de106e8c1ee307c9c1f60375)) (cond (Nat.blt j 27) 0x10679ddad387fb244241628431a0690f246c1001b291ab5bd07dc9fc818ab17e06f8818ad7e9075c3697a4ec106782df6952813af3b0076981c783f873666cca5310904fec006c9469cf9c1ee65b907db9fb818a717a06ef81fa6070885e05f418a97e5edca90907b72a4641dcae95b04194f941a20067f01ab0066e2df550a817303a9531a90b04fc4fd5994006bfcf841b227e80628c3faa1e0141fa01cad062801b6bdcbe98b05e840372ddc16716736bb00db762041a3f06ae41dfcfea931907faa44241064c4193367407aa019f5d7ea84a04007ca01eb806bdc1afa078897075a1aa8ee81841ca61671c1eb607ac018bf43a062eedb295281065801ce716f00dcb64043f72da0100dcb60056441df04bbea8f95b0559c006bc4ecd1072801af47ba07dd01baa101e3c061d41873074f1f805981cb207a91ea15a86e95b055dcea87a04007d8cec01eff07abc1aee3b113e06bc5edc186a3aa681e7b07dc4cd8bb4e06cede893a803aa54c1064fc196107b801ea07a42ea403f72de01dcfe98a0403fa55410748c36bfaa596414e0077f81a29001ae87b10708c1df9a84e53b06a1b94ec16ba6bb06889af3fa54424100e99eb4df4183e135001ea407ce01ae316568182307bf15dc1f2c7ac0619deb41c7272d0619402a594013ba0ca5328041e2c074b003a5d541078d40254c841 (cond (Nat.blt j 28) 0x100eda91044b6da94a041e74007e18a81fe1112b419fe070bc1da3076941f2fdbea97a042827079cadb6a5681007d41b7362707ef0183c063dc183d07c981dee0748802dd09011e4060c818f407aa4282e3fa081ab806af9adc1861463070ac007f907cc1b7162507ee8183a07aa01be0078f81c3c07ef01fac060d01861079a002a54d8107fc41c6d0af1eb7256737bd075a5ef8600ea9840403aa1541ea93109041db01b30b75328041cb5007b50b57fc1fb4060d01ea206ee81e38070d81fb607e98182e060ec1e6272076da95a04035d888107ae818ed06fd81ebe07b06c0dc7628041bddb2a5681d6ea95a041d770d653280429c006d907997e01fad060b418e6063a16e41f3f181e7b06ecc1e31070bc18b8078f4c067060901fe50718428c1eb90096527046d866667fe0dbe3faa4c241075bc1aa806bf819ea6a73eb0078c1f2206d857d41faa060a818e506407ab002550c41063896d41f3b0feb768041fe0070f06cadfaa568153307f8c1ee3079d403faa541070986c81bf607cc81bac078a81c28062c41e3600eda8106df6a1681727b7da84a05acc1e377f400eda86041fbc07ed01eb8065cc197b074f2df61528100ed8550539019254edb729281b6dca5a04372a1e01ca4e93b0403fb290128fd42e94ca012c1dee075fb6bf25681daec95a06a1b256c1074d5ca6a1324ec1 0x41db71690608c2addc82a98c0006ecc8d599c1ffc061f01c2207a801db8064dc1873064d41cb60a0b828b1520069a58dcfe428c18a243c0748819a5b85d93b041c6b079add99bdfa94c42414a600282323206ec11c99901ff9061e5df0193200edcb5048a01eac06ff81e7c076d01bfc070803b88a8282a7fdb6da85a06df2a16810769b72ba62c16300780669019b007ac41db5daec98a04046c06ea88b18f81ff507f941ff3061cc192e061d01d397f406fe41e7707ca41daf07cf5fd81ea107dc53841c63073d5cf8024c40c107d88976a06fd818ef6fe6fd0ad0fb7428041ebf071cc18fc242829072941bf90a08d7f44fc1db12cc0dfd41a3e62c629067a81c6b071c41badff6968162a001ff922806e991a12f41c3f07cfc1f6d63a07fbc186f064a81bf30e522107af41d7f075e41d7706a91fd0b0b5641cc2942c42cc3901de9068faa17a4ec173cdcafe9b042ea172a4e810dc854804007fd81ff407d8888c1ba146363507fa8186a06fb818e706494186b074c1bd9bd42941f3407ae01bf0079b81c6c063d4036e1d8107bfc1eeb06100a9435041fea07ee9fa42820071f01bf00be1fa4776a225fb01e7c075e01d72075c17d04d9fb438120ae076a01d6aa74c93b076fb29e81ca8e95b041a41ec0372a4c10a674ca93a0429c2fc3803843881d7d001fe2061881be8079981fe4))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x1001bec26e4ae6a00a0d418b5065c018b6075ec3f84c41f23077841dbf065b81c790a1bde07b849942a41f7f23e0731c607e941ca553f062ec1dad06de018a30bf0b93f10ebdca9109043a00372a54174ca63a044b41ae90ea17e0629d3f1d8f246c1001fa826906f9d2a41efe67b0a0c018b0065ac18b1075d81ebc065a592600a4239542910b041f790087433041ee2203a01c3407ac81cb0064e41ebe0aa076e81db807eb81f300a60670a1dc1b5e8ca0ededc9309041ae20b80ef0b10e300283626506f8c1ee06770a0b018ac070c81eb007d881de8067fc282e07ff81967062b41d72060b428640738019650a1984888f81efa15ad88d8183000b8546041f75076ec1db507dbc182e060c03cc1eb9075061e41831076b41da3061f018b1071ec1f7bb6da54a05dff6bfa568163c0778c026106efd285107af00372d8816720a09c18a7065801fb90a007cf419620a1841ef507ca5ea8f068801c4c076c41db3076a43bedfb25681b6dc95a041873077941d7d062ac1c7507ec41f75b6c854a0439b723a56c10b9b6dc84a04298292a1724ec1081a72069c02b15b1eb05b41a7c001f7806edc8e51e59ac28200628019390a0e83a0186e075e018a6071c01f707b207c881e190a0f01f3c07cd81eee070981ea407288282207fc8187a43f0fb7628042dd8820106296dffa568106dd01eab (cond (Nat.blt j 31) 0x1071d81c7a5b46b106afc1a6b068e4036e15017a51bfdbfe98a044ac1e30078a8a801a2b07bdbeca5a041efb2be62c100dca56076ffb16813b1067cc007088a91391ad8286b063ac19a407494356f063c41cbb0a1f429200f20a28c1cff061bc1c7107bbc1fa10789c19a6063b01db1063881d01ef707bac1cc9ec9e41801a640bf06ae11a01fb50b14aa071075b41e7d4f37b67674f71230fd0ffb7dca5a04044207ba5e00287206ffca85acc2868063a019a10a2881f36077c90130062d81de0063b81cb807ee028b107c984f89e81df8061b41df012e57c0e10a2801cfc0a1a8283a00edb77076dba56c1119f89c01d018e00618a9dba56c1673dbfea7a0400a1b49f12f01bfa6ae0a18c18e3065f0287d07cc41ded2c4ac18b1076ec18e907de41def139275077cc1868a8ec95a041e220ac077901dea128065f418e3076a0287a073d81f225a46a153a5e106acc1bb7068cc1faa07ea0031d5101dc7e95b04500ca851043d438c1ec3a8cedfabb23e56c10ead7ec84a041ab8004d9db29528126b0fdc7680418e3001bf027207ec52c81f27077941de307dbc1f3b0b10726a40a0e418b9070fc1ebd072ec196407ba41974062e81d7f0a1c41ced065c82d43cc566557b0f65315b806aa81ef106eb81a2a07dfc035d5101d7ea94a043df5fb256810f50ef077d81aeb2660e11300ba0ec 0x17fa0a3b0192e0c93208041936068b018f90a39c1d7f073c419e00a08c032e1c817b6062803f721e01061f91841ab206ad01ab600c864405dd418706ed07fb218ee86c1843951b043218ca01ea951090418330024f000af53f5bbc28a40649028bc066f41d383822bb5e606b8c1e6c079a0ac8193900af0235bb828a30648c28bb074dc394c2ad00aed3ec1f70141e2e06e9cc6ed0a28819220a2e81d360ab07cb8390ab0ac2df72568100ca93307b724c64100adc1c354f721ba4287e063f819b9063d428b6074c819b7073881d380a2c029335a20a0801fb0062893b1ae4194c82010648c1ced11cdc6da93209042941f3006aecaa92ed2f038fb72a4e4106de03f9ddc1eb152300acc46e50a1e818fa066cd6f04dc1ab907cc81e3ed7ea95a0402b1070bc1f3867909b8c2878063e019b3063bc19b10a1e85b81fa40ed07d982edac1cc81e3c7e0063a9f901ab707af81b754b877400ac01fef4f06e20a1dc18f707d941c7d07bec1cf90668828af074ac19b0071ec1c7f074c428a90a3e01fad069a81e333d5ec187b6b27e8063f41ce707f9cd182bdabf6dfa96c11e4073d81ec1e360085433041a6e068f01a32068c03c9ea52f0ca84d93b044bc584282db2a128113700aad3ac86bd0a1c818f2071e01ef607ea01e2e0a290a6ad068841a654ea7e30a2a81d26061d828f3066ac1c74)) (cond (Nat.blt j 33) 0x443e40dc93280403254d4106ee41eba06c856c11a9cdcf841a294f556900292107107256e0a6e402a4c54100a921104193d074560edca219050c81ea0069c42868068c41ea207de81fba064f4292c06438407d901bb507ad818e75ac466562733068941a232f8325565068b85ca2b0514f05cef13fd206bf19a93c41ef7668540214c80133623c395001b028fb064e828b16f300ca93104296d42e079f01a6d0a191a90193807ddbb6e8c6417d52e4ca810dcb548045067a019fe06ac0032e94415a442b00ca537040294c4017eb37a7aa0028f35600646c193107fac0260c841064c7b725964100edc93041954c41a23424079d01fac594dcd062c9c95cd4bdc36e0ca0100fdcb406e1724ec11ee1324ec14e006ecc1bf73ec234434b76c95b06e3254e812e4063d98d610a442c1169323b83c91b0406019255283fb079a41a3a0a0c428f542907ffc36e18e01b8c964a052e0ec4a85ef002f1554c4a52b6b0064894951d0fe01e66068dc282e073f05d848c4062b01e3a062ac1abf06b85e8c187e0c1ffcb8ca64a046e90c10ac04d4bcfd81e64068d4282c06b8403aa55410a1dc18ff52207df41fb50769c28ef009843104dea9431904efcd98e227b7ca94a050982e54ca01060fae1b256c117c26e060f06d0052830286d075ac1cb9071bc1964064f1100b9740041c68079c85b03e41d36 (cond (Nat.blt j 34) 0x10ab0ae0a1d818e1142bc18660709c00b02226e107ffc1c2a00293e0a3e82bd6ac1f81a6333947207b801ab10a2a01a7107b88197c07fe81d36065f4296c1428f0073d07b4beca9992e54e810a166206cf01c2407cad7c0186384ba53a07b72d96410a1c4186e0a6070993941ffb0a51fe066e000a3d82ad69c1cfc07fe11b81e81eb0335069841ebc06ab428a4065e01ff6074d81d720a5a16854b48c42872100372610100edc8504bd4a801cfe06cdc1c210a52e6063f07b41b35071bc4cc18f2002a029c296552a00ca9550403b2a401068e91a41eb706aa0287f075b47062ebaa54c241063effb254e41072a01c6a063ec3fb21e01063ec18f6ec864390437218a0116f0708c00a0068d0cad4ed18c1bc1ea52260a19c293d52207ac41aa20a1e4196d07fac1df506cb81b6c06cb08ac1efd0a2b48a613294e81062b837210a01062b81bf407c015e41f4196a46007ab8fb0456d0749803726181068c0c9d4dc29394fe0749d0881a7e0a1d41fe70758c1df16b5570086f45a81ac18f307a8418f222206c981b2a06da01b280a18dfa8af418e5223078062ac1e818ac001ed5dc196800ca957055a829374fc43d07aac1a7c0a1cc1a3c07ab5cf8c8ccc0fa14a41b280086433054853f01c33428530a0654f286c1953a10b055ac007557143807a981a770a1b8196207e80293206a079565 0x10a1ee9930c6c14f94fb06ecd2e800ec5e800ca95304cdfb2a54e4106982e3725a8107ff1ef519d1a019805e40e8075952ac1ef906ba828e10a6941b76064ed5a8193824296d0a5942871672463edca9590440d2a54bc03729901246017841f3e4ef06ec52c558400e44a707bd41ae60a2f41b72064ddeb4031d94c10a680037195414fd0dc642804400380df16f128c1ef106b88ad419ab06db029f60a2e419ad0a19c25b04ff4b64b75294b84b94ba061992f149c182506e98192953c4b34bf4bd4be4e04e14ea06c9000bf5bb4a207bc01ae10a2e01b6d064c81e3407dc0297c074c93ac286806e951854edc993e429ef0a1c12ad3e828784e94ff4e55204f55224fc523521002f92841eef06b8028b706db036190a010679802dd94c10a5e5c8dec18d41ba807fbf61bb16c107cc91f51b363b29a8146cfeca9590599cd801f2cc64e53b0400a4882dc2d96ccd841a6d069ad1e81ee806ae428b0066901fe0074f81d7e0a5d07d41865061901ea0061983063ad3064b5ba42b01cbb071f59b819e3064bdbe82c01c394f06aa4eeeb864390400a59029205b10b533f069ac1d3c1f3061881e7e075f11e01ee606add7ffb71d96412330a5c41a7607b9d9a17d891829650a3069a028ad066841fff078a419a206d89d3254e810c953280457780a2fc1f2f061d21ae54e810819bd0aa4ea)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1019b003b714c10029b93f8005b44f0016c2ba005ad888016a0a00109419a70109003a994c10108819a001084036994c100ffcbd003fe36900ff4029d95c10029ee6710029ed068b000a7b0025d91c1004ec196f004e9dc003f5374002933635001d7200b9824040075c002e60881004c801d90801001d6c00b981204012f4be002a7900321070400a9dc00c840c10029b96263e6075ac1a2d0a79c29a95637419f80e90a0d42a601dad0029909010a6995f002a588c147f0a0ac0258c801076880372e0010b30681803254c41018804901e3106c9828fd075941a27077ac282f78293feca643905394293a0d7e55d019bf06ae428264e813fb14c64152f065e401215fd0c1e2e06c8c28fa075881a24077a029be0a0b01d7e6912c194197820906aad4f028347f50674a000ec535054b40074e43fc3f97ec1d60068881d720a2a01e2c06c841a280a3e13881daa0779990a4e829a000ba86604372e1a0106189a9d61bb2590e41064c2a5714ec1147065c81cff181973301c7dedc3109056ac03714d412ea5b90a0a005f40f70f8074c91064b01dbfca9531904196eca93109052e72a54c241073e4196d071dc192a2cd84c07c981af7067f828eeb7dc96a0428230c19675a5ca86439053ec00f22c1d6f4b507c8c1af40a3ac19bf07ff72e190e41195003bc1968962c31b04032a59c1 (cond (Nat.blt j 37) 0x42a302c3e82962742a721850e172d6a806edc1bed0a4e96b8032a58c100ca965057e98f85997dffb14c241078e00081e7406cd81ea60a6f01a41c350a8b0716c13c07d164078dc0079cc1b3507a9429bb068070d02a2b07be4293d7bc12a0aabdd12b63e0a4d402590801073dc1eac0a789ab59ac5cd9818fc1ed98998402303b3008bcef4022e578008b57c0022c0698c072706d8c072636801c95bf004e4ca6fe5b0404e2da6ec5b040720dc9ea5b0406fedc8e54b0404bca65c31b0406fa078b806f90798006f80798401fb6f713501bd85bc04b5feca6590404b36f3636012c99a406f11b401bc058406ef5e901bb90f801f10608c04ac06a8004ab435012a81eaf01ba7b7190e41007ac1ef801b9978406e53e0007a01aba0079d59004a206abc06e16b901b807a406bf5ed007881a38007843ac047c3e8006fc1ff0006f82867011e4286a01ae18940477eda65090406b55f5006e04d001b70e3011cb2994c24101ac1aa406af5f0006c86c001b1ca951090406ab0b6006b9ea004693b0001de70fdb988040077943b6e6201001de206ab00077841a78001de10db9828040076f81a7e001dbd066e00076f019b0001dbc062a40076ed28c0076e836e60601001db80b98218040076d836e60201005e019f1019d089000a788032ea1c1001db04fe001daf00db982040076b4036e6001 0x16b206f9469b65bb0ec10d974280765bb16c107db5d2594e816670ec63707a959b8006d941b6b071f028a9077c04fa1f7296814f30a6c879800a8d438019c0372a5015ec06e802b790a9d81f6e06bc01aed07ae85ac2bb364dca3a043728ca012c0359090100a6320040298c88162a00da6230403298d4100dca66041be96bd06fc46d52c818bc071c41d3b0a1e01f641d7e0b4fa300441b770adc02a6d07d941ae706b90398021908811b70a8a82d41eb00abd85842ba907d501bef31ca30a06d9328ec106cf0028c4041622071d01c6c0bd0a1e428750a1cc1d6a070884a019b55b35f3964ca3b052e40318c48100dc635046b4564c953a041a4690296f4f1dbec96a07b27e96c1001f360a8d82ec1ea60bc00c5312045c21f715281b7dc54a0429790a5d5790193b6e94ebb8c954a047880341b3161cd02981c6606db53c82bb128807b845f44ac4a81c9cc13d1694372dc2010a5c802e1c081140324c481079842cc03728d4100dc935056b86c479401ea1e207b003181b2a72d0a5a01eac1207336ae141bf30a58019a20f0621063918d588cfa500ab00c53170403c1f41c3d06d906802a34101b2872b7d11a5062069067f592e94e8100d07b070ec2a3206c98296472f6aa06ee41bef0a4f019bf5fd01e079e42a7306cec212f0c5841bb872e001e7806ce81eaa0a7801b41c39)) (cond (Nat.blt j 39) 0x458c1fb766a6af98a310a05e146944a32990c64106790210c42010a59a61294ec1014802ab2070f41c3706dd43fd9f01cf900207f0aef82abb06f942b650a9e41ce6072f81faf0a3ac1b2b071d01b2a0689c007e06f902bbd0aae81fb222507bf82dc2a7812313335eddcc829e4144073941cbd066cd5901cb70a3a828e6078c41c73db6ea5b041c66070e19c829f3227d8ecb6a054cc1bc01ac070e01b700aee82ab706f842aad4fb4fa677070c81c3607f07eb41cf46606a5002bf307a06f801efa0b324372e0a011a85130aee02ab507eb4021909010086320044eea60c424100c8312044a803720d410ac90037260010a6f5c9c29b90640acb42a6d07f1a41741b43d00a2fd2fd3e81cb249b8c2aa54f35ef06fd81c2e501fa507e841b6a459f029374d9b019b46a312107ae8012707206ee02bb10aab81fa606313507bd029b40a8d82a6c07e1a306264372a4a012829e30a6dedf729a811711720a2f01caf0aa881b7e070841bfb5bc06df43903e439c7c819ca4f8437650a04c5d94281075a43be9d318ec11340dc98280661314ec106cc9ce01cf00b92108064a9cc68101806806eb82ba70aa901f7c647bc2a620aea41d05e42be138c07afc1c2713a1690a6c828b40729c2a7a4e85e44e71260708e62990a8198a632a041f781a766b00ca64307298c42410d96428052bffb190e41 (cond (Nat.blt j 40) 0x400f0070a82a327f71ea07fb81f760fb0ed0c22607fd0ef072f41a6c077b46e9bac19ae6ff0fa6ed16f6f107cac6bc0087b03001c280f91670749c1c2e0eb0ee7f50a8d02a285b57767f123e1331ec007c81c270f8166074981c2d066b819260ea0af843b5fd02a2f0a9bc51f71eb1326e87f0072e91cdfe9e9839c1b7707aa02067a1ed5e9c1ea64aa1ac0a7cc00f7165074942afc16c13327507c9e1b2552811aa07a90680a8baa190e414ab0150e91ee201c231e307f9c3d03981b77162101d22070a419e912d47f1c1b69094310804f801d65088e1dc039c2a2206991a8419a66e6000314c4c107e982a24953c31b040254c4c1070987dcb801b6863c0a8a8a9c006ff43b84f01cfc0abcc38dfa8491bcc3802bb73c28a16f606db44c41dfe77c072c1fc0006f982b7c07eb82ab00abc82073f41cf507f98292206d881cab06d841a3e001f350ee0b0b8d07ebc1a6600c6313043718ca0100dcb66047a85f428a80086420045d07882ae306efc80da6328041c6100dca61040298c4c10a7d0f52d6b800db94204036e598167100d964504007cb029ec07e901a3b06ee84a031052401ba0a906fbc2be807e8c1f2b0ab9429eb07ef41e85b0c068e8b0aaec1bb7154a029ef070e849fb698c641437651a0661298ec11401b61d4942942a7f0af915d8856806fac2ae107ee41d85a01c6016e 0x41d88bd5f7b6e54e41075901d3c5e300b965504296407abc183506a907dc0328c4c106eb83c01a335ae068c9f842ab15e40fa0f40669b257a8ec1002c72581ff10acd4282d0a20a306ebc1f79132070a42af307122a285578075801d385bf5a30678c29610a4fd6841aa11f45e0060964c53b041a302ae068bcbf1bb4bf4c86e3194e810f0dc6fa5b043c09e56f8019207fb42b3106d1e41ba1b30af0d1076e1c0db873805be41cb30100708c2aed1786a707fac2b2f0a09c1ba9101ba65c1ac357d00b9651055e993bf6e60766e700e07fa42b2d0a094388781edc1d201af0ab1e10a8ec1c210abad50fd2220b0f42c280aab41d38077e1ad82b2306ffdbec1cb01f223246953d57953e101c747210b272007ffdbe80341f70129070802aea0682210ae800372e10107d0a8e49141e3a581a30077f81ee05790aaac1d360ac855b9be41cfc09bfdbf9be01f3e07ff41bee0b053c071c800a8801f35073e45f3b294c241d9eca6a04014807dac4901cc7e8294182407f8c2b2707ffc9c81bfb0ab945c07f1bc003294cc100ca531041ca606ef820abec1d30074a019fe5af072f8293107291abc1cb20a8fdaf81b82f00141fe00ac907e41ff86e4568567075c41ca36f207fe9ab40101f6712006f1f60a10dcb818047e41fbe0ac882ba0787dc7ca6294c68107490c0abddba81bbc072881bba))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x10a1a81d770a58029761730a69829a20a6802b6a0a5b01d2d074941bbe06f82e36592810aaac2b6300b8422055b01a70a98431905b8325ba96c10abe01be2b7c964a05c90283d4e71755bd1eb84c953a055c0be82b324e7dbe964a07a5be96c10022340020aff80147b00142c710051b20040b2c001829690050a5a80102c770030b1f40082ca9001f818c1c3607ff81fa60ac802b6213f1ab0a0e81bbc1c2a780a9b17e445ae06d081d6d0759428362320a5c8296e0acd9e073ed6d81aae1660fb2a1001f41881c350d6b41b01fa513e182a6b7b907ff42b610a0e43d87a01fa70a99c1a44c48d82b37070cc1cb6072c01ce4223070c86b85f05c81abf0bf0b70b8078802d59c42947b29d314ec17f106fac2ec1da90bc002102a6906007e942a652341775ad072d01d6a070c407c1fa213b0c2a745f50a9a01ffa0acf8283606ee01c320abf069c1fa40a9901e88cc6a01a63176072d41cb30a9b01c30075a41d610a0cbb6594e4107ad02b310bf1d6c43d85cc9f00741ff80acf028340f11e300a9845041c2f0abe46901fa10a9842bb907712b2301c8a46941a60175173063b01cb20a9a426b30a7d41d7607d985079a01eb207ab81e20074f9ca5cbc2b3157f074b01d2a5b7170728072d8282d2600e056b072895b006c1c2e186901a3f07fd82b3a0a0c83bc1bb40abe068c1f7e137062 (cond (Nat.blt j 43) 0x40070072ec287f07df89fc7e079818a8001bc1d270aaf82af0681cba0a1f81f7d081e6327e1fa1f722a073887d81b2e0648c18a7069ec186f0ab999801c24064901caf0a4d8006c06e065074982abd641cb90a1f41f7c0a4ac2c732620abbc1dba0af8c2ba34cf06bf6e7699281b8da64a042ae30add42b7b069e01a790c2b2307cb8a9888c1b2106f91006c881be3ca8631904006806a065072d428390b1bc1a77069e06a4283d5a3069d899c03b255c1076d4c889948f41a38382b7e0aef8287807ddc2c74208801f273ad23006fe90efb14c4241a84c53b05eddc9989c187f146e6df2992817ec4fd32cdcafe5b041af8c84e53b05480cbd4d800630a0c8688287207dc47a8cb13bc00620a1c41f700a3fc1af706ee81af86edea9631904079c5c1802b75637142bb5072ac286f07db828fd234073e02aaf0ab84297b07bb0297700ca86504906bd01bb706be81af506be5f841e7506bcc036e58c1082af5172066ed4d4065b61d072a0286c07dac1af206fb801d90c4106bc828f906bdc2b716330aec4282b0a0bc8c0297d07bf86f41ae6b8da96a042ab2069a402e19101069995cdea9ae05e42b692361e13732f3ec94319046ecdd029fe36f6ab0fdc948045c46dc05c296e07b8c1ca206c901ae00aab81a63066d07b82aee07be4039358021d5101076842c60071a82c2007ee81d79 0x106b881da80a7fc1df287ba54a042b20064c8036e98c107ce1eac00a30a80ab077077dc2cb6742af606b9c1a3a2c196c0ac9860b1d828340a0c01def0a6d81eb107f8429ec1e90a7f029f80a7d81876063a41da50768c1dbf3be7a007bdbfca9a058d99ac2a2dfeca10907b1be96c1061e01ee80aecf63b1928100285cf01cf10b2acc1018be08b80894ce018700639000a50c18bd1f7077c4b33e073c028b407ecc8b02cb007d8c1f67061c02b3c0688829bc060acee818e31f2073e56c0f982bb2c8da64a04007e0a3068c81cee0a2c81fb1248a81eb77390b2a02af4077bccf019a2068bae1bb16c10a9841e760afdc293f0abd419630abf41eb80db8708041abd0b2b07bc18290b0902b7a062fdd8c6061b0407d8c1fe70ace0ed1d81da1d87fb144241b8ec94a041ee9001f89f48941e7023522006ccc1bf676506cd01eb07667ae3b25a810acd029bc001f09ec1f3a07de88cc7f81bf476307ab9d81d91c7620accc29bb001d81ec1ce60a2a81fa90a4e02ca00abb8193c0abd81a2a07ac5cc42ae60b2986e418b906194c079b41e6f07abc2a642c18b3141b3023307ce418660c2ba6337b84c53b05e9d3001d00361910114c9818200a8dc00afb01ead06cb41c28cb86319072a50c641d8ea94a042b7f3b822c06fb01ea6738ca963190763aa5a81001c478c7c0aac1efd07cbce98183c)) (cond (Nat.blt j 45) 0x41a2e234db7fe5b076ffb1e810a9f71d394ec1003803665073cc1c2f073d428ef076f01dbe0a28c1db207fb81c429a90acac9981eb273d1fb002866074a8ba828a8242b2c002e82f82d01e2a44b8429f72bc078801d290a5ec28ed0a2bc1fec0acb41d3107ac01eb20b0cc2bf36b524abc2b356b606398fac1e49908c018f61c80acdc2b2b0a29ca8c1ef4061982bb70c2b750a7f41fa0a7dc96a048f4000da96304032a584106db88b89c2df72528107c8c00b40b60b82c29f1077e81d230a2a42b272bb2b60a39c1fe6074ac1eac0afb432a90acbdac01cc8a818f00a1cc2ba96af063808f8ac450a1ec29750aac41e24101b3e777061802d2e07bb82bb927d061f0183a0a28c186106dc818290618c1b730619190618800b7073bc8e02b6e07de400b60b40b10c29ef077e01d210a29c2b252b92b40a3941fe4074a41eaa0b2ec2b29078881aa206b8c7cc1f4036a59010af901b000ac0af0b40b10b30a7b41df6073fc28a50ac8cadcac828e307f881d2707aa02be96a9070882c290ac9c036e99c10a5c02cb8077fc2cbe0abf9da41a7f22606dc9ec99441aef06988db018eb0eca9880419a80b4801ee622400dca57059c429f80a9b0183706c1ebda6e53b041cb3069fc2e98ca01070801c27063b49981d2307db41f733f0061e819351f60aef000ab0ae077e84075d81d640a7bc2af9 (cond (Nat.blt j 46) 0x4d0a3bc024c0a3c802028bd0070a3d001829330050a780010cb40102b740030aecc0081d6a004159957d8009f0022bd0020a8b000fa742c312bb071a41d2d40994b89c0ad85b0759428a338467e0ad941db0076a8cf4bf85d89ccaa0037195c1076f46c42594c6010a1889f89a86b5da43e81ce4401ea232a1b51b400b601d6268ae190acf82c2e2b42ec2ba0ad98f4450965328046f81cf01bc0b2bc1db8076881d7e2682f700ec6570510aad16f03ddde12068fc9976ff29e814c8d540aabc00f02e80ad8870aed14074f8287c581b6b7f30b0a8c8c32fa26d2a627c6640a0fdaed99418281b5075ec6e4292606085ca5946817f023b1b70619c00ea0eb0f17aa0a7c09f41bba7f55072b9481d3c0f8676076b432ad081820077fc5dc1fa7001fe607e901e6c274012674076acaf452b7401d3a0f67ef1711757fe942a10b05fcca8c1f2c00e074e102ae3c2b3467207480206ccc99828f80768c1dad0ace19c400ec341d370a1d4f2ad382b33008742204acc1c3a236073f82c22099bc2b3607684cb859c8b89e41daf1a30aaa8283523d1a073c0ed072dc3079d4bf46a069c00ea0e32f42c1d350b2a4d2ab302b31073f41db20a8ac2c212a72bf2ad7a37bf0ace6629d0a8100b9751041de2eda7439042ab00738c1ce11ad0b2801da9d97ec5b048e02aa500dca760439dda16b367b29e81 0x10030819c8067b000ce8000c19c1e6300306b0a09000c1a5fd8011d060c400ccd4008bfc0066062750242bb60c1fff379083c0af81f31065dc7d41d7f2f74c1cb700194184191606070207ff8832f0aed5cd82bef67c5fd065c8b94bd4fe01f3067f075f82caf072d801337c18018d506213279c6019070aea029206a70b1b0e00ca76504da02bf10afcc28f70a3d419741c9f17ecba4187c20aec1f263767b80a1981ffa0678c1ce642784c963a041af384ca73a0613298e812ad2ef07fa418a06b06616a5973c51b0403d913771d6840afb028f20a3c0196f0fca988057d41b62061dbf294c6417e82bb07bfdec8069038c4db344d165d207fd0db9ec81e34070a41af77e727306d8018a43302bb3ed2eb2b607c99d254ca81dbfea8a041bed065a82af706dacac41b2426b075c99b41caab4ca53a042ca20135ca5922a2065a028eb0af941ff02b20818a07ae7e3078c004523564ca8419670a3a82be407fbcb9ccd43801f210a0e42ba60c1ca7749632a041d6e0bc06ee003d3442b780a3c02e1d02010aef428e70af842c7d749320a06d36a4e810aaf40184a4283700a))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v292]
      cases h 13 14 15 <;> cases h 1 2 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 2 3 4 <;> cases h 9 11 12 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
