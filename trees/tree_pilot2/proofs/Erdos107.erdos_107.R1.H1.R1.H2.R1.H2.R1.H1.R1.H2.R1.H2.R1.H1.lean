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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,true)],[(564,true)],[(2492,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002dc2c8032ea401002c0032e6181002b8032e6101002b0032e6081002bc02ea6181002b402ea608100298032e5d8100290032e5d010029c02ea5c81002a003661d410029803261cc10029003261c410028802e61cc10028002e61c41001f802a61d41001f002a61cc1001e802a61c41001c0032e5981001b8032e5901001c402ea5901001bc02ea588100d00a98650402c02a618c100900a98610402402e5d84100700a97610400a000a876304007e064009876504007c062009876304060032e558101600cb9540406402ea558101700ba9540405402ea54810160098755040500261d4c1001b0021d9541001a8021d94c100600cb94604010032e510100000027c100cb9420401002ea518100000017c100ba942040000001f040261d14101600c65440405002d9500101200a6544040400299508100e00a6540040300259508100a0086542040200219500100600765440401001d9508100000013c10076540040000000f04021d8941001a00290c881001980290c801001900250c8010018801d0c80100188025084c1001800250844101e0084213040700210844101a00742130406001d08441016006421304050015084c101200542110402c02cc844100900a32150401c024c854100500732130400c014c854100610010c848100000023c10043202040000007f0400001bc1 0x401f10cba9580401ea0cb98580402760fedc480402740fed9480401e40ecb9480401e20dcb94804012f0eca9480401e30eba9480401e10cba9480402680fed8480401b80cb98480401bb0ba98480401b40cb97480401b20cb96480401b50ba96480401ae0cb95480401b10ba95480401e90dc65480401e70eb65480401e50cb65480401e30da65480401e10ca65480401bf0ba65480401bd0d965480401bb0c965480401b90d865480401b70c865480401b50c765480401b30b765480401b10a765480401700cb96380400bd0ca96380401710eba92804016a0cb982804016d0ba98280401660cb97280401640cb96280401620cb94280401650ba942804017d076542804013c0cb93280401e50cb43280401e30da43280401e10d943280401bf0c943280401bd0d843280401bb0c843280401b909843280401b70d743280401b50c743280401b308743280401b10c643280401af0a643280401ad07643280401ab13f06543280400fe0cb941804013b07654180401a50c432080401a309432080401a1084320804017f07432080401a000fedc604017e00fedc404017c00fedb604017a00fedb404017800feda60400e800ecb920400e600ecb900400e400dcb940400e200dcb920403c03b2a50100d00dca940402c0372a401002fc03aea501002f403aea401002ec036ea501002e4036ea401) (cond (Nat.blt j 3) 0x100ec6a550864100ebe6150864100ea3fa8c864100e9bb68c864100e93b28c864100e8bee8c864100e83ae8c864100dfb2e8c864100df3fa4c864100debb64c864100de3ae4c864100ddbaa4c864100dd32dcc864100dcb29cc864100dc2e9cc864100db8bba61cc864100db3f98c864100daae98c864100da3f94c864100d9bb54c864100d93b14c864100d8bed4c864100d83ad4c864100cfbe94c864100cf3a94c864100ceae94c864100ce3d94c864100cdb994c864100cd3194c864100ccad94c864100cc2994c864100ba0abae61d824100b98ab2a61d824100b90aaa61d9424100686a550c24100caea508424100ca69508424100c9e5508424100c8194c8424100c903fb7260100c883fb6e601009c83fb2e601009c03f72e60100bf03fb6a601006ec3fb2a601006e43f72a601009b43faea601009ac3f6ea601009a43f2ea6010099c3b2ea60100994372ea60100bb03fb7220100ba83fb6e20100ba03fb66201008e03f2e6201008d83b2e6201008d0372e6201006843b2a6201008d43aea6201008cc36ea6201008c432ea620100ae03fb71e0100ad83fb6de01008983b2e5e0100890372e5e01005c43b2a5e010089432ea5e0100ab03fb61e0100aa83fb71a0100aa03fb6da01007e03b2e5a01007ec32ea5a0100a883fb5da0100a803fb6d601007c03b2e5601004f43b2a5601 (cond (Nat.blt j 4) 0x1011d90f3ae61da41011d10eb6e61da41011c90e3aa61da41011c10db6a61da4100fcfb65d964100fc7b25d964100fbfae5d9641011a3721d96410119bee1d9641011936e1d9641011890a3661d96410118109b261d9641010f9092e61d9641010f108ae61d9241010e9082a61d9241010e0ffae61d8e41010d8ff2a61d8e4100feaa61d4e4100ed6a6194e41010c0fda61d94e4100fd2a61d0e4100ebea6190e41010a8fc261d90e4100b9ffad50e4100b97b6d50e4100b8ffa950e4100b87b6950e4100affb6550e4100af772550e4100aefae550e4100ae76e550e4100adfea550e4100ad7aa550e4100acf6a550e4100ac4ee261d50e4100edaa61d4a4100fb8ed261d94a4100fb0ecae61d864100fa8ec2a61d864100ebaa61d464100da6a619464100f90eaa61d9464100ea2a61cc64100e9a61d0c64100d866190c641009eff950c641009e6a550c64100dfb261c864100df2e61c864100deaa61c864100ec8de261d8864100fefb6d0864100fe7b690864100fdf2e90864100fd7fa50864100fcfae50864100fc7ea50864100fbfaa50864100fb6a610864100faf29d0864100fa6a5d0864100f9cd8a61d0864100f97a990864100f8ea590864100f84be66190864100efff950864100ef7e950864100eefa950864100ee6e950864100edfe550864100ed7a550864100ecee5508641 0x1017de10a986c1017d5d0a986c1017ba0ca986c1017b1cca986c1017a94ca986c10168a1da946c1017ae50a946c1017a610a946c10179dd0a946c10179590a946c1016f9cca946c10178650a8c6c1016fe10a8c6c1016f550a8c6c1016ed0a9d4681016e50a994681016c8ca994681016c0ca9d0681016cd0a94c681014b21ca5c6c1014aa1ce586c1014a21ca546c1016ae10a546c1016a5d0a546c10169d90a546c1016818ca546c1014e13fa1da4c6c1013f21ca4c6c1012de18a4c6c1015f610a4c6c1015ed0a58c681013d21e54c681015dd0a54c681015d50a1d4681015cd0a194681015c50a1cc681015bd0a18c681015b50a14c681015994c9d86c1015a509d9468101588c9d946810159509d8c6810158d09d4c681015850994c681014e8c86982c1012e261e842c1014ed086542c1013b92d21da4c2c1013b12ca1da442c1012c21e548281012ba1e4c8281012b21e544281012aa1e4c4281012a21e48428101381da084281014a5085d82c101488c85d82c101495085942c1013f8c85942c1014850854c2c1010e7fb25da41010dfb725da41010d7fae5da41010cfb6e5da41012b3fb21da41012abb721da41012a3b6e1da410129bb2e1da4101293b6a1da410128bb2a1da4101283aea1da41011fb2ea1da41011f118bb661da41011e9183b261da41011e10fb7261da41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1019f9db2e5281019f2972e528101ae6eb19528101adee319528101ad6df195281019f261ed52c101ac662d9528101abe9ed95281019da61e992c1019d261e952c101ab21da952c101a9e6299528101a965e99528101a8e1e99528101a919aa1da552c1019fd9a21e595281014fed53a8ec1014f6d5364ec1018ea1b2e4e81018e2132e4e81018d9d32e4e81018d14d5532e4e8101685932a4e81018e261ee8ec1017ce61ae8ec1014b6552e8ec1014ae152e8ec1018b612ea4e81018add2ea4e81018a592ea4e810189d48d52ea4e810148552ea0e810189a61e98ec10189261e94ec1018f21da94ec1018e98821da54ec1017fa1d254ec1016e619254ec1017ca1f2e4a81017d5daea4a81017da61e98ac1017d261e94ac1017ca61e90ac1017c261e8cac1018a17ba1da54ac1018997b21da50ac1018917aa1da4cac1017a21e590a810179a1e550a81017921e58ca810178a1e54ca810198d7821e50ca81017e1da150a81018fd7d9da10ca81018fd0b6e8681015d661ae86c1018ee50ae86c1018e610ae86c1018dd90ae86c1018d550ae86c1018ba4cae86c1018b14cae86c1018be90ad86c1018b650ad86c1018994cad86c1018a650acc6c10189e10acc6c10189550acc6c1015ee56ea4681015e60aea4681015dd7fd0aea4681017f610aa46c1017ed50aa46c1017e650a986c1 0x6e5b696c10cb6428057cd1bc05783ac6a25303725ec13c000002f055acc63957beda651907b6994e41da6ed5b07b6990e412e30765328044c2629d0a814bf675dba743906dd354ec100cba740432dd0a01014a8436a56c001824dcfedba0400608b2ffb6a8101ddfb3eea68101dd773eea68101dbb73b2e68101db36fb2e68101ae773b2a68101db773aea68101fd32ffb5e8101db263f71e8101daa63b2de8101da26372de8101d9a636e9e8101d92632e9e8101df1d8a61ff9ac101de9d8261ff1ac101de21ffa9a8101beee5fb5ac101dd1cea61fb1ac101bdf65fadac101bd725fadac101dbb61fadac101db1cca61fadac101bbf65fa9ac101bb725fa9ac101baee5fa9ac101d91caa61f71ac101d8b21f6dac101d81c9a61f6dac101b8f25f69ac101cf321f69ac101ceae1f69ac101ce1bfa61f69ac101cda1f725a8101cd21f6e5a8101cc9be261f2dac101cc1bda61f29ac101cba1f2e9a8101ba9cb21f2e5a81018ddcaa1f2a5a8101ca1bba61ee9ac101ba5c9a1eea5a8101c91baa61e9dac101dbaebfb568101c821db696c101bfa1db256c101ae9db2e56810189ddb2a568101afa61ee96c1019e661ae96c1019e65dae96c101bca1dae96c101bc21dae56c101ac5daea568101bb21daa56c101ac261e996c1019ae61a996c101b8f2f99528101b872b99528101a821f2e5281) (cond (Nat.blt j 8) 0x508509403b6a5c100ca87605807c07d0ca7548041ac9b13a8029d944106d1770abdcba659048464599d0dbbae54c641267561a94e53b0769b94ec1b7da94a042e98ca013c1a4c95abc05a83ea5e40a51876645f407a13a1b41b0201ec1f369bf96c16f333f07e53b214f69d394ec10a0cbfea7a0428405a43e65e00a16605f05a23e276806b44d43007a060a43fa9520100eda570460741341ae1aadcba769041d01d5bb4ce41e02e9d0a01536eda7439041e72ff69e8107a01edd5eceedd856cda062009765304fabb6a5964100cb87605e898f950ba642804584bcd901ba9ba0fd06a9fe5d43a00da6550769ba56c17b842a4e20ba54280405743b65b00715fe73e5ac0f000cb87405e7c8bcd6e506080fbc695843542feda9439044f04e9ec1fa43f6a1e010cb760805f80ce8ce3b6a44241eda9309049c078032d082010cb542807a55082419854209076a3a56c10ba85480400e55a15673a95a3401916cd784fcc32dd920125dc98a83f6a5a01000003f06ddb656c112b00ed95507b6a54641eda953904ae87e904f6b64d53b04017253e3a057a1db5b800da965043f6a62011e81e61644b246400da54504928b5fd479014e8df15d975725b45e25b85a230ed9ac99c1ab018294aa620db9521904a0b5cbfda6a0432e1c2010cb87280432e1d2013211e11bd1694abeda520906d9368ec1 (cond (Nat.blt j 9) 0x17a073e77a063dd5e1bb83c121a400eda63043e02c43e83ec3f3b69942410a00fc00fea65042941e01d9442013bc0765308043e96dc2ac8a7b69442410a3eda5309056dc1dcff5db660a946c1743a51b0661294ec10f80ba6318042e0842010843108043dff98c4241b8d742a0449f5d398ec1003a5dbc18e64737690608c38438838cf8ca8c9fc8ad5b7fa948241eda52190402e594410e2b96ea5b072db696c16b40e2530017c50cd8b43b98a58f59ad7bd0bded58ec1b9b16d07f0bc0cb8738042f15f94a889032dcca010ebb7da64a0427fa46a1f627a7604a25640bd0bc7f46b00be52c017b50bd8a43a98e599c2a9b15286ddb696c107d4829c02dd8d813b527d1fd5714a723db6da93a04182807f07c2f00170a65e942b6250e606706831cec2906c435251c9f49da9fe5b0492805e74296230e4633661cbfea6a0403aa59416a9b7da96a04290294cf89f82d15e829807354ffa64e53b049d831d90a01575ea96439071f6a5a812790a0018aadf6952812c1e96f4ffd7e42e999de9c7bc79d1f43faa1e017fe1a40680cb7628054b549c9ec9b41d36bfa568107253ab7da84a06a13a4ec10145b73f95f30b40a80dca5c9d0cc7a41838da6e54b044476060413e1fe11a818807777ef5b53f75f10b25ed6215b33f377900ca986057a91802a81865060e4d0710fea988058439 0x13fa3220710c4fdee0ab97a04b0aa87f0321d0a010018ec264edb865904601fc9299cf8186e4e07280095433054e7b6e50e41062e818ec185e070fdb76804416d23f2630fdb878054eb6faa6281004d5eb81c57a005b15af163061d48f44d007eaedb743904036dd0c100db7450401d50c41007543304035d51015760cb753804036dd5c1122db7e95b053f448c488066a4aa060c1a89bb9b99ae1a919b12b9aa03fae620116807b063128062d52fd2e52f54bda943c84d44d84dc3fae1e010cb75480568c02dd94411640c1f42b03e42b848d0c8be89e97a9490a8018a60fd5b836eb6da95a043e405a01624ba6a04a86a21636f0060c124fa21ee09e14893f002a550c10629448c03aa55010f00f50aa00fea95056d56bd0b4c8cbd578c3f3faa44241b84e93b043e432e10a010a83640018794a167b13c355e44ed2cd9e53954c43913ac3e801d909810fc2264f47242f424bcb6e590e410618ddb44b43fc4ad7ccbdfb654c241ed95319043f10ec194c4201077076210807b68c4241962a31b04047867213300eda530403fa954100eda5504bbd5ccfcc32e192010a62ec2b05e85e67b2b94d53b05d8c7326510a05080ba3faa54641d96e53b06e3aa5a81b7d964a055a8046d667128db951090493a43606ee0a10b001ecd8a51ad994499acdb95ccd9859d5a8c3ed2946ec8d402a61541)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x16ff53f06395dadde47cc196b1a65e506a7e3441f71db696c12e41eb0b73bc0a5060c8f5bc064f8d5ac061b8197dc6da54a04a0c75428046ccdc0800a9545056ed6f57e50f76fea628116a0643108071f6e1681fea31090403ae154132e00afc31a81aa4bf01998ff0afb1b6a56811a71a64bf016f06bc4d0af00195080166301ee0c901bc4c91b00064ac5d9a7b37f50608418f772753f4f97b13dedcc8fb6e5424106dedb9529041b76e7f96c1061811991a190e546c137b36d0096431041b01d9082011bb0c86428041bcda0ce9ff01d0c42014af473429510a042c3f94c42410e6962a51b076a794ec1c8da96a0405774eb062cd495db403b6e5416e052006299ce95f95e01f8192200da95604aa45b45c849d8cd8b5aed2ad2dd79432e152011720c62108076e3a56c13bec6db82a0406e86ba4fa06281ba81c403b6e9c13161c5e020025767418fa0018f313eedb965905de819246e677e2ea58182a3380a765aedba53905e964a53b0499805694bd7754f773f1a7062ccaf5e5ed06085dec21d082010097433065d294ec14170b27e4429530a0406be0fdb968043f6e5e010fdb9880418b7062a4187923b062f52efb6e98641edba65907b6ea1a410fdb84804ad402ea10810c9842804ec406b400dba5305a8d38c18696bb4e74ad76176521dacadfb6e54641edb9539076e7a96c17f4 0x418a9060edacceadb143d54dcd073277eba74390407b307b23a065ec18b3068a818ef7e7061ed648e941e418e907d55ea438c187132bc7dba6a040369944106294183713100fdba505ab803b6e4012e900eb97304ae003b65dc1287fc52f126a26b1721f117452f26e57317672bd74e53b045df235d0a810c82108040068888c0e00c8744043c998032108201529427510a07b59442410018e02646aa2e80076422043b40778067c419ef6b2eba64390403a995412f81202ba17806637e01ecc1867c7db96a048941966067dddd1dfb2369528136f062ac18c1853fc70c8754804cc97a3ae9946415232f3060843ecad7ae594641ea653190612594e81007f9784da5b4fd73fc9da54a0418a057e067b418b25ea067ac3261520176b064fd5d58ac1861067b8295dd4ae721f696c11e8eda6319041831369985a63b042d9fe13c13a15f03fae5201066c860dba54804f37ae94c64194b753a061294ca814ed03b6e9da41edba609042a42e9d5201751a60b050ea616986c1428510a0432508201007ac192e5640629819fdc8dba7a0436ea120100eba7507ae9d4641eb7521906129d4a8101c95595cf429c021d08812a00a01b033201f97236e5e8163c0a401cbc306973956552b7bf7ad7e30878018390ac06484cbc1bdfa58ec6b42889f59a428ccac0064f003fb6c01529063c418bf72d067) (cond (Nat.blt j 13) 0x40321c90187ba64a05c86542c1729531a041f590e946c1829431a044983128012a529ee5394ec17a00018637e9629066bc18216392721c1a2f00a951305a90ff0193c7bc060d0eb8ad0ad54f840a33d1f97996f8b92ba51a071f6e4a810089c75e3200060f9f9189019aa7fc63426d098c818a640ae0182c060c123aa10ac40062af1b6e568137e0f1069859c0193201ed59f4fd46985eb95109047854d838c888031d89015bd0c72108040064c5ac431ff00c76440441404796636af0be076eb96439051c15f1099442813031d0820194ba53a071f6e528100aa5ff5bc54bc584a8d2d402a5444137aedba5190400f90b27e07ea7fe2710698c1a61063a818b2066c8192606d0693bc60206f1343a056c07001fa5efc3e02cc9c02c418e9066c41a6006495ff418b106c0683bb06b5d35f3079068a9ec57c58f41a3e075066cd7a58cd9fc18b5069883e4cb4856b56f2a60773bf37f07800c9844043261020112b565063c54f7b694c64107b0a50a34ba84a530a041e3b6984241537610a0407e23207b80f10ac2690aa0638819aa068e418fe7f6062a8194184ed019103018f8066b1789ea97a829c498ee0eb848bae9942411feeba6539076dbf96c107d0dba828050dd9428127e29cec9fc029d08810c982080432e90a0182a430a06e9394ec10039c03ae98c100eda670418eb23c (cond (Nat.blt j 14) 0x1a75b61b0421d4ca01dcb6109054c9842c1067b021cc8201c4da73a05ff00062cc183f064954c5d82c1005310306529d4e81ba75109040066f94067c019f2061a1aa018a04c791200edba1041971062b4ced1c49b11d419b51631e900ba6510402994cc12353bb13bfdb650907f6d9464100db65504988cec2f98edb530905fe49a69d2d4ec1317650a04329d0a01338ca7d53b043260860100c9824064a9cc681218430a04324842010019ad067ed9dc021d08011b2067f0c8cfa0a95100a54350518419a91a2069e418c19f700feba30403fae941feba5090403ae9541feba51907aebf96c13e56bf259fceaf236a5e812ed22a32643823343c22cfea650907fa994e41065e819722cc84c950dd9468117cc8d974a04ee8ad1f808c8193600db9820589ca848b0186522f0b800ed975048c42d88cc0067ac1ae6667067b4bd09d832a1ca0154321c82015469c321cca010074202050950d528c192ffeba659061ee98e814990a942c15190e942c10c96428044e085d0c281631a50b042ae0a58c681829531a0725b54ec1ed53109040066edfdd8dc19bd266060bc1863061c4182513e0f913f0f70662eb0698d9c599c1925060fdaf46bc9a4a819949a81927062e49ac5bc18c5e55068f5acd0ac196b1bc50fedba5090458b6ebf96c100a95030402a54cc1473064fde24b80321c8601 0x419a86f03a50e53bb2e34763706a02e56e4067c82f83a5d0a012e62e8064845c45d05c85cc0063a83b81a6c069b818e4724063f0193008e06a909888c87d8e8c0069b7fae94e4122e06298197a064a0ed81b73067e819e23bb060b05a53b0317f2647664b06a2ba6531904006290ed0ee5d981b6b1a406dc5d89eb88b018e6063b10f10d86d8edbb6d94e414ad4ed066bc1b84c08ec2a99f4697b6d8c6415361a5a75b63b059bc214c820167232fa53b61b07729cc64106a062327610a046b6529cca81001a7b068b41afb062ddbdcc982c81aef069f4e901b6d062f43841a61063bc19230659418e30a30e55334e306da81a2b53906d9032a1520117a00a8533041b99cd0feba7690428c2946903b57c17a8029d44c10cba748072eb596c111c850b4dc19ac03b69941145911f821d44201005f85ac232247c36d01fa44f819f343f0ac00a6513050f1998196a6fe6240fb8428044f612e98e8184ba73a0510ae5e9961a50b0509cc42810a45fb0001d5088106dd1f063acde53fea6148641066918f84ac61610a1774472007632004de2e9944241060d8c9d44281c4da63a0419fc0018e53736394f976d064dd93fb3f5175374edb6519052b11b0196e0ef1fa067818b18d252994e81448518d65294ca810085320045bc3260ca01427610a050a0c42810ed983a61b04000a753307b69d4641))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x100da5330403694d411a30ba541804ef4036d4dc1062981bff5bc3ed06489ed9e90981bc0bdc196a00db95404036e558100db93605787b64c4241ed9521904187996ba54a05aa96e14f078c590006bac192d13106ac4192776706bb4dd8193f065cc19b51223f406cfdced2e5cdc1913b4f981bb806ed81a2706c9c1a7b7b306ed07ad4101d071f77bd27532917a456327067f4894ff65ee952814a24a00c9742804789b95ea400be0eba548046a81ba800ba65504006485d84f801bb0069d5eb41bae1e52ac067a41a21068e41bb206aac196d06e1f12d2c4036e6001064f0653652a7aa061a19981a6c2a1d96ea5b07fae8c6411b9c7d964a06592e8ec100ee81bac064cc19f13a74771b877f7e37eb4ab066e418311f71ac6b56bb069846b46baa59442411bb063a2994c42410075320041c83d5fb800f63bfae98e414e452462a1bd0a52726ac753a61b040069a92e8ecc1ba3069a1e801ba11b806e941aba0e00cba53804887ba54a04dd078841aec4da53a041a37069b612e94e812f52b3066b928084b018707767e1e21e12403ae06bbc1a3d260102f42e94ca012bc2bd0629020ed251f91a819ac17f2f3068d000eba53804eac1b7b06981de01b791b0069d819e24ba4fafeba60907fae9864116c2661bc98ba53a059dc1c06e97e4ca144281c4da83a041a63001b75068e8ef81a70 (cond (Nat.blt j 17) 0x5880006f8c81b8001af406d886a09067910f41bea06190197e7be3ed066d9fb8fc0fc4fc85f41b6442716c065c819e6067a05a98f01b2606ca019ea067e01c690719c321d060106536b2af00dba5704dac1b3e1ba060b8036a550100b9543046a16b97e98d81aee33f06b9819301b61e53be1e494ba63a04b9b72e946413f062ec7da64a05ad40061e97c01c6f008732404017e0c2cc19ba468061e01aac070f418be0087424055f4017c151c41afa06bf019727b206ce019aa066f819ec060110c41c2106bb01a76069c81ba05fc06b981c6306f7fe16007206ffffa948641db8ea5b04acc062d00fecb6051b41af87ae06cd11881bba7f67be534526271066e019b4060d0fdd0f019e60fec768044ed506085072f0c6531804cd4eb9fe96801abc060989e41baa2714235e027800a95470403aa554106580bd31b6e1681201a7d5fbfeb9439046a831d88601c7eb95a048590c2815af1a8dcba30905b9a4c68c2c1004c1a90193a06526c5aec6d854a05887617a8ec11a2728531a04688006ad047ec57206ab802550d417f706ef01b7b26a3f45b1269060eea54c424126400187742f066849a86801a235f306a9c6916ed50a842c118700187542d065fc8f1f848f71f69528106aa01aa41a17e65b83f526737a522068810994c2816f9953a10b0654ee86c1feba109040065fdfa4036e9401 0x14e6068f0b3c1cbb0a0071b9ac0300ba950056bc1c3107060006ed1ab818683bb7250e41070fc1b2b067d538c1a3920186906edc19fb062c588c1b63150edca51907b7254e41310ee9468166e76432618ebd706cc98e80062b57fc1b3f067c52fc1a3510186506ecdaa4359162f6c0321918176206cc0eb43ec0062ad7f41b3d0a006dac19ef4bd068cfb72e9641061881bb0061c1a98ec4c89406389a9003219101ea53209041b2c5a10e546c1001ba86a2067a818e4063a1ce9d9818e673606ea83f7262014a2068b7b7254641064edc9719041c2f061a55ec032a558106ff96981bb00fdc878052b7b7219641dcea98a0773ae6281063e12e8c181b280db57a00a9537041c86065f4e919dc7001c2606280dedc7659047f865ed46a061ef1f6a56810018f34b5060fd8dd89c193fea93109059a8dfcffbaa54c64157f0071f9c7da94a0475e7eda9319041920626469001b2706ff4187757717d0ba5318047e9d2e94e8143d06b8c1b3106bec031d510124d9c3347cf71fa56c15e1063ec0062815a9691db294e811b9ea95109041afe16037d62c0763108043218ca01379eb8631904000feb9507fae54641062c958371fa52c10fdc7680400669c19fb067b419b906685f841b671ab501b2b06ca52801ed8fce3118019eb7f7066f446f70c2e94c2011ea566481bd1b8ac81d47acd9c1aec)) (cond (Nat.blt j 19) 0x41bb6069d149d9d8c5f00a6576061b9b5f4071a01ba0069b819b02cedc590ee65d298ec1068a5580b817c42801b058a596e8ec106dd81b60edc963907727a9ac1ea6530904c8c1865425310a0421c84201ea6310905ca58c681001cef069a93f59b3b72996415e507b0618c325d520156a5e8062f81c3c06cf01a627fa065d9fd81afe00c9742046c0029945412f80fdc748041b00298c4412bf5e240032e94c1edba31907b72e8641ea65109065d6e8ec1965ba1b065d6e86c17f12f152a2f2067cc1bb197ba53a046c0325cca01001b2e06d981cbf4ed070a0bac0321c8810fdc9780418b05fa0fdc728054e40371d941dc7ea6b04b8819716333ab2ba7e37e906dbfb71946412e62e80c65328056dc19e906b950b00071801a300a6241a32063073bc2d01ca263c00986570474e4072d81cb406cf4ec01c336ad62f6330087544041b78edca62904196d065ad78c18af5ab2bc061dc9ea5b061f255281063dc8ea6b04194ce50c0196006b90007f068a403b729c16c1ce70ac071e81ce9068913c81c6c061e01876069a03fb262015bb72e8e41061a17881bec00cb8700432dd060171d79f08190900187306f856fd39418a17ed77f7793bc0cb76180578818ba0af6b00ccc527ba06cfba94c42411280018b862a06da81ced6aa864ba3b059dc32e18a01ea9530905dddfd4ef4006cf819f8 (cond (Nat.blt j 20) 0x122b00a9857041a3106e9c1d70edcba09041a43dc2a838f72ffaac106ecd9b41ca7072943856a880dc872804de44845070a9b981a240688ae1fa96c1eb9fa5b0773fae281015dc1cb8874ba3b048439629067c41b7901706fb9e901bb8395d41cb66622c1c241c9626201ba606e071653ba0b041baf062dc1c81d4372552010dc972804c2e6972a31b0419ecc95ea3b05080eec1c002a5392c0006f9ddf4406ff58ec1baf0a7dcbea6b041b7e653ba1b052b56984001be456b6b687cb54a0419f320077c06eb3b72dda41568072a475f90c19e30618c3725d20107706506e8805a50dc7428043e1d32d4e810699f72fa96c100cf3fa994641fea530904183b0f357f015d018fa06ba81c6806b882e55b5998006a8c1aa50ff00edcb7041e42572063e01ae8071982dd5ad990006a8c1aa953c074b81ba1072b51edca869053bc1bc18aa0fdc84804032a1081300326108106f841b376215ff629edca61905cedcb63907b72e9a417a266484a653a056bc3e610a011b85b05a6087531806131d4e81fe653190771f996c1001881ba752e071bc1d20069ec1b730d3884067859f535f70ad099e41bc19b706e001a7a52d67c497d82b15f01857e81ba6071b81cff06dcbb729da414e000a97570419be06cd01b6c069c81bba14c96e9ba96c106a2018d7d41b654d707074c953a0451360765318040 0x106bc989caf41989b8025d4cc1064bc3b3257acec10ec201ec7001ac1a0195ad41c790ad06c0ac5ea065c41d2b0718c1d75066bdbe41a80321d4c15976b054199d1c1e028c1a6447b0f87428041aed00ba53505884e841809a01b36064a81843a01dd9a2997acec100ba31307facc424100298195045aa84a01c2607c5e3599b325fad6c11c18bd5225fd08df17f01ae1289019a81b30c9eba7a07fad94e41feb510904b802dc02d4c5410093bbfeb6519041b2a001f5c5f95f50762bc4042fa001d8edcbfe5b041aaf0371ff96c1341aad2000785d64d06a00775b56e400ba65307b72d964167a0f84c1978071881bf606c070b01afe073d8192a0768c1c68066801da123f581a66073d0b3adea6fb5b07a9bf96c10712e7062b02a97ad7c3fa94c64106ab41aa7462b74e53b047b018f600ec9750437260a01c74e53b0579c1a0abb73ae9e81dcfeb7a04ba8006b5a9073a81c2236d63a5f85d806343b06ab978ee994c241229063ac1d4c42010a85cbecfc98001a480685a6064b41d78072fcc3a446900dc98405ad018a0dcfea9a0419b706406f8c398006bb819850655a30739818fa00cba86056c01bfb075c81c37065bc1d7022e141a3506eac1d746ed0e0068b41a2b068a61f2e96816a22072849c90018c03fb700106106f89806fe15fc1aea0738818f6075bc1c34065b01d6d))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5ac1ca83ec699ba80660076841e321230e2071d5ebc44fd0dc984804192e074e019a6129165975a61b04063d7ac073981b70065e01ba80768019b4072881e2f1200bf066f1c91ae03fb2520173b72d8641126dcbfe6b041def00ba61304187000984260418484931250c26108201001e280f90b8071e43bd4c41e7621d4ed86c1325532b60b06132d4e81124dcbe65b040061f819200dca84804bfc495790062f067c8192e06de81d72066981c74072a01e210f20b1064c04bcad002dd4d41731b60b055dd78729f98ec112182a731a04372a0a01003b02ac2a829c29019780eb071b03881b74629075b019a0071b81ca2078a4cd52e59a0021cc8010ca84280437210a010ca83280507740ee072b8026109010f26eb67f00a843106132e8e810ef67fedcb609043b01bdda002e9d1c1a42b60b0402e98c41a84b63b04c8432ea0a010f10dca42805cc329398ec10ebfe65309043e4193c5630982108060a98c681002e41e02e01c390af6350770744a6341c5b841ca5071bd7d81b61074e4196d077981cab0678c1de42a207906aa41d37070dc8d818c191af44ec6336ba6eb5b04ebee9b996c10ed62e3ff06bcd2988c419dc0b0dc7fe6b041a803f9954106406ba40782cd7c41b6066007f06562c0d9e803ad9541550530008bd7bc1d30071a01de10f500dc974041f42a02a9281d32e8e81 0x169bc01e2a069e818aa2a706cc81d345a7075c01b7200a653704d063a41ce300ea5350403a98d41060bc182316e17616c06cfcc2818e12003ae554162813fb95ea3b041cbb062cc1b3706ed5ba5932d4e81b64ea3b0437190a01dcfeb6a040237c8eb94a042ac01721316e4301c32381cae06c98021d09811bb0749c18bd1640fec87805fe01b34071e95e41cb6060917f41db81f2062b04c8187c06d93253a8ec1069ac1d61069e47c81d210dc942806e53a8ec1dcfeb9a048bfadbe96c10dc86480428b23ad9281c8eb96a0418b22eb061f000c1be9076cddd4186decba62904016512406f9c1bed1646a2079d01e72073ec1ce7077941d37067e41841c77070d41c2506fe41e3c07785dcc032ea0c1ecba7690419f3ecba64907b2e98241ecba61907b2e99641ecba63904032e99414ab0dcb83804372e12010dcb82805f8018e27a67e6ecb6439054c802ea088107491e073f81e371620638802e10c410dcb54805d0d9842804581ba5bbfb2dd0e411402dd08810dcb42805e8b2d398ec113f07616e066c56e01dc1e0066d068c01ba0073981d28065b01968066a01d8532082b751a07f9944241cb7e65b040073c91efb2dd464100541030612dd4e81098410804ac859612d4c6815aecb5e63b0401250e41246620768c1bad0e30e00bd066c5cb41e5a06af4193d0d187b29946410a6) (cond (Nat.blt j 24) 0x1c7eb84a071faa4e8106edc1b25ebfa98a0402a4c8c16fa0dc54280773fad68106edc187903faa486412a9fea93190418e4076a818b26f1c7ea54a05bd01a29065957f80078806f85f41e01c7e228064981cfa066d019e2078909d4185bec182272a060801e2e1a007899aac1ce806bc1ba81bb03a7101870060d0a5fa06ea0bc1bbd7efaa3e56c10689ca957f01da7065871faa1281001aed06b841dad6f60608c02a5454162c5f600a9311041cff2b40feb848042745995817fc04635a2062dd8ad8980073e06d85d41c01c7665bcc1ea006be89b5fe01e265ee5ef1617fa23a06706af05e01dfc0725f7399f1ff8d06ba1dae952815f10769c1cfb089dc60ed001cf6074e3faa54e41625062bc18ed066b419af0763208049adc8992e94e8101be90065981970fea51090419ff2aa5e61402190c410cb863805886a590c641577632454d0033a304e54cd7c801aa169341901df05eb081c6a1f4063c0985b9dfb01dfa7ee22e143075f018200018e9062ec187506eb41baf061949ac38406e566e0dc762805fbc42bc269006985941801c6623d25b8dfa01df67ea22a5c1e72c86ea5b047bc18eb16706106ac5b81fb4ae899dc00dc874042f01b6400864330418a30dc76480723aa5281537c84ea3b05ee8196000b9545059cd49c18b51bc005f84f58070f869c1cf21601e8072a01cba (cond (Nat.blt j 25) 0x107e0b9019a16e4dac18ff008806fc2e81ce02b70a373d061881e7006190a902c41e66072888841d604ea07bb09a87841d3c0bc06598c2e3142b460689019681f964cc8183a061d82881936082dc2e41f03001df106efc18ff5b548da48f13007f86f42e01cbe2b500eba50041d392670658c281ce8183f079b418612a10ae242a819f30659403ae6101079881c7e1fd074f139b73ae5e811f450cb4183500b951307b72d46411ba283fae5e0107b881b3c6306311a306bf81b6a1ba0b419da01a38feb53190469432d4ca011ee181df6064b999c007abc7d46d02bc1cb523f064ec1e1cc81ebf06ce4ab01837079958b58b868018392790a6078edd841afb06d9dbe86dc6d81d310b11c1e7f00b965505a8802e591c1fea965905d88ad01a3233c1a0063c25ae94e81077c41929662951ba0b0418819e6066984a01c001ef1ae0a9072bc8e419352a607272c060c41e3f060cc9cc2801e35071c47c01d2f4b907aec6c46c01d2b0ab074c5a067cc19e5481ac407785ca98c81837068661060a4ac41c4298192506ebc18ef5a500b953505b888ae4c6e82c1007b06ac2981cac236064c81d2e5cf1e7064d01d28067c01f2b078c8a8c1bdca4183067d06fe81c6e1ed060b81d2c4b6738078f09c01eb606cc06b8187e06188bf819418fe06fc018ac2cab81a4371d52011e40dc7328071faa5681 0x10708488800c1e3e002078fc0073888e87e43d92075881d38074b81d2207af1eb01b3606ef0196636307da41df0078b01fa1070c81c2a36600ca535041d7f07ccc18ed06384ad018e900ca655041bec070801bfe06ff07d4032e9981061d55b83a040e4079c5b947f01c33075e5932e8e8106fd1e9838773fa9a810e1070a42fc0301cfc7a607d8c3c01bb607decd80abc1dea062f01bfc061c81bfa074a01eb607df4196006880029d510100a87570403aa1541065b48c47c032f4dcfea8a043901c240041c1cf77a1077943ac1bb107dd8cec18b706fdc1f3e2aa1ec0e00748c1eb1062fceb0186d06cac1e2106ce4193b06bcc196b22f0dc8708043941a72c8eba6a04de01c29663103841bbb0e00708479c0101cf477e077883a01bae07dccce018b406fd01f3b2a71e90bd061a81bf007c981be0063801d3406ff01d726b906ca01dfe06cd8193807dfc1af0065a08b07ac02e8c541065c6532e8e810bd1e406ff82f8bb598058838438038c388eb41974064f800e5065948a47a038c1e6f073a47a8b809ccab07ac2b1d981ef506cbc186b061b41e792ad0cb871805dd02e4907d8c1dbc076e8193807783faa50e414ef943ba1b04ba028c2801860063b818b8064f01df819a141a66068b8193a953ba0b04ea01aa5076d59b41a270dc8628042f723aa5a810b766d5ab00db06c01922))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1332001b14c6e82c12331b02a0001aa8069e82e02982d4de9bcdbd618ee86c1066ec5187001a01fef952ba1b041ff600953200419ee0a2067c09e0193c13707a806e0193a069d81ab20b16f1066e03618ca01963ba1b0763ae5a81001841dae7fa00edb930418b576db95a043d01d7a066b35fae52810679c1e61064dc0741eba7de076a85076a1b7f6079b81fb9078a81ea606ce01afe101b34076881db8765683fecba39041c6b4ded09d95847065e41f35076f418b10f40f1270066a480b3065a5eb01c61071a42ed18006dd07ae1c07a901b3276307699906bf01db606cd81da007b801e6c07edffae4864107abc1da700dcb8505fc81e2600eba3304f7b027253d065d43c09b0307cc41db9062b4400ea8350419667a7070f01c640b643b0180768542362405c3a80371d8810dc76080419ae066801d6e06ae01c72064a8192c1a6078db5faa1281d7ec84a0419f0ecfa98a05aa81bfbd7ea94a0403c1f23401d7931dbbfae59641076a81e76fec9659041eeb2662460e9feb953904d8418f8066801a60078e01ca47b60b600c2c1d751ffb2e9a41076e3fb2e8641fecba5907fb2e8241101ae7076841b21075ac1e6f075cdecc1ebf077dd9a81bf90769c8981c25063a4db43721d20122900606bfc1d69079e41d6f00fecb5041df0075d81d26067d1ec12b41df46670cba548041da3 0x41be507aec1bf307fd086f2078bc1e7f077e403b2e9410a80a50720a6063d81e24071f0880607ad0197c065c0193c87db94a05dd01cad0ba076f7fb2d96412e106ca9cfeca109041ea7843ca1b047bd9f01a343c183b06806fa01e3e002a02a82a41e754c1df30a0063c41dff3c1aa3071dc1e370a106d0a20a3060d41df5061841b01a54077c41b7d06efc1eb506fb41fee0d9854805bac1e62241e60079e01ff107d801bea2b11720a32b3062b8ce018ec2ab078c0400edc9104708acc9e0bf8cb5ab81e21071e400a607fbc365d5201060d81a2f2b7071dc1af7077fcad8cb002d944c118cb17f43981ebc97cb53a052ec365cca01002882841deb078effb2dda41077b01e6c6620cbc01831593b8ac9946e82c106bc402f100b6535041e2d14606af40079a002a61141069d58f418270779dce2132d8e813d8c6e82c12e906ae4bb365ba8ec1078a000760780770778c182f69700db942041dbe740372e1c1076fdfb01ded075dc1c2106ed4ab81b7706f06e641b4036e5d81063c018f200dcb73041ded0b37f70a67f900db872055d8a941da2d8eb94a041e6d404b4193d067841e7d6ee281e6306be420708419a90ab0a73f50bf06cac1aeb6f3066fc1aad42e3363ccd45001e7c5c01d90c4119ba87850e210ee86c16600bc0c1ae806ac019bc0a442b301b280d8642805bbccc41aa9) (cond (Nat.blt j 29) 0x418b0075edca1ef0198cc01f3706dc54d8aee9972c6c1063f01a41e81a01a81f01f400fc0fe2403fb2941077e01c3207ca01c60078a01fb807da81e682f80a0ac1fae0f726a3b25e81066f419bb078ac03faa101066b29b2e92810fe8648061bb29681d8eca6a041eaa003d01e61062b428240b80b50a0078f41fc18a1070ac1ee507c841c391e606718bc83c003721c81068e82828066d819b4078901d22073881cf600ba6450428c9961b2e968107bb81ea6268d8eba6a042e400f00f107af01e6206ba81ab206b80187c06f901c2607bf01c340a0d41a5ccc02e5500107afc283807e9c1e390ec078ec19332fc064c44dc02e591414bd22d00ba6150402e990c1062c88a402e8c44100ba5110428290dc9648041e710649ffb2cc64112a0e62212b3066b877a5984a63b041d63061e3ee994e414be249fc18a2079d818e406210adccf65d72cec16ec0ec9748041cb60086a506c8c1b0007bc01ee807de8186e07ab802150c4107be4021d0d811a6294ca81061c05f52de5972cec10853108041e6dba63109059f81941afc002ec2824078941e2707a9c286e074ddb90025d08812eb06cb0bc53c418e05285821cc42011585e5cf2c6c1532b10b07b72c4241002d8c9d942814eca65b10b065d72c6c1fecb109040063b01b81de0002b82bc2c19060ec1dfb0619c1c81bda077dc1ba3 (cond (Nat.blt j 30) 0x41a24072901ca6fba5209041d75074fdccc8cba5be96c1104e8207cf03d4ec01c7e3b307bd03f8000d86440430af4fb001b0acc1ef107ce42bb63a592814f9004ec192107e94efd3801e3d06ee4013b13a070801fea07ee0cb43064804dc207ec10dd0d81c6e0668828a55f16af06780013a241f6713906ffc1fe907edf73b2e28113528c32b4a900eb943041bf777507cc41aad00e9544041efedc9e54b057f003fa5541729431a041ce70020a18c013007eb44c44c8283b07bf41e7d079ec18e912e3403b720c106fd81fe207f801fb8060dc1faedcec98a0403b2a10100fec95052073cf723a52c107ca871231250f0065d01ea2079c10a41bec07a9860628d0a028323650f6630073e3fb2196414710a08c1eab06385ba4faddc019ad42d1a600db762041f2c068d81a30079901879d7eb84a041d35074b5c93ae3e56c10049c4a01e711240c20fe065bd0901be707a841e6b06fb418b307efc1ef776a073e41ea7761326067a41d250049c498206fb01fb62f9063b01e7012307bc81e7812206ba108d3d4196e001fa1124126125079c418bd0a0c4032a5181079b81ef040932007dc81e72079901e30078836fb292810639c1af306b941afd062bc036e50010a1ac1ef2079a81d2c50606598cbc196416a07ca098565c8fd86428610eca64804193f6858c3fc3b2612010679a9972cec1 0x51c909419ff06c9c1b233ae26b0028e106a8879c006617f06f37c0dc8758048d4287e09f84192a072c01ea0079e0542206a801afe067c81ae8232001901b45f45e01d710a0b41ffb28de81fbf13d07bf41a6906bb41fa97fa3c507cc43101a7b241e7700b964604ddd0801b2013046006ad86e11846c81bb8070d9ff80062079f41a3d072fc1d7d26c0aa005ec4f81db2079c81ae00a0800060069941fa537606ba41ef90ea142005e4207ff81e7a079c04f00785c81a6507be402a5944137306b9828c1ea606af01a38076b01d780a652d01c1700698c3721ce01371069c8f9d4c41e6e079b01ae20ac06fb83079da5b2e9681068d41d7501917306217136f06ba05b45b05ac5a99d01af21a71ac1c8fc4a372fe96c194cb53a04016f16e59f17036c06afc28f616a0758c1a3b7ec07dec1eef0a28c02e6104106b90607ff81fec17b07ec04b81fe407ee003b724c1064b4192b3610614c6881aef1272bf06fccc063901e6f0a1cc1cad1671661311a71bb66f101de5fa53109041ae006f9bfb254e4106ae475280bc011685acd9c1ae000b9435046dc5901d3d068d5f981f7506ae41ee9076079e41ff907f9c03fa94c1ec9fa5b0761ba96c1080081f611fd20084c953a043e05e41bbd06ff43ddf9509c1b7f428009163068b81f6e33f06ac81bc1e7213d068c018ee06a912941aa8)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x57d57b8283b07ff4d00d9844041c6c071a81a30fec651905eb19c4260c420117b718424166a328610a06e3194e81140b83c61b06e17186c10db8328057b001fb066ad98585be06ac036e10a01071941c672ae1718ec1007dc7e01a3f12b710e87b8196e0a2c41ce907f9c283938d2fa06de4c5ad98ba54a041a6e7775fbebafe6b0578c1ff53692fb336dbaec6b05df18916f419e206f818ed6e1d4e982c146a072b5cc6982c137282b731a04dcbfb18c641062c6dd718ec1db7e63b0436dd5201007b478c3b2e120106db419620a2941cbd7fe0ecb828043f81ffc0a5cc1e740a0b32e94864100ba5150402e945c100ba53704a070e01c7806eb17cc58c1aac07db01fe633a0e9842804c9803fad94142836406780297bfec6539060ad4c68142a4490dba748057ba7c65b054c9d82c184a753a04036e064d0287500ba635050b81ffc07ff829330d9742804806cdc36e8ca0174dba3a04035d098100a732204b0d721080402e9cd41070c4f5a300292b07f98293d064adce9f936ebf9ac1dbae65b042e9cca01063b01a372bf994864100a7531057d80194c9410029240a480029cc80100a532005b829cae86c111987aebd96c174a653a041e26017e767ae9e81065d81e7a0019e9181a7107ec55881af506bcc292a0c282b067b41ae5cba62190400731a30a08c1e7d00b984604032e1c81 0x41ff40c7b01826072e87b42a92fa5d2e8ec10a0ac0066e428fa0a0c90cd2e53a0186907ef01e34004a09849881ffb471066e01b27078bc28310a6a0286d0769429a60a3ec1d6107c841d2d0da8548050e81e6a0a3e01ff80a6a41b220a1988ecca91a41aa446346b069993c06e81fe81bc1bb4b34641e465ba53a051ac1fef073e7fb294e414b6090bd2d5390186507ee01e30001d770a3d47941cb30a397ca54a043b25ca014b54621e47fd0019b10a1f028ee06a881d22cba64390436e152010a5dc1af80a0f9009206b801ab2061a0b008e1efc1a7f22e06cdc19ae0a3c41d290a09c40d7b41881aaf06ac58996f0283700a8613046481b018695ff06fe81c2237767d4ad5fa0049002e8c5017bc066ac28740a1d8f940294c4811818630a17390a2edba109041ab806be18e11e8028c40c10a0c50e1d468166c09431080400a18029b70660669428e60734a007506e067f82901f220876e5072802a41d0006acc1af30a60d87548040366108107aa41f7f0a3d8eba7a0400668028e3073ec283b0a6c81daf7af0750707b87aa073061071f41ff2e994641071e01aee0a0a11b01ac1eaa06901106e941a6f13b06c9c28390a6c0197e0a1a5ebc37c1801ad8b41c7906fb58d03ae9d20106606ab12075630333003d489889428670a2e41ced069b56ed0069f5e997cc282548c0a6e01bf1727) (cond (Nat.blt j 34) 0x10da7428041a617e4da7eb6b0769fb16c10dba42807adbf96c1fec5319041ef8ba4c53b05f860a90c6810d982080509c1ab3074fc8690c281dc6e53b06eb18ca810dba2180402a26c1ae60848c1a2e076d12ec1bf207e9048001682a11712a26819f80a7a829e80a0ec293b0a4e41da10a2b41f61077941d6d0a798189b501f6f408889a029f2063cd106b8c39a992e8ec10a6fc9f82ec02dd4cc14028a54f107fe4d06c941b650728d70740a1fcfd4037210810dc841804fbc1ff10a7f01a7f43a0a094fd0ee9d46d82c13bb070aa5d6d86c1070fc325d4e010cba848041d35a82b61b06a16d86c100ba83704d00a832006532e0e816650a2a8027313a274067a8292b34c06ad42e032e8ca010a78c02e90d4187cba4a0428764e200ba637041f3d0ecba380429b7432725433068d01aac47f24e9c1d2a97cba3a041f611a7d9eba4a0428a40a192532d8e810ec9428046c41cbc4276a1069a07987a46d8013006bbc1b2f0a1a4efceec1caf004bc4e11943a81bbe5b9004b899899c2837066f829ae0a1cc1dab0a6b029210759c1f27074cc8461079c41fe70768428ff0a4bc1fff0a08428230a6c0e0a3a41fbd07d840372600106cb372fb2ac14605364e946147507ce41beb1429a40798c1c6307bdffa990e4146346f069a93d03981fec1e006aa03811c519d2f0286a1be1bf4b71e8470 (cond (Nat.blt j 35) 0x41b3e0be06ed828fc0a8d429b0077a0293806ae0297007ed81e2e079e82a3f0af06cf029e4061f019c1877062941ac182b075b05074f32e9d46410da7548044df69fb1ac10758c49018771c02f32f217952b069a42a390a3f8ad81fea06ce82e81bb20a3e018c18270a3c81e2a079d81f7a4333f8732427630a041afdedc6539043c3b718c241130ba3c61b06e9718ec113042a310a041cf473900bb0bacc06a17252406989606ec428eb06dc429a5076f4abc1fe307dcc28bb0a3f56a02901b310a6e4292d0a9a82a683fe0d98418043e6106010ba8418050f0fe41ab606af94b11a3f194424106dfc1da1075ec1d7907df436dd0a0172d007530307b6dcc24100ba736069edcca81061a0029d08015802e02e17c59d3e41a372c1ba60a3801b660a89c28ec078902a250a5e81db20a488a901fe80a5d81da800dba800428002a194410a3c02a670a2b82a2707706c9029ac0065215041cbf0749662994a810da84280438c3dd3fc1abf06adc0194c5414730f852006dc01b6e0f13e0ad94681060ffb6e8c24143806181d4e8c2c1075c402b72b6544f53bc1a2d0a7f428e227a07eb81afe07e06dd828bc0a5c01da80a3e01a780a4c01f7607ef8296206f06bf029a400a7650072e994e4147876b063902b72e99424166a523069903aea0a0107491d81f9b2e94c641062e83dc4af2e9d0e41 0x403abdc9eb6b0403a94ef009e252e9ce81009d81929009d1fd002737e0009cc1d31009c81d34009c01d6300e816c003a0078ec037f07988037d56200df16f8037bedcb53904037a1b700de7fb190e4100dd92cc0376feca6190403733b500dcc5c003722aa00dc3b72cc64100dbffb28c64100db45f4036afdc6319040369edc63190403680be00d992f40366fec6509040364fecb3090403622b100d80aac0360fec610904033d13d00cf7fb14424100ceffb0c4241007fd2a8033833400cd803b72cc100cd403fb29c1007e4be401f80ec00cc403fb19410029aa00ca96604032d00fec550401fa00b96410403293280a70a5a06bcbb15842820069fc1b700a7881dfa07306fb81a4508b4c5d9200ca002ea110107ba81bba00a84230458c5841b2100c90c941f3c1ab53d069ec29be077d802ea0d0100a83230662994e81bac653a043a60ca010fd06bec02ff2fe501f46954dc1a7506906e9029602e20a09829b4077982a650a4a81e620a98c39c29b8077c01ff606d982a670b706d9029e82418a600ba734047edba63904192b12957fdbae63b0402a18cc1070a8029cc4c107d8c9840194c8c1066e43fd1e44bcfec02f707617e5300a9801a6e06206df43b01bbd0a6c41de9062981ae73fd0ed073cc286b6b20ee00bd8bdc1d45f54bc1a6d06106ef028f606df02a3d0a488ae81fee))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x10a1b019829762660a907906226806c52d075f92ed4cc9fc2dc2a24078d1e17300cba8006a32d4e811760da832805ef000e30a3e01fbc0a59028ec07c901e6006dd82b330a2d01ba10a2e02a783660c2974071c01cb0065a13c25d698ec1078bc183016f0a1b41d029710038428ea06dd01e3a0a3d81fba1a1070a828b43237e041a079801e17e4c9001a00e0070a4c0be178063f828e906dcc29b70a2c41b7e0a2cc28f5166065f019ee063f1cb402e9d14106ee02d819fa0a2e81cac24c84187d7be5b6609818f41ea02fe22c32b63e117b19817b55e41d95e8ca765bacec10a5d400bd17d07098bc82b233e2242ec5d428e606dc029b40a2c028b20a3c82a262211f0648601c2206fd0bf13f428b807ec81caa06f892b96d01e7e63c181e36069ec8aa5f2e92815e9972a51b05ca594681a51b30b04c8c1f801780b80708428e11eb4c28ad501bfd4f807295edc02994d411fb0a88003b6d8c106fb428b106eec02e991c10b32f400feb670403ee99412cba05ac1b660a7b01ef40a29828e8a65b31b058e1fc01a53a8bf0aec21d042010a5a03f2992012b70a40d8e25d28c6c1078b07f000ae0a2dc1b610abf8cc428e30680c1fa7078b4bca5d728ec1002b028b506cfc29a316c06fd419ba1f962a2f8065d5d258c68133b00ec53e003b106db003ae06db403ae06db803ad06dcc03ab4ea (cond (Nat.blt j 38) 0x107a661061ac29f700da844047b819250a7ca90ed86c1070e429800f30a4a02ab60a3901bb107b9828fc07cc02a2607cf82b3f1bb06e982b631b3070f82ae60a3a01ec1a6c183072801ce00770a7e82a300a7d18f819231601a2070e01e600b50a507e17f1a4a8b653a05fa8f003c429261b11a90a7f81c3a3260acdcfd828fa06e90406ea4287406884192f0a3881baf062bc2079a8192d23e4c9c800f00a3e46c01c393250acd8fd41ba30c1ba80a1cc18ae06b0a3956ec1ec1c3553006ad02a2f0e70a3ac29251a80a7f41a20628074a599c2b600a38e996d46c1060b56c8290186406fd0cf8dc8d88dd4dd0cfcd802dc00ee0a2fc1bac0a3dc1ba11ae070dcf0799cc081ba35b1070b41bf30a3a400ed0a3d81f2e381e6a446b41c363220acccfc8192b0a4882ab00a2f81bab07b801ba00acf41c380ab8028e20750699829e40a898297e071e81cba065c87314f99c41d8bd41c3206f980372d9410ae07e0787ef0a9536120077cc5e1491498413953466a06ad14fb69f98ec184a731a0401a90e9070c94bc28fe0aab028ba06e9c1ebc0a3c81f260a7f01f340acd46c41b7c0ace41c360aaf81801e3ea85c63b0400e70a3c01cb40a7b81c741428fc0aaa828b806e941eba07c9029fa07cc82b331af06de82b371a7070c82aba0a2f01bc1a600bd070c01c340aaf01e66060d58d82872 0x4207a801865061f0dd828fc5f20b2071b03f829225ea070b018e50a256706bac2a660a4f029fe0a0c01cf00a8d01a3763f0a3e843ad3783770ee00498293b0a4bc1bb90a7f47981c6f11f90282f073bc2a3306ef828a9068d81ae50a3ed7c42c41c6b0fd0a48418e40a15f80a3dc1be427306efc1c2b2a75b50629bfad4c2410049028f91e4071b425ef0af071a43ec28ff5979c2e41c293a93aa0048c29380ab9828f406f841ef60a4b01bb60adcc78c1c6e0abd828f80ab069f02b67072c01cf04280a8a89181c6806ff03942b81fc1ce81af079c05c19b83670749b59c85f369f996c10048428f60a4a81cee101c660ad0a8a029360ab9028f206efc1ef4072b81bb40adc47841c6c0abd02a41a7a1c38c6b41e6e16e5a35a40b30a656806fe829f806091d4ed82c182a751a041ee05a600c1be0a800ec980054f6eba612810770029ae0f50fb0a4901ce81820a6a81c605bb53b078003e829230739c1bad0a8cd4c94d01ca7060ac2a210a4bc1ce90a5ec80ada86e81c650abb428ef0a2069cc29f10a3ac1bb80718c2f02b02981d95801dad1a775b631a059f4288c841bf2061984b420779098d5855a958d9dc1ae156b3d000292d0aaec28e906ed81eeb0a4841f350a8ac1f630ad9078041651a70da4208046a019a9003d828ff0738c29fd10292b0aae428e706ed01ee906ea428eb66d)) (cond (Nat.blt j 40) 0x10ace509c0365d1012f000a9751042aa107bfc1efbcba631904a843801d2e075b84949f418ef0fe9848056b4292900ed980041eec2e75e006ad44c8b9b63b29e810a1d407c4201a59067681d6c06ab418371f11f46f40041499000d226b0040aa9c0142be5006381f6b009601d3e0080aef0025607f80029e07db4038293a00e715dc035b00cba630402c3648f802c2a6500b0aa800282bbe00d0acb8034407ce40342b3a00c0acf4034292800f0aafc0401cb400f07df40381f7e00d07e840301fec00b0abb402c2af200a0abec0282b2800a0ad840282aae00a3403fae50100a0b20090a4a802029350070a59001829710050a5e001049000c2a7e0030a3f400848001ee1b412e0a58c29370a48c2921071dc1be10a894c5f9063b1fb02e42a42837071cc1cf712556e0a4a428234ff1da957b81e18941c3307bbc1b1ab4361d0a01068ec1c6e6ab379098e9ab98ed79c3917a0ddc1c029e4004b029211ec071d4a5f70b7071c448c29270a4d41bbf15a8d7b01c3106a27900b6533042e02a227e90a0d01cf40a8e25d32cec197cb54a043841de6004a028fd1e8071c465f30b3071b43fc29230a4c41bbb0a7fdf982831073c42a350639828d5a02b780a3ec293d0609c1be00a2ac1a3806bb19802a670c1ea1061997ac1c2d08eacdec01270a4c079c1c7015f941bba060981bbf0a2a81d60 (cond (Nat.blt j 41) 0x41a78064c8314ca4d88b88e06e806b800a106e0ab07d0a24c1f38401a7707ab02101cb8317b88d41dae001d4286629d52813290ab98006b0770a80650a907b0afba7ec6b048d4032e9d41067d8eba7ec5b04c8c6dc5f05f85c42930241f34065c262dd0a8100b74240419f500b7212048d085d94281067dd8f88dc00720a74c2a1d14b2fd072b4cd81ea30a6c6e9bb16c11f7d9ecb7a045d6dd314ec1001a81ac1b01b819c1cd96df06f0a106960407a94a908068fc1ae906980b981a61074fc1d7f0aae431363326fd0aac41bf41ff06bb0ad81f2b07bfd6e41ce516806988aec36e0c6012be2bb2b917c001a41941b01c41a81ec1fc19d606b9c1d7d0aadc1d3d068f41a3f2e4068f8218293706480c985e418a706280afd6dc1efd0698019252ba2b6001b01e41c01a01a41ac1901c67223074f018fd081a3c06b941a3e061e800750a006f0636c1fc1a019d906b06a078071988881d3b063f01d7b3c1ca1cb7531904ba06b81a352290698c036e9d01068d4aac7881a37001ad007506506758407c8818af0a532080614e986c122006afc1a3101206506f07a0670640690720626055380a3ec1dbf063e42ae73e9241c7b0a3c42c6606ad81f212a8074d57c01ef50ab944ac4a86efb6dd464112794db73a041e770a3c429f5139d9eca7a040201a418c184195906b06e066781814 0x1002103bd8b0010900cb535040102c3d0052002d4c4810040ae0a9b64cb3b0400d5003380082ca8002bc2c49081b2b064002d01fc2842b42a01ec2c42d43942f8806607dac02d4c441069069ec1a2d06aa402e944c14c526a60ce961ee1b31b51a81a20a59ee9f14ec1068b11941f6a0669a629cca81068b09b01a3027067727207eb49d6eb190a81001ec1ac3802bc1d42a82fc1aa407b9c18ccd41ce507ba429e95fb2306c1dbb71a0a59c00aa0ae07807a0a90b7764261076e87b83069d41aa3269201efcba6c31b05a901eb75f92220738c00b50ac0b20a40a70a30a80a20710bd07807e0a00a576223f076e01b01cee1e3072f85c58c81d787380b2941a781f7069e41b21069e87e4c8042f907eb0ca4ca19c97d41ea66736331a776932406eccc84c98c94c8800b40ab0b10a30a60a20a70a10700bc07707d07f0a40b1f0032cc4c1182ca376023d075d81db673606a073b01cbc1e1101a761f5069dc1aff069e07dcbf85c0029d4d412f607ea58bcc98c959bd7c81b2267007acc6918c0c85d98c8c1bb02fe32200b73120400730a20a70ad0a30710b00b70a573d23a076cc19c1ce91750a9c479c1a6e26207bd4886e97b0ec11a41b37fc002901f81c41ac2b82802d4285a581f3b101afaeba610906e9b146c1))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 11 12 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 2 3 4 <;> cases h 9 11 12 <;> decide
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
