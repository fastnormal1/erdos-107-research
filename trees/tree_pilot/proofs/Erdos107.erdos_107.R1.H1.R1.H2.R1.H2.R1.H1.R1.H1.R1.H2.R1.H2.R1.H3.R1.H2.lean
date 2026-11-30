import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100cba6304012600fa96504012400da96504012200da96304012000ca9650400fe00ba9610404c3f002a6184100300ca765040443e002a5d841002a40361d8c10029c0361d841002940321d8c10028c0321d8410028402e1d8c1001fc02e1d841001f44009876504007b000001f040261d8c1001fc03a1d501001f40321d501001ec02e1d501001e402e1d481001dc02e1d401002ec02a595c1002e402a59541002dc02a594c100300d865404007006d00876500400e700cba430400af00a96470400ad00a96450400ab00a964304070021d91c101a00876450407c021d518101d00875440406c021d508101c007654204007d00a963704007b00a963504007900a963304044021d4d0100f00875320404001d94d01001c402a588c100000003c1008762304018021d4981004008752404000000af04021d48810000000bc1007652204007300c432404007100b432404006f009432004006d008432404006b0084320040069007432404006700743220400650074320040063006432204006100643200407c0150c90101d00543200402802a585c100800a96150401802a584c100400a9605040000009f0402a580c10100043202040440148408100f0052100040340108410100b00421020402401084001007003210004000000cf0400002fc10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x421d50a01007f01d950a01007dc21d4ca01006a42194ca01007d81d94ca01009a032d0ca01009982e90ca01009903250ca01009882e50ca01009803210ca01008f82e10ca01008f031d0ca01008e82dd0ca01008e025d0ca01008d821d0ca01008d02990ca01008c82590ca01008c02190ca01008b81d90ca01008b03150ca01008a82d50ca01008a02550ca01008982150ca01006b421d50601006b81d950601006a421d4c601006a81d94c60100694321d42010068c2e1d42010068421d50201005fc21d4c201006801d94c201005ec21d48201007c0210c8201007b8150c8201005d421d44201005d81d944201007ac2e884201007a42dc842010079c21c8420100794298842010078c258842010078421884201006fc1d884201006f42d484201006ec25484201006e421484201006dc1d484201006d431084201006cc2d084201006c425084201006bc21084201006b41d084201006ac15084201006a469810c842010068c03fb6d410069003b72c41005fc03fb694100700edba50401a100ecba504017f17c00dcba504017d17a00dcba304017c00edc8404017a00edc8204017400dcb8704017200dcb8504010032a60010000000fc100ba98004016b00dcb7704016900dcb7504016700dcb7304006c00d987504006a00b987104013e00fed6504013c00fed6304013d00dcb6304013e 0x40221fa632190401ffda632190401fd371a9632190401fbfa532190401f9b9532190401f7a9532190401f598532190401f3f6532190401f1a6532190401fd373fedba09040371feda609040375372dcba60904036dfed960904036edcb9609040339fda96090403371efdca9609040365feda509040363fed6509040361feda409040365362dcba40904033dfeda30904036133edcba309040329fa96309040327da963090402b823f9876309040333fed5309040331fed620904032ffeda109040333330dcba10904032bfed61090402f9fa961090402f7da961090402a822f9876109040323fed51090402f1a9651090402fffed41090402fdfed31090402eba9631090403200edc9880401ae0fea9880401ac0fda9880401aa0eda9880401a80eca9880401a60eba9880402f40edc8580401a20ba98580402730fe87580402710ed875804026f0fc875804026d0ec875804026b0eb87580402690cb87580402670ba87580401f90ed86580401f70ec86580401f50cb86580402bc0edc84804016a0ba98480402b80edc7480402b60edc6480402370f875480402350e875480402330d875480402310c8754804022f0b8754804013a0ba983804022b0e875380402290c875380402270b875380401320ba98280402a00edc5280402210e875280401ff0c875280401fd0b875280401fb)) (cond (Nat.blt j 4) 0x1012f372dd8a4100f836a5d8a41010e3b21d8a41010db721d8a41010d36a1d8a41012bffb694a41012c372e54a41012bb72e14a41012b372dd4a410129ffb594a41012a372e50a41011cf6a590a4101090eae61d90a41011bea5950a4100c9d1f7fb6e8641011effb6d8641011e7fb698641011f51eb72e98641011d7fb658641011db72e5864101187f6a58641010fcbdf72a5864100ddb6a5d864100fbb721d864100fb36e1d864100fab6a1d864101197fb69464100baf72a5464101187fb5946410118b72d94641010b7ea594641010af6a594641010e7fb690641010f50eb72e9064100ee0cfe61d90641010cffb68c641010dd0d372e8c641010cb72e4c64100ad772a4c641010affb58c641010b372d8c64100fdfea58c64100fd76a58c64100e98cb661d8c64101087fb54c64100fbea594c64100ff7fb50c64100faea590c64100fe7fb68864100ff4feb72e8864100fe372e48641009ef72a4864100fc7fb58864100fcb72d88641009d77298864100eefea58864100ee76a58864100da8bc661d8864100fa372d4864100ecea594864100f9372d0864100ba661d0864100eb6a5908641008dceeffb4c8641008d4ef372cc8641008cff68c8641008c7b68c8641008bf6e4c8641008b76a4c8641008af69cc8641008a6a5cc86410089ff98c864100897f58c86410088fb58c8641 (cond (Nat.blt j 5) 0x7fb6dda410138179ffb69da41012fbfb29da41012f17a579b72e9da41013a9787fb65da41013a178b72e5da410139bf6a5da410139118f72a5da41014f16e7fb61da41014ebfb21da41014e3f721da41014d96db72e1da41014d3f6a1da41014c90df72a1da41010dd6b7fb6e9641016affb699641016bd6b372e996410169ffb659641016a372e59641015cff6a59641015c50a772a59641010a55fffb6e9241015f7fb699241016855fb72e99241015f372e592410159ff6a5924101594ff772a59241015db72dd9241011eb6a5d9241013cbb21d9241013c3721d9241013bb6a1d9241015b372e55241015ab72e15241015a372dd52410158ffb59524100fad587fb6e8e41014fffb6e4e41014f7fb6d8e41014effb698e41014fd4f372e98e41014dffb658e41014e372e58e410148ff6a58e4101484ee772a58e41014cb72dd8e41010db6a5d8e41012bb721d8e41012b36e1d8e41012ab6a1d8e4101497fb694e4100eaf72a54e4101487fb594e41013bfea594e41013b76a594e41013effb690e41013fd3f372e90e41013eb72e50e4100df772a50e41013cffb590e41013d372d90e41012ffea590e41012f76a590e41011b8fd661d90e41013b372d50e41012dea5950e4100dbd397fb6e8a410138ffb698a410139d39372e98a41012fffb658a410138372e58a41012aff6a58a41 0x40129849632a040127849532a0406fa623879432a0406f8122859432a0406f6759432a040676768742a040674768542a0406f0547432a0406f0cb3da1b040567932da1b0406eccb3d61b040563a32d61b0406eb6e8cbad41b0406e96e6cbad31b0406e4cb6d31b0406afa96d31b040567bada61a04063e876ba1b040535832ba1b040533732ba1b040531632ba1b0406a3963a61b0406a1962a61b04052b932a61b040529832a61b040527732a61b040525632a61b040523532a61b040675963a51b040673962a51b0404fd632a51b04066f963a41b04066d965a31b04066b964a31b040669963a31b040667962a31b040665964a21b04007e852961b04007d842961b0404eb07c832961b0404e9732961b0404e7532961b040075842931b0404e3532761b0405f2437651a0405f0427651a0405ee4bd327651a0404bb327631a0404b9532631b04062b964a30b040629961a30b040627965a10b040625963a10b040623962a10b04076125c828101a859610a040631759210a04062f749210a04062d549210a0405b4327650a040629547210a040627546210a0404ab621fedba69040625fecba690405fdfedb9690405eb5fbfeda9690405e9feca96904018ca4014cb0010d8c00cdc8008de405e25f85f5dcba96904008be000928c00818000ccc400928804e05f15eedcba8690405e9))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5d6ea5281009b616e9d281001833cbaed3b0407fba96ed3b0407ac876ed3b040060ab2e768ec1001828cb6da3b040234c96da3b0407a4876da3b0400608b2d368ec1001823060832eb58ec101ffb2e758ec101ff32e358ec101feb2df58ec10089b25f58ec10089ea1f58ec101fd32d758ec101fcb2d358ec101fc32e754ec101eeea5b54ec101fb32e750ec101edea5b50ec101da21db28ec101d9a1dae8ec101d921dae4ec1007ba16ea4e81007b1d6ea4e81007aa12ea4e81007a1d2ea4e810079952ea4e81007ce16e9ce81007c612e9ce81007bd52e9ce8101cc878e1da90ec101df659690ec1006da1525cec101ace1d258ec1006ca15258ec101ca1abe1da54ec101c99ab61da50ec101aae1d250ec1006ae125d4e81006a612594e8101e85dfb2eb58ac101df32df58ac101deb2d358ac10068661358ac101de5ddb2eb4cac101d86a5b4cac101dcb2d74cac101dc32f590a8101db1dbb2f50ca8101bb21dae8ac101baa1daccac1005d1d6ea4a81005ca12ea4a8101b905d61da94ac101b885ce1da8cac101cb65968cac101cf21690ca810198e1d258ac10058a15258ac101ae18fe1da50ac101ad98f61da4cac1004f21524cac1004ee125d4a81004e612594a81004da165d0a81018ce1e590a81004ca16590a81004c2165cca81004be125cca81018ae1e58ca81004aa1658ca81 (cond (Nat.blt j 8) 0x40060d3a9ff5ac1001862a97fd6b040064dfb6fe9ac1001935ed9fa6b040064cfb5fe9ac1001931edfcb6a040062ca1ff2da81001933cbaed6b040063ef2a7b5ac1001822ca7ed6b040060c325fb5ac100182ea97ed6b0400629b21fb5ac10018a4335a87ed6b0400628b21fa9ac10018a087edb6a040061fa1fb2da810018fccb9da6b040063eb2df69ac101ff8c9b25f69ac101ff2e5f69ac1001874c87da6b040061cae1f69ac100187087db96a040061ba1f2e5a810018b9a96fd5b0400639fb6fe96c10018e5ed7fa5b0400638fb6bd96c10018e1ed9f65b040062ffb5fd96c10018e3cbaed5b040062fb2e7696c10018a9a96da5b040062f418bacbad65b040062e32e7596c101cef2a7596c10018b4cb7d65b040062cb2f6a56810018b0cbdb75a040062bb2f69d68100aeb2769d6810018aacbda65a040062af2ebb52c1001873a96ed4b040060921dbb52c10018a2cb9da4b0402aec97da4b040061fb2db692c1001869a96da4b040061eb2d7692c100187b061e32eb592c1001876cb9d64b0406f9ca9d64b040061cb2e3592c1001870cb7d64b04027fa87d64b040061b32d7592c1009ca617592c1009db276dd281001866cbda74a040272c9da74a0400618b2f699281001860cbd654a0407be876ca4b0407bc876ba4b0407ba876b94b04026487ba94a04026285ba94a040260 0x53a5294183b7e962d5295cafc186f5548c3bcf26f7edb5c974a0419b6a5d0e41da942190419ad0b97328076a5cc6411d49d0c681da9431907590c42412f7527310a042e148201001836060c8bd09f2d7250a8162fc94ed3b0405e34b3076310805f0b9642804182d642d31b06d7258a816e7c96ed3b04052b0609d7e4aad2d45e497b9288edaac19909d8c281014a55cc2e15020128ee951d88281236a5c8641060b899ad325ca816ab0b500fa419662701c1915b94912b82d81820657a85caa5f592c12637b10b9742804182a427631a05509d86c15b20b85428048bc00628c9a8b81700d96470403590dc100d94350445f71a7a94ed3b05bb5ca94a05e9c03bd2ba064e80358c8c123d23f00d932305d658ca81754962b05fc82ea4ca015a5527631a04f47a4054be0064313042dd90a01054310804b4bd28000964320451215a70003b591414af00ed435056917994990c6812317e7008c84d9dd89063d15e85d17b9791d524cac122f0b5420805f91098c4281752931b076a4c424100e9d1a1090ef81b9da02ea5d6014a5754963b044b9db80065efb2ff6ac1001973edbfa9b040065d372fea6c100196fedfcb8a0403a0ebfca8a04006088196bedfa98a04006083b3ea628101ffb2faa628101ff01968cbda98a0400659b2f6a5e8100dafaebf5ac100192fea9fd6b040064b72a7f5ac1)) (cond (Nat.blt j 10) 0x40190844174b963a05ac99d8c74b962a0418b7087420805cae5868172b631a043f0ee32dbb4ec1779012a550606285be5245818ba061a12d1ab147be7b60fcb8580419781dccb9ed6b043f2dca0100b9624061ee58a8100b97200418ac0b3011f0f4ad4fd061855858852bd5ec7ec2d4182d0b685b974a050a82d8186862c662a97d65b06a5358ec1a97d63b042e5d52010ba94280552e5ce810b100954220432d50a01954d63b072fb65681012bc3ec4065c5ef44f42b15bc2b47ec0062d8b5aa00da9730418a547f0c3e72fb6628113a2ea66e011c89062c56e418b5236a5d0a4100b9740043f2dd2015a40628018b047c7a420193f84b972a072dfb5ac1a97d62b0599c046b465062b019eb062b818b00fcb988042ea5d2010be1c3f2e12012796a332184b932a041878238cb9ed3b059a59de12e58a810a44fc749632a04046243447ccbeda8a05ea55f42901873665010fd0f90ed1b83fb262010feca88043fb2ca010fecb48043fb2d6010fecb78043fb2e2014730e1064d5ecde842b81b110ba9728042b83061f818760a8066d59d2d32a4e81019883061a9900b542605007301df25d5086417ad63b0a60feb5280430658ad7aa528121fd42882a019735f90a50a301ea828cca018242c02a50d4138025d0841759420a04284190c4201282e1d0a0152b26f759642a057c81f0043753f (cond (Nat.blt j 11) 0x100b7543041a6a2e40fcb7380402e9cc810e200a743104dd61d2e8ec15fc5fa5fe7ba6e42bc27eb65da4b052e650a8c6c1063983f2d4a010fcb65805d6e50a815ff52b640a0418fe013f148419bc4f30ae07a0ba177214ec38419ff5a368600ed965042d419802dd9101d9742190418b20f4da874390404fc57e062f18e0192e061d9be17da5d758ac127d0610f16737004fb5244f50730b30e30a74ec0b2060c0182800fcb82042cc19ea00feb8605ff0185f256c19c91d196876ba07b2ea07e2b0062c0021d098106c5c1921429610a05ee025400710a832972b931a06a4f586c100193a006321504c3bd063ec04eb4f14c2a01a42e575e62a6062c17a97c05981f419ab7818018a80626f46ec06e063e8a00d963305adcbc56940358c9c100d53230418715bd0b96548055098c6c10619e5d7592c175b964a04f0fcb7580404e24f10600a00b00744b9729631a0612e58e8161a9c210c42010770063103072fb69e817a8a74d63b05d0a586c10ba74280404b94bf0765c29c55b4274061f81dc19790bd1242766a66a0061da5d358ec1743961b058d98d0fcbed97a041b80061985234cb9ed4b056cdaa41a64061d4afd4b43012e52cd10a107006d4d406b158896e01a65061e02e58ca0126d2232bd5ad6a7080729431a04ea418bf001861ee5928100b9642042e5906010b9061a43f2d9201 0x16b672ba61a061ee98a81066d002e527f060cd7ac2e994201001a660f10ba6328058e0a889f018a607c12213906834193e4a00fb0087424045066dc19af4de8c3ec7333641c5a29da43f4db47dc1835061d54e52c49016956b84f003b699411380fe26d0790ff1360bc0fec858041e41901ab8064e81e83d402dd0c416737ed74b3c369906010da642804cb43c41addf50ae58681493143cc37620f63661f0060b8186e5324aa42b610a040510ad8c281061b54cd4060e51ec05a400ba74205d0a8c6c159cc8d80006ab43a08d76d9086410f874280401d9088100b945006421505cad9068187b642a04197a001a7d0649c389eec385db402e5898100b6320043f2cca0119c98ce8cd182802e508010e0942a10b04182846a42b631a050acc4281060e804b9642a31b045b8006cac19ab066a41d9042010b874b632a0430628c884032d8d4132a7766fc3e84b8065d00079754ba2b052e1cd80078069e41a7787da64a044066901aed754b32b061532cec1770014f01d01a75401a790a90f356900b9752042d819a812876a06bac1ae7062e8290da8e2c18fa72c00a6433041d0c420162a2ae49454aa9d6d90a8100b64220419700fcb428054ad9068152b431a052972d3a8ec1fea310904053e00b972204b94b8c9ed895ef5b941e908cde51f5bfc1939136333931a40b05b014b94dc1981a67)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1701978171425310a04006afd4e216e4ca81068c4029d84c10617a5d698ec11760b97528045ec3b6dca011f322cb74d63b041945f432dd0a01174065085420806d769d281427310a043b6d4a014cc001b6f4201a952c017b81ae2068dc6957ec6b83b418e72750648c18fb26b0f506106af818f30f6063d418f12bd06a65bf5a95985d9cb8419fb00976330419a8009761304186773f67d7e76e5363365065cdaf5016717e1240bd0fa7ad3bd0c1a2f06dc1d2e4ca813fe528017a8684eec19751c19a106c8ce842f9d52e4ec100a94370650a986c1943a61b04cec8b438c3849067fd4ae4c681017905ed7c402e5d08112353e3b4874b93b04fd402dd0cc10ea1354fe3be067a802e4c8810ab0ec07400b9422064c6982c10e8076061fd38405bd264136176062d97885d17a89990c0cf019e4065c25ca986c1305bc7c04f019fd565347c419a376736577d2f70a73b142b731a050add4681973a61b065d6986c113e13c00b5422047b405b623d063ac1aa616f0638c18af5bb0688c5b578c1a74203b9ba72dfa9ac123e2aa0679bfa98864172766562384ba62a041b6987ba64a0419f350196907d974a63b04ce8795d0a986c1016e01a6d26a23600fcb840418b522b062cc18e3069f818bb0629c50a31291600a408aa418ad06f06b8c19650a512067f7f91c1a40234062e818a6720 (cond (Nat.blt j 14) 0x440a806887236a5e81066a01ba172e5281479001c3d62206b801abe57e008542604d43f06f0e00002a5cdc100a9747057802f40254c841068842ac025d48810f10cb9758041a373f9b87d64b041a2a0780ba06827c06ad800ef068cc653f743a61b041ab4529631a054a50c681060f2e5358ec10002a5d0010e90b22ac19a9406a00ba753805fa41c2c063c42e5d4e016a20cb95280432e50a01429751a04029d4541751a60b04029d44417f6b9da53a0432e4ca01329610a04ca544281064b2e57586c1019c9fd1cd17c9d2994e811a90198c1be706aa00372e44137d42b951a050ee546811a0143b6d0a0162e2bc0ba653806a5fd96c1140b4d653a06d3694e81f65310904d980636068e419e706fc96e4b8c19692241f42b12e517c06918274c067018d4b901bf11f317b0682b00edb75805ab7da94a057073069c216e50a81001b7c066d8021cc98106f994ca982c1068f801d508c1729651a041b6c7be067a8da1d2e94e81001be7460415b8c068e84f41d05b4214c420106b008543604fa0062f62866706f916a432e10a010ba84280610e986c147a46443c84b973a06e1358ec16f456a5660edb85804cf432dcca013a1ee4ca8184ba53a041a3c068b95a819a400b753104ffca1bc279164752961b05d4e586c10cb752806dd758ec100edb7404a0ed7528044a8184994399d5358ec1 0x5bedc985c92a81aa60074213041cb62602b81656a92dbc4e9d9ec3d04a1350c181aad1c19ff6c1ae7781adf0683363453f7b4da63a04325d52010bc0650be0db972804dd806f606dbc1be072542ba61a05c805b1291bb0e881cb16760ef3c1aa8c8da74a0419f985cb42a041b3012131406b81706460184cbc2e9d5201752a61b05a80029945410ba654807d95086413fd069e4e23047f069f512342ac171065bc60b2b4da73a042d9cc6982c1637069c43ec3f1bfe5ee98e8107f429731a04006d881bb36e96eb6e0376061881ca566a0e30f773073e7a0065a81a2406efc19fc6f400dca7305ae5bc458a12e98e8113c0ba6528041b7465db72a041ae8069e01aa274ba63a043dc032dd101c8db74a051bc8a04e41a6d0679c1a712a043ba61a061729d28185cb72a0652e98e8122006aac1afb54ba63a04e4655298ec128be032dd520175ba63a05d6e9868106ab01ae0531a60b06546982c1081e01dc19c00cb9748041a65ee99681069001a340c9542804029d51413fa01ac053f3188f806b56af12606ac90b01a3c071ad8c81bf833c06788b62e5f692c1409f0ca4b33d1e20ad0e1061d41f8e952a61b042c42ea5520106ab42c950a586c1529610a052fc1a2b065c57b4c981a77150a570641fab93d61b050c6982c1529310a0406ac6a607188c843b6e6201332066e2e36a5e810a3)) (cond (Nat.blt j 16) 0x1321141b7e06d99453806990c6fab8ca94a045cc1b2d56a1358ec1ecfda8a0402695358ec12bb3f6968101e9cfbdfcc1b3700a64350418f642a3fa06aa8e0718c1b26ec7fd6b06e32992810ecb858054c41b3b54ca63a0403b1d5010ec5428040070a01aeb2f42f1da97519075950864106dbc1eb6994424100aa4e0b7310804d98d9c0069ce1f298e8106ff41f613298e810ecb848043b210a0177f6e1428731a041aac0b87328041a2936037a180215088106d8969007331bf3e9437069bc1c3001da83b01ae0063b0b883c16ba9d7586c106cf41a21327610a054c9842c10ba7328069f594e81001bff06ec1cedd91cd4029d8cc172b3e1073c1ad44b8589cfdb8c9e9b1ab36f065b8da74a053881abe64036e98c1066d5c8c6d42b84c418e3063e6e769d2814f40b206db9239d92e5f58ec10e406720db0299f0a50cb95480428ee5758ec1081ab35a167906cc42f8000a753505d4e986c1060095310804006fcc5a41af66b8062e91901ce51370ba5428044f002a551c1427610a041dc19ed5675616d9a50a4c42810bf07d001bee72407381a9539c2941b6106bc4b885bc4c81c02d8ab802e5c9014fa33f073543761b051a4ac04dcab94f44e45c04b94adcc6814fc01c80af802a5d54116e12eb97d65b041b2506bec1af106a8c1a81a254e982c166843a0bd84b953a04006dd01be5 (cond (Nat.blt j 17) 0x42984ec1bf50a800fb018a6065c8742742977c0a401fc81ca606e7ff081d2b0a306ea5decfad09807f106d7fe061b01bb0063c01970072a524272b71fb2c506e902340da64219076990c6416b33eb070940072c41a0029d8dc1068a4f9cfa018ab07290f9401d0c4c13ff420066cb698c42411fa4311f862f0019683ff075e41b68061901ba80647f8071f498c1cc4a9d7298e81190fc1803b2dd60136a97ca63a06df299281068a01b7806e3be0650c974280407e006588fe41c77060f81ba20748001950dc165ba63a041882d01af6a5d524136d7eb6ce84c071c129d2940325d501128181bbe06e981ba246d729928123c3a34a736906bac8b61ee98e8100c874404321cca0106da01f43bc1aa01af736001cfd071b81c7c5ff0f8da75439076a550e413ef360b8ca75a072faa568137d001c6922f7e4067e050f370cf43ad50a01cbfda5a07aff696811e501eac1c6522b067d0cd01d3dfd6421904182b06dbda33d7bb064bc1baf06ddc1b7385ca64a0616e9928153122c3733390cb852805a899d0cbc1bccc81a727281a10e106ceb23b59281c8ed94a041a6c942d61b0407a97aa060901b684c1c3d00ba632043298c60122106498036a5d417b507188ff43b2e62010ecb63805ec6e729928137e00b9732041b2d074a9cb769d08641064b802e9958145d72992813b50722019e2 0x106cfc1d89169075bc400d65450519c1b660748418604a80ac072893d0f972fb5968123d3b80b016e070bc1bf716b2ae4f90a507606ef43c85901af52247ab00182c066b9194ef0183a062a81bee3ba06d901cff06cf064282c2e4183e4a63f0063b82a81ca0064a003590d414f14f54ed3e2401b232a875ba64a041c42b41a7000cb754052f4ed05a81c2b06fcc59caa93d723a9d28107106ee03b44fc1af01ff7a6006062941be9064a4edc1835060ec1b25066a41839073881be106efc1d6343d06b0620648c24e9240060a4294183623313b2bf5ac1079fd6431905bb10901c3e0018260a210f9800609418a006f9019243b2060c0183606c8019a4060d01cbd062e0506ef01bba074f90e019818fe102854feca6390403fb2d013e301ffc1bb94793ad3e306cbd39c9c4f4c00739418217fe07c581a3e072e4d069a8187c06f8018e00668018303fa3c1cad060b8183a07d4783e2190dc34360a1067a1806789bb93981d4325cca015bd3fc22e23000182871b813901c360678018f8463a75d64b042e9d4a0101ff1fe41825060aca060a41e11ccef4fd41cb4201a65064c41c2d07706f941b7712500542110769d4864114ced7a74d53b052f819f4066e80358c80132d32ba7d654a041b7a0638807f67f306094182307246d3b7072b803698cc1062a018b477e42a066d92e8325d4a01))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x61325ca81071e11fc0061ac1877061f53950bc18e9070b4fec1879067b43a41d2606a0653f906e8c1d3e3c1c3717707407514694242253327b07b7f71200ff071bc6d44880061d818670692e70e81419019ec074941ab21ceb01bec3ae7f6067e04b4fb8036994c13f16b922b3ee071a44bfd94c824106fd01b2c578289001867061cc18640e52c5cc0369d4c13f6061d018e4070a019e83f40769032e1520106f8df061dd2fd0a41927066f418ab5272203e73e957d20ea5fc51f41a29a75d63b041be61276b47ac07794fb07d41c6494ba53a052a6a759528106fbaa7594e8117112757106c9727b5d281742d61b0403a006b06888dd80060f418695d0e4fb4186b062ec1bff066fcfac186f4b74213b8063fc2ed1d920632c4cca066d53fc1df608380dfc1880061a018397ba2333ec061a818fe066f82e8186e060c01cae3a047406880f8835fc348e02cc32e142012bc2367337fb06facf801aff0b43e30b5001837070900215090126a0e3071cc4c4036a55410a906bf02ea54a013e2529731a059d29cf586c1001860066d91b42c896802e9d5011293e30618418b106fd4f84d4818654ad3ae0c5067dcee4dd4206ff45d02f4ef82900060bc2e98c601067d59d57c41c3300cb8520429cac5ca1be8ed43d4ee01af806bd1eb82a889c2a459c1be000e3bf060f418ad06fc419b13bd (cond (Nat.blt j 20) 0x1201ce81c1ab20018bf068b419e3065ac18317a5073ec1afb4f806fec6fc80700018be077e81c3407088021d0dc11819eb0087422041ce406ab831018f8068a9c881832060d01b28177256f80062ec1d6006cbc1a27066f41965063d41e6c079a01dfd072f41df5076dc182d060c41aad7a1721073dc1cf517606bdc1af34f4974d62b041bf61bac8ed97a0723b69e81c87e63b041a021cc8201070b14ca582c1062a7d953a056d800629018b9125437068a419bf521062d41cbb06ab5d073bc1ceb73f078a84067fc193d063b55a41e60077b41daf06a94182777976972106bbc19ef43842d42b0637736f706b9c182f6e36e15c214c820177a5c0214c98116a3d9072fc1b6906f3900018b0681cea078ac19bc072e01aaa073b1cf01ce8434062c818b64fe065981a26122061e01cf6074fd006a88036988c16fd2f4434503b6e12010cb840805d5402150081b85d62b041cb9186ae9d758ac173e422da97539041a2b00ed655041c6c060a81a6a768a97d53b040061dc1d351c8547610a041ae506b84182106cf4825db723b65681a95d63b0654b586c106000b072e41df8072ec1dfc066b41ca9069ec1cbd72d0629d3bc1937067dc1d3053f4fd447547632a0401d50dc106afdfec6aa16e98e810c8532804032e1081075b0453c00186f43353706edc5d54ef6a5d4a410fec848041de2 0x185ba62a041ca056e074d019e85700b256f2292fd4320f1071e00063d90941d25074f41e31072ec19f5072cd2d1390ff90fe5cb4c6c197d642a051b81abb00ed635041be856a0018f206f4b04e0063a41db2075c49141a81a2f065d41d29072dc1af3067c721358ac1c87d64b041d37072b42067552067841e01ce506b840072b01a6c490d51a40063b81ad5a41c6b1397eb080063b4a00ba9440419e500a9433040063a818e7063b819d5952a018e1076a80326104100ca846041c77077e4e074bc32108201201de6071901c325032150a010c321d0a0142b141a620018e4063a41854fc18bb081bf74a9065ad9ac1ca90678c0076859f1a801ca846b067881b2e00da643054a4cdc1e2b065ec006385e47f4af062e01d364b93e94274e1075c41bac6a04751bc2e006fd01a6a0018e047e4ae608071f435c5974d53b0419b0067072d01ab00018ed06d8c1979742960b04fc50901aa44220018bc063ac193f0728419bb53747a4cc3f8423070f42880062ec1c6e614d91e42ea5ce01062c41d7a3cc2c806e94300c8745049340062e018b7062d402610841514c818ae074b01c22101d2217bd984219052d99d51a81de92b506fa41a3f065fccaca4f106a8c1a7d721b87d63b041cba12117d001e6852953006bd41dfb0018b352e471060d01cfe073f03072a81bfe061e13ec025885c10019ee)) (cond (Nat.blt j 22) 0x1da9f65b040064dc193b066541c6a0b45b2525077d43b8eec3ac312b281d7e4c1e76079d1bd01e7a53706799fd03c81d6e06ce02e0206bf91ac1ea0762067c06c01849c81d81d74068d96a16a81b2c001938064e819360b35b10650ed503a8032a10813b9129211079d02881eeb072e9cdc975490403fb2101070f0192a87eda4a041c656ef52000dba90041def1634b92244a1060b91f4b901d3200cb97604cd89dc1aab0669c1eec073bca9c1a2f06fddab690f586c1072f00064b4192e077b01eb40787bd76500da935041b6e7ec075901b3606cb9e902baa5358ac1074dce81bac02a485c106a9819e4065d07bc02a5844184a632a0612994a8157006dcc1a730748dbf598e12e8ca81329060c8187206fb9ff9525842810b327b0019250a206c07388025d0c414c03b2e1413a70f70ba0b7070d95f93853c418fa0778c1d6a38246e467540075a41cbf0778054fa062c51a1d0a4c6c152106ae01ebd07aec1bec00a931105afdd2594e81069e81ae0073b1cb94e81aec06b995ec4c49948e49981d22072907a00063f81e370086426041d3206bf81d6407a941dbb078e01ce2067f1c072e818f4075c91dccc01ee073615bc84bd294cbc8e9af0ba81ba0065981cea754ba3b041ebc0789c1c7d2ec542960b04025d4cc126f0a7001db707a06b810c50b41e62720066c90c82e990a01 (cond (Nat.blt j 23) 0x1001e335a1526310a05f8cabd5e369950e415e0001972065e01e30101be1078c8e4780ef5ed00cb9840419b05fc5254f1073c01e214e0975d32b05cdc1ba7001dbc2d8d1980196607ae0588fbc018c844107c801efe06ddc1abf1fe0c1ead0609cf8dedc5a01efc072841d272315f953347576d52806edd2b18872ffaa28100196c078b084720e95e752a074a430b9076dc2066ad48159c1dfc47400196b065881de01d8c0fac1efb1fb0e85e607ad025e7074e0790da81d700b8076d8aa035e8529072981c7e13f079846d41af43ef52563a37e1b74b1233070d80065a8662f2a70979c39d7954a01ceb072dc1cb552e078f98e5490484df4ac03f8ac4a901cef07bc01d6d076c418f94b006c841c3506c23300196e065a4562e0e65e45270b0537065801e27066a81bf206ba81aa0068a019e4066e14b818ee47d074a81ca4071f3f698c6411f8078f86c8ef54881d2536806a2a52cdecc4aefda6109041db273ba61a056b8c2ac2ad074e4d33038f0019650e25e05230ac533064f01dba0788c1dbc00eda66041cc1881c7f071dc1e3a3803fb29415e0064dbfb2dda4106fac1ae3069e41a21066f419b10639d1d81d2336206ca7fa98c641a64d63b046a8ed41cfd06227d0edb7480432dd0201371749610a0528c1c24076a2dcf586c15a4087310804a84a881d2e531960b04c902ea54e01 0x58e41d98ec1c01b41cf13839d695d07c8c1bff061f41df506f9c1e7c626076e41d296ad175172217b81bf54f70759c1ab319d2594a81a65d32b04bb93dd518c4281078881cb042fa62d31b040078894cd0e93d18c01de82eb072b8eb69974c6c10019ba066dc1bd8d01cc1a41efc06fe01876077b81be01346325ff07489a985b9ef81ba4071c96959f15f81981cea581d74073c81ead571079d43258820124018c8001077f13c0b9c3259520100da655041b6a06aa01962076c81d3c3e6071cb694c82416e73a70019b4578401eec075d81ef606fc81870077a01bba079bc1c20147a69934cac1077ec1df9077dc1be75f8573a64ed3b041cfa5bf6a284c962a045940066b41e6b301ee8075c879a99354ec107afc1ab1075a41ef1749642a0550764208041873443a1d0a01076a81db8101b7634f0096540041d2b5b42fd3b37f5da953190404ba1e35f36220749c019508413b02e006ddb6994c641c96ed5b042940066881ee706f8c1861076e41bab079801ee1060ec1ee50ef077ac1f380749c2a4fddcfc6e8c07be81da3073f41db1192d9fac6fe98f506c146f1ba07599ce9bc81b3c06dd81c7400a941306a5750ec1529410a045ac0078ec1b6a7a824306a881d627366ee069dbb50c42411d3b000c9642805ca5906815a9a64d31b041c6d00187457300a9431041a7b069bc1d3b72f))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41aca076ea135d4e81761064001cb2fa631090506f16ed1d101090025d510107f90187b07db4361d0a0107bed6a41ff20075421045a86881e77077ac03b5d9414b02f26fc0ed742805d3698e8143e4312ec00a6315040298c4c15a107f841bea06fa1c8a5d2e8ec10cb971804a56a631a50b041cb3201dab12d183b6e5e010729003b6d941631ba0b05d36d8e8102e5768ec14cbc8dd80068955dd030437b148184840068901fb2061a41f3b076ed5d9bdc1fe1429501f690768c390025cc44139d2e54e8124de2e7699681a653209043f36e594641b96da5b041e210669403b69541073994e6e4f546c184cb93a040071cc1a39532ba0b04fa1d36d4e81fa5320905bf000096530041c64065d8ae36e584241961ba0b043b6e5601071ac0067c43c9d4ee86c1072bc1b3f00a910304d9550a442c1db9531904ae40067a419e607a9058d6d04b5691984289aac1f998d6b41e01c35075074841cf907af16801941da35874fa5a962d0c963280488a98f546c153e3ea1be075955258ca813ee33874025d4c410759c0194c8c10e306de1f077a81cb00019e3067801f1a944f56b95f98ec1e18f41c81bc1cf3403a569df073ec1eb657a07c941bad0c1e2b075846e8f98253a1340fc6376af6394646381b4077f48e4d8405250bf5fa07de4381fb81ba00019e1066f9f941bab07a6a313b5ac57c (cond (Nat.blt j 26) 0x41c320759836594e0136500b356d41d6c07a88c074f82cd4ca842c1732910b06df694e81478001a770a0ac18e207ed01e3441c901daa075d82860a974209046e9d0a442c15bb06891bc028350a0cc02a440416f0073d41d39074dcee819ab742ba1b04db81d3c1836e58e016f1134b7da65a06dd7686c1a654219041e765a9075800b96da1b042841a41cec001a6c0a08018b707ea41e290a7075ac1eb55e61cc5a00b96318056998e65e99528106ac5d8c32e5ca01080069bb6e5d0e410603e306be00069b01eaf0097422059fcaa01a787623f9073981aac4e837d542a60b05088f82e7695281b9d654a05dc4dd400699c1a6107fd418ac07df93881e701b507fa56ec2824434077f81f01d60491070a03474061e91cc2073901bbc06be81aaa068c8282107ff52dc1f6c3bd47216762f43116846633446c3334aa060e15cc0074fc80c007a6ec075e81f35074f81eb26ee4b14b50ff001a643ba07fc818a907dec1dfb381c25060cd70097435050c0e5b70a0805e46c41ea600b754404de56d11b89b9300da63105cd118f23b6de8107fc943cbedd57d55a0739c1e5c076fc007fb418a407dd81df6074e0907080182e490b0a1ad2c1a720ed8428041f245b207fec5d01ea16e5075cc1f2e06eb41a7d06984dc036dd52010db742805cdcdcd6b9d0ee86c142a075c8c72e07fb4f0d1818577 0x11b24ae06742c06ce0012977b078841ded07d859bb2e7a9ac17e6072d15801c66063925d298ac152446926e001aeb077a91c9d9c1ee6078d8800ba9220442802a484c1401ce23bc0ea72e00da3270400097211041aaf07bd4ee0283e38025d4841001de387cb92a06132e4a8107bc41dff4607e352d070ec0b92d61b06e4b686c10769803b684c10768403b699c100ea61404029840c101184eb1cd86d41eb5002eae574cac100eda35041cee001abc432064841ff3079cc1bc1e9d8c1de9076d42872070d43a41a81c31070bc0298c44143c075e1ee01c7473123707ac01e203ef7b606898d077c81c620e10be073d06dce3ce9c6f02d8007f8c1ab606ad01aba00974250579d9d8025d08c10a19818fd07fbc1e6f0760086546041e74009643505cf41dafa974219057d5d0a546c11ae068f7725086417280a1a4286700a9511046b403259001727070981c24070e01c6a077b81ea6077d81df43f17ac06b901de80ed8548048f8c070a464260b30bd786b01d6d106c4fc42ad8ca842c137b07ab1524c82810b40739c007fc81e2c37007aa88842cc025cc8c107394000b9613041d2306fe41bfb0b806786596e86c100dcb6106176d8e815e41a384cb63a051dc1ea30b73690789400a0ec1bf80a0e42833063a81fbc078f0e75b963a057d96fc1e2307a84416000edb9505bf01bfa)) (cond (Nat.blt j 28) 0x54cd58036e5d2015c006d881a2b064e419ff46575d5298ac1b8da75a05c2ed2ec06cad2d8af10adbcc07e6079d0282f078e01b6484da73a061769ce812c19760ed840804ae01af706c9c1b3f06cadcae9828143f4a2067e019a800b7525041abfc8db75a04b9807bf0a3b81ab53419a7079b42828078c41b3d0e10cb96480616e58e816a867185b962a059a41f6c2419fe069db1369ce81b8da73a0597f712812ae06cd5eac1fba00db977053c4032e5dc1c8d975a04325d4e012bb06acc07b40a38c1aaa0cb8328041e6107ff01e2506cc4025cc941973a60b055c87a840679d4cc707bdc36dcc20146c4ed06cb018322a5b8da53a0400075321050c0acf2369d681014b41ef14674e8060b539029ddf478000b20a2c419680a0e81eba1387aa078c01dfc06b0e16310bf06a07d9028a31a1ee58e810b96308058f0abc1e380d5c41d60eda630904d99fec006be5dd11dddd41e64004cc2b428ac0658c283507ad41998b02e81941f3f0a1f9aec2c5e944071b41ae906bb41a350db975805dcc1e62c8db97a041e332aa07743007eb81d637b1001f6206bec1b241300aa0a2a419600a0c81eb20636290b706207cf0287b07f0a38821d04201009741505ad8018c84c10ab0b6077c51b9d069d41a77151e4876e131749532a041e3c0a0f0e26b4e207c80025c84c14121b43b9076cc2e9d0201 (cond (Nat.blt j 29) 0x4325c820107fa401cc808106cc06062813f41e20073d81c3206ae1ef52aa5d6e8ec1975ba1b053b01f2407e981dfc651ba0b065ed94e81001b7c061e5ce8182907abc1e7b4e80605e0061d5bac523e2480f4077a41e61078fc183906ace597686c10ed972805ed9ad128c4b25f699681001ced7f706abc1d2d7b46b24a14ab53e001b771b2060901eb20a1b41e7612c07b32b481872577735241fbe47efa97219046061d5fd53896e88e2df658e810edf698e8101a9c6b8182007a981e7207f988cc29db881e01de02ed060c03acc078da5cb686c1001b774ed541ce6972ba1b0400a1a41fe806dd4186c00c9742041eaf37500dca630569c907e9028f30698a131cca8184ca62a05ab10ab1f658e8100a6213041862076d81d624b50609860ed9748053901cbd0608c1aa597db63a0400a1801b6c5a00076326041f7c072f81c7406ff17a10c41d6607eb019bc068e81a3457d5b907dc01db006588193c06cd81d3e2fd4b14e1b97da2b0400a1c81b637210a3dc19ae0b307c982d028a007c81fc0c881e6206db81ef607a801ca200dc873041b7f0618c1ce907de41b7b0778c1cbb071c41bf906ea57942e428fe06a8d0b8286d0758c1ae507ea41fa3066df21f58ac1701a360a3841c3207dc01dac061f16b321f58ec13c806a9c1a2f5ae22614025d494156e07df828ac07cc92a25ee94e81 0x41d3c1610ae86c17294ae00b874504183243107e890861cee86c1001e6207ab07dc18621720028bc06f8828ac5fc1fd07b841bed061bc2976068b4e845dc399e80b07bfc28028e107cd41f2d0c8540804321506010a48c025d514136f547631a041bab06eb41de97f31435ec00a6215046d18a01b68370067e8dbc1b24062882881da4001be2061a4dec1eef07aec1d37074d418bf081af306be41b6736f0ad36e062d41e295280a1e018bb0618d4e04cc187713c001be107a801d3006de94dccf5df418ba062d149c00a3f428212f47f6542610b041ea60028b206ee02f1dd85b4296c5f21f3061941ef30a2b81eeb07add60076322041dfc06da01b6a28293d07ee81ffe06e88d52307b5fb7632418b4062c818b00602790edb5480470c1aed101e7bb5da63a044b4006d95fc11f13e83e85901e771661656ee07eec1ea5001ea006ba81e7806db9bb42e594e0116447b063f432d4ca010069d1f00074a01c6647b00282706ee539e1329ce8184c973a041af3062a41d25001bb107aa82527062a81d24071891dc00054213041b3a060d81ee40a1fc1ebc07aa01cfe06ec81ae00a0ddf953bdd4ae86c100753200423ba062918a92fc006ddc1cfb0789484f307eb41e2327e99442410db653804183f001ffe06ea46f818303370a713807af8287907ad81ea2791c818a0061f8ea968cd33b))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x4187c0a1846576eda6319048a01c26064b84ec3887a91d14b05dc1ef40c1e7e22007b667438973ba1b0400a4a41fb000754330418aa072fcccc19737bc54b963a041c221371e6470069e036150a010a4e428fa3f70a1a599828ba632061d8036dd48163f076801eaa0639818ea00ed754043b550a0154d963a05536d8e8154db73a0418e322406d842b58f10b65cf686c10028fe0709818b107cdc1c77066f41fe907c8c1fb1073ec1f3f0a3e81c2d0a2c81bf5075e58f81ff107fad20d76328041af677206d6a347d06fe01cba47c5e406480b07ca2172dd281521725d2811af08186e187bc6e9cd46e40075d590ee86c1fa643190436d90a01062e0006ff9dac1bf15bd06bbc283906fb59f01c6f079ec97ff42f975ba4b046cdcbc7e47a836d8ca01062d400a0d81c6c066c81fbe075bb217692c1063e4032148810c85208041f7346207dbc18604f176dd2817fb1a3a64310904789fdc007cb828e906ff01be4075a17b41f260a6941b3018507be0207980852d66807e981fb05325300028ae062b41879c8db64a046e81fa484db63a0400759190ae86c106efcf8a172d92814660a297e99086410629c00a0d8187807bf81eea06b812bc1b6c068d829a707fc01d64063b8237f36d07ca01d60063b01b220c006dac29a6075942970524145881eaf001be707fb81b6a0098631050a18c681 (cond (Nat.blt j 32) 0x5fe4207a988847952f81c97c41f7800296c0a3b41c782ad0b10a2f42a2807fed206107dc41ff3063fc2a19b17b81fa506ea5c0a0f418bf4da5610a0fc19756714eb59ab0187e5c6f81e3100edb84041f7c07eb02967065b0196e0a090287607fd829ff6a447823d2b00a0b89c901e2643a41b041ce16e5928187d964a041e27064adc0659d88471e607cc48899cd994406dae50ee86c1943da1b0464e807dec00a1b01fe85e5c87da4b04507dbe172e4e8100a062bd888286907f9578a1f2e5281b93da1b06e5368ec107ca14a50c281643a10b040071a09f41f610a10a2b41fe3063bc1e18f115be07dd41b7930282f0a7e01feb009653504282c062ba10ee86c120196363f067fc29f00a0942821009632205eb819f8072e0d077e819ac5f95f206298b8028602e25b907ccae4f506c10044ed0a7b40643a61b048c829eb0da6328040070fc1c685b5063981f6c07ce01eba076c81cf0072b9af02ac1ff8074e029e77a0066dae57592c15225e207f941ff5074bc19f55aa6795eb07fa419b7002931070dc1c666710618c1aa2062cd4d82974062c9de4250c4201004310205dd85883076b9ae029e5d2986c1077edded7857880064b019325ba00292c06807ecc287d66c062fc1f6d0a4a01f6507cc41da70738c1c23070ec1b690a380f069f418ae14cdc296f6663fd065dd8e1d84286f7e0 0x10a80ea0a3ac196d0e86fc001c2c07f901f8192b0ee502ab50a29019ac0a0e829f50a0c81ffe06d067e81a22070d1bf89ac1ee007af860a49028ec5780e3277140258c901061b43b019f742506594bfc28ff0a1e5ac4025948010b60a3881eba069b94990428107fbc00a8d828e026c0ad0c3a42820067f019620a1e000a1ec19763ff0e84f50ee062a000a8d028be26a0a2d819f806d90187f0ab06598025d0cc1067c76e50c641676001cfb075f40073e81de0001cf97fd001cf8079f80073df6a1cc641001cf2dc96319040073c09880073a41f66001cf2668001cf156d001cea065940073a418a7001ce863d001cee0ba8548040073d17d00073910ac00738c18b1001ce24af001ce80ba8528040073b93a40072f81869001ce46b8001ceb0608c0072ec1924001ce95a4001cb90ba9718040072ec03b2a101001cba00ea8730400a4b96880072e402ea1481001cbf4a1001caf00ba946040072a80261904100297500a76470400a68c025d90c1001ca40098541040072d1e840072a402a1cdc100297c6bc001cb000ba722040071f8026148410029ac00865260400a6a8021948810029636a70029726b30028e47ac0028e31a50028e20053215040071e4ab82c81897bc19200a966d0a8a41ffc4c1ff40a2f81fae0a5a41fa607dc81baa7428600a0f818e05028266c196e065d81972672)) (cond (Nat.blt j 34) 0x1529641a04f8d9068c2c100de419eb0a1e42a340a1c4283d17d0abd029a90a2fc28e312d0737d00ac068e41a61068f5cf460a4ad6dc48840a2edd901a3f2e10a18c1a372f66bd061c98c6902c1631a30b041fef07fc41af50f80a48418ac16900607dc002590dc10abb01c37062a44a000a70a2e819b506012700ba6360402e58c81001a350ac9418bc0e800db9630448c1a2e065f01c320bf2ad632a30b041fa1061dc1ff707fa429f0067c4d9c3c0187a75cb94a05ac9b9c2838942da1b041a330a1851b819bb06dec3fb1d6010a3a31fb65281003f819028b00a5e819bc0a188282e074e81fb007aa01de607691ec868428ee078b81d01aac0a2f1aa04066add5298ec1065070b9da75a0491c00a0ac1fad0768428eb7af078ac1aa90a2e5a941e230a5dc5f81c41de307a943ec1842ae20a2d43b028b10a2b419b90a0fc1d370a3e428f70f5246065981aa1142aa60a4b54fd69801508081975a64b042aa206ba650a982c1071067066e02938264060f41879061b1ad89a5af5a901b20722002ae47419b50a0ec47da95cb1c9daa00074eae5f592c16b96af002ab306c06a064fddeda9c19280a58000a307dbc1eeb06fdc18380a584189abc196e7336b7734074dc007fa01c3200a3103041ff700ba314041ae600cec4fc3bd5066b44d9be81902ab60a2a438028a10a5ac1fff0ae081e79 (cond (Nat.blt j 35) 0x17b1061ac29e807db019f506ee800aaf41b42b600a4cc02594c411002550c410a4ac1eb3541ea30065433041eae0a1f829f23e2068d028ba0a2982af0078f81aaa1370a2c828be7a607ef01eaa58ff841c283c07d98506199dd860a79000690a1f429f13e1068cc28b90a2942aef078f41aa97a50f51360a2c428bd0bb078fc29730a5c57fc1b6506013807eed50ac8d4079fc1e7d06cfc296b3fd0096433041ea83caecbfa9b0440a0e41f63942a30b041862772527641a0429bf001b72864da3b0419ea0c864280429bc85b642a054069cf23b6da810a2991ac00c764280429600a3f029e606a88032e59010680cb94180428a841106888f069c7edb6a040db94219041c330a6b4019485c106ba032e59601073a44c01f33001bb6070a819bd0a6c000aca028fb3ad067fc28ad0a9a02871542abb078a41a6d0aae428a50aba829730a3bc28ed7780a6841a790699c50a48c02590c4106b9029360a0881e680619c1bb67a20b9652804c8194a902c10028ef0a6e419fb0a284286d4a4079a41e6506ca6dd7692c10a4c9df818e972b941a044b64da3b041b380cb642804007ff81f28941a30b041827060a803a20a198a0aac01dfe069981e24135b96d43b06e5b68ec12fd07fe81f242af0609418650a0e9be40350c4c1b94d31b0418b3479078eae5b692c1b95da4b04193d6f40a6802962 0x10a3f82ab906af81e7c0a0d02964443061a96f58f137b007391fddfd801d8c8017f8068e5f88407ec428a5067d01d7f00f0a5882a2c3fc069b828f40a3802902b2a079e01ae47e00f60a3f02ab706af02832137101ff4061bc2afc07e881fa0061cc1bf007d07fd88ac5cc18fe7e17f57ae7f7642a10b06dcf686c10a288030293f0a8a4fe41a6b0a3c428bd0a10ac9c1e7506b845b828e90f30a3e42ab406ae41abb6217f100975410481419e9074d81d3007df81f7c07de01b760a688307ed018fa064c1ea8297adb74319040068a018a94e0b74da3b05e9c00abb01a660a3b028b8070a01bfc06ea81eb20a1b81f7806dca50e8c2c1061dc010c4001061e403f10a2d41e42aff079b42afd079cc6936e58c641071067841f7406fe002a4c4c1061d01eab074073767066c1cb829b50029340a7f8fb828b20760abf01e6a0e806ac81a600a3b82aa906ab828e60a2a84079c0685bfc025d50c13f47e5082ae506c00fb028b00740abe81e68079a96ac477e00fac1a3d0a38c2b81ce70730a29c29310a4cc28af0abe41e6706acc58028bb7af0a3ac2aa606aac1e6918029951415a962806be9df1ed5f8d5e8193db7da64a0429ebb5da64a05f8019f77e46a806df94ae586810a1841d65001b828a20a4b029f63e6068e028be0a2a82af4079881aae7aa0a3982aa106a98213d063a019b8576)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x172b951a055068c2c1060dedf6952810039c80a3ec1890fc1ab10a4dc29230adb41ebb06c9c6d0292f0a1d41f77064fc02e594810afb82a6c0a9a83b6d96010639018e5065ec35b20639c1bf37ef36cb74d32b042838010ec28ff0e30ada41eb70a7ec296b077bc1b21075ec293d07efc3fc1bed0a38e132d8a81b62da1b0406c4c90e01aaa0a4e02af30a3f03802b6607ad01af807ad8286e5c2b3c0a5a029647630a6e81af23099c1d8c8201068a1ff01a01d75075a41d3b0096313041b2207ee81fa806cc81fbe152f50807065d418261098c0195094136000653210428be0a5f90c0072a064c82aff0a1bc29a107fac0b75da3b04dfc2b610a5ed2f0df580a2e400b80a1982b3c4300a3d018b8060c6d8f686c1932a10b0428b6010b428f10b50acec1ea912706bc4c065f029390a7b42b31401a7f0a4941af51a20a3f41eab0ad8428af07f841be306eec0194c0c14370065313041faf0a09c014c40017217fa071b829f80a7d82af665a310a0419680a7e41d63975a31b06568c42810b96508041fe412307aa10bc32e54201652a31b06e5768ac10a88c0150881a740a3e828e60aa0acc01e7e06ba85dc28f20fc0a0e01df20aca95dc1fb606ee01bf842d07e9828240a0981c7a754a32b041a3b0a7f41b2d1b40758432d5020154b962a0403fe069c028f60a3882982b2c079e81ae67e2 (cond (Nat.blt j 38) 0x40194c4410a0b82a6207a0095304a906bec29a90ad90296d1310aedc1f2506da418a10a6841b715f00a9dc1dfd0b0d42ab5db7520906132dca8184b952a042be3952a10b042a790a4b6dcb686c1001ff507eac029944c1073e01df60a9f82aae076d81a29012841af30a5e429651290aebc1efd06da43b6e0e01069163075f81d7c0a4f028c2bf90aeb0b1f1179077c01dfa00853210402150d410a6d860aee42ba00adb02a720a88028ba468141b6a06deb2e7b56c10a3bc2833931a50b06dd354ec1071941871065c801220630a4d81df40096534042c2d1734790a4f519ee5b54ec1467ed532090404760a4e83f82ba407bc85c01b3a061fdf0a4c81e41ef406ba0296e0a7902ccc07ca0a07be002e58d414632280f63f24340a1e76e4c42410a3b81ff83a3073e81aae0a4b82b760a8d029a437306ceae4b4c6c10a5d4dd8ddc2a670a9fc182c065cd1e950a8c6c1542931b05da019b03f4728651a30b05fa6e574c6c1429510a0400700af9829bb0065431041f3846c0a4c03d02b7a00a6531041efd07ba4d0adcc2a21762065a82b6f0a5ec2b3706cdc206d9c7002b720a5d81b2406d0af8c29b400754310429b70f14829250a1fd1a41abb0a5841d6d9768ec1060f832d9520106fe61ed8ca810669c2a3a0028bf07fa42867075fc1cbf0a8cc2ba7951a30b042ba174b951a042a37335 0x41d2b0aae41f33072c41ee70a6f42b780a6845942beb07ce41b7d07cec2be10a88c29ed0a7ac2a3f06e8c29bf636081ba706c842b3e0a2a4286d069902ae9066f41abd7b4066f018b5141f75061dc28f50a8a404bc0a6805902bea07ce029ec06e8829be0af802a3e0a88828f206cb829b4341f32072c02989fc1fae074a82ab807b981ff60a6f02b7706df01f3a1c6962ba1b041aac101c6f4f30ab9c19bb06aedec93b418b32c2a750a8a7e94c42414ac00fa655051cc1b3d00907b885825ae94e8107fc658ee86c1edb9639052d41b270a5e42be307cc429e506dec29b762e06ddde8c29b50adc01b757e00a7ec28eb0a6b41f2b072a41fc1f330a4bc28390a2dd4ca8c2c175ba31a055ca1ee8ca810a88029fc0a9f82abe0aa9a596e8ec12f7066c5e81ea0186a062012c01b220a6c02b6b0a5d04e02bbe07cb01b700a6a06a81b740b30790a5b10062a14e0207cc9c26313142d7e10a2d0efd2dc1e3c06ba8296a0aaf1e0a780ec804af06c8429af0ada8f00b7647043b6d92011350760a5a42c029a50a5c42bbb07ca41b752220a5f57d028e30c19ac066b42ab984b632a041a330726210718828300a2b81dec074902aa800b5324ab06bf429ab0ad98296f1330aee41f2706dac18a30740a59c2b82c240a68c1b735f20adec2b7907dec2bb30a6eded81b7106ddc29ad241ba70c1de5)) (cond (Nat.blt j 40) 0x4292a4f406d9829ec06507da81ce8619a42b244428029380a0b9f06b94f079881af4201f6e07cb01c720a9f900a6e02c2207dc0183a07690bb0bae1f6d92810a6f57d01bb9005e829284f206d9029ea06307da01ce65999c2b220a0b0f741af207ca81c700a9f0e0b0801f700adcc20a8d17cc1b21064b02af42ec07688006217938507dac2b6e0a0adc4f106d8c29e907ca41c6f0a9ec1f6735d0a49c1ce5559982b210a6d42bff07db41bb306edc29bb102bf387c964a061f2d92812e60728c1d7f075f428730abc42ae3201afe53c6e77be2ba0029b80acc13b829b21760aff01f6a06ec0292406d8029e67c1f640738926630abf828282d906bb9bd802e58cc107d9c1f25071ac2a772429ed0aea01bad0a9bc1933fa97439042ae01ef1e8539182c2b062dc3b614a015b50a9f61725928185db64a041c7d64ba31a04286c005bc28fd4e706ce429bf601f3d072ecb63c0abdc40730a4ac2821481ab8931ba0b041e3407bf81c640a9c2592e8ec106bd01aa60ab9caf0182b01516c1c20a1d004e30a69c5ac2bf107cfc28f906cd429bb501f39072dc76380abcc60ad901efb071842a6d07eac1ab52bd070ec29e30adf81eb10679436dd4a010db9648041f39067e42bed06ac81ae1fa93109057841ba642b931a041aee0a6a5ec82ae1001b2a06c8829ae06ea004bd06cbc29b5381faf (cond (Nat.blt j 41) 0x15fd23723807ef41f6d0a1ff6e5886410a6981a69069941afa069e41f3e7b2082aa006dec2aec06db01cbe7771f107ff1e06a9c2a200a5a1bf800630650620b3848d81a6407a858808f01a3223b5fb07fe58908dc02e550010ecb54804c0a5ac91029657ad21d3298e816fa0a7f01fea070e94eb594c82410a9fc079d23e5c1a3e6a6070d93f82e54ca01064ac29730ae917871d358ec1ecfda7a043b1d0a0101b232068a08b029f306e8d39029750ecb738043b2dd2010a4f418e2063d41cf30155c8a08b94c42a76530063d81fe0063f029f2068d1cb96bc3a98ca0147fa9842416ee3c1cf067c00b75330418ba00f4942650ac882c600b1fc025908810076420041af85620096424048b41b2407e9c1f3706f8c286900cb965057ac7c81a330a3b01fe600b64200429e90ecb4280460aad022251fe067ec3001ae5064f029e507df40242c775250a9a81b61063a82a66063c0019508c1721071e4500d653505b8830061eb07efc29e3075f41d2d06cbc6d01a6a06b8488019f66fffd63109043298ca016bf00407bc80107cc011af800c7c80082b2c013d429b906d9c29f50a7b42bb017d0b08c1f7106edc1bb50660a0bc1f6b07cb41ce9071cc2a7f65206125106007dbc2b72082c300abdc2ae906c902a376ed063801bbb2e05bf0a6fdf902aa730bb95881ca938287900306d8029e417c 0x590a8c2c107bdd2a81cf106ed41e02a330679c1e6f002901d30074a81dc19e7001f82802af907ddc82e00b2bc707dcc1dc2a3d06dd81f693ae07bac2a3b7bd7e2061f4306b99fcc1ae37f40afd82b6373bfd6510904007e07c0ac9c1fff06dd5cf028bf07dc42a3b06dd88b5de0196e2ab7390b3f418330829a307a179065c01b3b06cf0007b07d7ba07db81f700a8e81f6606b89f981b3a7e7da7320905fb95329ce81001f01f41e8ae82af306a76e07dc43b214a010b0942b6a0adc89cc9b49b1624e9c1a7b07b918d41b2d0a8d02cf10b3bc28b80a88028b60a3b18d81b350a4f82a363a4feca31906172a528106ab3fb298641074fc2aff5f406db42bbc0a3fc1a7506a841bae0a6842a7f26e85ca63a041f70064a1fc41a720acd1fe82ab6dc753190769d4c6410ec7548059001d01c4991d942aea06ca01aa707db1f80afc2afa282c760b1d01fee07f902a2e0a8b1cc029e80a3e81d3407fb01ba406e981ba526f101a67542630b042aad77a7b45c3b1d4a01001b81fff0718c2affda5310907f54c4241070c7b2bf56c1ecfa97a05d3294e8144023b069f01a7306e8019370a5cc2aa506ecc2068f8436c0a7bc00672680b0b81f7407dc82a24feca65904838d7b30699c296b00194187723a069e4193406ec01a700a5c0dc042429ac0a5a82a227b27203470018c19419c1902abd23d))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x41cf7073f42a79067b480aca590a3cc28317772f8066e019b972a631a0419bf06995cad0c6810b00b6075e400b90b2c81de0076f829a80b2d019680b4ac2afa0a1d1db819f80a9d1dc81b752b32ac0b3e41aa9065e5d4e582c12ba0add427b10b406de4182406b9040a1c5dcc2a75002e02dc2cb02ed07ff01be01a57ac7730b95108061f2992817700a9c829200a4d8ac018eb002d01fab702bad0afcc1faf07fef217592c10abb8183206dd81b72dc87319041b7306dd000b20b90a0a89f81ae00abb02aa006edc2bf00a0d000b10b32f00ae842bb70aecc2bb100854250428b800b964004a1c2973081e3f0a09c1b2c060a82bed07ea428310aaddbe800ad0b00b09c1fa4542cbf0ade02ba60a6e05060a42bec07ea02c6a0aba02abe0aad81b7d0828f06f40a8d000ac2f1065b01ef327f0b85328041f7e5f21758ec10a99c29af7650029c2a82a42c230a6d02ceb077d01afe075f0187f4760a6982bff0a5901b250a9981d3c7640a6b800ab0a90b3a82a6306fc41824081aa5078e41c3d0a2f419e7065f029af074ec00aa0a806fc018230a98829b40a0803cc1b25074c01ebe0a48800a70a92e60abfc1d82cb80adc42b771c2c202b0070ec2a6106fbc1ab60a9f43b2d92010b0dc2964070f01bc1c03b2dca01067941ab8066ec1abb0a6c419f9067b03b2cca0106ae430a7d028fe4a9 (cond (Nat.blt j 44) 0x10a5842abf0ad182c7c0a79c2aa90a4fc2a2d4b006c86df298e81066f018790b0f847680e85408041e270af8418a40e87328041b8ba82aea0619800fe2e80a58418650aba400aae01c660a4c82af4072d02caf0020ad94008ca400c3ec28b10030fa0a3e80141eaf0043350030b4b0008cdc00f52c282908452106bfc2d60003d03d8a0a0a02bec0ecb658041ca51ac0aca429bd0b4ac00f20f42020adc829a40b48c2bbc0b3d828b20aab02864070e82ae80b28c1ca806e608a428a82620a7f828260b3882ce43310af8829b006a069982bf406f0a7889958901c400f00f30f1142cf31c28290aab4bb01d630a0c7fb290641feca439042c2d07bf41ded0aaf42dd8c6012370a0a02b2406a069fc00ef0ec0cba02be50b29c2b250aadcecc2d252c1c31070d428ab0a5cc1d2106fec8d98d7690c4241003b43a8b982be30b3f0be82b673c2ca50ac8c2ab500c872404ec08070b8032e08c1070c402e1480100b8720043b2d4a010621c30a8e82860527630a04182b2ac0039838c2aae00ecb84041c2b0709c2ae90abc42c7d2fd0779ed721d2810ad981de806fe5ae0ad1cb41fb20a4881c360a798182807ca2a1758ec172f002fc2b3406dfadf219281073fddebb23f5ac1002f42f02fc2b390b3b82ba70aed4d5c2cb50a6ac2d26301de10acc490aaac1d3506bac1c710a3dc29ff101cf96b7 0x106406813c13e06606207ba8e88af82b82dc29fa0ada02b3e201cf00a9983060dc193e076e01afa754b62b042971068d82c61001984e84f02b6618297437e07e801f740b0b8907de1dd01ee8073b82a640acf020b2bd37a7062a0013b06513914297307ddddcc2afd07b9cdfc29f91003b2e0810629803fae1016fc078941ca30a5b41f350a8ec19ff077a401340621361350ace0287e0ad8820a5c0de81f7c07dc02c2a141f7477007b90df03cccf42afa0c2c740a0c0e1c2c3c07ab01c3918ca02b028280a8e82af27f0001844d84dc4d0cf02af900fea84042b360ad801ee237a572060bd237807dc80258854107db41f7976d4e00b09c19ed0628402d4c9010b1b8282c2ca0c2c3807aa01c350ec854804c8c29c28230a8d42aed7eb01c12f602afa0abf0ac81eb607af81f6c062b056fcdc874390418610ae8dfa41c7d0abac1c7f0a39c1c6fb7ea94a043fadd601004ac02e1d10106f842b7b06cb321358ec12fd0a8b81ffc7e40ab98055112b128071c4282307d9c307adccb9f8c2a2d076f5ef41de50759c1d690e90ade460b0bc1f650adf4ca01e2d061b81bbf061bc1b2a07fe4bf0051012a0096430041eb5071bc2ca00a8c418720a0841f65b8ca63a06d7298e81060883942b7954b832a041e280b0a81bba7fd06c94bdc01253c4904882b2f5617fe0ac942cbb07ac4da0da42d7a)) (cond (Nat.blt j 46) 0x41e05d01f85c4bd03903b41f203b80c2c780b1d02de107cc02db30ea079e01ca9007543504197006598d98d8c4c418ec0a18c29b10ae0b2bc29730acb41fb70a19c3981843f039c182b0a9d4007807617207c07bf8ed82a362f20e20eb082bf87f6066b01ca7067f83a0d883c8007717017116e069062e94079d418a30b0bc2bf3068a418bd0b2ac28693090af8c1e730709480acac2837103b2d4e01061cad729d2810f7069fc007807416b0a19819818b7449182be0079c01c22142b28072d0d07be8ec4406b0650abc829a806da81b818e3063bc18ea06397fa1cc6410acd403fb2141001cc5a1b88286328296d0f30b780185a0029a60a0e81b6933b001cc5981bc82e907bb6df259281076981863061e050608060ac88cd028fe364001bc5941c41b4590a0a0fc03ae1c011429682e607ba81ef20a5f8032e58c107df41f7f0b0dd271b0acb54062fdaf180abfdcbd50a3ec18750aedcd87b27f5ac1330b7ec94a04006806606c16216007bb8e98b882c82ec29fe07b98183b0c206ce067f5073d02c66060cc006706516106b07bb421292e10b10ba3a50b4ec2d39065ec2bb70b7064dc2cb80a9a4006816006506a13e13d066060e42cfe36812737537607a982cb30a9f02974852a60b041f3d0b6fdddc29c1e2b07cec1a25077bc2a617f70abe428f50a7dc29a7076e4cc42bf307f840 (cond (Nat.blt j 47) 0x42b7a53d85b632a042c2f075ac2b6f2c2ca107f94025884c10a9c02a2a0a8a02a66073a81e78078d08864ba3b041e3526d069d6152e4ac13f9074f89d42cb20adc02b2a0a9f01f6e0e864280617190a81e8fdc6a0719364ec100d0b30b21a92430b1e42b610a3e41cef0adf42d38074f418a2060b419e36be0ff0064217041d3806c982ba80069c6989073b41b803b6e1810ada82b3c07bc801d8c9010a9e41e2f0032068418600020a51a00b30030acf00185fc28f70050a3e80102aa90030b5f80082d7f005e85e02982885ec5f01f283e02070b3e429b413707ee07c85101ef00b28020acd82932077d01a34063a02cb65800a51771780a10c1e7f07c9cefc7182cf813607bbc29af3a20b3b8282d060cc2a7d081a7506ef01ca1326005e02905d85e81f263be1850b3dc4d4207bb82c7e0c29b207ed87c01df2121063982b3850007f07d1770a3176179174085102cf60a6c41fb51ef07ec42c6b0660b3b0be43a43c81f253bd0affc19b3072b83bcda428690accc18310a9ec1e3306eec4dc1bbe002801f45d82885e05d440c2cf50a6c01fb41ee07ec02c6a0650b7d83802ceb5c297a07c902d720b0b02b7e00b75420419b10a1bc4d418f0078c41ebf0a9e4182f0acc429bf0a8bcda41ff9005d828030b5c02b7c066c0286e0b6d418ef065a4007f501f210a9f41f770b3b01d8007a 0x400c278296d0033be0032c1bc183600250a073b40082cef001b9810a5ce64906294eec18bb0c1c7e072f81be90a5982b6e0b761080403019479540638c2c3a1313ae0aec0192c0020f107dac00950a6900082c630018878503a8078d019280aeb000c2be90033838800c28b90030b3e80106fc192b0031bd069d800c6f418b60040e67159c00db0e375b962a0400880a9ec0082ca800207cbc01590aac0011a0a4b400d90a8e80082d2a0160b61b05121b2542f02b6a073e029220ae982b7e0ee063f81e26))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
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
