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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,true)],[(3567,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10f907651080401380c921080401360c821080401340b821080401320872108040130086210804012e076210804012c0c5210804012a0b5210804012808521080401260c421080401240b42108040122084210804012007421080400fe05421080400fc0f504321080400fd1003fb710100000033c100feda40401403f6e941003d43c80372e941003cc3c00372e8c1001bc036a6001001b402ea600101a00c98710400bf00ea9650400bd00da9650400bb00da9630400b900da9610400c03aa194100b0b500a98610402c0365d8410090b100a976104006e00b876304006c00b876104006a100261d941001a0000007c1009876304006c00d875004006a00c875404006800c875004006600b875404006400b87520400c036194010018c180021d94010000000fc100a98460406c021d518101900875440405c021d5081018007654204006d00a963704006b00a963504006900a963304034021d4d0100e0076532040000000f04021d88c1006008752604010021d49010000002bc10087522040000002f0401d9488101900c43240405c0250c80101500843240404c01d0c90101100743220403c01d0c80100d00643220402c0190c80100900543240401c0150c80100000027c100a961304000000bf04010c8081006006210004010014840810000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x401790feca8804017a0fed9880401750fec9880401ec0fea9880401ea0fda9880401e80eda9880401e60fca98804026716e0fedc7804016c0fedb7804016a0feda780401680fed9780401660feda6804023d1640fedc580401620fedb5804013d0fecb5804013e0feda5804013c0fed8580401b00ba98580401380fed7580401e80fc87580401e60db87580401e40cb87580401e20ba875804012e0fed65804017f0db865804017d0cb86580402211280fedc480401260fedb480401240fed8480401780ba98480401200fed7480400fe0fed5480401ae0f875480401ac0c875480401aa0b8754804016c0ba98380400f40fed6380401a40c875380401a20b875380401640ba982804017e0f8752804017c0d8752804017a0c875280401780b8752804017608754280401770765428040172087532804017307653280401ab0cb43280401a90ba43280401a70b943280401a50c843280401a30b843280401a10c7432804017f0b7432804017d097432804017b08743280401790a643280401770964328040175086432804017307643280401710c5432804016f0b5432804016d085432804012e087541804012c08753180400eb08653180401280c8750804012608754080401240875308040122087520804013d0c4320804013b084320804013905432080400fa08751080400b90865108040 0x40335127dc87649040333db87649040331da8764904037c379dcba639040377dcb963904036ceda963904036a2a2dca96390402e0ed976390403250f7dc87639040323db87639040321da87639040360da9653904036a367dcba43904033cea9643904033ada964390402f72b19876439040336a965439040334eda96290402f10e3dc876290402efdb876290402edda87629040335dcb9719040336333dcba619040331dcb9619040326eda961904027ced976190402e10b3dc876190402bfdb876190402bdda876190402fcda96519040326323dcba419040324321dcba3190402f6da963190402b326d98763190402f2a9643190402fc2f9dcba2190402eeea962190402ecda9621904026398742190402e8a9642190401f5fea32190401f3eda32190401f11fcdba32190401ef2eccba32190401eded932190401eba9732190401e9fe632190401e7ed632190401e5ea632190401e3da632190401e12b2a9632190401bffe532190401bded532190401bba7532190401b9e6532190402b42b1dcba6090402a6eda960904026357721d8241009876e1d824100ab0aa772e9024100aa8a9f72e8c241009f36a58c24100a98a8f72e84241009e36a584241008d47be61d84241009d2a58c4241009fc6983fb72601009f46903fb72201006883fb6e201005f43fb2e201005f83fb6a201)) (cond (Nat.blt j 4) 0x400e9859732a0400e8849732a0400e5859632a0400e4849632a0400e1859532a0400e0849532a0404a03f6879432a04047e0bb859432a04047c759432a040436876ba1b040475965a61b040473962a61b0403a0932a61b04037e732a61b04037c632a61b04037a532a61b0400b1873a41b040467963a41b0400ad874a31b040463964a31b040461963a31b04043f962a31b04007e842971b0403b4873961b040079852961b040078842961b040364077832961b040362732961b040360532961b04006f852931b040070829751a04006e829741a04006c829541a04006a829731a040068829631a040066829531a040064829431a0403e5428751a0403a4428651a04032a532761b0403e2437651a0403e0427651a0403be324327651a0403b26e1da842c100fc658e842c100f852960b0403a1254828100b859610a0402a1258428100a829610a0403ef549210a0403ed547210a040146f00107cc00c7f800889403bd3e93e6dcba969040085d000960031be0022f600c8cf8cf8372ea1a4100c94f84efb72e9da4100cafb6e5da4100ca4eeb72e5da4100c9fb6a5da4100c94b9772a5da4100dabb6e1da4100da0ecb72e1da4100d9bb6a1da4100d90af772a1da4100216000d84bec4c77261da4100eb0ea772e9964100e9f72e5964100df3b6a5964100e98e8f72e9924100de3b6a59241 (cond (Nat.blt j 5) 0x10088e1eea52810088616ea52810089e16e9d281008df25f98ec10178d7832eb58ec1016fb2e758ec100d8b25f58ec100d8b21f58ec1007dea1f58ec1016db2d758ec100ceb25758ec100ceb21758ec100dbb1d758ec100cdb21358ec100dab1d358ec101686a5b54ec100cc321354ec100eab136e0e8100cb32369ce8100e9b1369ce8100ca32365ce8100e8b1365ce8100e8313658e8100c8b23694e8100c8323594e81014b21dae8ec1014aa1dad0ec1006b616ea4e81006ce16e9ce81006c652e9ce81006be12e9ce81014806a61da90ec1014fe5a994e81005f61525cec1012d21d258ec1005e615258ec1005e2125d4e81005da12594e8100d83136e0a8100b8b2369ca8100b832365ca8100bfb1765ca8100ce31365ca8100beb17698a8100be317658a8100ccb13658a8100ad323654a8100cbb13654a8100ac3235d4a8100cab135d4a8100bb317650a8100bab17610a8100aa3235d0a8100b9b175d0a8100b9317590a8100a8b23550a8100bf31360ca81009fb2358ca8100af31758ca8100bdb1358ca81013a8ae31750ca81004a616ea4a810049e12ea4a81012804a61da8cac10049e1e990a81013821690ca81003ee15258ac1011e10ca1da50ac1011d90c21da4cac1003d61524cac1003d2125d4a81010aa1e5d0a81003be165d0a810109a1e590a81003ae16590a81 0x57db699086411bb590864100ed965041912ced7299281d975439055e4032b47833b6640b8542804e8504b70b60b45770b54208042e1d0a011a8427630a0519003253224a30fca85804dd0cc4196a1758ec10ba975805091d658ca81017b5b972ffb6a81017af2ffb6281018ff2faa6281018f5af32f6a6281017972ffb5e8101183236a5e810179f6ebf9ac101adf2ebf9ac101aa76a7f9ac1017df69ff9ac10199321ff9ac1016df2bfb5a81016d723fb5a81016cd8fa1ffb5a8101aa72ebb5ac1019ef6a7b5ac1019e4aff2a7b5ac1017bea5fb5ac1017b765fa9ac1018cb61fa9ac1019eb2e769ac1018b908321f69ac1018b2e1f69ac1018a8ff321f65ac1018a2e1f65ac1019cd9c32eb596c1019bb2e7596c1019b32e3596c100fcb236a568100fc32369d68100fbb2365d68100fb3236596810198b2df652c10198d9832eb592c1018fb2e7592c1018f32e3592c100f8b21f592c1009dea1f592c1018db2d7592c100ef3217592c1018cb2e7552c100ee3236e528100fdb176e5281018b32f6a528100ecb236a528100fc3176e128100fbb176a128100fb3176dd28100eab2369d28100ea32365d28100f9b1765d28100f931761d28100ee31f6d928100edb1f69928100ed31f65928100ef31765928100deb2369528100de32365528100ddb235d528100dd323595281016821dae92c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x50bc1e028972bc3fb66106a729631a04150c4201ed631090403b0a75d64b06e17592c10ba7528040215090106966300ea0e9ce8d4893d90c98f11d00258c8010ba932804fb17b9090ff130096414053950d4019040c1282e58ca014651ba236a4c4241181c551d8c6816650854108041c5d0a4c6c185b964a0449c1d993ad00df13acfcc1d8c42014f63e25e43fa0b96428050958bd19d68d5bcea8b84b962a058e81ad5098c6c100d6540042e5952015653efed53109057a803753743703783538ceed6f53bd3dc3f2e6201683f56d092885680ba754804e8a9d758ec10fcb848055f6e1358ec16f65f063028cc52c10810b14c9842c10b9653804036836c3704ef4bb3b35b54c3d96b69d358ec10ba7428045d13c59a803658cc10670ba97480538cfcd7f50d508d8754963b058b17a96d9d0a586c11644a70fcb85804c9d842813740b87328040098b52c52e4600cf52b8dc54f95a019d3b8eb8dac1fcfd0f99f752961b05d4e58ac1797e118002d4c90116a00cf4ce4cfd2a8db54c94e99d818cfe0fa0ed0e90bed7c9698b42a3bc29b07f0d323b182ea1520143d64033b3a25a43b23e653056200d643507b590c64143a547632a057f4a00764200499505f2da874390549d0c68100cd1284d914ed9b54c4fbcbc82e14ca0139937a57c3b23be5e842062f6315284e0759642a05d5258ac1 (cond (Nat.blt j 8) 0x10b9520804042b43d6ff57e0fe16917b1315e6010ad0983a50a82e1bd56c56955e5685ca92d51c5afd3dc90fd16ccb9ed6b0458d6b838849d8a97e9d6e58a810f80fcb75805bb32dfb5ac1d9742190402dd91010f87428059803b804234226e942457d5714ad6b74ef4bd0b042a066782e5d4e0145dd4efd00b973180418c01cc84411f6a5c86414ff00d65350442fb542761b04385af43e612e5ca810e90ac17100ff8fecfe8ff15a518598d2942a1089e25d0076320053e8381500b97520402e9d5814b25725a66bc0ba54280695358ec16786640b206c5360b137717b0ba8428058b6a1358ec100fc8e0b97548055811a15b36a5cc641a97d63b053c02e1ad07179a97d64b058bc800743130509d8c6814af0607d09cc428126b08542080403e9142e5d4a0156353742f6314674730b00ba0b22f60b9742805a8b6a5d0e410b201ac14f15836a5d4641da9753906a5f596c1a97ed5b059997bbb59442414eb3a4a97d53b042e5cca0100ef8ee54e01acd0760bb06a4be303749632a051fc7d109c18403bc3bf7215fc5e44bc554d94f81a41c8021d09010874208069d354ec1669097751ec04b83f2422749653a04800653230495e2425310a05d4e586c100eccec8eb81ac2c1f4b3302ea5ca0152c52043c66647e5347c2859d81b0213b182a81b4f8403b052b4ff43b66547d0a06753f75f9 0x1012ad2984e028428154eb4b453d6ef0fa1631a8505950b0d312e8598a06095cec345afdca50c68122d171012912c86985842ea5ce0153a4e44f42a12a36e86f60f21616b0542961b042ea55201eda9539076a7996c10097531056c5abc047d4ab17f4ee3e1007542604713a27c6ef01a998e85b88945c4047e47747a4eb4b07725f100b98410432e10a010b8420805ac12afb6a50e417b51730ba9428041ccbdfb65082416b51f8011cc1b824a11751304fc4e406d73c73a7381670bc7fe66c5784a7129128011dd1d81b41b12a1da97a44905f18c449c7993fdcac309cddff43f84a13855dceb0047506c4a77695e817b6301e54fe72aed962190563727b86b51e0693a44943f2e0a01db8421904021d09817221dc974a63b06e365ca817003698d41972a31b043cfb68c4241011ad1b03e41891f5cfd6f85c43f049d05e46264f47201b7fda621904c954a62b06e365528100ed95507b55086411f667b46e4ff06b076b8da94a041fee365d281426ed975390765f996c1eda6519059ba52994e8156f011810fd6e05957e9291aa06aff6990e4100fda65043e6e36a5681b8da97a052c12451b5cbd6b83a518dc819925d6992c1073b8d975a0402e5d5010b95428046ed97439041c216e5d28106a6a4eda63190655298ec1011dd9ed9cee1f592c1ed6430907f5908641527430a0656990a81)) (cond (Nat.blt j 10) 0x11d6f402a58441742a61b053eae369d2810cb850807b69d46413271b816012e01b8d78612e98e817a808431080478c6e50d9ccc1c6e17692c185ba63a05dcc214c4201543761b07b5d4c641b8d754a0404ff4f80098741051060fd9a5ae41983909a96dc9b95cc1d47f94c1fc99c43d1cdc28c032e11010087422052e12d91fa10a986c172c1305155aa4c3a0dfd09d842810063103042e98ca015021cc42015f824de52d454291b477a085320804ddae1758ec10cb85480404f363e06a1f35257e766667edb9731907b65cc641121b5d974a043d47a004ef63a0661ef5217e36626b63d045bf17b06892013b93c98e5aa560b423a5a723e5630651ee5207e26616796b500a97450402a5d1c1b5da94a0429ca84689ce1c901c032e102016fb0ff4ac4a446c466ed96319042dbb6594641061ffb658424136736b5760085422061ee98e810ea005421304025d50011d49d842813e8ed97519065d698ec1b4d973a05bb16f05c821cc820101ce92a6a5d48641db95219043ac32e55201567012d59f1f959d189101b90af63a6645264e35ec56c17217443b78e0600612b3490a58c6816f900b85440432e14a0100cb85405d0e586c133447e3e80cb5208044996d2d75d0a81b74d63b0432dd0a011b8cb7fe6b075d398ec1fe631090404a8183f13c5bd431ac0a23e8009743105cf1bb0307b173 (cond (Nat.blt j 11) 0x547670b95ba4aa061c42fcb0169c990dbd6d5fd8ac50ac2e005aa5a65ae1212aa2635b42b052e0cb832806e36a4e814f07635b6733721063e16e8187c6fb17e00da97604ae573959470618818600085324053912e9a9da942cb65f98ec1d94e63b042c6d7650a813ff4a77f0061a02e650a986c10018a957d5a50f82a123a5ab6fa448c07e5f801908e0acca9c029d8cc1520527631a043a8590df654a986c17ed16c119f43c801d8c881266486d3b69cc6411b2015f15ed5dd5fc3c89ec8d1695bd0b22a07a0ba7538054e0a81cd56a1d85ac56b0186e6ed00db9840769f98ec1141e85f44c4fb84c87073d54e63b054c5d82c1b8d542a054ac1824001835060cd2bad3654a81d95e63b0405752a30693f69f996c1da7fe5b05fd1df3f9944241677532da7e53b042e9cca01015915bdad9c98adc3889afb6994e4106d0f90fa7fb6a15d824029d45017ee4f5006510104019440c17f6006530505ca9946817e0b8da72a07b69d4e41015894f15980261cc416ac0b8261573060d5ad03f803b65d4177f3018ed0974208047d91a428bb69d0e4100a7433042a07c2e369d68176975a631a0418c35ea5545bb690c64101d0e986c1753a61b046a8691d5298ec173f014e5a81bc01f43ed9b001d840010ba71080402a5c5c15eb5a70a92326b3167db742190586402e9d1810ba420807b6908641 0x142532f0c97528047ac05ff066e968cb91d4a986c10a43202ee0e51b327637c1c03214901427062b96cc0663061a43a4ba018613a8017ec19272be066d95fc19ac064d018f706090321cca010c8520804325d0a012bd57a527310a04be4307c1ac13707d2e772c63a33726f431a60b04183d2e1060b4df00065e59880298c54100a63170402e98501241e002e8c4012918c02d0c4c1294990c681674017d002ea148100654310615298ec167063885ba64a0616e98a8120029905410629ccd949d906817f00018bc5e67f351ce41839098dd7d0a90ba00063c418bb5ea5ed7f4060e0d73c66c58d9caf3b5950e41008654104182e45cd818fc331eda6439058e48fc18a17ef00a7613043901929060987f1cf8cf4bbc1a06b0d842986c3b5d50e411c6b836550a0133717d0cb94280441af0ad33c0a5279081ac1b10d92a95e8186f01794bcdb804d41947dc1dbf69cc641001849811e55bc186c0018b05bf060b4036e60017301dcb3b6550e411aa954a61b051c7b698c24123c0619d05d8c2815670018aa061f4036ea1c1726770009542205512f00a954504ec4cb432150a0100187a5af061a81972060f13dc014c84c1061b53a81840365940177000ed633051f8018c84c14f54a100d6430049d53b0b46c0659491250ba0d6f8ad0ac0cd1e8d6e1f9cab361398ec127d46d061c94bc05ad)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x143316813c74a653a054d05b769bf96c1d74e53b07f94c4241004bc8b76bf9968157376c064b931e042d52f162019a071e63253761eb6a91ea061e4adddec0066a999c1a225eb2419af062b002194981063f418419e3293e80321c90100eda6505da443213663723296a500c752204ac91e418745ef7760ba9538047900065b403150841067ed790021509410669c18a447900c7422057980321480100c83240403214881066e018f007b66939ee0edc3880325488100c9520051ac0325c9014620c3b11e96995b818fd00c8424044c0fec063e0e12e95f823f574063ec0064ad8ec19202f863a635281a41f5eb028dea02a018f4063c02d12ad2a568d6855a54ed4f616e4ca81063b4f06c6a137431ce50e91a10f216e8ca810c8540804b91cacd90036a4d417340b14e10c1828754932b058a8cc830019ea5b733d43b972a61b04021cc9810638806326310600747a377b0795300639471818eb0639d5b819216e50a814ed678edb9439042ae1698ca810fdb98805cacce0062c627063f58bc1d5de819e0060e81d14ac18e000a6215041859063bd0a03fc19b70bf066bca981837060cc19e106e77d7e35aa0668c18bb319f59b4de0dd018732fd06575ced9cc197a2c9f5cc6982c11ca8439c372a631a056f12c018b500dc59a8187006227b2ee3b50fc852804633a062cc5e96e36a798ec1 (cond (Nat.blt j 14) 0x1070413a003254981065901a70661063993adf8002594c012bc624069ac2dc68c688029d4d41062f018ba246065e019745bd5731f83e1eda9219056b0036e10810fdb848040361d1c10668418a03e369ec8006691ab818e963a062fc3f0182163422d401e03210820122d1ab064f8bf88b9f88eec2a47c998c325d52014b60019a16b06ab069983cc18220f97fe4a584c752a04196f229542a61b079950864122847e47c22a13b06095eac1800065f419b36a75f7069898ac1a419ef063b01a24064f01a3e0e70f57fa0660720aa062c0fe4181ad41e88f0182413b401938661175062e17e402950d41183068c418e1065ad1891a84a45fc5cd92e46626e36b294ba63a043a006a90ec7fb52c00a965104781b820ae986811a052c10196366201a9818b25f3068f03a5fe0aa5ed0fdc42645334670658818bc62784ba53a0436e10a01001974062bd7c018fd0ec7f17ed2a252462e6a8062e4029d44c1433461471eda51090652e94e81168005310104250c420100196e67d0e67eb0628516a67f506b061d57a0381fbc183d066a14d94984f46062ac18a90b95328049ff5d798ec13ee7793283a81ec75ba63a0432dd4a0100193e068b97ed84b55e14ff138061f0f8401d4c8c100532150578d2f487a44bf0c6d418fa2b613115df86d97e53b054d96998d819350018783bd5794f5064d19 0x101c8819f3069c5da82e9842010063100045a4186e76c061e01ab600963150458818710648d1a10a03b42069c86d533a7066fc19bb6245ac2bc001978065c00194c0c10ae5760ac0019ed068e9bf01a2b6f76ff13f061b8fb803b658c106ac59e82c41a703221af0b8068f8193b069cc19ab164061a4e630549632a04f889d418ec3a817c46300eda6104b00fe9650403fa994142a0fe952804186c0fc84280403b655c14e514196e065981920ed9530904cf9ff429d4b1bf003aa5d41061a86852c46e82829d394ec11eb0a00a201bcc19ff0cee018e243937e625066c01a631b91ad1a615ce03e0437801bc1bc819fe009763304ed818e043737c6232fa066b8192e286063f018fa1a41b70dcd83d82e9952013750188434ab74a632a04cc8cdccf838d9f95c81977002bd9065d8cd99f4cf40334d6e653a0457f0da6e53b047bdbfc1d612994e814a5063f001a2175169178068d8193700fe655047b41d406e3126060d5fa4300d963205f88ed00066c9b8419e86e46bc0a80b1069dc3f0490183312a060bd61cce0dbce84b94ef8197d6ea08183943843a1633f25787bf16f0018286e06bb6e30679c3ec2c029c636e2e4065f01a7663f068e019703373a03bd0ae56d06681566762b07d123060c80372e0410c85328043f21520152e1b900fcb8405894fa57b5ee84dc0066b04901829)) (cond (Nat.blt j 16) 0x1d96ea3b054f419ae219cc5ea6421907fa8c4241068f418ba01d8c1967069dc69818b5063ed6e96b9ef4187d0608d4e990a8c6c1742a31b0419a90c8742807b6590e416b266c067e45885d149d04281641a30b04073c73d069adcdc5ac5fc18ae063d0406a950901bc18207ae7ac5a700d963504f8c1a6f060cdfec1835067de1528cac11265e712443772f2ed001a2a7392df9c9841aa417c062ac68818a7069f8192b065e5efdead28819ededa610907b69886412e932316a00da93104eec19f0ed9310904ba46d8406aa07ac1a42e9942013bc1ec067d019b8639669975a31b05dfd0f007a447b2fe3b706c178066b019a4580254c4c10e200a6534043902fdce418a8001a20068d81a6d72a732178061f45a81ae50ff0f66ae0e50ec06a9019e1069c99d0196f06d3361e3281a342cf98035d8cc15f95fd54fd819ba067a8aa419203bc6e147712c2fa236060f9d982064e833791e10a60bc065913b40067f9cc0eec18ff06b8c5d8187b1f66e218aa44910d9af89b54c84a40067f48d1d90183c175061e819a6064e254e982c1006532104dd418320be53e652a042842ddcc8198193f062850e93a00063e81aba005431305af08841d54e804735b9063e019e232a01c941a2c72072806aeda901a7d066d45805a01877287ed963090765b94ec108f8c484691080ec5dcc3c4c9d6c019bf (cond (Nat.blt j 17) 0x41b3c062c018381ed063f0196206af8197c1744633ae4a7060f9bac18e876f0c6068a151cc82815ec062940066881abc2e32a41aa0eb062914c9d82c15ea068940062b13cd7ac1aba06680197806ca01a2406be41a623aa063a1b9d0e018e40e9632a10b04a840064f0c4f1065d81aed091b018685ef42c061f01864069819ed8dc1a386fd01e90b4f006adc3658ca01074060c06c4193a069987b86d0315be5bcc18e6061881860854ba3b055e019eb3f3067a55b81867013b419a45f75eb7fa061e018605776777c1a340d9642805be1bd18c06d01a35001a624eb064d019a2064d8193e2908c7fc1a32068e01a3467900c5424058b9fdd5a818676f6574061b418f3060f419e56626a192e8ec1d64ea3b0432190a014b1001a6a06b0609ca8478818e77819a10dfadeed38819e10623651b33f91ab0ba641804fe4fd40777778701a3b069060949fc6986e818e906aac197b1e35741a95512ae6aa5f617a06784015080810c01d8c901001a653f21bd06388d812ec19784720cb9758041aa76a6176068b40298c4c1060c81a69064a8de45d0325cca010c19b9568062a4182f631a40b05afc5d4076f065cc6c818e10649c4438417b10e8d848643a10b045cc18ac873ba1b0402190a842c14ae062a54ba5cee86c1974ba3b045b90d2990c424101d9c6a818b9063fcfb07a01a2166267a7e1 0x48a41938065f81b7874f06a881b68141afa066e06c11fdeed38c4063a818e8529629673063887a1e87b963a041854b01923073972ba1b0407e37be06dd418018e90819b547c4e0066f41af7301a7f06d942d41871226064d4197b2fe2bf1e5126062fde818981877001ab306aa1f89f94b069f81b645fd06a881b687c8941934065e82d01870752d018e22336018aa64f22b064c0187852b5e90ab0ac38ba612e98a8150af4ba84b036e102016a9066a1ebc02150081061c551d842814e746c08c80ba127a1062e818ea2775ff63f06988bf40251e5bb978a5ce946c12c4b019322fc067a11b802994c013363a94e81379fea5109041a3f001aa9069f9ee1eed51fb064a819700aa0619934aa062e08a4e06280f06bec19f814884192634186e5213bc0a10a211198afcad0ad4a4740c365cca016e82771342b0067b4ac56a9dd8ad8dd819e3211a407b9069f01aa77b60a80619131f9064a0196e452a018b62c7fc19242274ff0a0061b0ee919003698cc12b11d6f0018c854107d2bb2bd0bc28187c2c1af7067d16e4ca449024bd33a32c00bccd8faa5cc641066f86d81928464773fea6519042e994e01001aa07af5b61f2064847e018fd06da01a2f068b4bc4ae57897a818bb0fe83ba62a058bdd9dcbc320c82012ec060fd7b92d818a901eb01a727a707e247f402988441061ce152e8ac1))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106481e84dd09f81ab86e56e16bf4bc2752a04ba068e16e4182b001af2060841ae77fc3ca0649da801a6b5ba56a064941b8b06cf419bf3099019730618c1a6956e0e372e0629c1ab53ad6fe06b953c96a01a61064d41b33066d5cf83f6e1601067801b2b269065b9d2e98e812f85bc068d76dff9ac1063f0dc09e84325431760b04398cd94a10c68106ac9afdae52d89e92d16cc1825001aec7fb7f624506cdc19b9063ed8884064859e8623e065b4183d0698d5a02f5ca018a106abce9dbe01abf4ec5a2068ed591ce0990196932446d0c390cd250e986c13665b14b20608c006ba9fe470db8548059dc1a7a00db852041b33066d436e14a01239065a01838068f958c2e1c8c187c06aa8e89bcc1aba4e757d068d818ac0db8508048f819637e24b10629dc913f8c92a5d0c64126900193b06b901ab923c065844d439418a107006e8c180e067ec3062a54f02f0effb6990a412f954891406980ca0bc0bacbb007f106adcc06ad41ba50e306e780298c441062c018f606df802590d4106dfc187d2320658419af06be819390669c1b23067cc8ec4c88841bd1c8bac2ac1a71068e76e7a9ac100a6323041ae6db7ea6b041a16a55fc1962064a818be742ba1b0650ae86c106dd82ac7b199c1f8206a907b52d47bc28c0726852ba1b07653a8ec1069f5a9007e606ab1f842e018c8ddc062b818ec (cond (Nat.blt j 20) 0x4a06bf01bb427b066a839c3ddec4ae5d941aee0fa6e9001837060c8906bec19ef06506277476a06e90e062c58b81a7f06e98187f509e819a90d3bc2064bc18f772e4c1aeb4b97e07b00f806bb516e80f60f9764001836201afa0640617694c9e419a8067b9a8510e22b90f72384ff46a06498db4197a623154bd1adff43a8197400183506d90706be418c181da0025d8dc1449dc19a6067b0193023620025d91c173c0c18f367e46736a065dd8803150820152b4677f90e6065c00060c4306bd401d084c179b76306df41b7f273066882fcc3e34647b9062801ae66bb01d69d881b7c601b760679d3ddcc99e802a4c8c10649006d8760581b7406794306bc41aef4f5974a32b059dc192200182b0678d959da01b7800a94310418a4621069c81b79061c8726d065f2a5d086410076426043a41abc87ba64a061d2e8ec10639802a4c4c10e477e7ae73206aec39dad8006bd4182448e06d8019e23c1ba03499c197626d065c819bc062a81876061995c55b41ab8069b0398ec03b9cc5c841ae84f55ab06990373706dcc187033b061b0ed94b50e12a4a961ee98a813b772c06ae41ab33b63ed6ae001af3065a818227fd40c06cf819e0349941974061901a6a56f0e472f2c18a806ad8eb9bfc1ae64f35a9069881b34066d9cfc19b21644bd26b065c019286a1069b16f42062c14bc1bb8327 0x40095c800cfa000818712f80019b8061c01b361b2068a0acc19e207e07a07b07952b06eb1eb41a2e06d501bfe0bd065d819706ef536070897c41b3406a884669064f9bb402a50dc106fec82710fe06b942a31b04ea5fdd5ec1b24065b1cacba80066d41ec1d91065cdbb01ab762606bbc1a81dc19fd1af52800c8744058c41aa25b16e1ea6320904d90197b578732a60b04196826cd87e63b04007607130196e6e706fe81b2c06ac81aea06fd81e81bf80650737a5066c81a2006fc81aa826a6611033c1bc18f60623a31240e407b066997ee50ee86c100186606cb019fe28196c06fd01e01aa687b964a058f81a7f07306e6e406fdc1b2906abc2c81bf50707a206f84aa019b7066bc028c40c1a94310904da819a152e642ba1b041af86290c3fc1f1bfcb801e7fa9842415f40740019a8067e18e41b81a4406599afc1bf206c901bf006b77d0611a24fb066db6ffa9a81a94e63b043e8193c615ac0060f41ac1a1de81bb92a0066bc19f577006eb01baa062954062dd8d01aa53c1b211c6069f41a775c50dda98a03e4dd03e03dc1b3e4e20fa0fea8580400c5341aff067cc1a4199de1db81ba84818b563206a8c1941b77067e41bb7062dc1921064ac19b10743108054943dc1af00e06ff001839067c419c191dd9db01ba64018b36300c1be1481aed06ea018a1069e5306a8401d90c41)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1062881c690658427e421ae00701875066b8dadbd41b363f100f741b77062062d1f41b5b6069ac18be069dc19b132243d06dd5eb8ef4ef0b5ba068a41b6d070cc1b71070dc1b6f0659c1be71f50c85318047cd78c014c8441061b019addb8521904cd1cbc1c2633d00c9753041b3d6ec14193b176081870066a4d99bc01b313ec001b7261d2da066b066b30f93b33b55b55b1066c0fb84f0021cc80153d0f03220f10fcb8da53a051a48a81b300132777f2b4d972a044e0c8c04c718506db5106289560be10cc19ab066b5c9019a706eec1aa1069e5c16806af54e0206dade915d969018b05ac06984ecc193f3b2061907a805018a10818af064e14f95800595156a81a3f062c91a8e990d400d01ac00206e8804c1b7d5ed5a7068f0035253f070ac32a31819a122e1f58ec106de41a3a5a30092c18a235006afc1be40709c1b61063c418e15ec5e862606b9d5995c1594584ae4199de1eb02e990a014f106cb81b38063989d8bfc1bed4f5060c7b69d524106cacce40348181c2406cf81abc06ec01aa00819f45a1068d97ac18e05e746b06b911b04f91b89fd0fd1b5ea402418760639c18a4579578006247061d4420b070881b3c06ad01aba070a95ac4d98851a598c1af0069f81a3457fcbfda8a0418a2064ad6a15d9d6584281538065d8584b9400819e900306da400c646a002061cc18a5 0x54b418f23733e018025d0881b8d742a04c9c1b770cb820806e5358ec1062e0187e1b03af0019818e9077074065067a8718188de8306790db8eec45285eb06a8018f30605ef4760629cee929419741af13797ba65a04de80069881901c018c1841cc1d445e906a981bef067a05060797b41a3c0679061d0cc7b97d50d41a3a3b94341f30c006f06306206d0600740679c40df757b11cd1fc1a3b0678dba0cf8b9c19e11ed5f4068e4ee07cba9d08641001b41bc18bc0720819e16dba018ea065cd0e8186657e063c018ee42801e06e981a81b01a3e060062ec1c41b81bda00dc87104036e1dc1066f9b94cbd1a819e406e881b7c071c1eec50639c19704375bb2720618d5dd0e8186557b06cd90e41aea06f9c18ed063ac18b1b75d63b04fa41aa32270cb754805ebd78d0b41b76066e95f098ad35d4a81001ba0066681a81918068641ac19ba06de81c6056b32b46606df9edd4065c069019be5bf5e33f03e646a0fc47e47128473b061ddfcee5758ec13ff063813a1d5298ac10fb6313f11a132e001b7d068065061596f01a71063901a7d457801a2f06dcc1c3906dd41b773281a1066ec02a5d4c13f610d941ae2070c1bd41b660c5fca91ffcf7e74742620679019be97a653a0499000600654c1b7a062396f4c945fa5d698ac1070b419b73f306afc19b306dcc1c395645b83e906dbc1c35) (cond (Nat.blt j 24) 0x1067800082e0197b00206b80060193462a06cac2ac00a20ae0a30b20b50a407383b69882411ec43c06f941abd46d064c04121062881aad46a1e406ecc1bbb62cb5d972a04bc000b20a10a00af06f8c1c394e8064c01975064bb6e1d0e41007643005198780ce58a13940064841c2d063d818f90a80af07e07d0ac5b43e006f801caa009764504ffd6d52e4ef81826321060914d8025d090106d9002e1d1011bc06490196b3bb06ed41bab06488025cc801334064a432e4ca014634bd3bd1c788dec32e54a0110196032032a93ba61a0656e9928106d907941c693ac22a57e06bf8cc8cdc0063e028c80750a15ab3b707284ea41c643fd06894192d2a356006c84ef0bb025682ed062a1df01ba10029470dbe41ba2062940063d8284290607f0735a93b53b706ed43072a47cc18e4064ec192b30a84ebee358ca8153d2ea06bf9594ee40102841c41c01fc197f00a641404fe0c895b52f15c55d55c36e4c424106bdc6f95dc1c622233a5001bb407a07806c07f06e06d07c071f04ec19ee5b466f06c8019f20683ce5f35f706a47e57f4aa3ae30b067b369398ec1081ca3426065ecfd0f9cf9418ac13e4ac001b01e01e81ac1f419ec067c0d301a15f41b6c0665f547c066882071e16a06d4f80d88f840077075063b81f01ec1e41a81ac19ef30b0670655f447b4a73ab2019e943d257c019eb37f 0x10020c1dd73fe0037418a1003070d400c49085370033c1aceb000c9683c40101cd28c0142394a40141c25006065061c40183c9230e1c9d801c512052600706306c16f007070b80181c330080685f300906b940243ad3f802019b3008341981843e91ac01c19646210070e60f22660060e50f147e0050e40f02630040f3066c400c1cb30032000c1d418770025d19400dc4e401606c940603b02f41c43bd714308187306ff95c94a91989d019ec433073d0ed000e70bb5cf101cac474066955c45f41bfd0170ed0ea381bd6825d298ac10669d48000e4442e893540b90e841606ff1d5244a11fb6634ea974a53b0419a152537f4eb00a5323042e9902015bc4eb06d965d28c6c13ec0874108049a401904041541630b05006e8d300406500a6320040102b82e92f000c2b82f47e400c2f02b4da00141be10060ac380182ac2f0c0050bb064dc0102e819b10030b9)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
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
