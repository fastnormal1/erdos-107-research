import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,true)],[(1693,false),(2221,false)],[(1693,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013a075210804013806521080401360c421080401340b421080401320742108040130064210804012e054210804012c0c3210804012a0b32108040128073210804012606321080401240532108040122043210804012300fedc40401c03f6e94100500edba50400fc0f900dcba50400fa0f700dcba30402c03b6e44100800cba910402403b6e1410023400eb0ee00dcb850400d00032c008c003983a40372e0c10019003f661010018803b66081001800372618101e00db98604070036e6041002e8032e61010000000fc10b400da9840400b800dcb770400b600dcb750404c03b65c81002b0036a1dc1002c00372d9c1002a403b6588100298036a194100290036a18c100900f98650401c03a6194100507f00d9865040141f40365d9410040720098765040000000f041bc0261d8c1001ec0372d541001cc036a1541001c4036a14c10019c0261d5410018802dd95010018002dd948101e00b765004006700da84504006500da8430406c0261d141001880365910101400765460404801d9510101300987350403801d94d8100c00765340402801d94c8100b00987250401801d949810040076524040000002f0401d9488100000007c10098705040380108408100c00321020402800c840010000002fc100000af040000009f04000023c10000001fc1000006f040000005f04000013c1 0x49b7b6a08641005e772a0864100987a61c86410099f6a188641007b3e6188641007aba6188641005e772548641006af6a548641008f76a148641008ce61d486410078261948641005bf72508641006876a508641005b372108641008c76a1086410089e61d08641006d261908641005df6a4c8641008a76a0c8641007fe61cc8641006b2618c8641006aba6194241007e661d50241007dfa61cc241007f7b6a08241007ce61d48241007e76a0c8241007be61cc8241007d7b6a04241004af72544241004f76a544241007bf6a1442410049772504241004df6a50424100487724c4241004cf6a4c4241007bc3fb71e01007903fb65a01007ac3fb71601007803b659601006c83f9d9601006c03f1d9601006b83b1d9601006b03add9601006a832dd9601006a02e9d9601006ec3fb71201006c03b6592010068831d95201006802dd95201006cc3fb70e01006a03b658e01005e831d94e01005e02dd94e01005d81d950e01006803b658a01005c835d94a01005c031d94a01005b82dd94a01005b01d950a01005a81d94ca01005a01d950601005981d948601005902dd94201005881d950201005801d94c201004f81d948201004f01d944201005b032084201005a82e084201005a031c84201005982dc842010059021884201005881d8842010058031484201004f82d484201004f021484201) (cond (Nat.blt j 3) 0x4032a864932b040379879542a040377879432a04037da82d91b040373872961b040320864951b04036f872951b0402fc862951b0402fa862941b040369872931b0402f6862931b040365873910b040372363879210a040370548210a04036e538210a04036c546210a04036a536210a040368436210a040366435210a04033dfeda86904033efecb859040339feda859040337eda8659040335eda8649040333eda854904023fdca854904032fda865490402b4f98654904032beda863904032c32fdcb8539040327eda8539040233dca8539040323da865390402a8e9865390402fffda84390402fdeda8439040229dca84390402f9da864390402a12ef98764390402f5da854390402eb987543904027898654390402efeda86290402f02f3dcb85290402ebeda85290402e9da865290402bff9874290402e5da8642904026af98642904022dda954290402b7987542904026498654290402b3e9873290402b9da863290402612af98763290402ad987532904023a98653290402a9987432904023698643290402adeda86190402ae2b1dcb85190402a9eda85190402a7da865190402a5da8641904022a98654190402a1eda83190401addca83190401b6dc8631904027bda8631904022327198763190401fe98653190401addc943190401bfda94319040271da843190401f69864319040 (cond (Nat.blt j 4) 0x1012e11852dea1f65ac1012d76a3f96c1012cf6a3e56c1012d32e3b56c1012bf6a3a56c1012c12cf2e3656c100ee72a3656c1012bf2df656c10129ea1b656c1012992af2f6596810129128ea36596810128b1f65968101282df659681011fa9f659681011fae32a5681011e76a3e52c1011eb2e3a52c1011d76a3a52c1011d91e72e3652c100dff2a3652c1011d72df652c1011cf2db652c1011aea1b652c1011bf2d7652c10119ea17652c1011af2df612c100dc72a3552c101186a1b552c1011810fea3659281010fadf659281010f2d7659281010ff2f655281010dea3655281010e2e32a5281010ae1d6592c1010c76a3a4ec1010bf6a394ec10109661f94ec1010b90c72e364ec1010bf2df64ec1010b72db64ec101096a1b64ec1010a72d764ec101086a1764ec1010972d364ec100ff6a1364ec100feea1b54ec100ff0fff2e350ec100fdea1b50ec100fd8fd6a3658e8100fd31f658e8100fcadf658e8100f9e1d658ec100f961d254ec100dca19254ec100f861d650ec100dba19650ec100f96a1b64ac100fa72d364ac100f9f2cf64ac100f82df658a8100ed61ce58ac100d8a19254ac100ec61ce54ac100cfa18e54ac100cfceb61da50ac100eae1d650ac100ce219650ac100e9e1ce50ac100cd218e50ac100cd4e8e1da4cac100e861d64cac100cba1964cac100df61d24cac1 0x42dd90e010b7432806590c8241002a82802d14e81886e12a8ff10910b8f90488194025949410ba865804a0feda7804c00cb545043f2d02010fcb4280402d5008100b542204df99524cac10ba754805d6400bb2710b10b8632807a58c8641001c8fb8fd90814b03d0a211f190096321047bc2dd8ca014640b7520804bf594a4c6c1526310a07b64c4241001fc1ae594c86412bc111d861c82b2251a8a001f41a43ac5c45b4a965320904ae994e50ac10b43208042e9d4e019654329042dd50e012aba75d94b0518bb6508641001d01802dd4ca01169d764ec142e0ba752804ca4032a2b01bc42c46600b532407b64c864113e015a32ffb6a81011efb6fe62c1014fbb2fe62c1014e7b6be62c1011d76ffa6281014e32ffa6281012dbb3f66281012d14d32fb66281012cb2bb662810074bf0084ea0094f100a4f800b1bf00a4ff00b0710ba8758040241bc2ea1d20100706d0ba8738040141ac2ea1ca010030690ba87080404a0526523cbad98b0404a0ecfd97a04047eebfd97a040061ecfa87a04009b002362011e13f13e72eb65ec1013c76a3e5ac1013c3b3f65a81013baa3f65a81013af6a3a5ac1013ab2bb65a81013a323b65a810139aa3b65a81013913b13a72eb65ac10138939139f2e365ac101380fb72a365ac1012f938f2df65ac1012f0fa729f65ac1012e918cfcb21f65ac1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4019508c13780ba965421904dc43d94ac2e190e0153a74b862a043a8fb41d50c2012f2004d45bcdfccbceec9ad4d41841fca6230ba6528053da99764ec10f02ad2e10be117cd2e41d908201425310a04033ca65d94b04150c4201ed9431904052c3f02a24f60e9007532406dd764ec1004a48d418c1c828945294b1008653104eb88f8bf82ea142010ba8528042ea1520115094ed4021480410083213052f52dc02e0c9012781f40bf003c4485d2ea0a8175ba82a053c53a6615086413e2852931b0528d2c4ca450753108054a0c428175ba83a04dd800ea0f90a47edd7652c10754318041981945fc19c00ec0e60f6222401bdf0ba8628042ea1860133c5b833e4a628e91ceea0a8176ba82a053b92d2614c86413e9279241d8c820136413e008651107a54c82414a4b7d953a07b6544241003ac021884412a04ac0ba8538056dcbec021948410048c1a4bd538dcee18a81002ec394ffd5d50fd0dc532f32d7802dd4c810fcb538044efa594ca4106e0f47000bb0b70b90eb0b20e15730fcb658050a15c0fe93801e0ed87d07b970fcb528043f2d520100b75220402dd508117e2302fa0794b21b21b000d943504ea42dcc820116a0ba742804a4db0ba8638042ea192013af3a7782dd90a0133a2bc0b63108042d90c601984310907a50c42410ba8438044e400b93f813ea76d94b069d364ec1 (cond (Nat.blt j 7) 0x43f2dd2010fcb758043f2dca012eb00ba72204bf02d83fb6960100feda4043fb69a011350fea87805d6a056c5620b86538042e994e015839048448835ae53e4320aa16e32032857a0e9362325410a041a801ac1a61b63f43f6674532156e16d16ca6150ca414232fb0b1076430804dc91d1473b852a0488c01bc1ac1a21b21ec00ba7420529c384014c84c14a800763260439d1bc3815c4cdc9a7d952a069f6552811fd009532106550c864174b852a0459c757ca64d93b051e42e990a0103b654c2410bb2b8432510b041d90ca01005f46fcfe4edea1bb56c11f853856e0b7ed9521904b955f58ca546c1ed5321904488a84017e1b81741ba1fc23e06a00b86520418c3d802e9958142dd364ec10c188ee418cecd5b419001d0c90106412d4300653360068c6d49c43f01c07dca9402e9cc8156e0ba54280695364ec10d80bc12307f228181d50ca01783ac01b00096431069f650e816c4a0fa84895c81d4c8201632941b04c9904281ed9410904016d1a90e6207ad25631803650d01659432a0403b651411200fa56a127ed43219043bc9bc3b0016813e1a40e10c798a1250ee2bc0eb5323ea083c450f30068c59c3802e194a0136a1f8526431a059006802e190a0175b864a05098c4281075420804017b56153bed94329040150c9410780661ef20fcc62f9004f04c85e02d42e195201 0x1008e09e88e88f88d0766646c257e13b92b884300087631049bc9ec9f4900b7634057e93c0ef892241780fdb5380402dd4c0153ba82a04d9d8e46ec02342740750741f628ff89d92a11990809a83f82e18420100b8624043d17c13984b7ca82a057cd3a4edc7f7fa584241008ac3629521e9642190512f20089d1bfa5950a4118ab8022f2251ff06b1ed06c683fb6d2015681771a76049d1e10a90918b87d84a886245fe46c46e854932b055fc7a9026db65d93b0432dd52010cb6548043fc196d3594a81d65e93b0401ff2271f80631a04508c7bd1c589c7941955853d45267cbfed7a056a93a8df0dc97b091bc76d75d0a81d74e93b04ac8ab05e45d0a007f47ec7e488c7d05b53cd3c45f0d46d6234f97cffc7ac784180e06153d56b4832dd0a010fa00cb7540432dd4a0152237436a0cb5208046f3fa4c86411b456d7590a81b76d94b04a905b2610c8641078b64d93b07593a4ec10cb6428053007c47bc7dc79c5c048c49131b5503fb6da010fedb38054bdaf569d5f55bc4ac4808d5294032dcd010cb73080432dcca010cb7538043cd3bd3dd39ccfccd56ec6e432cc82015f24b4fe9521906cf594a8143a23c0cb74380401d0c0810e80ed9854309056f559c687fa508641b65d94b07597a52c10cb6528072ffb5a81007bc8ac8847fc7943fb6de010fedb58053f43fc88c3f2dce01)) (cond (Nat.blt j 9) 0x55a57847a06e86ed9edaada8d5f59b58ecec7fdb6a071ffa5a81edb62190402d948010fdb52804363c1e41ec5283221e6fe95109059a402ae2a52b243e22b1fb6ba1ab5384a872b531a046b36d7a4ec10b3fe93109040260c8411b40ba8328054a402a627c2ac5a22251f50756b4343f1d4a01198cc69128469c6b98c549418b1d7a52c13320754108042ea1020100841010402762a61f006f6ae1b61be4702f40086541056009dc9d89f8a80a917b01887b402618c411af281b1aad6f4564957900c8721058f98e94d94c86c5990b26a0e20e300fcb74045e43f1cca012802795e700b7635042b02f401d8c08157b265fe9630904027b26e2755e36469c026188410636a25b4415c1c13b6dd8a4163b533fe96219049802e02e45c00268267277547c00261944100e9655046fc0261904100e9645046f1c67b0fdb748043f6dd601218857dc25f916a46716d425174521663172009a89c09997b1cc06e55a15986e85f16a16a92e00194c8c1e9532190401d4c8417315ffc7d953a05ce05f43998b8fd0026b1e417717866b6674b51795fd4fb1a1008e89a936720086543050cc6845911d568c5e57c4dffa50c86410f475ba84a0519c2e10ca01658432a04bbd8c44e54a10c681009fcc66b57b4294b347142b2751291211910fdb728043f6dce0172b861a045e85ed7f0da8031cc901 (cond (Nat.blt j 10) 0x54c06c097b80feb6580403b6d9c114bed8421904ee59a4489daea12815e247417d6e4123128c5d642a0403dc9039dc993f0e982ebfa50c6416e90ba00bf0395c902d82cce9002f52fb2f32ec008743105d2ea0e814f95753e50ba8428043ed1c11b9ba9ab210a4c6c11fd06900bb82fdbf99f90b0c1d3c8af19883fadd20126a00edb7704467867433400ed765043c97851adb843db13594a810eb00ba4b9c26794ed2b70ba6f962d5b546745ad43d03b855bf6e752f5310e766333100bc0ba02e5be18a18a98b02b88e89a4700dcb7104cbc03b6dd417a067c6726686605e85b246443a53842452e6b26ee6e45bc5be2a4c5d742a048e0ded3cc32620b64328043a4df03bc8b4ad002bc2eb0f10a423b37300b90ba82a098c8cc2cdbc98898918c819dd9d00aa07907a0a05e05e23c2b01959c878d3802ea146011e41e5298ac45ad43f6b32a61bf3bbc76d93b047bdd6e0ca811f85eb00ad8b98adc2bdbb97f9881ed9ac8031d49010085211055d0795ad879d9a93c01ec03b650c136bc75d94b048c85b83a002e15a54376ab0e41b73ad1e800b819a02a5ba0180aa025a44366aa0e31b63ac1e700abcac8afc2a1b9d7ddaad9cd9871f594a811e2c7fed6a042d8380f4078d153900ae0ab0af0295b901e98919db7e96b041ec1c41ac1a81e88d07a1afda6770fec728059c9181caea0681 0x15761c7d8806f00db750043fb5d60109bb1ac01e1080af4033a36733d291f5a85dd56544c1dbcb07d06353d26206a6ed65ba84a041bc0261084173b17c5710b54328076d7a52c100db650043fb596011ed066054320805498aa98c19f0e801845846f58892d1c93fa4c824106116700ce0cb8cf849dd994909a8263467876c34c06091b986c09b9c809d93996c8eb140ac6f400cd4ccccdccbccf4cb59dddacc2c499d95ac4183573f73d73b7397355a95a55a34ab4a147d26207631080492692682a52b50f20ba5e200b763007fa58c6416ec6b40a027000db7340436dd0e010db75380579c036d8c012382370fed63805bfdc9c59d7e45b0e8c823116e2386bb019b9d88300feb95043f1ced584d95bcc2f0032c3320630fb73a19cb95d11c8be022ab5603646f20bb00ca4c9ccaccc4c84188572d5732f7060a5cc55e48d91d51fdccd5f5ca43e9ce5a953dd6dc8f88f439db8daac99c02dd8dc13705e00feb6380458c4fc8c48c0e6f97211615f316637dc3d652a048a859c8c5ad002fd36932732d2ff79ccc3d9cd4523d2653a75a137b3752bafe53219045d0ff0fe8021944c12f107f6e1832951b041e003292ff0f27316616b110a88aac02594d414363a40c753280403202f63262fc6ae5fc5c3bdcb9ce198948148802194cc143b26f2eb4fb6c88088502c01d0c9816f65f42276aa)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x4182b5786764583733ec7e200b432404788db0ddc23ab441b8de003e86b033f0cdddb70274f8083404210cb3f31003b04206ae066060b481da103fb21e0124fc6d3218a8101fd7b3f61e815c775ca93a0404b40c414600ea4199b0644efc75d93b043fb2d2010ec754807b3f69e81010c10a32fb69e810ecb5480403ad78e84fa49cdd77f32656d7b509bad0ad3413949dc03a23ac3a43e8060f0fb09c9c77e32526700654210578c9d17a427ad5f733e1bf27627556766100fc0e88ea9b3a43e63230608c9c3e5950a41ed8f96b0418383e861de9480f983b2a1e011ef67d6791aa3340a421d2e18e8174ba93a051f5ed403b64cc1fd9321904dbfb2bf66c10fecb780403783a03bc3744402e195011e72652f83ddc4182f3bf213dc95b553f7a7303b6dd20100cb74204da4cfc3fb1d201fed921904a854d92b049c71fb6168107300dc0db0de0ed094f00093217049cc2e1502010b8543804fbd4b4ca18adddc8fcc883b2dd2010b8532804cfd1bffb64c64100d84dc49d08e49b4fac03ac3703626aa77e1397787de5032e95e03a22f213a47813d0e4832961b04036433e36e49aa1df1d704dddd9ae915b806a56426a156b16b89c4589b81cf05c4eb90e859196ea0e810ad0db6548041ec03b6d94116400da8cf4d4a06a4778658133772382801995809941b41cc65b477c7606f01a106a (cond (Nat.blt j 13) 0x72fb69a8100187c46e42c42a42e4244340e56747b07a647406a37d33733053032d7bc4818f85f8060f0d819c818f272255fd96f96f0d84dad66f437e7243232ad233402d03b2dce0141d85cf4025440c1283b2a1a01062301affb650641fed9109051fd742b851a049f03b6d8a015c3b2d0a01060a0187f4bc4f02a2532d91b045812c64d53b04a891d1c5c04293fa6bb47b337060954d93b04182453aa8c954a04a90ddc8b403fc061b9080fd9098ca4c89488bfdeb84063a886e600da9330598c18e358500ff9090db4bf5ed8021d4c410639dee510f974b853a059d0043b3f93f73f14213242fd062ad8fc18bf6ef007642605f88015084c16bf2ee27872d643b654a010ed9548051b72bb65681009542107e550824162b851a0499ff65086414620ecb62805fcd29f694c864126c12b26e64ca53a07b3f69a811803f333d33c005310105ea01d0c42010e767f66326e23f26d7ed3226e9001bcff83b190a0164ca93a049ac26ac6fa53426a2ff01ff42ea5520146e26223a7e8010c4f8d09d0a59857fd184195e8418b900d95350403654dc17ab4f900d5435059f87f1290ac8a99ee84fd9510904bf1bccecc32a54e0106606500f94ed990a546c1842951b052843b003b83ec3fe3e24283ba3b607362036322a2a833b5a24207ea701c9ed1ec94e81b160edb758046dcdd42dd50201325 0x44b7fb55064162b5393a9011f18f81a8373a1a1aa552813a8011d11ad1e80254c9415bd5ab061d4bd89ff550c86413e85345323a40686207a40b24fa0f7012f51dd1a1cd5cccb193e4e943d818730f1d953219041c16a0f98bcc9f001264756ad5ef5b77653a20c18674610f5122376093944004952e91d1d9018665eefed9329050fc480dd03cd1061d4be9d943c41c83bc18a30f20ed66b72536f627011b92e1a885060e8193e7301818344f43a90f17240ec0119d1c51b44892ddac5f8d2c5fb5abc192f0a737e3bb401967061941863076410805aa96c97d0500ba852059fd2fc021d4841060d8294efd9521904193972b7290a8439060bc3b5b3a40ec0650e7012983f50f11b10c14f9ef92b02e9952017bb7e724186d2e82f2864d93b055f053a237a7f2338c7eda6a04374b832a045c1cf000f40eb4290ec010f83ddee1299ed818f2562748532a04193e54c86410f10e8310983a4b010ed0cd18dabdac4abc9dcac0cfcae9885c8c043843a4324620f343c6a27be7b44a20783ac36e36f7b26a006481cc1cc8d9419018c984cc4cf9c881824063b98994f8de57a9be8186a3d0b9093fb6546414b14b32caf8a060f422af4c9bd7c404600f1862d91b056fcdb5cf2a0a810edb738043fb1ce01b7d954a071fb61a81061ed8f95b0404294382ae23e4fe3a8011c4ac192e14e812ae23f)) (cond (Nat.blt j 15) 0x52f81864062d02ea10601178008421104676eb6ca84a0404ba0618018b0560cb6e94b05cee10a810cb653805e8c5c8016747a060f018ac0a400cb732052851dc1e91ac1b4e9c00f30804ef1644a74f94b36f3060953cc18c43713fd4f17296e76ad52912d061a419a1060ec18757690c024c8401062b8584fb51f828004ab4a91627a7717846b818a30ed0717bd0eb47d0ec131130012812c0585298181bc018224f0060b018606ee065b9c12606290c061f0ecc18723ac064e9dc0552052600d953405484eecfe01fd8dd8f44f91ec4bc1f4bf47062adbdc2e80254c8c1065c802a54c4112b0be012891f11f52b13c9ba8196a6ec060f018287fe4ec718122061e018a03af3a876c20186e007642204aa8183520e311dc4ac1e4be418a72cedd8cc60ceed60a85bd7b70e53280ca954804ac04a4fe849159004794a947f6e70659c5061aced58dd8c4fc83fc1875061f4eb0e95da4de196e97f906094183113772f6a13790797bffd931090449c2e5db2a4e81011d92991f1b9019646e6060d818227f84e65920076424041867060bc3ec1871061e7655086411ce9ce81d9054700722f20628043b0632124373fd5420904c00fd95504bfd2c16d02d0d060a84c1ca19e8dc81c9ee04842d406a553d2fe2801314a012f00ed955058b433ab53b004bd1f9bc19c85d05e818340609830fe46a4ea (cond (Nat.blt j 16) 0x53f06f598bfb650e415b500b764304cbc8ad6e85a9fd9c063d1fb90b8d906e5e62a014c95a45ed1d11ec052856c075062b9bd83e018fe73443406263e0600680697f8281975568066e818ac4730ecb65805fad9f59cdcb418ed32a00b542404506312f2e223b06cb6ca94a05fc46905ac6c84e93b06d7210a81014ad3cd489ca31db652c14735b15b5061948d83fb2d601326285c11c169004ff4ef063d418a572b6ed42b6355de94adc5fc7516a56d4fe8318024c8541422674062a804fd3f0422007543405d6e10e812b57a7013ad3e94d018a07266e8426630063c1217a0ecb75804e067cc8007542404e9018e22fef94321905eed19d5efb2be52c13e3066b0fa3690c824112265ca43a043b194a01013c95f002dd50c12ab1d695ef419210ecb52805d6e10a8116e062e41a1ecd7bc02d9488165b843a040250c8de1d6ea5281063ec5a85a7f650c64163c3bd062b018d9e007b100a943505dc98c0eec18aa7fe676013852dd39d4061b5ad50c077bf7bd3f327f761066b4186f06184ce4fe0fdccc40150c801526062a0ff99c15f1ac9fe3fa504241223d94321907f65042410b34af0ca94380458858404fb5274e13818b70619c021951417b06ae4296b02780638018be062f1ca98c01872060e818383297a82f75202dced90a813ed184fc27ab215a569c3a04f84e5aaddc4fdd9d40 0x14b60ecb538045a16b7ca85a041d0a064fdd7299281060e83b1d4e01b3c752a055f03fb2ce01016e95d15a96c144ed5a40e1065a82e19060100642110418285b01ec067a418f877c9654309042dd50a01431004320006df2996811ee1ed538ecfa85a043b218a010ec542805532a4e8154ca63a04187fda63209050953adfa0053f5ad56753853d4b736d1d38002a191c15a41e00b3064f018343088c1bad7299281b7ca64a041941d52e559878d2a03b1d0a0174ca93a05ad81834015854d14c87c95a42b818e7064dddb4be4289cc418315210a107b67725cb50f08109a92c47f071fd060acd9db1a10691fe066b168418a74ac7670602765c5a94bd5943fb29e0123e52ab6ec84a04053e060a9d817a81ecbe80210c801064a418f12b12fa7bbd94310905188053b52c4ab2f53613e7015d14e94ac7ac18e02f2726435670064c01ec182a3b372a4fa4fe5264179922634aa1f506288990d8083c7a4edcd84ec8d8c49805315731ea53952a07366f0a6062fdc9d2881e41831064bc1e818293b27294f94fd4652f17650609d25254fb3e197652c15ee4334018a0344e431d90a01063e5b9479834a733d3e33b475ca84a04eb880ee007999ad484b5bf067b58d4bc01a5dae10e81783b6d9601464ed8f94b050ca442c1cbed86a043dc488da83fb1d601b62d91b05fc9d72d8a81063dc052c))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x42e0c82015676ec632940b0405e26286265fe5b86c4bc19b8062062b82894ed8808f01a3942a47d064816b97d95bc72282620e35f8b7c865a041c95e5fadbd43f89f81f6d72192815df900190c80156206184306285ccdd610ca8106690f842f02ec00669d5951e559c28805bc068916c97e01f10915063e95a4193a00da947054d11d8c009642105c911e019a47be060c854761003f651410f00f746f6edfd43219051a1af91a94ec05b75fd5ad5f34727210668594a506c13fe56352f5f42302355a00ca9428048060fc18e700a9413051a9ba3fb290641da432190518a1b290e81463534016c17d97b01c14a57b88a97915f018ee243f419a640187c069b01a272320b85428041935061dc6e08b95e43b99dc3b2196010ec8428043aa1b2a528136746a060e2132a4e81da642190590a4c6c1062fcc47c7b15805e45a85ee57e5a20f5065f88061d01a148579888819ff3f0066a019a406689fc36994ca416f5061bd4f46c15cd6ec26889c5d48983c19bc05e25a65ec0664ff5e42203ee0f35c2dd4c20173f060ec35a72243dd72a52810179d5bc7a4f5b9b3c862a0405bb5e75a15765745722325bd5770614fa5bf1fb0ee42542642b0649c197700a864505b2f92a900a854704d00a654504026100412392a733fb6502411a5060c818ba5685b05ac256065f01978065d9f914ee18a81 (cond (Nat.blt j 19) 0x41d539def81a2623e0af126069a418280a763e6ac081f03fc19f86b248aec05f56395fd6275f30609c2f55d85a819f35dabd2efe59086416284e5063a959025fe26c5b15b65ae7700619019fc409e8af55b405f36615fb6375f10bb57455ab53918e49d45a019f1063a42e43b1d4a010a476e0618819fa3818ec56fc74d93b042e09dc9e0063e5f46345f85ee6222a90b8571165067b926aa0a60a7062b81a6f4b606f4e16a277400d9545058d49c559ce3b20b8430805ad018e238a643920b0588419f5067c419ef060f44f969c3fed9209057818a01c87899a02956a41f49901f806395e95f32a45ed62f0b356c7b3067ec58019e9563062fcd67d6a54bc6b13ae1c19ef13c1b7068f819f3060ec19ed069b0a2c9b09d4195aa54ad8c49b4425cbc80fb2be5ac107e1b7109e8b4b142200a8979d7ed7ad7c58b42c55a8b6a34ba5616af67b3ac1419eb72d067b61cf64ac1067c018385a2069a47209a57f01a6713d067992b819c30a14205a5079cbed87a041e41ec8fc027f5ee62a0ae56721a812dd4f9ab19e0ea6590c8641067a5eb419f513a0678c18b91361b1068e31cf64ac126e79a8949019ec853d92b041a640b8431807e590c64126206990196f069812ec1f12a06dc31d50a015aa2701ad0178c9e16e579d88c29d58018060bd47e06c1b8765fed4329060ca506c16eb6e9339 0x42adbbd5c5fe41a6167706ac93d1ce4d887181a39068d41a3306f5747751fd00cb7300440e04f775b862a05ad48941c01a21f965219057e0abc7ecaf8062963f6716352e662b0f55ae7f5068f46881a2b06f6e70e30e4063ac1a315701f906a801a35061f579d32bb068bddc4399195bfcdd17a99d5b8ca9d90e1018b19c18d18918958a8b946841a2a75cd0cf7e61086410f35ac72b5b644ad42941b5ba55adb953c5fcc1a3b67106ab01921563439249cc3917ac1a7e060f5bf61d7652c13717602f32ef5d8ca442c1b5ca84a04aa488a10b646c1099bc185af44c13019a90b44d8aa57c031d0ca010ffc7ed84a0402bc66562b5fb6671780eb2ad07d0656e156353b5a47235ae51cad2bd2c12d59a5fac2cdd6e18e810f04ba854963b052d152e18e81f9632090432d50a0163206abb2fb69681c54d93b04a902e83018f59a588d8fc38d5f05c019f975ad42c42c818b94ec4e1066a41a7a4f566127d4a74a84ad065c57bd8dc862f182d93887c4a8d4f819ff5d2bc46fb4ae5a6ecfda5a07698c86410b70b9019998818f03815e5a6b216d2a20726b6066981a774f2067d92f8196e07863e27a634064f97b034bf4e90ae0af062d82cc7b94ec19fc512b02b5384197627e1790096323052fd68818a100abd8e97f99917d02f95dd8f09e18c97a8196c16b067d186b00ac0ad062d01a754bc)) (cond (Nat.blt j 21) 0x16e90f366b0088018a0068e006b106b06d077416f57e98a819a91ff068dc192b15ff5fe41a350fe6528041a726f0060e8cc0b4c19e0081b76068e17853e801fd068d418bb7e565ec93a0419360678968406ad0620710736f36a333e317d819a562650ed81975065cc86ed068c41a275f8634065c418237e376ea94a05dbb6528176ed93a041a746c79c0364c8c14f00ecfed321906a13b4ec101a99b881b0181c0626ec355907d01a2c42214ebcc9890ec943804785ec94a0450fe852804694598bf406be67c6a271e068255801aa206a801a7e7f0065a81968197ec7c194e10ac10689c19fb0fe653805b8197b252812ff00fec950400616e34c18dad418e14e40fe863804d86ea94a04041ad99e9e6e00606d86704960fe842804021908c17c02e191015605e10b84208041aed6aeda64209052f05102a41a75069c418bd1be0fe753804989d7a992816b306c8c19e51243230166b84d86ae6aa4b9eafe96a0403faa54106b9d0ac010c808184ea93a0613a98e810668c4994b57c018ef004066b0029100fe98404024f00fe97404020d00fe964040258c402019a2007066c40181aa000506ac00101ab50052f000fed970400cbb803fb6541018ed9dcbb06a01a310fb5b40756ed4f96432ea08063a62b0b23646f8363018b58e58a99d4ba972bf0620f95b21a6068bc1cdbac39c3a018ef2bb (cond (Nat.blt j 22) 0x10031803b2a4c10030e70b200573c5e90057655660057643780054419390063c19340050bf7330047380040b700965410401dbdd9c0019cc96f0015cc54f40142b03f9d52010046ea061a80148fc011b98192e00406b8400c1ae200206b8c060201b85af02bc29dcbdc9dbac19b763b3dca5a16c5b117937b17a06684233116936b1ec72106b944ac2f13c45f0ea018f501b88289ba9cc02b8281c91c982c02a8291b81aed6066d8e656c0de95b95bd5d05b1c88928b305ac03a1900153007a7273636fd1a4639066dc3f9d0a01ecfe97a07b3f9928100ec5400431a216d1761b016f0ec064b4183906b9419b74eb74ea93a058e406e37290a90a707907d07f6b46ff1d25a93733c19af6fb00ea8420597fa128100fe656043f950a0116016d16e065d54981c1bf4ce5bcc1b3662f3e91e72ad57e5fa5a006aed3946941c45dd53aa4e81177067d19855ec196001af428c1f01c81dc1e490669c19a9627636066b48ac1a63063a45ecfe98a0597b2128176ec84a05b62506491be81aba1e21a001ae5b841d41f5aa889c1a3f063958a45e8ce46e9a9dbe42a81a3337600b54340419229843209042d4c820101ad425e12457fd0618c1a7701ad1be81e9bc01a81d81c5be01c1aa81e136d5c8ef41b6a6ec062e0192c4fb0650d5bd3f03fa1960166064197b7fd069f55bc3f4193d2f93337e7 0x10020c1b39003065068a000c3c8181ba000d4081dc0101917f8010c0fe54080400d1063b0009a0639c009806790009da5f5f70020e83b90033c9b7ca95a0406945439985896bd6bc06cadad819fb6e175ea93a0400c3b403fa55010052403aa5481)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1693, v2221]
      cases h 6 9 13 <;> cases h 8 10 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 6 9 13 <;> decide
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
