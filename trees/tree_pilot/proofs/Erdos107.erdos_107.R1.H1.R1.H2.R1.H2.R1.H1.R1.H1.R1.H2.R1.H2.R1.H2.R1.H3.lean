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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,true)],[(1693,false),(2221,false)],[(1693,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1140088004e84dc0372e8c1004d40372e5c10018403b6a54101f00dba970402403b6e141004a803b2e141004a04ac0372e14100244009e0049049c0372e0c100488032ea04100480032e610100380036a6001002f8032a6101002f002ea6101002a003661d41003e40372d9c10038c03f659410038403b65941003c42fc036a5881003bc2f4036a5801003b4032a5801003ac02ea590100700db8670400e600cb8670400e400cb865040242c4036618410090e100a976504007700b876104007500a876504007306a0098765040071068009876304007800a985604006400987550400a100d965504007f00d96530400af00a96560400ad00a96540400ab00a965204007a00b765404007800976500400760087650040480261d141001bc036591c1001b403659141001ac036590c1001ec02a59181001a801d95181001a001d9508101600a9832040000001f040261cd4101e00d96350407003658cc10040087637040000000f04021d8d4101800765360405801d94d010140076532040000003f0402a6088100c00d962504028036588c100b00765260402401d94901007007652204000000bf04036585410000000bc10076512040440188400100f0052102040340148400100b004210204024010840010070032102040000009f04000023c10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x402300ba98480401ad0ba974804026b0ea96480402690ca96480402670ba96480402650a965480402340b765480402320a765480402650fedc380401fe0ba983804017b0ba97380402390ca96380402370ba96380402350a965380402240b765380402220a7653804016f0a9743804022d0a964380401fc07654380402290ca96280402270ba96280402250a965280401f40b765280401f20a765280401ff0a964280401ee07654280401fb0a963280401ea07653280401f70a965180401e60b765180401e40a765180401f10a964180401e007654180401be07653180401eb0ba96080401e90a965080401b80a765080401e50a964080401b407654080401e10a963080401b007653080401ae07652080401ac07651080401bc0b921080401ba0b821080401b80a821080401b60b721080401b40a721080401b209621080401b008621080401ae07621080401ac0c521080401aa0b521080401a80a521080401a608521080401a407521080401a206521080401a00c4210804017e0b4210804017c0a4210804017a08421080401780742108040176064210804017405421080401720c321080401700b3210804016e0a3210804016c083210804016a073210804016806321080401660532108040164043210804016500fedc40402403b6e9410058003b2e941004f84ec0372e941002 0x100dd7f658864100dcfb6588641009b772588641009e77218864100b976618864100cd4cb261d886410098f729486410098f7254864100a9f6a54864100c9261d48641009b77194864100cff6594864100ad661948641008d772908641008d772508641009e76a508641008ff7210864100bd261d08641008f77190864100cbf6590864100a966190864100cff72cc864100897724c8641009a76a4c8641008bf720c864100b9261cc864100c87658c8641009de618c864100cd0cc772ea424100beffb65824100b8f6a1d824100bdfb6594241009b76619424100bcfb6590241009a76619024100ac261d5024100bb76595024100baff658c24100ba7b658c241008ff6618c24100b976594c24100b8f6590c241006ef72a0824100affb6588241009fa61d4824100aef6594824100ae765908241006c772a44241006bf72a0424100acff658424100ac7b6584241006af725842410089766184241009d49b261d842410069772544241007a76a54424100a9765944241007976a50424100a8765904241005e7728c4241005e7724c4241006f76a4c4241009e7658c424100abc3fb71e0100a9c3f2a5a0100a943b2a5a0100aa43fb71601009882ea61601009fc3aa59601009f432a59601009ec2ea59601009a83b1d9601009a03edd9601009983add9601009902e9d9601009dc3fb71201)) (cond (Nat.blt j 4) 0x100ed772190a41011cd1aa61d90a41012ef72d50a4100dff72950a410119261d50a410128765950a4100fde61950a41012d12c772e8ca41012b12bf72e0ca41012b772dcca4100dc7729cca4100dff721cca41010d3661cca41011c7b658ca4100daf7258ca4100ef7b618ca4100dd77218ca41010cd0aa61d8ca41011ef72d4ca4100cff7294ca4100db77214ca410108a61d4ca41010ff6594ca4100ed66194ca41011bf72d0ca4100fea61d0ca41010df6590ca41011b11a772ea4641010cffb65864100caf72a186410118f72dd864100fdf6a1d864100fd4fb3661d864100c8f72a5464100c8772a1464100bff729d464100f93661d4641010d772d9464100be77299464100ff7f659464100fefb659464100bd77259464100dbf6619464100bbf72a1064100fcff659064100fc7b659064100baf7259064100bdf7219064100d8f6619064100eaa61d5064100f9f6595064100aff72a4c64100af772a0c64100aef7298c64100efff658c64100ef7b658c64100adf7258c64100cc76618c64100faf72d4c64100ac77254c64100af77214c64100dca61d4c64100ebf6594c64100c966194c64100a977290c64100baf6a50c64100da261d0c64100e976590c64100edf72e4864100b8ff6a48641009e772a4864100eb8ec772e08641009d772a0864100ceb661c864100eaf72d88641 (cond (Nat.blt j 5) 0x1017d17c772e98e41016effb658e41017b772e58e41017a17af72e18e41012bf72a18e410179f72dd8e41012af729d8e41015e52e7721d8e41015df6a1d8e41015d55b3661d8e41017816f772e94e41016ef72e54e41011ff72a54e41016d16df72e14e41011ef72a14e41016cf72dd4e41011df729d4e4101297721d4e41014eb661d4e41016af72d94e41011bf72994e41015cff6594e41015c7b6594e41011af72594e41011df72194e410138f66194e410118f72a50e41015e15ef72e10e41010ff72a10e41015df72dd0e410148b661d0e41015cf72d90e41010df72990e41014eff6590e41014e7b6590e41010cf72590e410159b2e190e41012af66190e41013ed3ca61d90e410158f72d50e41010a772550e41013b261d50e41010d771950e41011af69950e410149765950e41011ee61950e41014e14d772ea4a41014d94cf72ea0a41014d14c772e9ca41013effb658a41014a94b772e18a4100fc772a18a41014a772dd8a4100fb7729d8a41012ef6a1d8a41012e52c3661d8a410149148772e94a41013f13ff72e14a4100f8f72a14a41013ef72dd4a4100eff729d4a4100fb7721d4a410128b661d4a41012fff6594a41012f7b6594a41010cf66194a41013c13b772e90a41013a13af72e10a4100ebf72a10a4100eb7729d0a41011cb661d0a41012bff6590a41012b7b6590a41 0x101bb509d9468101bacc9d9468101ac21daa42c101bd90ea5828101a8e1e54428101a861e4c428101bcd9fe1e48428101bc55208428101bbd4e08428101bb50e08428101ae50dd9428101ba551c8428101b9d4dc8428101b950dc8428101b8d5188428101b854d88428101afd0d88428101af50d48428101693fb6ea64101aedae372ea1a4101ae5adb72e9da41017ebfb65da41017e3fb25da4101999ab5ac372e1da4101993b6a1da41019895cb72a1da4101981ab72ea1da41018f98d7f661da41018f18cfb661da41018e98c55b37261da410025a0018dd8b95ab6e61da4101a899ff72ea564101a819f772ea1641019f99ef72e9d641019f19e772e996410198ffb659641019d772e59641019c19cf72e19641014df72a19641016cff6619641019c19b772ea5241019b99af72ea1241019b19a772e9d241019a999f72e99241018c7fb6592410198198f72e192410149f72a19241018ff72dd92410148f729d9241017c76a1d9241017bd79b661d9241018e98df72e95241013ef72a55241018c18cf72e15241013df72a15241018bf72dd5241013cf729d524101487721d5241016db661d52410189f72d95241013af72995241017bff6595241017b7b65952410139f72595241013cf72195241017e32e195241014f766195241017e97df72ea4e41017e17d772ea0e41012e772a1ce41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100183287a963a040060c216a58e8100182e84a963a040060b152a58e8101ee61d658ec101ede1d258ec101ed61d254ec101daa19254ec101ee9ec61da50ec101ebe1d650ec101d9219650ec101fedffb2e358ac101ff32d358ac101feb2cf58ac101f9258f54ac101fdb2df50ac101fd32cf50ac101efa58f50ac101fc32df4cac101fbb2d74cac101fb32d34cac101fab2f6a0a8101ed25b6a0a8101f9b2f660a81004d552e1ca81004cd4ee1ca81004c50ee1ca8101dd21daa4ac101dca1daa0ac101ee21ea58a8101eda16a58a8101ed212a58a8101eca0ea58a8101ec14ea58a8101eb90ea58a8101cee1d658ac101ce61d258ac101cde1ce58ac101cd61d254ac101cce1ce54ac101cc61d650ac101cbe1ce50ac101cd9cb61da4cac101cae1d64cac101ca61d24cac101afa1924cac101c961e54ca8101cb1da14ca8101d8d0dd94a8101cfa58b546c101cf2597506c101cea58b506c101ce25974c6c101cda58b4c6c1002e50ae1c681002dccae1c68101bea1daa46c101d821ea5868101cfa0aa5868101cf1caa5868101ce90aa5868101ce0caa5868101b961ca586c101b8e1ca546c1019e218a546c1019da196506c1019d218a506c101b91aee1da4c6c101ae61d64c6c1019ba1964c6c101ad61ca4c6c1019aa18a4c6c101ac61d6486c101abe1ce486c101bbd0dd94681 (cond (Nat.blt j 8) 0x100ae6df26168100ade9f26168100193bbac975a040064e6eb21d681001937bac965a040064bee3259681001933bac865a040064b21ea596810018f8d96f54b0400649f2e3b52c10018b5987ed4b040063cb65b952c10018b1987d94b0400648b2d7652c10018ec965d94b0400648418fecbad64b040063e418fccb8d64b0407e0ca8d64b040063e32df592c101ef329f592c10018a1987d64b040063cb2d7592c101edb297592c101ed32a7552c10018e9063b32e3552c101ec32a3552c10018e8cb7d54b0407acca7d54b0407bac87d54b040061be61f552c1001824986d54b040062fb2f6612810018bccbd974a040237a7c984a040062eeeb25d2810018b9bac964a040062c6e32592810018afb8c954a0400619a1daa52c10018ac87a964a040062aa16a59281001837875964b040060f81835876954b040061cb65b94ec10018a7062932eb58ec100187f0628b2e358ec10018a0cb5d63b040764ca5d63b040061f32d358ec101d8329358ec100187b061e32eb54ec101cf32a354ec1001874cb7d53b040738ca7d53b0407fd987d53b040060ea59354ec100186f061b32eb50ec101cc32a350ec1001868cb7d43b04072cca7d43b0407f1987d43b040060ba59750ec1001860cbd983a0401bb06186eb260e81006e69f260e8100183dbac863a040060d6e3254e8101fb21daa4ec1 0x570a543280766150e410a854280759508241ed5420905f8725bb56c100e88fb418e50fec98804dbc18220a7642804207a1800c85220b3061f3b5948641015a04c418aeed6421904036f3e63690a7643804ed419230fed6480490fba548043ee94e01562a5c974a0568418a7d9742190418b40b8742807590c86414a20a743280403650fed65804cf8182b6eb4e30618599dec5f84de418f94f30e40bc061b723fb5a81d975219043f21ca010b8752804f9518c29d50e010a75328075950ca41d6532190418a90019edcbfedaa040367ecbfd9b040365cbfed9a0400679f2ebb66c10019bfcbfed8a040066f72ffaa28100cefaff262810019bfcbaed8b040066df2fb6628100cd6ebb26281001975066cf2faa62810019b7066d32eb662c1001971066d6eb2a62810019b0cbda87a040063d325ff5ac10019a9cb8ed6b040063c325fb5ac100193ec87ed6b040064f2a1fb5ac100193a064c661fb5ac100197fcb8e96b040065f8197db8ca96a040065f2df2a5a8100197a064ca1f2a5a81001966d96ed5b040065d41978cb8d95b040060f32a3656c1001974cb7d95b040060e329f656c1001973065c32eb596c100196b065bb2e3596c1001832ca8d65b040065ab2df596c100182eca7d65b040063ce61f596c1001964cbda85a0400658b2f661681001960cbd975a0402bb06586eb261681)) (cond (Nat.blt j 10) 0x145191ce194a81016b909c19260fca83805cacbf804214c02619441062a42ea196012de899b96a93b8684192200b8754042fc2e1d4e01726190854c9d86c10b873080450b853280401d8c0012777ac012d49d03f2a16016b62ef527631a04192100fd419b040d699815e818f66fe2f70648910a413b13d1390b752080402dd49010fca728042ea14a01063b0d8d4a1842817bb00fbc19ea6704fa12506388e8c18a4ed95109042e1cca01320ca546c1a87d53b042ea0ca010fca8780488c03e8064dd654fb080e40fed9880402ea1d8124b06684182156f063a5bbcba0bb018f30ba752804192c0ba7328044b088803b59541072ed5321904186b061dd3b4034193038f943fb29a014b14373eabafed9a0419a2065c8183606099fc82ea1ce010ba8748042ea1d6015e55a71aa5770648c18f5063a5cddca5be42e98ca010ba6428042e994a016744f84640763108041d90c601060eb550c424100f8419240feca8804ee03fb29e010feca58043fb29201743eea1e0146b3f53e33a80ac4276c3ee9ce010fba748043ee9d6012211f75b21a31771675761230f5564063d018e6062eb660c86416edd98421905af82a0c82010fba428042a1082010fba5280508090a864280418354ef076432807b50c8241d5432090725bb52c1060969f2596814386be0a86528040008642305bac2a190e01177 (cond (Nat.blt j 11) 0x7b550864187a954a0560128c1d529c2b52b43e0d28bbcbfdff820e5066108958f9f8019b0012892b1a4f9573062a42ec18e9062d41ab37bf066bc19ad63d0b87548043ee1d601547632a0419bc7ec85a642a042681a41a16f41a83e804f456e0b86428042e18ca015e473e0e50e465a6dc011e92901a2f0ae0fb87380765cc86416c18eb0ba011dc1aef064804e1bc0500b8734042a82e0c8201429327510a04186b001951f4a564061e82b0accbbdfb81d8c8201141927d953209042c21ea54e81ca9ed5b04047c46e0602ea2ba061d57ec1971773063dd2a402e5898106589da81ae512e4f45704710fca828041ab998d652a051d43fb656010fed948042895b95e9cd910fb6528042e194a010753108054f41869202a01a293cd0aeb8fed6a05250197e5818f65ba075431807b50c4241d943109072a7b52c10ba943804043f00fba840403ee99010fb8718053ee1e98c681010e818610638c02594cc1530067f018a00ba9548042801a6953f00ed64506e3f29a81ed43219043ee1d2010754328061d2a4ac1ed6543904196a0638b65508641016f0193273e0ba8628050e019c1981c41cc1fc032a1941ca8ed6b049b18d45d979c1b8197306a064e419ef06b0bb074063854cc0065e83fb2de010fecb58043fb2ce011242780621760801c1970065b8196c6320098631042ea18e010dd068 0x48f819a70b7632805da018a6069d80069e448458c481add4d01a2d060e41e81abd06ad5a9d7955bd4f54c14885b003b2a141141a74069c14ea18a8173a862a043f294e011781b101dd8417a06d80ddc02a1cc811c5d8ca9d86814fd01abc1a25060c402a188010fba628054dd5a56fc02a0c8011760fba32804cd8920196b0a86548053dc18a462e0680fba72805ca994281066c03edc8201139b7c862a0721bb56c100ced6b8606101a8c19f9060941a33068bd52a18a8174a832a043f29520116617e019fc19f5060842a18820100642070569c5c4bf1784183f174582a10ca01300194c8410a76328042a18ca010a853280539418a07ae5e4584fc0190c04175a631a055098c6c10b85428043edd460175a864a04a23916b00bc13b803fb6501008632304b33817f1ee1a01ead654219043fa612010fe9858043f21d601165d9843090559058c1d50c201000190c841d64320907b58c864116c014b85904c92c588003ee9d0112a13275a643a043edd4e01131b7c865a0721bb52c1001a200fecb68042a02892d02bc206ba4e012bc2852cc2b92e41998f019b25260699018b60e806ce419fc067e819f6067d1b91ae0ead70096213041c5eac3c01a71063d418ef0638765d0ca410b87438041ec9e819e57f907642080450b5310805ddc193b0ba6538055814d02e194e010730365508241)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x41979065ac86235b23304a426f12e00b8724041aa44fdb4ca82a06d72a0a8106af81ab2542761b0614a586c1527641a043886e018333ac001987b13fd2a41aa21b5016981b610065101042dd44201241be20618fb64c86411bb64c42415245260076102047982e1c420187a931a0401e7526310a059b06a87892bc0069a41a2f0063101043903c8eac057a068bc1b35060ffb594c6410065313042d4c82012b92bd060d85f82dd4ca01853961b041860065806e9f90fc4c9d842811a8001b2e985321904014c84c1005321505e341a27067e419e9066e40194c4411fe0a2532641b04182d2b00b77f93a237200b4326042e150e0100b8544041a7e6543219042d0c82010b84328054c9842c13e7064c82ea10a01842961b04056406cfdf949e81a374f81a31771783a017a00b7324042ea1ca01068f52f0056106fac1aae06ab01aa806a89e89dd82d0c42010b71019bb066e5b9df857bc9d81a634f00678fb550ca41061a02d1196a1f552c11a1014f41af8668189fca8c57aa6e40698018662094632c680a850d4afcc0b852080402e149011fc527610a041a310649d2a8006bd3b594ca4106c9c900986210614e58ac1b3c962a050ec02e189010ba8538045d81a2a2777a2b3ca82a042dd842014a1063f80063b418390b76208053fdae82dd4c2011737f9017f94df2bfb668106684193d (cond (Nat.blt j 14) 0x54dd90a811fc1797e8543762b04ff02b405f706fa103c1af8064801a7e060f958d6ac18783791fa1fb1fe1fc017d81be73ce06bdc18ff069f419755ac1fc1fe066a48a86858e4fd8183d56200a8725057e57fcbc489438cb0678158c906d81b53f062803f2cca013f646400b8744045a20ca586c1682ad1c82b450fcb54806d766128154b832a042ac1b2c00cf01901981af5012ec2e03f2d4e0133a017ad7d4b9c89882c2e4021d4c01141bbb0c02a1894106ba818f2069c0196857f1ef1f1065f07f58b0fa418305352cc07634e46b4e7401b3444f13e061d0fac05e806ee57c8b9088d300a86550402ea15010ba85080402a1d5c10086502042e9d4e010ba7548041966067d0182873c67a62452d4b343b3e106b9018ea4b7541ab853182a931a0419ab547610a054dd842810ba5408042e94c2014ba06c9c54381f0327641a041a10f41866054320804ef10c9d86c112e001bf6061dd7221001b261c6bc6b8506d987c51f4c8cadc2016d8306ec4183777506aa41c2c1e906ae418bf068f52b179ca82a951a041aac016d019e73367fb72f1b72755204a606adc18bd4ac07907a07b06aac197f524016cc1b221aa1ab0fecb48046ac3fb2ca010a80a52ad47b1eb3a32ff06db01c419227c1a666bc068e980c02e1d5810c07642f506af08f805ae0678599c1a37069cc9070b8197f 0x13f40064320043f3950c864106b841aeb6f7001c2206be86c11d43dd9c4d8c1af606ba11acbe0fec81f30743208041d610e58ac1432651b041a2f0ba84380418e453d06bb01aac0b8420804bc5509842c13a317b001bfb06bbcbc4fd03c0206ba452ef0f53a2001bfa06bb8bc0fcc1ae066933b070e819e4063810c9942c106cc43dc9c52fa10a546c10f801998ce01ab506a943d83cc1a270f50f84bc0f7001c3466533706fd81af0301aee4bf1a40075324041d4c820100d6535041b6537a23f4b62680ba8548042be14a506c1854963b041a200c1ab643b432610b0488800718818beed9410904c9904281001ae573b0698d9cd8e8cb01c29231232069e41ab906fac1c6e063bc2b95915881b6906cf45a4afcdc88dc5a87070fddcd4990c681ed943190616a50e8186a943a048f14a18c681001c2363432606ae50c10b81d508201239426310a0614a4c6c10a6018981bf77de06c9c192f06ab5afd9a58dd281098752c1b74a287a943a041b6c0639018300096327041b50ca4c6c10095323049f81ab776572d4243a42bb1a2427631a0468c1b3e018801bf165806c84192906a9c197f5b6631318908988d08a019b32d1f8a06db41b6b06d853c03bc3f2cc20100b43020442223a00668dab4025949c15e306ab802550941171179017ec1bec51306bf0192406a898f8fed3bc021d4cc1)) (cond (Nat.blt j 16) 0x41b3a00b865406df6a16816af53d0b853080400f66bfb3da82a0406bb0fedb78043fb6d60112354bcce941c6c06b986070901c2006ffb6614ca410638418b900b85300402e1cc810eb0fcb7380489c6a406b42ee0fed978043f4dfc1af4071981b2424dacdb1285ca81afa068802dd90a01060fc1bb5067841ae506ca49a81c352eb239068b53f867fb6ff32e236d543219049f4f8c1b342200fcb75805d9dd6e18a810c86528041bbb067ac00f737906bf81c602e70c86428048c41c733bc22a1a101aac183806eb80190840106f8c1be1064ec1875061bc02e1d0811fe00b8640043f2dd2011fb0fcb648045e81bf3224001c786af3a10a02e82e92ea3c1d2f06fc81bf006fb81bec063a018e0062c16ad6cc1d0c420123f0098633041afa066b09fdff81ba606e901cf9073dc18260618a196a4ac10b86548041afa543621b059c05cc18350fcb70806df54c281101bbb06ee41877864a92b047882e190e0166e0001908441ed94219054f590681072940071c01ca2072c9a84dcc1c32067c1d12800753210401d4c8c1124073a41cbc16306de0197e06bf15e5a981bae2c1934062811fc2f83f8af86a14f994a8100953130610a4c6c106bac03b595c112c7202b084a953a041af300d5435050cc2e10c601006431107950c424106ca4fd8056f06e901c7606bf93c4500964250418f5 (cond (Nat.blt j 17) 0x432d4ca010ba4328053f6d765ce816e00cb4308043b6d5201b4d973a057c43b6d0a01071859b00071edc8c1b6006cb91381c7472d3ff33e20d0759c1b8ca4cdcd9802e9cd814c4b04edc901ab57fb5a050e06de402ea15811372a1070c81aa076406bc81aec1786b75216770ba5428045982e8c82015a1066a94844b49d180c54328046dd5fb176a1281001c742877263f8071b41c7d06c841c67071941c63070ec1927064ac1b732f8061dc433f361622064dc1a2506ffc1bfd075c8187f6c18bb07b06dd5d6ec7d5e831d4c201c7da85a040071c47071a8406da04c9bef0f6a0a81001c6f6f7141c6800edb95041b2106ccd312f6f8572c4da82a07176a0a815bc066cc3c41c2506fe41b7b7ad72556e2a50f42ff0f33ad3b50ba01bcc3fb6ce010fedb480596173bb3b73bf6fb3ed3cb074d4bdcc94cd001d8c0810fa1296f206a8d5b849c021d4dc128b06d984950ec01d4c9c126e070841a6d73106afc32d482011646a34ed2f200532020549d902810cb5428041a73b5da84a053ad5a43dc8f86890c9d82c101b9c41206e9563b4da82a06d76a0a815ad066903881bf806fb01b6c77e6f653f2760e52f00e437e3a60ab01bb8f80ca0ca41b806ed3bf070b81c2c070a81c24063b818f206ce8afc183e1cc98ca17a418fe067b01be406f981866eda8629041d383e20628418432dd4e01 0x41cad2f906006af6e3b29a810eca83804182983a652a04077c409a99b81ce5066bc1ce9007643005adc19e057f08690bed3f4906ae01ca801de801d50c0122e1a037c01e91a076778072e41bef4643716344247bb5787a9063cc1ce336757a2f5072c402590dc106b93fb5086410095433045f4fd01bf837900c9632053da1d6a4ac10fec638041c7fc65ed4b041aaeb3c652a04076f45006d075801be6066d818ea661071ca18aa46c17b156e6ba43a06f8ddc802ea1cc1072b81cb8072e818665eb1a4066981b44dc3b2a16010eda858045cd50e18ac1201dbc069c4e283fb21601362361471b3c872a076a1c864108cd95a41ca006ad007662bbb5c874a05cc42d50c201005072901cae66122e1a80ed985805c90695dabb2bf66c133a23022d6b106cb80081cbd001d3475cfc1cfa06b8019a806381ea9de1da5cec1c220097623041c3d0709c1c2343a734fed621904dfed6509057b93b91f01c336ac241ca90729c1ca363c53ba82a058e59842e90c2010edb538045f8df14ed2ecab8cf4ae5d0e582c1753960b04582d765d2814a60cb543804049fd420715b0001d28074991733073b9fd01c20fed6309054f8197b6a851df41bfbfed64090538c1ab206fd1c9dced0b4026184c1009760305cac18b0363372139732961b059f18914c05954ca186c1009753504a851f0194025d0d41))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x42b01f5ec53b41ae807e00388299f902941d2d067dcfa83d41d25074bc1d317e8062078901b750b30cce41a81a29070ac1c29064fd2c1ad81a43da14ea4ac1067f0d8c1e01e47b028cef0eec1ed3ac1f01f81f407e20e00a4074ac19f53e80f3060078882c53b019ef67a06dcdf984b41d2f00874350578c01d0c08106894e3e4562401dbb0718c1c2b7b4d95432907fb54864133b0d0acdc13c13b9612a1634b84b44ae5aeea9fd5b04501ef1b1274a4513b8db8032a54c1403b21ce015a6fd54329072a7f56c1ec9fd5b07aff2a281b7ec96a043fadce01016d41cfc067981cfe00765300419ef06f94192d7f53a15b2073ac6e81aff014cc19ac073b81afa101aee072f9af401d5098106bd61d6a52c101eb82b01cf7319b019a9073ad9965ed4b041cf8067a81c2806780ecc2f81b3e7b1303e01def073b87075c0c941838111d454bf06d3c03b2a1013660ec863804183e01ea81b1eb81d7b3320f53f70cd9018612d280da83b2dce014bb012d843a161901e9c295ed41a41cf01599419a2073912073c819e4066e8eb42e01b387ab075e0cbc6073a01cec00cba9105fa51c872ff0c198dfee3fb1a815950061c182f2007a37a7075d03ae1ce013a80739c1ced06fe41bf7063f5f95ecd68941cbdcdc5690bfcb072ecc06bbce1aa07094e9801d4c081865a94b05488e06cdc182d (cond (Nat.blt j 20) 0x418af077b42dc1d7b068dc9801b01ba5fd64219045fec974907b27f5ac15ada5c964a041b8052b0ec9758041a14d149000f3060f44bc183106e47452d7ce981e3c067f01d6a4a70619110640085423041caf060a01d7b066f41d3306cfcca41de50778d3f0cb41d714bc4296ecb3c742a042e96df25fb52c10d28139018635a60a754280418418b4431003b84a91bd4a019b9074bc1dbf4f84256e20f06e80b706ced606092ebfa6281514ccdeb217b52c100c873204389292cf214a810fec738041b2a06dd31fa59281fe962190430a87538055f9fb89a40077f1c9766148641074bc00e30ff06085e4644fd3cdd819ec074e97bc021d0c01066b41d2306cbc1828076cd3b13f9fe0bf41d61075b40150c94122800854310553614e81fed543904190df0036615c156574cec1c682ff7f50eba738051b02e9d0e014f110fcaebfb2281b3c862a04c8000b60600eca738069f25528101fcd04364ef06681fac1d6072f066d0bdc21fc4b737353d01fc82d0f4357ea4ee074fdcb819b30a86538041da6365079ec1d3c065f81cf406c80ba8294c420143a862a041da24bb060881b81d32067b81d300770a854380765d4ca4120452d565fd6531905fa93b93912f83fae8e0101399fc93a02a83b294e010eba538042e950e014bf47e7e501fc83901973073a51c8efd9f02a93b16fa1725d281 0x107aebf65086416c03b21d01072f9db2a528116836a17252c1a86c94b04dd12a01b75075d41d21061a1daea0a8106e980077ac1b01aad5a00eba87805eb5ea41baa505075881d34073b81cec0054211041e7d06ee41bbf47346b0ca9548051fbaebf66c11601418bf691cdc06eb41ba159f0ed005845801de60677a506e981f29077a81aa857b4e406ae90e83b6a1e017ac06f841844f55d01deb392836a188641281aba072b84f43b2a1e01063aea3259681289941be8132985421906a325928167f0ba8408049c02dd50e01008420106df259681070c03b5401c076ec1ced3ed00965450418e006f81ce190a81005bc1db8641a7a77706de3b3f6628107b81df8036508410fa06ed15ac192406cfa197b52c10648402ea1981073a003b21981b7ec86a04f8c3b194e0108012b076c11069c94fd5941db265ca94a043a418f31280ba8618043b2a1a010086211041b66cafd98a058eea0a8173ba82a043b2d8e010ae063abaff29a810eb653804006da4032588c100c964704019084c100c6424040060e41da407b8c1d91f0cd8186c060c54dd4d419e6061841d3c06da0cc81a819ceb81e64068901d724af641cbc06c063c0a069069d890f9065090f568c18e006e34186e4b9060154c40060e01d51ec18300768d4d019e5074ec1b67331061814d880f807060198eb41a23075c57d01cb7)) (cond (Nat.blt j 22) 0x4ae4021484411a506fbc1e02b41e85980078d02d41af65e9078e81f6f077e81df8069f82e14420106d84ad868c1d90c5d6ea0a81062bc1bec0018bc26b42f006ac2c41e30074c01a644c1d2e193981af21a85e57ef078d032b3127081df4069e81a7c22c06e1a906fc01aa6062e41d62006a81e2f0b006bc579069c026150c12b10ed9548041d2d069850074ac34e37f07ec181c230065213046941bf006a06b0069818f207adcb077fc1ab7078841e2b0ac06bb468d781fb81e314e506b841ebf0759c498913f068fce14026190c10ba8648041921261067077c468bf65486410018ee1a2078b41e270a806ba56f07077ec1ab3077f41abd0758c5fd3841ebb122141a3b294901b2313b078ac1aff074ec18fd077e5fa81b2506ab499460711a006ac418b406507606fd6a32552810eb7438049f1d2ea0a81062841bbe001e230a47e6078a41d234a506c841bf307643080418af0018e807884289fa01ae17e4078941bff0094213041bb2241eaada87329061cea4ac16b700ba923041bb306ec41cfd073a579bb3f6a281070881eb006bc83b21d2010ec87580401d9088142b1241331230758c1dbf4a306fa50bc0077e01e5efc1bf40094215041bf506ae56b01ab7077ec1f3a4f506bad1acd076cc1db123707607c981f240076424041a320096412042e190601006542105d6150a81 (cond (Nat.blt j 23) 0x58896523060c81e7757106d9d1070dc6b7c964a042dd0c201076ac1e6b5230ad48c402b84d01b31341f7a060d0036548410768801950c01063f05ac1c65431525007a43bc1fb1079b81b305fd453f81b2a0b73108047738641a042d0182b079c18855a81b60281c304fd079c81b6a2aa0864308041c71065841cff079854841af906bf42d504201081d7c071801bb8063dc1da6007901e690ea06cad7e0c4f9079b41b3f0065431042b42ac01e11e21fe079841e670e806ca57d8a4f90a3232bb66281153d81e6a5fb56406ce840a312906c983fb21e01060901f6e060b02c36a1906412741a846c001dff07dc01aa306ac41d773ef063b001bd0798838c1b245f1153c97dc1e664fdb7ca86a041b39075d40063e41e600e106c897d54d01e6453e06cd0ce01e6653d06cf04843074d018237ff53a56706a881ae263706ac01dfc078c81e26070901c2ea7c964a055e04941c65070d53a429c1da90659419a30ac560001e3e0bf06c817cc1afe079801e64781f7d078c81e2e06ba81d9042014c506cec1ae30a70ec8708043b219601062c81b2506e8c02190c012782b162306ae81bf01b3741e001b41b3078e42e81afb5ee3d3d19078a41e2f5e87f8078fc1f7c075cc1d39074dc1a6d714d94dc1d41b3506bac9bca009654004025951c11c1bf706fec1d06c01d41ab72ae101d82ea14601 0x107d8c1e27077ac1f6f00da65707694c8641864a53b043b21920107cd41aab065c81fb9572078bcd0729c1fe207da5a077a41ab37b00096435056b3f54c86410739c01d8c80157f87a653a053ec19a1072845072dc1ea3061c8b883ae1d2010b667d87c953a053e86c56d46cc6c83fadd2011b30019665ad4eb0eb6428041aa46754f71ae1e71260feb87804007cd81f220658d307eb959c1df8076f0d3f2381f7807cf8f401e240053211041c7b07ed81e6507eac807dcc1f71073ecb00da6470479d6f52d8f2b1da4321904f4bd72c065c418c1db7521072edc893bc1d69670432510b07b2bd52c14e4074ce1b290e81062e43b218a0100193b2c1df0076d01f361c1fa653f07689cf41ba2065b12c21d6a46c14eb437510a055b41d30063b4007cac1938207e81fa353c077b41db1009865704f99d5214ec107dac1f31d9532190402550d41076bc1f7d07d8c1ced1ba5b04a9d94321904a8fd50c86414af7206b60658d8a038d3cd4a5bd199001f307eec1e7c079e03e41b3a6276d4a01b343018bf081ec1aac070b81d6466306db81dac007c87c48b81e770f806ce5899a52706cdd3529060d81fa21ef62c079c41e7b079f55d15d42cc1b7306dad5070ec7d0a19cd87141b6d075e42f02ea6150ca415f30648cbe723b59681da852190449801ed1ee22a079e41e730f406cd58a15c01b6f))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x107b07f941e2b07fe48d98b1494010c84c1984321904bf81f41cf7073eddf1cc9aa97c51b4db01d2777413326e5a57760b500b74340402dd0901342dcc820107a994c01b419e807689ca194681001f3007df019a92a70792c1ff45ad078f81e2207343807407ef81e6a068073881ffd07ab01fa600dc65707714c864107e981f7e066e01cbe066f819ba078b97ac2ea1c2010639018ae07afc1cf35ed1802a1908152a00a864005ad01bf7064fbfb544241535128577769a64c53b04bc97f8007dd019a126207107fa819b2077e01cfc53007de019b40c4901fec5a5078d81dfa06b43006c07ed81e62060072e81ff507a901f7c06d060ad7f4bc418ea1b552c1075d55cc18fc001f3e07dc89f41bc197f07fa968c1e34077e01a50b81a81fb407df0f401e60781cb807fcc1f7a06b077e81f700668dd0e54491f4101fb07e14ffb590e415bd4c1cf96a8516c94bc1cb55306ae6b0523073ac1eb706298bd83b2dd2012f767766d1e1008f8197c06c27a078c41df507ddc1a01e3d6c1cb907de41fe75a0077e41de307785df81be3066b59a13c418d4b418b85b0064c1ccaa46c1fed6519041d7106fe729fb5ac15262394313e8b4ca73a040065dc19c197b078b01df007dc818c6076f81dbc779066a0e954a02e10c2015aa327064a8032a10810eca848041bf30fec848048cc007cc41881972 (cond (Nat.blt j 26) 0x100fd95507b1bf56c1178b8ec64a042cc02b706884bcc1e3c6e16a15ec0eb7bd67ffed54290400e30c19cec01a41dea0b5001fe52b40e2067f819f2078e5af81a23079cc4c0283d5f607acc2c41d2b0a1981ef507a9c1e6b07fb42f81e6f067b04c4889bb81d21071dc19a63af626060c98c4367e4615e967c0e80b7432804187949aa999019a31fa07c913e970019f007f8c3801ea512e12f6ec220071d419a4624060c02941e6d067a98b41e690ba07b8f66144241079c0eb01a2c0eb86480428395f207abc2b41d270a1881ef1073f41a2f078cc1fe90ba2ae17fb259641c96fd5b05b91af83fae9e01001fbd128129067f43b2592017e32332e13293254e81303b290a0174a862a050aa1468107bf8006790a98b882d01981e79078f41fbf0b00b10a0bd7a01ea50a3073f4283807b9c1e61066f9c1645ad6b0501d7d06ca41826072ec1e01b2507900d5323041d3efed3219041e17fca074bc1efb07bd401d0c981061a5d2a54e816246330eba7480419b76bb6b74f4073b8422927fa7c953a043b29d201010ac796d3218a81c86ed3b04027b64a953a0418625a16a46330086422057f819af472476628135368baec96a05ca10c68106007ac1ecc7fd6b2ebfb1a81b7c642a07193b4ec1009c81fa4273066c42841e66078a81fac07d07e255e99f44c4026191c1484cc1ffb5b407a43f 0x570ba651807fb2552410a800282f12c581ebf07bc41eb51264eb06bcc021950c173706ae94a4007acd407af41ae70cbe82005068c5cd49a41cbe004a01eb1481ebb073b41eed0a0cc49050a2841ead7680ca9438041db25b05e6066d4c9504281078bc0125068d41eae14f07ae01cea07ba82830121009543004287f638078f41ca7141a770ca990c0c9d50681667002825068c8488cc01ee707aac282d0fe0096513041e3a072902ea54e010fa4bf4fe065c0a07acc1ce506af4025950c106b801ef00ee075b06b46d06c01ca406ab83b0021944c1328541a04215042015e6663fed410906e3b25a81a8c953a07257b52c1003dc1ebc07a8028220f3302a41901ea8079b16067fd9a99ac1da00a0c818af553081e9b84f90f941ca67bd2e71ac001ff90f6063281822781e7f07aecb07a9c2a15067f99a41d7f0a0843c99a818ae51206607cfc28310f04b54f4079b41a37079ac1ef53e14bf3b74e13eafec951904187d141dfc07290014c40412e40b83108046a01cbc071e18e8ca1442810019f96650a0b0f941ef4428651a07f6544241a86c95b04af868c00ed067f41e7607ac80150c9c1641e7d07e2c19f463f075d41ff70e866006290a201eab701f350759c28270a0dc5e81e63068b41e3f401c7f00c9653040325954100eca97041eec3b617e077b18b8ef58c12d018333aa0ae4b2)) (cond (Nat.blt j 28) 0x4014c4081068c90cb4c6c1fd4321907650c8241fed310904192a63b06465a943a05a0f076571ac01f740e45370d9c06339a8c943a047f40153b7c943a07197b4ec1ec9fd4b043840069fc58c1f2807bb0286e13f06d07bd80150c88106441bf8f2a2069a820d31daa418b806a63e06b001a7116107c981eea0a1b04f41ac1ef406307cc84c01dae398ade841aec06206ad0a841a690749828bc6756a56b47cb8c0069f0db85801f3f07ba41e6706d066c0e0a1b41a81ef3181f3112f076b4d62a77466706af5bf01d251fe06207c94286b13c077a43069b7c953a043945a9a16b079a8013e36c301ee70a1ac1a01ef1101f2f12d076acb6287726650748c1f2317fb50c641063062d580e3004f01a6c36a281ee50a1a41981eeffed6549041f2c12a076a0862576f66275dec1ae63be07c80c950c6810043211042864135067f59f57e8032a1c810ca8728045a82f803b2194107d86df194a81063fcbd4bc00134326081ebd781ee7581ef90a0fc4c01ebf06bec973a63b77616b06afcb95506a9c01330698c1ebc741ee606bc028ae66707c904881d7c0a2dc1f6607be0283e12f281f360cc8ddcc32a54e015bb078dc1af906bd419be1f3127001a611312019f567507ae9b07b91306bc81ef60a0f04b41f22120075f81e6a06af17c879863b4271328651a04032a19c1068dd9d81aea1bd (cond (Nat.blt j 29) 0x10a2f7fb594e4107a801afa06fa028a87e3077919cc1fb4076f037781776ac069c4d841ff237f52e33b0668ed3194a810fd06a001f74081d7207db828b86ac63a07fd9ab8006af06b01a706f00a4e5707dcc1f7b070cc186c28c092e0cb86a9aa803b906906aec1f7207eb8293f079f01f7a1d9d428a406d903ad94a016a27ea06ec4192871d0a4f028ed06bf41bed06c8c2ea54a01529431a05c83f50c424106b06efb2a7f52c1676277338173001ab506337707dd031428a60a4c9007ea02939079d0292907ee01f6c06ef97601f6e06f981965865a93b041b673357aa06f9c1eb57e6068f9aac5e4994006aadebc2a19460106da4006ac4dc9f3af23407e900150408107dbc292d2c2934079bc292407ecc1f67079c430a38c1af307aa41af907cdc1a306f8067c9a8c1bb70a6da8654905a8d9a48d1efd9bc006ab8dbdc56d23107d941f6d060f81c250065410041fa00a4c41e6e0a4a88079b01bb63d007d98d0a94328042150ca0167966a06cc8506bf01b2c7275e66b907e99ca19068106fc76a190e4123d1b06f126606ec2dff29a8101506a9cda41ab50a4902e1d460106cb5df01f790a4a81e6507cf41baf0a4a032dd4a0167c75ba84a05d6ea52812fe36322806c881bba6b3528431a04037f3c5c4d8c7fdbc95801f3807dd02925079894c9946c13b5063b81bad06ea40194c541 0x1063076cc1faf0a3e40194c5c10063215041be1760748632a0428346ec6e427c1b80f25ba17207fd85c019bbb7c954a044e7257b4ec100ee4298ee9127b07ebc1feb0a5f01eb907ec41fb3070a4d7f47ee11d801bff00ca7650426ee7651fe1f90028e93b83b706bd82901e01fe90790a5cc1c4297a07ad4296a07fe41c277f23c9e4b6e906a801ef507eb41eb700ba86405cf41bfc2af2b17eb0086533041c23219076a41fa506ff46f81fad2a53b42aa2790eca62806a1724ec12af077cd8aa146814bb0085103049dc1eb70a0a58aea06812330ecb628046a01bf32af54006bb4eb8ebc1ec627007e91207688296a06807f80297107ab0296107fc01bf606f07007e99ff5fadffd1b41bfeda86539041bfb7e26bf6e3069d89f41eed00ec86405972a4e810ec654804006ba01d8ea81f7f341d7d0a59418c1fbb0a5b01ea70a4f01feb06fc41a81ac1fa10a2e427f87fa46806fe5506fddef81ee96bf069c89e46b403e507506b9c1aeb07df8c075f028e4241fba0a5ac1ea806fc066a17eb201bee87a652a061e99528153977e07ef01a7782a651a041ff70eca828054e0e8d4c8006b881c0f801ae60a2cc293f741fb50a5981ea10a4d81fe50640653c1bf1075e41b7b069b01f691a7068a0cdc1a72a7b4ec1001aee06b80ef86c01b81f776a806edc293d6c1fb30a5901e7f0a4d01fe3))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x48b9e0ec070cc29372785819662c03b261010ec95480403254d41078881eae069b41a6f0a1a02874079c06070c803b2a5416b72bf1099c3f01db70d490ae0187e67a07e8c2e99520107198690006cc0183463c062899e000e5071a01901833070c94840581fbb07dec18660096521041ea26ef6ab06aec507cd0006d883894224064f01c2930292d26e20607df52d01c3d078841c650718c1841aba060c0b953f879c3b215201070b8485ca93a041f3307a9d094c42810699da9c00709cfc1ab4ad4006cf41c241870b95408042927268072941afc07cfc44f8060a81cf9061e0286766e00fbc7f41b3b0708852681f9005432104e064a97942925266072bc1bf106da4183c0a0b41c236a92424f606c901828167061d8286566c00fb41b39070802e550e01072841c216a72650b954280442ae3e90a3881e30fd95319044068b0186a0a1842e14c601660066941de400186a2acfd6542904bc400b21f407db58a01c2d077c402594d4106becf8c1e7e4ed2a8241bfe070e8283c428531a056f401f13ff0af06c84507fd01fb81829a50a3f828fc070a81c2e6e907b8818c1981db607ec9a541bf829aede881be6060941af976527f1c283a6f2428631a05ba56eca846f43dc36f73e0fec953904a90984006bf82b0ff07b81fb5070ac1ff10a6881ebf1dae01c275ddfc1af627c6e6481bf5 (cond (Nat.blt j 32) 0x41d6d075ac1ae406ad002d4c901068d41a3f062b42a210a7bc1f2c7b300d932107f64c86417351ee071daa1bb4ec13330fea878051b403faa5417a47a32affe93219041ca81f2b5c862a050f41b780b75408041cfa066bc1da200b54340429b70a396d72a1281275842a91b05d610ca81b5c842a07213a4ec1001ba21302720a007bf41caf20c06ffc50719c5e5d618ca810eb85280428ad0086522041ebc001b7e12c06ea89b8188aac1f01ef9072acc0ec63280403218dc107bcc02e1d4817350eb8658041eb70a29c1aac75b832a041eecb8ec93a040125072904071c002150d010eb8548041cec16c4f5001ba007406dd099048982a10a4ec1def0728403b259010a5b87067841db0008532405de4824287d4b32c28ab07abc18a222f7630b90ec65280580a0881ce42f60e70ac0f60f7071e03e4cc82f0026007006dc002a1950106e881b73062a41d2206fb81c6a062cdd8cbb48ec036550c100d9545042878008532005dcdd214ca810853208041de700d654705e812a828a273a07fe8712e3b256810ec952804890a9cba0292a07de9ebc1ea4008d819ac06f942072f42f03ac3b03cc3bc0073e02870062a41fee2ebfd6521904cc0023306d8c18c19a90a3d01c3a065072c81e780b90ab7fd0e8a8c643a0403f65141ec6fd4b04b847f44dee3b19681077881e7a07fa0006db01b6a 0x10a1e82a26060c829f007cc1788fd85d818332f907bb8407199fe41aa707cd8b95ed828e80084322054a0c4281060b01eae002a230086545040219090100864340480864328041c80218c8010863208041e7b17407cac18250ec965804186d176060effb25064101fed6d41bef060b82a261c29e4069bd6dd6c96cc28f8528641a04547407f941e77009843106a3258e815a67ff079bcca10428100ad81bea060a829f10a19c19ec7b423906281690197c005ccad429be062a99d0192f064a418e16b3005c8ad029bd0c207cfc1a6866f062a59cc192e064a018e06b20029b608286c49bd9da59b81caa07399f9418bf0029b52b2401efb7f00a2f5fbc196407fd41e2907fcc286b445f0c36706da830a8801f3d7683496664a2fd931090400a6ccac05b819620ca8738041f38341ef87ed0a2e85e41b373890ca8748044e81ff1078942827069901a621fe66900b75340428f6670233864a91b059d9d841fa907ca419e22b23661ec65432090400a6b51ec2e91f12e0193c1732bd07fb418a662907bcdfa028b517406d881b320a8d00364c441006521104cec70ca865804cedf901bfa077f828200a18218ea46c15ab63a13d1fd1fc0a3a5bbc2dd50a0100542020419ba07ddc29e352977312c5a60029a64754b12a3064d41fe6061fc1dfa07f881fe407ff0026194c16620a2fc28b9579)) (cond (Nat.blt j 34) 0x10065323042a6f32e0a90a9c4036191c12b0061e9be8187b38036108c138035909c107d91485608183233f060c01f6c00cb02a2f13c076b4294ab4b301f670718018a007edc29af088062a8187d0789418bc07ae4297507de41fa907dfc18a42a63b7168001c3b13b061d8287600a7647042e9d02010ba7428049f03b2992010075402044f018b607acc1cfb07f94fa83f803251e3135070e418790a8b802594c4107ebc3dc2062e81eb95fe0e5002a263231e113307c2a4009842304025909c107ce01c35061d4fb8f8860a5b0296a74a632a044d81b64073bc1cf707e8c18323ea865c93b041da807db8fac287a0f707cc0f941d3637364ba82a04ba03b2d92013ee07aa05d000a7dc1f7907dcc9d80321914133800d8655041da30f40a2ef61508641001c284ea0618c18646e3063a527f60b54328042964072b86901caa07db8ca4f903add4a0100b7522041873ebfca7a043fad4a013b4b5ec84a040070853fcbc41c2d1211af741c256e006ce402550d010a8bc1f7b0618c1f79061c41864060ec80a4b490b5060c01837079d41cfb00ca853041c7e0658c1a651f2060982d80321950117416000d432304689ffc2b868c6fdfc88f018a9061ac1e7ac96ed3b04032e9c01065e41ee807ce1ca14c6810618828f56b81a400ba57801d41aa72e7001bf84ba1a62e8500150c9810a4d01f64 (cond (Nat.blt j 35) 0x440a6841c72073c418f60778c18f5072fdeb02aa5076d41a36063c0aa9190dc119818724a30f7c84ed3b04053a071e15d82a2b065903f83b2dd6017f7071bc1973073b818f30778018f2075a0292a7ab7ac7f9071c41f3a0a6d06063819dc196f064c01db2068cca9d90b4c6c136c1fd07b001c75365065c41e307f5071e402a1d481073ac1d65071b02a250aa8c70a5ec24fe36207fbc18f07f6076f429b1063bc1fe1014d41c73363065bc1e200a5d81fa2071ec1cea0a898193f072d81c6b1c7a018f7064981f24071b5ae418b00eba7580418e606298196a06af8183e1f708186a47b0e97e1014c47f83b29d601a7c943a040065a81ce50719836e70096433041efe063c4033c071c13d81fe7081fa5062c41c64065a1e841d3d07cbc187700cec1c6b1f916b5690b407df13d41fe6321061fd80a9e8ce41c6f064b08008743605d210ca8177b0747220a6881cae06280f9c1a4032a0cc13680085433051a803214d01076ac1f3d6fc130069084310804197d0678c89c1ba907e881dbc07b887b018ad0a3d8ac0183616d0698c00a8bccd07c81c64562164064953b81fbf142a733320ad0a9d46fed8439041d7a0c1c3b064fc1937778072e81f7207ba01d66074a018bf06391bb81da8076b01fa0062f8fbc1fb02e70a5f1d2e18a81002a340a8b0584cc47bc1c6153f523064893ac1fbc 0x54aa10681062988fc1939068d91982e94ca01062c15e49983b294a01a5c943a040066c81d2d072b81ce9073ec19327e8077fc1deb00b854004300a875005fc02aad06288193a009841cab066bc1d2a064bc1dfc064b82820081d1c065d81db600e881caa066b81d29064b81dfb064b41fff073ddf90282d1418ee00ba75404700ba542041b326f7282abb077ac9527431a04057037e072b828290729819aa07494192a077dc192907fed0072d81eff0a98c2a61065e819ac073d41ca8065a43077a419670659824c1aa82d69818a6315b8ba0056f37d072b419a90a9881cf4065a01de806598196507bf81ca742a761a0428270748c1928077d41cb40a8fc1978066a81a3e069a969018a4355b0a2e600ded6a419a70a6e01e665028260a6d01e3a0054213056ac1b2c6f10a6c402d50901072841d20064941df2064901cee7bb063f430aad01de4069950d98431905895322f015a4ddc1ca70a08819a3073f81923077c01caf07be02a3c0a8e81973066941c7f072b57fc196000a87420402e9d181064f55f46b5c964a0693258e81061ed58cb9caf69f258e8142a861a0418be0a1c1cb80562370071e02a190201063e8197b0729c2a32065ac197d101a3d061dd4fffb25864146a06fcbf58c86412b706acc057a56c466066891a2d725d281061cc0071e94f02a2d0659819760a69c1e35120)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x42aa3073e819f6075c42aaf073c81d2d074fda250067c8197000d985304197224036e15c1241aaa1b6d508241065f8197d101973060a4197c063941e60078b01d70060cc19720eb8428043fae96010a44bf0679c1d3c067dc19b006bb41e30066b419ae007d01d203e45019ec074e419f00c196a10506a981daf1819691c806ce01cec07de41975075ac2a7f279066b82975065e019a70a0075841cee0a8845ecca82831067984a13007cc1cff2a13e34c19eb074e019ef0ec984804196800a8422043ae90a0106a881dab0ec983804196400a8322043ae8ca0106cc41e6a0a7981fec00b84200419630ec9858046bc1ce307dc0196c7ef075881cfe00b54260402e9518100ba5410429ef076ec1a280a09539f594c82410609c3ec3b214a017fc065b43ad50a0107eb81dbe065ac03ae15014f5065a42d50c60122d065f42964065db25bf52c1072f019b42f8001ce13b1066f41d3807cc81cb90739c1cf410193d301e2a0bb064f0282e0c1b8186106a7380a0f8283c065a152a18e816ac5e1068c801bf066ec1f64073c82ab81a8065941966016806f81cbe26c3ae072d819ba07d8c193f7e2073981d3507cbc2a71066a819bc073c41d230a9a5c9818330aba41a7a069a819783ac0a4fc196206a0a1a41f6f0a7ac197f006540305dc0fa01ffa0aad81d641357f3d9841090661750ec1 (cond (Nat.blt j 38) 0x1068ed00a0d82062cc1aad073edddc0074c90898c17d01a2e0ab9419fe11e8590a9941d2a07afc2a350a1842a6b36d1819a553b06f997d81a3a3c28350a8b41bf63710a0f41efd6aa3b6075942abd16e530061a2df214a81c85ed3b04022f3ff3960aed41d27068ac1ebc0a8c8283e0a9b0183b101fb4060cc1fa0074d7fb258e414fa0a7844201a6e069e01d94ac1933008b4ff4c502bb3074941a2907ae82a300a0f02a6a060e42950420107ec41830077f41f7d074c81d26283061813e06fd65419041cc1a75064c14a005ec3fa628068981dfb07490183e44df02a3d00b4324042abc067d5de0506cf7fb58ca4100fdc6073fc1a2307ad02a2a0a0d8e0a9901833074bc1a255e74f30eca548042a81b380179c1cfd068841eb20a8a02834302a62060c43066e81ea40a88828280a8e02ab8067c5dd14bad321ca81068b002233f36212b10748c19ff07dd01cfd201d38081cfb07ea01827282a6007bf81eb20698c1a7f0a8b019e82650a3c019e6068a41e26069ec19e4240222074b8fc8ac01d22067f890a8ec1eed3ba0a8dc1ee5073e81eaf0a894283133d07e9c18260a8fc1efd060b81f73074d41dbd518067e84d81977d985429043ae952013620feba480419760a85408041ead068f81d33073e019f0fd65409042a265c19e00a761080419fe077fc28e94eb066f5d4a586c1001d26 0x101ba0f8006e7370001df4069d006a856a002c01a3701a9da900077901965001de30eb87580400ab0689800aa0678806a10ed9848040076f419aa001dbc4740029419ff002913e400a37a300285fe00076dc19370028019f9001fc18a3001db4066e0007d771001db20649c0076c43ae1ca01001e4186e001e019be001dad069b800760619c0074174001daa0698c0073067800076a019bc001da7322001da60b8731804006e3ff001da3060900076c17f400768403ae1d01001a54cc006700ba756040075f0197f001d7b221002b6d464002b6c1e80018802ea118101f00ba742040075d1e880075cdbac00ad94f8c00ad912bc00ad94025d91c1002b6300976370402fa26a00be4193300be04dc02f727600bd802194c4100bd049c02650096515040263333009886ac0431009321504042f009321304042d007321104042b0063213040082974002074e01973017e48dc1d370aba82ae2074bc1a330688c1fbc060ede0a9d02a7007cc81f226af3bb1538c2173078e9f8805f8236074d90981d2e068c81fbb060e9d0a9cc1f31101ab23a80a9a4e07b8c2a390a1941862074f81e2707e9c2ae9068881a34074f14cc18b6064ec18b807e0a2c697258e81b4c963a04f7a35f4017d58c41d33074ac1a2f07b802a360a189a0a9b0db82a70060fc2a660ab9819ff1c19a615e894f01be75f7)) (cond (Nat.blt j 40) 0x1076d42b7e0096211044bc214c42010a9f04bc1e01dc2c741326b377a07fc002550c41081e7c22d0be3756200e6001ba77375fc201a3d0bc07cd9be41abf074002942cb407dc440aafc2aa706fe1518c82810bb5fa735fd93209042931076a019ad0aeb4007db8612a0b1b81c41fea0aaf8507dd81f746245e057f361078c40321d5810c1ba475ca93a053d41f43f01da53340aea81a6200296d7303615f5069841a3f0aea4007da02956901d41b402a150c12fa07da41835068a42b7b0a9c429ab85a631a041f2c06ad41a8372d6281686ef00ca535041a260a9a5a001b7b068941b1b5fc0a9b0ce4ce80134230004cc9a4013227e01ca41b3301ca01b3c01c9d59c072675ed94a04012c76ba84a04012a3bd004a596ea128100facfa403ea072a803e937200fa0e9c03e73e100f981ce8004855b40336075e80335865a91b040333865a31b040331076dc0330659431a0404fe068cc04fd061d404fc061c804fb3b9062f803b80639000f1079f00078d81eeb003bc1ef2001e3407bec03b372336700ec81f2b00ec41f2c00ec01f2f00ebc1f3000eb81f3100eb4283c00bf828a301beffb58c64100ea428e801be0eb806f76bd013a1bd90dc04e726901398296901394296a01390197d0138c296c01388296d0138418a000df93801ab5012fcdd004be4bc012f41aa7012f018a300bac29e2 (cond (Nat.blt j 41) 0x42cbb0ba081e41be207ebc1a6406c9c29a10038c1a780f306ad01fba064e830b3d02b6e0aca049ca06fbc1e611230a5d21d6a4ec1001ab206acc3841a32069d85c03a82802832669071accd0150c42010a6c438430f40fa07ef41d680ed06cd82c81f2b06ca02b650760a7dccd02be7da8431904cd4007af01b250829ab069e01d6406fa819ae001cb70076434041b320076322043a04b818b1003a82e81a6f06aac1fb1064c41aac16a0b62be0a2bc28a93a40054313042cea0abf802dd51810b4e83f01be40c1e3e07ea429af081aa1002afc0b2b82b4406aa01f7a0b3a03e85983802dc3ac3dc53a1060b81a6c06be81fec07fa81fb00b74208041afe3b606cda86319056d8006906ec82c4182e0039858c1e0394ed45882ab0242af80bc0b2a04d01aa4081a7e0af98287807784ecc2e41f7212f060b4dd41d02a96d01aee069001aa300fecb4042af65e53b2069d21f2552810f22159028f15ada85ed3b05d218c681b7ea86a041cd3b832195201002f84e82d02ca20a107013b0ab0a70b2804f8d33b748531a041a2a0bc0aef42dd0420106e9ceac1a74069e8ea800b80a406aa449c2a061c812013a7e306ec9500875430402a1d4411350af13607f07e7600c1f7387a531a043958916330362002d02801aa51230a4008531404021d44c10075102043e44cdef01bab32a0ae9829b8137 0x460a3b02c2e3f2166072842cee00d6545059f82867070806b028730afc41dc29ed0ff381ae70b2fc1fb9702d42ec4a0f129126370758631a042bfc065b02a2c07dc01abd06ab210ea4ac11211201220a65c1b3b16012906ab9ca18c6810b50afa01b35066ad1dc01a206ff01fe33ca06b8c2cbb07ed41fb1064ec2dc4906842aef0fb1220b48c2bb70adf44d8336c0600afe458c4c02a29063b1da02bff0b042f00e241ae2064e82d848c6802aee0fa1211a107ef019e106ff41fe2201a710c2d220aed82b7c13500541010428a5782bf716112e0a89c18ea7660aff42b90b4017e0f8181a6f30706b801fba066fc1bfb17c0b1f83d81ae10ae0b4121204882cf00a18028e4677071e42c261780a8d81b3f13e0c1aa80a782a10c4241432444e848c4a029eb0a28c2802be30afd41b35066982a2506aa11c82c01b30001f340b1f01aa40864318041f6d13a12306e95d882bed535b5c642a0401c206aec5e43cc1fb5066e81bf60e712507cec2a42bc3f0307ea41fab061901b310a2fd9c81c7406a902c21062e42a3106a8c1a6906cb8282d002a02b83ec03b50d411770f10b2fc2f81bbc07d07c06f995071a01fb307ce43942b290ac841a680a2f41c72066e048c1a7c0afff2dfb5ac13340a7f82a2e06cdc2bee06998287c75b842a042829120060c41b2a281bb042aea9fd4b0401730ed))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x10eb1251280ef0097433043d81db3064841abf17446f066c01f6800ca943051b12c42a393a34fb174002a600b5ec5dc6e46e0ae002610cc10ab0ba001abc07af41daf0a6e0ad8199a9800b5e05d02bab0fe081be81b60b3ec1c30070c81aba5a41210e91200f01ae1ab6b14363e33b00e612c0ac841e340b0e41af10aec428776b90670a7cc0062741af654e1a1082a3c0aea81ab906d9c3bc3f02b2006d803982ed89801c6cc4b4d06a902d6012c1a050185c06bd41af60e91361340b0ac2c250a2cc01d4c9810a2d81e2f065e81dab6201295640623741370828a407db82c206a11646241ad0b90b4b01b6b06cf81abc0a5d01b671660a0f028f606d902c3a0a9b000df142c29078b86f0024c40c10ab8028b45fe0fd0b088dad1641af30e61331b012a0ad9819f10a1c828f6072ac3d4dd02c3832306da4a8c2dcde0dd4dd800dd601af106bc84c03f01c2c0b3fc2ba5065dc2a37079f82c210abecdaad72a4e810076d606bbc1af00bd0e31305c4c46b449c2d21138139061e01ab207bf028f36a6072a02a3506d942c350affc2a65270069f45070aad72a5281067b42a3c0768ed7250a81c94ed3b04006ad10d1e864a93b04055006ba41aea0b70bd12a4469c2af51210b3841c2207eec70a3b5a801ca20b0bc2a3f085984c84bc1afd07bd9db82bf906cfce06ac9585c001fb61a6502af4 (cond (Nat.blt j 44) 0x1442c6f064a45801901c2a1f71710a3f4f8828fb079d01df036a6f30a09dabc5b85d428771e40a71eb060e8e0af940150c90106cbc2c7e0aab81ba80c18216e66fe0a0a028781868848848c2a360a8c85847571b7fca4a04a0addc006113d382c6c0a3e9bc028f86b70add01e7116b161064981c271f416e1be76ca93a05d6ea4e81068ccb9c1c6f0028211be06e8de13a6ed07091be428230a1cc5f46c43f43f84f02aa30ecb6580450add018aa1bb0a29930b64318043fad9601b6ec84a0400f66ed06ecc3fadd6010a1d428736f75f20040b1881e671f71615c4cc28f06e60a3b9ab5a887a8590ed41ffa137063f07ac2d300a2b028a60b0802be60ae8018b50ec7548044d0391ba83943add52013fd0fd07bcc2a340141681f01e81e71381300b4b46e42a6f202daa1a61198cf983009854704f1340a0d029aa07ee01aeb06bb02dc2b342c6bc5902ec1aff0af8828a8002a6d09985212e45fc02da81a41366e1141aeb40283163c0079500a0982da71a312d441bf712a1e41311b666942742600a9542045d82b402a14cc10bb005b8e12a0a9a4d7ec0b6906802bb71ea0095211047842d2663c3bf25ac16e050a0f84f9df41af90a2882bbc06bf02f02c621b917084a652a07aff662811265e3b7eca6a040244942a6421f9dab02d2e0097547046f01ffd1bb1351e50a8dd6f05fc2d7e17a 0x173362b01955e45a59707dd018393b81fe1e60accc1d240b5fc7802c390b791fdc2cb314fc80150818106afdcc76a15024106dec7dc197e081a28065e8f90286b06191ca40502a600ae9818633af7280a8f0069544d0b2ec8f41d2006ea41cfe2ea1e20b5ec2c350b788eb150aa46c172806b841aba1e9073942ba41a51c4b1c991c72bb5968106ddc3c6df29528100958d442c3117700b9654048d08e11c11d40259518107da861e21bc0b69c51e4101b730c1cfa72867206e8cee614ea46c10a1812842cb40ec06ad11ac2b7e00d0aa942a3b079f81ab30b2cc030a442da40098541047811b90eceb07b82aa3079f003c4073e41df11e106be40204c001c1fb80060a0b401428ee0040a6e40206c80202ba10070ae880182bb70050afd80102d6d0030b5b80087c800b5c07fc59030097543050fc6c940160b1c85941a41c2f1fc176678187b46c469c694bc42d7e07dac29620b2902ab4141a3d071e418277fc06ba8349f0828b00a2981aec7e90051a607da86907b0245ec45901a01c2e2f01fb175101a3c071e01fb70b584fe84ac1be20b01784b1007e85d140b1c041a507da419c58c1c2d1eb2ef0c1a3b071dc18257fa85a632a059d46b82d7b0a4fc2ca10aac41ae707ed42d3f3f81291637b07429ff0a28c1bad06eb82b92b81853c400651610a0d028306f46b1002d3d3f6673164)) (cond (Nat.blt j 46) 0x61d2a4ec123d001c01c42c78082be8141bbd182932362075cc4b04bc2abc001c41bc1f01c0400c9652043fb1960106ee8306c0b3fc1d64236078f019e206fb48e42ce9077901ea40b7c42b2f1eb12c0fe631001b81e41b01bb91fa081d63235078ec2c740aa88f981bec1ea0b3a01ea3001b01c01e01dc1ac2c731fa226220242da11c7ac1ef00b38c19c60a29419b500a86330428a63fc06481276406be7fb298e4106ed4283fb7ca85a041babda8543904007206c1fb0b1b8400c9635047941eec0b39c2a7b22c220749c419b00ee22d0b2d422ad46b4a173f001907c81bb03be079e478800630701f822a2730b1ad20c1baf7643f50698d0c0287d0a095d6190e810a4a01dbd4370aab81be50fe0b2c82bba0eb001b819c1d34402e15020127006ef07d42dae2320b1a02df3382cee73c1c0218c88143422c0b3844061d1ce5ce82a6d22700853130419a90aed82cc1db973b066ac8a10a0c428101d0650b7bc2a6e08631080419a63f0223076d019a40a3c440668806df0670600631ef0b6a07a428740669048428763fd7340aba0186f1b900943230433ee066a00250c4c1220065fc1db10a3b80060068c039d482010c28fc1680f2fd943190400b6f819a10709419a20a3a82c38018647b82c3b0b7981ebc4ae1b20a1bc186872d01a5d67d21e71ed07dd4183a092b4286c3e4366 (cond (Nat.blt j 47) 0x1075b88f04e40582e980bc38a267078b42ca827223526d07ab599c2d600b8809889e48f01ea9067cd8dc9bc02dd5101076f81ea4075b01d6200d6435048d81b65d654319040358c8c12c1924066808b2ebfb1681d95310907153b4ec1427b7c542a042cfa0050a906fd40102a01a6c0030a706fd00088d000ab0aa242bca0b11c9808e83062e9dfd0d828691b30a95328042852a800ac0ab1c98c8988e01e7c0fc0b4948f81e7e6380b4c42e230b6c52d41d3a081e7606ffc7b82aa1077f01aad06ab88b41ab1066cc1e781ef26d0af841ab4006209888948dc1e7b0fb0b4902df026323f26a2270678c19e2069bc19bf0af8030b8982aa0fd941090419e6002c76077ec19e206f8c00ac0a30a00a510307fe01e70075d81f60077d09b49e49847a479c1bfb079c88f018a9062d01ffc0abec2a7d236230854962b041df5066fc2d302a02621e7068e81aac06a801e730aef09a01aaf0032210022b7002a01f81fc2842982ca3441ff4075c81ee22752646a62691850c2aad0afcc18b0527310a0418a40c1ab40ac0aaa8007b0a607a07f0a40cf0780b4ac1d70262079a01ff2067b81bf92650b3e41df00b7f42b3b1380a4bc18ae0628c3b29960106dc0292c001e81ec2901e4d075b89981ebe6a2265873a91b0401d4c4412370740b1f470afb41b611918c2d50820100754310509cc4281 0x1003095075f400c2909f000d807737000207607c980082da40020626c1ae70025c197000207d07bc000854670020710614e600207a07bac008406c8c009b23d0032b70022f4002701e6800e06a074303d1b50bd818ef0b1802af2161b5c963a04acc1aee874a91b04c9d04281002068063e400d500ca852040081b41ebc004281c640060eb4a1caa46c1006308b401caf001c922d0072fb0092a00082a20072b90062b90062ab0052ac0060bc078c00142f81f7b0040e6076c000dc07aa4008283001a0bf389c49d89ac1eb123907abd9ac2d64102b787a0081d7106ad91bd1dc885a842abe0b0997d80642f8388d40327523826a07ab84b82d3723b652d41b041ab40b8b9ed4287a072a02ab673426000b0bb2680b2a41e2e09ec81bf6))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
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
