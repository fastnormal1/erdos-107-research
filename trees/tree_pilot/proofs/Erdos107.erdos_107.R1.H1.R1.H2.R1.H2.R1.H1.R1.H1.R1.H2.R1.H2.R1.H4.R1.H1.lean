import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,true)],[(873,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013b0b821080401390c721080401370b7210804013508721080401330762108040131075210804012f0c4210804012d0b4210804012b0a421080401290842108040127074210804012505421080401230f9053210804012400fedc40400fe00fdcb10400fc00edcb10402403f6e94100700edba50400f900ecba50400f70f400dcba50400f50f200dcba30400f000dcb970400ee00dcb950400ec00dcb850400ea00dcb8304018036a608100400ca982040000003f0402ea6001001a402e61c41002fc0372d9c100380032e98c1002dc03ea5941002d403aa5941002cc036a5941002c4036a58c1002bc032a5941002b4032a58c100500ba8610402002e618410060a700a98610403829402a5d841002780000000f04d00987650402402e5d54100800b8755040187009875504009600220000000af04000007c100987530401002dd95010000000bc1009765404006e00a964704006c00a96430404003658c8100e00d96300403002618cc100a00976330402002594d4100600964370401002590d4100000033c100964300406402a588c10120095324040400254c88100e0095320040300214c80100a00753240402001d4c8810060065320040100150c9810000002fc100543230401002a584c100000027c100a960304010010840810000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x1005c3298c8641005bbf90c8641005b3f50c8641005abe90c8641005a3690c86410059bd90c864100593990c86410058b190c864100582990c8641005bbfb6e8241009808f772e98241008dffaa58241008d7f6a58241008cfb6a58241008e08d772e90241008d88cf72e8c241003a3b594c241008c88bf72e84241008a7ea5842410089f6a58424100896a5904241002fb594c4241002f2994c42410089c3fb72601008943fb722010088c3b726201004ec3faa6201004e43f6a6201004dc3b6a6201004d43f2a6201004cc3b2a6201004c43eea6201004bc3aea6201007cc3fb71e01007c43b721e01007bc3fb71a01007b43fb71601007ac3b719601001e436e596010079c3fb71201003fc2ea612010078c3b71d201001c432595201001bc2e595201003dc2ea60e01005e436e58e01005dc32e58e01004b432e18e01003bc2ea60a01006cc3b71ca010018432594a0101f0b9652804013607654280401690c963280401670b963280400fd0c863280400fb0b863280401760ba53280401740d953280401720c953280401700b9532804016e0d8532804016c0c8532804016a0b853280401680c753280401660b75328040104a000c39802194d41005843dc1d94ca01004fc1d4c8201003a81d8c420100594324842010058c2e484201005843a084201004fc36084201004f432084201 0x7b6e5d64100c9ce8772e5d64100c97b6a5d64100c8caab72a5d64100c8bb6e1d64100c80de772e1d64100bfbb6a1d64100bf0a8b72a1d64100be8bef7261d64100a83fb6e924100dc8dbf72e9924100db772e5924100d9ffaa5924100d97f6a5924100d8fb6a5924100d849cb72a5924100d8f72e5524100d8772dd524100b976e5d524100b8f6a5d524100b8bae1d524100b836e1d524100af8aff661d524100993fb6e8e4100cd8ccf72e98e4100cd0cc772e94e4100cbf72e54e41008eb72a54e41008e372a14e4100783fb594e41006fbf6d94e41006f3b6d94e41006ebfa994e41006e3f6994e41006dbb6994e41006d08ab72994e41006c8bfb2e994e4100bf0be772e90e410089372a50e410088b72950e41009d766150e4100bd0bc772e90a41007fbfb6e864100bc0bb772e9864100baf72e5864100b97faa5864100b8ff6a5864100b87b6a5864100afc7c372a5864100b8772e5464100b88aff72e9064100ae7ea59064100adf6a5906410079b7295064100ae8adf72e8c6410078b72a4c641008d76614c641005a3f994c6410059bf594c64100593b594c6410058be994c64100583a994c641004fb6994c64100a876a5886410068bfb4c864100683facc8641005fbfa8c8641005f3f98c8641005ebf58c8641005e3b58c8641005dbe98c8641005d3a98c8641005cb698c8641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1438007632604018d88014d8c010da400d1f40091f8046f434435875963b04046d433874963b04046b42b854963b04042f879643a04042d879543a04042b987d42b0404784a1cbd532a040427874962b040331425879652a04032f0ed849652a040421879642a0403ff879542a0404373fd879632a0404353f5859632a0404330e3849632a040431749632a0404643f5879532a0404620bd849532a040460749532a0403ef879432a04043c748532a0402fa653da1b040360632da1b04033e632d41b0402f4653ba1b04033a632ba1b040435962a61b040336432a61b0402ec653a41b040332632a41b0403b9873961b0403b1853961b04007f843961b0403b3872961b0403ab852961b040079842961b040324078832961b040322432961b0403a3853941b0403a7872941b04037f852941b0403bd3a3879631a0403bb06d829631a0403b9729631a0403b7529631a0403b5429631a040065829531a040063829431a040374754821b0402ea328641a04036d427631a0403e3961a60b0403e1961a30b04027a653a10b0403bd961a10b040367872960b040420ca582c100e832910b040361879640a04033f879610a0402e4fedba690403affeda969040186fc0147800107bc00c7d80087f403a83af3acdcba96904008b9c02ff3ac3a9dcba8690402ff3aa3a7dcba76904032bfeb9759040329 0x1015ba1fb29681004d31fb65681004cedfb25681015a21fb59681016ff2e3656c1017816f72eb596c1016ef2e7596c1016e72e3596c10049d6df2df596c1014ef25f596c1014e6e5f596c1014dea5f596c1014db21f596c1014d2e1f596c1014caa1f596c1014c14c661f596c1003db1f6e5681014b21f6e5681003cb1f6a5681003c6df6a5681003bb1f6e1681003b31f6d96810148a1f6d9681003a31f6996810039edf699681010a7276596810109f23659681010943831f659681013da1f2e5681002f6df2a5681013ca1f2d9681002e6df29968100feee325968100fe53b21f25968100fe02cedf219681006d93a21eea56810139a1ee9968100fc53921ee59681014dea5bf52c1014f32ebb52c1014cea5bb52c1014c6a5b692c10028b1d7692c100286dd7692c1014c94bf2eb592c1012d661f592c1012ce61f192c1005ee63299281012ba1d6e92c1005e81d5d6ea5281012aa1d6992c1012a12a61d6592c100ecd29e1e59528100ed359798ec100ecb59790ec1013f13e72eb58ec1013df2e758ec1013d72e358ec1011ee61f58ec100ea299758ec1011de61f50ec100e9299750ec1012b6e3658e81012ae1f258e81012a613258e81004ea1eea4e81004e216ea4e810128e16e58e8101285d2e58e81011fd52e58e8100dc996e90e8100dc196950e810043a60064600073a6007) (cond (Nat.blt j 6) 0x1da654390402285bd40f348f05e84982f0d911313983268260464da65219047173008b4c0fb87280402e1c90157f2e01ee3fb5a81c8fed6a072bfb5a815350fc8728061f298e8146100899098c2c02243263291fd2255b20fecb8804ce02e1cca010fecb78043e03fb2ca0122d00d653704fa8da0cc0a908982ea5ca010ba85280450763feed65219041d4c420122ced63109055d0ac401f62fe2fb1f70f03664bc5a70feca58043fb2a20133037a0ba8728042ea1d20123622e1a423e374dc63209040359514157b00ba95607590c8241d654219041d50ca010ba54280695318ec1016a3b6ffaac1019ebb2ff6ac100b9baffb6a810168b6ffb6a81019d32ffb6a81016b7b7ea6281016afb3ea6281016a76faa62810169f2faa62810169599f2f6a6281019a32ebf9ac1018ff6a7f9ac1019932ebf5ac1018efaa7f5ac1018e72a7f5ac100aaeebfb5a81016d61ffb5a81018eb2ebb5ac1018c72a7b5ac1005fb2dfb5ac1016db25fb5ac1018af6a7a9ac1005e32dfa9ac1016c2e5fa9ac101696e1fa9ac10168e1fb6da81018972e769ac10188f2e369ac1005b18872df69ac10169325f69ac10168ae5f69ac1015df21f69ac1015d6e1f69ac1015cd5fe61f69ac1015c55f661f29ac10058f2dfb56c1005876dfa96c1004ff6df996c1015cee5f996c1015cae1f996c1015c2a1f996c1 0x47c8c0bb092d819c4b81a01a95b08992c02b81d17c01b803b83b92b20643e10a607406106534e3c6d6df5952813c1c910701a82ec5ee4e836033253647c4760feda880580ba854804ad8323e23a4a418c990428100ab4ec401d950410e0432610b05bec1a584a0da94109041d90420100eb8aa8a84a8cebceb1a3b707c06a5c3f2dc601683fb6e2010fedb78055987914d131ac0fed6580469469c5e6df594a8168321cca0106300b87220402e1c48100b8742056d9eed96219045d4ae4cccabd6ed2d4018c40c1627a95d63b054842ea55201322542961b042816a85d63b04a832fb6a2814f13e12272a106ae643109050c6582c1da9e64b042ea50e0100de56e49b853a2067543f2dca0100b9722055081e01bca90ca97b403762720fcb98804df818d10fcb748058a14bc6b403b65941343a32e7b5ac10e30fed648043fb6620100feda4054894f86f08e83e1cca013e14fb0632401d0c981228b8ca65a057c01e42e150a014225f590c4241542e590e011bc008f53e42ac03b699410fcb8780419c58c026123e5a523a2623630b9732804eb44dc3ec3b43842ec03594d414600646c1949c89c17956e509d4c6812f50b974280418080ba6528065e99528137aed6543904019509c197a643a041a80190c94100f94f847dd3ad39ea5f552c1a97ed4b07b5508641ed43109054dc1d50c601))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x6d361ca810e36bb0e40be432960b0432150a0116933c019e8cdd0f50e00258c80166237236e0ba932805ae9ab892352a30f65355b14af1300f772a631a04fa0fa80190c4410ba742805a944d0486e369ca810054303043dbb69d0e410f4097430804032c42e6f90b872080561210ec172cb8fe6b059fbb6a5ce41eda9319076a798ec13bc12a729310a07f98c424100314606009641080403204f14b176046900ba6450403699141eda6419045989b9b281c0ce006622f52fc0770785bd23b6f52351b51b322b1650680b34092c2c01fccfccdcc84ab4cb54dcde54cce6a66f3b95d63b04b5ae0b954280465a5074310806a550c6410fb659064106006a7c02a52ff12a56500bb98ecbe0bd41c48b81841c06b1bb84f832e1ca0132f00a6323054b9ba969949032e1d2012a35b32311ab0a907532367ca654219055f8cd02954a325758ec100a654504db032e1c6013a30cb873805712c0fedb58043d01c3b6584241370665b7d542a046145d4032e55812ed5358ec1343f0e3d02f1b96ea4b0405a722518a009d0993b6590241eda4109040190400100ad3553a8ec10cb5428072ffb568100af40150c5810f0075410806990c8241fea4109041df65ba92c101209ac05b84801e003bc5fc2b12b90683e50aa0780650661002994d414be0aa0bd2e8da63109058c0db403b92b60650a766d574 0x5acc783f5950e4100e94eb03d07a44958e4182b5e11b12ab2ad1290b71f34f33393b306a00ead2b4e90c283cc7a05a44959a8ba0021cc9013eb3e35bf3650ae13f5821bc41fe0ec44d5fa13c4363d2b74391467225e950700e88f88fa8cd8cc9fd5f9d3c002a504c10064322058e8ad10db69bf92c1952a41b05bf5790fd95e43b0403a10f40e70ab33000182d7260ba4108054f803773a04a537937e0e81bdeda621905fc04f54b83e03e5e63e2bc62c07e32c07c00a6412041a5ff56cc68ca8c9f49fc4cc3ece95c3bf0a210a7267203ad1aa0ab4b51e57c9cc18159dae47a508c186d3614a81d85e63b04037947d3740b95438046b3990c82410edd95e64b042b0d3fb4236f0123b7d952a0448654a986c12a301c84db8dd8ed82f46c84cdfd05e89e84a83b89d89989b16a96c0018c85410ee37944284ddcc8c32dd0e012d898a8255298ec1077b7d954a0799508641ed953190765798ec117457f0f0dafe65a07b6984241b7da54a0550a986c1011ac1f0280ea82c469838d7814c8e4380ed0cb7208043b41f45ec2a295358ec10a8cbfda5a0755398ec11b0576011986ac8e54b490fe0e80e900d8d1a119d194d857c09883802f09902ac6803fb6d20116d06d47900cb984046a32ffb6281cbfda8a048d08c96d94a06a99e99d3f98c8241c85d63b07b6a54e41d87e63b0403990d410be) (cond (Nat.blt j 10) 0x1db8e63b06a5798ec10cb832804cc53dd9f403fe52a43e26c2fa5ee7604aa4a822977beda8539071f614a810e50a826e6340149949d088feded1a52d1e239ee08b54e4c0628489cc845fc7f0191dd033731a012d1af149a4390b849b7f994864101491080ff9ec9852b1e00cb7328041820318e0417d12a1ac0fdb728043d76df98ec10e001480fe8ff545313693e552f87ba63a04181566c5bc2640be6b6e798ec122082b931a064c6982c1013ed3e4fe0f5227a91b700cb9700403b6d9417ab0e17226fe0e2db9ea6b04a20bcc7b80321c881540325c98176473c4a7edb921907b6d8c6411c02e98cc1ea6310904cf47d17cc07316f67674f81af1e9352909d832e5ca01005a43805e004ee3eb47f396ac3f6e62014fe3362ea3a5698ca810fdb828048c002e548010fdb5280441eb82b531a043836d798ec10085bf6f72403e27775706eaedb961905ce93ac82bf1ba00c872405cc51d079bb698c6411e40ba6328050f15f9be0ac803f2e1010e72253295b9953a61b076e7996c16ef00ec92ec6f86d45f91b91c14d1cac6f002e5c9014e7724c8da92a064a98c68100eb12ddbe4ed92f04b83f47c82e15905cd706099650b72f28285b882882a8ad94a8c905dd6d803b594c136707f4f32211fd1b017700fe65505ca9906814670a27260a3da7e64b0769f952c100fe64507f95086415ed 0x4afea310904047e4773bb4403b658c100eb967052b7ad9486413ac22d4b46b04304bc0f2060ae1ee8ca8114e86e5798ec1b95ea3b05aa5a9cb876ffa9a8107d6b0011d91bcf8cf9d2bd2dc3b460a311abc4841f18dc057946c47546e1dcd0ec9c882b460e1202847d81d03b12d92b856aac87d63b0433e53e187b952a042803f9ab18d01e4046947257657446b4735730aa4b3edb953904a80eb8036e59c107c4a12754a96a50e7060895ec8c03fae620100edb97047bc18240feb878043f6e1e0100edb8704ab8186040e80a22a1780633cfe91e99f003f21d017f20fc74280456fc374c7da94a04e3d0ea94219049b50009842105865045b483dd1f542361ee5560e1010f959dfed8b96b04a8ac13a93b0fc91b07a57607a8036e1541649ddab49dbb6d50e410fd1a30fe011891810ed28c2e4aa4fede6b962b5a91f300fcb74054c94c1398fb91a1d2e0ca810fc720805f9dd0fc464d85e64b05a9c9c0043d43643e53e46e2a0060cba994864137147547d0b31693eb46b7e4519b4d6ef367ea9531906a5790ec1ea95219048fc026148412bb6e15241db8e65b04021d50410e600e6545051afaa550e412231bbfe431090656990e810ac010a54c9f997e55dc3d49ed2d52dcef50dc6d032e14a010cb8428046cfb6e14e41db8e64b048fdd959d723f6968123deda543904042726c7bf)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x127e4fd2f13e35257210ab52deb8521904d06590f0e610196e5c326f522583945f1bf367f996810139d4885e0fd1ac8cd15b09b86b0183f1a5065013a14a44fc5bc22fa52f475064c804240dcc13b98bb65bf92c13f17250ad0138d79d08ae3990e81a95e64b048ddca8fb87df6a7d92c156d26d00186d4bf4e24ba4f20a63f64fa6fa3fe2732e63b86f60770a016e52200fea650468c5cc2e0fbc03ae14c1b85e63b0403b615c11c42e35c8fc18331f1fea6109071f654a812601665ce1775fe4684f02ab0c9012e93ec4c4a063e119d3bd387f990864118aa46fc5a14c6582c13e372d004fb1f655281064e431d0ca01012c820fa1631692e6228016d52c463be72667823d543961b048f4b905ec0eda6409046b569654e906c15f2b8ea95a0404ad5b14a44a64ab76c3ea7d90c1808b902e823f4be2b23a44e66e206106306c1ba4bc060d50f12c114933be12410cb173e23b8186f46ed39027361b31b41b61b51f41fe1f30018384a37f04a55b04ad61dade3e900fedb005e3d04bc44ef154e423d00eda6104efc7d06d9ae53ac83b10b72e52af3a16bf35e0600697a5db8ea6b04ee11d86d90e08a92e018311b71b9652a41b044d418382ae728531a048a5ff46ef1f6e0a81c7d542a060ae586811bd5653ff1221e000182f4a4130060cfae54c64128b2a86b32eb95ba63a05ae80298c4c1 0x450649c197d1f31fb3e93ab28206695cdc3acdbd1d404fe6296270619949880c19260b13605418b50b710197c1f21fa3aa7b2562062ac236e4741696b472a3b832b167138061dd6e806286260619418684fd52562b1c02e59501064902bccf93062cc2d7ae548641065e47bc7dcf946675061f1f850fc1e02d4ad018b67af00fed6604485bf85bcc9cb907f47c56d8187316318ed12d1ac0b999f07bf2369ca81171da7fe4b045c9cf818243311730188818624ff39ef50ec2c02a81d02c4ac018ac062b877ab42510d8c8a51bcf8492803994d416fa065f0c8c4c47e723594a815b1061b805ff4f25fd4fb4fc062a429c18ab1019262bb7ba422060c0b4380ad0710ae27c2ad3367a80c79c1828060904bc7a073fa13127813d468b87e63b04186c0e05af3201f6017f53c93e57ed3dc18ee0629c29418a900fecb20419232b80fa7b73ff060b484350aa06e0ab2aa3337a57e3065dcbf4fdc9d4327622314cfd976b63b1bb4a54ff0fc1bf2a22a3c4db72a0478018773291b44fc013bd19cee76e7f9ac10f5017e53b4bfc18a80db8728047fb6ffaa2813393b733d0f2013a17d53a828dec10b81f419c2901d41d89c8a8ccb018a553252a5227262f60773e83e24220740a50a70b00cb8708047f53cd1fd3fc187806e3f700fdb950418dca0f7a010ff803f6e0c10b200fcb800404e55ee429) (cond (Nat.blt j 14) 0x72358ca811aa019b59b99ac18ad56256a670060a1299fd83ec3d418fd0bf3a40fc2fb0790638cdd01903fae0a010fc4b53cc4b77b97296e36a71f34f3066fc8d46171103062e86a919cca8db46d53ecdbd5ec6d88d818ee06932b2381b906a1bb137061b4ce3f9950e41017ec5b988c9885b43b91b407ec531a60b050d418730159158d2c0da5d91d806a46890d118909018782e05a1e990e815a7655961ee95281267543a61b07f990c641568b95e64b04066153d53e1180f14ae06d0e93780b30ef7ea7fc6ec3f02ba17f062bd7c884e44433637623e016a00fea6404f463242ed685353f4eb262180061fd7c0a95f908dc5b97e05a038d188063e061f94e950ee4ab06a0e6375063a83b1f9dfe4198e8d1852a4a91ba4fb4adccd05f018ac5ef0bb28186515384e09f8c5b57dc30e30bc014e54e818642b633f73e3bcc8fea6a04b155dcf53b4e723ea654319040061e94dca81ebdc958c6902c15ae33b014f4c92e57a92c1fea4319040635061d54c54a94bdef19b0185ef82f4db0c0e506384de9281b80f90cac03f261012ad27a7ef4a1710dc3891b429838c2d02d4b8819af7657695ab23c0b600da6310419243b26fe4607e00db9748061ee90e810abfea3209055c403690d41060f8321d0a01c9fe65a07257692c14b7654ea3b054c0062a0619d8a0186a4ff582c8d8418b60b8244 0x15682019371ff4bcc8db97a04df8f855bcf8d7bcaa819620bd37f00eda7304aafa9ff92c1fea7439046a1fe025d0ca013a897b654a04df805f75ef2697e701af1ae56b818f95b55b652218980187406d0696e878da991d2f13c8d9df0658c03fb2d8106184187f6696710613bb13437656906095bccff52ce54e982c153e1a32af33000d6435049954c418829819326293753e40a938a916d43f431d0c20101ab9ad018f45b05a95b1061bc1a0191b8d93655003b6e4414b63e8353b0183c061e9dc13f8be5cf9188cb0c064859919b18c6842c1631a30b04cbc0298c441077060ac18272e012e0a038d00ea435043c5b2f206484192b62e36e0c872080428401d0808153887ba64a06995082412b00d9542806552e8ec101a8818e85a257d060c5c3bd7334372ee00feba50479595e45bc00a6321058ca842c107606083657a8ec1952ba1b0723654a81013b953b6151060a8183c12010273e4ec72c063430063bc6fc06a36a057357557c57d513b7fae59241528eb9fe6b04183900fedb604d0fc6a24b66ac00db98004cb4ca939402ea1c0106090186200a62150488490065310040298c54127000a6515054913891c8bc06d418e5630226feb95390713654a81063c4cd1ac10068d64e63b061ee552814ee1fe0633a15e60018fa063a0600fedb405fe87e988989018bf0db97280723698a81)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x14615253253272a51e2276952a31b06a54c424163167b5a76272ad43b17a065b819a052d00db872047d4c9cc952585cccd8c80ce8cf89d4cf405f65ed5ef6f85f4062d54ccc0dabcde0ca99ecddcf069a573f50ae07e066a90bc2a819ed061b5cf4aed1848e568d7f4de87d8bc92d4af4bc103a044e84afd0a17ec23213231e86255e1065f8192d12e5405ec5ee4018b45322ce9cdd8e3fa069a02b50b819a3062063807c4ac91065d406f65ed242b01f019a842d0ba952804343a067a90fb6a7996c17a11f23b70121c2a418b052e2fc32263262a6a43733256740659c4ddc2a4d95eb3b0403fad9417fc63eb62a0402d8c84100d0843000a342400eda9504dfc19b0017817a5789bad79ca3e87280689d7c15d9ea98f8183a069c419770a1590c90f10881f418a8062d01a3c009652005a849ccfb47a0fbcb90db13cd29cabc036e1c013710fed87804dc4abcfe17ac32f1c4d872a04a881965016ed6f5e941a6a66963973f065c81f003fb2d01066c0e8c1ac19773fc0628999868819392f01e15f200ed85504196a0fa01b8de881a67065bc1e4e42a06780fe818a0068e0ab8ad9990c064dc49c008186907c52f060c406bd6e35b6065ec19235b85e06e6061f93f01dc1cdbc81a0dd0dc54b01a4fe1d067061b018d14e6401a89a8b064c41d5c06200dba670403b698c152c7640fe7386fc (cond (Nat.blt j 17) 0x58dcd5a748191d43c063d55cc1b0fa01837527065940294c4c1060b018e25343b20ed46e063e8192000dc9510419650d952080438c9e469419b37f4060896896e849df892f032e54a01953ba1b0418b03e54e842c1432a10b059891842ac32550a01c8d954a04cec321082015bb427530a04488062a72c62b628450c038918c18e95670603bc060ad3ec1939eda53190455c036a554146f0648c1a7f2f5062d549ce9419b60752fd33566966162b2ba17a38cb85b83f654a015b462e065f5aabf658424137a43817232d171018997f8c42b6c2f50f8608546c4f47ee06581a9007226256245fb5fd6226230638d585a3a57418b13b62d0a818255233a10bc0a20b85755712af7e557322a7af23152b0a60628d94a842c10a30075202058ec1e405f86ff6225fa5fb65486410b80b41d0981f818bf53d3b2060853c4192ffea5319052f019673a00a7066cd0e1932a32c698e18896b98b8c9419a70c1aa26240e916b53416ac7d854a04985d136017f97f57edbfc18aa062f14e933af1108dff93f0de82d429419b1436094a018747644685aa6240bf42f3a72e63a8017f57f17d57e818a9062ed4e523ae0d089ff53ecde42d10d4a9c9e025a962332542e32c3705312b101be57e510b3079062e94e0c8cd88db0d8406f85f15fa5f3062e54dd037b0b24330780ae6cfe47069b5accdf0cb99fc5 0x17b806c9174734b56fa0612fa067f432734819b84b6574060a12c53e9a4a17b07d190f998064a9944193c009731304187b01e959e9e8d9fda85a88180be019fb5018626f832c06be0db9de99063cbd90c82410064313052bcfcd2b55d95e95b0a87fb58c641fed6109046570634066c9080b8c19324a3edaf64b04a96df690e8172b931a043b6dca01019e0bbc19f206bbc19c82ad0cb971804deee4f586c1729531a04025cc441130087310804045dd99adde59c9ec43f17f529018336e940ba419ec5bf2fd06ba5daca1032e4ca0122e7590e810019b377666f396f1eb88fc19a40f95fa4a1060c1b98d2e6067a43a1cca010065434041a3e5be7a256025fcbf595064106184ffd4cd1abb2bf5ac101db897630edb98805ea01aa70ecb988052fdfb7fb590641562729641a049ec06657677727b0426729541a050b519c076a6610ed1221374735e201d8198d989da5d881921063bc18ed57f0fa0e00783f4069468066a818635613bf643b0d2f400985310419746a2065e90ef23f596811998cd985669d95ea4b07257592c112dfd64319044c43f04a1df16b0063d063098fcd893063ed5e41c8fb9188183d52d0fc5eb0fd1267fd5ab018edd898f01891841c462ed67e4839418e8063e95e0fb4183c53a3b813200c874404f4109cc4281873a61b061cee86c17f8062d9699c880636738634)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x50ec78c036a4d410669418251c197f4b25e9201b650a066106dcc50600644c1856f4b28cb96da1b050a54c281feda10905ee006ef67b3f21b601b91fbdbac2a8182000cb980041979637639064ec18ab7e306dc0dd42881b6106806db4a0a347a0b907a561537061bd6ed78d794325cca010cb974804bf4606989dfc1acfb1cb41d069026eb1a83ee1a90029976d8b94d63b0432e50a01429610a05906806f01b85c91bf0f9ff58c824101ae98b98c018a236c081a3b72226f06180007f6b96e17e27ed62d62f060ede36f06d8c18a136b06cdceb5ee419317f53819f517206184c990065e5398ba475b75e10edb84804a0699528928c3a1d0a010cb7428065d298ec15a94bf7734e3673b74d63b0418818c0067f81e5ef13a419e906aad1f003699401060fbfb694e4152f065b52d83b2e120106d84b952a07f58c4241068eddb1de92e11e76a5d0e41001a6f6b30727b57e047406cd81b2a3a000dba63041aa3060c5695bd41837068e11c14a419674b02c19b7661087432804025d0c411819819697e10619c18a94b30ba974804b742931b05a0874208041934429310a0406ac7ad6ee068c418aa00fd65505646dfd54219052b11b51d407aa4b92fcd6543190402550801702ea50a01064f9ed8183c4a8729431a0407aa67c7a50679c189a8d7c0186432e06be8dc04b5f898b81a74 0x107a067b549c75825f50fc063b41b1a9c6b9b20006a9dd904881e418f6067b14986559072063818063c803699541723463067df69508641062c81a66532154c5a93fb50c641da4310905ad1cc80061883f41d01873075067b58dd7b418e3063ad6ed5d47001aa173d061843f01cd29c3c51b44075083d4187a0656e441b56f0668005ed062ad29d4b01d50c2010bd140060f83e41c0186f071067a58cd7a418bffda6549056d95c03fb2620100183b0f697b643a07fb6d9241cb6ed4b043b3fb50c241b97d43b040069d5cc418357320f072f77206aaddd01ab7061981a019e0069919a81a62067060062b818e44f36e662a0696c3a418f0061b9ae185370bd4f41e60ec972804325d0a0197ba43a0727b5968197ba54a065ee992811141754fe9950e41a65fa4b054ec901c8439dc9994ae86c1203b65ca01ed9fa6b07b67e96c100fa64507e9508641fa43209041a265331000bf97d654a05952e8ec14e64ee5304e8fa43109065f590e81ed6fa4b0407fe0b9062e50060bd1066a418fd76bedbfa6b07276d968101fedbdc1a3b6f50b66643461d1847a48066b0182c3819a64b95f03dad1ce01a7106db029c1a2a5a832c0a37ae06681dc078bfb69064167db9da43a047b835276fe0e70a3241d2e4f686c101fddbcc1a370b225cd01a6d6b05a432807f065f0c73866000a65330402a54dc1) (cond (Nat.blt j 21) 0x1005bdec1e72106d9818edfedb969044feda43904a8890d8732805ad80062c1eb01af07ad06bb5e945ac19fb4d6c818e973357c0650e21604bca643109053b93bd6f4196a6f87a000a95470580095434045881b038418be0e0068e0a8803259401069bc76f16e700dc96104922995ba43a0656d90e8187c952a0419e7641ba0b041afd0a1784f81fdf07e0018a67a277b16106ebc1961852ba1b0418be062d82e01a30069893f9ea09d61ed90e81c96da4b0419e206b06a8003ea5141641e16f7236d96810ed8528041ab585db43a04006af8187e1390b012e4aa21b9dbac1ba72ecda95319041a2e0a4104c41938853ba1b045a01ab16b7c8db95a041a3801ddb6e54c641b96da4b05acd1f53c40774061dddc5dcc4c84b160ab0a9062a02a81a2206fa01aa6123063155e41abb065e9fb01e83d88f81b6a12b6fa068a01f81fc9b025a577c1651260a76607be001ab6773131578065e588c2adedc2844f81b690689ffb68c64106fd02983843942d03898fae5368ec17bb0ac0a40a3060ec0061cddbddc0187112e7c1bb17b006ba5ec81af51284829c29419f80fb060b14c95c8e901ae106afc1abd3b100d87240403a1c9017ca6a05f40639818aa974ba3b05bcdf081bef06f0bc6fb004a819ba0095430054e803650d01431ba0b041b3b67e92c1edbfa4b041865f6d0e8101d941868123 0x41afc66efeda21905da41bc4a1bd655368ac1502007a4192e0b61fa1e2067a4006db4192d13f57314ea81aea074060b82dd000b953304b14782e5768ec157206ffbf68c424106ae4006ec52c818ba060f81b77467001b681e37fd06b955b81a73fedb53904426576d8e8100db650044a5018c9818b606dcc07fe632ba0b054060e018b446106dc4006489fdc1b621bd00db953046d41a6c066f09fca801b6f062cbe98c4241441bef12400b6535058e81fcb06cd11001b3e06cedfcc6e41abb0657ff13056476776b00b9650047a032e5520100cb954040259488100952130418aefa95219076a548641fa65219057949949998c41aa76a70ed854807fb68c24112400dc8570715368ec1954da3b044068f1f0f5631ba0b041da176d8e8106c900063b9f846a557ef73773b1a20edb65804036e58c1db9fa6b06e4b686c1b62da1b04385ab8d7fe060c87ecfdb8a043b21d201874b62b041b6a254883b150a014f8ecfdb5a0406a80fec748043fb21e0174cb92a0723b6568106d8d296a5508641003b21ca013e65f90fec72804006be9edc18ba7b60640ec72716a39399d5bc1c5b8373d196981e018ee57692c14be6f4532001af87b5062e1ec818b6725145b0036e5941696e41c3406cf45b03a53f41a2c27e632a40b0418677eb06c901b2c3f4061a56d4f9c1bc07b17ca94c52e6f0))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1ecbfa9b07b6fea6c10ba0edb87806e1b692c1b84da1b047528641a04193546446db85d63b06e3690e81b8d643a041ba806ac85d723b5968100186b06bca593686c1328410a04182e46600196e061a08a41863062f45164070f5aa41b630cb9438043da592e86c12205b906adc5c2506e82c10eb063e01ba00ec07d005065a81b69061dc19a75715260030619589800c1864663002070c0006e981862060ec88418630659019777b31785ac067cc1c3d06becc065bdbac19a300cb9630588819f000da653058cc1a6706085fb41af5067941873061c59997cc1be606ee96ad8f988c18fb063dd8906f198c036a5141a97d64b04762e120fd431090403f59141ecafd4b07b27f5ac197ca43a044a80060c4183906df0193a7a909b845b96881a3f63e5a362b061a41bb2063bd8ec19e706bb41965061ac1bbe5fb5fc1a5072ed8a46a1f9c006dec193b06f8c1838064e47d85b5684196c16e06b987c03e83942881cba1de81dd8037258c1358f034e3063ac1873061bc1ba406ef01bb00ea5f9063b44a18e51ac0325c8810f206cd1af1d9819ae1380ea7e41a5001835064e07ccb63a57f64ed41c2b130068ac1ae92b0eda3109043b655201307a81aa113a06744006dd41828060c818301f007c0bf16757b77e34af802988441218d8597ea54c6410b7068c8c980321d08106c06b8c01d50801 0x41be607a00ab41b3d0a8fa941090436e50e0107700184985ba63a0418b706cbc1b21068ac2840071d4aa018e70a87c1a3206e881a286ae07494010c854106206df43b699601073801a2c061801abafed964907690c824179c06c81706a4c192620183c64263a1c006dd5bedca418391284b685ba43a041bfcc8ea95a0723a996811ba9bf52c106c840067901f818e06e30656bf67806fe8196c21b94a7202c18322428c00678c9f419e0062dc1f418ff0636e206ddffb50864117e4818e8a95d43b04192b2ea952d41b0480616bbb8ca95a07fb29924106fd217298e81a85d43b043b214a01ecfda8a0406eb103e12983e81901bed001c81c018b16315be0ecb728072fb662816f6061c01828ed43209040062a09b819ee6747a67f4652d41b0729bb52c1fed410904006a066bc1bb40639019ec5b656b0018a8062a41a57ed4990428106388aa15fc00628418a60638c19395f95fd0019a60628099818a50738c80668bfb6992416edb8da65a041ba0311dc19364fe00a9415046bd14c31b800a9103049d41976511f804160019a006f881be578187f060061e8982610c8241062a48d002a594015e9068c16bc02a551417375a706baea50c824106cb180ac6703f6071c01c7472a06cc9b90032e1c011a706ddc3b2e1e015a60cb8438041b3b062ccbe81af91ae652da1b0418e6400372e441) (cond (Nat.blt j 25) 0x5da6a7f5928106dad90b96ac064066f4bb1d98182f0bd30d062e43060b4e542f8184036a50c14760ea3caec2910001a3b2f573a071c54a1af1df41a314756bd0a2736001936071e43d03c81933068d0192e068e8bd02d81941d73064f1aa418419ba7392e9765763060b02e81bf624a062d81db61949dbbddf3217592c1a85d64b041a2e00fda91041f5ae7b3f66281731001c74064c41a2f068d0192e0ed0ef2ef064a41a32064e41801d6e064ddd81100db98406e57592c10b20af6a26819b70075430042e1d0e0106ddc18af06eecbbc1c3f2e073a0608c2c4ab56d02b018210a8b85d64b042c54994b8d943a07b67d92c10c5b42f05bc72ad467952d61b04cd8006481cf82c403f6a4c1fda610904bd2e36a56815af00b881bb4169063062468a95d64b04197906ede57690e812a6001c640bd067fc18f90bf063f8afc2850074f819276743019a5066a4ad1cc1cb9fdc2941be12a1064a42b036e14a0106db819f8734edbf64b050cae82c185ba64a0656e99281ea9f64b07236d0e810c85438043b20ca0158686a57d92c10a1002d0ad01b7806dd819bc06ea9cf3fb69824107bb8da64a041fc1b6207e961ba0b041bbb002b82c018ea063bcac01c41d72071ec1d2d068c17e81d419c9072d41f4032e1c81072981aaf068b41bb106bc8da65a041c281538419a0099802a01ae0 0x1074c81d2e066ec19ef72c6b97f10ecb7480418f0063b0d846e49d03fb2d201c95ed3b06d3254a8100197e7c5991a94d63b0547ed5796b3068b419b5074b80741aa40668cd92a53b4ec100ea94306a5398ec106eb403a6104166400d63230613b58e8100fed6504033c55ec9f83faa50e4100197213a33a141d3f1270db8748041a73066a612e98e81074855b01a20001d24065bc1971065d97137337067f4025885416243f7632a30b041bad06ec41bf5075a41d6d067a5ed41c2b7bd00b6435047e8aa4699a8819e2066901cfd067f03b610a0156712e1358ec184db63a043f89e8048c3301304c1d687b867e064819f019b27fe0f6070c83dc02150c410c84328041ca8c8d964a07236d928107f26913a27567b6720f91a100db857072fb65681b54da3b05aa80125281a691282c02550c412b9066bcca1d67373e0728c18f7072f0183d2e20689c00c1a6c6b7005076c801c196a0060659401d50d410040729801950c410020778c00c201dc018eb076a82d16e00068f03e8193b068fc2f81b41d7b06591ac41a42067a1ba00072803e4193a068ec19350fb0bd06c075e819636b006806784bc1db1da818330e106ff442bd0659481419c1b6f0c29c681883236a5681071d91e818307720e100193b071f81a390f7064e01a3c0f92f9064cc1a81d7806584aec196318194da00190c8c1)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x41dbe07295a8c1e75071e41c7706b8c1abfdc96109041abc072a8183c060d01c743292260739819ba1227220cb8548048901a6717c069841cb5067dc281eb01d7c181c2b0a4066ec5074b4498192f72200d961304021508813760ec84280469001af3af1a022617c2f8001d33739126121074a000ad0af1ad0b03ad0773cd07f202801d27075d060728c18350ff6f9072bc1a2fc8da64a042cc02a54cc1feda619059e8cd01a22c8da54a05a840075d42a8698ea019e70a106bb42ac6a0800874360419770084324041d6d078074801d2207006df99d018bf6a50e41da9431904da0198c90210c42012418426a4062e44adfd53673074e019fb7ba00688295e883d05a5bb818307fa0689158c89c4885d99c9fd1ba00075b819b9066ec1d260a107a3a10678068402a50cc106dd81a802990d4100ba64005ca41a6406906dd99b01a600650630edb648041dad7eb698077f8d85f2fd00da63207fb4c824100fd96505de41c70401a62da9421904a0b874280419bc065a1afc3b84c63b04181ddc1825001ab6071c002e610415a90eb84280402e109012f07f9074a03062e418abb8ed65a05ecc1cee0a33690fc0fe001b81d1f8c1c3976c069bc3e41b316616b7005b819b217006acc1a38068b8021d08c1773742961b0402e1d1013200b842080418aa375070d0016b066941c65075d01d34 0x106d841b3f076841a363fc068ec3fc7f1bf41bbc061b018a4401ce0077f41e3644186a06007af0193200cb85505ff81be1fd6521906d5318ec10bb07f142a828819e9061ac186d0eb5428041bf22b01a0062a818b2ebfca5a06e3b296815eb001b3a068b4fd41d7806cec7d402e19501cb8fd6b04192906ee4197b061ec1c3d6f4077d01dbc0698ded018600eb874805f901b6c0ea57b4ec106ecc29c006ccc1a2a43f065cb72548641062a6e3b25681060e47d8006cc81a27068bc1a2c1ed06cc0fb41ead6ee077b818750789c037259c1dc6521904f3a8412060c8a0b96108041b22368329610a041aa900b870205bd81d64063f81bae7bc0ecb708043069acac00254c4c1065a01c200038c1d508201076ac1e41836b8c654a04006c9c1d643e20bd0bf061a81dfc07795b8c806fb81beafed9619041bef074dcaa81963169074f41bfddc85319076a14c6411700ec854805ffc5ac0067f01d3f067fc1b220b60063205041bb4400259458107a881bbd1c018c40410608440daec186206fa17074c187212a307774ba63a04193b060fc1c001b80b53b80b106ee84a9c986072e819fc2dbfcf541cae0019f9067d82d0edc6dc2e9ff91e01c2f070cc1deb077bc18a5060dc1cad060fc5f48a0cb1c941cb9853da1b04cb01d30129001da20ae1b31b5067bc2d419f60b23b5241e7c06edc1bad) (cond (Nat.blt j 29) 0x10b513107c944944b41b26672001a7706e808f50f41d3f066e77214864106de01820078cc18212290608b655086410718c1ec7a4006df44dd0e88e84f46065b0d1ac074f02a0884183a07e3f776500954220418ad72916006dd41e302266370c1cad7347b1cbeda5a05ee4013a063972ff5968119edc0235069d81dba069bc4c90d41a7413821e8c1a79060b81dfe068947f018357e007bd4183800da652041bfa6c18a60f6063b003f6994173e0b900ba6540552e98e810b006295ec818e1a54ed3b072ffa9681001b7106dcc8b81c8fadcbc18b6062073c8207b881da406ac8fa81962077d42fc18a00b7067f80077e81db20699c1a6f069b10b418b5061073c41af37b86fb07bb52076a41aed061d06065cc19650cfc40358c4c13ac203241d2606fb8042b069944a04981b6e060981da706bc418b306d9dfbdfc9fc1fcdfc43881df428042a062c81e640b1ed9fd6b046e8186a13a4201b51b3001dad06db41a60069a81a62428228076901ae8061bc1aee00b8524041dbc062bc1c717287b206fb4e652d31b07fb4c424109506f9c2ec2d42d819f50ae001b69068f04843fc1b67068f81da0a85ed3b05ff81ae9062ac1c6d724078911c9fa157e9077b1d2e14a810c19a40b87f4062cb2ffaa281003f43ec1d7c06f903ae15201078f418b1062e7aff2a281061a43fadd201225064a40 0x1003102071c0011806eac011a7970643ce184f0010199b7cc2c6542f0010c075c800cf5418350046c8e0014b7ee0051a3062840181897cb8ed6b0401461a643e00415a063d000c41a47360024a0071980592447066dc19e322f0619c00c1a6e00206b8400c9f04940181b7100748312b00647906ed40194071f00181e76007078ac01d20658401818fc00506ee1dd00201bb71a500806fac0249c018a700826f7bb00726e060b40189b43ae1ca0100426b5ba00306ec018b6003078c00181ae200506b940101dae003076bc0081db2001e3006a8898d18c581cc429c1ee00c1ce1524072ec1cbf12d0ad068a41d23079dc1e7b064c43b699201060941d3206bd818e2063a88a0edc2bcacc2c01d6406bc01d740b47b3076f06d40078b89844f91841aa00a572f506cc8a02bcd0669c809094f8439818f93c6e418b9076ecb988d4013d4602600ae081dba1b823106de88b40077908fc1aa043f1617ad06a8c1838078a1eac1ae11b107584899fa86c83074d7236a5281)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v565 : CC8.value h 565 = h 2 3 5 := CC8.value_turn h 2 3 5
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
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
        exists_eq_left, v565]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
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
