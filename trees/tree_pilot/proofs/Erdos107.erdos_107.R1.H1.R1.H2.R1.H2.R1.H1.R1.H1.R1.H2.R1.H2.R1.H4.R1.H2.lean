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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,false)],[(565,false),(873,false)],[(565,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113a00dcba304013800dcb8704013600dcb8504020036a608100600ca9820401002ea61010000000fc100ba98204012f00edc7604012d00edc7404006600b987104012900edc6604012300dcb630400b100fa9650400af00ea9650400ad00da9650400ab00da9630400a900da9610402c02e618410090a500a98610404002e5d841002d802e1d941002d002e1d841002c8c00987650400b500b87550400b300b87510400b1180261d5410020770024400ad000001f040261d4c1001c002a595c1001b802a59541001b002a594c10029c031d950100294031d94010028c02dd950100284025d95010018802a591c10018002a5914101e00a9643040071008764304007400875470400750076546040073007654204044036a4d4100f00da9310403402ea4c4100d00da63504007900d963504007700d963304007500b963504007300b96330400711002a58d41001bc000027c100a963304006c009763704048021d8dc1010008763304006600965310405001d94d810018802590d810018002590d0101e009643104010021d89c100000003c1008762504010021d49c10000002bc10087525040000002f0401d9498101000d53200403801d4c90100c0075320040280150c8c10080054321040140258c4c1007003210004000000cf0400002fc10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x1009c89bf72e8c241009abb658c241002d87eea594c241006a261d0c2410068661508241009a099772e842410098f72e44241007bbea4c4241007b36a4c4241008e87b6a58c4241005be618c4241008f43fb72201008ec3b726201004a43faa62010049c3f6a6201004943b6a62010048c3f2a6201004843b2a6201003fc3aea6201008b43fb71e01008ac3b721e01008a43fb71a010089c3fb71601008943b71d6010088c3b719601007a83b5d9601007a03b1d96010079832dd9601007ec3fb71201003a42ea61201007dc3b71d201007d43b719201006f031d95201006e82dd95201002fc2ea60a01006d839d94a01006d031d94a01006c82dd94a01006c01d950a01006fc3214ca01006f42e14ca01006ec31d4ca01006e42dd4ca0100416800a6531040085bc01b41a307653280401a10c7651804017f076541804017d076521804017b076540804017907652080401a8075320804017507651080401a70cb21080401a50c921080401a30c821080401a10c7210804017f0b7210804017d087210804017b086210804017907621080401770c52108040175075210804017306521080401710c4210804016f0b4210804016d084210804016b074210804016906421080401670542108040165162053210804016600fedc40401c03f6e94100500edba504013f13c00dcba504013d 0x7fb594e410079bb6d94e4100790de772d94e410078bfa994e4100783f6994e41006fbb6994e41006f3b6594e41006eb6e594e41006e0bf7ea594e41006d8befaa594e41006d0be76a594e41006cb6e194e4100da0d9772e90e4100bcfea590e4100bc7aa590e4100bbf6a590e4100c889f261d90e41009d766150e4100c8c9e261d50e4100b9ea5950e41009a661950e4100bf49cb661d4a4100bec9c261d50a4100afea5950a410098661950a41007cbfb6e864100cb0ca772e9064100adf6a59064100ba899261d9064100c98c8f72e8c64100ac3fa98c64100abbb698c64100bebf658c64100be3b658c64100bdb7258c64100bd36e58c64100bc8a97ea58c64100bc0a8faa58c64100bb8a876a58c64100ad08ba61d8c64100adc8b261d4c641004d89eea594c641004d07f66194c641006b37290c6410089261d0c641009cea590c641007ee6150c64100b88aff72e88641009b76a588641007d766148641009a6a5948641007ae6194864100996a59086410079e61908641007ae61508641005b3fa8c8641005abf68c8641005a3b68c8641005985c36e8c864100590aab2e8c86410058bb64c864100583724c8641004f88bbea4c8641004f08b3aa4c8641004e88ab6a4c8641004e36e0c8641004d89d88a6a58c8641004d3f90c8641004cbb50c8641004c2a50c8641004e3fb6e8241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x61d68c6c1010f25968c6c100eda1968c6c1010e25928c6c1010da58a8c6c100ec218a8c6c100cfd0be4ca8c6c100cf50ca8c6c100ced0ae4ca886c101198eee1d64c6c100ee61ca4c6c100eb218a4c6c100ec214a4c6c1002ca10a4c6c1002c60a594681002be0a590681002b60a550681002ae0a50c681010dd09d9468100fe25968c2c100fda58a8c2c101184fd258e842c100fbe4ca842c100fb64c6842c100df61ca442c1001ea10a442c100de61e50828100dde1e4c428101081d60c8281010d55208428100ffd09d94281010c55188428100fe3b6e1d64100bcffb6e9241010ab72dd924100d976e5d924100d936a5d524100fb8d8f661d524100ba7fb6e8e4100cf3b6e5ce4100eb7fb698e4100ead5feca6390403a93fd3fadcba6390403f5fed96390403f3fdb96390403f1edb96390403ef3f2dcb96390403ed3a0fea96390403eb37efda96390403e937ceda9639040106d00106ec00c6f0008ad803e33762abdca9639040186e80147bc0107e000cac8008acc03bc36f3e2cba96390403bddcb86390403bbdcb763904037eda8763904037c2f6d9876390401fdfeda5390401fb3b63b3dcba5390401fbfed95390401f9fdb95390401f7edb95390401f53abdcb95390403a9dcb85390403a7dcb75390402e3dc975390402e1db9753904036bda875390403692bed9875390401e8 0x405e0cb9da3b0405becb6da3b0405b91f3c96da3b0405b7b96da3b04057d876da3b0405b6cb5da3b0403feb95da3b04057c875da3b0403fbc65da3b0403f9b65da3b0403f7965da3b0403f5865da3b0403f3b65d93b0405a95a6cbad43b0405a11bbc96d43b04057f532a96d43b0403ebb65d43b0403e965db93a04057996da43a040527a9d643a04057596d643a040560875c93b040539876ba3b04053c875ba3b0403bb965ba3b0403b9865ba3b0403b765b943a04052f876a43b0403b34f8965a43b04052b4a5876943b04052e4a3875943b0403ad476865943b04052a758643a040528758543a04053ccb7d32b040479987d32b040538cbd962a040171b4ca92a0404fe875ba2b0402ba87b632a04052e87b532a0404be965a32b040438864a32b040469874962b040462854962b0404f0465875942b0404e9463876932b0404ec461875932b040434865932b04043d874932b040430864932b040434854932b040437879652a040134849652a040433879642a040431879542a04042f879432a0402764b8758632a040274748632a040272548632a0404b2758432a0404e3963da1b0403a1932da1b04037f832da1b0404e34e0cbad31b04037b432d31b0404a6875ba1b0404b7963ba1b040375932ba1b040373832ba1b040371432ba1b0404af462963a41b0403bc863a41b040478) (cond (Nat.blt j 6) 0x1017a3b7ea62810179bb3ea6281017936fea62810178b6faa6281017832faa6281016f9bab2f6a628101ba32f6e5e8100bfb2bfb5a810188725fb5ac101a9e1fb6da8101b832df69ac101a8f21f69ac101a86e1f69ac1019fd7e661f69ac101ae32df65ac1019ef21f65ac1019e6e1f65ac1019de1f6e5a81019d61f2e5a81019ce1f2e1a81019da1fb2d681017a0b8725f696c10179ae5f696c1019c2e1f696c101a932e3596c101a8b2df596c1016faa5f596c1019a321f596c10199ae1f596c101992a1f596c1019896de61f596c1016d25f6d9681018fa1f6d9681018f21f2e568100aaee32a568100aa58e21f2a5681018da1f2d9681018d21f299681018ca1f25968100aa18c21eea5681009ad8ba1ee99681018b21ee596810149f6ebf92c1009dfb2bf52c1017b2a5bf52c1018f72ebb52c1009c729bb52c10179aa5bb52c1018d32e7692c1018cb2df692c1018c32db692c10099725b692c1016f2a5b692c1018ab2db652c1017b61db292c1017c21d7292c1017a61dae92c1017b21d6e92c10089e56e99281009b25ee95281009aa1ee95281016aa596a52c1017894de1d6592c1014d61e5952810168c8b729bb4ec1017bf25bb4ec1017b6e5bb4ec1017ad5faa5bb4ec1017a765ba8ec1010d3657a8ec1010cf597a8ec10178f65b90ec1017855d2a5b90ec1016fc7e725b6cec1 0x76d950e41076420805799094c428102152e8ec1b85d94b0460650032e1520100b8650053c56fd1b6d97652c105431080418003bf52628eb41c01a4907766b46c3e837b1270e54ae4363b31fd62b0b76318044f0e07300feda4053881a01f41d15a32dfb5ac10b6b8ca65a04974b852a058c0f410fc1d50ca0100643210548c18058803b73e46fb0fcb98804e9019c1883f2dd6010fcb708043f2dd20100ba750051dd0841ad3b44c02e59520106626f7002e1c08100b8742057ec29428c9c41bce8cdfd8943ac3fb696010feda780418d5098c6c10f20b85428043faa1e01314ac19c2e9482011a97590a81a75d64b05098c428107542080404690763108047f5c00d9647048ed94319049064310805084037e1bd3272e90ba852806a17592c1a85ed4b07b5908641ed43109042e590a01526431a04fe4063c0a306d0fcb8780404fc098f0438063707606a00cb8760403716b46396b04373e14ad0f01c8c0032e1d015bd06744d942bc730d0b7396ccb4f22b7015e8dbd7b83fb2de010fecb88041918cd8c52c50f4f94d888b00194c4c10b96528043fb6a2015b7da652190480fed9880403b65941202b82982ea1ca010b752080402dd4901526310a05699394aa803a40ab0b7531807b5948641b7ca65a05a01c87b2ff6ac100ce7affb6a8101bf72ffb6a8101be372fea6c100cdfb7ee6281))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x101eadef49cfb6590e4100d96450765ba92c15b13346e20cb7528043f83d4d956f803fa9141da6fe4b057fadf699681733ea652190407695b746416600986510432e1960173f00cb76504cd5ca1fa8ce48d40190c8c10cb7548042cedf6a5681b7d965a05eb54b9690c9dad44a7b1948641db65219046ac032d958107006e3286bc0bb3340e20cb542807b6550e410bfb54da3b05a0763a9952a31b05a92df654a810169c3fb6ce010cb632804036d8c41641fc48d0c5ba43d44cda6c3fb6ca014ad4ab0e81680641402595141b7d964a0419032dd0a012712fb574010d9e910b04b929c5901817fd4b4184025949410096527042e5882012bdb7d962a058009642504194026148410064202059ad9cc32dc820100d6327049bc99c32e14a01b2da91a04dccebc0350c8c100a931307b64c424100a910304be539818c189691ca150681625654ba1b0400fedb880419c3acfe5ac42f43ec3fb6de010fedb68056a82f03fb58a010fed648043fb59601cbfed6a0403b6994112a00d9622040365908100d9652042a032e1ca010cb874805780200367266e4a92ba0cb6548054c88bc07265210cb64280467a52b32af271530ed9421905586d9364ec1b76d94b041d90ca01009a1394f90399ded8f18e13dcca832d94a014ac221524eda3109040290c8c1075310804af0918021d504126d723 (cond (Nat.blt j 9) 0x49cc9d43f6e0a015635eb56b5fd1f86a100c8722040321c9010fc8728054f00325c981730db7ea6b05cb60ad4c6810fdb72807b6e48641194cc3f6d8a01c8fdb6a0402e588010c8652805090cf169c04e90fdb988052d09994f59cd6f5cad9468100b652204fe83f6d4a015a2db5ea3b04cc81903e400bf1251a94b71b9083a88fc79d4c006eb0bd0be1241a84b676e17a1b80bf67906400cb864054a14e8188186c72d729db8621905d5e7008652005f858d16d14c14b8cddbce1ed94a810b116a0053200043fae1e010e47b3748652a05cc428c289798021908010cb84280473a93403650d4100d953506dd7652c1b8d954a043f6a550864153d6b10018690619fa90c82416af005431606e17a92c1d65ea4b042a31f594a816ee00c953f0df450b64328049888f04b003690d4112c0be0a23e53f1c7d962a05ba804f80704fe63457e5a652c0e10d4c9a9adf5952810e12a007f20fb8f89ba81d400ef0e8b75d64b041f7593a8ec13eb15b9cefc1c805eb060bdbb1bc05e98c4db05907a04d02b10709b9b7e856927833b658864106080dbc9acce586f90eb0f83710ff060ea95439043f58b41e7fa8c42413e70606e306100dc8cf875bb01799de01e81ec3845951cdcac4dc5d58b01f01f43fb6d6010617d036645dbc02e18dc145788e1550cb750804842636e33aed9320906e1b64ec1 0x166e72e660626275418f03218ca011fa0c85428050a18c281286dc392e36992810fdb858043b6e1e0100fdb95058b7236e5a8147d0002995141a6542190590a842c11ef0018e05686390c9654805981c818c97e1ff40298c4c15f1f699681062d58d11a489ffb684241fed631907fb68c641654a10b0595368ec1c74da3b0401d50081c7ed65a043b1d020101da0b00c7544058dcec85f45b031d0820143700218c4201728631a04c7a0062f4031d490118ce765bf92c1fe4310904042a5e30f91b80c75428071f659681c7da95a04187d0e24251b40b91300f847fc7d952a05de000628c02a50c41623006431307aa50c64100a6432041861014c8182b6794f80feb98805ae01a81bdecc03b6e5c14fc4f05241bc00cb97005af0895bd9824384fdcab45fc388c1370b0221edb8639076e3a9ac14217795fa329528631a042f1e883fc687b6e15241b8da95a06e36996813f713f0a81711726720ba6428042d807a357c5761f923110362e3b977300a321304ec989c0525794e15e87dc3f6e1e0187b952a04eccded5f8b843f6e1a016ad060913b9dc1cd819438654a842c15665be67c0fdb64804dca1ee8ca8100b964205562f060b9300ea43505a0fc8748076e7a92c10fdb54804180db9dc199d50ae86c11616f65a2013e1de93b07b914e406280187b061e5cf03fdd91d8032e18a014a9)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10bb4ed0619cf061843618ca0107d5e662d37887b962a043dd9b9c81a894cfb65486417a316b7f51783f000ed8650723fb5a810fed878043ea1f6552814e8161061a80061d4adc3fb6e60113001de00372e0412e62325e42b601cd8186b7a64e14c2c0182f0b10af004321504183a00863240418332780cb8708047d0ac9381780186200c74240418770b3c7da94a04a885942a31b0548c6a15bc5802c98e1cf12c4ecd5098c2c12714b61711a53b00754318040064c9fb56e82b92d82c47e44f003694d41c7da32a071d7692c1c7da54a048a827bf4b066b1610a976d3b6162004bba9508641c7d954a0403aa55413b47696ef01f9dc90192b4af060a418002194d410064310040190c48106b73d6a9675677074310804210c42011f906190ab886ad6bf6611ed085310804021948817b34241a91ef1be1ee0fc060b01d1b84376d26ec7d964a059e8006489a8caa8032e1c8176c76206406842e1768ec16805a76f8063fdcd01899b9a80a9d8e01b40218c8810cb8328059d8196749f32776879df1d980321d081874ba3b052841823303b659601fed93190484ee1364ec10f20ee36596812251e747f010a0c428152bb83d91b07fb644241019bd8e7b6fea6c14a93406e9063c19c5cc535d98d8a49e0566547c964da3b05446d3323699681091d86f81e01f48258d4a4a601b9818ed4fb 0x4036e610133941bd97fc36e1d2010db852804032e1c01066a12b94c90a1fdc6526062d0b9c184ace592e8ec119094384a949e007a3062e019a863c642803f01bd4b049dadd4b818a80700628819313b84ea3fa2a435be5e3c9ddedc182919490ee9f2f3962ba1b0418fe7ea26e43f4610eb3b374c962a0507f3062c3fb6d8e412aec8db65a042f0077e0668c18b35082818246f406a5271226b23f527f07b0f75290628c3a18ca010b96ad6a973d6bf4a67e5179060cc9a51a050b4462334102a43fa1d2013a33cbf5197a3f71a8100eb549cf062a4680062800dcb91042ecd85fa80777062b18c0eb1488187c064061d8028c85415693c4c574f75ed6a014062e3aa2d4801c83bc186e0f00ee061e907a9153d8eb112e5fa65219051063c3b6fe9ac17bb0edb988048f90c40065d818a67716e7065fc800dc76505c4f90f46a43e72713a3181b43a53ec18750ac6a067c7306b24797b816c06098823c43b0a7435439c8edb6a061f194a810ec8748053ea1ee55281061ec5c8076b0628019706244f60680e50619039839174f40ef67f061c18061a819790c7632805ee9354dfcf849ad15f7062bcaec913cc7db96a04353c652a31b045e13a59c0037c6bd00a3103044851bdde939c39994ae86c11ae3f2c7db65a076ffa9a8172d01d88ddc96682ff1f75ef0629cacde88bf4dd5ec82f0183b) (cond (Nat.blt j 13) 0x12dce42e5482014ad5a9da6520904e84006099a95ae01f82902f16c448c680192137b17f064ac6d0218c82012502019a306685cd5a99698dd4b333064d16c8cc0b982e403b26101103b2dd201cb8ed6b0586fe42302df25968153d4a7fed32090407fe67d1775a90648c2e18ca0106194eb1b84188af96a8192c428631a04ca87f42e99520147e066d1c9deec8844c84f0036e19411ffb8da54a05b8550a8c6c12e44e54e3cbed96a04b880064ac19fb0e257f17a062b03726722738060f8e944b42150c60140a844d87001929067e55ec18660e057d178575336683ae596010cb965804e2adf214a810ec8528043060e0dfcb27cb85da4b04313072512601a98ca8196c67972866f46f85b964a04bb89e5caf6a150e41cbed98a07b3f6a28133503217692c1dc8543907fb690e410b9060b919dc800060dcbd02150ca01121c8d965a059905b44905060acdc85cd8f88fa95439045cc1efb2fea6c12ad5e55368ec13c067966ada95439042ea54a013e60ecb87804cdd22d33119d0019d1989980036e58c1479db96439043b2e620100cb984043e18e10e098cae36e550e41db854390432e54a010f1148b05918fccbcac8eb95a0723b6568143b952d31b045009f3f68c424100da31305fd8ca7fb4c4241da95219043fb21e01436c8ea95a0407a9062f99887063edf534062b82984dc1d43958 0x1a654319042f47b10ca842c1001aa51e87f4062e8182c060f8db0684689694690ca80061f4196006aac1d01a018e56f84361a742c1a807362806688021cc98113c1b83e922a1f52210065436041ab1069912624457f1e9d6b1ebd9d3b690c6417e596e92c1365965da4b044806bcc063a8037219415600ec652804700b964604036e50c1db9fa4b052f0633ec8ed96a054f43a3b3f6da81015f4533b0b51b107ab8d943a07b67e92c1003a50da1ee50e814b1001a726e62f760d06a841a34a94310904010c40c1060a448994a906c10f5123334eda410904f061ec6cd491112362c652da1b051dc18b80cb56385da43a0428d801bf54851d418b6066f045c2883995943cbb5be92c10f2c8ed65a054842e11e41c429c28806fa85b943a0494a51c1bc3bd3fc0065f0037298c14731ef46d17f062c018666ab178431ba0b0418f53be90c424100fa64507b6fe92c1ed8fa6b06176d0e810ed8528040060d818f9068f4c5e1064eda066c9ef9d99b854b4e8c7906bc6c06ed6dcddbf50c4241064c01a6b00a6434054cce9003b591414744703a84a04764683ad462da43109041876ea6fd4b0452bd0763ac4700a785ba43a0723a996810c8531804030cb0de018e73b44687a17290e8100182b5b6064c01a390b763280461271a406494dfc3802a0197c142984c50d4032e5d013e25663b807e6f7)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1622066f019a12bf005420205db2e0e814d7e2197692c1064f11c48e803b619010ed6528046942a10b0614a842c13741f00edb8680418351fe1036e50a010018f9231943ba1b05976e52811fa2241eb7cdbd4a0c428101ddc186f2019a85605f27f50697f1064a41a11c2610c42410770cb8438057d97d002e1d04106c9d49419e3072061f819302ae5c0062f41aeb1f91aa0b966817400763220419bb067842c829c1a2106491442d064b018fc48e063060cb1db692c150c061a5fa4187b5e40054311040150c4c1063f458419a05ffa90c641537326a943209057c0e9418f306f231066c0031cc9012e2c7d943a04b83b650424136c36800edb6504036d888127162b941a040062c08063c07b01ec18f80a6197240290c4c10609418ff067d10810f82063ac182d22f065ac8917a14c018650041818fe079067ccffc2918e489c8cc89ba90c424106b8c3f6596012f0001ab206ac03063ec1d819f03fc063c418f30a1636066c002990d8122e5bb5bf62b065988a8182853d5a72232270622f10641f506300196c062a5ce1d886cc1d10e06d018f107f634066b829479469cd060a59c09312e818fb1bfc86da4b044dc182a4bf1e90ee3690e810018a6069cc18e214196037d060f842f4216fc7c8dd2e0f686c1008531304036c3a4060e54900731060887ad9a7fb6906416fc1b22320b3634 (cond (Nat.blt j 16) 0x11f206394b801b71501b24143c819614b10610c75208057001b3e2bd2bc065f42882ac18af061b4a06dac18e363e06394af82841b6f4801d90d01481b2100b8645071dba92c1fa94319076a50c641064e81aa2065f1a0bb46e1b692c10790ed7528049cc8066889a41bdd76e52810020659042b546706d9839c1af9001b34064bdef8a2b2065ccacc2841863187a82c519818b7062bc18a7db863190618ee86c1065d49d803b698c10b3082a81d02b418b8561067a09b49dc187a065f005a007126c065ec18790019ed068fc1aae064a8a0086531041b3506b9818b7060e4183563a2c1c01c419714b807b0b0062eca067c08061fcea16a01af8062fc02190d010683f6007543404563c62e57a062c4192d065e46f81d8c82013ef07f06c50197e065d9d72e0e814aa273081a2a0639419f22f5618c1a6dc06175e3b122d7c187323c062060019edad5cecf064e0006a9c1a38062c41ac02150d0106bc418b6069067a4e8418b85a1633074061e0010c844100542150418b2060c019680a74af06af402a195c1060ac182d4360c63108058c401d90d8162200c643404192256d46506432080431d0ca01065b0197a073b76da4b04b062e419fe6706aa730dc8431904192c00cb8460610ee86c10cb432805972e128176cb84a04196d065c71b6e128147d3a8c7edb4a048f6d0f686c10018655f4 0x1064ac1929063dca911f48e81f819eb5320638cb3ef56e37c0cb86480419320639819f4470068e11951d11cc19686ff6ef06ac5ee4197066d18371d52010ec7548071f6e1a81c7edb6a054a40066c41e71d768ec173f0688819ec74c832a04b9f20f686c1001ba0065e418b9064854a019230742e3063bc19b76a406c06d066b5ec05101927062ed19c3219520167fdc86319049f819e900182506df4b8018ec063d969caf83001a312f42eb064859f119d0d8bb1bc00067e819e42a006388a84ad4006c942dc1a8ef9bd186a86a66fc0698824aa063edcf148818e33bf4819c3d419a7001b2406ac4182b5da9c1bbb069dc1a610043205041a2d06e941ba90683bc44ef61ae50e8186b643a04900dba43056ccd17dfa43209043bcdd6e5b692c1b96fa4b04197f1fa730227db6ea4b0489c19ba4ed1310ed8658061b6d0e81001af91419af06ab1e3b21cecc3fcc67c06ec01a6c0688fb690c24100eda45043fc44a50feb86d43b055e4a94be9ec55f419b44b52e12e45f7001b6806bd5a3ae0cebc867806eb01a68101abf63a152cd28c4c95e21ae90e811a75a1001af306d981b68199d81baa0699819ff06de44b802a50d0106dd173ab4ef06af18dc036a51414af47f12b12e5a05a257c4b94ec4aa4e657a0ec8658061b290e81001aee4ce9c23a84eb0639092e106c941b7200193b0c1afa)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x46061781b36069884a94cd2d019bc6e9068e0f068d818819b8066f9552006488b9c2f81ab1069f07b01bd2e03a1bc52dc19419ac06bd43854a10b052f0bb43fc1c8bf1e984001be9061cc1ba37dc06cd01a60068d019ba6e7068d818019b66e9067801a2c066f019f80687a5548310a05db6e4e814b92f92ea323001aa4061810794b9506ac81bd3ec18fd4f812573806b984069dc79d2cd2c82064dc9e9eb9d88073d7c18a20ba310805b91ba8b992801a01a3166273a2018ef06bb8cd81a270668ccb41a2f5302e40639c006a84186d73506b8cd06c393e018fa3d2e018fe6d3d418a052b4ac122064881920550a8cc02dd50201062bc32dd0201241a241d3c53c1d8418f4dc9643905eb019ff5ec064c41a2d864ba3b0432190a01c86da3b0403b68cc13250689d4a0cd404e406b95cc53857adaf59528cac10669400c18844ee063c054ae063d1106cc01926da6543905ce17a139d1d13a1cb93841ae2001a75061ac180010c40814eb063b41d9042014aa063c0d0f40a81fa53f062801837066b018e006489c952e5cd41ab11d390196c0b8540805391c800069c41bb34e5061c13ec014c408134e0c754080431d44201546310a05e9c1a36068d10e41868c76da3b071db64ec1063f803b2dd010932701bd2b6001bab00a93230419a1065c419eb0019a4483a0a8c0218c4c106784192d 0x1063a51f9cf9c882c82d4b06be01ae506af59610c681067c8197e06cd41b65067d95065b83190c601160c6db94a0610ae86c136606a943fb61a01c5d842a07613a8ec1001aee06d801c30062e818e406385406a8c1bec0689d6e82985bc1a2172e069f41d0032e19810a6067f1cc53ac9bc18c1c7d061841a3e7eb0b82f67b33ae439069c81a2206890488a8ccc81916d52d91d82a5195be4180026190415ae375650a90065d41b3c067b610b686c11c1aa60fec758045b56b899c1d90c60100ec86405932e4e810ec642804000ec874071fb612812169c31d0c6010c76428043fb19601068b41939c6ed84a043190c201001bed06a901ef1fb61a81001abb06cb41bfd0629c18ae06ea819f45a7074067a9bfc8f51071ac182f068b1ee5fbc19f2068f10c41a60009321504024c40c1071067b8290b884e83b81ef1d7a8ec175cb93a041a7a069909f48d0d80cac03fb1d017a83342fb351fd3a90fc0261504143d06eb48b84da3b05d72e12814f10fe754804193375ed93a041ab906a90c8c18333f4b82d91b041afc74cb82a04006c80add4a10c681658432a041ab2001aab06fb4187706553507612c4ff2e94e24b6064a1b06e9d72019019e0066f818c19ba6eb0606ed06ce01a38069903064b10d2e1b68ec13280742fe7a818006fac187506aa4186506da818c1d13801926641ba54fd) (cond (Nat.blt j 20) 0x10a71a4577066e81b2c06aa01a3e56706e95932e0a810aa06bf43fb1d20173d2241ff001b36071e01ba806ec02b01ce6062a81a6f06aecefc1828061bbfb68864100dca2304e072e81b7606a941832071c98801ec1f03b01a690ff33d7fa3f5066946d45a403618d4173f3818274bc3a737b00b8633042a402e14c417293af7316e56a556f068b819b043e0e86528054e01b23c86d93b061b2e4e8186ed93a05cd41abc5eb06a80dfd884bf61f2d4a81b52d91b05cc43b6d52012ed542b91b04bac1b75874ca2b040071a41b790f23307ed07d072dc187b069e0182520183b068f81aa847d069817cc3801a360bf068f06a1dac1b41c2506af01abe68e9520d7a4dec3f21b6e4e81001b770719c18f10bd1a6068e1d941ab40ab0f0068e82f81a34068f97c41ec1cb5061e41a76060e41a3c06a991eccb9fac1823181ac1aba0708c1abc61da4e8d00eb4ae72906b90c9c5101b7506dac19aac4d862a042da18ae86c1062a40063b81b74071901e01836068e41aa34781a30ba726324d86ea3b041ab40ba068c1d941a3a5ed0ec068d81cb1061d41a7232a7e77ff00b9435041981ab506ff81ab74cdf8b4a9b86ea3b050e81a3273f06ab82950b03941982e55a8eec197c0c543180717619281c5db94a07176e128107f00edb9304957900feb95041b3b06ce7fa4c42417e627613a4ec1001be5 0x43d0c7b43f447b5ed32872c081b6742a7b25b956c06ee8182600196306efc1be9194fc192f1087b37673f313837630182106ebc1aea1ee0f306be8b47a5ec32772b5ab654ba3b041ca447b370064d81bee5fa0e24293f4366736ea6543904d84d99384006498db8193406fb17e0dc01af725ff01ba87fe06eb03804904d41c7e573537061e818a606e810892dcb066bc18285e93602ad6bc3f2568eda64390418216ff06ed4182d5b400db0193206fa97d8db81af51dfe81ba67fc06ea82f84884cc2071f15c54d4187806290d981b7e5664204b50608109819ad06ed13f418265ae5b34275e7060b13ed39cde1c98006d9c1be336d06b901af419fec1ba91211321e817c00dba330721768ec10eb0d3b84ad1c81a625e46b90e95630ea7fd06ec56c01a663bf7232b6421c7db85a0407ab7f912206cc8006ed01ca406d842e01cf212d36b060a108c78c3ec1a7b069e41a77061d83e818b6069c41be462e06b8d2b81ab34b80618002e54d410626c1b3a0c1af206bb81abe5ef375c7db95a04399ca95f81d0ff419bf4b812662806b001bb106cfc1a7c641ce5073801b7d007653104cc81ba006cdc2d01cee062c81aaf060f01a7762a06b8c3d81a731293671bf1736203e7243b6186010ed8628044c46bc28402188441658a10c681068e46b91c1589dc9d88eb86c4dfd882e0b686c10a656d))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x519819f206ca8bf419a60fb6b50fc2f45a35ae2ff060f418af068901bf1428651a041b772ea4e22e9001979152c9200fedb304184183406f80183606f903e04f05b41cb8068d76e4c4241062c418e1062f4dfc1bb93e557f3ff2e9060e41bed5ec0638cb9dd852fc19ee2e606c9819a2001976071bc24af7c183206ef94a1fa019ef0679c1a3347337e062c0039e060c41bbd060cc1be10f506fd4196766b1419e8069f03064ccfcc1ae47e50db932804a363062f12ad1f9f980065cc30679998dc060c41bbf069e81c7506fcc196506c883cc7f8da47d0fec193d066921ee4ca81470531068bd695f91dc92a5a884881b2b00196f071a87f1a101bf10658d99cf8c528182f06ef548c18395242c9081a263390cdd01c2e57b0019703663f8064e9bb8006fac196d071a1484863b16e16460182d06eec18375f81fa009832104f8002e18c410ed1313a0064ac1a223eb06af0cd4dc01c836e59601931ba0b041c286b76bf32f062d43b61d20106c8dcc94f4182c3335b25a506f80fb96fc006f941bed064bc4f920609c1bb55f2081af8064ac9cd8fc3a44b4df01c2806ba019e633d062cdcc4ad9b95afd4f16c55c4fc41b22060ac19273ea06efd6916f8fb40071847ccde050d8e3f6e18e41066e93e93e4000fedb6050d0006fa8dd01aeb06becd060881bb01281391ef5601c1930149768 (cond (Nat.blt j 23) 0x172b951a0419ea00706ff00201bff0070759001c19b066b00606fd00141d30004074c400c1d33002074d0006ed41c272361ea1a03be12b074061a4186706fdc1bf30645d4312a860688819fe06ac81b3a6a167706e893ad2d45c56f418f30639c1f0186f064ad6f81c2343e3fa1227bd5e94f300edb64079ff6da81061bc3a489c3f9d4a0106e95d7b6128143e5ef001c7f065fc77c1bc186406fc84981d60538061b94e59f01c6906c9d8f418ec06fa198832ed6670fec9880419690019a4071f45536537104919e81b25063a81be606d061881bf0063b8186006fb01aa7071b57d01c73412f5d16817900cb87704ba0bd5d2e58a815f706fe00699dc1c66065a44841d3b2fe6750609ddccba8006680c4b9069060f81bec1200c19f17a6061a026fc3a06375b30718c1b2f00197f2d2e03fc20739c9063941be1068060f41beb063a419f022a0668981631743ed5a72f106185da57d01bf5001bfa229066857287067060f01bea0fe1621733b10c18665ee6fc2f42f36273ec5a6426061803fc1bf45f3061b0c84206cb41aff067fc18e82f9571001bf9073a56066060ec1be90fd1723b0061b51a0bfd6c0bd95cd5c018e70089c197f10720194183a06fa019f306a8c1b2b4b3091e4b47e06ac5df04b1ab01b35001bf70739c898197e18190183906f9c1aa23e656e505c0eb8186b 0x1067b81cbf06ae4eb0eb5af988c1e1de0186a6b36310ceddfa80067ec1c41a419ef4b06f17ff6220c9652805dd9de0fb81d64060801cb93f06e606abcf8993fd766001a019c1bc32dcca0106efc1cfa06bb41a6f069ac187006bfc1ba76ee069cc1a235ff7327b6591d81a690edb84805000b76270579c3b2dca010edb72805a30906ac589c1862060a0182662684b652a04d901c670688909d4c6815ba007420206df6a5281b7d954a06a550824106fac1a774282ec2fab7d943a04b9c00626418640699c1a636e25f37aa06498a94192084b962a050941c3f069d0196106fa16ccceedf69528101f068f1ad48069801b7806af97f8691fdc1c2147e063f40796068edad07068fdaf81b7706bbc1abd453fcac826661a37f0070811f418fc015614750068f9af41aee4fe2b12c3881abc72b531a044068dc1a3946406dd4625ad019200ec8728057e1bd5f9dfbdab4db1be403b2d90114ad8ec5fd006419e3068d9abc3b61ca013b86f006680183200f48e5c1b64141ae8293e01a3806dc01a3443f068c84063ed7d1f8d7cdfcdafcee83fa1ca0100fec8404030f06d85cad8c681068d01b6c06b9002e588811c3b6d8a01067c07097b9ef5fb57b402c1cbc063b9cae8c68106fc41b2a0c0285066e09068bdab93881cba060a81b29069d41976063c818ee3ae06fc01a29951a30b0432e58a01)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b41a3d4206767eb46f064e41ce3076061b41873062ad99418c036cc4c106106ff41a7939f4a870d972b31b0419580cb974805963d742931b04325442010b2dc95439041a27729541a050f99528c6c10719018313b7087420806e7695281429510a0432e50a01001c69071b02e02c01a6206a063060068c0fcd9a5ef91881a4187e59347c541bf1069b5de01866feda3090436594a01068a0192a072d01daa00b6531040294c4c1643b65ca01775433067effb6d4e4142497ba31a0418a97a50c97108041a43e5c6e8c281541c36542b71b065f6d52810029ce729510a059468c2c1002a42841a33441a2150f918e9eb57c8f9e56e8c681b95d31b0419ef427002981f81a26075f01a300a16113819fe3e16377ac4305dfe1fb86f41aab067905c93ed09819e8729431a04a001a2e0a407c07f0689c1a2f58f3019fc3bf6357aa42e54186a00d43130418f707285e9cef41cf0067fc036a554100da653069974c6c16ec069b5ca594681065fc295c94325c82010ba97280432e5ca010c97428055066fdf9f6950824143e070846e40075c41e41e01cc1c444b42dae1e858a8519be4f1c19f76f7cbeda8a05afdfd1da0ef594b4c6c1001d81d48181baf074f01aef3ba1419ee6b577e62700b8722042e1c82012801d480816f16ba7ef3b8001c26067f01c819f506a081bab06badac01d383b6 0x40181d3600606aa40184a1a9c0144a5ae80104916f001c5b00192f80152fc0101c35003071900081c7500b0801200f80fa0fc06fc552c1c2d0c1db4075ec1ca5071f4fa0fd56d02a81ab12b1074d1e81ccdfb01a7e069f01b2b0e60a9061c90a0545bfed321ca81073ec00f60f8069b81aa90f90fe213070ac959ec1ea01a3e069c01a6a070dc1a7a063981f07a81b29061c060a873f7f07e87e67ee3f5060902ea5c6010b7542804b6ad009721105be81d2d422a92d31b041cf67e6064b8380b422001a6906a8d17a30c2e994a01737078069c01ae54326e7003bcf06be01ba8070c01c7c0698de84006a80e2c1c2343b00d63120403b58d41081d6b069b1b8d0b800f20ea0f3069d83b43ac1869061bc1c207326ed7fb0db872805a8c1fc1d247727700a0729069b81b7f06ff4ef5fc9cf56a02e01ca13e0063e01abb061a80250c4c13f97240fecb48043fb1ca0106bead3258a81c75ed3b04183f073a54f5bb000eb0ec081a6472b7f467d07976c07a06d95ccc0071f01a6b0c1e8032e5d815c1aaf6a9001a730e10e9076fc1de1071e81ec1d16524669071074f01a6142342467a7ef473071b01e8193d0739c50d0b9aa14cc7f018ef2a2068c48a81911a41d50420106abcc1c1c6f060f086ab340069a8187500eda3504183e06ffc3b01a62732001dbb0e50bd069943801a6f077070) (cond (Nat.blt j 27) 0x10760a006206907d06c0610a307f3bd0ba54180485fa07aacef41ba93e73fc063b01beb06381dd84d4efcca4197e42a52d423002074ddf840079e81b227c1e96f41caf06fcc1be9133065e81c21761001d3506ce01c82841e41a1e741fc1d01a2b068bc035948817be381d270ba5428040355080100a9547043fb50a0120197473b0c24247ad422065884b4197e065d8f854958b00061079c41cc1a7953f5f00638c1ba0001c41c9707407706c06007484606eb5cffe9950e41062844a969f6e7e9ac10649b236e56814bb954ba3b042e81a720019c1e6b06d6d206bd56ac1c7006ef019390b90f3068841a735ea06de818bd062ec2b94e5cbd9068c2c106e9c1a6e1252ab001c81d27401c41c01e697b1c4d652a041d6c07ac80150c901006542504ea71f595281c8d654a049843071a41bb56ee0699032108201143001919065915a849450018d8069b550a8c2c106a8818b80c03d60616c1a61062f4321d0a01427631a0509d44281064f02f41c61002073a0013c58770189206fd53b99f994a842c1061ac1baa076b81c68064ec1939071e019f3073c1dad6d19b418e100b06b9403f2610100a13d0076202040204f43b001c4d801cc80810070748c01c4cc321cca010051385f00041370c87208040084d57b000d17e00034ddd4010706c9c01c1d67008060d001c18350083803fb6c81 0x1003081dc1820003067ec00c56818270030e309ffc0141e801987fc0074c18b597b52c100506047b5950e41003780359514100c0c1ad50b94819600a400c8744041fc0087901aa6002070c000661838cb0b50e00678001d4c5017a6007510205e8c321c420187ba31a0401132fb5944241007076fc01c3801ff27fb5a81005065b001019a3005079127004078068bc00c1dc5ac0081fc1ab1002982c41d41d02d82e02842ac80a91af0b00b7581cb706edc19ba06ec41ced51e06fac0150c0c1074f861019b3066c59e15815b01b74064e41c726e1954a32b041a7a53c1021d0c201076bc1a800a20750b307e066d90681be7074ec1bad072bc1bfb06ae01a81a72c4d962a045b41dad06acc04500aa7ba2f7066a01d7406fe41a70002c01b900af3c1801dab440358c40100d6514046542069b41be206fd8184190a88006b0a90a6344fc193c081bf576b06691ed800a506a075841b2d1a7301fc1cc44c01950c4113d2e306a9802594881062cc1b234e906ef01a67641d325e10ef06a9c3916601ca6002a881a406724a2c1ee20fed328043fb54a013e0d3e541a0403b551c10819a8066984ddeb8196c7b70040c1b3c)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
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
        exists_eq_left, v565, v873]
      cases h 2 3 5 <;> cases h 3 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v565]
      cases h 2 3 5 <;> decide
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
