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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,true)],[(1693,true)],[(2221,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004fc1d084201004f419084201004ec15084201004e430c84201004dc2cc84201004d41cc84201004cc18c84201004c414c84201004bc10c8420100d00edba50403c03b6e1410040670044800d300260012112400dcb8504014198015a0053c01100034c0094003e43f00372e0c101c00fda840406803b6a10101800dca86040580372a04101400dba8604048036ea04101800dc98604058036e618101400db9810400e500cb9840400e600dcb770400e400dcb730404003725cc10000002fc100da87204006e00db9630404403e6194100f00e9865040341a00366194100d00f97650402c1900365d9410090af00a976504006300d876504006100a87650407d9009876504075700987630400a400cb8550400a200cb853040000003f0402a6148100e009875504006700c765404006500c765004006300b765404006100976500407c021d940100000007c1009874504000000af040365910100000003c100876470405001d9518101200765440404001d950810018c02a58d8100c00765360402801d94d0100800765320406c02a589010040076526040000002f0401d94901017009210204054024840010130062102040440188400100f0052102040340148400100b00421020402400c840810070032100040000009f04000023c10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x45cb72a44241006e03fb6a201009e03fb71e01006d03f6a1e01006c83b6a1e01007fc3fb65a01006b83b6a1a01009b83fb71601006a83b6a1601007942ea61601009a03b71d601006c82ea5d6010068836a1d601005802ea1d601008e82ea59601004f02ea19601008843f1d9601007fc36dd9601007f432dd9601007ec2e9d9601008d03fb71201005c03b6a1201006ac2ea61201008b83b71d201005e02ea5d201004a02ea1d201008a03b719201008802ea59201004882ea19201004802ea15201007e82a5952010078c31d95201007842dd95201007e83fb70e01007e03b71ce01003d02ea1ce01007b82ea58e01003c02ea18e01007c03b714e01006cc31d94e01006c42dd94e01003a02ea10e01007882a590e01006ac1d950e01003882ea1ca01003802ea18a01002f82ea14a010068c31d94a01006842dd94a01003e036a10a01002d82ea10a01005ec1d950a01005e41d94ca01005dc31d94601005d41d94c601002b02ea1c201005c431d94201005bc2dd94201005b41d94c201005ac1d944201006842e884201005fc2e484201005f42a484201005ec32084201005e42e084201005dc31c84201005d42dc84201005cc31884201005c42d884201005bc1d884201005b431484201005ac2d484201005a4214842010059c1d48420100594194842010058c31084201005842d084201 0x1536210a0403a8436210a0403a6435210a0403a4314210a0402a2fedba990400ffb69da4100216c00327e00ba87604032e37737adcb876904037b378dcba95904027bfedb859040377374dcba949040272372dcb954904036d370dcb85490402fce987549040269dc865490402e0e98654904036b368dcba939040266366dcb95390402f2f98753904023fdc865390402eee98743904023bdc864390402f02ea987643904033adcb54390402e698754390402ac9865439040337334dcba9290402e62e0f98762904032d330dcb85290402bcf987529040229dc865290402a0f986529040225dc864290402ba2b498764290402b2987542904027898654290402aef9873290402ace9873290402aa987532904027098653290402a6987432904026c98643290402f72f4dcba9190401efdc865190401eddc864190402a227c987641904026298654190401ea2eadcb93190401e2dca93190401e3dc8631904027827298763190402709875319040236986531904026c987431904023298643190401b4dca92190401b5dc8621904022cf98621904026826298762190401afdc8521904023e9875219040224986521904023a987421904022098642190401a5dc8321904023498732190401fa98632190402a52a2dcba90904023422e987620904022c98752090401f298652090402289873209040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x13e164ba83a0403bf54ba83a04046f876a93b0404b787a963a040465875963b040463874963b040461875953b040427865953b04043d874953b040423864953b04043f439876943b040437875943b0403fd865943b040433879543a0404a64a3cbad92b04047e4a1cb8d92b04047fcb6d92b04047dcb4d92b04047bcb3d92b0403bbc7da82a0403b9b7da82a0403b7c4da82a040424b7d962a040422c4d962a040420c3d962a040421876a92b04046987a962a0403f7874952b0403f5873952b0403bb863952b0403f73f1876942b0403ef875942b0403b5865942b0403eb873942b0403b1863942b0403ed3e7876932b0403e5875932b0403ab865932b0403e1874932b0403bf879532a0403bd879432a0403f6437652a0403bf876a91b0403b7872951b04037d862951b04037b865941b040379863941b0403af872941b040375862941b040373865931b040371864931b0403a7872931b04036d862931b0403a93a3876921b040369865921b04037f874921b040365864921b04037b879431a0403b4427651a0403b2327651a040378b7d960a040373875930b040371872930b04036f875910b040335865910b04036b874910b040369879430a040367879310a0403b8365879210a0403b6659210a0403b4749210a0403b2649210a0403b0547210a0403ae537210a0403ac546210a0403aa 0x57b32fb6a281015b17a97b72f6a6281014b57af2f6a1e81009b769fe5ac1009af69fa5ac1015e761fa5ac1015d323b65a81015cb1fb65a810034e100ba86604056e5ba5bdcb8d96b04056c5bbcb7d96b04056a56d4b6c87d96b0404f95b7cbda86a0404f7c7da86a0404f5b7da86a0404aec86da5b0405b25afcbad95b0405aa5adcb8d95b0404a8c86d95b0405a9cb7d65b0404e95a7cbda85a0404e7c7da85a0404e5b7da85a0404e3c6da85a0404e9b7d985a04057dcbda75a04057bcbda65a04052a579cbd965a040528c7d965a040526b7d965a040570b8ca95a04056f87a965a04056c56fcb8da4b04057056dcbad94b04056856bcb8d94b040569cb6d94b040464c86d94b0404f9876d94b040563cb5d94b04043ec85d94b04043cc86d54b04047f53dcbda84a04047db7da84a04047bc5da84a040537cbda74a040535cbda64a0404e4533cbd964a0404e2c7d964a0404e0b7d964a0404bec5d964a0404bcb5d964a040526b8c754a04042976ba84a04042775ba84a04042565ba84a0404b5876a94b0404fd87a964a0404fb85a964a0404a9875964b0404f64f9cb8d93b0404f7cb5d93b0404374f5cbda83a0404a4b7d963a0404a2b5d963a0404a0c4d963a04047eb4d963a0404e8b8ca93a0403e464ca83a0403e976ba83a0403e775ba83a0403e565ba83a0403e374ba83a040) (cond (Nat.blt j 6) 0x54815e04bd0f1192196a52c185a942a0402e19481b7d865a07b65086410fcb6580458edd7652c107542080401d509015632d4ad9068107fed864190590a442c10b8642804032a0b700b8752061d6a4ac153c852931b0614a506c1852a91b041acf0763ab75ba93a06152a4ec106487a943a041d4c82010754328050ca442c1002ad0891902b590fcb538043f2d52010cfd88a59981802dd842012a00029c68d1802a54edd8a8154b762a055894e05171eda941907b6a50e41632941b04791c00bd028458d0e828c02dd91010b76428042dd90e01e9642190590a4c6c196432190428540b7432806d769d2811ab874a93b05254b763a042e1d0a01054320805d0aa46c15d8001ccb990b01d51a11e12e9798fa839caaca214c94c25950ca41653942b05c0b7543807b6a50a410b87538061d6a52c1001b0afd2843800259494142406d3e24b22a3eda9219047a802dd89014e247b6a4c64117a0b76328040258c84146b0096535056e0f92594c86410b7532807a58c8641ed932190419c4dc2c42d4c820100b5324058ca442c14e1eda910905d4aa46c1875a93b042e1d4a01001b42b48b594a4c6c1b5c872a052e800aae96532905d4ea4ac1682900622cbafe9b040522edbfa8b040520edbf98b0405f6cbfed8a040539ecfda8a0405375f2cbfda8a0405f0cbfe98a04053becfd98a040531 0x42e188201b7d862a05cee18a8106c0096201058cd8a43f1d0a010094207042e610aa46c106b1f90b8420804470fec02a4c9c149d00a532305b3306401a3865a91b056f53a53ad3c4aed95109071f655281954321907a55086412761ba56c1da6e95b0480a787da64a042d190aa46c1005e50ca546c1642951b041d90ca010af864a93b0401641742802a54c41642930b040250c0410aa076430804a80013f57c0b9532806196a4ec1eda953907b6a4c2413e00ba95480550a4c2c100eac4e05a028d1d5ba96dc6c07d92bc02e195010b865480480b85408042e150a01654910b06595086410f65e1862a91b05d2e18a81004fc4f44bd29869df0f80e80b86538045e12b41a01fd7841bedf650e811b773b542a05d6d50e810b543280578c2c3a50c86410e60ba64380769ba52c107ab7da65a041ed94aa46c10e9004d09e89f8025908410ba9428041821aa50a81b7d942a041a4fe4dd402e18901864a91b061aa552815720095423060aa50681536ed94109040219504158dd890b852080549904281004983d81cc2a01d36a7952c12a52a12b35ae57ce543219041cd94a506c123b0b86328042e194a01eda9549061aa54e81235532941b054ac03600ed13713b611918cc3f2d4a0106306400b85220402e14c8100b85420614ea4ac1854a92b0515f40fed878042063078509c95b400e50f5))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x44e04982e14ca010ecb5280402a4c541389e616a50e81853a91b045d46e41d4c4201075431807650c4241f94310906590c42412ac0f90ec85280769be52c11f401b908b47f42ea442017b300a921505798c06b13847c7af63000a9415059e48b0fa03b218a0100eca840481f60fecb78043b2dce011ecfeca949041eff6a55241fda94390432a54e016ab33812562f007c56f00259504112116efeda949041b0cd57998b0489aa1a9019f0f618a8167b61952411e1007f07b002544041653910b058d42f4ec849c59c01f93a9178642d00ed86539041ed893a54c864100795dd45f0025884c10148149d0c68157116b007c44a82e190e011641666f40b84328046e7613a4ec1fe9321904042f1bc1ec0fedb78043fb6d6015315391301ec1f400fcb74043f2dc2010fcb728043f2dce010fcb748043f2dd60100b870204ee561cab49c43f88ac7f4fa45a839c2f82c0025085c1158ed8e58dd8d6196a4ac175b862a05d6ea4a810fb46c07a4a86bc07f0ea3f10eb07b0e9010846b94b47e1495100b873204a9c3e08942e02a89ad3a9cfd8b01d802a194410e97305e75b7345c1294025040c10ba943805ceea4a8174ba92a041d9042016606361c5801adf74ba93a0578fb6a546410ba9538041ad4ca442c1541d0c8201006c4498dcc3a803f31b01a023223e00b87420402e1c8814f54fd06e (cond (Nat.blt j 9) 0x48d48907234599f89b0d85454d8c031509012dc853b14add8681676c3db52a0404f60a462e653941b0404ee2ab63427d7ee22c6a01fd1fe643a92b061d6992c122c264307c0d72c0d990cec99c4fe96309053905007ec18dea442695c3b6d4e01b5da64a04066b268c3d872a049ec0098ac9d1ec90d07ac182d162108009c58a89cda980194c84122a28ec8e89c8c7b88a53d4cf18ec7c87d4027f62827167422b66c2e34e80cb543804ce952e18a811f0720009643504f1cc98828cb0db17bcd4b8009ad2f98caa46c17f262326c42c7bd1fb621229f963219047a09bde84798cd47f47a87b07f14c9d86c1005432605be90add8681247b43150ca011ee1f01f22fbc5da74a0432d0ca015e6edbf97b07b6be5ac10edb42806d3698e81012c47910c9d86c132b0b8743804026b26f23b6667c495012e16b0607f20615ec6266385e05b82391753bb6ee6ba12b3c9b47cdad0414306200a9425045a07a9af5bdc8906e4c1f423037c068012b09b56d8ee47c5aca1caa46c10ec872805ea87a08d4c8c7ac6e02dd906011b81b91e90b6f96421904f146edbc9bb088acf21ca810eda758043fb2ce01236228009952908bd6b86e04a06ead721d2811bb0fecb58046f08943b69d201232008f52808ec3dc2e150e010ff13c45f8d25bd5f75970ecb758042c45d81f5b91ac87a14aea46811f3179 0x52e81c8ca8190cf8032d950116977e1f3f96521904893a59486412643672720b516c75ba94a05bac9a057ad7a916cc3d852a044fb2ffa5a812e6fe943290418802fe0b31e81e91ea00bfd588bf4182f0693216fa56822c1b91ff202e14c60106e00b53120432d4c601062c402cc85415ccfccc402d4c9812357c395db49f87983a0cf03afa50c42411e21e300be1bcc18285612251bb1b24aa653a91b0440c2fc32d4ca010e232c014e0a881f8d849e002f42f2060915f5191d8c6d1bbd4f48846dd299e2f67a177d77916a00cb73404032d4c016e354a52e06d0edb73804707407577413fb6992410a00ba6428042ac006a1b91750cb7538054dd90a8100cbccb7e594ca4107a00ba5fe55c90e5ce06a5dc84fc490a9c032dcc816b176d6e35311f51a20ad6af2ac436fe96219041902821ea50a8172d0c032dd5012fb1261ef73c7682241071802e452772b6bf7f452d1f117e0a956d4347331a40670cb53080419d3cdd9899bfa5086411fe00a875507617a52c1737c7d852a047f805212be5f900b543005fb5ae00259514137a36636c3200710cb430805e437610a05e36c861a90b04a51ca93d54ae1868167f2c02bb4fa2b77fa6ac6602382a97e746922000b76120418630618402d885415f20e117500b762605bf41b540063207052061a1d89d81ce07f94f21ca810b5310805a88536d)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4b8c03a037007300b54340418af0e93a100eda9505de5dadbfc5cc5c8192727e0774ee6952ea4a817ec060a8182023d06a76ba94a049acab4fb972272e01281ae07900cb752046e032dd4a016f325bb4cf8ffa10ea46c10c9b3b6190e4106100ddcfec7c5cc82e1906012af1e62ea16036e0ba9328071761d2811a41a2c5d842a05f90036237242ba91a05cb02ecdcffb6a4e41feda90905daea4e811fa2a712a1f5061c03fb1f6992813f532f0c74328043e83f46dd0eea46810fd0cb742804150c4201631a90b0509d8c68100cd8d99ccdb9c9984ec18ef7d4eea4a817f2061d52d5ed089521ac6f64f722d432a91b043dfe50c864117400f9845048d4c9d906810cb7328047322edaf94b06d7690e81b7da43a043b6d4a010edb758044885f5ec800f61ba52c17ec2fd16e015eda85aac7c7d865a05ea031d50a01527641a04ae4bb0033432412b2a21362322a3659432a05a99ea9e908c85d317618a8116f2fa2f6da9fe4b0761b90ec1fe4321904032e060f9ca423ea577122187c530a200bf4cb4183d07732f7283dab848848418b61e71f0183c91f5df07b450b0601ad22740b1005432004ae594ea4ac12e706207f7ae7b47b0060bc182d1721732f52c22ed0bb0a66de015b5bc4bb829c1ac38c853a2ad26606a7a126900ca4be418397240fd1e30ee0fe062cbb6a482412282376a9 0x5ae1ea97ed90e442c13750c54308042e10c201470843a92b04043636e3693803b93e77b02c186e537061c8187600654370418e57fb7b377f7677333ba2f35ee6a76ad06495aa7f6a486410fb0c75308043f1d4e0113c75ba64a057e07f0800c754404eb4d8a6150ca410c74308043edd8b63a5968177f5f86a90be2ff01c99ca1950c86413341237794246a70c7543804447f73a00fd029869c290a9001f80623795376e80fa060b028c2a803ba1243bc7b5063a82b5c6d98d88d4a8182927a204f8186708b9d5017f0ee42b018e9699894a418282791c186662247562e6f41233bb5f51802a191412ab264222078263841a90b0570780742f9d943219041d10a01e01e41e81ec1f14ae106811f6060b003b45f7557c029d6063918f54901823274138060dd4ee18a81061818a12d5bb95943f4ed4f2ec1e423a1662f732f1e5401e4806b6c02a1d1414320b87418044fc01d0c44143b861a061cea46c10f638c9d8428100eb018bc0c4f10d2df6992811390620650c1903cc4f4513c017b4ea818ba166468434325138064006310307e58c42410f047842b861a044e003a65e9060a418b662f4f67f52665ef5fb5386f91402e1910140af86d84e0ba44c46dcca5d6e1928143442830cec7847d0be07f9c36236837cfe931090501b61b145fd005e543e062c89d48b81881a48b42e1cca01269) (cond (Nat.blt j 13) 0x44a83a918d0949f806a34600638c01d50cc1065bd585d52a4ec13b747e3b90cb5428043dd52ea4e811dc9618ea46c1010e90a9e85b8526623e1650c0197f7e7975421905d52a4ac16018b34781d4e951d8ca8177054b863a0432d5020137d6632f33f93e942d1eec4d872a0406764230620fe47f4cf83b6a4ca410c7532804f9c04344204304c18bf069777779065bcb4764684381753bd58df8cf4ba883301f86383b71ced1680db0dd0187f0629cfa4ee5952a4ec13703e560bacbb0ef403b69941eda621904bafb59502412eb46000a862304efc18aa2ec2673f33ef24042a3fa771773470065a50c85bd03783370b86508058c4ec0188c062e0ed8b8c7c43ccca518419267743fb3340af0b20a636236d08ef4b9cd84b94cf4ccc042c77146000a8535040321d481775832a91b043061f1d6e0ca815aa4e83b401db11a7a5950e4143a7af2ee3613bb2c7b0d3632bf654932b04b808d4187cd85e93b0713614a8100ff8fb9776576776d7e531b950008654504019501c12b67818a906284946243416137b6243b8009643304780c3a2ed9432904c9018f77650f0c75d94b04cb4c931f69968132d075430804cbf6bfa5a81061b7fa50c2413a93341360f300f918ddcec0190c9417ba5418785612e13752ca0b87548043543762b04dc1585dc99e803f03e06b70b86408041adcd9d8963a3 0x6614c8641c4d853a04192800c4324040766060b801950941070526310a055098c6c11260648c51004a74340a73660772bb06489d6e18e81c4d862a0761ba4ec10018243e3430073011c8ce1bdd9524c2c10608804707e70a334187d62e3ee4727ff08cd9bd59e05f49011fdfc8288c7fe72422b52373806488197c3aa471064b9fa057682f9083f042bc01bfdec4ca831d90a014a5011f1cd418ff53e0f80f91236227a92ac063b44a8047b46b6fc2018327fa734063f9eb001d90981063a51b04c5fb41f5bfc8993f9ba5f8418776283e8065dce9419297e317736964ba93a04b9032dd42010ff2b500b8646044b19cde91d610ca8146000c7644050a418e60fd1b447d3351640ff13d011d11901941dc19230ad6f57bb7e70669018880054324047fcfbc2e818f652342773c1f80794263e13721f300a9414045bd1d0ae0abcaf10d8b88fec024c40c15732fd07631080717619281ed8631904046d7b40a6070063f1e6c197d7fa29fb92c5cd9bd9b897fc18ae5bd062f0cb46542761b047c018e760ed16e19e951d8428142f42900962170488ffa5842414615806ab6a846628f84f8d5a818eb24c12200da7650552e98e81eda6319040468434464540321d581065edea81f019818f245ba002e1d4016e969b8c69c18595250ec16694373af3e85b1062c080639023ea6273b62b137a3b3)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x15aaed952190590e54ac1013f53e53a43a41862064062f1484ed1706180192420015084c10609c1a7c0659cc910841a72062f53e81a6e0653304bc4e00b6068c04d818a54ac7e1062cc18ad12b1382daa06bc19a76ea742951b07b619464130d8cd901d8c82010c4320804182dc4d863a0407354f2068913d9388031d4d0112c0e17018b64f30699de3294b54b90af068a44bceb002619541060e418b34f80ff062c418eb060dc187d065acd4a47b9853910b0418aa062904884bdd2e14e810cb740805bddbb51d018a42f563d429065f0188193c701934142eb1361ce816a00608ff6a546410c7320804cdcce004e94b90629018b6067dd387b61886412f1477964e53b04ceccd0018c8081fe5320904d013913a1c9d2d01871064fd8b01963062a53981a3a44bf12a12b028819fc06894182d0629d3b0dfc02a19541060c8d8818fe00c6512041a73069c403148541060890800319498100c852604031d498174b852a0419280648019240cb743804df19b18065ad12e56b0c4d953a044eccee0aa5468166eda9fe5b0429bf94c8641d87e53b0404b67fd0618c3bc2e419650a7063066cc18b3061b418354a83e1067cd71a10c75408043cc3f1d52010cb754805db9b945a0bac18365bb73047d49177c3732f400c75240431d48201063e19d4b1c2e18c20174b863a04a22816607f0f07e0 (cond (Nat.blt j 16) 0x11f20a072d363066d819ea0b06a33646290a13bb0a2632951b042890e428f61b94ec101ded4a14e018a10a3063ed58018fd53a3f3064ccd061fc18a737037137337437673e4bf37806af019a72843f93ae1419b73b0067843f1cca010621e05e3360065c91c0f871f654e813b601495bacfd5bece853a5ff92f8e88e8cfb0df4e80e90edc19be014d1490fd43f618a011ceac19f653fc72a071f619281da9f53b04ef0077252f4ff3ea061e018f2537061d818f453136836d7354b636f06acc197e3693a23671019bc064f1aecce0f8cf952e1ca5bd43f1c8201c7d862a040066fd3c0d84052b76e4fb141874076063b94cc18f052d06a844e8f9819367ac061c8187a062e01aa9635dc75329071d764ec13bd7a0066d8eed2e52c9df81d9082016ac0638c197747d3346ee0669c19a33710a43643324ec0149dda819bc0678d3dc1870072063a94bc18ec529069f44d8f881932061b818b400c9756041cd6e8032e54c133d4e90c1aa37e63b932f3b74ae0f477a3a06a9062da10a4c6c1065cc197f6ea0a001d9948d49c1b818e8525069e41c0ced39c3841a3b161061b018e652b3be061132064b8186a061c818ea0f348c060c8183006a9c1c81972065a8cbd0b0b3a24623e3064f9bd46e831d08201546dd0c9946c1066987fcc93b61442413a472b851a07a5508241c3db72a06df655281 0x13b72643b226653d26726501591285cb138405735631001950d81062e418bb066842e19460157947e6a74bf015c158019418b7062e5fc42ec197b064cd0ad5e02065f59f1090de9f9d3e5f95089cc0192b0690d39419ef015bd4fc1941ae9062e02e81932577064d15c4193042a065a818b6063f10148982d043bb08fb9ce548c18384f63bc3773bd067f81ec1f018a807d01ec54f818fb0c18b7064c55d81ae417d062d419a976006bfc025440c1067a018ac5210e906bbd0b419bc01ebc1ae217b064b430669dcf81afd0679c18ab0e806bb9c8819bb01eb95ac2d9098182e065f0192c062d0ef450096513040254c541066919e41af84a2009521504b6bc01ea959d4dcee480b2422060a81978062c0192a56f062b844f03f35c3428061e01afa0c7410805cc93b4e98ebc1aea060bc19b5426015954d418ae182c0192856d062b10801828065d80254c4414ed3f0511f428818b3064ac19e3063006421304dbd1b023e24230cd9819e8014c93d8182b47a063f40065f0184f847d95c41d007a3560530242acfec196b5418a7062a41ac7a463e4065ed1e41ae4066bc1e453b2421066fcf8c33acfe9510904fd93f40066f4fa17a97f0031d0901064e819a46f1014b14f110a73f7ed86529041abf066a81d10b419a006288d9c19819761148c18a4063f958c192053d063f01936062a818e8)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41a4fac19210648c192922306706406200942110558194ea62b286464571db652c133823d063cc18a1862a90b050c431d8820176b842a04006b996d1690194f947f418fb0678418c18818544ac06084df01a61182a418fd1c7e481a41a3244065fc19335a6063ac193d13d76b843a05ebc01d8c981566068851c805a1062066f9c068f829818f8064907e1c85acd594187a06880fe03a93d82f48063a89001ae25b05a0063fc184f847e418f7066f5f79d6904e16224b04a87fd3786c1a3d00986450429018f826610c86411f30094321045f45f1d6e10e811423f36e0061d4192b1f3016ad5edc066e16068e0ef028018f2063f91cc9cc9e819fc062e0192a1f26ad53f4f00b70c532080418e3c5d863a0407eb53f22f1bf57a0169d83b80086427057e01ec18ed063bc18f94310064322053a4edd984c946b4192457722a1eb06381d6e10a81843a90b043cd4990c28101685f892852066b8c063a018f0470061a87a019206fd067e02e9d4a01526431a0489c4009432507b650c6413af5ef015f0d3ad066a4b4747e9364068a41c418e50a9432805d6a50e811bf16a015e418e006388025085411274681bf46a065d419bd73446e066fdaf0057756747716f2019a40065431041a2306b062f418e97bfda942190538938c1962063d9bbd1cd391df498c19e4067b019e64742f54fc733577 0x14f6653d5a017e17a1d064fcd5ac06384b062ec19ed76ba92a041a665f90a84280ec066f8018c8481069fc1a7b863a92b050f45990c00190c0815bc543910b0539d0fc4edea7f950c2413f54005e1065c819ec0b9543804fd53c42ea54201017b96f8196f4a81e64b17f63f55750b8530804aa53d8cad88c05ec441f4ff43841933064ec19b3112bc196f0772354bf336233466532641b057b419b6069d01a70062a9dad3f18f5773b842a041a394254aa5b43ed3292b2017a56e4e07a3fa063f01930064c8193806cc018ac066f819bc5eb5f1468068901b7a064a01b6b068e12a50f45113e8206cf419e44740c1a742939939403bc4f5060c405e75b70783f80bc066b819f2067892f074bb069c01a6c43d3ea422156bc612f017996d81dcfdc18f943a006420204192e2818a8066e17b419ba5e70ba066b0036a50c1353c51bc19ef066fc5101a6d069a50e8f9cffd1a361b952c15ab466fe54209052d84a805e15b10723f2064a118d2d50b418260a8066b805e05b0064a419b35e806cf01c4fc41927069ad2fc3b118a1aa50e81432950b052cbb6a54241016f16b01b4fb418ef0b10648c1925064ac192f069a419e906b0c1aec066ac193f5e45ae063d4182f067c419bf0658431d8ca0113f06591ee5d8c18ea7393f367156f068b13b16950d58b4fbc9a493ee016e96a819e706806b065) (cond (Nat.blt j 20) 0x402a18d4156bfeda6390499051b6081a01814cd3f195230018aa0684b974b832a05fc1cabfb64ca410018e922e0678dd98063306466306b992061fc010c84c11f0401ae10074324041bf42e4681aa2fed9219041abd7a00cb410805906b3e61b122a7c02d5048144b12df698e812fe065d01831068a12f1fbd48002994d4136867e36701c639061effb6996413eafeda619042e994e010ba654807e59506413be00a7613059e5cf4d8019ec36101891538eedc8083bc3e40188c187650c3418712e463562506dd81a287a37357e557f5bd33f18ee97857a49887d99cccf9bfc73bb3e301889363206ac41ab52ffb6a56412cb8cb8819b247e2b547a253953b1952a4ac1f965429041b313bf5f16710edb54804e3b14f95ad06af56ecce6d7698e813b452c863a90b04362e5fe0b7630805cb40066cc5e0af47d005f96292bfb6a4a41feda919041a34067f13a98a529919c5b1edc1ab6532a91b07e54c86417f9edaf95b06a1be56c12e4b7da53a057883b6dd201018817c019690659c2c50c41b6f10193106ecc1aa1062dc31d90e014696277ed864a92b0569405ed065901966069f018925b10639900638019f0098940069ec2b419630840c1b704281a3069ac05eb0600658905af06390e062f81a340ac067d019f62cff01866017a9f06584f5ae0638cd062f42ac01950cc106db424a4 0x176d0084321057e006a30b46b30ad06ab83b16cd5fd5d8d945070957dc34e4629432610b04fdcfe9bd8fed0d4dddd9006a10b20ab36e72336300a86410445a33e1153e9bc8eecbe892fc37237536e20067f6af0b06ff7215725af0a936136000b754304cadca2192a42c15395a0532640b044b8edccd12f8da45feda41904db54ae9068136836fb5d943a0406fab6da43a04da8db0bcd6f4bc5becc99042810cb63280406740a5068ac1f8c9c1c26064bc18280f366606077a36a7682a02a1019cc291a8c1a2a301f4c981b2c0cba81a6e065801823665fed942904ec9bd13e02e55893f01af1738229019c418e46a10a206cc001d0c94106ca41b2d06de41c01e80150c9c1543742b0401d508412ac06ffc1bba06bb14f53cceb432dcc201062e18f801d0c08153200f985507e550c241019a01e59e0bec1c41ab9641c81af907b00b8642052a019818b30edb64804c070ac1b2106bfc28863a607633c4ec1e82f35360743108041ae406b8818ab06fe5ecc9fed9764ac10cb65480550d886c1019841c8706c80406bc0bd01a81ab249eac1aaefeda21906dd368ac10c063e06f062c419c1a19c19801a333b87be5ed27e6ba27d001b98f418b02f006606ab8e067067d86caddb64ac1064c41a232b347427c6b827b018ed9a41b19ada0629c1aea06bb8191b0652fc2ee287e59255a82e98ca01))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5bfc4802a15c41a300075426041b75071c03b980719c3e0ec0ebce856a56a8de98dd4c12e8472e0c9c08c5fe8b909c41b2b5b25fe5b93f92777625bb6322e263f426310a05ebc1afe54f898e9651f8407a64aa56b1c06eb0fc0eb37efed951907fb654e41842951b0612a54e8106bf806e60f76f60e607f403c0ea0e9ca9854219051e41ab40e8196c01ab65745a900f9655041b2f06c87e54c8241851a90b057d10ae146815f04a24797e101b803c5bc03801e4a0ea3a20065435056b89a1cccad57b91dc2f1efcfe92814c9842c136843601af43b8dfcdf8dc01af85aaf965439066150c64162c72f07706bb0abd8a1faddf7fb64c641831a90b04eb9eb54ae0c681003a0192e0648daa41a3e57e06ef98543907e55086415a201ad1b903942f81abf32b0fd0698d790206481a981a6506f9819733bf06cec06b30e46e30bd06c067d0184ca81aae067e81801b325a30c1c2c3a9114901b3a20afdeedeac206ae9dec4d989c06b26e00e36e20bc06af43ed5f1694ca41a6106ffd48c1b3929cd17896b802e188810edb628041a4dc94e8e53b0cb320805888cae986810f432c3f40a65b14394615f743a642a90b0406ac0bd6bc0b606adc3d55d95fcc8c1a3b06fe4472e20a6380b83208044b802e10d0101aa42e92eccf01c25fed941907fb650e410096413057d03b01ab747e4a1001abe 0x4f8c1b3b4aa3a717976206cac1af706afd9801a713f726ddb64ec1191cc1873061941a200a906fb2ddb652c1069d4ffc43b41225e54e567763d5ea3240764318057a0bb90c6a42c13fa4203fe004f1ce53ac3d138c3c8072a13b3bd13306dec3ec4d1e8add764ac106ec18950d18913a4072813913237f06cd5289ce8eec4c41b790f9061d01b7d3e9fed9309041b8193182a931a0432dc8201061ec07241350bd12412e070b423eb134069941b81aeb37b01c8c19767331340bc12312d3e53e43b65a5071f01a640b107006d4633f957766e069a81c70066e02c01ca5581ba206ea97cd45be556fd38cebd9b15956e997bb7634e1398cd7d97b97fddd40369950108a90182e2f82ab5ef6662f6673592b81b3306a3f766f06b0697f601c844c927b94bf0ba5dcfdd844841acf8cf88ed1680b0ba5328053e060084313042ec24e04e13e82a85ec2f36704ab06cc0fd19b01a0199fcc06fe12f3b112706dbc3bc186a00b8420050ae0c6812297f006301bec4b001d50c413bc081ae9060582d8bb8188182a01be44a848ceec02a14dc14f40604f501bdc4a1c9c2c0484ee4489a151bd2e0e8406f61277360af1203b83b75a52645ba06d841b3f06cdc1b335614ea42c1120550ee146812374b50b0b4da53a06d3654e81f953109043f806f01217200f00fa5a23635f45bb53157f22001bbc1962) (cond (Nat.blt j 24) 0x10658c2f1d9c3b818697f7241ba0069801a76060fed97652c10709d7f83943b6d8e01658ae1068163b842a04fac3073f41bae2ad325410a04076f1a006de81839179431061e596e10e810b6426436001caf17e76d420501b7c074841bec064cc291eb41cad76f06e81e941b3000cb742041bf506bfcab45d81a23073c0406fec4d8b81d3194a816ba06ce9ede6150c2413b906ccd8ac1c29061b8dd80072adda45e9006bf01a2006e901ced3fc06de01cfd06fa0193f0b0060f4192f0a07a9072a5dac1b7c7a106d892c81aa073b77f0cb6528041bf12a906bdc1b3517242a06aac2909c432d90a0106cd9ad9cee14a8106ffc4073d01a71061bad9764ec1425310a042d42b0a005d1d8ca06d881aac06bd819fa0739cfd81b72064a41e9e8c1a7a735425073b49fc55fe5f5432510b06db6552810a00b262b851a04073f1703f2181b6e064d42981833064941d9df5dfc1a7673164b853a0592e94e81b64d93b041902b58ae0c681005adda170c44470ba6528044c00738169066ac90f116206698fe4ddc1ae7063e8ca4bf407371681370f02028419ec1c2dd50a0147a0801330f806fd007341657641510ed13413e3f50729cb62f7666643365e306dbc1936542a91b04feadf6952813b813f5e907e67b63601cc4589d84206798e3f2072fdbdd7d5ccd984abc801cc1d80584d0e913a3f23f1 0x47bde5b47f007095406adc1b6f067d81bb306fcd2d01ce568b6ad06a941c6b761296ccdf1dbdbe01ab500b43210771d50a4106a94036a48c14250ec8758046adec1f916a56b03fb1d601b5c864a05f902d50c201b3c762a0419fc06bbc06167e9068a1ed555ab7e706fa801950841069edcd41ba9281aad06d95a8c1c613e406cfc1bb9425950c2417620b74308041c7100b432405dbb6a4c864176e72173977667c0ec874804fb9d52442c106c8ff6a44241b4ca93a05e88600d071d9eece7bf2cc067f925a17bd06e801bb006f807065b5c914981d6652767b254a01bfa070916c55d15d4653f6e50ecb548055fc2e1506017fd7737711a4738678070b168c1c68070d9396d321ca817660fecb4805db5df5db9eaddb15d40067e46255f1ee01bab00b8756041c38672061d426f6260068d95c15fd8940141c6f18b06599bf41d3f4ff52000b9626041bf25a956956b067f00141cec00877f00706bf40181b2000506c8c0101b3c003070f40081c70006ac1841cba06ca5df01b337b40c36dd4e0146f06889dac07781a97c1cb806c9deb81b2b42b1a106fa45a418e41a210193006adc1926068ec5901bff12776a061b0e95fe88943069841a63073e81ba3136067804d58e44cd90ee0ac1062941c363a3001c296bb620060f807751a671eac1b2806e905fd0dd0a01d29381bf4065ac1aac)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x10ecb748040282898b40242843b2dca0100707f0ecb718040141f43b2dc20100307b62500307b061d800c182b003069add8c0081d6a001a69079060a9fd81d81c97b0182806fec1b01aef06fcc1be1641ca96e30e1341cb514ac5d9c1aab06a9c19dd5e17780096323059d5ebcbfda9319041afd7ea1285e60b54208041aa60018260727f2241a01aeb06fbd7a018246e977e1990d2e8d7735bd7790064311041b2006be9789ead78ded1f9c19400717f0060901c045c76e74c1ca306606ba41bbb5e6060882062f1dc56edddd9c063b07790645e17e65e201fbc1bd7941821070901941ae806e8064ed481ca22ab5fd00a94350419787e411e997801c677b6001b41b9fb44005432205ea9789ff81c2106206b941b7d4ea3c2dc1c7f7a07b22a82419784b4071cf6a4c42417b4001a81adfa8d0b5071f41801ae306ded781ff01bef0c277e2a61dde8192e7a8001a4c071f0010c85c15be7fa0d6cc90064211041b2001fe81b019df987dc1983b61d601308071e1b06af81b7606f896edfdc1bea06b9018b1061b4a876a50c641774064981ca177e06cb5d8ff6a50641da94109044edee05b5fb16d1e8ed7218e81001a337f40601f11ddccfac3071cd6d9fc81c27581ab906dc419f806eadd89d8d6b1d981c7d071dc27b65af2019322c6c5fb007bf0664297e37ac5ad001a310630617be7f2 0x1067ec1cee073d81a65060e19dddfc1af0001d01901dc3bc3c0186e075061f81b23077c0589820d061912e1ee81cf511ca819ae2a106bcc293f6a4c241fda953904dd5ccc183573477c0729c1b2300184187b783b4186b0620ec0f24b54c1cfa5267b46eb51c950ac02a194c106c84ec02f81ca521c846d83b699201da6f95b04069f064072061ddb0619de0e8078b81bba201e2c06bd875227b07763e93f233e2370075326041cf5073b4f06e941b61062a001950801072c3655086412a1ea552810039018620789d9a916fe0b3078067d81a38073840061c438980e3061854078a2590c8241078941aef00c8635053e9ea01ba4181aea06ce818a1061ec1ca0072ab694c4241d953109061d294ec176e22cda95109041cea6f500186a0615d10bb060e90077fdc943073b41ce946a225874a92b042a8193b06db00061a0b7c18380bb7237226b872706e7257a9001813382e1d501867060dcc06bb01db91f30043102041a6a065d01b2b3b87bf6b006ce41b3b063073d429c182c74b932a040254c8c10738c1c71081abf06cec1b3111df4bc1cc80701ae8076d440ec8648041b3f06ba41b75071b4cec3bc06018616fc0ec8658051821b2a52817737781630050af063f00142b819610050ad066b801c1a61007069f5ab00201a7c67d008069edaac0241a7a00b8712040241a7867300c0a4) (cond (Nat.blt j 28) 0x42ac00e416d075005b038c183d003cc1a2e0018f90e876f0039c68c01680bf06e005a0c8800be16687a432a0400bb069a400e9061c800ba069fc0072164578002c81c590e546c10039198800b806bb80062ed084006cfda431904006a062e03d4006906fa00068d9543190401330661fa001942ea5950c6410018b10a74fb002981be30018afda952190400b606fa80062b0da0007e060c40062a83f80062a41bc0062a039c0062dddc80062d9de40062d5b980062d1ecc051c8800754b80121a8012005431304007a0a4074077062b829429c1d83fc484187e181ab2067981ca9061e818744e86ab0ab15faa1ea54a81181863074d81d24fd95219059e418bc09eb1dbdea818390ba6747ef060c1fb99e1fc03c1fc400710fc0730fd061ed3961cea4ac1074cdeddcf82e01cb77ad001fc3e81c418a90fb2c1879067841ca41c186f6a687a953a0447a87b50b5fda94090419bd531940b041cb7001a018a306b07e07c061d41b43d870fc4bf7e1073f19d9db8183e7a34350b30e97e77716750eda658059dc00660628c507c06b0f4061cc1e99d1ad01e3a06f98309e8c19018f9672066ddf94e0b2073e9e840103d018720043103041abb06bc9eb99e4cb42c019fb068fc1cf000206706dfc00690f0075061bc1e01d8187f069bc2071e99b54dc1b380608c1d2267d0a232b0619429419f9 0x40083482c400ca69edc00c1e400c1b000c9778003341ec00c19b2003075004281e401167ec0030ae00206b018183f54321905efdd0610630737e6002077940081940081e8009800c48d1820708c196a06fa41d73073076c5c07a0a006606a07785f8d600f311243b21520172e443d41c1f9df841b6e07a071841eb8076941aec091881c6f06ab81841dbf0780777c19a000f95432090478d807c005342881a018c02550c4107e06da9707607407ad01801da1076ef550c8641066bdca4c06b9c1aa907943d1e0003074f40141ea9005081c2b00607700507a800141ec0101ec00c1980081980074881fc1e8306de01be206fe0a0ec8638041da97c1ac1a38068f01aa84b7074cd0c81ae01a706f001e01f41c03982781d01a37301c52d9bc81bba06fc81bfc641da607206e06a2a0501868006294b81868081dad38c065070a43981b3a070001a55b81bc1979003e018e80018f1da9f54b0400f81700628c0170060ac016e0e4)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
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
        exists_eq_left, v1693]
      cases h 6 9 13 <;> cases h 8 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2221]
      cases h 6 9 13 <;> cases h 8 10 13 <;> decide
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
