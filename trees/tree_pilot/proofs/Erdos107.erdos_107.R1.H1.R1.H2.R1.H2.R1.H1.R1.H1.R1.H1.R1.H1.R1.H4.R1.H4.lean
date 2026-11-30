import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,false)],[(18,false),(1693,false)],[(18,false)],[(1693,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400bc00fcba40400ba00ecba40400b807e00dcba20400b607c00dcba004007a00dba9504007800dba930400b000cba9604007400dba8504007200dba830400aa00cba840400a800cba820400e800ea9840400e600ca98404006800dba730400a000cba7404007e00cba720400e100d987504007a00cba640400b300fd9650400b100ed9650400af00db9670400ad00da9670404c2ac0366184101100b98610403c02a6184101c0a500d97610406802e5d941001b40321d941001ac02a1d941001a402a1d8c10019c02a1d8410019428c0261d94100000027c100dba55040240366154100700b985104006100a87530407c02a1d44101d076009875504008c01a073009875304006700d965704006500d965504006300d965304006e00a765404006c0097654040000005f04032e90810018402a6108101800d9645040000000f04021d9141004008754704000000af04021d514101b00765460406401d951010140098737040480261cd4100600d96370401003658d4100000037c100d96330403001d94d8100a0076534040000003f0402a6088100000007c10098727040000002f0401d9498100c0074320040280190c8810080064320040180150c8810040054320040000007f04010c848100c005210504028014840c100800521010401800c84141004003210304000000cf0400c84041 0x758c84241009da58c84241009d3d4c84241009cb94c84241009c354c84241009b994c84241007a83fb2ea01004ac3fb6e201007983f2ea201007903b2ea20100612d00dca67040145b40144a80372a5c100316c00312900212a007f06e832ea6201003ec3fb6de01006d83f2e9e01006d03b2e9e01003c83b721e01006c032ea1e01006b83b2e9a01006b032ea1a01003b43fb6d201006a03f2e9201006983b2e9201003903b7212010068832ea12010068032e9d201005f832e99201002fc3b6d5201005e832e952010078031d95201006f829d95201005d03f2e8e01005c832e9ce01005c032e94e01005b83f2e8a01005b032ea0a01005a832e9ca01005a032e94a01006b831d94a01006b02dd94a01006a829d94a010058032e90a01006981d950a01004f032e8ca01006881d94ca01006b42a10ca01006ac29d0ca01006a421d0ca010069c2590ca01006942190ca010068c1d90ca01006842550ca01005fc1d50ca01004a03f2e8601004983b2e86010049032e90601005a81d950601005a01d94c601003f832e88601005901d948601005bc2d0c8601005b4290c8601005ac250c8601005a4210c86010059c1d0c860100594190c86010058c150c8601004d01d950201004c81d94c201004c01d948201004ec210c8201004e41d0c820100000013c100fedc4040000006f0403fb6d01) (cond (Nat.blt j 3) 0x4016f2eedba9509040332dc87509040330369d98750904026bdcb65090402e6dba6509040339fd96509040337ed9650904013cdc9650904013ddb965090402b9d9865090402fb339987640904032dfd9630904032bed96309040130dc96309040131db963090402b0dba530904012ddb953090402f232b9875309040123dc65309040123db653090402fbd965309040123db9430904032198743090402f5d9643090402fdd987209040221dca62090402efed962090402edd9652090400f5db932090402e9d9632090402e7ed961090400efdb951090402b42ed98751090402e1d9651090400e9db931090402bdd963109040322fed2109040320264dba21090402fefe921090402fced921090402fa0bddb921090402f80bdba921090402f6db721090402f4d9721090402f2fd621090402f0ed621090402ee0abdc621090402ec0abdb621090402eaba621090402e82a1d9621090402e622798621090402e4fe521090402e2fd521090402e0ed521090402bedb521090402bcda521090402bad9521090402b822698521090402b626087521090402b4f6521090402b2e6521090402b0d6521090402aed9421090402acd5421090402aafe321090402a8fd321090402a6ed321090402a4db321090402a2d9321090402a0983210904027ed73210904027cf63210904027ae632109040278 0x76ea10e4100e97729d0e4100ffb6e9d0e41011ef661d0e4100feb6e990e41011b7f6590e41011afb6590e41009cf6e590e4100fbf66190e41010c51be61d90e4100fbb6e950e41009af6e550e4100fd366150e41010b919e61d50e41009876d950e41010e765950e4100efe61950e4100d8f72e1ca41010cffb658a4100cff72e58a41008eceeb6ea58a4100cef72e18a4100edb6ea18a4100fd50cf661d8a4100cd772e54a41008c4ec36ea54a4100ebb6ea14a4100fcbb61d4a4100fc3721d4a4100fbb6e1d4a4100fb1097a61d4a4100fa908f661d4a4100c9772d94a4100c9772994a4100dfb6e994a4100fc7f6594a4100fbfb6594a41007d372594a41007d76e594a4100dc766194a4100dcb6ea10a4100dc36e9d0a4100fb7661d0a4100f87b6590a41007a76e550a4100ef765950a410079cd9b6ea4ca4100d936ea0ca41006fb725cca41006ff6e5cca4100cfb6e98ca4100ec7f658ca4100ebfb658ca41006d37258ca41006d76e58ca4100cc76618ca4100ccb6e94ca41006b37254ca41006b76e54ca4100cdb6614ca4100dc0ea661d4ca410068f6d94ca4100def6594ca4100694c936ea5864100c8b6ea1864100d84dff661d8641005fcbfb6ea5464100d8b721d464100d80de7661d464100db76594864100daffb658241005d4bd36ea5824100bcb6ea1824100bc36e9d8241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1421730b0405b05ea217650a0405e8217540a0405e6217530a0405e4217430a0405e2421650b0405e0321650b0405be521640b0405bc521630b0405ba421630b0405b8321610b0405b6216430a0405b4421530b0405b2321520b0405b0321510b0405ae215430a040370feda96904036f4eefdba96904052d46fdcb876904052b569fd987690404f5fed97590404f3469dcb97590404f13654e4dba9759040528467dca87590405264e0dba875904052453dfd9875904052253bed98759040520539336dc987590404fe537337db9875904052bfed9659040437dcb96590403334b2dba9659040433dcb865904032f4aedba96490404acdba864904042fdca76490404a8dba76490404e7dc876490404e5523d9876490403234a2dba9549040425dca754904047edba75490404e2dc875490404e0db875490404be4f7d9875490402f5db965490404e9fed96390403f5dcb96390402f1470dba963904046edba86390403f1dca763904046adba76390404a9dc876390404a7db876390404a54e3d9876390403e5dcb95390402e1460dba953904043edba853904043cdba75390404a0dc8753904047edb8753904047c4b5d9875390403b7dcb6539040432dba65390404a5fd965390404a3ed965390402a8dc965390402a9db96539040425d9865390402a7426dba94390403a9dca8439040422 0x404e3b95d32b04066c985d32b0406b5965d32b04063ebad952a04063cbad652a04063abad642a040638bad932a040636bad632a0404b4a9d632a0406e1632bad432a0404b1a9b952a0404afa9b652a0404ada9b632a0406706a9875962b0406a7874962b0406a5873962b04062e853962b0406636a1876952b04067f874952b04067d873952b0405f9863952b04063b679876932b04063e677875932b0405f3865932b040673874932b0405ef864932b0405fa854932b04066d879652a04066b879632a040669879532a040677667879432a040675659432a04062a758632a040671546432a040635963d21b040563cad321a0405bcbad321a040620639875961b0405fe637875931b040635874921b0405b1864921b0405bc854921b04062f873921b0405b8853921b04062b879631a040629879321a04062a327651a04066221a960a04066021a750a04063e21a530a04063c21a430a0405e45fd875960b0405fb873960b0405a4853960b0405a2852960b0405a0851960b040630821960b04062e721960b04062c521960b04062a421960b040628321960b040626421950b040624219650a040622219630a040620219430a0405fe421860b0405fc321860b0405fa218630a0405f8218530a0405f6218430a0405f4421760b0405f2321760b0405f0421750b0405ee321750b0405ec) (cond (Nat.blt j 7) 0x101f821f2a568101efa1f2d968101ef21ee5968101eea1ea5968101ee21d7b52c101dc2ea3592c101dbaea3552c101db2e9f552c101fa661f552c101da2eb66128101d9aeb59528101dfa1f2e928101e8e1daa52c101e9a1d6a52c101e91ef61d6592c101df5eee1da552c101ee61e59528101eb765bf8ec1016deea7f4ec101cfa617d8ec101e9f65bd4ec1016c6ea7b4ec101e8f65bb4ec101e8765b94ec101dfe5936cec101ca2ea364ec101dee59764ec101c92e9364ec10168dc8aea758ec101c82ea358ec101bfae9f58ec1015eee5f58ec101de661f58ec101be2e9758ec1015d6e5758ec1019e729358ec101bcae9358ec101d9659358ec101bbaea354ec101bb2e9f54ec1015a6e5f54ec101d9e61f54ec101b9ae9b54ec10158325b54ec101586e5b54ec101b82e9354ec1014f299354ec101cc659354ec1014e6e5750ec101cb659750ec101adaeb594e8101bba132e8e8101bb1d32e8e8101bda1d6a4ec101bd1cb61d658ec101cae1d258ec101ad215258ec101ba5c9e1da54ec101c961d254ec101c8e1e594e810148eea7b4ac101bd765ba4ac101bcf65b8cac1019f2e9758ac1019eae8f58ac1013e59e2ea754ac1019dae9f54ac1013cee5f54ac101bc661f54ac101b9658f54ac1013bd9baea74cac1019b2ea34cac1013a6e5f4cac101b9e61f4cac101396e5b4cac1 0x5f89ae8a38c3529800fa873804d1a046c00ed53505ebd9f403ae3dae8e995b0398e67200752100551fd5e74e10a75218053c0fb1dd03fb64e0139b9deedacd2a7fed5a072e7b5ac10fa7208069ee5968147b0a8654806a3fb5a810fa874805181e919d99ca9ee4ca81cb9ed3b0403a10fed988043fb656010fcb98805ae9eb9a99dd18e04347829ee54a81631cb9ed5b0400b33fd5335696a73736e500ed655058b87802a1c8601007621004c88c99883b594c2410fcb62805cb95980354c941a4b653a04591db82a1cca012f901c81c89e899e9ab32dfb5ac1a7fed6a043f2dca010fa7218057b006a5ebafd9b0406a3bafed9a040369ecfb98a040367caeb98a04067dba9fd6b04067bba9ed6b0400609325fb5ac1001837c87ed6b040060d6e1fb5ac1001833061c661fb5ac100182a060c61f2e9a8100182f87cb96a040060b61f2a5a8100183fd96fe5b040669ba9fd5b040060ef65bf56c100182a0618e61fd96c100182887fb65a040661ba9ed5b04006090183d987ed5b0400608b61f996c100182087ed95a0407fe87ed65a0407fc060d661f6d6c101feb21f656c1018cdecaea7596c101ccf2e3596c101ebaea3596c101cbf2df596c101cbf29f596c101ea2e9f596c101ecd896e5f596c101fab21f596c101fa2e1f596c101f99ffe61f596c101ee1f921f2e968101f8a1f2e5681))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x15b047a0863218045d41d82a590601008653605dc41c52a41d5042010a8541805058c82812f4ed932090407720608ad3594e8173313f060a4182d065b922332370963218048d01c40194c9c100b87440432e1d2010b8421804186c215a802a1500100a874005de9dd16a04c8029d4d813829cc86010c1d4019484c16e16ab0fb2b11401f2ffb628176552f2ab529cbfe98a058e88d2d361ce81671531620b04c8829cc420100fe1c89f89df1dd9d89cd1c901ede061d0607f16a12e128503f2e1e017fb7f12f30ff4e71ab00d93270692e14e81599b4bfd70a75318055c87f803ef163061bcfad13c87e97a36a75bb4237b74b516d7bb69e9c0355094113e13c7ae090e85f976f447c7aa007f42a1d0a013700a84218061258ca81849652a04e8578c0062c9ac0035948c100d6525054a1500d9527040358c84100d932104a9dc0075212041801b90b0ac802611e70f56eb0a75328047b818ed5e66b637c2a46403bf133060fdf9df85ef4afd2cc6ec0354c9c16767b8520849653a0451330f15829d5060126e546321a052ed4f692e58e8101f8441c2a5952011509079806e73b3725715e50f4fec3cde8db67f4ff3c18c8ace2caed65439055a8fcb6a053bc47b3075321804197b594ca4101a90034c8541005321104600d53120403b26be3aa4d5c03a9267619a2221424e61d3d8fc9de956ee 0x1061cc32e10a0110186c749653a05ed49d97e53b0404a50629c192d00ed65304ae82e5ee84e82a90f91c02a5c8601087421804bf1d258ca810cb974806e365d281cb9fe6b0765f94ac100fe65505ce00065a91ed9adf067dc025d80c14280a9732805cc6582c12ae06481ef91f0180ae1ea8c067c0f90f98212e06443236e12c00ab4c0e01a91ad1b31af0a95328042a148601060a4fa5caa146810cb721806df654a81d95e63b0402a1488100a85260402a1c80177436600192d46d2a377f0b75328042d51c12887c818602a663c009860304fbcec419e50a07a17b100532010401d480010a97208042a1c8201066a0cfcedddbddb403594d4122a17c1a217e00a8324042a14c2017e2b85d63b05d2a086810cb85480432dd0601070b7d854a0761798ec10119418e57b1061b418670619418614fbb4d983a0550af4c9c82c42c8c27c0a80a965380402a610015647b62f443e0a873180402a1cd010a83218060e594a81079ed6520905b94c5d48281839621a042a0c42010018b906184a0a42099c298183d2690e40648c1835060ed0e4199d9de958cd5ed18cf9c1867060cdd2a58e8184a963a07b65482416ee7ac7aa0e64322260e26ee1f54ac12f355fcbfd98a05c126d87e52b05b9c05b447e0763218041e819654bf0018b6065e4183852407542180418354f500d86530418fc24193b) (cond (Nat.blt j 11) 0x1cbfed6a069f2d9681cafed9a043f29d2010019e4060b4183d065fc2ec1a735c1a2c72556b2af2ad7f506006095fc4f8d08c18bb5ad00986510459c92664ba061905d8b1aa3f22880cb865806e1b4cac10c18e8167448a8fa02802d2e174cac1009e0d5e0382190c6014bb5290a862180404fb0b3069acf0689185632a77fd062cd6948fcfedbf42a594a014b216e1a23ea009431305facee42dd4860116d060e93d0484183200cb984043803ed4f49dc5c6a2e596817e0065a01868076330078436178cac10a9621804f0aa3bc141d50c60126db75d94b056d3b650c2414af0001950c415bf5b10bd0a96428052a000a509b8d3cd284300bd82903d5fd81826202a58ca010a522f068a9f9c018c84c17e44a67f0060b18d81e5dd9cc049c1cc9907d07e87d818b20a85328041871060ecbdc1edcaa5868174a962a041ec1a402dd09010ea07c07d01ff52e41f41a35065843b9fbd16a94ef3ff43123f062b5f064b4186b0609c19f742938f43b64c42417b22432e1c6011f912a2c18e9261063b52941bc015080410f9d65e32b040194c90106d0874208043e1ea759798ec132c4803f98d41494021ea4c6813e7271ed631090407f1065f12b41c5f8d9f5095306484183f067acff432e08601b8d932a0403b64d417a40609819a9450e124e0230061f802ea58c1064c43f01d418692330e9 0x110015084410e57301e60e41f90e35ba17b06800e6535046d4186b1bc0e53bf0e6015901b87c56c019382a80668c51018b22b422e1b72ee064b819241f7179066060d018240c388ed0395d2594a810bd0e21f952f015b958819a10c3faea201062bcac48ac5d81ac18c1907b8a957bdcecc4fb7ed1f73819251ad1f9065acced3cc3a4056c068b45d41a818818c7b4a916b17b95914060c0606b4360a86528047cc3ea1ca014f64f81e6ed65409047ccb9c6a402a1d1010648805670cf53f0651e8065e97b96ed5b05d81fe93c0eb07b805650631e65a5064b45b9b1e735ffc32e54a0163027c060a018f406ab81b95e0192862a34e53c00fed94043fb65e01067b084e9f2e5a810cb972804cf0025950417ab7bf1e73a57f31e6239132bfb5a81cafe98a0485978d7e418f5064f4186101a1bd5700648059520cb964804cdc96084c2a1946015f65ea064e818f2060f805391625cf0631ba56d063f57fc32e1920100ba867054bd5dc18ff064b59c59eca57f198ad9e4329952011b100ca96406a32e5a81403f2a1e01014c85406cdbc06986e8e8999869c4ec8065943fae62010cb9658045b96ed3b05ff40306bdbb06886d998868c19242661371032e58e013f966f085e81829063fc2f0052c1352b2ffb66810cb9848046ac9896b0192a064a05cd7985a802a1d0810ca8748045c9ae01976)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4032e1c81063c96e81a742ac452009653304197b0951002fc069e01878063c019325764c19e0061d86a099e58ed4ac12ab01b56a1ac0f606390ed8ef0ec82982e590a0187b964a07fb2e564126256f0feca8804612fca7ed6b04a0ca721804192c3fc0142bf061f41b215ef335065f4197f6313e97a35b1064a41aac069a4ac7fb550e41fed520904035950c13f63819be065bbfb54c2413b13a730800a96540439c025940c156512611d298ca81101924ba7ed6b0403f8564176066b80285ec39418af06ae85009065996d09b07bbfb594241066ad5853f418ad00a921207b5bd4ec1065fd0b4018ca16c0010abd887fb594e410096531046849942f405a657a066e41d86bc29019489c1f16e8196a6c18e84d6b0b065f04189c19a8185e802e61ea59281060e54bd4dc3e03de5d354ac13e80f9002848948065e4183d066d985c18e52243e987a952a04183627a015d56067ac1fc180321c86010fc872805ffc03f2a1010ca9728041e402419af450062f81e87f57f9da87c86941c8fd1ef1af84a0998321c82010dcb4790186d061a61ea4ca81322006881dc1bc66bb2631fa5b9065859b5af4321952017b83418e822e0668048c19a6066918d212994e810fc874805ac323ee9a81015d05f41c81a81ac50819661b41e1065c805670711f45b3064ecaac19a6207062d4adc8c46e8bc41963 0x4025948c13a02fa0f0066b01b2f849521a04bf43b210601065a18c0dd0014c84c17bf068e41a37068d61d294ec12786ea7e8d65320907f594ca4137632c06d00feb67041ebf994ca4151d0ca941806132a4e81749521a05e8c21d04201419320a0400a9334626065f81b210696340c29fb5bf56c10a1067949b418bf57d068ad1b4289784192d0688428d2bc006bc01964620067632636178332063c1fd8025d40c1623065ec1afe064e4a8c406da80194c8012240065427049a42801a270679d6bc192d1771a53f717e0019605fc620064d818c5d0a818b98c8bc01c02f0cb818ec36206af818be63e067b9a810e17f87d001d8c8811a37c19bf6ad342e4a87a654a075950c2416f7283ad94a014ae6403fad9416bf9950e41067ca9e65b061f2a52810ca921805ac55cc063406790c91fa17d8192c5f4066f0025d0c416af17056b391066c476effd654390418514c006afc19335ef6730c953280419b25f2064a05989c8c8018be0097533057bc32a5d20116dca9ed6b05c1d6945a65ed4ca8143afecb5390418a797cb52a07b27f56c10ec9748040060844188001acbd803594cc17b95e7063f57956bd4f5ffff594c2416832a50a010cb6528072a7b56c1ecbfd6b04f001b2c00653230418ec006542504ed5e13c066944d4006cb97f0d8819aa63e3f67b032000ba951056f41a2d) (cond (Nat.blt j 15) 0x418ea0ed952804183f654c24132e0620b96528043fb29e01065e32bb596810019e712d06ef403698cc10ed6328054d0358c82015311e500a63220402a5480106ffc1aa1061c5addacc1a63068dc48979d09d1b57f57841a755e31213b33bd4af068d41a2d067fc39802a5c80174a952a048a820002a54881068cc18b1531960b057997b82a14c6013b1067a44984a05069ec33fb591b550e582c15be001a631f8110a94c68146a068d80063dd3f47481a611f600a74310402908441467069bc00fb5280b95218042ec67733e36e70a917fb58ca4143e5b4069c93e255358ec10b9542804b63c1ef0034fd43b069bd6c40068b81d58e87b400f41af0a30f2fed6309057a98c03b53d01a6c03fb2e5a41ecbfd9b04eddbf40760061f82a550a0187a954a058c8794006cd43b19959a4197f6673ab06c9c2b4182b6e96a73770097513041e01a3606306998b903254860100952120524c7803e1c86013b100b965404025951813292e30ff38ad01a2365d532a04036d4dc1064e48749532a0463a833e5024b206a0720ad07f06d068e02fc3dc6ec036d1f60658d8fc197563d064d4193300fd635041f72dbb4ec10aa4f1e65fd3b041901980735061cc19f70ba6231b6018d98e8197063806b1b706c4b00a7064b803f54d41ecbfd3b041ba5f2cca8106e002e58c98d8d911068d3fb594a41 0x17ab143b2e6201001b3b0ab06af41b41a710c7c190be0bfa5b963a05ee8193207e6ea006b03b29d2010a60eca72805a069071e41bea52d065dc02e54cc1fecb85905caa54681138081b5e0b906bd1bc91c9f001bec59e842a5482010053207040254c80106cc01882801ab206ef819be071c975f81a787cb52a057cc1a690eca878041a6676e06da8b22d065c9eb9ed07cc7b5edb6e194e41dc8653907b3f662811ec0ec8528057a0032195810dfc5fb41c200af076421805b800006543405b91972e5281064c40062f1ad07b41922001aa3541c6550014c41c172a531a04406c841a6b06f068dc1b6d76f0c19828c2942e1c86017a05e26b05e4063e0006ee05c82a54c20162c06ba95c3fb654e4157b06bf402994cc106c069f8e0ca952804026148c118a00a8533059b48a8b952a041a3216f0710e87218041ab76b5435fed430904016841095df419b11661a3ca8ed6b0400ca82180432a14a0166576301af058c1a26068e81a7006cf01801a720a9521805606fb95f401d8c80126206fa418f2063b81bf42b2066e8a26574a953a041c280709819e90679401d50cc106a880255094100d543507b67d4ec106f801c10bc1aa50688c02a1c8814bc4aa5ac0ca8328052d51972bb662811a406a2c0138067ec1b3106f900254c941063980254c0c1069cc3294ca01177fed9309040194c0c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4183b3eea281eb9fd5b05fc7eb96a040229070f01c76069a018b606e91b626063a9a80186052606dd818a206df89e432d95201954d21b0418e6067f803b4c941b65ed2b04a1c18fc532549321a059ac1a79069d48c94acf0fec878045a7b3ee9a8165cb32a043b1952010032a4ca01874a93b041a7406e8800ec8748048ace110d16db23fada81865a92b0489c006bdf1fae9a81c8eba6a04a224079062fc076e1f506ac8ca47cc02a5d0815a3381cb6373069d402590d41068f01cbd06de0f853c8d99690cf418321632702e4061d86890d83fae9e01eb9fd6b0589031d4860118187d4b30ca9548040321d081063843fb1d201c7eb95a04007e1600f8741804321d0601131007b92ac18750fd001c20760009863304a858dc2a18ca01064b85d01fc7b832a1ca016af1ea4a7061c43e401e37685723a5070d01b20009653504ec001d4c9010075320041a6d06ee51cddf4efc6f8bd01b2d3bd1ab069848f06a89ed8c4de1cec19293ed3f36a16f3065cc300a8746041b203765706ec37501fee9f1952816f213e006f1eb41b3b32d539a4b953a0418e2fed5329047fcf9006f4064f01b22063fa9f25968100a7544069f259281060ac1973721001d01ca40669018401d4c40100532100418c2c01ae20ca7318043068cc1a2f4f74f94f166d1f4069d41b2b0e35b1d95f63b0407351c18033b9 0x113f4e5160064fc186b0609558c03660d410639802a1958147e06fc4a06bec1be53a9063dc2c19fc02a1508106bd81af406e80be8be528929c1b64a5b932a0616e4ca810ca521804ee72ba59681429e96fd3b040071f81c3a00965250419e10658d9e4193d6f306ab51b91b01aef06bb7b2bf66c133706fcb2a7b4ec15b106bc5afdb8596a4ca814730aaca7ed5b04032a1c01075084fc4c4183c47706f9018f0001b3d2e95c1c310619419b10c863280402188401c8eb96a044bee53b4ec1a8b932a06a2d8ca81474eb9fd3b072dbf4ec175cb94a041bba06398af419b2bfada81b65ed3b04006c9c1b21070f5b4bb0ca96480432a5960100ca96204ae032a58a010ca9638041cb200cb966041cf4073c8036d8dc14c1b2a0ca871804b801fdadc18793c19a7141ae506ae40194c9816a66a80720ca865805d72a52811c1bac061a818b82af006a018eb070063fc1cab06f9c1be36f1062dc187f064d41bb32aebaed98a05d32a4e81d9541090418fa0c741080402ea194100eba6204185afc03aa1801068e003b2198165ca92a056001cae1ed069fc1baf06d941a7376ca94a043981b7c0b9060c16d19254ca815e906aec1bb7001aee23106988032ea4417ad219ac38c9c80259484100762120431d88601060a9fa01ba806652e6a006dd96b8187606ad90f81d01bb2069912a97912889993) (cond (Nat.blt j 19) 0x100bdc1dbd071901862070d17d19f32a7b52c11ae001d7b070b81c3e1b806ac99d88a4182a06df818f226d2fb76800bd01cb1073d42ac32f55bd075b81d6123e6f176b00d94350419a0064a889d7c01c60065b01c682730ed06ba83b81e83dc1ec1c7806da8006eb01cb3072bc1cf30a900eda65041bb80eda878041cb900dca8705a071e01c7406591a83721d0e41064bf6e1d0e41cbed98a046d02c0ebc032a1d0177e0ca7548040258c9c106be8a066a8196206f070f839c6ba8652904021948c100ca8640419753365c19a50ef548321a04f066f80071b4193d071a5d2194e8100865420419f94c214c8601063800074981c63063ec32a10601071a0193407190d8c28018ae065990d01aa80678019e60650eb9658052f4db83b4f00feb950552188681fe963290431d50601432c7e965a05060c82810ec066c5d32a0e81001cfc06df41c73072dc1b5a33a3f52a84a000a9652041b603b90098537041b2d3c032a1c8117a0745f05e806288186406cd01b2a72c06fe8db83070816c818fc069c0ca5ff8391d72a1281063b5ed45b8189a8d2d81b25001cf7335072067f019282432a15201064fcd814fc8e81caf582b8206be40060d002e58cc10085212043214860116867d06bfc1afd323321eb6fd3b0723ad96810018fe6f6008543304fec18e37a30ca84280404f10729c1c6316e 0x1001cf8074f03c9c418901d703260c1b7e0075325041ded0769c1b79224062dc1c2f072f52ad29447272f506dcc0339076e81ca6066c81c72072b81da6062d81c2e075b01cb4005421304a8819ff06bf5cd419f94300679460ca941a6f072ec1caf36784a953a04b067d81b2e074d16904f04c04cc0073cc1c7300532060548d9b0186806ea01bac3210bc36174a932a04ce81c2b5a353753800ccc18ac075d41a666e0064d01a2a0ba070abfb4c824106e944fd054c8281749321a04a980075f0034c84c1953d21b053ec1ca406990032c076b41c79076ac1d2d073a4ea8ea42a1d06011f356a1e50708801d504810678d79c70729549019f3075ed4a802a19501a7b865a04bcc19a12b2654d21b050b32e3b5ac13a852506bf50fc4dae17b4ac114032407494e887b17841d623a106fec6f958c1ce1077c41b6506db41b63070e4cfcbbc1aa53a6060cd4c4bc1bbe9ee14a8152c2f206ceb2e3b56c10f84a3cafeb8a055a80072f41d210b7341c7b070d43b594a013ab06d80ba81d6a06cf9cf01dbf201be60a95321c1c3c005321204192b06ad4b8419311b70a41b91bb0fc1b46ef063f41b710c853280402194cc1b95ed3b04032195010a8001872736076e4fe81da11e36b0071f81b7206e899a19b878078402f82f908196d065c41d7c070c41c611bb67922c063d4498accbdcba41ca5)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x106ffc1bf153643167d6276294ab266070dd2b4500dcc1e2342e06ae819f2063e8182a7a64b23ff073b0dc58b8206fc0186439de00078884073dc1cf17234bc6bb6bd4f3071a43fb292010718989bb2fe62c156a5e906ed4036f34806a881e2236627710506ad819ee063d818267a27a84ae3fb073a0db41bfa5fe073d1d2a14e810719588d5a01bb3060efb67d96c176c00db0a141a7f077fcd8c9d01dfc071841c334b7635073bc1dbb06294d94036b077ec18e86a8088cd8a15dcd90ad0187a073e95e0ce9cd800ca873804f9c8c01df36fa06f881cee001d6f368181ca53664bc076dd8958c41c2f094d9bdc1df8064c49c08c12f44a41937001d6e076b4d9c507290d957c91ac2d01db6630070b98912ec1be00c8bc1aae064c1ff81838422073801be476ced9f63b04036522c1266a2064d09cfb5bf4ec10618c1bb5220735001d20075903e81901de4072c18076941d78063818b0cb81db0066f01c7c07188b06e88407280197006be8c9819760e9062a0196043b23e070e80329d0810658ccdc5d8187537b13932efeb9539055a8006fe81855629076bc036995c1073f01d600f6075d0ca8706df01c6e078b81b30076b01b7e06ea01ba2078b018bc074b138018ba076ec1ca80728860065325048a01df111fcc1be70ca732805af1ab81c36070d129c7f9d2994e8106efcbf41ab3322 0x1849532a041b72fec95390418ed87c952a057980064f48a81c65072a41d375a65292a27a51fe06fbc032e54c136a029fb2da81071881ca606ff81a7a7b2069c16ba9fb25a815e1081d335a25e606bac0070a81c2487c932a07b27f4ec1010f16bc1bf95aa001d70064d01c3c232221072809075e8384192c73e46a070c01d34074b95f5d813e55dc3aa1d2011b4064dc032e58c1068bbabf66281665068fd3acdf90e10f83fa9d2012fb06fd01bb6ec9fd6b049a56929fb25681068d254f18ac11ee001d68075c82e41924075c19078dd1881e6900d643505bcd9cda941ce5073cee1358ec173800b8540041c7f3c1da5412e003594dc100d6547041cbf4e11418eb43e062ec1b7306ecc1b2106bfc1afb060dc32e58a015b46e41721f54ec1081c63070b59c488c1ce11a673100ac02d09c54807a9cc01ce0001e2e063ec1d670748c1cfd72f6e76e9381c6f213fee1f58ec1142068f81af65f4073e018ac06ed16a93a80063e41d652ad1ff3f50ec8738041afa0698818aa073d96a01bb64e81fa06ecbb2ff56c10018fe063e261358ec12a93f40018fc4260ac2a8063a80376078990c418f3074fc409688dbcafc18a5062bc1d255a3073ec1cf53657276e17614e34f70719c2ac0078950c01d3e1c1de46326246304b4081cfa073d1c99b813d81c660aa001e24078d9b859cc1ce1727723) (cond (Nat.blt j 23) 0x419c0079a81cf5a4b753a041ce64a7622b8c965a06df2596810ec8658056c96c43f2dd201dc86329054e18868174b863a041aa1001dbc072f81df000dca77041d01ea6065dc1c710618c3b1d0a010c1ebf07288af71d354ec16e9074e40065f01860060f0186c068b89a419e2072e82a41d34061a819f21128d7d83b29d6015f05b8064cc1ba706dfc8f81d371c1bb1064ec19610a75428041a6a001839072dc1e6306eac3064e41d2d069b4025951410758019b25ed070f0193e074a01bb0066a01d3c001977078fc1cbb067f41837264072d42a5086010a74218069ee552810095427041c2d075a57a1fac1835066b41c3f074ec1a672095ee067dd96e4ca8128e34f001dad065c48f81caf072d41981e78076dc3f81969076d41dfd6a5066b419a30ff069ff21f552c1074e01d34075c01d2c70abf72190e41071841c73a7b964a069ee19281069841d2506e949a41d21a7b654a0419f2063f179c1c34067c03a9952015f326c0ecb64806a3b2da81c87d32b0592e4ca810fea878041c32cb9fd3b07abf2da81001d7f077ac19632304019a9071ac9841caf6b3072858079a8035d8dc1076a03bc193a078f903fb43a5731e3074a9267606cb819e0066c81afe069c13063995d0e068d81cbe201d3808a736067b81ae2073e94b81c66019941bfb066c419bf071a45070dd7bdd071941cf9 0x58c41a28076c1c801aec06bf01ea12b5068b81b680096325042cc1c7306aec1b790a76218059cc566106ca819ee076f17881c78072821ee54a810a9cb9fd5b042b3abf2e2810b4016b81b62101e81af8076e01c7c0a6001e69067841d250b6189067d41da5069fc02a59181068801da86f8069881af42ad073a01cfe07b9c1fc19b8072f01cb6072c93d99b81a267b00ac073901ab4075e01a7043a069b01bf263b469068d8196e06866806ca818300ae072b2a3b25a81d65fd3b0429fb23f5ac123e0019bc2a9073e81ee3081cb8072b93c8187c762068881bbc072f01d740699138d8d819746310019bb078d4aa01cf90749c1da7076fc1db5062dc1aab00d6327041c3c4e706ad97f41b365a607ba01a28068d81d365fb5fc001df5066e4a981ce1073dc1d25077fc5981dfd2b70a6067fc1dc1a403b21d010ec8718043b21ca015c1dba076d81db0063901aa67e8069c05945a40254c9c10ecb878041c6057d217f41a305f50c1aaa5f6401bf8483fe92e18e81141ab3180076d81aa25fb068b97cc3a9d5201075a41db1069ac1d2d067fc757d2ae06fd42e1952010fb06ac029d04201748621a040066b41ef2076c41a7d57b073ac1dad0699c1da727a067cc1cf1073e41b3b07aed5e41b2d141e7506bf41b3f0719c1d2916663a0768f72194a4106b881ae6a7ec86a043a994e0107b))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b2e081fc7941f81bbe177012981e250688c1e6f6a8627241aab67417806ef41c7d107012941e24078a9b0ff068884dc1ee306cf81b2e06ab01a7e06891d881ae66735f66a752200d6323041bad075ecbe8806306eac1cb50f506406eed3a4ed44d01ef9a4c653a041d8ba05d4db41c7a0738b2e7b4ac1077f6196e4ac1c65ed2b042a194e01a8fec6a040068891f41a20078981af2067e81e2206af85cc5d04bd3e8bcc1d740f7069d97b8e941aa466b72473a067f01b3607d9c1e2006ae18d01dfc4ce5bc301df8072e0b07a981a2606ff05e13e419ac5fe984d53b0661354ac16a82e2072cae5bf56c11725bf56c1c96ed5b0403f261012929c3f8bd80077d69f258e81157ec4961ced4ac10fb6b10fa2f3013b18ece901ee8123001b3906cdd3ae93258e813a2121011c019f31222af3e013306e951898e83841cb916a66d32f66a0719e9f2e56814ef06df90ac3fb262010fec95ed2b0693254e810019f00e5067a01d3c074d01d2e073e0af419e2558079981b24069c81a64728401df0077a98e56f01aaa06ab292e5ce8106dec1b690bd5fb00a9636042a4c86010097327041c6c674158bc19f00bb5a64394f33b7072c02fb2e7f5ac132566006bc4ab01b730beb8ec95a042ec3ae1d2011c1ae10019e8074d01de2068f16d01b6c59f801db40639189c1de806a901d2606a881a6a 0x58d92e01d2007007407207c00ec984045bcbb8d9c04e7063079c01b3c079b81f41eb006ac07f0307bc01b3006fb802e58d4163c63763b07dec1abd06ad4d9d6a5b9819796ad072b58f9980007a993941ec1841aae1fa079b01b32079a81e6e17706988d941eb01f707ab90301f3206cf81e3a07798606f981cae3683f652a53733b6e574a863a0520e7064954c803b2190107488b901e3e65cb92a047f01ce106dc4196b065b45d485fb1b2db85329040079a41b39076fc1e350799c1b2d06cd41ea963163507dd41f7306adffb1d8e4106ab81aec06fd96883b1d52016be3ef065c4cfdd72e4e8152b0729002e4c9411ac072ec1d904201065900141e6306cbc1e6107013407d99a914c0faffb2e4e4106bf81bba0b93218058b99fff64c824162f631001efc4b606c481a7f1eb078fc1b2b078d41e3b07e804c01f62079fc5a0ea03fb2860116507ab81af2064d01f2a0e66652d4e57d19fdad1df14e99ed1de92e1ce8163567b2b2063a41c7ddb86329041ce4a4c863a04306f946882a419390aa00d9213046072a004b066200a7534040194c4c10728c192b63b07295ce188681c86ed2b04007c801e3006ba01ea4078d01ef806c901dac069f93c29f2e1a815fb071cc0258c8c1068072e82078910941ce82ee07a001e3106c841dfd07bf41e27078b41e713f2db86529041b326a72ed) (cond (Nat.blt j 27) 0x41e6c06df04c41a6e07380007cbd3906d01eeb17c0b8601da35bd069fc5981d7d7355032e1ca01065d8a07be8907eb41d780659084322ff52006bf1a88196a065983841ab4078079a8e8836a85ad07db81cb8075802078e81b7a12f069b01cbe001a653e3131132001ef8079e9be41abca7c865a05bf41e6b00ec8650418fa073881b76075c01ea8c65ed3b05780d8029d08201005e94fc1d2b0ba005cc1fa53c1d70064f81d7a5b4071f81b265a56f8068d9bcc0076bd3e01f25172381d795b31aa07b842b81a7513c075cdcaca4f706bd41ae107e901d6f064f4ad81d6d3783ea24193f57d1d5b96a10a41801c7d86b932a041a340e75218057ec9d98bc1963081f7a669078fc1a3506ced6b807f475ed94a041b39fd94309041e3a068d81aa457d001aff277063bd08c1d230758d5910e15f1bca1b2cca8106da83c81e3e37406ad801a23e2079ad5f01f3d0729c1d2f33c001d7007f9003594d01079941e2b2ae07ce7654c424107ed41d76075c92b01866b87d53b05fdc1f7266d078d418a3061b41e2d5373373fd3be013ac2845941a6807ad05f41e74079c01e6a06d8019c5061e969952a58e81061ed8d1ae0fc81de71e007784d801eeb07c947847fd9ade941b7f07b629081e01bab0718dd841e65067e41d216f7637013a41a6c079b8187a071a01bb0067e01e7807991bd81d24 0x107ef41ee607ac81ea006e814e1ae0cf53ed4b93f4007d8c1ded5361e807bfc1ab31b017a07f88bd03b01b0282b076dc1db1076b41dab5f1769065ec1aff28b07cfc18b106c841c41ce12a9076fc1d29079cc19bb53506da4edc1b335e2720069cdcbcfd4d9dcc1d8c19ab250a0307a8c1afb060d4ba81b7f073bc1e7d069e41ae75e85e0064b41da700fd935051ecee01944d80077ad4d01f611ae06a076d57bc7983a81ab1178076bdd9c1afd2092a706bfc18af076f41e7106d9dbf94cc1b31072fd7801a713f307f801dab065e5cb87426fecb63904bc41da83b307bf01ba85ea06ea81b7ca8cb65a057a98dc1a716a5065fd9ad6e41da3b96fd3b051dddba172cca810ec854804006bac3801e7b0649c1ba5076856b91bc052d2621b706cd1fa818a23ff076d81f26079a9bbc1b6252b226228001f391a607ee01881da3065bc1aa91700769dcfc1dad5e70e207bd46f9e52b141aef06cc5fcc1e790738c02550c41068f947384ae1f4cac187b932a041d7c72d001f35781ffd1a2076a578c1cfd1ba07bc42f81aa516c0768dceda07b52707ed01d7f065ac196d4ea6a9201971065f5107c8503d0e41b233261c1d3b074e432e18a013a8241d680cb85280435b25b67250698d0941cafdb8530904db41e66136073801a6a069c04c41b7a001efd072ecaa4025949c1078e0406ad81e3c)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x548969c1ab60153819f17795a6090fd2d4054d21425a295fc19f07785a5060f81bee06bf01e32066d01c2c0095326052c92c15258ca81060f9bc00295090177900a521207fb590e414a807bcc197d06ae4008e064b00081ee500b061d80281ebb00a0649002819a700a067d80281a3100c07de80355c01abd00c06af802c1af900a06bf00241b3900806fb801c1ca3006072c80141e2500ba9650400c1e2363700207dc001f63c1f33078ac1df752e30182d2c507afc19bb065841c2506ded1d41861060fd6bdecc1eb107ab4187736a06ef53901c2100eca6404d902076d01db84a936300d078a4182b0c1ebd066e41b79060f41faf060fc1eaf06eec1eb74ac06fbc7d01f3128952c077d41c234737b13684763280a85ad07b9d924c8681365070e002c1e27060a41fad075fc307fd41e7d10282807b9c1ea907a9401d90c01066e89ac1fbb001da107fec907894182707eac1d7d147c01f2d528077c4df54f41b6b073d41b3b46f3aa065001df7201e24060981fac1ff075e81e6c107bc1f2c141eea079e81cea096a1eb018be363077992ac1ee2001df91c1e23060941fa9075ed0987b81f2b526077bc1e3146d525072d5ecc02ea54c1075c88954c41ebe5f6077801866005078841823078941f711ec07ca403b2a101077b01f2600ba960041b6b06bfc02e59541072d81bfe07fb01e74 0x41c41ad6d81a27301b33079a41b3107fe01ae16b73c1ef953f06fb41e61181861061adae81ee307aec1ead00a9722052e4f881aa06ae3ee5bb46c6ad4e7061d0183a06a90187607091c00a94220402a509014e307ba80295098157c063f52fd381806bc41f2b066d4006a5b106c06ca9a06606ef01a221c1b2e079901b2c5af3eb7ae57b0791a119aa05085e54ec1e224bd06691aa9aac00799c1ad6c01b29064641b4194606cb41e6306cad6b8fa95e856a77ad068841e0680187107085b90db81e255670c96328055ac89818740ec9548053c53c9a9c007589594187256901a61e941abf077d5584079a0685ab06cb81817101ab67be6295e9628761065901f7e07a881ab4078d8032a58c176176c060fdaf96a01e2b27f067edd89081edc3b2612013e706af088158406d174180287d064e418ab181e33102067ec19f94a60c045007ba0fc51b5ed01eb406af0183c5280193d56ce796982079b41f6f06ac5ee418a9101a770789c1e230638dae818e923d060d48cd294c911b81a6907a8c98418eb066ac1a6107bfc069874e5a5062a03064d81a760818e06b95b1060c12e52b92941aba5ab43c061f81828063c01a6207bf819ac066a81e2226001771935f06c841e3706bfc18a70065435041a740789019f4101a700d0d802a549014b64af06fcd5b17912c805942818a4064c8182c4f9) (cond (Nat.blt j 31) 0x418b84ed065a81efa06bc018e44344291d0ed0dbb3f6e2811c84366c90678ca07ca407c1842f02f81b7a0ae0a9621529065a97fde801fe853100ca96504ac0242d07bdc18b50a191fe893714b906dd406dd7c188185c0b55ff642dc2b02c1e527065a0abc196a07dc802a50481062a49448066a419a743207bc418b70c87408050d5d2588281545062c41ef34f706ba50b5d2948681c7eda5a0419bba53d62b041f200029c2942c17e0606ac5fc8707dc41ae5078f4ab019f7015682b5c0a60a40af5f74ff974d63b0418a118a077fc19b900a321205d28c868107db41eeb062a4329d42017edcaed97a041abf078dca9819f100f5f144e502a504f9064f01f6456700a74120464b1532960b0400a70a42c1dfd076bdd2588681419620a05588024b5eb4f3064d81f3e41a620a05068c8281fed62090419ab0042dafc0141f019ff00606ff001c1e4197500807876100706e7b000607d800141f6100407d8800c1f630020a29c00740a2c41aad55207ff85078f418f70c1e676f00619c18716e007b841eb34ba2a90c87428052f0187a06480006906ccc1c81b56e81d41aab0c1e3b063d402a4c88107bd01ae46ba063e81af23c1b36079b1207bf1ab019606b35b27b6001c019c1b3106b06c0735b8381b35079ac1ae36b906aa4307bd4de00254c841078f15d12aded16c8006506cbc1b9f061 (cond (Nat.blt j 32) 0x1004e8187c002f819e7002f419e8002f08cc00bb1e8002e938000b90b4060a8012b068c400b912a060f000b9129769004a01ae40048c1b2d004b968c067206f9c00b3072b006705b9002a41d3c002b19b95d800ac075e800ab5bc019ad99000a95b9001bee4bb001beb0e0001bec6e30028c88c00a22b800284ce800f0060f400fd2b6001be600b984204007b77f001bb746b001edef0007a0f706f8428a506ed43e41ec3a41bbf07e07c075c5eed9060e5ae080097547051a02a5d06015e87340cb9548057a018f04af5a85a907a8818336b95f51ec2588cba4187e5a4071ca9325ce810a84108041d34417320a0400f00e50740f20f107248cc1ed81832075a8b5a5061d835f1063e90ed0a87f81bb200ca86305ac800720e00e30700ee0717b240183032e7b4241e7c09190182d5a3183001bc1c53c569cca11a51a95e8006ed01c18c41d601e4072f850a953180479194f486c107898006b063bc3461462002d81b01b43a81c7e074f10fc7896f0af400e90e7069061bc6f91853f90f0c859941ba9001bc3841b438c1a82e01a02f418b6062c018e600e8744043a1d060107fc83a108601701efd84a952a041e342f106bd254ed8ac14370639f1fb5968142b438110e4006206ea42c01982f02c41842d82e98902d418d4b188818bb062bc46b36fe7a5062fc1fed07be6129d4e812ed 0x100308606af800c28350031c50e400206700234196e0082c1b81a41be706406394008198008b10636c00210d9400970030660032418000884c020b07e843b2e1201541c20003070ac00c1fa400507e840141b80181900141a40101a801120033c008f001a41f7507cdc830286d5c3b8ed65a04193e78006707cd41bff78287307dcda06fe477c185207d95407cbc19995c1eeb08be4180be1b2fa589074b57b57dc1b18d81b41d7d004fbaa7f5ac1))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v1693]
      cases h 0 1 2 <;> cases h 6 9 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
