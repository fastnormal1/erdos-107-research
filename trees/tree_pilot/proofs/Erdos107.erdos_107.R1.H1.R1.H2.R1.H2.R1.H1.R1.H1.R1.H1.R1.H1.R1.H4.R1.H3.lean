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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,false)],[(18,false),(1693,false)],[(18,false)],[(1693,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x44c8150c8201003b81d94420100000013c100fedc40403003fb6d01002901fc0372e881002881f40372e801001ec036ea541001e4036ea4c10000001bc100edb8404007400dba8504007200dba8304007500cba8404007300cba820407403b66101001a8036e9d41001a0036e9cc1001ac032e9d01001a4032e9c8101700ed97404054036a5cc101e00dba6504006100cba660407c032e99010029803b6588100290036e58c100288036a58c100d00f98650402c1f80366194101b00e9765040641e80365d941001a402a1d9410019c02a1d841001941c40261d94100400dba55040000009f04036e94c100400cba56040000005f04032e9501001fc02a1d4c1001f402a1d441001ec1840261d541002300078780261d4c101900c76540405c02dd950101500a76540404c029d94010110097654040480261d1c101300d9646040000000f04021d91c10080076546040240261cdc100a00d9634040000002f0401d94d0100000007c1009872704000000df0403658901016008752704050021d49410120087523040540250c88101300943200404401d0c90100f0074322040340150c88100b005432004010021d45c10000002bc1008751504010010c85010000001fc1004321204038024840c100c005210304028010840c100800421010401800c84141004003210304000000cf0400c84041 (cond (Nat.blt j 2) 0x10edb6580401e50cba65804022c0ed96580402240ed76580402220cb76580402200ca76580401610fedb480401b90fcba480401b70ecba4804012e0edc8480401390edb8480401b10cba84804017b0ed98480401260edc7480401ab0cba7480401790ed97480401200edc6480401a50cba6480401ec0ed96480401270edb54804017f0cba5480401e00c765480401be0b765480401bc0a765480400fd0fedb380401750fcba3804013f0ed98380401710cba73804016f0cba6380401b60ed963804016b0cba5380401ac0c765380401aa0a765380401650cba7280401330ed97280401610cba6280401a80ed962804013d0cba52804017e0c7652804017c0a765280401370cba42804017807654280401330cba32804017407653280401b40a943280401b20a843280401b00e743280401ae0d743280401ac0a743280401aa08743280401a80a643280401a607643280401a40a543280401a207543280400a10edb7180400f90cba7180400e70ed97180400f50cba5180401360b765180401340a765180400ef0cba41804013007654180400eb0cba31804012c07653180400e70cba21804012807652180401680b432180401660a4321804016408432180401620743218040160064321804013e05432180400fa07654080400f807653080400b30cba2080401360a432080401340743208040 0x4d8e61d8824100decd8661d48241003bb6e4c824100cf661cc824100bae618c8241003a8bbb6ea4424100b9e6194424100bab6e90424100bce6150424100b9b6e8c424100afe618c424100deffb48424100de7fa48424100ddff648424100dd7b648424100dcc2d36e48424100dc42d2ea48424100dbfb608424100db76e08424100dacbf661c8424100da7e588424100d9caa66188424100d97f948424100d8fb548424100d87e548424100cff6548424100cf4abe6148424100cee5948424100ce76908424100cdf6508424100cd6a508424100cce6108424100cc65d08424100cbe5908424100cb65508424100caff8c8424100ca7f4c8424100c9fb4c8424100c976cc8424100c8f68c8424100c87e4c8424100bffa4c8424100bf764c8424100beee4c8424100be660c8424100bde58c8424100bd7d4c8424100bcf94c8424100bc754c8424100bbe54c8424100bb594c84241008dc3fb2ea01006ec3fb6e201008cc3f2ea201008c43b2ea2010041f50041ea0031f50031ad0021ae0000000fc12290cba9880401a00fedc780401ab0fedb780402230fcba780402210ecba780401780edc8780401a30edb8780401fb0cba87804017f0fedb680402600fed96804017b0edb8680401f30cba8680401770fedb580401ef0fcba580401ed0ecba580401eb0cba8580401e90cba75804016d)) (cond (Nat.blt j 4) 0x404bd621930b0404bb521930b0404b9421930b040429854920b040427853920b040465871920b040423851920b0404af321910b0404ad219320a0404ab217530a0404a9217430a0404a7217410a0404a5521630b0404a3216430a0404a1421530b04047f215430a0401bffeda9590401be3e2fdba959040465362dcb87590404633bedba87590401b83bcdba95490403badba854904033cdca75490403b6dba7549040439fe875490404373fdf9875490404353fbe9875490403aedba65490401a7feda9390401a63aafdba9390401a43a8dba95390403a6dba85390403a4dba653904017e3a2dba94390403a0dba84390403e9f98743904037cdba6439040375f9864390403b73e398764390403fb3e1987543904036f986543904016dfeda92904016c370fdba92904036efdba62904036cdba852904036adba75290403ed3b3f987529040366dba6529040160364dba94290403e73ad987542904013c360dba932904033edba832904037b3a798763290403bf3a5987532904033398653290403bb3a1f9875190403b937f987541904032d986541904012c330dba931904032edba8319040127feda90904012632afdba909040124328dba9509040122326dba9409040120324dba93090402fd9865309040320dba43090400f8db943090402f798643090400f62fadba9209040337 (cond (Nat.blt j 5) 0x61da54ec1016861d254ec1014be19254ec1016dd5f61d650ec1014ae19650ec1014baea364ac1014b2e9f64ac1014aae9b64ac1014a2e9764ac1016ae1d764ac101492e8f64ac100bf948aea754ac100bf1482ea74cac1013fae974cac1013f2e934cac1013bd3eaeb65ca81015993e2eb658a8101592df658a81013d2eb618a81013caeb654a81013c2eb594a81011c32f650a81013b2eb650a81013aaeb64ca81013a2eb60ca810139aeb58ca81015b9392eb50ca81015b0af6a750ca81015961d6e4ac10158e1d6a4ac1015861d694ac100ace1ea58a81014f548e1d650ac1013d54861da4cac1014e53fe1d64cac1012b61964cac1013ee1d24cac1012a61924cac1012de1524cac1013d61e54ca81014c93ce1e50ca81014c12d1d650ca81014b99650ca810149dd618ca81014a9495d610ca81011fae9f646c10139e1d24c6c1012961524c6c1013f538e1d6486c1011c6196486c1012fe1d2486c1011b6192486c1011ee152486c1011e614e486c1012de1e550681012d61e548681012ce1e4c8681013fd886e42c1013f5486a42c1013ecc86a42c1013e486950281013dc8694c281013d48690c281013ce086542c1013c5c86542c1013bd886542c1013b5086542c1013acc86542c1010ee14e502c10139dc86502c101395486502c1011d61d24c2c1013860864c2c1012fdc864c2c1 0x406b45e8cb7d96b0406b25e8ca7d96b0406b0662ba7d96b0406ae67fc87d96b0406ac67db87d96b04066167b87cba6a04043167987cb96a04067787ca86a040636dbaf95b0405bf6b987edb5a0406b787eda5a0406b587ed65a04062eba8d95b0405aecb7d95b04062aba7d95b040628ba6d95b040626ba7d65b0406a987da65a0406705a6cad965a04066e620bad965a04066cc7d965a04066ab7d965a04066867f87d965a0405f8bad865a04063e578cbd765a04063c5f4bad765a0405f767787cba5a04067587cb65a0403e567387b965a0403e8a9b865a0403e366f87a965a04066d875ed4b04066b875e94b0405e4ba8d94b0405e2ba7d94b0405e0ba6d94b040562ca5d94b0405bcba5d94b04063f875d94b0406265b8bad964a040624b7d964a0405b987cba4a0405b775cba4a040635875a94b0403a787a964a0406315f7875964b0405aadbaf93b0403a4ba9ed3b040528cb8d93b0405a4ba8d93b0405a2ba7d93b040524ca6d93b04057eba6d93b04057cba5d93b0405ff875d93b040578ba4d93b040372576ba9d53b040574ba5d43b0405e0572bad963a0405beb8d963a0405bcb7d963a04056cbad953a04056f75cba3a04056d84cba3a04056b74cba3a04056964cba3a0405e7875a93b04033987a963a04033774a963a040537865983b0405bf5a5875963b0405775a3))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x441261200605e85ba5a600a752004029d4c812ddbc9a8998790ea11b1d06766a144f98f188123a6014e42ed6a56ed7a5c954dc2d5cc94f47cc7c5b6794eb4fd56747b009653504191db49a09907dadd764ac146968191b00a7212045e05f04e98e17f0e88e66663c0a7321804298c86013a2e96543906d361ce814243ba0cb754804029d50816e6cb7e96b04bcbfe97a055e296dd8e814310a53208075d7a4ac13b5b4d753a0402d3b54852bd29c29d8ca0136ddb64ec13432dd92011f6cbfed7a050ef5dba4ec10a7621806d75d92810f20f03ee56c0cb54080552988281013c55cd4bd3e53952d45c438c2841edbd96bd184b22f283ac642700d9325046f05a83fb61e016254a347b0a863280761ba4ec1013801f1bc53d02f96a90f0622a56a009321305952486c16280a7541804d9404bc0786ed4f00ba5a64380a75218048855957b4d9498d6fcff43f40365094101adb6ebe62c101a97b3f6628101a8f2ff6628101a872fb66281019ff2bb66281019f6ebb66281019ffb3f65e81019f72fb65e8101a9b6ebe5ac101bcbb3f65a8101bc3aff65a8101bbba3f65a8101af721fa5ac101aeee1fa5ac10189723b6da810188dade1fb6da8101b932fb65a8101b8b2bb65a8101b8323b65a8101afb1fb65a8101af1ab61fb65a8101ae97bb2e365ac101ae17bb2a365ac101ad99a2ea365ac1 (cond (Nat.blt j 8) 0x4d88beadf64ca810ea061801cfb64c4241009431304a075431804fd9d6a192817fb650c2413be6e42f207418ee82a188601b86d32b04c070cbfe98a0761ba4ac14e0002f55bc720906d015f87a02f15b90a1ef9a8912890a86548059524cac10754218054942a190a01db8643907b6190e410cb86580419404207b64221999800b35656b16690095313054f14e8982e1b54ec1d86e53b05f060002bd5851bf6e194e41ed8653904e9dd0dc2e100fe1eb99c9e7cfe88e8b818f94e01d9086016613a546b0158ddfc4a9c998b0eb802a1c8814b90cb72180579002a1d0811215690600675fd0617ab5af5757e00a80b2b75d93b047901fadd7652c1b76d94b059b99a8d6ae0763218041d4c860174a863a06dd364ec122c863d92b0654f64ac100863250432dd060120e1304b074a852a04fa5d29886814b823267c722b65d92b050001e14a94e97a13b93e93d002dcc98174a832a047a832dd0a014f9078b86d93b045864d93b041dc32e19201cbfed8a04007053253eb7d865a06df6192813bc1fcb7d654a053e588ed9764ec1d65e93b0432d95201cbfed6a04052452173d0e85be00a973205dadb8c036a48c127426a3819d4c941a43b275a832a059cd39c04fe7390e46e000a9652044ec4a55954bc32dd46010cb7528047e42edd698868175a862a051cc073572853c56053a0be1f41f60b8 0x177473e6b2a7cb86a043c909c329d06013b20cb854805d2a14e810764108076e14ca41415320a04062c2d588e997b878030fb5fe0ee0807694a77675fd5ed1bf00cb874058a895600653a80bf2663a40f9220146d02801f85842a190601075410805906482c101898553c5e81ba7777a86220feba8805f0601424b713b06173f00bd802a4c9013ad26d5a7017b97906d83b590de917f9c87a921a0405ec5c3ac02a4848172f2f9009621304f33a0b76218046a44a46b59a5d2a486810b16faa7d921a043fb69e015ec6280e73740e90093216041856ec6b4bc4025c84c10b8721804d84c950f6486810fd9218057d4036ea04142817e00eda8505a06312637d06806007f062d94fe3b04ff95c9c9361b8cac13310b3016f0736a0bb5b212112672e72846cb84d93b0430765fd00a7512044985f9bc19b0780494076f6330cb84180612a48681016b05f96f17a02f42dd076c5e60cb87380432e1ca010cb87180432e1d2012783304362286e0191e03de1d2a4ec16ff3a55794af87a632a061ea54e8123757f77b5f56a9654a93b0429c2a4032b43122387a942a04be0936a87a932a052b48ecec4eb55e5787a621a04c9952a642877687a952a04290eb6d974cac16ee002b9f805add9d6b42902ac2a189d9b5ae43ad5f56ecfbc59402a1c4810620644fa3240632b60610096321040364c8013b6)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x402a151010018686a20a15b8063802941f48b0a2d9908d980ab0ac3ec1b267208588f3e00aa303b89d8901a842816dcfecf07c22b00a8654042a150601062f42883bd9848cd9c59f41d83ec4d0036e18410ef0631b47bc7ba7b84fadb85439043c44b86d41da9f2e16810743c1ad012cdb86329040061819e81e56c0fd08062e01f41d48902a1946010065211043a18e88b0e0a10a23e21a866866a1b813814380ed8ed02810886ac31d486010b75218041eb1f6196812210a512a5f50ea0a40e2121018f99d01cd6a8fb801d5040106e1fd00a86520402a595812d98c18ba1a725ebdeb5ead3b7b6550e414ea1a8241a48e08d83d84c9af0494c120121068ed8632907b64c8241416320a040060c819c7d98b88819b01ad6880365c9010740753b54bb17b63d00a942405588cf0ce8025084c1461385fd245e9de95e8de847bc4a539538d2ec3bc826f0bf182dd506010a95418041808f44a4025951c1060ed8642905d00f985ec02a150012356bb019881855e018a0065747b02c91d98d1380ef9db1b81af9eb87c87b90f1ab832dc4201b7d851a043a803b615413bd5a70f47712fb6194a414e41213cefbb614ca413d1000364c8813e500ed935056f80639615bd7ec7b41d0edc18777141e30a916f009320305dd9dd1dc92c8bd00254c9c1009521305da0021948414bb292cf6e194a41 0x101300752100418260a27fe3dfb88b02b418f9063dcba8036dd5412a327f4616e917c1a842df650a811401950d411e8fed932904684182a15a92df58ca8100c165138fed9309052fc594029fd99e99dad5364ec1654d93b07b5be4ec10cb5418072fb596810047f85627be086d41c4187256e4320f90dfa0bf000caec5c50cffb650e4101b8da949dc7cc38819215f90e643d0be4f718193612a00a8714042a1c42010fb00a851005ef801d4408117f7e126f2b17e573d1eb5e51f63fb06c0018a46a02726be0bd5f40740e70e84284386b06d0e9f889a86b427e853c7fc7b81f416a3fe12d7f04ea01a99af42f17cda4397e12690727e326d7290e217200a97420418e70b74f0166063e82fc9984b10d87b19f9ab8c063b9ec967a62c5fc900ed9530403b6554119fb188ae1b54ac117817913dd86e52b05fe9df97f9100fe95504dcc4a5fc661394ec166e007959dc2881e05d05d406b40b35ea1e46761ee1b656c107e1727e51730760018ae6b20b15e842c00754150418e37a738026194411e777242c7b423c0657b62606fc0b51656a2008643504db50bc28460c036549010797e03ee1e47e813f07f0614320a27bc56801e8cdac03654d4117b654ca414b507f13178fbc00a56aa4f626e008653107b654c2417ea008c402a191014f8008643304007f22e6a40a35ba0fa143426061) (cond (Nat.blt j 12) 0x13b63aa52a871a04182d0002550c41060e52ed0c4186b63d06d0a75328054d16b002a5c8010608400ac58015085c1066f818332f100fed95047061995e16a8de0dd803fb6141fe9430907fb50c241069060c51e51dcd858d4187952f653940b0402a548014fb06084f94072e0a42e02ea3801508401061bd78401950cc106a27c00b96560419680b9541804bc802550cc1060fc1f86a0da4b6b1965430905af032d94a01063dee9950e415b400a652204029908817f67fc372081c1190ed8186c4f2014b59524c2c14604ec061a80077066b839c1863061ac1998063841835060ddcbc02e1c48117f33c00965450529569c02590dc1378060c112f42ba073306b46b8806a528652930b06d7650a8143a4380cb52080402d48081061d81925a5cb20a040294800102d764ca814360cb52180402d48501060f01921105001a5c06106400b54140418ff00ba513040294840100a5410041837060bce84183d6bb710cc0368060803a1c86010e874180459425b6163160736060f9ae1ac8584de0017a16517b5f14f5001834065dce062a1cd83b61c60146f5710d5f4ce4d8c183f00d94350459dab9ff90f94f08e80062bdcd4036dd9c1732060a1fe08d82dc31d50601f965439076d950e410648018fe063f36dfe5ac12aa27c6f027623c2fc13400c8712043b21c6012ac0fec71807b3f6e281 0x5f5710098547041a310098437041a327fd3e13bb3b90fafed94290418607f243643c3f63fa062f0b0649818e25e477277a62842efed9109042c9decbe83298ca012a3262ecbf98b043fb296010dfc88c8ac0a89ae85bb2bb61a81423150f53b55e418f300480dc94d9ff0029c8401caed87a0418f0ed8f93b053a400fc63a00543150402950cc154a863a046d0010c40814346e806388187a00a63120402a1048142a631a0418e3841920b048bbfb64824154a632a05289ad9068c8281006538067ec025509c16ff6fd0deb4cecdd4c00a852205c80186a3a20019f806b72363d661062e4ede1e9506813f06fe3e4062a018681ed0720018b70750690689c5067d98fdcedcf5c8dc85a62906a654b93b047ac38cb91ef1ef8de2d9364ec100ba6430418a81f13b20746fa06b7264ac06f062e8186a560424001c41941a23068c019fe137062cdc0fe871804294d060c9ef03b64ca016f7061942a194a010c86528043a194a0133432e3242f6060d9de9e8003fb21010acfd9310904bf8ce8ce0f80193fb2e5241fecb9390579196e4c68100ba94105ca99468107801da01918067d8f32e871a04426646d00ed9250403b4c841002d819ed1262c1d4180c067a4183e0628802a4c801060ecfdc02594c41fed95390445e50b2097c4ab4cf418730609c6f0737d581c15dd5846c598c0061b8186c)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x15f301fe42901834060b019fa3e006388408192a4726fc6a05f457a1807f80a35b56651c1939060ad0dca981aa00a95328041832067e0ef818e000a972205aa42f43b8867d00874140430087214058b57dc99dbe4043226b128001f56bc1933069c81a706b70095437041dc506091fb90c11a802594dc10648401d504810075414044c8480f8cea43ec0073064d819a23ae0ca865805060be8b066a4d9d32019b1061bdfe43fb29e0136427e181960064f8193c67e27c2b21261fb1fa2bf1a80065321046d4ac1bfff64c824175cb93a07b2ff66c101eadec4ae8cc000698c19a43ac06884cd1ab19e01a6d064e818f40ad7aa7a67b04740fd32f323432d86f93b04c8c1823cbfd87a0418320019f51373a318e2f00648c38c1a05e8f068e9ce46a0182b065dc1b55fd0069811069884a92fed9549050a818ec6721019a03a83e01240a7642804cbdacd5c5dcda9d9cd0bc1a740a54218041934410b10a9e81ea1ea9506080ca532b3489c80067c44ccdfc6901827068f8e427063a508c4991a42a194e0124bac18c1a15e8b068ecc06089fa850c3a97067882e950601004c06841824068ecb4240639848c1930063b1df1e909813f0ac140ed86580404640648002e989410e800a6212040295050173140afc18e717723b42d6e34675a30019e812a6cdd85b42a148601068b1cac5e9ff41969 (cond (Nat.blt j 15) 0x5bd0197006b94193c5386e64b8061c819b452c060a019e0008653505ddc196d1764e34d2ac02a0c901064b8187e00a852004ef5f8418ab40cfc18a1067ed08cdecde801b0065f0a008654305bbc196b06b8019375336e14b3061b5aa419af5270608c1969066ec6ba197652c14a84a6064a8187a0e17be00865270419a17b35af2387fd7f90bb4bd65a832a0418a0068892814d819620a10e4065f95e02c32fb61a81cbed87a05d72d92810628c7d4cdc1879067ccfeeddb64ac13760069c1a650bd5ef0a00615a75f36819e73f30e40761ea0609c7ad75af6585f13a3481a6e14fe41a7b2e1060fc193f7e11e300a84240402a108810649d285f8cb80b84b8cea4691417b63163900a8212055b0197601d5a358fbc38079940e7521804df82e17b81c4182249406206788ac9a819f96a0183a302f8ea1d7b652813a50622bf2bd14acc0190848166a7b6736fd943090432e50a0106300182a00db93705f90abdf8003f64d41ecbfd3b04dea1b2cca810ec8658040068d45dd128f8d5dc2d06e883732a757d1e34790ad5e1009852705788195fd862079c186a17546646a0a64218041ab873f00a841604316a62862053c0659802a08401001a3017214ef878c18660a81b5316f8185fc82a14ca010c5c119419274615710ae08db56e41a94ec19007a07a20a3424063b00063e55ed3c5bf47631 0x43a1042012ef84b921a05daffb2e4a411f34a01c006e06b3fe1f700654250418207fe7fa653b92b0418355f94354e726fc7eb65a040321d0810ec8748057420001a018b7423064b419bf063d41a3f6f546b328719a401508581009542104fe8333533b336061b419f9546321a04db899000600610630620646019ef237068ec18b33ff064a41a6b73b717f4021948c12a9064d819f676237b43e2ad0ec754804d067a5dd4294c86011ddb9520c8681648321a049d832a152012a93fb2ab0b60eca54805ed02de972e4e810b801b6418aa3f636375cb83a041a610a8321805d72a0e81db8320904fd0a902bca898c1fa1f9040b30b2001929431062958cc0214c4c17e67e277200b93250450fec748042bd972e4a813f90ec6548040061fc1a3774ca83a05d32e4e813eb0aa0a60018f26ba33006690bb50c01a24061f0fa018ba7f47f60cb8528044804066fd8bc014c840156026edb8531905fbc9d119c01d0b01a20063a8192c060d818303b508ca1798d84c94c881968060f001056ff0658c7ec196b067fdfe5aac32e10a01770b84d53b041965060e400c1974003065dc0081aae0027390019a449be0a06ba419b8065d01972065814f1ba92f018766b2245060a16e16e819ac064e019367e86a642a4283fc0eb0ca852805db4186f0ec75280419323bc75cb94a052b41d81e9700506680e)) (cond (Nat.blt j 17) 0x10620019272018e306c8d2fc19ef060a5e8d6ddc9c18f52376a37a537f72b069b55152b460ff3a0062f400649818e86781c18e2064c12d819a64be065b819ee2019c974a932a04ec018277a15b5420725063cc8d5a85e8dd2a54a81728069a920e86548052a7a3f6da810fa37b062e00064841920064ad1dc3e0036a4dc14b8065a019e8068d01aee074064e019305c18e2062f018ba672141808c43a1d0a0136e060061007542004025d08414e53a846c065066ac6bd2cd2942981bc00b306691306ede590c4241066e5777f00da940041924067812c99c0437036a22a730007421205ca90c6817fe061f819ec002b82c82c01b384a7066d5377b4af064fc19bf7f97ed7735a76f7654931b0418e42263f187a654a0419ef67136a7777736fb4bf36d3af06485be59b41a3b00d8642061968cac100dc86704321952014a50fec87804407b472ecfdb6a04da018a5d94fd3b040c65d32b05972cca810628439000a54a2065b019b615ec1524c8681365749321a04ea87e56da1ea55281765002841f419a4009643105da41b730a94218050cc01508501068c418ed43947347b064ac19f706ac569cccce9803a1d08100e8744047c8cc03fa1d20100974110529d1a403fae10130196c47400ec74604506600fec860723fb128100c87400400638c242b0f0312940064c018e2064e3f65042417ff (cond (Nat.blt j 18) 0x107642080493fc864b92b041be50f806390c065f86874a91b04197f52d2869d39c1ab90e60feca480618ee4ac1a4c863a040122126060fc03219501066c87e818ee0c85218041bbe062f5b0689c295fb548429d04201277a7c864a04197717a5254bf0ca86480400fc0fd066b65950c641101a220a07e84fc52c874b93b041af50074314041972271003f13e419a906cbc2882064d47cd2dd3a4ec02cc3a93dc1b76068c419ef063952b0bfc18ad6a7001ae70fb06be83b61d2010669c300dcb8705499490eb42c52d12c0196852206ddc1a30067c018e24a94ac062998f800f54f507d066fdf063ac3a10860126d068a01aee065c81974064d81b3a4ec2948019bc182bd3c09ec032a1841060ddfc5edddfcdd180629c306684eb81ae196e4ac106a8018b86fc52a068a004b97f1062bc329886010019385235214fdfecb9090428c19ac00ba92306132d8a8136d6f4061f0ffd8c00064c803f6e5412711690a54fe003a019310ec06cb52067bc1b5ed53a4197906fb018ed068a41871321d28c6c10e5950424123e76700192d0e7063c01b2a25a9049418e8383b650a01064dd2f539419f506b9c1a2342864623d3a3060bdea56f47733063ecf9c1a276a96a57af7ab0ed8648043fa192014f50653a3064dc0365514172e661bb65681069bd94bd69d0b44ab6c484e8818bf0106f6062e81826 0x52e41abe0e74218055cdccc4dc19d8fcd98585932a0e810655b40698019a21783e147f064f818aa06c881afe162c65d92b0529c5983b401711722c032a1d810689d5f418631419e90eca878055d95a81cc7a832990a016a9061a5cbc329952010605b433f0019b517007509095a958061ec18330a50ef0ed001b7c066f95901a7a56c069c81b3006c881c71065f029032d8ca0163bdb631090508dca98c6812e1001b3906cdc59c707057c57a57606de0800dca87040372e14157c00ca872041b6100cb872041baa066995c14f09861f2d928106923506be41ec016106ccc1a850bb574570060d00372a14187ca64a043fb2a201539005841994f819ee069b81b7453a52e08f8dce13c4ad81a38068d02d95a95a14f06e432e44fe18b88c066f819b6201af47643f6061b0006dcd4b54e41941c36062f53068dc1a330b556956753b1b812e00fec74043fb1ca014fb00c87220418f6343f9d06011c19b9066c4306bbc024c84813f0061980065fc4d81a3d0659c1bcfc0036a4cc122c626865a93b05dc41a23069dc187b64a953a04196c004c84d019f7068cd4e4ca560ca84280419264346f2117f1d3b64e810ca8328041ae6064f804bc0ef016007421604706fd1d32a0a81066904859b17d83b0012d12c12e0709018ab062fc19674e94c19bb068c418670654232888c1c2a063dc1d508201))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x5d72e0a81062d41c7a065b508028ee1764ec13fe064e1ec039d0420106595d2a0868135bc08bc1960006b81ba01b21b124a941ab513332c0b7541baf3a506bd4021d0dc15b206d068f81bb006ed16e98e803729dc1070b81ae706a9c1af9065e418e9874d93b055888e05069a1a881b6e06cf81928066f019b20075326054e88b71d764ec1ecfd87a045ac01ab1aa068e16d01aa253b064f01c2906b88197453e06eb019d5b94893f0193856c22716a1401aa1a9341ba706e856dc18019fb066068dc8066c54d01b391d6cc1c2806b841aa1065cc18e353a16653d064ec1937062e55855ac29d8c2011e9168dc8630905d72e4a81223069803b2e1e01a4b863a0569001a40819ab06cdc706e841b7b5a5069a419f30734ad53f4734791603a30068c6841a70101978126196901ba00a8068c1cf829d0860147200a7644051c16a9ce85d41b2c005f8680306df488d1fd6a401508441173005f940a32c1a315a71819f3082cc1b314336b3062a418610fb0fd0019e217917a1419f2067e89068a13281a305a6067b15c819ee642895e81b7c065270864a93b050c50d02d81c6206cbd2f03c03a1cca01065f9ed018be432066c01aba4b9c65d93b045a83c418bb63b7a306adc01761781753c6068b168819e856e068f9507e068e81a7657c36c0791f0065061a9ac01870064065a94b81a6c (cond (Nat.blt j 21) 0x11ad00ed870058ccaf819fb067861f6952813a8a5d632a05dec0294848106df80068e47c47c01b3f6b106e9c1cb80bc06cbe1ed952811311402550d41171064d590e542c1060a9dc92b01b7a0c8721805ffda9db8c0068d07b41b3a16006ca81ba20b7062c8ef41a2416e63206cb819e606ae97f94b42e13b992a4ca81068fc58c19f11625bf0751641be165064bdabdfdc1b2b001a321e91ea06e801b386aa00964350419f9072c82d17e4036e19410b87328051f129528018236b56b7064b41bf9069d528528819ff52a06ca54a0006edc79c79479832e0ca0106f841bbf5eb3bb6af07f6e306cac19f54735741e2c86d93b053f419b800cb866053f92ed395bf418bd1019fb52606ac41b2506fcd49001e31e11e206ba01ae206a981a01be25e606ef0ee16901b2870ae1ab11c14068d03fae9e015b957f1be066d538c506ddc19f1067bc98419e707764a832a053ed2e3adbe4ec106ab5be418b90eb6548041bee067d93fc1b20006f46f0806a8418c1bbd3b306c8c1bb75d1acf068bd5ec6e819b106a95a9cacd5f57843941abd6f50ad4e93ae0694f65fd4ef4f44b542a0669c19eb062dcc06dac7d9d7b64e814e7063c81b6674a653a046a69b2e1681b83d92b0403b2990164cb83a046a81aa3065006e06e5c576201be000eca74045dc1a27573069f4f06ed41baf074071d801d50981 0x55e81ce4069881d372c025d0c41063fc029d0cc172806db802a508813f2072e03f05d4606c06aa5ad53a421d086010c874280418696ab6612dc859d50a94c6810749653109040069c41a7422d0af638070d03dc5c1591ec01bb806cb95c81cbc068e83070a818ba318c9bd802e1d08106da53f5d8c50698c1aff06db5bf41977060ec022b069bcf901a42b58d81b2c570072e81b3827a073841be0068e11070a1bc98c1bd0b06da8a06da13f0406bf9bf037ae06ed8183a065d81b6c0698aa2e0ca8126072b060f45001a6d0673e207099bc98d01b2a56e072e01a36201b6654a832a041afb6f962d4f9201b67069e58c41a2d0618c03e60d41fed950904af5c9ca801a3d06d9c9065c402994cc1865d93b0403299501060c8af01bae2e07a8001a6906998884890eec1bff62762d06c8d59c1cb1068bdbac02a0c88106d81bf01a305af6e8622069c98a83ac193c3ac3b34bb0b8652804ff01a3906ab49a9bbc6f0ba152e0ca8106bc81af066c6f067436c203294ca0100d8633041a22070e0ec0ad32bb59681276001a62068fc7ec7e47f47e87f0ed01b6400d7644041f18941afb53f072a41baf0689c1bbd073f81b6706c9c9a4ee81ca00e4501a79069c42859f5ae54d002590cc14059818e4068a03fcf06fbc1a6e135204cbe59506413aa4b2073d81877ed7f96b041aa40ed36d6e64e9)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x48f47429273003810ecda41a3352241a920a05700a810e42f81ceb075d41c16841c337af7e500a6523041c2c21d28c86817e77a37a506cedaac8e0642426e131fb69a81a64d92b041b696e17bf0775ae062cc043406493b6be56c11be068fc006491ac06f41a3e010c42d8e0c8741805aa1a91af01b3407277c632950b05efccfc006af1c075a01ac18dda81bf813f35b89d988dc0194c8c1066a54965320905ba01a3e281aea52a11ee1d294868120cd0cec195eec0294c48106fe004290ae06884cdd94e486c1653920b05d294c68141a530a0421d04201009a09b02a19bd0fd5d54ed5dd28819fb001ab026826726b0a77dde0dbd0e50074f87b84cc1b7e06cf1b91528c8681a54d93b0454fe06af99b10f1a9952a18a8147f332068941863068bd52988681067d91a9ea1eb9e901af2768653a82b055b80261262073b402a1d0015671fb1fc4384376e576d12d070fd5b13e00194c941f965329059bc1a2b070d91945a44c7eda5a048bfb23e5ac13e41b56254f806bac03f6064e3b6be5ac1653a92b05a90006a848e81a7e23940872f06dd5da42f19941b3b57f073a4fe81ce0124074f01a67069a46061d52065fc1d1d2a54e8106ae01ab0069c1af13c01b7a12430372a6b4287cdd298ca81725727071a41ae54f21af57a62b57801d294ca81206001a7c235069e4fb81cc2dd9801b36 0x176a22a00a7423048e019a7060dc8f41c6906510183506ee5d840299500127f06ac8eda6a04012147c3d10c5071c11c97a1d990a81c906948281078003fd1e81d7246d009632304b3e67f5070857a41af100b843f51e01b240cb341d7046e101960141db9190841bfc064a819a400953030488819630ae00afc1b224760fb24b46c064a01d6e009630304193d0a96528041db5005410704ff01bf70095425042065f8f808e929c3003d91c43075a4ef9fbc1bf9071b41ae900adc1afb4700f50c54661396e206f90c981d6d063f01c30ed9f53b051881b2d5b95787f5062ecbb01ae7071841879060c4ef402b606df0029d50016bf06e9c1d3406fb5c859a41a7f00ac91b03c4ac42a41e9f43e075981c7006ef03e16f0606ca96e01cae06689fabb6be62c16694a26f76f1073941be306ed41b7f4fe63a852a0432d94e0100a632104d064801a784cdd81c3c7f85e27b67b827f06de88a04f0a84006bd519c1d41d615b70a40f306eddef45e02a4c86010096327041c3f07a7a1070bc1cef064ed58c1ca95626bb06dae12d94e811cc06f801bb272600a65300498c99298f64ac1081c36062c819ec067a90bcd279001aef5ee865a92b056e832194e01679001aec0e343e2a3064d01ca207b16f53c53b6b407377a070a0e9c1a301019a206681fc0035484c1070c419ab06dc5ad699364ec123c) (cond (Nat.blt j 25) 0x41a6e4e62f47a83b400ed865046a4d881b6d00b353a85bcccca06089df81ce22f3060981cb4241ba87367701c306b88fe0192a6e300a7412058855f01a65066841ced00920d613a051a307380182406fa818202f106989df0187400a7521042e9c8601074c1ce1a801c380cb7538041a610ed33c7a10c014ca4cb53905a54072f01820072b8306e89481ff0bb5de03a81bf2736070d81c24069803b158de83b63e5ac106aec8cc18710021120dfe9dd81d7c062e97801a2c061b81bf00ba07c007077b80245953812cc0201a3300b1634befed95290402c1abe00b32316e00a32200754240402018b8007063ac0181a22005069cc0101d750097523040081db7001b3c2f81364b12fa0644b817a06672353a4a4071c58066f40254c8c10d4dc1af6fed3209056e09d89d55949dc2b001334ae2f70610634a15570728818b03cd09d8818642670775e62686fa06db002f406ce0bd92b44c8bc8180188e3018e54a3064dc18614a05162b007284d062cc18af066e45d9bfc1c21363064ec1da5277066fc18e706f9ddbc02a5508154a932a0552a4868152a00a8542069534cac106d884895064c2c1066c419af069fd38c036a154172800741000403b6a10106d883a1c420122676d4605a52602616bd1772622bc2630049cbad288183655747524b071d818a42a50065421045b3fb64c6415ec0b7 0x400c23a13610045c81230051029f1d760ac1004071c40141c600054c1b310060743786330060723760f6006070061f8018184de152a08681005070840101c600045418bb0033818b00030818b30031ad06c8000cdc1912a00336f065a800c1b2b00559690015506a12500506d5220b80051c010d954f000ddac0081d60001b5d7de353f4838c075841bbb7e7063cc186f5fb0b706be41a61068fd7e8bc8bf83d9dcd3a831d4c60133312500188d3641a015b36175c36006b3637675370fd57b06c84193f0fe06bcc18a5062ac1c2f06fbc186900a8642057ec1c2667a070db1d764ac1c7ed86a04c8001093600f70040605f21364ec1004544880101bad0043384c3cc00cce429400dec80081c290135da07495e3ccdd3b8cd81826141e350073213043ec1b390053201046a01bfa065881866060981d38074d9cf81cbe06d886998e41c2c062e818fe1a96ac)))))

theorem ok : empty (outer blk 26 700 27 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 700 27 CC8.ok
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
