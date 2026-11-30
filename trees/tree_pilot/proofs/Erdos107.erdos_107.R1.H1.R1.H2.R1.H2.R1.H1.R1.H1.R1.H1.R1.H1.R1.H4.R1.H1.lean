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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,false)],[(18,true)],[(1693,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x101300edc82040000006f0403b6e10100280036ea141001f8036ea0c1002d0032ea181002c8032ea1010019003b661010018803b6608100000013c100edc7204007100dba7504006f00dba730400a500cba740406c03725cc101900da97304006700dba6704006500dba6504006300dba6304007900cba6604007700cba640400ab00ed9620400a900dc9630400a700db9630400a500da9630403c28c0366194101d00e97650406c1fc0365d94100a00b87610402002a1d94100600a87630401002a1d84100000003c1066009876504010036e954100000027c100dba530405c032e950100500f985504006000a8755040799009875504008c01b580261d4c1001b4031d9501001ac031d9481001a4029d95010019c029d948100194025d950100000017c100cba46040000003f0402a610810040098747040000001f040261d141004008754704000000af04021d514101300765460404401d9510100f007654204000000cf0403658d0100a00765360402001d94d0100600765320401001d949810000000bc10076522040680290c90101800a4320040580250c8810140094320040480210c90101000843200403801d0c90100c0074320040280190c9010080064320040180150c9010040054322040000007f040150c80100800721020401801484001004004210204000000bf0400c84001 (cond (Nat.blt j 2) 0x1004f03b6d9201007cc32e992010089c3f659201008943b659201007b432e95201008b031d95201008a82dd95201008a029d952010079432ea0e010078c32e9ce010078432e98e01007d43b658e01006f432e94e01007f031d94e01007e82dd94e01007e029d94e01005a43b660a01006cc32e9ca01006c432e98a01006bc32e94a01007b831d94a01007b02dd94a01007a829d94a010069c32e90a01007981d950a010068c32e8ca01007881d94ca01007ec32d0ca01007e43290ca01007dc3250ca01007d42a50ca01007cc3210ca01007c42e10ca01007bc2a10ca01007b431d0ca01007ac2dd0ca01007a429d0ca010079c21d0ca01007943190ca010078c2990ca01007842190ca01006fc1d90ca01006f42d50ca01006ec2950ca01006e41d50ca01004ec32e94601005e81d950601005e01d94c601004d432e9c201004cc32e94201005c831d94201005c01d950201005b81d94c201005b01d948201006941d0c82010068c150c8201005981d944201006a031c84201006982dc842010069021c842010068821884201006801d884201005f829484201005f01d484201005e82d084201005e029084201005d821084201005d01d084201005c819084201005c015084201005b859410c842010039c03b2e901003942b40372e8810038c2ac0372e801002a4036ea5410029c036ea4c1 0x100bea6150864100983fb4c8641008f8bbb6e8c8641008f3fa4c8641008ebf64c8641008e3b64c8641008d828b6e4c8641008d028aea4c8641008cb6e0c8641008c0c8261cc8641008bbe58c8641008b0ada618c8641008abf94c8641008a36d4c86410089b694c864100893e54c86410088b654c864100880ae2614c8641007fa594c8641001a8ab3f6ea4241001a0aab6ea5424100198aa36ea4c24100b9a61d0c24100ba4b9261d4824100180a8b6ea4424101cdb95109040278986510904053724c4241016db93109040272986310904027e98531090402ac0fecba80402200fedc880401ef0fedb880402a60ecba880401088800c8c40188c80186fc0372a5c10041ff0032300031bd0021be009f89ec32ea6201007bc3fb71e01006f83fb6de01009d43f2e9e01009cc3b2e9e010079c3b721e01006d83b6e1e01009b432ea1e01006c83fb6da01009a43b2e9a01009f43fb65a01006b03b6e1a010098c32ea1a01006a03fb6d601008fc3f2e9601008f43b2e9601008ec32ea1601006bc3b71d601008dc32e9d601006ac3b719601008cc32e996010099c3f659601009943b659601009b83b1d9601009b032dd9601009a83a9d9601009a0329d9601005b03fb6d2010088c3f2e9201008843b2e9201005d43b721201005903b6e1201007ec32ea1201007e432e9d201005b43b719201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012fd5288428100fea196442c10109a152442c10109214a442c1010ea1e4c4281012d50e21e484281012cd52484281012c552084281012bd51884281006b7fb6a5641006b0fbbf6ea5641010c4fb36ea1d6410069ffb6a524100cf372e1924100cf3729d5241010a5093e61d52410109d08ba61d524100f836e995241005effb6a4e41005e8ef3f6ea4e4100eebf6e94e41005d8ee36ea54e4100edb6ea14e4100ca372d94e4100ecb6e994e4100eabe6194e4100ea3a6194e41005a8eb36ea50e4100bfb72e10e4100ea36ea10e4100e9b6e9d0e4100f93e61d0e4100be372990e4100e836e990e4100de4efa61d90e4100df36e950e4100efceea61d50e4100dca61950e41004d0ddb6ea50a4100dd36ea10a4100ecbe61d0a4100dc36e990a4100da4eba61d90a4100ec4eb261d50a4100d9261950a4100497fb6a464100490d9bf6ea464100488d936ea5464100d8b6e9d464100ad372d94641003f0cfb6ea50641003e8cf36ea4c64100ceb6ea0c64100ab372d8c64100cc4dda61d8c64100cd36e94c64100ddcdca61d4c64100caa6194c641003ab6e50c64100db261d0c64100c926190c641009f372e4864100390c9b6ea4864100c936ea0864100c8b6e98864100c836e94864100d8ccfa61d4864100bda61948641009c37290864100be36e90864100cda61d0864100bba61908641 0x4bd2a6e19281014be1daa52c1015de1d6a52c100bae1ea59281014a55ba1da552c1014b2ea364ec1014aae9b64ec1014a2e9764ec1015ae1d764ec1011eb29364ec10148ae9364ec1011db29b60ec100af13faea754ec1013f2e9b54ec1013eae9354ec100ad93e2ea750ec101592df658e81013d2eb618e81013caeb654e81013c2eb614e810149a132e8e810139e1daa4ec1014be1d6a4ec100a8dd2a58e810138549a1da54ec1014921d254ec1012f219254ec1012ed4821da50ec10148d3fa1d650ec1012da19650ec1012eaea364ac1012e2e9b64ac1012dae9764ac10148ad3658a81012caeb64ca81013a21f2e8a8101399d32e8a8101391932e8a81013be1d6a4ac10128e1da8cac1013ae1d68cac1008fdd2a58a81014d9d690ca81014d19690ca81012fa1d254ac1013852f21d650ac1011d52ea1da4cac1012f52e21d64cac1011c21964cac1012d21d24cac1014992ca1e50ca81014911e21650ca81014899650ca810148119dda10ca81013f92bdd610ca81013f19610ca810119ae97646c101192e8f646c10118ae8b646c100ec14cb646c1010fae8f546c1010f2e974c6c100eaa0caa46c100ea1ccaa46c100e998caa46c100e914caa46c1007b5d2a58681011c21ca546c100df98ca546c1011b21ca4c6c10109218a4c6c1010c214a4c6c100dd94ca4c6c1011921e54c681) (cond (Nat.blt j 6) 0x1ebfd98a040632eafd98a040630cbed98a04062ecaed98a04062cbaed98a04062eecfd97a04062ceafd97a04062acaed97a040638dbaf96b0406a4ecfd96a0406a2cbfd96a0406a0bafd96a04067ee8fd96a040629c87e96b040627c87e86b0405a9c8edb6a0405a7c7edb6a040674cbed96a040672caed96a040670c8ed96a04066ec7ed96a04066c5f987ed96a04066a570cb8d96b0406685faba8d96b04066656ccb7d96b04066456cca7d96b0406625f4ba7d96b0406605edc87d96b04063e5ebb87d96b04063c5e9a87d96b0406245e787cba6a0403a15e587cb96a0405e8dbaf95b040565c8edb5a0405e4ba8d95b040536cb7d95b0405e0ba7d95b040532cb6d95b040532ca6d95b0405baba6d95b04052ecada65a04062452acbd965a0406225b4bad965a040620c8d965a0405feb8d965a0405fcb7d965a0405acbad865a0405e25ef87cba5a0405e0a6cba5a0405eb87cb65a04033a5e987c965a0405fba7b765a04033b5e587a965a0404fdc7edb4a04057cba8d94b0404eecb7d94b0404eeca7d94b040576ba7d94b040574ba6d94b0404e6cb5d94b040570ba5d94b04032c56eba9d54b0405ba56cbad964a0405b8c8d964a0405b6b7d964a040566bad864a040564bad954a040562bad854a040560bad654a04057687cba4a04057476cba4a04057275cba4a0402ee87c964a040 0x4029d48016a800ba7230401650742a507e012b047a45a95a54a21224b376957f0a965280490f90096535057ad8441c41ec07a15a65a24e007847f0ff4b073b427277275618b190716ff0fb6a25745d640d8cc07e2e51d7a86f52e802a1c8810f42e2518976e194e41b7d862a0432e18a01ed86539041a004790f94b6371db6543904c3832d94a010eb0ed6a8292cae9950e4187a652a0404a51360645bf96543090486ce9c1d504201654931b0400096431049b488d6c832e1ca010b8652804bd4024d90b0a8652804b0e14a6011ed2acfc8989c6ea0e666d0cb7528044ad1a43a401d508010b87428057e1c8da56a060269261067b7d865a04de819565b107542080499654319041d8c42010743108061d2a4ec147c0b70a86328076e18c641ed8631904d3006f347e590f5bf0ddc785518c42814770b20075436050dd50281004310005098c42810764108042a190a01ed86419076e190641cbfed8a0432e19601011891c8c9edd7652c138c00edc89d781bac0258c8c10ba75280429d4820100a75220429d4914a829d8ca010e636429498c428120047143b0e40a46a852722a2579429d50a012fd57012700d943507b650c641ed9421904150c42011f7ed93109056cd94a4c6c1010cc1f13851a42f129659508641654932b056cce99ba05b0066cdbaf98b040636ecfd98a040634))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x127b57612e0651715f61b162a5660a16b40664b3b7d854a04abadf5952814377e967806600ba653061e99528156c1a70a865480402e194410cb8548043f143c024c854127a54c8241d86e95b06df618e813b2ff61a814a546f0e85213b63fa56810686afd64e93b06df590a81014d88b564297bb66a2b3b7d953a0480efed865190590a546c16a5fd9510904045091ed99954c40254c8c10f2b7d932a04ab02fda96df6192810e072a631a040314f03d14b1888fed6531907597a4ec13bb381d4c420106fb7d954a057542931b0405360ee532db6521907b59486410cb6548072ffb5a81013d94c43a54854b54ddfc97cd7dc1cad9764ec100b9656042e54ca0100d9535041ad06370e600754220401d509010b7542806d5364ec11786791aa1760cb5428056f039fa59486410a340032d9501736cbfed5a072ffa5a813c8ac28a594c4241fe9310905ca94c681d54e93b0599adf550a81013a5c7c036a4cc16797be4ed4f952376f3b236a43663d625623682dd4ca0126d2612250b64f60fed878046e86e04c07f96cd44a62b20cb520806d75d0a81314d432dd0a01b76d94b06dd364ec15fa5f0b64d93b046b9495d6a18e8175a864a05d6a0ca8146542ded8320905d698ca810cb6428047f9af404ee0a64ad12d00cb8740468b2ffb5e81cbfe98a0578f5d3a4ec1fe932090407c02dd4901 0x106400a874004032a10c177b01d942dd2a96dc85724f8062b4014c84c17340075324040294c90148bac32dd52010b75108058f1e912bc029d5081002c17805e188818647301de887dc3d47ed9f19b98f89b5529d8a8163923a2e60b95601a01a10a5320805ee8f730cbfe97a06d35d4a810f4d75e93b040060f9c99ca95e47e56a96d96e97f04c4823b58186f4dcb0cd4025884c14e219336a874a92b061d364ec1396c42f48887b036370671f261894032e1901382914d429d9f005a52360a5061c8447a53612f1872242188c05a412bb75d93b048d0f060ddbfdc8c28c18705b316b7681601e81c01950d41654952b051d94c8812b0a7532807b61886411fe74a862a057f007623f01e0061896a56b58b42e1952011e74bf5fa1dd2994a8133ced95219047d47fdd2a14e8177952807766f07a001e159c79c5a53858a032e1d2011e273c5f53ea00a87420405a10754687fa6a90b15a513d5641e4575060f1bf43f82b82e1cca010cb7328045909a82b9b8490710b50744be061669066141dd7532910b054bd90aa46c15f51f6415ec6d91b86d95b055144b4046a57f13753e56f6e1ea54e81195e1b806ccedb8651905a0cb8648044a4056b26206b43e7f067f57b13353a1ba06a191a8fd87b32dbf96c16bc66006e4efed9510904b9b59394ec15920b8642805af46a8dd83a4053b6f4766) (cond (Nat.blt j 10) 0x5dfbf64c42411ec00294c4201332a5b863a055bd5f4f847806f948c78401c03fb64c11ed1f35e30056a72625fb4fafed9319046947c402ea1c015ff0aa00db874048e459c2d006235ff5f31bb0f3755a86d0ee8186277323e7e517a2a41e564ef84b02c03b90187843ac30e46e90e9db65319043c45ac07ff6216c41bf5f11b2061808f1f8d5a173bc12a2e80f13b81782a21e33c025cc8c107e5bf23f07d4e3061d5c90db4dac38c5f828990e546c100b061f17b97f981af060f48e5f8159543b91272e57766b2061e43b9384187372200963130439d90a4c6c11790e500ed95504673572bed9530907b54c424136632a1a372a931a048b5d817ca1ea4ca81017d9053d3ab7623fb30ec5db8398381798eb469c18352317b816d2771b86aa061c46b96d402594c4146c157bc4dc8a8fe0295cec4e04e44e84ec68807f25f4394eceadd90391790694183322f7b616b2751b628ebc3f42842fddb00365cd015b2061d4025d4c414690c4d459c89d7b0cde1ea552814e40bb0024ed5f0294dc63ab7683a573c0e04b3061941d44d54acfd431ae1004ec061c57bc91a0060b88a9ec54d853aa0f87670bf5bf3a61662701b16a33a473b4b20619069d6f5e908885f10c81904c44d42c94a81d908201425310a046acfc8fc31f618a81730017ac517c060a88998e56a08a16a88a80321d101 0x59a43b2152012aa27400dc855061e950a811aa564157d8abbb2ff66c1ecfba5a05532e4e81100c54d93b046903b150a01ecfdb5a0406741ad3ee67f00a95300418fd7ac7b2061e1bf1af299364ec1654a93b05ef9da03219520117354a930a052f4037219415ac283fb21e01608843adfe84542a91b04024c404162d01ef459c7f590ea46c162b5670fd76407ddc6531907b3f6da810ec654804007827fc8eda6a045a9581cfd1d006637f60767a416000a531104014c84417207a068e8dcd9bc295364ec12fa72d1796e900a654004029951c1060fcde0388029948812d52a18e812a6060999acc817cbe59486411ec0c753280499bb6be5ac11ecc7eda5a047b039c0321d0810ec874804aa83fb1d201ecfdb8a040066062f5db16ec02190c4100a86310472002a10d417291e02d0c0c34062f62c0626be6ee6fc6b200a97420418ae6731673b43a8fed9439058f0bd49dc02a1948116e6755b43662fc17200a6322055298ca8173f7af72352a631a057d477681b900a543104da9bf50a8c428100a84220509a10a442c1fed91090404ed1661f553d0152b22ba2f63b073f7a54ecf9654390559c7bc1d3b63e5ac11f6cbed87a05ea19ea92dd4a81009946942e194e010a66691fc5b23f267763b62526ca7b865a042854b45095d47a8cf4bbc18b97387a44e51f11e90199cf983b64ca01)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1067a85f9281cbc306194899972e4e811280a501bb3654c42411aa37d01b9898cc23d64cb93a044902840063fd9e98891813a94d018a70eb8628044cc7e002ea19c123f727b6d954a044f168d4df6d4c4241fd531090403f65541ecbfd5b04c85932d4e810ec64280400a46fb5bc5028f71950e410c18f473807f577543b194a0126c0a826b0028418ec26a0c7f4defb2fe5ac10ec009a82d81a81fc226b0684406f56300668c186b5b63985b4065d018230065437072fb21e8113b00ecb8704c1c807b6f62818ab33167d6c9c432d4ca0110ae802e94c8106494276816d061c9b1f3707c806ae062dccd0193816a1859c1a83b400ae0772418062b7009310305a91ab1bb58a0197b0618d6b8640700ec874056ac3b1d520144a062cdd72e4e811620650e801ba58901977060fd6a83b2196012c03b2e14137236c062bddecd01af1ad402ea4cc15e2fecb93904ab432e596010139c3b21ce0163a51b84196913c00753260401d8c981064a01839060d4c937218864110dde1ea442813ca98024c41c166d01ccc03b2e0016badc86549042fdaf5aecbe002a19501135060e8310fa721b64ec173b07100a857f4cfc5c8079ad42a150a01db854390772150e410eb85280403b215014e1419bc2b8d2c00ec8708053bd7843b21ca010ec87180556ac063a8d943fe1ea4c6810bf854a93b041fc182c 0x10629418752a94347ab01cfdba5ed1cbc32e592010ad1c9542c4187d063c4a06a2c1d0187359ad08dd0c8182f31ea5033a38f0ef0ec0628d1d8a9ddcceb80083894d4cc9cb475fb0ae6e70a37b212e7ee7ae0e9188502c0187c063c09069281cc187255acc8d90c4182e2dea0f33934e0ee0eb062891d4a99dc8eb40175009310505caffb64c2411697ed7ad33a0e636e3663ba0cb932805eb82a84a81a2306885db2e4e816e262c00b9435042a9db2e5281061d41881b0e0609cd063a43b1d0a016ab22e74cb93a043b219201061a0029d91013a877d10cb997b1928100ec656043842f818754682797653a0003c1706290187a005310105be032e54e0186cb95a0561f73bc37c87a653a05d8000638cea81edad03ec366e6fa067e86b99f92c1cfc18e1068898a01c41c81f018b50617e50eb3a049ecc18754c00638818b006e6f10093211059b1be0029d888166f37d7b67767b01e2062f818ba654a92b0419f61aa0e74ac73b38f061c40062f87cd5953d418ac01dcc2a53f17882f839003b2198162757f00eb86205173743a16d0619c2e1ffc2f7e55086417b63a3002953e16f9ebc02a59001064a88a1f81fc1ff1f0a35716630f00a50b973000db65504b62a931a04189b954c4433100ec864044ac98c1dc9a5d218ca811b6062b807db89ba819252237a97b53707a30bb146d418ad) (cond (Nat.blt j 14) 0x1060e5d298ca8174a532a076d8c8241632950b06594c824184cb63a0612d94e813f343bfed9509040069f568cd9dccc0069f01867422060d54b81a780f72610874108045f10950ad0a508c1830066c0182e52772756f56d064d819326f384ca62a04723b438662063d42d1d2a54e8184b953a05da32e7b56c1631950b047a5d298c6814f301ea02a59520137d2aa37c2ac3e700193b13c06712757a37777206c6600e11730f30e87b30ed07b6e60646e41c1939064d41a7a6a0069c889a1d2e4ac10e81fa5277b67b43f14bf0da842e03ac7dc3f0391d2a18e81060a40069bc183a1603f5060a02a1d2a0ca81063a5c99972e0e810019357a31360e20ed16d12157463a76c0660613717bfb2e564100ba95307fb2e464174e06885ea82f9d841c9af5a9dbb4d068ac1876062e001d909816f0063fc48721764ec120f9d19498818a6008653304d063ac3b210a01068842951b049bb721442413f9c86d95b058aa146817c18626e7065d81f000688818af061b5ebde96192a4ec12391ba77655086411273fe29ff42908a4000ecb65043c55918a82dc27a14a452c062c418f70a3002c44f1afd70f05633607e077c064d4eed0e439c187ac84d93b06e1364ec165ec84a05972e128176cb84a0577b3062943df19364ec107b6bb642b91b0527f10bf0a86318076d8c424154cb63a05d32d8e81 0x14e84e24a24a047a3fc3ac6ac00dca850418fa00ca872051d8e9818ef0668cd72a541a0498dbb45b15c41964cb9ed3b054d906bc00d431305ca50c6810019b42e95ed066998f43b214a010f65c182b17f1314b21735f2064fcfd0ea9ae14c91a8182f0019b27ff2e75eb06690ce16c50aa4c68152a931a0418f2063a93d52b48dcfc418f046d063988ec197a5ef5b123c3ec060a0182cc86d94b05198eec07f97f822e062c11ac187e7418e400a9722051a01aa6064cc1c818f106aa8e81ac982f93818a934321d0a016421d082010087424051bd0f419740b800ed935048d3fb4c424153b5fd00d5313041939729531a05a97fb654e4172a651a053c59464c2c1063950a94428101fac1a7a0649c1a7e3746a60639418a343c43e061c5030bb402a55001061f01a2d1e0069b610a4c6c1072064bc0150844173106a90196c6250ec86280437f517e16a169dc864390538c88cea10cdfe08b85a8667563f52f6ad6290f50e40f40f71a30f80f90018bf2e7061f50e018b1061ed0d10d81a7406484032a1c0100cb870051810f93c8aaa1ee552816a91ff677661e990a81064a4884196152a22200ed82890a43fb29e011760e87428050850e61f2992816a401ef06c9d0aa46c1742931b05dfc3f007ba1ef06a98187142c060fd4e1406a884841abb289ac69cb43047643442e4f6060ed3e019bb)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x14d180193f4bc063bc8fc1875066cc58828c60650b006e6b606bf002a1c0811e92a44e33fd06c817bc0194c4c16fc7220094313055ec010c40813eb3ec064fccb0ac41c40067e8cbd8cc19ec6a3390ec193a4b7061c018ea06d9019f8067d019f243e06cc58dcbc978cbdc8c8a802b12fcfe5be41afc0019f90619ccb98c819eb6a2350e819394b6061bc19b71819335201c809f231067cd8d80061941866067e04eccb58c419ea6a1064c8e341a2f3bf061d050669802a5448100953110419a80676eb37c063c86290dc1932358d5bed5d419a20929d294872f3bb064e88c0d888bc19f02400618c1862067d49d4ca98b819e767e064bcb28187106637b318d1be95d019a1138068b0ef1ba1ba89436066cc02ea554100a9522054a4c4281063b802a550815419a700a950204192c066f01a02a81a53447e832194a017282f2064cc8a4cec8a019e974c862a0404fe4ea061a4192700ba8550402a14881003062913ed39cff4eb8192400a7527040067a01832268067d129c321c8201066c40321c90100c872204be97f819b7128066c509819250648528818fb6402a1c80126f729310a04032a08c17eb6b75756b5067dced928c7f03fb1ca01472c7eda6a0587a1640354c8c1a62d31b041926063d8029948016bc063dda6326dca9442810019bb067841825060a48ecbc17d019ad0fe7ca388 (cond (Nat.blt j 17) 0x10096533041a2d065c4196d4fc4fa064bc18b56280fe33c6be00ba95105b7ab7216ff00ca87504025944416bf069c41a200ef3384fd193bd3b43fa1d2011003b21cc152100fec8404498027026f2722710072b72b42bf5befed510904196e4fba62d51b049b49b01d89bc9b800defc00dea00081a32172001a31061f8ac4d985d19a819fd0688dae81951c81971065b53b819214c1a3d4f0141a2d068ad8f99b9d2a4ca813253282fa2673b67255e37234e70699ccb13c49a89a53841c42a3fb648641a64d92b05fbc192407072d065d80068b418771d9b12362666067fdad81851b8196d4ea063f49b41afa1700af2018a94e4146065bd5c8ad10e440095437057ed6bc1d90c601001a2a061d0aa8cfd98c19fc6b3791ac196a4e7063e89a81af70ac16d1050629938402a1890100a842004196a3ff068e599d0061f9acc19703ed3ef4752690a4569575066c8dd1d84196c001a27061d0933c660067e5ac1b4680659d390193d067c5e2b23ad001a26061c08068c9394ced8fc19f86af6919c19664e3063d89982dc1ed69cab45381ab56656ab2b272b06db16e569568c321c4201066c419ab73a1f73712b700da95105bf5ac57ccab832190a012ab4b2001a2210cdd8ec19f46ab5918c19624bf066d819e00d9310805ae1006bf9810a9e1ea54a813ff6f95eb0019ff061a4cd18e019f16a8 0x1213bc300ba876041ae7564441b68066a4de9fb93acbe0186e43d377367001d01cd4d464ed4559c196006a801bbd06a901976063f01dd3cd4c4186d3a23717e5064893ad4f5062b16e067b85c0187bb86d93b0418740cb6328052d05bedbb64e817ea2ab0eb654804aa4fd4006e31588193b069ec1a7f062f93b8df4db018fd5382dd214ca8177b154ec4b13bc32a196010ca854805f941a38065f1ced4bc182b2b774ca82a040062e53a47069e9f841a7206cf4197e064f829d502017e24f273a4ab0feca48076e188641a4c862a0405c1a7106eb8187a061e01876066a55914d0dc419670019018d4a4193006ac5676f069b81ba9069c01bad06a9c1964063f018f2062e48181afe47763d67d5215331dc069a0196600fe98404183a47213a4ec100c87400422ac52406cc019a12a7061d807c1801a6c06a8c18b5069a9276b0658212a54a8106ea018ed4724fc5240e874080566770698818f606be14b41960313fc1ae44f384a932a041973064a41a6d7b406eb92d8aa41836fd952190418737b9c8ed93a043b6552016e30c83208044065dc1967532a90b0419b2865a93b0499c98cad93880201a6073f53184a532a07e54c8241009f4d56c52c52a5707f6238134652b91b05d2948281fd9520904ce94e4044f06984b841a3b06de01bab62e0095312048ec3f49b4196c7f306bbd4f41b66)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x14e42fd3bf5a400d882c81ab806fb5133f671066a99bc1ae00609c1c2106ae89d094f206d915ece884066c8814eccb8c3fb212015ee5e800ca8400418e366907a002bccfc1fce13b33c06bfd5f16c1788ebc19f106388ec80064a8cf82b82ac2b01ab406fa4d33b66d06698036e4cc106adc1bf406aec1bfc6a60c7fd952e4ec1065c998c5bc18b1062bc6908f95cd79c19382f44bd00cec2ac19260a9081ab106f98a33866a0668c1ec4dc1ab506fc81ab307094680fb55c819a9064dd2f1a885b4bcd09578968018385b20751418be00ce82a8192224cdc03724cc107913506acc1bf006adc1820066ed5d819a91219724ec11ae74a653a04192f5ae57c0029419223360a606db82901ab47fd066e15cc19a60098651041aab06f804332664065f499c29c036e48c106ac01bef06ab87a48806b6192e4ac12bb064e41937758e019fb17d17e06288006ad81fc1aac06fa41ab0065b1d155c4b2ea2b36ef37d061f4192e5697019fa115bc19a2064a05e93fc22631fe7f92ba22117d2a506284187917c63700187c86cb93a049c8a8c1877001ab307c06ad4196906aa5a00dcb87055b472e6379064a986eb061e41aac7f323b23c2af56f06aa9fc41aa406dbc19b00da764804e8137f400dca77048ef1d764ec176a23c061c89989f819730ecb8780692e18a8153e013569065881aa67ed537 0x1063f11b41a6900a632004193f36e069b0db4dbddccdc003a506d8b1db64ec1c74d93b0431d08201070ec2e9d0a0100a742404029d088106cfd6f0029cc801069812ac29d90a015350698d9892a3e5908241063c5ae7b1fe5ac1369064e0da800c1bec3f72bf00a85420419e9067d56d97d819fb53c001af80e80e73780043211041af5009431204183b0b60653733370e81720c19e600a7540056c97997067c41a27067dd7c8183c063e0d84fa1a8000e40e23744c1b205b30b406317037106bb81c2b06bc01c2f00a74350480096532041a3a06881c063bc1f17a41b29065b819e84f32ee3ee5b306c803b61d20115da9db8321cca01067f21f694e815b8edaf95b042dc4bc036d060e018360b612e002ecdb019386c2f9906b981c230c18ef063b57f4480f981968a85b92b04036a0ba0b764d9c1ae4070841ae817e088b07066817ed9c4196617d5a1062fc6c800b90b736960d999c819e5201ae106b8c1ae506a8c19e700a654205ddd7c699764ec106cdd0dd0e8bc15c0b941fdfa0196d060914b002a150017793307356e96eb2ff066e0bb719764ec12ed00192e0b10b43640b24cd841ae20708c1abe17866d06780bc819fe32406ec41bfb7ef0c182906b80182b226331323065e94f4e88be01b32060959ac1ab62f92ef17700a521304be49bc18b832d1ab73257a6e606be8193f2fc) (cond (Nat.blt j 21) 0x41933db84209056f819b1bae12810629c1af4001f019ef0818a05b8064b83480067b98a51bc1e41a6206262f070d40066ec1b7707a06e91f63062806e882a5d0a011e52a3070f4025d0cc173c0087433041b16a9390187700dca750438819fd74ca73a04329d0a0106eb4f23306785be839c1aad6e206bdc01d5098106cf076a76616f100a6422050a98c6810649419a146f5b511994187d6f100a5422050a94c6815a90639d1e00069fcdc0dd8e9018fa004c81b41a6c067e802994c413606ec06a9c1a3f064881f800669c1acf8819be6e75f906dd41b7f0606c1ab057e3c1c2500a65350402994cc1060fc1e8e897f4029d8dc100a8537041a34060fc1ba200a74310419002a19081edaf98b05ba818f60638018f817c069f53981bfa06bccc4e87ec061bbb3f6de810c64318043fb19601c6eda4a071bb65281a42d91b04dfc0065e41b3a74ed048c19b006d9c0372a1c15f206dc1100c8746041aa4060ecb06a815b8afc1b635f35e9067a002a1958166e6b806acc1864601c20063b1bf8ff529c8068bc31d90a01063b4021951410cf441b6f620069c52f19d19e92ebe590864137c4e45fd37d3a8066e8dfcde848002631f500a76330419210c76328040065bc3e4ea81b6720031d090106bbc800c9746041a7656466506aa8183b6af5b90fa72110183300a7433047bc1a3d6b6 0x43a41b90f41a7a06f065941a3c67706fc57fc3063dc4065f42070819f50f01ca16235fb010fc6bc3a01a3b06fc19d81b50f01b819645fe0643108042065ec18f5069e01aae068d0a998ad39568d7853c17a18856ec0063c17a43851cb6e190e41679068c98a57b0193d063d51c81b20001be11ab43b0e406a065d932ee069dc1a54438068dc1b818e40658019e606fb82a59e81bec67c672067c019f24312342ef3819782419f83bc458a3213b4ec1119d499999d8a43299520113b75ca84a0418f106d9000e0071e01af70bb063a8ae54990c281db84219057add7210a81002f17e8e981a3f068a44a99c018ba06bcc1a730b76280639950a64318051a6ec84a041ba1dc842190696e10a81002dc1a682d7f435f53a12e3068e81a241250f766b6634e0071be96e192815f006cdd7a018e4002d41a663ad0fec758048dd8e9d7219281665071ac1aac5e55ed001baf1794290b20689574265fa0698c0364c4c15db062c4192d0658c1bbb07666763f06ee4cd58e41c67071941ae406a997ac31d50a01062f81b315e63fd2205eec74ed3b041bc294e101de971d92810658880ca8648057cc00a2062d81ad4990c681c6ea84a041b715eca5c742a043fa996010feca58057d57b41a600ca8428058e803a9d841203fae9e0176eb84a0578c00a2069dc1ab5061e196a1928165a842a043fae9a01))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41ba5073d81b7f3b39843109051c0306da1ed4183552a431a041bf7004b418f1066ec19bd42a831a043bc2ec03299141779db83109071fb69281071c01ab007606af16d31db652c1ecbf98b041ba464cb83a056acde9090012506be01b28311897e90b82e5ead7f01a357a306cf82d400699c4907a07a47ad8f84fc1cb1071fc18e0060886cc1c3206fb493a7068aa14aa46c10cb852804477806e96152e4ec15720c8542805b880476065a41931062f594a506c1074988e489e9b64ca813fe00785ee835f353d5f1653941b041b7e06595dc400fa4711e11bf1be3c1c77071d418b67225f27f86ae1a9068d06cc1ae1063a8d46e09de9be09990a57ac6634006f46f87803e51c0e071d9ab41af60b47215f17f7071d06a018b5068cc1ae01b2063a4c46d77f06cc819f30ab2a400a5322055bc9941b3543642a530a04183b653910b050dc01bc1b946c1ba0f5281c701a43ea6fd5ed7f3062c41a2f071c9aa41abc1ae06394800fed9507fa594e4146706ae01cb47af0076430041cbd067b1ec19b19c08f94f109d4c681427631a049ec9d94dc1960065901c39a64b63b04fc400ee06edd9e19c09c85d86ad6fdd2a54a811a06276733e20118c6cc3b06c41a3f67a072076063b01c5181b1090729818e265a863a059f41a62008653104bb418bc5c9b58c0590a066801b6d06c94ef804601b0 0x15b431df1de9e881ab706facb281abd2e86f872e06ae42a14ca01331203ec1ba2141ba45b0572067fe19764ec17aecbed86a07fb614e41005952f01ce95b673967f065d52a56dc199d8615364ec14a9cbed85a0404b92294b619f89cd81a3c0e1e94ca8106ad1bbc377906f881a16e019b963856a636012dc89c19c1bb309dc81b6d4b411f803e1cd01bb5070857ed6e55a01956dc02264b64b30defdccd9cbfb650641061e0187406406dd41bff6f25b706dac022422306a801cec069fd2d08986852c41901bb20748c1bb006db81b601881a000a965205d9099c1ae906abc18741697ba6ea47400a853205db5dbdd9c1a3306b911c41bb406ea13c01c244770d7891f402190dc1069a804b022006cb12b41bbc43b462069a40069f44e07f48f01b2b23f73606cec1d2a06dcc01950d8143d067b4193f13626306ad01aaa1e6428012b47f44d87e9cd01ab906d9c1cbf4aa6705a8081aa9060d1b4c1bff3f93ab061b01bb9064c9eb001fc1fb1354ac06d987f92a5c06e901ba8070fc1c3d6e37b10608c02a14801061b11b1d81d981ba106af5006edc18f85bb6700f1067a0562b47606ec41bad76806b851b430678819e4073c9e801b7506f8c1ae7062f1cf91d6d0f646c1007e52a52981d3606dac1b6f7b8060e81be7062f94a8c4281472061d401f74a706e8dd881ab906acc1b614a4) (cond (Nat.blt j 25) 0x1472654c93b04cb42b1cc40321958101ccc1b3a067cc19a50ac062fc3a194a010fe872805bfc006ba81ca31a626d4fd71ba9ab5ca150f6072d83b61960106cd986bf00eda95042ac1bf706c852f50f03b6a1a016711fc00da860041caa43e167062f1ba01ce37380eca65804d281b2a0eca75805cd1eca9f2d9281a7cb84a04eaf6d9086410e00669c1db167667710e80bb7650c42414740f60f2071941c63062ea97210a810b9019c5aab6e10c6416a6062dc023f06bd41ca0074c0193a5ff00ca76104be870b337a06fd02c419f1fd9431904dfd180023c2dae4806c981f01be806fe0029d5101669431a7cb85a059a8bd8dd80071bc5201b23069b01b734f707906f952f96fc1d786a57a406bec1abf6b66790c1c7c071e9c81cd9df84dee1b652c1257e0ce41bf4341b4006acc5c08d08d4606c8436aa06dc53d56f41dc1be34bc075d9a8de881abdcbed95a05785bc41d77066846a81af406b88186d0747e5070e01bf21ab5e04357710703e4731005b8406dbd3cc1d41be3075801b67619b1c881abb6f05b5095dd18dbf1bd01ae1576126065901b3b72a06af51991951a4ae177ee005b48c88d01ba80688c306d99c841aba6b15786ff074074fd9ac7f0cd819e506ba8193f5ae071d479ee1764ec16b236f2ef008c85ad3881c81bbe4bf3dcfdfac8901a650ca532804488af5ce81cab 0x46b81a7927406d8819bd72107b7297676701cef5d72e128106dbc206ddc4c4ef4f9c1c613be6694384e200aa078c1e5327206d81cac3a81c36727141981b7c77716006fb832e10a010098421041c3020efd9421905c80006c8c1cbc2a41bf2a65363c9b81b3c101ce767b07572367d0819bf15c74691dd4488ed44e84bcf89c94cbd2dcd884e43f5dc41941bf6072981a6b0018fa628431a041ca200a842309ac1b39062a038c1c31076881842b9fa01c2900a80b26a06ce01ce306e1a40629c1c43881c2a070b9ac81a39070e030667edc7ed94a05f981b2706db41c276fe3b3062009f86e41b091a20e06b0068dc1c36062941a3306f26806cd9c841ce13a2066ac1c2821bf4776d76b1366f9143f01841de5063e41c6e06fb0f8928ccf1bfc32a14a010ca8328054a0c42810689003aec7eb84a041b67009e0326206cc01cbb0ba070981bea06db018f359b009dc1af6072bc1a0f0898501770b9070941aff06b99d99bc01be906da44063c85001aef072b819c1b620b807090606ca01afe0ecb968041aea06b9019a67647e2072e81cb8075a01be706d9cef45d5da018ea067a819ba1fe077913e1afdbb81a22a7ec84a043537210c641541bf90048c3c81c76063ac01ac2702712736c1881b3d7db982cc1dba1c1d2b73a73e06cc41aff062a82c41c7506ae13e44060881820070bc1c29)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1069f419f3670742951b056cccb5b8c33bc7be3fc7307f672f43b3f56bd5360019c8dc1b9b06cb50a1780fb41cac0018943b97ba32b0ca642805eee992d4ec152c7f001641f6c8cc18dddc1c7e06fd81c9facff98981a771833b67792ad098c469d8b5f850901ba65bc00bdd0069422063e01baf06ca1fd802313943cbd81c7c77507006fd1fa589043fc1c262f4210c1bae0019d362a62d06c981ceb06ce19a11893e803419937418f506ab41b257267f362000b541a08b8194fe41a72637748653a05eec1ce406fca12a54e81198901b3200864188190bc81948ace074ec3b614e0106fb4036e15c106be5db41a3e61086413f34ab43942b06cb81b30842a91b041bec7b57630a8653804206ae98918819cd8f90e13c007080de9dca1ac018eb6aa06bed48c2dd1e51e00101de8004072800101ce700506d894e00241dee009077f002c1b6b00a06f900241bf9008070a00287e8c7340091f906abc0201a3400806a8402de9802de9c029ea00281aeb009078a80201e2b0080739d3d00241b310a965380401c1bf200606fcc0141bf4004070a400c1c72002071ec006cacab079c1ce406c94ab83b81c3a07d06407a5c18b32761b0067dc1b64065069ec1c68073bc6b1dfcd303073801b6a06cf81b34601afb7ff066f5dedbe819c1bfe00a7646054cc19ec6802aa1e52ac2c1e15067d41c68 0x1076ac1a39060aca2232392af071a81c70201961074d06072d96f11a07061ac19330c1cba066fcca9942815bd0689000b5441bbd27b5f2584072d19e41da9068dc8846064fc1d325e400a9656050aa5468120306e8c192f341cb600e2785ef4c18ea072fc336467b062d018bc6affed95190400b0301f81e82901e42882b5127607d417b402e191016730768c02ea10c12a60719c1822230071859dd6f4f9c1b68060e01862077fd9945b81d2b3f766c5b5066d990b646c1150a994681072ac18ba063e3b5be56c1072d32bb592810055e607d06de6197646c132a510a043b619201072a4506490026b0a2079069141cd7881b81aff064c5a864d93b041b3e64a853a041c361f8076b01ca26ee062bdbd3b63e56c11220025be32e5bb00190cac1b81a4cb41c9ea940c1be10cb86380598d5e10d5443b06f88afd77ab4683e8001ec1883064aa192e4ec167d06c94007c26206e070cc206ed41d6a7f0746d9d95ea19e4f953001d41ba507306b2610640720657e37e97eb1c036a54c10ed95280431723e32e72fc63986ed95a04f94bc5ee81aa02fe00c881d01b48f41d4c91c6c18019030ed9538041b30734664073cc182a634070a5fe01b62535538635070bdccccc41de07fc4ab7e21cfe51ed4e8006dfc1b7e0726c8ecc80c89e65ef5f941c2c00da95704036e55c106cac1b29070f032f3) (cond (Nat.blt j 29) 0x10050a959dcc01018019b20030f1066b40083c4a9c02de0a13c3a83a4294706f2eb3b03b20ee0758019637226663e07e20c1e34073e818a77763ae7705ecb8eda6a0549529c02e971d0e72c28c90ef074f8196100964350598defd285bfc18fc065991a5c941da90031803b6a10100363c069f40081a7e003602b4008187c002070d00081e86077a018ec4b6074b40081e98d97dc00c1d25005398d0dfc01418f6006783e8018395cf00181d740090e762ffed543904024ad82cd284020ad42d41f801c398025944c100706c00d9537040141ad8bc0101a989908800c1a5895800206862443e001982c42a82cd00e6101ce5064c81cef26700a64330403299101073fc18766b206ff41db2060e1a90294036e34380aa5f07aac42836a3076c41c2e06ff002a19441201876074fc1c7506191a801bf706eb91d5a84df400e10ae0620b70be297f8294184a9cdb01ea900a943004706de81b360c8653805ab81833071a81bf8141d3c073e99f418ef6ad06ead7981bf4061cd5f81fc19ed26857c077b81c72071e039319354ec1a64d53b059f01e294f772e2ad7285a4b8eda4a052f400bb366101fdb0b50a52a12e2779061bd9d01c6e060f418395743ed2ac428001be406f8c29040ba00db95304180dad0d41cf46283ff06fc81bf0060b59e41e8008182a002dd30a507a27d5f4617999ec9 0x10020c1841a6700324a63a003074e000c1b8e4b3003258cc008be052a80020b27ca4d412b0f606c3b800520036e1dc1005074b4019f46000530be40141901a6b0057c197e)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 6 9 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 0 1 2 <;> cases h 6 9 13 <;> decide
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
