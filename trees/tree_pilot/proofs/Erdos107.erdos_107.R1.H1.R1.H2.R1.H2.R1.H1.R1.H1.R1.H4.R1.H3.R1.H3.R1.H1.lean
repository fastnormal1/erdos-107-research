import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,true)],[(837,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x403b72c01002c803b72941002c003b725c1002b803b72541002b003b724c1002a803b720c101400fb98404048036e610100800da98204018032a608100400ca980040000003f0429402ea61010090a300ba97604006e00c987504006c00c987304006a0fe00b98730400680fc00b98710402403b2594100700dc96504007c00db9610400d100258007806c00cb9630401c036a594100500ca9650400cd00248007006900ba9620401c036e194100500db863040340326184100b06800b98610402402a6184100900c97610401c18802e5d84100500a976104007b100261d941001e4000007c100987630404802ea5501002c402e1d581002bc02e1d501002b402e1d48100000017c100edc45040000008f04032e50c100400ba94604000000cf0402ea51010028002e1d101001f802e1d0810000001bc100b964504070021d90c1001dc02e1cd01001d402e1cc810018801d94c8101d00b54340406c02950c8101900954300405c02150d0101500854320404c01d50c81011007543004006300b872404006100b8722040000000f04021d88c100b0076522040180150c981004005432404000000ef040150c8810000000bc100765120404c018c854101100632130403c014c854100d00532110402c010c854100900432130401c010c844100000037c100b870204000000bf0400c840c1 (cond (Nat.blt j 2) 0x1009d43ae1d601005b42ea1d601004d43fb6d201005a87b82ea61201007b02ea5d201005987a82ea60e01004b43b6dce01004a0372dce01007902ea5ce010098c3ee1ce01004ec2ea1ce0100480372d4e01006f02ea54e01008ec2e1d4e01006e02ea50e01004c42ea10e01004e82e5d0e01008cc2e1d0e01007f432950e01007ec2e550e01007e42e150e01007dc31d50e01007d42dd50e01007cc7d81d950e01004806902ea60a010039c3b6dca01006802ea5ca01003e42ea1ca01003843b6d4a01002f0372d4a01005e02ea54a01003c42ea14a01003e82e5d4a01007cc2e1d4a01005c02ea50a01003a42ea10a01003c82e5d0a01007ac2e1d0a01005a02ea4ca01003902e9cca01003a82e5cca010078c2e1cca01006c01d94ca01006ac3150ca01006a42d50ca010069c2550ca01006942150ca010068c1d50ca01004d02ea5c601002b42ea1c601001d43b6d4601004b82ea546010029c2ea14601006ac2e1d4601006a42e1d06010069c2e1cc601005c42d50c601005bc1d50c601004802ea48601002902e5c8601005f42e1c860101c0dcb7080400730ba87080406c3b6d4201005d42e1d4201001b42ea0c201005c42e1cc201004ec2150c201004e41d50c201005ac2e1c8201004d4150c82010059c2e1c4201004c4150c4201002e803fb7141002100102dc03b72d4100000027c1 0x100eb3b10c864100eab710c864100ea3a90c864100e9b250c864100e92a50c864100e884c6610c864100e829d0c864100dfa5d0c864100df3d90c864100deb990c864100de3590c864100ddb190c864100dd2990c864100b9bfb72824100b93fb71824100b8bb7298241002fffb658241009dbfb258241009d0af3b7258241009ebb6a5824100ab32a5d824100adbb729024100ad3b719024100b84ad72e59024100ac3fb70c24100abbb728c24100ab3b718c24100ae4ab72e58c24100aa3b710c24100aa72e50c241002ff6610c241009de61d0c24100a83b710824100a872e508241009f3fb704241009ebb7284241009e3b718424100a941db6e58424100a8c9df2e58424100af899e61d84241009c3b7104241009c72e504241003bf99504241003b719504241003ae995042410099bb70c42410099f2e4c424100bbbf8c8424100bb324c8424100ba81f660c8424100ba25cc8424100b9bd8c8424100b9398c8424100b8b18c8424100b8298c8424100af994c8424100af190c84241006c83faa6201006c03f6a6201006b83b6a6201006b03b2a6201006a8372a6201005c43fb6de010031b600417c0031e20021e300a9c5ac3b6e1e0100a94598372e1e010059c3fb6d601005843fb2d601005e87f82ea61601005843b6dd601004f0372dd601007e02ea5d601009dc3ee1d601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100fcbb6a58e4100fc3b2a58e410108b2a5d8e41011e32a1d8e41011d8fff261d8e41010a3fb710e410109bb7290e4101093b7250e410108bb7190e41010bd08f2e590e41011a8fce61d90e4100ed0ff3b7258a4100febb7290a410109cfef2e590a4100fdbfb72864100fd3fb71864100fcbb7298641007bffb65864100e9bfb25864100e90fb3b725864100eabb6a5864100ea3f2a5864100e9bb2a5864100ee3b25d864100edbaa5d864100ed32a5d8641010ab6a1d8641010a32a1d864101098ebf261d864100ee3fb71064100edbb729064100ed3b725064100ecbb719064100efcecf2e59064100dbb2a590641008bff1950641008b7a9950641008af2995064100e9bfb70c64100e93b728c64100e8bb718c64100ebce8f2e58c64100dfbb710c64100eacdff2e58864100df72e548641005f72e1486410068766148641005ff2614864100dcbb710864100d9661d08641005e661508641007bf19508641007b69950864100fd3fb0c864100fc8d9bb70c864100fc3b24c864100fbb2a4c864100fb05972e0c864100faba9cc864100fa325cc864100f98cbe61cc864100f93f98c864100f8bf58c864100f83b58c864100efbb18c864100ef3e98c864100eeb298c864100ee0bb2a58c864100edb6d4c864100ed3254c864100ec84c6614c864100ec3f90c864100ebbb50c8641 0x1017c0c9d50681017b8c9d88681017b0c9d48681017a94c9906c1017a10c9906c1017990c9886c101790c99086810168a1db282c101780c87182c1013caa5b0c2c1014fd4cee5b042c100ce6617042c1016e0c86982c100eb5952842c100d8e10e582c1016c8c86582c1013e61e59028100d860e59028100cae16508281013ce1e4c8281013c61e58428100c9616584281013b61e54428101688c85d82c101680c85d02c1015f8c85902c100dcd509842c1015e8c85842c1015e0c85502c1014fc8550c281013a3fb729a41011f939bfb725a4101293fb6a5a410128938bb72a5a41011d9383fb721a41011f12fbb72a1a41011cd2f3fb71da41011e7fb69da41011dd2e3b729da41012abfb25da41012a12d3b725da410129bfaa5da4101293f6a5da410128bb6a5da4101283f2a5da41011fbb2a5da41013d12a3b721da41013cbb6a1da4101293fb7292410128bfb71924101283b7299241009f7fb659241010d11f3b7259241010ebb6a59241010e3b2a59241011abb25d9241011a32a5d9241012fb6a1d9241012f32a1d9241012e918f261d9241011b3b7295241011abb7255241011a3b7215241010ef661d5241010e7261d524100b9518bb719524100b8d1bd18f2e59524100b8509898f2e195241010f3fb728e41010ebfb718e41010e3b7298e41008d7fb658e4100fb10d3b7258e41) (cond (Nat.blt j 6) 0x528e16590e8101bad9ae1e550e8101ba5d6150e8101a859d6e5b10ac10199661f0cac1019f59c6e5b0cac1011c6e170cac1011d66170cac1019de5ae14a81018ee1d658ac1018e61d258ac1011b615258ac1018d61d650ac1018ce1d64cac1007f58c61e594a81007edce594a810118e16590a81011d60e590a81011ce0e550a810189e1e58ca81010ee1658ca810188e1e54ca81018861e50ca81010d61650ca81018dd0a2e5b706c101ac98cb706c1018cd89ee5b286c1019ba1db286c101ab10cb186c1018b5886e5b106c1016f2a5b106c101a998cb106c10189d7eee5b0c6c1018965ad506810188e5ad4c681019fa0ca986c1019f1cca986c1019e90ca986c1019e18ca906c1019d94ca906c1018d21da8c6c1016ee1d6586c1016e61d2586c100fb6152586c1016d61ce586c100fe610e586c1016c61ca586c100f9614a586c100fce10a586c101988fd60ca586c101981cca586c1018f94ca586c1018f10ca586c10168e1d6506c1016861ce506c100ed614a506c1018d0f9e0ca506c1018c9cca506c1015e61d64c6c100eb614a4c6c1005855d61e594681004fd08e0a594681004f5ca59468100ffe0a58c68100ff60a50c681015ae1e58868100dfe165886810159e1e54868100dee16508681017e94c9d86c1017e10c9d86c1017d94c9d06c1017817d0c9d94681017c8c9d90681 0x407a0c97ea6b04077ea97dc6b0407f4a87dc6b0407f277b987dc6b040772b7dca6a0407a2dc7ea5b0407a0dcae65b0405a1b8dc95a04057fb8da95a04057db8dc65a04057bb8da65a04076b987c65b040579b8ca95a040577b8ca65a040770edcf64b04076edcae64b04076cdc9e64b04076adc7e64b040768dc5e64b04073b987dc4b040773564b96dc4b040722a96dc4b040728563b86dc4b04072cb76dc4b04053fb85dc4b04076953ab96da4b04053bb85d94b040539b85d64b04053f985d64b04056d98dc94a040533b8da94a040531b8dc64a04052fb8da64a04073972db96ca4b0406f6b76ca4b0406fb987c64b040529b85c64b04052d985c64b04072885ba94a0407a772d96b874a0406f1875964b040729b96fe3b0406f8edcf63b0406f6dcae63b0406f4dc9e63b0406f2dc7e63b0406ff4f0b96dc3b0404eeb94dc3b0404ecb94d63b0406bf987d43b0404ebb8da43a0406f56e9b96ca3b0406b9987c63b0404ed985c63b0406e3b94c63b0406b3987c43b0406eb6bfb96c43b04067aa96c43b0406a6b76c43b0404bbb85c43b0404bf985c43b0406b5b94c43b0404b5b8ca53a0404b3b8ca43a0404b1b8c943a0406ff87c543a0407316b796b873a0406fb6b596b543a0406f0876a43b040677875963b040675874963b040673875943b04023d671879653a04066f879643a040))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x43250ca012640074322052e4484b0b8521805cc8b8149cc428123990c4241010d51949ea9430907aa50c641199dfaa5d0e41527430a0549d0c6810b85208048cd8ac61c8240a94e63b050f50b51d5d658ca81752961b0589c150842010b5210807aa508641b5c942a0407a366000dcb520483bf19cac4f59ac207d00572446e3aa67c2a46fe66842676c6ee66e456b122cdd9d650ca81b5ca94a07b6a50e4100ee91a8e999e0a81be86e8a91599a936a7992c101e803fb6a2010fdca58043f729e010fdca8804d0fdc98805ef9184fe4ec4de4032a5c4167063c2786f26ee1b61b23e200ca951069f254e81060809e02e94ca0111cf58fdd658c281a87c63b055ec03aa3f256a12a1a46f80753208050ca582c1536a5c943a042dc0103f7192010796ab6696371b11633bd4bb6f300dc435054d82f869803b14653bd0a97f966d67b2b10fd0b8532804037191413fb1690764308055d007fadcec98a04077c7f8dcea98a0407637eb98edb7a0407acec9fe6b0407aadc9fe6b0407a8ec9fd6b0405eded9fc6b0405eeed8fc6b0407b2eb8fc6b040060d361ff1ac101f9bb73e9ac101df3b27e9ac101793b63e9ac101ea2e3fb5a8101e9ae3fb1a8101e92e3f71a8101e8ae3fa9a8101de36a7b1ac101eab65fb1ac101db1ed3727a9ac101da1ecb723a9ac101d9dec371fa9ac101e8b65fa9ac1 (cond (Nat.blt j 9) 0x12affea6109056f1f99dd01f003990d416e3074d95e64b042dc84201952a61b06df654a81011c89d074ba2640c032151c13400fec8580437214a01c87e63b04ae56c404fc332060a01a8ce17e88f05f00062e82b9aec1950a418670bb4fb46b4333310750641336b90ef00fea65043f7212010fdc858043f721e01609a7fa990e410818220643325f42361760018724652674bf3ff87ca93a052b0987ca94a048fe1f2992815fc3c37fa7f81e21ba77407a07c2ae85c932a056947a40460262943a60b07f990c24187c943a045b404ec2f84244a442006385ee1dd8021d0d8100743110418f67fa85ca64a061729d28185c974a057c5d0a982c1749631a064ca982c10b8420807f98c424184c932a046e40061fcbd97062f9dc8e2f836684c973a040325cc810fdc738043062c9bfc2e10ca0133c00b8c0321d041304f3f990424101fb418776ae06b67800fdca404f9418230774b72ed3909cf859fc0372dc816a806a3ccd9be0af8c009875104695c86df2a56810c18b27660b83208044008a0892a57992c15af00ba0c9d042813376bf62fa97e65b040075210804ce19a1cf87f80061a818fa4ab2e76e770025d84c132a6ea3fa061c1cb1b90ca01e47f96a199aa5f992c11296a56d76407bd0619cfe0025d90c13bf6c18e476573f0764328045dad725d281b5da94a04186a72620025d0cc1 0x17b11ad060c4197d0f63b53b73ff0ed7af0dc973805f81ef8e983c04764a97c64b053d7b1904241422012a418e70fec988046e93c325f992c13ff6770e13832990e01dcafe6b040062ac193507c76812a77a00dcb4205a955d53952b46b45bc025d80c10eb3aa0ee4819720609838802e0c88100b832404ea91a0fe02e0842017a1b4c973a04f00b4326040372a5010b421080483ed3a97af7ad7a93750bf0b5ea64109047b03905803721ce01c87e64b041e43fb20a0167382c941a06506982c101ff801d0c8010e1742961b040061e01a44f51ed2cd3ed58c18e07350f72b92b54e531c84872900ca97304032a54c173d77937b065f047ff7f92314018617e37631260f70ee0ec6a15f5064cc49c2e90ca010feca88053014f8de98f1de86f8032a50c10018714ac06272e0f0724061d803f729414650c3d02c42aadf6a568122a7a600186e4a90ed7f77f10b22290f04757bb0f17350ef00186d2ae784c92a14e1c8028dca83b003fb290100feda40434602c4a91c3faa5524173176d0a236f7a1065c0895edc2ac3ac381fb43b00062c5290a993f93b1991be80372a5814750ec72f7f17ef7eb2231fbb5dca4a05ed1cd1d4a582c10beeca8739042e9790372a160185a432a0729398ec100186147c27e1645ca893913f14b0186a0774362c3721c2010dc8728043721d6013f93392e31f9)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41d4c420100dd002994d4187ca63a06df2996810f90b7532804da802029870696f51353753716fd723c95e64b06df725681061a4bb5ffc3d5912c0bfeca6109072a7992c13f97e187ca43a049e006e53d177106d43501bb84b81a653262be6666fa2a036a0019617bd07ec97ea4b0725f90ec16e56bd97ca43a0772bf92c1001927065f4f81da97584f586c83263221dee17b034cd918b8ad09e98a1db9e51ca5042813ab063ec06e61da881d8c8201349b7ca63a06df2992813ed6f162333f2af01d9025f21c2b806e10087431059f01a376386b627200ec94504ceedf7252812402dd0d011403b473e6782f8a87c43b0418e1060ecdfc218533776126d002dcc82014b1b7dc93a059a80432610b04c99042813315fd001969068b41a4391ec019bc0638818707f27f01ec06000a96130402a585417343a454192f0dc972805e0dc9748043725d6010fec9780403726101009732104ff0da1ac01b18f802a504417f7b5dc93a04eb019ffec652190465b9075a87c94b0578aa1f196c11d27eb753942b042d4c82010019fd7740bc5a87205e46a20bd2700dc943805ce590a81ec942190590a842c1739420a04009fa10a16e96c0f018ddedc19f61818f176d38d5a11e74fdec97419043e01d90420197ca64a043c9783a99086413390064fa5aeec642190509cc9d842815be0ee33600193e 0x12a172dec643190419a2ec631090549d8c6811f13f242c6f636c007a80190c8815ea063910a10b8dab2a50c6417f3065f400668419f743443a4600b10b0060f83dd206492d7725281064a41977060cc6d87fc183100ca94205991ef2d7299281242bc2c431e432d2f767f62f7e50b500a9433041e10a01972018cd90e842c100a643504cd58ca842c10659018e6759430a047c3b250c64133e065c9fa00060dd0d5ee418ff065b4a856dd9a7b25d524197ca63a046e86ac18bfea6320907a990c6410688d49d84281065b0799f88fe0ce0006194398584182373107e481c8187b0640e2081a81c01940060883941f418c3841891d8a52a064d81d83f0409cf8eb0bf16b99c01820014a41935475061d5cbc1c018793af2867370e170285d759610a0418a4064e0ca00067d9ffc3881e81802f9f4731d49c19330730f91ae00761020419640a012c061ca1f2906810e1e990e8173268ac9fe800763a373700a641304e913816988001d1a0b806a802f029429c186d7f964d84e85300a964105da99b0bc8ae0019040014bd7ab00ca4130445a20f006a0629018303e83ec3783ba528a95c43b04e1a2062a51952c41b0400658018357f30b606e502c9333b075721062061acdec0261cc411301757f0515d9d801c01c8742a1b73e4062b0192212137487ca65a05ca58c681653a41b058c6902c1) (cond (Nat.blt j 13) 0x11e60ebb5d874a061f24ca817f6438067907f485d0c281001ab706ae86ac9e49e831311231a70b743280419734350019fd0668019f45ee3e0062e89f2d7650a811a2b5c932a041f81978329610a06a1f58ec1fec6109049fc032984c1da4e63b0650a986c1b5da42a049da90b186c15e81ad0019f24f9061e44c49b578c02d4c901062bad7250e8126f03fb250e41ec9f64b051e9ed0046b067a418ab16207d062a46f41af606bd01975065bd1e42590ca01008532404e941ac18b32e3211c5dbcf84efc4f325398ec1c94ea3b041c818677670678c9884a419370b9420806a5318ec1061dc4ec1a7a990824154b8bfa8c4241001a39062b019f2062c01978069d019e0062804e41d0196606406bac18a245fc1be8fc8ed0ea8e8002990c41006431305a066f04cc3d818321a438a16e668061c9781981fa99cad729d281063642a30b043290820138029d09c1237721a30b04183138197d402e14420100974210545d082810019b50693e7444a8dfdca4187512e064ed906b82a170cac1662065a83019b4d8c7f199d7f4186716363d001a2b37c7263fe4f83a600ca31305badf8402a58cc1067e48148b509d8c681642a31b0419261aba87c64b058bc4f41861637010858c2c10608d3d72538cac10190b0c6c100c642504893b188424100192f064c58d57c4ded7eccf47b81a39063d41871 0x41aa017906582e3b252813f906e99ebc1b250669d3a41a6b067dca901dc3d52ac1931067a552ee3c19253a77fd23f18c8241dc63209058cb042c133c062b1b5203605701f90fd842804196384da63a04df3b6bf1ac1063ec006aec400c96130418af7334fb72f5418a7597cd7067a46e1cca582c17620659806655691f2066ec193da84c63b04d67406791c221371ce8121ccb182c1060e80060ddc9d8d58cb282c14f85640dc84280613298e817ea3383340ed84280613718e81001931069ac19e30e1063f41b6a18bf488c1af30649418e1629062f418e30628c500c97450419320818f0060c18b978049d88019bc02a5f18ec1060f019b85fe00192d06aa81a67066fc2f418f93fb06bbc18ff1607d1cc1b6600c984504be0f801920064a03b25ca010ec9738054f019b62ea121628063a8700ed984043b61d60187dc63a04182900c9603056e0587dc32a0419f700182aed9f63b0578dc86582c1066a019f4ca9f63b061f64ca81edfca8a043b61d201001ab64b306cf9d9c1abd064fd2841abf063bc18f1063e41931061069c81a3306095bd58b4bfcbccbbc6909b94b54a5ecdeb5ead5d40214c98146a0b21f075a066b819ac4b837ad94e63b04c5bb5eb0629c19a10669fb27d8ec100ca933043724ca012221a55f800dc850041a2b1b60638c3fb61601da9e63b04b8f61f98ec126b)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1122064f8cbc1a3e0e4001b3c56d0bb7c1af106fe0182106ddc19f953b0fb06bec1977065d45a0037260813a26e42a8501a6857294ca73a04994ca63a05acbb2bf9ac17a7062dc197f3818611f15a92bf4a30b95bf068fc0321ccc14a6b5dc74a04466b87ca32a05d328ca8106a841a330bf4f500cdcce03a4388056906acc3c403fb294153a16300a6323041861064f7fb284241fea320904cc95ae50b286c1642ca1b056cccc44065cc3fb662010bad94ea3b04006aa81b8e90b8d0f00065b41ab22750c032e15c13303c196e4f07726a006281598aad7f019be001b3a273066d54bc32f25b15ad5f95fb0a6066f53bc1879061fc19373f92aa32b7750e0579b5ca43a04006c91ab46f418f1561773063ac2060fd3b451ba001b3e0678019b22c2e14c2012b02af061bc7b819b9537420a053f800853208047993a01b78061e04b00065e41ab306ce419bb06cec196b065cc1975066b41bba7e306e2d51ac3650096430053061a16b8186600b84320418e953900b7436046c46b8182210193685ca94a05d9437214e010658018341241e006dc8006bc01aad0618c19aba8dc94a043b250a010094321043b250e015a500c964705db1fc88066a819a80ee87dc94a05e0ed8738043b25d60100eda8405d4e58ac17651b506bb5da93a04193400183b5e1065a5db4006599b33206ca01938 (cond (Nat.blt j 16) 0x101ff5edc1bc5d41aa90019ba066d85d003190d414f706a9ce8018003250941064aa487182c16b906bd6a770ca81001ba200c9633053e9ec0193a0629018646d5f06a46a9d65886813ac621c30b04006e9875bd7e316606acc1be10698c19f9067f41a35069f41ae506bed6bcd5b700a963504193c061993d85bc18a006caa5d70cac1065fdf0676633b57b3376a94c32b05d650868117f58e9ea4b0c6c148006eec1a3d067cc19f7068bc1af55a900643210418b40fe06406cd02882d0e063981a360689019f0068c0a063d818f0ca9f64b042067945001b75067d05e11b83e83c61f7192817e90bb5bd62987dc43a041aa2001b76070d8183f5791395a33fb0629db37eed6421907299086414a506e356bc2b41a2fa87d64b04ea0e946067a02a9d6590e810c8b01963197f402d5090137a008edd64c82810a7061c800a70689dfcc9ad99418e913353b002981a2606580193e6645f813237653ab5da92a0418e7b5dc64a049a0193806782a4b186c1759210a0403700709818b3069e6d7699281244c2a5358ec100a9435045c80318c8c1065fc1aed06184018c40c1ca9310907653b0ec1eda61090588d2001a7006b901a3c335942c61b0423730f43fb7e5069a4192b23801ee1bd0fa819b20f417f001963065ac19690ad0e0066c54a65d718ec1065c2a3725e81069ad5d4dbc03250d41 0x4019040c1075410804f062dc1aab62d06194aa41ab10d6dd6e41c650718c02e14c011b0069c01a7a268064a01a7c141a2a060f819b61fc2bb001ab306fb97dcd0719c1b3306bed6a41cb406f5ad0064213054c81c72062c81aae06a917a0ed818b8062e99d018b6062d0a9819ba061898a98e01aaa06aa0ab018e00754208046068a499435b35b52f71ad064941a79ca95419041a26060e819b236f2b700196306584a82572992812b0060e01922068901a76a95c64b04006efd88019b4126060e01834066b04e990b042c10dc6438061771928127a1caac18ff001aa806eec026148411d7ac6527071941b2906bd41aa3069e41ca8064062cc18f7007542604ea818ac668062a818a8066b81836069f81a7c1ec2aa85dc94a0403255141070e038c8e09d419fc2a6060c018fa1320ed853804006ed40325914174206ba479c006dc1fa04e806c5e97c41c6c06fd41a77068b41a2f068c41a6906be41b2f06fdd78dfdc3061557ac1a2b065c4187b52b7ed062d41d8c42010c19b406c9043bd1b21b906ad8ac8006ec17bc1ae5071a845e940196f5293defc18b3061cc1a2906aa97c32b05fa86dc1b223bb217630a04006ec41ae206cd81c67063a818e81c798ee41ac606723f19086410ee42b4270f1065e43fadd601067a97b97b01a81aac942dc1b06dfb6528113e468572068b81ab02e3)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x5699206cf81b7206c99d0f84c0325c8411b006dfc6c419b9769721c60b046c81ba80019ff00c61030650f186c10f706ef50f0030c40c1068f80370c50157f001c31073c41c7206a881bb60739c7a418a2305068899b8018840c1067e50e05b829edf7192815660b7420804fb05c00201ceb070b47940318c441063ad68c1c7536606a9c187d4e90658c9841aa5071b41ce27772019f566b5c906ed4447f698424106998587aff6a2811a207c440070a419600f15623e06b6431068e01a34068b85eb253d8ec106cb41b613039c025cc44117f06db8d001c26064f41ce406ead4771a61c10b0419ee66400d64350451ed0bfca94209044fc1a3e47a1640ed94280653698e81001c201b8061c41937069e41c61072d81afdfc9420907aff26281edfc98a041bc5d44068e14cbfb6986413ba87da63a044ec1b261686ac6a806a9108c1a2a16c001cb006fe12d4036984c106a881a7afed610905aa6dfb5928106c886a05c16f01a2606be8ffccb4022367da43dc1b04ecd4aae3b692817750019e46300b1066f01b7c942c10b047fc1aef001aba06fd57f94072e41dc1d89064a94e818ba5b406ad97c0ef818e067c062f818bc2ae06788186a06ac81ab0063a0a0caad0c80214c841064bc18f518e2c1a3126d001bf306ae01d14e01cb75fc1c18b85ee3bc062f01ab00639880064215059e419bf 0x127b192b43883ac1abf06af418ad062a41a371742b117a00a6425049f49bd08d4d929ed765d281621a30b043e9db81af2271974a32b049c80071ddba17c0197a6725fa624065801a360f7072e81bb806b9802e144810628c18b7062a418a5068bddac1ab91f11f20c6b41b7d092889dcec018b106bec07ac0f7181bea0e81f7062c01b6600032a51c1251fc371086010f468032909c187dc62a064870c2c1a21c30b041be306efc384029c84c1062a002a5c9810250b0c6c127206dac3dea530c6c106ec81b700097413049a41aed0628c006ac81aba07b06e896d01ae4072a81cac0748c8c08bda981bf0074859e1a807b84d05c81c6b0b606688036e15c106f841ab500d98530402e140811024af5eb77f069dc6901a314704e34e14bf6a56f50bb0ba202f06d50987e46a18b46a41b6b06a8cdf948c1ae9001c6b06fb030bf0719c197e06b801ca8073f573247b2201a2e942c60b051072bc19e73a0101c51b81bef38007194197c06d888b848868419644bca94dc3b0418c1a7f0641a501bc01be8073e4194e0660670b60b51b00908468c6c45fd2e86902dc1a7e1f44fe62806b901b66379015e6e3b652810b24b801eac03250cc1061f01ab8073d4371082017a300c942704867c5b607298ddc2e90820106706f9444646e9ca942190690b706c13f156f0677bb004841a68069901a3e1aa) (cond (Nat.blt j 20) 0x106b912cc1c2473268025944017b50602b8001bac0739c40635e4064c01978069d9b1266f86a60768c18367f0066b019b66e2a95c42b052c01b7377d009653004f7e837c522001cbc0605e15fb065d44a4032590c10c18a60628018fc06288196c06bf99a15f8032504c125bcc8d41b6772923677d23706fa40073841c6b74197206dc01d387e45be5f8069c1500a9643041b274e94819af35bc4182f101afb06284196b00a941305cd1ddad7298e814e3278016e8192600643200419ff06c8c1b3306ecc18a1065b4306cb65d710ac1105f93a53b000629ea5f10ec17b406ef80072e01a670609c196906d9c1d2f7bb06ebc1c2d5b5305b0594dbf2a50424106aa1d4a506c1a92c41b052e85980062dc1cb4416c460668da8c1afb06fcc1d6b06cac1c29073bd7ac18f5200219488163862400c4325041975069adba52881c37526431a0492bf062801aac2a12a621389df81aea061e08590c281061f52d41b21161164130001caf06dc81b22071a01bee075981b26073a8b063e0019508c15b55e5063bc1cfc00a9645041d714b1076421805ed5b8c187d061edaf4ae81a67b94fe3b052f0a83fb290e41516430a041aa80eca858049e36938cac185a421a040070bc1ca56ae2640b80b1074dc1bb82655ea073801be40eb5c9f419666205f626f066801c2a00ca323059ed9dc1a7f16a 0x15f606fb806ff6fb4f806a9d5f589d290ec129d281295ee40072f53cc1bb606dc01da86246fa06a90006fd41c6500a6545041a2806aa8599be01da4070e0182e06ca819e85e043c113d0c9d502814f70619e1d3286c106bd807b973976b3fa06bd40075841bee072a93f0186a061b01df5072900190c141071edbcc1d7f070ccc9d902814ee77a736065e80190814137f13f06884078192a074a41cb3601b64313cdba01ce80096546041a41f019b9063b58fc02a55041063a0f9818e4066c81ab2063f01b640694e77e07ba10de02070c0df4dd8df00060a5df5bad36b7070b53a5ffcc9d44281100101de20609c014c40c16e841946902c1070a5fec0007532204dd81c27375372652a41b04dbdc91f981da6424001cfe06f85af41da306ed41de93018750043101047781aac634062f8019500c1521640b041aa6061c032994a016ff0708d94e902c10719885d4c28100c198f01c2a06ca1af81bfe06e8001d4c8010618dfcc1b25874a60b041aee069d032994e0100800875230401d48481070f9c80186006a818d92e81c24003075ec0101be2003063c402194981001cec068060069ed88d7a490c1b270649c1933065dcbe802a508c135c89bb1e881a2e4b5670060e9bf00063b41baf073a870665e7064ac4a58105999bd8ec19e9066b41aa306795bb41c6f69af5afea570cac1))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x10b1076dd5ed5c81c73071ed2b5cf41ca357957a3aca643109041b62572873ca1b0400ae064881c3652700a7437047577201abd7eb06b9403aa5141067981c2c06ea94901af006afea641905cf5cfc88588c1de9071f56e90cd4e5cca842c1061b25d3286c106cec00769c2a01bae071a81dae572569455888301c3000854250401508081070801de8074c077241434e94fe241916d54d01864532610b041b3f002901daa00b8522041c3d42d5b7539001da1075b01d6d0a206ea01c64076a15b158cb53c527641a0450ca4328041bfa06e9018e4066e8e98029d84c142323a060f55b56b81bbb85ca43a0418f84e15b20018f1064958ec19f300ca74405388029d04c13aa527410a0403299101521463001d6307806fc81dba070e81df1075f95894e41bba06df818ec074882901db1067d0192867a064901866526410a05084197d067b41aed5a60053202041b344b96fe85ca63a061729ce810aa3653af732a40b041baf5350718e5ce906c100193d06ddc50096534041af2065a1b800194c0c100dc944041a7c067f0d941c6c67e670065d0d9dbf1db81822077801ca643e062001b41a41d3806706dcc1ce76f7076f41bef6c1d884201521067f1cd01d084201399ec1c6906fdd5901cf31444f83ab062bc19a506ad41b7322c3ef7a94a87e17b30c1da9070f53e418334fd06cad506982c1 (cond (Nat.blt j 23) 0x43e48077fd78d6e81ca1070ec1cbb0738d3d41861073ac28018655bb095c41a4195cfc1b77001b62067b01861d298ec15e0003d81bfc55b89b076801dfc074072b88072c01cee5ed25452e53914196a3ac071f81c17801c41cb800dca45040329050106e98029040c10c1e81cbd060ec00f2076f41966077e01c01cac073a8ea01c7a06c5bc06d070d01cb447606ea9fe81a2c3f706e915a81836742a10b041a79061737003c01bf63c037291c1077d41b41ca90739d798036a514106fb819c19623a40620dc4328041ca5074b41d6706fc53d403b2a5c13e2464202074f84003ac1df1071cc1956d41996b01cad141a35101ab93f05b4072f41ba3ec431090418365ac003a41def5aa072ac1c3907094ef96dc05af00ea975041cafea7420904043dfec430904db0193a3e246c011b57dd5f000e206fa01d3c075b01c81de8070901801968071e8346c07590192e5f67d2b7b3f6a2814e9001c26076fc3801c19077996841ca206957a0600098641041c676401508481069e1c071e16a01c20070e01be4064c93d94854dcac1200a9437050072d42190ca0118ed019f606c9819b0742a61b05fdc02a58c41072901cac766873a61b056895ed0c6982c1002dc1caf076f41c3f456852541c6f06fe41c79101ca11dbf41a3f06cd61d28c6c1641a30b05c002c001d9080100c742304d8c9a18b80 0x41cae0748018f806af83078d01cf0072a17bd7e0206fa01be6063b17f18f41c6a7e24f206dc00190c81a79071a4a8ccad2b82e00071c84b05079b01c78073f80261504112573b121072dc18f322c061d41ca3069ac1b2f46f003065d00081df0001d7d070b819dbc0d738079d81d3a072d01caa07ae43882072c07191a019745b3070c00127077c81981c2d4c900ca432043f710e015dda4a6ed735075b41d3707ad8390506e9c3cc1e730729c2fdbac3fc1d235b96bd6bf065a41a3f06dbd3bc1c2d2e64a9562061ec186b061b42f56cc1cf70ec063a418ed5b7fe65109042edac01ca80048d5981c290626eb21ccc1e71072941d3507ad02f41d21090ed5ed3e41b677b5004881ded0ff101c281c185ba9cc81d6a074d01eb30e10064301041ba30ef079bc1ca36e70fb073fd6d41d7b5fa072b41965068ec1c292e24a5854a61b0549c18e853d073c82e000ff07095e6e711cbc1e6d072841d3107ac02e41ca9072ac1cfd079941b2f060f403a95141068e1aa1ae10f80372dc01072941c6b070941e3d065a5ebd5801b61575003f1b6e8078e1b901c22076981e22072f81c76075072916f41f0207953f2ee06f003ec1dfa078841e41cb3072d5a6e7078dc1cbd5bc07b0728c1d5e5e507407084d065bc1da5073cc180ec57c8e654cd4f8c06fe4a5b2420183061742ca1b054ccac19d80)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x52d81d344b37fc005c41e776ff16b4a662616a001e3b17006906bb1ce01b7e1a2073806bc4076d01d620739019360618818f6071801a2a1a57d9b03e99a5ce548281639ca9521905bf80071dc1985b41ae973506dec5fc1ca907bf01b270609def41e7706ddc1be700d964505ff1eb8193a32d141d28009652004362c635383d52b3b65042417f41a0074b0006f8c1ae573106ddc1ef806c8dfe42064dc19f97bf6f728cd80061064d85e81cfc16e47c0095320041865074cc1db1075fdca54c281729531a054d904281531640b041bff729310a06a4f106c100581ca01b6e7b0079a81b6a06af01bba073f1bc18e58f2a1f50ec1073d418394e1065e41bfb391d00071d04ed7079a01b6806db002e6144166c0b9532806a1750ec146f637562634001ca01374c4e9033a072e8d7ec064b01b7a070d81b7c06baaa17592c172f208f53f588c1c752dda41ce5081c61635560632004d41c7e444e0b7ea06dd06062d01cb42a606de1cb9888e06de88f01cb0062c838d99ea17192c16f337f0ed85280617710e8123d432c60b041b7c001c791333067e5064941ae3070bc2148420106dc9ca17f0cc81cb206dd13d81c6e11d881cbe0064323041b317bb0ab0ac0af073a47235072a54d11e8b8819210064325041be822b4b063806cc81b34235474070e00073c41ca95fd0c1be5004a84b8732e 0x41c316a906dcc7a01a67061ad9881daf1e90658c0186a402a15141007075f801c1da1006076880141da30040769000c1f2200207c8c01a3074c41f0e8c1d25381a81eed074acb17d6370cc735081d75060e418352a7073065cd6981d3f073edcc4d06e9c1c3737027e523001ece881d22095981cf207490d06928183a141d2a07cc41b74065a85b818fa077981c3a06b89cc01ba607ba81cfa073f8a8c8bc753a066f8007a801e83072a4c068074a41ea53a10748c9060e4463b074841f3006f8c183307afc1d730659c196916d06bec1e3e15cbc1b610718c1ba5073e4a886061e41cf162fca97419058c80079f81dc1e0a0660749c1ea337f074847060dc021d504163807cb419e472c141ebe075c01cea06590196616a06c881ba2732073d89fc406be2df71968106bf41b3d3a5739542a041c7e073b1bf80074a41d01e3e081d6d181881d2337b073ec453f72d073ac1ab3063cce94017a074a01cc50610748819e072837a073f0021d518117362d060bc182b06eec0319514127c72a074d01ab0952c61b040078e45d85fc1af273e06e91f985074a01ce2071f9ab01eea07ad81a24068801aea00ed98604186f0609418018a70658c03194d4185dc63a05c95a88006b17206bb9ce81ba01a4072b81ce27e207c841b2c068881bec0c1ae60628818ea07590182206580b074b826334a7660) (cond (Nat.blt j 27) 0x541fe681e81d930f748182e077801e28079f13d0efd0f0ce83a45074e9d6590a816eb752931b04cf8bc40258c481003cd007424a77c077881cfcca74219041a6b85da74a0404ce074b41c41c01c8f301bc3c0b5f70aa52b00c9851041aba20edc1afa7bea95dc4b041825073dc1db70699daf4025d4841b5da74a041da700ca975072a5d0e41ca74209041db800037260017746fc0050691680070769001c19c4b802019c2bc0207a5acc01c7a002e149010051e61640041e56a60031e4062a00081cf90a701c073e02edd07ba1ec99b9fc81aa8381efb075d82284060f0e8c1ae601b71f61307b9dfc41b3d070edec4010c8181071901c6c079019073d5a0b807b95fbc1a7334a5e1459acb075cc1dbf06bac1ef87b37eb1d2ccd9802e50d41078b81ba2072987841966141e2c007510205c65482811ff526430a04196b062ac1df3001cf0542cc1ee0666181d6e09fa81ae60659841fd017062e5ca50c281078880441ced482c01ebd7e7069ac5ca87549056e08662ca97549041d6906b841eee7a97e14a933c7f3078941b79071ec6e06065bdca5442811ef077f818a400d382a910ac141eb97e306afdefc1def076d41d690dca87804193e062c92932a50c241a95c31b047cc19e40091af281a7b341eb57bf068fdcf41abb66a1a977f075adcfc0259488195c432a041a3f06ac5ae81b3b 0x400840ee28390010d096cc0101e20004078a40103a56b40101fbf0042891c50e11230053018f70040e6065a00119073ac00c1f01c200065c4f82d4018182c00506bcc0101bbe003072ec0081f2b27f0020ba061bc0081e20001e4c2c81360bb07572611ccc1d7906bd58872a5cc6416f7c64310905bf40241d81bc2c8c0722370b4184cc1b9a53072307ecc2a8b8f250c42416f6072f5498c42816faa85dc4b0419a306de4cb1ccc00c1e260020789c00c2c9bd00081db3001eeb0b00a712b1019c2a81cbc07da41f670618002e5d1816b6181cb9da84309041a340a04c1c7c6ed72c07288006b0680aa07be819c1b01b44a01a715ff066f43077c41def060fc1ec9b81f6806cec1de30752720770e50b9510805488186c077a81fc1e7e073d0007b982ac195bd440b9432805ba802e5d1010018819df0a2123066063c01d6c6f22c43a77ae09a07599be0706d99c98078284895d077c49cc5dddffb190824101f0a12240fe7418dc07f1201d3f41fa006d06cd549d90281071f83c00372a081361721081d6106c8c1aa34f66e206ebd2d40060701eef641f03f5bc89752910b056a01b6591a430a05afc5993d8ea01e720190fa071c41a79631620074f4006bb01ed8079f8a076f01cd4a50c28106506cac182f07785b9c244ec01aa307ad00079)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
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
