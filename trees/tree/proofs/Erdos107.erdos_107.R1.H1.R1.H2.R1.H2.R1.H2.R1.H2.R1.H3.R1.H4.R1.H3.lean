import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,false)],[(3021,false),(1930,false)],[(3021,false)],[(1931,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4400dcb6704000000cf040372d941001d802ea5981001d002ea5901001c802ea588100b00ba8660402c02e9d98100f00c97640400b000d87620400ae00c87600400ac6802e1d901002a9800b87620400a800a87600400a6740261d90100291b00987620403402ea14c101600b97540405002a5d401002a00361d481002980361d401002900321d40100288400b87540400a000000df0402e1d481001f402a1d481001ec02a1d401001e440098754040077000001f040261d4810000001bc100ba9420400a400c65440400a200c65420400a000b654404007e009654404007c009654204007a00765400400b100f87350400af00e87350400ad00e87330400ab00d87350400a900d87330400a700d87310400a500c87350400a300c87330400a100a873504007f00a873304007d00a8731040085001e8000003c1008763404007700876310402002dd4c4100600a753104010025d4c4100214006e000007f04021d4d01001ac021d4c41001a4021d0d810019c021d0d0100c00654360402801950d01008006543204018019509810040065424040000005f0401950881018008732704058021cc8c1014008731504048021cc4c101500832150404c020c84c101100532130403c010c854100d00432130402c010c8441004008730504000000af04021cc0c10040032107040000009f0400c840c1 0x10ec65480402360dc65480402340eb65480402320db65480402300cb654804022e0da654804022c0ca654804022a0ba65480402280d965480402260c965480402240b965480402220a9654804022013c09865480401fe1bf08765480401770ba96380401750ba95380401730ba94380401f60c654380401f40b654380401f2096543804016b0fba9280401690ba96280401ad16409876280401650ba95280401b516009875280401610ba94280401330b8742804013a098742804013509854280401be0c654280401bc0b654280401ba09654280401330ba93280401b606543280401a112c098751804012a09874180401b00c654180401ae0b654180401ac09654180401aa06543180400e409862180400fb09852180401a406542180401630fa098760804016d0f809875080400f609874080400f1098540804017a0c654080401780b65408040176096540804017406543080401720654208040170065410804007200fdcb104007000edcb504006e00edcb304006c00edcb104006a00dcba704006800dcba504006600dcba304006400dcb9704006200dcb9504006000dcb930400b500eba940400b300dba940400b100dba900400af00cba940400ad00cba920400ab00cba90040480372e14101000dcb83040380372ddc100c00dcb7304007500ba87604007300ba87304007100ba871040) (cond (Nat.blt j 3) 0x403a4fd873090403a2ed873090403a00e9dc8730904037efa8730904037cea8730904037ada873090400e1dc84309040120e75420904023fdcba1090400bd23ddcb81090401a4fd7510904036ef87310904036ce87310904036ad873109040368a873109040166d752109040164a7521090400ec7542109040365fe32109040363fd32109040361ed3210904033ffa3210904033dea3210904033bda32109040339f832109040337e832109040335d832109040333a83210904033132c873210904032f2bd753210904026a0feba980402680fdba980402660edba980402640fcba980402620ecba980402600fba96804023e0eba96804023c0dba96804023a0cba96804027e0ec876804027c0ba87680402340fba9580402320cba9580402230feb7580402210edb7580401ff0ecb7580402260fb97580402240cb97580402222260ba97580402760fe87580402740fd87580402720ed87580402700ec875804026e1f00eb87580400c5c80085cc026a1ec0cb87580402680ea87580402660da87580402640ca87580402620ba87580402601eb0f9875804023e1e90c9875804023c1e70b9875804023a1e50a987580401e60fba9480401e40eba9480401e20dba9480401e00cba9480401be0ba96480401bc0ba954804008798022b1b6098754804023c0ed654804023a0fc6548040238 (cond (Nat.blt j 4) 0x100983b5d50a41008fbe9d50a41008f3a9d50a41008eb69d50a41007e3fb6e0641007dcddfb72e064100dd772ea064100887b6e60641008c369d5064100dbf72e8c641007b4db772e0c641007df7260c641007dfae60c64100d9f72dcc641006df6a5cc641011e3fa1cc641011dbf61cc641011d3b61cc641011c86ef721cc641011c3ea1cc641011bbaa1cc641011b36a1cc641008caa194c641006976a5c8641006bf721c864100993f5d486410098bb5d486410098371d48641008fbe9d48641008f3a9d48641008eb69d48641007879d908641006ff5d908641006f69d908641006f39d508641006eb5d508641006e29d508641010c7fb4c8641010bffa8c8641010b7f68c8641010afb68c8641010a76e8c86410109f6a4c864101097fa0c86410108ff60c864101087b60c864100ffc58f720c864100ff7ea0c864100fefaa0c864100fe76a0c864100fdc4bea5cc864100fd4fc3e1cc864100fccfbba1cc864100fc4fb361cc864100fbcfaaa1cc864100fb4dbf5d8c864100facde75d4c864100fa7f90c864100f9ff50c864100f97b50c864100f8fe90c864100f861d0c864100efc591d50c86410048bfb6e024100484a87b72e0241009ff72ea0241004ac9f772e60241004ebf9d50241009e772e8c241003dc9df72e0c241004877260c241003976a5cc24100e9bfa1cc241 0x1017c4c86a02c100dcdd928c2c100dc9d52842c10179a1ce842c100f91d4a842c10179cc86602c101781cca042c100da1509cc2c100d99505cc2c100ed9885cc2c100ee1485cc2c100d81509c42c10159d4c9c42c100cf151cc828100ce591cc428100ce151cc428100eb149cc428100cd151c84281011cfb72ea24100bfffb6e624100bf7fb2e624100bed1b7b72e6241011af72e5964100ba3fb6e124100b9ffb2e124100b95197b72e12410118f72ea124100bbfb6e6124100ac7b6a5d241010f772e59241010efb72e8e4100ae3fb6e0e4100adffb2e0e4100ad50d7b72e0e41010cf72ea0e4100affb6e60e4100af50bf72e60e41010b772e9ce41010af72e5ce41009efb6a5ce41009e772a5ce41014ebfb61ce41014e3fb21ce41014d89ffb721ce41014d3faa1ce41014cbf6a1ce41014c3b6a1ce41014bb72a1ce4100fdf72e98e41012c3b6a18e4100fcf72e54e41012e09bfb7214e4100fbf72d94e4100babfa194e4100ba3b6194e4100b9899f72194e4100b93ea194e4100b8baa194e4100b836a194e4100b83b5d94e41008f7721d0e4100ef772d90e41009e7f9d90e41008df72150e41009dbb5d50e41009d371d50e41009cbe9d50e41009c3a9d50e41009bb69d50e41008eceb772e60a4100eaf72e5ca41007ef72a5ca4100e9f72e54a41007df6a5d0a410098bf5d50a41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x10199992ea4e81010fe5d2a0ec1010f65ea10e8101bfa1e9d0e810119f2e38cac10128dd938cac101289d538cac1011857872e34cac1011af2634cac1016f72df4cac1010e721b4cac1012da1974cac1016df2d34cac1011cdd934cac1011c9d534cac1018a152ea4a81017ea5ae1ca81017e196e1ca81017da52e1ca81017d192e1ca8101199d52a0ac10128a1968cac101289d968cac1010fdd928cac1010f9d528cac100fbe5ea0ca81017bd9661ca81017b59261ca81017ad5261ca810179992614a81010c951d0ca81010c1d53686c101a921cf686c101289d4b686c101a960cb686c101a8d0cb686c1011f1d4b506c100fc72634c6c1011e1d4b4c6c1019ee8cae06c1019e5ccae06c1019dd4cae06c10169992e1c68100eae5d2a06c100ea65cea06c100e9e5caa06c1019b64caa06c1019adccaa06c1019a54caa06c10199d0caa06c1019821ce906c1010f9d4a906c1019860ca906c100f91d528c6c1018e21ce8c6c1010d9d4a8c6c1018d21ce886c1018de0ca886c100db65ea10681018cd8ca606c1018c54ca606c1018bd0ca606c10159d5261c681015958a61c6810158d4a61c681015850a61c68101895881cca106c100f9994a0c6c1018857f1cca086c1017fd6b54c9d06c100f89949cc6c100dfd909cc6c100df9509cc6c1017dcc86e02c100cb65cea02c100cae5c6a02c1 (cond (Nat.blt j 7) 0x101c972db5d6c101882a1b5d6c101c872f69d681017f21b69d68101f99bf72f61d68101f92eb61d68101f8b2761d68101f82e761d68101efaa761d68101ef31b61d68101eeadb61d68101ee25b61d68101edaeb21d68101ed2e721d68101ecaa721d68101ec2db21d68101eba5b21d68101eb1cba9ae1d68101ea9cb25ae1d68101ea25aa1d681014f72e3b52c1015a6e63b52c1015e35d7b52c101adf2e7612c101ad72df612c101496a5f612c101eb72759528101eaee7595281014b72e3f8ec1014df263f8ec101efba1ff8ec101ef361ff8ec101eeaa1ff8ec101ee3a1ff4ec101edb21ff4ec101ed2a1ff4ec101ecba1fe8ec101ec361fe8ec10148e63fb4e81013df2e3b4ec101487263b4ec101ea361fb4ec101e9b21fb4ec101e92a1fb4ec1015aa197b4ec101e8361fa8ec101dfaa1fa8ec10199f72fa0ec101deb61f90ec101de2a1f90ec101dda1fb68e8101dd21fb50e81012f58f72e368ec10139f26368ec10139ee6368ec1018df2df68ec101daaa1f68ec1018cf2db68ec1014ba19768ec1013b9d5368ec1018b72eb60ec1018af2e760ec1018a72df60ec1011e6a5f60ec101ceaa1f60ec10188f2e750ec1012858872e350ec1012af26350ec101cc91ef21f50ec101cc2a1f50ec101ad11df21b50ec101cb21f690e8101caa1f1d0e8101aba1b1d0e81019a196ea4e81 0x52c14905e329b50ac17a8065210807b5084241006ca9d76b04646b01cddaf19b998b2a74cac1dca94290458372a596414eb76a096532804da10f8250842010fec868057f86d000608f72ffaac101a83b6ffa2c1019ffb2ffa2c1019f5ff772ffa2c1019efb2ff62c101a97b27f62c1019dbb6fea2c1019d7b2fea2c1019bfaffb6281019c72ffb6281019f6e7fb6281019b72ffaa281019af2ff6a28101997aff2a281019d72e7b62c1019d72a7b62c10198df8f72faa2c1019bf6e7aa2c1018ff2fb6a281019a727b6a281019a6e7b6a2810199ee7b2a28101995edf2e76a2c10189f2a7b5ec101ecf72fa1ec101ec72e769ec101ebf2eb61ec101eb72e761ec1001868edf876a0407a9dcbe76b0400619373a1da81001862dbe876a040061832fa1da8100183edae876a040060f32ba1da8100183ad9e876a040060e327a1da8101de72eb61ac101ddf2eb5dac101dd72e75dac101dcf2f6a5a8101dc72f6a1a8101dbf2f69da8100182a76dcbd876a040060a32b61da81001826bad876a040060932761da81001822b9d876a04006082eb21da8101ffae721da8101ff2a721da81001826dce875a040060936fa1d681001822cbe875a040060832ba1d68101ffb27a1d68101ff2e7a1d68101feb5ba1d68101fe31ba1d68101fdadba1d68101caf2db616c101ca72eb5d6c101c9f2e75d6c1)) (cond (Nat.blt j 9) 0x5ec80067c81d848985c3066c5fe46d01c54b6ca75a056cd4a42a9ff81c40120598814f0408b07844a06f3f81b0578743a007ea114c419604a75714ab3f71818839c2897bc1b99260ca8106f76e01fa001d5084152e0fc494e17f0193d4a46b86a6549832a05db45065d98fd29d2fd0bc3ee5d2010b9521804386a574cac123c6a8002e5cca011c1946a019c19297660b6421805901ca8032ea04172f062c5995df109e9974cac10b65218040cafed7a06e7fb5e81b9ca75a04a003b0036a1dc15eb0fca938043f2a5a010fca948043f2a56015b161606a0af6eb0fb9328051c89e8e5225a22eada954290530fb9548046c0567422aca7ed3b0403b2a141064c43f2a0e0101eadb911b13b1e0e00972108041c419084201564649732a0652a1ca810fb9648051e509ee72a1a8106b4ae0019a9065a1ec9eb06c4192647762b5390fca85804eda8543905fd9f81ed001d0c0c148600a743405eca7ed4b055983f29d6010019a24e84b253c06585ebdb000002f04076500d765506a5b5d6c10f073d016b52ed0f42bc1fc025cc8015247a70973108072a750ec111525cca814bf6fbca9d75b04077e77a139133d85ed4b0529bb50c42417ae01dbd69001d4c8410feca68043fb2a2010feca98050f90c1af8dbafed8a057a403b61d4124183876372f727629730a05965cca81ca6d75b042e988201 (cond (Nat.blt j 10) 0x451364e63b0da87219061ca8c6c11fb68c424100186b1f26a0064b42e9cca017bd2750fd1300fed86804c9018777343b6b9da75a046483fb6a2015700fea868042ea192012e2864d32b05ca4026e00eda8507b69cc241152a8ea0300186026b1e76750f3126066d8186e062c9afcb857b4ae59955851b46cdff864a9725096521805ca196a0ca813a50a24f7b9da86a043fb69a017af52d004892c8df3b61c8641004f8201200feda4041a421b606b0018364f345fb83f2d92017f923000b96420419aa6690ec5e16390e70b8441b07e42e920fea96804b0f10ab460062a42e550a0119c529831a04182fa95d43b07aa550e41a95ed4b04186066f001861067816e801d4c441427310a04194c4201060c019e8343001a2e066f0197f62e2a26a80ae4726ee060ec19801d50c410662debc182e06324186c001827068b04f1391c993e1de9381400cb96505ef83f2d8a017e9220065ed8e9a902f56c98a82e02a59660ca811e90b953280474e64b0eda95390418207a9529731a05c0bf06194299085cc2c10974328041825ed874390401f8065cd8896a99f2db6a5681b6da92a0656a0ca8100b9524042e548201551b5187b60c42410b92108064aa0c68101ef85cc80ac16d07822107b7b816b01ef43fb2d6010fecb68043fb2e6011bf1256c28840feda980538003b69d410720751651671fb 0x72ebf62c1cbafe8b042a4cac03fa1d412077a60fd16a52e0650cb64280418f60ba5218042f36978cac10e5b6da54a0418e754a872a0438419240018f3060e802a60cc12b9068d1b8d0b59ac2ccd944d45f029454310b51360e84eb24a1cb308da5e74b0418fb00fe74507f90c424100ad41a306bf667069e0ed402a60c410f11314e6064bc2e950a01eda5439042ac3858a60c68152a831a042d884201b6da52a0400e4204e9eec0062c4187b7fc1ac2bc2380648c18bf0689db99cc0cc85a58f85913d04d54905dc4e02ed6c9400cb9440432e50a010cb420806d3618a81314901d0fa825884201201c04cbfedaa04182e00cba8404490196e015e9ff048c182c1fe5620619d8aa0c681eda653906d3698a81016b218a8c6c11a3fea3109040061b018a217d2ad2296b71351685a313a1261292fb3237214eb76b7670643e918198183a20b9dd8f61f8cac1095d15c838c19800fa65a872a041822060f47d00061f85e4aa4895acc4c45915fc18ac62b4ab2f76fd063c0aec19139dd8c182d974cac1060d72ffb5a81cbfd86a075978cac12bf73b0018790fedb98043fb6da017767c3f2e5a010fcb948043f2e560127f1fb0639818a26a94e312713a54ccbaed8b04cb819357e628462837b68c8241eda731904ef88f80061c1f8c9ec7dda9448c4d8832b061f818e2066e938d1f425908601)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x17e65ac0b64108041861edba8390592a0c68100ba653042f596a0c68100cba64072769928107b0c94108058fa52d94681db9e86b043f6e5201009c05a18b0006290193a065b8a85db47b403b6e141334320edb6539041aae6e51fe0a65328044b0d884b83f6e5a011605f10818bb30d8c9ad89c0649831a05300db64504626862436006b064b400fedb48042ec2e82e48b040679499829d8884f84b018e900cba650418f400ba65204cf01929062d019c0062a48a41f819fb063c8032e59010cb96280432e59201063a418e33263ac1e36b83a41af07a06306ab57f0036a614122bb6da85a044b9053638196b29fc9fb91d8d954a32b0530cb95480769ff8ec1b95d32b05f9992548681d85e32b0432d90601b6d854a04006480bedcd46cc6f80194c901470b65da3b04395be55d61528cac1065a40064c1dec01d484415640e217346e0018b22f53a14dde41abe065c0193e0ee446e07065b8193817a06006ad05ef61fa92c1da7fe4b0403fa9141b6da75a047d5aec03aa1dc1001aa706ae018ac2ef064e0b1b2065a83a018fc3750edea8543907b6150e410f51f1064f01c21528c6c1852a31b0419680fd852806db614a8100741010432d88601fd8710905398006bbc1a7d76916f0eb063f018f00e30ed00186406bb81a7c06284b906845b41a3f6ee00ed87305d9c183b2f57f12ab5a1 (cond (Nat.blt j 13) 0x10678019be3af06cb1fac18350ef43d1aa1e00e212177b0c62108071b69d6810c1a760649c5ada94ad71b6a16810e10689c19f12330f92340bc0018fc07a068a019bc3ab1a606ca06f10e43ac1a7606e3bf0fe062ef1b694a810ec3740ed0fa0fb0f5067bc3d83dc0063e81e02061bc39c19ba3a900ae98e99a818aa067cc26108601376e78cac1a84e32b052d76e79d6c1199f018fe3b83c19c18b40e6081afd06098187a5f41e61e8064c86c8000ed87104ce8e8900678539152e48681921a80b040063d71b6a1281a87e32b04319086014f600ab58f418630c1b2267300ea87505eb0ad896f01bc07b13a00187500e732204186000fe735041879063c4eafb6ea0241062996c82e32ebf8ec10b854ba32a04cb03f6d52010018e827a06bec1d003a300b9647041ae1067a419b30669419392fc06bb5fd9c916f16e97a9690259042010964208045fc4ed92e0c6814b73b30f4060d40062f4193d065cc7e9b0fedca8043fb726012b87a42246019e1065f4192918bc1fc0fc9bf95f9706500cb966043c9da86a059d89b89e9d9944b61351b45b800196e062e01ab6065e9606498bb5fb56c42d9082012200b65328059b43c8ec5be55e4186766363d069b418bf18192a00ba76404b836eb9dac1edba7390418ec47094a732a04182922f0018b1063fcb981abd3c19b76f45ba17106abc19a1 0x1062f803f2590107c0c197142b0668c1927277061adadd8bd8cc58599c8d8a063bd96e8ca814bc0018f106df1bb418ef331064dc3c95bc9d48d2a1c84241eb97309050ed8fc18bb0c6410806e5f8cac1649721a040066e8187547712d43b63f062fc1a3a062dc1a381760f45670c652180436e632a0630eb0f9568c6d854a041c80068dd0804d01978063f1598ed81c44c71b69528113100193b066ec9d49e02e4280284c063b0b063c0d9819af1033fc0bc17c6ac3263b60b76e2181964065fc2b4fa81b67061c07a5fd98eb1b6a56811f722d0019390b7066c4dd01b65061b91c1fd18e018b81b11b25360ab0a106589b800064e019b82750b607e08fe4d941a60067f019b017a37377b1b45fb001937067b418e80b507c2019b10b81786a83221b63b20b36be2403f2d901064fc6e4197a0a8edba84904f901b6106081de1fc09f87a088c7a4aa498d7e01a611ba1bf1f51bb067a6552a0ec195a843a0419fb0084323040064c418e226b0af0770fedc68041d03f6d92010fdb628041b419a80af1b100b9622059f8bb941c1bbc23b0064324047e92fdfb592ea0e81964a83b048063a55e43ed92e4ca817e0db9e83b0400649cba19e1cd829590a606c106df89e875e9542981b05ea9db9da11064b8ed02e550e010b4edba819041afd06080be15b83190ca0164b973a040064801f81a2c)) (cond (Nat.blt j 15) 0x173d3a10669c5805845886054210804b8d6f8b912b97ea3b04346306ae1b85af7aa1c86411fd3681e7016ec1bbe22f061b5afca801ab606ad13e42d8186316c0019b173837c066881b2b00dba8404187d12e301c2c070a81abc069c01a6e1a332443f0b40aa4e74ed23ac6db95a041c67245069dc5ccd9078c5d45db1b614a810b0eb95439058a5506810001d0c841fe43209041a65d87fe4b04016cd85fe4b041a6e061e40061c81bbd668060b9fbbae5cc6413393652e7fea73190436e55201b9ea75a0400668019b100edb9704196840ae4192e443f419a8066891881a2f066e8193e064f1bb9eb05c05e002a604c1101e41bf62f207f07a661066edf85ef654aa06c13b23ec0db9528045bc1d80070a8aa46070269060d8183206e9c1ba33b042a36e067a41a7f3f06a8397a192e9ce81c4d972a057ab65fa0ec12a7001a2d06a9d0e01a7f068ec19ef6a43b21f406e8c18624ae7ba56a2e06a063a1a22f32372f40c4210805cb713618a811a70bd6fc065f8a9419ae066b0e81b9003f6e941067a068ff6994e41c4da62a040065c419f1064e803b6ddc12aa2ad063fc03b6e9c10ed150c02b81a330679c3fad92010638cea403b6d9c1062892911a19b018ec0639079468d5a86a82d50f9bd0325086011a300197c063d819e50feb9680725b5d6c128df8fe019b706d8c1a37068a419ad (cond (Nat.blt j 16) 0x418be064e01bfd06b8dbf1c0c1a2c7aa3ee1af0720138c2b03a80068c81bfb06b85be9a42c069d41b7b7701fa27a2ef0e3068f1c813902ac1a7b0019fd068c4ebc03fae14100fedb4041be14a34334ad439069b01bfa06fe01abe06a981a7600cb5460418fa4be4b02220cb4328043ec3fb65a01381a244be069f41a36066e91d018fe76a060a0fb87d01f9a9056be0f61ee5192e94e810a16fb66d731a80b05b88d4d94e5c6c1001bf1069fc18f40f612b2e5062c818ae56c06fff6d3a0ec11cc9419a16670a107d65ba73a071358ca8100db6400403594d010fed64805188006bd1adc1e426fd07b63d07801ae9bb82a42c40067bc1aa406ae01aae06af01af206fa01c2406da018bb7751fb3376f33b90c653280419be17915ac0484b5f6065d82a402a1c9412ba1a8063e54cd3d42b81ca1061f419676e70a65af0aa063d592608681821a30b040067a81b631f6062d81bff071b81c6c064e0182018319082016e9425310a04021c40c1653b81b04192a00bccac841419270019e406781bc018b06e806cf403aea1011ef06fe0bc01b57acbc48b046eb0719e5cee86c17f806490abe0ca842c10003fae9411f200a31030765fa8ec1feba1090418e5cae86c1001a39066e43f83fc2a83fb7120106684196700ecba7044f04d41a01a4bc4bd01f41ae700fdb85041981801a3006d5c18a3 0x106ae832e99201526001c6edc4e83b052a803150c410fdc5380400698c1a612c1a2126f06ef149419ef3be7f9071881b26066dcaa819f77af071b81977063f5d84ae996e0ca8106abd0e89f57f94f019b8001a3f06b801a610698019ff26d06ee948c1c6006bb0193d0964328041ab706fb01ab906c8deb002ea0cc100dba810419f2069d9fb81c240fdc7580403b71d4137537877006ea43f72a60100edca50403b7214106da85dc03725941472dc9e76b07727adec1071841920061e1ff018f06f800feb750652a0ca813b00e80e3c9db64a041f46bc5ec0068b81a3106ac41a3207a1221771762f507900fecb10531123bf07b44de019651ff37e061cd4ac888da8db4306de88f419ef06ea93cc1c3206ce01af406aa878019376f313c06de0be02e9cbc19a72a82662672680e506a8148403b6994126c001a2e06ab8ef4f37c36836b00fedb6041e1000dcba10403b2e84123743606e069fca06a943b09083069986dd3b8fd9ec8006a901aba1b54ed3f57b1001aa9068981a3a377363366434069f41c3506390186c0c03aea0417772212a12f637c3361296eb001c70564061a94f818f206dfc1a307ae7aa12b3e8079101c7f33537b6ea06ccc1ae52b10a1072fc8ec1f5aa07b87b41aef12a07a2b6eda7439044a256e9d28107a001ca0073001aa30688cdc4cf41b8390d801c2f))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x4183b3f5068e5ee41ba2369062afaa1d0e4106dd4dc01bb33aa26995ba32a0432548601155e15d0be03f725a0146ddc9e75b072769d681265673068ac042f32b061c05b53901b21001ab37e7070801e41863071e41dcafc1a71070b15d41b760730fdc9480530fdc428045068ec1a01cb8dc7e83b053d1531cca810fdc54804006ab41a6b2b9070995bc1bb4071a41c7c3c1ae5062ddee511024295d6347ec1975001aac062d8ae0f4c192a065dcae76b055a41afc001aaa069a0ad81c2356c072a41b35066981ac1b6d071981c793019aa00ba8030418b31ea2f00096424040319080100c642205e9819e6542a80b05d9cabe9c6e02c15d462ca71a0593294e81dcae87b057067ac2e80069f81aa006cd41a3e2ac06fe55881b2b06d8c1ba7071fc1c3c071bc32e9d601062a402ea04c17b206fac190199855eaa9cae06c1201cfb064ccbe41a714b3065941aee3e553b3f85994ea06c1086f4b8c2d5cf819e60190aa06c164a732a04fd7b729ce4194ca72a040069d01a76072f41a342a206fbd4e01b39071d5f89806ab818a0781ba900853230552e0ca8106154a832a0773ad52813ee0cba5480403b2d5c1732063d3b1508641062c772b9d6c100dc5440528c3294ca014b006af694ee06c1066d54a429041ac0c0069a81a2827606f8d4b01b2d071a5ed8c066f88067b8ac528192a0ca81 (cond (Nat.blt j 19) 0x107c5bc073e41bbd06e9419f60bb1c53610b852e06d9c2074841a2a069f9fe02e4dc40067e5ef4182d071991913ed3cc1b6a06d816dd5ac2c83fb192010b064cb32a041a7b631001af4060a81c6346106bf81824064801e41ce307806ad16e01bb9073d41ba1067c82dc306db41bfd073dc1b2e0be060891c909493720dc9548054bc0063f9ed950aa06c1a73b81b04193053c4ec0dca548041c41999329ce810dc6428040072ec1af67fc070063e01c81aac5b006de419ea06c98183a0b0060881c3b4390094324042e8ff019a3fe87219054e12e83fb2520194cb73a041d1cb329fa0ec1237001ae807184186a2f4466001b7c0b67fb070d10c81ab74a5060cc18670ad0ae542f0182d7f506bbc1cfc066cc186d061a4192f0669d0bc4a65ee0ca812cfc84cc306ea41b3d4617a8062891888b65321ca8150006bc81b7906eb5288192c36e066c10b01cf9066907e588819fe7f8070c42a82ac186a073ec183028182006191691680dd85e8c909bce43747a3b1064f8fc5e984074dc1bed06edc1bab3703f92bf1b21cfe8da4a888403254ca0195b843a04006bbc1d2906df81bec47f064a41cf6060b477f536f2a423276a168106dec32550a0136a132ea831090432e54a01362001aea06dc41d760749019a842447a073c4197c1f15f4067d9fc01c290a20a3061881cf3060a002e60cc1 0x41ca30edca9804032ea181ca8d32b041aeb64a821a0592e086810ec5f106e915a418af2b0cbed86a043b6d920106df8da8006cc0196e33c072a41aee5f206fcdfc81c3706da0183c4ac06543f003072bc00000fc10140804524ea4b006506cd0183a06d901aea5ee070cc1bef34183808196a0617ee43b4a8001b294904e9441901b33060e41af1061dc3b52bc3ccbe56dcfc94ac1b7a5e90e40838c406784006ca113d3a1006306cc8183806bc03c8be16d8fc54a81b79064d02b41ae85ec181d6b76e4a50af06fb41d29068a89acdc458dfb1cc6e02c1001b263cd064c8476a4e6381841b30060d81aee0f02f65b43ef52806ddd7983841ae65ea06df54b06073d42a81c2f2418340ac0ab0af0b04a4da7e83b065369ca81001b2330a4e32de06cb4183306bac3b4bcd6c4fb14941b745e30be06b8d79c1b7c072c7727a1ec106de54a03fb6520100dc942053c13f03074841bad067f838c192c0a564cb73a0584d50a847d007152f86641b28060b81abe5e206f8c1cff073b42881ae6061b03881a2006aa9f902f81a745ac3673e7114813e81b6f06d9d6f82e42e02a01aa4a73b80b058e5ff5972cca8137500400fedc4052e803fb7181501b23060a42e54bc1b6806ae56f51fc1867074881a2b069fdfe42e8dc800e9064901866060b92e01c67465511f930739c1b22060a01f42f01ab8)) (cond (Nat.blt j 21) 0x43fb25a0118cccfc8cd4a0ed568c9ed85a06a174cac1854d32b042ea15201001e390779c1b7e67d06bdcbf01aaf061f4c3f663f741da6068d41952e41c6642d541c3a435071e0653906dbc180025508c17a8797601801841881cab001bab0710639fb2ff6ac10e2064811b14f8caffb69ce413e9001b1da11d17d8fc58e8032e58010edc96804c43d063a95897c91a11a81bb443446bc95d32b0418e50ec9548041b7eecfda9a0418f9001e2e076f01bf3699c81aec06a912b81c3b422281c2f42a071b5d892c15f81be767806bc01d7b068a9dc0fb11b418e206df0906d81ce0706fb595a043a101be10ecb64805d9d92dc86812c0073c16871974cac1063d01bb5ecfda6a04062e4200ecb9680418bf001b6b078981db406fac1812075cc1a2266a06b901a7c4a6070ccfebfa1d0e41070990841c647394a757506ef8f8c18b906dcc1a3365a732a0418be7322e766e06b99db1ca9491906ce81bb773e3a365ba72a07a1c84241fe8720904fa87d32b056354a14feda72904a6250096523043b6e5a01009542104ec2e534cac1b97d32b04bbc32e50601549721a05065c8281071a80074ec1c2d27c060d8006cecd3d8e58cc1a6b07298d9c1af906bc45072d17f41d3a070b0183527b30183906ac41ab33b26f572313fa08424100e872504dc1cb41baa06e995bc8062d4006ce0a301b37720 (cond (Nat.blt j 22) 0x42e41bb5077b003b61c8100ed837041a6d501a21078f01cee536061d51e3fa1c42411919c4a1d90192a00d4323041fc1ca846f077071f1946c3e8fed3109050a5c4281b97d31b040072982c41e25467067c7fb60c6413325f60ec14664670c97428041e2d974b83b0519c00aa0ac078817b01c2500b96500402e595c166663a00cb950043b725601141e81dbb069a81ae4067c80372e441064955f569c18e3465142e5cc2010a252506ee90d01920063c11fdda12fca801874071e41cbd43646027e068071941c6d43743dfe83109040079a81df80a20a4076076dc1a666ae06b813a818ae062b01b28071dc1ca577643e075801984071ad1981ca930192c1492834a2064895e9280036a1cc106fac1bb746b063f40079a01df60a006ef02881db5069901abe062b0a064a818aa0728dab01b26774074f83b71da0100dc871045199b13981c7343a0620719d1881ca576c00b9823041b7b33a47b7b50f1065073063cc1c81a552608681b9d874a041a81cb606b06d001f04064916f01bf56386a606c81da01ab8062981daf068f8ffc1b5df059c1c018f006f078076001e41ed8c599d98c1950063bd8be56e0ca810ef001e3f077b41ba40796a306bf41ab54bf071b10cdb071810ec1c7e7736a906c85e9c18a3071f01ac1dac068ec1a6d32248ff11fd995884d063314fcfa01cfc06eb4fc49 0x1064fc02e590011670e030317f6a54e41066d48560017e03b2a5201066dd4f800738c1c6857636529cc68195a731a04329cca010eda948042e544201ecafd7b0558c1b6e003ec03fb21010fecb4805fbed321ca81fed320905ccc0072841c3c00a765507fb29ce41b9ca76a053a41c7836996ca75a076a594e410ec9648042a000798cc5e5065b41b01a39078881e74074995b83092a460b14a0072d81ad29800e0078841ab006ca81d23073854bcba01e697b010193806bb81c227a0001cae06a079c95b0a5e306b855852b02fc1b29068dc1e205394ae069072b04074881cec073814b80210c4c10799cb97a1ff52c1064d41aeb06ffddf4006fd43a81e3e072a51e81cb3072dd1065c875b05e0373201d330bc074bd2914ab72550e41da95439042a83b254a0195a874a04197a065dadb2a168107d4b6003901bef06ff81e382c196c36d0edb958041801df606a941a2d06efc3b2e560137d132201e67073e558418a04a336e5f50ec11003b50d416f66b013297b843a051c0ae5b072c91d91e41ca60a1001e320be06ee81a28069d0a072c51e02801ce907294ecd1d41cf72c025504c132e534c6c128fbc006fd42ed8077b81a7d4b77f112d0fc6f14f3069c42a000b806fd02e97077b41a7c0d9a97e84481c33069c1344f06ed8dd44a824b67f012c0fb064b93c829029c006fcc1e2d))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x4032e50810cb9408047009640205af419ff4204e60edb948041df94ee119913ec4a01a3cb9da76a058b4196d1b7feda3090457f0005c45cc1db80edc94805ae019fa4e1072981a26068f01a220ca8648044886cf27b61a81c9ea86a053b5eb41e400c3ac1ab812e0ecb94805ce41da0074f019a5064ec6b97d4186f001d2d075845b01ca4781e360e913e06ad94881b605e0079fd989bc9cb81a26069c99a0d143a0193606bd01aea062d95d82e5ea003b261410720700c1f0f00cb967040074f85a5b72b06acd3fc1a2329bbc3981a6f09521080418b20b57a4078c99a01ae600fd875058f419e5139076b01e7a06ca41e72066dd5816801af9074c07b9ec85a043b214a01327da8521906e72a1681067dc1c77731ebafd8b041c28001d3606aad3dd3067ec254c42017227f0068d003215141075d01d3e06ea7f50c424107adc1d00076881ca33019f1071c5cac19b7074b01ce25e4064ac1a21067eee7b21a811505e494b652a0403ae50810e94108040067f00259048194a831a04ed01c760eca64806ebb21a81dca6539041cb2018983b2a1a010eb96480419fa6fc5b7001cf012f0ac121075d01e6206bc41a7906c8d68d3b81d819b706c066b58957d4260c820153a4ae060063f14a81a600042102055996d42d084201071d002e551010eb9548042e5502010b941080548772a54e41 (cond (Nat.blt j 25) 0x122cb95d43b06e57b52c1fed4309040075ec6e01ce51ba06eb98b81b241ac078842b01bc18019a8076a5e99c16f1869118c1a2e067f99c3fb6ea24106985db488c89c892552e0ec195ba84a07ea10c241077ac0076a81dbe1b506a06bfdb0668c1da47a15c4c81f3a6340680a71a706fc4a56b06ea5dac1a3d524078e01ce952d25fcc56a306994186716613e081f34115b40075f575f4222c9ea85a04006fb81de7076c57cc1d41f2d0e8006c5d9c1eea00ed735041e7a16200eda35054a48241b33064ed7eca14bf999ffb684241137063b8b001db61ad06e841805fc1fdd8c1a354fc078c14941ce107b981881af74c197b075f1de4f12a07cc98b01d76079dc1be9007530104d67a13e52606cc01938064c003ea1d41feda31907fb690641661b97da3b06e5768ec1060f44c17cc3254c2010f3130063c215368ec1c9ed75a041db90768d797e90c424100d743407b5fe92c1001ef41a006cd85c81de54c1c9cd81a284ef072d01a34541aea18196e075bddb0032e58810fc07c917f81d68076d81a2f060c44c03ac4a01d72539db95439056f85807b032a14a010759049d4d214b4c6c10e9001cb517b39006d079943e01eae06cf56d02767432574062bc7b46f1ec419ef5b306cc45945a00074ec5e01ca517a0f76225b334f16c06db97b81ea5076b41cff073f588419aa066c86ec187c 0x1078ddab81ce0079941841d26072f003fb61c116d0670e412b7f3241ea4074d55e41ab56f563516e5fb4ec1073f1bd9b998b0cda84109041ba7394a6106815f45ef6b2304e0e001df207f8c1d25076f87f41bf167107df0194c8201077bc5a049818cca41cb6078c41899892fd9ecdf81de300e874507a10c82415b92eea3b52c1079f15c41db07e53bb6a5072dc1e3c074b41aad6ed62d601cfd07cc990785af5b1077e02f003f5d141064f01dad0b9731804325cca015b7449997b1bb1af179ea1f692c1ec9fd7b07b2bf52c1da43109044b257290e810018b23e95b1076bc0073dc1db007ed41cf91ef07db969d6381cf300dc877041de163406f899892c59b41b702fb07695ee8ec0e077b6e7b1d6810c1e727bb072dd3a54e5dcdebc1937061f418a513a0b0ec7fd4b041828675001dac07ec41cf31eb07ad40150c5810788c1f695a244bdc1da17b63ac06ef81dbd36c076c58c18f92b59a41de9077fd9d81ca8078b41e6d073f82e9d0a01069f5af463c2b0192d62ca87ed4b0435f2373534ea7fd4b05a9c01e606db81972b9eda7a04cd18001faa073b01da51e406ee01e6753c073e18e01df9005432604a2f0075e9ebce959bc6b4600fed85041ce607bec1db500743230418189c1f604a4660061cc182f6b76b3fed41090403b2e401171064954e5c0658df5c1be3061d401be228)) (cond (Nat.blt j 27) 0x1219740a06e7690a810cb9218040075ac1fb7263657f41fa600a7431042a4dbd091cd3fb690e411f33c281c9c1d3deb9743905bb08a8036a05010b200da41404029040c100a8103041e7509741080434f6b9ed85a056d01a34067881e670b10b6008e41f7c1eb074d41ea2549731a0590b106fb82bc8961d28c6c1226077f96b0196d079b97b9d0a842c11a3b9da74a04197d568429810a040077d01d3b23307a0726f9074bcd80fd403b2e5c16be1fc07dcc8074d81f6b07099a981fe2fed731904196f06e9c19bb3b906dd5c8c2a025cc82010a3062b8df01a2c0adb9ed75a049e53a802550c4162ab94da3b041e64560429730a040077b01d3322b07206a074bcce01bff67f07ea81dfe077881de041fdcfb4406dec1969074c5fc495fc0c1ba1066b5bf428c1f90ca842c1063800074f5fdd5e01cf3001f6f074c01de907fb81d32077f48a01bc19c1d2c6c1dfb66e06ff19f01fa74eb6a706ea8cd41dbf7f43ea06807ea402190d01078981e3c5bd5bf11b75907ab018bb06385fd41b43a9c073af21bb52c1bafec8a040077941fea22406b6b0076edfc07b81df766a06fe19e01fa34e76a3076e418c3062d01d2a7ea00fec85057d1ba41cff2731635e4001d2a077dc1de307fa08881df566806fd99d81fa14e56a11ce901de92095e14d6e19078ed6e81a4cbc1db97ee3e4076dc1e21 (cond (Nat.blt j 28) 0x12a016607c8c19e01c1de6621077d8d814b1bb76e9cc641ba7ed3b041ae4071987f6e9f4cac1872d31b06529c8681001e6d2ac567060981fe15bf5019ba43700ea73704186106ccc1c84d002550081072801aba6fe5f707bec1eed07fb41f2f06cf88341c20073c9bd991c6d2e57b4ec10639c0254c901768b9ea85a0579ba9ff4ec1074a84fdafd5e019be53d061cae7aa1a8172c06dbc0065f88c0182e23113422f07a9c1aae6bd066f18894ec4001daf076aca8c3a8ec070e2075fc85b6241f285bb07ba01b370a446b42b0fc070e40368c8c1149a43069c019b8065f14f4182c06913222e22f22d07a941aac6bb066e98814e6e7b61a8100a801eb707a958dc1a601eda87d31b040076989f8394eac3fae5201071d41d7900b9745056bc025d08813fd079b84bc1fbe76d22d094d8407ea003f95f400954220419a7001e39076801fec2780bf724061909882ddcf81d745ae5f686c106d63107ee963a44397695c1958075ec1c6b6eb6365322e706a101eb0068c41806ec1e03c2e53686c1070b048d6a498c62651e4872da1b041eac066ac0274075c075a7262419710a044079e10a5cc681068c83ae1c68c2c10fe009c1af819a60710e9070983f48f61ca8c2c123f009b81fb1220062683ec1c2a741a30b041e64529741a061d28cac1874a30b0425d08601659742a05b9d0868c2c1 0x1062c41db12f75b6271063a41de5070cdfe52a52b41ab34fb07bb9cd0a5220cb5428040078d4be41df517206cd432e50e0162b341e28678feda81907fb6a024106df929018a6062b0183e06ab832e54e01079e81ee806aac18e30cb5328041dbe7f2181ce6069c3b6be1ec154ba73a06d769ce810edb5480402ef06ddc18a55aa19cf599c707c981ef40bc07efed810905086e4f606c11802ec077a0594282f073900369cd4100973220599032e4ca015a473707c801eee0be07806b941d6313c429310a06e4f686c1001ea7077c41e31077b95bc5c41dea077881ad7e41b01cbe46807ae5ce85b98cc5e8706f901be206f80036a1d4152613b7b37a577d3270c1a4fc84b0183d32f084f84fc85a0001e2f2e407ec03101ca0171067c8607bec0077b81e2e2e307ebc029d50c100a954704029d514156916b077901dbc0655f3066103438139071e05b419ee942a30b041ef600af9cb01ef507b8c2a41b44c419fc001e7e2bd1662ab5f062a171076e41f2e5780650095412053061c81ff5072c81b6473006bb0b00a7322076e8c824100a32050402e9cd4118406fd01c6c06ac83d04ac59419f41320aaed7fa3b041d3f6f0649532a055b418a259cf4193200ad4182f07fa8186b07fb98bd1800369cdc1293071b06f9dd018f2001fac0779cd8588802b256d061a01b3a072a04ec95e5681f21))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x4ca441e624ca002a5d1c107b746c479c1ae4081a706af0ec32932a07dcc033907dc01f3e6f006be4a983a4aa0a9c0338079c8287906eb1fb8ea81caa07489cd01f6f07cf5bbccfa83109040079841e3e33607eed2c81fbd342877078c82ed9a42f06f87a803b6e9410608c7801be5072ac1d7d0748c62e65f00bd07937706c8c2e51885f01867062b41eb8064857b02073ac196d065adcb8af1db8ea81b3f001d7c5f12fb3a9069a01b3e76d00ccc79da81999034a078bc2e02e46ecc8440608481ac1aa1e01a5942a31b065068c2c10739c1f3607da8bf81a673206a600cc0287106f801cfe2e1372081a6672c2f7065a01ce6001ca50a1c01f6607cd02c1b981967da83109050a60c68100cb018dde81901f6307cc650a842c10ba17e076941941900078d81fe0321a8cba6a0432e9da0107fa80078bc1f781af63a1bb07eb81ba7070ba7d83b041e6a077c018f40a0cc1ea906a0aa43316d060e0da01b7c7b800ba831041ce93fe00286757e67c078e01e68620cbae87b045a80322078f81b3e076e01cfa073e01ae807fec1e360789818b20618818b8fed8219043b69d601079e56ec9da9cf60ac1062ec18ed2fb077a41c377fd4ad4b106add3fc1ef2738394986001ea92fe078e81b3a22a1c6c86065a9fb03b68ca010eda76804187006098036a0dc1065cd1079d02832078bc18418b7 (cond (Nat.blt j 31) 0x1062e81ef3b65d83b04dd4182f1e1076f41e67001ea33780a4e028b3fed83090456206e6cbaed7b072fb5da8137107aa5bb41eee661076f4c9c1863001ea037237407bfc287f07d8c1df46e707facdacda9fac56f706df81df00a4d3fb5cc2417bbdca8309072bb5da8143507bb90d8193b0028e3370067078c10a1fdc607ba50ec1a700769819a606f902930721830b041d25078b4d80385ad1929c868100dba6504da402e9908100dac18ab061d41bf31b2366cbfe86a041a3e066a81d20001bbffecb639050cc1ee1001e6f101fe006f9c2e01e31078a41e21064d4197d47407de81eea94b832a046b41878074a81df87f806df9ef4ea36e9c86417793fb00d90d887e1ac59dc7b07cc7187bc2074e81bec0610b2780361079fcd8c7ac7c86147b81e77676078fc1e67063e418ab5fe07ba01931078b41861075c41bbd071ed99d3c43075b97d83b04acc1d2859cf81f6700cfcd8440a0e87a47c031ec06406a074cc1801abd06f00da734040079a8cfc1e735e81a706f9c1e2706294192d07b88033c079a4cf81e781e61ed078e838d9c4390287f087a579c1bb27f41c1be63b0076881cb0074a17e439818a4063c81b2c2e507b84ecc192a06da17d5dddcdc0078ec1ea8201d35097e032c6bc406007e00cf0287f1cbb818f26b606f901dc0078e41ea633b073c46074cc1e370e066e0e1 0x1773001fb16a3001fe2007630104007f888b8007f8401d4804100297c7fc00297b0a0f02b01ffa071a428f80c03b2e941062a0a90aac1abc737060cc19a07fa078e0dd15d81fa7061e0b4003b3075a40368c8812240a3cc036a0c4100a83230428370a70a3ccaf44078d09a4182f0095426041ab906adc3b6a1a01070f8cfcdb41fe107ccc1be62bc72206b06ac000a5cc28f02ba0a0d02901ff2071846066ecc060fc186136428b2667f307e80436d065e5cc01ab565ca32a07b3ea1a8107bf000a1d1ed018a6072a0007da8ea41da17fd1e70a0c028028ea0a3b019753690709c187f068843941df1068c41d770729de95e88da1eadf8828b206ecc1e3533c074fc1e2d00fd8350420c9f9ec8ad44061f0186c56a01ff5de1eeddf40060e8cf437b02b3ca7fd3b041879061a44a4027b7a2061e25728ca81ecafd3b0400a2b01f705ee06e9400a3cc1f2b3a04380609c292c07f9c1f2507dbc28ab0a580293e077881db6063b1d6c182806db81d34074c9fa050ca241ea46ef0a2a47077e01eb45ed4e506df194ee86c1077b400a3c50d818250a4a81f6d0a2a428b5062f8187c07bddbd8637a157ac1baa0087101041ded4e44e2077dd2c01eb1076ac037c060c87901de0079a800a3b81f2637b43306088292707f881f6a0a2981dfb077e41ba5077ddbb8293b7e3076c592e0ca810c28b1)) (cond (Nat.blt j 33) 0x41c81901ec99ee5768ac1060881ca6068803254820100282b16827e470062068f003402a0c88100ba835041fb716006e944f81af3078f41f2f22207106ae41875463069bc28b6072edfdc1dffecfda8a041f6e001fcba01e6706c96532dca81141fb46a100ea873057ac1f3300eda86041cb6070b72da1b04007aa81db4071c8caa04281072cc1badcb606c1001e3706f941f376c0478064b80477edbf87b0404751a3011d01976011cfb63e92c1011c7b6be12c1011bc6e4046eedbf83b04046cedaf83b04046a2b2011a41ca5011a01cac0119c1cbb01198fe00465073b40464feda53904046222201187fb610e41010fc1d73010f8ad8043dfed841904043b2b2010e8eac0439229010e3fb688641010d84d80435fed7219040433077a40432078f004312be010c02e8042f2a2010b8584042d37a010a908804293e0010a0e8c04272b8010a003fb68c10109003b72501010908900423262001f2a52f001f2c6aa001f2c00ecb8504007c995a0007c95484007c9d5e0007c9dccc007c99ff8007cc4abc007c8803721cc1001fa1060f8007e80c84007cc002a610c10028b000b864204007cec035d5141001ef900db83304007c990f8007c9dbbc007ba002a5cdc1001f3300754330400a4e9e80007e99f80007e8401d8c84100293547a001fa2060d4007bf15b8007ed001d50441001fb2 (cond (Nat.blt j 34) 0x10a7d828fc0a1b161c2a6c060b96d01eff078a428c2aa90a9e41cad07e9d39727b6da814b9073f05f05f51fc2f1929486815abba5d32b041d605a217754a210a04df9195cba2a0400a7b8293c0b807fd41866081ced16907d8c2aa3060d85c969d6a01aad0a1801a250a7f01f21170065d40121065a429ed0a4ec2dc5fc1ff407fd880a9c81e22dca83190420a4a0183016207807d161069f45a12f4057a0eb0ff0b557c1029f907c07ce01e2c0a80e0065c81f7e064df2bb5d68116f5a00a0f36e94c64106aa188d68dcad68805775790a9a419ff069bc283a07dec1aa70ac07f5a26245a172a62207cc538419c36dcca0100025949017f0060f43fc283d0a3b429bc072a01cee065882b81bbc1755b394a652a048b01cc1d3306a8c19ff07ddc32e986010b000a621106532e8a81ba2d31b04006eb82fc282d067d019be1600a7b41c0bec1f018234af065881ca206ea0584de8193c001fb707aa43cc193a075f429ea1b9065e45c028a20a39829f4078a41efb07a841ca1207072f4183608285fe01ba70a0b12b800a4e46a4506bc19df2faa1a810a0a800a4dc69e52e8ca8106ec72ebb4ec147507c001ce5064d4182106ebc0201e6807ce0197a064d01e22071e8006c9ddbd2982824001e785f606fb0197807c011a4cac1fc40a7b029ea079cd2065851cd0c81a3f079dc29e0065dc1beb 0x10ab0d90ae86c11a807dbd9b400a1e53f12e9fb019ee0bb001ef713f0669828ee0a8a85fddb018720aaf41f67074ac1ced1a307de41f6f664079dd9981a3b0a1e000a8a428b507c997ac28ed07cb01e360c5f9dac187107d801cec069a01abe0a1f420a1ddff18c01c7c066956bd98d8c41f76635067f00081e350a8a028b407c957a828ec068f41ded07bcd313d06690011eb81a32069981db212707bd81bf407aa01ef80ea0668c1b38077801dba3e90a1c4283c07eda5298ca81ebfc86a0419a206c981f7e0029600b007fbc1d73078c41f270a89028b007c85798287c0a4b02878101ffd07fec1a39067dc1a3f0a1c83c41ab54f51ae6ab5bd5ac071d41ebd074a592dcca8106de192e8ca81073b41dc197f001d700fa0a4ec287b07bb04d8197d3e40c1a62068b82a3306fb81ebe0e45ba06cc8f8803b2a1c10028e30a1e43ec1e2c0b00618c293907ba84d0197b3e21c1ce20a8ac1d6e0a49c18e6081fa65b8061e0f801877241cfe07cc801b00a7d42bc1862063941ee90a6ec29ee0fa0a4e01d2b065ec1bf576dfd87219041d721e52e9ca810eca75807729c8641001fe607b901e3e07d981e34078e81a3a0aacc6ac18e094b732a07b2bf62c1065d0ee15fc0063b5d805ac1cb907cb41f63068d58c0286a57c001ffe06ad81ab836c07ed03801d640651207a506398006f8c6981ffd)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x13e21640a1b803b6a0411650aa801f37077bc1eb506fc44fc1f2d17f4f01a34a05294e806cbf257b52c15a8082abd0a4c418f61a9738231066f56a418ef5ae00286b07e941eb30a9f829620a5d02ae21783aa1d6b42924063fc18f4066f08c018ee00e8ccc84ec02550cc16fdb94ed3b0407f45a73a606ac4cbc04b60f40a9e41f2607e809d01de806c9029bf22f0a5f41dec0a6f42a7b0abc8293d1b0071c81e6a067f93a42b76a1d0e411f43b90628c2a138139819bf6f700c95440727a1d2814bfc9ea75a04dec4cdbd8ac44881fb806dc8abc19f4001f2b1730a9d82aef0a4c81a291f0081aff4f33b54fd068844a43b96ac18ad57d7ee3264e23274ff3a5121004f8e0a0a05841f2a0a5954075981c366c036dccc1183067fc8c8690192227e864a32b041eea07ef02bc1d680a0d81eac001f27458070cc29b41428b20a5882a700a9c83a84872769da81126081d66066d818a30b20f40af06e90007f846d01f6306df42aed0fd37f4fe66f0fb52706fe40381c300a6c592ea0a810a4f84e84b81d2767a4fc64ba31a04187f864a31b0403ae8cc1075805ec03b68dc1821a10b043d14801bf2001ffb07bf42a660aad41f7f079ec1cb3079942aea067ec19ad1e2647801e6bb73da1b041ffc067c83b43dae5368ac166f4ed074cc1aef0a4d800a98c2a65073c01eb60aac81e78079d01e62 (cond (Nat.blt j 37) 0x49d82ae2075b41f81eef07bd41abd0a297f69cc6410fd00296c0a6c01f370a0a42075ac1eed07bcc28a30fc001db40f0068903ec1c7e0a2881ef8001ae31370aac8036e594106d981f721ba0688429ad076a81f02abb0aaf429690e80f10f0069a03bc4d41ca64260029f216e5393fb202afe0a6c0297e0a588b167082a20078ac1e2907bbc1c2b07f853dcc078b49c09954a93944d558d488296c1b4066e418cff42960064c0193b16d067e0becff81d375235e95e73fc00fe85b8d5380a3f48d428ac06d98dc03cc8e828621342a4060cd7a12d81fa607ac01de2077c81a761b91a51ae1802610c81384dc5a04f81928067d90860c2c1219830a06e7610a81331001d2923012f4f70a1bcb3660abc029663781be3019f234dd84dce3283c29ac4b74059914932ab00fd05a018295320a3dc8bc336a0a90ed2340ac98182d4b013d521b94d82b04006fa01ee6641d3e00fc45954bc3060a83a829f6078841dffa8dba7a041bac26523a4ff5384f75800abc8fbc58c32e58e0152c0a3c48a4286844d06ea828a006ce8d9039c8b8283612800ed835049dd6ed2a49a41f7907a8c1db54efb94d83b046ac5dc02590c4133c073fc2ae60a4f0db86d21d0c82410679c2e9d0e0136a12bb97d84b04bedd06a02c10a5f92a6e53606c1137432810b04ca604281b9d843a049e400ab954801b76175 0x112d072fc2936002aff07ea10d01f300ac841a66076b02b630a7d429ad068f41baa07d8852a8065bc300da871045e05e41aab06a8c19400a6ac1ba80a98cacc2a2107ed07f003729cc12f74ea06ac46c58cd8958a58ac19355a51751741c007cb07f81971065c829a10ace4d1f3006e81fb11f90a980ac02afa0abf15a81a71078bc1df7077fc1a670798c1e6907ff41f2b42f07e8c7b828b527642006a9c7fc9d01ae31740cb6308049c0d06e806b8c0769829ef0c1a3707cf18c18898987103b250a0162710007fe888419780a6a4297d1f12403fe6200a6a1ebc01f81e906594197527efec973904196a065ad4982b325271ec0028ae42807c93276a1281c9da74a07e9d086410a5dbea1d0e411e90a78c29a13f91f94f05f9068b4196f5fe0029b276d07aec19a907862500297b064bc1d7a232068d0007e8c7ac2aee2680a7b028a356b065f41b770a5e82b41a3218b841c270708552dcca810b30be0ecb548056941b3906cd42a32072dc1f3dc65da3b041a300a3e42830ecfd86a041bb9001f7e0a6e41db60a80a5d42ab30a79c2a2d0a8f02925281cb2202881dba18317f081db0064a47c81cae066ac7e55895b55801caa001fe707fb428ab124002981cb00a5cc1cb20ab9c1e340c1ae206b83f69cc241072ac1dad0649800a78d4f01c00076e41a29181ca3fda31090418f5002a26)) (cond (Nat.blt j 39) 0x4c2b30a3c81fee0acdc1d7c267076986e41fb216e3ea46f32232d3e73e932e16d0a7a6e7690e810acb2a10c824107fe028f80b41a2002a7a2ea07fac2a260a7883d41e2307e843c81b3100717b20abc2af40a9e4ba41fea0accc4942ba1b04b836e5086410a0f81f2e5ba16206ef05b02a2373c07880014ab01fe722c94b632a044882b3106af06a431770a391622e0acbc2ba80a7cd8b82073f0cac5a81c643e2071a028a25b80a59c1bba0a8842971069d41e26077a018b21e012717263016f0029f20acc07e41b2b0ee0bb0022a90abb82a732e30acb42b2f07ed8316813d2a713e06ae81c3c1a607ca869cca4aec7e029f106ca82e83b4006b841ab15691a7002b2b07ed11801f3c0a0b82a712e10acb481ff079a01c761a407080a9c6e14d829bd2257429b1081db4077d1f069c81bb6701c96d01ab83b61a50071fe071d41bff1b75350a6f0891c0a6c10fc1ee31f50799ca9868c1c39442a702e00a8b8b3cc94ba81b2700fda80046e07950bc406ed13dd6c95c4ed02d1d0a8c2c10c942080400aca039829e20b400542110400ac901fad43906fac282706fc42a6a2ba0a8a02a680ac98622e0a19c1ded0a194e0a6d829e80b94218041ebc066f81cac1ee4b8cb9e75b0431cbf4b881aff54293a1b74f00e306591ab196ea0a8117a0b40e1002b220c5e85ec1aad0675a606eac1962 (cond (Nat.blt j 40) 0x10b96408055955917b81e665ec07bc8c9d4f01a3a00b6524041e3d065854a0193fb4c962a0400829c1b270aae0ca02a7607b94282927106ff41a6e06ae01efb002ab52350adc419820b807b801fa60a1e16b81ffe06ff1fa18847b02a6313217e060b41da207990adcec81c66224001906e0282726f0aad8c982b700adc81afd1ea7850a8d04ac1ab70630a38c1d3d074d41feb071fc25f906fec4c41ab60a41236fa62b0a6a06941b6f1eb0040afa82a2d06bf02a330631b70adc47a41881d3c07fa81cac741ab60a2d96f5fb83e4190025084813ea0750a0942cee75cca814ae1be5b54a901a0adb81af91e60601b40612e8073641bf700b9644057d0025908c1b9da84a042bab4d2a96c42003071dcc0b832080400ada02b741e22e21078029214771eb1f3076bc50829f827057106a915941db1067981a801ea2e10ad9c6fcfc1d0a8c6c10a7a8fb49942a3c0adc8782e7695281542a31b047c42a6a3c28fd07fe49848f002950c41db97439046f8266966d3f24a23b266f019d81bb2076a86e82a21069f56a0ee217690a81002a6507fd08e42b3f1b7281be80b9632804ae01c6f3ef0098322042c8cc82b770c29ed0c94328042fc3919c41bad07eb46d429e25a34750028f447107fc08e098c2820069dcfb81b70662472668066e42872075e819b01bb00953130433313ee1e900b17f5e0 0x1069c8e883a41cf7b5da32a072fb6a68122400287e079b81eec0699c29200ae941cf0070a8187166a0050a5ec010297c0030a5f4008297e002bac0abc028613602a90aab81efd682fc1b3f3a50a2c4ac59444093067dd4e02bf062307dec1a3f06fc41a7d0758c8dc00aea590be06cf828366029ed6270a2c01ce00f9131081ae72b3068a82a3b0a8bca8c4c80602f41b3d07ef4aacf067fc28af2af0b6530804e882aed33d0aaac1efa0aea41fee081a372e006fb88e81db00160bb06cec2ba607eecaa4d067f4ce01ee3067d82a240a8b82aec33c0aaa81ef9295fc3067d548c1aa5a85da4b0440140b90aab95ef257692c1080482dc1b370ae881fb72a52419f933407afc19f237d07fa510a2a41cf30aba0ce02aa607bd42a760a9810dc1aa252447000ea871041d240c1a6a7ebca7fd4b04182106c8c00ab94cd42aa307bc8283627e067f43ae54a0146d06cc51ac0342c81b3207ec8a804067d01cee07bb09917d01af007b981bfe067b15d6a57612c10a8e803f611414fd002b7a282bc1b2f0a09c90a6f97e028a107ebc1ee9072c41eb70aa902bb80096533049cc1ef21220a7fc30b96428043a04802a6e0a89019e7067e419ee07bd55bc1ab632a068a019e80a7d95c55c17bc01c2b02aa11829bbdc96539042b7606cac28235f40a1f41fab07b941eb3068b81e210a5ec19e3))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x10029b33a638856807184ea9dac71eb54a320a041eb0ba2d81b04a8000630641af3a30a1d02be90a8c41bf80aee429f42c55650b0c4015084c106ccc2be20a28499c0360c8c195a732a04aa49dcd8c296701f060081c760c6ac2be50a5a8ce4287001e0b0a82b370a5c450a8981f210a8801a2b06f9c29390aef8079d0a4f01c7406fd06a49ec296837d3370a4e02934082bbd0a5901be83a10a88d9a400aed88c829f2274238079d5976cca81018682b350a7a4296b12b588e80697642c38068941b2106aa01c6e071c0bb4293812a0a5b02a750a2c01efc2bd07588e0aa9c2a6b101c680c1ba206a8c2e5d0a01079cc1a63015601c6c128071b88f054780c1a7100ba82a722ba0a3841f6d069842a640140a2b9086602c10a98029670ab88ba02a70106c81c231c1a3c211c002e70a9bcadc28bafd87439041a3d0a980040b942a6d2b50a5902abf0ada8aaff6150e41d742109046b42a3f0eca968041f65dca9439041c3a13c0a6f8028d301af42e00a9a019f80718c293d22c0a5ac2af407db4293f07bbc1c610fd07bcc2ae00a4e4293b0c1a710a6f41a3d6ea069cc1c2906fec1c37075bc1f7f0aed098c28f952f072c54d11c41837ec7fd3b052a0020b281af2067d81c610a4f428a1079a41c3f0fb0a28c1e730a4ec8a829290a49429210aea81cf50708c1b7354b932a0432d48601 (cond (Nat.blt j 43) 0x45d02a320a6d829b407fb01f6a072b81bec0a3e8282407cd81f662a30098320041ae406bb01dad0aaf01ebd0798418e507bd42abe06c90c981eb9076ac2b223f2069ec1ac1aa20638e4c6a02c10aaa41a7bfd83109041d6bb54d83b054ae4c6810edb52804007c07b070942a3e2ee0aeccc902bf00aad02a6c06db07a01c330a69cae81c270a9881caf7aa0f2a360ec17a8225068dc1eb2001e8307b1e60a6942b7d0a9a01bfb0aac81c230a8f029e70aec4aa85e41ea7221002327001e01e41802c660b19040829e5070842a3a071f5eb0bd09ec5dc297f6bd2af07094dd9e941f3b0acd829ab0a68c1caf1f9001dc1e030b1b1f655e42c65581b680afdc9f0b80297e082bed1e30a8a02b350a688edd837a2ae1f8001dc2799f92dc00760720747570b52108042c730668028a50afe880a99029a7072942b22182bf40a2cc9e540a2841b384b500eda8704aa81f620eda968041947c01aac06aad9901f79c97ed3b042aebb5c972a041ef10a0cc006d06f0c29a207fc02b6a1600b1b97065ec29bc06fe0287e0a8c41d3a075d196e4ca81078c4006e06d0a1f82bf30b1b153d5bd0bc2c3b005432104b06cf5bd41ca30708c2be20aba02a381b82aa0a7f41eed3ac2829b906fec287b2b02ad2ac0ed954806532e8e811fe23b14297127576395ca72a0729f60ec12428a3077fc8ee576dce81 0x5ed00182dc1d8bb419793b900374287a0040b20a3ac00c2ca60020b2b40682c440aba47f42b6f0a6f0edc307b901ee8089801ba2074c0ed400b06431fc0a6ece0b0c81f233a60a4dc1bab002bc2b821fb3ef0a6e82a3c0adbccdc1b7f0ab9c2c2334ad0be029b60acec2c310b2902ca80a5c0b811a08e02cbd065c81ba00a2a8c8c8e4e902a71002bc2b02b82b4c2b32f70a6d42b3a3360738c1ce54ef17f0a8f429e107dd4282f06bc0633306bcc2a3f141ee50a2a761d086410a198296e0a1881c7c06d941ab50a0953a81b048a8183a06b98196ab6c874a0404c2a4abcbcc29b10acd81b2c06bd41efd0a5bc2bfc0a4c41c7b06d881ae407d228002a829920a90738029b60a6e072ae4ea072f8bc829b00acd42abf0aaec40a4d0286233a0c1f7c1fe07c07de01ab30aac57b01b610b9530804286f5ab5b0062cc1c6b5ac4e707f9400a74028603344ec06b841d2c07eb81c7806aa01e3a2e40029c2902942abc0ac981cbb17707fbc50ab8042ab4e7072f4bbc29ad0acc8cb81cb1072d41aae069fc1ae00c29670a0ec8901e772a4c6410f842706a982ab10b1b41e538400a20a50a43428c1cbb0a6dc1f6707cdc1cb917507dac22a92ed0a6ac2b300b0913f818e70ab80ca018e5076b42aac069f81aae07dcc1f6f07706d22206a9050029028428cc0b1e0bd429ee071f08072e01cba)) (cond (Nat.blt j 45) 0x10fb0a40a1f0e941efc0abd41802a683625ab267074b3fb2ea2416ec072ec296b0c95438041ee2074b87a81f24326074e01c620aea4be42970073c8d46f1c1f54ae5068152b971a06506a02c107cccc9d04281432710b041eb1240601cec0a59032d50e01070eed7610e81b5da43a06d761d281f84320904b9c293d0e90c1d31003b8ddc1efe07bb01eaa0ab942e5d0e016701ee003b03a43ac1c740aab41cf0202b7b2eb730237074806f01c340a490193f0a1b01eb00a498dd41d220a5881ce40ac9c190c820154b973a050e518c032d5101064e018610a9e41ce90772bdb4da73a051803b6d0a0143c42b971a041f3c07c8800e50e40ae9029f7322073ec1c6f0b0e02b600abf02ae40aac02aaa0a4d41c73073ddfe8c95fc871029eb072fdfa5d9f6ea0424107cb81fc250c82012b30790038428fc2b72ec2b47b9079e1ef5936dce810ed64280400bf0be0adf8bf01c690aa901cf17ec0a7c41cf50abd81ef50b0c81c670aa80d9c1bae0829e52f62e97b6061b9ee81974061b0297b72b2b126c00d0be0a7c01cf40abd4ff42a2a0a3b01cb84217e2140282f02f41902c3c0a3ecb840361c8c1233d87210904d8cc8d1c41a724fb06fa4bbc1bb50a7842b7a0a99c2c2e0abc81b7a141bab07bc428b50a5ed1cccb8995529cca813b27e37be0a9fc996ebb5d681073ac18660eba64804196d (cond (Nat.blt j 46) 0x10a8f40082a72004c01fc4b84c41d42a7d072e42af2074d4f0b4d44060a028b10a7a4cec2bee0a98c2a390083103042a367742200759819e20943108041d290720aea8dbc394183307de4bfc3a800b512d0b6301c81cb60abbc1d3207bb830afac2be3071d829a432e77264b972a041bae0a8ac1f7f06dd81f67001ec4a44ac2d0a0700a9e0293a0afb47f0da41d60072d82c7f0abdc9dc2af106b9c1cba46b074f8536c060e463bd10d8e9cae02c10818270e37a1060a41f7d06fec03340b4b02a280a5901ee006fe8bf1ec82bf37b5004a04982c47e41d3d06d0afa8d981cb30abb994aa06c10965208042af2072d4d9c50b1e81ae2272072bc2ae8074ac2a730a8b5dac1d2106a64ba52a042a2400a5213054aa0428106fd0cfcadc380007212212006f0ab0670a9bc2931073edf0aec89b829790a28c1c69322074dc7cc1c6b077b4606b8c1b6c3a207b841f390ae891c820acf8e982901e2b0a60eb0a506c8828800a91210ff0aa066789b41d361f20a9b81fb4071a8506dac1e2c32a0758028a207b80eb81cfa3aa47707b882e5c8201007320204ea42baf2ff0a5d82d2007c801ee80054311042af8302ba00a2247001a43f43ec3f8189a269074c87b81c660a9a8d916b41d2e11bbc1cbe0a1f8e9c1ca60aafc293665b973a0520a5b44095a81f2d07bec1eb90abd116a00a5ac00f9067 0x100309b0bb00307007d880144302c40144b1352b741a04010d5ef0047590b600406f0778001133428c00d206f9c00d43a900406607ce80141901f7500406507ed8018484852b731a04018b0ff0a000768a53b972a0401c18c1e600080acd00201883b2d4a010060600ecb538040142f4297c005401cb5004073d000c1d630020aad800b60f028e1534059c4642d029a72e03f106dc023ed07dfc19b80bc0a8a42af9075d42f44ec18f62e6068981ba20be009303bc2d581663c2cc3c152bf0829a606fec2ba13f006dbc2be70adf41d7606e84b944e838c1d741ba0adbc1b710a8a13a41b680adcc2d2f13b5a301444e0c59570b20a0d41f2513907df4b902b7c06e801d750022c8066d000ec0b20b41d23058d52c90b5a42bb20aeb050c2ce42bc0ab12406f99a88dec1be70a0cc4dcb89ad5cdad325ca810f30064c7074ec1cab22354b972a0401110a5fc2979074e41ca90782210030ab075a80182aed00613b22e0070e407bf4018f9401c2981d6b00613a075c00141d6d00613707fa80144d828b70041350a6b000c4d0a800082be1003))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v1930]
      cases h 11 12 13 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
