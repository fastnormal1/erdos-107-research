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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,false)],[(3021,false),(1930,false)],[(3021,false)],[(1931,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003fc036e1d41003f4036e1cc1003ec036e1c41003e402ea1dc1003dc02ea1c81003d402ea1c01003d83cc02e61c8100206f00207f003c83bc02e61c0100d00c98600402c02e6180100b00c97640400ae00d87600400ac00c87640400aa00a87620400a80e400987640400a60e200987620400b000c87500400ae00a87520400ac0bc00987540400aa0ba00987520400e200dcb430404802ea5081002d00261d101002e403195101002dc03195081002d402595101002cc02595081002c401d95001002c80372ccc10000001bc100ba9320405402ea0c8101300ba8300405403adcd4101300db73504044032dcd4100f00ba7370403402e9cc0100b00b97370400aa00c87330400a800c87310400a606c00b87350400cb0025800a206800b87330400a000a873504007e00a873304007c00a87310401802dd8c4100400a7631040085001d4000003c1008763404007200876310401c02a14c4100600b753104010029d4c41002140069000007f04021d4d0100198021d4c4100190021d0d0101200654360404001950d0100400b872504000000df0402e1c8c100000007c1009872404018019509810040065424040000005f040195088100000033c100dcb1304030021cc54100a00873130402c02cc84c100900a32150401c028c84c10000002bc10087303040000009f0400c840c1 0x401b30dba9680401b10cba9680401f70ec87680401f50ca87680401ab0dba9580401a90cba9580401720fc97580401700dc97580401f70fe87580401f50ed87580401f30ec87580401f10dc87580401ef0ea87580401ed0da87580401eb0ca87580401e91f90e987580401e71f70d987580401e51f50c9875804016f0dba94804016d0cba9480400859801be1ee09875480401f30ed65480401f10ec65480401ef0dc65480401ed0cb65480401eb0da65480401e90ca65480401e70ba65480401e50d965480401e30c965480401e10f709865480401bf17c08765480401bd09654380401781b409876280401a21b209875280401b009874280400eb09864280400f109854280401b10c654280401af09654280401ad06543280401741a409875180401a90c654180401a709654180401a5065431804017c09872180400bf098521804017f065421804016617609875080400b909854080401790c654080401770965408040175065430804016c09872080400af098520804016f065420804016d065410804016e00fdcb504016c00edcb504016a00edcb304016800edcb104016600dcba704016400dcba504016200dcba30400b200eba940400b000dba920400ae00dba900400ac00cba900406403ae614101700db98504054032e6141004c80372dcc10048c03ae1d410048403ae1cc1) (cond (Nat.blt j 3) 0x100e97facc864100e8fb6cc864100e84dc772cc864100dfffa8c864100df7f68c864100defb68c864100de7728c864100ddfee8c864100dd7ae8c864100dcf6e8c864100dc72e8c864100dbcb9fae0c864100db4b976e0c864100daeea0c864100517c00763210400c5f001d4c84100d94d88ca2e1cc864100d8ff90c864100d87f50c864100cffb50c864100cf7ed0c864100cefad0c864100ce76d0c864100cdfe90c864100cd7690c864100ccea50c864100cc6dd0c864100bfff72e824100bf7b72e824100bef72e902410048ae9d5024100bdfb72cc24100bd772e8c241003d77260c241009f7fadcc241009eff6dcc241009e7b6dcc241009dcbaf72dcc24100bdbfa1cc24100bd3b61cc24100bcb721cc24100bc0adbee1cc24100bb8ad3ae1cc24100bb0acb6e1cc24100baaea1cc241003929d50824100ae7f72c424100adfb72c424100ad772e8424100acf72cc4241008e7ae0c4241008df6e0c424100ae8a82e1cc4241009fae1c84241003badd484241003b29d484241002b9d508424100acff8c8424100ac7f4c8424100abfb4c8424100ab7ecc8424100aafacc8424100aa76cc8424100a9fe8c8424100a97a8c8424100a8f68c8424100a86e8c84241009fc7dee0c84241006fc3faea601006f43f6ea601006ec3b6ea601006e43f2ea601006dc3b2ea601006d43aea5a01 0x1012d91f3fae1ce41012d11ebf6e1ce41012c91e3b6e1ce4100236a00236f012b91d128772e1ce41012b3faa1ce41012abf6a1ce41012a3b6a1ce410129b72a1ce4101293eea1ce410128baea1ce41012836ea1ce4100fed1c7b72d8e4100febfb6d4e4100fe11b7b72d4e41011af72e94e41010b7b7214e4100a93b6194e4100a8bb2194e4100a8372194e41009fbae194e41009f36e194e41009eb6a194e41009e2ea194e41010e7b72d0e41010df72e90e41008df72610e410109bae1d0e41010936e1d0e41008e3b5d50e41008dbadd50e41008d36dd50e41008cba9d50e41008c369d50e41008bae9d50e410108fb72e8a41008fb6e194a41008f3aa194a410089badd50a4100892e9d50a4100fe7f72e864100fdfb72e864100fd7b72d064100fcf72e9064100fc7b72cc64100fbf72e8c64100de7fadcc64100ddfb6dcc64100dd4fa772dcc64100fd3b61cc64100fcbb21cc64100fc3721cc64100fb8ed3ee1cc64100fb0ecbae1cc64100fa8ec36e1cc64100fa2ea1cc64100df76e14c641007d2a194c641006fa9d50c64100ecfb72c864100ec772e8864100ebf72dc864100e83ee1c864100dfbae1c864100df36e1c8641007b36dd48641007abe9d48641007a3a9d486410079b69d4864100792e9d48641006969d90864100692dd5086410068a9d50864100e9ffb4c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x5d528cac100aa6529cca8100a9d929cca8100a95529cca81009fe5298ca8100fe9d690ca81016a59661ca810169d9261ca81016955261ca81013a192614a81009dd965cca81009d5925cca81009c59254ca81015e2e1f4c6c1016c21cf2c6c100f99d4b2c6c100f91d4b286c100e99d52e86c1016a15ba1cee86c1015b21cae86c100ef1d4ae86c1016951e64cae86c10168d3ee0cae86c1016850cae86c1015f158a1ced06c100ec9d4ad06c100dd1d52cc6c1014f21cacc6c100eb1d4acc6c1015d68cacc6c100db1d52c86c1014d21ee8c68100e91d4a906c100d99d528c6c1015a21ce8c6c100df9d4a8c6c1014b54a61c681014ad0a61c68100dc9949cc6c100ce5909cc6c100ce1509cc6c1014e94821cee82c1012ce0cae82c1012c60c6e82c1014dcc86e82c100da9d4acc2c1014c13da1cec42c1012a60cac42c100e81d6c8428100d89d4a902c100c91d528c2c10149a1ce8c2c100cf1d4a8c2c10148a1ce842c100bf1509cc2c100be9505cc2c100cd1485cc2c100bd9509c42c1006dcbd151cc828100bc591cc428100bc151cc428100ca949cc428100bb151c8428101387b72e9e41012ffb72e9241012f7f72e8e41012efb72e8e4100aefb7260e410118ffb6dce4101187fb2dce41010fd2cff72dce41010f52c7b72dce41012bf72e9ce41012ebfb61ce41012e3b721ce41 0x1865eb3b0406f3dcbea3b0404f1d98ea3b0404f1c98ea3b040679db7ea3b040677cb7ea3b0405eeb97ea3b0406f4d87ea3b0406f2c87ea3b0406f06b6b87ea3b0406a5c85ea3b0406ecc87e43b0406ea6b0b87e43b0406e887eda3a0406e687eca3a0406e487eba3a0404b7c98db3b04063f6b3cb7db3b0406bec87db3b0406bca87db3b0404ea865db3b0404b4754db3b0404abc98da3b0406336a7cb7da3b0406b2c87da3b0406b0676b87da3b04062b6a1cb6da3b0404bc865da3b04067dcbad43b0406a866eb87d43b0406a687db43a0406a4a87cb3b0404b2865cb3b04047c754cb3b0404ae865ca3b040478754ca3b04046f98cba3a04067887cba3a04062d85ca83a04067487cb43a0405fd86cb43a04062785cb43a04066e87ca43a04062385ca43a04066a87c743a040478865ba3b04062c874ba3b040460754ba3b040662a87b43b04066062687ba43a04063e87a743a04046c865eb2b040620b87e32b04042dc98d32b0405fcb87d32b04046ca75d32b04042d764d32b04042c754d32b04042a754cb2b04017f65cb82a04017d94cb82a04046075ca42a0402e594c732a0402e364c732a040432865b32b0403fb764b32b0403fa754b32b0405e287ba82a0405e087ba72a0405be87ba42a0404ee97ba32a0405ba87ba32a04042a75ba32a040420865a32b040420765a32b0403e8) (cond (Nat.blt j 7) 0x13790b900a75430450feda7807b6950e4100eda45059d13d40060c8ff12899cc19484201000002f0407ffdcbfeab0407fddcbecab04076dedfba9a04076becfba9a040769dceba9a0405f5ed9fb8b0405f3ed9fa8b0405f3c9fed8a0405f1c9feb8a0405efc9fdb8a0405edc9fea8a0405e7e9fda8a0405e5e9fba8a0405e7dc9eb8b0406e4db9eb8b0405e3dc9ea8b0406e0db9ea8b0405bfc9edb8a0405bdc9eda8a0405b9d9eca8a0405b7d9eba8a0405b7c9eba8a0405b5c9dba8a0407a4b8eda7a040769dce876a040767dae876a040765cad876a040763c9d876a0405e486ec75a04076bd9e875a0405e0b86da5b0405beb86d75b040765c9d875a040763c6d875a04076196d875a0405b686cba5a0402f796cb85a0405b286cb75a0405b086ca75a04073796c875a0405ac86ba75a04073396a875a04076bdcbfe4b04073cb87ed4b040570d75ed4b040565d98eb4b040763dcbea4b040734b87ea4b040561c98db4b04073dcb7da4b04073853d98c654a040739dcbfe3b0406e3db7fe3b040762728b87fe3b040760726b87fd3b04073ee87fb3b04073cd87fb3b04073aa87fb3b0406b7eb7fa3b0406b5db7fa3b040734c87fa3b0407326f8b87fa3b0406afcb7ed3b040626b97ed3b04072c6f2b87ed3b0404fdd98eb3b040728d87eb3b040726c87eb3b040724a87eb3b040532 (cond (Nat.blt j 8) 0x107407b07747f47d6f4141e818bc0793e73e573c7340cb640804df87067069964a32b0592e8ca8166c4bc00186e4284290734796f0eda74390403b69d4147906d6b8197a581418a17266f66f46f2067b96d75b076e150e410a50620670683d0ade8a5aa1d28107c6660108dbd81a5ad032e192012205384e65e43740dc3b46d3e8e42808042139df9a9c1e404204e43721fe49bf4b622b54d32b06d974cac1c85d32b0540965218043194860100cb85604f0cb5418061528c6c1c6da85a04ff5dd04ac1bd8e403f61f452c076094210804acc33fb77206d67b63794a872a044a13b1becec8000dba81059b032ea1a0106084f8c03f01ee52600eda35052cd6c5db8fd6db6a168134d821528cac16f00cb85480456e985ba72a06e174cac1eda7219057ace9c06bb3e75aa007521104de52fc190842012b6864a32b0432e59201b9da86a0403e2060f1b85ab5085cc2c185ba74a0418032e14a01852a31b0403bd666060886ed3cd284036e9c4130032e19010feb868059aedb69d68100a7545049e9b9dadc600754310509d9f9d0a8c6c1427310a07b68c424101a991dc41b957506085af1ab0500743030477fc0ea01a918e91d401d4c4411b63f20b00ae0e2065310804800eda5504900ed54504aed4310905a9403ab6341b15e50fcb86804032ea1414290a90a777d00d754305ee8036951c1 0x12c9321ae90a8101dc419646e80fedc98041a5ba41a12bc03b6e9c131d7802ea18816c192b7b07a077c21eb84c4021949c113186a432a05e83b6e90e413616e90a81edba309050868c2c101dbd7d17d929956e058187e062f171bc00a752305fd03f6e5a010fdb858044ecfbcfa7b6948641edba31907b6e90641c96da5b04ba6152e8ec12f00fc962804194c820177196ba32a07b68c8241007432107a90c8241432a10b049d432dd0a01edba109076dfa92c13a22405e14730fdb86805ab0036ea141061a418a7edba73904699efc3f6e56011270054326055e8cd16c16a0af0ae2552e8ec126d0fdb758042594ca010fc9548045f888b25768ec16d9e4d9c2a0046c6a00fedc88043fb71a010fedb58043fb6da010fedb78043fb6e2010fedb980589d4a42ed80e10feda88072ffb6a816a5202a432e18a010610a96f31e40b04bc2c186057e0d1c05d9da5cc4ed023f466406706500ffc1b54e418400700cba85806a1b4cac107ada85439058fdca01e0ebc073d72f6f967e0b25200ad5fe007530105ed1f9002e195414ba47c13a0b90965308042ac32e9d60116c061a2e9fb4ec11d2b52a5300ed875072ffb5e817200e596cb75a04e98ac83f259201635db96429041b402375f373a72a0a00a600a743406e9fb52c1008d01c88084b92805a1bfd680042d061c90b0722b5634f1073)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5391cc0182fd85e32b04084ba32a04fa533ff60067807c0e576207b0625280610bd7c2e81922065802ede283194ca01006532404217323e3ee66a3760652e00c052a525061061f1bad7b4ba56bd1f41909d44060a12f4216630ffc5a006740b95a23ecdbfea7a058ec0eb8521906e178cac11a6724019bc1969524653fdce56542c418f9064dc2c818a200dba870403f6e941582c81995bc1c802594cc1445a5b89991790b812c11d026108201365ae9d68113d2833f03ba5f6374dbafe3b05bf52f41824060884a44cc01c4e418e3c6db84a05bb84e32b0769ff8ec16f900bcb19368ec11031908201018b5c8cbbc4c99260ca81018fc2915b4edc03aa1d4162a6262ec0a81aa549832a0429802243383b462e018ec1f418e50648c1f9fe1eb028c3337223066477018e9cc06f964fc2247ab0a2c9db86a054bc072200fedb005c4e7065a419677ec7bc7ba7b87b60cc16d09cb46ec8853e40636638063e139b1b6e1681077062fc18fd07812c2019397bc06c00743230402dd0d010ccdc1b81bc1c81c71b6dd6813f2013841cc18bb063e41936ebf92c14286341369f90ec100192912e0630bd060c6da75a050ac0065c8192600b85450402e150c16f4161b84210905ec002150c41eb8543905cedb5439054a05b848c03aea141c96db5b040261090186ba84a04699800986200402a10cc1 0x1feba109053d52a4057e12e065d92c20ca842c112901ba81d0186d06295f809b8ad2596a0ec16657636e54f1539659832a06ea0c42411a3529831a054bb13654a817806e47fa06d062572238062fd70640e813127e342cc812942a3e46aa6a86a600cba35071976cec100dba3504bf5ee44a499403b661412aa063c43fb65a01066957ee5b69d6810c00688c19ed06188183e0decc98492a7063b9a859fc19a3365da7eb3b045f02c0a6740618c7c87cc006884183c061c019eb0aa56d0a70a600dba7504186d1f000ba752047c10ec18600e20ee0e30e40e50019fe066cc494185656a0a456622c062ccb602f0196872267c1c19e8061b4183d060e440a3061ac7b87bc6b8183f85b742a046dff6dd0e4101eac8e49fcedd5c402d0c8c1174060eeea150e4101b4019626762fc5fe6fc0ff56407e26c560226062b45482d864f64ba7e152ccac1061a948500c182207707900dba7404fc8816b4f801834193f5fb061a13fce6736f953d223062a83fb6a6010b20fedc4804a153d418600818e02770a97a100197256a0ef0ca8548048bea16ccac1005ac310842014fc476066cc4f826084201065b558c3ab136a0a8122aa82b31b0405393403fb6d01064cd7bc183c4f3edb31090403fb6d812a16eb5330ee26960036e18811730fed86804342546dd87e32b05cc93c80705bb1b615281) (cond (Nat.blt j 12) 0x56bfae8c42410018a20638128f73add6810d7a9e89a9b73ae1a8156347d1f61168c7f4073a067e180e4062f418f5066d418241b72bae2c1236061ac3f91ec19ff1f494c652a07ae9cc641eba7309055f94f87e005eb0648179deadab4ea58ad5e54f47ab2b6e1a810f3061fc457c7f6187bc8996a996a0ca811f9edca839057d0182e016947cdaf65321ca8100e8de957d418765777f11ea4a765ba32a046b56a80063e09fc5b56ec2fc072c0a01791300b50aa5ba5be2a00649c1fc1a418e7062bc2d86061f43c8196d2ba0f42b0c9dba7a0589f276a1a8100eda8505de4d959e5bad4c55e51affacc42411e30a05700018aa063882956d49ec192207a3c47fd2ab2f1064e1a8de86a1eccac152e5764aa1e256e07e07f0a5c4db32a040724067896e402e0c8c10ad06894bfc18a6062b818be065f96d50165066b41936067ac59881f61c7adbbc60e20b90e44a90aa76746b12e135069961ca8c6c15685760c6410805ee60868c2c142c649821a040562141a6076200eac2e8401bf0298187f0b3351d002e8c8c1016bd4f9dd94f02c4e1ed4b60bb5223406f96fb5ae0a30ae067ec18b4565061f019740775a726d063d01b01a3500b732005af1ae802dc85c10669cde65976cec163657acec13003b6e8416f6ebacec100dba370402e9c481965ba3b0478c50ad0b153a00a71030431908601 (cond (Nat.blt j 13) 0x418307b27324341a140260c82012e01fb16c181abd065e0196806580b84afbf90c42412ef2ee087952f06a401f200a74320403a9d141001aaf66966272c060a81935064e41969065e41ae42b4ea8543905ade5aea1681c9da85a04192e0feb9680432550a012a52b1eb9543904b9018340cb9528043a007ac06485985c065dd8f87c4a62a3222fe2ec066d418227a472442017300ea877045bd6cc7b45c5ae432e55201068d0029d9541069c47b058032e9da0127b62416916827995ba32a057bc193a0c952180616e8ca81c9db85a040637069f5e8c7a05f3b7210e41670067bd762e4d90fdc96804d9c1a20064f87a7b7194e4100dca65043f71920100c864004032990812419018ae1d9321ca814bbdc7ea3b05bdc7eb3b05684365cba3a055060d0183a07326a23e01add7cd4d539d7ac18390040964218056e5357f7af001931067cdfa9db1bb1888fa16e15f0183e09642080418d3bd92a0ca81064060d17e818499018a42386340189418e606391dc43f72a601067b419eb00c76510403219441064a418f1062cc3e03f7152010fdc758043f7216015f77c3f7252010fdc95804032594413027605f650183200bbcf3418794635e3141e840608c1821060b4ea4e9cdb43fa19201dcea86a048dc05b82260c0068a5c855ac789afcd1405ee4d282ea1c8641060edc73190773aea281 0x419a87418de06a81fa5f958a5c1f43a76c3fb21a0158193c3f6dcfea8a043fb25a01083c0006dcc182d066d8182f06cc46e019b43643632fd064c7b25c86410097320043724ca012640669c984448d3327a90e813ffc9eb43a04990d5ee13c001b6d0609c1829064adaac19ae26126406cac6c8cf8cf48f9284cfeba419054abe90c8241261eb7fa4b044e178179327add6810dc95280725f90ec1529731a04000fea450403fad1413f3dcfeb8a0407fb7fd066888d4197806bfc8c91cf21fad2c1fe4320907ad0c82413e44e801aac197206cf5fdc196a069981afb1a2065f8cb8cb5ebc02ea1d4122422d065b43fb2a6011d9e403fb700100c865504ed56cd6f5cc5cd4ec539fae948641432b10b051371061bc4cd69e5b71d68101a8dfbc1b350a00e467500edca705500dca85043f720e01063e02883f721a01063f52e41aa73ad06ac41abfedca73904eb8406bb81971305d4c858b3b71cc2412ffedca109041f5680067b06498be19b4ea402dd50c107700a543105395bdfb7290e416603a2eba54390402e951c1dceba7a041d92a52953f5ebc1821539a42b30b0419a501efc1b2506b8c197e065985a87d8b90bd81abf2f557f5b76ffedca419061f2e92814b5ba4320904006c845f9bcdba5dbc19622f12f200196306c8019a566c6663c1aea064fc193b3a0698e0cc0cb0be819e3))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x41868864d32b040067edcec18665b4068dc1a6706ec43f9ca8c4281721a30b07fb4c42413653741fda72d31b058a2e0b4c6c13745bb2380edc9480419f1c9da76a040066f4df41870063817d9d0a8c2c106988006ec9cc019bb000003f041a6872143d1403fb2d410659029950ac7a457a6f400eba75050dc02e9d5010b63a90019ea06dc818776fd4390a506af0237706dec92220019b506ce002dd514100b74310418aa00eb43505dc419fa060d56e41a38067d3fad08241854cb3b06172d0a81062c01a336a2001bb5068b819f6feb430904e954f8e91ec18e0036f6bd068c832d5020154ba32a040ea7421904da83fa9d601fea31090406fa061981bac061a01c81e1ba81cc1b6a067b47c49f4df48ccdf16141b003b2a1410fec858055065d90990a15a98bb29fad2c17a506c537001862061901860067a49f019bf06d989e419b906f065b90a03258ca015080c193512342ba87eb4b055881a40061849e419bc22c00eba87052e10d0198184dd819362bd42896a743a06e9ff92c16fedcfba8a04006e80183a0678c183c06cf879419e137137032a067a419683b0301b20064f8f411103f0e00a4315054f516b170ae0183dba7e43b040060e4193b22453d271066d14e6ea1d0641061881860c97eb4b07a9fed2c1529741a0727a9d6814406e506ddc183106cd46f019b8368367 0x57e4d941afc07506dd01bb33d3947064c41aa45fd3320feb758041a7d06ea818ba4c19b806782532cca815abc94da3b054f8df43b725a010018f8068c15b0fd57d0d801aeb06399c067f95d81af707006dbc1bae293803fae160106e43f00c9845043f250e010098432041928069ed7d0ca41a75062c8b066e2e1368ec15a30ecb758052d0dd41e438c3955a11b0372152010620f6123001ba600ba735041b240cba32804db6532e8e81062d5ff43fb2520156000da87505194fa119cfc407a03f806bf4010840813ab3ba06ac0727276f060a5ff5d9508da8c3ed085e850fc201df423bb13966e676536638062c000639ddf6592e8ac10dc964804da0cb5784de8f894e418ad3b742e7aa1a81700068f818e3779005432104ecc0190c901007542104c94fb81b6a06ea1da01ab3066a8c212a0a95fc018d8e0ca1782592e8ec1864ba3b0418ac3169803fae10142517836146d36056d062a418a7cbeda7a07b3f69e810fecb8804006fbddbcea853e706d8c1ba176137b084210804825e36d3b5153c01ae556c061e1d880368c8c1458bd03e52e8ca81063e1ff9101da8606bd0ea04983b6e1a0163a6624ea5e2061d00527439061ec03fb6941001a2c76776600fedb504029d494100ba722057e212e9ca8194ba72a051d03b6dca016310feb848043fae520133e06ae0df1385ccee7b61a81) (cond (Nat.blt j 17) 0x419b906fe41d41b2806be01ae806b911950e4be8de03851e46d10edbd614b4c6c1762b9ed85a046d4006fb0806fd81c89281a665e02c1a90f54a070c6f1ae01b2306b85de8dd4197c06b9d9900290c8c100193e7f408547606cc41bf407006fa861c8069916f8943b52663a2e94733753a64aa06980192c068816f11d041707360a50ad0628828cc6621313e163e6fe06b9419e037a00193d7f3111d41b3006fcc1bc1be91461c1a635bd210e94958e4ba11c8dd0e952a41a3f0fea32804192a5ba00feca5045b42882a969d6dc9067fc4b91c4ef9bedccd8ec19bd061fc1ae263f377001bfb064e81bf006c06f9802ea0d4100eba800403faa101068f56dc03fae9414334fe6322e146b37e4a2068e002e94dc115884696cba5a042ec1a60127139c9eda7a045942880064d019fc1c3b2e8e015fd06400ecba0042dc1a3c063e16911e04d41a3216297cba3a04280025cc881440250c841781ab4001b637e17e206f89e06d85f90a67c67a07700974200402e611c10cb941804284280197f062855f403fa8d41101abd7dac01c6d770066f05fc025504810e106aeae7aa16813e52b73f101cb5c9c1aea6fb4270bf001a6342367c06ba41ab94264250be001b3c0648c1c6300a93270418ea062a002a5084157500ba42504ff58917f0cdc40094324040250c98133a6e0066800063f465713fa (cond (Nat.blt j 18) 0x5e9d1f5187fb69ce410e90eda86804032e5081060d82c7b2ff6ac1001cb04350df8848039cd83fb6e86417f90fa7353687a126243b0019f07a20e5fedba09040060ac182c070b02a01bab30182e067b018ee060917a8194193e182a4b06bcc1cd4f91c81abd2690cbfd315dfae7aa12810ac1e67bd32c43000182a060a4a5e8064f01c2a0a6063b0906bc41c54f11c01abb2670608819ea06ea4182c060f84a04b9da8206ca41af946a12b32b4aa4691e577406f1e8001828060a495e7064ec18eb201af00700a606084188306c067a41c290a506ea0182b12977b142a9eec1a2726506c98ca8c907910f81b90f400609c182821798193a070a029018ea1c1aef06f53a46e06ae49941beb0a50608018432e50a0106a5a90679c03fb6dc1064c0d1267b477800b954604c9429aa134cac17b6068881b214292ff32543937d438b9da85a0400719d798187056246c16f06bcc197000182106fdd30c1c2107d06e80c06dd045a314263707e4313ea069dc6c44f45f42e8192b5e70b501ffc182006fd9200cba8004a00ecb800403b2a10157f7f5062fc19bd06dc01bfd07947f1790b80b600fed35041926117893b19d01b730b06767f052e46206ab48e436ee76e1bd07d7ae067e81af94212f72fd4311b7854d32b045001c3f7fa7f97f20b500edb820519d18d9841ae006dc1fb55ec18bb 0x1324001cbc061dc18760f406ed092b606485df41c770f35a94bd06ca0ad019fb7eb060e5b9428c1b68062ad385afc1b3e1757ef15fa41bf6077061e41b12f8cfd4e51d9cc52c928dd9d2cc4b12d0036e50813770fed948041b2ed9ea86a040061c81c730ef06fc81cc18750685a54ba33b53506dc81b6206cf913743f24f300db96204bfb67ae16810d95428050808b9ee8bd5ec18805d00073bc1cb4061bc186e071bc3ad6852d41b202ac0644b65940ec0eba328044f81850341b6d06cf41b3936f38380c4ee241b3f4b83ed6b600cb854041b3416b0c4908d0187b6ff6ac12287e43fc22a7b62f17ac664100061ac186a06cd8fa92b41801c6b0e706fa96669068f43b6e5a010c69da061bbf68c42417a94ac7b306722700186706cccf9dd068248936e550e412257b12ec7a75f916b001c9ad3aebf52c1fedba490419b40fb66a001cf3072a139128c1b3406ca92b5aac0073881861061887071882f95d04544c894a80bf6fc5c1be173422322614d8c032e580147e0b37317b347c7f306cf889889d1db27ae168147417d1fa4018640019237650f6440072f81bf9060f8183d6f873000985460436e8ca01070f02e15b8f7ea33c32e00cb844044ad2841aec2780ecb868050e42ddbd8f06ee41c2306bd50ff27ae1a817eb23143047500cb640043b7192012003b6e0c1063e83b6d9201))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x449d68c40edb768055e18b07c7b3f6e28100187c142989060b09dcb001d310758419fb2c1ca73c1abb00fa835054f94c41ba16fa62c06af9aa9ab868038859fb7ee1a81edbfa3b041b390d5f1976e8e810ff43f47a001d2c6aa163061d9a981abe17c07f0a0060f8182665db32a052c11e03f5a8f276dd6813b826f0ed954806576cca81001d37073b14a01b784f16ef06db81ca71230748c1ba606dc29d08424106486ba74a0436e9d201077001b6006829d941cfd06e8880c1ba05233f406186ba32a041d40073981b3e062846072843f41c2021d8c1cfb52012106db01b700660fe0767e37e9064bdbbc2b41b724eb4206e9468543b2e160196eb85a056a41b6606117d0d9f555d0854dc3fa58a01001cfd073881b3a061f4187c11cfc1b680fa7bf064adbac2a41b6e3fc4418824647d39db941b6417b16d06db169c3bdf944d09901c522397f5550b59d48ecc88007384187b0dcf81b6706dac1b7b073d83e41bb9738071071f03e01bfb07c061f8aec18b0061b01a2006498183e53c4697f07a26ea00dc9620590a73274fb06db1394fe9b8cb06d88c0e217942b62b7f323932000187a072fc18790f706eddcd01bc1c7a0f65ac4e04e106cacadcc3622b9061d818ae067f81924060f1fb9e81ba02981b6b4e46e206d845e1fc8876c23b23e10182c06ddd1fc3654860123f265b6e1681 0x418fa0699018d5e81bb5073e83e81e01a2c00ea735045d41c78066f5bfdbdd156a068bc1a2d00eda310570bf00ed4350439de2343eb5696a95bd06ba4df05dc19f73f8c6ea75a048bd70fec6480593254a81061994bc0072981a3b068fdb573073cc5bc1c3e1aa0edb858056d82a58908bc3b258a013418330098622045f00190c98152a067dc1bba46e06f811ce1add0a810dcf0197cfdba41905c8db06cc40068e11c01bb3069981a68db7fa4b0721f692c1601b2e001d690639c1ba606dc81ce9165071a17ed5a05a52569060ad591cbd2c01c720671b90edca98041a20075c819ac6e65385e6066c36e148641067ec65ad00da545054e019b6065d088c3b259201733145a880ec8528053fc1bbd060da15328ec106eb80060067d819f8073884f81c616f84ab06cd95845896a3b3f6a2811fe01e6be067d019f66e6068932ebb52c10af07572d1fc06ee01bb05a5da43109040210c84143d842a04036a11c1001bad073fc18b94f4066c81b75074a0cd54913ddc89ea81ba14f5060b01be906e9d498ab41c000688c18b9062e01b740b95c19eb3ae074c5bfccd02805c13d819fd6b73e4067b5bb59ac2a47d80074e01d6806ddc1a221a8581cae0ea072e04d14e41ae606b881ba96b86b66b225c881b695e456600b7655043b721a016b206ca86070fd7a1bf002e595c106abd19d195288d) (cond (Nat.blt j 22) 0x10b7229072069c41de112e074bc5ad5cc80769dda5dfe59728ec17a20fa120070fc1c270629818f2062a80259490100a3103055880258c8011a209dad594ca06cc1ba906f906d0499ccc1979075069a40064d04a43f03ec1fc4d02c81a6606c80183c084901a6873273046636f1ff009b86c9bbcdb80074f41db2064c01c25069f0193256c07b074c82c08881ac1a6a00ca735044c41a631ad072c059d38d0992c85a18ee5b29d6815af061c86c0407085de9d892bd3f41bfb067a1ca81a226e6062881a64076887855ad7a0780182096ec75a043fa59201001a79074e419bb77b4644c1aa9465060dd9c53e80076b01bff069d8192b0751fc0aa074b06a01cab06f9c5f8f0e9063d84803f8385de818a0060e81832069815f5c90ebd6b0183696db75a042885110b15a10d9598187d070e8b9c3075e41c34070915f55e8b201d75a87fa4b056e00075b819285734b97712e706fc0eb95d418a1001bfb069c81d6d0c95328055e01c01d271a3072981a2300fa875056d03b659201430560068b41c342e1095c55dc1bec075cddb55bc00648c187c3a92e20ed9528052cc1bfc431ba0b07e90c424195db43a07b6fe92c1001d7e069a07b81ca5069067073f85e81995f851b55e2318c1d908ec3b6dd601060fd1f9d9c182706fb8373306dc41ad1fdba10905da92880066a41ae77694a1001bed (cond (Nat.blt j 23) 0x58e4d8c306fbcba01a230629c18ed0f706aad80ff42572972706e8c18f3137064adbbc1c781929c484372552011c006fe45dc3d41aa9064e5f94c6b52c1d771f3073d819796371fd583f508dc9c1a2106295288ca418eb725073f8f06ab5dd54c81cb07337b12b2432ba0b0499c1c677e0181ba0063c04d019286ec6f087cb32a041c74d9eb75a0403f26141061943ed49a572cca81001db65bb7b9070e05070b05c43bc1aa3721061fcfd0187740906a9ddad6b17c418e3742ba1b041c7f070ee172dd281067d9ec85a043fc0071803ac5b4c141aa3767069fca072a8eb01af1067dc192f6fb061cdeed6f803a90d416aa0d9f25972cec15387a55bd7b506a07190006ad090729cea419f4061c05a83a01a7c6f806bb803fb6901069fc4f81c70070e01c224fb062edebddacde767ae1a8143406fdc3d1c883064995d0187094d872a040062e818e0063e1972cca8156a001d6f065901aae0c4e41d3a17616617a77a17b06ee93d80372a1017a93363a237306fc8007788196006ab81d38174075886f88c81ec2ac400dcba1058bc36e9d60177606eb88ac6c99c05f06f81c2f17d1ad069a15b00076fc193d06aa42a02f48bc1e01a770779c4d141d6fc25484201433076e00254c901009542105db1e8850fe1240749c1c630ec95480418f9063d6572e8e81147001db9064dc1c2c06a84e0a2 0x40066076c88b81d311b2066d19c8df0306cd069c9081c7d294c4b001afb0769c78c1c01941db122d074c06c419b367113743d67b1a637b081b337e70709cc804bc1e390c8dc1bff1ed062a44155e81a7d181f10bc18bf06e95fec1ae37614bf0648da5ec07806eed672778006bf01afa1b012e06b881bc1901db022c074bc19b267013643c76000dc964048d4de41bfd1a435f955e07ac1c252818a72fe0649437190a0164cba3a0477f7069e4190c420106e8024ba063f955e707306ed9172264024554cba3a045fc1c750dc5428054a373ae1681001af30669c1e3717c6c1da72230749869c19a966737115ef41bfd2f6075f46e46a41941c6206fd478c187d0973208041bfa56f063e81944b10c99c04901ab8072bc1c7f071dcaad7d589c6077c189818e83332eb00cba4605fcda52b1108c18ab0973108045001c76078cc18f71a312106ad418970768c7fc1d220669598c4a50bdccc1c3e068b41965062c418a97f14265f461b84d06fe41bf7dc8ea4b049072ac1c7b071cca9d7c588c03fb2141077ad8842077bd7cc006ba81bee063e00210c4c107e07f97c843a07a1fe92c12e86792e60d9532806572d0e8100e075e87d81cf917a065f18e88803e01aac64481099ca81a24062a12941c353fd062805bdf9025b55fa063b01ca9071941c93e44ac4a8016e341d791f5073e05e4197b))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1079801e6c57f073bc4dd0f5cb88d41abc063f36e94c64100edc84041e7b070d01c6efedb41907fb6c424106088dd0007aa41b63067dc1b65073a94c01cba070edcb41869132068841e29070d55f41ce00799d3b99e99e55e81cf2074890e081c9adca4e9cd060e772904241064e83a729f50ec1ca7db4b059698ca7ed4b04182f0feca8805c001ea306cfc1c7506cf41cfc0043101041ce3576072e41cb3070d1c9802a1d141528061841e21078fd3999c99c41cea00dc98504e075ac19fe067eaa1ee92c1060eeea10424106bc01c26ba43109041b6506d8419ffc87db4b05cbaa1f6d2c1532070fd4a6106810e810c9dac06dfb6bed2c11a57690e810e20049d9bf69fed2c10ec9528072769d681001e7306cb41def06cbd0072d13e81ca407095bdc1833077cc1bff4fb078c52e199198d5901cbc073b1ac41b21dba3109047b8192a060c16ac036e9141472ba7d43b076d0c824106ae7fb50c241fd43109056bf2dfb52c1ba7fd4b05a9d6a0be3b3eea281ecbfd4b041c2d7f30019b6143c4fdc03b6e58100edc94058f3fb6e8e41066fda8c0066c81cc20ed3f3001e6306bfc1afd067071b81c86a01db322f074c86cc19b5076a47959cc1c2137d13943f67d101b357e957c1ef070a41c273818a9322081ca42b86345374d8cc1c7a063d4be0182106cb54e574316af062e582fe07a2fc 0x59e87ecbac1dad0c806a901a2806cf81cfb185081eb00758c1d236a05352fc1f41eb064c0dc4d001e78079dc1a310a0068cc1a326ab076c01bbf066ec5b11c81d7207f0789c1e65068941b7306b951576181a7d2dd947ebfb2e8e41079c01a6800ba750044d41daa06894506ced9ecba01aa1073e030819e3062a419770668d9b0bd8ac98f41921068a4bc19b88814c8ac01cec1f90056b0001a2d079cc1a2f07c6a70788c1e61068841b6f06eec1ae1355c802a10c41069e067601f5cbaed3b059cc1cbe16646c075b01e4b901daa065cc1ea70c197f2f2001a2c068adcf8b8c1d29663661062901d27672072f4bcd9b196e9ca81074a98c08c418fd52c7353ec1e2368b95d32b0473ef001cee2e5063ac197107a8c1d286a957f2f0062fc1d24001a280750689da801dfc078e819fa0eba7580403ae8cc10768c1ab8065b01bb2066b819b8065c1984f9019783271e06653e20ba85280727b6168122d001a2106db41eb30700688c4f11881e71074b01cf44f86a46a3099ec1b630609c1ab5077dc8bc198196b078d41871067d4595cd47a80068801ce3079c04ed1841c64736099d0a06d6a8060068b00067fc1cf406e073881c63735078c41e6313a46067200a5313041ae606b9030769c9c85adbb81abe06cfdba319041c736e316d33c0019fc06da01cf166f064c01cbf07181cc81e2e) (cond (Nat.blt j 27) 0x538dac01a626a494a832a04196706ddc1a23061edafb8b042a43b29d6010eda7680727b69a81ecafb8b069cb6c6c12fc94ca72a04006f94186d62d06b849a41aa5068b5a805071fdfbfb6becec1edfa86a059768ca810748c01eda65b32b041d21340069cc6b81a7d078f91ad2d01a3f07bf4188036cc8c15bfb6cc2410648c192177fc9db76a072b6dda811bc33c0749b236dd6810da818c8192e67506889acd9f253214a81001a784b307b8c1d69181a20721b30b059ca996dcac165db72a07b7ee9a81073d4052d67552f94ca82a040069941eac073c01eef518c01ca90656b11a04a607b8c1d66074d81d32074c1dec1e77069bc19ad067bd32c9fa5b2a168113700a85430403729d41ca7db3b07729d0e41dba54390402a1d0c1071e01d27068abfb6cc64100dcb7104962b334001ea2068ec2a8a071fc1d2c7710668c5d81a65074a01d3c075b01eb70729db6a747c2af37a7212f80a90689c1a3572b0769aea1d0e414f40a50748c32a14a016a767b3236bb952a31b0498c4e023f65dcf01a2e025536cec195db74a05481d0acc6c1001a33073c81a35081c7776907995316e474076a81a3163167a071b57f1cfc8881a635f43725f66fb001a32079e41e78068d0285257767e16d473075cdab01b7406f801ae60a0078a01db1066f0197a079c81e661c1a6a068981a7e304766138 (cond (Nat.blt j 28) 0x115c94007ca44c41ae2070b81db71fd52356e073f0dfc1abc078b41ebe0b107498389cb99d96e5fe01ef212d062d823367b2062c01ca806ea82a5cd41a36076adcd81daf72456857c76456947e1e24a00ac0018b107ac8385fcdac018b306fa43b721601076b4ef0006afc2b81d231fa70b07ce5d845074f5fd41eaa076c12e41a33069d41f63072d4021c40c12772a04241653a81b04007c884a81abb07ca47d93f159c1cf537806ad41e2607ab02a82edc9c1eeb126101ea6964cb3b056eccb9ea818a8c95db3b041ba10a0068b41da2077a91dc2906e5c9d5814fc00c96428052c45bc1da8068ac1cad06dfd094c42816e806e88006ad449018ab5610a4073e47c13d81bbba964219041a260dba768041b757611b152a076f01a6b181ee506defee9cc6416e4edfba8a06a19086410ed864804006ab83f41a2006dc14e81ce81e94ef074b01d2a34f1590aa06c14a8ca8db1b041a2e0b5001bf706aac7981d29281e81cef7e163f079d81d274ec4a30c1d62207241c6b072fcc4a60eda64804006aa4187f07a941e01d311e44ea4777a1ca6db3b05a533069f81974064e01d37caed86a05ad41cad3ff7fbecfd86a04006fc41aa51e00748c4074073a5eed8e69976cec1081cb8068e12f9aac006a8c3c94bc1cbd1be074872a36cec107107399ee01dab068e81d3f073f81e35078f41d2a 0x5cf4016f00ba30304007cb002dcc0c1001f7e3ee001fad77e001afa0e9074e03e88d54ed6b41b726e9061e81c263e4065eae8b4c6c1c96d75b06532e8a813e4001af6165071881deb071803941d3a0f623153707b9c18ee5a2181d306aa5ed54ecc182c77873372406bc01f28063a9cc88a81e610b616111f98f8cda81f5d1e9301b747b2edfba7a047aa5bb5d681001af30e2074dc182907c943cc8b94d01e704ff06dc419e51e61f12315a27bb2e2001af20e1074d8182822d533074b0ebc1aec078f44f5b847a8d987c1f8819e44fe001af1076c81eed22c301de2081bf9073bc8f530a3076a0013f2c1df906aa01dad077841ebb07b8418fe23d0638818e657c4e806606390032a1c411dbf41aaf081b374fb53252c3bc001aee13d074a02f48a54bdc81ef8eed4ac1d44781d62060872db1b05cac3da8cac42c1004e81c27fba72190419ae6b5001ae9138101eb44e106107681f07bec1dba062fc2e08914a81cfb066b5ad03072bfee9cc2416fa61c99a001ae7136073e42d88894a01a7b06f6ee6f90669c006b984d488549d5c81d203a306b801e3107adc2d41d2a7fc53d17e56a5e7131062e8790ce8e7b6062d01cac06cb81c2e5f32b60c1de77235f6073e01a7a2604ad95da32a049801b81ceb004cc1f2b0b3074a1fe8391cc15c01eb517c3387b40ab076b41caa074c002a59441)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x46901df9063ade908810a4cbc18a532e5fc57c07aca576dca8116a002d81b6707ac9e5f41b307c077b7fb6d0e4107dcc6841df60a006c99fd1086cc2c107a881e7a4ae0639c5e03c818a1dc874390509018e201a5f0077a44fc2c05cc2a82b01b7b07c80517e077cc1dfb081b230a0ac1ea0060c418e506bac5e01af977e16b423061fcca01bbb1ed060e40657bc1de8172141cbe17d077c9fadef1e99a0c2b81b6e060c01eb7965b32b040077981cbc07ab41a3e5d7b44f02bc5c029c03b6cd41072dc1b7707bf01ae50ba7ad079a04e401f906ba001f80be007dc7d801f606dbc01f5feba3190401f31a8007c9c8401f10738001f00738401effeba3090401edfdba3090401eb6f3007a96a801e91bb007a01dab001b784f0001b77574001b762b1001b767b4001b76775001b757aa001b74733001b737b5001cbe0da7328040072f0329cca01001cb81f3001cb76ff001cb66ed001b6a00cb96204006da5ebc007895380007898ac40077bd0f00077b93a80077b5efc0077b0029d5041006b803ae8d41006b17a401ab00dba330401a900ba83404007d9402d50c41001f7c67b001de0007543304007de9dfc007bbc02614901001df700b7525040077d5aa00077b1a80017b57e001c77622001c78663001c756ba001dfd007541104017500ba31304007cc802dcc4c1001df7775001df6 0x1060ec1ee27a2071ac1a9ac018bf079bd4e0da400a36390712fe0ec1e7078f0d064b81c287bc060a8282a0bc078881e01e361f80e6dba743907f6e9ce4186a742a04183707bd8182b081df9077dc19757e11897e40638ce53407bc9823e2a3078ec00a21e3078e0192a0709032ea0a0100a8521041f58cc1ac182bba5d32b0418b7063ed0a94c0cf8d85fdc4001f819707bc85cb72a05ef818bd0ec8548054b48dccfae9ff4ec1060981def00287d0730b0077d81b01ee507af41b32069f9edcbc8307ff81bfcdba730905ff41b7f06aadfc800a0078a01f69778076b81c2e06df8291fc41e7d141ee7401ea307a84036e99417ee077b41deb065b41939141c81969181e78db7210905972dca81001f65774076a81b7a7ed07c070a82a81df0078901a60077a81de8065a81936101e7dcaeb86a041b88ecfb86a04a881e73001f62771068f41de50779c1dbb07eb81ebc0769c1b75281b777ea07984287406a06ca41e429c1ded077dc1e21dba6539057f0bca8ed3b05929c8681069162a7cb32a07b2ff4ec1006b01e290685fe077dc1ba94c6841ced16d07cb81ce90ba0b850380f06dc4b07af81a6f954a32b041e05b81e73201fa707ad41e7916a7e306db81e3a65a872a045a025904201ca8d32b04282b0cba6480592a08681821b30b0400b806da41817d81def47206ebc1f2006e841f26) (cond (Nat.blt j 32) 0x107ee018225fc0f606bec1cb3074941af91f907da01f284b9062e4196147006e84e902f8a0b400431020418fe07da55d44bc207ab0e981cfc072a018a407bfc0073d7721d0641062881efd002cc1f6a0ad070c42c5f84282906194286706bcdf8818b57fe06df4007dbc1f610c4dc1f690ac00edca3042d81e755af06ef4196707d99ff028637000e007cfc3d42c01f6d2301ff671079d0196611fec48c1af4072b01b7adba5219041efc4b10b6feda319042ac1938467060b018f606fb0ded5b41cee37e079d000fc6f31fc079c41963070f432ea060100a82110432ea120160283c079a08a83e01f6766b07ce42ab6e9cc6414daf0036e9cc14c1be61eb3f707bc450d59d1847a802a1504107bd01b7b12e060d40063d018ee7f2a82d31b053bc0071f0193a0a0d82d13dc1bf2feba73905fc818f13617fb061801b77db74219041eef2b606080d84dc800ac66207a1f0079956064dc2833081f20077f41bb57ec5c01ef079902ad9841e55064d81c30060c88803b8283200a74310428b00a60e3078a41fc3cc50bc071dc1ab107dd9ac81f2086a542a0418e47e9b742109046fc1ee60649d0d8da94f01b81e7336d0a0fdba439047d801ea0a663c07440c842076fc1db3076bc18e1064a5fa94e8da0dac1db90798400a563b0733201e93c1e87e83a0300cba7405f9019277e806af4d981efa (cond (Nat.blt j 33) 0x10a2c4196d0618476694250dc962805ca8196813eeba7439041e5ac81ea396a742a041c2e062f01f7907dee172cca81062bc49d3d57a96addd2e9ff8ec1005f41f6a06a9c3073d42071a45f059419a906198287d184d01ced07d801ed5ac1f780658c1b29725079fd7d19ac048286c0a2a819661210ba4ea1a623612c36900f443f4186006ce41f76082e46946d003860fc060fc1b3807dd4fc41f3d0cba728045e41f6613c161072f4407bae1d32cec1077f85cc3894ee1f2d0a8107db8028b17572f17607d8c4f832e9d2010f7060e81b3307dc0fb01f38072fc28650a2bd7dc292062267d5e00f50f0feba439049a000c1c6b00607aa801c1ea500607ab00141eb300407bb800c1fa800207eac00e5081f7c0bf4c1c630ea0e316b7f307ce0283b1300a1e48e9fd1ee8183023f008cc1901ea838c081c747f2065e81f6d07cd4182606ee0006334b303a898dbd81cbb708c81ea107abc1fa06a40e30a0e41875601c418270a1dc1b2306e4320639418a822c132480259498172807ccc3e0258842015dc06ed401908481862a31b053d0186d061f450ec864804196c071f819be0edc8480549e132e8a81164003a81c7f071e4eae53218a814bb001cff45f9c286d120008e049980818889c1e7c0b806fd01f6107cf4196e071a07edff01f21061b818a607da40148dc4941f746782260fc0b7 0x1635096a96f836715f56284b87fd07e8059c1925063f04f400701310b40708018a1001f2d5bc5f21a3ec8743907b2150e4107df037214a010648018f71380041b00728c6d8707b9dafc197d00dc86404b73e77e066e003725801068dc187e06fac1d616f43670648c01b310282d06fd826bc065e8973c77c066d81d6a0019c1881d714ea12862b5a05fe5ea07c941d6b0018819820a28828e0070801db4076d81d64061dce91b89ce81978001948062f4282a0a1d81f7c161081c7d0c406ffdad46a09074f47f07d000660ee1b5004fc1f7a066dc1ab706cec1dbb001886b45063944f81f7907ec4287e0a2f018ba0849d39418e6626135181cea5f97b90a6001846b04062d418e40719c1c3f062e41ebd6b5065cc1eff140372188143406391dd05ec3f81db4079c81a2e872cb1b04d84078287a0a2e018b61aa0a4d44b01f77079e81b64401d223c1c760c286f07dd418ab06fe01c38079f99f1aec19b206389ac837219201006a01f7516b381d20341cec071d06076d01e2e0819b4061c45cc1b3423807e8c1f7f0f248075b6069c1f74341cff301e2d1a4070d41fa0071cc6985bc18b312906d8428770a2d41971061959b50a460dc96180419ea72e07a80196cba7e32b04507d96a721a045234063802c01f7f062d04b13e9de57bc06575068c1f70241cfb206885ac18af12506cf42873))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x1078f42927078941e2306ba41aa10c91fa06684b57d47d7af7a30fea858041a7a38182107be8193100f401e2506bfc1d2107ca41e21075ec1dbb0719c2923078ec1eb90a49441f8065fd5ed1ede8419bd069e767a9d6812418227ff28df4192f2c5e81ca695ca32a051ec034c0a6078801ae4075e02879073f828330a4801e3807ad8292217b73156433b43d06706af81ae2178072901ef6060801f6646a09adcee08b019b827900cb98ab69fecec162d4300028c1dfd0a1d85e1cb90e81901abf07bcc1f631fb3faa2815a762b066d001c8073e41f21077e41a77077f41af7075cc1db3070fc28fb078cc1eb10a3f47c019776b7573473779066d41a71ca7eb3b05fdc3729d6010649b72bacec1170071f01eee07f9fa9fecec185ca32a058915880082862002801ec19b4061201fe506485b1e9095b11b018bc772163066c0007d0601c1fe4681cb5653f018b21a1075a59b86eba54290403ae90c100eba770468003a9d10100207efdb541cb05018ad071881dae06d801b70067c028e41e307bd019aa077b1db1ac98ec00794c19ad084854c47f400760714991e1072b910a4e8293807fb41fa907e9c193e1a1b2e92810a1b05d819e95ac06fdc03b2d0c100eba45041d6b06bdc19a506b9d6d5d9c5c01fac1b063506bfc1ea5dc7eb4b041bba635001c41b06f028ad0a3ac187b2874f4 0x10e40699040c292c063f41b3a069802934074f01f640a5801e32071a9085dcc02cc40c17f82ed0641b8067dc8c9c841ef97bb070bdaa800e30e80690698821e40a3f41e3e07bf05c1dcc6801cfe07ae02829063ec7f41c682e2066b800e6068074e41f61074941b7907bc530a69c283c0a0b01ff8488c01cfd066ddfa92cc1d337b9146078f41eb7076f5f901ffe1f97e52f20da8528041ff3065b1d0acc2c1066ace359d12ee572dd2814bb001901def226065d4197b07fc029772ee1f3002fc18c188e0a09cd22b074d019b24ae7b406cc819f00a6881f3c06dd01eec0a4d9eb070a0c4282107fe58b58941977a94310907ed0c424122a53606988297006dd802610d81ecafb4b0419a433663b7a907898ce1166d95ca43a046d80741b2c2028211c8941d2e066b12a1eb81fed0a5f01f36073e81ee61ee7ba2e72e807fa4196206688566b954cb3b052c92c767aa1681852b31b041aa97620190a4b1e881d2a07cc81c687a3a87b31b041aa1760002d84f88a88e40582c42d42bc1d270a0f01ebf147b81bab13e08691ce84f55b4d901c01ce5472473072b5b811d000b00b30af54473f07fd47b44f41de0071b01d2607cb81cf207af87f41cea06691edd681280e8c1d20063c1e981935072b01ff77bb0da854805ecd2a5284ea2572dca8107a88ab000ab481dbd071a47b41d2307cac2925) (cond (Nat.blt j 37) 0x4524707ec86004d84d13135501a5206c0b80650718c185529cc6810dca5480488c7881c3f0669c1d6b0f1076ac282c27e060e1e0a0bb6bb21a81069b89074b0197f141fae23a0638003ae994107dfc1db9b65e32b050d01f760a09c1ae4dcfb86a040781a6a07ea01d6edaeb86a041c2107a841f7906c841afd06b94907fac2824dc8fb3b059720ca81002b5e28185a07cc81f2a062e0fc81fa61f907c8803b29941caeb75a041cae072981f68feb210905ec8197406f87197acec1dcfe86a041ffc00269d880096072f40081f3e0160a41221205d44429f80748c2f89901e2b078bc9b01df9062bc1fe5060981f7d77b077f471f8070b41c31065d41e6f223daeb75a076badda810fda548041ff924a070b1cf8abc1cfa653a71b07f69c4241009401f83f0a2ce4429f20b8266060801cfd078a41fbd7a5075f428f0078941fbf7750790a79fb6a0c64123d077cbb69cc641a73cb1b040369d98107ca41ff2072f41cbfa65cb3b041cec0dca64805cd5cd80101dc1da200807507b8c01c1cf00081ed00707fc40181ff80050a094010282c0030a0ec00828fc0039c1b41a66077e08bc6068f02073b019a42828353e80a1841e627ec003981b01ac1a65141a610a4d4296110f9c1b3b2252ec08282e066c5fc88d41f3707ce42822076b41b3f4222ef0661ba067e48d1c8def5ab0006b0e506a (cond (Nat.blt j 38) 0x442e1061edb0a7d050a1c4284307fc0f07fc81db60a0e828387f0da8eb3b04285ed801750a907216f0a40a20740a5341ff0076d190a7c8afc1879075e819e82403b2ccc1061ab69bacec10a1b41f450a0d819ba7ec073c83c02b03bc1fa4d9eca6a069cb2c6c156494da72a04016a07e0f107b07f00edb33041ba9062841b3b7bf06cfd1bd589584016d0a106a06c0ef07906907d067801d72141fe8076b0adc187107b81fdc1cec0a8a419b4061e01dba061e836a1920194da82a06192ccac153d46a005a03ac3a81f4198d0a7981de00a184acc8b49c17ac1dbc063d9f95cb0a0dca3280403298c41102865582075b019ba07a9019ae001f01fb3074fc19b2581fab06bd771bf8ec14680a0ec01640e61630e507507306007807a159f41dff2ae5e6727063c41db726b061a01d7beda653904d00dca66041b4283864a872a041e7e06ff0a981d6607e9819ad07eb81af046400389f0e107307513f06f11ef01d371ec063b41f77076cc28230a6f5f83b7298e4164a831a04283a1ec14013b65a13c07313606c0a6d08d41c68071a82820066c0325086011ea1772badec17b47200a5e81d7a077881d7807ea01fb67b37b9eba65390403299481004e04d95504dc1a81b81c651e60718c19ab075bc3d41daf0a0c0a88183c2270630c1eaf07ca41ae7070bca801f7da6cb75a041d300a0c419a3 0x400c20b32f90021a422c006885f42d02e01f8bb01db906298199a07ff41de138900edb37041ef407fa81c780719070a191fe83067b4b981d7a07efbb69cc2410600a90ab0a1e81a80081f705c1ffa181ef2076f81c724a27f60a1d400b017e0b10b30b42e806288a581ff91403facd4107f8830a0fb6a38cac1076ec283f7f507bbc1c73076ccb901d73075d48a019e8071bc1bdfcc28760a1c81981c650a722c22b005ec3f429c2c41dd307fd8207bb87076e8b94187f076c81fa6077a01827075d100a2f419e749fc8287147e1fa07db0dd801740fc0a60b01899c7101fa506dac1beb075cdf9c372a1a0106794286f0f765ca32a0401770a6171073))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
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
