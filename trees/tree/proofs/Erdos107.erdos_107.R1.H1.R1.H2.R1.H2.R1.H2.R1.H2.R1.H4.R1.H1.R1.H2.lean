import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,false),(1452,false)],[(293,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10000002bc100dcb620401802ea598100400ba964040000006f0402ea588100d00b98600402c02a6180100b00b97640402402e5d88100700b97600400b500b87600400b30b000987640400b10ae009876204012500fca5504012300eca5504012100dca550400ff00dca530400fd00cba570401c03f2154100500ec8550400c037215410110f500ca8510403c02ea144100300ec755040383bc0329d44100c00ba7550400af00d87550400ad00b87550400ab00b87530400a90a000a8755040084002981f402a1d4c100400a76510400840028419c021d9501001fc021d9441001d002a1d1c1001c802a1d141001c002a1d0c101a0098746040600261d10101900876460400ad00ca5470400ab00ca5450400a900ca54304006b008754504007000a654004006e00965440407002a1cd4101a00a8733040100261cd0100000007c10098732040000000f04021d8d81001d403294d41001cc03294cc101500875370404c021d4d4101800654360405801950d0100400a8725040000008f0402a1c8c100190032949c1001880329494100180032948c10000001fc1008752304018019509810040065424040000005f040195048101500852120404c01d4848101100752100403c015084c100d00542110402001cc8481006007321004010010c850100000027c1004321204000000cf0400002fc1 0x10b987680401380dcb9480401360dcb8480401fb1f809876480401f91f609876380401f40987438040163098643804023409654380401f11ee09876280401ec09874280401ed1ea09876180401e80987418040137098641804022809654180401e20987318040131098631804022206543180401bc098721804012b09862180402320dc52180402300da521804022e0ba521804022c0d8521804022a0b852180402280985218040226097521804022409652180401ec06542180401fd0b832180401fb09832180401f90b732180401f709732180401f508732180401f30b632180401f109632180401ef0a532180401ed08532180401eb07532180401e906532180401e709432180401e507432180401e306432180401e1054321804016b168098760804016609874080400b5098640804016209873080400b109863080401a2065430804013c098720804017e06542080400a909861080401b007521080401ae06521080401a907321080401a7043210804006a00fdcb404006800edcb404006600edcb204006400dcb9204006900dba9404006700dba9204006500dba9004006300cba90040680372e18101300da98504044032a6141004b003ea1d41004a8036a1cc1004a0036a1c4100498032a1d4100490032a1cc100488032a1c41003b003661c01003a83f802a61c81003a03f002a61c01) (cond (Nat.blt j 3) 0x403aadca53290400e0cba53290402e2ca8532904036833fa8753290402e5a8653290400b8cba4329040339a87432904012ca7643290400b1cb54329040378ca543290402b2a8543290402b30accba751904033632dda8751904033432bca87519040329a874319040327a87421904036aedca50904032ccb8750904032a321ca875090402ffca87409040362eca5409040360dca5409040076cba5409040074cba7309040071cb54309040338ca543090402f1ca87209040334fca5209040332eca5209040330dca5209040066cba5209040268ca852090402ee2e5a875209040060cba4209040326ca54209040732e8c824100af6a1cc824100c83294c824100b88ae6a1d44241002ba9d8c424100beb294c4241010cba21090401b90fedcb80401b70fdcb980401b50edcb980401ba0feba980401b80fdba980401b60edba98040087b801b31ac0dcba980401aa0edcb880401a80edcb680401a60dcb9680401ab0eba9680401a90dba9680401a00dcb86804017e0dcb7680401b30fe97680401b10fd97680401af0ed97680401ad0dc97680401ab0fb97680401a90eb97680401a70db97680402350fd87680402330ed87680402310ec876804022f0dc876804022d0eb876804022b0db87680402292260f987680402272240e987680402252220d987680402232200c987680402211fe 0x101283b6e1d641011fbb2e1d641011f11cffaa1d641011e91c7b6a1d641011e11bff2a1d641011d91b7b2a1d641011d11af72a1d641011c91a479b2ea1d64100fabb729964100fa3b6e996410118f72a1d2410129bfb29524101293b7295241008b32e61524100effb29d524100ef46db2e9d5241011810df2a1d5241010d772a1ce41011e3fb294e41011dbf7294e41011d3b7294e41007f32e614e4100ebff29d4e4100eb7b29d4e4100eac6932e9d4e41010bbf61d4e41010b3b21d4e41010ab721d4e41010a32e1d4e4101098ff76a1d4e4101090fef2a1d4e41005db2e9d0e4100fdf2a1d0e41010ebf2950e41010e3b2950e41005bb2e950e4100fe0fbea1d50e41010cbfb294a41010c3f7294a41010bbb7294a4100593f2e94a410058bb2e94a4100cd3fb214a41006c36e614a4100d8ff29d4a4100d87b29d4a4100cff729d4a4100cf44db2e9d4a4100f83b21d4a4100efb721d4a4100ef32e1d4a4100ee8ec76a1d4a4100ee0ebf2a1d4a41004ab2e9d0a4100eaf6a1d0a4100ea72a1d0a4100fb3f2950a4100fabb2950a4100fa372950a41003fb2e950a4100c832a150a4100e98df6a1d50a41003e3f2e8ca41003dbb2e8ca410059b2e60ca41003cb2e9cca4100dcfea1cca4100dc76a1cca4100dbf2a1cca4100593e9d8ca410058b29d8ca4100ebbf294ca4100eb3b294ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ec29db086c100ca2e93086c1017ba953086c100c92e8f086c1017aa94f086c1017a6e7148681016861d2886c100dd1d92886c1015f61ce886c100dc9d8e886c1011fa5ca886c100de9da95068100de1da94c68100dd9da90c681016dd5c61e948681016d65a948681016ce1a948681016c4db9da948681016bdd2948681016b60e948681016adce948681016a50e948681016921a8c868101688d89da8c86810168d92148681016850e14868100cb990dc86c100cb98dd5068100ca991d4c681015e4ca191d48681015dcca18dd48681015d50dd48681015cccb189d48681015b8c8191cc8681015ba94f102c1015b2953082c1015aa94f082c1015a294b082c10159a94f042c1013fe1ca942c100e89da90c28100e81da90428100df9da8c428100bb190dc82c100bb18c5c82c100bd985d5028100b9991d4c28100bc985d4c28100bc185d0c28100b898dd4828100bb185d4828100ba985d0828100ba185cc828100ae98dd0428100ad991cc428100ad191c8428100ad18dc84281014850d48428100aa3fb6e6241013f3fb729641008cbfb2e964101093fb721641009f3fb661641009f3b7261641009f3b6e61641009ebb2e6164101083fb71d641010affb69d641010a7fb29d6410109fb729d64101097b6e9d64100e93b6a5d6410129bfb61d64101293fb21d6410128bb721d641 0x1012ba63b6d681012b263b69681012aa63ae9681012bae63716c101986e9f716c101782a5f716c101b8ae1f716c101b81adea1f716c101292e63696c1011fa636e968101aea1f6e968101bd3297f92c101bcb297f52c101bc3297f12c101bbb297b52c101bb3297b12c101bab297712c101ab21d7712c1011c2e63552c1019fea1f552c1016965f72d281019eea1f2d2c1019e6a1f292c10119ae63152c100fcae9f152c1019cea1f152c1019ea1d6e92c10089e5aea1281019da1d770ec1010eae6354ec1019a6a1f54ec1010dae6314ec101996a1f14ec1010ea9db14ec1010c2e6310ec1018fea1f10ec10199a1d6e8ec1010aa62e94e81018e61d294ec1010b1d9294ec1018d61e950e81010a9da950e81017f5d261ce81017ed9261ce81019cb297b4ac1019c329790ac1018a6a1f70ac1018c21d770ac101896a1f54ac1019a329750ac1018aa1d728ac100df2e9f14ac1017f6a1f14ac100de2e9f10ac1017e6a1f10ac100fda9db10ac100dcae9710ac1015d2a1710ac1017ea1d710ac1018d294f10ac100daae970cac1018c29530cac1017ca1d6e8ac10179e1d294ac1017961ce94ac1017b178e1d690ac1015a619690ac1016fe1ce90ac100ed1d8e90ac1017916ee1d68cac1016e61e950a8100eb190dd4ac100ea990dccac100ea98dd50a81016ea1d7106c100cb2e930c6c1) (cond (Nat.blt j 7) 0x101d81cf54b9c852e0fd0eb8dd8dc8ce8029d48c100a8523049c18bcc2aa5f9542e58c60132b1730fdc96805884032a580196ca83a065b29ce81832a50b049989c02e5842015be2ef1ef01a8d4901983f6a1a010fda96805594428fa0cb899898ae729da810fb96180403ff3b35ee27d626b97dc5b056e47a86c53b0404fa00edca5043fb6a2010fdca88051ecfdceac3c5a91ef58f89d5883b714ca4132e5b75ad1620fdc868045f46b46a56c219314ec1edc210907b714824100c421304c5d482815e5064310807b7150a4127012c577015a3b67f22c10159bb67ea2c1015a2e7fb62810158b67fb228101592e7fb2281014f3a7f72281014f367fae281014e3a7f6e281014f2e7f6a281014d3a7f2a28100c87b7eea281014db6e7b22c1014cb727aa2c1014cae7b72281014b367b2e281014b327b6a281014b2e7b6a2810149b67b2a281014a2e7b2a28100bbd48b67aea28101492e772a281019cae765da8101c82e721da8101dd372bf96c1013d263fb5681013ca63fb1681013c263f71681013ba63fad681013b263f6d681013aa63f69681013bb263b56c1013bae63b56c101a8729fb56c101c9321fb56c101cfb72bb16c10138b663b16c101392e63b16c1019df69fb16c1019d6e9fb16c101be361fb16c101bdae1fb16c101bd1baea1fb16c1019b2e9bb16c1012c263b71681 0x14646b74b06f506e5ae20900dc525047e699314ec10ba6670bc0bd6a10be0bf32e1ea635018e9ef12b4ca5988cad9a01bd9f8fbc3fb2a60142406a7680c91a420b0aa0a16712ee072541cd9e5bbdab5aec4c0da0feda5409050014b8186e66923c43e6b14aa328fdc532907f71482411f2a96c53b05980258c42010b5018c9d854a4186966423b4a532163a3236600676766ea5a3a96dc5b06e5b716c117b0feda980419403f6a1010fda848041f97a419890676a16afca8432904612312bec543290403b1514196a543a041b3b6950a4166e016950b9a853a11e8be18d41819ee5ae14e812f562e060061a86c54b04ee8c355f1af5995580cf9aeea1b086c10a32929c026151010640984308054c54bfb150c241437520a041804e57eae9770ac187db54a043f6e9a01dbfec5a0405793b000ecba50403fb2d015704f0060c18ac8883fb2d2010feca48051a9abd8f49832d08424161987db42a0616e90a81ba5ec4b076ffb12815c3f6e9601017c1585ac15a41a0e8560fdca48041a803f729014e54613f5783f6a0a01781824007652105a90b84af4aed9983fb6e6010fdb968057f18b97f97e17c87cf2a188241ca8632905fca86439058ec18d9a402590d0196fdc5a042f83e58820162400a852107b6e94a4196ba54a052c026150e01463626ca4210907b108424196ba42a076ebb12c1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x5b998f82a1066a4b63fb168196d853a0404600737ba4fe2f65968818e26bd2b47630a20a10ee0a396b543a05bc14afb6d50a4152c0ea1f81a6066018990f41c167b74fb2f34de912bc2bc2c17fcf6a2060e01f4d52157f062fdae8ac5d80507f0ebec4310905bb49abb15082416b2317420a0406a40624ab6fe5654f70b96e83756e67f296fec5a045eb6bfb168112d0f96318042614c6016305edd97ec5b065b694e810fed9680406ac0984318055b01c41e45c802e5007543004db329d0ca4106e125ae9d2811a8013a4d9d5dc82250b10964318059bc18d0c5d42c1010a124e636277e51719bd441b66b35ae0c8899d59b401d0c8413655250f567e0f4017bc46f3426078079455a018a86a327a4e46b372920b0b46b7017b90941dc1e104e333f1159c18a76a227961ac9ca029cd5f8a96c54b04b19ad42c804274e133d0b96418051d1b9d4b99d508829d92614e810dba868046b880a201ef0032151c106000ec84504a0f55fe012e9aa4ff13a8207e0c45ef002f06a57f029c3cdc7b40178d3a0fe81b01b454b83360ae6a75ff07c1f6ffb2a8169c0a54e51b3017854e8187a67526c3f806a06b4b633266b0feca6804ccda91be96cc976d0ab0feb968042e990601106ac69c3d530b10b25f65fc0b5701eae5fb16c107659b8403f6e9410a1506bda9164bf014d0187466f262266 0x61a950e81072125b97c54b040063a56a8aa1f85dcfb290824116f36b3393fd96ba53a05ce5dfe18e90ac1013883fb2a2011f50dca86805fec372a5a0100dca8405b9da6bf0dca83804183613b0db96180436e58e0160ed6a590ca416362f8063eddf56f0e6e700dba84076ff2a2815ff6e94a4156997ba53a04b91ed5dafb21cca4172817e17f098310804fb9bd7b21d0a41101935fe42109060e95068126b01cf425d0860157397ba54a04067e5f35634a10075200043ede943fae1a01b87c42b0436f36eb0a03e4cb87329045cdbf05c8053e7a7060cee1f152c1b87ec4b0438c4c0395ccd5a8076e15ff848c36e59201675964a53b05695d913a53b76ffb22816af01db13ddda9e98732f52d2e933b28842412b237236a062e568bb28c8241415320a04fcb9643906592e8ec1195b006e20f73b17266ea864a53b055f1cf5cef2e594e41965ba3b052e03fb2e6010dca76805598e8006bc4750ed00cba80054b93891c03c0ea9cd428cd07a6ff6e30697ea0a50ac31cf5cedce43d72e190e41ca964390539002ea190106e2c25904201009641205af01dc1cc7b436e5060107b0fdb86807b14c82411fc417320a0652e1ce81564018b9ac1e5230e56f40e14650787bf07a0a10e606e0b70b86274b772a57100feca404e81bc5ead880be9a59aa4183f0a4201f457fd1e61a6384e83faa1a01) (cond (Nat.blt j 11) 0x17e73324fe12d20196db2a128101c8c1927064a818eb5685be1ec066e9edcfb88a419be1ed7e54f8739476560410d91e1191dfcf802c1400ba86005cb82dc8543fb25a0196b871a0725f952c17254484f836e0fecb6805eb2db150e810fb0b63108040064894e16d90f0c00ca860043fb21a011e246e7753b6063854f819b07ad3e41ff46c10bfe54209065b150e813661677a50f501bd818fd53b5b11bf066b5ea8f8419b13b30b74218054c8032e98c142d00ba76005c8519b2df952c11f21f952c10b6149906f00063dc18f45ab1ba7b24e51b94637a05350629930644257e6fe54329043725860196ca43a0772b952c1002c819818b1061848e81a4372a12010660677261a272e0a10642c192c06489db9d9801d5088100754320579c5807065bd9fc51120f64b116b0a45af743a21b043729d201018c8ec82ad6b001a6b96c54b056882a00063a46ae10e94ac14360e90018e70629818f41c6a4fe4fdcdf419774330a67f8774770529ca7e54b051c11f218e94ac16657b43a9482ef950c82412ec47c96ba73a07b29cca410018f4a8643290419357b75f6063b41960670218dbb29d0a417a007e5b7329105e900964308043950c5482c147f1260723bf013c15d05d83fb2e2015f2e1d0a416fb01cd018b9061e001d90841064fdfb4700a7543040295090100754260419694216da73e56d 0x1065e16b08e9389fec1a2806094029948c1060d8182c381872061d01a3579d8c192806484512fcb97439042590860113a0fb864a52b050a86943a5fd4fd06149bc41e0225001973065c169dcfc8d8182e5612350688c18204bd060a0a061b818706818bc4c0372a4812231bf1468c39c7dbaec5b057dcfc448dfcbfb148241135417520a040065b88c12e1fc528018210608d1f84a4187feda530907b6e94e414fa0dba768057840065a81967763762061941867447d9cd803b728c16e15fd5b757b5632ed2b700feca5048a88ac18393ac655c92c81823fec532905fa09fdfa8f47b1224373aa1a8176b0dc641805932a0e8164ca73a051edfa8feee1f14ec17a3100372e4017601f216612612b22a401824db8e53b040060a0dd6e5f14ec10608ddcc89d4b84a03fb6da01200372d801b64c53b040064e819377337321e67260fa069063edac97b96a15c14d0aa07f07f51b0182b0602d291fd4184681ef5d84032d4cc1241836060d018320f4864b53b04df1cf5ee51b0473716752a36e3a651ff419793f0b6ca74a048802d9042011200019354691f747fb9ca86a044e5e843c83e54f03fcfb1fec3fb2df94ec1fe5320904072a064c418f256f5e51f306785ef8fd48c159d746361ce14ac032e9cc13f61deec4ddb11cbc3b84d58743a52b042dd0c60100192a064b47bcfcc2d90c6011ef)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x418651701ae001e9824ae02a818fc063881accac9d19ccc9478840609018e0138061985f81a323cdb41a818be068885f25b69d28166609c6fc7450019e10785872b6062f82a01a59c4c8c780824a2cca41a05e81a20272dbeca8a04182113500a7527041a7d0628018b463d7e411096dba5a051c1940029cc8414f9575063b80073440372a0812b0062e028818d9acbf46ea59368ec100eda350659370ec100edc3104bfc9a018b6063c1e8c9c519d98c1b4b240370c9414bc2b016d4a8538001838068dffb150e4106e00ec5250403b14d41067ac18a7fec21090589d8bcfc5ed929e1ae9528126a460066fec3209052d54cc59bfb0c424117353047c96dba4a0405e0063062a41cc192567a62e5ae4f606284182f6e82611701e814b8803fb6d01086e8798fe46eccccf8c1940060959e08e81869b9dca6a047d47a005bc062959d93c8182b23d1b9418a8187d00a532105b8c18a262d060a01a29062801b818ee2381f4edba329049816c8036a18810fed86804a13d16916a585adce9500a52030652e14e8194ba53a04183c327db8ec5b04cbbb6e882417610fed94805efe5361ce81167873ba2b0405fd061c1add9a53941886a8036e58813e81aa1793b2320500065e419765ad40187606076523b23c060b938c18347fc09de06a17a4f9c186c6b31341aa0ee3b12704ccdc922a001977 0x1fec420904193f003d9fec18e46e300edba5058e80372a181061a98bcd8c186206046b73bfec4329048d818f52ec0087424065ee90e8142e3f290c4241773062d00068a01a210ef069dc3892d8029d4dc169fbd3fc37796f506ae4193a5734ed062d01dc9c0c95c255d4b9c187c2d0acc2e4771063a2152e8ac12e23763ac38894d00f062a1fc418ba6b9605e86064e819384e16ef4b9edba429041829441d5ce88428176d064a8192e87ba43a050e88428100a0628d37ec062d5ad05d4584bf839dac0d887fc19f90702fa5403b10941853ba2b052c8af81aae56a56c062ac99c187387ba42a04acc7b61ee9528196dca4a05d94ae25b550e81062ef553b0ac1854dc2b04da0ad00067dc19b00be062b1a9df8daad9281aa256106ab4015085016e40054321045a96733060d94f5afd2a41864edba219041d8900a721306192886c100a72030402619101063d418675765ae26a06084ba53a0539c0067b82d419270639c2941d9067e06333633027f0713c036e5081060b8353f53745ac5285edd3ac28ca9c1a36ebb0ac106c42c714d139000b207367b0600a233327c30182c32d1ea16006aa418ac0639818e806a9c186e1a6241dc6c21928cac1004310205ec42062f98fd0a4191e9c1fc680186e4ef31b9401a37267287aa7220075312042594c60124186d061864ba3b061d2e8ec17e9) (cond (Nat.blt j 15) 0x109fb8d06cb819290019301620619dcbc1b9a9c1bc18b867d3b1062c02b947b9587e81964101ab43c18bc27e063c1cac7c0ef403fb65012790628c4847ac1969081dd4d07b179819230019680ba54380402950c014a30975438055801832117896f1d814aa5d7b0ac10097525055a018790a10e4578198d0197d021ee94e81063e418fb2bb86ba53a049a018761b80018f7062c41aa90a325eb89cc18e5060f1c9018d9f019018ad13773e7644f40668d6f1f063e61ae90e8107300db86205b0eb76c060a8532a2653fc3f42b7389b400a019eac9c018e2134060e5c841819e418418aa66f3a306289bf42b897bf73b6b377b06bfc19a0064a818fa7f94f1703065f14dda7902bfd87ec4b04d269064ecc26b01da7fb150a410b85438043a80005432304193e06af8006ad44b41832063edbe996726818a366837c061edbd81e4193b4f412054b0629c29c03b6e1410e67337a13f3063fa5ee14e810b85318041976064816bd4a4021d4801064ac182a2ab3607ee7705b096d873a0418b62607bf23e0d9720804365d020197ba42a065ee1528129cec0062bc48c18f1064c53a8b3fb694ca4100765310419018bd6ea06099bb81b530653108041cc1af30638018e62c6b8dec5e88e180d106390981e8e5b695281001a6e7402950d0123d0054313040063d61f150a812f0069a003cbc802950841 (cond (Nat.blt j 16) 0x56a0b9819b701bec1ae71ae777129263064a01a2c3342f80edba88043e41fc19d4b8182000ba5250418790cbbc19fc066b98dcb00a74240500659cced3b04d10985e818f12e31c006c983d9fc5fad0945e418f02e2060a426a52266631370609400f506c95fa85e04226062b818ac5e20973108065cf70ac10cee8006094b997a44cc1821001a7906090025d8d8197dba3a04dc96c84c1981ff888179806ef0ee074061bc014c80c11a176a0054325041b6d2ea7f32e3067c019a267123f067a85129331543c21b04fea1a90c68106391fe65f6e928102e97b0ac1da5ec2b04fe65f694e81062fc06e506becb8836ea1201062cd7887a57815a07b0598021d0c4106780197e96a743a059992db150c8241001aac0649c18f735ac819f7063a42fc1945cdb91aa0d984f3b6e9424136d00fec55045901b3a570064dd5b81848064c55885a61f150e81007632104032e6141062b06c81976062985ff6eb952c196ba43a056d50ca942c1066d58f0006a8cd957bc192c06ccc19305bb86ba73a0418a7b87c52b048bc4c818f637e5ef37f0018eb6a600db985041a780b261ef459819340dba5480428c1b200a86418f306484d0ef0649418a37685645ec2a537c33937b125cb85209044b89f019384230058c1868064c5cc01bdaa01c018b967e3b2062c42bd57ba5c7ec196518506ad50062f4b 0x17251b907f0a01ba181b321fb065f96ffb6e952410a82ff5ec065a48aa10a942c106eef6e3952c10b842180400ba743804ca19c4ca8072e1e9063b8faa5b6a0e8117b729ca414aa1b1a83c52b055f519c8f469807321311e50698ccbcdacd28bf461b4061b1f881bb066a066ac19a706de55f0362e23a06e068bc19ed06895ac818a41af96da73a0529c0730106c9f8082fb12f0b5278064f572c186607d060d81a613690dba838047895062bc1b6006688fe09f0500a831304072d14be04b02c89d4193a5080618c1e81833068f8d987818ac183f6d5062b48f426bb23c67916d060ec067c62a063897e8d8432f65ee066168001a2a66336096dba3a04bd17b01905980729065a06f09c41936404a04060fc1d9af50ec943100a763505899ef9e90e0610689d0d8197b164069ae9cf086c101c9818eb1c036ea0810e5064b89b41932068d019261240aa1b81cbc10dc56237a1433069a018637bf5e152b57706e8c1a24066b85846ac197eb87ec2b04bb51d8187c063ec2c4eb0ff1fb819b10bdfc42109042cbaebf12c10018e67214332fe00dcba1043fc2946cc688aadec11e1b918e06990b819753be01bfc1964068c0ce0bf03f82906c84b818250750dba4380421a0060e1eb9cb81b7c636065cc8ddf9819f95b4066e4ba019770c1b650bb56c017ed4cd5c5f9419f80ba0628f697b12c1))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x146c2205efb97c52b052c0c65c82817650db931806e729ce81001b6a06d9ddf88c45f448d0b41a253d33694f02245a0776064d9ce0197906fe02ea0860142b06fe419f662f3f573952700edb91048b01aeb2c93af5e84b04ac06381e998b01bfc0ff56e09842180402a10841feca4290445fd067b030ba8438048e9a988e4027b7419b833a5f9001b6242406fc819ef36c068ac4e25f290e8106db19ec9e8d88006d801b3d2271730f9423067ec524cfd3987e92c10881bf0067b4192c43d0679d7e15e0da92a04d9df81b6b5a8279ed5432904a8d4ecd80006cf9081aa8afc8f19d2db6a0e81001b3c06ce419283ff067ddca8ff9a99f3e812f4300feda68050c0ea0fb128c0372988152000dca9004de0df8dd41ae1001b383fa6a4067d5d91cd8036a5881665081b7c066f8b4342b83a066d5c006cccfe419f11690ef3e2064881b775ee0819352af4204f46ee37c56e56c47e067ec18ae3ff001b32066c01b351683f706f9419e25ed33f12b06d809b801d0c8c1067f4025d0d010ac0688818ff3f6067b9c8419e806b925ae10e8114f8c7cae5f712c1b96c43b07b710ca410111611f51c6f95d828c2948e4196f24006cb41b2a761739063e4fc019e86fb00dc96204fb81bbc066e41ba7678066d44fd7c819e13c7cc19b300873260598ca067e8fbcdd099ee76a1a8100ba86204ee8192e 0x418e1061c418b1069801a6c47443443d13e322009a44e41b6b1d1060c86d5398f52a061c018b00628001d48081068f0fe81ab4068f8eac1a6843d06ab8021509813bd176066d419b106ead2d9290fc03fb6de013a0b7d843a0439f613b0ac11ed0019682c18301af2630688ca4e406bd418ee77e070b92c81a291f2620101bb906ed418e61f33b7085b41aab061e84cd0e1490006dec1a2224988196728182f4e306bd1df52c48fc18696e71f10c1bb81f23b6211e09e4706bc86b8029d51c137e067bc1bb3068dcfb04bcedd1f819ab001a201c980196520182d4e106bc9ded2bc8f46b0186763f6e506ab01bbe07c2e40c192d3f64764734772fa277a83c21b05b99c067b54f96891dc006dd819fe148f8196318182b4bf06bc1de52b48ec7b46a8186563d6e16e3068d002e995410ff3b21ed3b10d1cd1d09d1b92db61ce81067a95fcf98ec948c19a647900306fd88ec192a225068bd3f0023a08182306fd41d869819a842442d0f8062f42ec3d0be81c27066d0be46d018670618419e86396e1471470064a48901a2c1f4001b7206dbc1d4193e4344350689daf81a2d7605db0d96318043231065c1089d06a96b873a04394006dbc1b6c2361a2128432068a9460db93d48a50c41bff067f18d41a240721819a44202320680e5068e18cdbb589c1c23126067d8af5a9cbd589419e46bd46d) (cond (Nat.blt j 20) 0x4c68d06ab0e063a418e74a75a75613c0062e1cd01ae706b94e8818703af069aced000627fd062ddccc1a6c061ac1abe6211d89c8063dc1ab206a98183106ca8f4bab97d53b050bb714c82414ae5fb56c10c1ae306b851ec186c0eba868041a6624ebd080ea8df40757f0186606ae418b206a8418f200c5323058840310c9c1212cd0a01934071d01a6f06aac1af5060a8fb02bc6e02c17b02c92441a6d62a97b543a041aa2c43d21b0418be062f3fb48424147bb54ed2b055e94d3aff72a810018aa6a230f88006ee02579301a7647e013062a1c901b6b3e9067ac19ed060f01aaf063d8192c071b01a6700c5325041aec06ccbfb714a4100dc533053c7fb54ca4100dc875054dd4cd2f4f949bc1ab206e98efc2883b1d0e011aa00dc745056f771084241dc54329041a7246d062bc0241a77060c81aa5063b1dd01b630edb76806df614e81061f1be01b3f3bd067841920071801a3b06b841b2757456c4ee069a4efbfb694a41fed8529041aa906794ed868a1f695281063d519c18a9069b05e02f61f690a81edafc4b0400688c197426f1bb16134506c8418fa0639178018b65e67aa070e91fcec84845f41a35185f81a75066f419bb066e56c95992f874ac0985428049af617b12c1b6d853a040249ad3060d01970060e029c6dc4f418e24ec43543e1e513f067944cc02120a61b613c 0x1065d819381ab06bf53885ba976d0a81edbfc4b0400b20649de8c1abc06db0182553b4f5a86fc4b04193616a06be400b0065fc506ffbb6ff16c153697db54a041a62002b419a6073981ae1065890f88a98f81afd1211220655fa06c069a41a2a201a611c197efc5432904eea5f695281edafc5b043b6a1a017604a84adfedc2190400a7064f01af7062c01b23065a819803b6e501068ea5f614e81068899abfb710e41069807a0197d072f41ab866306906a063e41b3e06e901ab667306bba5dc4b04ea4b5e216d5370ac11d48d0c7082c1720075310804007f06cd41ae71f300c4203044dc0290c941fedc209065f690e81a53dc2b041e56ec0079067d818a206bd4193c063b9dc01aaf065c81cb206ab41abd06ccc1b7906aec2614c2013fb4bb07477b063f6e17712c1068dffb70424106af87a8ba53dc1b044b8b073301d14aa5fb69681068900069d41ba406f9418e8764069f5da81aa94aa06ae4196c072b01aa706adc1b2d06dcc1b3796edc5a065fb716815aeb8edc5a0419ed0e961080419ff068d5c92e5b086c14ff5b9fdc2109043b6e1a01521470264064f52bc18f106ad07804961ae90a81dbafc4b040069201a2506cdc187206b958a0e62e3c18fe06ae58062f81b23060e19436281b2d067803b72a60100edca4043b6e5a010eda9680436b244fc81a776343003715141)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1501abd873dc2b0460a157d06e981b247fb77b1d05d4c2817ea7f846753d003e9b06e80192f06df01b7e7f306c910f01cee30183906ec9ef40328c8c1254ba5dc3b045066ccf06ae21d370ec106e841aff00754020519d1890d94e2e8f70ac17f207a003d0192906dc1aae5d770ec106acc25d50601250c0192143e53401fa81afb0c183006ea41b75490cc1d3606ce41a68110c019b0065c90f61a95068142e001b73410c41ce3073941d34068e01b6b101a660edca88050b7728c82413202ab003b0d060e7fb714e41101aabedfca8a0418e3fca3209050bdeb800e8060d418e506cc018e767ffedc30907fb70ca41a32c30b05ea9ea0a8d0ac1b7d0fd861804bde1b71528146f542c30b069d30cac17fe00380cd0ef01a37060b40061e82fd09c1934063a0187467e065d1ec01b3b06ba41f81dd8b0606d8c1b6106cfd3ed0a018ec4775c1ae7281e9a07462a96b874a050a90ad0bc3b6506010689bf14c824194da53a052001e4206dc83101d40066c81cf206bb4196e46a23666a078069d41b29063881b3506299fe1fa81a221b43bf6a8067900070065b41b28063841b34065ec1dc1a741fc67707d67d07e06dc02301a2f0660018720b7066c01cf006bac196c46823466066806c9c4ac4b018e006ccd9d81f19f01f4192c06bec1b71061b3b6ff2ac146e76d1da945069aa5f6e9681 0x1164441be80a6401cae0d3e83ae59201060f019f67a262a13e001ce607288588f0a406f98e062bc1c260fd06b981cac06f91cb41bba00a8533041c370098642051e53dd288032a58810eca9680419a100ca862041ca3060903b721a01104b99858fc03ae59013bb0eb641804dece9c013906d841d216f46f2c87d53b042c01ba4b6c874a044cbfb6942413a87755a64a7001c2b62443246d46e004d01bb8076073f81d4606fe018a109c851d91e81b3e060b419e350dc41fc0133141bf700fedc5041d01d280648c1a17ecbe81b6a06b981afa074dd10c1bae064bc19376f936f7f75819bb06dedfcb8a05ba01af1004c019eb067c419da8c1af0001d7406ddc1bb306fbc1c41cf906ab0406fdd7f98836e590e41621066bd5873ca2b041a741055a26fa7ba7b2067b11ad1e4006aa41d7106dd01bb006fb01b81cf60edb948042981abf49da81a72074c8406a89e46a066b3729cca41dca2109055f9bd9ed9eb819e8467475001caf12806a3dd9c1d3106906ea01bac06fa01cf2061d43e0700a753304cb9bd11a54ac036e94c146c06ec81b300ab5a71211bb061a5fd43b69da01531c20b069f714e81004881909761074a41cec14674186f069a41ba806f88b101b7e3dae41ae267f29cca41fca210905199e9400ff73e074981ce900a7323040328c841601ba3064c81b7f06ef5f0678819b8) (cond (Nat.blt j 24) 0x1603b81deb071a81bfc06fe94f48801be0329221074f897f777b0779c68dce52847b41b660084321059d99b01a3811e886985d19c9cc36a10ca41543d21b054c40074b06a14075c17c8186546806fa92c2df210e8152f6ac472c84d52b07fb548241006901bf4071889073b81b2a403981d6c06897fb69524172206fac5e4bb97c43b05d941b3c06fb99b59a6a0f50ac16fcfed421904017f072cc4063b01c631340739c1b2b2f6e1cca41101dbd070f14bc606ec8bed2cee1f712c117417376c06f9419fe005f07072c01b28072e01b2a202f81c7266b47947647c137060c419b366536406cc01b64073fae1f10ec12b14aefedb759040310c941076e01c3706fa54a87b436dd0e0106eb09b8bd47b4032dd1414ac0e8766067e81bbf5a42300e40e5005d822b60b8068d41a310676650e1131005d42dc1bf9062072a41b2148e06dfc3401cbf664471130fa8643904e06cf0197906fc01a2f0650bf00263e63a068c0197a06fbc0072c85c81d66072981afe06be14d03ae5860100ecb93055e802618481065803b2a1a0100eca840403b2a081060bc1b2e00eda86041cc1b2b081f98e8298499c88b941be7700064f41a2906f98196f065b41b30ebfdc8a040168155071f01af4070a02a81861067ede9c19f947b070f01d6f06cc3b6fea2c1122636072c5ffeda539058b44884964a21b040 0x41df71be380372a00106007494b8d3cc7a01a7000eda8405eec1bacfd873290440e824aec01d0c44187dc54a041bf1007a01df1586e0196312a6c4a41d0ca01aad3018b7072804941bf20064102044961b71d281741c20b0550f082c106fb018fb06abc0125584901bd9a019264ab071bc01e2124402c419f96ab06dd81deb1b25448c1cfa06e322072801c32236060c65f714e8123697dc54a045fedc429065f710e8111eb53b04bcae41a7f06cec18fd5e2071d858d8fe1a94c6810ba2ad66200f073d01a0bf1fc5fad38801bb0fd242a819f26a406dbc1928070ac19c8bc8c25f7292817612fa069fc6077e41bee071e0192b06df8d073c81884dc5071c01c2232e13d5e727313e13f00b43250403f2914113e97db43a059c06d84941b6716406cd04f84d52f401b6241cee070981881aa717d06fa0bd81a7b0097534041c730f70c29019ec67e06da41a38068c92ec4859b84801b6597edb5a044cc4e58d44d01833135001dba181ceb7c3d41b2a0e6073ec1aec081c710708c89d22286d2a05c06a86a5e881bfb068d007f70de841d70068cf729082410719c0703075e829d8941a7d073a32e5cca41073dc6991b51e54f418f847a0a7276060d801ae0f04c1cf8063ec1c74401b740c1a617ed0679c6a59d55c16e019819e5dc87329041841b6f006b11063e41cf4073d81ce806ce81b32))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41ba506fbbb73d52c1fedc50905b432c50b04022a07d0b616c077d01e310780f9065ec1977069841bee79bcc1bbe0696872f1062c5d1a312f06fa9f161feda219044a44a95bc1ce50738c1af6078e401d50841975da2b05ab01aae06a925d370ac1338065bc25d0c2014ef06c8199c5a01a625380f50089018c021cc94106da81868071065d01be7078b07cc594637744306a981aa00ba5318044e41be22849c3fc69c02213c18058c1bc3c01a386ea06ed4197254196e0740ad077adfc031a612606f8561381fc075944841b36345dd59d3b3f14c4241241aed06bad6b998858c1a3d4660f0007fdfb8d781b660032100045801b03b41a356e706ec81e271ee065ac1e250710aa077a0031480c100ca20306887082c14e6183e003150d4187dc53a05a06ee425d0c60112f06b8c3e01c204b353e741a20b04187c56363913a068d10f439c01f6544e01901967281de0062943694c601387c17a83c7f69cca41007cc184196406edd215513506613407f33306ae01aae06ad01b6212a063881bb306ff43e21f710e814ba177172070916801ae3634001d331f17c196206ed500d31330e0068a1ae81ba506413207d33106ad8af0ae5417616a081ab2063c01870064905c81c7d1714b90708d8b81ae2633007c1e065841bb43e1cf10ac11310be06899ae01ba32b7174172072945a21cf086c1 0x5a981eb0072b4e6a73321e7009e1fe4ea81e38062075f0790406bb41a2d1e3081afd06eedaedef5edc8cc7009dd8481b7007ac01cab062881d7b7f83a91e3068b07881aec074c5f9019f200dc870041df4074b01cbe0639cfa87e4cbc1cec2741fb27573d070c1bb88c55b99cc7f47f9edc07f63a7081ea51c1d31009d0c4019e1763075e0e987801af106eddcb46fc1c2422f0e10c18711f91ed065cc1971063bd5b0c5d502810658198c050e272072b97f01c6e06594356a6625f06f6874dc2b0419721f600727006efc18ef6601e95e91ef001bee26f1819bc73e7f0078bc032d51c1078b01cb600754240418be6b167a07a901ce3072861f710a8126a67a325421c10b042d06e49a87d9c908981bfb5631f81f7006310ac01cb0075302040181cb3008073880201c73007072d80181cf1005078b80101e2f003078e00081e39001de5077888f81e2f1a00ea37e0b1075d85fd56a76a8071e8187d063d41e75072881ca0071f17bc1cf6071c819b13bb065f41bf22c182d077f81b69065bc021d5041cb97549065d7712c1fed8549041bb1fedc409043b618601fedc549054cb102c186dc53a040076ec19ef076e08d0b061cc1ca467e071d819a706fa19f419251760a7175063ac021904010ba8418042f81cea065c6a10c824197d843a04a90a941d6832bf543209041c1493b63d52c1) (cond (Nat.blt j 28) 0x1075b41ce70dcdc1c22518f41caf0879818be06cb8aa58c41cfb06fd8006907406e078d81c214d8f01cae06eec1beb0606fc076073d01a79001c0ac41ee80739419a2066901d6b301c28070cc1c355b96a15362861e4b6ca83a041b31065b41d66073e018b1fed420904a97f5084241060a44d97801825779326071d19c3aff2a281001b8ab0197d141b7d636072a01cbe065fd9f01ee3073801d66181e6c1c03715041070881a6c062d8a841cf306cbbfb550a41fdc5429041b2e6ec7ec7ae27466b7a6321622271273272001ac1eeb074b119c187d5f40018c1a01bfe075ac1df9077bdfd1f91da06e89841ce9071841afc1ff06f9018b8073ac197a065e1cac19e26ff072c59dc989b8da908d41d2b001dfa06206706ff41d6a079999801e6400dc84504037291410edc42804981d906d88f5fc1f801c3d06be07ec1ce50739c1976065d01be06fb072b5c9c19be23e6bf6736a02310749c02a2068a41e62067f41b0d072e81ea714200a841918241b7200a5435041bb1074901bef063fc010c4001061d07e17ac187c065c0027e5819eb066fedc419042fc1978063c003290841062bc1eb5065bc1cb0072b01e7e0629c18a5075c9dad5e15e55d41cf20c18ab3b3574070a08dd6b803b6e1c1071840581939064bd4fd5e8006fe01a34279078e4c7fa081afc1f707aa41ce134cec1d35 0x10c186c777061903ae5ce0107581f95cf8be402fd55200dc54304bcc1d01cdbd9cfc182107291af8b9c04c1e2c5e06f50618b7150c24100be42f01aa0077d403721cc10eda7380403b72101edfecaa042fd0cc6079ac03b6e1810c182b32c00bccb23e264071f5bb402f240ab4036e14c1060d8bb41d3300bc08079b01d2c3fa00ba73204ba88e83b6dce01b7da54a040101e7000a8543040081e715bb00ba41ea9582cd3066f019ba481a7e201b6c06db826b9062101bba72c060e8182e2342a4001e6f0a41c1c2b441de62f615998029d0d4106d881ce3002a4288b98506da41e623c1b6b069ec1de44019b74c19512fe5ab00db8730729cc424100edb8405c22e06ed01834726001e66078d8294b88c07be41cf62c1bf5063b41a7706abc19b9074981d7c3c184d77d07a882b0182f0f7068cc1ca667c00a8547041d77074a50d41932ca8420904de41d3600fc84507b63f12c12bdba5fc4b05091d9036588601071c25f610a812270b9720804894036e90c17312746ff001ecae01cc1d02066ac1ce807bbc1cec075c81e781428818255c30ed136073c869c1a7b06895e9c7bc1b7306fb4183106cd5cf01d206a83710639cfbd6c01c642735ea4a007280007a2b71160ed8738041e7406cac18f71edfca4209041b32075ac0079c8206ca418f51e712406cd41d6a001a81d41bce070a81eea)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x4182563222562a06db5ffc1cea082849b45ac1bf133154ab0db98b998d8901b73226003c41b4cd43c02068982b81c242019f407cf8c9419a27ba068a81d3116d33273a2aa4252a72ae072c8bc0af1ce58b400f03340f21c19f307cec1f3d06ea462673240c1cf4064c4ae69cf082c16795ee0c0079c83b83b43d4cc85067c4406e9ca26906fb5136a62a06e8c1b6f222001a4cc43a41922064b8ad8aa81a3000ca2130418fd7b54205ea168074b0032f0f206e881f3a079e41a7c06da0ca81df5072c5fd81ba0073d4d9dbc5ce479c1b7006df81cf100cb81eb5143729ce010eca73805dec1e76069e41cb0b6ca73a056c019fe77406df81b623267f05ab001e6a0e407ac41883a01ae54ab0098632040218c9c1078a89101e392695ed72286a542a041b7207d8819f8074c42821929cec17ab067ec8420062d41b7d27b318cc1e6a3e85000e3325741cab101e6d06db81f3c067d81d3907e065c0197207d81ea819fa07484707ae729f552c1dca7429041e98c0182a1b67ee5f7072f4a5f8003842f1a078d81cae62a6217f15fe5fc1ee066fe0e950a812bc5f506ce01da57a607cf13a41ce906dc819f6073f57bd8d98b89c800be60380c801bf906dd41ab906adc1ab507ce41d64067c41d3407907c80196b065b41f3b7a5067d41cfc00743020418b006de98b16acd071f07072fcbf052ba 0x1b96c53b04007bc8db877b8076c01daa0c18b332966efedba59041a22073dc007ab01ef312807bc049048cdb01b2730014c4041072d81fa4075fc197206c9047b5076b5ed1fbc18c037148c1dc5310905cdc795f88186e32c72b334003fc490280da08072dc1f7110506ef41afd7ec0728c1ca54720eba548041da92b263f322062d818ac00da52305cd0788cc4186b728004845071f977e9003ec49c480d901f6b101cb32770cdf18f01ba1071fdfa01baf06ed58a48d1cc6882c10748c5a019602e8003f8d881e89d48c41b79060c41e762fd073b94a81d2a06ecdf981c77071f4ab51b0007a844803f43f8d844901e5966950706880c07df0e077ec1a34068c97982e819ae7e677e068d81d3d181eab07aa41afa06ab81b7a33c073941ce3072e2db21ce810cae01827634073e8cdd8d57f99d59b5c881d26dc87429047dc033e07606edea0f486c166a326064d07c01828631073dccd18c80079f03ec3fc3e03e4cf01d09068b42d419a97e1068c41d38068bd784f1c1f77067ec02a1cc016634c506bc0dac18ec06ed99a179c1a41cb80c1cfb3383360818a83327dcd41e6c001c8ce8ac8182162e073d0cc59a02d1cf8acc00fc33907106b801981e3336cb8edb6a045b41e7633333106c001e770f30f40f206f0fa337101a280b006691ef01a2c074cca73a542a041f71067d4e269523) (cond (Nat.blt j 32) 0x41dab06bc01a3200d07cd4eb85a85943981fb737e57700ca723049f01b2c061d83b658e0106c9c183006fc4b8c1d6c066a4cc4031c80c1731c20b04a9c1ab9076e99fa1b71ce816741b00ed8648065b7152810a273500510588e982f826a72e7075881ce5069e41a77076d9dd81db06690e30a106a9c1cbb07384cacaf41f226b4075990a9acc3804d81da200207f800082ec19f5002077e403a26c1dbe2c206bb566a2074b01a37002e04e42e41f2507ca0590e844f41b3c69fa81a7229cdc197607894c7eb0778c1841825069d01a60076ed7073b01fba076d419ec07ef04bccf0187006bb81d251c1eb7181dc3b6d8e010eb63180499418a4fed5409047e81921065f4efcbd89a4f8cf8adb6a1281069997e4013407c8c4e0df07079c8223f7157e50608120739c1fb5076c01f7e1018a31f8004cc1f2213707bfcdec1ae8073fc451f941dbd6df91ffc1a3a441ce607ed01daf07df658e94ac1068bc1dee22a070061ff29f54ac11f5004c01efc13b073e04d0de04bd17e2076e81aeb068dd8381ce307ec41dac07de81ea93b063d068b4600cba7504197c1841c8073d018be3673c1cee24012e07be81cf613213937612d3df801db806ba41a3558c073841faf076a81e74065f4032e9dc1cb7310904707a94eb18e41a2900b8723043b65860196db73a07fb6dca41073b418b7360201ce7 (cond (Nat.blt j 33) 0x403fd3ed001e81837001e41cb200fe8dfc0076fc54209040074dc542090401b1132006ac2b001aa0758801b513d001c0198006f6f1001b9098006d060e400696fa001adef0006e99cd8007788025d9041001dea7ff001980258c5010068401d0c481003ec184188698f8c5f83e090dca41c7a07aec186c60bd81a7c07fb0ecc1fea066d19f81ab6069b01d3007fb82cc4b8be8efc1c7e2e496d854a0419af06cadab003e117c0f90600db88707ca41b2e072801ea5074e03b6e4601060d41a61069e419b1066b41fe5073e41e643b767e6aa76e06ca5aacae1ec01a69001f6678507a9c18ae081828069e01ab2060d0182a005e4ef83cdd071f41f2607ca01ea607f941cf73b90c1fe9070c41c210629418210eb9638041832066a81e613b467b6a776b06c99aa0ad5eb41a66005e1b06abc18607ac019177682062a81c2406ab81deb06099eacbf0183f67e073d006581766bb2fb081c2306ab41dea7aa67d060f81cf301807d8176ba2fa2ec5020c182267c06bc81e69005d05d85d573b80f50a62b87a833d2ef06aac19b5075e00541f3e176583bcedcba81fe03a75a02c1fbe481b326b66b82f8071c0a6bf7a76e206aa81c2206ff17d0bb8c881d772ad066d252e9ce8133b32f094310804031c84c10a5069fe18e886c1076c41e630ed8638040190c0811ec2ef743c20b05507082c1 0x100211034183d0040630edca680400d607f002481d400819bd0023cf9c0081bc00ca2e5369ce8100207bac009a06adc06cd741eed08281fdc1f5fe01ce40799403ce69c308067f418c183f09fdc1e640738c19f9068072070066d4188f8000a37ef06507ff40091060a40141ec01833a8007581bc020b0640095419802940699c02840096410040241c80201d801c1b40181b40141e69005079f80141e6b00606c9c0141b2800406d0040a1b00181beb005072980101d29003074c80081f2c001cc1bde06d77312136006b9930a0d01f2515d06b0626cc067e88c81eb15027bb4f6241831001a81841b0cfc1c9dc81ae50a0d5025b9dbdf150c4241a743109041d3f078983262640429062c8042833f0109cdf8013e576004f41867004f019f50079819f6006f838001bd77f010801b7d00ffffb659641))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1452 : CC8.value h 1452 = h 5 10 12 := CC8.value_turn h 5 10 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293, v1452]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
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
