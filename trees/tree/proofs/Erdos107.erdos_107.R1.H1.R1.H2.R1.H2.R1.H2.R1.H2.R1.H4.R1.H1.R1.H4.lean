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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,false),(1452,false)],[(293,false)],[(602,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400a500c87600400a300b87640400a100b876204007f00b876004007d100261d901001ec000007c1009876204006500fa85504006300ea85504006100da8550407c036a144101d00ca85504006100fa7550407c03a9d54101d00da7550406c0329d54101900ba7550405c02a5d5c1001ac03a1d4c1001a40361d5410019c0321d541001940321d4c10018c0321d4410018402e1d54101f00b875104074800a8755040082a4010b00306d0020a4017000008f0402a1d4c100900c86550401c02e1954100600a765104010025d94410021402c000003c1008765404020021d944101000dcb4204010021d51410000001fc10087543040180319500100400b6544040000005f04025951010000002bc100dcb320400a200da5230400a000ca52504007e00ca52304007c00ca52104007a00a752704007800a542104006300da32504006100ca3250407c02e8c941001ac0314c941001a402d4c9410019c0254c941001940214c9410018c01d4c941001840150c80100f00da51304034029d45c100b00a6517040240295050100700a541104024032884c101b00c521304065600a52150400c900228055200a52130404c01508481011005421004048028c848101000a321004038018c848100c24014c848100a004321204000000df04029480c100000033c10052103040000009f0400c84081 (cond (Nat.blt j 2) 0x1006f4590261d9201007b8372d5201007a4365952010079c2e595201007a03f72ce01007983b72ce0100790372e4e0100788372e0e0100780372dce01006f8372d8e01003802ea58e010069c4b8261d8e01006e0372d4e01006d8372d0e01004a0261d0e010048c26190e01006b425950e01005ec488261d8a01006b0372d4a01003f8261d0a010069431950a010068c2d950a010068425950a01005bc3d8261d860100680372d4601003c8261d0601003b426190601003b8261cc601003a42618c601003a8261c86010039426188601007ec2e4c8601007e4260c8601007dc2dcc8601007d425cc8601007cc21cc8601007c42d8c8601007bc258c8601007b4218c8601007ac2d0c8601007a4250c86010079c190c8601002b42618c201004dc19508201002a426184201004cc19504201006f42cc84201006ec24c84201006e41cc84201006dc18c84201006d410c84201004a803f72d01004a003b72d010049803b72c01004900372e501004880372e48100400dba90040000006f04032ea401003ec0372e101003e40372dd81002e003ea1d41002d803aa1d41002d0032a1d41002c8032a1cc1002c0032a1c41001842b802a61c8100207501e0ab00a98700400e800dcb620405c0366180101500b9860040540365d90101300b97640404402e5d801002a40361d8810029c0321d881 0x13a72bbda852190403a52b9ca852190403a3231a9852190401458801d94c4100416c007652104008ccc037c2ec2b7a8752190400a3cba42190402b3a874219040226a9542190402a8a85421904007bfecba09040079fcba409040077ecba4090402bc2a7a875409040073fcba209040129a76320904027aca851090402b427fa875109040276a85410904032cfea210904032afda2109040328eda2109040326fca2109040324eca2109040322dca2109040320772e884241003fedd88424100cc3f148424100cbbb148424100cb32d48424100ca8c9fe948424100ca0c97a948424100c98c8f6948424100c90c872948424100c886caa548424100c808d2a1484241009e03fb72e01009d83f72e601009d03b72e601005d89c8372ea601009c03b72e201009b83b72de01009b03f72da01009a83b72da01009a0372e5a0100998372e1a0100990372dda01006d43f65da01006cc3b65da01006c43725da01006bc3ee5da01006b43ae5da01006ac36e5da01006a432e5da01008843fa1da01007fc3f61da01007f43b61da01007ec3b21da01007e43721da01007dc3ae1da01007d436e1da01007cc32e1da01007c45e03a61da01007bc5d83661da01007b45d03261da01007ac5c82e61da01007f03b72d601007e8372e1601007e03b72d201007d8372e5201007d0372e1201007c8372dd201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x401bfba4ca0b0404b4521ca0b0404afa52c10b040420875ba0b0404ae521ba0b0404ac4a9521a40b0403be852a10b040275621750b04012b437520a040265637420a04027b617320a040261637510a04023f637210a0403f3216540a0401f5fedc9890403e8fed87590403e6edc87590403e4ecb87590403e23adfea87590403e03abeda87590403be3a9eca87590403bcdc875490403ba3a5fa875490403b83a3ea875490403b63a1da875490403b437fca8754904037dfa8742904037bea87429040379ca87429040370ca854290401fbcb763290401f9fa763290401f7ea763290401f5ca7632904036da874329040364a854329040367edca719040362edca61904037adc87519040378363ca87519040376361a8754190403efedca3190403eefeda2190403ecfeca2190403eafdca2190403e8edca2190403e6edba2190403e4121fcba2190403e20ffecba21904032ffa8721904032dea8721904032bda87219040329ca872190403ecfed52190403eafec52190403e8fdc52190403e6edc52190403e4ecb52190403e23bffea52190403e03bdfda52190403be3bbeda52190403bc3b9fca52190403ba3b7eca52190403b83b5dca521904008ae003b53b20becba52190403b3ed852190403b1ec852190403afdc852190403adcb852190403ab2bffa852190403a92bdea85219040 0x54f21f6e9681008da5b6e968100d96e63296c1014dae1f296c1014a6e1b296c1014ca1d7b12c1014c21d7712c100ceee63692c1014b21d7692c1014d25b72d28100cc66371528100d85db715281014921d7292c1013b6a1f152c100ceddb295281013fa1d6e92c1007e21ee95281007da5ae95281007d21ae95281007c8cc5dae95281013fa5b72ce8100bee63714e8100cadd9328ec10088ae71d4e8100882db1d4e81007fa5b1d4e81007f2d31d4e8100c85d92e8ec100bfdd92d4ec1007da5add4e81007d252dd4e81010f19261ce81015a697b28a810158a14f70ac10159697714a81007aecf5d4a81007a64f5d4a8100bb5d9328ac100c85d8f28ac100bfdd8f14ac100786e71d4a81006fecf1d4a81006f64f1d4a81006ed8f1d4a81006dacf194a8100bcdd8ee8ac1006d65add4a81006ce52dd4a81006c64edd4a81006bd8edd4a81006b50edd4a81006a24ed94a8100b95d8e90ac100fc18e61ca8100fb90e61ca81013d94e614a8100685925d4a81005fd8e5d4a81005f50e5d4a81005eca8590dd4ac100ad58dd50a81013c93be94b706c1013c214b706c1012eb28b686c1013b2d4b286c1013aa14b286c1013a139694b106c10139938e94b086c10139caf5dacc868100ff61ca906c101380fd214a906c1009fd8dd50681009f58dd08681012f499591cc8681010a21d7282c1) (cond (Nat.blt j 6) 0x109754280538a95084241874ca2b0425d08601003f7296010fdca7804fc8b8958803f700edca5043fb6a2010fdca28043b19cccb00469ed9fa8b040469ec9fa8b040467dc9fa8b040467b9fed8a040461d9fec8a040463b9fec8a040461b9fdc8a04043bd9fea8a04043db9fea8a040439c9fda8a040439b9fda8a040435dc9ea8b040435db9ea8b040433cb9ea8b040431b9edc8a04042bd9ecb8a04042db9eda8a040427d9eca8a040429b9eca8a040624427b9dcb8a040425b9dca8a0405e1a8eca7a0405ebdbe876a0405e9cbe876a0405e7d9e876a0405e5b9d876a0405e3b9c876a0405ea5b5a87fe5b0405e85b3a87fc5b0405e6e87fa5b0405e4d87fa5b0405e2c87fa5b0403edb98ed5b0405bec87ed5b0405bc5a7a87ed5b0403e3d98ec5b0405b8d87ec5b0405b6b87ec5b0405b457fa87ec5b0403bbd98ea5b0403bdb98ea5b040578da7ea5b0405acd87ea5b0405aac87ea5b0405a8b87ea5b04057bc86ea5b0403ab98edc5a0405a287edc5a0405a087eca5a04027a3a598eba5a04027857c87eba5a0403a7b98dc5b040578b87dc5b040576561a87dc5b0403a1b98da5b040572c87da5b040570b87da5b04057837798dcb5a04057697dcb5a04057456a87dcb5a04037198dca5a04056687dca5a04053986dca5a04053876dca5a04023c36998dba5a04023a97dba5a040238 0x14a35f14a50ad3e367e34437d0d7b56d51e41ed9c83f6e5a010e800f859f021c30018029c1b004a14ab5ed36f3a1064b63ca2b0580fdb63804036e590150047d5e900feca604ed8c9803f728810bf37b0fdb928048d88e81a41d400a14794770fedb68043fb6e60179536737734ec4c842e43f724e010fdc958041c470c8c50a41901c08e47cc2e4c820101a44edcec51f56ed68d6851bc7d5c881badb214e81061dc8ea5b046f403f721010a84b44aa0626c066647900ca7600773a9da81703f718e010672321ec57a01224ce4ea458d1ad3e48383fa9da01b9ca76a059810f56ac50a50a13bc2ef639852a06cf21ca810b9630804dc0b90047f4d026700b00fdca404e844ed1b56ad5c50fd0ddbc89858c03fa95201b6d853a06db254e8107cd8fea5a051e528ca44033e3a243e3241fa5bf342801e9a963ca2b04b0bd35990b8d48d80fdc868050c1698988d52086ca54a0403ba3786332e643a0fda548041e41dc03f6a1010fda768051c51eee5f696c100975220480fc952805cad93782062361f00fb9638043f71da010b2b96ca5b058e13dcc425ea54329055e803ae3af327097520805c97b72882410097534054d91990b10d95d14f14e90809f0fb2e5b28ec11abdc9ea5b07b7290241873da2b043ee59201dc7ea5b043f725a01b97ca4b046ca5b21ce810fdc748054e85a9d0f28ac1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x129cc09c47ac49003b1d5413300fec868044f42893d43d42a5ec2e771da810b00fdb948076dba96c1b9ca54a06e5314ec177112463844ca219328ac15e5015a86802c16b002e58d81c96ea5b058883fb24e0193c852a0405e347a4f3512fc01d8c8414e22e452cb73ca2b0402dd4c015b64ec6e54ea4f45786de7252ea2a400cb854056bd8b403b2e141cb6ea5b045bcbecba46ddd917945ed6e56d54ff2fa95281dcfea8a0428c3d52bc2d90860164c852a06193a8ac10dc64380773fa1a8100394032909410dca76804b8c04e86324e233a6bd083884f8184d311e004644ed53f6314e10feca58052b1db52f1ad5391ddd7e01812f97d9398032e90c1242dc4b5e06112b2670760700e207753122f1a900ec985043f03fb25a014ff0bf00fb9640659328ec196ca54a042b43ed90e015f942db71d2810e30e05a2010e989d29dd992eddb97bd74b37b06d3b43fb2e60126896b853a065ae90e81cb7ea5b072e3a96c153e4ec63552a2f22302605242285f217c743ba2b043b55ed3b61d2e8ac1265bfa9681dcfea5a043e58860110a1b52403b2d54196dc52a0528400b30097544042cc2d405f84a45e046cfea4329072cfa8ac12260fed9680765fa96c1d97ea4b042b02bc2b404255225f247e6774a67395ba0096534052856dc032e61410780ee1be143fb2da014f5dbfec8a055168593c00 0x10fdb868042590c201a86c54b04bd49fc3faa1a0166c93b872a050dc842814b200eb72e58ca41009643005ced2fde805d44f59ad1ac5dae7fa9e810a20fb94380405f8612f1b99bb1ce8e00dc985057adea1e98b1938c400c8523053ad2d819c0371d54101ba0e9184b8137345b01d81806e82f50cba95086413a501b98e8960feca88043fb2a6014f143213324e898d05a1ca96c54b046d7b150864123000a8caadfc92e52b76ffb2a812680f300decf4af3fb0a36fc4e84291eb37d4b7008542504aa026150e0112c649852a0458d8b002e58c810b0629069b6ca54a0468373faa6810b64208047c2a5b952c1fe542090406b53716ad6af7627381ad1b15a30fecb78043fb2ce0142b32b1645d2acfdd022f22b7275b31e906000dca84041d83e02e590e01465b3c852a04e8bb7290641b3ca42a045975ca4b0725fa96c136a07e964ca2b0440d3a406aa362360601908420196c854a07fa908641429c75ea4b0425d50e01018896c92e42cc9c16a01845c15d32e5cca410097530043ee54e01210dee77296810b10fdb76804ab7dca5a04c90000feca4043fb29e010e83f9016a16981ac1b0598a0a97a92ecb93ca2b0618f28ac10f22660db8638043ec2a080fdb9380405a30620a75295275234ff37b7260646f84ef16d2e70fec76805e4028c8f85c098038c2915e037258e010aa) (cond (Nat.blt j 10) 0x729508641dbeca7a05db8398d42aca5432905b9dba4b3355250156205f653c063fddb1da8d4283b2060061fd4e14d0be0ae88b08f95818f0c061110a83a02dd50e01087b06ac056753a2b823a63430d181b09014e4a3af061f14c4adc03faa10166000eca52050c53cccddcf7fb104241015ed7bc18f876542165a6bf0075425041f83802f0ca2192e8ac14fb00ac1ef070e42ae25998053e5f5294c403fb29413a6061cd4b0bb08814d14a0ab88c97a9d80ff1ae803ae948100feba505ce1cf0da8da21b6952810feb868043fb61a012a72a563fdbfea8a042f0217a0e570f80026d1ab005a849439018eb7387323f46b251d99d81a818b97f04c41d4ef93d14c0ee258ee8ac15ff0963108043904cbb2dd524100cb75505490fc90a1488733e1b0b7ca54a044a17e438e4edd0a81751c018036aa0614f2ec87219043d58c404a287ca54a043cd8bc05634fe4ea06385cb8fa8190c42016a7ea543190419ba9504241007543004288f6a2864b52b065d2e8ac147a5ee0974108043ac3a3b21d0641626014842c5bfdc943c84dd6e41c53d5a77158032e5d4147c5018354fc4f00aa0600a82b04a24721e40dba76804f853dc191ec8296e769da811620ad00fdb9404e9c3f658e01db7ec5b04500a7540058ea74329041d084201674470013e1becedd9d5bd42e950e0132496da54a07b150ca41 0x10fed6380550e842c1d6ec54a064f590a810fed93804ce4bb4ba5206d3b50d96438052c1bb08dc184a2c000cb75106db1d528146d733017dc1e418672be0ad67667467227c064a449c36e54a01061b106a93af6e7736fb2a28100b9851058ee14a8157222f4320db9638065ae152815192e14a811c36d90e014787a894b853a06536d8e816f028980bc036594a01061db67b1da8116700b976fb1da81061b403b1d5c101cc81f58f0183f63243467cecbfa7b059845c003fb71810628818283a06018752b27660b407f0fed948046ed29d8dc6c0456516f42536dce8196db74a05dec546b0a772900db0daa53618e8196d874a05de0259086014670a3725017816fc19df0a10ec543805f7210ab118ed8dd89c9843b03b4b33ddb8ea5b058b9ab21d2d4ac137347d66d73b3405bc5bb66007d0db743804188485a060a09fd9e41b81938315f54dee5f296c100cba230599d08c1b59ac4941badd328ac14785e0fc542190550b286c10b85438076e3f16c1feca10905a8550a842c13684aa66276c863ba2b0405b05af0716f25c3d8f62e24366633e18453257031fd01fc3f13b85e76ff2a28167d00ba09f02f13b805ad5a8006543005bc130f233a97dca5a054b474c3b4025fdc1821758a151e9ecfea5a0478099498cc00edca3053c19898f19ab67b29e81b9dca7a04bd8bc85e86c135fe)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1060f13f9ef04984a0eb0726c07a16a00db932064f61ca8116b0dd901ff6e3b16c166c4c0060f93e9ee11a1c911932e1c86417b516c01ba8183c4f8060e98d018e93ac360061d59a56e8aaf67a9da8107d0744630003fb71411220018fd4f47b24626fe42473c4647201263c02a150c10f86275770b033106343f16207000964320436e50e011e977d2d7f42060bc84bb4e1248c47a18f05b01e8198e601b404f07ae43e6fa4207380ad86ea54a076fa952816e46ba07343b852a05dfc3f6d0e0117707533edbfe86a04dac00ef5fe060a12d24ee14a81db7ea5b042a1053813b514d02c006280eca548043ad5a8c9164320631357a44346f03f672e5fa0a34366f20f842c00ba54205d9c8b01cc1b85c1ddcc4b106a12b6bb6300a50608fb6fea2c1534137060530302b10018f43903c1aec1f81901827060842ec18b00d6f56e4f9ccac87f5fb2968147401afc2e818a82ff060942e51fa543290418af5a64e07fe6b800edc53043b01c82851d550f28ac14a2543ba2b041acff5ba5cfc1983fb5da0106ed7ec54a0591ae3129c8d84843a4812a614d9ecb6a05693db72a064f5d0a8193dca2a041ebf7284241076b72ca1b044a0096dc54a05a0ed9638041bcbd9be8f8806e96b95c1c92b40466799dbec54a04187c0a8061d8bb42f1d8402d90c0100db63206db215281b64ca2b0436d0c201 0x418341eb01b999f4ca97bccb007a676e7724a4062995d818ddf08849b802e50c8100b643604187c2c18b02ad0edc96804c7fd0eda548046fb2769528197da54a0403fb69410be0ec943805a895a8c844bc89c9b3c972a056f47816e65cb686c1feda10904076073a7362fd1b6064bc2e4dc00592d5dc4984a882901d0716e6a15ed1b53a577b23b1850790b9430804e982062a818707344c192d3572eb001c85b17ace8dde59ed1d558cbe84a1cf5ac82e5d0e01062886e555b628ad16c8ad44b8c3800a007016a5e93a177797ca54a059e003b729c167b558f504af76b471061d4025d0c81560439852a0650f28ac11217366ab00dc9420436e5d201061e8d0f237c2e10fedb3804ab2db695281b3d972a042d90c2015aa1ad5a6972ca1b04484015291d808c0186a288d002e50d0100b6434040250c8c11e022173b62f019d418660707b640f060f818a27e07307c184ae05778fedc85907b73ea2c100cb8510418f667c0696fd061bc02dcb037295201061f4b060e4186169c2b3fedca0907fb7286417b917c7eb47b73743d2ed16356b7f31dbe55bd085d42c1edcfa5b04ebc397b7f21a8164dc52a043b590e01001865185e40009643404182f506e5f8cb94183717937f1fd3e10eb943806e7b21a81021cb286c11371747bd003e418e733e061c03fb6a6016376f163b00eca51041862) (cond (Nat.blt j 14) 0x5ea9eb149019e13683b3ec7fa5b04182118d843fb6d2012b13b00b9641804f9d7dd1d61cf28ac1b4d873a0406f939eb81a6177a068e4b216e018e806a9c3d0183a7a41e5ecbfa5b05e94197e4fd3f50db964804416a0d9421804fe458939418397fd37f172060be52e14a810097a1065e8fc5ea41a3c0ee7715237bf00db942044f14e05bc3adfe859d388ad1ef17b948018a602592e8ec1649853a05edd2f4011df019757a63ea77e7a4063801ec1dcb9c7e8183a2a02fc4bc2a6361d9ea54a041b418b50bdb6d943a04fa8cbc0066d1fec3982e418ef063b56ac1e01d0b9018374b90de8c6e3b3fb6a810620b76e22247ee0ccb49f07801bccf418660715b65fa1725f60019b2063b56a41c818354b70762e24f5063ac2dcb4c80dc854804181eb8b588cd698b883ad90e0106e2be00eb96404f80fb1af325f696c108182f0018e02396ef3aa7b45580c97438057cc7d97bd8640063996881ac182e4b006f2bb06180d8818e40740c50edc86804185ba000745fc5ac2723330018e357f06c2b8063855d55cc22715fb01fb9de89d92b1e908a5dd81828062b81eca57e3e02c1ac18a64ea2b75418ba115c8cc8ccc3b258e014716695f32b2068b3fb54424142401dcdddd2a418ab57b0687a12262731c80628d2062dd39d41f34e10edc76804182410ed1ac31f69528112cf1d0a8137e62c67a 0x42898565b614a810019b500a954304295fec19f406c4350ed9548047ed8fa5b0403661441060881ab500ca5420418a30edc548042b4037214410e9069064dc006507e7f80b77e27ea06aa5ff81ab17f456e0fa061a17061b8f3e80818240ab0a85363204fc0e84a2064e81936078441b8fed9900061d43e55b41f5fdc2d9f84191638f9dfcc18674a900fd985061f695281063ad8067a90adf9c1aa67fb06ab83e03d03ed99c186987dc52a041aa766287dc53a043e19c456235f90ec0fd94380418ae94dc52a04be42e508601001931064bc1bc70ed9648043b6e5201365b9dc86a042e588601001860060e9f9819bf7ea063b818b8598d97e8fb4192a064a252e1ce81083b03a07060f418f563766700187007f576b4c873a0771fe96c14ea438ebfdc8a043fae520101efc3983a58d450053c1a1ef9f88391589ff8032e1c414e75210edb86805fc14f838c398c63262e86dc52a058f418eb01cbdda0b0647ba066cc19bd12a061c1ee14f9fe836e95201edbfa7b07b6fe96c1128fedba090436dd4a01060c58bf2dfe96c14f86367f2edfcb8a0418e353586db52a043b61920101c95a7a606995ec819ab7ba069b448018667bcdcea54a04ffd65e3063cc18f14c694c853a0419e10b2b4c853a0437250a01340372d001060e444393fd28051ed01a677a0068fd1396f818ec1eb7b60f977c)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x106bcdeb95a8036614c1061bc19e167d064ed7adedc2c4ba170ae0edb968055a97a05e0bac42c76e0543c10b05bae1f715281064d807ba79ecc2b53061ac19bd2e4062e455061d6f4193501ee5d06bb5ea15a0186a066f19e019365e6066e9ec82b0b8c2614820142a6bb064acd2d1fedc1090429d9e95b05062dbb63f16c143f150ca415b8064c023282e02f61e35c0601865066dd9cc19b15bf4eb2e20602e62e577b01ecc18e05c1864066d99c8193067627a5e07ac0a63028d5a019b006e6f0064b803b661411e02bd3252e0b9ed86a04b8c5b61cb706c1b9da54a04b81b012060fc19b166d064ac19a9066bdeac9985b91c5494fc44c5e952ec9d419ea27772f5272b0b3d872a05085dd1b90040183d0669c3085b04bc07ab3c183c0669acf614a810ed8528041a330699419aa3fb063f019ac66806699e881f06901afdedbfcab07b7f2a2810edb548043b6cc20173200db851047a05ec3b6d8e0100b630204e1266b74b97f12f52ad649851a046bc2d904201465edfca9a052f0b83f1504241001a65067856b0e16a12e5a20b2060c818287fe06b941a2b068841abd079462061b0f06f0edb7680546b93c036e1c413e5f614e81064f4a12c128edcfa7b059e8187c26e676873c52b0418fd12c6a51819670ed9438058da53614a810fe583b6e4e01b9d854a04006aeda0f2581964327 0x111ba892830630a3874dc2b04192700b46a22400182152d3650608d4062dc1a236f37ff7b5067fcb93b71042415fa069e0192407f260229676d75ec4b04014706abc1a3f774ca7431905b8c197dca5420905de025d0820100306bb4029d51c10028418ae7fa0688019fa6bc065e98a9106890b283b4182d16b7f2116b16a94881922b8edc5a07aff6a2811f23407fa07e7f7388060a818ab067ec546c065b461c5a01b2a7e35630edca980419fc6b8065d989819f606cb4832325f98ca17f0ce8a0eda86804ca0197336b3262e07ebb9ea86a04ca55d097bc32801fd81e9fcca0fedca80403b7290116206c91ef54f43b72a2010629019f66b2065c188019f006c9c3ae952012fc537573dc5432905ef8c817d3aff72a81320065acae03fae4e010feb96805f855acbfd7e5ed4bf0c8007ed071061f819f06ac7e606c843806ddef1ee03538578386ed7e0036e588140fe41940081bc187c067b85a93001ab206e061ec19ed6a90659d7dc18b30679dae5f8df95f9d7e46ddfe9fc93dc50db8548043ae1520122a190ac1d07fedc219041859c0763201f981a9f8dfd93cc1877067a5a9419635f3062bdfb81afa7b50678defdf857d4bc036e14e010eb85380489baff2a2814261c1bc3fadda01717b59aedfb6168106380bbda98b6e419bc07064f0006406bd1ebd5ac21a042301efc18ec063) (cond (Nat.blt j 18) 0x5c94eb45d19ac19651753250ed8638040062cc19374c18650698c1c920075420041a2473a00974240419d4865bb71681b96dc5b0765bb16c1008754104182d066fcbd5bdc193f0ffb7292414b62ae180673b75ca4b0419746faedc8549041a6d00c852204192401ff41a674ffdcaec4b05dd8cac1a6a097210806dcb106c16f4272edb7549040062882060d0e3a4068c850648018d5d8ff418226be008c8192300edc54057a96816b8196200fec84040061ec187e325068b9d28e800319488100dc655057c8182e5b44070658803721c0100dc8770429c2061f93f418e07fa7f87f65019220648037bc6301fd06599ba04b040a0001913f41853ecb90ba01a3d1f326a2e70648418ffb9edc6a05ee98b8196412a07e071b7eca5a05b9c0061d8184031d48813770689403b6a1817787ee57200dca2305abc6807b47b1cec1bf0068dcca04733fa5421904af41ae72837150e010e434301ea93cc794193a01a23623806aeadf7152811e3327064e13c40601ae806a857cc0372a18156096dca5a04b850841931064d488419b17af232543a20b043439068b820bd19ae8edc0061a41a6822c124064dc49d7fc4a5fb44a1acc18fb017b8192e0a9061b13ac18aa7e4094210805ad4ed03270064d72e1d0a4142f126061e000b100edb8606e3b6de8106a940341ba3060981824060894d973687f4 0x1b6c852a054936dba16c10db62180400e2065a41b62301bf427906a9c1a3b0b857926c337067849d51dd8849d89d0006ea4197a067f018f50e12ab68025d0d81069fc9dc1aa506fc8cf5cfc19a7b73c52b051f41a3200ca72504bd81b2797dc52a05cc01bed068d81ab606e76876293dc52a04032d944100cb753041d11a1284c88580bc43b64c2011740a8099d02912910ec19b406980183213a07d0a60019710b873d06fa8cd5cdc197f0edc528041be72660612652be642ca1b0418a4edc8281096420805dc7e950824100c5425041b32448f13066c61cb282c10019eb0638818e40b024b267069d42a89e8a2e83ba069f41941a41a818774c1a273a6da5431904d8821c196c065a8196616106d060999e9790ab419b063e064a81862061805d81aa80ea0bd73406e0019e90638c2b018e20ae069ec1a253a42aa3613b8289941a7306eaddac1bc7242a19a56dc19a90a412407b13607f43073573312806a9edb61d28156406490192e4716fe00fc7550593728a81edfc76a048f80062f818bd0a90679029c1962066d8ecc1a760097641048fcb803a590e012710964318041a6b0a02419fdfa74309041ab937b2a1338743a10b041ba176164186b0653bb067f41839edca10904c81bd0a850ce1b71528107823022c77f066841a7b3b023d0c02e60dc1129067a89e59b019a401bfc1967)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x60ed50a810765be7200984218040068c84941a7e0ba2bc06ba81d81c37070d5de02066d819ae066b120a5069b01a6e5aa63a6f006ab01be1068a16f10f0de92d52e86b5500490aec1ae907577733c06bc42e41afd06910ee0cecdb365ba96c1634069f818a42ff22263e06f8550ec8548040066e84841be807206be8198ce41b6a0650b2070ccdf8ae01ae677406b070c4bad0ac1a7a06bb8a1c1a462fd543c52b0403e9954106ea41fbb73e9ac11a24e50891a64ae001b7d06e9c3a8bd41fc1a203a26e806788006d941802b41af5070b01a770e10e75a106ff81a63065003ed6f3fb65964106de81a75fa543090400f6062070a8ff039c2f86cc1a6f17e074ed9fa7b040066bc1aef6ddec1c34401c283737750709803b6e50117617b751dc6c1e0e4001bbc066b43d01c2437b3f2968100feca70418e1070c0c2a906adc1c2436f771066e55701a6b0668c19797f706dc92ec55a93672a54a73af2a6066ddaf419f5094c49f0a9019f163100da4cd0cd76fb21a815fd00fec85058a80065d41b6e071b01a730dc542805eabfb150241ec5fa4b041ddba01820fa4210905dc419e9068dc9d2db290a815281d1ec006ec019a1063f41c26b9dc53a049f81aac06fe4d91d9819ae2911c1978065b9fb01b674b0181ac1a6c7a4069a01c0192c0736e47fc76e0679819e4068d01d09c403b215c1 0x6dd314ac1072a02e0f9cf98fac1b6152b060c41aef0019a9068e81a7a46b101aec06ca15cc186a001a2f33a559cd9ec1a39069e4c067e41cb4061e41a21072f0806bec757d5b373b13fedba40905085dd90cc183006ce81b3886b543a061ae90e8196db53a055df6d7a92c1001a7b06bd41cb60054325041ceb068a0ccce66c57b068c01a72069f819fa2fb728726138069a026150a010ed96280402e150c1380065f819e60729419fa072b41cf8066d819f806bd01ae806a981a7872000b75120402e1488100b952204186932c069850c8032e154100cb9550419a3068ac1a696630689f63b2d6817e206789df81a2e06ca01b306f896d853a04d852f43658860156a3fd141cbf0019e7065fc994186306afc0071bdca82a43068e9c91bd9be87dffb6e92412ec06bcdd857580067901bbd5fe068a0010840c1061847ac8c436150e01065f019aa96ba42a05cf425d506010706eecb5fa4b040067c04dc1c693b4069b8c066f8284bf42997b83f1cc0cd92069d0e00cb523048ecc635068854fe5f71528122a5ee229874c52b041a6d06aadd0ed4ac10019eb132066e41bb2071c1d841aed07190ebddec1f01c6257178af019fd068c65f714e8106bc06da5ae1ce816e100edb84043b6e0e010edb848041a28843ba2b05b8db9c7903b610e010b52b906b8213714a81727217540a06d53282c1) (cond (Nat.blt j 22) 0x41cf86ad42c1e55ad001ac1a38073cc18b806f8c1a78069b9ae81ab23790746b2305062b818ac7b0062f01b6a86ba42a0435bb5f1341d30061bc5ea42109041b76063062001abd201be006abc9062a418b906d9c18ad073b818b500ca40505eb01a6a3750706ae069e96f41a726b6069d01ab4068d8d806074b418c186c66586b542a041b73d97fa5b041f25b714e810fd9628041b4006adc2061956e01a6d0a60c18a706aec1c6c06ee81aa90f90743b3001bb906aa020628818b206d8018a606ae81c6b069901a6e061068b81ce9068981ce5068c01cf106dd847e640ce81a7027627d2a027e001d2406ad419bd1a80698cdb81a5a9c1a7306ae41c6a06ee01aa75b606af41a6d060068b41a35070c01a2f00a210505446308cd5d890c81aa25ab1fd27c175067f89ec1afe06bc81ae0341d41b740019b61a60688d8f5e068ac02d50941441a6036b0666a406ad81c676ac069a81aaa073941a2e068c96b9790de4d42a06da96c9696db73a045bf6fb29681067f918c19f4241b7033aa54320905de6d0f28ac196db43a076d3a8ac173b421a061ad0868106cb81b70873ba2b0418ab013068801cbb067e01cb77b8864ba3b041a6106ca54dc1871001aea068881aaa070eda816e0db41a3433f699e0fa16881a3e06ea419f60087631041b3f06cac37218e0106ce1fd8f8c186c068f8193e 0x5fa03c01a70633070e01a7e071ddbb00372e4014b0074b11881a71074c01aa5074e01a7bb63da2b058dc182806ee18e0ae6e5b68ec1108f41aed6b95fb06b85a851b8bf65b71d2815f506ef9a9a1d368ac106d9c006bb81a6c074ac1aa0074cc1a78069f1d93613a8ac1b6d873a06db610e812ee0638cbb4bdc1bb9372843ca2b06db721281012c50dd7069c81c6b069d81c71069e81d2d063b81a70074c41b6cdc6fa5b04d070b57c52b5cddbac1f52a0c14b6365e106eac1aab119f91901abb6e162600dcb60058f2db290e81497b404d2b418ea069c81c6d297b9ba09069b9cd01eae17292c1069d41d281d6f41aa763206e9c1a77071981a73074981a297e106b8c5c58a2e7214a8107099885af036e54e010db921806e57292c1219540a0404a60638c1a6b0719835e76e1feca409041a6672c072069901c3d6a0069c01a6e06e88bf0187a06889ee818f206af01f45a830019f116006cf41b6106d8c1a65070f81a6f6b3069a4a7a9070d41aa3069b41d20063841a671869d9a45165068845a1ee418f106aec5a65b214a8196c853a049ec1b7fb96da5b0418605f806c995ac3d43dc04a0069ac1a6506cfc68d1991e018bd665069841c3a6af00dc962041cff069a01cfb06988187466d06df25b290e810755bd0d7d5d8d8d81ac1aa5d85ea4b059f0006984277f06adc1a3d070d81a65))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x106094022706ad01caf0757f206ca81aae0729c43ff26773006a881aea7f006ca01ab2072ac1ab80769c1da5066c95a55a8ac1094adae771528106c84eddc8c1af72356a62ed22862a2ec069e57b9dc74a041b7c6ba001a3922406cc41ab10727ef06c9c1aa1075801aad072981cac06ad41d6806aac1ab74ec71381aed598a6fd47c46206bdc02e614c197b854a0419b36bb181ae532823332d62b06fbcdf4fb6e7215281b9c754a06e5328ac16642fe32606bfb67b1d2816b66b306dd401fd06aa81adfa01b2006a98347506ab9553f6b44e5075841aa443f47208bf01cbb072e41cea73212d06cc818b846206fa001fc068b81aad06aa41a9f9c1aff06a94247451acd4f90f91c50fc1d605f506f850f13901ca443a066b4186d466460062dc1be746146206cc51ada8519118c006a901c7d06ab9bc81aa80728d8e88724069d8606ef8186c09cc16ac1cb76ab001b6b06aac1aa56397a7141bbd66800b7631041bb606a981ca1722069d0be41cf406ab01d3d06a899f1b81db82568062d01be22f42fc63e2fb06be001f806a841aa906a8d8dde94306eed9999edafddb506af0b963180418ec069f81c774bf6ba33606a901c7f720069c98d54e41aaa53b56f5bb63c16b06bd9abc0068ac1aff1f64be06aa41aa3071f98d5bfd2912d81a6739ab41aa1071e9ad41a6b074b003690941 0x106b8c1da272906b941da406bcc1cec06be41dac0648c1879373070c5bdc3ae5920136800b964404c91cec193d06ae4206d95d8cfdcfd01963064fd9a4196f327001881af20b3060c01b6606bb01ce506bd81da906bc0fbc1b783293606f31c1b602f4009901af106c9c182d0b2060bc1b6706bac1ce406143c2a4071a41aef073a0196906bd41c315b33bf5a84d0a99cc03fb2d012727607647f206ae3fb690241072cc18353a4c75da4b04fc85da4b04037214c15a22ee06ce880f4a54310905bd58884e6db21d281c84da2b040361d14106c201930b6c843a042d8c4201002610c6010b9431806e7b61281843da2b04023306b901d7767706fd818f06ea5755f7463008c81ab9072c8f6f306b8c1abf06bd5feceb4ae01cba0a07fd06cd50a89c9cec1afd064dc1abd081cec7e11cfa9cddcbc1d8f8cf80182f064bc5d8bb4bb9ba439dba084ae12a24006ae01cb16f406af81af47fa06dc8e06b881d7506af01b3006cb8eefb23e96c106bc6e7214e8167306fa01bf25e967d0edc93804db725b696c1008b01ab9072d01e9fdc1b2f06acc1cac250909b1cd41aef7f56ed06bdc193106adc1ce67bb19b8c38038447317290703bd3ba060a41929854ca0b05b845bc48d29c2e5c8601001ab47b806ad81cb10777f406cb01ab0072a4642126973206ca8192e06be88e1aa4bc1693f7290241) (cond (Nat.blt j 26) 0x1db96429072e590a41068e89dfb7f2e6812b606dae5d370ac152a279ca54319049c95d01bf5001b36141dab4fa46592e8ac1178003255b80081bf3006064d001c1c6f006071c00141c71004071c800c1c7300207894006bfc1af9073e81cf20e0060fc183d073ac1b7506f46a2f314192d070f4277b5f4331062cc006be01cf106e08fec1b70073ecbd50881afe06c881db506bb81dad10df0192c077ed3981c3c21cc81b3c0bf060f01b7446906bb0ffc18e0065b98841daf330161334070c0bd8006a901afd06c841db406bb41dac0cdec192b077e93941c39070ec7072ec2f8183b06dc41cf806bdc1afb06c9c9e9e953b01aeb6fa076a818bf070bee5328ec1371333009b8506b06bd41af906bec1c3b06f9c316a00dca5404ff81ae806c91bc9e881bf47fc7243a84e262200306be42e8183907394183706dbc1af3073b01a5190bb5cb41af7075c82d1bc41b233fd084891d818ed13b5ee065a4fe8006bc81ceb06806be02075c5bc01b223f506da8ff01af60b30b9060d81b6e4632364741f53f9061a0196813a1ba070c01928001af70b8060d41b6d06bc41cea067462071bdcac1af5073b8196f06bec1b2d060cc35b91d6b81d2807499a67920187f609e41c2d075a41aaf76b6b8065fc947432b060fcbd41b65fed854904006bd41cf00b6060cc1b6b06bbc1ce80654602a8771 0x41ba0064a959d1fc1ceb0dc7528043076f81dab4ff070cd7886d0025d49014b34eb4682683b653a4ff4be4ee4ba001b6f06bac18018818c1951f0c56457606a94506ee54b819f57af295c81a6b533064d41b7d06abdcec1bfd4a906af12b8ab01a7d0c021d500106bc81a345b9530160001b6d06079c063281aad73906fed29d1e88562574067cdeb4aa81a7b5ea069a54c4193306dec1aa34f6b7c854a053ad6f52946c53a8006b9c1b6b7990612b271a478201a6752f064c41b793a528656057206a855ec1aab075c8187d854ba2b041b767b053656e072818a019e4275094d14c52e12d13a11886b52e4060ac0ab80190c08153322c066f14ab2dd08641001b66657703069894a8192c06dd11cd4ed5b41a7c76b06a801aa6070d0196a7320f5076b01a3806fd01ca2064c852395fe23723d065f9bb159d281287b6e1524106ebc187706dc5ead4c538c1c7b4af066fc8f806935d54711d8886074ec1d337c18666761a706e981a24064e01db106b889d9cc01bf2064c18b49f025f9101baa0142aa06d8d6141db072f06fc4192f26e06b9d78c9dd3b128dacd4881a7106eb41dbc061d549dea41929fecb759041b70014071e4196500a42050418aa062901baa0eb4e50122a65370658c19f327d001ab707088d2a52d106ae51ac019508010076421047077dc1db5069a81a6e17f201938)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x40181be000606f840182859a00141bbb004070e000c1d3d002075880441bab080060a050800a12f206c981f81fc18a1068df6950ca41066b979cb071a17d7721d0a4100bbcc06e98206a774071d8acc7001f41d41d81e8bb81d0b06e957f97fdfad2990a41bab069941ba106ea41d396655f22bd6a3864c52b041b72e5d0a41065bc7a0b981ab500dc52504bd40372884106b8c1a79062d5dbc1beb07194ec48f0c945001d41c4ba41cc600edc84041be37e506e941a3f06dec1b7f06e8c18c1b25da542190418a2062c818b076c06fa18a81ded5f14fb0c1a7a066a8eb90e0c88bd6dfb69681065ac006e07106f7e2070a8193c06df0193666c4272f33ab3ac001b7d07006f06be01b01cd2a9a069e55c958419355a40658d6b41ab306eada85a881c3760a251cc19a921dd19d07c0db13b8706f8c34751e0964b52b053b18e958c00682e206bd81c7e950c6412a55b75e5070e1de402e006d2be06f075801cf42a4fa743290578c1c36777001a11a119c1ae44694b10019c1d794f77f2065881c24001a019424a2495a95f01aab069c4192d6fb43b66c07795db01933001b7406706bc019418caec1a0f577441a705385a45ec4a156957b067e81aaa064b1ed129834af96b754a04193f56f4f21b6070851e52d91ac2ed3c4ee5488006dc81941aeb06106bb8198ae41a018cf069b94d81938 0x4006b33e0660ea0670e66c1b41d786ac06cdd5a41c3b78c881b7b677076f81de0060dc34e87a3060d5df1ad81c2b6eb1a8076865f2152814b256d4bf003943901943a4cf03a03ac1a41ac1d766aa06cd41925641b7967f06ddc02615181075076fcbfc1dbb076b01ca006fb91f419b8066c9ea9ff19c81c2600dc65104d9bb5be96c14ed1c8b97c54b065f615281070a0f981838070c81ae60fd1240984308055a929e10b686c1258e610a810699de9006c1881da447506f981bf4071e12211f000bf0bb0be3320e17c1ab106dac25d0c2012b6475639742a05590b871f6152810eb963804ef4182f070a51fe1cb686c10160b464ca82d42ec482cf258a81066881daf21a072e01ca20ef0074211050fd2b1180a9c182b47bc75da1b0590b686c147800b6424051d82d88420143d629751a040342c4c0ac0ad3220b34c1d3e67206bf418ed67b668066e41b2e06ca96801bf5060941af7191e81aa30c2071a41be506edd1b43a1f950ed2981bef4732a16324754740100b20b02c2bcc0ab481d3d67106bf19e819b857f151e41aa296c874a0418eb66606ca81bf17f306bc54b5fec1b2806ffc03b2a1014ab00edc8505fddcf818756ad16a2744754a2002b87201af8063a19d998c1b29066d15ec1bf0060801b2506c9d88c306ec81ab47f6974ca2b041beb01ef81aac06fa25d368ac1) (cond (Nat.blt j 30) 0x4dcd4ec01281250a912912b12448df04281d7106c9c1a3962800feda6041b6c62f077f598daf418747ec064a13e8e06189fa5af8fb9fad8b81aae0edd8eca5a054d56b97f401250ff37906eb44a07075b81b24068d82159b5ac8366f67d06ba81cf000294490ee16e568df981b6d064e4fb4006dccddc4983f82918e01b666b04e46a36396eeda8642904e941877004841f82883075a81b20068c9adc27e3063e0193e063f018e607a941b6e3a406cf8e8800a130dd04841f019c18e5061c5add89d5c01dfc077d1494187d060d41b2957e57257d001f0a0a02c4883fcdcc907b004210004010840810ec077e4193a57c6a97bf061e81df30647e117b7f4061a8186e06a901b2614029040c1dca410904bb4196c52a068b0af42c17bc2060c14815e55e000f74ed060d4ef818e30030f607afc1a3c06980196a2f74ec060d0ef418e20020789800c1c6a002071d59fc00720f20f50f80760780768dadc1b62064c85072b9ee02068e81a387b7069f1ee4006f0f10f40752c1a25101cad066fc1dc1db94aa12806bcc1d3d06acd0cc1c69eda410907f69042410619cda0dd400f10720f206e0ee074075fdacc1b3e570201a2206ab8183e06bc01d3a06ab0192e1fa073a01c62076d94ac03fb70414ee2f16a5dc6ea5b07b3faa2814e100dc760041e6a066b1585ac75d7a92c1068c7fa904241 0x1003084fc1a6a003242ed8b800c2f82900081ca1002067062b0018b094f40382e8718c2854418c4e418903ad13507180186c06e81ff9fac187406d89bf8cac1bab066a81a6a854ca2b05bbedb6152815bf52d00206e8c00cb062c800880628400b41332423e75b25e506df80081ca9003079940219069ac01c2a41ba7006069cc0141ba900406ea800c1bab00206eb000aa1292c1d7206ca01a3a158c425a8)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v602 : CC8.value h 602 = h 2 5 10 := CC8.value_turn h 2 5 10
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
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v602]
      cases h 2 5 10 <;> decide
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
