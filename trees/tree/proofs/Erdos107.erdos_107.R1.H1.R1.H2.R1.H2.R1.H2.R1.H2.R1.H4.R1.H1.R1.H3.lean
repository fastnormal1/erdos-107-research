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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,false),(1452,false)],[(293,false)],[(602,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100900b976004007600c876004007400b87620400720b000987640400700ae009876204007500dcb560404c03aa14c101100da8510403c032a144100d00ba851040480329d54101000ca7510403802a5d5c1003f80321d54100306e0020a1003e81d402a1d5410042c01d94cc10041800c1a40081f000f306e00a875304010029d94410021000ee38021d9501003b0021d94410019402a1d1410018c02a1d0c1001900261d181001880261d10100000003c100876460400bf00875450400bd008754304000000af040372cc810000001bc100ba9320404002a1ccc1011009873404006700a953304006500a853304006300a753304006100a54350401002a1c94100000023c100a8723040000001f040261c90101800ea5220405802e9488101400a95230404802a148c101000a7523040380295094100c00a542004006a00e532504006800d532504006600c532504006400b532504006200000df040294c94101f0054327040740150c80101d00c53150406c0150c40100194035484c10018c0314854100184031484c101f00c521104074015085c101b0054212040640150840101a00732120406001cc8401016006321404050018c84810123c014c848101034014c840100e004321204030010c84010000001fc10087503040100148414100000033c10052103040000009f0400c84081 0x4372d4a010089c3fa94a01008943f694a010088c3b694a010088437294a01007fc3ae94a01007f436e94a01003fc36e54a01005a037214a010059836e14a01006f0261d0a010028025950a01004a42618ca01005e06d8261d8601006d0261d06010048c26190601006c0261cc601003fc2618c601006b0261c8601003ec26188601008c83acc8601008c02e8c8601008b82e4c8601008b02e0c8601008a8260c8601008a02dcc86010089829cc86010089025cc8601008882d8c860100880258c8601007f82d0c8601007f0250c8601007e81d0c8601007e0190c8601004b85b0261d8201005a8261d0201005a0261cc201002dc2618c20100590261c8201002cc2618820100580261c4201002bc2618420100000017c106541080401e30b321080401e10a321080401bf09321080401bd08321080401bb07321080401b906321080401b704321080400f400fdcb40400f200edcb40400f000edcb20400ee00dcba60400ec00dcb960400ea00dcb920400eb00dba940400e900dba900400e400dcb860404c036a614101100ca9850400f200ea8750400f000da8730400ee00da8710400ec00ca8750400ea00ca8730400e800ca8710400e600ba8710400e70e400a98720400c2dc0083a800819800e20bf00a98700400a900dcb620400aa00ba9620403402e6180100b00a98600402c02e5d901) (cond (Nat.blt j 3) 0x40077cba54090402abfa854090402a9ea854090402a7ca8540904037e2f9a87540904006dcba72090402f5ca872090400ebc764209040067cba510904027bea85109040279ca851090403702eba875109040367ec531090402e7a8721090400f7c76210904036dfe5210904036bfd52109040369ed52109040367fc52109040365ec52109040363dc52109040361cb521090402a10fedcb804027f0fdcb9804027d0edcb9804027e0fdba9804027c0edba9804027a2770dcba980402750edcb880402730fdcb680402710edcb6804026f0dcb9680402700eba96804026e0dba9680402690dcb8680402670dcb7680401ef0fe97680401ed0fd97680401eb0ed97680401e90dc97680401e70fb97680401e50eb97680401e30db97680402300ed876804022e0ec876804022c0dc876804022a0eb87680402280db87680402262640f987680402242620e987680402222600d9876804022023e0c987680401fe23c0b987680402230fdcb480402210edcb480401ff0dcb9480401fd0dcb8480401fb0dcb7480401f90dcb6480401fa0ba96480401ee22c09876480401f30fdcb380401f10edcb380401ef0dcb9380401ed0dcb8380401eb0dcb6380401ec0ba96380401e01fe09876380401a30dc85380401e30dcb4380401e40ba94380401f6098743804016509864380401b41f209876280401b9 (cond (Nat.blt j 4) 0x1012dbfb61d641012d3fb21d641012cbf721d641012c3b721d641012bbb6e1d641012b3f2e1d641012abb2e1d641012a108ffaa1d64101299087b6a1d64101290ffff2a1d64101288ff7b2a1d64101280fef72a1d641011f8fe45bf2ea1d64100e9fb729964100e97fae9964100e8fb6e99641006e7b6e6124100597f2e952410058fb2e95241006cf6e615241006c72e61524100debfa9d524100de3f29d524100ddbb29d524100dd3729d524100dc84d72e9d52410118bb21d524101183721d5241010fb2e1d5241010f0edfea1d5241010e8ed7aa1d5241010e0ecf6a1d5241010d8ec72a1d5241005dfb6e60e41005d7b6e60a4100487b2e90a41003ff2e9d0a41003f72e9cca4100e97aa1cca41003e72e90ca41005a72e61464100ccb729d464100cc03cf2e9d464101083721d464100ff8de7aa1d464100ff0ddf2a1d464100fe8dd6a1d5064100fc7b714c6410039f2e9c864100dbfaa1c864100db76a1c864100daf2a1c864100fcffb54864100fc7fb14864100fbff714864100fb7b7148641002dff2e94241002d7b2e94241004976e6142410048f2e61424100bb3fa9d424100babf29d424100ba3b29d424100b9b729d424100b9029f2e9d424100ed3b21d424100ecb721d424100ec32e1d424100eb8ca7ea1d424100eb0c9faa1d424100ea8c976a1d424100ea0c8f2a1d4241 0x1015fd92e94a81015f64ee94a81015ee0ee94a81015e58ee94a81013b64edd4a81015d51ee5d294ac1015cd4de1d294ac1015c659294ac1015be19294ac1015b4ca5d9294ac1015ad1c65ce94ac1015a54b61ce94ac10159e58e94ac10159618e94ac10158ccb5d8e94ac10158650e94ac1014fe10e94ac1014f5d0e94ac1013fe1e950a81014819261ca81013f98e61ca81013f10e61ca81012898e614a81012810e614a8101294bad90dd4ac100bdd8dd50a8100996e8b146c100ceddad08681015e0ce5dacc8681013a61d2946c1011ce152946c1013961ce946c10138e1ca946c100cbdda90c68100cb5da908681015aa1a8c8681015a0ca5da8c868100ac590dd46c100abd909d46c100aed8dd0868101580aad91cc8681014da1d7282c1014b54c7102c1014dd487102c1014d5487042c1012a61d2942c10129e1ca942c1014a92961d6902c1012f8cedda94c28100a9d8c5d42c100ac5885d42c100a8d8dd5028100ab589d5028100b9d85d50281010a49f58dd482810109d0dd48281009e58dd08281009a591cc828100af585cc8281009cd8dd44281009c58dc8428100cc885950281006f7fb2e9641008afb7261641008afb6e61641008a7b2e6164100fcbfb69d64100fc3fb29d64100fbbf729d64100fb3b729d64100fabb6e9d64100fa06aff2e9d64100f986a7b2e9d641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101adadb694e8101ad25b694e81010fee6314ec1016caa6314ec100fa6e9f14ec1019c6a1f14ec1019bea1f10ec1011ce9db10ec101a9ae7294e8101a92db294e8101a8a5b294e8101a82d3294e81019fa53294e81010e5d92e8ec1010ddd92d4ec1009965aea0e810098e52ea0e810098592ea0e81019c8ffe62e94e81019c25ee94e81019ba5ae94e81019b252e94e81019a992e94e81015b25ae54e81016d65ae14e81016ea5add4e810198989e1d294ec10198259294ec1018fa19294ec1018f0fe5d9294ec1017fe1e950e81018819261ce810169592614e81016a9925d4e8100db72eb94ac100ef6e6394ac1017cea1f94ac100ee6e6354ac1017bea1f54ac1017b6a1f50ac10199d4f714a81018961f694a810188e5b694a810188653694a81017fd93694a8100ea6e6314ac100cd6e9f14ac1016f6a1f14ac100cc6e9314ac100cbee8f14ac100ef5d8f14ac1016d6a1f10ac100ca6e8f10ac1017b6e7294a81017ae5f294a81017a61f294a810179edb294a81017965b294a810178e1b294a810178653294a81016fd93294a81016f6cf294a81016ee4f294a81014be4f1d4a8100bc6eb150a8100dc5d92e8ac100df5d8ed4ac1005f65aea0a81005ee52ea0a81005e64eea0a81016ae5ee94a81016a61ee94a810169e5ae94a81016961ae94a810168e52e94a810168612e94a81 (cond (Nat.blt j 7) 0x1015e72e7aa2c1015dee7b72281015c767b2e281015cee7b6a281015b767b2a281015bee7b2a28100eb55a767aea28101dbd5aee772e281015a6e772a28101d92e761da81013ceeb29da8101d82e721da81013bf2ebf96c1014fee63f96c101ca329ff96c101fe1dcea1ff96c101c9329ff56c101c8ba9ff16c101c8369ff16c101bfae9ff16c101fb9da6a1ff16c10149e63f71681014b6e63b56c101bdb29fb56c101f9b61fb56c101f9321fb56c101f8ae1fb56c101f81ceea1fb56c1013f7663b16c1013fee63b16c101ba369fb16c101b9b29fb16c101b92e9fb16c101ed361fb16c101ecb21fb16c101ec2e1fb16c101eb9ca6a1fb16c1013a663b7168101eaa1fb71681013aee63716c101ad2e9f716c101e92e1f716c101e89bf6a1f716c101acae1b716c101386e63296c101a9d1b6e9b296c1011af2ebd52c101bcea1fd52c10119f2eb952c1012cf663952c101bb6a1f952c1012b663b69281012c6e63712c101db21d7712c1012b6e63552c101b8ea1f552c101ab65b72d2810128e6371528101286636d528101aeea1f292c101cfa1d7292c1011fee63152c1017caa63152c1010a6e9f152c101ac6a1f152c101096e9b152c101cca1d6e92c101cc21d6d52c100ac65aea1281011be62e9d28100fef2eb94ec10119f66394ec1011a6e6354ec1019ae5b72ce8101ae2df694e81 0x15f16af0bb061627550fc037295c1524b97c53b047fdbfdbe4da5cc5076a723721b96c53b048b2db21ce81b6ca73a04183b7295241edca5090519bb69cc24173a540a049a9ce950a810fdc83805b06b722b97c54b04dad9e4cd58e54210905086942c1dcae54b060f290a8100d80cf2e729da810fb96380407f44630a75f30fda86805a6d2c930fdc528043f715201b97dc5b04584025d4d0100975440425d50a01097543805b94cbc43350fda76804499683b150ca41730010e1d8c3f6a5a0107b72c6e557dc542109065ae1ce811210974218043ee592010fda74804bf32a590e4163f6e733100032a18c147f52d4bd56a1b14ec167a010d55e403b729410feda88043f729e010fdca88043f72a60152447612c7614e64b63fe26c1b40fdc848043f721a0167e6aa300218c8016fa4085d502810ba864807b7150241864c53b045c45b5add9a610f14ac1421750b042ea10e01098421806a1314ac10108d2e4cae18f14ac1edc5429042ea18e01a86c54b06a1b14ac16266703243786ed016ef727fa2c1016dfb67f22c1016d7b67ea2c1016d7727ea2c1016d6e7fb6281016bf67fb2281016c6e7fb2281016bee7f72281016a767fae28101697a7f6e2810169767f2e2810169ee7faa28101696e7f6a281015ff67f2a28100f87b7eea281015ff6e7b22c1015ef727aa2c1015ef6e7aa2c1)) (cond (Nat.blt j 9) 0x548d84fb16906d34c009863204fc8ada5b2a0e817f07a70ab0acdcaea5b0403729541dcaed5b058ea5a950e8139694192c327edc5439058d0a8028c1cc192977a12e130c86e53b041a13ac18650a358fa771f94ec10c732080404fc4f013e06200ca960043f724e014b863e77e3ea0ab402b04a9155600b963405395dbe4f21ca81372370edc75090771fa96c1edca519051ac03fa95414280b93108051fe4f1c8681626dc7e52b0406f8061dd2b93c003b728414e563363f6af6bf6fb00eda570403b295c15001d8c8413bc3b600ca760041f43f71da01edc732904031d4c010fdc538055ecb0b96308042e58c6016bf0780fd0f55b55635274b143b3ebb4c873a042d0c42014210b9643804e9037a346eb3c872a055a405b00dbf8f0b80b6421804037e1e842006b00ef658f14ac146e0fdc9680404784b65fe62a7a573e73c5f25f62687ce06394b801c0180186e5b54ec122f733412832a50b04029cc9c10b5721a50b047d9c9090ee0e62ba4a25ea684d94a10f02e5902012b176100b643406db6a1281b6c874a07aa10ca411bbb6c843a05dedc8429042a405fe23c552aadb2a0e8122372700a832506086942c100a832307b728ca413e0e950a814665ec62e06c00fb96406e5f54ec149926086817250fb641804dbad9328ec1b6ca74a04672e46e37835a98d88194f4114804777a25e5 (cond (Nat.blt j 10) 0x5788eca7e54b052cc19a283ba72a07f9508241ec5421905e808b2e1f152c12836e1ca0100192e567061d12adeb4186c4770dca76805f91eab29d086410075430061ae9d281183fb2a2015bb29c864146f717176ff2a2814888bf950ca41015e18a910fdb9380419a4ee1ca8156a015e4186847f7a10642108041d0842010942108050f10e90e10a002ea18812c2590c20177aedba519055bd0dc842814a81e52e1ca8171584057000dba840436ea1a01190f80dbfecaa055a0372a1a0143b0dc86380436e18e01c86e54b076ffb228101ad003b2e94152b56193ba72a046f1ce836e50e01cb9e54b040062b418e46a56a712d53964b009863605f99ef10c861be0f452e520133130718d96a03f6a0e010fe46713da83c52b04888021509410f61ef67b098543804182b0fc00182c061ec36e58e0100b963204417f0bb0fdb638054b9406b0018286a167d6a929d941b07061dcd0fdb868056896814f93b05f02e1ec90e0183d2264818237ba5344f60696706742e60ac0fdb648041962065903b42f6d9314ec10b5b6ca84a042b9f87a9d0ca410a41327380a50a723e1640e10a612e002db2e58ca412f6064fdff76ebb16c166d019d1ffc03fb298152300fdca2045c05c93b01d03f6e5a012bd0bf0b02d287b714c2410018750f566f67b66d0fedb68043fb6e2010fedb98042a003f72901527 0x10064326054a01882c84a1eb82d6e1314ac10db8438040425423061e436e59201574069a73c52b040eca7419042a148d08c18b9001870069c9d060f81a7471898a89ed838001d90441061c401d08401061c93a8fe818784ee1ed062d06da5ee1528197ba54a05df0a9967a800fdb94048f76e3f96c129ee8006d5fb06e0dca848053e037210e01733060d428803b2954173e068bc372a0e017b15e1c84210904188021d09810ba7418047062888064f1dc9de0dfae1f14ac1061ddec42d41fb21f90ac1c87e54b07f90842411a7ca5fe4b045c804e807362c06c4fe1a500eec193b6e942414ee1a41a300a4325076eb952c1300060941a3b068e425908601eca5419040315094196ba74a06e5b152c14e40fecb9805fc52b54bc6c0183997dca4a052ea1a950e81eca432904186e96ba43a065ae9ce816342ee73a421a061a908681e54320904182f062852bd5b4076e062bc80872108055bc01c840810972108041875061ed1a52bce0b10754b95bb0740fdb948042d018fc0660074211056008741404c9005bb0628820670710600178018a74ac00ba760056061fbb6e8ca41061fc18a100edba5056bc0372a181578062a52991f0186c7d247853c2c3f6dda016c02ea4c0146c47207193b742a07b6e952410a4edb7519069cb146c193a542a054efb71442411edf7152810019620615a8272)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x40076060b819fa060d9fb01b265a606a9419363418c03ae59010eb9638056d81b2a064f03ad8860146722d108cb72950241fdca54904aa9bd5bcc41807e6069a839d212eca7d54b0470eb872806db29ca81ebfdc8a047f7f7294241001a2e7f22f86ecc87d54b04a8bfb5502412b7215024133f3006aa06ae43b714e0106bd55d41a7406495eed6a418ad066e1dfdbc5a9c5b19cc9f803b729010edca98043aea0e017a40eda83806a5314ac120a84627e06390ee8fb355084241fdc540907fb15024109854280483622400074212049e94f81a36019f41a31278062f49d89dc3b7212010b942180599ee7b21281ebfdcaa043fae5a0100187f00c864505ee85bd992db721281b9dc86a046e06d55c00d9ec84a04ad03650860112f94ba72a040a64c52b0592e9ca81dbeca6a0436d90e010182c01d0c841755bc18710e97e50ba743805d0f14ac13b9067f4187b0678c19a900a8645054b0653c2be0edca8804c118d76fb2a28162072823e07596b874a044a84e54c4b02a1b1d2c15270ba7428044ec3b6e5a01fedc759041e41ca1b71d2810638c1b94b48dc3b618e016feedfca8a0407f02dca0a234236000372a101601ab9061b02e7b29442416fb2312330c776d2321394ac10f00018bb069fd59d8c4193a0dca9680530ea2ac2d59019ee060e88c090dca74804adc9c5ed4506384183b 0x5ef9fa9c99ba01b3637e09821080454a33322bf150864143642a00fc85504e9cdcd1edafc5b04cf81dc1cc01fe06999c84de49d1ee5b8c1a646b9005420704bac1fc1bae63c277064c81976064f06d07a96c74b06a5b152c1fc7421904cabfb150a4100fc875050b5084dfcdacfd491ccdc1b001f7068fdbe8dc89b5ec9af1ca9cb8b940372a4810c3fb6a60133a49c99520fe0928007663326e0f0edfca9a0419e5b69d28196dc74a05b90390de1f81098000feda404cd0c7203ecf6a0a813f1a82c51b07fb1442410003fb704137b375fedca59048c1b8b72bf96c100feca504cb18dbf95086416f52b0365363b3ca42a043fb6ce010dc963807fa908641b3d872a065b29d281d87ea4b05d0a946c1064dc0061a8186c06dbbfb29524109cecfc57f41835065e41b24279065dd7849ec753106c06594000edca60419e60b5068cc186f00eda82043b6a1a0100eca860418a01cab4aa8183008bcc0068bc186b0ab59b064fc3d418a3ebfca8a05fca5fd4b0721f50ac1fd4210904073272a7280a6061f966c0060b4183d062f4183f069fc9bee721ce8122a065b0193c5e600eb93404c2ef0ed96380445ee00a754105f95cad9d4ccc9feda549053d80069b81b3b5e922406ba8906196da54a04fe0cc3fb694241edaf54b04029d40c126f63996da42a042e58860101bf8f89793d5084241) (cond (Nat.blt j 14) 0x100fec550418e3062fc47a10eda96d52b041ec026e14ffc187d068b41a9abc1b0da8e853bc19e7001af27a626d068b19e088c1ab77703e81ccecec89b863fe26706888e8834702018382693a3b4da83a04e801a2d37e6ab12f0019a22e26e8666281a2667006680720ba01a2c6686aa2e50019a106cb8ab49acce0b849a89068959bc197f00edca305e80285d88cad33ae0e46e66fa6642b249bf039870a3063778062e0fa0f983b6d8e010fedb4804294a2ed067c361f94ac1b6d874a06d361ce812e106895985a8caf80065e8c95cf01edde8025d8c41067f599c19773ab23b07b062c6a5b94ac1241fe5b2a0a81c96e52b065b29ca812ef38b9019e7c87e52b064f2086810dc87380772394ac100ed8b768001a601fa6776352b2001afb2373e827e00a751304be1cbc1b819f5499dcc90ab018e5065adac42e590a0138df88b81b81c2a5b952c12fe301a306fb6a31c032e4dc10fecb38043fb24e013b2c96e54b05cfc1bb73faa68100196300a96450650a946c1b3c942a07727952c12a506816b06b0668c1b4006bb429019e82f26bc33c0a60668840a706736c001aec2283b92ea0a30600aa3b30679c4669062ecafe5b05cd8188e98e90bc41901941b2314bc1aea5b290a810a3001ae900a754305e94b94ed402796ea6be2f10a522306ed19889f41ab206ae019ff06d8c7641a6b (cond (Nat.blt j 15) 0x41a781443ec068c84a836ec6fa12f060e1180006df04cc18e513143f004e41a7613512e3f812b0018bb060b52a4fa5bdcb068bc58c006d904dd14381803729441064c419e132a069cc1ab077b08cbc182b11bd40061e1c890ebfb6946410019a63419be06ab41b6013343400dc855041c616ef32a2acf2a0a813257762af460064b3721c864100dc8730418644a006f81eb9dcbfb550a41fed5109042a803b66141dca5109044daa0b546c10fc068850bc3addec2dc0066f01a66060a1ef9ba04eb715086410ac00dcca941a646b0066e8285b99c23b43606bbc18b47ba103fb2a6013ed4a9081aac06d6e32362fe0aa01cd818fa120340370066dc406ee0206b063c4ba933f54ab00192806cf512a1610c9ed0183c06981ab08dc1f5b889f8bddcd819b6101b36070c9bf1406d1425220a7067e819e00ae23800ec054af27e00192606cec1b343c5ec9fd6430068f9aa88d41edb809f0bd5cd048419b400cba57056ec4069e9d941f419c18650a1453fc032d4dc13ad00c5435052ac9e807ae062a83f419b072e0f86c642276e103be5b69ca815e5ca72109041ec1a22063b97b803b90a6461a96c52b0418ec01e9d2ac03b6a58106193fb7142410e85e996dc72a0419fc721c50b040272271068c19f0822706aeddd0fb0a42206280cfcba019a63b62c2b81b6d11bb9a1d9b1c911d11881b64 0x403729c417fb06cd01c70b94c53b043b6e52014bd066bc1b3400fecb4041828192d947fc06491c91ee03b21920106abee1b14ac10eb8648045b86b138f21b54ac1065c80060e41979071a01cba068d41abf064bc1837a84c53b05ec901b20eba848041aa9a63c52b06a5314ec1060e46f50e02e98c6010eda94805ffff7144241433a9dc86a0618f146c100182f065cc1977065fc1a372bc6f5cb8642905ec802ea19010eba86806e72a1a810ba64380418281a30edca68044e46f14941969062f4037148c106bbcadc6c07062d83fae1a014e54e32aeb9ea86a043fae4e01001a220aa06a99bc01a2006de85b4d88bb019fe067067a0196846e71850d7680b46e606591df85a01d45f8182228236337506ab0da1ca9ba0d94006dbc19bf3617676e506ef4ffc5b13067fc2cddf459cbac19fd3607a52e4069fde4bd7ebfed520904180a13d069c850707bc470a84d52b06a0f54ac12eeb4ca83a04d8c1aa76e372536000daf69c8424113dc8eda7a040066e4591e067dc1b714654c40ab064ec193f3cb77513f06c1757f946d3b01419ab42b1877b7feca509042901932367c87d52b041a690019b606db8585b46240eb41a7e071c1bf8ce5946a1c03b261410669d09c3b258e01060d3b2bf56c17b1feca519043f1bf3f55086410fd167068cc0067c04ed5064d81b6843c286081e01a746be))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1dbea86a0419b0067983fb61a0126f0db6318041832060c190e146c15a10d9621804250c420194d873a0767aa1a810fed94804056106cdde8c3b6d4a01195d2e769da810713aa17800dba5105b919d81b387b406ad83b590e01773edfa86a04006aa569c1b3177d13106cb5e4f91bb537a73dc2b05dc01ab27b0581b3484ba73a0652e9ce810edb84804181695d06d016881cee00b5425041cb6072b01b2b777964b53b04bb96dc4b041b31115ac36e9da012b600dba5304dcdde4df01aa716a7631b17e577106bbc0062815f01b267720754f445dc06ed5e01aee96db54a043b6ea2017e2edbfc5b0418ed46b173561001ce40728c1e41b2276e06dbc19e4067a04cb96429065ae952812af3232ad066e95c8e2c0070841a77069a41be506db019e50760ff06bedd941aff76b06fd403299441009764104026191812a743b472738069f01a1df00210c90106d901aff300371954100dc75504dcc3b714a0156e56a566b9edc6a0501ea066b46843ae9da0194e873a0419a3065d43b69da014fa734baedc5a043a50820106af9bf9bf054baff6a28100186a073a419c19b24e806bc1cf0ff819ae07e066a81c796ac2c92803721c410608c18311c3fae5201b9ed86a052d41ddf841ab90d1a91a018a18f54ac15240668004b76d3eea1b54ac10630019a706ba5cd419ab3f70668da943b71da01 (cond (Nat.blt j 18) 0x106ae8e95d074ddda8cecbf2e771da816615235c298b0064320042c81bb007e07f681aee06bb03a0da6e5b14ac1181d035263bb524067ec1921061fcee81c018efd9ec86a0407f37e93ba0819f9526061f41b75015c819e6062f8187c06dd039c190e94ef169b21b94ac1068dc0fedba5905e00fedc50418f80678018ba0f42bb061e1f901801b707ae00d00ba766041d6432f06e89fb8de418220f31c3b6dda013f600edb9404db88d42dd0860130632a2b064dc52a04aaceb81b018f2edfca6a04006df1fa06075074f8ca58c13c8dcc1cfd14c9c1f5998932a3230d96308069d314ac1842a50b041879001afa7b83a8063b9cb8a901b621610018f1074e4c901d2006ddc19b9062dc18b55e9061ace90e881b637e10b686dc52a054f0ad48afb7f2e28196dc54a05d2ff94dc53a05ecc1b7706bd5fcc006ba81a3a070e018ec5e8136068b81c41d340e917206db81d2e068a01a2a00c542107b708424100fca5504ba8037109410630732f94e41819b05e05b0576064e8186206b37b53c06ce9eb81af07ee06dc8406c52886db52a043b619201012cd45a994da73a04006b856cd6fc5a41b657af06da5ed41893edbfcab054a0ed1dc1de1df867a806ba9fa01b6c6aa32500db942050531066dc183b06cccc771d9ea76a0436e19201569dbfea8a040062f56b41d3e4b30eca86804036a1881 0x5098186006ef818b4060c81f41d2a32e3a456c065801936064c8cdd6f0aac02a108c196dba4a05eb007a956a06ef4bbc006889eb8183e0719c1994817a91e0192c064e9790be55a80072dc1ab906da41b75073d8196b007642104182c06dc01b66060b87c01bec06fc06d01aac7ec06ba01a20b73c52b04598183b42a06f9519190718019294f2064ac196f4fd2ab06cbc1aaf269069ff72b94ac140fd01ae4341bf2061b8186013f09643180699394ac1431750b04258c4201181bb44b164ca72a0437190e01dcea86a0773fa9a81064d80064fcfac1abb074d0d95d952dc1af50a6db8e52b04bd18ee086814be06cdc0060a02d652e1ce8116e1f28ac14a706ea80072941b37073909ec1bbf060ac6fc1bbb3fa060a5ffc1ba706d8418b1060fc260c420106f882c4c00a732506e329da814a306cba0edc8681cb7e52b076df94ac157f94db73a042840070c0890192942c0679c18233ae37c3251d3e818217f733306ce52a8183777106eec20aa1019f906e8c18ab001af000b984704dc81bc1af7341f8094b863a042983c818f3063bd5e6536e8e8107b00192b7fd3a8070f10983fd4b0ef8f854a818ed068841927767062941b7b17a96ba72a041d420a306ed0183012164036c0693be078063cc6001b26069d8192806eb85c81a6a7aa0ad075c0495fe86b81baa071f81ca40b6160428)) (cond (Nat.blt j 20) 0x50fd0f118c44b06ac6a842d466b9da86a041a31068f51b4e43f06184d81aa50803b6e1a013ed4a02aa0019ad074e0d436071f018b306ed4187343906ca50dc186f06ecc1ba9061c50e90f036590e010096430050d81c72130077d41a2f1a8070c41d270698418219314ac10728d1a037250e01060bee5314ac106df8643e2a74b64a323a062f87076890be5321ca813fa26d065ec1977b82c51b04ef2536e0a81065bc3b650e010a1001a3906895efd0dd44281075f0fd49a09f4006bbc1ced06dfc19a1126077ac1a2517e2270708c186d070d41c27061cd1881bfd1eb073f41ae3076c81e81a3758b2a03640a41f53fe064f4031d40c1a73c50b0483b00c19795687bb46217343206fbc2f87d45859371ca8173c070a018a41750f23310a80018f706fbc186f3fa43337f061b4186306fac1ba5063d418a30660709c5072c019617b783a721a047ca1b71ca810b60ad0658c580036e1cc10bc003e03c81b3f13b07a001bfe0f56e807098c42e5e8061a0acc1be626f062f0cc8183a06df8006dd41ae5073cc1bfd1740778419fb0fc070301c7027cedc5419041a2c1e006ae01dbe1fc06fe0186206f891c4c0713a76e63ab061b01abc1c19364ff27627e06ab0186e00e5425041b7b060dc18b906f8d2863b52b04c5d0828106bbc284fb42e10860106ca36e3952c101b80406fd818623ed (cond (Nat.blt j 21) 0x419c1e6e063f01c7c4f62601f3075b08b81ba81d2b018e6072b00190c0810668c1bfda864219059b01cbb063981dfb191b4aecfd44b0248b3b1072b01baa077ac18a0069f13985cc0743c10b0550b042c106fdc1977062cc006ec01cb76ec079a018f606fe01c76063881a72068e019ea064c818f8077df2d5086414018bf5f10729550b146c14672b5065e8197c00c5103041a7b07294400db985044f9ba9b99ac19e03ae18e014726391a11e701ae9b981ced2062bd6ae105a52f05c418a286ba54a05146f00db93205281812b129672001ae96af93da72a058e96005a44921b6d52811633a9672624001b2f4be41aec187b4a0174177163fedc10904aae9cb706c11740019e0070981c66068a018e8079901f5af01d24062c91cd22f0101a6e007621104196d4214230962108043a8186807099fc1c990dca952c0a9d2e40066f5ae448cf470469077901a3f063fc19b7072901e350638c1be524ff03f019a71250c1be37254362a46ad6a74af0fea86804b1636663040fd0019bb46e0728919dadcd1c3e9acc4856f018e106f8c01d0c941062c8fb836590a0109642080509d44281141df71a893dc52a042cc6003b6e4e011d0edab80066cd1981c7a3f20f22af0fb6a367d12193d872a043fb64e010019b01ad070d818a206eb10071fd0e50e90ec18b6061d0187206ee0643d06ed81876 0x4f07390193053e4bb0af07ad81964071993fc1cba6b63fa4f4460064b802a190c1194e0506595881e9c41bc0dba638041b247a263663a742a040076981ce053a4f0064a90f0b0ab4fb072d9cc85200064ac1a73069bc6e04001eb0064f81c603fe06f98ff595fb065801b3876a067a3fb710241072a419a316800fcc1bec4ee08193e5b1069d92941c2e063c00078f17e2eb7152810c0114cc2901eab072e50f90d0fa81b71001eaa064e01c3a06a510fc1c2a5e283ba42a04006df81d7c072d819225304ad076989a01be20a107aa019360a6070e08b53c41cac27a073dc185aa13990c81920741ce6066f95078dda44fd43f618e0148966d3f50fd96380458402590901070111b019e967d3ea07d4e500fdb84045064fdba5190430018fa0738018fc071886a52ec1aa6067c0c066d99d81b3207a862a51b064f618a81012f418f7079fc192d070bc83ec00d8632041cbc066d13073b418f84a36aa28ca138461a54b7067a881386720fecb88041d43fb58e0106f93d642a075bb1528106ad00073a19e41cb7066be1b7152813e50dbe10fd1dc19bc06fe0ef6e1b152c14b7001b6a4f906b6f63e44bbfca7219040075a01ca2063b92f41c78064915dc1aa0068d81a32068c01cbc1ad17b47d66c141a418b44b9ba5ec4b069cb106c1fec4109040467137062c01a11001b65075cc031d51c1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14e03b40fa069d12f869c3c8006fdc032e9cc1141c2607c8019ae072c14fd5821b29d2811723b14f51c86f393db72a043d80078c0cdc1d2b065dc02e9d881070881d6b0787f44b8842a51b04eb64ee10a81073893c04cb2df952c1db7e54b041c36b87ca4b041bfb6eb12c3ba074d65b6dca81068b01a2ab72c51b053c000789db0ed27907488196e077e1e1419a436006df0031d50c1068ac1ced098bd3e01be3623001e25065b01ab41f933e06ac81ab06f2436530fedc5490419695744364e8531064a4007791706ee01cfe0e968196a539073d01df4079fcae8fd8ef989ca0fca768043f2a1a010fca8380419651957bb3e34eb1f46ed431155c0ba50efb73d52c10f5421c50b050e019ed86dc42a041ce4010b92814a4180007ba19a93b81b3806cd909c0077e81ef00e026c073d41961fca51090426683783b006cc10f1888f801bb4001bbb071ac1df80be5fc3b32f3073bcc06eb41cf32b706ebc18ef06fac4941ee526a064fc2d01cad00b7430041e22778071b8d6204e90759c1bb406ec8dad7d772bd52c15663ad5fb00cba410419e463ba42a041cbb0718e1b290a81b6ca42a0436d88601dbea76a046b3a9fd52c1064d373faa2814fa001dae0b3073a01934523072f95892fd311190506c901a7663c065aa0e9d0a813a7ca7f54b04006cd41aa76390659c1c7f6227a7001daa 0x1076c41ce0065c81de54fe06d981ab0064901a7652007b854f41aa607b91ce8ec109402a084c13e0067cd2b17904e41aab93dba2a040067b4182f07a841ced1655740984308041836066f00072941ae5077d81dac07cf419eb073b4b4fa0e713a5725762819b52ba57b06d9c182d0689c1d77073ac4b801d08041069a01be808196c2d5ac5881b782bd070a11b0b8caf9e80006b8c19b35792b81c1db60709c4c1cf41aab085101aaf77d46b2e22bf27e27d001ae2066c8adf7218ca416e072b06dd4af51a400edc86806e7b21a8106aa8ae91980074954841ab706ecc5c81aab6bb12a0f65391fc06a9c4b46e80071f01abc00cb985042f41da26bc5736bd73347706dc6e4f14ac11274f9477069d8007812a2fb07bfc9781d7c076801f31066fc1ce12b6074fc1ab7069e41a7700dca73041b32072b01c28070801bfc069c819fa0ba4ed2ae0ac066a03ec1d6e0ee06990bdc2c2cf218a8193b862a043fed541904b8ddadcf5c9cfa0ac40a86d54b0721b552c17204232ae001bff072ec1dfd581d7807012207ca419b72ae074dc19a32fb29cb59954b8e2a8076b01ca706fe41bf75bf070bd90a946c1079d95b41b663af6383b000cb523056a9484bc4ec5980b009762104026189814ef3730678c1d6553472a510a04032e1c41069ed3f81a793c31386aa0709d4944981a7f073ae4f6e0a81) (cond (Nat.blt j 25) 0x57b01a26b9ca74a040067e81ca6068b81a2a06c98196807db81c6c071a898c18227ec963dc2b053b43fb65a01269001e75458981df8077d81a2f0689c1a2b067dc19f9074c41e670728c26297ff5bf072d53ac196506edd5a15ac1bbb066cd7ec0079d01d6e077d50625068a819f6079981c7e06ce18e150a8106dfc1abb068941efc077d81a2d074bc1df2067c419f706ef5c9d9b59b8193f0658c186900dc96404fb16f18e610a8177f7294641423edca219041a391655650b6210806e5f28ac10db9738041ab65f900dcb600445a85a9b64c52b0419e00b64308041d235ac0190a146c107900b6424057a0007a901e75075fc19eb0b807e077801a4206884ef41b6106ccc1fc1b3106cbc1b2d7714b52787691220a15f4001ea206807d076fc2dc5a41f702f5075f819ea079d001d509413397d3077c81ced070fc19af065fd15ad0679c1dad06a94407ab4183d2765b456800a7215055a4706a897c4029d44415a3001dbb073a81f6c067e81cfc0b8060fa4ee98a81075e419e3076a44801c3b065ecd06ea419ab077b81d33073e55c52b4a0e713600a6213048097b41ab45a05720ea740078881abf5a8066a52d3fb7146411f21f34b4862c51b0698b146c106aa92cd9b8eca6a0403b6e181001da1066f49a95f01b6706ac41aaf0ed069ddcdd4f819f5104ed2b87f52bd2c00070c81ba0 (cond (Nat.blt j 26) 0x147f728072e99e4197a543d52b041ebb062cc7431a50b05fb6ca43a05cb8007c941d3c1b1069a01dfe737077e81f30069c819240649818e4070881cacedc4329041877061d5cd403b21541062a81ee4074901d227aa0984318049fdf9ffb10ca415018f4da5ec4b04197100196807788e099c59bcd43907ac81c324137ee062f81c74498ec00659c1de1351d025374387ed3c18bd071cddb11061ad8e80077801ce007c738103b61ce011fa00edb840404700658c907c9c1a41e61f729281ca43109056a4313c062d4f8d6a8032940c1300064cc1eab0f5261f714a8166e06ae2e97712c113500193c076d801d0c481301ded06166466242c07a96db61ce81317540a040215014115dc81cee0def819a2062b81ca6c54310905bfdc8c01c1de806c91bb5badcc6942c100182cd87e54b041c71e54310904ea2db150e81001eaa072b01d68073e8ea16072801998ed9d40258c8c1068ec1a3f068ac1a2d963b52b041a2807cc41af0074a81cb2076a0193806db01bfa581fb8441e615f200ca962058ec1afb63c6e443a00dc96205a881bf073a071d1ac81aac450e82841972061f0de01c70639821a0553bb421850b04606bb98c6d8f54ac10b6310804207ba819f82641e4001d3b3b81f10b64318040065ac1de1072fc36e4c601b97c52b05afcc65c82816f506431080419f1439821a041d34 0x440a0fc28207b45d0066f56e5ec41da10b9720804186497da42a04f0018f0075801ffb7b77b97b097da54a052f01861075f5eb57b96d76ebf16c196b843a058ae90f706c106597eda4a05fac1d6fb84dc2b041824001f63581d7f4ec074e43943d4500da8410490a0b81d2c074a0c8c18e81b93247c8068c0307fcdebeeb6952816284b44fb00036e90c10a0c49fc42109041dfe066bbb6bf12c1ebafc4b04183456f001d31060f59ed6ad69d8881d73066adea0a001d30068801a22060f19e80372a0816205a5066a435291bb63d52c1075c0036106aec64fe075bc03b6a10101f9cb98186f060dc1cfb067ec07a15241ab16b43287dc42a045ac006ada1f150a810711631a507006c9c007db81ab0066b01d260b207cc01941aa6078f0025d0d01681d656b42e0065f52e3fb721641074f0ce01d6a5ef4900a0c8180d0da4318042e90c60106bb8347ffeda429053d81cf10c19f106cfd9ac1e735f200282e36707afc5067c01a419f266a4285f1079c81b3ef543209050cb142c113f0dc431804007fc81cf02e7062b25f715281ba4dc2b052fb150c82415ea06cdc1e6b0290f14ac107fb41ce72e2474a43dc2b0418b801b1a5ee90e81001a73078a419a187c543a05c12e17097dc53a041aef00183d50c42411701303f797dc43a050c7142c1001f34069d818c1e2407807bd857f86a1729))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x402614d01001fe90096534040078fc01d90c41001f7900a972704007dd402550941001fbe008542004007f8c58c007f8801d50801001e7c278004f41d6706ccc1eb9070c58d83561eca5409041829071e01c6a061f1eec4001fbe07edd3dc02a150c17ad0609d6cdea16c81bea0fecb680400a2c57e8287e06d901ffb07ab0287c631075b8283f0042105044dc19f5067aded0377c10be7b15082416697a9071a01d260608c00739d0d198c007edc19e80a1e15b9de418262f61ec667065c80133074f4025c84810c19f07ee630061d81ce4070d9ee81b2496ba42a05ee01931001c280709028a007da01d7e076918b81dbe6ba1018a06fe62653442f06c89ee15b837290a01ecaf54b0407ae7ad5257b506bfc1d3b56b068ac6ec186bb9ca42a0436e486010365fb16c1061c41c69065a5ef9f900070c86f41b28566018cc1f3d1274fe009643405da1ad17b17c0007e9c4953f018755bf637083d41d6907dcc1981daf6c19e37449dacd7f1f076841fb906afc19ef067cdf881ea963406bcc1901cc3bc283f074f41d3906daccd01bc8f0a003d0287d1244fb061d16f819e2074917ec2fc286c0a1d8287417a843a51b057fcb0620063102041eb8398d18a3290842410aab8dca4a041da60a7001fab06bb41ab90758c1c3f068cc1cfb068ec193f064d42839074dc1d3306d94cb818f3236 (cond (Nat.blt j 29) 0x4aa90d43bc1bbe2ac7a50028ae381ea329fa3b6e15241074079e01f261c1f20301d30064c01dec06ac81a7e06fb81e62060d01fb9cb97549041b330e9219750a0486550281070f6e57292c1fdca409040187079f01e828a70a0f07b96a7b721524106aac1e777bb441d2177f5f1004074981d2c0783e7edcfa8b041e750688ffb72924107bd8193a1ea5ee381aa8002079ddd0a90a4a41d290750677301e95a47bc0e66a307cc418a50a4b41bad001cfa077801d01d20068b01a2e07ae01e3c06c06a00cb541046065073a46dc5071bc99cfc4a07cc41e6d00ca403041c2a86ba72a05c86902c117107cb0006f07acc20739c1927064c41d21062a5ed831b2001a7c06dd01f36002842921073cc1b5f7281e11b196dba3a050dc1a3806fd85881afeec421090402a03e8067a01e64001cfd07fd59dc1e31672073d41e6b001cb40fdba88040072c9d940072c436ea1201001caf0dba838040072b418a8001cac0dba828040072a82ea10a01001df6764001df500dcba104007295cdc007290032ea001001e3e4e0001e3f00dc985040077b4032e9d41001deb1f6001dea4e6001de900cba53040078e402e614c1001de500cba450400778c032e90c1001c7300ba84604007ef402619081001ffa00a754504007fe14c40071b002ea0d81001f7f00a983704007ed1d9400799402dd8c41001fe7 0x41fe10a6a0a0a5c42b01e690a19c1ea3079f423c707ac4c6b06a84ea6322af0688c19fd1686e907ad4e1bc4ab0798c04c29a55f1063ec1f76070803b01f4807ee01ca607f90293e0a69c90a588297022e0a1f198d4e9406cd94f99fc1eb407ae10a41966632081ebc145a04ac4e81eaa1300120a6917c018fa07dd41bff0a69880a5bee1f10ac106ec04f6e97f12c1001f9afd1841cfc00e0a6817b018f607dc41bfb00ca5430401d5008107ec41c7d07ee429a000541070429680975408042881e3f079cc1f2f14287107a9c03b2e4c16a5fed8549052f81ea962687db52a04a8818b41af6bc078d91f800819670050a5dd78c18ed07da01bf200542000419f306c8c1e37fed4209041b32ca5ed4b0419670028b50a2cc2a02f01d3c074e8293c141fe9078f01e386b0074902c01f70107f1fd0037294c10ac06fd58c00218c9c107efc1960078c81e7c0a484187767b4b55fd001d33081e35063e428b2078e41d21079941ee50b907ccc1d37077c42941b6906a844069fc1fb407d941f75072858ac1bf3635064fd8b01b2362e002e01f32074d01df00a2c4193434b081feb064d81cfe0dfa57d0282c0a2cc1aa006da01f7407ecc1bf2072817d58d01b6000a30f0b707cc42937074cc1def0a17ea0c1f757b606f841babb96ca5b041ee807b901e3406cf01ba607ed41c7e07d80aa41b60)) (cond (Nat.blt j 31) 0x1065d81cb0070d818f0223edc8729057ac197b079fd9a40063981b64070d02d90420144007fd018b5070f818e70029740a1d01ba1060a0fe41aed0b908183e2c1d3d6385be07ccc1b6107fcdbbc193e00297306bb0fe01ba0075802861dbeca9a05eb6a5b14ec1074e81f30b9da84a041b3d6e707fbdaf81c6107d94007a901a3000edc530419a5b6dc53a041837001ea122007f84f0a2cc297f079f41e7b474068e4183d068cc1a2d1e4064ac19b50f90668c1a210a1a81e3b07ee418366be009854406db6a0e81b6da73a051c32a0c8241062c818a54725a807ea4a064d4507cfc20688c2e01965448c018ff06ce58bc1fe7070c4007e807c56ec1c240629c1c7e417320a041b3509641080400620a3a41bf706c9c18fa07f8418f1b97dc4b041c2a301ebcb6d843a041963d84ec2b07fb084241001e26064a818f307dc01a7801c0a6b829b00a29525fa064913442979070dc1f7f07f841fb3070a49079cc18b71c6079bc1e6b079b41a2b1b67301700819710669c182806dcc1aad0791b9001eba1ee5fb16c12246b6066844b3aebf16c10d97218041bb50170a6a57d418ff07de81c24101e6e062c829620a6acd0a5d0286a07a981b66730066881ee00609418200a66e7728636002a0193522007ac4036e58810638819a0079a01b640140a6997c818fc07ddc1c2120907ee41ca5 (cond (Nat.blt j 32) 0x41ff40f6fdba509045bc1cf3064c6e7150a811c680016a07f841d7d061901e7f06ba43cdc88183606985c8401ddcc1ef607cb029af064902822071b01b7c0a0b89c01e49dc18760a1c4187b07b9098c29f26e47b30716e6064bc19f017607fc01ca0060f8183f0c1fe0a7421090419792730798c007bd0507ca8192c07b8898429f000db96404ce018730a08428bd07be5fdc1f330c5b56905e0192d073b45e85ec865d02810029317f16eb0648418e87a35a2060d4007af81b1e0a6a43081873074c019e0079b01e76065d1bec1fba064a41aa60029f123c07ff428b570197023b0a6bc1a81928067c4192a064887f419297a7001ebc23b07ff1c0a69d9301eb207bb81afa07fd029ea6bc0a2e01ef42a00a781eac1aba065d1da04982e9086014c19efedca429044061bc28b224292a070e01b68064ec2822b97ca4b041c6b07bf418c18e80668761394ac1063a01eaa066999d0007adc19eb063f17c81d330a6ec8d81ff7066e41d69674060cd9cc1ea906de6a0f94ac13fe07f8818e8db9e54b0418be07cf5bdc1b3194ca72a041ffe071c01f743e8a94e52b058a0007dd01fb607ac8193b0759818f7074b88c41ff248297d3c03b715c107a9c297a0a2b41ee907b8c1aef07fa6e0f14ac112107f881ba40a2a12063cc18e3062dc18b80639018b907ef07b64d53b044064c42e590601 0x1072f829e10ab061e019b60c29320afdb8ec5b056cc1f6f06a9c07b3071a81c6c065f5da01c7ad9ea84a041fbd072b41caf7a8d9ea74a053e41a6001c0ae2ac7a8062ac18b007d8428f507cc41f2b0a79019390a0dc1ca106ec428634429fd7e806bdc1963066c4197a7a5071dc1fbb072b430dba7480430a38c28e1076c01bf0468061a42824072d04a01d7e623066b5d8800a3981d750768c48de901ca90028f207cb81f280a7841b340a0b819c59c282807bd997a507cf819360a0d01c7e06eb8e305a402a4c9c1064a02a8aa01a210a0fc29f97e4064fc1976071cc1fb7072a49d02064e81867768001f2607cf029f87e3064f8197506bc9e8c29bf064d02832071f01bac0a0f818a60a3c01f2c064a2486942c11ad0c1fff072bc18fc061b6e729ca810c1d6a075b81ca47760028b27a007c8c1f390a6f019310a0bc1c7906ea4283b0a7d5f80193b065c81c6f07ecc1ca506bbc18a30a3b41f290a6901cff12e72a12812a00728bb729ca410759ddcc00a7c9ef42838730061a00250c841071f4bc0372a5201276075a000a0d41f330a7bdee81935065b01c6907eb41c7f7a9b9ca83a041d66064bc9e8186407298297b073e018fe274001efb301f310a6d019290a09c1c7106c9c282127507e27c061ec2876062801ee92680a7ddba41dc616e07f945067d45c85ec1931064802e950a01)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1073f05b4287a0a2894f418e17e04428ac073f8282221f8446665ee77152810ee7a377a94dc52a05bc51e4007ffc1c370a1ac1df507bc4e8d9bc1b636710a0ec19f500c742506e771d28177f77694dc72a05bb51d40070cc1cf707fec293707dcc1f6d0a8981b790a1cc2b06b0286d062e8286707bb41d710a1a419fa077cc1df57707710edca3805db5dc82d403fb29010a3f90e83faa5a01076f01ab2a9edc4a06a7b6128107a89d9e10f54ac100dc541045928f150a814a30e00029fd06fa81bae07ef03b6d920163d63e0b011d9d985ec198d988007b881d6673007ba81de607cb01f2806ba01a7c067d050bd1c80a1e8406b881bea0eb9648043b659201068e01b6a6b301eadef14a01bbd07d8c076906af9ea949c282007d881ee096a542a0400a8b819e20a7b5588297e06c88656a7a8001f21069d419ed07c941ae1076fc29251ab0a7b02d867a743806aec1abf073a41f794621419aa0729c1feb072f430eda748041a32069c1db55e80075f5ab2e769d28106fd9da000ee069c419e907d941abd065f47bc197b6aa07dac1a2f006994f01a70067a01f644ff56413084db52a065f6d5281072d03b610e010668819fd071fc1a6b07f8ca072d400ae07cc828fc06307fd81f68062dc18b20b57afcb9540904ac81a2f1c1ef707be41aab7bc069ec1a2b0098546041bb807ae0286873b 0x106b9c1aed63f070c43fb21a01069883b4e841fba0a0e1ec019e0073d019f70020a28419f70e8075dc1cfd066dd8e41f6b07da41aeb63d0698404c29350753380a9f01f62073f01d2e0a7ec28b40a2b0807e91ea819b606698193013e066a41f700c28be070b019819f606a882066dc197c065f58cd8dc1a6000de01ae5077a41ebf069f58c000a4cdea01fa20a5b81faa074d0197d063f01d240668457b17b0073c1ff828340eb8438043a01deb09ed9df9d80306ad41f65001a76069fb21354ac106b841f65002a76073d81f7e066c0292f7a47710a1a82830068903941ef000cc41f3b0749c2a7b76d0a9d41cf5301b83ec6b81f6b0a5a41fa572806a8418287eb7fc0709428b7073fc407da41f6506ae55856b7b6fea2c17ee0a1981fbe07ed81b0707bd81a818418d6901a2287db54a042867002a72073c8906b725069f9fe41c220a2d1fa0292b0dca928041827062ed4a0cb41f370748c2a777690a7c028a10f70a5941fa107dec71828650c02950141076065c4197f222077060dc1de0061f9f841fba006068722069edf9429287f05260f50a58c1f7f2b662a6777e00a1841fb9cb8540904187c06795b73f295024100288ec5fb807a27a107385fbc282506d073dded800630f01a307d801f743260a5e81ef4077f01df807bf01d780a1c1d8930a8b41c3a068841ba006e98286e) (cond (Nat.blt j 36) 0x136e063c818f3b64d52b041d2a36c0a1b818f70029a707f8c1fbd1ec07ea42b01a980a2dc2a3e0a8f08a4432a76656a00fedc3041abe07fc81828081fa2061b01ca033607ff0182366d23d23f0b7015f57a4182b16c07fcc05428b40a8ec19c29690a91360a6901fe007ee8db1ef9ebc1964172074f81fa4061dc186a06e981ff80c8ca7d52b041f7d07dec1af906bac1ab57767ec001fb8071e81fb60a2c82a371fb1fc0a39828e0075901d3033e069841d2e07c8028303a40a2b81c3e0aaf8306bd81ef266a071b01ab07a2066e8ca8cb420a7d81d245704f0002867066c93f4cb8007ed81fea7a83300eb6318058e5c868100297d07ee4e0a2b418029627b7064f41f7d0618c1ff10a9b04bdea01d37061c01fb122807ecc407f9c1cdf99e94cb419e1067ade9d925c86810a2f83ad906010749c1928067843d82861073f41a207b97a17af7ac7ad3f1067acfd4007eb9d066c01fb00a4fded0193a07de82a6906ef028b62c28aa12c7a5074d0186d06df01c721680a680292d5600a8bc1fc1aa406ab0a2019e00749828b8118ec1aa877a0669419b2087e81927070b03cc28a20028e7066a01927074bc19ac3c1a3577f067a5de81867b7da43a04007f9c2a7507dc7fb48424100eda55041ae906a8c1c330a38c19a40648c19a6074ac1b6b066a1ecf213b4ac1068c001e363b07db41f6b (cond (Nat.blt j 37) 0x1071ac8901fe15f000db951041fbaed9fc5b0428210a7cdad4282f0718d7f5d981b790eda8480420a3b0b8cac0db8a98a8001a83a3401c692200a6e41d690a5a01fbd5ec00db851041fe6071802afb07e881c360aba01a6f076b81f720a994197c0a3d82ab0067cc307ee81fb6065e81b72ed8fc5b0418b40a09c19e56e80619c18f6071c42927075c4287f074ec47fc068f001a53a0341c34070f829b60759829650abe41fa00ab981dac0a98c28f4067c41a6d07dc0197a0aab81a3c07f902aa7064ec1cb8062ac19fd0a5cc1fe057f11bb01ca696dc53a041b6f06dc42b89e4c98b0a094292587dc54a041d6e0a1f001a237d281c31070ec29b30758c29620abd81f7d0ab8c1da90a98028f1064e02aa4067e81fbd774061d029f1060e0297057c069a81f6d065dc2aab062a019ee072d41a390ab847e8032d40c13276ea721b50b049a0031cc9410edb72805fce5b71ce8100db871061371ca810a5078d82ca592e8ec10758c28fb00dd08941fe2182939364075b81d6a074f0293f07f801fb006cf9a8020c1ef807689df1a880373142938074e41fe3363075b41b3d07ebc2960224074ec1eff66407bec1aff7f462e7f307bf41e69061b16c00177235369062b02937075b01ee20a4e41d700a1c888c1d3a075a01d7207298ce8187db63c52b041ff306eadba41afd36507be41c7377967f 0x10c4881dad0a2ec36e9ca010ab8c1ca20c286a0a69c29f20768829a106aa41a2107eb0d9c19b67287207c192e0a18979801e03bb068071e4b5b52231c2961076a42ae2068e01ca1fedb859041ca21c29f007680297f23407de81e76070e01cec2029320aaa55a82922241aa7cb72109043b658a0107ea03a818e306fd82a6696a742a042a6906aa4187606aad786136dca810f200188ed42abc068c81c73156bc7f01c7dfedb759048c429ea075e8297907fb82abd072901c66629072898ac282a0a3d81e70077cbb7f2e6815630e296db73a0407829e73b13c28f90aa8030aae01ce50738c1a2e0a6901ff17a8064fc20a4dc1ca1061ec192600e0a3e0207391d3b00aadc1a2d07fc1e9c193e0629c2a7f0738829e6075d829750abe0183f0768028ae2ef2ac2af2bc0a59803af701c6d07fcd89c29e5075d429740aba41fe707f8c1b7f7700c5103b715201001ba17b568eb418e00a78c1d730a5c81c6b071f41c7b6366380a3bd8e41deb5bc5fc006c41ff03ac641c6a0a7881d720a5c41fe02b307f901b7c071c829322a7062e01d7c0a2a81d66083069801a61069a41a6700293107fbcead80a7841d710a5c01fe306deca9818b7075ec28a92428f30abccba852aa0a5840b8edc5a065fb716810a0d0282006de81ab600292d07face9d40a6f41d6d0a5b01fbf06ddca8818b3075dc28a5))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x10a0b02afb072c02b6b07fc82b3c0a4f02a3a285067a8f858d48e41b3e1bf1840a0a003fb14c100fec51041aeb5e4063f8196907ab81fa2062d01a78069dd006fc0026c3ef07c0a8941db50a6d028290d98c50abe073be06cec1cb510287d072b4036e95410639c1bae06ed01b3666513306be86dc1cbe0a1a02974129076f81aab0a3b01da8007c8326a3ed07a0a88c1db30a6c828270abd853bc06ce41cb300db85504287a0acd98bc1caa0acb03f81fbc07bc13a81ab906cc08b829341e1007c09a0fac1e02a21076c429b00a0942af4072a41cb16d20a1e4507ffc1b7366706bac35020fd07eec1ab80a4cc1fc7a898028711bf06c8c00772673ea0a8801db00a6bc28240abcc407ff81b7206ba9a66696db53a043e18f8296f5f90a0841ca75e363d06ff421b206a9018a70a1bc1b0292116306aec4b81fa9004841abc00f9c1d01ca55c29b25e2079c57848b81cad3828750a7f41dad0acc429310a6b130a5b4d63e12c077f41db7073fc28e522807684807ac41f7707ba41b2b0a18e1a950a810ed961804496a421a041aa1073ea5f6e9281001a6a0608036e90a0106ef403029663e006d071f905ba184941db00a2f98dc1ca61c286e0a6ac29f60769829a5102928062f97a8286636d87dba2a061f6e928143e72a074d01cf4077c1191ff0be918c01e22429633bd06a071ecd5b7 (cond (Nat.blt j 40) 0x1073997673082b680acd81a2207fe0196f07cb0ea81af507a809f09bc9a829700a6f828b61fd078f01b6c07598fdc9a407509c2d02a3d077b429ec0ae80282d2cfd820ade41ae2078fcc8819346320a194301c28fd50982cc2a3c0ac941a2054af040a7f5fc4a8c1dec0a7ac28600739112770c2864064d003f714c15429c19ef06f842b3726c102b611ed199f050798c2967073cc29ab3205b063007dccdc4807a9c70a6ec193a01a0b14242baedb96590429fa7ee2a00a8e41de90a7a0283d06a8019eb0acd42b2a26826a0acfc283906efc896da73a047a83679a73b52b041e3f0a58c1dbf073bc192a0a69c192e5ac36d07dbc1ea31029b70c1936001de0073c01e32064a429a6da4ec2b056aa5b690e8107db002b930ff42a82a330778c29e228826e0dce4192b1b4067942b242620a0cf6ffb168100606d8c2a2026c06cfcfec2a01cb906d9c7a01ce12c4ec1bbb067941bb30a2a59c85804e81be1073ac1c7f06bbc3fae120106c9829a037bcb84209042873077a765fb12c109742080428f5076c4062630fd828c1cb40a8b01dbc0a6ec2b6f07fd818ef10282c1c19ae0abf403f728c1069c818b90648c1eb300fd02842a2a076e829b90adb41ffa072c82b660ad906f41a7b06abc1e2c06cf0bbfb2bf16c12bc06480293b06484afc18f706fcc1a7b4c0209bcfc81fc2a28076e029b7 0x10ad901d3b5e5381cad0718da901b3563006a9829a9241f2900b87230402e1c9410a8e189002e108410a3a029200a2d32d394ac17e0073b4293706d8c29e3b43e52b0428b6743ba2b0765fad2c10a4e01af7077d000e64390a9ec1af50a2bc1dfdcb7e53b0429ae010dc3901cf507b841ef52a81c2a6d077f429fc40286b0acf81ab40a1d42bb00a0dc18fb060bc00e34360a9b01dfc0a7ecf0a1a82b3d06acc2ba0073d01cea065901b7a00fec570428630ace365b94ec1072899dc29a8076c019ef06df0c801ee806a901a772b0623069e4297c064c828e206bc17bc1df896b821a041eb50d961080402364310be0a99c1df70a7d8a0a19419c2b7b073bc44206740881630a084197807cd41afe2a506dd429790a2fc89800660cffd0c02f42ba2073b82a66077d829f50aea428300a0d81e6832b071e0cb8ce090a1902b3706ab47e41ab706de16e0be4bf028be0a5e01ab887ba42a04192d070bc1b73002b7e42e0bb0a9901df40a7cc70a1881cec10193906ad42064cc193506ad81960064d0042d0ba0a98c1df30addc29770a7c89fc9d09b849a1a9d0a81075901c6a07989a8c023042b0b80a9841df10a7c040a0fc2b320ad2e12429fc3ea06aa02869073a42b3900c5420065b150e810688c18a0065c01ea127026a0a6fc1d67078f4022d782d50a0af860a7fdfcc2a3e077b829ed)) (cond (Nat.blt j 42) 0x42aef0768c03fa15410a2c800829a70040ade40141c7b0040a6b000cbf40082af0011f4ccc4a82cc28b90c1a700a9c2e5b716c106be41ffa002c4be11ec4a02ab1079842a600a2d42ba4074e41d2f3310790a9b028f90740a2bc2ba206be0293906b0aeedb46a6419a90670a2a42b7e5ff2819ae5019a02029e91c1abf0a3c41ae03029e30a4a41b37076bf6e394ec1622078f829ec3a20a7d01eb806af420a88029fe6ef075908f429ba23c0250ed4ac107998025d0d8197ca84a0400ade043b6eb94ec1dbae52b041deb0748c1e77065f029f9241ca3207002b79073c01f2c0acccafcacc2b35076a829e600a83210400600aec11c03f42aa6078d82a350690a2902b7706bb4e065f9c0a1f97d0299043f2ed0a2a82b79074b819a32829b8065b910a3918d82fd8801eae0a6ca192d4ac1864b53b0419770a7d01c7eb43c52b065b6d0e81db4e52b061ad086810a8801eec0c196f065c50ca942c1065ec02a96bf076801e7e003d119c2a7d078b42a2c0600a1ec2b6e06b905065d42be007d0a28c74360e9066c82bad0aeae9cf146c1b73c51b0589c2d01aaadbeca7a05d8c04630790d0c81cb50f00a9e41e290a8a01d2107c841ff53419760a1c42b66cb3e52b041cae281e680a6c028b806a9989c1aa70c29aa0110ae851843b82a770789c2a260aeac1cff301eff07bac1ff32c286f (cond (Nat.blt j 43) 0x10acac28ab0a0e41f650a38d0a614681061a01afc07cc81e7c063f01af9078a01ebe062f42a60075b0297c0a5e81bbc0619dd060fc28ee0031018edb2952810030a6bc00c2bbb005741e6f0042bf07ae800c1ea30030a6b00082a35018681d740a4901cae08065707abc2a7a0a8c41d3d0a5e429210a3fc1d770a8ec1eb10a6c42078858941bf106ec4183c0abfd223f0a38c058ae58075c82922072b01eae0a9e4c0a7f01ba108287e0a2a0192d0aeccf064c81ba606cec29ec072e0054ae17501d710a4841cab07ab42a782c29fb06e802a2f074ec28ff0ab9c2382bb20afcc1b68064b0d0a4dc1bf106a9081030a6ac050add3581d700a4801caa07ab02a772829fa06dfc2a2e074e82976075d02a3807ab828fe0ab981930069a01bf006a8c7181ba40a7a830a798293c854ca0b048069b82b7c00ad5250e075b828fe072a01eaa0a9d42a2c074e028fc101ba20a7a080a7e01b7d3f12e600cb8510428a1072b42e150a01063b003bfb7282410a1d01eec2e20a4d803e1f295281072a029342e000b2ae341d670a3dc1ca107a8c2a25074c4296d075ac2a2f07a9428f50aaf42a6e077a428b3077b429331429275f9077ac1df50b9721804ddee5f296c137d06cf41b3c0adcae72952810649019e2063901b2d0a7981ca4072a8af01be4069dc0242a21074b428ef0a3c42a6a06f841ba1 0x10020c1c01938003241a4193b003301c230032c8060a800828e900260406fc80082a370020690651961c182700460197b004201b35003066064f0011f07e07500307c06106e9400c29340020a4dc008500207bcc03c1e02c640a9d832508601076840072681d540762829f27e1241b7e0a4c0306cb81e6007ac1aa5aab73ea1a8107efc1c6f6aa0a3fda9004950740732181c1b7c0a4b82ae30a7c21b295281065f450c1be106306b8b6fb21a815a20a2c028a60a5e169003c5501c01c52543064ac406de4292b0ab80197b0a894329d0a010630620a5d81abf5a25a05a10120c1b720a2d41cef06ef42a23001b8f4d5382441b2006c8c407a9818e7362070981fb006c94006b441b0406d3944900aac02aa80aa901ee7079e41e390a6dc29b50a6cc1b7506406c882e50820196ca54a0418e40708c186e06f8c2b31061cc1901a37001a01a81e32079c029a4072f86082aad0aa841ee2078d98d829b2070880067068341a4e1c1e6f0a68c1b71072f430a6841d710a9941ee307b841afe0a7841ea1a942109041b2000194198b3819c1e6d0a6841b6f06a883070841d690a8cc1e35072ec1e2f06ffc18e0633078ac1ebf063fc2a6307cd6d3724e8158183b0018c19090cc065281e6b0a5fc1b6d06bd81cb9))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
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
