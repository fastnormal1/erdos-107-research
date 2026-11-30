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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,false)],[(3021,false),(1930,false)],[(3021,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10000001bc100ba962040440326180100f00b98600403c0325d80100d00b97640402c02e5d801002cc0361d801002c40321d881002bc02e1d901002b43b00261d901002ac3a80261d88100900a98500400b500c87500400b300b87520400b100a87500400af0e000987540400ad0be00987520400fb00a87430400ba00987440400eb00b65440400e900b65420400e700965440400e500965420400e300965400400e1007654004006100fa8350407c03aa0d4101d00ca8350406c02ea0c4101d00fa7350406c03a9cd4101900ca7350405c0329ccc101500ca7310404c02e9cd4101100a97370400ac00d87350400aa00d87330400a800c87350400a600c87330400a400b87330400a20ab00a87350400c700248007e0a700a873304007c009873104010029d8c41002140077000000f04021d8d01001d0021d8c4100900c853104020035d4c4100600a753104010025d4c41002140069000007f04021d4d0100198021d4c4100190021d0d0101f00654360407401950d010019c02a1c9410019402a1c8c10040098726040000001f040261c9010120065426040400195090100e0065414040300195048100d00873150402c021cc4c101000c321504038028c854100000017c1006540204000000af04021cc0c100600321070401000c8414100000027c1003210304000000cf0400002fc1 (cond (Nat.blt j 2) 0x4261d52010099c3b59520100994371952010098c3ed95201009843ad95201008fc36d95201008f432d95201008ec2e995201008e436595201008dc32595201008d42e595201008cc2a595201008c44cc26195201008bc6f421d95201008e8372d0e01008ac2d950e01008a425950e01008d0372d8a01006cc7c8261d8a01003cc2ea54a01006f47b8261d4a01007b0261d0a01004ac26150a01007ec2d950a01007e425950a01007dc1950ca01006c4788261d460100780261d0601003fc26150601007bc2d950601007b425950601007ac1950c601006d8261c8601003d4261486010079419508601005c46c0261d8201005f46b8261d42010038426190201003ac26150201006ec2d950201006e425950201006dc1950c20100688261c82010038426148201006c419508201005f0261c4201002ec26144201006ac19504201006d803f72d01006d003b72d01006c803b72c81006c003b72c01006b80372e981006b00372e481001b4036ea401001ac032ea401006980372e181006900372e10101b00ea98504064036a614101700ca98504017b00fa87504017900ea87504017700ea87304017500da87504017300da87304017100da87104016f00ca87504016d00ca87304016b00ca87104016900ba87104012816700a9872040082bc012516400a987004016300dcb620401002ea5981 0x4007ffcba10904007decba10904007bcba4109040079cba31090402f8fa831090402f6ea831090402f4ca8310904037337ca87310904037aa87210904016cc75210904016aa75210904013a76521090400fe754210904036efe3210904036cfd3210904036aed32109040368fc32109040366ec32109040364dc32109040362cb32109040360fa3210904033eea3210904033cda3210904033aca321090403382b0a8321090403390fedcb80403370fdcb980403350edcb980401f60feba980401f40fdba980401f20edba980401f032d0dcba9804032b0edcb880403290fdcb780403270edcb780403250fdcb680403230edcb680403210dcb9680401e20eba9680401e00dba9680402fb0dcb8680402f90dcb7680402780ed87680402760dc87680402740db87680402f10edcb580402ef0dcb9580402ed0dcb8580402eb0dcb7580401ec0fd97580401ea0ed97580401e80dc97580401e60fb97580401e40eb97580401e20db975804026c0fd875804026a0ed87580402680ec87580402660dc87580402640eb87580402620db87580402602710f9875804023e26f0e9875804023c26d0d9875804023a26b0c987580402382690b987580402a70fdcb480402a50edcb480402a30dcb9480401640dba94804027f0dcb6480401600ba964804027b0dcb54804013c0ba9548040086a80225236)) (cond (Nat.blt j 4) 0x1012cd2f36a1cc641012c52eb2a1cc641010c46b72e94c641011932a14c641009e2a194c6410069f2e9c8641012c3ea1c8641012bbaa1c8641012b36a1c8641012ab2a1c8641005f72e948641009ebf1d48641009e371d48641009db2dd48641009d3e9d48641009cba9d48641009c369d48641009bb29d48641008f2a1948641008f29d948641008831d508641007fa9d508641011bbfb4c8641011b3fb0c8641011abf70c8641011a3b70c86410119bfa8c864101193f68c86410118bb68c864101183f28c8641010fbb28c8641010f3728c8641010e84c72e8c8641010e3b60c8641010dbb20c8641010d3720c8641010cb2e0c8641010c0ea3ea0c8641010b8e9baa0c8641010b0e936a0c8641010a8e8b2a0c86410051fa00763210400c7f001d4c84101090ff509aa1cc86410108b710c864101083e90c864100ffba90c864100ff3290c864100feaa10c864100fe0699d50c8641003b7f2e8c241003afb2e8c241005b72e60c24100db3fa9cc24100dabf29cc24100da3b29cc24100d9b729cc24100d902ff2e9cc24100efffa1cc24100ef7b21cc24100eef721cc24100ee72e1cc24100edcf83ea1cc24100ed4efbaa1cc24100eccef36a1cc24100ec4eeb2a1cc24100d9b2a14c241002af2e90c241002a7b2e882410069b2dd4824100c9bea0c824100c93aa0c824100c8b2a0c8241 (cond (Nat.blt j 5) 0x10179ffb61ce4101797fb21ce410178ff721ce4101787b721ce41016fffae1ce41016f7b6e1ce41016eff2e1ce41016e7b2e1ce41016dd783faa1ce41016d56fbb6a1ce41016cd6f3f2a1ce41016c56ebb2a1ce41016bd6e372a1ce41016b56d8aaf2ea1ce41014b3b7298e41014a8a9fb2e98e41014a7fb694e410149ffb294e4101497f7294e410148fb7294e41014849f7b2e94e4100dabb2194e4100da372194e4100d9b2e194e4100d93ea194e4100d8baa194e4100d836a194e4100cfb2a194e41009b7f2e90e41009afb2e90e4100bb72e610e410099f2e9d0e41015c3ea1d0e41015bbaa1d0e41015b36a1d0e41015ab2a1d0e4100bcfe9d90e4100bc769d90e41008e72e950e4100bbbf9d50e4100bb3b5d50e4100babb1d50e4100ba32dd50e4100b9ba9d50e4100b9369d50e4100b8b29d50e4100be32a194a41014cbea1d0a4100af3f9d50a4100aebe9d50a4100ae369d50a4100adb29d50a41007f7fb2e8641007eff2e90641007e7b2e906410148bea1d0641014832a1d0641007cff2e8c641007c7b2e8c641009cf2e60c641011cbfa9cc641011c3b69cc641011bbf29cc641011b3b29cc641011ab729cc641011a078f2e9cc6410138ffa1cc64101387f61cc641012ffb61cc641012f7b21cc641012ef721cc641012e72e1cc641012dd383ea1cc641012d52fbaa1cc641 0x101c910cb286c101bee1cf1c6c100fdee8f106c101c82a1f0c6c100fcee8f0c6c101bce1cf0c6c100fbee8b0c6c1013b1d4b0c6c1013a9d4b086c101bc8cb21c68101ba61cee86c1019fa14ee86c101389d4ae86c101ba90cae86c101b85baa1ce906c1019da14e906c1019d5d4e906c1012e1d4a906c101b8a1d28c6c1011b1d528c6c101afa1ca8c6c1012c1d4a8c6c101ae18c20ca8c6c101ad90ca8c6c101189d52886c1019d54a61c681011d994a0c6c1010f150dcc6c1011d1949cc6c1010e1509cc6c1011f949d0c681019fe1cf282c101a90c87282c100de6e8f0c2c1019e61cf0c2c100dd6e8f042c1019fa1d28c2c1010a1d528c2c1019ea1ca8c2c1011b1d4a8c2c1019da1c68c2c101081d52882c100ff9d52842c10199d9c21ce842c1019ba1ca842c101181d4a842c1017820ca842c1011f1d688428100fc950dcc2c100fc1509cc2c100fb9505cc2c1010d1485cc2c100fa9509c42c1010c149d0c281008d4f9951cc828100f8d91cc428100f8951cc4281010a149cc428100ef591c8428100ef151c8428100e97fb72624100e97fb6e624100bfffb2e8e4100df7fb660e4100df7b7260e4100df7b6e60e4100defb2e60e41015ebfb69ce41015e3fb29ce41015dbf729ce41015d3b729ce41015cbfae9ce41015c3b6e9ce41015b8ba7f2e9ce41015b0b9fb2e9ce41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x61f6e8e8100183187dc43a040060be1f6d0e8101f92176d0e8100182b87da43a0407e085da43a0405a9b98ca3b0407a8523ba7ca3b0400608ee1f28ec101ee2e1728ec1017b219728ec1016c5d9328ec1016c1d5328ec101fe41822a87c73b0407f706082a1f14ec101de13cee9f10ec101fcee1f10ec101fc5feaa1f10ec101dc53b6e9710ec101e92e1710ec101fae1f290e8101e85d7290e8101f9e1f1d0e81016ca196e8ec1015e1d52e8ec101f861ee90e8101da21ae90e8101dd216e90e8101eee1edd0e8101f8aa1f8cac1015b1d5370ac101efaa1f4cac1016821974cac1014cee630cac1012b6e9f0cac101edaa1f0cac1012a6e970cac1015da1970cac1014edd930cac1014e9d530cac101681d7290a8100e96e71cca8100e8ed31cca81007c65aea0a81007be56ea0a81007b596ea0a81007ae52ea0a8100de65adcca8100ddd96dcca8100dd652dcca8100dcd92dcca8100dc552dcca81014e21968cac1014e1d968cac101dc21d28cac1013e5d928cac1013e1d528cac101cad9661ca8101ca59261ca8101c9d5261ca8100cfd965cca8100cf5925cca8100ced525cca81013a951d0ca8101cce1cf706c101cc61cf6c6c101cbe1cf686c101cd30cb686c101cd2a1f4c6c1012aee63286c101096e8f286c101c961cf286c101aea14f286c1013f9d4b286c101c9a0cb286c1 (cond (Nat.blt j 8) 0x10018f496c875a0403ad96ba85a0403ab72486ba85a04072286ba75a040063b25ae1d68100193aa87ec4b040064e2a1fa92c1001936a87e84b040064d2a1f712c100193385dcb4a0406bc75dc54a040623ba5cb4b040064b2a1f292c100dd656ea12810018a2ca7fe3b040063f41926a87fe3b04067db98fd3b040061f329ff4ec100187aea7fc3b040061e369ff0ec1001876ba7fc3b040063c418faa87fc3b040063bfa1fe8ec10018edc87fa3b04066598fed3a04066bb98ed3b040061ab29fb4ec1001868ba7ed3b0400638f21fb4ec10018e1b87ed3b040062fc18e8a87ed3b040061d2e17b4ec1018e7663b0ec1018eee63b0ec100183ada7ec3b040060e329fb0ec1001836ba7ec3b040062c761fb0ec10018afc87ec3b040062b6e1fb0ec10018ab062d2a1fb0ec1018aee63a8ec10018a7d87ea3b0400629721fa8ec1019c2197a8ec1001824ca7e43b040061ff21f90ec100187d0629aa1f90ec1017de63b70e81017eee6370ec101feae9f70ec1001875b87dc3b040061cc187ca87dc3b0407f3ca5dc3b0407f1ba5dc3b0400609321770ec1018e219770ec1017f9d5370ec1017a6e6368ec101fa329f68ec1001863c87da3b04006186e1f68ec1018b219768ec100183dc87d43b040060ec1864a87d43b0400618c183987dcb3a040060de1f728e81016ce636e8e81001833 0x4eee1530cac10642108042ea15201424a85c32b0418700019f04ac0075431053d418361e55a56a5062901870060e09421730b076a150e4124194842010ba85280614b0c6c101f997c4031d51412ac061f41869427310a05d0b0c6c1edc31090407e11ba5ec23c1418330e80bc00c754307b7150e41011f48e40310c8c1060bc3eea12010fba858043eea1a01a84c32b072a150e410bf09842180418235b801e87727fa2c101df7b67f22c101defb67ea2c101defb27ea2c101de7727ea2c101de7ae7ea2c101ddee7fb628101dc767fb228101dcee7fb228101dafa7f7228101dbee7f7228101d9fa7f2e28101d9f67faa28101da6e7faa28101d9ee7f6a28101cffa7f2a28101d8ee7f2a281010cfb7eea28101cf7727b22c101cf76e7b22c101ce7727aa2c101ce76e7aa2c101cdf2e7aa2c101cd6e7b7228101cbf67b2e28101cb767b6a28101cb727b6a28101cb6e7b6a28101c9f67b2a28101ca6e7b2a28100fe5c8f67aea28101c96e772a28100192cdce876a040064ab6fa1da81001928d9e876a04006696a772da81001924b9d876a0400648ae721da8101d8b61bb16c100192ccbe875a04073ea86dc5b04073c86dc75a0400649ae761d681001924b6d875a0400648a5b61d68101cd2e1b1d6c101ccaa1b1d6c101cc9db2a168101cba1b29d6810018f8b9c875a040063dadb21d681)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x418310fda868043f6a16017bb7ed6a7b97c32b04025cc8010fb93280419c1ab2063f418e90639c18e51a8068fd49029490a44f428b0075311040294c4c16384263e0067062065320807b7290641edca1090418cb96e7290e81063950ca842c100bb02e82d418e300183b068f5f845fd3ec1b81c81f41f01a367af67b32b5270f753b4eb076b6ca75a043ee582010fb9628065b0c8281009862004868700a5431053edca439054edca309061b290a81420421a30b041f8006adc1a71062dc3182901f4f88006ad8180b069c018f6062d8194c4201007430304010c4041000002f04031d0d01077dc7ea4b04fbfa90c8241eda4109043f690e01001a3d4b585ca74a041ba15328ec1edc743907b728c64186c742a05d0a8c6c101a801a3577228be8b13a0fdc758054cdd4ad0cb304fcd067e18d7b71cc6411c076f060854a32b043fb216016999403b721c14b827266813a549832a046019e01a2d7f6062cd2993d9da80150c9810085431054a802615001062d018a00fb9548051984d2e729d681067b12c4f94eeccbfb71cc241dc7ea3b040372614143b7288641dca31090401d4c0417350fdc968049b10964ca2b042594c2010fb964806e5b296c1012e5cdc03b729410feda88043f729e010fdca8805abd6bc7bc19202716214a1683f7216010fdc8680418662b7502ea19201864c32b046 0x4029d51410e50f2064fc3884cbfa8c424101d801b65762061815b8032e9c410618c1afe0659019300e90065324041f02c801d0c8c11ff0a206a1283750bf4a10b307c0b437101cf15a8182e0618018be48e245d05b9e99cd1a995e87f07907f82e54ca0106488197c1ff52d0f07e353dedc9539059660ca810b65218054814a60c6810b4210806d3254a810018ff4169018261418ed246f06eae72a1a8106ab01aa600a8655042cc0371cd416ef00c53e060d07c81d41aa956e3ec0b30ef6fa0b90ac0018fc0608418336e54ab00a7655041cd9e2e729da810639859403ee5901001a281c03b71d415f2060b81961064b4192b064a6e5b5d6c11ebb6da85a07aa150e4156513f0e60e706e0a1009862204006a941bc1c15e568c29c3f71da0160ca0e800329d8016ed0a106f3bf3b946f064e83b81c4072472256c066ada644f180fda968041867061b41a76069d01ab05803714dc100dc7370403720dc10fdc32806e5f70ec107e0bb09732080460a56af2ff1c2e02e43f72a6015f876a5a80fda758042c0986e5b716c17b80b00bcca96429040065a5fb89f818f50c18fb0f20720b400dca3504006be5bd818f506b801a001d0c8410be0ba74280450af0b06a0320b6da75a07b10c8241da7ec4b0403ec56c380329d4013d0c4c8cc01bb818f3069b1bb14d803f6a101060dc1a3e125) (cond (Nat.blt j 12) 0x1060f06ca57290e8107d0dc95280407b306ed9ec418ad0628419b606dc03bc1d04945f03901a2c0bf066b819a45dce5ced3f53d41a3e069804bc3c06dc032e90c1401a05487e818b827c00b874304fb5edc3c72dfa92c1edba1090418eb4e7001b2c06ec5eb1eb98a019b10ba066a41b6b06f1201770ea065f4197f00a5434049b4efdecc3b403a95141c87ea4b07f7284241cb6ea5b044b614b286c10fecb88043fb2e6013a213d0db8528053dbfec8a0407a3068c019a60af065f81972067987061c40372e4011e81ea643fb2da01b6dc75a0498373fa9e816cec7fa90c2410f201dec1ba077d063e4186b067b8187f061b418731355e5496b4406ce819a0065b8196c782e43bc2a48f45982a96e44b06b44c018e10d7e56a44d182dc976e7a9ec10131361377273a70a10aa0ab0019eb061c16a84484d44d82c02bc6c99a9fa18988c818be12f66296ba75a076e7b1ec11800619c1879067a17957cc3065e01976065d04badb2a1681101b86f0006f5e3061dc2389235064c000619019e50fdb9680403f6e4810fdb928043f6e56011f670fb2e72a168100dc87105c06afdca83b401b3416cc006c804916d0183c060e83fb6e6010fedb680419c03f72901575204bc18cc0e45af1ad0fc0c21ef22b064b8006206afd6903a45e138930018f8066c0197c065a08a65b29d68106af40321d0c1 0x17e51b64b906880006df1ff01c217fe06df4197c06eec1c81a21067bc19ed0bf13a1700e01e778195a65f587063c861b52e800ca5450509ca12c1c03b29141ba7ec4b04b8c3fb29e017a601fe4197706ddc1bfc7f7067f019ea067a01bb61350ba16b1e2060541b544403fb2d0164ae049019f306b943fae1a0110196b19e8ddfc1aae06a909c42941d36ffaa28137406c00fea4505e01fd048019ef3feb87ec4b0448807f206dc41bf57f0067dc19f50678c1baf12e0b31641bb64e067844d42d120fe067b418e006abc19660dba75804773d63d3fd12b00feca4076ffb2a811e4dc43209043f44f41f1ea8b80ae818763721a82240b60fe0fb952806e769d68101fac1b6a0ad2c3fb2a2012643660784cf4007e906da019670638ca0ab2403b2e941230ecb9659058ad8cc1a74367064ec985dbd007512a30d0018ec0612b05fa798a81b9b064814a04edba109807e5062fc3c419e000cba67041903fb29a015f762f0818e906b2ad5254db94ffdfa448d40618418ff4fb01f881b61065808f0192a0a400a743404032e614122800cb965072e7a9ec162233e06c766064c870dca758076ff2a281ca7fe4b04006ef5ee818b47b8066fc19bd0e6066d41b7707b12c1a30f6066a419ab79790032e9cc11c3f01859062fd6f4884595c84ce4a9caa41f43cff90c824112d12700fe8450772bf92c1)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x41940108408109641080487b9665102b1c8436ea1a010a6293b94c32b04fec182f01afbb28c424113d2eb864a31b0449836e192016af001a39061b01bc4fc5819e8bd1aa81b2b067881f8711ae8913a2e8864a72b0530dc8648043a5bb00061a5aec1b01aac0a207d7b76f7458ec8a8f261930c6c13f423a001c2a7e510280006c9652e9ca815bb29c86417e207d00182f060ac0328c8c1064b81bb107b060818e81d1ec1bc1f80fb81d96fae76a1a81243f6e1a0140fa9100183f061841b3273172d06806bb93066d4cac1a620627f54fb0609d0fc3fb21a011c2ecb9ae5f28ec167b3b7009732406e7721a810648dfec25c842012819cc0fdb94804a001838068ed3d1fb9b0699c1a7b06cf419761c1c3c0649818fe063a8192006390259486013b33b14c19a954b731a07723e8ec10678d9720ca812e0067acd9373fa1a81009f019b806cdc19700942108058a652e1ca814beec8721904b06685fbf73faa281001bad067e819e000a754305bf95eca543904029d94416ee00ba65505bdc1ab817306e90d0659419370a500ba86005ae8a22152e8ec1463069981a26065956edef538c03b2dd41cb7ea3b041879063b5f95bbc7a42a48ee592e8ac196dc75a043f6592010018337ed72d5b14bd4b556d069a81a381ec85ba42a045b807ff069882594ca015aa438060c006633f907a (cond (Nat.blt j 15) 0x10b715fd0006ac019bf0638c1aea6f916d0e63ad067c5c76572906bc81bf876300ba750041a200fd7301b506e681ce6065b8e0075211041af40ab283575066a41c280bdcbea75a042ac1a6e0019ad5419c1a7e069a596e0ca8156acb8ea3b07b2dcc24100fea3505a841973069cb7e32b0592dc8681001bf77624fe066808065c0eeb72bf8ec1259728ca81069b40066c418b50b872b069d83c1c8c196364b872a041a3ecbea76a07a9c842411c18fc6fa73c67a0dca868041edaf59729ca810699f73ea1a81dcfea6a04ec29978cac106594006fcc1974cbea86a054fe1928cac107406167207d0638006bf13306ef95373066dc03b2e1416ee06bada801e1559d068b81e57c818227b407794ba32a040070f01c3b069cdbe0197612c0ab06817923126e0fecb78044844882c1dc5ce4cb45e4197b3ca37136b12fb96c75b072e1d0e413ef76d06a8003b21d4100eca7506ebfb1e8126e2ac0b927642827c065803f6ea20106af81a7e677dbfec7a057e9896db75a049854f41f00069a4187c6ee065b0488285e16f0f9170181be50f806afc1a7f07f72200ba866041a3c657dc609ba418b516966352f06500187a07d0ad0ba0b3063a1ca19883faa1a010633eda65c32b04193801f95eb42c000698c18766e806ae59b83c81e5bf01bab065983f01ed81690f316a6a406efcbf9ad025908601 0x13ed6082f606d80614ac423a71bb1aa06a842a4197106ca0bd00275fdca3090617290a8127600196928bc01b24001cbc2ee2a2874ca3b04aac1b220659cbb80072e9a801b251aa12906006bac1a2c6869819f44c1b23446c44f41bf3068c8d3e606dbcbb0814f082d8790a811f8aa801b03e576166f3c9a037214a01730ec8543904df46806c4006c9c6b4f888f01bef068b8bc1bd09c41afd06da6d9728ec1ec87439041f0a27c069d0de85f46b80072cc48819ed6468c1ae406895317f319e41afc281b6806e901bec068acb94cd43faa5a01069889884097310804bae5a8c42810be06bdc9e01e0dd81a701aa127001afa17f0fe541ae006884f17b067a4806be061a61323bb73706fa01a27cb854390431251a83743607241b123db6dc85a0598c9cc2a40069b05d13ca14a8c6c10a701d88bc049c3faa1601001ca87642ba064f0183c7ac66e06bbc1cbe06cf41af306bc4aecb88ed07b0af4197a7300dba858045f9cfc3fb2a6011241a0141ae9ca95439047b9da85a06e77216812b4006d99811c97d0af800728419e72b312633500ecb9505bc1ce019340638818347327a41b266606b9c1b3506ba4accae8790ad4197217e1b40b95428041ae2ec9543907aa550e41136dcfea9a0400ea16b066d429c181d95bec416f3af0688c1ae8067cde0d984182fecb7319041826576068d81a72)) (cond (Nat.blt j 17) 0x594364ec066d1389ec01c6106a81ce81a32068e81ba762e2f7588bda5de81c3ee068a88891c86e4006ce10d5ebc03259541281ba706ffc183e22d77e1001950841333068bcc954c32b041afe01dec1cb6101bf81a63e900ca962041934565928cac101ef01b317b842407b0f9185f81af61fa165930cac14ef0649c006cbd0b039c18324e2066a92e1e98032e580106df81cea62b62f06bdc906fd8183522477510cad9260ca8106bc8fa96c75b04f841d9ecc07b672c068901a2c22d06de443272e90741f17b2075178a95c32b047cc2e54860107601ecc1c30069bc53261aa178cac1326067e0ef11807c069c006c9908d2e419a14af06dd81c2e069b403b2a0411443762f6624322726067f81a2606dcd7e8b8ee170cac11fa0db854805da85a4ee07b0006c8a5b2a16813fe4b4065f1de01b71063e82817d8afc7dc372152017673b50db9648057f8bf1c8019f006db72178cac1001c81a3e06bf44ec6f01a2606c1b806537c069e8c1840708c90f9061e01aa83f812906cdc1866063b17fb27a9d6810dc9548040072d01c2206984187906aa42f418a100a7313041af93f61ef061d018e82b81b106cc4ab8788ac0eb80ec97319072e5cc6410fec968041a743f233c061c00005421304bdc1cf8001ce1072ac19fb1300671b106bc81a330611ad681bfa068e49d4bcda9c1cf706cb01b2a (cond (Nat.blt j 18) 0x10db95480450a60c1e1e84029cc0c1068982c10d00075c95e32b0439c1a6e060904810c803fbdc9fe3b0419fe7fc069b1df03bc3073019bc1aa1073f16acd84cecd801b630c280fe4ee419fd7fb4b577b0ee069ac1caa578cac1001f65728ca8106f778067e819e63e80019af069f41a7b069d41a775a7073b14a4cdced51bc1f09d7257a8ec1001e01be40e9071f01abb06dd06c88cc1a7d471781d2658ccceecb119a55069cd6c56adb329dc7fa3b041c4ce6e771d68122a23b001a7a1af0e6075201c7906ae048c6d41aa03b806f841b71267073cdee01a7609fe13d019e4071426069a9dc8cbc8e81bbf22906e06f001d3f074f83941b70266073c81a750741ae33406ac4183d371069e46f07883fa9d6010fea3280419f576f06ef040b40b512f33336d37a3340699cd8e9d3b0ec14f24ee0dba748046f06e48d40069c81bbb4f8501a645fe001d387f532e06aac18373b133b009864004eb81ae206ba05941bb9071c41ab006da419b036600643240599cd8d98659328ec1064f8a948c07fc1af697db83a072e1c8641065c9dd81bbdcb854290402ea15810ba54080432383cabfb2950a410ab1ae2a406a980061ad8d46881961001b3f43c073bc906ebc1aa00f74e8066e93cbb20c8241061850074a8700eca8605914ce8a233632064fbfa8c8241b95ca3b0655328ec13ab320001b39 0x40076d83b01c382263ac13d06ca418b506fa0a9c1af1075073c81cee0f46479018eb50f9456e76e107788400a8321041a7a067c11981d7706d901b72c97ea3b047c82ac0076cc1aee2a422313a06f9420e93a906c9818b2070d41cef5818e844f882e57d8298b205001ba91518cfec1cae0619403fa1d411370638aa5b9d6c1003b5ff0372592010e60786b90e5170076f0a070e1fc41973fea72190468000739019e3066fc6d81d66237066d48a4032a584100ca861056848a41ba132c2a50b0066dd6b40076a42fc1ae427a1301f937f06bf018a8070ac1ce53018be1cee039c1cbc06ed41d2d3a0ec9542904dedad5fd69b7256810feda68042066f419b9066d56ec8956a4a84006be1fd89c8298dd41afc08183e662224066b8a815d800c9f0db41c307397e7001cbb1b1072fc60e106bd81abc060701d3b1c1aae63c14de8dd9ac0dcdfd01daf6602700dca858049e83941bfa821a30b0552608681001af20bd072dc6b5c601cbb0fec768041d3600ec7350403b28c4106a9da8c1cb606bd41bae06ddcd00cb9530529ae570cac13730608c1a27009652305fc9eb01bf900952120429c72730db9218043069e938823673a80a72290018330f12751f5060bc07a806fd41cad1a30b306ba02ab2e78cac10a726136407cc9ea85a0404c3c771ff8ec10a6069d00071f81d3c06dac032a4c41))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41cc7c418fed9ecb6a04036e18010fed948043fb61a012818661818b60f794db82a041e3a94d872a04260842015bfb82c31b045001be51bcdb8ec3b061cb0c6c1fec3109040078fc19b1241ba1001deb070dc1c31075fc1de306506ce81a207e6067f81e3e00a73150419b70668dd8ffb1cc6413eb00c7655054c6e771da8106dd0bf819acdbec76a041bbb0708b6fb2a281edb831904186dfeca10904e9c029c40c106fac182b306001a606c1b3000fec85041879073e81bb1523301ce4075d01c6207098988d4e70629c1cbc06f94bdcb00cb8330652e0ca811c8b5ee41e2f06ba419794bd4bb06fe81bf44ff06f9c80964208041826425310a04021c40c1653c81b07fb204241001c3a075b01aed1e364b832a041be04f806fccc4b6566069d81afc7fe6ea220010061bc1bfc4bd072c8bb41bbb073c003b2a10100feca504187b06e941cb800cb873041c35071841c750759c1cb506c8bb23f8ec1fec831907fb20c241dc8ea3b041e22078ac19ee7aa06081fd0bb86f0806b99fdb6e38cac11f76e1dcea86a076faa1a8106f881be865ca82a045d53b3fb28c24106ecde64b821a0401f77ff1f8771001a2606bd88ac5881bed0f1070f46078a0d90fa844ea0a4965c83b0659728ec11a3067d02b018ee2e10b8001a230dfc41c6436113f06cac1cf01879819fb067cd1b6d9720ec12a4 (cond (Nat.blt j 21) 0x1074a01cac2e8062f41f09c4ad4919b94306a8c1a7f67900db861041c41bf263256a37c30006b8c19352e66e30be06ecdcf5295ce4a89dfd291684196d57d063c418ed394fc1bcdecdedb65390652d94a81001bb000edc83076fb21a812a4376001abd781c2d0742ad077c89a41d20062d4b801ca00b8071e8dd8036e59c11be58036d90810fed648052062b0a0658019419c2069d0727906391dd8ffc000eca35058b1898306400db942041981ec4e81a81bed001ab62b9071e54b367aa1a810658c006ad01926073dc2bcadcdb41c711b63018a6071dc1a6e06972eb65c32b04620a15fd9ec86a054a11d15b11cc006ac419232b4071b8c0ac06efd3fc02ea18816ea701a7c94db62a05d8c0259490194d652a0425884201d65ec3b06d8b0c6c17c0078a85e019f70678ffb28c64106506ff819ee06ed9b895c81a74764001c64ecb653904cfc2841b76b64c32b041c01a63068fd8e58481bfb5f35f70c1bb315afc1877069c76ebb0ec1066f9d80ad80064a449b67ae1a8144e001baf4ef6bb341b2541fac006a801b7c06fc17270076d48b01ce3061e0a8c1c63071a41ec032e9941075941c2952333800ba642041a43fb6a601181bab2766b7069a4187b7397311f44eb5670965208041cb92019b6067c818ae061c19288428194da72a06536e8a815e17a7380074f8cc41c22061c01be8 0x1062d0fd41aa6065896b8006cdc3e01cd3841c2757913264fbcfc0ee06067fec5429059453e821ee1f106bc19f0006cd57070952fcfb55dced81958644c13b42e59020153e07cb8192a496f81962078ad6c03fb5da0106ac419fb4cd6a106bb40073941b3406cc84b43cc1b818d4070892f0fa95d0ecc189534ff53d965264d8a837150201b6dc54a0419280feb64804900c7320041aec06ba3fb1c8641edc721905acadbb1d6813293f31e60b653280403659081b4d652a041bc1f8006c9c18ff122241bf74b13bf5693a85ca08fc93addd42dc6fc1cb34bf4c30ab065c4006af018a23e3069d0193057e001b2552f1c1bf54af3bd5673a654824482d370ca81442064c96801a724818f64f6001c73076f0f81257b7bf062e54ec3881ae3872ca1b059ead361ca81001b20072cd3d003fb6d0106fbd2a4381b3b75613a03c3fae5a010fedb48043b20ca0107aa41c6c079d5e0f700dc7540403721501dc5ea3b07717b0ec13ef47b00c8543041ab1066fc1873074da5970cac17644ba3e1063a13842986b82ac1ca24aea96d75b041e4193fb4da82a06a0b0c6c100eca80055a94a818fc3b23af060f8007290fe89b9399394006bc01ca347a53400db9640402e594c1db6e75b076dbb16c100e75430419e300fec5507fb150e4100fec770797f1d28100c754104006b941c350e006ed41dfa)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1001c79073ec1c6d101e72072b41e3c00cb8710419ba52d079ac1caa07bac1ebf06dc01ab6063e0f9819aa06ee954344357265f806ce9fb8183a081964560467060f01986900067b41db04645612a556053e001b7a071d81cf8524071a904243e4078dc19b852b090c8fec2a80071d41b79067acc0618cf423068bc1ea607aa01bb763f07ba01b654fe07690193f0984108041ab2076dc196a063d15d5488032e9d410698c5c8f8419a166307bc819a90dba8280436ea12013241e5b6e96812f8db7ec3b041b2d1287e37e756e00a872106129486815e707ce019390fd1213610f900a821304187e001c6b06dbc53f906aa418eb0054321041838068901e7b079f55ac5a4ee01978066914317a1790021908016b9a86c32b041b26001b6b63707b993d45981a3d068ec1827078903fb69e0107d881b3606cb9e9a596e8ec17270729d29c3fb6e201fecb7390422eb356d56f5d8c3800db7ea3b076fb29e811f0132001b6362f4ed13e00db9610483fb5bc5b073e081b2e06ca81eb15b83ec077ec1a34018b419a37fd08facbd5ab57e41afb7bb0019b27fc2b73ea2ef065c8012007b072bc1eb813a070bc206be5ee47dd48c1af5062ecff01aad4e2065a4cf56d45001b3c0ff07a072b81eb7139070b803b70cc1dc7ec3b0450fed96804ce659370ec106bb80190c9814fd019f07cd3f01aee 0x46a8308ecc1c1ad41e20070bcd9d6c81de6001d68076d50ac1c7a066c12ec34bc00183d135128076900072d819f41e1067c01c34070b19881d3c47e1a3001be507cb8e90fa19b453af066b41c33065ac1bfd070852cfb7f2a2810edca8804ce83b6192011ddd8066907ce8da818754af068c41a2d060cc3b729a01edfca6a041df2fedc739041d73259771ca81fedc30905c870c2c1001bba3bd6623fe4ae568061d01c6c072981ca007290e91ee8af1bb1dd81d770edc868043ebb73e8ec1edfc86a059770ca81075ac046d1b0075f01cbd27e5d607b398ac20728c6107f59d40066f81cfe4ed37b087f0187c061d8de018fe12d019cd5841f2a06da4186f0d5dcdc89b9eac007ca40320c8c107ca819bb087e54fc70718c0073e93a4025508c1537061c4cfde9c1c3d0db941804699525c8681064ec1dfe419720a0400609479d4e480619f67b1d681071c3b1fe8ec1001ba8067e81cb05321a307ba41e63079841bf606e901af6067881a7a064917b0ee89c4a43806e0dfe8186a061a07c15b07901970141dbdd9ec85a055b55a95b0006d81be9ba848d4b89847b95a81c72065b81c6495ba32a041dba0d952180616e8ca81d9ea85a0767a9d6815266a92663ae001c7c067c87079d41cb0079bc5ec1e3f3ea1419aa066e845e40678819b200db9620436e18a0132d0645f85f46ea4c1b38) (cond (Nat.blt j 25) 0x7fa1c86414ef06396dcb286c1db7e83b05ade576dca8128007da81de32f1062a41df8077e81e36079d818ef0639cdc81d713030749c3b72a60152006a88007eb8b081df807da01a2b069bcbf8fdca889e418b50ad0c0077d41e331f116c001aa13befedba3907fb728e4100edb9404df03b655201061f65770ca8107fc7fb70c6411b9137001fa500a832304fdc1ee4075ddabc2b11b47a01dad073ec62213a1063fc0070990a41ded06fc8f941860074d018220c1d786ae076b01cfa3f7edcfa8b041b7d001c243e342706fc0183e074c81820075e81f7b074101daa073e0fd47a048ee3728e81fedca1904007084f801f62424077a01f3823d4ef2690eb9548041aac3e66747bc06f90006ffc1d7f069c5188e42206a94e941de03e907fa41df207cd9a9c1f780c18756df073941ce7731779b9fc86a041956ac007ee81cbf072ec197f7a94ed00fc735046073a018207fe0edc75807b7f1da81fedca09041dae65dca3a040725062ac3b6a1a01edfa86a07b6bf0ec1076a59768ca81001d7207fdc1fa8069901e2707b94032e5d4167907da8032dcdc14336bc6b636dcb96529041c357eb5ba072ed58c1cb3077d16dcdb41dec5b8078981869062ad5d01cb1072b51e5dddbec3b6ea20162eedbfc3b043b61520185db32a04007fbc1fa0075a8032e58c142d42c53d077b96c41cb7 0x10ccb46071a81bfe0be5d595b832a0402e607f72406adae7b61a81060f418e90718476f17bd06ca6e7aa1a81001c7b47e0719c18b5281ebe069a41e6e3282c1c63071841c651c1ef00edca7804c06db01838060903ae9d60100da323041c34fed320907aff72a817b44a2001c75478062bc1fac070cc03fb71417fe070b867e81c6fc806a001c7307ad81a6b079981c3f062bc1db1441fea476062b41da10095324041a6007ea41eef077e01dac075981c303ce248d8795b872a041ab5061b5fefb7f2e681070d83b6e1a01065edbfcab06576e8e81001bea2ef077881aa8cb042c1070c440a8141d7d001c6c07ab41a3807e851073981ce2832c10b059affb7042417a1cb706c195dca3a041db4070b028c00719c1ea8068f41a33260593f4c073841a2306594ba08901dbb222001c64074d81d38077a919c1c30061f81d7207a9c1a3c068c81e67070b818604351634360634bd1a0068880071944d81ea6068c41e26078a81f3c07bf81db56eb065dc0321c881281ebf077a01d36074d0021c844106ee418efedc821905c00c8320048e93dc19fd06fe44cc3b52e367b1da81247aa536dca81001c3e42c079fc1a34068a81dff0788c1e2f07dcc18b0062c8a070a0fed7061e01f7d23700fedc604c075e4021cc801067e02a81fb1076b01daa6e200dca84047ec1eb6076fd2cbfa0c8241))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x40073981ffb07bd41ead07aad3a52c1c076d112a7080083f01da7076941879060e49c8183376b57d3819791caec1ea2001db422672607d941f6100dca90055ec99c1b2d30197700da8620403721981079e0300cb652041e7d0fa2b6076801834001b310a180197346e06bc48c01ded2ba65ba32a0596e9ca810658c8ebb6e8c24100fec35041c753242f0721a30b041d720f406a801eed079911a2e1f0cac12b2078bcab40076981ca4076901da0063c818b8077987e418b4079d41e2e3fbdb8ea3b040072d8c4a04b9079f41ea90b8076a82001cb7101da1075ec18b507fe81ff20feedcfa7b042c0371cca01078942ddf943f83f41e680031c1fff082d8006594242110192307b90006590293b73faac13fa06bdc1e662a4001b200658802ea1901079b90d83728ca013fc07fe41af80ef0ee079843dc3c03c43c800a0a01eba0054211051d01e7107bb41aa20952108042948420147806d1c2880328c881064ec1e025753f7075ec1ec006be10d47dc1e6d07ef41af606bc81c24658081832060c119962ee001af70eba868047d41ee7069c81e6b07eec1c6000dc32304e352bdf8df8484c2900072881ee5069e81a704a5079d41c6e062f818bc077801db006007fe50089f41a01cde073f81a6006689bf93ec00728c1ca14a4071b418bb076bc029cc80106fd8f07b8c1a6e0799c1fb7 (cond (Nat.blt j 28) 0x17e90095431057b800a4b028bd67b07cb1bbc1e71cb97439059d01ab0b9ca42a04865d02813630028b90a4a028a367707ca19b7fb290e4106cb1ba9f92db29d281b6ca42a059ba9d0842412f707bf0fec00a48c28b467207c8db981d6c06ef1b9c1efb001fe322f7bf76106cdc00a484287c15b9d9c01f216665e52f70e2077b01f311fe5b45b51ff07f89ef81b3a426121728ca81081f3207be9b88fc97d1dddbdc02f50e00db9578c2077a81fe07bc06ce019b663f62a06c91dc86801dbc076e818a606189ad800a3f81fbf7bb0a1c99b41efe077941dbf063f4db95f00073e01de84d6ec28e4066d819bc17f3ed0a2e41e202978c25e0201afa3203e11e206bf002f20bd0779cbe01cf3073c41cef6b373d072ec1e3b965da3b046f1db01cbe2e44ba072d81e60d97ea3b05cf5dc56b87e6d9768ec1b4d972a041f3406b841aeb06ac65cb286c156b0030a2f45e01df9066bcbb01de15b91b306bcc18e900dc962046d81834072a8196213c76606bd09a56a41a3a07ed81ae823e07cc4007ba828bb176077dc19ad0a2c028b2007542104ba42d01dbc5b60748818220639828eb076a81dba064e25974cac1064e65968cac1066a019a006691aa06c89e41e78060c12072981da4064e8193e138d87e32b0769f8cac143a06bb8f8968cbfd7eadb61d281649821a041ef50b64108041aad 0x41db04000a5d829276e507dd9ce41db74ef73a07db800a49828f00a5d429250ab585fc1e640730eca85804183b6e307dd1be81e3d33c27400c843107fb710e413003b728c16b600a4327043800328c0c11af0e107dd43b2a120100a8541041c2c7be004210305cbc1f7c561470568075dc1de9ba4dc3b0481f307ad03b659201201f6e07d88029d04c172d96ba74a041da10028f80a59c28e20a38dad81f676ac72a201f773ab6b072b07cfe169d0a814bf06fdc1e7d85ba72a0558429c1bf007dcfb7f2e28107ab61d370ec187dc42a046890870c2c10029600a2ec1d81f700647266af07d81a9480609c18211e2141f7207ce81bff79c95bdc61d7cc1b7d11ec48847a25b6e1681edba439054cd4e81f9a9c00a3b828b80a4f41e3407bac1cc5060906fc1f6d7fe85a542a04181c89aac1f3c07cd9c85bcfb6950e41b96da5b057b41b7707ee01ea707db19fdbf4cc01b3f515fd6996fd7d1707cc92cd0c41e7132d5366a3002939074d81d3475bfdaa01f39078897f4cbc1bc1e3c65800db960047e4407da86d06b1ea4c841b7b77b17f00c7322041df236b061d89edae8193637a1a93bf0d953280400a4d01dbc4de981b3a2fe06de1de01e7a15be52cb9730906e729d281429731a0440028ac0a4c428e2074b1a801f316f4079d876762c1f2900974220436e50a0110c8909ae5328ec1)) (cond (Nat.blt j 30) 0x10029bc72b07ef019bb0f25b507d7b90ed96280428f71c1fed07a907fc207af85066b8183242c73e1be4751ac06ce06b4007ac429ba07b1fe72907ee89067c41ef30f007fa818a1068fc19b1cb7fa3b041ef00765ae07c887a4197c85dc32a046ec1b350028a1601ee05819ae07ba000a6d8296772507ed9de41ca7069a46b41e7d07c8d2b400a59829b50a4c01eac72407ed5be9de01d83ac49c29a00a5f81fbd006521004c141fac0a2f0707194187b1be639874ba3b041ea207a81688032e8cc10ac1a13a50dca42805be8007cf9dd02b41df3077959a83729d2016ef07ac06986c81efc06ca800a6b8293f0a1e01eb7641eff0ac6fd07eb9dc41c6134f0609421a517d07bed29400a6b4293e07ac1bf01fad77007189fc81eae061a8f7f42ab00eb964056c83ad886010eb64180428c007dbc293a0a6a429240a70a0bc3ec1faf6f807ea5bb9db01a81fb9008652705fecdc150eca948041ef2fa8543906a50842410eb942804a0a1b8a8802e5918107ab0e07bd01ef2edbfa8b07aff2a2810edb96805fdd007a84507de11df721d0e41ebfdc8a04787f7290e414706e56e601d801e41daf07700292c0a5ec292b6ea07dedc841e6407936327b2480ed07e85cf9c0b1061886941e6a2ca54607ac95c0706be81da6ca42109046e9ea5785dca4a041ee296ed85a0560fe9648041f6f73b074 (cond (Nat.blt j 31) 0x177e078dc1c2d0a0906a81bbf2a2181a737bf069a57dc372a120184a721a042ce5ae152814ba0b822b06485dc72a048e88ec007bc01c660650a0ad407b801ab012f099f8307ae01eb607ac8197c1089cd0029f807bbc190282a4c1ebf06abc032e8dc107ad9d981ff707b802e028e1301eb407ac0197e066a0192000fca3505fcca1a3077065ec197707d95de479c707cfc2966ed7fc3b044627b9ed75a0418f92f2ebfda8a0400b3063edfbc78d2b07ba5768ca81061807e400b10708fb63f0ec1061f25760ca814a8001c3a06a902b81ffd1fc17b1fe4f85fa76d063d07f41828001c390a2d81ef50ad1741c6ed807ff81eb306a8d8b41bf10a4d08a81ffc069852ac343d06d081c337ad17a4f700fe8e8ddad2ac007f81607ff02ac3e150a3d0507ac46e420a4c88a1290301dc01aa6769068d8fe0007dcd0ad284183f070bc1a35edfca9a041ff51b81b92c89c8a000a7981ebd07cfc29c1bbb481ff873507f981eaf0fc0a4a95067f41eff141f332661bdfedc8390418ac0a1b403260cc107b9c1cb976776d4ac47e95c832a040066dc29260a306edce07fd03e020a3e8286a07a8c1cb70d99c1a7f07b952a9dad0b91f0007ae029e173007f8419e00f70a20a4d47fd6e900a494d07fcdef87181ea2069e04c61f28ca8196ba32a047881fed069f01ee2721ca0b046bdd9e5771ca81477 0x41e6b00a5320040079a5cb00079a9dd8007994cbc007999fc0007d84032e84c100286a00754110400a6f802a0c4c10029e052e0029be77b0029f300753130400a189ddc00a1855e800a1c8029d81410029b84a00028710075201040078d801cc8081001e3200532020400a8d5e90033223063a0b4063bdef41c69064d41c3b0ec8548041ee80b6c85d32b040071f81f4286306ba0a1b41670f2501f2023b07cc9fc5fbc3b72160108294cb81fe6063b5ae01c67071ec6d800a8bc29bf77e0a0bded5207bf81cbe07cc01ec286107be0594307b98196a06582e7aa16816f14e86f219ad81c79002a2d0a6f41c7a7ed401e4283f06a888b81efc069d9df0282d7b3072f01f2e0ee282063a9ad5af41c780718052d39c03c1efb07bd43b458829380a0d1bc01ae56ef13c0a7a01a71078ec1fb3061ed5060c2c1feda309044fd0e84f801f30614e207ed000a8a01c750a0e0b07c8539c28787770a0a01f25073bc3b6dd60113d0e807bd88c41f280730a0e428e100db871045a41c3906b8c1abf07ec5ba857e60eba85805ab41c30064e81c70323076e07be1534cac14bdb9ed85a052f400e314287207bdc036e9cc10709028bb13707bc08ac1b428330a0c5e843ae15201070ec19392fe076cc186fa85d32b04007fd01a8283012c0bf1340a0b81a4292864296607b947b48f01ab51c18bf2286a3))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x11ee07ff0cdc6b8282e1790a4fc1ff606f90300dca36041ae106afc186c7ef7f0005dc293d06f884b81ba032c0a4ec28245ea07fe81b740a5ec9847b0cd46b0282c0a5f41ff40fb0a89c02a14941062a818eb954a32b04292f12a066803d8197c081869062c82a357ed062c5fb08e41f38068a028b00ac841fbe073a84ac8f8197823d120539007a4293800dca71041a3a074a81eba065d84a40075cc3faea201001d716a1001d7027b001d6f6ac001d6e0fd001d6d62b001d6c062ec0075ac18be001d6a3a3001d690638c007bd8798007bd5eec007bd0fac007bcdbd8007bd1fe0007bc4182f001fec00dcba104007580036ea101001d3e00dba800400a19803b6614100286600ec9850400a190187700286500db9850400a18dc98007ef8032e9dc1001fbc36a001fbb729001d30232001d2f42e001fb800cba53040074b002ea1501001d2a00ba8520400a2840361944100287f00c86550400a1f402e1944100287b77f00287c46900287b00b76550400a1e5dfc00a6a0026190810029b200985420400a0e9d98007e88032e8d41001fa00f8002a2300ba5350400a889b8c00a8d402150d01002a340619800a5e8026189810029a400985220400a1d0029d48c10028721aa00293900a93230400a7c402a0c9c10029ef26c001e73160001e721f1001e710097322040079bde9c0079b88cc0 (cond (Nat.blt j 34) 0x10fc638060bc8a9c8dca01b3c0a2b028aa060b01f3e07ce8ed0197e066e019660aaec1f260a29828b63600a3a0286a0edc9680599725f68ec10a68ed325ca81074bc1d39073fe5cb686c134027a44192a0708c3dc894d07cacfdc28671428a746272307ca41f2508bc87941864066ec1efb078ccba81880309e50064a43d81f2a3f60a1981c221028a672207c90890286a97dba3a072a594a410a1f85ec0243acd064983cc2afa27606ffc884706b9c182b965dc3b0419ae00feda5041ef906abee5fa8ec10608028a20a1f81f3407cb81976066d0193a07bf803b6590106cec28ec33d336333070dd97720e81007064803b47ec9c01ef32b30709c283b066841eed069adff41f2f07c9c19a9534feda109042975073c81d22005063f87e49b8389fec1d330c03b6e401069a01ab807ba8ac0026c0c18fc0e07f92660a7ec2839074dc283b0a0f41be52ab1f71ab4340a3b1cf09d01eeb32447a1b70eca868041ab6076801eec2bb007d49a84801ffd0a4d068029661370a690282333e0a7f8b8460bf07fc41fed00c8322041aba7fe00dc835041ab7333065e428a106cc50c01ff9060e45801be900edca4041a360eda7580402651f013207ff8ce428280a0c05ec296107fe01ba4330081ff607fc01ff406c981b220a1f9fc9fcc19ec0aa8c1ae657f065d86c90b401310edc32804297d263 0x55f82b6243b065fc1e67076850073bdabc182d060841db56ac430067c51a40681d3a075a8dcc1a6e069a10a41de40a6843082b6143a065f81e663c5901cee6ae060b029eb060801db4075d870190699d0a029a000a8543041a6c077881d3857b2458c1cec6ac063c4182a7fe06ea81db2141e640a79418f2fec4309043fee97b12c1062c019f896da75a0518c0076c95dc36e9460142800a51030518029e9067d019e8b85c31b041ae552e015cc028c40c10c18e80f513d072dc1ebd072b428b30a2941e7777106794297c43d062e50901bb7edba41904007fe418e607b941ee70800f156f4ededba3190419e942043900a07c902826073b01f2207b801ebc0636e207aa030a6d429390758018660a19959c2929652ca1b046370074bcd880201f20073a81ebc37b07af83f2a1a016bf07ae41ce5127b9652190594a606c1070c428750718d8fc1e7b0a2dc1835066d43f01f3307cc42074ac1d3b0a6b99bc9e8287306098db00101ce607ae81efc6bc00dca13041eb7376714a9856600213100a908bdb064d01c272c1bbb0a7d040e60e407cd4032cc8c10f727d965b32b04182f0c286f079d4cec2b3b0a1b52d429a8074fc1d39072c41feb00a858064c41c24201bb80a7c43f8ff8286e0c3d49ecaa4182e0dca9680429a606cf41e73074f42b39072bc1d37063e0058192f27f191bc1c28)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1067b102c193b0a1d8286e0c5ac29e9070981d6676e066b8a98692592e8ec100280286c0a4902b6329f8bfb6e8241fedba1907fb6e92410a7d829ea432ba0b041cfe852ba1b041c215029211fb6fe92c11c1bb42a40ed85280400a3f06981cf8072c0283e0a4b8a8800770a3ec286b0a18dee41bab0a89029f00a4b41932007431304a80286007088283c06ff01cf8fa431090428fbcb7fa4b04007c841bb71a1064b0283ffca310904db4fdc1ba60a3b000a8d82a380a384187153d0d70e9080604001bc1b96c82aec0a6e8297c3a80a1b55e028690a19c1d7f0a195d8c292712907fd42b3006a87fb1cc2410a3915c81ffc3f10a5cdc8c18fb0a580006d5b006a841a7b43c0acc029b4593203982dc2f8a0fa07c941be5079e41aaf07cd41e2f0649829e60a6eb2d0c824113c00a8521043b29d601fc431090402dd0d813429f90efdb7fc4b051d4282573300198c069e82b295a9077801822060e01ce4073a01f3c073e85d028ec0a99c4063fd1a0247473246b46a57c061b800688c19fb5a506ea40064290cc29ab069c81a785a70bd439472241f3a073e01cf00a995800a310704029041c106883fb2902415a15680dca43804590206e9028e401e8429acb85ca4b041fac067d01ce2ecbfa4b0429740019fe069a8182e7ea06bc01dae07cf819fa0639c06c1a6942a0a6884069bc1de5 0x42a295c19fc076d01cf83e5001f717a9067ec2a28003843886b45ac286807d901e3e07e801ee007ec01df20acddeb82a272e66819ee0769860a9d42a29067e850a2b9cd818a806a7332ec00380384293106bd41e6b13e0ae901801aef0abcc28fd4403b6e94100eda84041a770a5d41bf31c18b11680a1941f61070c41f7d07eb41def1ed7ab065e09c8b8c28ab5dccc19eb0670768c2a2685db74a041afccb74219065a9d0a8107ae81da2074cb4310907b6ff12c106fc800b907fb45ec1d6d075941cbd074ac02e8c5410a2902a6b3f800ba411041970fedb419047901bee073b3fb6c424100ba103050cac42c1742a10b0429ff0a7dc5f4af400b10a4841ae50a3b4817307e9c1d65074f42ab2feda31905efeda419042933141dad076cc2842a360a9801968546f5210ae4296506f8c1ce306fac1fe33b0064e41cb3075fc29fc0a989d0a8c2c11790a7ce1d368ec1001ef607bf81c327ee064d829f9003809002a42a81dfa0a3e81abe078d01ab80aaf0187c0760ad84283007cb01e2606ff01f68078901dba1b83a30658cab82876964a72b05bf419b50a8e8186f075b429f00d1068c4acdbe82a360a8881963061171ba7fc4b0400a706fe41df785dba4a061769d28107a8c1db9075ac283f741be3edafc4b0400a306adc2b66fedb739042aa312c061d01f720a1f01d36074b82a77) (cond (Nat.blt j 38) 0x10aae41e641a40a7f019fba85421906a14842410a1801864072b81c604316380a6881c3c42900ca313042839061911ad0981bfd42500297a06cf81b38066284346881e600b0c54a82ab1005430504283d067d8010c80010aaec01261270a58c297706cec2bea0631c29bd070d4e4b20abb0b30296906cd42b39076eddec18f90af0a2b41c7907f941bf7078dcc8d19ee9f712c1075f82b7b061b2eb71d6810a9a8ca41f65ae95281068c150a8c6c1068f02a6a85dc74a04007a8403b6e10100db8730400fe0ab8da00edb920403b6e5810a4f8296c06cc02bbf0a4e029b200edc85041c290a6d4032dcc414a5442bb1063b01ff00a3d01da60abece142a67060f02a6107fe01cfe068987f01e8bf81860075d01c66fedc219042827072a7b7f29e81069f25bb5d6812ee007dc2a3b1019a00a1a0286487dca4a07b73e92c1065f01c2a074f80071bc1c7900ca41306e93706c128fc81c27300cb85419042c82aa8ca432090428b8071d000a5c43b6e1601070c2e3729e814270060a4b029260a4e81ffeba3dc1b041d3b074dc1d293ea429fedc41904032840c106edc1bfd062e50cb042c11a8073a82a330a9e46c552f10a8ac0084f4500390293406be02ba7063079b81af20abd829200afad3906bc1ff83ff13007ad01a2e0c18b66a8075e01ce807cd81d360a2c02a7742408bb8297a2ef 0x4187e065072a428734604ea1b107cec00a4c1a9a18a8c6c10631af47e005886e02ba507cc01ce438188db11f41df607af818bc005843c581b70a5f42a2f47d4b12260738c29b7081e71061e59b4182366c4662ea0a6f400a3c01e284a40a6f000ef582aaa0aef0297b0650a7e42c204ea102c7f2690788c18330d399ff87ac6ac221fdc8911ec013513e557e48a82aa90a5e82a2c0a3d01ef2381e6e439636061d90e01d2e070c16d11f800aaa08bc6cc1c3906cd41a730029780620a7d829f20ec4c2ae7079c86c82aa70aee42a2a28e4b92029b218c0c1d7e076c01da8075c128d1f10f41c6c7f4070e0031c40c14394e2079b5fe99a001390a8a03a910aa9429760ab946c029f00600a7d08312dc60a6c04287b41e70079d01dfe0a498308187243f666061cd0dc0139079a4296d078852a92a401383c2bb5060b029747829f20afe538c2a267fa061c02930079a01b30078812fd2a1fddfc0020400db85204012c6221ab0aa801cb70a1a42921074e41e7106d9c1fb7001f22071e81fe242e079b829200e3071a10bc0282abe0a5bc7906841b630a6dc207f841c77101e6d42d0e242e004c44c890a9f4296e0a88026ae4794a2075d15e41dfa077d8186b07988186a004c04c428e707f9c1ff7079841df5061a81869001c74070886470004bc4b82fc60a9e8021509410a5a940a7a029e4)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1429310a07b720c641068e4efee5320ec10b298f800241e7e068a10a5cc2810aba8ef002550cc13bc0060ab89fec36550a0106e881efc076f14f1a841a3e068902ae7004076a42877729069bc00c20abdc1aa4076a01da67287a906e801a790b0dd1f00087f401750acec29b2349cc9b428ba0a2a896b9065d870afcc2b210ab842ab11ec201eac073e82c35079f029fc0a8c02a2e15a819f52a01b3c06cf82a750a9ed94f286c16bc0a99c30a5a6dcf286c16a2075b1a84016a1721051e90ace06065cca2706b60b0c82a2b67d4a506cec2a786ba0aac02a7e06cf599c9a828a70aab81cf70a7e42afe07aa41e790a6bc28b70a8b773b2a2816794a50addc29a862d62f0aaf41e3662b731a0418a957447d002b350acdc363c065c072670a29029e05701e8121002181e250a6942b346d1cc29e5005945b450789028ac0a2c89949ac29aa0654b21e463b0a8a0a842c2d5b5fc87219061cb042c14b346d060911ad1b828280a888254c42014f00fa072cd2f13f42a680029a60a8e03e81842ab53090a78040b298293e0a0801ffa07fe3fb60c6410b2d53b92b42a2707f942a2300db833041daa6744af0628018f60a1980167243dde0aac81e2b1c20a5841e77063d428fd0a39d3b0013d1650f6742ab1078a860abc41ea02050a6f01e7c6211bc0a6882a34623061f99ca52e18a81081827462 (cond (Nat.blt j 41) 0x41f6900fca84042be9007941bc1c02b2c0a6c436e8ca010a6e036e58a01066ec2b7e242e418bd172064fd2f9b817c41c6f06e842be4074e429b50a2e403b10d41067d36ebb12c12840a9fc1c7b0759ce0acb81832cb954390767ae1681066001c7a6b9064cc19e60b1b56988c419656e90e81954b83b0490aca400651bb0662ae582a6d0b1b018e7478073fd4a5cc681629731a042a770db9528042d88420106efdeb01aadb6ca32a048a428a60a2a01e620aeac1963fdca41904e84197f068f978c1f3700a4323055d82b21069e001822bd2c071d2e007bb0182007ba88069ac2b3d0acec2b390b2e4663927d07af179c36d90201202b6a2b7082b640ef06ba42a6f0abd81fb30a0841fff078fc1b616b637d0a98dbd018bd672006bc1e74069f41abc1fe076e192e8ca81079846940606b590b3b862bc07ba1ff01ee60699c2b39cb965390578820ad801e7106ae41db50a1cc286f77806cf42a6b0a8fdac818b90a2f40597007310404ae41a640b2c81eb50043100042b632b02757f80e806b882a680abbc1fac07fe81b3a6af0a8f028ba062d804d40ad982ce50a0fc283b0a0e41e2f0a0dc1b390a99c2a3b00edb8504dd1ab5f8828306eb07be81f6afeca419059a0a8436e4ca01068bcf382b390abc41ba45b432e57292c11f90db95180476ab0779ae4f286c10a8f40254c441 0x13d7b419fb2824d3f82c24065f428f9008888842b41c07d160a7d9006cb81ee60ada5a397b019fa242c392f72fb0a7b82cb90aad0a0b4bdbe9d958c003fb28c106efc2c22075dc29f36770a3ddbf8197b0fba758041cac7c1a32060069102abe072e81da6065d003fae9c17705e70a607b954ba3b044c42b6b007f01cb96f8065cb6e3b12c176d5e426f0a395b843a041801c610a5bc2b68007e42902947e8bcc29ee482aaccb9721904bd41d02bb607eb480a49c1925074f41802ab70626fe070841aef7ee0b2e828e90a3ac1ea526c0afb82bf03e5065b9cf189c292107dec1cdc816ec1af106a881e3f06af56e02ba60adc86b001d0c0411a40dc740807b1fe92c1002807d418c29e90c1b2107ae42b6024bcc79c29e11c606bd85fca52190401f207e07d1cbb018479429bf2cbd461440ff29c86410a4801a2e074d81ffa0aac02be73be013b15d81d250a9ac007b07a06f802caf206913d001ef0a6ec2ca60afc029330a39419691000790781ed0aa81ffc19e6077f01df6063e828b47b90a3f02aac065f400781ec6c29b90a78450a9fcb90a0c1eb1077c41af909ff8aac1dfb077d418ac063e428b306ba018a5001dcaa429b80b28c19be068a14942c7d4e717b001d87ad90a6dc812c0b2886f42b3609f066f45fc28e11610025b418006de41f2d06dd41f7972c00fec830403fb29c1)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x10a972e069842bb0158c58c01bad0afd82be207200a4313048802e9d0201077b7a9ff12c10ac9019bb00ae03b02a41a01efd0aec800ef264076e82da207af07064a42bbd5f80a50aeac3ac1ba86262b606de402637a60ac96db95a041a7407bf99c01cee07081cfc1eb2003ac9843b1e90bf82a350790abcc2bfe0b1881a7d067bc1b3762b0aa7f100db954042f59b8cb829c1a7207bf01e6a065b2e5f10ec1073ac2bf206bcdcf01f3900c431306e5f0c6c1b87c31b054a5c4281429710a054a10c6810abdc36d48201477edb8439054ae10681b9ca84a06e530c6c1841a30b04025504410afac00bc23107b942a250690ab8c2bee0819bf06c9d5b41e8193d078002d700a8901a02bed0b38d6ec65fa1420adeca981ef4101b3c063bc00ba22f0670ab8569c28fd065d418fb0a3e7b6ff1ec1002dc1ffb07ff419293f9002dc9e01a6252707f80022a0b50afa14801ebd0b5ac29ff0630acd8207bbc1b37078cc183c42f63306fb4022a0af9d3fc1f7c07e802b71094946b95941fbe7a672f061f82ae8067c01db0065b01ee20addc02290b40b30adc02ba800fedb5041ebc0600abe02a7c2a32760668a50a8c6c1061ec29ad075e41f7f466067b41be900cb9450418770ed9608042bb20adf8e16b1bd96a740a045ac5f41d3c06eb02a7e0088c1c429f76c29ef1f50b2e97441b2f07b9c2b6a 0x10a3e429352940b7bce981ea70a68429b506ebc1ab6077bc207e842de50b0b1ae0307ac418a6070c41fa90acbcbec84f55ea00a0a4e01c6625310bdc206ca8607b901cae004ac292f0acf42b6d0abbd7bc1e69072aff71cc6410a4b11c01c346eb0070a4d41c630a4cc641f901de71430adac2aed0aadd7b41e67072a71cf686c10ae84acd1801c3a00292f070ac1b250aca5fb65cf286c107aa800a49c1ebd62b06c8c0125082c250af942ba92f007ed01c6a0a4c02926070f819a80a3e81de20728029ac079f80279389c04902de50acad19c1a790edb948043b6e56010edb908057bae70c42810a58cef07182cf20b0802be02eb76207ebcea0292b06aac293112b7a3061a9e88406dac28f10a3d57e97ec2b2b5b507aa428fb075c55d83f619201a72c10b041971002928079d829700a6915c019aa5f8573079a2dcf706c1003ec3e81ca40e40a3f81b2937c009983e8e98b9dcf038c00c2ab00020b0b802630f70f626b0a40abf820c2db43a33a12e42e37390afec38018a6065e02932060dc1a640bb0a5e82b2a067ec00f526b0f60a30abf42db70a9941f7b0a8fc2a214a50a7e42c82b290b477006d8429ed002882c310b806807c81a736099e18d08c41ec00f32682690a137107bfc7edeb01efd07bec907eec70b1b81feb5ec070ac1c27076fc6766074941cfd0a80678c1a3b62a) (cond (Nat.blt j 45) 0x41ca107fdc2c640b198fac1b760649c1ab20a7bc1baa00598b3ea06dd42de307df050b1d4f88e9c1ff60b19418c1b41907e81bf40ade02c210a380292c07da81ca00c2b2a064981ce6552dc87419052ac1c777260018893e806dcc2de107de830b1ccf80292a071f8292808e957d97f818fe0acd8006e2b020f9c1b720b7801f790043102042c710073102042c6c07fc42c3e0b181f0abbc1ab80b396d9770ec1064801ce00a6f3b721c6410649c1be006f901af6854a31b072a15064106de41c77004f59063682dee0a5a029640a4a01c760a4c8e28ed4f36f06adc1b3f0b4ac2c3b0aeccc9c1fe806bbc1c320a4a830aba9fd578373a9da817fd0aec05541b39184f5efc013b5c18580a5981c7420d0a5902930301b3d0aecd1c81c6c0a4a89f02c3907f98c942d290b7b029260a5801bfa0ace92d0b882bad10b9594f686c1973da1b05ef01ebc0c007eb41fb307ee418b00b6420804006dc403728cc10ab887ec01331429370ad94ecc2bf2072cc29350c1b6ffdca319041c3c4786f3004c42bf00c1cb107ba429330afb829350ad8c1f2d063c4bfc23e5070ec1b6b6f20afd11dc3cc1a680788c1b3101b0818f02fe072c01ee80b59c1f2c06cb41b7106cb97b41e2206cc01aa70afcc1a71077c806829350b2cc2af306a997b17a41ee70ac84012f0b3ccdd002a149c12c29390719c2dbf 0x1954c83b04595c843a042c680a9bc01a50af2fa74c0b18c1e3a0a1c028b20b6e428a037d141bf006e9cdb8197a0b4a01afbfedca49059a41e75141b2b06ac2572a1281063b82c712a41c03ea11412240718471401a10ab2f6642db50b6dc28bc202c6106fdd3902c3f078d93cc29e607ea81fa20b3acba01b7d06df81e7207cf076665eb6a1071820c7282c10718418b306c9c3b254a01368065d03b654a01063a42c6c27f431ca0b047fe57710e81002953060cc1af1060981abb06be01be80102ef48bb829028653f207ecc1e3b344364073e41b7c0b6c02dae0a1d42ae907fdc1fa337206fec1b2206fa4b86d9328ac106dd83b6d920173407cd41ab807bd59e0183d6ff00d2e32ec0a117707ec0a0a1881e34064d82d9482013fe142bfa072ec1b270a1c4fecea019f900a7201042ae4073edca209041a21b94ca2b04020b985c81fab0b7b05b64ca3b042d9086013e807894182a0818285f3060c41eed07bcc18e80b7b82abb53706be002e362b0a098183407bb029a472b6280ad8000782e22e316e0b3c42bb5069bc1ae400b9642058a428246320adb868d4e41ff206fb81ef064b972a0419ed0030aad00082e2700af42e2a06606506f341ff66f31830b1c41fa206fa81ee60a690297e0728820acb1895889c942b3a00af01941901b8c07fd5bc82e29082c7007e841be907b9429a3))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x41a2c078982a3a00cc8ccc3a01d01ff71c2ae90a18c1a6b0a7e41f3b07a85af81ea3fedc539042d330a8a0c424102ec02e5900106e881943ae5920106bec1ba80719828a0078901cec006e838802e59101068981b200a8d01dfe003886e01b8380cb50bc1ff13ff4303c1cf14fb0b6cb96439043067c41c2d0ac901c62069901e2a077f01e2494ba52a041afd1380a8841caf234522235006d41ac1b4ca42fcc073b8519ad53e01ab6101fee3a01ee065d026af22a0a2a8ae41d2607ef1e066fc00be06b1b33280a3dd88cb6390af8c1ced0b2067842bbf00ed86405abc2c250679c2e681f06261f9069818a41a6162a002f0bf8c9c1a06c8c981feb3f9242da037c0632054f50b00b10edb918045e9ebae71cc681068f5ac02aff0a0d47a41bfb0aaec2aa5ca721090419bc6a906889aac0322141ce70a2dc1e710a7a428f96ae07cac20b0c81a2b060981df707b8c2a290018c2bf6ca96539052a1494cc01a67070dc00612ff3200b507f90206c801ce40b48c2ab60a99029e60a298283007ca0e8c1b33061c1cc800602ff0b42fe0620a1d53f0206fe98ec1bb307ed41fb307ec4186206c810c418350b4b4282f0a2bc1bac638072b42c6806c901fe3061bc1c2b07c9c01a90b30612fe0a2d81e3e402c67142bb8074981d28372065f82d2c06bfc2860662fedc849052982aeb06cbc1ab4 (cond (Nat.blt j 48) 0x16ad0b5e5fb01fe6072ac28324b4b6ec85a042cb60a3e419ef6687af0feb628041838060cc1ca0060c4283807cf819f47bfb9ec85a040090b400cdc42a3f0060aea00142bb90040aef000c2bed0020b0e0012036206d542cb40d4e41d2f102d6e07b841b6c0a3c419bd081e3f071e82a710b2e01caa003fcda940b2cc1b02538074b82d6b0a980306dac1be2062b42cb1071b81bab077e81bf50a9b001f40ac0fc0fe3690ab1f34c2cb00b2d01a2e075f41fe10728c1e39078ec1b3b27e07fd419ba27a0b2d803680ab63d482caf0b2cc1a8fb01d2c0b5ac2d690abf81ebe07ae02b3a0a3a82a3e5c19e506ee4607f801ca2078f01e3a0b0905421072b02cf50b3841c223204300c1ae70a2e369ff12c10748d389ec803ba0eb9528048074840364078e02d650a8e9adc28b406b8cee019e41400a63630650749c2b35067802ca407ac5bb98e02d660a39428f7342ce2064841d653b70678c46a332a571d2c195dc74a053a01bc00b28428f4078d1acc30b2e419ba954dc3b053981b4007f0a10acc01eb42e9008431304bd42e600ec84380403f211412b8075fc1ca3ca43109041a257690e8100ce01eae0fb071c41ffe0b1f4293e001e1907fec30805c300cd47803a81c61068a42b2d0a1942db2067e82aeb523073e400753341be0e91bf07fe109880aba82864069b023aa0a489262e0bd224 0x41cb6075a42c710608169403b406a0f60f71670b6d42b6a0a5b01f2a0aaa8fc45075c03b6a1601ca85429041cf6070f42cfd0b4fc2d2b401c6cdc43109051e4ab1a841ba36a47fc00ebc3cc184ec01982db10aa9829683ed3ee0b6bc29300a9d82ebf0ad9828e0062a1b9dce429662d1a5088d43b06cac2cb906a801e38fed31090614b4c6c107fa80370c4c1a6ed85a042868073843fa98a010b3b13a698b0c6c1a9ed85a0720b4c6c10619419f5a96c82b04007bf01ceaa85dc4b042cf20abc403a30e70e654395a3a40a4f0f85aec2b3a0a2d02b760a9a81efa43d3f63f1076d09fdc3209059a42aa56760aa8c1e3f06bdc1e2914d7bd068e01caf0a19c2cee076c5fb81d374e3078c772148641068881bb4182ce30eda9680419fba95dc4b042ced0abb0037e0e05429376b60a9942ce80b2e0286326f06b141fa766c074cc2c730b2bb72150e41a96c85b04037b37c0bd48dccfa42d7f0a3f829346b30acc828ac0a98840b394286007cf81ca706806ad10c52e81fa40609029200b1c19bc19a00feb948042caab9ec86a0403c2f0c0ba37907bbc1cb80b398f982d7c0a3ec29316b00acbc28a90adac4fdc310904187566b078d2dbaa16817b1060ec1ca30a0ec2ce207695f892dc1e25067dc1ba9067c42cb800dd4dd8c242dc1eec072d42ce33e33e80a8f02ea50acb028a6061b8292e)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x10b7d82baf07c9c0372a001da85429076a148641074a803721dc10abac2d620b5802da40b5c1f0ab8c1abc072901cb1fed430905c07dc12fb29fb52c11729ff52c1076d1784183f009f42a4fcc4d04d89f8ef0181de525bb141d630b28c2073b81f37072dc1aff0b2bd4c48e95b82bc8077ec1ef7009f0698fc81b650698c1a66283ae14a010b7d829650a5cd7843b214a01073002949e84c8ee372950e41081da252c060e41cb2073bc1ce90b5944ec013007e3ec0a00a33ed12e0a25b5074dc2c770ad8c1c02e3873b210901da90a4f4d434182cfc14efff68c424142107bc0fd41df8077d8fc82e650b5842d35461a8541090428af2be63e66d2e05ef649731a041bfd3f13f200fa41f0287d136071d82d3e009cc1e42938076e01aadb9da76a041eeb0b5c92914ac28bb00f9849c4a49c42e31060c41b03fae4a0106aaae7214a810b4bcae41a380a2a01cbf06bf18900250c901009b01e01cc2cfd281f360b1f81df60c182d075d81d7e1803fb68c1004841cc48cf801d84882cf9077a82d3936b07d802cfb0b4b54ec44635b03e60a4d01a41be50a0e0286c72e22cdc7fa4b041f3bfa432090400700fe1200b4d8da02ee00b3d81de707b9f21f692c1fd431090403f69141001b03e83f098c9901bc2d323640baf02cf20778c2cf4245f003729141ca5dc4b0721f712c17ee1f292c1 0x1079b029b20a888a00dca53041cee0758828f5074f0ec81a2a07d944c81df5003d03cd0fc3d83c468d1801e6a00cb651042e747ef07d8c2bebdc8721904296e075a8286606000c9642041df77029adeda3109071b69d6810a3bc017b4310f00ef0eb43a17d0b68428fe4fa0bacc2d3d0b4ed2bc5c0e062d45d97f01c77255b41dee077d81dbc0a6a803729cc11c2969071b0a8c343f10037254c1776071b029a0076881c6a0b098017a437065f01c3c074c828eb003b03ac5e50f1a0c283e642d2a07cea58a8c6c106a010cc3950d03a428e60a4d8e951a45101c68005d03903a50cd0c83a002594cc10b5e428f64f25640af8829320aef95d81d7c467078f9a958d9dc10e0283a952da1b0725768ec10b0981c640718c00e042e42f1704262ba0e207c553a12f81c2b070901c650baa82ea80b5e059402d9488100b6524042d3c00b95460428f053f00ba526041a3a1670b9421804b96da85a0420a4e42bff0aee42831075cd8b403ff1690be0b94270bd241d90b81c3b2720ba210806d3194a812bfb688641c6da85a049b325368ac10edc64804032590010a0a428b30ab842923372075ad0d90a02cab42a42900ffd0802d458c2c42dfd0aed02ae40a68029300a0a11fc1c3326a0ec96480588ed321ca81b4c962a051fa58b4c6c107a801b800b13fb2a60ae0ac13e2a50687a13e4242df8) (cond (Nat.blt j 52) 0x106e0b78c29600b0c029ac076a028a40b5c01caf07f0beac19740b9dc2ae0101aa006d85ecc5b42a34078f2d32a0a81a82d31b043b01efe07be93ec1c7f07c006e84b91e11e46f04a44bc30acf41ac2de00a4f42c2d0a6a41cac07c0769428a10b9d02abd0ad9428f100dc875044841e2c077c05a59bc1c6a1c6202cb6006e11d86e51dc4b449c1a42dbe0a4ec2e68202e780b0b42a2f0acf40372a0410adb029a67ad4b31620a1f81e2a06eb9fa43b6a5201166a94c32b042a6a079d83c93a82b60077b01c6666bbaedc7a065badd6814baebfdc7a0401b10ff2fb4704671262251b30b6dc29345390af99fd890bbb42d7f4e6064ac2590ca0106d8c1e3f0729455260b5c96f403add9010c1caa52b0a9e028700b1a029220ae801ba607ee81fb6063d9ff87dc1f720a70a3078abaff69e810f3006bc3f51b118c4842efd0a78140afc01d670a6f0297c078a01ba4071fc1929063d0ca83c8463c0a8e002f51ae0fe0fc46b1200a8e41ab5075982b7d0a3fc1b2a073e03ae192010a6f920afb829ba0a5e81e2606e881c7d0649cca0c9ad3218a810ef0a8d58e401a90fe4687ee0b8ec2daf0a4b0f241a65081d740b1882978071b42bec0119919cbc95a460788c4071b3729c864100dca7504ef42b3113606ca804641a72ef5340a3e372948641074f81d64068b04d000f52ed4621a50f30f8 0x10040d509ad0010d541ca40040b5f80111064b001088d2c8014da4282300528da41dbf0050880f5005441ee00056c1d2f004681fb0003441d40082a70005b52dc348226c1d71fa58183d7a64f40b1b4282d0aeb44953d41ee9072a41dfb7b1064882e640b8c01fa9075c51bc2d7357f6321710030b7f40082e200021f50a5e00086076fc01d21684b244e08d5b407ff01d26060e1e853bc2bf60aea0182506ad42aa81a35280729000859c1e65004401faa0064af0a3d40152b82ca60040bbe00105883b71da010021607f8002241ce10051e900c7312040188e41f7600513b07dc40104e83b70c60100207dd801e24a132b32c1e31320730b7a13c429652c2c350aa0a6c41bb9182db04f70a9bc2a754ec072dc2a391030ff7677740ae841bf512707cae52e14a81011fc7804d11f8ca84d42102dae253d42a73072d42a374ea4ee0ad8c1c42de60a58c2c330a6bc1cb20a206edc1dab076a41b77060bc4942a23772011f86fc4bc80d3d02a724ed0b6b41c02de50a5882c320a6b81daa0b9ec29fe76b76a07c9a1934cac10adf4047c1bd47b3271321311bf12d182b60))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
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
