import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,true)],[(1452,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40081e400e10fd00a987004000000ef040372d881001fc032e98c1001f4032a5801001ec032a180101800d98600405802e61801001d40329d80101500d97600404c02e5d90101100b97600400a100d876204007f00c876204007d00c876004007b00b876204007900b876004008288007607f009876404008284007307c00987620400aa00cba530400a800ca9550405c03ea154101500ea8550404c036a15410110a000ca8550404c03a9d54101107c00ca7550403c02a5d5c1001fc0321d541001f40321d4c1001ec0321d441001e402e1d441001dc1f002a1d5410021c0090001cc1e002a1d4c1001c40261d441001a00329954101e00c96510407002e594c100700c86550401402e1954100400a765104008500188000003c100876540407c021d94410060098746040100261d10100000007c10098742040200261908100600976420407002d9510101a00000df040259510101200a87350401003294d810000003fc100ca53404018021d4dc10040087535040000007f04021d4cc100400a8725040000008f0402a1c8c10040065426040000005f040195088101800a4322040580290c8010140074322040480190c9010100064320040380150c80101100a32130403c024c844100d00532150402c014c84c1009005321104000000bf04010c8081004003210504000000af0400c840c1 (cond (Nat.blt j 2) 0x10dcb76804017d0fe976804017b0fd97680401790ed97680401770dc97680401750fb97680401730eb97680401710db976804016f0cb97680401bf0fe87680401bd0fd87680401bb0ed87680401b90ec87680401b70dc87680401b50eb87680401b30db87680401b10cb87680401af1b80f987680401ad1b60d987680401ab1b40c987680401a91b20b987680401e00feca580401be0fdca580401bc0edca580400ed0dcb9580400eb0dcb8480400e90dcb7480400e70dcb5480401b20eca5480401b00dca54804017517e09876380401ac0dca5380400bd0dcb72804016f17809876280401a60dca5280400a20ba942804017209874280401b10b654280400b10dcb32804016c09873280400ec09863280401e20ba43280401e00d943280401be0b943280401bc09843280401ba0d743280401b80b743280401b609743280401b40f643280401b20b643280401b0177065432804012b1340987618040132098741804013009872180400b0098621804016d065421804012a09872080400aa0986208040167065420804017e074320804017c06432080400a2098610804013f06541080407c03f72d0101d00edcb40406c0372e48101400dca90040000006f04036ea40101400dcb840400a000dca8404007e00cba830401c036a6141001f8032e9cc10048c03ea1d410039448402a61c8100206c 0x1cb543190401f7fa543190401f5ea543190401f32e9a8543190402e7fa852190402e5da8521904033933ea87521904033ca87421904027fc86421904023ba9542190402bba854219040377fed3219040375fec3219040373fea3219040371eda321904036ffca321904036deca321904036bdca32190403690e3cba3219040367ec83219040365ea83219040363320a873219040361fa5321904033fea5321904033d27fa85321904033b2f387532190400b3fecba090402efed875090402ed2f2fa875090402eb2f0ea875090400abfcba3090400a9ecba3090402eada8730904026dfa8530904026bea853090402bf2e4a8753090402e2a87430904016ffa5430904016dea5430904016b261a8543090402b52baa875209040075fcba109040073ecba109040239fa85109040237ea851090402ab2b0a8751090402aea873109040231a853109040139a5431090402a8a87210904022ba8521090402e7fe321090402e5fd321090402e3fc321090402e1ec321090402bffa321090402bdea321090402bbda321090402b9a8321090402b7f5321090402b5e5321090402b3a5321090401750fedcb80401730fdcb980401710edcb980401458001058c00c5bc0086c0013616b0dcba980401690edcb880401670edcb780401650fdcb680401630edcb680401610dcb96804013f0dcb86804013d)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40475875ca0b040235ba3ca0b040325543ca0b040231ba1ca0b0404b5321ca0b0404b3321ba0b04046946e875a30b0403f1854a30b04046a872a30b0402b5762a30b0403eb852a30b0403e9851a30b04043d462875a10b0403e5853a10b0402ed543a10b04043c872a10b04047d321a10b04047b321750b0402a3621730b0400ab2a1627540a0400a9217540a0402e1617530a04027b627430a0402bd617430a0402bb617420a040275627410a040273627310a040235fedc989040235fedb989040233fecb9890403f9fed87590403f73fcfea87590403f53faeda87590401b5fecba39040225fed9839040223ed985390403eded875390403ebec875390403e9dc875390403e73ecfa875390403e53eaea875390403e33e8da875390403e6fa874390403e4ea874390403e2da8743904026fedb543904026decb543904026bfea5439040269fda5439040267eda5439040265ed85439040263ec85439040261dc8543904023f335fa8543904023d333ea8543904023b331da854390402393a53aaa875439040165fecba290403a13a6fa8752904037f3a4ea8752904013ffecba190401b1edc9819040379ed8751904037737cfa8751904037537aea87519040135fcba319040133ecba319040374ea873190402f7fa853190402f5ea853190402f3da8531904036736ca8753190401f9 0x1016a61d768ec1015e659368ec1010e715368ec1010de15368ec100ee6e6328ec1015fe1d728ec1015be59328ec10139619328ec1010b6d5328ec1010ae55328ec1010a615328ec1013b6e72a0e81015aae7294e81015a25f294e810159a1f294e8101592db294e810158a5b294e810158253294e81014fa13294e810158e1d6e8ec1014ce592e8ec100fce152e8ec1014be592d4ec100be65aea0e81014fa1d294ec100fad38615290ec1013f949d9261ce810149592614e810148d925d4e81014d2a1f8cac1014caa1f4cac101492e7294a810148adb294a81014825b294a81013f8ddddb294a81013d6592e8ac100b88dcddae94a8100dc5dae90a8100dbddad50a8100db5dae8ca8100daddad4ca81014ea1ad0ca81014e0d9ddad0ca81013cd3e21d68cac100fea5d28cac1013d21d28cac1012fe5928cac1010d61928cac1010d9d928cac1011c61528cac1014a11be1690ca81012b12d59261ca81012cd92614a81012c5925d4a81012bd9260ca81012b5925cca810108d9214ca810109191d4ca81012d61d7286c100d9d50f286c1013e54cb286c100c85d8ae86c100d8ddad48681012ad2c21d68c6c1012ba1d28c6c1010c61528c6c100ce550e8c6c1010b614a8c6c1011cd90a606c10139cca5d4681003e4bbd89d5068100bb589d4c68100bad89d0c68100f9191d48681) (cond (Nat.blt j 6) 0x53b66372d6810178e5f72d68101785a9a5b72d68101ab2e372968101aa93966372968101aa25f72968101a99ab61f72968101a919f25b729681011aa5f6e9681011a19e25b6e9681019da5b721681019f12eee63296c1019eae5f296c1019e19fee1f296c1019d99bae5b296c1019d18e6e1b296c1019c98e2ddb296c1019f2a1f952c10199ee5b692c1015fe5f72d281015f598e5b72d281019865b721281018fe5b6a1281018f65b71d281018ee5b6dd281018e65b61d281011e663715281018d65b715281018ce5b6d5281018c65b695281018be5b61528100adedb5d5281011c6e63292c1016c6db2a1281016bd89e5b2a1281016c6e729d281016bd88e5b29d281018a2e72952810189adf295281018925f2952810188adb295281018817e65b295281017f95be1b295281017d65b215281009f6db1d5281009ed7c65b1d528100eed7be5aea128100ee97b65ae9d281017ae5ae1d28100ee17a65ae9528100ed9589dae95281017965ae15281009b578e5add528100ec72ebf8ec1017caa1ff8ec1011fe953f8ec1017baa1ff0ec1017b2a1fe8ec1011e6953e8ec1017a2a1fd4ec100fe6e63b4ec1011cf553b0ec10178aa1fa8ec1016ee1d7a8ec1011b7553a8ec1011af153a8ec1011a6953a8ec1016e2a1f94ec10119695394ec100f9ee6370ec10118615370ec100f8ee6368ec1 0x100fb964043ed90a017bd0b963280429962601a24787dbb6d854a056af63fa9681014fc895edcba49c48a5de534a90a301781df1288f0cae8bb83faa1a013bf014f0481de96f9280d0985328041880294c0c1300294c4c1567243fd5e41e41ccfdceefb7214e41098542804c8edb21528100b6424042d9086010b62108050854c2c100fcd6cd1d4a95dbc0294c8c15fb728c64152f0f92d1097521804ec01c81b83f725a010fb9628045b09b150a8c6c1521a30b041908420100fa94dad9328ec163516d1650097544057e825d50a015a7ea542190771fa96c10fdc7480403721c011e9874ca3b0425d4ca015bd532a10b05d0b286c1edca1090405f11e743fedca309049e150a8c2c10f642080404ffecbfeab04056fed9fb8b04056ded9fa8b04056ddc9fa8b04056deb9fa8b04056bb9fed8a040565d9fec8a040567b9fec8a040565b9fdc8a04053fd9fcb8a04053dd9fea8a04053fb9fea8a04067fedfca8a040539dc9ea8b040539db9ea8b040537cb9ea8b040535b9edc8a04052fd9ecb8a040531b9eda8a04067152bd9eca8a04066f52db9eca8a0405ff52bb9dcb8a04066b529b9dca8a0406ef6f4a87fe5b0406edb87fa5b0404fd98fed5a0404fdd98ea5b0406e7d87ea5b0406e5c87ea5b0406b4d96ea5b0406ba97eca5a0404f7b98da5b0406bdc87da5b0406acb96da5b0405e5))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x7fa8c424101ddd0f518d4ad9e428509d4c6814b6018ddacd3bcf1a162d1a35b763951b071fa54219042d5dc9dd03a0480d0828cc544b98a1b13a5805f506090194842014e417a6ae0b6420804284b9cba49fc28d49c3fb25a010dc96280725fa96c10b97528042cee5f28ec14b0629731a05094c428156c018ad6c5da43d43fb2da0176e00cb985045bc02615101678b84ca3b0402ea118167000ca435045bd7ec5c569589c03b729c1207b02801c771fe96c16b3dc8ea5b057d04989b02f36ffb22815e31b6e7a9ec1168b97ca4b0490a3675b6dc74a0428c2842958f8290067957d6b36215ad57f1691630fdb96805300a543107b7290e411aa66a1df41e0fdb628043f6d92010fedb6806db28ca811b61a80bea84ea3b05ccd0d55a41841bc1d004382d5d85817e0f982e83f72560106976f1bd1b5425073dc6ea5b043f71da016fd6fb6f12b56eb00dc8650403f721010ab5bb5b1384dc1b41dc03ed90810ca9825d4c2010717e7595ac1d819c1a0043006a22c2364ac0600752e22ea06406106606500256d13157b40f19ca50acfbd7104cd6b429d2f53593cd1a5833965a6dc01999cf15b04c15e8400a8533046a49fd98c06643ec7262a006c6624ba1a800a54350405681322ca7e21c2b02a003faa1016d69dc5af26596ca32a044b02795894e01a07c804275650a55a512b06120712f (cond (Nat.blt j 9) 0x162373b37301988032e8cc14f736132b060e418217e76a966fdcfea8a0444e801cc59a4cf5d94a9c3bcab43fb2e6016346b60b10b856c1332aacb7ea5b072e3a96c16be66a7736aa3a63a06a43381b616a66e15ca21d2e8ec16f107a742ba1b057a04d4e804d3b2d4c6411e1013c84ac89078365fa96c1cb4ea3b0403b2d5410fed96807fa8c8241ec54219048bb73fa9681018987b1011691399085d42c10f16e5e542109047d8062c062c87a45b45a41e83fb2d6016622f200ba54605bac1f48c5bc43a542109043c49808f96a9be8cd8ce17887a01a4e0138dfc479401d508810fc0ea1e600a8545056bcbc4ba84210905f98b66e217430a07b7210e410b97218065f210a81012ed8806f478c18665f70645273801d508010f40c75428043842e950a011bc5a64fe4b42e86360b97428044e5fcc4d58cddfd2965d328ec10fec768041890cd0c41d0c420100ec75505e0b96108042e58820196ca31a065b150a81489f407bc5f31b05ea66c06706e50891ae0b0a20ba532804bacbfdbe5b8c8a41804cd2f50ec50fbdcfea9a0458bf94c8241a94e53b049f1a91ab051968807b74b907d2fb6f56250dc942804af90a5cc681429851a052f15f9aa0c9d4428101ec86b1d997e07f1ad0888aa069802a14dc11c4a449563c7fc1fcd0ad2c1f82bc03a94d41120629831a07fa94c64100a8313050 0x13bb07c16d00a542504192c3281ac61ac1ed8e1b6007532404a6e907f00cb75504da0d929538cac1ea5210904032e14416a167700752120403f94d417addc8fe5b061f28ca816fb01a9818383f63f8ecb8629059edfa03ab2d7a8ec16f823822a6e21be01abc1bedd728ec13aa6bc060c80567202e5d52010f5187b03e42063f10c0ed97c0056577d17e0974218045e85bcba0b804e99f8690da8182ab6c874a042bcfe71d7a8ec1672017ed59d48509c6845dd9e52ccccdd8c02622683c5d85ac019084810b9621804b09ae87806b17e12c1d80cc0bd99d9990588ed1889df0400a26123f117dd2bdcfccbcc959d59b45865f28ca816200a0217530a04067f00c975504032e55c136407473e23c6b61ae1be1b60eb2b42a652600a8437043907dd9ac389b944c25b20ca81666dc8ea3b0404f4975ca3b046d5abc0336234063a0fe8e88e90ce818aa5e20bd5ba4201b4ec9753905ab4066c148c8cd019c18e6062f4fe16810d0e88015084c10fec868054e16f95e96d1aa8ff0fd25d720ec1019c9d914b126686ea0e50ec6b067c54b80ae8dc002950cc11210e34c1a8595c9e5d6e8ec13c32150a011311f53353b196b542a059f124f656c5f400ea54504190c4201ea53109050bdd942588420186b542a07a908424167400ecb850446afec87439061f290a8106173d005dc8fa5b0538caddf)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1063cdc9d68c57a166319f9c9a5e9dd9c02e5d4410b9ecb7539059fd7d5cd418ad191947523060f8182776f0639d5ec92351f57391f72b72af1f60694b96e7200063c1c9003298d0177d63f00a632305f88193a1ed4ac1dcc83fb2de01062a4187f00ba76005180db119bb2e18e416795ef060e07813f5da418210638431ef1f11c7c09ed2cc8bdcccac4aa418f2d78cac16e0002dd694a9ca95cc47848b56bc06fd064d1dd98e079d94a60652dca038583660e25a400ba536059d57afb2d4c2410e44e0087b02cc7a82bc03635a377300eca3505b804060cdeb0aa0aa9d887a5cb018ba0985218048bc89d6a52365369b85c32b048b007e90777ef57f064b45cd9fdca43905ad8f782ddfc9cf90868c2c10b101f98192a76c62e1bd3d1f11805c0ad8ac0ac9cc1cb0988893f728c6415151b300a4303046c52d94983ec913f19ac81c8b7ea0f022e064c95728821a30b05ce725f8cac1dc8e32b044d25b208681006f41d4842011b24a81b0b6c852a04c855ec6e46b402a622a0ae5a01ac0c6e84a06fc2dd0c2012fb01aa01a0fe1f800063f5cfd8846c02dd4ca01063e9bc02a4cb8f925ae8ca81cb7ec5b042a15b17881e7b14c42414a77bd07a0d96218061ae8ca812756edfdca3090772bf8ec107917e67f7dedcfbf21f8cac107f72601af5ebdacdcd44c04dc1f41a1ee516e70a032b325 0x76e3a96c1db7ea5b05f84cd5e84ae4588cb4ca4bfcdafb6e8c64100edca1042850e51c51bd0371061e4f7a1b74ca3b043080192e41871061ad6bd4ddcac00618819be060b0cc1df08821cee86c1007531204eedb5319049a15cc65a3061b40060f91a818721fc082a02b048c186c5325aa72600bfc028c814167e2091099c028c40412645a786b532a04186800cd49b43ca1b04952c0fd0003fb29412fc3324ae4a8678db4ea3b076d7a8ec14a823dedba10907fb2842414f0b42ca1b043da5b6d0a810085ff5f95a95a123f7673ab3a547919795dac18e34a7064d7fb2d0e4143c32a1292b21fe108b150ae86c117c7bfecbfa5b0405a557d7633a7fecb75905d991f1a994b1c81fcbb2fe8ec1017c1cb1eb86a46c01e8196c6701ff4a21c8a88c12d88856c022767603a437e401edd911e9ab989089489089805ef065adeb59bc7f8622f5af2716b54a14b52291a20def4db4dac18c5ec7e47e93a47f18a5d46811fa017b43fb2e2012f277e0f52f417f7aa66c0c8992a819681fb064807c11f87f52c88b01dc277a5a61a81ad2a006007322022122200186a1f20721f42311750018ec5ea00ca73405e9d9a4029cc8c17ea2401d50d81065a969c021d0c412687620b6171061e8d90cd91f840ef2ee2ea76876427a23c06d5a07741291ed3684a4524060b94f210a8c2c113596c842a040) (cond (Nat.blt j 13) 0x12270680018ed0a62b22e46fd0aa06906a06bb6d842a056b8ab80062e4ad42c9bd4af08a01b41b9ef5bcc197b3231019b926c06b7f13a31418ad746d0cbc6064e43fb61a0133e064e9fc8e9818327fc2761eb0952dcc018ec4f2019fcacc2c1bccae88981ac1b1eedbc419793210dc95480419b62690687ee3a000985460418a9646c0caffb28c6417f8062c8898a993b13b929150a842c12a772572b2270a2144d82e5cca011e4167973ca1b047f909cc428177600dec898adc89dad5dcc8a00324065c029cb7262b707d1819a057b1fe96c106084ad1594187154adc8ef67b1d2812f8065061f1fda52e14e813772d0a5d468102e7214e81279063fc8d8bd1fc870db932804dcee57286c1574329510a05d9c036e7a82701dfe89cc9d6e7215281063e88c4bbdfb436e552010db942804db6e5728ec12a8429531a05a94046c2a52a618da88b1fa0ba80061f5ed48ec4ec1d947a100db960040372580133d3ab3e93e55c2dc2d09ffb23e96c11fd46a37c7ee378062b818784680ca84183eb6d874a04a8cbfca90acca89efca84d9400710637b0362061c87f9ef8ac85264d85ea3b07b614c6411e107531080407c9ac9f5ad818f613a8ec1843ca1b0610b286c196d842a055903ec0061bc029508c1da54219043fb69601eda4219049b899da9c8a5d06400fedc605db8f98d88f903fb6e601 0x4484ee8ed862f8061b88e8d888edb901d57b97c97e191b301bbdb329063b4480182b6403b72541388841966061903fb6a6013b16bf0f06bb136dba96c10bc3b2b97da5b04bcc186933d3a94819af6c1880062e9ba83ecc9142818603ae0ed06190ee0f987f550609829cac0900edb85043fb61601069061e8036e1801147897cca0649c03b6d5413a086db52a04bb4b4bdedc3109040063edc064ac1aa95e37230b6142e42e80063e818b26e22a8307d41fc3ccbf003fb6501060dce94391abc183b3af3bd31a064a41aa735ff4dfc19a5611202e150a010b1061c8f9818320c6ed781c802cc36d50a010b50b601ef97a818fe1bb1bc19aa12925b6d4a81fec310906d4b0c6c10018aa15c81ab86d57986de5b550a8196d852a052916e88ec0063bdadc18a7061bc01d90c410d75428042dd50a012ee1aa0be0e500ed98504d84cf42d8b3bd6616a1065fcdbcdd418272bb065c4581e85be6e17292c16a6258b86b56f803b5d5410d9620804af03276334060c8ed0182096b852a046a16c52ed402db614a81b6d542a056b91e08bc00638ca846842f1f9dbfdbf41dcafcb988c81e019a532d0609ce0678c9d81d4196d7fb3ad3c18b7067065a419631be0fed76804b3380adfeca43904900754310418ba062e018b626697c854a04182906632bd7ec84a043b6dda0126bb7d854a0422a8066067)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1065c0d916a96b0d99fa839004e7062a52bc19250f10db9528050429750a04183167f429510a044f43a403819211660c2e818711386e33b7062c52bd2cc54e3062950dd0e488818b727f3b92ba2fb192c4196b2bf5a55a7427530a05ef8183267e0bb0bd13b0bc001a61312c4186f164063fc4d9b84ed403725881265062b92b0037259012bd4bf062850cd8ac93b52f700dcb60052b0ae8ce8cf18a61468116200a851304300a5311047e98dc062606aa0d332636672ed975390509d442811004b7061e51fc18ab0e142d0b800196072806accac44c84e418641fe07e26736207406491a6ee7f03aa0629040679819e023b07f0a93b63b207812b0a06f62383e40d9742804cbc9c9bec1d82b18a5894197762f004310004cc888c1e41e0bb018763aa42a062a00068cc193d725061ac99019215dbb566f777106afc01d4c801064984fc1c4196c1fa00a8547044d03c8ff4fcc3dc5d0498032e90c16f0483c8036e58810f343d402985bbfb28c241842a31b057ecc6e9141871425062c7b6e10e4100b8540065ae10a815fa1f962400183f3eb00ba860044064e87de1ae90a81750a8c428179d017fe18a8c6c1cb5410904193b67701bd08cc18f05f01ed1f15fc5f2541a30b0546750e4064e418a51f13f90619404fe0e757a0619806f1230063b5ae43fb6a2013ea0e4060b1ad8dc8186c32a (cond (Nat.blt j 16) 0x1025ae0ca81532db8ea3b058f4acc0062e9242c4782b101808077c4cae4ed8f067d82c0217042a472063d80066cddec18e1385ad22b80e818727100a7437041b65061e86ac5f43c9da01e45b07102ece885ad198192c4a0063b0307b00a7303047adbb428419b90029d691a909d819b801ddce00a7540069d08424120594ac83886985e1d8c59c36dd0a01061883065a036dc86016eb2b56b1168074001aa0066a818b81c68c92680ea0702b3062b831e40732785a25b8069e01ab0064801a3e2b50639adf210a810018b606f5f6b7ca42a0418e301db819a614aacea09905fc4f418aa067910891c11c803b728c11be375008543305da0fb818e82aa06d6aa1be6e497ca42a04abc0062bc010840c106cd05e818a50ba540804ac419344f64e6005410104dd05a818b706184182d6f54697cfa4fac18e35ccb538584e3065f56e56ec186546b2ec2b1001a74067c81af117706288bbdec9f00a85430402a550c1064c819304f44f24e44e2167062e018b46f24bc4ba3e6065d0196e50037218010e4443a0f2892ed0b94208052f83c419f1060f1db8ca03dcf981b22007532504a0053103056d08ec19ac00943130430f1329750a043c9a983c45940571b93ca1b04df4dfc006281cec1ae62e47a71c025d48811f54c192616b202fd2e0187613d6e83bc28b993a018aa43c2a308ef8c80b4b6 0x1064adefc1a33eda542904fec1b632b212500fedb4046fd2e52d4ac83fae5a013f22b92ba065f2db7216815f35fd42d3ebb97ea5b046b8196a43e001a2306f3f606cf908419271fc06e1ee77946d0659fb3fb6a8177a06aa01aa22fd4c5845ad6069811b803b6e4414eb3af0bab6dc95a054cadb6a12815632bd3bd7b513f2b1064852954cc18fb3eb1a7098421804021d09c10639cd5f3b6d954a049060f818f2d95ea3b075d7a8ec11a40b9532805084efee5f616c15f0324b9ec85a065f20ca81ec8fa3b0406722a184ca32a049e0bfee5f212c101d067ecf9018f51ea706f1d9d0ec03725981110f0df82a54d098c1a2e4ba069c04e4fb818380b9ecafe3b059d4fb018bd3b5225d85e32b0401bf2e843f4bb0659d927723a06db43658ca013ea067d879571b71a40958857a21a5006f4b990f52e41965069ac4d173e90648cdd0a1403f6e141063801868d87fa3b05c8c19b3001b79417e818e401ebc19314cee8f9478121b273d063ad2ccb3e8166067846060bdbfc18291681b6162101b6d3836e4c6015e25e0063a018e2169b9c832a04193b27900192e4b02886544281061c418a53eb6b1063944f56fc0064b12b8d1bb63c3bb0c2adb98efc865d42816232007a8064a92b18e825d4820100521010418a06ac1385ba06380f98186c0097542044f04fae728ca81219530a0436e48601)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x4ef8197f00c06f908fc2c4195ef81ab100da962058adb9418a90031fc00db966044ac5801b65001a20060a88ec2b418403b694c11c01d9084106ef819644ee6ec67a062e1bd8506698b8d1e8bd539818a81ad1296ba6bc6be76c0b974180479d05d482810b6410805c9dccc0069e8206ee99d018ae6ee0a713a3b36ea06291ad8006bc4193f2340a62267b14a56829c1a6543942e06dd990f25a15772ae51fc4c0628c491ad50e10d056b76b906dac1a3f561741a30b0538026104201473008641704197e144d84d47c002300a25828c1a61064ec889eb528550ee57d1ea435201a41925da4e32b04187e6bc5660ff4642a94337ec3d0a41b712bb77e069b031331ee4e4b97da4b049ac197b06846f0124ec0a0068f88b41fc5269061d2d530cac153f4310650648419371fe7a947d0ea5792a60fc430061edae5fa46e0f856b76d78cac11eb86b521a0419ab065ad3fc038193422907b1fb7a647a0e757e5767e643453207c068e836b674ca32a055e453b2068d419a52ab001a2e313998894e81e90b089c1e4d7a652e064c87e5e911e03955d0bb0b80192a3ec064c1f90ae01a3606ec81870feca2190451b23bb5a91fa1e76a11f4531065a41967b74ca2b053e801d0848106694284792df20ca815a42be6224f2001a2907542722207421e847529064b47d1dfd1cc3815bcb9caec19253e7 0x147f060336067ed4bc798e6a332f068a4b065fddf418e30639539fb73ea2c1526067d019e80edc9680570624b1460c97da5b049974da3b065d768ec14204a20c9720804325d0a0177e7e2065cbfb6842411fc973da1b04006985d72330c9419ff1bc067c4c88ed4cd819ed7f7066fd2a51f0d8d1e4186f061ad3f52f419eb97da32a0403b68cc124006df1a7202402a149414c021cc981067b13f019ea4c03b28cc100dca330419b84f2113d81832064a9b8818b40699818e02e5065c8decafd3b0721fb4ec14be001b754dbe4021d480106fb8029cc9817254bfb690e41feda5290403b68dc128b52a062e03a9e89d932174cac10b9720804aec3068f018244ac066ea5f690a812b106a851a9bf51a006f4421730b04bed1a00068c88066f01ab253e4f06ee06fc956fe7206ae6f006f8818ec5802a0c8417297237fd63f5ff6356314e7fedca390418b0feda30907fb68c64100dc3230419a577b739b64c32b051764480068ac1b63065c49982e08e1f8d2dc19b14c1beb39a9418bf6ff66b201aed3681b61418233b40638d78c18af72172306695b9dbadfadfb5bec1a716f953900a85230419b6fea520907fa9486414b635d80fe0e1f2008ec43644bb5370678cf06ef89882d08d1efc63f74b5066cd3b5bd7b6e14a4109b89bb9bd97894d019a000d06f959fc18b96f90b2062cc18af673) (cond (Nat.blt j 20) 0x65d7286c1288069b99193bd39003214cc1853ca1b07fb714e41462b7dc54a041ab806bb13ec006bcd6f52c5bc58c49881ae54376f9851ca0b0484350018b90a500fedc504dcc183e068d3fb25d6415b9fedc85905d26c23006b810810ec18ee94c853a065f214e810ec9428048e90b90bc19a9001aea07e4ba068814e98b92ed2a09f93993841bae4b653e381ec0062c41f4db01a311418f7062bc18ab76753d4fd3fb068ac2067fd4e418a932d4bd7b97bd7af6c1e8007c062a93f01a2a0775db825f7216810018ae07a068b83008754004197b062ac18a76fb39d8d4e53e4fc4fdc1a2706094fbdfad70750018ac07806c896b8a2fa367068b15806060cbfb728241072378201a27975ca0b04fb9ff0dc08c5b812e52b8196c853ca0b0500dc854804006afc1cd2bc19f552f6234b047d3324b64bcda52109052a81ba2c85da3b054c41b40070060a81ac1a20369001bb106f0680688c1af95a55377350707632529c706ae452fe3343e7102060a41a819ff368001b81a225320688019f052a4ab0621418f8066ab217b4ec1653dc006c061f8187a73e52c4ec06b89d067e818912f2068001adcc5a067fc19a37a10639c18e94b54eb52b067e41a1633385ca32a041a2c1419ec46533c4a74aa063b018e47aa3e8200061f41bab069b41a5cbd807094029cc84122306bc95f81a40294c841 0x1060a01fc1aa60018f706cbc1c290e306db475fb5317b57a97bd5f95ab52d0d3b4029d4cc166c76a06c801b2c734065061f01b11bc78019ae060981f41aa40018f50709c385e9c1b6b157e5eed4ad6954bdecd7dd6a4029d4dc152334cb54d01af60c18c1b2a4fe52008f6f263a0bd5280018f35f752d533064c5290c989f5fb44002f818b00b90796f806a800063c41bff0bd06d9d7cd695e8c1a713ac5a10b6381b2747b4fb4fc761763071a4197b4e5278102a03438349066dc192f062cc18a54fe4a257d4fdeca31090490b87ea5241e7636060d8b1e2001be0068cc1bfd0bb5a3082981b655f1301b257614e30b40c406bd4506bfd1e41b41a6f06bad0e418b3062dd4ed5ec1a69202dc65354f77c182d0700619d0cc006efc1a3206ff02e818ee2c1b2473e065e09d41b645f07604e2071982cc2e990a0100ba641041af200b7641041afb4f64f54750693a6069ad5fddf5bbc306b9d0d418af062cd4dd5dc1a65125f6952810740b24ef5302374f23a268ec01ad0b8006fdc2d52f50c05066bc1927062ac18a74f647a5755354f5feda539041a620730b052e831a30b058b519c3b658a01002c51a86c81921063f419e3060bd5c54c49b81cc1a3f0740018e40b00620a937f06990186c06ce97b01ba62605e65785d3e944ec4cd061a9a0abfedca1904ec01a3f0ca3208055328ca81))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x1b9d854a055a3fb614e41fda3109041abc72e003f4193106e9c1858d55a837e73ee56b06d8ddf55815c419f753e063d55f425d08201063e16f1a00192f06e95f6335697ed7e15607f5631252e45081f82a5594006d983e9f801ba4798c9fd17882901b1d56e53d5246a41ed0caf55901a64081abc0b506799bc018a006cc00765060f41b2f061fc00f8064e9ff02cc1aba00192b0f706e85b62f1a75bf302069e43c81a5a06a2be56b53a73f3418312bf068940064a9ef01ba0698b9fc040064202058c440eb6208041ce0104ed2c94e55896e98b81ab85bc6a43e67624ef7a453756806390737c3af53c53d53e0019277b906df5762b7ed072fd5856e58b41ab762f5bb2c4e803ae59010eb6328043ad90a01114cd59018e64faff6a281069c59fcf855a5ca418f35eb3aaebfdc8a040064841b390ed17d0eb9548053d9cd1ce99d83ae4ca01069b43ae50a0106091c067e0ac47a40063f41b73358854ddeedebdf8d7fd6c455330c700edca5056a01ac18be06cc9dc00063ec1ab30e77ad06dc4b5ff7e10d4c54d5ee57f49a559c18a7066cc18b9b9d874a047914e9db81b2452906cc1ce01a51cc18a00018f906dbc95fd5337b77ab52a7bf5fb5ad094a14e419bf214981cd4900063e01b30070a83901b6e217f14c9ed9ea94a57e96b13b8366e76c06c881b2e736072061f81b91c478819b0 (cond (Nat.blt j 23) 0x4183872c065312810ba16e8ca8106c9c321486010e3001881af967b7c19a5064d4187d5b73295a67ab00184806be090042104041d60101ae5679747b81c6d064cc1cf1fa531090425d4c601004f9d10506ed018307207245b8501c6a5be0c3a19b19a99902b41afc06c90fd19e01a2eedfcb8a04013c6c20c1bb26fe481c685bc4d6d9406289ac8fc82ac006f8c1aaf619dc0065b84e81ba6641820281b6a4b5501cba009754004c9109d4828106bb82d4306af19c32e5482415ab23357a561001ba2136181b6655ff12c502374ef072d01b766f86f656030bc19c18895e4d06cc16d16a83714ca0106b8d8fd8dc2fed4f282c1061f94c7282c17af843ba1b051840065941aaa06aac4c5006b9c557f4ae66906ad41aa5115b50f58e42c02ec4b028c1af346b5a43f93e706e8c32037150a01060d81878061c12991840068b419a54a5061bd180012e064f16b82cc1abc638001961301ae31c257a5a106dcd5c1eb4012c66406ac01aa06eefa54209041c37edcfa5b056a83941ab806bb18d02d049550b282c157c97dc54a041b6e0049c1979063e53b0306aac1a7b6ef6e906a3f356f633fca3109041ae45ba001af51254ed66163f0edb968041aeaedbfa8b040064d84881bac5e863e63863c06b981998e95bd5c01b687f421e89fb018fe5653f31c025d0881539575065cd39851686136ab 0x106e9f2dfe96c14e10ae86c106f532ca0b043b610a0184dc53a040066ec69dda41c7b4fa5e306edda9d7e9f9d2d25ed50a814b709721080418e5077062ac1f01d8049650691ff81ae6fa4210904d19d95d85cfdddd3d098c707a5bf0d85428041bb213d0736aaed8fa5b041b6312b06cfd7d018ed063a4a4f706fcc048f06fb06801ce046c341bf65ea47606b8803e90d41edcfa3b04876073a5a877200fa845041aeb0745fd13806cac1b3f6a767f127521ca0b0418e800c542505bc41d10d01be196b532a057b419f2d7e8ec17394736b306fadd87dc32a041b36005dc1c6506bec1afd6ad6af00cb85306e1728ec106cac3d16b58f41b3706b8c3fc1f40081d3e061d9fb01a3806be1fe9aa80141a2b004074d800c1d3700207580006b9c5bc1ae906e54e341af320183b07b144a81b31072affb71d6410c5a52a10d90901be62f3007420205aec6ac006b905b025ec06be8b281af014183807806fa1cb90ac183e732060c99e99e19d99c8bc41b2a5b106cc9089a990066c81a3c5b45b55b6001ae306edc5ac906bbdca5cb51d4898ee01ba15755ae281be742a101837060f5cc41a910e8071dc193d73b5265bf5b53ad181aa9085999cd9d4fb41af93ee629001ae206b905a81830241be6201aee72c42900a7520041c2400ba960041834071d148d6cbe9c8424106ee7e9484241)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41c2e3ab79681d16b57f007bc1ba56b716106acc1d4c820116a17b1641651665a70e756c001fc7b41ba36b51770669c1b7d06cbc1939065cc1c01c233a87bf060dd9b46a01b3b06dec5e82e14ca0197dc32a045dd58d394007b07c074b07a81d2a4b6077281da9441de20778169c0294840100a53140401d4c50106ca55e401d4840106900fa5350403ea0d41070d99901b726ee6e616e064c01b41ba20640d853280402e14cc106e06a0a600785106e8c1d214ad06e635098ac1b2f06f9c3a45ac0067d01c2c1e0401ba262d070998cc1bf0074812b01868071818d18b827a27a05ea53157b6fa63545bb01b7e0a4541ae606ef1484006ebc6fcf06e841cfb0721c1979072b41b656f906e97fb6e164100db85505b8c2e8036e544116612e4c3958c8dfee771d28156806fe4182d069ec2c86248001baa0681ba060d0a16700b985704197306da44d84dda201ca706cf41b3f6ef6f10655f506dbc183f5f16a100db953041c3816212a3c4b4bb85ca1b044c55981a770aeed9fa5b06e77152810ed9428041bf294dc53a0400601b23c206dd0182c7740dae9af1ae17b81b6006de15b58c19f801b1071884c1c01e06ca86c0488032e84c11390609c1c2f771073bd1ec1829255a950b286c13ee072e8295c881bac62e72406fb81b3c0fd0a706fd18841bbe76e4ef5676e806eaad4f286c1 0x57e90fc2fdcec1bfd06ffd4c723b69681874da3b041aed00734c44a2505560edc848043b72160106ff03b721a016f5062b41d77061f418737ed061dc1bed2a06750e6072e5dc58ac5b1a8dab41c7f5f46ae6ac627fdca109041c680edc74805ab40081c7600329ed40181bf80070e25ff00718186a00676700576c00576900576e0060bf06b8c0181ba000506e9c0101ba800306eac0081bfe002e489c306ae7b728ca416ba73206f900225712101ba90c21211e06ed06f9c5a06bd9e44b41b73002d81b6606bc1fd819aa070e80223690081ba7066f4b100071b9fa9fa13b802150d4167506b94014b0052100041b23063e59a42002067c05843e9b980068c423e066b671062943071f401fc068f84943e05b9b9001fb066d56a01a0206aec1d270f20f76e31a516d07206e069067070e4007199890186c7a4070e0006fa41a2d1f9666070fc365d5201219e3b67e9ec10748c1a39068bc1a25067a419ef09751080418f07bc66a070981b2066006de81ab6fa7421905691ded6881c330619c006f907d0b1019ae06e905c45c839d3d9ee8da42841b7872c06ea9af05f85985fc5a4863e0d9d01d205af7a25725ad069809061e81ab4071d05b85c037214e01001be21f206ea1ae8590d9c1945f1ee01b7600b98530419ab06e841b7f0c6061dc18f9071c45b45f85ac1ab10e8765f714e81) (cond (Nat.blt j 27) 0x12f2141bb8ed8fa3b057e65f60ca8100a07906f0741c1c81de120b27f06a15bcdedc1c3372361addcec8bc1bb1534638557f57cc1ba1062d48f57d2dfb616815f4fed8439057d65f610a81002070a40089e9be80141d80104a81bbe00312906ee40081e75001b41942076841aa30699dac4489afd8c01825072fdacc18fb6b506b8419b3001a41901ce01262747c1b196f40708907ac070a01c263c485af87079881b3806bf018fa073d01cbe6b106091667e62f6e34740f46e9076881da4770070c9c99cd01c3456600d8745041b2106c8c8d610f686c1c84ea3b055842da1b0419b0b6c842a05abc006306126e781a04801aa20666ee06ff0a243edae1e981c226f21d36a6523b7edc5a04506bf47f418a10c7d41ae706bd41aefb6c542a057a9ab08a819ac0018c1881dfe06ca50983e01bff6a8b7c854a058a01cae1ba2285e801e709a590616e906fdc5113f9a843d9acde841bfd6ed0feb76805ca2dfb69681069e41ab76a30669519da9dfdda9406c3e1df81bfa068f0895c981af6001a795566990f75346b362819ae59f41dfa068ec1b230658dabc1aed081caf1766236a31746a572542306bd46d0187701879c0f6264061f81d3e0edc768041c237fb6a0c75da3b047d80368c8c106bac0069d01cac260603c9ab41ca66ae141b2606c903b418e80606aa072a99f5fc0037214c1 0x10020c2ac186b0036cd07100311bc00102a81b8011b21bc00101f419aa0040769c0101ae06fa0055c1bf300507e0639001123c9a000c1ba2003077a58e400c400206ff98b40401d01cf007c06da01bf2064a9ab81cee060d0006ff01cc1de507807d2c1d81bc1ecc3ca8cd244c18adbddaed4e18d5eec1e3606fac1c3773f727c87da3b048c9b10bc5b85afd5d018b8)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v858 : CC8.value h 858 = h 3 5 10 := CC8.value_turn h 3 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129, v858]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1452]
      cases h 5 10 12 <;> decide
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
