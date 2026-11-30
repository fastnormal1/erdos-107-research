import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100c97640404402e5d901002840361d881001fc0321d801001f402e1d881001ec02e1d801001e402a1d801001dc2800261d90100207d0020a3001cc1f00261d8810018c03ea15410018403aa154101f00da85504074032a154101b00ca8510406402ea154101d00fa7550406c03a9d54101900da7550405c0329d54101500ba7550400bb00d87550400b900d87530400b700c87530400b500c87510400b300b87550400b100b87530400af06300a87550400c1dc00df0031c0081b000a97402a1d4c100600c765104010029d94410021400a2000000f04021d9501001fc021d944101100a87450403c02a1d0c100000007c100987460400b100c96440400af00b96440400ad00976460400670ab0096540040000008f0402a1cdc10029403a94d410028c03694d410028403694c41001fc03294d41001f402e94d41001ec02e94c41001e4029d4dc101d00875370406c021d4d41019008753304007100a653704006f00a543104006e009642604006c009642404006a0096422040100195098100000017c1006542204006200a53230406c02d0c9010190094324040000007f04021d44c101900a531304054028c854101300a321304044028c844100f005321504034014c84c100b0053211040300259008100900a530304000000bf04010c80810000002bc1003210304000000df04000033c1 0x436e5d2010059832e5d201009c83b659201009c03f259201009b83b259201009b037259201009a83ee59201009a03ae592010099836e592010099032e59201009883cc2ea59201006946b8261d9201006d036e55201006c832e55201007d836d95201007d032d95201007c832595201007c02e595201005dc680261d8e01005d45f8261d8a01004803a5d0a01003f8365d0a01003f02e5d0a01005d8261d0a01008983e590a01008903a590a010088836590a010088032590a01007f82e590a01003ac26190a01006d825950a0100598261cca01003942618ca01007b832d0ca01007b03250ca01007a82e50ca01007a02fc2610ca01007982f825d0ca01007907a82590ca010021790078468c1950ca01004a84cc261d8601004c4261d0601007843e590601006fc36590601006f432590601006ec2e590601002a02619060100494261c8601002902618860100290261086010028c25d08601006bc25908601003c83ec261d8201006ac32590201006a42e590201001d826190201003cc261c8201001c826188201001c826108201001c425d08201005f425908201005d4310c8201005cc2d0c8201005c4250c82010019c25d04201005cc259042010000001bc100cba900400e700da8750400e500da8710400e300ba8750400e100ba8730406403e5d90101700e9764040540365d901013) (cond (Nat.blt j 3) 0x13a3fea32190403a1fda321904037feda321904037dfca321904037beca3219040379dca3219040377fba3219040375eba3219040373dba3219040371cba321904036fdb7321904036dcb7321904036b2aada732190403692a8ba732190403672e3a873219040365137a763219040363ed53219040361db5321904033fcb5321904033d33ffa5321904033b33dea5321904033933bda53219040337339ca53219040335337ba5321904033326da8532190403312f98753219040331fea530904032ffda530904032deda530904032bfca5309040329eca5309040327dca5309040325fba5309040323eba5309040321dba53090402ffcba5309040235ca853090402e1275a875309040131d86430904012f0b9a7643090402bb26fa8752090402b926da87510904026ba8731090402effa531090402edea531090402ebda531090402e9ca531090402e7ba531090401fda8531090401fba8521090400a376421090402bdfe321090402bbeb321090402b9db321090402b7fa321090402b51f2a8321090402b32b5a5321090401650edba980401630dcba980401f50fd87680401f30ed87680401f10ec87680401ef0dc87680401ed0eb87680401eb0db87680401e90cb87680401e71f00d987680401e51ee0c987680401e31ec0b9876804016e0ed974804016c0dc974804016a0eb9748040168 0x4047d431ea8753904047b42fda8753904047942dca8753904047742bba875390402e9feda4390402e7feca4390402e5edca4390402e3edba4390402e1dcba4390402b9edc84390402b9eda74390402b7fca74390402b5eca74390402b3fba74390402b1dba74390402afcba74390402aded874390402abec874390402a9dc874390402a7cb874390402a53e9fa874390402a33e7ea874390402a13e5da8743904027f3e3ca8743904027d3e1ba8743904027deda643904027bdca6439040279ed86439040277dc86439040275cb86439040273ca86439040271ba8643904026f1f9ca7643904026d1f7ba7643904026efea543904026cfda543904026aeda5439040268fca5439040266eca5439040264dca5439040262fba5439040260eba543904023edba543904023ccba543904023a3e5379a8754390403e3377fa87519040375ea87419040373ca87419040371ba8741904036ffa8731904036dea8731904036bda87319040369ca87319040367ba873190403ebfea53190403e9fda53190403e7eda53190403e5fca53190403e3eca53190403e1dca53190403bffba53190403bdeba53190403bbdba53190403b9cba53190402effa8531904037b32fa8753190402f7a86531904037732ba875219040329a87421904016fa7642190402e3a8542190403a7edc32190403a5edb3219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61d6e86c1017ae94ee86c10179dccae86c1017954cae86c10179694ecc6c100ed5d8acc6c100ecdd8a946c1016954e61d68c6c1014de1d28c6c100df5d928c6c1013c61528c6c1014c61ca8c6c100dd658a8c6c100e95d8a8c6c1013a614a8c6c1016b56bd4ca8c6c1016ad6b54ca886c100db5909d46c10169cde58c9d46c100da5909cc6c10069cddd89d5068100d9591d4c68100dcd89d4c68100d8591d48681015f694f0c2c1015ee94f042c1015e694ec42c1014f53c61d68c2c1012b61528c2c1013b61ca8c2c1012a614a8c2c10129e1468c2c100cbdd92842c10128e14e842c101299cca842c10159d4ca842c100cdd885d42c100c95909cc2c100ccd885cc2c10058485d5028100bfd91d4c28100cb589d4c28100bed91d4828100be591cc828100bdd91cc428100bd591c84281013dffb61d641013d7b721d641013cd29f72a1d641013c52976ea1d6410119bfb69ce4101193b729ce41010ff72e98e410148ffb694e4101487b7294e41013ffb6e94e41013f772e94e41009f772614e41010dffa9d4e41010d7f69d4e41010cfb69d4e41010c7f29d4e41010bfb29d4e41010b7729d4e41010afee9d4e41010a7ae9d4e410109f6e9d4e41010972e9d4e41012aff61d4e41012a7b61d4e410129fb21d4e4101297721d4e410128f6e1d4e41012872e1d4e41011fd0cfea1d4e41 0x4053b864ea3b04053c54eb83a0406ffba5dc3b0406e3875dc3b04052fb84dc3b04052f874dc3b04052f864dc3b0406f5ca5db3b0406b9875db3b040527874db3b040527864db3b040471b98da3b0406b1875da3b0404ffc74da3b0404fdb74da3b0404fb874da3b0404fbc64da3b0404f9b64da3b0404f7864da3b0404f547f764da3b0404f1874d53b0404f164dba3a0404ef64dc53a0404ed64db53a0404eb64d853a040677875cb3b0404e5874cb3b0404e5864cb3b040671875ca3b0404bfb74ca3b0404bd874ca3b0404bdb64ca3b0404bb864ca3b0404b9463764ca3b0404b5b74c83b040663875c53b0404b3864c53b0404b143b764c53b04063d875c43b0404a984cb73a0404a784cb53a0404a964cb53a0404a764c853a0403f1985ba3b040631875ba3b04047f874ba3b04047f864ba3b04047d427764ba3b04047e854ba3b040627875b73b040625875b53b040473874b53b040473864b53b0404713fb764b53b04046d874b43b04046d64b873a04046b64b853a04046964b753a0403f1764da2b0405f3875c32b0403ed764c32b0403eb764b32b0403f976ba42a0405eb57f875a32b04057d874a32b0403e3764a32b04057987a542a0403ef76a542a0403bd647532a0405bf875da1b0405bd875ca1b0405f3532ca1b0405f3a53c31b04042e76cba1a0405ed32ca31a0405b3) (cond (Nat.blt j 7) 0x4036e50010fed9480767a9da81c4d962a04310842012b9216530a04a986dcba309040737274426531a04029cc4c1965ba3b07f2e8c64101cc9cb4f9c02a150c177247400a7323057f539d2e50b47008753104be026150a012fd7a76766645f3425310a047c9da76a07b68c42410c8f0018accac47cc9b59b1991e8d98025884201c9da86a050854c2c186a542a0406e267c37e3344ae47c5e21ee5f266d63b3f8427531a0509cc42814fc016d419dafccc52ac01d94c411ea09653280579f72e5964101587b67ea2c101587b27ea2c1014ff727ea2c1014f727fb6281014f6e7fb6281014e727faa281014e6e7faa281014dee7f6a281014cf727aa2c1014cf6e7aa2c1014c72e7aa2c1014bee7b72281014af27b6e2810149f67b2e2810149f27b6a2810149ee7b6a2810148767aea2810148f2e76a2c101486e772a281013f7276ea28101aff6fa1da8101af72f61da8101aef2761da8101ae6e761da8101adee721da8101cd7a1fe96c101ccf61fe96c101cc721fe96c101cbee1fe96c101cb761fa96c101caf21fa96c101ca6e1fa96c101a9761ba96c1019f729f6d6c1012ff263696c101c8721f696c101bfee1f696c1019ef21b696c101bee1f729681019de1b72968101bde1f6e9681019ce1b6e968101bcee1f296c1012b6632e968101bbe1f2e968101bb61d7a8ec1014ee1d3a8ec1 0x41cc2f98c19801841fc1c8187224aa0182c5a83f23ec53a12800edba10474f52a152b5212373c7946dd7fd3304b72e368ec1c97da3b059ad8c6596e0ec1659732a0425cc82010e63485ac2d54525e60624d44ec011f4186b2a106a3eb1213b306813f09853180418245323e45a07a000fedc4041a82d43fb2e6016266365c1d40369d8810a906a0fed76805bb59898a98a0d801c83801f5306189493fa8c8241dcba219048a81fa5d6e8ec1d75ea3b06596e8ac15ef065310804325d5201cb8ea3b055fb25fa8ec11a5ae0ca81629731a056d510652108071b5d4a814b9000194c10145d0065200041ad5c81ab135d4a8101176a54281889b70eb930765f60ae36c75ed41882a8e898c1aa4ed03a8df1700dba53055a43fb71a017c8f8b90564ba32a0652e8ca8106a96ba32a05a7d506006406106306201ad41e97f019372e8c6411522a9521a30b0431884201329c6d872a04a9007766ae00a730304325882013401d880412f62e46b1361ca81001b4311ec94a13e91b90992d01a0d801808d01982620001b03fb726010feda88054953dd1ad08c194cf5ebd2c5d2310630fedcb8041b17b8e802d8036e9cc10cba76804cc88a9a94bdbb694824196ba52a0432588601b9da76a043fb6e6013735bb073331dbea76a0592e94a8100db6440403f2e5017760fedc4804b0c942180652e94a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x53bc3d61b694a8100edb8504036e18812a1b6e92811ebba42109053e21b290a810dcba78051b3b72cc241edcb43904789086cc2c1a5cb42a040469edba309061ae90a81421a30b0401264b76f17b17721c2f4483b728c64107d0fdb9dca7a05bccbbc38c3d7b6e8c64100ba313046efb72cc6414e8638004802dc2d82d1fb46061f5db1ce9ba5ea45cc3e5fc97da5b05bb830975328057ad4c47ec3f03d83e83e0ccc00fd0b30db985c1ba82d018a35a856417e2260fed8680400af7e80b30fe6a00b10bf06152e2e862e5ac5a67ec343d02e42d5ce59d02e8ec04a05f047d8f8237c2cbd8180ce02b839807683abc4d873a055e000f80ac7e50b00fb67d282d82dc1f82bde52b2e5061f94fc7f72f69da8100cb64605bad685f843fa9da01538db4ea3b042a83b4182c6eb6a75a57e50ae5a70b83560bb542f0ccc2f57a713658e81761374326510a0772e84241965ba1b0406a855488af018750a55a07b613c56227257a5a2622062a949801d948410a20a60f15290942108042e018772c32594a0113fc9db76a045b06630cb8da5b072ffb628194b853a043f2e520101f8c5d76dfa96c10fedb880405640795747aa13056e5765f607707b0e66680a7c96da5b06e5b696c16ff63a0c96328041fccecdd43b65ae14e81edba109044ff6e3a96c1070620872ba1b0400bb4a407106f166 0x41dcce8ca028184f81057bb07c07d181f801a85710a906f6e724183313f67547b1a616686da72a041c06985983f01c81d01d41f8981656ea72b31b04372ea2017b707807987cb42a041e400629c68d676e7707bd7ef13a5ea178774063a818780a43e6541a83fb612010a706a00da84204036a188166f2bb00a8641054880369d8010f000ed75504d47013b86da74a044ec1a5afc1a8be4c9497f2445d9d0a8c6c173c11ac91f0a46407387ba54a055068c2c100acfb72d4e4106a86cb54a05506cc2c1021928c6c1301c41cc36e9da016a94e1005c5ca1cf9981cf01c84a05d4ee05d81920572ed53109042c0512f7e62004741f015380ed99a85c5cc0016e061c9c95cc5fc5ce5cedee84956d458dcfc1bd8fd417207117397fed5a0473a23b416756e0043100042b1f89f804ac4071ed8731907b61d064116c72b013c105915ca90baa192cc6c106606822167f5770059dbc1d893e8029d91417317337a00638c19c3f4589dea9d0842417264b623c301a99c8d86cb32a0474fda5421090428e1b550a8112100ed54304e00edb870489da8ce00b843104af96387e0f1101f247c01cadde21b6952813285f813b004f1d0f34f552320e3d0452004ed4913b9c99f99ca1dd418b8703c98a15b918003b721417d9e40372188127627050db84d5db44dc25d50a013230addb97539065d6d0ec1) (cond (Nat.blt j 11) 0x11fae8c4241a31b30b0428130f776333d0019b26fe7267240985328042e14ca012be165cba310905d8cdfc07fc0074313041d4c42010043102047f8368c4201061bdef17a97a067322d8a97e0c1370f90db742804df4de41a03f6dda0173c338dbfca8a0403728cc15fa2c05e35e7dcbea8b05ce8dd21d2cc6c100dba33043cc432c5fe732dceba8a04072862096dba5a043b8dbdccf6fb2a2815f4b96ca5b065b7296810fdcb98043a373faa28132c72a0032e72ed3b7007532205ea818350608ded9ee87a8bc83b89a81fdb907ac01e87ec063b03a45fd8bceadc3b53af4bb4ed2b300da764042b81983b07d9898036a180172500dc84205d90e8a1928cac1062ecbec68818267f4edc753904032cc8c11a142b0fdc76804e802b9c9018be33e36820700762110436f72d386136dca8106e7f50bd4201af002c42f8800b7303045dd1898060961369ca810018b8edb753904cdc019084417ed7ef4e1b6dca81151b430b8edcba390521710018ba6ed112dc5065fdc3109042cd1a0694033d331065e0a15bac372dda014b4b72c31b04185f911ec2aa1ee94a8113d01a0a384cb52a05486cc2c1006b4590192a7e777a7780602c6a5f8419711a7064f020b24b24fe1ae76e006b019700ad163354cca949f54ec1cdae7b70c42416ea07306800cb3130431ab76b86a742a053b859c31680766ec 0x49e818395f30a40e60a83b767507f1b400182e065edee9ef019280af061a1190183e061889ec9f01a401d4c48126666f66b0a80a267b0e40a90aa0abfdca31904ed070c415ed060ab1b167200182b0ac06195184183b060f4183f0618418e0278279066581e01e81d99b59a4b06495ee5edc2802983899e429c2a02a41f8ecc6edca109061cf286c1b73ca1b05ec036dcca010a61ac66d0018260a7061819910f018bb2734818427ae0a566c4c6ad85c1d8fa0c4ec010ec183b3b30a6060fd99c28018baec8731904eb83fb21a01060b403fb2941219a13a06bc1ac00619d99401d0c5c1873ba1b072e1cc64119e9a1cf2c6c1119d43881c7b72c4241060992d109d4c2810090741058503e4000372e101070edcba19059ac601fd81dc183042c060901828060b018792630c653280498cf7ff23f067b5cddce5d85cfdcf771ba96c1743214ca0196cba5a065bb296810dc6428045f7723a96c167b28c424177a00fdc8404edee1f28ec10dcb86807b72e8241dcbfa5b054c6e82c13a801f9cff5fddfec186a066b48d08d42dd4ca01065896b96a99a0d4760618c8ac5065e8ec8eb9dd1dc9b06107d5780d3d9906237036e06476e581945ad791b982e950a0122c001843729da015e96eb3f722a016b0036e8c4161b0dba86804361da0d880372ccc173f6f15ef226227017a9bb089889405a7)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x418b406098ffb72cc42411e5742b31b0618a8c6c186cb74a0437218a01001878062f83e0196e2337fa064f8788b952b8d0f92e6068f8192d063ec18ae062b018aa062a0e062c8cd8a801b81a283002e1ccc100b74310422e007c501a6e6ba07807907e07d7fe6ee52e07a13b07b00187f418fd8d50f51a44525069b402d4c4c11bb00ba315043b41edbadfec4e0fd46f0063c063bcadc51af1250a10cba868042d020e97f900fc86b002d4c0c11ad6c4d418ea01fb82918986b83a0599e819f9288ad40061b46dc3b5fbd28c18a132b275063067f419632280e753280403b5d5c1061ec18ee064801a312b80772b90a6064c41965064d5fe5fdc036ea10157c7517f296dc85a040372e1c100cb8700461418710da7428058b988838403b2e1415f7093d4aa828945750640e11fe018a18b01a3c6aa0bd00ab4ab84f404780639418f7068a01f479ccb87bc2cc2af6ffb22811019c186b6293eb0bcfeca319057904068e13c0a94c1a3062ee1f290a81001a665247720b9feca30907fb2842413e4853ca1b042aca9402a3067a8186a061b818bd063bc1a201a423a53c5e62fa2829d3a8a909f49fc18644ae066d17fa10a8c6c10ae0f00b7b7c842a042dc70651bd06a0690db74180436dc86013f83e8217530a040214c0c1edc830904073263027906e009e80372a04100dca86041a27129174 0x11684b91a466736f062e403b72d0106aa1ed1e811c93061d0eb1416a16b7783f6dc8ea3b0583a396b732a04606388810cbc36d886010618edb20ca8101be4594372e5201664061998c054ac061c85852c85f41aa27ae6607620dde91b0d061b8e1657724d92dcca810c538a980662061918b834aa061c04fd891d813d0ad0488372d92012280cc2a401e808a53c86e800638c1861181a7d7a90076321058f8182012a56a4ac4a623d177061b0ac44eddd072652dd4a81006532605cf801948481018e9fc81ae92f1126152883bc186813701bb5e63533d0629d8e5cddfc41a7706a841970064f818f12fc3227fb320698066d418671721362c3b9186dd728ec10618836dd52010cde4c9c4dc4e053e318dc48062c51b65ca3b040069a4ce418a3062ac02e59441132134135fea3109041a61db7ea3b076dba96c162b731a048290f806e362f064d018e751cb419662f238183d12c5f1069bfb6e14e41630067069d9f98bdcbd58a8cc81a780db9428054845f909d4428186ca74a06e729d28112a1c36d90a01b6ca74a04372d8a0162b851a058ae8c6815691e8014918836faa1a812ae2d6f4d1240018245ee5fa46a0ba0ee86ba74a045c806b415bf819372e3064957f18883dc1830067a11a3b72dd6411344430f95e70e60cba748045bc06b10699401d508817b406484b94b8dbe819332bf) (cond (Nat.blt j 15) 0x16b387ca52a047a058019bd0f2fecba3905c868c2c16aa0ecb6480592e9ca81001aaa6b72a73bd0648c183b1bd6bb061ccfc4fec19b406494ee423cdc98b4198cd86019b003b728c1062d5ad4eec1921325b294a8111f9959a5b28ca815ebedca30904cb4000eca33041b12f018be00df819ea4bb062f449c1881b336ad6af7b1061acea5c1b4fdca2190418fa6a0068a9e06adc1932063f82e508201965ca2b05b36a2f307e21e0680fedb4804bb0bc04062acd9a5b20ca810b962180402f50b4210805eb6d35d4a8101cf5a8cdfc18e3975ca3b042e5d520106b95fc6e7b71e810edc94807f71d4e4194c732a065328ca8194c752a0771fe8ec17a2061e8ba4067fdca3109040328c4c1fca3109043f72a2013b11b2325431edfca8a0418a00128418a3673060c4dbc03f72141063819984064b818f8426530a0659728ec100187f3b53b72ff0edcb9807b73ea2c101c999b99c9dc1fc8182a06ac0187424dd818e0062c0506ae819a9065dc19246818fe113812e8ac86ac18a022616f33512733b060d11e9b339061f0ed1c085c92805cc1a8180eb0ff8006b0fdcb68045c4185e7c063b76d1352383321e9064a54945adc84066a372062f05061c18e99b8f4b6061f05ad8c045202e0b9ca76a044b4d285b48d11d6db28ca81061d85b5898bdc18e618b01bfd9ac186d637312cc1879 0x4581cc55f48b01965001b23066998a0ebc18b4236730436065f1cd8192a6a6068cc3698860100a9627064868c2c114ea01c01e82951c4eec36e486015ae7294a816270676e90fea86804a9c1b88a08bdbd88b8ecc89498c193e5760019b15bb32b72942f0659c197572f06db4259486010975218042dd486010ca5218058f401d4840106e441a690688c19fb0689419663b2069d99a0da08ea5d7f8ec10db72080418fa1c52eb068ac1a29864b32b056d46f419f64ab417520a0419326660f70b8521804006490eb7ca42a056b48e802352be1b113200ba52506e978cac1226a21b30b047dc1a2200a4213041926160001aea7af067d01a71067c0dd99b419fa6f73fd064d419636fd061ec18b306cecf0688038cf90b8019a70ca74280419b42ae2032950a01339975cb3b048a850c8b4ad86a6952cc2c11bc66b1f1067d0192113b001ae5066c0aecdc59a019f5063e04ac032e90c17375a10648c8b83a07205898cd9a407a80b7542804895bd41b33069cc02ea188100ba8640448c02e9d8012252291a8b7ca52a05cc44f018fd6630e262d0b85428040067a07d593294a81dcea86a0437190601001ab836463b5776e50064216057f1780cfcdcc28adb294a810d4bd92e8c681063d82986f406e70c6fdab4da87e8032e94c10a4370001ab233e6350678a1b294a816e4063b037219201)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x612e94a81fec31090694b0c6c100183d7a37a90629c1929137066cd6c5b586b8353f066bc4c1da418bd0dca748049a18e81abf06ab45c11acbe44a80060ed41ac7a77a1135066c56bd94bd067d5a5bd701b692b006f940321ccc1072066a1dc8193e7c18b006900c7303040328c8c162a00c73130449c806a88546c06aa18d4aac98c1a7e7636b712a521c30b043b61920186dc52a04046606f9e5ae9ca816302a623e06aae9cb0c6c16fd001a6b77c3d2c8aa1bb99f06919e08f0bd81aab73ca72c30b07b6ff2ac11210edb948043b618a0194ba72a04dd9a8dd0b0c6c1068ba1b71d2810019f876e122065f96a8957c181801976760774064b08069dc1a200ba7428041bbb491110f10e99cc8cde943e8197952987dc54a055542c31b040067d0182477076a0fe065e95e3fb728e410dca8680401d9084106895930b2e606ab81bb5069c168ffb714e415a8fedc439050f419a3066b41a252ff0dc5428049a65d770ec1fedc309055070c2c1675069990b90c50870c2c17eca54c30b043b1ae4196b0698a1f710a81003c83940068bc19ee069ddcf03c0196c4340669018fa005430304183f3a44242e1067ec1aa0965dc3b061d30c6c1fedc3190407fb1b70eb0659c0531ca0b0418ff0dc532807b73e96c1001b275ea3f36346643370ae3abb4d872a043d02a43ad0ec19a50000000fc1 0x1065b8198bc019a63b1139717d91e419f87a82ef001bbc0819ef7b917c071a59fcd9de852a1be41aee67b7ed0a02ad2f506e9debc1afa06ba0ba9dadc8419fb32e7e5064060062012dc1bbb063d81911b9ea9fa13b9fb8196c0b73210709002e9cc411fd360353f4b951f819f500dc942057c97b19c15d019f72facec13b43a767b2f100b731304ec8bdc02e8c0c106bd01ae21276f37657616fb328a52b30b0452a60dce0c901ae586cb52a0407643e306894da72a0404ad06589a2e406ce9191e800369d9817e977376d0ae94ca52a04efc07a7063ed1919c407e0064f8d1d79819e82b87a6185085b42a4bcc18fa4636700018717b94bf067dc4d84dd7955064f4afc1b353fa068941bfb0649dedc18bb00edcb5044b91985a2e5f70ec1068ec1a253f11211664b94753fe1301a93fc00193a48af1ed01a701bb1a216600800dca350578019e200dca3705d8decc193767b0fdc32804adddc0206bb46dc5f84f8006e911c01c317b75bd066fcabddf4193534addebdec4196d6676e132f2ae0a00d18049d0fc586d368ca81068d04a83e8006a881c2f425173168068b45b45f8afd1a81f0006e84a7b2064c93a00372a10106443b066ec5e56cc0372cd41066c84fddf01c2c46b63e6622b86bc27032a06af41aab06ac41b6a77256472e6e40feca8804ab019bd7a75f70dcb848076ebb0ec1) (cond (Nat.blt j 19) 0x106ab418bd0a1066a4cacd0bd06afd5a52cc1abb06b841c714ab7e726606acc1ab506cb01ba1069067843a41829060ac6e1507295bfd606da0ea7b6cc42410c1b274ef4f106b88ef04d91a0ce88f4187e060801ba6068d8bec984c97f6e8c2417e92e6060bdee43d0006aa8a06ac81f819a63280ba06af15992c06d5bf01b65068a1fc818267347266f63a033f7ba0cb981be07e8ca5410904c88ddc1a33001aa807c06690c9880b806ae95912b86cdc91cc81ab06fa06d8c1abc7b67b01b832414ddedf29528186ca54a058add06811fe1fb1f910006a901e019a0322102d01ab65604aa1af7207ac1b43207b206889fb0de9cb9be81ab806c8c1c603e316b6661fc6304e21fa1fd542a31b06db2952811f600197d0752ff060081ab31e553d4a7001beb06498197c0742fe7f84fe06991ff018fa6a444716e4a653253c06c9c1a7c965c32b04585191dec18fd09c9d2d52d8698f88000dcb420419790712fb0042104045b838ad31d4a816f33203be165322013841be5069e8b00dcb3604197506d2f706db51ddecd57f1070d53e41a631a4071c52c003b6ccc106481a89a99c819f8fc8cb487fc7a67a01a81b11c384fcc6e3b2dd4e410d0f1bbdbd5dce52e14a8106bfc7943b81a202aa7ea0019712f394d872a0652e1ca814a27e74fb005f41c6a6a07ea4f2068f1de8688bb819f07ba368 0x1066ec1bef0698c1cb656906acd69c888d951a4d981cba06e8819734647b1fdca10904306af8eb65ca1b05db50f41a230019b806fe019b64ed57c065a16981afa2f55f2dcfe86a04006ca01ae406cb4e06988021d0d41062a418a50628d7e419a9561069948881aa7301cb0066f419b5065fc02150d416a8069b17d802e150010dcb5480481d9a01a662f096c853a04032e14410b9632805ae55ec7947e4ce6db214e813390db63280419655715e5001fc196c56c3334e0001879061fc78c6f01a3f065a5984006ad81878061f845236ec23f52406b987886ec1a3e6600e61b933332306488006ad43522072b5cddd95d8c2594c6016ea23d06cc41b27071e81b374f94fe06af8187c061d97b07801a38068f06e58f8390394cc419ba062e13ed3f0006bf81ab50639419e9066c43c42a4ccd50e506cd01abd06ae41c7906b9d5c52ec4068cc78097fd7270e906dc0f94ec53e93e1cc4c3ab00ba31204900dba35040481aba06d8c182a530069d8192c066b83e433f82f43f94714f1965cb3b041ae7001ab0403801c74093cdce8182e066b03dcd848f81c6406b901ab872206dadcb08d0e812c48d9fd0c98006fe81af7062fc19ab0f600ba43104fa4182c33f23c060381b2d060994b01a64069c819e24f306b90ef8aec4ccfa0ce4fa9df01b294f42ef13432477e068d01b27372001af64f4)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1067ec19fd067fc1c6d62b4ab40cf56c5bf54e01bb294db73a041820067a0056e067e419175f10719771fa96c144f073cd49019b406a9019e26f03bb067f01c3c067e81aa0381ba34a10d8817b8becfb11c90e99d81ab006ebd2a018223afb72ca1b040073d419f6070a96901aee06a881cf106781bb8ee4032dd5c1067c419f9070b419f3067f49067ac706ab41a92b9ac52b128c3658ca0100db942043f6e520152f2bed9ec76a07b1fe96c1001cee069ec1cea066e5b9cec819ef067cc1a77071857fc43315a56f152c06e9a536e8e810a97f84a64a8001cec067b41c2157b06b941a79073a019b76e53b0067c41c31067cc1c33073ec1979067d41a753f122b4a523423b47bcb7ea5b052941aa45fc32e5a26ee52906e8c29dfd9298077d065edcc4cd4bb80067b81c22069d81ce5066d019ea067c81b2c6e032c5fa06a89f4a36a46f4dbec86a049ac0067b01c20067a01a700738c7911e93f1d5a86a437db9dc76a041b7c06c9c1abb7f156b5bd0def4e872ca1b05cb04e9de0798006ea9faed361ce81066e0053806bc419e306fdd5bc1ab5069bc1cbe066b5aece9819e106fd419eb069dc032e1d812e03fe3205b86b048032e14c16eb22b5071bd4f51f7073b9d874a041aea4ad3214e8106cb48b1dcc1ba494c853a05ec81a280fdc948044461965ca1b0405300678db948941a6f2b9 0x49e8ab82a82dc006ed42f5e952ec31d4ca013ef2f7074d01bf106dfbfb71d6410dc73280468c6b41c3c00c74310459c5fc397dca5a05ea1ff9fe96d16bc1b745b11a3336064c81be577c1a5065b81aee26f002dcbc85e44081b73064adbcc9d41af1002d9df81beb06ff4bc56c96cc6ac006d9c2d56d02981b7119df4fa0bc16d41bfc06fa81b7706e856c433e47bfb7282411a81a95b1002ccdac19b106ab5fed6c3fb7042410669a1cf706c126806b9c006b881d3106af81a3e068e81a34068801c7a071b81c6872e3f9689b81aea6285863a063e068b01ae66c99fb63e96c1060ac19f36bf081aed0c1d344be06b06ddcf6ef400072999911480071ad7cccb8dca5a04591380006cf510097631041a2e071889a01ae4622071bbb73e9ec11a106aec1d2a067e5c9cfc81a33071cc1ab716b49badddddd4032e84c16b47e206dd930096322040258c90107e86dc53a0418210097326055ec19025c84201064141ae1edbfa8b044e83912c5e06da83b590a016e9edfc86a040071dd8d72dfe96c1366edfcb8a0618ae86c1135001b2d067fc1c3357d06bb45cc1a2507b57a0096534065b714e813a8767fedca1904006aa41cf80679dbd4f8019fd070c41a21071841a250686c1c69189067e565ab06bd457f306f90306ad52d92d12ac258c8201263067c88e8006f881aa7073d819e56f33be) (cond (Nat.blt j 23) 0x14bc47406cd10c5ad1da8ed9fd80065068cdb433741d7a06c9c1aa306a841a7f069f58706981ce376321e8cc1f10d1881a3b5c2f41ceb0a824a099d51cd3e588dbf41b73070d81be10b9062a418a55b3061d5384e882d41b370a9070a94bd0d80064068c9c069f171c7c160bc062b11481a7e073a829c1d7906a8373b69681068e4690a76106a841ce106c9432795b16ed0b70983208041c3106ef01872062982c8dfc2dc9f07c00081859069e41a2f5041ed4c2e41a7b072bc1a7f072fd742f601aa306c8d8a41b7353253406ccdaac284ef4187177d0ad06ef54902c40060068b98069e81a784c31ec482e01ce6073d8ecc8241a7e072f9642e5c1b2207f0ec061c19916b8206cc9aa82b0ef148ddf02c01bbc001ba57d706c841a2d069e41a774803714d011ea402d81ce40a100dc73404031cc8c10670097324041b41d7017c00dca34041cf03ad00dc634040318c8c1077061a0dd42b43918f16981ca65fe00dc9360403658d01734425dcfea5a041a27061f403720d0100c8323059941a71072c41a75526db8ea3b05dd824f50a206eb8bb9cb8290094b832a044941e569ccd81e81ec006eec1b773c7067f40314c8c1dcec53a0403b715c1068f81a66071e97c81b3800dcb3404fe402d4c8c1768427069881c76074fc5ac1a6c0b06fa6e6068e01af80a32b13a27320b40a40b676e 0x1fa5420905bbdafc3f6e1a01edfb86a07f6e842410e276c0100748402e8c441070901ca7072e8cedfba8a041b75201a6f09081bc58fc1aad077800341d2c06ba81a663fe0edba780614f6c6c11bfb6c424172d00ba103041bf6742a10b0401c1bfc071fc187a728fedb319041b67dba3109058a41c2026e3f7067d80069ffee8c4241076d4262706ff89b0fd419f0001a63068dd8ccfd00094b80131648b4db01db206cfc1abf06af41ab7073cc1ceb43806dc5ac5006dad0ecfd41a7d7a50d580606fe4fd1eb773ae1a81004bd722b36a06ad4e06da4fcc1abb073c50e41ce943606dbdabd9841cfb06af41db4143e0fac372502010f85e307798a06293fae8424101412c22836706ac81ce643306db01ab8073e018640698818225e13e80019ef4c4ac89cd981ab1073950c81b6b06ce58f41b75281b653ef076fc1ab90cb85380614ae86c197c852a042995a01ba00fe7fe061882ec1da906ad01cea432069d1e98e6a46a8073b880cb7548041aab94c852a0459c3c17a773fae281d9eb76a07adfe96c100488a1fe33d06aa086a467e072f10a41b6263406de81ce8dcbea7b04806a941aad06cbc1cf3062d5aed9fc037219814653bc77e7fc7f600cb76205dc5dbe5b2d4e81060e0f84371902010fec848042bc1834062b02cc2c94ad4f16fc4f400c3ec7dccd81aa1dcbea5b041aa6))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x4fd1be81d0cf81be800cb94205e8419af07b587e81ca50acc6c1063b01e26071e1a9d4e418ee3e8074843f618a0153686db54a04007c06ce4187507895a9018ef06ac418ab06ea41dc2071a41a2977f06f06f8c007b06ce01874073cd191aa418f606a881c81b9b06f880075dc19630669419f306acc32ea120100a874105a941c65001c2c072881e01dda981cfb0edca9804193d4c1be700a7643041b22068d01abc068981dfe073b41c6e00cba660432d8ca0100b643104367a3418e1062cc1bbd0edc8680418dcf1ee1247606606c001c2506adc1c65537538070f5fec2462681c6b53a001c34070914d94dc1c3c068b81cfa00a762504606ed5dc4206ebc1b61068fd9e01865001b7fb6d0e41fedb309047995b0bbe1f6d0a81072a0067506900eda8405b064e41b37068d59c836950a01001bfb06706606ab41c3f067ec1d210edc768041c3a072f41dee077c81a24073c14b01d26064b0032ea18106ed57b99b01aa7062cc18a558c075a47076ec1b210075320041c6011879d8b1d76cec17c18b5541b6f06ea5d941c2f6d9c1a873db1b058001db7069e76e9506416c183666301e070cc1cb643072923236e9681070e01ba620900dba130723b69681feda10904006fb81bae64187a06a801c32072c419f8520073e81d6000c9853049076bdfa5f9432e9520163ada542190550a842c1 0x1072f8e141be600381bbc1c79070c41c2f62317000b9851041da806bf01b744ea002f818eb522062dc1cbb0799c1d366e6064c52e82070bc1c2d62116e4ea06bec0061a12881caa6eb002f032d4ca017fa06dc01da416b070a818e2766064901cb416c061a02a800bb073942e9ba41d3e065066841dc1c2b4c18bd0638419250648c1e63074c81cb3072bc1d6f20032e9d0167f00cb7660419819c1a5b8018f9063ad0a402e945410618018644a997cba5a042801cb15e50a10a30638ddc5d843b6e1a010a4edbfa5b04595fcc00b40778c2cdb881d3778197a07007090c062e818fc072b01e3c076f11076c1a00ba717041e2b423062ec02e945c10edba1807fb6dd641380372dcc17630c19f1066d484210a16b606fd418fd3f7066f402d50541411001dbc072d42b0c3fa06106cd41ca9281e25076a516b9071e4bd032dd0a01068e01a2200b7417041f402d0854106fc0181eb01ce77d0e0ff800a9076e01cb10a86b7074b13499b88181da53f607884f06fa4773d141e7806ed426b5071d4bc01a35067fc1ec1bef7ab79c3fd110dc0076dc1cb0069f029c1bba071e81d3a381be81cfd41da4141ba0067a819ae6b13fa07a57c06fba5d76cec171a4f60ca7218041938064e81ce52f06b0001db40a50a400ba735041dfc281be4fedb539041b2b071fc1d7f00ba7330460679019a8) (cond (Nat.blt j 27) 0x1063943b6dda0107c078f9fc0190285e803b2dda01063841cbb076881d2d064b4197d06dec193b739ecba10904fc019e0076c419f094cb73a041bb5004c41e2a064760073881ca2674181da9064a8197a06de01bf0070c999dbec18f20b85308059f8014c4041073b0be050963108059cc1dac066ec3d4db63da1b059a02ec0073bc4b1ce41ee7441e257dcf1cecc0edb64804800dcb6705e9d9832db696c1060e819ec06dc02d94ca010ec6428041d2006ef0183c7aecbed86a07b3f61a816a1004901ef107384a063f4196d066c41c250eb426510a06d97686c1004853a81c726640639018e006389006eb01c30066a832dcca0172e0e7b73da1b0400738c3f9cb4bcc1d74073ac1ce507a9c1eeb062a5c981c6f065c40372e14107ae01a7e07198713fb68c641060ac18297790720cb642804a062f80726142ce5fb69681675071818a05060a01eabfda32090400f7723067a01b22cbeda8a07b3f6a281671001cb70f40709c1ce5724070cdc953ca5bb69681cb7da5b041a370687fffeda309041ebc5f74a0b7da42a0432dc8601003b9525bf41c6f286101c2d5fd975ba0b05085d42c1072e41a71061dc5f01c3b003ad21803b6e941066effb6e82411466f8071e8c0d606dfa5ad4ca8106385bc01d60064ec91c00e7380372e8c1fedba3907fb6e864100dcb530480038949836d4ca01 0x5acde8c1ce9071a5de81d6b6653bf3e407e975da3b04c06ad01fd9d419ee0a006890284016e079f83382d41abb069941a3d0a9060a418f77257670aa76a0ba066ec02ea180107bd81d661189c1def621066f01dad775672673001d7a778079f01b6116c301c6536d0b306ae41a630a7068f428c3b6a1a011c1aa2063d02ddc89d91d9c19b8075901d3c86ba54a058901dfb13500da545041deb63e62a5fd975ed3b0419b7fed3109041da7a42d31b059ac016577106ce81a3607ad8506e901c3e774073d81e22072d81a41c01a7a6e1481caedcb7539041c0ecc1a6106ed5db8c064cc1bab96b752a041dbb76b76706693f68c424100585db42a01aae068e1dc01d0306f89be1ce81ef307bf01f2c064e819b476e07ba81da1074b9da599ddad3c1998192e560075fc2b4d87ba42a052f01b41cb106b841a3106c8c1ac1ca96bc06c004fddac1c82981a3676e063b8b081d2c062063a81b01cb0068c018c1a81ae06bb072a01ac1c2406c89da54f8006ccc4fc1c5db41de20e94a476b06dc4406fdc1c671295a2064dc1d3b076d81d3776c063ac9f82a83bb6e1cc641dc87319041cad07294198006cc1d9d2841b818ea1dda81e34181cac2df0660f40eda548043b69da017f26b5181ca0fa54219041b7f07284193b23e96c10667be074c14d41ee906fd81ba8062f0186c453004dc1e2f069)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x7fb6146412be96d853a0401b47bf076b033403b7290106dac1a00075d06c8d47f076a01834078a41f7e076a877e10c1be45f07e207d8c1c6adca32090418690648458001b007698b47d069dae72a1a81079941f37101a210975318041ded7b5b97ca5b041c7906ddded9edc01ac07aec1ba01d1e41ca406bb0506ac027a7067e01f34076881e624a00c19ec6a07b37b5006ac6a9ed81b7f0c1aeb101aaf06fa464780af7fb074dc1d27060b51ff2e5d4e41063c81bf067e46d07885eb401a91a806b8deec1d2b06ba43b72a20106f98347f062c16f418f0474075f81d687a2965da3b0401a506506f901ae0681e7e601e62073d08d41c4507cd1e8019ee06fb0015084c1066e5ae81b01be7075842a49b65da3b0592dd4a81078006841854073c82941ab6073a81e3e06af01cf023106d59b901e7a06f801f2007c883a1ec01f2e07ca81df9075c9272b7a906f9019f0441bea7a507290a77a244062a85073a12cdffbfb614e413829adb615281005f9ea828dd0a90aa6fa02dd768ec1cb7da3b0432dd4a01005e419ba4b66af0611c1fc2a418ac001bb7077c01d690679c877c079c550a8c2c1b7da54a04028c4141066a819b66ab07bb6da54a043b6d8a0162b751a052b8f067dc3a12a0006d985c41aac7a4073a81d6c6663e507f0c19ac076001b651700c1e2d401aab072fc881c141ce1 0x10edc5480401084081079ddcd41fab07aa05067b81a6607e9c1cb4072c81caa07ba09e07a17062071c0bbc19a44b2061b818747624f9069801ca0084c84d819fc00380ef4036e1c4194b873a040601be61f173107dc01b3406cb028c6071f0791dd81af80c1c3406781dec1c6c65b732a04197f065e41d81d3f1fb2a00750bc007c07bc1b2a4b04acc9dba7a058a0197d065dc1d3d27e0ba3b70734f3007b931ed501abe076b81d7e075e9ff018365418aa07aa06a4c067981ce606ca01820075c08063db1d768ec1067074cc0194c90109dd52881c2e336007a81dab0650749df891fe5b60ca8196da32a07b63e8ec10748801e7307981ef61419bf06c85fe41d6906adc1d73060bc187f075ddfd4e078801e3200feda3043a81c360f5066d1e841a3a0c1a7877d47a96da52a040291e81aa40c1a200078c91e206acc1d6f060ac187f079f45f8187b075cdfc4a078b81fa7074841ca1071dc1c2547906a8c1f7632db4c872a04a2ba00dc755041c6b00dc851041a7c262069b01d261a6872da1b040101dff003078800081e21006ed64a80edcb4804f1c19b2070801c74071c81eb44ae078941d660608818720c1e35069dad321ce810718c01b81b7141bfe4d294d066c01c7207ac92b01d78068801bae7ea074e81c7007ac01fc1cb807dbc1c76069905f819b2965da1b041cfd6f1) (cond (Nat.blt j 31) 0x4306a06c0e01168418766db9819b50784e3064077ccb064a41dbd1a206d079a6db614a811291018a3001beb07906ebd4485c81e3706e9d5fc1d818261ae3c1bbf077cc0065069e019c1a42f41b41c95f818730aa0754727bf7ec1829c1b3c1032d88601076e418607adb694a8117d001801eb8069d41afb0985218041f2706ca138c007e075210804fcc1ae6002a02ac00a956e002a0a80cc000a7ecbfa8b0400a5062c80062a06a000629c18bc009e89b400629469000629018e70018a3063a002761e3009d7b5fe96c1009cc2b40077124001de5b6d4e81002d41a34002ca132dca81002c108800b164b852a0400af7fc002b959c00ac068e000ac6af002ac1a38002a81a3d0098c1b2e00988784026106cc802600e1008fc5f0023e239008f4588023cfeda21904023a172008e47bc0238168008dc7f802360f0008d948c02350edcb880402330ac008c878402311ec008c03b729601008b81d4022d4e9008b03b721201001bfe234001bd2fc006e7670089803fb6cc10018301bd001d7a00b985304007cc5ff4007cc1ef001c7fc1941b262af075b819a813b071e9ae819f2007f87fc4481aef0759403b72101062d818a04eb062e81eb81b9061f81faf074f01c701800c1d75002075f80087e8182d01f07b881b34072b819f201f06fb5e1f9076f47e01875076d41d3f0648c031d5001 (cond (Nat.blt j 32) 0x42827066f771fe96c1ebfdc8a04068841858f7191c19e8079c003f6e1410659c2a028b2e3a96c107ac039018640b13e52a0061ac1c01ebec9ed76a040081aac004641d7b0044429c01100668400d3066f00081ff9016078f83e83d000839c0081a68005441d6d0060a2a40241fbd00907fa802438802c3a00283a002c1d3000b06ccc0281da0009076840201da20070768c0181da4005076940101e240030a1d800828a800207f002860076e81c22075b02c06074e81a34068a82c84078881d60069c06b430a0c859819ea0b9078a02f83d41841962064f859c1801e7e07a077f81dfc1b706f13fb6d832a0418b8640102078801d3e069a01e30070802b81d38068a01e28074c01d32065064067079a8183b0658800c1c217c3801e2d0650699c1e2500ba3230419be074a8006ff42ac1be106ffc1aab078202ddd0be078ac3ee9da0100fdba3041843eea1a01069b01a6e064c81e200740780ae066e81f2707bd51e81f02841b2e7290c1b6c73807be61b6d4a81002c41b7894ca72a05cf4007106a901df606f80187b00ba7620402e9d90117f1c1e240a007ef01bea068f01baa061a818ac1701ff063f83b6e12010b217f166067cbaed3b054d01b03fb2520107bf81eec06dbc1b2507b061a02a81b7194cb72a06dcb4c6c1001dee06fb81f01bb206900ca762041f41a7b07694282d 0x4008307db400ca06de800d100207512f0020702380060850d40aa077b8d070a04d41bf80020a6070ac0081fb700407506ae401190fa003601ae500313500213a00207b067f001c1eab202cc200a0a007d066501941d1306f94c873a042c81deb0c8b0ab01aed07eb81c2106ff6dcb686c106fb04a400740660684c1f81d818c1e83a44804961f6d4e812a00030623c1c8191107c07406107849f0669c39c3f848c9fc1b630ec06e9c18a900e3c1c41d81a5f0bf2c8941ee21d0d4187d1300020ec00206e0fe00180907006870184c06e741dc198b0e126fcbeda5a047fc88ca8c1de400db757076dfe96c106b881f340779a1b2d4e8194cb53a043b2192010a3ecfdb8a0400941fd0031019c8f801019819e90030a0d800c3e40081e7c0018d85de701815062067c41e770819391840fe0b447507adc72019ad2419e3001857064243d43b2e5201061ac186d01c35551f75213b0ec0b9b9ed76a06e5328ec1066a03fae5201))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v858 : CC8.value h 858 = h 3 5 10 := CC8.value_turn h 3 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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
