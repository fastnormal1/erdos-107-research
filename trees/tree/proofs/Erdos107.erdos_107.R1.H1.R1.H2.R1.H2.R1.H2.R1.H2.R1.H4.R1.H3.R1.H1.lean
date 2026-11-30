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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,true)],[(858,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4036a1cc1003e4036a1c41003dc032a1d41003d4032a1cc1003cc032a1c41003c402ea1d41003bc02ea1c41003c03b402a61c810020bf002066003b03a402a61c01002b40361d901002ac02e1d901002a43980261d90100207800207d002943880261d88100180032a14c101e00ca8510407002ea14410018003e9d54101e00ea755040700369d54101a00da751040600329d54101600ca753040500329d44101200ba7550404002e9d44100e00a97570400e500c87510400e300b8751040081d400e007e00a875504010c00765330400c7002071002e81e002a1d4c100600c765104010029d94410021000b35c021d9501002c4021d94410000001bc100ba94204006d00987460400ad00c96440400ab00b96440400a9009764604006200a873504006000a87330400610098734040000000f04021d8d8101600fa5340405003a94c8101200da5320404003294c8100e00ba5320403002e94c0100a00a95330402002a14cc100600a753304006c009643604000000df0402950d4100000023c100a8723040000001f040261c901001840259098100600c43240401002d0c9010000002fc1009432404054021d45410130087513040500259048100c00732150402801cc84c1008007321104018014c8541004005321304000000af04014c84410000001fc1008750304000000cf0402590081 0x12760fc96480402740ec96480402720dc96480402700fb964804026e0eb964804026c0db964804026a0cb96480402681b80ba96480401e722409876480401e522209876380401fa0eda5380401f80eca5380401f60dca5380401f40dba5380401f20cba5380401750dc85380401730db85380401710cb85380401720db65380401700cb653804016e0d9653804016c0c9653804016a0b965380401a91e609876280401e409874280402240c964280402220b964280400f909864280401bc09873280400f509863280401b20da53280401b00ca53280401ae0ba532804013109853280401350b753280401b70fa43280401b50ea43280401b30c943280401b10b943280401af0e309843280401ad0e209743280401ab1e40964328040105e400c49001d50d4100698000017c1065432804017a09874180401ba0c964180401b80b964180400af098641804017209873180400ab09862180400ab09842180401ae09642180401ac0d964080401aa0c964080401a80b9640804007f09864080401620987308040160098720804007b098420804017e09642080400bc06532080401610c4320804013f0b4320804013d094320804006f098410804017209641080400e000dba940400be00dba920400bc00cba920400ba00cba900405c036a614101500ca9850400ff00ea8750400fd00da8750400fb) (cond (Nat.blt j 3) 0x1fa85219040163d764219040161b76421904037eedc321904037cca8321904037afc73219040378db73219040376ea73219040374da73219040372ca73219040370ba7321904036e32fa87321904036cb86321904036aa863219040368fe53219040366fd53219040364ed53219040362fc53219040360ec5321904033edc5321904033cfb5321904033aeb53219040338db53219040336cb5321904027efea750904027cfda750904027aeda7509040278fca7509040276eca7509040274dca7509040272fba7509040270eba750904026edba750904026ccba7509040323ed875090403212bffa875090402ff2bdea875090402fd2bbda875090402fb2b9ca875090402f92b7ba875090402b5ea87209040236ea85109040234ca851090402f12afa8751090400ad76421090402eaa8321090402e8c7321090402e6b7321090402e4a7321090402e20a576321090402e0f5321090402bee5321090402bcd5321090402bac5321090402b8b53210904022c0feba9804022a0edba980402280fcba980402260ecba980402240dcba980402330ed87680402310ec876804022f0dc876804022d0eb876804022b0db87680402290cb87680402272640f987680402252620e987680402232600d9876804022123e0c987680401ff23c0b987680401ec0cba94804027a0fd96480402780ed9648040 (cond (Nat.blt j 4) 0x13fefeca7590403fcfdca7590403faedca7590403f8feba7590403f6fdba7590403f4edba7590403f2fcba7590403f0ecba7590403eedcba7590404a5fed87590404a3fec87590404a1fdc875904047fedc875904047dfeb875904047bedb8759040479ecb8759040477dcb8759040475433fea8759040473431fda875904047142feda875904046f42dfca875904046d42beca875904046b429dca8759040469427fba8759040467425eba8759040465423dba8759040463421cba87590403a6edca6590403a4edba6590403a2dcba6590403a8edb8659040275edb8439040275edc7439040273edb7439040273da86439040271ca8643904026fba8643904026d1ebed7643904026b1e9db764390402691e7cb7643904036eeda75290404253e3da875290404233e1ca87529040368fea7519040366fda7519040364eda7519040362fca7519040360eca751904033edca751904033cfba751904033aeba7519040338dba7519040336cba75190403eded875190403ebec875190403e9dc875190403e7eb875190403e5db875190403e3cb875190403e137ffa875190403bf37dea875190403bd37bda875190403bb379ca875190403b9377ba87519040375ea87319040373da87319040371ca8731904036fba8731904036dea8721904036bda87219040369ca87219040367ba872190402e8 0x194b853a04052f96b753a04052d94b753a04052b42564b753a0400cf840090a8057c3ff57f874a53b04057a3ff864a53b0405783fd37b764a53b04057637796a532a0404ff377647532a0405b7875dc1b0405b2532dc1b0405b3875db1b0405ae532db1b0404f6a75cb1b0405ad875cb1b0405a8532cb1b0405a9875ca1b0404eea75c51b0405a2a32c51b0405a0932c51b04057e732c51b0404e6a75c31b04057d875ba1b04057b875b51b040576a32b51b040574732b51b040572532b51b0404baa75b31b04057152f875a81b04052d873a51b04052b872a51b040327962a51b040566832a51b040564732a51b040323642751b040560323632751b0402ff642731b0404a52fd647531a0404a3339627531a0404a1427531a040539875ca0b040534321c50b04047ca75c10b040530321c10b040531875ba0b040476a75b50b04052a321b50b04052b875b10b0404e7873a50b040524321a50b0405254e3875a10b0402e1642750b0402e1632750b0402bd641750b0402f9621750b0404f8321750b0402f5621730b0402b7632710b04043b2b3647530a040439427530a040437417530a0402ad647320a0402ab647510a0402a9647310a0402a7647210a0404e4321510b040269fedc989040269fedb989040267edcb989040263edc9859040263ecb9859040261dcb9859040420feda759040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4053b84fc53a0406bba87e53b0404b7a96e53b040539c64e53b040537a64e53b04047598ed53a04053364ed53a0406acc6ea53a0406ada87d53b0404a9a96d53b04052bc64d53b040529b64d53b040527a64d53b040525864d53b0405234a1764d53b04052164dc73a0404ff64db73a0404f984da73a0404fb64da73a0404f964dc53a0404f764db53a040670bada53a04066eb9da53a04066cc7da53a04066ab7da53a04066887da53a040666c6da53a040664b6da53a04066296da53a04066086da53a04063e94da53a04063c4e164da53a0405bfc4d853a0405e3b9d753a040639a87cb3b040637a87c53b040433a96c53b0404b1b84c53b0404afa84c53b0404b1b64c53b0404afa64c53b0404ad864c53b0404ab429764c53b0404a964ca83a0404a764cb73a0404a184ca73a0404a364ca73a04047d84cb53a0405fa87ca53a0405f8b6ca53a0405f696ca53a0405f486ca53a0405f2b4ca53a0405f094ca53a0405ee46f84ca53a0405ec47164ca53a04056fb6c853a04056d96c853a04057196c753a04056f94c753a04056d46764c753a0405e3a87b53b040463a64b53b040461864b53b04043f3bd764b53b04043984ba73a04043b64ba73a0405b487ba53a0405b296ba53a0405b086ba53a0405ae94ba53a0405ac42d84ba53a0405aa42f64ba53a04052d96b853a04052b 0x1009df27a9da81009d6e7a9da8101ecf2fa1da81017a6a7721a81009bf2f69da81009b72769da81009aee769da8101ea72761da8101e9ee761da8100996e729da810098ee329da8101e86e721da8101d8ba9ff96c101d8369ff96c101cfb29ff96c101cf2e9ff96c101fcf61ff96c101fc5ebea1ff96c101cf3a1bf96c101cd3a9ff56c101ccb29ff56c101cc2e9ff56c101f9fa1ff56c101f96e1ff56c101f8de86a1ff56c101ca3a9ff16c101c9b69ff16c101c92e9ff16c101eef61ff16c101ee5ddea1ff16c101bfba9fed6c101bf369fed6c101ecddc6a1fed6c1014be63fb1681014b663f7168101bd329fb56c101bcae9fb56c101ea721fb56c101e9ee1fb56c101e95d8ea1fb56c101bc321bb56c101bbae1bb56c101b9b69fb16c101b92e9fb16c101def61fb16c101de6e1fb16c101dddcd6a1fb16c101af369fad6c101aeb29fad6c101dc761fad6c101dbdcb6a1fad6c101db761fa96c1013ae63b7168101ac29fb7168101ad21bb6d68101ab329f716c101aaae9f716c101d86e1f716c101cfdbf6a1f716c101a8ae9b716c101a8b29f6d6c101ce721f6d6c101cddbd6a1f6d6c101a8b21b6d6c101a82a1b6d6c101cc5bbea1f2d6c101cbee1f296c1019d2e9f216c101caee1f216c1019c2e9f1d6c101c9db96a1f1d6c100596e721d28101596e729528101afea1fd4ec1) (cond (Nat.blt j 8) 0x4aac9d5ad480feda8807276a1a8100eda55057c94a13f8d990728b9d532a04c3bf063b0e663429da7e53b042e9cca01013913f12c120feda680472c03b5d54117acb7ed5b043fb5da010fea86805cb652dd4a814e863c15bf95d8053d5fd23322bb94d53b042e990a016fd06380eccff42508420100ccd6bc01d4c80172233c6fadcba51905de5da4e94ee509cc4281ed531090404360aa7205344a03ae00feda40431c20ef6a3181a488c5ad6a400a847e0feda98054c4ead0cdbf45872bfb5e815a64e0220cb9d76b042e58ca0100cb54b4e9dbc43f29da010fca868044eea1b54ec15a0001838edfba9a040060db73aea68101997727fa2c10198fb27f62c1018ffb67f22c1018f7b67ee2c1018efb67ea2c1018ef727ea2c1018e727fb6281018e6e7fb6281018cf67fb2281018d6e7fb2281018cee7f72281018bf27fae281018b727f6e281018b6e7faa2810189f67f2a2810189767eea2810189f2e7b62c10188f727aa2c10188f6e7aa2c1018872e7aa2c1017fee7b72281017ef27b6e281017df67b2e281017df27b6a281017dee7b6a281017c767b2a281017cee7b2a281017b767aea281017b727aea281017b72e76a2c1017aee772a28101cd6a772a28101797276ea28100a8f73e9da81017e6a7b21a81009ff73a9da81009f76fa9da81009ef2fa9da81009e767a9da81 (cond (Nat.blt j 9) 0x402e9d8017740fdb7680569402dd50010feb5480403b6d5c1069cbad53b0583f7060cc18233c6b725b54ec106381a896e12c92d91c91c13a018647bc0096322041c402a18d410cb9328051a41c01cc40fdb848055d870740a95c1db6e794ec11b766500eca12e8c68100da73507b68c4241015c003b6e14106d519682d3276192816e807100fa5d8418fe00cb96105df9cd1efbb6e5964107f0fd315b55acecc02e1900194b863a072ebf96c10fdb648058d58df6db94ec10cb63280403e23be404f93c970ba86480402ea1881078603f6e1a01063c9fd43f6e52015207b20cb87480652e1ce813a63ae94ba83a072e354ec1626dcba5090772e142414a6832a50b0590a142c194b832a043250820101dcddbcec41ac0062d01e98a001d4c90100ec1499c983fb6d2010fedb8805e7455ae4fa428cbfedaa05dc432e9da010cba868042886f54d5885dacebc0160061c8186e76a1a8106263356900eda7304e99089f89da1db11e0eb118bb69442415fd863a51b06e5b54ec1b86d53b04258c420100963240432e1920100cba84072ff6a281cbfed8a052d05897c19a86e53b0761b94ec10ba7308057cbfea8a072f6192810073101050e832d08201fea71090425884201b4d862a0618a9c6c1003fb6e6016e71270fedb78054899e03f2dda014a50fcb928043f2e4e010fcb9480403f2e501 0x428f61f94ec10d4e94c0f96ba32a04056c0764e8c4d872a0404764720eb0ea5e20e447a0648003fb6d8100fedb40403b6e0c15b50a706300feb85042d920fed538041b82e02a018a706094b00ed8510403fa15416e11c1802b50fd0d41901942b372e146410b6138067e14893892f139a5ae0ca8153f0c96218041954c18ae0c681069c4db62a04006085b4e36b5067c5cd58e71361ce81062b94b851071807fb00db85304e910d818ac5d4b138019ee732008710304c9944281fcb810906596e06c100193d00d853205ad003f61541010f819607b47625b41ba0af0605bc56e0610b30feb7680403b6ddc17403f72d8100fdba504324035d4c810a80f8016902990f1db841ecc9db86a057dc7ed2c5aa5fec3ca1ae9ce81010d42a9dfc59d8ad2bc63fb96ba73a043f81bd2a9a99fdae1f94ec1010c90b9fa9cd9457e0a04365a81ae5620a757406600fdb85041d41e0e065901867060dc1825143258ca010076321052a59ed8b41d36ffaa281257a86e804290717315a33fd3f396ba83a065ae1ce81074cb8fe5b041c83d11e019e567c4fc4e8b96e53b060c6942c10c94108043fae520194b831a0405700724281bc1b80bc35af97d07b818ec42247e47c676060f9fa028c2fc2a53d03801f9398310842010afc4d862a0618a946c101081ffdc9003b6e9c156b06d42357517b52f07457d)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x13419b653b72e1641168060ac97f700eba82058c850804ecfeb530907fad4c6415bb56d064f404a6069062c0191ce12a91a373ae1a810fdc6480404eb1606611614e90649418ab5bf563eba7219046c65329ca81012d92c81a6d1af560062a032d90a014e5cbda86a0400609539485e32231bf623062c419616e362d63b065b54fc03fae9412602018a8258c05183f72d20100edcb5056f97c818380e31370a80a9edcba59042a929c2c42c89e45e4aac595ccc077e7bc5a23a00628807ff1fd6bd064ec037261415fc0659803b29c8100edca7058a04a94d02d0842011a2edc942904032e5181b4c872a049e1b9818f05ac003fb712010fedc98043fb72a010fedcb8058943fb2a20117f060a03fb2e60107478d5e10648c8b4685ad57f43fd2d54a4b0639dfec6e4500edb5304bf027b25a40ae6e4680773467c4db53a041870068bd5c02b006b157d527061c5dc5cb7fad442414641c186e0ca8648055b5920842810a8a82b51b07136a0a81017cc3d52adaad484186b23b13f2efa86b53b05c9804a54403fb2c410f90dba768043dc1a97bc3c529ce7b9088dc1b598c99d3f5bd4186713e06e01288183a066943ddfb06a850730744fc6ee00a7515059c5385adcba1090418e600a710305594047e0668418b44a20f346406b0e6168cbaed5b042e0029d40c100a7513053c43a9bb53cc183d 0x65320ca81001971dcbe54b042bc03950d41064e0186a015b43f72a2016e865a6760cca0800cb9440418c056a6e65d80a6077069fc19a2064a018ba065818f89e93c93f9aa080715ba62430a015a59cdb9565dbbc0329d1810a407500ca840072f6a128106c0fdcb9805a8cff4c94193b065f4196d0648e5321ce814ec4f8568edca519041a96c58857f42e5042010b9420806531cc68194c872a0505af060ed8cc0064d86066c8032e9181209edca43905ab002a10cc100ca84404053953307506600cb947041d8032e5001066b43fb2a6010fdca98041e9a95ac58fda840329d8010fdc76804b1819f50730611a820186b060dd9cc30659418f3421750b054c1fd86a005357ff060b418330658771f94ec16d5592a2131cca81779001826063c81b018f84fc4f606f00cb6400470621ad354ac052c6a21a11a27e052a5ee063b0329cca0152fba7e53b041826014a4195654306184b17e08182d6f37c00649d4a05f772faa2c1062cc1a21060fdab4031d50010fdc548041852665258c55dc7eb5b0403add541067ed2e52dc037215015c1aa71f73aa1a81dceb76a0479dab9ce818e001fedcba1905753e013f45c98a48dceba8a045c818a40fdc848053e419f3477064d418bbedc750907b72d46415ed5b3a72b51b04193884ca72a0406fa255c018ba013d510fdc94805bc8d895b818b8) (cond (Nat.blt j 13) 0x5990994b732a047cb7e53b044060f805eb06a72f068a41b705b506e844e90e4186b3169c5849bc598183d1c032e94c16fedcafe5b0652e9ca810dca76807b29c82410179418f123adcbfe5b04eb21b2d4e81dcfba8a043721920101780a0dcb868048fc3fd6f48d08d4372a1a017345766e606388ae019a06fefeb521904192ba73b52b0727ae1a8194ca73a043fb252010018fa6c03fb7001068f5ee5c9c189bd58c4e0feca6804284197a068b01a2a00cb98505cbc94ff4fb4f94fdb86c53b05489c0dba848043faa12012a509632080419ed00ba866049dae7721a812c01cc80416261f123e1bb061d09d5bc0d016b4d6fd0780688403b2e94100fecb40418af7ad625065bc03fb2901551801a685018244003b1d54100ec85504fb8fa36bfb16812b526912500dba530418f6732dbfecaa055b4cec19bf0659436e192011e72346785fcdb8ec7b05ed49aa52e1ca81001aa357b007532204196c5a406588eb019e2066c9ea93909ad88bb14c4241015e15f83a0185be0a06891bc1af003f729010fdc868043f69da010c50659d5fcea419bdedc530905990077b5f3064f53a6a1b14ec11b801fc5fcced4fd48b80570060e18e01941938066a12e95e8187600196d61d0b10a20e4282e99fdb84d00a843504806190540cc01aa9064c818e457806188a9018700b942180772394ec1 (cond (Nat.blt j 14) 0x44c01d4cb40067f59841a61062c48dc1b7e07d123062ddae5acd4948cf2faa1a812a82a213ecb8e53b0402d90c410750dcb6480592e0ca81cb4e53b041d01a710dcb428050adcc6810003b2e041065bc1f45ec4f7f72e82415fe6e6067f1bf006396372ae2af06b9418fd060f5ebc193d3337791025f55f116d067edbec18a35b30a00c1bbe6b13200018b8064e9299f1385e45e00dc6428041bbc6af2fe0019a46340dc9408043725060107c06fc81be007a4dc92192d46c14a11a8001bb762806d818d86841f01bae069c02c42608420177506736f065fc180193dedcb7590462b062e2a63cbc81cc03aea0c107700feba405cda532a0a815b51651a5503adca9442811a1018ac5e98bc19375c1d4187994a632a0729b94ec11818c1b140dca648052ca7e53b0589419c4bd929cca8186cb73a059ac0173064c10b86e53b041b4d84197106ea036215bfc9ea86a0418a206a256a80621729170064b4d27606b33f065bc1a3b1770c185cfcfdcfeb8a04389cb01a0494ea85ed098187e017fc1b22dcae53b049cd68a1b2e8e81c86e53b061b29ce81dcaeb5b042e03fb212010f017f84ca32a0418fc6e863c16d017dd1680372a1014605f4061d965005f506ce4186700fea55051dcfea8a04ad57c5357744b061ccd43d017c81b775bc132ecba51904872500ba7620652e9ce8120372dda01 0x419a3062e418b30629cfcd50688c3d038c187d061c4ca90fc3b03f5a8d8f41aab56f22543b0751af1b7067b4006ed59801a7c00ca655041a7307d6b11b30677fb001bb56ae6ac1c3ec3d5ef08a01e8b31b1350ea17024192423754fc01a20195d98998b03fb18a01725727069cdbfd0445819320ca8196c832a041af106b84de85f8aa0ced8b20c68101ab41bb06a900fedc5044bc3d550ef7b622207416a0e4063f8f3ea067e82ac3d08c9c986b03718ca01edca509048bc032e98c12ac0608cba87e07b9fd4032a18810fec868043fb192010700dc64080437190601c6ea83a05bedd84506995bc721f94ec17740dc8748049e84c25320c68113f065538707c006f57610e636607090006e84891be0032e9cc17e51be53d5c1a3f6f35f763f45d6f5b6ca73a04d8c894b632a0492dbb50dcdba5b29ce8153c30d001b7b068ec3e81aa5070acbbc3b86f9f95fa42f1e8c494032a19010ba863804add88cf1b25f75018757bf1b806295bc42d8c820100b632404c9d442810b6210804193b1c021908c16ea3390610dcb948050b5dc4d918a6146815f20dc962804dd773faa68143a5300638000ca6428056dcfa86a0773fa9a81436530062f0006dac2818dd7d41a2b0ea069d41bfb0be7b90f500cb6460481a216bdcbfeab04e7af3a5161066d4197f0666a7872ba1b05bc82b9af81aa4728))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x51ad2e4e8c324707295f9c2e9cc601067b83b0006df41825060cc616e13e01bc01944e48fcc00eca55045c818ed53d76906acc96ed37306ca41aaf6f3767065a48c0196f065841aff3b67e326a12712b12946700dcba5052d3b29c864137d0c1b7906084182f0fecb88045a44e4084ba72a0448c372e120132c136dbfca8a04594006fa5b843704c05a84a960ff1686eb06aa41b2906be569c18ed7693b2fe53109040684b85a01bb106ab41a6749106bd440638c182d22673f22b3ac071a01c6a66b40223b0ad060fc3f01fc1b5abd6941d419374a14b13b83eb667068cc006389cf81aa806ab14c81964225060b01bb012d1676e236800ea863048f81afd064d52c5edc3fcefc18f107d068c42c99941cced91fc066c0ea5c59420f03a4067d1b8018b412273c66606a9803ff068bcd06bc41a6306aa41bad584a8590600cba86042a01afa2363600ce9ded01c6566812846a061f3fa9c8641739070e01aa30bc00032e958106a941ba9066d46c819bf06a848e03ec7883f403fa068a98f99a1706a901ba80600f36aa1819b4066d9ec8ebd1e08b0443e462481f16a31ba9ce811b5fea510905cc019f2069f19f80064ffa9fd4ec177a37400fd41a250c7f4df81c3a070f18f58fda843fb2d2010fe3f84600b5066061c9ad06c1cc0cd81a7a67e01ac5ad4a138098fc2f43f88907e8182172d (cond (Nat.blt j 17) 0x100feda50403faa10151586eb53a05d8c19b95e15ad4a1fedb109045f94cac42c117c0608c197f001af84c2a4211501ccdcc41af37370628c6f06a819af0fea76805698072f06bc422a0064cc6f1ea4fe0072e06bc1cd13f0f434069e003fb55c1681af353f20599bf5bdcebc6b3b6fea2c10edb6480437a53f41bb068ad79d090a27d24b523edafd5b052e9980da80070b8ac4192b0939c1a7d3fe4776610c0070b4192a2b0507989e88060bbfb6946414bb63d3670074d4e01ae872c56006bb01be851a00ec8510403b695c11332b843c0fe8648041a7586ed53a053801a222743eb2a877c6ec06490e932fb6a28101c881ae61a516b16c27179413a13c47a165066c018e656c3b272000feb55041ae106895c95de41877065ec19a113d0913e8067f5f8c3ecef4026f0729494c22c68c5a84e1c0003b2e84106b89bf01abe72252e0c4ac03ae94c125b95b9da94337d165067ec43f426d473014d10c81a6c4b826c2a06e46e637c3b13a3001abf06aec4c9a8db8db9458cdec206626b6a1471071f818fb261773014c90f32e3b56c1069bceb9ba4e80ba92ed28c006af139099dbd81ab86fc1403fb71c100fed5504fe88d06c94b94981a3e4b2069a01a663e942c62c1233af00eca53051859ec18f53ec071e1db419f323b001bae6f40098422049881ab36f706cb45d8984f144ac196d12d 0x48abfb6e8641fedba090418fb77b7731f0b9ca86a0419850609836d8ca0137c46372b16b6de00cb94204b8c206998183607d1007a506a8c186b06daddb5994307c01e9019a47e807b0db874804062c0da864805d84a6e100da864041a68066a018fe063e0036ea04173b7fd06abd1ef2f6e1a8106eb81b640da632805100dcb53041ae800cb860041d31061869b2d4e816b40edc8680419b136e621435408fd191fd44c91737480071fd8883b6a1a01071941cffb69424154036e95c100db75704bf436ea1a01063c41beb06a8c7232b6a1a8108076f071dc41f67790db5328041b3606ed81ba606681fd90ffed4c4241001c75063b01be6069f800000fc10edca98057c818e446806ae0bd9fa819ee19cb99d9ca0d87276dda8106cc43b7252010f07e61230ed642805c9fb7ee9a81025b6d4e816a0067a0501bc6532d4e8100dca530419e5edafb5b0407657610640700ba06ca5d8c1b7f06c95da532b4575481aeb3ba52d2c1cea06ebc1b39201a6bedbfe5b04306999042b3def0196876e143b61d20101d80af61b6d4e81edfba8a043b61920101d88192a067d0182e7b6dba5109050902fc1a3b233ba7d53b04073b6819883b056d068fdb06bfc2c092aa73906bedcfd49d0fc1aa3085a13f419db8c68d2bd394ad8cb019bd6715e53f44a5002bc82a956a73806be9cf81b74572)) (cond (Nat.blt j 19) 0x134db41aa1ba7f53b0418b02e40080619c1bb159fac1bad0619497418e706d841bf7061ac1da57f116207d06be457c1d49a0193b7b526adbeca8a042fffb6e1641063c41aa70688569c18c1892ca52e14a8101fa527e71440618c1bad0a90ab0a806ea5fb59bcd9c036ea1815e8063e89941a60edfcb8a048d007e60963c19ea06789f0b9641afc364562066d019ae06bc829429c1d819c1baa06bd01e5fc01fc2c41c30061e018a2001c757e539f8c1ba57e906ffcb074bc1a63069a4334c441aeb363070ec1af10750766670819e90a656106bcc1e1fbc2c02c41c2f062cc8b01a2f001c747e428d7e206e91fa01a682c1c3a074b9006bc01d01d5998036e954106ba41bfd06b9418b7060ac1a61669060ec18b306fcd2a802d440c10ad1c1f43b69da0152b5e9a72db1b0403f729412e92f72e5227667ecfda8a043b219201001cb8071b01b7c7e006af818344a307584183606e8002e54c81068fc032e5541070c01d24181ae606a06b101a38152f01b2200fba55041b376f16ef07107b3aa06c07a333001cb463e741b7e6f41c02e14c810748c1d2106ae41a35068edafc03ee15415e000cba5505985f4b7edfa86a041ae012d066e01afc0680ed64080418c182d060adba418a75ce911e819e763746b27506601eb9706de18e1807a063e83b6d4e01062af6faa1a8106c90b6bb6ff2ac1 (cond (Nat.blt j 20) 0x1061981c2206180b8c1c24070a01a6a062c03a04e80060ec1d630c1abd2e2061941c230728c1c73069ac18e352cdc531090400698418b90708c19f92ea07521080419b007391ec0b9d8531303b71da010ee0edca680403721c41072c41caf7a9065cc19b52e30eba86804e47a0be520065d818b2ebfdcaa054801dbeb94c53b050cee7aa1a81b9ed86a059ba19354ac1fed5219040068d418ad34a8d498af9ddc1c3f077941a65076bc88c1bf506fdcaf1e95ba419a10e3fedc50904d381b3e732c50b06a0b146c1b9dc76a0419a972b0dba8280402ea190107f0ba6328053a6dc73a0652ea0a814f10628836990a010bd777edfca6a04076b06fa5af41975065e5db4a0b806dbffb714641fedc759065b71ce810618006a10a9101a7b00fc85507b6bf16c152173706da4076696dc53a07b7f2a68106d980063d41b6bfedca590403b7294123277d063fdf953b83b6e52015b00018f306bfedba59041b6c06599f88d1a8063f96d000607f54c19c4063c41b6b48187106eec2d82dc50b9064fc6063ec306fac206907f27206595efdef5f849d0fa0c5ab0aa16c0a7063f469d6cc00927d1061c01bba371572382a41b220a601fd5106500fedb505d3c186e06ee02cc03fae9c1064edfc42cc2d403b6a18106ec8186a7f61803b72d0100edca4041c59c82a41d754b706baaa1bd4ec10e226c7b7 0x10b1edcfa8b04182906ef40071881dad06a681e3e2ffb54c641404bc2cc1b2b061853fc888bb01af547b06c95fec3f97fc1dbe073841c6706ff55f01c7f0668c2b41b44b4ec87d53b04706480612f42d141ba2065a0193eedaf53b05d8c2e5886015aa96da32a041bed0019783ea10006bbdee5ebc1beb2569cfa5cfc1b7d001da5428069f85e9699ee01bea0073ea7ad063c45e40070e0180712606bb11c9006bf1fc82a803b7154100edb55054dc188036e94417a9061ac5c5ec52ecee120edcb48043c6d31cca81070e55b9ec41be357f069ddcdc18f306dd4f840070c8290a06bf018324f01f3341ae646c073e81a7a06791da019b206bc01aee06de10e86063c8f815841dff0c3bd6d81cb256d065b81aaa0945787fc06f9801f31e46ad3e201ac01bee1c1862060f83b2e52010ee468ecbfdab049d4af8066f6ad201c330ea1018633af2323e53fb3ea1a81060803b190a0100aa4fd8c3e2001d73075b41d74061ac1ecbc80214c881070e81c38070d81874061c81c320ca8328041cb1072841c2f070b41939063c4186d0e42b20eca8680432a18a010720edcb9804b537db53109061ad4ca81060893803d12c81ccfbd18c3b6e1a013384f511cdc5fd5310904fb3b2bf56c13b7001860061881c26061901ca8064c03b0e853fce83fb54c241739b87d53b043b6d8a014a73f94aa001d64))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x721b54ec1139001e79071e81de806ffa532e8a812ae8b546c15b2fed5109040063c032ea1201564075ec1c750778c18f30f906fd59acbedbfd5b07fb6d4641fedb759045fca06d80192e3f500dcb710419a50658c1d2b5b2079c108e532dce8110193084a732a040063a018e6072a01d220f206f881be606ed83eb29f54ec10c94218048076e8653b1a90f906fb069ffb6d4241edbf53b04698197400b7503061b6cca81066881cf0001bbf00dcba1053a14a030018ad0629c353f33c1bd1b2646cd1001de106ee01c7e463065d0e065f8f073b120ecb648061ae8ca813d4f161ba001c73062d41dbe06c9d2b43941ec1ac1b3d061cc1e6f2fe5314fc1650621617134860cb94280443f54f8088073b0fd0ea418a843f522001dbc062cc1e38077c968159423340e25a352107143f0649c1931073ec1d16912c80062d01dbb06298187c3f113243e06ad06c06adfb06b0006c3730bc308901ab314192f57e001c6e070b14b84f01b224a8078ec20628032663f10018b1077b8cc0bb02f86b42e81b42f0192906a0725214f94fc001c2a06288187a061f89d12944ac5915b059c0071ac18af1390bd06cd4186b13d52906bfd2941bad35dbc036e8cc11c19cfb53c04093e818a0061d86984b06940076d10d8196764ba32a046902e44a00076c9f8c4d90d01965065bedb68ca810cb6218040 0x1074841bb907bcc193b075dc7fc1a2d1cea83ee192010eb864805ccddc41a7b06ebc4a01ad8c8037148c100dc51305a9419755341ee5314ac11340ed003f72e2010edcb8807f7144241130065c21b71ce8100193206ab04f01cb6070e12c06f0036ea10137f07897b6ff16c106406506bf81a62064b819aa073c0eb41cf4064d019a806ea01d60ba7c53b04df019c5a419751f186db73a040064b44dc1da1072cc1c395a2078846f49076e46f83b42f41baf06ea418eb061fc3c48070cc184188196f063cadb76a0419a6181aa0063918901cee071d0197296db73a041829062853f03b7192011bcc6db73a046f25318ca815ef06680af46f018e21bd002070cc6dc4c430e70b706e8c18790eb075ec6e15f41925075841ce7067ed8001926130070c80372d5c10e50b506e9c1cab077e55e81c2f069f41af13432ea0a0157a065f81922073a01d3e0739019f8065f36e9c86415ea079f01ea8079fcbcc02a084c1141b7806dd8243a1bb7320d1c4006dddccd9d41b756f5181b630738cda7b2ff56c11a1f2d4e81070bc0063f81c2a573076a81a64069d95d018fc57e06ba8197807388036e9cc106884f1ad5f41199c006dc81b705bc72e6f02f8670160364ecfba8a040063e81c3a072e95bc1ae6065c81d2a074d019ea00dba75041a271be576441b3b18032611c13600edc84807b3f6e281) (cond (Nat.blt j 24) 0x10738dffc5844c41bfd00dca82041ba0067e81d64078801ab8065f99dc1dba075801bf606fd01c7e560069d018419f807406ec199d3981f2510fb05a5af0fb419827b07726f0755ec0065fc573b073bd9c8213967d064841ceb00499ab1ee00065f41f2210ed81967dca7219044ac3b29da01001cf006de819f4074f81ae41241f13ef1254fe7aa3e227f06581da95adc9001ff277065dd7e40067c86881d04e04a02074d84067c12f80072e419733e306af43ae1d201732668061c01bec06fa9e99da1b993571001ef86eb077d41aad6b106afc5fc1c44d44941f2b0739d9a1b9437a5069ec588b832d354ac100e2fa2be072fd9c7b3f6a6815320618803a3064ec19e763b001bbc07ab419ea06ba81a602fd076a0260c82013bf564064d419e3639001d6f00c5435043b71520112c0edca88041eee067941d2f00edcb2043fd60ef1333b7302068e81da40768819681bf0018ef06ed6d321ce8107be372944241066dc19bd07b8ed329ce8133600dca73041a6d069a450658cb0c1bbb06ee5dd5cddad7aff2a28153f00196163a6af53e3b9ebfdc8a041a7c06e1a6003d079ddc4407100196450f077b01b2e069d8b91fd1ee819019b812006ef01de20699189d2992069e01e7b075b01d2207bc9e07ae41ebc33010e8c3cc7981a6a7700f50e51b5b4ca82a041d77a82d51b041a2e06e0019b7 (cond (Nat.blt j 25) 0x41dfd06adc2dc1c371c7b459819eb077cdaa81f68195a4345ab41e79066bc1bbb0edb848040067841cbf481f27070dd9e899c19bf076842881dfb221067a45d8dc458c63f3a7dc53a041c26532c10b041aad00f07c919dc99019bc077e01aa600fda55041aad145c84fffb70424153dc50a04031440410019b9068cc1d7d23f066dc1df306aa43ae9da012eb1819a07f4eba510907aebf56c1165068983fae12016c1df32ecdca7209040239066c41e18cdb7ab00dcb85054884f07d50c41ce2dc872190401ba078c01e2e071c01bb006be8182e06ba01a2a170160381c323d0526163329339137065b01dbc075c81f62069c81bf606f80290d074985941ae6065c95f5684b15f80192a081c2413c139068a01f356770018a7093fcca4fdc97e34e94710689d9d801390ecb868044dc1af342c67406894d884ec18a3140078b01ae4060a85b04f0c52206eb01a26241d22078a84cc1d6e06fc81c6c069b8280a2c5841ae257957d1c1af807b00edba504196d27f00dcb6705b076d81f3c06ee81f2637a06c90ccc1af45f90ba061f018a206d0c4d44d06859c41a2233f13806283b3f69a81013e0fc32fb61a8137b4e166e067fc0c9ed86a04e90187d7bd06fec0078881822164104ac1d6606fa81c64069981e2406af00372a00100edc85044c81bfe06e887dc1eb7075801d782c19fa553a00 0x112f66bdcb7509072db54ec166d26506afc2d8c42016e7263079b17e41cfa06b88584a731a04021cc4c1077800067f4a8c19fb23d07cc9ee41a770778419e953606795c073dc295956d1292612600729769fd4ec106af93c8022517e06bfdad1eb45fd8e419e9064bcbbc0067e81df8074f01e742ab341832069d01dbe2f700ea8660418e300ea646041deaca4d53b04032950010ab0ea63280729b54ec14e11b81fe1771a4065187ed367114406be1ab5ea803729441076c41d696e6065fc1a6b769064a43a85e01d3b064945c5bded318ca81076d01cae53806ad0073d0790758c5edeb40074c831fa17300b984704e66c060079dc2adffc1af706bcc6881dc19ed0ad0b5001d3017e079a1f07cd019f6071901c62073b1a9d227473a067b01d60078a01dae06b882bc743a7aa101a6806af81a66076c9ad4327f061981cc1c6a42743b5e90b4ebfda8a040741f326a5272067a81e2606ad05b91493001d2d701f3117b07185a91cdc1d3d11e9d0dc9c419e9078947d45b819f306f941bb1068a5d8c287fb70c6411f13c03714c012c1e3306add8b81c3501907cb81c3e6a126e067981da8073982f01c3c307c85ac19f0181a600c5f4816a341e3200dc532049001ee9067895b1ac019b2140372e1c106ef41bb9079ec3b21d20106c227534001ee607385407ca41c3967c269067841da30a4))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1068982e41e2a53e068806b819241c1b7e32d00ba73304032e9981075b1f8802dd8d811a11a22f817e06bd40372ccc194cb32a040069881a60078881aba079c81f777fe06af01e260751f20b36b766a142068a92fccd41981b667f46a017b001a610746b666900ba764056f87c01d3a0b12696a85c1af67f206084ba32a041b630644c1f839c1ed6bc5aca88a8c007f8e52e8ca810689c1af36a5001b2c06f2661ec072f819fa0ad13006cc15d44acf80994c803b6dda0106aaedcb546c1141dfc1a0068e01dfa06ac9c852e51b87dcf7a00ecb72806532dca81fecba59051fc006ab039819f807eedbf41aae077d95c01a34571002983c45bc1ce5ca7d52b041b3807dbcae81df6068c81af6077d03d41aac46d6fb001b2307ab4b901aad077dc198186b063eccc1b7c181a141eff0618c5b41ce30ed1e60eca838043b29920107db01aa5068bd929cc281077c83881df04a306bc81aa807d6f70f146901607d901888e46c81d3506aa41867077cccb176ee9b54ec107aa0afc6f81cb0067b01fdfa878d42b4201a2c077b81aa648bc9aa41aa21c02e18cc13441216f40ee5b107ec8a1710bdcb7d53b0592dcca81001a2a077a9d1ba07b16a67f0cba648041cbf2ee42406bac0068a01efc2ae068981e320eda838043b6a120126600b8642052882b43ac1841d2f0ecb768045a15d2e3b54e81 (cond (Nat.blt j 28) 0x41aa024cd01db017306ff8fe41afe4e76e52a92a84e6064c8ab0bf800e8075f4030840c106cb3b73d4ec100dc214040370c901001eb8069f1384a8fb73faac1068a41be53f957d001f7f0ed2a60c1eb607ad01a7a3222f106e808c4182e1780cb6408047841a69078f47fcdccc881af1620068f41b3d06ec45bc0076f01ef432b06bd01e3e0ad0eb302b0716e169182e4a85bdc57f000edcb00422ff0a9069dc1f2106e844fc4dc0076e83a4a06bc8516c167109fc1e3c0ab0aa0b76f50dfb87f41e6e0662c8a0282e265c53d52b0419e923b06dec182d078d41de906bbdeed6f44a81e391f41f00039c1dec220060b03f81b7a001b6f2a50eb27e077a4306de41a3b53f666328060a4007bb8c9429c9f88901cf6075b84078d81faf068b019301ae778076f0306db8a909cbdb94a04bad4f49f0c99fbc0076d01f750a4078d838c2c49e5bbc2881b761ec060a1d9419a82f95f706ca01b321ee1ed001e350e206ccc1d67074b41d2120677563c278076e42841b750609e5b69ce81763001f72069bc1b3f745fc03b715011fe0a0908ec1ee82ff06ba02842fc1fa368182a2234c606cc01d645f315b8c1a306b60c1c8d881b72b6da73a05ffdaac0074a028272761a833f00b8503041df5009d01d2006be01d701a6001a691f90758c1f7e060947f80329d90107b88be41ae2078b01ec9c81cea 0x40081d7b072b41b731a13c4c01df906bc4006ba89e81b6407ab81bcde81df6501b6207be9206ba11079c94a81fe2069b8b98bbd490372a12011c1de91827a506eac1dbb075d46dcd3ab001ae806d278181de2068077a01b6207ab1006b98f528069b0bb54881e7007f801dbeca7f53b041ea92c1df53a930ad8031d40c106db01ba686dc32a041ef3001d7c1b606e987f0006b8c1a01b3d07a9cb06b84a5230699cba0183b4fd341b3b3c1981bb3373077bd0e09ccbb41bb71a47aa0a1a092ea06ab53f13d499f2e944241a72c51b07f29c8641a72dc1b041b3500dc51507b7f2a2812fd079fc1deb2bd87dc53a041d34001de71aa2e42e306a8d4e0009f101b3206cd01e7e26a23048bb0283f076d1e84006ad5e0c1b3126912a4fc58afbfb7282410a0f41eae77f065c88981e7a06de81d7406cf08b90e0000fedc3041e7642306ad0aed3e4006ad41ab16982654c1ba906df43e81ba50fc00c530504031440c1363076fc6890a01b2d079dc1ee507b8dde85d02838401ab12c1e3b077953cc1fab872c51b041a362ae07bc082b700dc71404030c404100c3103053a41827a72c30b04031cc4413e44e607ae4f94ad2e1f14ec12b4326010381b7d873c51b044079b0038ce41db51783fe06c8d2d00372e1812ac2b000c06c841e6b068ae18f146c100ca51304aa9c8c1afb7fd672077e40)) (cond (Nat.blt j 30) 0x1074d81b761ac43a77386dc53a0426d137d32c002b41d3c06eb08b0dc400ac1c01d441c1101c3a07ce01d70071e0bcc186786da73a0423282e907a941ba71175b6074d41b710b7435002a4f9c192e06dc01d344340b6002a01d6d3210a49c1e3d109941d3f06cc52a41d6b6d1901fbb07ee568cde018e9074dc8b0bd8b9ffb72864107a881ba400298bfc2925078ec014840c1262074f01b2e071075a8187207ad86fc2841c261231ad0759828240a4487071c8bb4fd7fb68424142700dca13041ba050b8833212f1064a01af207c88183f07ed2597686c1728001b2c43e0fe0638018fc07b801efa7a806482d97686c137072657b07ecc030917836e077c2e729d2812fc1a2001b60742a51b04006cf81be6001b3d632001b3c070b0006cec182c001b603a0001b3f060d0006cf8790006cf55dc006cf0694006cedae4006ce9ebc006cd52e4006cd078c006cccec4006cc9de80079cc03b66141001e7300ec985040079cd5f4006cc00369d881001b2e00ca76204006cb1cbc0079b44f4007f8802618c81001b2800a763604007a88025d8c4100282600c75300400a08402594d01001efa00c743104007be0029d0d41001ef800c643104007bd802990c41001ef4008643504007bdc6a8007eb402618981001eab6e5001ff4573001ff4677001ff2007531604007fc59cc007fbc01d4c081 (cond (Nat.blt j 31) 0x107bd4607284406eac1f6d070941fbd061d029320ceb41b818f9066ac3bd3917987b1ea2e1f70ec11e007b800181cf963627f27a3fd076b41c253b532f06b841abb06dd4187e06594ec80066b850a0b98d49f8032e9dc1074f41cf72783fb16f076ac1c233690a19c7e90bcfd8e9c1cad3a9061f0193f06b941ab73b043d5bd0708418700019ac1f907f881ba642e3f53a83f606b900081da907084d9c1cf50a1941feb071d57dc1fe13a506e9403b03360bd1028ee078881dfe2a200dca550403f2954106823a0e812707ac81baa1e91e6071c94077b00242e81d7f0629c1eeb079bc2cc7d0807c0c1e4ea878818fb075ec1d690a0e46cc4b8c891ec18f9064fd0f41f39061d8232806ca41feb7601d95c0075f8be1307ad01bb60060a2d8240193d0a0d4c077a43981f630050b7075f0207798784707d88b3352f5064001e050b6075ec1e6b0af3a906047732306db41b6947307fa41ab30819313342f507ac41bb34018c1d610779c38c1f6107ab41aaf001f2e7bc73b632a10b055440082cccb02932079a0f270075a87b41b3e384063c81ef20c1932064b91c0e8c4c16b9ee81fe6070e0032b0a4c42c81e67389bc9a8fb8fd001eb063c0ca829300b107998d26e269071f81d381f01b5002c0b18ca4292f07994c26d0759c1b3907c1ea4b1075cc1889070fc1f3d15a00eda8404ff818e4 0x107ad43c8192943a07cf41f7743e57906ecd0fc2833632810b05e96d97286c1fdca1090402a040c1001de26e76be070902bc0251801fa1060c4eec183b72f06cc4187308011894dd41cec09b896b01b6e06cf1a801c38001d294f200feca50400a18c1d31074bc1a6b0789c03729981dbeca6a0569c36d90a0106ed01b7e073b11981d3607ba1b916b41c2206cc8022c581dbd074a5998dec1c352af07dfcaa8032ea1c142c068e8206bf998c1abe3bb62707f9918018ad3720a5b01cbe065c01a36077b0f858e418a1070c818a046e06ca0ecc050de5990ab4aa01a3307e076ec1c3307df48a80372a041074a8507de893e9063f01a2abaedc5a041e10f41f2907e8c1b7d06dec1b7f06ed41e2f060d82801f77066d41863070bc7af2a188641061f5ec652e18a81002c4f37463f2a82a3068b81d22426076d828380a0e889429640e3078801dfc077d01de6078b01b7400fc8750419b71f2062cc1a2f07bec1f002e1cd01081cb6066c10e06b018fe1e606ec01df07ad07dc9ff81c2a061e4030dc41cff63c2a52a0423068ac1b711f0068b41db3070ac1ab31620629019673b8630061e01c2907dc51941baf3fe00b22107dc81dba0c1f7606ed01ff207f881f7007006d06ebbf14c42414353af00807dc0936e6392a227d068a01cfc420076c07fc1e2600c5323047bc19b1077a47c818b1)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x7f72dd641075881f3e4bc076b000770c1e7d0a5b9896da83a058079b832e24215bd300075072a5567f596f172e536a0a813ff01e073065ac1f7b074dd97654c037250814d401c07172b072956844c0196907de418ed13a2c1a7b07b941a6d638073b41e7d063c9dc771394ec10a6bc29ad0c1d3459067a456dd257100dc940056ac0641b8196607dd81ca213707ea83b19ad5dc1e7006ad09b4da73a065369ce81061e0e06598907de8283a301cf67f3fec5109041d3500dba7104032d44c14ad071a41d7d1c1f2f00dcb7304006748193f07dbc29b138196107dd460e5664079a41aad6ac078cc03b2a0410639e5361ca811f67b21a81101bf27eb074b92a01d7807ca97bdc9a5b2dce810718c0062351b51c8193a07da818be079a01d26203658ca01d9ea86a043fb6520194d873a04297d062fc1cba07bb81ebc079f95f4186e4a2dbaea7b041bb95b76f1edcba09041f2e072880181cff06ddd5f1acc1c6b01a079801866062909066a829770639dce99fc1cb607ba98dc1ea457b019101d3f06fc4036a18810fed868041db107784501600fedc20403fb710167101306fac1def630077ac1eb90fd064adaac1f3b06dbc5060fc187db4d873a0419a20a0d01fa2062fc1ca87a9965ca1b041ca3edca10904006f9c1deb62c0f96a7077b4183f62006edc65a906da41de76e906dd5bf81c35 0x15f15bd5fe061941c3c063e98e9dd0007406ecc1cef063cc00a90be781cf20a0f180a2c81d680a0e01cf0077913d120a8981bea4c1ff813b6419e60eca818043b2a1201dceca8a04296507af419ed00dca46041f1ad0192406c4a907ff9bc4296e060fc1da42003b71c410c1f65072bc193a3600a7e253714e81002882831073a428a1073ac283586ec73a065371ce8156b0a7d14e01936074c41f631ac07bd59ac1f7bdcbea7b04007e17cfec750905b93b1fed6c1074b419c1ee9064c98edaa429f094dba2a0402a08441067ba2c51b041cae07dd0dfd8e40079a5bc01ce10a0ac0077079915dea3b1da810a5072fffb1cc64100eca82042827a86c73b0400720a707ab45c029f1076b428b9070fc1bb107f06f072ec1cb92828bd076a41aa75727a2079bc2841ea5064a1e9c29bd1243f400edca10429e56300a3a00372a581075e41fad066fc3faa5201a94c53b0420636ad0605ea06565042e00288fbc03fb718107a9c2978097074ad7a0286f2ed301e7900280fb41ae642b6080728018ac7b6fb2a68107eb41c2d060988075a41f654e3076cc006907e072c81da40670680fda8680459829e50a79c197507e94d0a2e41ee1069d7b69c8641eda731907b61c8641073d829b0063edde9890807ed99ddae168c1ae01840a1a01d24410952b4da82a041c79062957065cc1fa70709c1820) (cond (Nat.blt j 35) 0x1727066a81a6d0659c40a4fc1ce5079ec1eff07aad3b1bdc286173400b85130418a107a901fe27beedcb10905bcd68400fa0e507a07ae07902a3e1781777720f5070e01e706f4068e3f72146416f2529071841e7b17a0f06ea6730728400e31e277d5ee079d9dc05d800e21e007ca41dfd07152d06b0a4ac2a3f0708c1b028710a3ac2a61074ac1d290768428750b7064c019a40a3846f4977c5ed56deca5109041f22074981d20081977075c878c1f3e627174003d4381cc8292977a0a1bc2a34102937076e41f3d077ac1a27075c5bbdad05f5bdc317f4786fc063c9cb36ffb2281003cdcc1ff54919f000f20bd0a8c5cbc286c069a1ac8d6ec0a4e18c0032e9c41077a4032e1cc107fb9a80192a002e83bc1df51b807c841a54941d230a1b402a18cc11af0a3881d780a1a01d200a8d81bfa063067981ef40a3901b803fb15c100fdc57041ef807beb69394ec106dfc1966381dab0e6169069840372e401064d0718196b0a8a43fea7309041bc1a2b2c2ac00e80b306781ba5aa01ddb882a81a2a06aa01f207fd7a70d8981dae07eb003fb2d41002c4186b6b2064818c1de800b00a18c1d6107dd46c81f25517d81a230a5dd7893d41b2f070b4186a0718418ff63f779003902bc58828620a8b01dea4fa6403b29dc1dbec76a0767b1da8100eda71053c028820a7fc1961074f01f701ad5ff (cond (Nat.blt j 36) 0x47d43ac3b018637a922c073e00329cd412210a2dc1d6b0778c29233e0074ac7066e81ff5072c5cc418f7142921076dc1da7873b50b07f6e94241fecb509046d81ffa3e2004810d051b53e107fec61e1b2cca81075f800fe94da72a04ac08b36eb94ec1076fc6c41fed22872907fdf72f94ec1edcb50904a9c1d79004b803fb15415e6003dc1e320a9d82a741f507cc81f3e0a88c1c380a60a48028a65620a10689028340a0206f41c7800c9635065b21ce810f0078886a1de41a3c72407cb02838141d3c076d028f4113989d4ec41f6e073f81d20233076980260c9814e0066a9bdc7fe5b05407cd000a0a42827068bc19f90779c1aa7067b41f336e6001ea007a889c419f80a09801250f01ee07cdc1e2b07f53b0790a4e42a6d070c41e819fd0a0b41f2b3c7bc1fab07b8c1e7f3829490a28c71a31a277d120071ac1c69079ec1a6100dc64404037210010fed848041eac083943901a64068b8286e07a9868c3e5bcc1ca666c069e02830067f0192e0f10a4901d78061e41d740f20f3004843b01a3d1eb7790719c1ebf07e9c29250a2c41d77061e2e7719281075c8196a0f1068f81cee0a1a06883d1be41ea21a10f76f167a072a000ff0ea0739c1e7f079f41f21068c41a27065a43853b82d01fef0a48c1cf9075d41d71075afb6e84241105f81fe407a9800fd0e80a4c460a9847981f27 0x42ab67b0073ec1da16801610a9a4282a0a0819e2db20ca8106acc36d886015a4077c81cae07789a94013e7e96bd0a4f428ef0a9a08ec28f166967c061f4f9c1d2b762075ec293764b731a0612dcca8173f6eb663067c81ab100ecb8504282467372f73876a005bc28d8a0000ec532041f79060004dc5b018428e8402a612340a3a81e3051da41a7e0749019b60a58028e6077d01d2a07df8c0a4d8a237077d841ed1ec639081e2c7205e207de0007df4f061d14e81fc283b07ddc1ce927a6f6ebb16c163c1202e6074f001341690a3948c428e7078b5d981d210a4f41df11c8d090a38c1d270a6ac1e61763069ec19b37b80a8f829f50a6bcfd4af7b6e1ce410a0b9dfc4061f5d81cf80372d54107dcc19bc6fbdb7e53b04b069b84a00130165078a5d881cfd0a2fc1d230a4e41f7f0a0857ac1b6906d9c1df3067981ac1a6da72cb1b0449930058c4b81e27760073ec28bd0748429a5078edcf41a75066b42a38075ac4154c82833073861ced46c114788fb82828060901a1ce97a0016112c07895cf81cf90a2ec1cff0a68c1e3973b069cc19ab0a8d81d77075cc1d69873cb1b07b29cc6410aa8d4b828a30a0bc1901cbdedba519046f8fa8282406080191cd9790007c841c3b07dbc1cfb0a4e429291b71b41690049c4f028b8070e81e20069b819a60a8c5bc14ac282c00db942040329ccc1))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10acb029a873a075b0699cdc19e40749801b317e23127b0667702301ad0a4bc2aa600cba33042ab80c40a69829a4075a81d2806c88186c7ae067f1ba1a5bd073e08d836d90201060a5b890072dc1dbf076e49f9cb018ff2029ad0a5f48ac8a41964067dc1921005ec1864062a828a2074b801af17a0a4ac2aa4262ba6c53b048f5bb09d81848ac6a01aa60a2d88b0292c77b1c606bf81b24067e1be018240a9d826b56a4077806802d4017876a0aa8018256be277942a51b048841db4279076f82ae5078e08902926067c8193f075921ae9d2815b67a71aa4c1cb122f0dcb628049063e801740a4841a36076fc1ce5076c41821006a05cc899d948946881aa00a2c029242701419b4067c81af80a2c81a35069b01ce4063a418206b92750c1df80788a5b28ca814bc001e34062981db0b4d872a04016f26c0a4882078b85d82b42ac016e22017d069f428b106be5bb4296f22147e7600a3fc2a7626b445f842ca227341d3bdb8e53b04282c5ad6fd5b26fc072f1acc9bc1df2077f2db28ca813801a00700a5a828e60a1c99c82a34073f802e1ccc12fbfecb759055edba509058069fc4cc1ded13f078ac19feb72c51b06536dca81005947dc5d01a740a2a01af06e46b81f847573706bcae1f28ec132f6f30c282d67b101ab77e25a9773072cdaa89981de9077ce1b28ca810a58000789419f8 (cond (Nat.blt j 39) 0x11e5201fe707aa4ab8287f060a41ff906f94606afc28f3141df90a58c3077dc1a660ac905e869c1af106efc196c065a9ec469767ae1a81067841b2606f881b7a268065c4018293d075ec3eea1a015ed06df07841d3e007846b01ea507f8caa8287b0609420a99c1ff56ad23c07df46cc2f038d4b8394293f0078019ec068a85d01b3006bc82afd0a4e01f7c063801df200206df401be1a90818bd068bc1a6857e23b06fd829ea06bc82a2007bc02881eb60a6d01b282ac06081ffc01a81bd07b8c2c8a9429390aac01c88ec8e86dc1bc40a4fc1d7b075e4183577e6ee1f30a6e429a90a4dc29350779403fad4412a9235236233234075d1891ff4196f6b10688836a18a01067b54b01d2d7780689419eb5e6306e9edc1ce1063488fc192b6801ba1a506f2371b406ac88e02bc293607e0a7b82aaf2a20a4e01ee007fb01b41a2f7772028fa0a2808ec18b300ba73504186a1850a4cd7bc3063b8187806b9428a57b317b073c51d45a018316ea061eca8ca981db7077ae5328ca81061068e429a0078c801a21b70a4c48d06c41aaf0a2fc8d4293507fc4287307fbdde01e655b9073cdab41cf51771371b20be7b106ddc1de9dcfed8a05ebc1af8068dc18f707e905e05c801a01b50a1ec18ae06ab428bd075b469c1a31067941d2707fbc1fed73877606dd45901cf117717506bdc017f0a1e818ad 0x48907bc50a3a818fd2a507bb82a3006ab828e600fcb55041c6906ef4297f0a09c2a6900fcb57042a3007f807d01fa612b07df01a324e206bd828e006cb81cbc0a3b0292200feb530478c4801deb36c0709c79049c4942a25079b4297f079dc00632201eb0a5f080a8f89f89f49f17813ec7e88dc507c981af80ac89bd9fc42a7e0a4a05e86807ec90769861e663600fdc53041bf70c28a51f61236f10a5f41c670ff067f9da41b750a5bc292d06be41a2bb4dc53a042a20079d01975079c07b87bc00601e81fd2aa2792346f317d00fca57042a7a06cd12069dc9e96f0506fd01f220abf85d98c829760a7c09e47d81af40a4907887dc03fa9cc1078bc1ea5078b429791bb06aa01d39075f41b3d06dadfd41a351bd06997723e96c1071983804dc2904d801e4707e41f2d0a5d42a3b07af41ef15430698c1b2b07ed5ff0183b2803fb14c106d881bf006a8801e26990a5cc1f2b4c1c6f00fa8460429a0ba4c53b041eb96e207fdc207ec41f7307df57901d6f0a395b9c1fa9007d0ae41e283b6fb1528110036e900106fa83fb69201006ec7c1307890a0fec538042a756bb073ec2a770aab803f195410fc63280429692b60a0dc6e53b040371d80106998296907fb4aa02a2d07b8c2a2326600da744048c85903f6192015ff7e306e94182c0e396d873a041a212ae12b00a0ba00fec510401b0)) (cond (Nat.blt j 41) 0x106ee01ab22280a7881e7a06ba42ba70c8a81b7406eaae9fb0ec106ff4b9c3f81de5077acbac1a64067d002665029e0079e01ae70ae942a3a06ac04b08077a8b983f4050b282a099584cc548c372bb16c12e206006bc41bb406ab8be4025cc901061b58c8186006dac2933077ec8941de10a8dc29bd0fa07884b8c3ec28fd078bc25c84201101fea079982928edcb3190459c032d4c016e600522a07ba41e7106b804b81922cba7219058dc292416400223d1bd00a2c8f106f5002241c3300323a06aac00c2961003071c00108881b2f00422100edc53040081c3400206d0022fa0040a0dc00c2b250020aca001f90a6a8bdcb079881a0311c91cdc03fb15016a3008b07dc1bc9079801981c2c06c9029343428f206494ab41ef60a8e01ab60709028ee281c720a6a02830075a0ddc98c292c06bf8022b06e1f63028f106490ab01ef50a8dc1ab5201e3f0650708cad81aa60a69c282f2e80620a3b492f4060d41a642f10c716e00cb532041df66b0130008a47d0a0a3bc19222aa07bcc2a3506acc29a5181e3d060cddc018c1c211e9087ac5ac2b6806988bbc6a42b2b7301a3078ec406aa8006b141e3c0622428ea181c6e06cc01b6a00eca57042aa7008987c41a470a3b018ff2a707bc02a3206ac01f2c63c0c1e3a06006ff8ac41aa10a688282a2e374bbc28e0723169ecafc5b040067 (cond (Nat.blt j 42) 0x400de07c4c0081f41baa0024c008c6f200207f8400c29720030790729c0101d4590014aa49cc01418ed004073b400c286200306e26e0023818a1002078ec0241d0806d4429fc061f01e600818e70a4f05f18f8006a281bc1d01cc198a841c81b829fb078fc2a6507ae5adc2a7507cbc232706ea41c7d0a0f41ce70a1941d7f0a1b41eb30a2fc1f2d6019a1066d990fd06eb41aad6c1b7b3211403c9aca06b34e2a006e0a9d01f2e0a7e81e3e0a6889898f0ab8287614406ecae5b716c1b94dc3b0428fa0a1a829a807bc81b62063e01c7a23a009f4c06b0a6ac1ae7077f44d0006c27c2c19c99c29f6078e8297e638079a08f82a7007ca81f240aa98bf170a0901ea00a589c1a275c88014be40142f5edc8fc5b04011d0bb07400306526250015e07780011d076c400ccb40082ba1009c82d418018987dc6c18c184195606406bfc1be206af040aa98e0add02af80a7d029ae076a803f294011250bf0bd0be2f30adb429b12f26a7ba7fa3b042e8186906694079569c749bc1881afc06efc1ab906aa08bcc901cb5062d0283312906ad450a4d41ea90053103041fa20a3c8307899ac99e48bc4948c01df6077b04d09b42f83e190a146c10127176d126c742bda7d93210a0c025cc4201075a41aa4062c01ab107a940314c4c1fec3109041d6500cb317041cae1220a4b81f7c1870a0901af5 0x10020c83c4d400d1066e000d40a28c00d107ba000ce07d8c0102a2c0030aa9400cac81abe))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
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
        exists_eq_left, v1129]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v858]
      cases h 4 6 9 <;> cases h 3 5 10 <;> decide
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
