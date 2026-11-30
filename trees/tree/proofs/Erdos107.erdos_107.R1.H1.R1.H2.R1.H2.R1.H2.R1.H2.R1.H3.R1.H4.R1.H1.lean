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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,false)],[(3021,true)],[(1930,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400f50af09875080400bf0ba94080400ab09874080400a609854080400fa0b654080400f809654080400f606543080400f406542080400f206541080400a000fdcb404007e00fdcb204007c00edcb404007a00edcb204007800edcb004007600dcb920400a300fba940400a100dba9404007f00dba9004007d00cba900400e100ca87004006700c987004006800dcb6204007500ba96404007300ba9620401402e9d90100700b9760040182cc02a1d881004640261d90100000003c1580261d8810019802ea55810019002ea548100b00ba75404007400f875204007200b875204007000b875004006e0a000a875404006c07e00a875204006a100261d501001a0000007c1009875204000000bf040372d08100e00ba94204006d00b654404006b00b6542040069009654404006700965420400650076540040000006f0402ea4d81001d803e1cd41001d003a1cd41001c80361cd41001c00361ccc1001b80321cd41001b00321ccc1001a80261cc4100400c75310400850019400001fc10087534040062008753104006000874340402001950d810060065434040100195098100000017c1006542404054021cc9c100000033c100a871404040021cc54100e00873130403c030c854100d00732150402c01cc844100900532130401c010c84c10000002bc10087303040000009f0400c840c1 (cond (Nat.blt j 2) 0x1006f436e9d601006fc36e5d601006f47c02ea5d601008883fa1d601008803f61d601007f83b61d601007f03b21d601007e83721d601007e03ae1d601007d836e1d601007d08983aa1d601007c889036a1d601007c088832a1d601007b88802ea1d601007b06983e61d601007a86903261d601007a06882e61d601007986802a61d601006843f72d201005fc3b72d201005f4372e5201006a83eea5201006a03aea52010069836ea5201005d4372d9201006882ea59201005c4372d5201005f82ea55201002179006bc5a4261d5201006e83b595201006e037195201006d83ad95201006d036d95201006c832d95201006c036995201006b832995201006b02e995201006a836595201006a02e595201006982a595201006903e426195201006883e821d95201004c0372d4e01004f42ea54e01004ec2ea50e01005e82d950e01005e025950e01004d42ea58a01003b0484261d8a0100488372d4a01004bc2ea54a01005843ec261d4a01003f0372d0a01004a42ea50a01005b42a1d0a01003cc261d0a01003b826150a01005882d950a010058029950a01004f825950a01003ec2ea4ca01004e81950ca01003dc2ea54601004a438c261d4601003cc2ea50601002f026150601004c02d950601004b825950601004b01950c601003a42ea48601002b82a148601002c0261486010049019508601 0x13a4fe432190403a2fc432190403a0ec4321904037e874321904037c1a87543219040163feda809040163feca809040161edca809040161edba80904013f0b9ecba80904013d0b7cba8309040161cb983090400b3cba7309040121da973090400ffca97309040363fe87309040361ed8730904033ffc8730904033dec8730904033bdc873090403390a1cb873090402f2f85320904012507fcba8109040129db981090400ebda9710904032ff87310904032de87310904032bd873109040329c8731090401a4c7521090401347542109040326fe32109040324fd32109040322ed32109040320fc321090402feec321090402fcdc321090402facb321090402f8ca321090402f6c9321090402f4f8321090402f2e8321090402f0d8321090402eec8321090402ec2e987321090402ea2a3753210904023f0fedcb804023d0fdcb9804023b0edcb980402680feba980402660fdba980402640edba980400c2a4032ea141009808c4372ea601008bc3f72da01008b43b72da01008ac372e5a01008e03eea5a01008d83aea5a01008d036ea5a010088c372dda01007903b29da010078836e9da01007943f61da010078c3ae1da010078436e1da01007dc3b72d601007d4372e5601008883eea5601007c4372dd6010079c3b69d601007943b29d6010078c3729d601007843ee9d601006fc3ae9d601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x404b5fed87390404b3fec87390404b1fdc87390404afedc8739040468edc85390401f5cba65390402f0ed865390402eefc865390402ecec865390402eadc865390402e81e9cb865390401e9ecba439040273cb98439040235ca974390402a8fc754390402a6ec754390402a4dc75439040261edca829040261edba82904023f1b9ecba829040227eca972904027afe75429040235feda819040235feca819040233edca819040233edba8190402311abecba819040235ecb9819040235eda981904022b1a5cba83190401a3cba73190401f1da973190401efca97319040433fe87319040431ed8731904042ffc8731904042dec8731904042bdc87319040429171cb87319040171cba531904026cd8653190401f316dcba821904016bcba72190401b9ea972190401b7da972190401b5ca97219040161cb87219040274fe75219040272fc75219040270ec7521904026edc75219040238f7652190401fce7542190401fac7542190403ecfed32190403eafec32190403e8fdc32190403e6edc32190403e412bcba32190403e2da932190403e0ca932190403befe832190403bcfd832190403baed832190403b8fc832190403b6ec832190403b4dc832190403b2ca732190403b0ba732190403ae3abf8732190403ac3a9e8732190403aa3a7d8732190403a83a5c8732190403a61ec7653219040 0x100eeeea3706c101199d4b706c100cc6e8b206c1017a1ccb206c1017994cb206c1017910cb206c1016fe1cf106c1010e9d4b106c100eacc96ea30c6c100dcea5f0c6c100c86e8b0c6c1010b1d8b0c6c1010c1d4b0c6c1016d20cb0c6c1016c8cb20c68100d9e5d2a06c100d965cea06c100d8e5caa06c1016aa4caa06c1016a1ccaa06c1016998caa06c1016914caa06c1016890caa06c1015b14aa1c681015f94ca606c1015f10ca606c1013b98a61c681013b14a61c681015d95cdcca106c100ee194a0c6c1015c94ad4c9d06c100ed9949cc6c100de9509cc6c1015b14954c9cc6c100f9149d0c681015a0c87202c10158e1cf1c2c100dbdd930c2c100db9d53042c1014f61cf042c100bd65cea02c100bce5c6a02c1014e8c86a02c1014d5cca042c100d89509cc2c100d81505cc2c100e99885cc2c100ea9485cc2c100ce9509c42c1013954c9c42c100cd951cc828100cd151cc428100cc951c8428100bbffb72a24100bbffb6ea24100bcffb6e624100ad7fb6a5e4100acffb2a5e4100ac7b72a5e4100b97b6ea124100b8c8f7b2ea124100af7fb6a0e4100af7fb2a0e4100aefb72a0e4100aeffaea0e4100ae7b6ea0e4100adc8c7b2ea0e4100aefb6e60e4100ae7b2e60e4100ae7b6a60e4100adf72a60e41009dffaa5ce41009d7b6a5ce41009cfb2a5ce41009c772a5ce41) (cond (Nat.blt j 6) 0x101b82a761d68101afadb61d68101af29b61d68101aea5b61d68101ae1196eb21d68101adae721d68101ad2a721d68101acadb21d68101ac29b21d68101aba5b21d68101ab25ae1d68101aa9af25aa1d681012eeea3f92c1012e6ea3b52c1012deea3712c1011fea5f212c101ab6e7195281012c6ea3f8ec101affa1ff8ec101af761ff8ec101aef21ff8ec101ae721ff4ec101adfa1ff0ec101ad761ff0ec101acee1ff0ec10128e63fb4e81011feea3b4ec10128ee63b4ec101aaf21fb4ec1011d76a3b0ec101a9f61fb0ec101a9721fb0ec101a8ee1fb0ec1013a2197b0ec1010e6a5fa0ec1019f761f90ec1019ef21f90ec1011a6ea370ec1011b6e6370ec1010bea5f70ec1012ea19770ec101281d5370ec1010a6a5f60ec1019b721f50ec100ed6e9f20ec10108ea5f20ec1011d9d5320ec1010f6a6310ec100ff6a5f10ec1019861f1d0e81017a152ea4e8100fde5d2a0ec100fd65ea10e8100fcea5f4cac1011fa1974cac101094dfeea30cac100df6e9f0cac100faea5f0cac100ddee1f0cac100ddee9b0cac100dd6e970cac1011c21970cac1010d5d930cac1010d1d530cac1016b192ea4a8100eee5d2a0ac1017ba5aa1ca81017b256a1ca81017a996a1ca81017a252a1ca810179992a1ca810179152a1ca81015a99661ca81015a19261ca81015995261ca8100ff150dccac1 0x137200dca85041d43f721a0107600fdc840495fd5af56f5bb1313ed1777a16aa2b339843b523ba7dc3b05d94a732a04053600edca5043fb69a010feda98043f729a010fdca9804306b3670801220b8633019c1be97cd5ed5943c43f449d1b5ea0d95ddddd5a8199801d4c841226a9dc86a043ee552010965328042590ca01250b00371cd41a64dc3b06a5370ec11790fdc758043ee99201009432406ebb61a813fd161213b406731e2a94c32b046f6e771d681096521807b71cc641edc730904ad49dc25084201016b772bfa2c1016b76ebfa2c10169fb6bf62c10169fb2bf62c10168fb6bf22c101697aebf22c10168eebfb62810169ee7fb6281015feebfb22810168ee7fb2281015eeebf72281015fee7f72281015df6ebb22c1015e7727b22c1015e76e7b22c1015e76a7b22c1015beebb72281015cee7b72281013972eba1ec1014cf6a7a1ec1014c72a7a1ec1014bf2a761ec101ad7b7e1da8101acfafe1da8101ac773a1da8101abf6fa1da8101ab72fa1da8101aaf67a1da8101aa6e7a1da8101a8ae769da8101a96eb61da8101a8ee761da8101a86a761da81019fd29eeb21da81019f6e721da81019eea721da8101bd3b7e1d68101bcb73a1d68101bc36fa1d68101bbb2fa1d68101bb327a1d68101baaa7a1d68101ba31ba1d68101b9aeb61d68101b932761d68101b8ae761d681))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x482b10003b21d414295634733ef060d2e77216810bbec854390771ff8ec176b72333210de819084201ec8721904aa8057736dc85e32b05cec06657a07fb7246ba0a9137b9dc86a04fc818254661f000eca850439c3a52fccac86750a60b04b357b1fd0b694a832a0406f063f4ef0a2060a085af2c03b721c10fed868043842fc03b729c10fec868059bd7843fb2a6011a27f27610a007f3681fc0a9fdc32090406e96385a876976700fecb6056bd6b444e73bd07a0e106e5bd17f07d3e70e50fedb98041c41ac03b6a141019818c96996d01d45d05c04b81cdfa1f99c8dbc5ae5aad090df002e551814ef17b177482e50ca0166e3fb7250e41347204954a81b0403255001204bdfc14852a4cc597c063a62c06f06d3fe5ae16e7e06b34ea30db16804a1a945d8adcea96a04f64ca93a04ae83faa5a0100fea85045b8737225b9d9ab73aa5681343f7152014a254c932a07727a0ec1018c55dc3fd9f05a43f725a015a41647b66a94e00b6432804190188dac02a60cc13f200a981305af98bc65f10e7129dc9e87b043f71920163f64c973a055260ca811b347701ab45918e1ae5c85eb9ef52a1f0b653280594e606c1202d908601649732a059260ca81edc9739054f0ca02d08420142bb4c972a0402bd642981b053e82d9082011400b94208042e508601425310a04add3d405ee6fb5647b547c 0x59f5e445ada4d44bd01e8c5e17a8fe818b95745a21351381644a200dc86405ce0276432b641f899588c0bafec6a06ebf21a81c65e32b0499d7fc077d6ee062cd5b93d003b21cc112157b12e381865208cc18a17f27ac1313fd3b547b0a61600dc864804c98187a7e97220dca948043f6e52010096402044fcefe86409072a7a1ac100182f66e3c3f6e5a0142f13b2a56a0ca8100fe875072a79d6c10952108053f400db95280436e552010fdb95804187322306091994672e427dbfecaa0596a0ca814356d4a5cc68101da1ae5e8018ee6e30a043b0ed5670fa061f818a06270790751ff06081bcd8f4372a5a0172913c06c4be5ae270007531104e062b9ef9ea1de8194c420100653240401d0c0c1000002f0559564c18a600c7434047e80210c4414f1c87ec4b0771ff92c100a9843054a6106815630fc73aa95c43b042e54ca0101ac01878061dd2c10b00372614100dcb9004186d00754310402150c41ec87439050edcf184802615001ca95439059730a6dc85a042f4a1c187d7ab73d06521080509cc4281b6dc85a07b20c4241114a60c6813eb0018614fc4a236407e38fa8fb9dfc3fb6da01b6da95a040060f93e55bdef0186000c9737056e1085cc2c17387702bb079c87e32b0402a60c415a51e7015a88891e9ac82e5502010b9542804ce845aa378a95c32b042e54860100dfc7) (cond (Nat.blt j 10) 0x1060d00064f8192f5e85700b70f4368fe83109040210c8c10ef060c418250e8fe874390406e65cac1bb8a98ac9bd1cd82a0036e59011e17b40ad2a90fecb6807b2e5ce41cb9e87b057c95a1965cca810ae0e701fd46943fb29a017b473b063e4186a06091fa9ee91d48f5dd43fb2e601063c94d94a12c02a084201edc82190541a31a6653a81b04b72f1b57230dca64807b29c86411c0320c941103d86c5929cca8194ba72a04c900423642a81b05981416c003e192a0ca811ab490805a98f806b14a300cb8730418b46f226e1152a0ca810f400ba5420469ddc0ff08d94d00064c7fa1c86415aa234cb7e83b05db552dcca81014856e4ef48c479ddad52e9ce8101ef1cadaa5cbc3d16ed2bc5b81d4186a0f61690f76403f2e8c173e6b00f42726a00638018317eb17000eba85052f52d40372198176f186d83b9a836ffb22817230db8648058894c8ae10a0fc025908201864c32b058f90d85e5580d8007b45b316645aa49ac5a5ba4acd7ed84b363d42b325175243a8238567b01aa09a818b87f35fa426096410805dd05b4ced929c86810bb019f4032e98c100cba650403b2994119076762e209d80263772060f0032a594100cb965069970cac1b65c32b05da9d8aeb721a8166edbfc86a076ffb1a8126e2189806f5064a818e3129179257ac80637b806f0717ac07f07d7ee733088ec183e 0x16661f012b060b0076900cba33059328ca8154ba32a047c01826b6c974a04bac28001f13846601ea00325cca01447943725520101fb888c2801fcca8c99ff83fb25a01078301e8c84197306398187e061993cd9f46fcb28a9cb9c9fc182812c2eb6a35b1529dcae87b043fb192011bf46b1be64ca73a0593254e8146d4771e31e40c5dc7b529c7c5cc6a02c1007907959325ca81634c97e83b0406aa0a94ba3fc1e801e9c8b598c488bd54cdfdc401cc818670a32fc73a2f22fe7ae52829e988b19884847e4bd15f94c84b8187d06195fd8025cc801549732a041c01877062fc4dbb2a4c6410fc139009531105aebb720c6410fe429310a0419a90619402550c41a94c83b04072907a2f37314ff5a34ef4fb5a16732e92f57e9064b5dac7b9ff9d2b1277068060e8182c7eb7fa00b95220402e54c814654019b84354370b973280596e5ce810b973080552e5ce8165b972a051a0194c8201061a849d4ae5c6814a00073101050c9c42c10ef0b97438050a4c9d0428153b741a07fa104241cb7e84b04076a570062cc2e5cc60100a9735050a050fc659832a0596e4ca815f2db9e83b040060fc19660e24e456a0075211054adcc6810fa4200662152e5ca810e0061f8196c0f60ef0b9742804da800608819325fd5735eb1b40b917b0e90f312b43b061f048840608256a10e81954a83b044)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x176c7a87ac00feca505bed6855dc8e8698837b0668878c26b506d1ee17f56372d5351c2c80061994e0f7a6067ef6eba0ec106e33b072061ded728ca810db5218054fd486602c153017a0addb9e87b040532061c1e8019e623c23d23e52e5ac77a53c2280690b6521804187a65ca32a0407a11fa1272720ef0703c20f00ea32b371062a018ee37907b001820067c5dd89c4a983ccda9bd95f83ec407a7600fe3780964218065ae9528106294006990183900a9803045f018f10649c18ed0ba542804c421980b04dcbb2950e410dca4280418bd17300ca54607b2a50e4100ca9570553254e8107601dfc19f3068e85cc18e833d7710ba53280402950c4117d0ee1c18fc0638818be3673617a50ba6e75b7421a80b0402e90881062c826f10b51ab062d80068d419ee16e0638c5e95b0fd82e72fa1d2810ac87421090407777670e8065edee48f0186c33510d8c18ec061c8bd42e837610eb066f03b41a282ff54b731a0418380159c58439c9ac3a148418376eb2fd0018a9308e42d8cc81963060d0032a580177b5cccca066e1ba4db7fa1d0a416704fe7280ba5218046a32978cac1195894f02b5ee037295201333b6c874a0729f8cac106381a54a721a0407fb1ee12e1f3060bc0061fdfe9bf801d508417392b32f32ab060d04e0bddabd6bd4d4f4eb4211ec2539d3d468080f72ba0ec1 0x15b00018ad07b62d26b3f3067069c9fd5fec025948c14ec132c872109050b519defdbeed974cac14ac23a065dc1a818e80018fe26637b77b4355af6f52f94b3001923069b5fc01d98a01a6f7f27f4338334067941870060c0b90fb81a3c2ec0783c18f1181ab97a24ddc818a216cedb8309049198bc299486010da652805ec5200c76550407ff7ef62332f060acfa4b9d8d41972068dc186b069a1fac1ab75a95a52f31a165b832a0466eefec3109052ac6a52876bb21a811a2063b436e992014b717e872c31b040427db8ec3b047881876063a50b36bae1a8101f98c9818223e02be7f000dba6604cff6fb21a81095f8ba1289ec1eb90a8fd0401d9ffb1cc241dbfe86a076bb1da814264a06e001e8418418672b23695818e2301a270658818e806336b066a819b023c2af156dc313c1b900ba64204b8818aa5783b0762062ecce007ed72f56d7b57b3068c3b2be0ec13360a5062e463ae062a003a72ae7b9060bc3b299201dbeca6a052a44c418b600ca73504ea9ea818a464ba32a0421347b37af43345fe407305b43f42018320dba54805ad41e11a40060d0183e7b27b63ae7f02818280eca96804032a5c413a2063cc18a44aa0b143026f00dc83505b9fb720c2416b4074721830b051965530cac15ac549721a0479c192eb6dc95a0407b9061a44a8e8df84de4e95f9cd060cc03fb2141) (cond (Nat.blt j 14) 0x172c08db5d897881dc19818246f40a75540659c2c9a89c981f0cb06f87d000668801d8c84194a632a04cbf69bb0ec1ba7ec3b0769fb0ec1065865369ca8167b0fed9480767ae9a810018f0065fc18e677e3313343d9e82f99c0c9019650659c19f544706498898df2a5b0cac10fedb4804adc258842012aa3bf6ef4795fb5b506d2f7862c31b06d3618a81001979065953e019c18e006abc0320c8c121ddcca8cb42dd9a41ab02819ee5f9064f81960069f463bd3bb3252b2375062c4533c5b17f3fec731905b89407554a732a043694ca01064cc1f99b9bc81a0be06a878007732fd4ff2a46bf06846f5f306501b9bb61c86415ab4fd3360018e8065c418e0062e1dc0c8cc981aa923a069e018302ac2a43643622fe00dc86205284c9018f3067f8373132e002b89060b8182c7ee06e06a9d981988db992a920bf00372a40109094c841a753235ca84d84cfd1fcc8818f172f32c0062f90ac1c1b19801a25063e01862064bccf8fc88f5ec11a979003fb0d41729066d1fb4c3761f8cac1a6d854a053f42e990a010018b9062dc19a07e706748a888fc29d8e49dc03fb718163a069fca88da903fe063c81c83f6a5a0100fda8504a10581f896f0c0614f84f4daec75a04aeedb6952810019aa07f23523a3e57a543f4296ff7e3263854c32b076178cac1649521a04197bb6d854a042d904201 0x136d00b432404be8f4a806aac1aaf063b01aa9066cc18ea065f018b01c600a973304da1fbdfb5fac19374757c680df01d0b9caa8feed36a4e814727b647c241a63065f9524c82812d8f6a4b206c15802928c1aa606aa818e700cba7104197607d2f457e36606380ef01aa3066b418e412a062a9f8bb6e9ce41372735feca73904d841b4b81ea83d14e829c8420107746d46b374068f1ac599ed36a4a81edc3109042eaa4b0c6c1472549210a041973001d448818a206ba01a39066e419a90669d991fb8de593dae03dd1b10b01a6b065901a712fd06b88dc0e2ec3a737f56e94ba52a04888ff41885063ec3ad794dba2a05d91528842817a35ad57d00a532105220dd18b81a9872a0b063e0018a96b35691fe3f5065e11b419676b500cb853041aae063a9bf99e0c2ed35e996f03d18e992dcca810e3db7e83b04caa0428194db72a07b7204241b72c81b040065f0187531aacffc1a3e2f0366065d8ff50fc3d403b720c10e906ae819ab7e036b065e41a2b5ee06cadc9bfb20c6413ef3eb50196e463064f42d192e94e8111bd1f9b6eba1ec11ea5b564ba73a047f0d98594cd07880063a42e53a550aa06c169ff97f9528c8281094320805dc2536e8e810019ab065ddd068858b0196f065c4197306ac03a818f27aa67c33d3606cd00c732005d9ffb1c86414a63ee3ec3362e33a6064c018e2)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4192e42a359c9eb12d01af3064b019e4178063e10d9de8186c16d72a3a80ab6327aa4e4542981b04ed82e950e0127546e4a806798bac36d90a010618419e300db544053885c036d0ca012ee1fa64b973a0478d8c8190c8201b5ca73a05f0db5328041a326ab42b971a059e8006c4e50649c19233ff0999de852a41aa2192c4280c95dbc006994196a06b4e406488ff81ae7064801926066e02fc5b039c0108408133506aa001d50441681af65402a5cdc14ce886069f81a7c0ba540804232006afd2b12e1499bf1f98bf03a404257696e313c6f96255ff265065bd2ddfedfc419b11992e4ca810db9748047fc00668018d2f019b00b732e1643ce37d5b806afc18f8063f9a99a8850a94227666e01396f6620373265065b0df90f3720c8241066fae5f20ec14b264b972a0419ab01f4b806ae419e3063d8fc819ac0b332a5b46a20b04a63ad1602ca3796ea4a80fed96804deda0d812b7a976f1d9ff65fb0ec10f00f36d2b1c066b8006be84f42e018bd06ac01931b4ca72a04196473c6b43e272a831a046ed7ded320ca81b4d972a05f8f65fa0ec1017ddfb5cd418f500606ddc2a4dc8732000643240544ad063acf9c1aae066e018b50ba7318042e9cca010647677f37ef065f51e4193b4a33a0069a019ae3ff42b07806bc063ad329ce811a32ad7ba4a0066886419887700064bc1b720a4 (cond (Nat.blt j 17) 0x106bea506a02c106fa4db9a881af56b8364361064f0933714cd4d8ae5f10ec126e066df6e7a12c1194ae50681101a76001a7723d279069d7fa10c241b5ca43a0772ba12c1014896d81a7332d01006a914ac196946506a806cd3dd5ed5c41831181aa800e432504187600c43210403fb114100ec422040067801bae2c1a7b064b86b81b254fe76046e1a1069fd498df85e84a5d88d8819644604f256c062c81a67069e41ab906ba41bbb33aed85439049069d8da4d80cfc4fe1530c6c1952c31b0614b0c6c1069a6db614a813390b62108058a550681001a7f06e983069dd3f8193c438065801a7306b84699ea18c0cf93a9ee9590c884e0c8cce41baf069bcccbb61d0e410019240a34fc06bf419f0064e81a27436659f81bb97b84ea3f160d0e933c4e806d981a39061c03062d1e9082ff6be7b43e43bd3e306191ad1eb13c82d0c8201067cc1d81dc182b0019be0698c2853e819384345d9f1ed8b33a4e606d913a819003b6e581067b4ec58ecf80f85aec40618418bd3f42283e53b7eb971090594e5c6c10019ba4d9e01bb307d4f6064d10c1ec873364e206d8019ea3ae3bd3be6b80087103047067b58dc1a32061a4eacde12f5fd45f418fd0669419a34eb0a71722f87af061bf72b9d6c11ed4720dc642804eb993294e811ed3ab63e1ef1e83223be953c81b040066d01dd3c01932 0x44a90ca042c1329810a06e7210e810db9328040068dc1af407806ba01aec573066c52b46060bd4fcecc7ec19b54b91f0060b54b47063bc1d9ad50ac197b1f72a22a56ed6bb06bc3fb2106416e606ab422aa57a6b23750b16f026b06cdc2b0ab5f0ab06106206adc007411acc1d81ae606ba95c419af4ab060b54f4ec47e419b34b71ee060ad4ac52a306bb8a85eac18ed070d9ad418e3b5c874a041ab506a9ca954ee5ca817232a32a6001a3206fd819f407306b9d5b81b71066a819b0069881ae506cc41c231f60643ae7664b4772063a87adea1095588edd33a22b85fe06ad463a82b636f3ac5282ad1240db5428042d2d5320ec10b02b306ac4e9cae24c6a02c12ad52b931a040068b41bf106fc07c41b81ae2569066adf3a94af38dfbfb210e4176c37c5f806dac19a47a253c3b100954330418e31f43fe1e4070a81afa06ca8010840411f506acd32891ea0db941806e5320ec1fec8309050860c2c1219830a06e7210a810db9218040063a0ab0e881aad009b0a91bbce84006af41c2b1e406106ad54f0197e48df1289dd819ec7b8360065901bed06ae4d84d90ad3fb208641140310c8c166600c8327059dc3ac020c40c1001c26067ec1ab833b34dddc06ac14dc197973b06ce819731bf47d77152b068ac1aae1b472f3ee06ad0cfc9fd3c436d4c60164fb9aa81a71062c80150c581)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x15fb066cc0715daebb21a814eb627864d32b0418e8001cb264182f2419f53eb06d8019e7066dc031cc88176a066c98d9388406bb4f8819e4071859a01a720edc75807fb72024101563956900dba6505fd97dad9770ec14e306af819ebebfd86a0404419ef066fdea41a3d0c032e0dc11019b0066a88001c3863b4b265a732a041ae10019ed359ec1ba200fedc507fb720e41066dc1a657ef1f806ae0ddc7b8dc7fb6e0e4106afc1a686a667200900fc83507b6ff0ec1edbfc8b05976cca810698c1aac5e9edfb86a0400c1bb0067bc3b6e5a0177a008cc2c01c6006c901b205ab067b419e94e57818675773eb4f10649c8a0186516308f941c79066bcaa04840069b82bc1aff06c8d6a819e84e47418665763ea232067b13c089c1864564781bad06799f915f8fcc5881c69160064982b51881b6d60606c9c1918e0cdc19dbc0a9c36e50a01590a6042812b1fec810906e4f206c1001a690d322d0aa06bf969419e706be819e34bf6018615713e54eb7bf0a843d06ea019e16f9063dcbb9c874a0400699c2a01afc5a306e9819bf22b067941af8067852f56060fd5bcf8d3a5ef55dd137f0689ddecec0ec52b97c84b054a5d06810a44390db953805bc8fa47f4183a138068c018fc6e2066a025d0ca01659743a04025d0c010ba743804ac036e50e01741a80b041b3f009541306e53206c1 0x10feb968043064fc19dbf50870c2c106f9c0074882a505fb061aee7b61681072bc506f8d0e81baf6ae85dc32a06e7b5d68106883b5ff0ec1001b630a42c1cfc067d1fb8994700fedc305fe44072b819f1066ecc563b9dc76a041b3b62c42f1819b4a9dc75a050b01b72002801aea0dfd8706fec1aba5bc06b06ce4032600c16292ac42c06dc17fc007e7e8067b8506fe41a2c069881a035ba62006cdd8a01afc071c81b7d067c13a13a5ee819ae065f83b6a5a010019ba06ae01ca7066e05080573141a33001ba507a068a01e18901c7206df41b332819ec52e2ae368067a9f9019b806ae01ab6201ca5234066c9eb819b66fa07553a501a3617fb71c241fdc7309055c3aff72281068bc006cd48deeb71da81a6dc75a041b29001cc1aad4f65af068a5fa5e069e4de29cf202c137a001ab5071068841bd7ed3e4186706ca81841a2d0edb948058401b25141aaa5ac06898198032a0cc13f9067d41c70edcf83b055c99770ca8106bd0006c067f13d1400a652305addb9dab418616c1a2706df81c63071d08940321c941067d8fd019746687f0072fdec0eb08632063e29974cac1c87d32b043b69920153f64a821a07fb70c241821c30b040069b43ae952016a62b5001a210616af071f8e9d5eceb95d4eb418290609c182306bb019f75f5b9c864a045067e3aff71a81ebfc86a071974cac1) (cond (Nat.blt j 21) 0x72a74cac1001d684a106fd85301ab95e700dc8750418f006ad81c7b073e41a6606991ae9ab16d96c3b1ff4ec1063b9ec75a0400eb201aaf0680720719989d9a59b41ba44e006fa99d4206f067ac1871060accfc5003a81c41c6562606e8d9d01b68069e019c706ab99b0be8fa1db81b7500eb964041bfa072f419f96f1060bc1a732a03b3067d5accbac1977649721a05c9800e706e0718988c1ba0069d4190406aad9a4bdcf959c41a71069b5bbc1ce806b5ebedaf83b041b6d65da32a040074f43901b2e06b070fd1d81beb069c81a74060e8206bf98819882bc2e81b7d47e06666e3784716643796f206d981bbb3732fd07084006006a069cc18ab081b7c56b5774e40ab731001d3b0e2073ac1a6e074e81a30069071851d01be9069c99b0f009532404dd446bf33506ff835a10656e356d429731a041bb7001d38073c51c41be647d067dc34ad06ee00074dc1cf00be2d1c01be547c060d19a11ac18ba073a4e3c197207a20306fed2b0706ee418bf21d0e4157d012c01b3e7227640095421061cb0c2c127456c2be06f9c1c29419720a0400738c031cc0c139294c06ec81bee874c30b04865d0281001d2d073981af60b463e069f9b072fc1ce3fedc53906e5b716c146406ee51c0031d0c41fedc43907fb71ce41312900254848162056106f941870062b12f003f21d41455bea7710a81 0x7b67ddac1065dd324ebc1b75952dc1b041d63068b0f062a8e01c1390728818ad074cc1bbb06fc12f5ecc19b706ddc1b751003fae14146b66618e06dc83881a2a20bfc91335fa06bd01b62065d96cc18aafdc3109040644d93074c01bb84ba7b0070e41f01da7076071fc18aa581aee0feb94807b7fae68106bc03b655201241b6d95dc83a058a81a24fc8721904be018a195a732a057c3fb70c6415aa06cc5cb50e0e8e9cb706c1832c10b07fb70424100e12b074941bad4af7a5075f01ad3bc1c74061fc1be4dc87219059981ae006280483fb72064106cbe9cb206c195ba72a043e419f37b9edcf87b065771ce81007124075d52a0193fae54a41b95ed3b0403fb6d41066bc03b6e481b95d32b0400fe06ab82941c7d07b6d415aa01c3106edd6996c98d03982cddb018e006ecc3b721a017670bd068e418650618c2e50420194a621a041b730e15ab6e773b066a40075cc1d2c0fa41706af81dc1c354ac070852e01ca706de01ae45f2068d83101bf5062f13a01c370818a66e2070066a02cc67a07a256406df07774213bc1cc00f9075c81d2b06d9cf581ae35f1068d52ac1c204b7dc87439041bf34e6070d403721cc1062e418bd06dd41ca4074801aa306aec1d01c3253836b4275634ec06a561070badb295281232174cac1b6c854a061534cac106ccaed85a041a0bc3aff72a81))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x15f462a7f65f3068a819f60fe06db8006ef41e81cb617760025949812ee781cbf063a81c791802ea0cc1066c41dbe061ec18a10965208058ac01d48041081bed06cbdfc45a819f106dac0075172071d419ae076ec187e62906eb018ea770144b9fc02e4017106eacb075f038c1c74072e81d69083076d41ab3065fdff489c19818bd062a52bc3f11f84ac007317006fa81b2c573627061f019be066e01bae16b001c6207216f06ea49141d7a0e1069857d17dc1c720639c4095c989819fb061ec3e819b7070818bd1ccc129380071845b81ba8075e43801a605f35f60709c1d66075801caf06f983fd3a9a915bc3b41930064f818a463012a69dcae7b61a81005b018e4070941c6f5e7066a9e061e0182e0c3e00070f85ac1d760bd068f57c17cc1c24071b81d63073e81b7726b0708018e346f0819f7061dc3d81ab9066cd7858ad2a44951d8006d16a06ffd5998851dd5b42e990201074ec3e99ec3a3fb69ce41061f84884904001c3a16706a068e57b17bc1cb0062dc1d70062ec1c20071a81da9060b41a296c19e56589dc06e941b69872dc1b05916167c06c883ddfc99e81bfba65dc3b051a43b698a010fe0e9cf706c15be061bd1b17e80068d01c65074e91a98a9cc68147f06abd6dc006e905808074e81be206fdc1c63072a72e54864100965220654aa06c106bcc19e50618c032a04c1 0x1765076d41cbe071d0606edd588315bdc19356f16eb06ab4197d66006f663068b58b84060e420668c1b801ba072b42f43060c8cc9d901c73141bb66f606ab18fd9881db45616f0065f01934074cc400b9544041cbc074881c2b6b30689419ad064ac18e57589d85c00bb072ac6e1d881c710c1bb46f406aa98f59801db20eb9548054f9bb4197906b7bb07480192b37e0ae0a96b1001bfa072a46d82e5d801dae071fc1ab463f071bdc4c192c065f86846b02b81bbc6397326f26f407b4bb0dca6380403729901070a14b818a8070f4a0096534058ec258c820163706bc818a8061981920069fbb73e16c194ba53a0593714e81a71c80b05ac98f43b590a01664642a71b04006fbc2b86ac192106ec41cf4063fc2901c01cae0768d94f206c1144661062d92d53a18801af2731c80b04290371cca01012c188decc01a6069c818386aa0a165dc73a041c2c001c771a40a706fa0a0653cbf01ced063e01c3d0729c1cfb06fd81b3a6e0069d819f007b065a82b98a418f6062c0196662c5a063b5f2065e018240608ad3218a81075d41bfb09694637a00688196676e00fecb407fb4c424106c862d31b05302e7b21a81163069070c82b772994e41001f81ce4063bc1c7e06ed41da61436320689c18a7165067a7f71cc64106ed8480006ef59c41ba306fc41cee06cd57c43b72a60106ec81a6a) (cond (Nat.blt j 25) 0x41d32064ed126f5ed66c6c1cfc066c45064b46bd7a9dc74a058074840060ed7897c41cfa001b81e3a06912b228065078cc5e8197e5b50798c1e615e6441a246c1841e655ec6040fa41d0b0c6c1b9dc74a040128066078dc1881ac8941e605e3078f8e065ed6c81a2161e079897a5506bdc1aa14b3074a81e2e060947073d81ca75ed181d720d6c17a81827fc83109046a1b900069223065e56c01b71069ac1a656e31a76af073e90a5cc2814b5064f2a4f706c10f600192c4af069880061701947fc02594cc1b95dc3b041e385bfa95dc3b057bc68019286bc069900078901e26180320c4c1064997897b41ceb5bc01f0fc681e2b1f9581e345b7078c802590cc1065b969419f42d1078d56f08c874219041d3a078885a46cc3a4031cc4c1062e818b406489aa41d635e95b80739c18f8871c30b0401d04041429710a043e01ceaa94c31b0405c7c4196757e067b41dfc163073b0025d08811340739dac05d19f038a1d30c6c1062cc7e45bc1ce0003c401d084c114025d090100c073d83b8b447ac1abd077d019615780542108057998d434b8097210804193d0e6060bc1da3069f4ad1f9dfad3e45b41aab6a90091e838186e06ae98cc2e0ebdaa02e85b1fa801c79c193f00a071ec0281bab00a1e200906eac0201bac00706eb40181c3e005071e80101ca9003075a00081d69006ec1cae 0x4032604c1066ed7c9f941d28065848ec18735635f50e0009902a428c1cb207f0a51670a1079bc1e6d1b60c6e9c9819f01b806c99a957b9ac18a19801ae675bdc50eb9528058ac0074d45941d6d07f0a826206cd1b9c19b85ef0786d7c94818994c01abe4f00759d60618865fc101d33073918a818c1daf0dc8879818645ed063e81bb0060357c53d8f0095313041d68061184d80075ac1e6906aa1d5ee5ef001d320a523f06cc5b9035f90754d8079a019b55ec1b2a54c6410635ed1e26dbf80074c05801d6807a071fc28c8f41cd106cbc19b35ea6e2597b58854ac1ab94eb075893ec1e681af7af6f00799019ff06ba418f766b1b6074e881e124a075910cb042c10074323041b331302818e92c6d80075941e81d2d13d077071f02808e819b05e7079946b01c01b2c6bf4d7a97f8e060e8d060e14a01ab64e8074fc1ea30a8310804196500c3103041d3512d0639897aa6eb1b3078fc19fa063cbfb5cc2416651b0fedc419046ea15370ec1a9dc43a041d7f075a5797f10c424100d743407b5ff12c1001d88c01c019a65bd5ea623214906841d657e00084313054880074841ac1b206b3078dc1e795418f25f66e1073fd7a145e7074d49fc0074804c01a81c7b22d07306bfdac865bd5f1078e05fc1e360668d6ebfb70ca411e80fe5d3063c018ea064e1afc1d795ff5e6109f40310c4c1)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1066d59ef21f4c6c16f3133061e801b4077c01dbc07691b68ac43bc3c03d8a7366f9060cc1eba06bf58fd983720c424106fb001d4c04163f6731e206cd418b9077e81de4660fed430904283f50c424107b9018e3060ec18e9c87ed4b0721ff52c163677376d075f3b1ff52c122057d1bf0b953080400e40ea4954542a80ee06de81b7806dd1cac1826060b8182a072f81e687ac0edca68043b725a01079e81d6d6ee00b65320402d94d017a67f406e8802e54d816e320037204c1fed81090419e33310b63208042e4c8201b4ca93a06d3298e81065c41b3506aac8840073981ce0203885fc9f02f58161065e01972074fed3254e817ef37e1ff6e9edaf75b05bad93694e810ed0050b7770004070ec00c1c700020739c00ba072f85dc9d019ea621441cae7f423f16cfedc849041d7c075901d36073d4f06094196f398dc0254844127c37929ae9fd01cee063999b8cb8906cf819247b216d0ed5428055371ce81075dc196e074d6a721d281a94c81b041b6a009541104371d0e01076edd07202c1005b42c09a82067817dc70729098018787ea074ec562e5f5075cc5888d43075bc44fb5f906ec838859438c016c0af269066fd7d860728c8fc18777e9074e8462d5f4073ac5848d01ea40e42ad0097322053dd3f41d6d076d41d3fa93c81b053e81baf0bf1620e0002b09981cb00a80c1ca013e 0x10071360edb548040201da5007077e00181e3f00507bac0101eec0040a20700050a106e00507d061d40104d0187800312d061bc009dcc01f213112a07812e2ef07be01bb509acc19736792a8062dc1b7d005074c04d01df912f1f10772ee181d32074f04b4b1331f806ac1bf09c87dc1de906ce81ab407bdd6f079419746ea067e81e3b077adacd67c316f062e818b6ba5ed3b05bbdcb9852565ad5a076f87f542636e05c02ec074b84c81df712d07512f1ef07613112b241b385ba1e3065c9ba019f8077a541f606ab9be89c01ab26c19ee067b019e6076f4ddd338f6bf4099512625241fc640201be900707bf1aa001c49002994cc100506eec0104a03a400c1efe00207bfc0076d9c76808012112706c1e512506b2e2128123074901ded72a67206191a987b01aa806cb96c01aa46701b96f0671065a0999af819ee076fd2290076cc900da95505ad071624294b4c6c106780daedb294a81b6c852a0614b4c6c1236baed85a048c93d07b0900aec1cfd121077983f06f81dae065064073fc4803e94760723060f41b2766b67f5a91b206585adc19e71e5069f5ba48fcb241dacda9543905ab41db7dc85439041ee2667668281a7f0629418a16bbbaec85a06e7b2168152a831a053b88b03b294a011e5dca54390401b6076f81da675c07484acc3c8c7386fb060d41ebc06bfd9859884663677) (cond (Nat.blt j 29) 0x1069f41a7b56f7bf00b652205efed32a4a8100b9526042e484201647b819351a4aa0c6815eefd83109041829009b41b83d46a46943cc6b06c01e5cb8191b06f901a87064c9bd01c301003b60d410709c1d7f070e599c1977c97ed3b055997a81826002842881d06a03c89a8d9c1c1806165cac1fa407db0196fa95d83b041d7c061a1ec41de856d72a4e81475541bfd0e546b06a9c02673641a506b06f55ca01fa106fc8d10196c7af070c03061a83fad5201001f03bc994198d881ac5f81bf02c0360c8c1601de3481bbb549720a051c003b70d0100dc323041aba610b5eda3a040368c8c1242e8c820172c320a051801f38b93c72b04023b07c885cc5e819418438cce01be63c1dba00985420519c845bedb858841b7306bbd520c4281146dea4b4c6c1008dc1b81845d42fccd053866f807dc41f39b5ed83a04193b060d5dfad72a4a81069d2a4b606c10b101823306a17655416b0bb0bc17133070a00b53240402d508416f207dacacad76a4e8106cec1ab37e9067ec19fd6b706facdb4c932a04d77706fe019fe3b2769ce81001905b08b521700b7385942d5616b32a6aec95d32b05bb419ad0087213041b7c0b5210806d714ca8107d8e552a0ac1a95d32b04032550812a70edc548041b3006aa1ef819f06ac06f82d725ca81c97d83b05dac1bec067cbb6be1ec1c5da73a040188801a71 0x400c22b87b10032c2f11c000c60031ef073d80081cf3002141af20039460b813b4cb43f4b51320719c0077f09142dcac4eb93484e8a11fc1ae5526042817fb12d7c1f400c2d0663b00306213a003078b00081eb20044438c18c00d0066bc00cc3600021eb32900e902a0d0b00ac1302a706ec81a72081a700a506ac1fcdfc803a3686f82c4a98798790306ec4d3d0b98a5cc6817ed1003a10bf06ebc1c6d069cc18a50a3078a19769ce81006e82f42a429cdfc2ec1bad6a3071fdfc5fd41ce76260628c2847cd9369ce810050aa061fc0101db20040b91b6a65d83b040081f7e006f81dba3781b33c1de61bb0a627b14bf1e981ba606bf86652a81b05ee18a60c68100b652405080007c0b21b637407e2771037707e606a801ae007ef41cbafed83190509c1da97e9072fc01b307dfdef5ef81c62070c01d66001d41f81e81e481b707f0fd0a12743711b00a006fac1bb106cc41ae3)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 7 8 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 11 12 13 <;> cases h 7 8 10 <;> decide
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
