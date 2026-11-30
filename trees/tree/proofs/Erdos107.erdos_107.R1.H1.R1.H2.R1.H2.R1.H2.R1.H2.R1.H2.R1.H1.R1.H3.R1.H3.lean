import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,true)],[(583,false)],[(839,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40138064321804013605432180401360ba950804007109874080401320ba930804012e0b3210804012c093210804012a06321080401280532108040126043210804006c00edcb004006a00dcba604006800dcb9204012000dba940400fe00dba900400fc00cba900400fa00ba9640400f800ba9620404802e5d8010028c03e1d881002840361d801001fc0321d881001f402e1d881001ec400a876404007900000af0402a1d881001d840098764040074000001f040261d88100800dcb520400e000ba9540400be00ba952040000007f040372d081001a0021d9181002e002d950c1002d802d95041002d002995141002c802595141002c0025950c1002b802595041002b001d9504100800c743304018021d0d41004008743304000000cf0401d50dc10028401950d41001fc01950cc1001d00361c8c1001c80321c941001c00321c8c1001b80321c84100214006b000000f04021d8901001a0021d884100198021d48410019c190021d08410019401d509c1001a4019509410019c019508c101c00873210407401d0c84100184019505c101f006541504074019504c1012008721504040021c84c1011007421304048030c8401010005321404038010c848100c004321004010021c814100000027c1008720304000000bf0401d080c10000001bc10032102040000005f04000013c1 (cond (Nat.blt j 2) 0x1006943b69da010068c3729da010068436e9da01006909a02ea5da01007d43fa1da01007cc3f61da01007c43b61da01007bc3b21da01007b43721da01007ac3ee1da01007a43ae1da010079c36e1da01007945b83aa1da010078c5b036a1da01007845a832a1da01006fc5a02ea1da01006f45ac3661da01006ec5a43261da01006e459c2e61da01006dc5942a61da01005b03f72d601005a83b72d601005a0372e5601008803eea5601007f83aea5601007f036ea560100580372d9601007e02ea59601006944cc261d9601004e83f72d201004e03b72d201004d8372e5201007b83aea5201007b02ea5920100317d00316700217f00213d005d448c261d9201004a8372d5201007882ea55201004983f72ce01004903b72ce0100488372e4e01006e83eea4e01006e03aea4e01006d836ea4e010058c3c4261d8e01003e0372d4e01006c02ea54e010038c2a194e010039826194e01003c0372d0e01006a02ea50e010038026190e01006902ea54a01006882ea50a01004bc2f4261d8601005f82ea54601002e4261d4601002d026194601005e02ea50601002cc261d0601002b826190601005c82ea4c601002942a18c601002a02618c601005a82e4c8601005a02a0c86010059829cc8601005902d8c860100588258c8601005802d4c8601004f8254c8601004f02d0c8601004e8250c8601 0x400ffcba641904037fca6541904037dc86541904037b1a5e7654190403791a3d7654190403771a1c76541904037517fb7654190402f1c87431904037117b765431904013f0edcba8219040163fb98219040161cb98219040161da9821904013fca9821904033cfe8721904033aed87219040338fc87219040336ec87219040334dc872190403320b7cb872190400b7cba6219040171c764219040121feda809040121edca809040121fdba8090400ffedba8090400fd0abcba8309040121cb9830904032913376543090400f70a5cba82090400fbcb982090402fafe872090402f8fd872090402f6ed872090402f4fc872090402f2ec872090402f0dc872090402ee073cb87209040073cba620904012dc76420904026f87432090400bf06dcba810904006bcba4109040125c7641090402e90f37654109040265c74310904026387431090402baf8721090402b8e8721090402b6d8721090402b4c8721090400e5765210904026dc8421090402b1c7421090402af87421090400ed76421090401f60fedcb80401f40fdcb980401f20edcb980402aa0feba980402a80fdba980402a60edba980400c1d4032ea14100a887a0372ea601007983f72da01007903b72da0100788372e5a01009e83eea5a01009e03aea5a01009d836ea5a01006e8372dda01006a43fa9da010069c3f69da01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012cf29950e41012c6a5950e41012bf21950e41012b4adf9d950e41012acad75d950e41012a4acf1d950e41009cffb6a0a41009cfb72a0a41009cfb6ea0a41009c47ffb2ea0a41008dfb6a5ca41011d3fb61ca41011cbfb21ca41011c3f721ca41011bbb721ca4100326d00a98530402a92631f1cba85290402a9fe87529040423fed8429040421fdc84290403ffedc84290400c98402a610c100fec8dc7972ea10a41010fffb1d0a41010f7b71d0a41010ec7e76a5d0a41010e47df2a5d0a41010dffa1d0a41010d7b61d0a41010cff21d0a41010c7b21d0a41010bf721d0a41010b46bf2e1d0a41006bf2e990a41006af2e190a41010b7b1950a41010af71950a41010a72d950a410109f61950a410109721950a410108c8b7dd950a41010848af1d950a41005efb2e0ca41007b45ef2ea0ca41007c72e60ca41007c72a60ca41005d72e9cca41006b7aa5cca41006af6a5cca41006a72a5cca41005af2e1cca41005af2e98ca410088b61d4ca41007cf9d94ca41007c71d94ca410058f2e90ca4100d87b5d0ca4100cffb1d0ca4100cf771d0ca4100cefa9d0ca4100ce769d0ca4100cdf29d0ca4100cd45bea5d0ca4100ccfe1d0ca4100cc7a1d0ca4100cbf61d0ca4100cb721d0ca410079f9d90ca41007975d90ca410078f1d90ca4100e9c6c5d950ca41005cfb72a0641005cfb6ea0641 0x100dfea5f20ac100d8ee9320ac1016f69d320ac100fe9d5320ac100cf6e8f20ac1014edd0f20ac100ce6e930cac1016ce1d30cac1016dd952dcac1016bcdb65d2a0ac1016cd952a0ac100da65cea0ac1014b5d0ea0ac1016b595260ac1016aced5951ccac1016821cb706c100c96e8b206c100c8ee8b1c6c1015ea1cb1c6c100bfee9f086c100cdea5f086c1015ea1f0c868100dc660ad06c1015e5952a06c100cbe5caa06c1015c9968c8681015c1964c8681015c5952086c1013b5d0e086c1015a9d60c8681015a1960c868101599d20c868101591920c868101594dbd951c86c100db594dc86c100ded90dc86c1014f0da595cc8681014e8dd951cc8681014e14d509cc8681014d94e5518c868100d85d97082c1014b21cb082c1012c5d0f042c100ba65caa02c1014a5d0a0c2c1012add0e082c101489c86082c10129dd0e042c10149ccc5951c82c100cbd94dc82c100cf590dc82c100cad945c82c100ce5905c82c100da58c5c82c1011e50c5c82c100ccd90dc42c100c85945c42c100bfd95c84281011c50dc8428100afffb72a24100afffb6ea24100a97b72a5e41013afb6195241013a7b21952410139cbc7f1d9524100ac7fb6a0e4100ac7b72a0e4100ac7b6ea0e4100abc8f7b2ea0e41009d7b2a5ce41010e7721d0e41008df2e990e4100bc3a1d50e4100bbb21d50e41) (cond (Nat.blt j 6) 0x76fa1da8101aa72fa1da8101a9f6ba1da8101a972ba1da8101a8f67a1da8101a8727a1da81019fea7a1da81019f763a1da81019ef2b61da81019e6eb61da81019df2761da81019d6e761da81019cea761da81019c5186eb21da81019bee721da81019b6a721da81010eeeb21d68101aee597712c101ae6197712c101ade597612c101ad52fdd97612c101aced975d2c101ac69975d2c101abd9771d28101ab59769d281010a6e97212c10138a9d7212c101a9ed97212c101a96997212c101a8e597212c101a852add97212c100ff6e9b1d2c1019f6d971d2c1019ee5971d2c1019e61971d2c1019dd9729d281019d19d596ea5281019cd96e9d281019c596e5d281019bd96e1d2810089d2990965d6a12c1008959ae596a12c1019a65969d2c1015fa5aa1d281015f256a1d281015e998d96a1d281015d656a19281015ed8fd9661d281010b6ea3b4ec10109f6a3b0ec1010a6ea370ec100fbea5f70ec100ecee9f20ec1016c69d320ec1018c595320ec1016b61d31cec1018b59531cec1018ad952e0ec1018a5952a0ec10189d9529cec1014f25aa1ce81014ea56a1ce81014e252a1ce81014d992a1ce81014d152a1ce81017ed95260ec1017e59525cec1014cd5261ce81017d59521cec1017ab21fb4ac100f8f663b0ac10179b61fb0ac100e96a5f60ac1017ad9535cac100d9ee9f20ac1 0x12a31a313f3ed0fdc968047a3727a1ec16a742d014b803b729410fdca98043fb6a6015bb5610f70fd36500fdc8205000fec860453b532b1616a1730edc432904482a57712c10fed868041952e1ebc053b0f763b0fe8658049d8472d4261a6c87320904150c82016cca9301d954dc3cdce56c45b440086422058f027cec114d426c2b27807a84bd4d000cf002a194010fba658056b14c83b8cd83f721a014a9ae1d2811660fdc848057bc03219041157095421807a19082414ee93a642a059dc073062a2665f80086524054a4395cad68c019508413a2edc6429043f71da010fdc65807b71c8641edc720904617123ba95c73b042550c6011ca8401d291180da2e3f71e817722351351333371c812127b1ef5ed6253abedc7329048da1931cec1175096431804254c420127b014e11f90e8d89db48c04c04b8255042010954208042590820127336d5fd0fb865804d88053ddcafe8b04053becafd8b04053bebafd8b040535edafc8b040537ebafc8b040535bafed8a040533bafec8a04052beafdc8a04052fbafdc8a04052ddbaec8b040531db9ec8b040529baedc8a0404b5cbaf87b0404b3cbae87b0404ebda9e87b0404e9ca9e87b0404e7ca9d87b0406bbedf876a0406b9ecf876a0406b7dbf876a0406b5caf876a0406b3e9f876a0406b1c9f876a0406afa9f876a0406addce876a0406ab))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1085901b03907b08c8ad1ca8042553f4fd22324bf59a541fb3634c062c6385b25e063a6a05b05ee07c0720603ea3f60631a01ba00fdca40418ceecdf4dcc191bd7b720ca41741a8032a548167b0fea958043f7256011bb729ce416f20dc892a07f2d721d281661060411487cdbdd34712f9515e5ca55597018c9991ee92c8eb09888f847306fa4fa1cc824163f5771462f320928b018c1988b7b84b03aa23cb54c83b05cb5bdd063d6d5d6d329ce81b4c963a07aa590e412f42eeea7320907aa58ca410b96418042d504201416320a04062666c6f427e47ab5ca74a047b402d50d010b54308042d50c6016303db987891802e590e01dc9e76b04b99599bd90d884281b3c962a07aa58864100490c0a41ac1f24666ea017bc0372a14106700fdc84041d438419019d6ed7fc1ad2f4f94fedfa46ec1e405f65ae57057e5f83a83b413e17800b965605406233b00a98330521b20b96518042e594e012bceda732904a0fda9580440fadcae87b041e59729ce810040b95418042e550e012af46d5336eb006ba552a0ec143f6b9016f003b6a141da9e76b044a909bb61cca416abb5c873a0405f30c6b47c42e5acd0e403741283a02fe12c1d7c83f6a5a0116536b0b7202e994e01659721a0594e5cac15266bc015f54d495790fdca6804900ca9710460a536d37912112513f0ba6518057a83faa5a01 0x58ecf45a941a01a4c22b06767f12912d0a76ad47f2292cab4a8c9a57ed70fec968046e83fb29a01dbfecaa049903f6e5a010ba6508044943fc8659320a05966086810745dee9e89db5dc93a0724fa0ac1018c451d9ede7c3fb2e60122071ba039839cd222db9e87b043fb2a601447a1420043d3ff1e31a97736e34bf2b326b7a532f018b1980443860ca03fb2d6011e1cb9e87b05b809a8000feca4047886a01d59c99b03729960100dca9404372a5a0127326b060b82ec2f036e5960100b965204194dd4787f29cca41dbfec9a04aad969cc6810fdb658046cc3fb6d601116a1581cc6082c133f054310804033765a821a0594ea0ac177f767fe8210906d7728e81ca3e82b04067d62163f00fec840403b21cc16653ff3e15710ad0a873906600cb8330484fc2a827877a76400b96540429da9cd8c69cbc43fb2d201b4c973a041b0384029cc94141c86a02c11ab339382aa55320ec1019cdad0fdc02a608c10a44f65fe17c7622ec00a75450488c1bee729d68100cb65604037195010dc653805f801b01b828c5ec37150e0173295ca74a043fb2ce01653982b043fb2560167817e0dc9658042c482f954c972a054f25ca81b3c972a042d5086010fec53805ceb17a1d2815b50018323280b6421804186592a0ac1018bd6d58fd6dc600feca60403faa14112300fdca204fb0ef8e80689be05) (cond (Nat.blt j 10) 0x11af01ac9688bc8bc05cc032e99412711d2f40063c9ef9ee0183627400cb965052ecc7f95a32ef2ed170143fb21201347b94b0ae06f5dd86a95c19e321908641b8fec7a0418201aa1a5015fcbac5b1ecc03b21dc146463256c00dc86406eb721a810648cab8371946016a11b80db6518053f36ffb1a81016d91e0ccb2a550e41063dc3fb21a0117eec8732904de404ae40b90ae13995c018286a81b47ea1e006e32832a4ec46652a6e468ee12d89f858406b90bd6716bb07e07f6e34b50655819c1889ec9844941981f5abdad44fc58d031fa44bc18bf565457ed6cd1fc1d082e32b927f061e8fd4ecc1b580f9076a95c84b054c2d77252810737a1ec9432905965cc681519430a042d9442010018f07e2062e04a1ab9ad01dc1e1e6c8e9c884804842b08f0fd88a1d0dca958042e54c2010a922210ad25721ce810610683a906b06c01aa9ac01cc1d1a5c8d836fe0fc2383b864883b29cca417cbbc04a06ae07107223200986500518cbe5f4fb1e33a92c4c89bc07f267c7caa006e9062bcd84d8ccf41e198555daac1b81bd223106d582b5acd294626b1c36e5d20100b973405e8c36f70f50f62311ff4b6ffaa6811f8060607c819018406a563d4536a706a06b388b41a5a844ac4bc2a5abd2843fb2da0126622a2a426a6031bc105268784ac4947c0907c7df89ea8194a2c06a36e333d072 0x46924ee98a81eca62190407230a56f51610a47ad06e467061061b57ccd8c3bc032e99c133e065816a0192c52e306cc2550c20122900954340452607e81f709b999a0894187476a1f90621fe6fa0635a266c1fc001f8196b4610964218047e9fe96815f15c9fd036e1960143d7c8adbdd29418088c05ec33c00edc80041c9a8d8fd6f4197647b4a332122c22d7f7229ed8642904543a00dc866046d049c36d94e0107156e6f207401ba548c1e44d41e1e841890ed50618579ccdc38cccc18bb77d7790a177723767f07763b065c8dd48a4b190e5fcc5cfb2190a41b9dc86a041b880ba6438042bfb2990a41014b02610c6011fe0b943180485e6b9dc84a0480fdb958042a40767060ddafc1bc4ac1b98431064ad5cc5d1ddc02590c010098430072e50ca415e042cec84329072a79dac10bf1630a346eb5dc84a043f6e52010b96318042eb6e79dac10019215695f55bf4bd33d064dc183d060a5a95084709e8dd94dbc88c18c0064815a05cc025504817eb3633d5d40321ccc122072a1eb1b7dbfec8a06eb71da816b8016e4183767f3fb063ed58ccdc2a418234a906385c849f4a8448828819c372a5201a64c83b045a45b0cf42e990601b9c875a047a4495dac4be52e98e81eca6329040726760009651205ef44f5ee4607a00eca8504306499ff8d88227427617507732e478013fd32f13ab)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x418a80777767b6eba1ec1dbae84b04ec82e90c601060a4036d948134a0fed6580690f20ac1ecaf87b075bb2928101fd4182566f7bf2ff667066ec0372d80136ab6d974a07b65cca41246851b2db29d28122316512a4f20ac143206298c65c828103b7208241edc821905466082811300f901fe8196b63c6ec56e1664e613e0f60f80054102043d8f2c025d0481061e007e7065a019eb064c5fb5fcc19ad06073f5003190c41009643105723606085fd4ccd90e60ac10fed968045c9b9cfed5a559c4fffb0842410fedb68044d51af6d90ca415f8ca9432905925cc681061b82d904201009741005d06082c101f889f803b61cc17e57ff3a395d874a0497e80fed958044c8de4bad4f49a83658c6010ca01ef49e5cb58acdfdf94ddc9a00190c8c11834e0061b81dbb618ca412007ba2767be2dae1af003fb2141b5d874a049f04ac0ca963290658ea0ac10bd5310018f67b27b815c90bd14f94e89e03fb6e60112676d7619281c86432904077e72c72016c0b00af7b8079472065b16d071b152c26253a5746ae66c560fe8732904032e1cc12ec2f236c4a83aa3601e70ba540805ecd1acec6db21d2810818ee7aa2ec0661654b0121006e8ea48c48dd2c407e36fa0aa1660a907346c065996b9ec819818725f8008754504d9c3cc52e72eba6c874a043ac2c131b41b706e188b9fb11a1ba0187a 0x4394988183da9ec76a041a24fec72190404ec5019bc43006d06280187a336061f83adfa82e8eb0ed8c0bc3a62ea590c6410064325072d90c6415370e46ad76592811e96f476833a37a1b85205fc00db644050ee5ca813b6063a85f09f89a818e253b972a0419697e11f70db421806d329ca8100187032c0b03ac00da952042c4dec97bf0d96438050a08a5bf0180ec08a036d90e0100b6424045d1ee0dc1ba0193c0b62108043fb6ce01b3d962a0658aa06c1017fdb8418673237b70f51bc260005431405b069882a873b23687aa7183a8ed7210905016d643d72b05cc89b8037191811e70dc4318050f29ca810018602fc0a43720a006688183e06190800643120558c2b01a3573973b074061cc36e5920100b964404de43b250ea0ac1b5da94a046b9cb45f54ac2e5c8601017c5ea41f4cec18392f50e738e94f677065ec1837062eda8c2a83718c6010776a46aa7fa7f83780f206a0d64318042d90c60121d98183e28e801a2c06c730fec82090529cf68e8dbb6c974a05ced97209049d48f49b6db72528117e138943c82b04a0094312059062f80065c4f94dc402e59401136060d16a88e12816017959fdfbd9e4182d2e90bbed8432904de03fb5da01669060bc18ad77b060ccdd41842063156a40060c819e8007320304ddcd4b7519320a044b805bf7ff4791ae0b57e1fe8432904182a) (cond (Nat.blt j 14) 0x10e83f047a1730019bb060ec48c2890e4c0b65308040150c081539210a05780a180063bd4ec18373e94a9067b41a3200b954604af4af89f002d508810790668d6f4183100b942604fa09d3b7204241066cc2e4842010792fb26e43246c0feda6804bacebc8b6cf6a4a81a92c81b0404418e64a073806aa15e832b727400b5412055bd4c558c066806a98c3c18e4062f0de11f81a370b14260f21ea5f2067a82c9be9cb8187e72a061d9c9819fe062e818e0064b0182c2d5b9fe1db9dc83a54b94c015084201234082dcefd1a41bc18e11b40e32f52e54f5227003c88b50a2d765d281d97e82b054e5c86812f10053102046f00b64d82b06d9320ac10eb062e42bd184056e72c227073019a58f44062e51cc6fc18e5009864005ca819f2062b8395eb1d9990e082c1069dd4fd584a9c8901c00728062b8da9ff81a0a0ee3be3eadcea95a05f23a0ef3b921656d069d5cfd40db543804a936faa568106209fbcfb46cdde4ad44016a01a7e5b2008710105eec19792a506106201fd88b08f95329ca8100206298d88398f8980e83b206065746073853801f063d50ec02594c81065b8025940810628ccfc19e50628418a70f47f36f143d1c18fd0096434049f0f898b18a0d983c07d4ef04b1d812d1e901a6c5ae5600b95a81230b5310804258c4201125b5d863a0618f086c10018676f553d73923b 0x11818246b03f65a217a6b86f647247446227f23a0a827433c0db52180552e5ce81065b036d50601b5ca72a057a8ac80066b4e064d56067cc19af1f75ef06ba5cc6592a0ec1064b0fa1bc91a02f85b819ee067d05f4187c17a0fedb48049f91941a6f069a4bf401d904411018ec063a91b0bb45c88c8bd9bb9fe0cd10d8bded3658e81732a80b045c97c0bf0bec000874150419ee067fb21d04241874c21b0418685a8edc2109056fc0370c9412f5b54dc3b0404b46ac063e019203bc6e62419e806688026144810097512041a60063f01922061b88b12d1490c8dfd1c918f98f13997c16d96d16c84d89aadb61d6816bf22312e519420a05460c82810668ea530cac1edc32090406a4063e0ed01a3a063d818fc065a0197a061a1dc9d881ac19202264ba62e766060a1da81a26062e83b9cd81a1b06b81ea9eb84955a9237b60842410618c412f26a465068d6d725d2812ec3383201f82620e6065b8a539421a0451fb0600ee060c43f839819a30018fc4b6069bdd8818ae0ef76073e165061903c0fe36d7a12c14a10a700db6500418f81eb782fc3e83c9965086810d6421807b27e1ec12f9d6ec94a048e82faa5320ac10659406783c1ab477e53e068b818ea7a2063b0ea1f063d07e988819fa0e272a4ae73e062b8183c73a3ee067c9d9818f0064f019e227c32527843c47630bd8ee88e02)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4c1c1b3577b777fec642905e067bb6fb19681fec720907fb1c4241653c71b047b003ef1c18bd0699c072006cc1de01abd06600db65404d9891e44b56f96818e32323fc6d3190df6fb216814765819bc00dba5404c3a077100ba54304faa4e950a81062dc1a610018be4b022d3f76f81bc0df801a36068d1b9b2a590e411ccfc06f8066946e818e6067e0261506014818bb1e3067d54a549d494de0cf6e7721681b9dc75a06e761d6811f2b9dc76a040321514100c754504de5d94031d04c14203beedc41090419a93b8062ac8d6e9b712c1068d0ef8006784032a59414a21d7061db299042416ea771da81dbec76a041aaa4f93a31ab36adaec76a06e7699681006ac18aa066f01978064e8fd818c1a320688819fc6b2564213f019622244f45fc36e17b17c186a102ad4741a332c109891f0187e1f93a85f6fec732904cb367b1da8132c406880153e4193f4f1064dcfcc1975060067fd58419b92215f936b0c6951c4ca4aa8680d069ec5e05e419f91a800fedc60418a63e8060906a1188d80e3231a03d7f8ca8ca40065b9e068b419b10d3dc4061ec19b71ff5f7064f46b41973067f54fc1a77064cc19391a60629418276b33f95a517d6bb1a7475477dbe875a04a848f0427633e1419701875f02b801c067ec1a2b069d41931064dc19af066d469018a350193b1fd0096522057d01878 0x157c57a3ed0d95418051b4cfd409295d07227e063d51a01e4006dc82941aa6060c15e88f41a7e46457c069a00210c8417e106dec8b9d8c1b6506afc8ad08d2841a274c429f7791630a506653f06e9c9f1afc8cc3699060143667adaec86a05edc1a2d001a3a00c761505ee54e5fcc031d04414320da653807fb104241063f818a0da6ec4b041aa7431015c8895ce88891e0a06ad8fe81f41e4b081b7e67423531e900061e418f742a06a94010840010da642804a00642030418bc0092204f173506cdc1c15941d818ff06dcc1839060c4a66b00b95420418f243113432e06a981aa0071068060a0fd07f036550e0122b07247100d96540436e99601074060ac3fb64e010da6438064f698a813a4061c004e906cbc1a01b87e018f706bc03101831060a72a550641662063a90a44b01a7e06906080fb03eced01ad406c06a1f4019ad7eccec006bb41d923771f54e672a06cb14e81ac1b607a8441afd5603b1262324068b16901a687fe087c891c4068c1a98190d0019ba066f1ff41a96841a6306bf14fc021d4d41063c9cb1b22c09a71e7a27bc06be4ff019f63eb06db13a818603ed007c9c9c1b29068063c403b71cc173e42342400ec8760549c7d419f363d01ca81941af753a23c068995f81a627f8371069a801d0404106b981bcb4c7b9c8c1b25461312876fb21a8106798c5c032190c1) (cond (Nat.blt j 18) 0x54b96b81a302a00a92740fe95180437298e0195ba74a048ad558186b0658c029d448151a320a054690c281007510305bfc8dd9bd9b599e57b1d2810dba318065b6e8e810b200a43100419631a863a421a04197206be14688428193dba2a05a800067c49d03b9edc3a802a550c1578065c803b721415bd7e70054317050c0032a0cc1063cc18235e500dc83505bc01bba6e03509036594601168537529fec3109049a88f81be873c066ca576e92810dba518059e8029d440151a420a04663e1200019eb0679525ad0be2680659de84037261413f700dca9004ae10ec55b10619d8f41abd761425069e5fe56ec1bb1fec320905ad945cc82810965108040066f508c1b643fe4d1fcdc419827f176946b501bbb52b062bc0066f1088196077a261194a89e82a9ed818f20717ae069e9bc803fb1d41577069eff9d04241b9d865a0761b9d2c1001a6b06cf88f1dc48e4e4af06db418e3061ec186506684010c400106ef01aae4645ea6602a9438c873109042c5fcc01d8c4410ad5e20da631805d7fb72f3bb30057c0ad237064d81aea52800ca95304299dac032e55c1796141b66061d0183e73c2e0732b54c73b041bb506a9cfc054712a143d363601a6b6395e346c0ab43107d0a60ac2314290fed9480529829e53698e815dfd5ca4ed46001b74488c5489d995d829c193006aa01b7e1018327e4 0x4d95a421a04a16569c8681da7e82b04ff5cda56a086813f8065f4fdc0071ab69c842412ae3fa2ca8b693a0ac147a95da43a0540b9531805f01ea478c5954a72b040070bd8c528819eb07b061856dd3845881c6500842130419e6eda721904192b06dbc1b6d06dae58e9cac1643a72b04fbd20f00b96308040190c0813bf37e76d536210a046c8b018a41f41a352e4068ccaec4e98bc18370678c1cc18395af4b907106cec1841a27062fc9d418bb0ae3be4250668d5eca8ddcddf56071a41c67065b49fc7ae552a0ac12be066906c145acdbeca9a051e0cac02e58d012273e306c90957c0e72b20e995da64a065769d2814fb69c424146722f964c82b0419a81b7653a71b04c3b5066de98b206c1516210a0405fe0bdb5d963a041b25953a82b043654c6011419b106cd401484081b3d952a0654aa06c100fdd4d9086811eb3fb01da5cfc1c331b7065c419af068841c3526b6a31265fb065bd458c8281064e0aa8abc4a5fc9d5b4067f8a98182257c5f42ac3ab57e068f256e992813d90ea0ac12380630b2195a036594e011ee27e653a81b06a590424100643100468c197401d843f97cc19a70ae27995dc74a05cedc7109059c596908681066801b264116b00019e7061eca903f819f57e75ab0fa5ef0658c187f496a419f327b7f70668d37f95712fd0624395c3a59460147126257256c53e)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1070a89fc36d0820143e643a80b076fa99281001c7c068e03c81aaa67e33906aa0cc06bda9018ac0e8062b98914b83981bb012c4ab063b01c632e3071841a7c064c02d81d93d95e84b057cc036594010d9510804b9656a0c68135f11dd81890e52f419befe83109050ddd6afda7e83b041a78101860435006a19dc3659420120298cc41a7467c064b0b8819280fb42b472068c01aa20e0070ecad418a65fc52606a80ca019722ed43906f6fc061476181c174330a0b5da74a06d77292810612bfb5da43a041b7b6a54e9cac100cb01a7b3231a2677061fd7e4ca50a17ec1ab907f0ad0a02b726e0dba438041bcaec7acaf407e51ff072841a0196b001c6c66e07e329069b01ba006490ae97d81a7a0f317f068a1f06890196a06eb81baa06ea10c01cd0883654c2011ef0647af067a47d49c01b89bccc49b81afb0675f7424001a6a06df818fe3271a1069e0186a17d0b562c069d8bf99c8187a5f466c068984b4be0b32400db9520429cac44ac36e94e010ba760063c19690c6817652e06f56ef0dba30806576e8e8107e00a4302041b70067f1ea194e90ac106e847b42594c2010ab53a210a05c9c0067f01a6e0ac173668061c97a13c81b74071a81a60063d0bb9f4b495dca4a04bf01a6b2f3061bd6cdd1226610e63f643d07098a801c245e5b95d84b042e5942014b00b9510806569cc681 0x41d3a54ba63a045631a80b04db88ec36d8c601194d40073f148c1ca7181ce2066e95329ce81281c2323832536d8e81532641820b06d8f20ac136801784ee81a775e701ec01cf6064f9be1cc9ea0ee01a34060b8006adc1aa956363d06bec1cf54fc5e7072b04e59dd28c6bc036994813b533400db656048a452610ceb2d9320ec17e85e100ba436d906017f4060d96e81d2a14d804001aa3073bd3d9c84037208c127ea73c82b04b9552e9ce817f05b6001ce35bd07288e801aef37766d06bc41a7f073e402108541429541a0419e9008410304025909816372691a2201abfa72c81b043069d81a786e80ba6428051cce88006fe8258842013a193ba72a04029884c132177f122001cb8073d02ac19b6776628070814b8c81ac81b2a32c0db642804019084c1069c2d8b206c106fce4f6d8a81001a7b129372070c41aab37006afcd9c1a6f06b843fdad4799aed20639418e363b6215650fd06f9c196b5f56003b728c1065e8187a067b14a003b299c176f2e200cba71052a9a983b9aa8371942014a606be41b2100dc950058eae729d28132133b3a800b9432042e50c2016234b006db5fbc8d490698e50aa06c1b42c81b041beb06f954ee50a8100b6426042b81b612a90ec9538053a0aac03b259c11e32a9dbe965a04a9c01b607e00a95450564a40b942180529d1c538e50aa02c14a727c) (cond (Nat.blt j 22) 0x41a3b061c45066b41a3373f2703fa06be445b506ba41a65529071fc03fae1413f052006bf81b68074c0cb98aeebb1da812611fd3f566b001d3264186e2c1862075b81a383f200863210419a9068b4dedcec1af52403b61d816e05ea6ac1cfc89e9af81ce85245b2067f9df01c7c071981ae806b88ab81aeab4da63a055c41b656a10720b952180698f20ac10fc9548053a81a6e5aa52495ca72a040441a2637400ed87105ae578da9418650065327041838069881b64075901a2e068a01b28061801ab41b77323ed06bb3b6e0864167f241c73071c41c6d067d53cd94ee0ac13f81ee06306e807bcde9a987c47cc1ec40648019ec63ed6e874a047be4f590a81065a01a601f0574001833074f41d3b06ce4332b3ecb64c81b04186e2b400187d5710087103041d0ac8006adc010840c132ecb72109041aaf06addabd7ade9deed86d38c79c9841a61dbaf87b053d13ccc06eb0b9498c19ea372070d048252e9ce814bc06dfdabc07242353bf17806cb9ab0ed81c01ce157b1b05fc4ee1e36ae071b01bb2071c0ef16d01817a0fbc010840817e35002e995015a50ba54180426770c6a8007498196e06aa81a683bc060a1db8f8006a74002e9948106db86f81a3a5a17be5f606ca81ab866a66c67044d9003719581443715060123854ba72a053a4d0608c63ba2f94818250619d7ac010c4081 0x1063db2bb61a814bc0728c8ec8632906d721928101a6b606bd81ab2401cb6072a89065c819760edca5807aff72a810feb9580471418abd864329054fe97219281063b77218ca41071e004c03721cc1065aae7b61a8106bb41dbe675070fd9c372190a41063aae7b21a81a5c863a04d8dfc218f486c1fed21090405b9479061fc18e3534001bac064901a305bf0729836a60edca98041bbf4b90080669019aa06e93b6ff22c106cd41a2d0728c19336730608c40758ffb71ca41109f5e883b6a56015e900406f801b6077a063f81a2a0668018206a0072819c3fb70ca417bf0eda96805e80006e8c1b2527c141be906ef41d2877708193f0689d6d81c7d5214b100196006eb0406ef13881b3a670063a81ce23aa072f01cbe06d809ec02a5958107481dd41be7074981b3742427e06c8c1b7506dcc19673fb4b4b95c84b0419764fe064b818f05bc5397aa0b7071e819f0060905ddd80bb01bb85a83ba073c0d99495ad80074f41be727806c841901d73061e4186d341d79066d4021485c106988576c954a81b056fd6f81d2a06b841a2b071dc0150c58106da0ea4021440c10629419ff075ecb943e05a039c3dc07c1a321e77623fd06bf04074b01c200c96538050a41a2f5a61b75f109ba5791da418330628c1abd001d2a071c81930067f07c1da07d00074d5c061941a6f06dbc1d71))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1065ac1c37071f57fca06a4b3623241d2363363406ac418fb1828d9b41b27066fddcc506ea56fc1b795f1edf875a0520ed5438055369ca8100193f064d41e2b3af06da41d276336343f0002881934772076e81b7806cdbfb5c8241074958c5ba76a5886415e563120007f35dd54ec1963071857dc3b72560106106ab019a8060f01d2a073d0807a76efd87329040361ccc1d873209041b716e3fed73290418ea5bf621c9ed76a058857ef6a58ca41001bf707763d066941af7066bdd8d7e51dc1ce5063cd7f97ffe1cc8241323edaf87b06db69ce81001cc1daf0707bd06a7e37e1072a53c418e9281b83065fc18312eafc87329041b9af800710759c1c2706e7bb073bce8c1c753a2070a419370edb958042076b01ac1cec069f11a4b9caf91b81b1af01b2806b901980070f41bc1dab06a071f57f5cf4af419a700c764504193c063b01a3c00fc87507fb708241073d9ae81b6a59285c864dc2b04006a06fb0185ee81c22064c01cf80677b4072813a018e0071b8dec1ce837c070801d3e07581ee01bfa6e6dc87329041b25601ae17f90609c1df6063e419a1064a418bb0ba543805ab02e94c20174e1c1c756a660192137c37bb5c863a0445b2a761ac13c800fecb40538c197e0018ff6190a4159ab1730182450006f8c1cbd7f1072c41a6b062d5fdf2a75dac15695edb5ca64a043b2a5601 0x1ca7d81b05aa08dc8b83b699601a62d81b040078071801ded072c9f819060e8183e1b1077e576ae075981aeedc8432904b7bd0ec6a3677461181cbf071e4385ec4326246216572992811a606fa01ac199ed000e70758c1e39077d01b7506cb419f5079c4196f064b41c2d065ed9cd7c01ae11f45ef6711f5dca7329040501835073060e526a9075841ae9072b5eec20bd7ad071d477b967322823e62f0a7001c660e407219ee10f19c93060d0183845aa01d6006b906ac1cac7ba070e819a81c824a062f08f50f498c37299201526771064dfb7f2a6812c3b650e01230075ac1be1306a65371ca81001c610bf38182f06d060ccc6a3074ec1abf767075fdec41c35071c41be72370668ffb720a41fedc80907b73e1ec107090032a08c1062cc18ad23423a2614220ed64380418a6ed9f76b043b654e010ed95180489879c1d6106eddc87202c14eb64dc72a040070d82d01c2a26a069b3fb720e41064841bbb6397a7001ce60b2060071e9ea01db5070981d76076a01ce8071a95b98a81c64439530065e0197655e983b6d96010649c1ca7071843b71da0163663e0b96428041dff33a24406af51074ec562f77bc83ed2b061d3486c10a2002b01c74074a01ab006ab1df1de1d802a2d7259281edfa95a041b2a598d98dc600dca71047063f4ed81ba95e10c54218045001c740709c29d577d563) (cond (Nat.blt j 26) 0x53f17c41d733f13f0a94d32b07fb4c8241001cb61340e2072a83076c1be36a550e412e906bac1a230a107a8c4c81c3b066a4187d0609dbb40072d04c818a2079843801ca806d801b3606a0729179c1a78682078069801d44c41ce2070e84a8187c060984d41b1bb001316018a106cd41ca3069dd90bf0729c1e600695e606cc41a07e002a590412732a9064d92a59e91073801c66070e04a1ae8183e060904cc03729cc1dcaf87b042e84b4187867d6e90eb965804a899ec9909f01d7fb5c943a047b6eda4a0727b692810feb658043b259601ebfdc9a05fcc012623d275075e018706e006ca81c7806fa8306fd91f15d14989f48cc8e25690c681383004901b28071d81b3262d423065a88c4d233a43d82b0729360ac1b5ca43a040120064981afe5c2b81c760679018c19588018f82c186a66f0ed9658059b504b916e5b212c196ba74a07b7f2e68177a003ed6f97f419e106b001e62071f03e8186a06bf81c6c06982a57612c10a7071bc1e28456b81af906c9d0079fc1e7723406fe41be906cfffb6086410768818fe17b267063c1ce05066f1c757e0032a00c127696dc74a0418607c7d09c15653a80b05e8d7cc00f4075e01c660a2076e01cea06ff01943b1fa03ddef16c6cf298a813bf065fc1bb9fed810904193063b00dc97107b67e1ec1648dc1f29cb606c10eeb3ca72a041838 0x1462a93d82b041c7d077fc1e27078840250c0816e0701a284670ab4696c007b8c5ec184dcc2c81801b7f073b7fb60ca41a94d83b0449c1e3d0ea06dbcc061a41d35061ad9e53062a5d99db19650c681066f81be60a16bca94d82b041e2143b071dc0073885d9c124078e839c1b6c0631720ad6c1b7a061981d32062c03b725a01201d2f581cbb00da971041b740a507b981b36073981ea106dc81ba2074a818660768064f5b6ca94a07727e1ec17f8304ec18a206a765b6ed94a058a650f60ac10791c19b6678679005bc1d7b0fd541e330e006d940321d181061816b4295306dc8183e074a81ce06c1e640748018620fb6438042d90c2014eb00fb9640419f7067cc19b106ecc1ebfb608241065c81932439721a071cb606c111fb83b729a01a64c72b05ad01c66077c018766aa733001d77073d41d3bb5ca94a05ab81c640094213041de7a92d81b06cf2a4a8100607ac81b22077141e6d06cf81b6e341e36073c94a402590cc1cb64329041bee06ea36a50ca410668c1d7966652266552f52c52d0018b2062a81cf80018a3072f44ec8075c4fc81c83a41cb10cbc41af3068ac2a419a3137071c6db21d6810c0073941db3076d5bc8f8818f3073d40069e01ce4138076c81db4141d6e3ee078b81cea073b81bc1aacda96439041cf35f9062b418f16f006f841af1062bc19bd0668c19a1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1074cc18a91f400edc94043a6d3298e810ed95480698f60ac10f2070f45a5bd65769ca810040768c0101dac00307af80081ebf006dc1d63165079ec3b82901d6f069f41f41be507c06edc183f3458c1ae519bc819bd063e418bf1274c7141dad0759c4a04bdd8418f57620edc658041e28c6da74a05be41d71724723b3c642a041cb4078e00074fc6cc3a81e01e4906b85bb95f019b906ecc4fc2801d6b069e4036e9cc1063d048adb69d281530067dc4fc1d2706ed41d23066068f438320b606c1060e018b80ed650804b0f6069cc3cc1cf766b06294197d075addf9965c8281078e29cb202c1072b59369ca816fa006ac4e41d210710e207007ae838c1bab0781a70c18eb062e41ce10ee0f00668ea771d281001cf51a9074c41d86941bc3801b81bad061e41d65073bd606ea42e81831075841a6f137073fc1d630f906a0f01c03b725410eb0ec0ed36800c9823041975065fc18adb6dc74a043b594e010ed651805ba1dc81e2e0ef072903c1bc8007bac68c1c05fc1a42e81a01ba7061cc1d3f37b073d4a0719c1db9075e4e2c9060a42314a18f41de563c530068ac768006b881eea1a206837a0b906706e981cf424a06f0788002614081076941db70679c1c7106fb42a8b118ec0214404147f0af460072801e24519210a05f78017e0640b506306e88186e074e81cf006b0768819e0 0x59dd9f59ec1ab87aa06a8a98f70ac11b600222006b900076841a4c7b4061ec7dc1de5074a4407e8c1e7b079dc182d06cac19b3a94c73b041a2816f06f93f71cca41075dc8001989061e01d26077e01d72681f3a070a81c22065b83ae996010c1c75073cc1d75060981ea118182bfdc7219045ac1bae071e018280018c1898b018331818750748c3b721a01581f3607dd81a6c060998b41e2606eb01ba806df85a41e200eb8658041a69ebfdc8a041836fdc7209041aaf001f3c75a6c7d1e073f01d2a14cbc1f701c1822629069907b019fe26f06e81ed41836666063a81e3006cc06b01cb01e306dd019a6066a01aaa06cb01e74079b01e3442c07088794b060b8c06ab81ba2060d0e7e10eb653804c077bc1cfda9c653a07aff71a8106dec01f068e273073e3720842410f8079ec1e79075841bfd06ee5885ec59a41ab10719c007cd97587b9560ca41f6a7fc623068f819f82697af060c1981c8ae7299681078a418e100dca650418b4dca64290468c1ca706dac1b7506c8c197d065fc1aa1079ac1e63078ad99108c1bf91bcdc87109041824b9c865a041aa306ddc1829baed86a0594e1c6c10778ee7194e8193a641a042e4c4201001d652c93478c1ceb076941efd129062e418b71bb6f70b9652805e8de902e550a01068f41a3106fbc8f17841f3d079b41e37763072dc1cbb072cc18ad) (cond (Nat.blt j 30) 0x1071901d36066d8a76267101726307794194e4c1902b01ba1064dc1e3b2851a6068ec19351a7065a48106b81ff307ba418a36710dd85c3ae009642404bc005498419b33bc071842f418e9001de22c188c4018542601468c1a38065981b7e064d01e381c032a04c1064c65b71ca81081fee07b90bb0187e66c3a973c066c0ee41c3e0ba06398023d0a629e07ee41ca3074bc5063959c82e41d3d76966a73b01e23c405fc1a34065881b7a064b8680ba021a710023b19c74d06de4192d67a179064bc1e33fedc819041ee07ea6683a5008e428cc074ac1d3b06384186700ed654055371ca811b300407e76a00407d43e00407aa00181f5fd40141f10e80101ed99000c1e8186a002079661002070f00076381d3f0733c8b41dc1fb107ae41ea5060ed9881f792a80749dcad8f8506aa41a7d074941ab7073fc1da3063fc19235ed062ec5c85c50dc1a2152f26116cedbfcab045dc3b6d92016a606e062dd9e25771ca8147623d001c8a0730712292c1fad060dca91c9c1a3363e07a85fa8ffc186b67b73d4320799419bd141d7f063ec18fd16c16d077b699320ac16a36a123c079e1ec06cdccb202c116c96dc73a04006d06f2251c1fa9060cc1a2f079f59dc1e61066e41beb07685f99ce418672a007a841b31079fc1f611b4873c32b0418261ff061c07f88891c84e41d320edb9480699370ec1 0x100308a9c18f30034c6ec00c5074f400c529e00507406cf40101cc1d700041cd6ae0040a22a027b00406f062fc00c1c43a0be000cd244e000d006bb800cd6ba0021c1867001ec81c3341a41a89e4196b07ed49d1bb81da7edbf76b05acc1aea062e01b32074d81d30077d09c800880708c0081da86a70020767730050be2ef0040709400c1c260040ba6a60030ba061f800c1801ae300207fb0026d06f7c1e3b0739c1de9281de307ea41ce1069fc18a4267075ec60c900c7103041aee06ca07fdaadb8407c9ad6744073941de7201de1072fc9941d79071c419bd062dc6801d6307bc41a77064d419396aa0edb93805fe99e298b706c101c689a01a85076f81c6e066e81cbc062d05f41fa4061fe9b71d281a6d874a041ae8069cbfb70424100990199806506e8821a9)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v839 : CC8.value h 839 = h 3 4 7 := CC8.value_turn h 3 4 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v839]
      cases h 3 4 7 <;> decide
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
