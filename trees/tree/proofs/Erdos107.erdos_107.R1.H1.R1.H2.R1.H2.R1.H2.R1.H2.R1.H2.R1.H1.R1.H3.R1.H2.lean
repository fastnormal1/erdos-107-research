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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,true)],[(583,false)],[(839,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1103bc0102f80102fc00c3a800c2c00082c401230a909874380401360ba95280400ad0a509876180400a009865180401300ba93180400f90b743180400f70a743180400f509743180401260b632180401240963218040122095321804012006532180401200ba93080400e90a743080400e709743080400f80b321080400f609321080400f4053210804006800fdcb404006600edcb404006400dcb920400ee00dba9004060032a1c0101e00dcb620400e800ba9660400e600ba9640400e400ba9620403402e9d90101000d97640403802e5d90101500d87620404c0321d88101100b87620403c00002bc100a8762040304009876404028000007c10098762040000007f040372d4810040087646040000000f04021d91010029c0299504100294025950c10028c025950410028402195041001fc01d950410019c02dd0c0100194029d0c810018c029d0c0100184025d0c8101f00974300407401d90cc1001c401950cc1001a40321c8c10019c02a1c84101e00c742504070029d094101a00a742304060029d084101674021d084101400754270407c019508c10021003c600743240403401d0c84100000033c100743120403c021c854100d00872130401001d085c10000002fc100742130402401cc84010070053214040000009f04021c80c10000001bc10032102040000005f04000013c1 0x1009944eb61d082410098c4e321d08241004db21d04241003a5d94c424100993e1c842410098ba1c842410098361c84241008fb21c84241008d44aa1d084241006cc3fb72e01006c43f72e601006bc3b72e601008e43faea601008dc3f6ea601008d43b6ea60100307700cba850402311a50dcba980401a30fdcb680401a10edcb6804017f0dcb9680402290fba9680402270eba9680402250dba9680401770dcb76804016c0fda76804016a0eda7680401680eca7680401660dca7680401640fba7680401620eba7680401600dba7680401630dc97680401611f10ba97680401680fe87680401660fd87680401640ed87680401620ec87680401600dc876804013e0eb876804013c0db876804013a12d0da876804013812b0ca87680401361290ba876804013412c0e9876804013212a0c987680401301280b9876804012e1260a987680401270fdcb580401250edcb580401230dcb9580401ad0fba9580401ab0eba9580401a90dba9580400fb0dcb6580401a50ba96580400fc0f409876580400f50edcb3804017f0fba9380400f10dcb63804017b0ba96380400f20ea09876380401770ba95380400e609875380400e70dcb4380401710ba943804013a0dc74380401380db74380401360da74380401340ca74380401320ba74380401300d9743804012e0c9743804012c0b97438040104800) (cond (Nat.blt j 3) 0x4033cfec842904033aedc84290401479402a610c100323b00a85450403341b9165cba8429040367fed7429040365fec7429040363fdc7429040361edc742904033f7fb2dd0a4100cf7fa9d0a4100cefb69d0a4100ce7b29d0a4100cdf729d0a4100cd44c72e9d0a4100ccf6e5d0a4100cc45b76a5d0a4100cbc5af2a5d0a4100cb488bfa1d0a4100cac883f61d0a4100ca47fbb61d0a4100c9c7f3f21d0a4100c947ebb21d0a4100c8c7e3721d0a4100412b00416800316900227300bf47c83df2e1d0a41003df2e990a41003d72e950a41007a369d50a410079b61d50a410079321d50a4100bfb2d950a4100bf321950a4100be85df5d950a4100be05d71d950a4100397b2e8ca4100ae3b2dcca4100ad83872e9cca4100ad03ff6a5cca4100ac83f72a5cca41002ef2e98ca410059f1d94ca410049ffb6a06410049fb72a06410049fb6ea0641004942c7b2ea06410048c2bf2ea086410049f6e608641004972e608641002a72e9c86410039f2a5c8641009d37210864100a9fb1d0864100a9769d0864100a8c5e3e1d0864100a845dba1d08641009fc5d361d08641009f45cb21d086410039ffb6a02410039fb72a02410039fb6ea0241003941c7b2ea024100a803f71d950241003841b72ea08241003972e608241001a72e9c8241009af69d08241009a44fbe1d082410099c4f3a1d08241 0x1011bb213b4ac1012871d3b4ac100baf6a3b0ac1011f75d3b0ac1011ecdc21d3b0ac1011e75d3a0ac1011df1d3a0ac1011d69d370ac1011ccda21d370ac1011c71d360ac1011be9d360ac1009a6e9f20ac100a9ea5f20ac100996e9320ac10119c59edd320ac1011969d320ac10118e5d320ac1011b995320ac100abc8eeea31cac1010f4cca1d318ac100aac8deea310ac1010e4cba1d310ac1010dccb21d30cac1010d49c65d2a0ac101181952a0ac1010889b65cea0ac1010f19529cac1010e995260ac1010e19525cac100bfa1d3486c10088ee8b206c101095d0b206c100ab5d97086c1007f6e93086c100bd21d3086c100ac5d8f086c10108a1cb086c100fe5d0aa06c1002be4ea10681002b58ea106810029d8e610681009ed94dc86c100f989e595d0c68100fdd4d8c868100fadd0b202c100afa1d3082c1009edd8f082c100f95d0aa02c100fa9c86102c100ad9d06082c100f99c86082c100ef4ac9d0a042c100ac1d2084281009b58c5c82c10098594dc42c100eb08fd95d0c28100ea945d0c281008ed95d04281008e595cc4281008dd95c84281007e7fb72a241007f7fb7262410068fb2e9524100ec86872e99524100ec36e59524100ebb6a59524100eb32a595241007a7fb6a0a41007a7b72a0a41007a7b6ea0a410079c5cfb2ea0a41005c72e994a4100cfbfb610a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x137433a1640fdc768052f8bacbe415084201096531807b7084241315420a046d4258c420100ff772bfa2c100fefb2bf62c100fefaebf62c100aafb6ff22c100fcfb6bf22c100fd7aebf22c100fcf6ebf22c100fc6ebfb628100fd6e7fb6281009ff6ffb228100faeebfb228100fbee7fb2281009e3aff7228100f96ebf7228100f8f6ebb22c100f9f6e7b22c100efeebb7228100da72eba1ec100e9f6a7a1ec100e972a7a1ec100e8f2a761ec1013ab73a1da81013a36fa1da810139b2fa1da81013936ba1da810138b2ba1da810138367a1da81012fb27a1da81012f32b61da81012eaeb61da81012e32761da81012dae761da81012d2a761da81012c8ca6eb21da81012c2e721da81012baa721da8100ff21fb2128100fda9d7712c1014c2997712c1014ba197712c1014b0ea5d97712c1014aad97612c100bdee97212c100faa9d7212c101492d97212c10148a997212c1013fd48196ea5281006a4f88cb65d6a12c10069d3f2596a12c1013ea5969d2c10138ae75d0e8101382db5d0e81012fad75d0e8100dbdd9710ec1012eaa71d0e81012e2db1d0e81012dad71d0e81012d2571d0e81012c9971d0e81012c25add0e81012ba56dd0e81012b196dd0e81005ae5aa10e81005a656a10e810059d96a10e81012925a9d0e810128a569d0e8101281969d0e81011f9965d0e8100bd6ea3b4ac1 0x429c69594ea0ac14be0f83f232c0aa1c5eca6329041c42e98c6010149c75d6f0abc3161eca6429041f81bc00cc9c29452bd18372996012200032bb0f10f54b71002e994011fe00decebc8dc38d3d4032e3685bf4e82b83ba07b0054212042e94860100a532104d8c64690eb0bf4bb4f100ba630049981e81ed8ed086811b2d3a0ac1fe821090403e02fa3ec0760780774380dca63804bb58ea0868163a721a053a7720842411b6011b4fbcfc419932f946150bfc20f7013c91b11e0ff922f84604cbf95cc1b0b80580ac84a94e4fd83b02e990e013c03f729012a4edca6490402a608c11e84e620032a58014ad4a30fdc968045d07bbb725ca41dc9e87b05a3b23780680650b6310804ef58e5c86810139c63f31354fa46f1371272e58ea0ac130d13a0fdc658042bceb4dccd382d4c4201010f538d0b42e590e0157b3ee00eda8504b9d0bc03f721012a00f82ec5273e40ba3fa2b4312c92274dcae87b04e9cdb4aeda9649043f8582592a0ac10fda958042e594e010b9631804c590828113d536421a04254c420101080fc0aa802a5d0c157a47f46b0fda968044f3b6a50a41eda9549042d94c601539421a051d001460e90b51d1944dc04f53b23aa00edca5043fb6a6010fdca68043f72a6012a80d80642b026a0a40aa0e44600ba6538044c404644363ea3ba0f42a22360ae0a827612c12a) (cond (Nat.blt j 7) 0x1239da7ec2b045d02c036994e010dba63804cf005a44fb47d18dbd0cd1b42bce9c8f43843d873e50fc0ff20480acc04fa3b05a30ae47c211a90c0e988f038003b6e14100edc850403b721c112b0f20704f106c52b4bf4af32900c874304dd8da87f8882a771da815b23bf3ed0f60f7fdc2109043e0ab03e405790a747506b5ec0b84a96320683a35fa4ed0fec76804ce2e57212c106475252d0b96508042f02e5946012ef2b53c2e54c60108ca03d09b8dd95b04012cc372a56013681f60149d2f42a0372596011660fec95804032a54811e095c843a047c4fd4897fa10c2413624ac320dcae84b042be57290e810642108050ea08681070019e4a959c0f8c2ade0b03f51390643bd0a927d539015993b180a55ff54dc11892e8c996e53311d92d81d0699498372a5a013fb3bb2f90e507823f36726753f1ed0a7cb9e87b054d83fb2da016362ad27917b0be0db65380402d94d010b1721a80b04036e59010bd077639821a041dfb6084241b97d82b0403a933b161a95c84b044818853c13f9088fa149078bb2a50a415720aa009532304194c4201eca932904c6508281560003fb29a01245b4ccc4e42ad3a46ec04ae00eca850439c39470fb965805188b80012d0fedb980423380ea0e0432014b56905b5b4294a112f1311332ed752e43fb2e6010feca9804becb8c68468d5815885075 0x59cc8e83fb6ce010a257300fec8505088889cc9ca51f3b720864147d2fd2f93e54f20ac1320653982b05b917d45d565e7134a6dc95a043fb69a011bf202aaa5320ac116b539420a053ccdad8e94e484281edc810906cf6a4a81a92c81b0404aa46a1365e66e732a0b516f01c948cc7e470ad3310eca95805bee54ea0ac146d017c01c5288fe8d088c03101c0cb84e47c1be45951b1c1341ac12f0e31ee00fe549441ab008b802594c8132f32b1286f6469015a08a82fce6fe24025d4c81c87532904fd8847c4e65a04fc0a61783ea3f0272b6d875a042d94c2010858d82ec46c014e5d06812f65e04be163539721a04a01580888fc00372a1413eb3ed4754af0644bf009753605698c6792226395a24f84f407e16e17e1703e2ca95429043f6e5a010fedb6804f956e44e84f58f92dc25cc42010fed76804313a66e5f70ac126e0f50f422200bae1cf086c1639741a06db61ce810f0016dcf851a5856d00965360561b612b085c82a46d03d43f0bd03fdafc3e90c805b85b568dfd19d3ecebcedaec76a0466691c4cc54c36e99601288e44b82594c2013ee2b2578434537210a0405b00da643804ce4f8cd0f8013d0ea17ad1e8010c404112b47b3e353a741a0436e94e01012895e98e9d06810b52b9185013b8e895e10e91d1ae9190fb0fe8015080011221250965208051f8494ae3fb084241))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x468c91f6387dca1225a8017f55fd1e4dc59c76e7a1ec17a30954218047c06a0032e08c133c662314b1c6687693be33e1f25b4fdca429046db7e82b045e81a98ee0868153a821a0461ef96ba53a04657f0002e5c8c163b721a042a07ac36e54e012e1b95ca4b055e805af0bf32b53a721a0406674774558c1e16ed09c9a45ddbf09ec3a16e41a11a48c5dc138c1a7b6e086412c37194e013330725a532f726639342ec36e90e0132a53a421a054f422a557901989a954f96d90889905c9bdc9d82e038d6d018d1902c436594e012350fed938054e9082813b106953a210a064f6e8a81365018f08a036d90e0176d132653b82b042a17b92cb6eba1ec1b64c82b058b0684db806370b80685a9610e54cd6ac2e90f4fdc8e5da5707912a6a86a223526f17600b965605bbcd5fa0b953080402e54c810fb00b653604973c4af954a82b05f0ee00dca92049c45d46985dc5e88843ac4a14d90828152a0eca65804e859c14d88428162cf698a81a62c81b0405b13691711a326b5eb0e74e13bf16d13e3253275fd6253751a91630ee164344018a89a16c1499b57e0ad4300fd2281693ea06c67b26267513806060936806606307a10398ef84f4c914e6086816232ee5f20ac1011d509cbadbb818bf720824100dc825057bcdcc2b14e504281a94c21b0406224fe4d5d82950a03d488058505b83e2064 0x1179a73c21b04db6d769ce814bc0198d8cc03fb61014ec386e4b904a03fb6d6017641290681665e14a5123639088886bccb480cddcc945c119d1945844b003226e45b02236c30fb0fc23408a22b22c43a2287f85a2019e45fcdad38c07e26e95ae004320304194c82010b5320806d761ce81c8731090401d8c441223099c85e0d912f002fb337167c84310904fe806b9704e96d4347947762d2772755a572666b5ff5ef6c8b92ccaa4ceccf44adbb888d3b54a48843698c60101ae8a8da1e5358acae5946d56f07f3b16ab6f66e86b17ac421062edba42904a33e0db965804ae598460b07e943a820a0596e90e8195ba43a059987f10a1016db210e8101ac01d8de0ca8c98ca1991b947e81e6d8f20ac11f70db63180402eb6b06333ab7740db943804e99af46fc0321d1415ff3825d4c6015a66e3226174753a82b05d825ae9d6815b8132785c45edc820906e5320ac1b93c82b045c46010c6082c1319820a06e7210e810db93180405e55b50ed4792bf3251fb019f83fd5e82bd7c97c0a810f81fc6b9281cccac81a09a8036e98010a35ceec453b43143332d5bd5e35b30f32b34e74772bd0f200a753205cfc3acfa83b1953a410a043dcea4067a6207730ab27c5765ee43a0fb5ec07b47c06426650ee04e4ac98e002e98c811f17a61a972e2ad1a71ac3733756731440c1d01ec021080c1070) (cond (Nat.blt j 11) 0x54bc010c40c1074ed84109045b4cf401818335a60ad1ab087f41c94b17f8912b76f2742e613a6bc01ca5afc5060c96942b06a9895dd0367d67b32f32d12b12a26800b9654054a89b06d418251356681b73f23ac01c9c2a8a8daf43060c168d88dfd16e57ffb71c864176b1be57826a1c99405347280a81a64149cee451266276771aa4ef0cd94a844249889bcb841847e0252b2b36b36673a94ff00c8819c6bd2992906805ac03611a41246752312a30a607a6396350612bf2b173c27316552913a13b014c5c9468ced8183917e5241236741a74ec5fe4f000feb850588c2909f4777e14af47d0bfee771da814fc52642c36a7310fed86805ca3b710c64132c01abd98c1fd3deebb1da813a056e733019ed3f403fa61410fe9658045e83e8c859ac89c9e41f01947a803ae58012b62a800edb620534fd5006f66f90792245f2662453f1e1381e97677612f42357af401b0cb86819a899868c93362fc286890d826361a537a3743e00740f101bd598504fb747a0bcccd46850d48d05d97c403b728c15aa4a823600feca5050c6a02c13ec2366e44e46ea7e743cdc9ea7b07b7290a412381a123796ca43a0406a430dd9288fa006f06ed639213cddb04c55241c08a8cd4dfce8c781ce0bac8b1e98717717a06377a16e5e932d2f32ed17826246f46d1f5169112848bdcea08681b5ca73a04062a 0x5de509dee0776306853b6ef6695a33230feb9680422ee23e2fc2b61e62b74a434f001c0eed99d69dbc4ed4642920e0f4c84d21b04be92e06fcad21cf486c1b6c873a0403b706c7b26ed1af14ec6db21d68100dc8430761d4ca415326e6001a1784183c73f57376f6a52e50eb6538046b46c06bc03ae590116cb97ed2b049fc316a118c85bd38006f76f3064115edb94ec5fa1a85a9418284732a4218c4fed48c9fed210905767e5bc56e256b818373f87342e01a973a1aba94d21b052f45b006b86f006124187b5786e23ae7e567e06094ba429c8420146f00a97270402a6084100c9823057a93f3fb720a414bd419dd59f6a550a415a63f072c1a1539740a040655c1ae8e99ef59d9eedff4186f5e25e6464460468060b4fb9cc0af9429e9cb857d97b1ad8e8148bfb60864120c38f72919bfd9cc3b729a0137c32c17db3ca92a045ac5b2a4b606c14b4fed81090404d7b3fb720641411a5cac0457a96c8a47472e010061996e50ec182472737d7f463763362f4ad4a96adfed840907fb6082410c3b6a5a015ee187edca8182d02a57612c1a94d82b05becaa00257abb6be1ec147f72500710519c80073618183e1c1863060dd4f5a9ca8c7f4186a21897b210424136a660fedc80907b73e1ec1741c80b05bec07310b128183e060e41837060c8021d04c15a942710db4ed58fcb27d1f72bb)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4c8a99360ac10038c31ec7645f837837672c6f64aaba7dc2b05f8c04b84b07e201fb5da4381257172d6877613ef0a50ae2fd00ca823052d9f812ba4e9c868100c7213040371c9010ba6bb3642a14e5a64c82b04b9407e47ea0ba4d5acc52a4f086c1275753f8150c420113b5ed4bb4b74f5841c20b0610f086c136b5bfb718a4193a741a054fd0fdbf4fad6ec3719420132a0ba75380594f086c1537410a048b001c2bd58002a58d417f60dca938040258c0813bf06299787fb71ca413600eda93804edc8f51cd3fce00276c01cc42a0186c3f56e938a95c9c76675e15bd4ab6235b537533d20187c43d07c25dfdde4327f3261f015397fb70864101cbc298fccc2a315884187a77d7255bb33b07a6e75bf3735b367f11ef89fcc65d0281a94dc2b0484f701cb028cfc092a00eca968056bd0ddfa018667215b73370766e35bb36f4a5fedc42906a57712c17b225efaa4f70ac1a9dc43a07fb708241431c20b0407a407b3e87ff6b8060fd6c9bf018c01d484c119cedad4f8d4b54adf0770ba5676ef2634737e023126e46b1ae7b80b9521805da80254c8411e1a93c82b049b9ebc1e49c19a93a01d41c4371d060101bf01d5255d5ac6f63e2101a4b894d14f91f0c42a3ba2f226208ae8c819a01b4072747b77b2b47f86b17612ba26417aec821090400723d2696a4efdacdcfdfd818365eb57d 0x17a33ff66b0638119518c61cba93f58dd7856fddf6db29ce81283bc82596a086817795ef0188018630a70a812f00a865004196839cedf946809667062f11850fc3b71da010edca9804dfcb915dd2fc02994d415ba37563016e4a87764f6103a4036084c1a73d21b04d85dc97a0000ed82505389e90af58e0ed807af2713f30edc8680403b721010ee0feba680516707a03e8a63c21b04ea93acad80060ac183112107907a06a5b276e18192500ca723040329c9417dd00ca421041d038c2881e01f9dfc1894ec6858cc1a4eccec529dd9dcc4ea90d4953d2b10eda958052a0dd15a0e889e50d872a256462406706c06e001d018290fc4c2e4c4201063ec18f74aa3a739df018f56ba6304fe0713b03ae07b72e18ce0353c7200753a32e0524a64dc2b056001c43e50d8eb818f94a800b963404e90cc43b698e01110c000f63fdbadc76a052f94d01bc00f43a77273ad0eba63804de0ea94f8daa56e98e810fdb958043fae5601461b9ed76a0579000ee0667fb7f7067063b91f4de818ea57f6270b30eb0bc3fd42132b2aa211fcd944075327539096521804c90dca99720ac1003adba840e9063a5f9007f70ea715edcdcb4b37672018e6364ea086810b211da8fe02b83982dcc9836e8721c80b0439818e67e100dbcab13c0d2f100399fcda957edbacdecde4db8aadbe53bcfb43b699601) (cond (Nat.blt j 15) 0x53b57e4288df007f64a600fdc8505dfc006280f0eb3bf3e73e85f6964a72b05d840171061f83a4d520061b9fb83524118c10985a9a99d91fc9280224ef4f94f88f98017062110de800e82c5bcfe0f88fe877687627f016d16c061a178000e647b0724ff062a82a8737811fbd1f424a106300394187a245b4ea93f018af062dcbb84c85aa98f20ac10b23723e173f5bd16a1660f700187b061e0716b7e86341ee7646a01bf3fea6d843a05df51c4e9cdc0efd7b429c19ab13d01dd81991e9a88010fa51b5dd432994e01b9ca65a05d8cc800061c82f82f4195ff1dc88065edbb87063cd1d993b13b83b60ddb371c842413ba06588eb938400bc061c02ec58c6065e5bb018ddc054743af3b4065b45a4ed91d98065dc182a062d418b13eb36772013307f7e04704687ac067b3ca62a05be53cc8ed79c988021c40c1a62d81b044b40061bc27cbc5bf99e1d910b0f9ddb9ac1091363800186e0b67818b4771065e02063911b5195994bc19dd49d3b50acfa9db508d8dd26af57d3e62f2002d44f5d76a7f4283ae996010ba650804f810a17a97a16999d0e94ec818e946e46cb5ca93a052dce3c0371d0c152462e1403729c4163d00eda75053993a0181b273750a93d21b043d001354b27a0178383ccc345dddf97d000ac0ad13451d85dbc63e03792ac2744e34af0053102058e825944201 (cond (Nat.blt j 16) 0x106a3706f70eebb5da810e97ec6b64a20018ec1bc6f9341863304d018e96ed42d4280685bf6f5066d9bbd0a57943e0dadfbc18dac56951842841912a403018e8060e035e408183c4ea20fe001ba6ef07046f0f6004c48061886e4a0751325620c2b43ede919e05f819fa060e9c881bc18ac0f5531720b0559518400639018601b7073060d003721d8100dc87105390fc820f77a017a067d81b58e10a4012c1418e11b4110956f50801b19945e4ef83e8011c8800dc8c00819bb0018bd12806c58e35ef5384ff02539424633067c5ded085095e8de846a1fe40062f018bf1271281af06b34c7bc4e03685fc4227ac1b53693fb064f428d5066c7e10c4241239d8431090403e1d14177700d8745056c8ff01828062b85fbb67e1ec15775750ed965805fc94a1da8687fb690a410edc9580478cff25b690e814af0c963180401a40818252819a46351697f10e40018b34ee1a37c3f096aa7f40668c197d063fc899df1af1ae16a16983850b91c10e089d0b049ffb70ca417eba75dc3b040369d0c10ba7518059d0352c1f3843c20b057ad89c1b407f00648c2e42e994601117a400f317b5c18226b80f4062ac18b7061f14a8b00d874305dc5ab5aad58d9bd094f9cca508deb54b42d8818197432c6b357d0919c18377a952b43f062f99cdbe41b80179543f403b71d410f80fd00c7203069b710e81 0x10030876428c01136a80046cb97dc84a04011207e004407ec78000c51fa17e00306a73e0060609401c18600075019a59370ac1005065f00191063cb96429040207c5ac00205a4365946010061673a70051660bc0075e10076f2008685890ec0258d8021adc2610c6010060648001419210040648800c18f009643180400c20018ed063c01f08d09ad42637ab5818614ef060f4d3fd004dd01bf06199bf01ec4e018ef395a050666f26f05a87266b442c36e062c9fc827aa5e05bc06881988843346806b56c3716f80fb0674ac0b37ee6b84a4006f9bec4d8e063ac18ee30d6f136d7f10656b36ef42f42a)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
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
