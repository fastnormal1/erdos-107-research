import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,false)],[(2509,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x5100b97600400fb00d87620400f900d87600400f700c87600400f500b87620400f300b8760040082c400f00ed0098764040082c000ed0ea009876204006300fa85504006100ea8550407c036a154101d00da8530406c036a144101900ba8550405c02ea144101800fa755040580369d54101400ba7510404802a5d5c1003d003a1d4c1003c80361d541003c00321d541003b80321d4c1003b002e1d541003a802e1d4c1003a028402a1d5410024000e507e00a87530400e3009875104006800b96510402c0361954100900c865504020039d944100600b765104010029d94410021000b407500876540400b2008765104006900a874504006c009874604006a009874404006800987420407002e5914101a00b96430406002a5914101600a96430405002619081012009764204006200c6544040060380259510101100a87350403c02a1ccc1001d0021d4dc1001c8021d4d41001c0021d4cc100000037c100964330401002a1c94100000023c100a8723040100261c98100000007c10098724040000000f04021d898101e0087523040000005f040195090100c00743240402801d0c8810080074320040180190c901004006432204000000bf040150c80100c00875130403c028c854100d00832110402c018c84c10090043211040000007f04021d40c1004003210504000000af0400c840c1 0x10059c3f25da01005943b25da010058c3ee5da01005843ae5da01004fc32e5da01008a43f61da010089c3b61da01008943f21da010088c3b21da01008843ee1da01007fc3ae1da01007f436e1da01007ec32e1da01007e47d83e61da01007dc7d03a61da010030b30020b4007cc7c03261da01007c47b82e61da01007bc7b0261d8e01007b47a8261d8a010039c2ea50a0100798261d0a01007b031950a0100788261cca01007d43290ca01007cc2e90ca01007c43250ca01007bc2e50ca01007b42610ca01007ac31d0ca01007a42dd0ca010079c25d0ca010079421d0ca010078c3190ca01007842d90ca01006fc6c81950ca01006ac6a0261d860100698261d060100690261cc60100688261c8601002d0261886010069819508601005fc5f0261d8201002b826188201006b41d0c8201006ac190c8201002a026184201001b803b72d41001b003b72c41001a80372e9c1001a00372e94101400dca9404006700dba9204006500dba9004006300cba9204006100cba90040280372614100800dc98304048036a614101000ca98504000000ff0403725dc1004c003ea1d41004b803aa1d41004b0036a1d41004a8036a1cc1004a002ea1d41004ac49802a61c81002076004a048c02a61c010000003bc100dcb63040000006f0402ea588101400b98600404802a6180101300c9760040) (cond (Nat.blt j 3) 0x100eafa94c864100ea7694c864100e9ee94c864100e94ae6a14c8641008e372e94241005ac8937261424100adbb69d424100ad36e9d4241007fb725d424100dd3b61d424100dc84ff721d424100dc36e1d424100db8c9fea1d424100db0c97aa1d424100da8c8f6a1d424100da0c86ea1d42410088372e8c24100bf7ea1cc24100bef6a1cc241007eb72d4c241004af7214c241009d7ea14c241009cfaa14c241009c76a14c241009beea14c24100cd0bb6a1d4c24100baea1d0c24100597f950c2410058ff550c24100587b550c241004ff6d50c241004f76950c241004ec8fea150c24100af76a1c8241008efea144241008e7aa144241008df6a144241008d6ea14424100be8acea1d44241008c6a150424100abea1cc4241008b6a14c42410049f550c4241003969d88424100bcff8c8424100bc7f4c8424100bbfb4c8424100bb7ecc8424100bafacc8424100ba76cc8424100b9fe8c8424100b97a8c8424100b8f68c8424100b86e8c8424100afea4c8424100af6a0c8424100aef5cc8424100ae69cc8424100adc295d8c8424100ad7d4c8424100acf94c8424100ac754c8424100abed4c8424100ab694c842410058c3faea601005843f6ea601004fc3b6ea601004f43f2ea601004ec3b2ea601004e436ea5a01004dc32ea5a01005b43fa5da01005ac3f65da01005a43b65da01 (cond (Nat.blt j 4) 0x100ba7b6d50e4100b9cdb372d50e4100b97fa950e4100b8ff6950e4100b87b6950e4100aff72950e4100af76e950e4100aef6e550e4100ae7b6150e4100adc9bf72150e4100ad76e150e4100accedfea150e4100ac4ed7aa150e4100abcecf6a150e4100ab4ec6ea150e4100aad1d90bea1d50e4100cbb72e94a4100984beb72614a41011c08f7721d4a41011bb6e1d4a41011b10976a1d4a4100ff8bcb72590a4100ff36e590a4100feb6a590a4100cd76a190a4100bf372e9464100beb72e14641008b4b9b7261464100b93725d4641010ebb61d4641010e0897721d4641010db6e1d4641010d0fb7ea1d4641010c8fafaa1d4641010c0fa76a1d4641010b8f9eea1d464100b9b72e8c64100f8fea1cc64100f876a1cc64100efeea1cc64100cf7ea14c64100cefaa14c64100ce76a14c64100cdeea14c64100ff0ed6a1d4c6410079f7210c64100ec6a1d0c641008aff950c641008a7f550c6410089fb550c641008976950c6410088cc9ea150c641006ec9d37260864100fa8e8ea1d4864100e86a1d08641009f2a550864100bf6a150864100f9ffb4c864100f97b6cc864100f8ffa8c864100f87b68c864100eff6e8c864100ef7ea0c864100eecdbea1cc864100ee6a18c864100edff94c864100ed7f54c864100ecfb54c864100ec7ed4c864100ebf6d4c864100eb7e94c8641 0x1013ee1468c2c1017815e61d6842c1013de14e842c101784c86142c100ebd885d42c1016f4c85d42c10058485d5028100ea589d4c28100fa585d0c28100e9589cc4281016ccc85442c100df7fb2e624101193b72e964100ddbfb66164100dd7fb26164100dcd0b3b726164100dcfb6e6164100dc50eb72e61641012ebfb69d641012e3fb29d641012dbf6e9d641012d3b6e9d641012c90c372e9d64100ff3b725d641010b372e5d6410109f72a5d641015bbfb61d641015b3b6e1d641015a909372e1d641015a1487f6a1d641015993ffb6a1d641015913f772a1d641015893efeea1d641015813e7aea1d641014f93df6ea1d641014f13d72ea1d641011d7fb699641011ccfcb72e9964100c9cfc372e6124100fbb72e5d2410139bb6e5924101390fab72e5924100fa3b72e8e4100f9b72e94e4100f9372e14e4100bdcec372614e4100f8372dd4e4101183b69d4e4100eab725d4e4101483b61d4e41013f8baf721d4e41013f3ae1d4e41013eb6e1d4e41013e12c7ea1d4e41013d92bfaa1d4e41013d12b76a1d4e41013c92aeea1d4e4100eab72e90e4100ea372e10e4100aecdd372610e4100dcb725d0e4100ad7721d0e41011ffea1d0e41011f7aa1d0e41011ef6a1d0e41011e6ea1d0e41011c8d9b72590e41011c36e590e4100eaf6e190e4100ea76a190e4100baffb550e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1013ae9db4cac1015f32768ca8101b955eb2750ca8101b8ee750ca8101a9ea1eccac101385dae8ca81012ee62d4ca8101a861d29cac1019ea59294ac101b919f61d68cac1019ee1d28cac1019d25928cac1016be1928cac1017d61528cac1015ba62950a81019c61e950a81012adda950a81015a26294ca81019ae1e94ca8101295da94ca8101a8599e1e90ca81019fe5a90ca81019f61a90ca81019ed1f5da90ca81019918e99261ca81018e192614a81018d9925d4a81018d19260ca81018c9925cca81019bd5b59210ca81015b991d4ca81019ad5b191d0ca81013fb257686c1019d21d7686c1018aea1f546c1019c21d6e86c1019cd4cae86c101896a1ed46c1019bdccad46c1018861ce946c1013f65ca946c1017f61ca946c1010ddd8a946c1019960ca946c10198dcca946c1018f17d61d68c6c1017ce1d28c6c1015c61528c6c1017be1ca8c6c1010a5d8a8c6c1015ae14a8c6c10119dda908681017b10a61c681018c4ca614681018bcca5d4681013e590a146c1018ad8ca146c1013d590a0c6c1013d9909d46c101894fcd8c9d46c1006a4fcd89d5068100fc589d4c68100fbd89d0c681013b191d48681017da1d6e82c1017e4c86e82c1016ae1ce942c1014a614a942c10169e1c6942c1017c4c86942c1017a968e1d68c2c1014861528c2c1015fe1ce8c2c1013f614a8c2c1 (cond (Nat.blt j 7) 0x72761528100ed71b5d528100ecedb5d5281017d6632e928101ee25b2e928101eda5b2dd28101ed25b29d28101bbe1b29d28101ec25b21d281017a6632d528101eb25b29528101eaa5b21528100dfdea25b1d528101eaea1ed52c101e925aea128101e8a5ae9d28101af61ae9d28101dfa5ae1d281016e662e9528101dea5ae9528101ad61ae9528101dda5ae1528100daddd25add5281017cf553f8ec101dd6a1fd4ec1017bf553b4ec1017b7153b4ec101bbea17a8ec1017a7553a8ec101daea1f94ec1018e325f6cec1015ef21f6cec101d96a1f6cec1019932e368ec1018c325f68ec1015cf21f68ec101cf6a1f68ec101e8a1d768ec1016d6d5368ec1018e32eb54ec1018db2e354ec1015a588b26354ec1015a6e6354ec10158f21f54ec101cb6a1f54ec1018b32db54ec1017e325354ec1014ef21354ec1017d3276dce81017cb27694e81015f553694e8101bfea1ee8ec101d921d6e8ec101bda592e8ec1018c6192e8ec1015ce152e8ec101bd6a1ed4ec1014ae62e94e8101ce1bc61d6a0ec1017b65d294ec101bb61d294ec101b9a59294ec10188619294ec10158d79255294ec10158599615294ec101ba1af99261ce8101b994f55261ce8101ae992614e8101ae1925d4e8101aeea1f8cac1013bd6a326354ac1013af21f4cac101ad6a1f4cac10168b25b4cac1013b6ddb4cac1 0x418efa87fd5b040061c369fed6c101bee63fb568101be663fb168101bde63f2d681001865a8fda5a0406f9c98ed5b0400619329fb56c1001862ba7ed5b0400649321fb56c1001922b87ed5b0400648018b9a87ed5b0400629725bb56c1001868a86ed5b040060db69fad6c10018f8d87ea5b0400618b61ba96c101afe63b2d68101af663b2968100187796eca5a0406bd776c98db5b040774c97db5b040063a9adf21f6d6c10018e806286a1f6d6c100186d76ec96db5b04077ecb8da5b0406b176ac98da5b04077acb7da5b040766c97da5b040062f1aa721f696c10018bab87da5b040060fdd8325b696c100183db96da5b0407f0ba7d85b04073ac97d85b040060de5b6e1681019f6632e968100183396cba5a040062a81863a87b75b040730dc9e54b040060fea1f952c100183896ec74a04067172ac98db4b040728c97db4b040060c9c9b25b6d2c101c9325f692c1001833a87da4b040060b1c8325b692c100182ab96da4b040060a1bf325b612c101cb32e7552c1018fdbe3263552c101bdb25f552c1018e721f552c1001823a87d54b040722cb6d54b0407fa6eec96d54b0407f8b96d54b040733a86d54b0407f496db84a0406e6c9da84a0406e4c9db74a04072b86db74a0406f2cbda74a0406bec9da74a0406bcc9d874a0406bac9db54a0406b8c9da54a0407e296da54a0406b4)) (cond (Nat.blt j 9) 0x109854280403fb69015d10a01283803b54d41679098532804eb1bb98990a8600b6424042d9086010b62108050854c2c1006e6db2a1281ed5420907b5508641098420805ca84d32b05cc80060bc2d4192900d54350403614cc11b12f3060ac00a85e83f8524063c93a1ea803ee59014a50fb632804bc932a4060fbb54c8241671cafed5a06db294e810018e20fecb98052edfdc02190dc10a04fc0fecb68042a4036a1dc10feca88041a403f2a1010fca868043f2a120177c7a65a6532a86d53b076a10c6414b447606431080425d0c60109753180425d4ca01522ed5310905cddeec2fc2ec19084201da74219043fb21a011e200187bedfba9a040061e41864dceba9a0407a9ec9fd8b0407a6ed9fa8b0407a5ec9fa8b0407a3c9fed8a0407a3b9fec8a04077fc9feb8a04077dc9fdb8a040777e9fcb8a040779c9fea8a040779b9fea8a040771e9fda8a040775b9fca8a040773db9ed8b040771cb9ed8b04076d0609b727aa2c101db76e7aa2c101daf2e7aa2c101d9f27b6e28101d9727b6a28101d96e7b2a28101d8727aea28101d84182acb9da8b0400608b2a76a2c101cedfd3276ea28100192bdbe876a0407f0c9da86a0400649c1820cbd876a04006495fb32761da8101cc7263f96c100187cda7fe5b040729e98fd5b040061e3a9ff56c1001876ca7fd5b040061d2e9ff56c1001936 (cond (Nat.blt j 10) 0x57e87b0053f077107dc0062e02ad21ee08af97e01bc30761f60018b70aa6b14579c2f43858ecba44dd7ec55af53d4a7cbfedaa0418e00cba86804aa86d32b0428ded82fc0062cc19a10a66ad3578c2e42f403550cc12284418e66361e86f00fedb88041a11eda320904ee001d4c801061dc30087531056815c018600018ad12d5f10a06eb2bf47d062dce86a542a07b694c24156b07a00cba84042d4183c7ac069b87d32b0418b10018a80fedb98043fb6de017dfc803f2e5010fcb928043f2e560141ff4dfd7a56cc8ac7e46e49fd89c1d803690dc13819ab13c16056c76267c2b46e05bc0a80ac472062b0466e76a1a815e186a532a04a99580046f4f527d53300ba9600442a453e74a531a065a94ca813b6062804062916985011ac53dc96b542a04183e09621080568ddec85d0c2813680628000a20628dde69534cac100e0fcb96804a81f80026151810619402a10d412003b69541cb7ed5b072ebb56c1183f2dda012745e03624b6950864107877b76f36dcbaed3b04025aa43fb6a201456a802a14c4126f5290018684b40e40ba064c1ba98913b84d03fb6a60115a6cafc784cb4182f060dc1a20061ed1eea5354ec1327510a041c01827733429851a0405b51d4ec96a128ed5bdd8bc306e217530a05d90186a332014e50427531a04788182400720928071a4f44aa0ba5b05364e4 0x1281f018ec00590318842012b1b610a811b61394ec10780003694cc1062982ac32ea12013ed0639432e10a0106bac19667ae6e8b87d53b0418f95650ed13ceda51090610a946c1006b83d1db018dcf90d828018f6136e94c6415eddba530904187e0a3438062f97f83b44dc182e0eb0a4064d0006a85da4029d4c410ab47c0760cb642805acedb6a12814ac303e026108601427310a0439c4c0067b0649419e207f0750fedb680418a60620f77e46fe76206d0cb962804026188817c036951c15419ef2818b30785e306c5e1069f569c28801d4c88100da84404036a18810639a1294ca81066c43fb5da0110021d0c413b35fb062fc3afb5d0824101cdd0cc19214310a24eb1460e31232070018f817863c6f27b80eb6762001d5080106c42b429062ec18c18ffdb87439041856d81fd3a01d0c420157b0982108042f83fadb6a0a8182a531a040063c4391cbd78d18da9cc8c035509410bf0fb7f2ed521090419c01d48401063d80663063b438003694dc172a2fe282e94ca014c2898ac185bee5ee952810ba5428042dc2e35538cac12cfc8d08187a5ba43a0f37ea0a7060063c00272ff6a2815b2da5fe3b050ddf8c3c00063918e82ddc88bf0035d5001b97da5b047d0025d51010975428043a418720ae5b6cbfed8a0425d08201cbfea8a056a5bac0361d0813e60120cba54804186c)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x112a51563817312916006bc05a42b0cd8c6363380ae06706688b191b019ae07006790900a864504193197ba53a0612e94e810e35950ac065c43bc3a0182573f757845a46e01f81881ba18a946c10601b20742386800678d1063d58e42a03ec494f418cc5b84904ec1aeb6311640a73330a9062065f4610196fda5ed3b04480708193c0ec0e524398067b16a1b4168062ac19b1121001a3406d852d1191ee003694d410019be28b62e16913f063c18d03fc288cb0032e598113c0649c3fc2882a081c67e30ba0bb7b50fbeda5319043812b034ee4f6db97539040065981e81899b858c6b458418a0066ab61f8cac10028c3fb61a010fda868041962135067b019b600fedc4043fb72a0162413f135063f818e662a0f50fedc68043d43ac1e01a13b97d53b042e94c2010ba5318042b887ae43a06cc419ac065d98071b6da94a05fbdca56ac4cc6881a250a946c12d70cb942804917bb94d53b04883f94c4241629431a05a001935064e52fc1a51ed87319057097310805ea418ad0053101047e85e5fb6da74a05d0a946c1017c4bd42d82dc00689c1a71064b81a4193c12176e1354ec13bd55eddbcf2ebf96c100a750304029d44c15320cb632806db6a0e814f00983208052bdbb64d53b06db61d2816a10e946c1166831a50b058a60c6810cb621806db54ca81fe5320904356f0648f61f94ec1 (cond (Nat.blt j 13) 0x10feda58043f4021d0d414b772764183516306ac44903694a4182f060b6e5f68ec156c0f62293e206589322701dcc19bd13d067d52d418b77f113e097541804015084417ff0608c01d908410097422044f03c4294010c80013bcb6d854a06db695281ed852190550a8c6c1207f40214c94100a53230652e14e81fea3209041ff5d3a8ec10b3b6d742a0407bdd75ea3b049fea3109040068881b81bd9c86b468c196c064d19e058c5904e839d331ca85e8398dc0dcae5f552c1b87d54b0419039819e0065e92804fc4a81884f8195aa3b61d0e417f70ff4f112a097421804025d0901425310a046bfb68c42410972108055d15e18a5d0681b6d872a042900064a59b419f70630646671a21381782419250fedb580468c91751297306e836012a066d94c82e8ab8a909e32ffb56811ff2468419375214b397cba4a065f2d5281ba4ed3b076d508641062ec7900066e01922666067c1c759805ec4c45c403fb6d01063f4197b1c5f03fb69e0116d1701216ae06c064a04886a42c9cf0a989f07e032e9da010cba74804192e4aa1e01bf063d018b64f01bdba5ed3b065f2e9681001a6d06bc419a3063ed8fc19e955663917412a16a5c4ac4842b98dc5842b4cdcce4d0af1c1a0c0e7151b4329fbc19e50819630a0060b5d9c28419795e516d1bc0a20a3001a6d069b02b419e85818fa63e120 0x402ff12e0fc9628043f2d8a012f7edb62090479c1aa2001a41aab22a067cd000b9753041ba3edb975904036e590100db966041ab12277ad47314036d95417a44662ec5d4901a6458906ec9bc8595230bb81b6406df4d23b4cfa0fa94068f819e6843a50b044b079caa45cc493b6e10e4113601efc1baf00db64507b6d08641341ba7068ad1a401d508816e634fc8e00b84230419ad2356b9edba50905189d0a942c101ee1a00edb6504b8c1b3906dc803b595c1069e87e4025d508117f0641a00cb9548041a3606422d06da418603e4db6ea5b0569c2e56135068edb6439076db952c1069bff9508641db6fe5b0419a16ad143f6e5a0143643eedba51907b6e94e410eb4ee067e807ab067c4d00edb6304ad81b2c06d9403ad95c100feb5504197800edba705adc5c41a29069ac7a819b300db98505ba8a809ebb6e5ce416af1bc062bdfa5c95cdc19e1329750a0425d4420123609753080459c32e4ca010fc0bb2b7b9da73a056e0077f069844985e419731a30ae0ad0af6b76b11ec1e21a2066ac180a33f16833b24e16a066ec5ac80cf060ad5cc48540e9ea5421904bf00166101ba16f3060f71b61d2810c64218055bd5cd4b48060d4022d4ec06efc1bbd0e022fb6da53a04196701de19172334066d0ca8196c6b0068e829829daa87945ec5905f06ec19a4161162067e8ce0480032e5901)) (cond (Nat.blt j 15) 0x49b7b550424107943f06ad40060e01ae20ba06bf09ec1a6422307406c989f001d50901071f88cc1aa9070d5206a9c1f01c7151606084fbcfac1a3b5ca94be419a7062fc1835060c4182936132f32306fb82b151677fd06dd47993443fb65a01d97ea5b041a3500fdb9404c06314187e06456c1ea343d36e3a8ec14f5c6d542a0469419f026597b832a04700182e33a066801c7c1c4fdba30905f97ba32a04984401aeda6ed97ba42a04365c860101817d66e4000609ccccfac7e43fcbc6db85a05580c35566a585ed9b0e001ab10609c35d50a011f10a806ba89a41a3206206bd09a9fc0ef81a2a2e83ba2747f806ef41b641b500ed755041ba9068cdffcbf44d402950cc106088cbbb6e90e4100a5435041dcf90bb819c325d0a013bf070ed200db9600471f00f60cba42804f9403f6e101536edba30907f6e8c641258f8a16f660c6d852a040070d090c96218065ae90a8196d852a065b550a814b8062ba5ae8ca8106494183f421a30b058e01948420100187a66a66e630974ba3b04183b001c81ab4233067f192cc06eb4e7823a83a4438067d01cded8af08f9fa80069e41c41ab3232067ed82cc06efc1abd2336ff1727ca06eb0e7b106c80d64bec1b7106ea9a7b900a8541051f904722f86ec063530208f16ba5a950a815ab0e3069fc20cfec9a81937061c45fc0064c8186c1ff6681fe (cond (Nat.blt j 16) 0x1001ab6064e0192813616e141ae60c9ad4e89dc2a88c85d1b98233a171064906c57f11880068a45c4357700193a06ad0187213f43a53c608c09d42a04e87851806f8588197e33b064885bc1a28170629731a055d4000db873061ee95281874ba3b04dac4e82a0006ba818a206cb04913781934064c81b662e506ab801d50c4106406cf41b2506c8c1b2726b4502620a0061ac4904e29508424143843443206fbbb6e8c64106a8cadc1abb37736b36106bec02e1d1411ae3fcc6d854a041aab107c1be5bde10ee86c1fd853190492ec200c6d872a061ee8ca81064c3613a8ec1d85ea3b047a8b9e10ae86c1532a10b07b6e84241003d01b362b5069f8e064901af497b854a041af5070dc03b6e9417a0dbaed5b043902d838cba07ad1d51dc0261090106ba81a7200a8433042b46e09cccbc1adba488c5082f8843d17d365036ebf96c1cb8fe5b04cc81aa6774009f1086942c10c9721805c006e461ba17e1bb0018650e706ca4aa01a710aa23006acc2841c2b06cccaa5dd4e0780c89cacc9fdcdcfb45d418274e936f0ba0ac0b95a709b8418e91b046b06b840061902a41ab25a662206bd988036950a01070a41af726217000fda55044089d419aa0a246806af801f81b41fac6da82a040060fc1aa706ba401d90c410a306ab01c24072940150c5c10c6c31b54ca812cbc018e02ec00010840c1 0x419a5066bf1b5d0a811b2001c2107428894b17716a7f30a60b10669c1bb933806c84ea083600753108041b620ba7428046dc02a5d1c1106a650a8c6c12b20097426043c12a0bc0d9498c6e41e1cc001710a006ecccc81afb0711b70ff1f30ef4a7005c01bb233106be84a81fc7d514a24a607033f0feed85319043b41c5901ef8f901c3a061f819bc06ce8cf4cdc19600030801c7e9ef0f881c38061a819ba76433b064f8006cb05ac4f81e82943e803b6614100edb85047ccea42c81b2100db860041aea0e7578062c05f52911f81a03f57e17f258ae86c137806e8c1cc1c8006cb85984e418c1d42801ba8327141972065885c06a1b17507080fd81ae80fb00fc964049c8186f1fc1ad0fc642804abc5d1bf94b83f250a01642f579c6a019a9064ec7a0dd11e40071b85884d402a14dc107007b06e8cc881aeb06cb4900a53130402a0c4c11746f7742a31b04c9dcb95b01ce2060b8990182ac6da74a058a614681629751a04e1d09d442810bc76c0018b706c944e41a01cc1b7b2fa06b8d92840f314c886f91ac3c6da54a044ec4e50d00062d4325d5201975ba3b041b395ff5e7623065cc49819a9068d4325cca016ae1d09d4c281236769973ba1b07f6e84241001afc00542130419390cbe01cb10608418235bf6a11325390c64208048d05cc40019251b24635fd33e06cc4197b130429))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x101aa84067f8b81cd80073b81be71bf07084e81b13c217b4dd0b942f19fc1d2706ee48ed8241bab3a806faca0ee061b41c3516e0053103041ab87b02d92e94e8106f84c347831b6e12810a5a84310907b61c8641068e818622b3075a8606dd09dc9b4ad0bf41f89b91ba52e94e810f2270001ce745400a7533042d19dc1ba33a006f8c01d08441073f81bb01b60e5061901c2c060c8186c16506fe0ddc5ec6a09e09e49cdd91085d42c17a722a5bb0758c36d90a017fe2ba369262cbafd5b049d09c6da94a071b6a12810752642ab27a2653a91192e9ce8194ba73a04ef49983a00eda73190769f94ec12af262001baf07e459d592ea0e8127b7362adfd53109049cd88c9d000a5119a01cf006e881b741a8060904dc1803fb6120123100db84205f2225ae178263002886942d02fc4d05e04748bcf941b3d781b27072bd6d418ed1a61ba4bbdb7ea5b042914f98d02818e0ed41b7006f81d0ae86c10ae0af016186885d42f01d019ac066c81be436306cb0506988197a0628018763753f8070f01b2e2732302af231b5d4a810a70a31a41be066b4a08688b816bc1f0bb0794cd81b3b1e61e82ed1bf73f001f42e86801be236106ca88d7ea54a046d01fc6ec4b4ba8048019084c1075ac1e9022b1c19f1067ac6d01ae947b47926e070e41b2900c632404031909012a8c6d853a045f763fa9681 (cond (Nat.blt j 19) 0x11e01f60be00fdba704dbcfacab8da1cd81c3406ca889cab00070ad4d488c1875071bcf94196b062c54a41963063bc1da74e52c6064acc941c3700db54004de4ff4ca8d8c036d0dc10699ccac1a3577b32da84b32b050cd2a01b261f363662e00fdb55047c00070986077b87f81c603bf06ea002150cc106fdddd40210c501141d6407589680021d04c152d5214bd3f6635007421004193a06980eb01c2a5fc33973c4a21ed004cc1a290c1bf30098544055f12e8fbc0491fc18ab42f0fedc780418f8073a81c603b8130141a68081be23bf067b09ecf954a00062a41b63073a45074e419295f71c1bf13292b1f6952812b697acec10018fa351e818a642a2a006d804b01ce6ba54219041c3b3b3061fc18f3071d81b696b306fd41842eaea108641ba8431906a12d4ec13a63e63fc3e5181bba6ae5f006fb9fa2d5084241542b31b055c8af7facc424106db4af50af613acec100ecae9d08241feb5319042ad384006fb84805d41c721e6070a0e9c1b700f5061d038c18858da981d2e06ec81be03c9889857d0dec7070886274060d90f01c65066a3a9d086410c1bbb349e50a5d46813a9061901ab80b13a8010e54bd5e56846cbaa1086414762b9325001be9170071b5d287841c233a206dac8f0206f941bfd682f9a841d2906eec4f83c0186f0c9ecfbd11e40aa2aa065ec9e8ae81bb13a5 0x40067201ab372d078811c81ba511a852d4bb48fc1ba91d39d206eac1c630620659cd841bf70a487ba53a0612e8ca8122206194023c064141ab072a077f51bc1ba6113905ac1c607c1c2c008743004187706dec1ae306ad4029d0d414b00fe2e8001ae56f1061d41c2901b238062a818a856a53e07290b98fe818e6101bb04e0081aa806a89be81ac1c3c0a80034bf06e9c8dc18a90728cfe418e50629cb941923076ec19b9077b54f5f68193f3393b17b10709d1a88edbbc29f6d7ecec15c1b62008d418a707284fdc18e306294b8c1921076e5d60193d3373c27af3612390a5008d0e308993d81a7a6ae081df57a86fe7e8076c00073ddb233071d4fd01ca3071ec18e3593d41a796b900ca84604329086012c91f64360679dffcf5bf2b52f50628c1c7d3f3062fc18a12bf06aa41e23064e4ccc021909c106ee918c8d0186c06dd818380a007082129cca81dbae53b0428f6db94ec117e86ba32a043c0394029d09c12b5721a50b04be45888b56c1ba81c2a001ced229071acfa875b72ad53b061ec1c753eb065c418792b706a841dfb310b9106eccd9e1ae94e812a36363670691e3070a01de9070b0385ba10ecac88ac186406db81bf82f7014e489c1879071ccfa4196f061dcad418f3076acf28192f329071a4fa01bb1069dce94aa47e9e850a14c281068f98d18d83ee95201364438229)) (cond (Nat.blt j 21) 0x5a0af0aa066bcea4a9c6d89e819350c4fc1c353314e7070fc3b0ec8036e1881070a046b6067b96f12ddbe1cd81abe2287b67bc292e4900a946d01dfd06e0634743d21fc081abf06ee5cec6b869c0071901db00ac0a7066b0e98a901b41891cd72771b33910e984ba52a0418ff84ba72a040372e041072d5ec5ee419468c88f6ebb4ec1721a30b054868c2c106ea01cae09752180426148601772d85e32b041c2b06e8403f2e101dbafe3b072ebf8ec14be2ef06fe80541fd2a81d084201078ddfc319368ec1065a41aad2787a7001da0274063f01c28070b9d4918cf1a3181df407c072a01cb643506ff81bb038d2b715eb1e985d9a989dfb614c2410659c9c10e88b41ca32642fb00fdb87041b78d87fe3b040074d01d7c64e43f0799c1b7000a8535041bab63900a8533041c51cc9b81aa606e89ae003a94d41d86ea3b05d2e0ca810749f1b6dd2813770e72a70b75318040070071f09a01caa42906fc85d87d9e801aa2001c6f267063bc1c21405436edb8539041b81c7a072a109c1bf0078845901c660074212051d85cfb6150a4177c5a6069f05f1ab86c80071acc06b066065acd941e33263072950901bed06addcc42614c2010788c1c664704752fd06eb81ba806eb01baa1bf43d293a85c47076f9a901b7e4b82f012b33b103eb6e394ec13301af2647210087427041c607f05e6178 (cond (Nat.blt j 22) 0x1572069b99f81a32542d31b056f52fc0070e9da81cac3ea06dd81ce2064b80073e4036ea1c100b5435043b2e9a011bf54c824122aecbfd5b07b3f6a2816e5101ce584cb53a040073c53919b59bc1ce3073a5dbdea43b210a01072d3b3f6e2811aa06584cf00501df2073b8714f390b588002a151410e9401c7f842a31b0419ea96b842a040411bc846d070f11e8d73806883fb54c6413214aa073841cad7a100e0edb868054ec02ea18810718919d7d0700b073c53c1fd41c21086157cd4e41c6100a7fe4690da5328041ceb070d51cd289cc7fb54c241007feda539040294c0c15e93fe5f10760edb968041c706e80668000c1d62000003f040076fcacc1cf54740748c1c3d073ec2ec1f01c5288198428037299c13600feda680549d3a419af6ef06dac19654e2060ad4e419314e42a4070cd1e01be5073847a5e8c8881bb7065dd93ff4f7001a2e07906e47f078c01aee0b82b0073c91c41c3a2b4060a81826066c819b053846f081aea06ba05f1bf05ec0075d81b42dcacc1829066c54dc1e1ffc031d90410c7421804ab41cef46e070ddef5f8defdffd0841cb9179069d48bc186f062f418a9417520a0431904201001cc1a11e41e2a0b20ad066c8eb04073d14c91b01a26066b1d8819381ac4bb060903e92f42ac1bba06ee0036d4d41d85eb3b056c13a01c2a001db3070065476 0x41aad0b0fda5309041c6e77627506852d0a8074801d764e6001d6d2e24f20609ddc41f26074fd5e01ca9a84f53b0418c1cfe0658849c19a0074d000789c1dea0b13bd00a9847041df60739818019ee3c036e8dc17a500da43504025d4c016b70ec9538041d3e2418207fe075e81d2a0c1841cf8060066d3fb6946413f03fa39bec00aa07381f983b694e016710ec9328064ca842c10648ffb684241070c818b6329510a04006ad01cba50197e0738163b806e899b99b01e2e078801ce8415441cf0062e99c08c85cc1c01d221d21b46ee001ef6062bc18a77f906e959ac0077e01d3c0a2077a0eb81cb806780197c072f892b17f6760473075c01d347f4074806073b964c19aa076c7ea108641fa7421904026108816ef0ec9428040074dcab1cec1d293ab499a5ee43b6e1201dbec93a04007a06aa8a065d01cb6301ef1062c81b7c06de150ae86c100db534059881e22077d3b6fe96c1ecbfa5b04dd81cbaecbfa7b0460749c32dd5201073808899801cf20601a4db7fa5b043b6dd2010019ff7b3ecbfa8b041cbc001bc19ad5326370699c1abf694c64143fcbeda8a053a01cff072e41ceb1fb001d2627b72a073e0de819a806288384fd41cee3f84e2fda5109040070b138c1d2c081c2447c7f2581cae0003f68d41ecbfd3b04f87cb32a041caa001952d3fb2e8e41fed3109043fb25a01))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x43f81be60fd064b98c979c18ac57b07790012106abc1b73079f450e007a85b959ed8dd8c41d3d43738b06ffc03e94cc10655e3064b168579401908481071a41ce35783372e9322fedba39041c3e0f40019f70baecbfdab07fb2e9641fecba0907fb2e8641fecba49041d3442e068d81d7e0a844b067e18a17a01e7406c815d881403e94d4106fd56e819235786bf071841b79096f01cbb5702fa2e103e95086415704e6325001dae074c0c8d39108479dda81f67077881d7c1ee43a0d6e55ad0a5cc681071dc1b6f569075d40070a81ce806781ef01d74003c41c29067e41d2d06ba43b019d389384ff87901da307d901ab1075bc25b60739c19bf7bb075cc007ab802a144c143e56673f435075dc7a400ee1c1f81a2c067a10901d2a074903b258a010ec96380520eda86807fb690e416f4075f0908183c381d68100073fc1c0199b001b3a063f81e41d340039c19ef74897ba51a050ae946814347337350cb42080419c193c429710a04197b003881ea3073e01f641d2c8fbd0906d41f355a25a742f072e01c6eedaf53b045feda509050d0197a066b81872075883b248601065cc865cc281001cf37f96a5581939002f070b75a16a407cbc183e001d33078c81e310098632041cf006a007653104f941dff06eac02a58d4100653260471422f557c06dcd5002d819f4072d15e59fb697f4ec1 0x41ded5e41e0853ba0b041d685eb019dc599cd4182d076d5cac006de01ee867e07691584b958ac2cc1a60b9da53a041cf33f70678c007c9c5981ee667c076899d81e2c2620c1c32069072981928064c19d01a22160065a85f18ac1a05ec637e96ba52a05c16218006dd05901f78070d01cb607b919d003fb6941679075fc18a52e1076bc1dad3bf60f80c62806537b18192537f17916017fb68c241067f85dc865d4281b9da52a05700654758013e062b01d2c072c01d26074881862060e81d7e96b832a07b63e8ec1139b9d832a06e5768ec1448654c281001b682b506580193cc97ea3b0418f906ffc013607bdc223206ba04c599804c20025f906580c070d80133181a21076d4712e467070d598c1cfb5f6079a01a6b639075bccd8400fed530725fb56c16ad2fb5b25aa071fc013012b660069b803f6958128007bbc4b92881c6a06f63e001de712d4fd0749c1d2333c7ed1a2060fc1d7766363dedbfa8b041d6806d06c1294390679819e0b9da32a041b832e48601001ee716e07df019370629418a9061e41bf9068bc32e5d201064c10d402c3981ea306ad59dc7093dc1873597b01f7a064b418a306fd41f35004984841c241d2b42636064c836a25eb0ff073815fc18b0077a001251200708c6635064c569803f54dc1071c97a41cbe57d062b81de60048c1bef0718d5c802e94d013eb) (cond (Nat.blt j 26) 0x10670f700b95310402e54d017a00788018b007707806d1b1002140079b01f73065d01fe607f901e340085435056f41a7f47a5250a40fda538041cb8068069006bc1971071fc80073206041cf2069b81a62073c001d480816e36bd06c073b41cb567bfed520905d0ed3e800ed95404036548c11a70cb9528041881ac1cfb001ee41a806ee01b787be078d1ad81ab806bd9085cc2c1241e252e507df51e9f8cb9aa1084241077c9af1adaa508424106cf41de11a04eb1751a257eb9da54a055fccd401a307d8429c5881af138036e94c1fedba59041afb06ecd7b41be5072a41d002a140c1181a3a069b01a6e069a8ee01e22068d0200206a95ad418b15f7001f3f17e27a076e835bd065c96ec1e6017b5f7177b9d532a052f81d0380017c076e1aa81d72075d84f418ae0606ac1790bc4bd0720bf073001f3917b00a8523058fc29484201065e4197b064e7fb548641066e81a7e5b5471076d05d6e5f54ac1001e84d41c0185ce91098ec1fe90668818f6071f0017507bd5a946739078ec1abd075a43258ca01348071801d3c074e046a217131d825aea0e81062dc1cf3076fc1d61061bd7216430a04ea8017100feda3058f81da214197b6fe8ec1068841db997db32a041f28067f81a3c077c078c1d6c0b35ef3381579c016d731064dc5fedba09041bc1841db60db85480419fb324068e41e2d (cond (Nat.blt j 27) 0x15f34321f71ea007e41f797290aa72f741dfd0787bd6770b167e0b2075ac01f807de1cb9c7327bc7e6081e64079898a43b41d81c20075899d99f401f70fa0ac07dddc9dcb5b7bb7e507ec4f064fc2b81d59d59f0007cc87d81f7672c0a09802a5cdc1077852941de97e30a25e596ba53a049a42b848c1e3e1f10e9007cd55c1ef507bb41e2f06f8c183306b841e753c600dcba1041c03d41c8bc01e700c7b420039578448001f07b4081e3c078e9ec83941bf806ec0ec01ea2001fa937c064dce819b401ee281abc079c01ffc06ef8182e06ae90990481ef007ba01b30077e8032ea181078e4572706e841b31064ddad7fb6d4e41077a01dfe7a462b66d6af1e7074f1ed19941eae3b6066925f54ca81076a7b57ecec1007a41fa30ec0690cba32804192a064c032e94e017bf5e8076ac78999403ea0d41072377007941ab30799c1ff3076cc1bb5060941ab13fd06cc4286c077a5bcc1b2d00dba630445f55e4078c018ee1f68ec1db87309046f57b419001e1077941aaf0798c1fef076bc1bb1060841aad3f90c511f00182006ca01cfc7fc060901e3e5e62be78006b95bd41cfb63706ab418f10798401be06eb81de20c03b2e5016f3073e5fe4aec1e3b001ef51bc00edb5405ba41eb106bf432a0ca0100a9837041da51c1da1075f41a7300da83507b57e8ec1072fdbb5b9c036d4cc1466 0x419e2008dc1e3b77106c066840236344a41b2407ae0976609fd01e3a77006b06680007aa41ff323521d941be707184c12806c8403b2614107ee01f2a06df01b7676821bdc1a6019ef1ec0491ad5ac81e6827907689ab5ae5ac01ef6125066f803f615417a3073dc1ded6ff53bc85ed3b06db2152816e90af0fe065ebafd3b041e7c7267b4008bc273f06ffc1c41c01cc0144859e1c00412006bec1eaf078ac1e2774193f00eba5305cf003b695c164007a888a828b307ed81faa7f87ee7600799860a0f8283c07ab019a827b6ab0a1e41af8077f19c95dc1e28139075a0a8c029d8d4107ad41db5763061e45b4036e9cc10a707ac01b14ba12e9ce810b3321395b42f0bda5d6e82c100895fa41fa515cd4473f06ee41b69065bc19656ed078841def078dda99ba01d757ed67e07b9cfbc19bd97da32a041de2edafb3b0402220830a0c1f981b6a0a22cd6a307880007cf4884207bd42831341ded7ef078dc7805e9fa4193d077fdb901bb51b173b124001e767ea07991fb81e2407f2c1dfe0c1b3c7ec00ecb84052a9cb47f01e351be1330bb7e71eb6e21af073ad08419e1234235001eb87e267f0085431041e2106d941f7d7337eb07dbc1e6962e06ed44078cc6f1f94485b803b2e5a010ecb768041b7b06384007ee01c2a077f81f7a730078d9fa1e0783f1087a01cbc076a01d57d41aa2))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x41b7007c901b01bea066d01e7c06db81f66070d01cbc07ed55007521205be81def72206e9c667f5484241078eaa1b54ac16a506ebc307bf53d29d34cac1669064d82fc28c0090062e41c61077d5b800076e01b6a07bf819ae079d81c2e3dbd41dea6fd06e881faf201b6807d80a060e81981f7206ef819c1eb2073183b2e1a010a073106edc1937068e418b7070fcba41f2d6be341df997ca54a05aa7b2bf56c10eca86804007bbc1db306d941ef9066a41e71070a4a6f007795be01b7d07acc2e14ca0107ea769c842410cb5328041b6007ce21ad4ca8171cd81831741f6906ea48d81bbb1bb1de06a0b430d23a00cb860041ebe0feca98048c1ce1fbc18f77f300a74250418fa2be635d542109041f216b2077b59819f9aed9d4007b989b81daa06cf01ef0066801e68068a97060b1807d901c201b60b6532805cc0196f078d41bab071e5807a8c1f2f0a2a01a61067de1ed4ca81da8210904c074bc1e2507adc0260848157300fd53504516ecb6ed5b072e3b56c1226064ac032e5801001f2706e9c1e7b15b9802e14cc1064a01a41b78079f81e7c0b9721805dd65f28ca8128885cd818f244007ad41a3500ba53304032614c106d95e9c191bd43fa48601063fa5ad4ca81ec8fd5b0403a58901070dc1e7f7f187ca32a07b2bf4ec1008e01d7406c981eba065a81bea2316b86b1073f01efa (cond (Nat.blt j 30) 0x43b949400a3901c2a7fa00eca84041f2107cac1bfb2a22a107bbc3b01c610668c19a70708d2801ce330b7e10fe97480402e5078841bb307d9c19f7501fa7069bc1e7f07d076a41ebf06ae419018a30af07eec1c27070b41c777a80679c1ead066fc1ea7073c42c01efb072a41f7738d232d7b4ec15e40798002d5094154ba32a041bb655cc41fb26e85eb86a521a041cbf068ca5ed3b06972cca81779279001ab2070801ee6070e0573f0ad07c88294406fc91f9abddd01c3a072e82981f2a97eca5a051d81eebcbafd3b05ed8007bd41ef37ed7af0a3001be007bd9dc1aac1fc1cb607bf8186e0a10a200ae42901eef073941c7d07dae5f215281063901df406e981f3a067a8707de81a62079c81c01d7c06ac028418760a207eb81c6a07ac9dec1f7e73606a982e150a01da42109041bbc072c81cb4061a96ff293b4ec1071ae1f290a8187ba42a041ef707bfc1e01b5da40441870077b81ba007cd01f09d419e407ab01c64073b1272b141e20077e1d18032e15410f207bf4307cbcbfd9d818dbd032d50a01078b00072fc186d073a4fdb5210904d07181c9c1df40ecb528041de906dec1f2f066fc1ea70b7532804032dd5410a2da52109041fbd07400dba77076dc842410a4c76d4c42410724fc3a500b74250402950941064a43b25860112207ac1a965a94c681632001cb2061801dbe 0x10ee2e27b90658c18e3073cd007c9c476f081fe706fbc1eb9078c58a4007ef01f743220ed2e1065881cf24018387b80ddb819a406388f07c981d20066c0607f909060e82c818a0066a1ebc1efc06181cf5cc418c2d01de63bb35d290868100c803dc3ac506ad0afc192e73907ba01ae2101fe20a00773818367b6065801cf076a2b407db0606799dac19a406380d073a019e074ba52a041e7d07df46b9d881fe36e486ba52a04bc8007dbc1fb72fd2c18337b30f40e82bc064f41ced7672b107da43fb24a0106ac0192a73507b9018bc25ea41ef600cb962041d3700dca860418320aa0a4fc1af206bb92cc6076f9cb0bb83766072c019ba86ba42a05cf4190007ec8be02935062e01938073a0507bf2e9f4cac17a407bc41aeb063c419795fd073d5a9ae934cac106b91dec1b6c00bd418b5064d41ce500edb55041ef855d8c19a2063b81cf2001f6b07eecbcc1d230be07ca41e2f0729418b106efc1be123b07edc1f75067b41a25067d41eb507bb41ebb7b60c75328042982f01fe8070d01c280bb06107ed01ae6079d01a7c0076201041db507aac2a4d07dbd59830a12b048197b065fc18730b8dba542905edd65f907091e982a5cfc1fcddc007eb4fb01f6d07ec41c3707f97b1ff56c11c2d9d328ca810ac0b4063bc2ac1f31065dc3a58820107083b3eea281ba5fd3b057cc5a0032e8cc1)) (cond (Nat.blt j 32) 0x44c41d2a7a42707757637324c1f2a07ef1ca580a3c01ce2063d81a32504901ca21c400fdba5045072cdba03b2ea2017692ef07e90033707fc41cbf4df901f3106512e0749de849b5dc81b336f1da4fd3b04a8c1ef07af06af81ff8013063061ac4801f6b63e067d48e84e8007e98cd01d6407fb9cf5cb0d07c901fb6063c03f927e107cb828ea39006212b07491df89aaa18842410d5adc881efb061a5a0fe07da41d2f074ac1d31060cd8f01f6123897ecb5a041d84dc1d2656e77306a7770fa07bb0007e8ccc41feb07584d7be07cadf12807485dec99ddb01b2d6eb3d80c1f750a39c6074d56981ff77607af07ebc1f01d2d07abc18e5073bffb290e4177307d07fc8007e84d740372a0411250682f6feca539041d25066ec007df8cb01d3c07f983dc1f6229ee41f261236fb07bd01af6066f06075d9cd5c90507bf01fae063b03d9a061892201cfc7762627674c4079d1aecca37294c2417ac067ac18bf0a7feca309042843c5bdc1fec001f7b074e41fe33290f407cfc77b607c8c19b90c1cad732064c4eec1eeb72100d7437041ef807ea818e80f2066e84583fc1cf877223e7636f707bc0f7a106fe81fea06ac01dec07b88380b81a06b073981fba0028ea7ea7a8072bffb214e4107da800a1ec287c074d43c01f3b008642505af41fe823822606fc019640b6078d1bfc0323441839 (cond (Nat.blt j 33) 0x4507ef038c193837036b0fc10032e94c1fdba539042824060b4ecc2868004a47c963310f7da5fb3b041fb80bf064d02ec036950c1064bc790282f06ae4d907f803f80638003f72ec00fd818e400fd7b6bed6c100fccdf403f2ed8fa5b0403f0ed7fa5b0403ee26e00fb41ceb00fb3fb6dd64100fa81cf200fa41d2100fa0bac03e71fc00f98f8403e5fed85390403e3fedb4390403e1fed84390403bf076bc03befeda3290403bcfedba190403bafedb5190403b832e00edffb68c64100ed4e9c03b423d00ecffb50864100ec41e7500ec099403affedb5090403ad2ee00eb0c9c03abfed51090403a936700e983b71da01001db60c75428040076d1dfc03a300fed8304007fcc1d0007fd05b4007fc403721dc1001ff113f001ff200b98530400a4e802e995410028b12e90028ed6a30028b100a95430400a4c802a150c1001da200a75400400a2ac02a54dc100292c3b300292e469001fe453f0028257f800282400b54310400a0895dc00a08402950c41001d755ba0029222760029246b8001ffc005431304007ec81ffa3600a2ddc781b818764c4ac1f761377ed074c1be9cbc1f3a7aa07ca09d81b2206cf1ded00bd009861204607e8c1e4c9d352e074df693ecec12432950a0107bec1ef7728a86b32b042f4187637207c07382e974cac1067eca985800075a8ce81ff459f9c1f34068 0x41ee3065ad3e418b60a2e403039c1db40a4e85065d018602b97e807c981c220750f9063fc41ea082a70077b01db8065a818b83f9078881a7a166063e8fe82c802c1db30a4e47a419732b80747e77e8060fc4074ac1ce30a48c187b08fe0196d065a5d8418600a9005901be40a800900ba53504197007c881db0060f01bfe063edf91f95b2b500dba570429350a4bc1d772690a2847d803fb2d41fecb53907fae94e410659828680c1d24062b428fc0a2c0186173473287cb54a0428e30a1d5fd8ff40076e120a1d001fa0a1944f44b43c01a6f18287307d8c1db7067ac1cfd0a2c47e41b2f06c9c1b3f0a0a418f21a4144333fecb75905cdc032e1c0149ef0f9000888c3b5413a065882834231076981aec0020a1bc1f3f073e428ad06cec28250679c7d41d730ec069841a650a2a54a5efc4a44e4196129fa5ecc1ae1331230007d43ac1a6a33e2c20a0d01964061a529028260049ca2029b1137064fc7d0283f0ea0698428bb06dec7fecb859041a6833c075c0cb028340cba83804186607fd41ffd0cb832804f9cfcb6ebd4ec1fdba509048f41cbe008a08941abf074fc01f90e3281a62120130064e0036e948123b06b84c9489800fe12e3e80a013a1f70e1201a600fc064d9b0f41ccd81fbe0e5064e8308182106b80c9089400a8d429a7101d7b3eb0a1ac1dab007d5cc84b193340fa)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x16af0a3adafc18640b8066b400700a89019b80658c2af107ae81caa2fc07e901a7606ff800610a88c19b707cf418eb7643a907cfc29fd0a7e419b30a2e5be910ab081960061d81a653350a2cc00aa0a7f019b20a2e01a660a38029f8069801a6a06007e881f7806ff002e94d810a5a58e0e0699c28e7068f50b10bc1b3f63b97b853a050e43903bd1dc292c061cee57686c1141f69009732205ca08b9d853a042a029828b7072a61d368ec15650a3d1ef037602028fe0028f70ab99d0b686c10c282007298fc2e761ce81723001cee5617227b8b9d753a0652e1ce810a10a3e327b5d2810120a7d019a81280ff065f11890b518d0d90e8ef97c0007cb429ed0668dba81a370a2c41a31068ec1f2f38d07dcc1bed0a4ed8a853250edb538050ac1ca400b8532057b4036e1541436001f6f06fa429370740a1ec2e82b81cd4cae82c13f00a2c836e14e0197db53a041aba071f028ee94db53a043b650a01372062ee1cee86c1851ba0b0428e4062e0007c8429e1065ddaf8036e554106b0a1c81a2407c8819230638419fa0a1d8be02941a8fa0bda5f6d5281853ba1b059b818b900f07d843078ec02e950c10a1801976078b81e6a077c019f4071a018ba064853f80347f03c81f3f0e8081def0768c1d7f063f81c670a0fc19019200750790a1b419f9067cc19f5068fc2967062f018b90a1c428e7 (cond (Nat.blt j 36) 0x1079f82938064d41f60126064ec1a3600b166103b61520107c2028f4062a41b7806dd829642418b90a8f819f23bc477062a9b069f07181b02065ec1939062c419663701241e5001ec2a3d067c49062a5a069ec70a3cc18a818506b62a16273416407ed5c00807a1828f20629c585ccc1b7606dd029621c18b70a8f019f03ba475062a058d91340ee0a7ac19e60f1069e85629101a8207ed1b001a79065e01936062b99acdb4036e15810be002a2f07cd41fb1064d00064b419746e2069e800679c19b70a7983a4006b886d83c019b6002841cd24c4a85181e77069f41ea707d94ed0196fda53109041d38063c01c3a96c542a043f41b7b00ec755041a2214192a0a7f01eb00a9d401280a8c419e57b406a8c18bc0a38419290a3dc2a6507ac41bf3066e4390006e34e2829f20a8c019e41643ae4690c6077a839420678028e6001ec1a6d0649c1eb10a7c42a2f0678ceb43fb1da010a4e848448c4946062841bf0c7db85a05b982c418e9c7edb5a0528db8818e70e906eb00120c7eda5a0419b40ac07ac0398192206880013f0a484607bf41fe300a4313041d2e061a0343e004f428ff0fe065102a27066ec1e65066dc28bd0ce9518019b10bc069a5ac5b841efb07f8425f4074ac00720a89819ba0b90fd0abdc49c2964063891b4013b0a3f41e63066d428bb0fc0a89419b97a8062c028b5 0x1066b8196c06106a801d7807b8829b20c00bf1840a3d41e67078dc1a233312f20a48c1bad0c1e292ef2730a4c53881f2306add1ac1fef07e8c1ee5066c819b0067b4193b0a3ec6a46f0296b07b841eab86b542a041d780a6c000bd1028f3079941a212f006eac1bb10668420a8f41ba72f126106ac41ebf07fb41fa107b8c1cf74b3066c0292f064e41ea9064b01d77064b40079f01e7206880292e2ef00ecb86041baf079cc1e690a8ecbbc00ba0ac0a9b81a223c1e7a0a7c03123391f03b6a5a01066b02933072b41c2907ecc00b80a9b01a2006ad024a52cfa91d819ab063b01fb2072b8006acc2a6b067fc2079dd50a48419f51019f306394d8c1fa507e9c676237d0c0079c83f43b81c260a4b8007db428ff7fb360060a56c87074b4ea84b400b40abe01e600a9a019fc0acb05f84fd806581c801e666607fa6f20fb07cf12fdc8419f0074d8192407ba25ae14a81001e72067c01e6e07da82af607e81e9c1fa273d12a00dba33041be30708428ff0a4a43ec3a41b393770a59ee5368ec13a5060910a54c681001aaa079902920079a82a62067d828f247b06a90f811b51b04e418bd0a4a1e8c1aa86f14a8002079b41fc2a61067d43d99f019eb46f0a3c42927078fc1e671384af064a41b7d00a0a3d81f82a60067d1d3018bb06de81b780a598b3be479062ac296c083d4186107ef019ea)) (cond (Nat.blt j 38) 0x1065d0293a079881e7c0a8a82a65142a7307aa01bf206fa81be8074b019e8136067e18a84d53b041ee70a6bd484282776a0728c1ee96312b9dca42190429e2068aa5fb292810a4f4012061a3188c28b6066942a631b0079b02a61065d829ba066bd99019b2066c029360a8981e700a8e02a723332b4079a829764c1ef20a6b371d08641067cca1ae0a5c52c02ae524282308af419e540023f14bb9ec74a041a770feb96807aff2a2810170a6c83ae50a0194ca53a041a382ae006ec1c3b06ce429af0100a6802614c6010a4ac29fb079948f46066ec1e2db9ca74a0429ac0d8b01c38065dd297b3f6a68100c069c0b9419f094c853a05288028197f066aadb29d28107fd41a7b00a0a998c88c8429240a7d01e3e0a6c029ae0a6b02af206ce01e6e336a108641fd54219052e829340a4c85c81a2c2a2066c819eeb6c842a07213b4ec1006071bc0141c700041a80031a80021ac00390b0a3e829ea079b01e342460a9c81ff4066d41cfe066dc40a998be0306ec818e42f7077e01e26065cc292c07de01a2462f065b4297006cb81eb64b20a6885aadf2952812320038891c40a9c01ff2265082a642f626607b901cfc066d41efc0a88c5fc1fa6064f819b6065b8296e077d81eb42f5075f01931064c800e12060c2a6f07fc41cfb066d028f7078e4036ea00107be81e6806ec01eba07e90193c (cond (Nat.blt j 39) 0x122c074e0193a0679819230a798032e95c100ba762041faa079b029e8072e01f3a36c36b067f01da40a7e0032e5d81066981b7d0669c1df10a3e41ff7078ecbb42a2f2ee065d000720730a5b02a3c07a981e742c5079a8f3a8369067e91e01c2406ff01ba406fc81fa806b062cc1da82ec0aed429e22ed0eca768042e9cca01072d01871dca7319041ded0a8ac28f5078dc006a06e06f0a5a01e7007aa819a80a7b02069d8d941c2006fe01bf607e9018bb062bc1dec0a6f81cb2001b01ac1cbf0a7dc1de90a59c2a3707a841e6f0a9c83077ac19ff07c8d8d029bd0a39c1a256b606fdc3ae58a01101a700c184006706907ecc1cbd0a7d42a2b0669429e90a5942a35079fc1ea7067f02b3306fcc19e40a7ec3b2d8a011002e5888107ee5ac829bd0a38c19b1004b019019829620a8c81e7c07a90197c1c1fb01419a2072e860a7982a28067e42b3006fc029f833f007431106e72a128107ed829e20a6e90e614681066b428bf0019019430a9a4293e079982a2e078f0cec2a7706fd81bee074c04e819fc07bb029b476f072a01b721c29e8741a7e0a5908067b0af80127061065dc2072d44067d400620630a4f01e640a8b01a6a378339067a8296a0a9d41bf406fb01d2e13807de01eea0628ddb429b2141ca60a7981b6c06cf9bfda421904aec1a3314296100491e70180184197a0a6f819b3 0x41a2100185a0601bd5a70a8a07b0ac12c01fee315a418f9063bc1bee06ae818f01e16000b8741c3d073ec1ae30a8ec6f0187b5a601e7c2dc2d9c2ae0a6d029b24ac56706c907a82073e82a3a065e4187a1bb5a501e745e42d1707eec214842012ac0a6c829b04aa56506c887cc1d2c07bc02aec06cf81fee078901860064e150a9d02c2006da82a24068847c880c036944c11ee1fb06ad419fb072dc2a27002c580b3502a22067fc7c07981bba0a8c02e944201063c92fd2f87e4367d0a8ac1bf306fd46e86ec1ab3341cce0ba84280405d100cb9440418e64bd141df84be064b01db4078e061f40160ac4cf5429fd067e87ac7841bb50a8aca9528d4f81eaf0a29c1fe31b2063b95f0c076f42a21732a50b0419f41f4b97d51b0450638c02610801077d01928076c01e340eda84804ca5c42811b1060a8182b009299f6e761d281182a201b01afc9ed84a041aa7842d51b0419832a10a0100810a062d42a344a20729818ba4aab9da74a046a800a1241fc62022270aea81cee073999a01ce433c0a5f829f01a5066f81fb6067b55bc6f81db0062e418b3062e128001630a0201a360af901fad07394297d0a5ecfbc0081eb20040a9a40101e1fac00c29a90020a9b80082ec00c2001d41e04ec6068b82bbc072f41ce90aaa81e6f36e001cc1d41dc4e81d829700a9801eaa079e02bbf224))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x49aae9354ec12802e90d412c02a1084106a8de9b6e8c4241066a419ab33c00d531305bac8e433715a0101b3f0688c1c67079b41e33a74b53b0418e6001d9698e916a16a8007336e57d1c00ec06d0740721af074c42bb706fcc1c69070f41d2f0e457ddba42190568cdb15ec2069f01e68234067f85003a82bb5074b42c2a0a8f42beb070ec1bf107c8c19e10a5bf6e90c641076e01db6063802aa4dba7319041eaf001db296ca42a04c8c006c0e506606d06db818b807ff81e3423b0ade42afa2bc065b81870065a01942aa43c19f514b8cdc01b320a6e96a829ec57507bf92e818bf064f820a9881bec071882f55f4006c06506db428b107ff42c2f2390c28ab57c37a57e0a7e56821f2d4e81065802a36281a2a0018c29ff06494193d064f02a35064fc1a292401a40620680e00660690e1065a8b067c41b6a07fe81e30061b019640610aa80ae01fe6342c2c06dd87fc28aa074e030ace036e94e013eb066892d42a635700748ce347e889c1ae10689c1ce30a8cc00640660bf1a206007f90b1fd074d819682419ef0a2a07c82bb206da01ff8078b8186a06589f0a9f82c2a0adcdfec79080a8b850a6d01aea37a1e52221f70a8c9ccad42c1077a5d0ad46c1078981bf816b0a8da536dce8101c1ee06f882a380abc01ef41bf5a0063f83066f419340a7e01935064d819380a8bb6e944241 (cond (Nat.blt j 42) 0x400b61310b2509901c380aab81b42b63075d82af00b0802be5061b41bba2360a898fb08dc9d09a42aa467a074942b51b0402dd0d411bd071a81d02aa8004b42bc1cbf07d9c8c84072d41b2d066ac3004b44ac7c028f626a068f41ea806980012b1ef12c07d941cb30acf81d710abac1cbd06b065bc1f395ed072e41a3f075bc1ea9004ac0294c5010716f0004a42acc23c070c02aa60650acec1d6e0afe01bb206ef81aba0a2999ec2a7e18207d881cb0065d41ab926306ca800a7f41b3326007cfe90ed46c1943b51b0727ae92810a9f800a91240ac06eb470a53108049810fdf0acd41d6806ad0283c0b1b81e7a236070d128402e58d41070a42a7f0ab842bb6060f89e16c87b030a7dcef48a09942a75065932b50b041d2c56b003fc4802a02b32075942abf072c41f390729c196c7c02e944c1066187069996f02a720a8d1d003f41fc3f8299a0acc01d630aaf42bf3072bc1ba7063c428370b1a41bb32742fc3a906dac1a3b0a7cc2a2507cdc1ca54c2a7b7b32402e99141071c01820063b54896b50a94c6810a9fc1a2c641d3f0a3a55c82a6b141aad065a210ed46c1062fdba51907fb2d4641069816d82a6c0a8b97003dc3e01e41f31071fc2b2a074f42ab7072a5af9f065d419385ab07284807bd6132e8e815b45b3001dc3d81f06e42a7306dfcbd029eb07cbc32ea0a0106d881d3a 0x4196d00dba75041bb3db74219041ce86230a637a0ec85180400f91700f806ab959c1d226213680140f15c3dc3e05c11075fca8c1aab06f9c5a01b7506dc41be10add029e906c9c1ab8073e419680669c1aa806ab5cec196f0aba727ae1281c9ea74a041be306ea42aab068f403c5b03c88c110ee06bf81fa60abc82af007ba81a2f06a812f48069bc2aaa1c1aa806f88616500d5423057f4aacad44c97ed4b041b700a9c3aebf56c106cc400ee168343c43a82a66068ac5064f02a70064e8193962107f07d001c75071c41b690a9bc0243b0598b0e82880aba81a290c193a0abb01af872d0a7909e8a902c01c70682a6e0080eb1652839c3b891c2ae9068a0036e9541064e02aea06bd9cac29e253c06a889e0a881c760ae617d401090053203040102aeb0030ac800182abd00613c076c00144ec4b40104e41aac00313906ab80084d81a74004e87f44e462e70aaa41d7d081eb7069b4186f0adb029001381370e106f8850b28419e50aab0fd019fc082ab6071801c09b01a76004dc4d02e84d81be1102ca0067902aab3f30085422042d002950881067e5fac19a206e0a1ac1839004d02d82f44d4286e0b2801bbe06fa829300710ad9c1ce60b0a98268071981c3c0aac8d431850b048470101f6dba6d54b049181cba066c02a3a5385e33a1201c3c0698d4aa5ad4c6810aad5b075d42aa1)) (cond (Nat.blt j 44) 0x15a063b14cc81dee0084313042cf90a4d41fe30c26144201164302b222c00683362e206ea428ef076ac2a210abec1aef004a469c1b01a019c1b829246f90abf07dc03694c8106998296f2e106ff41ba70a3b41b360a3d727aa12810abe02afe06bb058029fe0019819c1a44941ac4b04ac6901fbd06cd5da9038214296d06afc606e942afd072e429fd069ec1aec06b8419bb76f001941981886881a868c4a84904a05fcd3c1cb206cd1da42a204f3073a819a15a10abf1db819ba07bb1d8d6881a6d0073103054acb909f61c6e82c10aaf000620631a012106712728c501de306cc5d981fb91c518292b10306aef27b5528106e802af80a7e1da81ae7066d802e50ec0eb005f5e7c1803f8495d07ed82ea1060100842110429262f6101b2c7610a7e0506e3c1dbe06ae03b8071d6d712117a0fb681841b2b7600a7dc406d381dbd0aba4bd04ec1b7b2a22bf2b406ad41f2157c0e0009852404069b177619081b2973e0a7d41fb1069a81a7a067c49f02dc1b77019685dc3fc5d83e1c603072a0b076e82ae606ca1cf429f407ec16b189c8d15b02964069a41a79069b819f006d072b0c9419f4066dc19f1065bc1f7408293e0768019ba633634017060d82a58bc5017605d59685d03f43d96241db80ab901b2673b07eb8aa01da416d232060d429621850699c19ee0afd01ac1ab1323067c819b5 (cond (Nat.blt j 45) 0x11682079c2b1eb42a6206cbc9d4d882cae0acd83071d97b81d200ad8253694e812732e30a6c400a8282b0630b16615eac2a6006cb49ccbf5280ca04a42b76731b50b041cff1290acf400a41651c28c81640aa16a29de02caa00ca844042b710acdc5ec29330acd41b290a8f41b2a17d067e42b3b0bb073ec1c710031cb9c00cae80101cac00307fcc008292600306f9c0082ab0001ec5881e81ff35d10b4a4296520708cd42ca1068cc1d6106bdc4b4007a087529581a2506da4bcc1bba0020aafd9a03001e04e44fc55029347290acb03bc1ce8074a8ba81af4004e01ec1dc4f81d83101c829a30b0bd30a4cdca02b2b0ee07fbd6b4a801a2f066982af3068882b390b80fd0bd302f81afd0aca76e1cc6410f36720aba80075136094902c2d4429317260aca43b02cff3630a3ec28f30a3ac28e90bb2ee0aba42af10749c1bb50a3d59919c401381b213b1af1b313a073137412f819b107590ea96a198c85fc1850c253c53e064d0193162007da88b0be400a3d4ba0ab41eb90abb401391b01381b11361ad3819af1840c1d623a84bc5a6661069ee5d6e86c15392e6006b81bc1cf60aca0306bd81c687ff006b84d84d46b41d44cc6a86acb0c1cf50ac9c5a41d3f3a54b95a363e0a8ac2a23439751a041a775362ef2a823d238001b46b04d04cc4c46ac1cc9069b82b2f0074313041d3c3a24b6 0x10040cc067edb51090400c1cae003281f2b003381d36003701e270034d9bc00d26640030e017a06d840082fc1f63002702a720020b6681b3d0020ada000990a59400851ac0020ae840082cb8002542c5e940082c41ba0002c530af0ae0b3505187b8416f7b421e92a12d0ec11829b82fc071f81c7c071e8ba81ce467d0ac882b706a6078c01c306740acf03b69d201068b000cf1eb6200020abc400ab0ac16a0b028e0aa0a90ae1e81e91c1b7a7af0a9901b312770ddff6d4c82410a6cc1c7706fa4b941d2f0c2b61002a8c0ae))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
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
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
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
