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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,false)],[(564,true)],[(1129,false),(858,false)],[(1129,false)],[(3021,false)],[(2509,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ed0e800a98700400a900dc9660400a700dc9640400a500dc962040380326180100c00a98600403403a5d901001d80321d801001d002e1d881001c802e1d8010020a3001bc2e00261d9010020a2001b02d40261d881002940372d5410028c0372d4c101500fa8550404c036a154101100da8510403c02ea154101000fa7550403802e9d54100c00a97570400eb00c87550400e900b87550400e700b87530400e507600a875504008c003881cc02a1d4c1003800261d4410018802e5944100700c86550401402e1954100400a7651040085002d4000003c100876540400b20087651040600372d0c10000003fc100dc9440407002a1d0c101f0098746040740261d10100a00b96430402002e59041006009864204010025d908101800000df04025951010000003bc100dcb330402002a1cd41001d4021d4cc100400a8725040000008f0402a1c8c10040098726040000001f040261c9010040065426040000005f04019508810019c0290c881001940290c8010018c0210c8010018401d0c88101f0074320040740190c90101b0064320040640150c80101e00b321304070028c854101a00732150406001cc84c1016007321104050018c8441012005321304040014c844100e0043211040000007f04021d40c10000002fc100432020401800c841c1004003210504000000af0400c840c1 0x116e0fd976804016c0ed976804016a1bc0dc97680401680f60cb97680401b10ed87680401af0ec87680401ad0dc87680401ab0eb87680401a90db87680401a70cb87680401a51ee0f987680401a31ec0e987680401a11ea0d9876804017f1e80c9876804017d1e60b987680401a20edc9580401a00fdc9480400e10cba94804017c0dc95480400b60cb95480401711ba09876380401760dc962804016d1b609876280401720dc94280401b2098742804016e0dc93280401ae09873280400f509863280401f70dc43280401f50db43280401f30cb43280401f10da43280401ef0ca43280401ed0ba43280401eb0d943280401e90d843280401e70b843280401e509843280401e30b743280401e109743280401bf08743280401bd175065432804012516e098761804016c098741804016a098731804016809872180400af098621804016906542180401200dc96080400f7160098760804013e09872080400a5098620804013f06542080401a5064320804007f098610804012600edcb104012400dcba30400ee00edc940400ec00edc920401803b2e4010032000c50022000e50f900dcb950400e300dcb900400e100dca90040000006f04032ea401003c00372e141003b80372e0c1003b00372dcc1003cc03aa1d41003c4032a1cc1003bc02ea1d41003b402ea1cc1003c03ac02a61c8100206c) (cond (Nat.blt j 3) 0x13aeba532190403ac2bea853219040328fdcba09040326edcba09040324fdcb509040322edcb509040320dcba5090402fedcb85090402b3dca75090402b1dba7509040370ec8750904036eeb8750904036c2fdda8750904036a2fbba875090402f0fdcb3090402eeedcb3090402ecdcba3090402eadcb530904027cba853090401a5fe543090401a3fd543090401a1fb5430904017feb5430904017ddb5430904017bfa54309040179ea54309040177da54309040175ba54309040173268a8543090402b2fdcb1090402b0edcb1090402aedcba1090402acdcb510904023eba8510904023ca853109040165f543109040163e543109040161d54310904013fb54310904013da5431090400f5a76210904022ea8521090402fafe321090402f8fd321090402f6ed321090402f4fb321090402f2eb321090402f0db321090402eefa321090402ecea321090402eada321090402e8ba321090402e6a8321090402e4e7321090402e2b7321090402e0f5321090402bee5321090402bcd5321090402bab5321090402b8a5321090402200fedc980401380fedb980401380fecb980401330feda980401330feca980401310fdca9804012f0edca980401350feba980401330edba980401310ecba980401ec0fdc9680401ea0edc96804012b0eba9680401290dba9680401270cba9680401700fe9768040 0x1fed54390402fdedc54390402fbfeb54390402f943adcb54390402f7fea54390402f5fda54390402f3eda54390402f1eca54390402efdca54390402edfba54390402ebeba54390402e9dba54390402e7dc854390402e53bafa854390402e33b8ea854390402e13b6da854390402bf3b4ba854390402bd476427a8754390403fcfdcba290403faedcba290403f8edcb529040227ec9752904036aba864290403f2fdcba190403f0edcba190403eeedcb5190403ecdcba5190403a1dba75190401f9ec9751904043eec8751904043ceb8751904043a3ebea875190404383e9ba875190403bedcba4190403bcfdcb3190403baedcb3190403b8dcba3190403b6dcb5319040368ba853190403bba87431904026ffe5431904026dfd5431904026bfb54319040269db54319040267fa54319040265ea54319040263da54319040261ba5431904023f334a85431904037eedcb2190403f43a5a8752190403a3a874219040375c964219040373a964219040328a8542190403f4fed32190403f2feb32190403f036edcb32190403eefea32190403ecfda32190403eaeca32190403e8fba32190403e6eba32190403e4cba32190403e2ba832190403e0367a8732190403befe532190403bcfd532190403baed532190403b8eb532190403b6cb532190403b4fa532190403b2ea532190403b0da53219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40433543ba0b0403eb762ba0b0405f2321ba0b0405f0321b50b04043ba76b30b040429543b10b040571873a50b0403bf762a50b0405e6321a50b0404f6854a30b0404f4853a10b0403fd543a10b040565872a10b0403b3762a10b04042776a530a04042576a420a04042376a210a04052f649720a0403a9621750b0405b0321750b0403a5621730b04012d217540a0403a1627530a0403e7617530a04037d627430a0403e3617430a0403e1617420a040377627510a040375627410a040373627310a0404f8fdcba590404f6edcba590404f4edcb8590404f2edcb7590404a7feda7590404a5edca7590404a3feba7590404a14eadcba759040560fec875904053eedc875904053cfeb875904053aedb87590405384e0dcb87590405364e7fea87590405344e5eda87590405324e3eca87590405304e1dca875904052e4bfeba875904052c4bddba875904052a4bbcba87590404b0edcb6490404244aedcb86490404acfdcba390404aaedcba390404b1dba87390404a6fdcb5390404a4edcb5390404a2dcba5390404a0dcb853904047edcb7539040433dca7539040431dba75390402a9ec975390404eeec875390404ecdc875390404eaeb875390404e8db875390404e6477ba8753904046cedcb43904046adcba439040471fa8743904046fea8743904046dda8743904046bba874390402ff 0x5dae94a8101485dae14a81012e65ee90a81012de5ed50a81013eddad50a81012ce5ee8ca81013dddae8ca81012be5ed4ca81013cddad4ca8101bcd2ae5ed0ca8101bc65ad0ca8101bbe1ad0ca81017a219294ac101ba19e61d68cac1019de1d28cac1019a65928cac1017821928cac101785d928cac1017ea1528cac1019b61e950a81012edda950a81019a61e94ca81012ddda94ca8101add5ee6290ca8101ad598e1e90ca8101ace5a90ca8101ac61a90ca8101abd2b5da90ca81019818bd9261ca81018b592614a81018ad925d4a81018a59260ca810189d925cca81017b195d4ca81015fd91d4ca810138d50f686c101a914cb686c1019e21d72c6c1019da1d6e86c1010be5cee86c1012e550ee86c1011c5d8ae86c1019e20cae86c1019d94cae86c1017be592d86c1017e6a1ed46c1010865cad46c1019b9ccad46c1012addae8c681012a5dad4c6810129ddad48681017b61d2946c1017ae1ce946c1011fd50e946c10179e1ca946c1010d5d8a946c1018f1cca946c1017861ce906c1018b96fe1d68c6c1016f61d28c6c10159a1528c6c1013ca5ca8c6c10109dd8a8c6c10158214a8c6c1011adda948681011a5da908681016d10a61c68101898ca5d4681013ed909d46c101888fd58c9d46c100684fdd89d5068100fd589d4c681017f0c9d4c68100fc589d0c681017ba1d6e82c1) (cond (Nat.blt j 7) 0x15f3c97e53b0407e0cb5db3b0407bb964db3b04067bc54db3b040679a54db3b0407b8cbada3b0407b6cb8da3b0407b4cb5da3b0407b2cb4da3b04066fc54da3b04066db54da3b04066ba54da3b040669854da3b0407a8cbad53b0407afa87d53b0407a4cb5d53b0407a2cb4d53b04063fa54d53b0407a7a87cb3b0405ad975cb3b0407f2875cb3b040775964cb3b040635a54cb3b040633854cb3b04076f964ca3b04062f854ca3b0406e4864c53b04057d97cba3a04057b97cb83a04057997cb53a0405bb76cb53a04057597ca53a04057397c853a040769a87ba3b040571975ba3b0407b4875ba3b040736965ba3b040735964ba3b0405f5a54ba3b0405f3854ba3b04073ba87b53b040563974b53b04072b964b53b0405eba54b53b0405e9954b53b0405e7a54b43b0405e554ba83a04053797b853a04072b874a53b0406fd964a53b040674864a53b0405bb6b0854a53b0405b96ae854a43b0407266f5649873a0406f3649853a0406f1649753a0406fba87d52b0406f9a87d32b0406eecb5d32b0406e9964cb2b040663764cb2b0404f997cb42a0404f797ca42a04053d76ca42a04053b76c542a0404f197cb32a04053776cb32a0404ed97ca32a04053376ca32a04053176c532a04072e875ba2b0406b1964ba2b0406af964b52b0406b9a87b32b0406aa965b32b0406a9964b32b040523 (cond (Nat.blt j 8) 0x40063aa5b7296810018eccbdb85a0400639a5b6e1681001960063c6a1f2d6c101bde5f2e968100193c87cba5a040062fa5b2e968101fa0193887cb95a040064da1f2e16810018b896cb85a040064c818e3a87b75b040062e372f952c101bf7263952c101b9725f952c101bd663b2d2810018ad96eda4a040062ae5bb292810018accb7da4b040062ab2eb552c10018a8cb8d54b0400629b2df552c10018ada87d54b040061fe5b72928100187d96dba4a040061ee5b71d28100187996db74a040061de5b69d28100187596dc54a040061ce5b6d528100187196da54a040061be5b615281001879a87c54b04067f97cba4a040061a65b2e928100186796cb84a040061965b2a128100186396cb74a040061865b29d28100183f96c874a0406a798cb54a04066f97cb54a040060e65b2d5281019ae5f29528100183596ca54a04066797c854a040060c65b215281010d4182f96c754a040060e6a1ed52c101e92a1ad52c100182996ba74a0400609e5ae1d281019c662e9528100182396ba54a040060865ae1528101095ffe5add5281001820dcbfe3b0406bda54fb3b0407fcdcbfa3b0407fadcbf53b0406b7c54ed3b04063bd98eb3b0406b3d54eb3b0406b1c54eb3b0406afa54eb3b0407eedcbea3b0406abc54ea3b0406a9b54ea3b0406a7a54ea3b0407e6dcbe73b0407e4dcbe53b040 0x7a94c424147400dc755056c57d4ced7fc5407300063d418b6217d0ce95921ad4ca8186ba32a055a1e886c02588420133ad50864196c542a040063bc032e58810c4ac02a150412b25bc53c124013c5b1e15e10150ae86c1ea542190429869800642108042610860146f77584cb32a047c00066f372ffaac10019badcbfa8b0407fdd9fec8a0407f9e9fdc8a0407f7e9fdb8a0407f5e9fcb8a0407f3e9fda8a0407f1e9fba8a0407f1d9fba8a040066ab72faa2c101fb767b2a28101faf67aea28101faf27aea2810019a2dcbfa7b0400668372ff96c1001935ba7fe5b0407bfe98fd5b040064c7a9fed6c1001978dcbfa5b040067bba1fe96c101ed663fb568101ece63fb168101ec663f7168101ebe63fad68101ec7663ad6c1001921da7eb5b040063ff29fad6c101ddf25fad6c10019bcc87eb5b040066e8196ba87eb5b040063db29bad6c1001921c86eb5b040064f372fa96c101dff663a96c101da725fa96c10019aec87ea5b040066b2e1fa96c101dd663b7168101dce63b6d68100192a96edb5a04076f98ecb5a0400649a5bb2d68101dae63b6968100192296eda5a04076798eca5a040063fa5bb296810018fc96ed85a040063ea5bb216810018b3ca7db5b040065cb21f6d6c100197006486a1f6d6c10018f6cb8da5b040063d32df696c100196ac87da5b040065a2e1f696c1)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x48dc8cd8cf71fad6c1073066f4ea81a2a183f83065881b690acc2c12f977f02e9508641141aaf6fb6eddcaeb3b04e80ec02ac182400192707773d3b162bdc5eb3b04e99be2952ccac100196c061987e8183c2418bfae90e4157722100a7437048390292a8d90b62806390193a2287625e0a32b50b04cc4cdceba8a05806bfe53209061b28ca81dcae53b0400659018fc5701fa00ca9620402950cc12418e84244222242c1922dcaeb5b0403fad5417746aa0654e2070001839060bd5ac7d418335a3587b45dc32ea1a0162c220edca51907b7294a41edca53904f8c500a74330418e03fe069bbb7290641dcae54b041924063e818b247a4ba5387ae00ccc18310609d58c7b7ae90c241eba431907b7290e41ba4e53b044216430a05fc018f486a532a04006beba421905d0a946c196ca42a0418a374c952bc0068e9b8802e90d4100192b06091e7fa00dcba105bf55e54b58cd8a5c1fd36f110ace9436419018026150a01682c97900060847bd2c5edc8e48cd03631800649c18be06081a52a1fa39c060f95d8b90ba0186c00cb9420419f456f1fd1ed00cb760043fadda010fdc7680403add54134a5bd00ea53505ba9d819d0a2d1f8d00cb860043f721a015321b6874ba3b0447ad217430a061ee8ca81062ec0062c818fb390060c95a8ae13f87b802950d411e1dc7ea5b04ae99b0190c4201 0x164e542b31b044dd4d43f9f061948ef2938cac100197967f0629d71f91cc063cc5dd926f24a2a90e97af064184d5d0e1b150a81400062b5a9c7ac1cc1b9da43fb1da0107100ec755048fcb940065d0391ea99e803ae95411818ed1714de062a5a8c3f418e117500ca8600402d50cc100ba43705991afaa1accac141d84906a068101c819c186b0f2001bf723ad6c16af27b0037150a010cb169063941b0037215416ac2780019696ad0975428041974065f8187e67806f381a6616c0f2062da5f72968107c86ca42a05ca42b31b05edffacc42413322b40a51340019ac0658c18710bf0e10638c1a785f5061e57ac8f4906685dfd7ed6bc3a5acdaa42f8db4da49fd9b4fc49c45a4c269062f402d50d416684aa16e4b00b40fec868043ac25d4ca01531ba0b042a418add97eb5b054903fb65a010659c80b47332b1261b2cca8122652e2b20bf12c0bb07d0019a45e3063a4187d061cc1fc2dc9ac8d41a725ed065201ec03b2e8417765f25a66ac6a20b500feba504d8c9d4f9c99d98c2a84ff723a96c107f23e0a307d3344a05284b03fc4a60aa065b3fa8c424107986c532a042e7717a8ec10b4127076001876061b16a08c994c8a802e90cc11bb729424179a3d2e98e01966064f018f423852e4b27725f00cba768055e50c6d42c1a74b53b053e40061c089018664c1b06b818c8f8032e9441) (cond (Nat.blt j 12) 0x10e71f017c0fd962804ad44066bdd0ac42c1742cb1b04187f001a375b216a16c065b82d08156e21d32cec106185dcd506cc2c1874b31b058c40005431105ea7b294c6412f2007861b294e814260ee5b00652a64f45c0068b96a4584c958d4b8458c196506095ce5a8c69dd0ad42c1732b50b0402e944c12019a00669158108a1ced46c16275ab629fe54109042c49a819aa000372a10163a0e32be0bc0710bf6e42f0001a2607b23d2b3063ac4e4bf58b4ae418f36652b70a330b8dff5cc59ec5fc02dd44c100ba53304fbd5f419f3065fc607b0c39aa12d4ec12ec066c81aed00bb53943c429c2dc2ec02dd0dc10b952e064c8197ac87e53b04063e06390032a188186cba3a04ba13803b02d02c82d82dc5c329394ec10b70772730019b20702320638018e80780626b86a80601b41ac2b0065064b06c01c84f01861b2d0a81063fd2f471448ddc7b290c6412ba0b8270341d019acd9eba7a06e9d0c641001b6f37d3777a77334a542b310a044bc19e2480066ac18e16b11ad062e41a48ad97819251a906b692dc4d418f91a52a906a4cad61a950a810b224800ca53304032d4c4137c0735b206d06ca018b2005310105de44abb2944241ca4eb3b043825f7292810658819a03e401aa45f418b10ab0dca7680403b2954106cfc03294dc1ec5320907b28c82414a2478ca5eb3b05dbc03facd41 (cond (Nat.blt j 13) 0x6d538cac1eb5210904192a86a521a04e86972cca81001aa6065e4af5dcc3adba45a0ccc6e46ec19bd37d6ad06106eec19fb0cb7328041b6b2c5d83fae1a010cb860806e1f952c186a420a042202bc01b0fe5420904cf07e00069f86c41a736a11bb1b037173f3632610fe066bc0069f5506ed819f8065c06c06c819b43746a406da5b99af0cb83e82805f8b06d8c18c70c1a726ec6a01ba7a41af43e1a037073e1b3069b08e85d4ce88a018b63ac672fea3209041a671aa00ca0ac8381da0253e0a91681ab3386f01f41a8060e002b17670bf06ecc1a65068edc757d41b4cdc6abad504241530676120eba7419040069dc506cf46a81b636e01786c6c41a3853a10c90584c5e886a421a043f41a67eba7439059b000619db8c6c57f468818210f037f001a7306b846981b3f6bc17400c864505ad4da59e4c941b3c0689c19e706885d2ea0e8174ba82a0402a10c41286a8021909c100a84210469c22fa06181af06985ec0ba4eb3b06e938cac1063cc18eb0e6363001a6812606e813d8fc1fe8000b621104b7e2474001a667610075422045e0cf19b0be1d0ad46c1742ba1b05db9db0c809e85cc2a00069881ab006ac419271753396692f5329064bc2fda842dcbbc9e5d00864250402618881068ac1a2106de4018c808100642020401908481066e16065b837218a0186cb73a04e2f86f8 0x173f06acc9cc1a3b87ba54a053817f81a78427531a04d2818eb64ba53a0612e94e816c1aef0cb8428041a78327510a07fa94424187ba51a0610a946c166ec9ea84a041a6d0327a952812b9069ad0a5d4681002e94ca0116dfea531904ad400818e67626f623072e262068a99d8c0111b44c01819f240522b089906ccb0018f777b7336bb0678c1a694b7066c45a0a8c03ad4d41feb5309041877754dc1aad001c2457a4e63418ba06289780989de00062fdcedbbc8a5fa5c9c8ec1a2366f52f148981d4842015b25b687ba52a04aaffa94864101295acc1a610c19ab1602a91e81019775c7b41aa7001b2b1418ba7366ea2247e4722236067f99a92914a842216b2069821ee94e81066a44f8a9c79bfa94c241065d141ea06a90006fed6dd6bd2f4a9418ad001b270cba5480431fc06fe55bd2ec187700ba53504072300cba840419f62c19f0dcfba8a046dcfeb8a07fae94241feba539059c06a8e065dbaebd4ec101d8018bc6a4068cae1f94ec1065d469c6ba5fe3b046064e01a76b87e32b040062d9ce1a801a2ec87eb3b042d4193d065c468fae94c241217530a041a7187cb32a0721f8cac13a9064c40065d0197c12c6ee36006e06689bc819d312648cf0b985c468c3d1df032e8ca0136f2403ae8d41069c01c479c1a6e064d95c05e8196a17c0aa1727200a736a0dc86180402d50941))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x16780dc64280438018a5feba10907fae8c64164cba3a054d81b681f1532a10b04006f984e029c307285bb8015084c10629c18f3661001be41360a5071f432d90a0107106aec1a7500cba86042c9106aa90062b1ff9ed81ec1a667a8081aa4328060c10f01c3d06ba01b22072145c14e85c55b01aec181b620761c5a4824a06b9807b506994e7423b706b9c1b25060a407b406991ff018aa06e9018f0070ba74219041c3a06bfc8feb5319045b14d85b55a01ae80ca8428041b3d071feb51090458e10ad46c1942a51b0727ae128106af407f406288c80bf0e6be07356e1e106b801abc06ce327ad4e81c9ea74a07ed4c82412e50089492fc28006ecc1a6596a542a042884901ccad81c4194842010cba8480488c03ae94c11a5eba5219049be1a94828120adc03fa95413f83f606bc01aec1028373faa2812b706dadfbd606ac7a9d08641005fc1a6b061b5ef4806abd91d4d48a41b29063f6132d4e8187cb53a05306ac5e6cc001a6e068e3f950864137937b06b941ae91e5a94ca8107beba531904307806995edfb21d0e41481aa801ee7ae1d0e41401aa6001a67063f4014c81c1063b14a949919b21394ec106bf41aa31fae944241feba519044f425cc42010c1a3c06f06183ae1cc641341aa300183c12a301aa2007e8e0cba7480490dc842805ccee1394ec106901dcdc9c984182b3f5 0x113f06ebc03290ae6b8852ba1b040060a0cf01b24071d41d6606ac1dd89b82614ca014f7853ba0b058904e8365c86010018745a633c060d818b63fc001b7f0638c1aad3dfe41bf900eca840403fb294106084cd41afd06bdc18a726600fec8504bb01aac06ee003fb2d4100fedc6048cce0c186e5a0336ecfba8a04182f0692a474e0018bc601b740d975480579425d4c201237073d81bae00a53030419adfa532090419aa06a80198d801c3f2f71e62818cb81ae367a1d2810e606d941b2f94c853a04006ee81c2906dc418b5069fc1aa77f923712c06ff0032e598106fe41bf706df81b280fec968048bc8cc026180810612be061f8906de83b00295094106406bb47301aff181c343eb509e01ae70f9096ec8b81ced069e4bc00572060f019680f966463efeba30904bb825d48601521a30b04006da0ae0187e065f8c988a4183c001ab106dcc18b3060c4dc4f8c3b52e498cba81a39001b662b6444370362061c0b9cbb0032e95813e10cb542804187a061a81aa00018a7009754204025d51010975408047e42cc25d4420106bc41b3b00a54050550a8c6c1fa5421904af48d01af800a5101041c2406ff0d9f27ae96812fa2e206ad032dd520106ae4d9c3989eb7fa5b0472a4c9eb74a041af513e00187a00754140418b7062d418b1062bdb84015084412f02ec06ab818fa06ad19a018b2) (cond (Nat.blt j 17) 0x435be067a8197c6aa2f2a54b31b041c217b934db43f4c10006fd003fb650106cfcadcd8c1a29629066cda06dac1b270648428c1e9cb532eb2c3ec4065e47a52b31b04369482010019341f506eb81c79072fc1b20070b02801d96f8890cc5ee8ef8da25b550a8196cb32a054f019e0001f41d01afb069841973a52b30b0402d4c4c196da52a05ec0d880064b4b847b81ba706bdd88c18bf069d402e951413c1b6007806fba4210904306fbdffccd2952cc2c11fa068e0006f94c06cf4bb01d41b01af387ca42a061f2d0a812f8421b30b050d81a345ae001be1331067dc01d4c9016fc2a15ec06fb0d8c1d0af2e948424106aec19b306abc01d484815aa06f9a5fb2968187ca32a07b2becec1001caf00a8547041ae906fd41a5f06006b9c1833070cc1b33089f41c621a51fb4af0018fc06ee01b6006b981a0183206cc81c326dc06388a848060f0dc01b381fb32800a754005e6765fa96c15c5432063b178819ec3726f2070c818f82f700a542304ab4ac4029d09c133706a9ae9c8424106abcab13639001b3a06db01ae0060d8da81b320728c032614c106106b841bed067b41869fecba1907fb2e8a415bd6f363b4bb007652104365d0a0100d9744041b7e1870f4853ba1b057dd6ada06f8c365cca0106d983d90a614681851ba0b040060fc19e3060accfc1b27071e01ab3105074bc62f5 (cond (Nat.blt j 18) 0x14e6001c6f1c99c007191d98dca90ed42c1068ff69394ec196da42a04ebce91086d42c1070f81d00071f01df00c036e5881570072f43902ec1b62071a01c3e270001c3306d8c1c6f0e30b90ba06d841e8f06eac1bb34b70749984b1281a6f063acee42919858e4193d7774393032f7072f08539237421ba0b04b88182006fc0192837e07037f070e804393723b10f687cb54a043e41bee237178d9eb74a042941c2167b0ad0719d4cae82c116094cb53a041bef06fa45e42942980141b3c07306e912b81d280bc0b3452a8ec81936db6ea5b041b394310719c1f018e300ecba304606ea95072cd8d14c08b8ea41c6277206fa1b37657e7f41f83a296ba32a04006f881b38071901bc406ea02e01ba0352981e9ad01ec2bceb8193207900ecba5052ac20a23aa42f2282eb072c00070981c3206cd81c6206d00ecb85041ba5073e02d42b01b7d2928ceac192fdb7ea5b041b3242a062f18a81a6037406cc1fd832d4ca0100b54310418f80cb42180452e5072a939d49c02dd09c154ba32a05c86e82c106bd81c265721b7001b292be425068077001bfc06306dd0db01b2c070e02b0288193200ba5430589c1a310648c19214750ced4edcfc4193d063bc1e4cf1cdc1a752f32f737e6c1aeb06bdc6cc3a5c86010606a0001cf006cb4192700da65504193000dba6605e06dbc29c1f8aec036e5801 0x106e941901d201c5072841956cc18e356d5b70639d5ccfd41ba7072cc49c3f43f81ab706784193543900b750305c98af0fe4186a062a81c386a600cba8004e80adde84eb41bef363069ec196b5f307522e076071f5c86d42c100019084012747e2001cb7072e01c71073e81b7f7de5ad062f559d6c418e156d504843e01a3d4cc84c88c060d46072949f4406b9419f72a6742b30b0402e8c4c1062d41c2d7fd001cb50758c1cb4441a3a0c1ca227a241b7c073dd5f81b7e072a83f83d10065d0d8d4c9c115f0c881be86d6b818be56a53c06e88206c80186627f062b01c2c2a201ebc9fc18b1077ac1c2b101c2f2a17ed060dc18b506cbc0071b01d611c1b7a681cf557606df01ca80fc0f238197237452c065d1398800a8543055e4bfc1be532a5390f206dfcb89ddd02f1eda51090419f2632634060c01ca2eda531904014c40c13a03ba2690f2c6c106bdc0071981b74501cef57006dd81ca20f60ec20196c36e526065b9380372a1a0132453306de41c6f2bc7712ebb5421090419ec3bc62e077071f01a36da4eb3b07697acec130dea90b2c6c1532b10b041af2001ca607294036a5881068a81ce706db0c2d5e818aa53457e062b94e81b6e071e83b83903941b72564073ec1a7e066c818fc420065889f499290ad46c12a3076ec1bfb67d22256f52f36827f06edc32b4862a51b045c03))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x5d9c25c842010dc6408051be1cae86c10638868418b8001d692bb4cdd41be1073b45844dc70c1b2106695d8c18e5072e41c732696e106cac02d4c8c122c12e4a6001e6f44dcc1bbf073ac4fc4d41bbd46b377064cd19c1c2f081aeb0659c18fb061edad418e3071c48cc2ccfe08d09f499cff41cb7001bbe073a84f84d1037246a064901f04d48d889832e9ca0123b07095c86942c1265072d0034dbc1e41bbb0739c4ec4c44c81a7d061fc187d06dec1ae906b954941bf523346512f0f10919c8e49a018a9267001afa065f818be071b1ab1ae81ba622506ed1cc12806fcdac4a3a97ecec10f406c8c4a49840073c01cf128db01d81bb8073904e04b81bb63ae424597a17901e380d962180418f7063cc3658c60196cb72a05ebd5ee5b2dce8196cba3a04e850fc366d0b60788d0981ba506dfc1b73071965b28ca810e866643c001af5069d5cddccd0901ca9721b30b040073981b41baf072ec4bc4944981bad06ecc1b01d2856d3fd5a906ffcf072ac94f95a5066948f91dce9d59db1c1af3069cd78550acc2c1734421521b30b041b67da5e32b048f9d2948681072d41c7f062f61d2ccac1001c790738034f306e9c19c1d225a306ea41cb51290ff57f065fce8550665b5063955bcaec1bf33382470728d59c1bad661663077e4ff01ba33b1eda5309057230069a81ca0231001cbe 0x13ad0703b206ff81d2a00ecb530767ad52810e0072f80141bff065c47070cca72d0748c1a6d0759cc06d3af0b917b1720669c1af71ef5654e14a516fecafb5b052c97c9ba01ce6067a81ca81e4d9ea74a041cbb94ca53a041ca423b1603ab06e804fc8d00076f0600a8533041bfa065b0036ea0c1070b419b90673a906fd41d2117516b0075322047e45881ca60d96208052e5bcc18fd23f0019b6076a430643a60b017216932806be0197e53c47c166feca539057a41cbd067841c7f229069bc8dc4fd3a400623a40ae17016706fb99071e0806cd01ab46281d18c1be4101c260eba548051ec7d019b3771a53b30b041ce6276001beb158e4446006ef41c7f7ce841bed073e45b458ce941961475070f43073942065d419296e32612752620e1005b058c46240d0fc1be0541c740aa06fb01cf8162070989907c49ac006fa41beb073dc5ac584e8c193f473070ec5883621090f81bb162306efc2a5ef50a49a81971263001be862e06ab9c37e06fa81cf616a1607ea76c4763a2064f81ab04727b2070e8f950a01972012071c5b37d06fa41cf516913f06f9c943c078e5fa5c8c1e20077f01abd67d7f147313d064f51c5ac4406aad89765facec17ee0709802a0c84106ae4182346d06acc1a296ad001be416660de81e3672067a47013a064e91b81c367e6074ec1be6073c84f1ce1932cca81) (cond (Nat.blt j 22) 0x10ae3f0693a0fd019b04e4072b01dff00b7533041b03e45065dd9949ca0ee946810748802610d810739c260c420127227047b001c35070dc1d631b71ad0a93eb5538cfbc19ab4bf0729c197d06826a3f7462060d41ce5425874b53b057e81d22001d25070d41d611b51ab0a73e94d384fb461003fa94c142d3e3070c819a84bc0729019a20651ab1220f862862606ca81b34073d81d20073f1d915d9ea84a048d01ce126d065bc98499400a43e60f0070c367a95281527073cc3d40076883b802a550c1072cc02e54cc1070b01c2e074e86b8690280f88c4ba3e6066892d81c7e7c1cba429531a04823b2a516e101cbf2a1873ba1b049c90a5cc6815216f5001c28070a81d361aa1a007c3be212d8f88197e4b2071e83a052382a216b060f9b072d818b606cda1c6e82c1078941cbf07a8c1afd763074c401cc40c126446a1f526543cb51a053f40071a17072c818b200c974504025d0881070881c24074c06905e81d8ee024b03bc065e12b01c74065a89890bc19602370140753b70708c1d2f1a31790709c19793c1a75070ed2735074ac9723072d48fc1bab081caf062bc5ac18654e91f0001cf207098197820ec58901e25073a8ce436a10a01069ccd070e50733074a5c841cb323d06ffd5e41961070841d2d1a1177075bc196f481cced441ee1ef0619f67ae128194cb73a041ce1001cee 0x50825fb6d681fedb319040693077cc1a31072d7fb6d4e415bc0eca7680418a3065ad6f7fb6cc241520ca4db3b041cbf97eca4a04023ed50864106fc01b26277061b8193a075e13a12f400cc6690046ae009067dc0259f00201db44e7007076c91c001c1db200cb952040181cb7006076a80181c7f005072a00101cef003076880081da300307a8400000fc1001c6e071b01d7a1ee1e40e042206c4fa066d040819aa2ed3ec42e2ba065a00078c8312b0f3071ac1c6d075e47b478c2fd0841ad3e509419e14f5141cbd07e2e52a400ba5320419f41ad073e9d8818aa2a42b21b25641ba001e301290f1071a41c6b075dc7ac7842f4ffc1a53dd08c19bf4f30c1cbb07c1023e906f53106e2e37357a7073dc1b771ac061075cc6cc187f0601b4073f4a9c0078bc1da31280f0071a01c6a075d87a87802f0ff81a13d908819be4f20cb85480402e14cc1072e019b6078ac1e5947c5d406ab0df650ad46c11402e1d1412a1067073d10a14c6810749c365082012aa2042a106680e001d7c071841c63075bc78c6e42d4fdc1853bcfec19b74eb072cc1e263c1aa73785124772419b307412123107ab436e0ca0110c1c197e66c27994ba53a044073bcad909d4c281001c3d070fc1d6b1bf1b50b13f3753acfdc19b34e7072bc3f49b49f19a49d826108201073b109d44281001c3a070f01d681bc1b2)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x7fb4c4241069e01ef94f5461421530b0550b4c6c1560ba7d54b065b2e8a814b6ba2d31b0419f300280285bb8206b1d8a9b8800a006c9c1fc299bb41f673e8120076841da50d0e81df7077b419fd137294c2410608819ac068801b7a066e8774007e07d0a46eb153b01a7b06b841cff07106c218ac9001b2407d07c0a307d903f41da26ea6819603e5075f840669019a6b54db1b0566297ff06f066a460728470689d0d81df3001e81ec1d4284037294c107a8819118c1b85e989f2bb6d681ed8fb5b07b6bed6c10eda868041881d2f07be72976cec17a2077c0c07cd81d76075ea1d36cec1076ce5fb6928110bac18b84ee52e077a01dea0668001d08081071dd50ac42c1067f0f10007606a00fedb50448c5cc1ba4361cf6c6c1a42db1b042062e818bc52807790197a067e01c72001b10ae90f6c6c14ea065e149800690704e818716e200076b01af006306906806f6b6008543505ae41ef021ac473b02f34b7294c64100dba55057bdfac1ce76a707785391d294ca81ca5db1b045a3fb6c4241001881859fecb53905aa9ab81f22075881d6607acc47e4dca74390438cf2260628c1cfb4293b7fecb31904079575aac1d7d442e372bed6c1ec8fb5b041cf72403ee95410eca868054c41ce9302062ac18a9241db15e3066ec1c21001ae061f075e08f37290c64124196507694fcb6d508641 0x41d42b40372954172b075d4cf01c01b49075cf6e9086410ac0bb73a06907090307006b06a425310a041afb523068fc006b8032ea060100a8211041a3e0982108053fc1f7dba7d32b041f77003c03a82e02d80372d4414b2732001e2b0e706dbc3b83b08a81b3d52306d8c1b3f4e4075a5207cd436e5fb7168163a075d95ad6f81b6c001b6d0e80e30ec06d841d675214e22825a1067b4d235182c800e506db01e280e70e20eb241b60075982cd9c889cf52042d077993841b3c072d076fe004210304986e9504241067a81e30204fed85390482c1d7b975db3b0500b1078b08fc1a3c00399bcd9941b653400bf078882f81b660e30e50e16f822107807d9d506cd13e81b3a072b81b364275630d85428041d3f076fd8c42b0866b07cad10ed9628044078a95e08e830e96218045001dfe0e152552906606bf8d56b07898b062c01d74073b89762001dfd0e006cd41d3b06ef55b419e10678c8a6e94c42410a556e7a0001dfb0be1fafedb439048d03075c0607888ec959c02d4c0c10630a6002efb7eea281ed8fa5b052a1ce81ce6001df50b84fc87da42a061f6d0a81feda439048c58b81fdde800ae0b406eec1f6256b96cb42a065b294a8177507807c1fe22e2f7002b82c42ac1f33074b818c1d2400fec94041d3929bcc1eac06de72d7b4ec1071901dc19b23340753108041d29077d41da9) (cond (Nat.blt j 26) 0x17e60edb868041b69db87439041e26001ea516213b1680667257e15ac06df45a81ead3daf5eaca101ef906ce4032e1541581f397e206f83b6fea2c16b740183758007a881be613f165354ec1f315a906de81ee007889ca0b25bfa4210905ccc1cf700fa5450545ee062b81834075d9dc04a02affb6e8241edbfa3b041df4069c21f6cca81004b84e41bbc00da84505ea76908424100cb857061ee90a81077e00079dc4cc4e84d04b41e7f61ecc1ba96b7a542109055f44ec1f3506df81834060904861ed50a81064d41d6f077d43b6dda011dac01ba000da543041b75101bb306394e7a17b1074fcae0f00fd535041dea07693b23f56c1032fb6a28107684424ad01de7004c7fb68c2412c6001e6c0ff573075f83b2dda01feca43907fb28c2416b7421a30b041b742a5ecfda8a041dbf003f01ba6062e1e901d32cb8ed5b07b2bf4ec1075d801260f6241c9ac6df690a810cb72180400f707ce0406c80032e954100a7533041c6c06fa81cb606890dcc19605b607998fd8007cc83f04803e43e802e94dc16c5dd27660a0202cc1ec297fb694e4119c0c1d790e60e40e83da95a85c9c193b0a373952b4b2a74b31b041e6e079901aa0067f91bc006b9d5902064e52c14a41e6d06c841a73003d5cb850705b0067f81b205280699019ec1b6e8c4241003c81f2b0ed0f30f9545c4c76007f (cond (Nat.blt j 27) 0x56bcf47542a310a041bfd06aae5b2d4a8196c852a043078fc49d9fffb2e8e41070b1ca18cc01b407cbc1a05e53b52d31b072ebb4ec1126006906a86ac6c468c6bd60af76e07cb018f8063d8b981841f26dca320904a37848194c4201281da011fc8866c00edba5059941fc187d63f6fb0edc768058ac1f7b062f01fe8005fc6b02a8182506fc4187796b542a041f01ce0da54219041faa97eda5a059e01e32005ec6886a018ef07bf4af4028c814100a3101041d770a1adfa598d8f46061dc1dc1cbb00da313043e4182c0d88dbe1acbb2ff6ac1005f41c20063b99c9d981e2c07297ecb5a04017100db75505bbc1a97f81f72063ac1fbd005e45fc1ef40053205041ef90719c67e162d071f41a23071cdfa41c2b2058dbb41e27339667dc8531904007ec05d85bc5f01e9ce41ef707e91fbc5f9fd402e99541306069f81af2363071900294c4c10053105043a5882017bb070fc1f64062fd89c19fd071b7fb6e864113c005d85a41a7707bc41ff8181c3d074a4a742a31b041a62541a30b041e6f7ef068fc1b7306bdc1e3107b941ba3862a31b04a00ba86004006fc85901ff3062d018b2078b959c1b70071f1fb0016a07ab45b01bf11701630ae0054303041b5cb01eea07dddf89fa01eb66240ae5e9d084241564079a4746306b8d7e01ff0062bc1d21fedba3905c868c2c106aa61ae9ca81 0x176b078846c85d32b0401f6070ec1d46ec196d534cac1074880078ac1e2706395d8c6e4ebc26148601079f321768ec185cb32a05ae818740078c79c7b87c07a81f3900fedb30428c2bbfb6e8a4132d064bc19b96ae078a538c1e2106bf4907ccca0aedb8fa3b065f6cca810ad97db85a04cbc1e7e064d83fc4cc183600dc851040071a86f078c7a41c2e0e81eb06ed8196207d9002dd5001201f3100b542304c9428ba12c3b0075e8192e3260a2919d9a9c1e22078b81dfe077e952e0ca81062dc03e94d41062b9ea01930060c030a41af5e432506bd0e841f2a0d85318042944b01e7701cc86a0df81e6c37fdc85309041d396ab001c621bb0bf77e1e3201d760609025b70c01b31e03a9075cc192707cd41f3b1a467d076c41a81aff3ef72f37b006e46c86fc2f5df078463a8075c81926075d0182207ce8266e072f81a64072d18f41a5cb801b11ae070fc6e86e06f94801eb90bc77b1e014e9c1d71075cc182100cb755044881f38060d81dbe0c3ec2060a02881e7a66606b919c83f01fa907666706ba01d7e07c1a2006d86f01c39070d4192707fe5dfddc41fae0770af702ac18ad0ad006b86d46d06ec6b46e4192207cc0bc1467230694187e66c7283d8e41fa9063a81ff6001ef7070ec6b46d06dc2e1ddc18335fe06fbdf96ba42a04906eb01cf6072801d6c067a0ee82bc1f2c)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x48a8c84006123923f061c9ff01ebc07ea14edbfc1f99079c19e018a615a9c306ee01fb65701cd241a6e934cac106c07ae4bfc8a007c8dc8d88f41fa65396fd065801c681c1ef2061e81a46069bb23b6d6812262fd2fc53b06eec1fb3001c6c068a94c01fa0008a9c23423307a07e8dbe8e079e41f390a2e81e750756418a57f7341eb707a8428bc3f52d9cc18a11b606ecc1fb1094bda881f7f068a406c8c88e46fc1fa25356f91c3065ca5d32b05e9d4dc888be40228079881e60ca5ed3b07b2ff4ec10feca88040548b48cd5915f5bcce8e932cca815321715310608f6d4842412f21b31fb008a48c08a81e61078f46dbb6becec1061d9e9818f4007f9022c22722822e06e6ee1300799c02dd4dc1079b01f2c57707dd01e7407dd8036e8c4100dca33059ac3b721a01c87da3b04037214c1c85db3b041864748532a0401d0848107da81a6487da32a0729768ec107ad8186a16b63c062901e300041fc6e207dac1a3b078ec1e39065b418eb7e50030a2bc00828bf007c87e428bc067c81926074c00781f7906fac19770718c3f488163c1f67079942004075d0233c078d018ee76c1e23b807a98c6e6007e41c610e10fb54ba52a041dae18fc01ea416c6e86e406711db81e24245001c7b1f7070fc2fc1eb74d43384f6521ba0b04ce41b2807cf866a406fb0407a885a9b99b881972ebf4ec1 0x1cbeda5a041822060805a018b007cd150a8c2c146b06095d2d4868112c07eda1ad4868106a941feb06fcc007527326d2418b60a1bc8ec1eee0b3733064c81ea4078a190cb07bc018a66bb46c75606da9691a801fea071e01bec009c81d09849b02c81fbb7322018b5064f41ea906aac286e23a07bb4032d4d412428a811cc802a108c1081eed0628d1a53680073c08fc1c49889a42bc1fb872f1418b2064e81ea606aa018ea07ad828a642a071b818a4009854405cbe12e8ca8166b071b818a646a101a7c461141c6a07881d2e94a81461001b41cec23b26b2650c2adcadf07aa81f6a0a3ac1ea607ac81fb4072c159c2981a818b613007ca0846866909742180419ad07a8c1a79069ed0f818a768cac196f0eb0a39c8d01ee51341ff068fc182743f077f4006b2380a972907ac21294ca8106a9dca40210850107eb028b700874130401d08401008d01989888d48f88f49902901fad724601ea307d8c28e4079fc1fc18c18af067060857166079f41ee15605ae07eacb19b5ed6a40c1e75159f59981c67062ace061fc1c0d1f907afc8b8c94c9158c1b3907eed9c41be3a74b32b04006426023c26223b656b01fa97220a2fc7a199018a9079bc19275372becec10b907ba9ca8006223123a2392605e97fd07af41fa953c5aa07e9dc801e716796620629ca1bc06c241bb91f507edc1ebb53f) (cond (Nat.blt j 31) 0x124fe81ffb06becc06bd41f7307dc46060fc4b81931074bc5c4680207bb46981aef07ffc00b52a84ca9512b50a6981bba07ed0293507bc07205061806c81b6c0a6901ffa2c1f7007dc8183e064c01d2e17017fb7d832a048247cedf68ca81066a01ee6060cbb63e8ec100a84aa8f2a40b11429a0187c029a20c407fd81af0634064a81d20060b8707db81b68073f01cfa066901ee8086805fc1f2007fe86a1a07d981eba4331ab00aa42c0ac0a80e2aa2a30a5fc29a175b531a0401d4840107fcc1aed6310649c19a107b945e41ced066b40194848196b532a047ac1cfb060a61ed4ca8107da01d28068e868c18f6064981eb442d1a417707d801efa1780030a29800c1ffe0052a2063ac0149e819f800427b067ec00c9d4ae00081fe16a0002949f49d89f038c1fec76307ba9b6418e6065b8032d4cc107ae41ab106aec18ed063f403214dc140f071f818fa073c11c8907bc0807aab2d7f4ec1ec8fd3b041f340f694842413fe07f8d0805e0ffdfe41f2743976b071f4007f2774c18e0065a02f5cf4407a9803f68d4107a9c03b68d4128287b0f376a07c90027407c26d26a082e81fe3488071dc18f346b73a4018bd065941eb1068ac3060945b41a7b06ccc1e2d46f001ec9b09a49e49cc2e41fe2447071d818f246a7393c18bc065901eb006ac818f40a1d49847ac1da6068aa9534cac1 (cond (Nat.blt j 32) 0x5698016206080033d00edca604033a2ae00cd003fae50100cad5b8033200dca7304007fa003ae5c41002b003f6d541002a803b6d54100ca8ac800a700dba510400a752700bf002a1d0410029802615181001daa52600c843f800a500ba5360400a36a800288ca802f200a84370402f000a84330400a0f003d50d4100283a00d54350400a0e1ea000a0ddcf800a0d802150cc1001d78639003dc0258c901001c0db800a0c801d88441003cd8ec02e03b800292400a750304006517000b98afcf0659c193707c8c287b072f41cab079b428be0658429e106bf41c3d070ec1feb0a0cc307cec6fc4062fc18bb96b742a048a802bd2ea072a4193f1e31b9074a418e50131819e20749018e407cb8307ac0577307df8282e1b6069dbf548424100b84ae8194ae0192e065819a81b2673c0a0b0aa1dc7b2bf56c107a8402be3c1a01d3407ab0576f0a0a800622b72bd3819c9a4507de7721d0e41c87d53b041f27737665064ec1d3107aa61f294a8176b0a09802b12ba06ca52806dc1d29da4f53b04192607c80cf1cd002ad6cac58201ee377800b854104507aa01d3a0085427055925ae14a8172f0a1a87e81d32060f02060d06a81d2407ca86c804d72ba58407afc02e150c106ac0186c074c85d068c021509410a0841a3b068f46a46a12856b402a74d52aa2b70a6a029a606db890975318041ab9 0x1324011a0ebc01e0ecbfd5b0401bc465edbfa5b0401bc065a80432cb7ed5b040430067ac0439067f0043eedbf54b04043cedaf54b04043aed8f54b04042f97dba4a04042d97da54a04042e0699c042d069a0042c069ac042b069b0042a069b40429069d801ab069f4042006a8003ff06a8403fe06a9003fd06a940429edbf53b040427edaf53b040425ed8f53b0403fcca4d53b0403fb96c853a04017d06db0017c06db4017b43500fbe5ae94e8100fb65ae14e8100fca5b21ca8100fc0d9403ef36300fb8186d00fb65b210a8100fad2b403e396ba72a0403e196ba52a0403bf234005a01be60059cef498003bc4fe005981beb005944f401643b913b0058c1878005881be90058612d4ca81004fdd2d4ca8100ec81be800ec81c2500eb210e946c100ea999c0136072f403a8843a50b04012f832a50b04012d732a50b04012b5e2004a8ca944281004b1a9403affedba5904037d3adfedb7590403ab074e803aa2ad00ea41de8003fcea3fb6d464100e9bfb68c64100e93fb54c64100decd9403a1feda219040378dca7219040376dca42190400f237bfedb509040379feda50904037007be8037626700dd7fb54c24100db0bbc00ea372fed3209040370feda10904036efed51090400e507cfc0364dca51090403692bd00ce44d4036513e00cdcc9c03612a3005943a58ca01002f1fc40161))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x13a30e00a58c2961068bc1f41eff06dedeb7d852a04dbc00650730e11030a584293f068b41ec286f07bf4192e72dd368ec136d0018c1c4388297d0ae842f44f81aad0a28c5cc5f01a31064ac192c076a428650a7a5e0be3390028b81e407817e0c5c803694d01068a45e828e90a4f4192b63b0a79419f70f112b6690050f50f612700eda55041e04a45980369cd011af0e90f50a2f81b41dec0a5f01cbc4330a7901fc29e20a5e018f206fe818e50649c1a7200a43030429a9007947f828b21b0069142aeb0a5d81b029b01a517b66c0711029e20c1dec421750b042979064ec2e08b828bf0a2ec6e41b711340673828f5120072076ac2af7061f001751ab1aa0a0901ff80ff3fe0660a3d018ee3428be006a01de732b122068006b029340a2b81ca807b0acc829760abdc036a0c412c30a79c29bd077c41de90779428790a0f41dad873b50b041ac1ff40fb0628828f007fe80072942b2f0a5cc1e019c60c2b829b90e5063f8283b06606a122063a418bc3f9cbaed5b041a6e0eb001d828bb0a2dc28b373306daee1f54ec106d3f63280a4901cba0f70e30690768a1f6e92813315750a6d418fa0002ea18810aa064881cb70a2cc28af06d941a9b0a486e9354ec10a3a03cc1955c81d7e32e063dc29b20028e90ecb8680403b2e1010a3fc6981801fe917c076e429b10a6063f828af06d840469 0x10c3dc282ec84d53b041be50a7f41ab5006b32ebf56c1eb8fd5b0419b20a5f81ea401244b215b8946c14045056d0fc0a8a01d281f1065e029600b00773ed0a0a00354c8c10ef07c171ca4ed3b045e8038d0b656a0f91f40a8941d2507dcc1ef5072e690b546c1085c85ac4b81bb6072f8030b00742130559c025d09010a8841d2107bc41cb51604a80b20ae0ae9440f597ed53a041a428200a4a87d801481d5903cc282f0ae8c025cc90106fd8025d49010ee32f6bac8eda5a04cbc1d4296c0a5801a64066800081fb9003175002175013143b68ca010ad9428eb077b403690d41064b01aa007e16e0a0c029c2d8036951410a3e4b00f1a812517707f1428f80a3d028f01b51b31b10a10a507417f0a6e04dc18eb1e10fb077a81dfe0a6b82fc29f60b116b063bc5a47b82801c2c0a7981aa80c19390a7d0eb0ab07f42962068ba4f53b041ec1aad06dd44801caf3780030a3d828f212317507d0a3b86bc1c829b6063a46cc1fc5f44d43e429ac346981de81bf077f029f4063b459c7b01f81c2a0af1ab0f70a31b10f50a78029be06a901d0296a0a5803b60ca0119e3631320fe5b174012117307b2c6e029aa0ad181b7e00da5350403694dc113107f43f073a06b46ec29a40a7b81df80709829f0064cc39418fe0f10dba8680429bb0fa069fccfc2965b87d54b0400e3187c028ab0670c29eb) (cond (Nat.blt j 36) 0x47910b01df40aeb90d091a200d5313057ebf54c42410e21bb1b80bd0f20a5d818660630a7f84c01ca0066e01e2a001bc1c03bc30a5f50b02bb707bb45065a87d48881d6d075941d6b0a8dc192f4310a9cc2b7207edc707a8c2b6e074cc6e11e42bbd0a3fc2a2107a9c1dbf0020a5f03b88942d48841d6c0a8d8192e0adc51e07d40241b41b879c29bd0e21fc0ed1741a61791ee0aacc1db1872b51b04187b0ee0aea02a6e061890b92a02bba0a7e829fe0f2071f01dbc0659c32ea0a0182a531a045e830a88819280e00759a0a90c6810a3d42a6d07a840069a42b50b0420a98419af0758c49c3e00078817ec19270a9a81e7e001981948982a3d5a27019ad074f44c5d22322c085c47982d069028650f60fd072c45a97e438400650645a113022b6dc073f8297254e1829a097edb4a0430ec641fa91a206fcc1bed072b41cf5b42d51b045906a0006112a12d073ec7e9bd45885bc6941be1b42da1b041caa00181f255f04ac28670aeeda070bc4a02bbd0a8d46d836f46f30b0ec8fa5b045b019ba0a698ba4079d1b41c6c95e82a35074d41f25073a4029084c116f4d4128073d87f419a40e10e50bafeca519048a41e7518036949c11330a0c819b6c87d52b043e81be90a68723b2d2810185d5d048c283f0aecd2071941cf11f8065fd10e007df41e711301c29731ae066cffb2e9641 (cond (Nat.blt j 37) 0x10af2680a19c2bfd0a9842a7b4ea1028610a58c28391390fe06bac1b429ff06bc4fe4207a8c6c01ebd17e0aacc07029321f25a3b43da1b041ee5075ac2ab1002b42b02a78181e66067d06845e81c3c0a2b06b45ac3ec7c01a81b40641f732621b622c10226414283d0a0ac1db90a0e44d42a7706b9c8d829fb3b606bb47bcfd46b01ea317a0aabc0602ac2a86d44bc4cc1d7a23907fc03aff5508641072e41dff0a6ac2a75067c49dc5c54a07800588fc81c2261072e04c42a7407fb8e002a07e4513e0a7dc4175067bc6842931da53109042e14ca0106b8400a40afe028a80a1881ae012e002902a6f078f48b819eb171076cc28a71a43ae1e70101ad2230a0d05e42822076c04b01fe80a9b84ac8b48ec283006af8eb429f21e606b901e761a33ec07ac05c42aa600284f1ac2222380a0e48f02a690087433044a88a42ba10ada8607f984a48e42076b8282e06af0eac29f01e406b881e741a13ea07ab85bc2aa401b0a00a99c8a02b69728431a041e380aa8019e64ba16c168da542090550a842c1076b0e9c780007a07c197246988c802948541081e34067885a04f84e058028721af0bb4f60a5f09a001c6901deb1ab07ff43f84893e099c2e8297b002a7c0a9c81eb0078c829280020fe00407af800c1ef50020aa8803c1cc1d029a30e80f32221c29a107bc50c090aeedffc6176e90c641 0x400c2781e360030ad0a68c00c907cd800c607bc400860a6c000869000a844530294292c0e507b9928002e9d881003381f26003341eb1003610c80083d81a3d018143d02882c14746f3f69086410c283907cb41e67069bc6bf21f692c100c0f12024571bf0a3e46906ec5e89f9e986f05882d028b9069b42a3937c003401a72003201b7b0025c1b7c0030ee201ec5343b4a90207a9c1a351bb1b70a3d428e51a726c0ba0bc069ac5d82a3906cbcfdc007a10c0ec0a1f8287017626b0b906a882ec1a6a175067f42a3806cb8fd801c68402898402498402500eb7428040208d8020d0e9742804018a0e973280401029fd00323d0020acf800c7200081ac1fa5001982f4206a2760a9f06c819bb1611650a0c01b64068901e361e7079d81943f42860076e029be22a2aa0020a9b40082c280020b90a1c400620b80660aeec2a661600aa809d419e307ca81ffe1391617f23e212c13a062bc6ac293c1b9002dc1941902e018c286f0b0942a693461602660a3a41ffd1bc0739c1e270aa8e5fb552810740c19fe079c10c6942c11ac07bb42a7b0aae41b3f66a0a8943ec388ffc00707c2d01e280aad86a46885e028ae72a510a041c631f9172072009ac0369504142f1251330c5a0283107dec2b340a7fcb0fcb74d53b050b40))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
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
