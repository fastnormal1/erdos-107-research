import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,false),(2220,false)],[(1930,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x429d94201004f42a1d02010049c1d950201004e42a1cc2010048c1d94c201004d42a1c8201003fc1d948201004c42a1c4201002ac03fb6d41002a403fb6cc10021800a62803b72d0100800edca40400e400dcb930403c0372a44100000013c100edc840400fe00dca8504008a003ec1ec032ea081002e0036e608100600ea984040103d4032a61010000000fc100ba98404007000cba720400ef00ea8740400ed00ba8700400ae00b98750400ac00b98730400aa0e700a987104006100edb65040240366184100700b98650404402e5d94100f00b976104006307e00987650405403b6d541001d4036e550100500b98550401802e5d441001a81d00261d541002200067071009875304007800a765404007600a76500400740097654040000007f0403b6d14100000017c100cba420400a000a874404007e00a874204010021d91c100000003c1008764504040021d51410018401d9518101f00765440407401d95081001bc02a1cd01001b402a1cc8100e009873304000000af04021d4d410120076536040000008f04036e49010018402a1c88100000007c100987250402001d9488101a00a87120401001d945810000000bc10076512040400148414100e0052101040300108414100a0042103040200108404100600321050401000c840c10000002fc1003210104000000df04000033c1 (cond (Nat.blt j 2) 0x40274f642109040272b642109040270964210904026ef54210904026cd54210904026ab5421090402686542109040266fb32109040264eb32109040262cb32109040260f93210904023eb93210904023cf63210904023ad632109040238b6321090402369632109040234f532109040232b532109040230653210904022ef43210904022cb43210904022a9432109040228643210904022654321090401270fedca80401250edc9880401230fedc780401210edca780400ff0edc8780401fd0fea8780401fb0eda8780400f90edca680400f70edca580400f50edc6580400e90cb96580401bd0ed76580401bb0ea76580400ed0fedc480400eb0edca480400e90edc8480400bd0cb98480400e50edc7480401a10db97480400b70cb97480401bf0ea87480400bd0edc6480400b10cb96480400af0cb95480401a30b765480401a10a765480400a90cb98380401b10ea87380400a50cb95380401790a765380400ab0edc4380401670db943804007d0cb94380401a50a8743804016f07654380400770cb98280400750cb97280400730cb95280401670b765280401650a765280401770a8742804016107654280401730a8732804013d076532804016f0ea87180401390a7651804016b0a8741804013507654180401670a8731804013107653180401630a8721804012d076521804012b 0x6ea590a4100bbee6190a4100cbcdaa61d90a4100bd6e6150a4100cf0d9a61d50a4100b9e61950a4100beffb6cca4100d82e61cca4100b86e618ca4100ba6e614ca4100cc0cea61d4ca4100ce261d0ca4100ae66190ca4100bb7fb6d864100baffb6d464100c98cc2e61d464100cbae61d064100cb2e61cc64100b8ffb6d824100b87fb6d424100bf0c9ae61d424100af7b6d9424100a96e619424100ae7fb6d024100bfae61d024100b84bf261d9024100a9ee615024100bb8be261d5024100abffb6cc24100bd2e61cc241008ceea58c2410089372d4c241009eee614c24100b88bb261d4c24100a8ffb6c824100ba2e61c8241007eb72d88241009f7b6d48241009bee614824100ad8b8261d48241007cb72d08241007c372cc8241007eeea4c8241009c7fb6c424100ab0ada61d4424100bbbfb48424100bb3fac8424100ba89a7b6c8424100ba37248424100b9bee48424100b92e608424100b8ae9c8424100b82e5c8424100af8a9261c8424100af3f588424100aebed88424100ae2e588424100adbf548424100ad3b548424100acb7148424100ac3ed48424100abbad48424100ab2e548424100aa87f66148424100aa09921d48424100a9bd948424100a931948424100a8ad948424100a8259484241009fbed084241009f3ad084241009ebe5084241009e2e5084241009da61084241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40478875b21b0404764a0875961b04047447e875921b04047c874921b04047a873921b040478879541a040476879521a04046a758421a04047b437651a040479427651a040477327651a040462875b60b0404a4921b60b0404a2721b60b0404a0521b60b04047e421b60b04047c321b60b04047a621b50b040478421b50b040476321b50b040474621b40b040472521b40b040470621b30b04046e521b30b04046c921b20b040430873960b040468721960b040466521960b040464421750b040462321750b040460421730b04043e321720b04042b417650a040429317650a040427438217650a040436217540a040434217630a040432217530a040430217430a04042e421650b04042c321650b04042a521640b040428521630b040426321540b040424421530b040422215430a040420215420a04037dfedb76904037bfedb7590403b63e0fb987590403b43beeb98759040375fedb659040373fedb64904037d3b8b98764904036ffedb5490403aa3b4b987549040335b986549040369fedb6390403733aeb987639040365fedb5390403a03aab98753904032bb98653904033ffedb4390403a4b98743904032fb9854390403763a09875439040337fedb629040335fedb52904032afb9752904036e378b98752904032fedb65290402f7b98652904032bfedb429040370b9874290402af 0x1016ba1d6d92c1016da61ed52c1016a96d21d6592c1016ca1e595281015a7b6fd8ec10159fb6fd4ec101597b6fd0ec1016821d76cec10168e1f6e4e8101685d76e4e81013b2a5b2cec1012d6972e4e81012ce932e4e81016eaa3194e81016e2a3150e81015ea61ee4ec1015ba1d6e4ec1015da61ed8ec1015aa1d6d8ec1015ca61ed4ec1015c261ed0ec1012bea56d0ec1013e6616d0ec1015821d6d0ec1014f95a21d658ec10159a1d258ec1015921d254ec1014e158a1d650ec1015821e594e81014fa1e590e81014f21e550e81014c1d6190e81014ba1d76cac1011faa572cac1015c2a1b24ac1015baa1324ac1015b2a1b14ac1015aaa3250a81011b6a56d8ac1014821d6d8ac1011a6a52d8ac10149a61ed4ac101196a5ad4ac10148a61ed0ac1012b6616d0ac1013d21d6d0ac1013f261eccac1010eea5accac101296616ccac1013b13da1d658ac1013d21d258ac1011fe15258ac1013c21ce58ac1013ba1d254ac1011be19254ac1013aa1ce54ac1012f93a21d650ac1011a619650ac1013921ce50ac1012e138a1d64cac10118e1964cac1012fa1d24cac1012f21e594a81012ea1e590a81012e21e550a81012da1e58ca81012d21e54ca81012ca1e50ca8101181d650ca8101291d6190a8101289d618ca81012cd0dd94a81011fa1d7486c1011f21d6d86c10129261ec86c1) (cond (Nat.blt j 6) 0x58bd3b71f659281c7d965a06e590ca41b965309042a190e010a8653804d84bec1d90860157447c01385d2ed5d44b29f6dac10fca738059e44cc4e403f29d015fc5f80fca72804ffc3f1c86016a21aa0feb93805d7d00fed98804bc0be98812f81d4c860156f47f4a54794b12fbc7d932a042a58ca010754328042a195201d9feb3a0765bacec1b965439043f65960100298c898ad4f829d4860143100290c88dd0036d95415a12793b3571171002881b963203725a02783b2570170016f32bfae68101abb2bfb628101ab32bb66281019a5aab2b6e6281016a6a3b71a810169e9fb71a81016c32a76dac101a8b2a36dac1017cf25f6dac10189f21f6dac10189598261f6dac1018e7236e5a81018df1f6e5a81017fd8ea61f2dac1015ad9d2a32e5a81015a69f2e5a810159d7e61f2e5a81017afb6fd96c101782e5fd96c1019ab2a36d6c1016f325f6d6c10188321f6d6c1017f98a261f6d6c1017f321f656c1016d325f596c1017e321f596c1017ef1f6e5681017e57d21f6e5681017ca1f6d9681017c21f659681014ae9f2e5681014a57b21f2e5681017a97d261ed96c1016afb6fd92c1016a7b6fd52c1014add7b712810178a1d76d2c101795db6e528101892a1b2d2c1016f21d72d2c1013de9f2e5281013d6972e5281017f2a3195281016d21d6e52c1016f261ed92c1013eea56d92c1 0x13a25a048f3bc3a837e63a6365fc63246cfeb5209051850d448402a151012c2a10ca0121d2a14e810740bad86eb5b044076321805b3ecc4d863a0404603245300087324046d4006f0087430054b46cc053a0b63725ec3b0302b42f8db1a814f89e96f0ed05b93d01e431d086013b7072076074002d02ac2f0db8de19f81d8292596d0ec1b965329042941f82854b800b10a80b93f967b6275f9007520004c82e59482413fb1000ae0a50b612800b6523047d42a194a015f43f82fc014bc2ac2901d83ed9650905c2fa1f25f201a8d9e5452d0a90a007e06e0af0b10a207412336d5673553c2a594e01352b802d94d41387f4a3ad0a85418054654b21b05246100eb325041d802618cc10714f306f68310c86013b474a863a0713614e815b617acac107b019e14881f81d42980261944100a8654043d82882a594a014a10a85218047a0600b65450440720643330754208047feb4209052b481c04fa07606d06b6c1f01bc1843c0c98cc01c0e79c31b9db81ad1a8c9807886f85c8d810d0f0b6128693b0d2c80a9654806d950ca410a8543804de41d5086014a847e0a964280765bad2c103b6594a41d96eb5b056dd19c04f006c2fc066063061443f29d20167833545aa459cf4e107432180526b41b20fca71805ae88cd09c036d49410a837a0a8530804e3b70fc7408043f8eb83f1d420106d2fb))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x100b95370509d38498d6c56ac2d84c42b8edd6f44bd59daa44c03a0acd0b7ed950e414ec46c5a200a8542072176cec10eda548043b215201101dbb67ecec1065a5d932a04198013706206bd96fb3b041a4012e13d442c029c207e001cc2a44b44f900f84306a052e3f266c6e2428c86db5b044ec2b919c5d44a83e84b8facfd5bfc1e91943b218e0117b67ed6c113106506b0647600761eb5710f6435d96fb5b043a43cc3b6592010f001ac41b5c9849c4e0a0f242a67a52c3ec666009542505a9d2ec4903d11ecdfc329c86014600a142016e3bc0631625b46b5064a7d952a072b65528106373906f1e40e356a43a852a04329086010eda4380693654a8101aa0190ed43f9c13b5ad6ae741e8fe459d0e402a14c810eda538042a14c6010f90e912a12c6b00fd17e3be6ee6fa0086533040194c941071fb653290594ed0ac1b6532090594ec86c10ee5244bc00b6543042942932176cac100b95470529c3b214e0135d07432080429829cffc2a14a54bd48c2a470ed9658072b659681ed9fb4b0432948201a5d942a04043fb659241d96fb4b043bfb3f662810feca7804066f2d0d8329d420137b0e400dcb63044815c99cfb6bee6c10e40eda748043b29d201a7d965a0439bb67edac1003662002663015b15a0390ee84f82ec3a9a0c2881a831d486014e901599506d0e20b90b70a7 (cond (Nat.blt j 9) 0x101d843f5ba1bd8ca12c9599407c66a46e1b70f51f46667670f66701b54767aa7b64be4aa27827c1775fec96db5b07ed50ca41b9543290468194bfa7c954a069f25928100dc95307727ed6c11780a70764308045e550ec82c100da865054ea9936cac1964db2b043a990e015e9fb65a816ac6600ea7208052fd200a7324071936cac1a7c643a04072e0ea06963743b1a40e21e16337340e363d4634674714f57773f36e52ab2a92a52a16296235f717c6e74734c5b468108db8c3619520117c6f443000da86704bf45b92dd7b69976cec1965db3b0403ed8d410ea654807b63edac12129029d08601a7c654a071976cec16711a564c932a058c3727ecec1eafdc6a0400bc66b0ed874806a3b65a8187d932a0418806fc0b81f57ff4e33e16b32775f16b5b653109050f829d4ca014332775f51682715e94617fb5588c5c02b86b57fc5ca9f25968100dc9630403725941c96db4b04e34cb5af4faf7194c241fb65309042b43b661201849632a04422d1ff6a50a842180509d4c681007a12b001d48401573463006542506d950c241007542004f899f90d004294e52333bd4fb6b12bb01ba42944fc1f45f17b87890884d83d03e325b6cec10ef57d4730f6654b32b0406e60a23f313c07a1795eb6ec07b13a13e1bf3ff42973b6f10b816d16b12a4371a53c02d4c90113067e0a853280402d94dc1 0x48ccad14c1148613a1740e90ed95480612548681075953db2b072576cac1715003c5bd54acd8dc77907307101ed45c53e02a08803c1bd08ac5a49a1ae88f88b4ab94a9fd17c96e0ff8f7ae2e5c6c82c12e9325c6812c369042010e016b00ed965044c3fb594a4133da4d653a05dc81b01a807ae16a06e73376d060e0dd53fc890588985acc89948dfdc1bcafed9659042ec617e965db2b0505d482815e80a8410806612c86c10059139c1ec5b038db9ddfcfac02d480c1316a8e963db2b0407a51610656f072a060c4db13d93901e05a54d13a07c0381b907ec4e48e1aa87e5fe861f44fe76e3e86205fc292a4c863a0693254e810ee06906a0f0eafdc8a041c03fa9d201004f1e81fa538c1cc7ac5b9d947d84d08cda94d9d3c41852fdc9401d90c014ac7a5134060ac4d5ba8dc14a858c2e9af9fd088028b1936cec100c96460520a432180693194e81a4c963a040258c941b9632090485250a73208045a7d953a0654ec86c10095325056c57bc773d004bc380c5ea009652105cec077112d0ac6b01e71252246761faa4c973a04cdd385ebdf95d84f973b20b048c95c9ddf1976cac10707375e95e587d952a042e801286f16ff7f60a76ab2654e17b53af0074321057c0025948c113b4f7437521a07fb654a4172b0a8431804c5d48281b98432904290c420100c9840069321ce816a3229)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x40372d0c1a65cb4b055c84889e87f43a994e0156926f965db4b0418f86707362a31e12e07322a11300fb7a673a0ea821805894fad1dc9fb4b069f194e8112ac65db4b040060a07915f4c85ab49f41948bcfcd68c3ec58dcc54d49f86f0aedcb4182e1bd7372a0561130131133061bd0edaf48d96b6d95082416191211e00ed854804700da8570557aa23b5a22310754318044661643b21b0660ec86c13b1062f5f951400060856988b89e43b660e0157527513b7292761b42b3725a54db2b043a950e0115806077772b5f7eafdc5a043a9cc2011e9f150e8101fe80372c8c100dc957065536cac1c54db2b042a550e013a63663ac7b8839521a04c5d082810a831080407f11ad2692671a52a46f612c6fa5662ea6762660f90fa394a87e0ef15b03f1091a987ffed950a411a90fedc9fb6b04f815e80372ccc13b55310e123957f72d5ab0075430054da9d32cec10a41f8654db3b0418757aa7365c1c001d50401a4c853a06d95042417d0481991a7ed95a0723b656810660ec874804190ac007e41a03ab5270b722f0ff72323a1782776e926d23c2bd5390a4061b9e8dda5cbd70c9654804fd0365952010096542043ad9981e41ecd0741d7b3ed9482411e6179a8ed95a043b4807b849653a0418c4fc1bdc21ce54868115e81456a417320a0407bb1770754fe0ae2260f66fa23116f26e6e0 0x187db52a043fa9ce015681a16a00a701226e062a419ab6e9066901863369007621005681c803b658a010a4965b40b059f006564c9a8197c0619401d4c8010cb8738041967061d47816cc19ab739652a041903b65ce017403725dc156e5aa52a67e66c0c7542804c9d50681c7db65a042fc01418be007064ac01dec801c18a80077aa0067b10057b20047bd003061fc025e84028be8025ef4021fc001c18210060629c014187500cb9840400c187300cb982040061c88b818bb062c58bd6ad5fcdacba8ba0898c95ddc18782fb2277a11ad7b11653018391a56b956300732100401cc84816f5663631009732504192a1200a83218043cd2c5fcd8b4e9401d0840172a060882a150a01b96540907ed950241a8d965a060e594a812210690018672235aa13a2b21a27702bd1fb2fa76c360062f10c90b97882916889060c11e036194a016e16bd00965430540f200fb655072576d2c1fed9549069f254e8113b0f50a7321804e5ed00183f1fb062d0ce01f07887915e89990a96884c8aa85e9da0ad47ccbc9d915e018a8608b4ac4f0f62300d8653804ab09989b00254c84100532030402d080c16ea6e463e00943250403ed9141c93db2b044c803250c017b6187840372504187d942a069f250e810ed8738042f578001ee060c8ff55ac187b06fb965429048fdae818a632a1b41b66e016c7625ac) (cond (Nat.blt j 13) 0x7ee594e41626063908e9ffae5bd4ec1002a42062f818ba3e05284b22241b662c06388da002e40b70ad0a8062e4efc18f123c00654270522418ee53853c53a0680723790bd0e67a2458b07b46eee590c2410f45291475610764328077250c241a76c94b0400a20053212043886b838406217fb062e4bb4007f0aa0a72bb2818e8233626067f819ed235062c818f6067e1cd819f1062c0ed81bdda1db9600965200418ab1c2dc36594a012b62ab4365ee0b461b80d954b60b0436550a014aced9f65b0419b5062c7d95042410ac0730029cad179dd8418c2b81abb7ee62815e86e40cfe000a00a12b2067908a88b018a97de066d5652706c062f4d0ed87280429883f687db43a05795fbcd8843c8a5952cc2c15ea6ea874db3b0402ad6b462e874b63b0579ce543b60b04ea8e001e418ee2aa58e47b26c009652204187a061f17d80372dcc1066ac18832dcca014fc0cb87280418b11fe6b763100b7431051b17816f994ed02c1953b40b0436d94a010a95328057e0fe8fe16d91d802d500c1f6543090436d50a0137d0018e127d061241872378062a802e5954107628f73b5f74e300dcb530446ac6265742ac061e178002d4c94107fa7cb53a040061701e02c01e86aa9f254a810ea72180406418c1a09d403b66101061a4dbc18a1065d418310a62e596d52c11bee5952415ed061f7abee6281 0x1b96fd5b07ee58ca417e57e9482a5886014c00f6064fc192742d742ddfc53579137064d41a200960d9847b400f50fa0f8331064f8192642c702d9fc120698c1d45068e4ce488818fa5b81fa1f323b065b1ad82e08d87bdfb07f1de0b887c098c00f8065d03dccc03d03ec3e4192542b6c02e594c16a4327063e16d8193c0b47ee407e2932d8e81069801c801d4c941068d4cd402d8c8c16fb00b6325047f07b4037255417e3067e8c90036d4c01a4cb53a069f6d4e81a7ed53a04032d48c172e7bc963b52b057d69f258e81849621a0725b54ac1003903ac3ccc8019ee063d4fec193b068f4bb9651090418f65e02735e2063e8d1818fc060d818384a20d8c98f8192a272681b4994587db32a05c9d7cc00e12fd0f02018f23f8965b50b05572506a87db53a0498400be0ed2fa062a419ea1418ef3f50649d4965b53b0402594cc10660a867dfed9539048f46ec8a48c9cc97d0c0a862a0648800e50e12f64c18ef56b4751c1c419e4063b418bf26a57d63d5fd004321204be9ce96e81a3c17c26a6fc23f0db65480400b50be2f34018ec2a80ed952806a3655281111c05d212594a810639ffb6582412635f05fa002dc2c8bb8384b062e418330639ca8c7e07d829d0ca0106388fa091018f8620965b30b04572769c87d953a051c86f189018e836e00ba82f42d4788021d098122f5fee594241)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x12ab3fe2b02e12af063acaf80379162066f44f84f419a60b6065c8196e4740a40fe060e0cb8f2a1070060c8a8c1964069d0025940c1965b20b042b01f18fdc950907fb6542417bc7b077e27e1e11ecc95db3b043e87b41f69f2d5281065c0187400b543504fe018ab5b7a64cb2b04025909412a03ea0608cfc81d90c6012a03f3b54310904ad55bc192b062fdce1886812b10a7310804a84a88012f36b13e065e019604660760f0060a8f5ae0a8064d819640a72aa07f1c186c062c05c16c820700a47740b9245f4012e12f13d36a075065dc193f4650ef060a4e5ad2a90a70658c1869064d42981f818af00a874104029d0c8100a8436044f8700ca96104029d0d0116a5ac0618929818666786a2065c0ee2e5bd52c10b217687db54a061f6d0a8176b635004a84b772594241c96d54b059f20e590a810019a112133d124126065a819324380680e27fc3dac90a8cd41a6f068b4192679790284899122e232407fc1a6550d95fd9318196410884d580372d4416019f176565fcd8b489dce5886816c00fe33a12d123121064bd0d4194c6af0648d78419670bf7f96c88c323d429069b01f8e06988d8818e90ea1fd1ff725964122400ce0197c0ff12b0fc121064b50cc18ca6ad330064856fc19650bd7f764884b069a81f0c06980d80e0639c19ae068a15fc4f471fc0e8fea96590403ee5941 (cond (Nat.blt j 16) 0x173c53e7ec006542405be44e04b56e60e550a8106b8819be1ba1a100a1b13e2063947561062ac19b90cb8748043b9ba1fa1a9803e0206bc036dd501069d9ef9dd1ce92f802dd44c100b95230418a267833400542130432e1c6010679a1ed50a810068819fd1ac3b917d0679819ae4b40f606ad019b2066903904f8187836e06f2e10b00616ec06790543f630720062e818b60674fa07607e7fa1ee1277e2964b53b05aac3e01dc02d0c941063f07a69f2d0e815fd1bb005f45f85e4ed43c819ae0678819aa4b00e013a061d0da81acaf4afc1e419a05fa301ab6067a81972183b69ce011842b9a7db54a04af3ed50c2412bf0f13637f94362e22f90019f51753b117d201ab06419b86e222407500874350419e500743020419a44aa0ba0a17243a70651c02d909417b776367f643b50b046839621a042a590e015b80019ee3aa16a16e17349af419b5065fd2942d41f1bfce881829f2d9281066d84b818685f0201a3e73e72e06182592d4ac164b532a069d2d4ec100d532504ab95e325b54ec1643b52b057f8ff5b88016706798e885ac59819af0bf065ec197747d0ad12706184cdd82aa079060ee99314ac15e625ad019ac2ab065b019b4066f049ca98f00cb52604aa402d5014100b542504d3e592ccac100b520104183726e76b00cb32505f88a9881f42ab5f82ad062d03a9cca013f43fc 0x41a660075302047a419ed06cbc1ae177d0711b606406d441b6f005321104898b215a1e3f8241922fb9652904b4b167917c063ed2cc980317b266375068e403b6514123d007d01d10b01b2d079067a41b6b06db7fb50424148036d0981a75d41b04e80b881a343702393f701385867157b063ec01f31f01eb00b9650051c4fbc18ff063e43a59bcdd52fcdc801f44251e91ee06d1f11be068b01b2406bb418367e432596d0ac16374bd53d3704e54ad02c1c96d42b0402d949413206f8274076001ae01ed1ec1e41e94201e206806cfcbed3009852105e292e001d484814680c95218042a54860126d6b73680689c19fb36a675069c95cc7faa57b52c1772060b1ee9e9bfb508241a8db65a056f319750ac1652b40b059d0eed7a16a819fe26a2f6001a3a78fd87946fc1aa77635c5f0bc552819e706cddcdc2069fdff5ddc82cc35c1af5736af63d5e93ce1394a8064e40741a391be1b93f51e8736060a818be009542004fb14a7276d9681a7cb65a0429d50a01060a9e895b9cebee59024112f13e1302221fb6375bf13333b735001a3306abd71b83ef1e2730009752304ba4d368067941a7f73b3c5d032d50a01066f81b2e069d9fd1db9d93fb5902416b7964b60b05506d82c15631819f566366117b954b63b07257592c1062fd1eae57d92c11351f987b643a058b4192912900d3e51b1)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1009a098439498d1f49b019722cc068c019f8578576065e0196806cfc1a3e0a76428042a190a015340ab0746e4060b0196e065b01a625ea5e200a5434042950ca01067d819baedfb87a04294c8601b86f94b0594e10ac10cb86580400bb0b80b2064f8006cc91c89941ab6236073009752704025509011418770608dfc5f9c02e580c173c00b96230402e590c17727705ea501a785a66e40a5065913fc29d6b02dc6eca884b02e09fdab99809c819b0001ab00b422e46c23023506bf5ee42b47c82802a41bab4646954d6941ed0d52dc193f06595addad5ae439d4860106e069d9b889109d83069d18f13c1d068379270060a8193827c2a6a65db4b04a90a98a854bceb819bb002c51a48b48c829824a6110b51ec18283b53b8008c48b01b614fa1a84fedc9643904ecc046622a22f437542a0401d50d814f30668c1977066851d5afd7a4ec0f8404630ab22322722ca75cb4b056940372d041062d01b29061c9fb1e06865b432a069d6d0ec13ab63000d43250725b50ec147a4216b8632b40b041d4c8201013cc1a9a8d6dc192d00b9645040069f02807f10c1de41921006521304186c0660db65380418e90666777e75b377f0096427045d05d4981890029d4d0137f239065bc0069dc1ec7dd0cc8990ac2774063f01895a018c9956c06841900069d88847d81e90c88941b37068e401d4c481 0x1001f0af93d8b813e0bac58018599d5a865b125d84e06ff5dfeb942904029d4c81062d52d58ee97619281327263d8eb96a0439c02b72bc13b4f306ed69d7252c10b15ed00dc945042c43b818b0001d04e13c01b342b62b9009652505863e56166c5a87385018ae32463a068f9715dca972192815e1066855c2e59082415716e40ba78c55082811a17a31a0065bdba402b32b106cbcabc4cc1bd3acad13a4ac0af9353d518e9cd10062a8c818d81a3a0eda7580449d8cc18e5397969db6d2c10bc56f237201c2177c965b21b04196b065a41967a64c92b061936cac1864eb2b04fd8600ea866043fa9d60127300a984a8ad53896f42d48c03a9d4601062a7ed86a0478a1976d2c10a865180402b04bd0612a3062e1c9802e508c1061ef21b6d2c12002e5094106df81ae906aec1a7b068e46201b3906da41871062845906f13b08a09a8906485b06441ddd151d4c0749fdca02950860162752a061a5ce4150c860100b94350419e300aa12d49ed9068d01a7606ad81b7900432130418af0a7643804187a0a64218054d9086810a753180418a767f6bee50ca41b9432090697218e811fbeafb97a043fa99601a6ed84a049943b20b0418f03297210e81c84db2b05d91961086811c3b619601516320a0618f6cac100626b4a2516430a0429d4420173373d0648ddfd9fc18e70a843080610f6cac1) (cond (Nat.blt j 20) 0x1071a86d8c0db643804e98ef5299594de83b654e0108c3b20159819e7066b5695906c82c1075410804007080c9ccb0caccb958cf071a01b6a1331353ea0843218041c631af4ae4b05a9a7c865a0403721841070898ed6064acc5d502811e9f6d968111af4ecd952c82c147b06690decdbcebe1d36cac1001c2906c910e4ecd0dd0c5482c1066ac03285392f206d801960063b250ad82c10eb943b62b05cf9d80ea42a50c60177343206bfc03213220b906ef0bdd4d41b3c070d0b009542104026108410a9421804f1344a600a974404e915ec1bff009742304e89abcdbbd95082410065435044d98b436d50e01064d150ad82c100bc41b6f2ef2f452b1732eb2f70af57d0740b5421805a9d9e418a500b96410436d48601061fd4811199844dd1d002e549c1476064e018e6062c84c402e50841a75b42b0439839e0e5086810715b34e86f50708c1b2b377423001be006d9cbb0bd948cba429cc069f95a81b19c95d5a80255086015bb76b73d06a069067066d41bd69018e133732447166766d00c965004325946010c96538041a6e069e061418f66ee6f60a9071072065073a5c643a049b0037190c107900d8647041ec1d0196307a07f07907507d0767b9001fcbb8b913ed5b59e03a01b01ac33c9a500771b07b21af065f9fe9be0196257f5804fa2ed07e06ffccb01ac9a01abee590a41 0x41871541620b04800e844e11ec9215218868118fe1054c8281853db2b04037d0065413058810c81c029d04201132748621a051d321b6cac100de41b2c072c87f82586007e04d16c01a73069e45e81a7500542120401d5094106985ab5fad3b4029d51011fb070230066d0187800dd16b04c0dc01cb106ecc5f03f07f4c06f847f81ba70074322041cac1f8072a9ca81b260a128ff865fbf6543290550d882c1543621b05a9c1a3b7e37e56614e71b71f6067cd50ed8ac1001c6336e36a5a637936f3723f707c065c41ca71f306d8dc941b215ed793c968a9f619681dc964290560819370673e23f95ef26f4e25a17ccd0ed8cd81a5088fbc0367065b9b6bc65ea0fcc036a36636b5a2065b41ba91f30074312041ca6171072887b9c813afd94c4241531620b05950c424167d581c93a81877258824106691ee81c8fbc0367072841c819674233c30626fb06f5002550c01641b6000da4d94d98d8cdb55e8d06ce41f1084ccc1c79084310804fb20e5946813e91bc064b59f48071981b610fa749653a051cc1b240ec974805ec5df4192dc96ed2b0725b6cac10649cb8819f1066ec4fd2e9ff5946c82c1437510a040070b86e4cf55c419c019508415ac064ce0e5906813e00096532041b2d5b53750d9653805bb018001950dc10c18ff954b62b05dc0eec033256a333336060064d429d50e01))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x12019f347b281aa5381a07062ec4069ac7dcdc94066e41bfd073fc0150c841318d419fc070b15a54c6c82c132800f941d8c42012b5963b21b04bf403e7071889997f8f88f941bb76f906994aa2596ccac1069f802cc84c1135067ad1ce9db2cec1301cf6070c01c22007630204192b963b20b053913893e82062e003bc2605f83eb17c06ec5bcc1be306f85ddc4a881eb62d965b92b041aaa066b0d9465360ea743804ac951370bd2ab0d0a0ad02ed50ec86c1069d803bd5f423c062acaa01a77063cdfc41a3b6a7865db2b04023a070d8ed8eed7c81bab6ed965b52b0419a637706ef0dd93e372594a414eb4f927e4f867247e4fc068dd3f40173070ccee0ecd7bcec41ce8675661072c5ba9ca108df53b53c06cdc9632905f85ee59a06060b4182b060bd4b4fcdcec3066857987f518d8f854645eb7e343863f068d50f10f4036a154143347343406cf90d403b05ec3b50a20b67e13fd0630666ebc9db54a04063563a0c4005b4ec97a41c2d3ad072adb918ecff54d45f01d8197c068c17847e18d18e590ec82c107543080400728c1c2a3b93ad5e60bc066c5d941b6162d67f07e0a75418059060d01820069e002e589411777402e4c841065d829d0c601066c419bb7ad43900b9635061d32cec106bb41b2f546321a052a12b0ab0cb44ecac8db65a050e85068fc1a2500b92130402d880c1 0x4183fa43cb2b0610e58ac15650ed8438054fc1b2c06ca0dc1d881a6a84db52a04192d001d3c281da809aec1a8066007291095091088aa10cc96d2b0c57d06fe5773b064068bd2dc8cceb85c81af34b918010c40810ac102b6a1b6cac16f100ea864041acfb45f9484063c072810810bca9108d2a1373716e06bbd0dd8868153c7c1a2a4b24b422e3a906fa9684fadf893fc1d4c4201721b965319054c148c0074cc2061067068c4e001c7b3fc6373fb27f42006fc1cc88d019f6070899b03f836d0c6014528a9972cac1572641a24b965219040195098111ab41c8014c84c106cdddfd5c81c2f00b9437055c81b3e06f8818a25736e45746f657506e880423278630071d06d0fd0b06fa5cad4067fd29d622337e16206b8ced41c35074b52a55bc67fd7fb0710628c02e54d41241b7e06cf01c386374f86614fc6be0853218069d72cec10740ea7548045b4062b071bcfbcff89cc1be472613d06af86477a76cb2b0401d88481070d1388d067e07f0ddceb98f99073ec1bb856f0ed864804ee1ebc1821593b149daed4e81c2f4fa7b133eb953109041c306396b606cb01b3456c00fbcfe49b81c6a6263ea3ed06efdc84a067d51f4c5819bb3ac1f9374417070ac1aa7069b41a8b00b3203048062f05099fd3b91f8bf84070b98dc1b87ac1c9eb018ba56b00fdd8901c6826c3ed3e806ef5bfd5) (cond (Nat.blt j 24) 0x77258c2416a306bb57e54c41bb9533735011a1a94bb41941824072a1bd01caa069f0186e0ee00a963504506bec1abf063cd94acc2c153d00ba9195a891b4a88189bc42061ac306af41a71065f418b93a100894ba5191a851b0a841841820075bd7d5bc0366673006ed17d0182ea96db3b041af506aec18b7065ecdfc046846a67f0769c57d48d4894849941d8c82016610b167b849631a054a18c6c82c152906b8c01ff46667b4644626d3fc1c307fa075a53f93f41de407788e2ca084320805c060ad4854d4b301a695f70618c185ca485260ce9d983ed94c64106be99d949d4914ed4980072f19dd9e10fd184af01a2d3fe37100fdb65041a74068aa54ed86c153b621a054dc1b24c95d62b0401f743e43c2bb673072dd0e81dba4d3d41dbc18290c82010608dfc41d60004321605352c849321a0402e4c8c1068f97b018386fe06ce01b3437c76e069d8fd4193a3683f6010f11859b90e4ad8e7ed070dc1d3c4f110fecef3fb658a41062a0a743962b055a81bf956876d06cc4043642c43266b434071901a41a6248b4ef070806075d41aec06ac82bd4ec30f356c4f2a43b62b054b18c019fd278007b50e10d0ac59a497e82a9063e01d375bd070c81928843921b0461ea0f70f6375067ec186f56406cb402d484c17661801ea072a90bd0b50c4ab999867e55ac074d16e81c2f4e84b20f3 0x10ba06ff019682325758ec12ee012e12d12c9ba42a5ce01de4061a01cb21cd209062c81cec076dc45a40610cb8418041b86b95bd5a829610ed8ac1174069e81b2e3f4061012a92bdb992c42981b01865735077841caf10a146062bc6b15b55a95a55a01c7f7e157206a0c1c215af0a327917316a07a069e41b2d16857106b6e576d8e81009a12bd2ddb9080a473306a0618c1dbf072b401d90c8100a64310402a58cc1062a869e610c424196a431a041970636073a95981dad633632563071d1db80254c90106fc41bed6fb14183f3eb42c06b9589019ad3e1012852b09852a1af52c01f4183c076ad8c55841c722fd071d9ee0e06b901aba069c01a3e065a002e58cc1061e58cd8bc1ce7115a01951953b62b05da819aa06faae57d8ec1060ed0a0ef5880023d4a847d073f5281285291ae41c70068990ca932dce8178906afdcc6d82c1072f81c707b2069a89a818f8077060d8bdc1a38061d01da5254f98ad4ec1c6c072e95c802a10481394fc3b690601953b60b048532b60b07d94c8241a4db53a05ec00234073d11dd1ed1e5ac01c0182f075f802a10c815365588c1cb25316a777c3bc3a25a45f918025d4c41849532a061254c681739531a059c15981cb25340c18ec144e01af2008b91cdaa91d41a81829075e17f81cad52e52d52c255946076c905d4c281417630a057e594ec82c1)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x133c6745f047c5f7060bc3072e40075c53edcb5480dd53d01cec2d2cc1b24073d9694d6734ba47b0c1bf206fb019f8060b92d01cba426743952b057d4072b4f44f268f07298af41cea241dff073d01a478089089419f21e54ad82c16270053201058cc3654c6015ea0b717f060a41cb50bd743921b04025881416271a8013c1c954077f01d28101df30d95218056c11bd6fd1c0072336b493b81dfa0749801d50481077c01ab706084d981be746e5ae5bd0104f0075953a1c853a93b0d841df8074c801d5008100654050402d94141060cc1ab1064941af50739d5d995254ec1071e0ac01da6073d002e1c8c100b7421041aba077bc01d9008100b640504036d900100d6545041824073e81de547d4a8067897cd7d42d17817b0fc16e41954ed88281fed620904289685d25486815af072855f65ced8ac100ce92edbc81d364b94ba4bd072a42c81871574576077801cbb0729c1e08068d41bbb06edc1bb106d3ff7f1062ec1af94781819bd1e932d4a815ef0eda4280610e54ac109df96e11d9f012dc9c8cd92e5bb93842b8186d076f01d01cb707294406edcfec1af500b7603050c5d82c15ea57366056e068bc19d8fc18b5570072841c2706fec19bb0604c186d650e81a25632073dcfbc026f4b64b4071077982ac186a072d09076e58fdce8f28b062d18f86c4c34197c662073d835b4 0x1062c018aa00c874204182f2e76bc073fc19b14e40629c1c29066a4c753a047b87dd9d803bc77453b06dac4074f57b16665070d41c3d070fccf81c33069e40214c941073b81c26074a018ae325543962b041ce106de58ec6d57b803b95355394d9882070f01c30073b018aa1e22a800ee14e41db307f5377705634b7254ca4100cb956040254c8c1401b642630cb5218041b3706ce402d4c84117d06ce888c29d502011a61a52bb23d06081952442c1654921b065950ca41006531306594c4241061898b836cc4201072cc18f500b931704183600b93250402e440c162206f981bba4af863db1b04af003a706e0065321041cfd10223406ca45c07d85e418803a52e106c525070801c261af1b000b9656045b86b49cc0075fd4a8afc1a8e8d489ced4b94981cfa077d81aaa4b406cc81e29074f81d2437b6af5b37c1cb6201b6206ce01aee2ed0679853c1d666b2068901a3e53007082136dca81074a402dcc941060e828929d8883de10e5cac1014881b2e0053207042a54c2010ad079c0193a5f05e1013edcd149c18d8072bc1e28073f41c87a41e2b074dd31c6157d9d3254e810c95318057ec1cbb7a24f10619dccd9e0196d4a006f97ee5882411aa1b3632013e5f33e5be76f06ec404fa4f8781e26074c8e077f4ccd6eccf57a96b003764f74f572e521073dc1ced06fdc1bf306fb41863) (cond (Nat.blt j 28) 0x4196f065841a3b0ed754806e1be4ec133d00257b2ea00e0caa068462801d4c90100fe0a5740bf7b0315c8cd15ec18e9071e41c77071d48894990c6813be074a018ae1c9906073a81bb6069e81a7e432a8db54a05c8848830fb076e41ae7002f15d9eb41df1255c41e6f062a0a8c5f0ec17841daa076e1be41a2a081b7c069f1ca81bb4068a1e941ce03bc7ea002ec85755707ac57f330079b818a75e06f86fa06396552ccac17293ba00dcb61041b3d06caccf43bc1a25072ec1cb90e10f1064adac93e12b5ba5bc019e7015a457a90b8077b55b45f69d6d8ec1072c41b297267a03b700332b004321104028201e902cc1de856856a4e8060cccb89e8196d064cc02e58c4106c91dec21773b25fa72106dc805680b17a2575081cfd1d3989e01b6d32c064c41831065ac183b1be1bd067c47904d11bc1b714f0064a5ba005675655680b07a1574193949dc5fd9a80150c98106db41b6b32a064bc1836654932b04187c061e9e073b81e61061c961bb660654920b04781700b9203041c2206f913acbecbe400ab56306dcc1ea478c075957d090c18325818796651e931d8e8107490187000bf95b5de82a41e6e075f401d90481079c1fac1d28079a41b70073d030bffb95329041b2b4e65286be63c062bc18ad5ed7e3775233065c589418315f6014edddd5a94f82981e6b075802d48b17bc18b2 0x400c231cb800d6e9f9d4d4010f063ec010b3fee58c2410037e306d9000c19ab00308197e0033dcac00d6b8ffc00da073e400c82c8b800c3ac9c400c1d3600551088c0044210729000d0801ca10023ff06be800e51569527b62ac1a5061bc1ba106e8dc841a25363065fc1ce3073841ceb)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
