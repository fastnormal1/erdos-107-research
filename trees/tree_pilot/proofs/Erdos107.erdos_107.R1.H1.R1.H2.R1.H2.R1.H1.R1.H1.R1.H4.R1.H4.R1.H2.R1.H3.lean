import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,false)],[(2749,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1005802a0c4201004f82dcc4201004f029cc4201004e821cc4201004e0258c4201004d8294c4201004d0214c4201004c81d4c4201004c0290c4201004b8210c4201004b01d0c4201004a8150c4201002d403f6e901002cc0372e98100300edc910400606403b6e541001e003b2e5410021006c2a8036ea501001cc032ea44100298036ea18100290036ea10100288036ea08100280036e9d01001f8036e9c81002a003261d410029803261c41008000009f0403b6d8c100507500dba64040240372594100e00000df04036e594100b64032e594100218021600cb9630401402ea188100800c98610401800001bc100b98610401802a1d84100406c0098765040000000f041a40261d8c101b00dba5404064036e948100000023c100cb9530406c02a6148101e0098757040700261d54101a009875304030036e908101100a98460403c02a610810120098747040400261d1410000003bc100dba340401802a60c810090098735040000003f0402a608810040098727040000001f040261c9410018401cc848101f007321004074014c850101b004321404064010c8481017004321004068020c408101800731020405801cc4001014005310204048014c4001010004310204034018840c100b00521030402401084141007004210304014600321030400c4003210104000000bf0400002bc1 (cond (Nat.blt j 2) 0x1008c7261cc241004edc6209040000005f07b7184241006b86a3b6d84241006a32e984241009b3fb084241009abb2484241009a325c842410099888261c8424100993f98842410098bb1884241009806872d884241008f85e2e9884241008f3b1484241008ea61484241008e25d484241008dbd9484241008d399484241008cbf9084241008c3b1084241008ba61084241008b3d9084241008ab99084241008a3d50842410089995084241006c83f6ea201006c03f6e9e01006b836ea1e01006b03f6e9601006a836ea1601006a036e9d601006983f6e92010069036ea12010068836e9d2010068036e9520101e0a7654804017c0fdba3804017a0dba8380401780dba7380401760dba53804017b0a985380401720dba4380401770a98438040381d950e01005b036ea0a01005a836e9ca01005a036e90a0100607654280401640dba218040000002f041d948601006b42a0c8601006ac214c8601006a41d0c8601004e436e9c201004dc36e902010069436cc82010068c368c8201006842e4c8201005fc2a4c8201005f4360c8201005ec2a0c8201005e421cc8201005dc258c8201005d42d4c8201005cc294c8201005c4254c8201005bc214c8201005b41d4c8201005ac2d0c8201005a4290c82010059c210c8201005941d0c82010058c150c82010059036cc4201005882e0c4201 0x1003f4df5085d82c100ded085d42c10079cde485d94281001f0ddc85d9028100dd485d5028100dd151cc428100dc945cc428100dbd085942c100db5485902c100ad8aa8a8ffb6e5a4100ad0b8bfb2e5a4100226300ac4afc3d7b72e5a41009a3fb2a5a410099fb2ea5a4100ac7fb25da4100abc3b7b725da4100326100ba9730402ab279272edb97690402aafec87690402a80e5edc87690402a626cedb87690402a4ecb87690402a2eda87690402a0eca876904027ecba876904027c2e4fe9876904027a2e2228ed987690402782e0ec987690402762be27dcb987690400c9c4026194c1009ac8fc8e3b6e5964100526d00986430400c9b4025d90c1009948e48cbb6e59241007f72ea55241008bbb6e1524100abb261d5241008c08abb6d9524100306c0031770021b8008e08b0897b6e58e4100523a00986230400c8e8025d88c1008c88987ffb6e58a41008907f7b6e54a41008f3b2e54a41007fc7e7b6d94a41007f87dfb6e50a41008dbb2e50a41007cfb6e10a41007dc7c7b6d90a41007e3b2d90a4100522400986130400c890025d84c1007f07c07a7b6e5864101eedc65190401eb1e5edb65190406bb71906410079c787b6d90641016edc63190401e31bdedb6319040147c8026180c10031f200976030401ea1be1b7edb96090401bb1b5edb65090402bb7190241006ebb2d90241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x61ecc8681012a60ecc8681007edcea5868101295d68c86810128dd28c868101285528c8681007cd0f61d6586c1007c50ee1ce586c1007be14e586c1007b5d4e586c1007ae10e586c1007a5d0e586c10079d50e586c1005da12594681005d20e594681005c9ce594681005d9d6590681005d20e590681005c9ce590681005c14e590681006850861e588681005fe16588681005f5d6588681005ee12588681005e5d2588681005dd52588681005d60e588681005cdce588681005c54e588681005bd0e58868100fb61e54868100fae1e508681010acfa61e4c8681005e550e186c1004a90e194681004fd4e1886810108dce0c8681005cd50dd86c1009c50dd94681004994dd90681004dd51d88681004d54dd88681004cd0dd8868100fd551cc868100fdc869d428100fd4869d028100fcc86950281005cceae1d6582c1005c4ea61d2582c1005be152582c1005b5d52582c1005ace8e1ce582c1005a614e582c10059e14a582c10059610a582c10058e146582c100586106582c1004fdd06582c1004f4eee086582c1004ecee5c86582c1004e4edd486582c1004dced5086582c1002ea0e590281002e0ec486590281003a5c6588281003f4d9e1e584281003edd6584281003e4ea48658428100494e9d086182c100290e948619428100298e8c8619028100e8486150281003fcdfd485d82c1 0x4057184dba3a04056f74dba3a0402b8a4d983a0404e2ba9c63b040575987c63b0402eaa87b63b0402e8a85b63b0402e6a75b63b0402e4a84b63b0402e2a74b63b0402e0a54b63b0402be854b63b0402bc754b63b0402a6a5b983a0402a4a4b983a04026ca8b973a04026aa5b973a04026885b973a040266a4b973a04026484b973a04026085a973a04023e84a973a0402ab87a963a0402a984a963a0402a752d875963b0402a552b874963b0402a3854963b0402a1754963b04026c525879653a04026a849653a04026e521879643a04026c859643a04026a759643a0404a0479db9e62b040477db8e62b040475db7e62b040473db5e62b040471db4e62b04043cba9c62b0404ef987c62b040438ba9c42b040436a95b62b04022c54b982a0401f4a8b972a0401f285b972a0401f084b972a0401ee54b972a0401ec83b972a0401ea53b972a0401e843b972a0404b443a982a0401e254a972a0401e043a972a04023374a962a0402314b1875962b04022f4af874962b04022d854962b04022b754962b0402294a9873962b040227853962b040225543962b0401ea4a3879652a0401e8849652a0401e6749652a0401e4839652a0401e2739652a0401e6479879642a0401e4859642a0401e2759642a0401e0839642a0401be739642a0401b4438652a040321437652a0401b6537642a0404ab) (cond (Nat.blt j 6) 0x1bac654a047e03e029d50a010a742180539403a43fc0610fdcba80403f72d014e43bc0fec978043fb2620111b43fba8c63b056995a0aaa60f18ac14a200ea5a0fb9728043ee5ce014790a87218046ad1f89e4a9c2a1c42016a8017f36ffb2681017cf6fb26281017c76fb25e8100dcaa372de81017e7727f9ac1017f97cb6e7f9ac1017d3723f9ac101886e1ff9ac1017fea1ff9ac1017dae7f71a81017d17a17876e7b1ac1010db727996c1017916f76e7996c1017f32e7996c10169aea7996c1010bb723996c1016d76e3996c1010ab71f996c1016c76df996c1018c661f996c1016b76fb21681016af6fa61681016a76fa5d68100caaa372d68100ca29f72d68100c9a1f72d681017de1f6e9681015b2ea7196c1017fe61f196c100caaa2e5d6810159aa6e1d68100fbb727992c1015f15d76e7992c1016d32e7992c100fa3723992c1015bf6e3992c1015b76df992c1017b661f992c1015a76d7992c10159f6fa5d28100ba2a372d28100b9a9772d281016de1f6e9281016d6176e9281014aaea7192c1016f661f192c100bfa96e6128100b9aa2e5d28100b9296e5d28100b8a16e5d28100afa16a5d28100bfa16a5928100bf16be1d6592c100bd16b61e595281014c14a76e798ec10149f6e398ec1014976f994e8100a9aa372ce8100a929772ce81015d6176e8e81015cdd76e8e81 0x1c97e64b045900310c9410dc9758043721ce012fdc87e64b0599018ee9710ec157a012b0021908015680690ac0a8012991a41e2ea318ac100cba8504928fd0bb85c62b0460a875480402a1d1010670a03f30a8421806e1318ac140000a8752055c81d98c4bac02a1d5010a8752804fac2a148601541d17815c42d9494954a873a055d802950081bac985a06eb21d68137842f0dc85480436e15201c85e62b04c018e17f10ea086812613a500b63057b33a2e6bac984a06eb21d2810a85438041a8b84de5098ff837210e010db843804372616012660a54208044ed4e82976ffb22814f3c84e62b0404310ac42f6360fec958041dc3fb2ea0153b53552f42751700b9832046ac6a43f6e0e016225e65fc5bc3fd353bca0b87538042e1d52010ee27e32a00c6425042a550e01ba5c64b044a655318ac10a8742804295086013ac001fc7cc1a50d038cecc03194941ec65409049cc4cd6011c81f001d884013293270655152651311214300bfec64209041d508201ec654290404310773f400a873405b4a800c632505ba52f0180adc00745be5a02e2692ec03f41403f725010fdc988043f660e013f34003b242a4114f43ec4f64fa52052a6333ba471ba7c63b06e9318ec1ba5c63b056e9799782eb25ce81bac974a06eb25d6812a72a12792754674630a87438042a1d4e01ba7c64b06e9f196c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x1200190c9c10a8642806eb190e81ecba86905eb83fb2ce0167ab3c642a040530ba8c64b041d1df0aadbb4dfc4844e9a842ac2b1272c66263462a5fc00a87200402a1cc0100a8740045a0cc9eb10c9e94aa88a16dc3d660f98ac10db730805bb803990941ba8c65b072eba62c137b0fecb7806df210e81b7c853a0460a55ed0a8542806e17192c1c85e64b0436e14e010b9002842e42d42e004fe0f01296704e10b90ff13b2e9d6410ff3c398031951413281f8583ed9f8ce004fb4ae1610ed0f46af3690601f52f33673f976807812666db83c62b052f42d449002a5d5810fd0a751080429d482010a7521804fb90810b98beeb214a81bac952a0403b255415a600c54250560f13d7c7f2e9da417003fb2d810fecb48043fae0e010dab97e4ee83c7b19442410029c3990ea54a815e200ba4260402d0c901125b4c873a06d3260e815722f300e652506e1f996c120d07e01ccc1fc3b8031950c1006542706e1f196c157c244a725f996c11300dc9748055335c87e65b059f81dc2e16d402b71b90e25a6012f02b839d8b9847f641dc1801841882f16c50b02d418d9c1a32a7d98179c1b97009874104ad54101f42f2e1f192c10bf0db8738047012ac1cc29d90a012f52edecba769058b83fb2d601b5c983a0403ed3b306e0bd0b43ad5ecbac842a06eb250a81bac642a0403b2514157456e13f (cond (Nat.blt j 9) 0x47a9aac7f01a41a99ac0398c94100e6535059ac6c10344981842e43fae325d281b8c654a06e31d528100875440421d50a0142f22d6a20dc74380421d08601c74e62b06dd318ac1dbfec7a0436dd0e01007e16c9163f1a42e47200716a16b57ab00a8731052dcce4cd4ca46a8186b00c64350403194d4153c7ac279237483ec36dc4201721ea54e81440250c9c100953270402e1c4810db87480436e1d6014e24e087a521a04c961ea552812a0ba5c62b05da4ff418df9ed5318ac10db54380405aa5a353506166d1be6757eb67177b13d1ac0a96218050a50ad4b836e1c6010db8518043fb2e201350d1cd0df8c8ae1f18ec15e57a724183d763761cb85439072e1d0e4108541080421d0420146f0a975480424280ba03b25d4e410b77344001bb2fd42fec64319061ea50e8123d016b94946e19d5fc1099c804f82a5c860163c1ad66466a0a9730804b98b92e325ce8173172bc97e42b051891802a5d0e010074302042a5d4e010bec97e54b07b25d52410aa00fe64507f994c64100fe6550588ee3194e81fe54309041d508601132672006a15983f549465ef1cfa9017300a87120507f900a73150402a1cd816ef3f32057694f07ba5b96eb47fb3c971a04053d5615200f812f1686ed6af1470a8621804fc0abac983a04a7b6b3c621a05b9800fb36f3690dc9838045a1d892c16b00528537 0x10b96e507c6e722c72d733060cc7d499002a5d4010a97528043b9cb56a01cc2a54860174c7f952120eaded44e11d4a1f912f5e81361aa00dc954042a5d0a010dc543805698215086010b0c54e62b042c36ffb1681006c97e63b05596e325d68185a721a042bc03a206200973250418d58419005bd00a975405880025d50c1016e89b4398183b061881d9ef419803fb2d010feba88043d04802a1ff85b5de5bc0984291ac1ac9cd818a753965bf8187a7280628c7808bd83ab7ab1bb06b1c1cb1d798ac11422ac272487b53110c91802d82e150bb0b4595f9cec7b805b6b8c952a04a00b832605da42f4c8c7a9042f43d0b30b5482e02c5357b34e014e0670702dcf18ac1061f0036dcd016dd96dd718ac1284534c95e62b057b87c95b04023f5acb3c952a060ea54a811c2cc03b194c11bf150910c82a02a870ad0a6215c02a550a01ec954090405a623927b2611bc00e652705080ff90b802e0c8810a50a30a8c97e62b040395094107f7265691b9008d17b96841dc2b41822060a5d7a4343a41c5f9c4d81b59ec780c81cf0e99bfc18705220db821805ae08a5b986a07ddf077349d44b6e325ca817ae522b84c63b0612a54e810db841805f84a721a0612a486814ffba7c62b059ac21d486017e2b75c92b0436dd5201015bc4b5099b9c02275e15740a07ba0600628d989aea10e986c117617b)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x50ee146810dcb4380406207752723a801aad8d018f6066689a19a1b648a909c18694fb449989fdee82dd50e01008543005ed8d065c56e4676e1744b9a8b643a04ae002e1c8817f96210dcb728052f0616ffe6540904afc062d7c985300e6545072e3992c1cb7e65b069ee10e810dcb73804183373b841a040626062b19c1eb0187400cb6230570dcba88048d8a949bc1d9086011381b947622e0b8543804be4bac3d9cd3f9950a41a8b543a04ac41827160a8dc95a060e548681ec95429050c88dc05fc38372e9e0100ba871048b8372e960126436a3cfc82a1d42010da8758047d09b839c18e5060d16c9289380fe93888c01828a5b873a0696e10e815726a0324b8dc64a041925fe6431905cbdb989eca914a07aea372528167b943c61b0696e50e8100ab08849c0494187a060fddddda418a1063a15e81e8395bcc2d5ff1ee86b82943a4584180d143f8fa01ec182c57c4bc291f88a0cc06b430618ddac2d1cea50a810b157f0af00aa848c1878061fc2cdfe828c4fde0e36f17b87670e71ff26e2c3f0183d775063995e01e01e55e8847c226b75c64b05cb89fdbb84ec025d51413e4060a12e1cd41f498c885a743a05fbdff52cc36dd4e01b8c753a042b31d7992c1018f48bcdbc02a5cc010ee7617ea07783a721a0402a063a5ed5110f9061b818750a97f00791a60bd7ae725276 0x13392ef63f009742704025d08c1016b97b0cdc18e0067802e98b006ba6b86ae7250e02e20676e2065d002e1d501342a8ec03b59d0aac02e5d4810dcb758046ac2ccaf4cb0bd94d18a95c819e0062f02a1442010b55ab56f062cd9f72df98ec10a85408045851fdea818e500a543404cf0ce0fc296e1d2810dc8758049c40325d141272ec9431905efc2d21650868172b01aada842cc1f8e903859a09fc6846b8ad42a522b33222ec062d0187606085400b8532057a54d418b70dcb538057832fa5d6812a94f111e80ccccbc626a1f57ba537421a04aefb25d0a413e501a95fec2b4abcb98a807aa61798ac10dc8538072d7992c1682d5086016607b10bae97f64b0406750a72a907b6a907c08193707a149ad1a018aa53c0c07617236634fb2fb01a9c3f6e1e012311ea32546d6868c06716e8064cc28c1dca95a941e01d899d19018a65380dcba4804a88bc4aec18be7480629e92e1ce81a4b853a057ad1a7b2e14a41336065f80194c9c117d2f477e2fd57f26a06e6edec953190692e54e81019a52e14b0192b07b06f27d67d07000ecb8504acc196f5a1537005432504de65431907d950c641326347fccd29ee5528100b8544047f802e1d0012b80dc874804372dd20152ddcfe98a056e97f65b050edd4681cbe974a047018ec19623ae2b1437521a053b4197576c5bfcb8e65b072f995281) (cond (Nat.blt j 13) 0x4ee403f6e1810fd8758054edab4e9e1f724a817fb12734bacae17a13e01930064f1d0e486c137487dc94a041ec4b9e990a1ce508681060e006fb60412d0ac32d37c4e04e20dc973804192d064c58ecc951941fcb901f8183601be5ceceb019383643aa59532e0dcb858044a83d4ca8de5294ec419251418ff063843f6a0e015ea57a19ec051d2f03ea14e013f9ec9752904ab46a0182700ec5bd04983c528418bf06484e9c193333f3a53dfe0ca0c98dd52d57bd7a7b25cc6415a27b07aca8dc97a04af8caea1ed96c10fda848043f6a1601a8b654a051f6a16d92c1064816daa2dd4e811021d50e015601201300e467c0609dcee50a813f5011f018e6064896e39950ca41a8b954a04ea006e67280c372e0e012fa0f70e25e45f0063b12997c819f4063c8db51c803a17776e40f62f80ea0752f632f6f80eb1c19a60707e83275e35e736b36c1b20a87518055a958019f40dcb718054c50cc019084c10065213058f47d42dd486013270710b60639818f65ea0a51ff0bf37001ba9ba1cd5af83c0390bc9bc83941dc3981bcbc0ca419a412d4c3f87ac6f9251a95e44bb0dbd07e0177cb7e62b055063996881bc3a018f4063b818ae5fe2f725f00ecb55072fa61681cb5e62b05bd8356f0db5218048a0fb8fb018cbd9a880954e62b043f43ef73fa5681013e14edc86816610321f98ac12a0 0x4888298294df85ecdf4598decfa84064f0342c2fb653e62b057ad58c1931064cd4a57b407677be3793e81428818691e4220c95e63b0428c2885e058ea2e54e8183b952a0418f901e95d8c2801b1d0621753773753e43ae3fa3f63f4063066881ac3c10714d92d002e1d4c1065dd5509dd6d444231391230c3e0599d2e54e8130edc016210536b196ed4d418f901cfde85e941f01a19612c05c4dcc19c3b12449d16c8fc8197e31e3f67cea8fc003a59401185821f7256810dc954804d9c3f61d201e954329054bc18f301ce5dec1d81d4db850658019225bc061ac4f1ee924aa16b36d0610e630b26e52c065b96a180dcb84804da8ee43b84f212e54e8187b954a04196f3ac0fd01cd5dddeb01c9e3ce528065a97f0fa01974743f6a1e0137f3e506f060e931663681313663b5a83b62b04dec02a14d0167152d1340698439c3a0ee8186487b953a05991ed00061884943dd28ce98016136310186b43a01cb9e941ac1a85804ac9c20ed90a810fd06388072c068d5af40250c94106806713d128a8b943a060ee50a81062f8076a72813a33c402d4eec19473bf20dccee5100b985204ce4ea0c8c194c90bf486ee3251446fc6fa0a04e00659001d0c4c137c28290193307d87b943a05eb90c0290186101c90dbced4c32037b2fa1363380b106134c85bacc8a16d90a8124cd4e90ed8372e1e01)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x106b01ecc7946e43b818b9241c418b52732c9d41a807f47b17b20700ed062d018b80ef0ee3e70bb1e43e61af1b8066e4197b0dca83805aa98f97c8186e0a332073e4bc0610f517235000853220419a100a8535048a87b64b05f990f49bc3fb296010da8548042da9d2d8ac1564067a19e2971d0e810da7438049ac18007ea7a87a31ba3bc0660e3062a839439019af661cb3e62b046065e14903fb6960118197d5791221ac5373bb065bd8ccbd52c579dccd60ea16700b9740043ec1dcdec6bc3cd5806067883f69d601671da7e64b04fe4ffd7d007a27e41b43b60600bd062902fc2f8edc196b62f2f14ad066a5a068fdf731283a4b3178dcbd20e60f8074062a02ac1f00372e1011a75fa1c4a503f85f04f23232b647a5f4111e0eb0dfd9c0e9819bcdafec8a054d43f69d20101f810eddf9df46c06982e418a4a53b62b0437294e01062802e42e0ec4196562906e3b068187e0668d6f5ca4c0e00f2753b62b04a3f24ec2b0a54c62b04ba52952068dd772983b521a04380372d520100b9540040372d5010630da8748055a819b06641b90da5438046eb6bfb16810019fb067e1dc8690e9900ad061d02bc2b81979064ed6cdbfe0edc86810b500dcb7404371d4e011c1a2c31bf8032595c100cb65304187316a17307d3fc220077a75b62b04780369d4e01dafec7a0407697ab7e01c290186b (cond (Nat.blt j 16) 0x403b188c15b1067ed295198fd5a95ded5c4db41b2f1365274a61ff0f55332ea7af254dea36d4e81b43c62b06a36d0e8162853b421a05d6d0868187b421a041a2d0b87518057a807f128880036a1c815e85660fed878041a293296bb2e800d85340763b2d681006061a52bbfb18c6410044ac00fec6504009fa804a90618dfadfb07f87a50804a43ac49c18f00aa063b8a9558419af0a406aa5b0a82b977b18372a1e01178433ca8e63b042f5d9de0bc33906bed3d51c9a861ed486810631305640720b60751f30735be53a06890bf9ae01c2a3150e8107522e07601f9c183e0a5122063a4a814f019aa1f91e4596a0a7741240b03fb574066c99d8cd8947612bcb7e64b0612dc8681a8b743a04306bec19fd0a84108055d807e2443f41afb062e07d06fc5ce90ed86c16ae00a84360549c0060d81a6806995efc7c46f0e5a056c066a99b82c419ec6ba061f01dc1c81cc3bc1f43e818e1278534066881a7c07b2ac76e009732705dac1af7062d2a0ed86c106ba8fc436a04201a8b721a06a2d486810fe1211300631002d95001083a83ac3c43b43bc7f98b80069841a3e060bdee01c01a7512e00b9750045e01a07a46d06578564066899982a419e46b2061d0a2781bd0f2062f41d418b927052c065e81cca91d981a81ac39c9a81b01af0062b45743b61b0419f35af0dc754804369d5201228 0x5fcc316d3bc422538421a04ccc1a78636013fc18ac062901862060f4980ec719398ac14386b213b205f60ed086810e866d66b33510dd56c52dc9a87915e76a3992c1069c01902ea976d0e81001c418386ae007542305abccc0be836150e0153606a06800fe0032e15413af3f827e6fe32d069929ed50e810018ea061e41b13d0183706947a7367620087317051ac5c834bd42d6bd5a92c5d8dfcfd08f8fd46a01a69066d9dfd1b569cdadaa48daa2e152814fe0018e5061d81834060f81a53c51a45c00218840100ba87304186c061908e8af57bc1a6377b76f33f3aa185c9af6e3190a81ec6f54b04196e066f818a4fec6549044fee3194a812e116f0018770624ea57422b062ebfb190a4107f3a22ed2716ad6a1062c44fc4f05905880757b02064b5ca9ce01b3a068e12cd6e000628539d7ac02ea0cc15bc06898b88c57e5a0067b01b1ed852ec00cb74504d0d2bd1c096af7a513d37706ce57ed4c52c0be08ca1ee50a8135ee18d1000187d2bf57b067a579d6cc1a33067c5c85ad418e337507952f2e70fd7b72f201506a84187c06094182065798af95e819e80687b21d29c8ad5b16e01a3e6f217b196c92d01a32067c03fb6a2016ff6b3daecb7a0418e03720da7218041e81d54ae9ee50a810777b22e2012f41a7c061dc182c17506b89784ae55d419e30637ad00eb623043b419e6)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x7fb1842410fd66006aa97d01bec060f818361a3346daa1ee16c1424b83c61b04021d4c810db830804700cb64306a1f192c1538741a041ab7a5b643a04ad803990d415ad002e1581afec64190418357e763f06acc00b3062ac18e3062842d94f81832077341c018b306aa01ac19a3069a92383066f5cd9cb8eb92d9cb06f42601c81864066fccb01a2f063d41cc6c41d0cd0187a001bc18b20703f632b061841865065a5fecb014f0187f060c01d4b62c069a818b90dcba38041a6700ec643056996ba8ee50a811741b3068f46e09d4036a0d013f100a854406a36dd6812ae101962061c01866b7c642a0436dc8601006a46986b86b000a7532061d41a7c7c1977068f98a01a72411b17a0e060985ac8180214c8010d43e33bd57d5a327a16ca7b943a046bc1a7e431738432014bc29c18b4061c8290191c9dbe5bfd3a53e529d78c18631ae26542953b0db8728040062c85aa16e50a816f85783be00280186e0a352b069d474655e11a6601970065c81a37245dc9b464e50ccfae1f18ac142b4f410183c00186c0a15291c187e57b066a1c85bcdbe41a3d0b87218058a0183a273fec640904ecc006cb58f16e9f881a7e060e9cc13c0f85bc15e0ee0007a062c9494186843f5bb1a048196ea84b62b041969065ad7e81a6400ba8430499063b53af56f57523b26c0b94218054985fc025509c1 0x419f1543621b0400fb5a8120b85c63b041afd7b30bf4600b900cb8750418fb062a0187a0688c18e00db84280419b1fec6509047dce8c1a273a62fc0618842ff062b15d0dcbb27d92c1300063956882819e18b01afe7b254f122452f01aec06ab818f7063fc2bc1a0bb419e9401ab63818ae1c8188841aa643d4ba06b3450c19818bc1019ae1f4070975c64b0400f85a007a0b40629818bc06884db82d81a710b5003d018e257f62967506bedebd20ff06ba42b019e607d3818f4312e418fc2ea341ab32c18ab0d0e81aab107f92dca061cc19e40a2431062e50e17a419ab201b4db4183d0629c00f3063855f98a19d01afa7ae443f81ae80ab067941f0d063ccb4b8063ecba4c06ac8a062a94e1d0a8143806aa60edd0a811fb4b41c18a8edd0a81069fc190186f067800194848100852120419613671ecb8c942a04db9d9a5d718ac14291e95e10018e32f95bc062812dc05750ea062e085ff66b06bc5e941cc02e1d0414ae063c4afe96dd0e8106b9cdec3cc1abd0a0066e1afc19bc070066e802e1d1810639c2dd08601072974c62b04025d094142a060fc5887b8298bf00062c15b818fb0e5062b17e19901aea77e0a706ae04841ec19b574032a1d410cab8193d123371a74c62b04dc849c2b54f82b00062b55ac38c3801925062b81b340a46818e82b607d063801ab5078066c0d9c1be7) (cond (Nat.blt j 20) 0x100fec9504193f06c886069a41a6b2fc622a7b854a0463244f33f90a766f0db421806d325ca8132177b06cc4ba0b9d6beeb25ca81062901ae500193472706cac18a91432e56fb06cbdf95f9c1ab85aa7b36a752c069d13a82e150a010e202eb194a815aa06b8418a0005957b41a94063f5eb56dc0065e43f8196106714a32d088fc19f8066d018f006b84ee81b43fc0065e019a5066a458d7ad3fc19dee40190c80132b3e006b0fd4a33b8063b818f2067062a0fa498d50d90ac100192b5e813d06499ae01af606594ccc3e8193d06fb419c28128d4bd090021d50817f172b721009854504182a33f06ce81b66068b5fd0cddfd8e8c36a10e01073064f98e468e976dce8100192613613b5e30fb6b306bc41b3306580adc3d41938062751f01afb713f8daddec62361c8f0329a533399068a93ee5cf18ac14dbb00065fc0194c941008652005e84f06a9900019ba06699fd9e81ba01aa506ce0183c0019201355bd064e8ac402ea1d416ac0ee22f2351212d94a814bfb194a41004b018f75b912e065cc19264c1b2f7e50d87538041ae606ca0192d52800db84204021d0c010fed8480763b25e812819fd067ec19f9a73b62b053acebc02a5cd8106ae83a4b653a0453ae5b5001b2a06bb90e148681438752a0419ff008a4b753a04a98dacef0d9c0060e5fec1b256b5003f56a8de9398ea41b26 0x4eb002a084813a706cbd7dd7ec193006ae55982e80065f86cc1c01bc1c600ba063cdfb5dc5bbc1bb3061954d59fc1881c7c069f818257fb064a5a40e90e06606690d2c186300b873204cbcdd81bb406de09204064b81ab73690b80b7542806df250a8166812500197a070f12bdfb418d4d42e1d0e0106198d814c81aa5064a01aa963843b852a04cecd8dabed3254a81061006a099c1aa806ac8cf52ad7b0dd9ba401a7067958f89981aa706ac4cf0ee97acdd5ba001a606e841b7f76fa7b853a052918f001a462f46153146a07189d9c1837771062a4187106eb41b7d3a0069d8183d36a67b56b12056a43e0648c01a362e5fc0ec9848050fd4bd1a1d94183576f0629c186f06eac1b7b37e069d0183b3686795690fe56843c06484017f0602d2fc36a14e01096f979c1b794018335f952d00196862a1a27979d2f41be306ca03fb69e0100a870204b064902feea3186c100a8210041af9095d1ef11f818fa06a8d4c0290017817d5b906d8c1b7ff6543290418362aeb255281001965065802841c2d06b9cbd83fb6920100a8432052cc02150dc11b7daec98a0435ba06acd2b5d2a14e81070c01b7b060ac0174062b93841aef063b81a6f4e3ec9f65b040172064f4e63e6ae0608018b206ffd79002a1c8810ec070fc1c3d063a401d48401064b0029cc94106b91795ffce9c18b3473))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x41b3e853c61b05abb6bb216814b1079063f5d8c1bf3019997a54cc18a20019b56771ef067d18c03d96c81c7506cb88d56e41bf70629c1925073cc1abe12e5ad5e006cf17918bae9318ac10679c19bf0da4218041e36bb21281984c62b0610f186c106ce40066f819b41e967144d06c813843c01cbd065f4197330606df4a1c2061a4186306e95ddcef019ee5f163b064ac19a316b57c62c06d9019250019bd1e8670066cc1cf2065f0fd8193c072f019642a9403ec19720085426043b869c1aee5286bb0c19e457052a0a87418043c819eb06e88ee4f880066e99b479419b006ba86941cb9065bc800a8434041b7814021cc801065dcfc4193f3ee065d4706be82e1d0a0116306491bc0193a74fe81d419b30e83386a22f5b5c972a04cb9fbc1b7d76f3b4624573063f41b3c0019b7066d59a078019ab073a819743ee064d0196a00a8424041cb3008432504193a3e9065c0bf8bfc02a5d48106bd01c6e072981aa8060bc021d0901064c85f01ae306b85595ba894775c1b376b606f0e2332355b99f04c4ebcbbdae0eced7250a8106edcca14edd0681006d06d998419a41b90e0071981d8757f2e25a15fb57a06bc018a7061ec182f009752504186c975c63b04fc9decee01aa606a904841c7e064bc1bb306fe8026151c106ef8186e4f0064b18a0186c5f71357f247145ea1ac002ea08c1 (cond (Nat.blt j 23) 0x5ced38c894e9078c1c310019ff0698442e800b984204ce98cd7c90984e81965064a41923281c2543a841a048f80068a01a26067f08c5ae44e01ce60790738802e5d5010a97518050e949d3e9bf458819e10b95218041982a5086015f0069fd83a94204038019fe068d1188206bf01961064fc1c29110a41929017c020064227b90d084186d0658c2064dc18e137073b001d2c070c847ac008901a264ef1a85f806efd18419a12d521c8681074a81c300a5410805ea40223070881be2007531104193937400953210418b406bc41860081c263a17b63a21a323234197c0019ee064bd7e434be3697f562c06185b8538d3881825370065e54ee086810019ec067f8680036e15015f8438721a04cc819777c182d36c0019f31f96a65e106206cd53a53d81c2c0ec97580430784e306fd41bb3081aec5bd0e439eac1bf90018f4064c1ea81bf8001a301fb1f66a33e41bb77172906fcc021d0881081ae9063c8192e7a806fd801f91f476f06ebc1c3e067c84c8381fd4772d7a77ab06d918881bf506ed41bfb538721a0614f18ac10648c196f6b3060852dc0067ac1a2b1f11f667e066f0e3bf1b67908419a8681b2d1294e14ee0729d98c19fb63163906ea8fac1bec63d062981832218cd7f0032e95416355e206fc57f819e80679819ee064a41cf906b904d16d52cd2d0369486011598a61718ac1 0x40068ec1a7d6f8068d89bc8f9306032478ddd9c05dc70f0206064982b41c620709018e8062f96a97b5d91bf0cccbe019ec067a95c0b8c18660d7d82062a92dd8c4d001a3a069f1f37666f1763237419250ac07184192d06bcd3b5084da9ac0000a7544069f6d528173052b001a36069e01aad068c49adbcc9a85c803fb69010fea848043a43c418392374ed3192fd5c1d6b074fc1c6d071ac9c98b0183184b921a053b419f06f41a784b952a0419e184b521a04183ca4db53a044a8ecb7a05894187e060896c41c64728b53c61b04023db75c63b04032dd5410708ad4f18ac101b988ec1a2923d06890e5fd4313322f21652c1b2d06cac3075801d34071981c605499d885f91f881822065d8186637f72c066d928c9f89948060c839a936dce81001a27069a48e48ec1a2223c6e4241d6006bf41b2906cacc2f028d8d8f17ecee0cc058c1d2e065a099c18f2268120070b81bf0181920061a018b42a21a6066d15d8addcc018302ff066e07a0183410372a158ca152d86c100187a063b998c1c367601e822a01dd59ed0f1acd0e406e0237067f81a65235068bc1a2d0688c1b2520cfc4fd7dced01d3c06be498c9901c2a06fb18e018b057272c2fb066d079018300619019b02b3060b0bb06063b83f36bb2e28127d074a41b2606ca0cacddd4bdc94de02a15060176c854b62b0418ed63e4e5)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1401a3f001afb76e06aec184b99f070941c2f060892bca99fc82e81dea06ea41bb55bc421068f8f4f6060801ab3341c2306ff69d7192c111d4e986c153a421a046d03d9facf56f01da8b89b06aa01de622106ec41de0073881ce0087510804196975a421a06e8f18ac10f2060ac1829070b03fb5d6013e90f186c1375fb292813c35d08601063dc04d56fd5374bc53a721a041cb701d81106e9c1bab00a54230460ea06fb81c2453443a721a04073d38ad41a7b06e901ba8cba7429047c4029d08c1063ac1bea0e606a81d5298ac1d8eca7a053843fb616017ba0055af3b023e7770d87438040081c3d0052a7060800181d360060758401c1a6f271007069cd1c00181bb800506eec0101be0003072fc0081ce0001a6d1a90723a90650c7522061d820bf071d01c362fd062b819fa001a6c06ab81ae3081906521061d5495f841c2f07133506f1a8060d419372af0768c19f92aa2a8001a6b06ab5ca09f4a801c0cd01b8e9da80bac69c03b189c106db01b64065d4196f071c4aa0372106010bb0768210f086c1001a660699c1aa906af81ce3724069889ec1b0372e0a0100b98220419f032e0681a10dca848053f499899ca0630da82180436a1060100da842044e8187a064c85aa10ed8ac1060f419ed06be41c3f4fa060d5c84bb2a2e54a81a87c62b04db819ed0d87218053c363b2de814b8 0x41ab123d069ef6bb25e81069c81caf6e66e723a070e403337bb0ac0064215040190c5416e4072b0029c8401069b81ae8069d88d5dd5dd001950cc1063001b2332e7b60a72b02782ee14ba81aae068f818f8070dc02a48481625074941ca6072a019a373a921a04ba479c1c7306bc1dc19e400a432b7b30a1071d050c1837275fec6439041a3a063d81d280029216a50e81141caa001d3c3277af0a000ba955041c6f00a9532041d250739c19ed53a942a049b8183001eac1f01e2706f981bf206fd81ceb0749db101da707188029d5001543a62b0500735e101ea0bec1e41e0c801d24601e2423f06fbd6f93066e920087436056ac1cf7072d4c73a00cba75055ed6b091dd0f186c1141c6a130bac754a05d844c128f6bb1d281ec7f65b040073841cfd064bc1901a71001aed0715ee5a800a7430048c1dbc1c6417b73c00bd9df81aebfec6519047901a23065857ac077c2f106d06ba41abf077e01bb706f841be3074cc1c3b070c402a5d081743a61b05688193e5a073a521a059b92d41a6b77d73b952a0400692ef777068060b56b0ab1ee402e906c8c1a0bb9dd819d2dcab9bd1cac1c3f0a754380402950c0187a543a04aa1cbc1c380738c1c320fe73a421a04006bf9dc4184188ba52c8aa41bb8522067d5bb836ef6f2361064a5bc36bb2568172806ae40062070982065fdffd3dc18fb) (cond (Nat.blt j 27) 0x41aa307ab41c7c071e0ba09073981ce0a74c63b05d2948681068c5d4e98ac16640e8073bc18f4063da94f186c12790fed748075fb296810f32740d752180419bc009060a4e84df120fd60d2170fa069ec1ea52e0071c1ef1f957f81d7784a753a05529c8681973c61b041a32072f5ef80081af70040f06340042d994010a663004403d57c801819380060ed064e401c3bc186000706bb401cdd01b61007075e40181d7a005079cc014dad89001438cdf40143a8192a0040e40688c00c38c19340020e70648c00e00e40e70bf06cfc1b7f36a7f20e3075b8c068d81a6663862e281d62072dc1a621c18fa072c41d68069f99888072cc253332a7707ad7737b1066a81d5ebdeb89a81f800e30bf0e67f13690e22c1a3562d075b58dc1d610698418f90759c1e711003b191416ffb1082410659400bb06cc02f038c3801b3b0bf2001908441075a58cc1d3d068f402a5cc81068c18a018f4075881a7800a7530041cac63b0dca738041ca9068f802a50c01072b9d9e9f19068138033a0b97e706cd02e02dccfc1d270798c1c2e27e064e5d06bcc1abb56d42000a9420041cb551dec1d3a073e91061a9d918b81cf453c07295e856ec369d0a011c989e89e841c687a30da542804863477c753c61b0419bb00c9743076bb1d681070fbb1fd92c1002c01af906bbdba8029c8481072c400ad0ae335 0x401021c1bc4c801160d87548040141ba52b300524195d52986c10043b706a540101c81929004073c400c1cf60041311c3e800c713063400312f071e400c183d072900081eb8004681aa7005641a3e00461d4c00db00a9542040081ced0031263a87ea003065a800c1da7002076a8044ea418313a43c488181706dbd6341e79)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493, v1400]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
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
