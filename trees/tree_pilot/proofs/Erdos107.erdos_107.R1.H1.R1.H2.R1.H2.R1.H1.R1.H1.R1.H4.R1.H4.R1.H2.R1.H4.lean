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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,false)],[(2749,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002ec0372e881002f1e00edb950400ba7003b6e4c1002e0036ea441002a0032ea44100000017c100edc850404c03b6e141002b0036ea141002e0032a6101002d8032a6081002d0032a6001002c802ea6101002d403a61d4100d1403b6d94100224028000027c100edb6304030032e984100e00dc9650405c03ae584101507700db96504008e01207400db96304040190032e59410032c009100c06000cb9630402802ea588100700ba862040500366184101200c98610404000001bc100b98610403402a6184100d00c97610402c02a5d94100900a97610402002a1d8c100600a8761040101940261d94100000003c10620098763040000008f04032e54c101d00987570406c0261d541019009875304010036e91c10000003bc100dba4504000000df04036e514100a00a9842040340261d1c100b0098745040240261d0c10000000fc100a9832040100261cd4100000007c1009872704006d008321404006b00732140400690073210040067005321004006500432140400630043212040061004321004006100732000407c014c810101d00532020406c010c810101c00831000406801cc4081018007310004058014c4081014005310004048010c4081010004310004034018840c100b005210304024010840c1007004210104014600321030400c4003210104000000bf0400002bc1 0x1e652109040279fe42109040277ec42109040275ea42109040273ca42109040271f64210904026fe64210904026dc64210904026ba642109040269f542109040267e54210904026565421090401ec0fea9880401ea0fda9880401e80fca9880401e60eca9880401e40dca9880401e20fba9880401e00ea98580401be0da98580401bc0ca98580401ba0ba98580401b80ea98480401b60ca98480401b40ba98480405029d95201006c03aa60e01006b82ea60e0100e07654380401aa0ea98280401a80ca98280401a60ba9828040181d950a010040765418040000002f041d948601007c02e4c8601007b82e0c8601007b021cc8601007a8214c8601007a01d0c860100798150c8601007982e4c8201007902e0c8201007882dcc82010078021cc8201006f8258c8201006f02d4c8201006e8254c8201006e0214c8201006d81d4c8201006d0210c8201006c81d0c8201006c0150c8201006c436cc4201006bc2e4c4201006b42e0c4201006ac31cc4201006a42dcc42010069c29cc42010069421cc42010068c258c4201006842d4c4201005fc294c4201005f4254c4201005ec214c4201005e41d4c4201005dc2d0c4201005d4290c4201005cc250c4201005c4210c4201005bc1d0c4201005b4150c420100700edca10401c03fae9410038403f6e841002fc19003b6e941002f418803b6e8c1) (cond (Nat.blt j 3) 0x4a9fb6e5964100c80a97b6ea5241009bfb72a124100bf0a87b6ea1241009afb729d24100be09f7b6e9d2410099fb729924100bd09e7b6e992410052e100986430400cb84025d90c100abcbc49cfb6e5924100bbc9c7b6e55241008b3b6a55241008abb6a1524100be7261d5241008d7b719524100893b6995241008c7b729ce4100af898fb6e9ce410051a20041bf0032a900986330402792bb23dedb96390402b623bedba4390402b7239edb9439040223edca6290402b0235edba629040149f4026188c100327d009762304026b2ad22fedb96290401f9edc95290402a922bedb95290401f5edca4290401f3edc94290402a3225edb94290401e0eda94290401ededc84290401bceda74290402abe9874290401e7edc64290401e5edc54290401b4eda93290401e1edca61904026e1f3edba619040148ec026184c100323b009761304022926b1ededb96190401b7edc65190401b5edc64190401a4eda93190401e5edb83190401e3edb731904026fe9873190401abedc63190401a0ed943190401a7edca6090402341b9edba60904014884026180c100322100976030401ef2311b3edb960904017dedc61090402afec921090402adec721090402abea721090402a9fe621090402a71a3ed621090402a5ec621090402a3ea621090402a1fe5210904027fea5210904027df65210904027b (cond (Nat.blt j 4) 0x1012a951cc8681012b086dd0281012aa486982c1012a1c86982c101299486982c101291086982c1007c1d6a58281007b9d2a58281007b20ea58281007a91f086a58281007a10a21d6582c10079909a1d2582c100792152582c10078908a1ce582c10078214e582c1006fa10e582c1006f1d0a582c1006e91b2086582c1006e11a9c86582c1006d91a1486582c1006d1199086582c1004d8fca1e588281005d8fc21e584281005d14e584281006a10f9486182c1010f0861d4281010e8861d02810069150dd82c1006890d9485d82c1006810d1085d82c1008f50c885d94281010c085d50281010bd51cc4281010b505cc4281010a9085942c1010a1485902c100d88e90c9bfb6e5a410022e500cfcdccbbfb72e5a4100bb7b72a5a4100de8bffb6ea5a4100ba7b72a1a4100dd8befb6ea1a4100b97b729da4100dc8bdfb6e9da4100d87fb25da4100cfcaffb725da4100cf4dbcbc7b6e5da4100ceffaa5da4100ce4aabb6a5da4100cdfb2a5da4100cd8ad7b721da4100cd0b9fb6e1da4100ccbb2e1da4100cc0a83b6a1da4100cbbb2a1da4100cb32ea1da4100ca8daffa61da4100ca0da49fbb661da4100c98d9fb261da4100c90d977261da4100cc0ad7b6ea5641009ffb72a164100cb0ac7b6ea164100ca8abfb6e9d641009e7b729964100c98aafb6e996410032f300986530402e3325 0x1013936d398ac1011ff69398ac100a8298f98ac1011ef69b94ac1007b152e5ca81007a90ee5ca8101585d2a60a8100aa21ea58a8100a9a16a58a8100a91d6a58a8100a8a12a58a8100a81d2a58a81009f952a58a81009f14ea58a81009e94da1d658ac1009e14d21d258ac1009da15258ac1009d1d5258ac1009c94ba1ce58ac1009c214e58ac1009b9d4e58ac1009b210e58ac1009a9d0e58ac1014921d254ac1007b9d2594a81007b20e594a81007a9ce594a81007f13f21e590a81007e9d6590a81007e20e590a81007d9ce590a81007d14e590a81008d150dd8ac100db50dd94a81007b14dd90a81009ca1ea58681009c1d2a58681009ba0ea58681009b1cea58681009a94ea58681009a10ea58681009990aa58681009912fa1d6586c100989d52586c1009812ea1ce586c1008fa14e586c1008f1d4e586c1008ea10e586c1008e1d0e586c1008d950e586c1005e9ce594681006b20e590681006a9ce590681007b12a21e588681007aa16588681007a1d65886810079a1258868100791d25886810078a0e58868100781ce588681006f94e588681006f10e588681011da1e548681011d21e508681013811ca1e4c8681012fa164c8681012f1d64c8681012e9d24c8681012e14e4c8681007b150dd86c100b8d0dd94681005894dd906810069151d88681006894dd88681006810dd88681))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x57e36fb296810178b73aa5681017d36faa5681017cb6fa61681017c36fa9d681017bb6fa5d68100cc999eeb66168101996eb71d681019da61f196c100b8eeb25d68100b86eb21d68100cf21ea59681017836e3a52c1016ab72b992c1018dd6f36eb992c10169b727992c1018d96e36e7992c10189b2e7992c1015c76a7992c1016cb6e3992c1015b76a3992c1015eb71f992c1016b36df992c10159f69f992c1018da61f992c10169b6d7992c101587697992c10168b6e3952c1016836fa61281015fb6fa9d281015f36fa5d281015eb6f99528100af97ceeb6612810189261f192c1009c6eb25d28100a8a16e5d28100bfa1ea5928100bf216a5928100be9d6a5928100bd1d6a1928100bd97da1d6592c100b817d21e595281017895936e798ec10158b6e398ec1015836df98ec1014fb6d798ec1014f36d398ec1017a261f18ec1009a216e5ce810099a12e5ce8100be21ea58e8100bda16a58e8100bd212a58e8100bc9d2a58e8100bc152a58e8100bb96e21d658ec100bb16da1d258ec100baa15258ec100ba1d5258ec1009f16c21e594e81009ea12594e81009e1d2594e8100aa96aa1e590e8100aa216590e8100a99d6590e81016921e550e810138372b98ac1015b53cb6eb98ac1012f372798ac1015b13bb6e798ac1014f32e798ac1012db72398ac1015da61f98ac10128f69798ac1 0x5ce83f72de01160579075421805323b242e950e01435bafdc5a042ea1ce014eb523b7c543a058ec046f5a943d3e30660a96428050a03f7262013ed78ff4e43f42f06a6b9359d02a150e012ab69c0a87438045984888e15bc29d086010a94218042a10860143e4b4e984209043ee9d601a75c94b041d508201a7c985a07a6150a41010b52942811cc3eea1e0175ab15e8ed02a58860152d00c6325042a5952010a965280468c7242a1d52010a4226533e6543190429d4860163e3fda74c63b043ee9d201015c0eaba5d50e4117c0e20fba54804056d3a7272e974319043ee90e0113001ab15a8e90036a18810fda87805ba05b4ea97f43ee9ce0126801be76ffb2a8101bdd9f36ebb26c101c8f73ea62810199372ba62c101bc59db6eba62c1019d36fb2a281019cb6fb2628101be58f373aa628101bdd9bb6faa628101bd72faa628101b96eb72628101bc4d96eb2a62810199b6fb29e81019936fb25e810198b6faa5e81019c7727f9ac1019e9af36e7f9ac1019af723f9ac1019ab71ff9ac1007eafdc6a0406a387fdc6a0406706b2634db9ec6b04066e6b0632db9ea6b04067db87ca6b04062edb8e95b0405f8dcae65b0406a562adbae65b0405f4dc9e65b0406a4626db9e65b0405e1da9e65b040622db8e65b0405bdda8e65b0405fedb7e65b0405b9da7e65b0406a8987e65b040) (cond (Nat.blt j 8) 0x48f83c83949a1be8da29f214e81113803ec1d45df21758ac15f50a8521804014716e266e65432905a84052c47b0a47bd2665ad62b47f76300ba97604b0ba8548042e9d52010db941883a42ea1d2011682602226fa0bc004cdfe0cecde4d9cbdc2917895f29cf18ac1a75c62b041c43f69ce0108752180459d7a0052212e2828cb0ba97380435a22276bd67f373973c62b056ec012b0fdc628044a16e4d90dc03e1c420106090076612807b5fb00da96705bbd8e13d130fdc958043f725e0107abafdc9a046007543404185afd3bbb194c641bafdc6a042e994e01003fd1982ea5d6010ba97480539a5d7192c1009754107b190c6414bf2360ba953805ad421d4c2010f8753804fae54f186c10f4579013a58981a1cb11c90d95a938131e129db919aa1f18ec14310fda838043f6a16016a2a8c973a06a1718ec1a8c975a04c9daa54e8bee9d7192c10ba75380404a96b40ba8758042a1d4e0147d4230a8bafdc8a042a190a014331385e9721d281a5c984a049d05c8bd16ac1814dd086814f867ba5c843a0400e36ab5821d50e0136a1f196c1601d5de0bbc67323f63fa0ba87180510ba87280462f91fd2a516356e4a25a400ba95604c3695318ac1011f5a9074ddccba829d50e014603c5079302ea10e0137a13e0ba7308055fa9f150e81193cc98081c03e83fa4782c01d50c81342e5d5201 (cond (Nat.blt j 9) 0x403f72c8100fcba6044c5fcc1b81f5f854bc032a1dc1cafdc8a053c55ad4ec5d93b42a1842010a86218043c42a194a010a86548058e598c807806977476a3b40fda5380460ff2a10ea0ec0ca54380695358ac12636780ef0b54218057a6d721d281001c10a804e05a34f21247e66240fc0613b736373b1418b2777b54c63b042d5042014330f9134060c8adc79dda5998edc1cedf214e81071012f1cdc3e01b2d0f186c100743110402dd0d810a8741806df2612812323b466b28480c012d96a95999e13b03c99e8c0fca738043f29d2010fdca780402a5d0814b4060d84903d4df4a9d8b9cc5cb5d9ca84e84ebc032a1c010fca878043f290e01b7c843a043f721e0152d1f2c84d62b059803d4020200a3a172756a5680fdca58041c7b2950e4158029d50c147c00ba754042e95020101ed4032a18810fdca8805fb12b004a10e30fdcb580504e20e077a0a74a44ba46d721ce8172c72236c0fca53804198c3e7015818fd2cc3fb292010feca58043fb29e010feca88042ec185b77f4a95bda54c63b043f69520115188f809d8186b7260780a5410804036a15013ea4b52f80b5a4c873a041ed2b804ef4726354a90b55528dde4b4770e714da827bb4b74b347f070381c90011c83f72d2010b10e70fe07817a4ab0e8b4c873a05bf404a14eb5630e15eb0e30e40aa7e326c0b16ee6ec 0x10fdb838043f720e015a75a50b87428042e1c86010b875480429ca9d4dd4852c429869952a5ca81015997886e803f72901060883983d56976bf722810ca8738042a1d0a0157c5b21ed5310f30a17ef0a00a23b91a71a01b1279015858cd7bc3883c41d1c8d5dc39403b2a5c15aa0ab07407218032a5d010bc5695fd5615a1cafda8a041d07a5ce029d886010a7642805ee55d9ae10cc3b42f9fa5efc1f10a44905c01dc1e0bdc1e4aec589bc059c1e99881ec053b5fe5fd5b70a606d17f061859fdbf41905dc1b0032ea0414d3a50c4d86e1f18ec106495ed00190c9c10b8710806df2a0e81475662b7ca93a054dc6a4fe92e8ff829432a1d2010ca8758046d818fb0a732e32c0ba81080402dd0d017bc00b753404036a04c1b7ca84a040214c441b7ca85a040361450127e5e100dc85705af83802150860116a633014a1ba94f9116400fdcb405e99da059d59c03f6a1011230fd873804d0fdc8480465285260ba97180439880097311043f6e1e013bc63d7f184ca93a05ecc418d6b400fa8fa2e329ce81775014853fc3c2e32a5e813fb2005313782ae293fd3f4b0be5fb739421a0404f90628d4bc3f72e2011340a800dcb8605f914c54cee321ce810a776d7337a33bf3af4fa4f80e93f50b8743804dcb61f992c16a8839421a042dd086015f2b7ca94a0404f06225e057c56a6c03f72801)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1ea954290406a6067475b8c653a05fd005e207e061ec28d8b08997c83ac1b9799791f8018c197609047547345fcc05e15f306298ac8187a0a262b2255e3062064857a45f5885795ecdefc19275eb5f10ea1620bb061e018320e56403aa5cc100b973206d725ce813403b65dc10fdb73804183f060cc1c52d53bd7e036a14e0173b0720e7743a62b056a7b5d0c6411f3b5ca74a043dadd75d2c1854a62b0402e1d5810b854380405b36765e5061b01d17f47dd6d545b7062e5bdd78c2f04d02b43d460b74fc2c7bae325ce81ea9752906a5f996c10657385ec437521a042ec05ae6714a5062d1bc96f82dc4f82a0196c06184183b0ecb84c63b06d325ce8113db4ca93a043f6e1201ea9731904025cc4c15e2061e17905e9b9003f721010b873080509c289fd87e65b061f6a568152d72c007530005ce548681ea95309059dcc0168198d98818a66e40a91bc12113007a065a9ffdfed08ce841a0021d0d0106b00653270402e1d0810b874180419801d0c4c100b7431043f6dd2015704b8060c1a942ec2f13b92372060901aadf6a568127dea9531905bfed3254e814b166c01aad9a58957c46e4187b00fdca60500a96108047946d87a1b95bbc37f2008743604d84d95f0a85e21fd0b3015c418b5341e83c84841ad1a10f0c0da8738040372a0c13bc2b00ec071b4ca73a041c4032a0c817fa 0x11a80818af52b2741b663c2e1062dc9b48fcfb48dc06337272a57af13c26f1a6274606a1de49f1ad72a3652c12370fd066a10acfb53ec18bd26f062a54adcf2e3214e8100dc8550403aa3742bcb7ca43a049b8186d4b1018b50a0187c063983b99dc9c58f44d8a5ea603062901f0d3767e100643250539d0cc183f018ad098187a218bd7a1700ea94505ee00290c9410688d73e67e70609d8ac19b1063883a99cc9b4192f1322651aa066ed4b938a0e550a817627bc2cdb6a57992c152d7290e81787e018a90b754280543e02c06246b262806089898ffc18b94a1062f43959b89a0192a12d2600fe184cdcb04d07202061ec4c8572006924000b873406e3250e815b06fd067b54f83ac06ae6200fa129062e43859a89901926076421805c9ee1f192c10fe3f9062cc8e98811ec4b44bbaa50c6413ba6b76217fb68193d623061b0473b12b4dbe4ee2df250e810ea0b875380418761402714fb005432504bd1ededf255281127017ddfd418344b03f206198197f062c02e19848ec5e07067c56d1eac0250c9410ba942804cfaa5f992c127aa5042411e5061d9d4e506c1017c55f13a03ac2998b41b001d0c00100b8730054061991b018a80b063923322b1700f50fd0fe1fa6ebb7da94a041871ea9430906d7250e81002dd50e01b7ca95a04bb9dc403995141839521a05dedafc8902e550e01) (cond (Nat.blt j 13) 0x1633581d41b25e994a81072975a62b041a4019484c12fafe65429042dd486010690019a16ba6ec06b652cb7e64b058c802a5c94100ea922072faa4a8143ba92a0403a5c8010dcb21804dcb4e72b058a402d08481974a60b059fc501e85b8401d9080197a642a055c02e5d0a010b97218041816782c99f838bf9950241600065c1aa5aed3810ee486810dcb438072faa5281943a62b054ee486810dcb53805423c0618c039909413efcb5e64b042e50c20100b854104e23a308cbe654a04297d950c641974a62b07a9fd96c11f2fa9d281743a60b0406aa00e652504bb94e25e9952810b97438040061d02ac2b72df996c10019396a4cbea95a0403aea441229060c3b2dd52415b8975a64b0402e5d5810a80b975380655298ac1753a61b0458b2fa9d6816387fbea7f64b042e9d0a0100cdcbed4f436e1ce0167506094a38182d0619d7f036e0860100fea6504183f2fab8ca92a04cd459c3fb2ce017a976f5ba302c018b800db834055cc18b37bab3c921a051c8063e0648ccbdc844e059ca00eda9105ff4bc9ffc03fb290100feca607fa98c64132513a0efcafdb8a043d403b2a4c1b8ca63a05dec3fc4f0192f765062d89ee5ce986c16660a5018d5b949c46d83d418f20f1063b83d99fc9e41d019bb4b24303f2063a818a453270900a9644049dcf9d48c67e827b27c6ba6b87301a4 (cond (Nat.blt j 14) 0x14624b24b00668890fec878043721d201560067e819b46620dc84380723aa52810bf87b943a0459c372e1e010fecb7804fdc0060890c1cfc18ff1241280649c49a1f254e8187ca63a061f2a4e81c8ea97a0418a300a93250403fb21016b287c921a06df2486810fe871804372dd60175b921a04306bd8197f06c914b421d44201016d401d4c8c1953a62b04021d4d0187ea95a040067d0ff9cb5cb018ed0f20f6063d43acf802f81ae16240dc87380439c372e12010dcb858043fb2e201218f818a90628e5ce98ac153fcbea97a04773b921a05cee98a8173ba92a07b2e9824167c0019e97223f37340b32bb3b506388590b953bd3b4372dce01066d0196e066a8196a0dc853805f06891006bd818a0fea6109050ee98a8153ba62a041dc1ec80ca65280565c46a172992810aa2b632912207f0a00a10a70a2743a61b0403ea72b0ba6428056effa9902410ac6f268ae007283e7fea650907fa9946411c86e563f063f018f4fe54319041a41ff2df952c10772216eb062b0198901c8cf8819f56626640ba6218042941f08fea652907fa995241ea6fe5b0418f957c063d52a8186f0874218054c4d0629836990a01ea6f54b0403ba0ca6518043299520187ca65a0401948441543621b04a94bc95ec1dffa990a4100ecdfd9bd018a20a0060a9fc1eb9da9ce1424183c0076210058c8019084c1 0x45d85a4d0b80b21a35a55a30dc9738041a6a068901a20c97e62b043844b17fdcc44c04c650e9cac16da1801d084810b9421807b25d0a4100b97440407e277f125c97e64b044e81963672164ec975490725f996c17a01240029c2a5c940069c8186e47a061b51f1ea8196b17017406a847169064941955a819e62178019293fe485c84f1ce9a88906ddc1b610d87218049109c9d87ba92a061ee486810a00a6721011e018697a70659c5b05c0196f165064841856b803990d414eb73506dc81a7c0fec9880559019e0c93e62b04b87dc93a04361c420143700db876041b770a30648419a373813e0610db8748050dc9b8ca42a05ca95e818018e76fe0db7408041a332ae6bb943a61b0725398ac10dc9438040060f5eb11ac183c77a064e84fc58c1962065f1cc50bc4dc5844e01aa0062f81b81b6406cc019f9067d43c0e0e32818fa063d145ad53d4c36dc86010d9430b8ca62a05906380189bc40060e5ddd5f89803d93888fd606fcb7e62b04372dd20100b9740065d298ec100a97450419e10ee01e8c2e5c420167997a621a048e4183d87ba63a040068d10f818419ec56e06cdc192d12b0fe33f159d99e88dc4fe6531905a8d1a61ee54e81001b38067d58563010e8182b769741b3342a0db71080419e75691eb56f2310678c19281263fb064f018e8063880398c94157c57a0f10e6526))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10b84218042e150a010678c006ce41826ca9e62b04a2c3729d2012c8b9ef5efc5a0cc59f59fcaec361d0e01620743a92b041a3901ffdff81bb3634083fc3803ec1d03f4006380183a1a800c65250520b75bc069c8b1e228c8ae17192c1b87c65b072a7996c1ca9e64b042ea54a012c891ecded4ee4bc2dd718ac1219e036dd4e0122ddbfec7a05bd89b01aa8100062d9fd05f890ae5b3069a7faa4c6410e90eb84ba93a0403b2dd4117f06a931d798ac1c75e64b048984d5bc019750ba954807aa7d96c1001ab34bd17d0678019b8066b12851fc6c46a86d41ae2066d01a01cca6f56f76fb0db8718043721c6010db85180436e106010c3aa5ce013b96fc6f4069981f97a1bf81f01f53900062a52dc6b426fb06ec01a65076012d818f97f712513b1a33d6c16c81a6e069e1cd83d5ce05e8186d060ec5c58644e5717012afe64209050c4006b8d2d1fd41a803aa588106ca019a21a71ab066a9fb01ab87819e477947717f1a006ee0193c0e4601a6117e0ee329ca814b42e6064a46b1cf0b1373000628df812c5fc91d5617c068841a3f066801bb60e217e064e819600671a51a906ad9c066a069c2d82dc2e09064a8192885ba63a042ee12e98e810699c1a270be069c54ee986810b70e813b1a887ba65a042e994a011438e5f2996810f83f585ba64a045a00069fd2a5ee1fa97b41978 0x1dbfea7a04056b064f8187c13663b06adc2c41c61eea4e8106af15e003b194c187ba95a0402e1d4c107ea95e62b045bdcee54a812241760019370648c18a74b006fa5bd09dc7d16f02e9086010a912e63306abc1a4cb4a06d988c0dd03d50b99d44e721f98ec14f866e00e65350729398ac100eca85041b81dc1b2587ca43a04032a1c8173d87a954a04187176e87c543a05600192d53a063e4186b12b06efc9b47a96d82e418a5284942818b16f01aa80663c1bc7d5698af15d321f996c156b0e64f70fec838043fb2120144ad43b42f108a0f25ca8100c984004032e11c15687fe2fd0c18696b26b80da8748051e98fdbb41a7b001863063c54c819250fd62406a8071ed56c4f056400ec623041989907856cdd7350f973b122077621069f57435109d189562ea74b853a041af673e762477074a84c62b0419d3bc05684ec6ba06ae8a91cd95916d91fc694db91b9fe9bb13ba1ea54a8136a06573d2b406bac0062e52c9bb81861068ec05f7b75c64b0436e1d6010fdb758076ffb2281014a062a254ba92a0492a30db5438054db6ffb16813340149003a988c10ed0ee218b57b41ae746f73327d0e854380437150e0100ec8570715398ac10018ef0620e75ec069a2a4f98ac10f12f80e70e80dc8758043b18997a1bfb2e3992c1cb8e65b041abe0e07267220e612ac84e62b07217992c1) (cond (Nat.blt j 18) 0x53e8c8ca9d5e83cc02bf7a76f306bfc0066ac18fb0fe5e61a30731418b618ce92b0406298bd6a799528106a982e550a012e1069ec589e89bb81afa016d418f8065d018e65e30fb0700b952180418b20b9752804a9c1ac1abc06b881bbe2e6005421004015084812617b7ea95419058b092fc12f1a137a06d28bf85f01a670f519af01b7606cc1ef950f98ac14f60c2ed986e32a52813bf0e6564002dc5eea1398ac10c0178478dcfea8a06a1f996c1016a0197b0659c18eb0ee4f432a47c4ac06aad3d9ce0aec8e189049ea5398ac117267706bcc2b49ed1c41dc18f47a1eea52810db8548041b3506bdc7adda5b4e41ccb43941b697b57b75c3a69d318ac16003aa5541790ecccc2ec1a3a068e01a7c0e85abdcfea7a05d3294a810dc7438040065c818e2062c150e87548053a85a59b81aea0e40a4241b387aa063acee4c801aa7534200372108116b06700ec87704036e1181060fc2ec36d0c2011a1063a4ec03fb2d2010b1b4c753a042c82e8186446a015e55dc196a062e818a852d352d938c58999c1ae30bd07d85ba93a041b307a22f846a341ae873a06c991e918118889819803190941075142bc2e418617a746706cec1b39a75e62b05d2ea4e8184c753a044bc2942b470ae00196413c66106af41dd5fc2a4c3a332174b952a041b340689de802d42e9d0e010db7438069d398ac1 (cond (Nat.blt j 19) 0x185ca93a0481c1ab11f112c6f606d980065a01863062955c40626067dc1ab500a6325059fc81a206be81afc06c901b2a07dfea9429041aad2ea7f992812f55bbdcafe6b0617298e8184ca62a04372152011eb72b7b706d9c00718019ef064b41c2106bf4182606ee1c98fedcd8fd81ce506bd59c81b31063901af306fe0032a5881677073a018fb063a41abe33733885b943a048882e1486011019665bf3e132150bf9a06ae003fb294106f85ca42a043f965c00ee2e45fa1a9069bc18a60019b6064e17dc1926066913e1584aec02e5d50106b94b8d6e99a8bc81c6b064bd9c01bae06db836e14e01061d41aa4069f87f5d4e98ac1738b8ca75a047e1bbc1bb506dbc186b33d0d9fd8c58d4a90ae0aecfe8329d0a01063c00066c17c4193206480ad4187106a80197e4f22ed07198192a0db5218043ac4062f002a509415292a32aa6af3653f636754ba62a049ec1a6727a061d80063f05a94ee50a81279b5ca42a06d7298a81061e01a610019ba064a818f806b818f41bf25380639c9b52c41c2d1b26b706cccaec4b43b4bbfaa7d92c132400a9437041aa44e875ca42a0460714f87f006df81be17290e811eb0fec85804fdf21f992c1a87e64b0439d70018f00ba97280418a84e106fa54bc03aa1d417140dc753804789fa21f290a8106dd4e90198fc478c006f954ac3d018a64ac231073 0x4193b060f43614860106cc41e02a4a80394066f66d068a819b0065f81b6e77b06fbc193b3a9071a4ea81d7806d99b8c021950013b66e800ec64304f06f941b72070cc1879064a5fec02615041241e0bf478c681be01ae5069a48ec18fa941a60b041fc8e41f01bf90659c193573b941a042d86889e4dcedf290a8108cacdd0196b67d220003aa5ca01637064bc7f8006f982cd6c81d84ecca018706361a00198c197406da81b64771070ac18710db8438041c3e061b1df01bfefec6439047b5dadaf41984e42269341a07d800729019a3066072dc1b39065ed1d8dd2e329d2812a52772f52fc01980196f6ba0631bd06cfc1920074fdfd01b3506cdc1b6500ea64304d7f700543210402150d815a94aa17aa50ca410b46418418c9882e14420132d061d5606b90595ab8ca64a040071ed8e4196862357e06fec1b2e06cc01c33742ea50e010628216ea528185ca94a05d6ea5281b5ca94a041ae323a22f4e40a547313e4727e0467065ddb0710a606af58a93220540071d41a2606890196206cc8183b1f906f9418f3074c8b3e506ca97074a01bb306ec41d3673f73d28ec0d25500c8544043214420100dcb8405898032e10c1061fc1ab800b8540044c8372d5201b5ca93a040071b419fe62b067f01b2a060cc7c41bab737074801d2e085410804406ae4606c8402194c013bb341ba77333a6))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x16bd06ed81cb90e3072851f41c6d070bc95e15b15e04f2063b418a90648c18a10b04f70c87438041b6d06d9d90dc8528042e403fb19416b40bb32513b0bc73ca62a04c95d3298a81071c83fb1ce012fd0638c1b7c06e983f021d50a011f9001ab8067e11d41c65067f003aa5d4143d06e9dec10901c2e3c19b433a3f2a97e54b06a5fa92c106ddc1b7f06dc418a606facde3aa5d52413be15a94822c00a7620041b3933797ca42a045dcafe4b041b69001af2067c019ad3333eb06ce003f991412fd06d9cccea5f90ac10019bb6ac067b4ff4aed9f82ac896df29968197ca62a07a995024132e066ac06a8067a419ed06de4fd81c24071a8bb3aa5d0a41362767061dc19294ae06cd81b3000a6525059f99e02943725d20154ca62a047e83c17b9d7298a81061c40371d5011a2001a600738da8419b0062070e432a54e01063981b2f0ca9528041969063d59a4d06dd01b76071e428c025950013e6067a5ab802e14c810a318fe418ad071841c3f7a716c3fa2383e42f20609d195ead5f819e00a4101b261a1a85e62b052b03c4590ab321798ac1019c01e4aaa17298a8101bc87d59899181b770609802150dc11978d391f7230740fdb538076ffaa281001cb663e0ba853806a17992c106da5b981bea06ddc7071b01d81970064f8eb44071c419bd636d85e64b050dcde8ddcdd06a55dc1b2e 0x4da01a6fea64109041bee063065fc1c3a06d3e722107107842e001d31722720068c419cfd04841d3579f6f8064a0c981de53ef06fc52a41966063b018e406ec41baf00a6425041f08d01a0cb21f29928136a36432f5c19ec06f8c1be13b943b1381671650019eb06f890e88d806fc06af41aa90649018cfc1bc1bc81a316b46706a1063e01a776e6075919b41d7776e7e0068e54e46b81a69063d018a279736285ba73a0419e906f801bea072d437250a0127d065ec94109043725d6017e043862c0001d0c5c1062c81c78071d018260c1a2b061d1fe92fc02ea1081069891f40062c01c721a22344ad47c069852f52faa1f18ac1063dc187f5ac2bb08da819bf06eb079c8ac0728181bab1c85fa24006b901ca1071f418a50608d291fad29401d0c8c14a727d6ba0dc9858041c71077c96f1ff4a7ef5fc0e8068916a019755f306597b2a4ca411a517c4b84a7063c9fe0ad93c1c92df72568106e9bb254c641749521a057cfb2a54a41001aec06bb92f99b0cac1a26067f81b645ed5bd064ac192f105071e41dee3a247c001aed06bac506dcd2f59ac329886010689019fc06d817ad6ec1929064b421d042010ba7418041c75077a8df91e0006adc1cf50e200fe96505ae5aec39372bfa6c12af073de1f298a810ca97280419aa4a9068b51a03f6e160123385ba62a042001d21067b9afc1ab0) (cond (Nat.blt j 23) 0x4025d0941068e019e406291489d92a4f18ac107701db81aaf76c06cfc1a7c065d01e3143b070f5d882cc1d32071075dc1c6f6366bd06107195466066f066c81938064c01bfb6f02a11f8141c0c00ecba5058919fcdd2a1f192c1065d969c1d2406adee1718ec10ab001aab76a76806d437070e41d2e071add07185063c066b81bf7078b4192c66b6321fa73e0af5a028c063d81a2e1e51335a562006ad42a84d021508201063e44065e462ab0fe6548041f41bff439521a040009543205a892c07f00065d1ba8a989e80068bc1951f97e57eaa71952816736a0070bc2ac073f0a60789019a506fb98d03fb25e01065990c9cc9cd15d8e915faa5318ac11b812800b873207b250c6414b1b7dc94a040739069f2a5f192c1a97c54b072a5d0a41474a97ec4b058f0186f073bc1caf10feea5fb16c10a4ec54319043071900064999b81bf701cc41a7467da97c65b07b1950a41ec65409059f01a3206faced6a5f10ac101cb01b2f069bdcb91070bc1cd081c986b419340087430041cf16ff3fa06ff04b0c0b97308057f8a9401d0c081076ea97419042901d81de5f299281ea64309041860073801ca015fd0307706edc1baf066a0eb4fb01f09f81dba9950a4167306f901be007707801c99c901a6706b3f83f306fd4600654230418f73e907343007a01c881a657240693f63f106fcdbe14fdd (cond (Nat.blt j 24) 0x5dc01b3301edc1afa22506ad5c8c3f92adeac18c4d41e7c7b17ad075fc1d7b075dc1bb0181aec76f062ec1b3200ec97505300ba84005dfc39fb1d50e41514f2e371d68167e1bb064cc006bd5ec83e5299e99e13020032a5dc16fd075e729d50e41075d01eb31fe06ab8e7a6077d81dbb072cdad01e27062f81af7ca97319041af867a1a80728818ad6681abda7fe6b054d81c3db8da75a06a1718ac11b401eac1dbc06bb81b6a06af1eb51e81c7c0e95c3fa5d20100ea977043c11f5df449d1981e6e7a1076941cb0072a81ca20728003b2a4010ca9748040372a4011a700eca7707b25cca41302e5d46011f16ef06a8401d95001141ea5075a81d66854973b07a9950e41061f86905e4e9c5f2e3299681070c069c4a4077e06b85e80bfd0901a7e2fd43b0e547277277677846d071bddd019ac0688bb1d0c641067dcdac1c2e00c75450653298a8117e0fc3322a727d4b0b8da94a043e42f168c598077b0097537053e4bc01d30ea653190418ab074ec19f34faea65109041e7f001b687777750bc46976d065f4dec1e3a76946407198a0628418ab0a01c1931ea97439045528066d81a74073d81c250708d9a41f418a40075422042075bc1c6c0ac23042e1ec001b65772065e82e5199d987064b81cf00789c1f419b407085bda61318ec173b6e20097435041e356650794c01d0c9c1 0x1501da6401a265a9063901e2113d4ea7ea781a2473d07b85fb01a2846452f77e0b533a0729c1ca50739418246af0609950e98ac187b954a04b981ce7625320dafe65a06e3695281001be47f13c1da1073d019fb00875360418bc077ec68019285ea1374e47e47e6064b8732a6f82a906af01a38125621071fee37256811f756d064065fdaa1cf43cc07f07ee20c075f819261354e200c9755045067f7a990c6416f357f0e66f1062e818aa1ed007543604de01ce40769cdc0481dcdbcc1929a95c64b04006ef1fa41eec076bc18f5974c63b0448ddb01a2a071dc006ca9fa5f9c1cea141d77063e4197b07b884b92edeed2d81cb80b97408042e5d06011636e90074101058f01dac063c86f41a6a7300c1da006e6e333c0b51e5072f407e506c981bb67e312a4b77b72d2c81cb407aa019eb06f4a0161647141da7063dd5dc36e7ea97539042cc1d7e6e1001af677906cf0d9bb25d4a417aa071e5cc5ac8183201efc1eaa0698c19b1071b9ad0bd25d718ac10af5616b2071dddd8d8c006c81ef5306933e46306af4cf11e84912c5ec457b77b37291c1ea8069841a37071b0285d0f18ac106106099cac19ea081de76e072306c8c1b256736757202ae5e52e81a80630fe01eec1afe46106aec4892bdebded5ec41af07730658c1b365e47a5061f5c883f4193fb8dc74a04b9800738837261201))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41afa062f9fc02ea086014ee07b99df419c1eb6077b41dad068ec7844062aea3250a81b8c942a053f418617ef5ad063d46f81b64133001b3f06e9cffc1a36076e8037261811340dc952807b27d92c106bdccc00372a541148c8183c63b7e0ca5e64b04d8837294e0153a942a04007b85a942a05af8cf80060901bf706ec45adfe93e1fe01881db4076c8193c06fd57f8606ce5ef1ea4192406dfc37ee13663573a068a0fb01a2e1b4063a82073a41cf356e331060d8006ec01823141b3816a4f77f77bb06df9fb44d41841db30648dce41a273eb068b46cc18e906b6f007af06068c5da819a7063bdfe41db106fd002ea1c016337a777032e00b85440418334dea7b2550a41064f8006085ffdd076bc19371664f37f364251c9831287220f90e8220073e0006081ff81bf1701dae1654f27f27f64ed073bdfd01f2107790192a0ab3eb139069801caf072b47f1e88fcc4b87fc1cf701ff41b2e7ff5c1d206c1dad064d45913c5fc4195fd41a2d481a2b5b03eb063ac029951410c1cf51fd078c43fe1ee992813223633ec067fc1a3507d1e43e3072b01a251fe42d327432073a8ca0006fb5fe98076994068a97ec1daa5ad064c9c84584d0bd078957d01ef54ee7ee7f014a076d8f881924068e01a6e730072a42b82c4ac5d6ea4e816b25f42f20fd0699c383b2a50a410be87a943a0407f87f6 0x1060b418eb77600ba872056890f8196e476ca94319041ba2239001a4186e0718019a42818e8069d188d7fc1f37075b43069d88bc1e28074f41832060c0197656437336443087ca94a050ec1c6a4f800186c06eb4186a067075841d6b079981f35069c988419a221dc4f5fd064e16d0187852707bfc1a7807f06ca81f6707b064d9ee019fa199941aa4073d45060c018ec061f02e10c2015e7069efd950c2410ca954804ac0eb09c000619818c1868065f81ec1a6e5fd5f91019345b0061d01e6207707cc5db4b064c9ed022740c006b0722fe071914b00061981841ba706dd41a6c5fb52107be41a72223065f3f990c6415f6064c56b41d3c061ac1d3a0780684340db870804392e32a5681b8ca54a041b3206cc372988241eca61090549550e986c1065ec0070bc1b7f060f8183c06db41b6a5ef064a9698186a06bf01f2d2c1efc06c9018fa069901de863d0639018b8065d18d81b2a4ae074ad5e01ced073ad5d4a9d0b10b4036e1c010fed87804507b841a3e065901926422076d8606991ff1fc94a09a0fd0dc036150a01d8ec95a0654f18ac173f06e074c01cb0062b41ae73ea0018b242606389fd019ddb0cb88ec3b4181fd8dbc0060d41c28481b6606de17a0192357f0618c1d242a0c95e64b05094183e0ba542804196b62d4a5072f81ce2073d81b2106bcc1f240b97208041ef2) (cond (Nat.blt j 28) 0x147d6a706b981d3b074dd026b6bd141ef2066b01aac068d018640ba4308041b1fe819018b306af4bf4372a1e01332a3952c130183f001bb606fac1bb9062a02941f6638d07dcc1ab063f06780199ebc1b42e419747f6068e11e41b6807e95a8c1ae2074dd5941f3d06ad8c26718700d8544041d32078cdaa0192f06d06e63a064cc18652377019755f1062c41bbc06ee847f6064ddfac03729581d8eca5a04e9d43b43a0001be706ed418a40a106ec81aac078c18eda9419bc062064b01a81ac1f6f7ab06947506d901fa167f06af81d3356107ce41ab22098ee1318ac10d842180418fe4215c5989b650f18ac1d8ec94a05ac58cc196e06ac94d44fee3255281060d7b27d96c1001be0061f41e81f3b0c02614d0107d9c1aa4633066d1a7a30610ad065a1fa81a2c458bc1928060e94e41f3106aa9f8c196a5e6063f818ae3a85fa06880db81bb1060f04ec006ef8187b07806eb10066cd9063dc1f6606a8d8c9e88180fe94e01f3006aa41b3b07db01a81f3b06d8c1f780789d9f0192346562e0649c183907894031d0d010648098002150c412302d9d1f06acc1d2807490a00b8752040361d48113b7b67ad36f47400dc75604197612d0a0060dadf20868106ea0372a1601943e62b07fb2a5a41066f0dc721fa52c1367001ef7069d01a7a43800186f06c06e804069dd89988819a73418fb (cond (Nat.blt j 29) 0x12ab079fc1f3c070899078dc1e750087546054a865a1376141a760608c1af6532579428075d41d73075bccb55e8d841a2a0c1dbb2ed429062d8dddd2e98a81481d3e4f44690018f03faa95c62b0418af372374001c2306389699f8c1b62576075c400638418bf0bc076b81bf4077a01aed077881a6f2a5079e418e9063b41f3606ff01faa069ec1b637e3075c01d6e075a98dca62b060b96981823a54e62b043076dea5f18ac1070981a35063e4ee8006fb41a2206fc41f3306fbc1bf707c6f6142063f0ee58d8ee15ac1b6656a001bfea97e62b0489c1bff561101d633bc54ca72a040074cc1d312ed2373b53ba063e373fa968106ff00062d81bf906f9c18e436e07e841b3056b06089e894a98e069dea01da7076bc1ba256d062f88065b1584726d3298a8106d8c1d2e0018b6062d02c41be50768c18e236c00ea653047078941e6307df81f3c068fd0a4db4db01bc1d2e072c818e957a4f95ff521075881d3e067e50e5392dd318ac136500db744041a6d6340db421805ed01b7c06cf86850ee54a81076a14e818b7b4ca52a0400aa062bc18ad07de01ab5067959901ac389ed19801939065ec186b5f7062ec1c930be065e5fec2060069066b41be2001bef06ef418ac0a907ddc1ab4663067901a9ecc1c520bd065e1fe98fc197a5f6062d81938061a95a41f6106ae9fcc192406db01fa9 0x123e4f9c74e62b043fb61601069d8eca7a04eb02a10d80072dc1c29068f98ac7e91ddc84907f8d8c41b01e6a07aa01df172e0748d480b911c5694dc81d732ff47e07ac81e725292b5001c2806b7324fd077e81ea706cf41b337eb4601e22735ad067cc1df0077a01eb1073d14e00072d41c27070e418646290718c1df907a994f1cd8036dd141101b3b06cc59a1fa50f949819f107abc18315bb431ca97549056e09b01deddca6429040072c418f4063c83bc1ce50708cdb41fa247176100db54505be801508501623070f41e6207a801da1075fc1d7b1f237c1b44bb068d9680da83d98901de9436075ac1d314f8065991d8ab94841eaa079a8ab40063c418ef072c01c320ec3a7741f66070b01c24063079841e7f274066f49066a50cc1cee156b0e8465aba7c654a0418e0074fc18bc7e222633800b7430041ab1075e18a83f6d0e0106ee8df14c80072a81c2e063b59141cea16a060dc19a57c1e3d07ed85f41aa706fadfbdc53f100063a818ec070b41bfb0e7604073a41d65066e0e881e3c079e969cdf569adf1952812214fa075d11bc1a2f0018e80729c1c2b063a81bf9582e995201075885981833063d4dfc1fb206a8d9a9fac1bb306dd46e19077815c818ef680063a01c3306fec1de9069d8d894090f13072840070a018e7063943881bf6076d01bfa077b81af3077a01a75)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1364065c40071841c7306ff819ac73b942a055805998e81e2833406694ba4ba97cc6b4cec01d4844100192f07b067e528cf9cf981da80658c590306ef41e26070c419a34e62e700192e071bc193a37707a078bc2801e7e07fdcdd01af807a901834060801b205f26ae077f43067e12881da70739e552982c15b0070bd6c80071b41afe5f02755ee0739528558c0075b8192b071b01e2c07d07ae41ff457a06dbd5ed6c1ff4dc55f16b81ee157e00ea645041ce306ea81de747e5ee7fa975a42b040070dc1ce5071a41928070ec1e2f06cd01c737614f4601841e2907a07ad98e41874376067c9fe08115b0e84206db01b627fa46f068881ee0061897b09d97a81df7575001ce40649c1925122070d9d955ad8e01e41eb507fc01db6076d01db05b23b15b5069d58e419a1066b5ced0868152c53532b43f07af91801860001c660738819250648c481dc9cb18d81f7a07180ed57801c70070e0025d08c11b500a7423041d362c1d3006fac1db2076c01dac5b73ad37e5b1069c419af00b74210494b9070cc79018ee10bb02bce849890f46001c62072f81921063fc3f01c30070b41c34078a01b2d071b1ce93b5169db9ca0186d63207dd81c3c3b15bc07fa98e01b41ccf07ebc1fac07ea91f8ef40369d141241aac42f201daf076b41da95b43aa37b1c1c311e200dca7604ba4bacdf8036e1481 0x1065a99ec18b662c2b85b7078e40076b01caa0659c1d26101e6a0bb07bdc35b806eb41beb5ee060ed8908ec8c48c08bc74ad07893fb190a41679001965162075a01ca800ec657042e01eb60a0bc1df3077bd7fc01d9480106c9c1b353b1060dd8808b41c150f18ac100ec545041e72231001ca3065881960071c41c6e071d41e6906db81cad77b52e2ff07edc2d01eb20a0ac1c81ec31f206bf01be4071813841864077c41def7694bf6b8068895a0194a8ae325d2810bd3210660be071e81e38223072a0ca818f50bf071f83800072841960071bc196c071cc1e6706db01cab77952c0700793a90ac0b207ac17ed9070b19ed6077bd3078941e23078841e27066e9056f48aa443a1070a05077fc1bee077f4032a5141665078d8be01db6b7ca62a040071f88919e57fc1e343603a9367070e40071f4193a137074b4193c071ad5070a02b81eac071bc1e6306da01ca777552806c0750a8481deb3c1dff066d8c56b0788419683a538a950c61ee50a81676066e41e22077f01de4524068a41ea5077a028246755f63f107ec01c764e128e8092221ed00ca943051c4182c060ec182d14dcc1f24101b6407bc8cfc9e83fae1601063b6e3b25e8112c001869471060941923001c62d8ea97a041925691be176a4e8106ba81e78001c2f066b41bff66e0a5078a81e2833636b0669cce81eab36736c) (cond (Nat.blt j 33) 0x58d18fc1a26066c819b6312c11d81964081b3472206ed93a0fb50fceb4fc53a41e3b001cb40668c6801cb807ac83dcc6b307cac1be7078b81ef106db58cc19fb07fd01cbc063d19c01e3242f47863e066d4b46107ab01bb1063a81a254af4750658d19019697e23fd36e983c62b0419642675b307e8c1cf307bd0286d439542a0418ef00a954504c88db81cb3073a44bd2bc0372a1810dca43804f8418a2062842ea4860156b0719c1bad0788929dd98029d0c01a73c92b051c761f98ac1068892a00064fc1c797610699c8c01e68064e52989f4cf0ca00065e81d7b175072ec1cad0ec07ba8286364d481e71241e290788d8cd606cf01b6a3e6061b18d58b87117b98802079a42fcba17fc1c7c001d6a065e41cba1c0194c8015ba5e906d5fd069881c7a0019770a2801eb007ab98c7f9504241078fc1cfb2e2079956c56f01c7e0ca6428040074c5a956e0019509c1068fc0072841cb316d281e69079e41b7e072f5ead4f81bf462d07a1003215041096d5de01a3d5e5001c7f065c05ac3881efe06ed01cbb079c41baa4b7069a81f2806189ea55d01981cf7073d56c16bd1b81e3f2e200196d076c81cb016a065bc3841efd06ecc1cba079c01ba94b6069a41f2706fbd8cc1bf1264265061856f97d003f9954127b150c24100ec543041e7b00fe545056fc2061078916b4afc1e3a001d27 (cond (Nat.blt j 34) 0x41bba52a3e012e47806cb100c192b07ef41978066901d27074c41b26069981cfb7a372a07290be69325ca81700075e41dbd1b5075941ce854193e064ec1e6367306788d0649c1b607e1069f8a07ff81970064b19a01a3453756e068c11d81d3306ee0282d0a28c2831074b41a7c06cd81cf55fe06cf91a81b7424595b074ae93260a81071fc69c5073e14cc1cf62221ff56e0a972180610e5cac1065ac1e3c163063f0bdea131cac1068a13800a8c972a06a325d281071ec18f810007fd01d3d073841ce0075c41db51ad07f84d069d17d81b3652006ec01933078ec1924660068a11b81b2219c801b2e074942829064d99ac19ba1418ff06ce1ee41a7600ba850056dc1c6706bc4663a3b5073a8bb87fcdc41d264bb06ccc18f606ef50e1c8681069881c780ffb4c972a04007fc01fbd074e41cbd075b41db11a9073bc906eb0192f078dc192063c068911a81afe0fda4380470718c1aed43ba21a058d4193066507fc01962064bd3e8ec02875070918fc18f652f00875440419305ef6f90a0881b2f073990ec187506d941b2b327061ec19b5071d6d3254a81a4c952a043e0a068fcb9ba5fd96c1001daa1a2074c82064ac1928078c19803e419bf067dc1963063d80066906843e01ff5072e41cbd07acc1ead07a9c18f506ec818eb359c5ad0196a07cb01ef206fa01b6e479078cc1e2f430 0x41b365e8068c01b28074dc1f7c84b953a055855d588d7e41e7c068fc1cab84b921a054f2486810d841080613714e81009542e9042010084c2e50420100744ccc018f63d007102e508201007077b401c1dee00806bf80241db07240090a3f40241fad00807eb801c1faf00607ec00141fb100407ec800c28b80020a3ac00a0ac1ff8077b01da8075d07901d2a073e028b213b07ddc190fb54dc02a58881065a4193a065ac1be2079c59d81a62062341ce6072d01ea906fa01eb566c72233106ab8c0a0fc1aaa0748deb818fa21ac41d33073901c7a069c01ce0062ddad1cd83068f0c955e7a5fd92c15ed3ec07dfc1f3f06fc4fec1a2b3f8001d27076941de91e1075c4b07390184a06aa1eb01d310a0f41d216af060065a41eb332f06ab018f80659c1e6f064e19d0282a065f19a959c28af072c9c801ea7069804e01f7406f8041431ba068f8197a2ed326753942b04fa81f29001d6f073c81da30779c6fdf065941e6d064d99c890738880a0ec1cff6ad13607dc81bbe0dca7380729f992c1074d41aa4071d01cba1b0065999ec19ea70196507abccac1aa80ba7528041cbd0ba5218041cac1afa5c942a043b2a16011b506af81b6607c880075f01de01b8081cbb60193e07998192f66b12f064b1eac19790699c007ff81feb075ec1dbf1b75c193d07994192e66a068c82820065c81d35))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1624003e952ea4e81003d81bbf003d438000f574b953a0400f284b753a0400f006efc00f006f8000f006f8400ef06f9800ee06f9c00eb06fa800bf76b002f41cf6002f01d29001de20789c00e8ca954390400e62acfe6543904007a841aaf7a500aa59c8006aac19aa001aac334001aa9fec61090402a407cc8006a981f35001aa707cd80076d41965001db10fed848040076c9aa00076c58f400ae66c002b58c000ac065a80076b51c80076f819e7001e27067fc0076a9aa80076edcf80076e939400788c19fc001db82f3001db76fb001e78067d800ab0db41080400a9065002a02e1042010029818e10029419280029119000a30754108040075e418a3001de023b0028a400da9620400769d1c400698d3ec0077bc03a594010028a400c965704006b2aa001a802e9d001001a002e95001001df82b80018c026109c100199b9807cb8c00789d7fc00789819b7001e257e601600a5412040580255048101c22a06606207f9cc0a3801b615f3068e4407ae01c6d071d43210420184c953a040060501dfe6489c1dfd068b01d3b7c1fe42428bd06cf97c01a360a1841e7f00c6535041ba5073c5bdc1b2f074f01d3e4375bb075a97d14a41b7d06dbc1b6d06be41f75098c15a4752f001a2c53f1e8b8c952a06e325d681060f01e7f952a60b059e421d4820101948881c601fbd00a87400428b5 0x10780db7548040079b4c283945079841e3f0a0bd3bc1d41ce2074d81ffd0e25300a2882a2b6f40a052852752e0a607e943e41c72071c01bfc0708828780db510805c8c1db554b921a06d72486810ae00292b0ac070070a81ca60ee0f800ba854045e42ea14a01067c5521c86810aa00db854041dfa077b94dc30032b4079901e7006ba418ed193981b41e21078d81b711660b106b070941f43a419b0071c42a01e29066f98462079e81ae10a7067b81ca106c063b01b65077b54dad725ca81001e620a2ed107d07b0ee0718570b0281b2d141e6e06fcc1b330a1bd7d820a3f461c0078cc1db8b4ca21a041f10f81e7606af428d2bc1b71071fc2e1d4a01526077f000a2dc606ca4d0770ea06fb42869079078f83c450e107e00ad81ae23800a0901983a828b5101b290e806fac28670a1d428e56fd564754901f0306b856d99803254860107ec400a1cc28b35270c006a06d07f063078ac1fff002c01e42979141dc2e9761d009532705be01e2b078a41de287ca95a04183e0679d90075321041d206fe067dc00b40a3d8293b0a5b81e2e07662a52309f841dbb077ac282a076941e28002cd8a43ac3b01e25076f81c7406790007f074e41e2607fe9c074c41982881afd34012a3280049d1c40126567004956a800fb062b400fd06f8c0121954e63b0400fd378003fa55318ec1003e82ec00f9) (cond (Nat.blt j 38) 0x10a79c1ea9068e028650c1ea106c903dc2cc2c81cee077f99f04bc1a3e0799329f996c10eb063cc1e370a088183906c84594bb800d8754804296c0a6c429e407a981a350ec0e40e3136070e428b53fd07f0a6bda8c2981f01e3500db84004bdc1a3a0e6270068e0070484ebd033e0e90b20a5844d8f0a48428e10700be1d3951c03725ca010b30b40b0078c03883802c81cac0c032a548106a07106d3760ed0a3d428b77726eb07f80006db01b720a4b9d996b42955b4390197a0e7064b8192d06ca9ec21f294a81fea9529041fbb077c16bc02428fb06a06da41b6f58ea42b02dc2e028bb283f029b8079f04a81e293380a5a040c3b466e66b906c8c1f3e07ee8390182f7b57630a20e1678b8ca52a041a32077b805080fa0a6d81e7a00ca9700460a3e019c283d0a70f40a4e0cd54e801d4c4410a9902e42dc2a2276707d0bd125f2a5681975c61b056902cc00828f406306da028b43c30f50a6c41e750a0e428ce882944a4cc439038c1e385695a756a5b606c81f5f500e0f300dca970428370a153c0ee32f2e94fb073b81d625330a0a41afe67e0a8b428ae0a8ddc802b16d04d54d14e81c340a8fc2c81fb100dca65041fba124071f41c770709c1c2d0a2f428a372f0778616e4868135cd0361442010db54080617724e81fec9319044973c61b065d728ac1078d82d800ec9758041afe (cond (Nat.blt j 39) 0x10a2bc3d41a770c032a1541140504c121241770e00a28c4941c7a0a3d90f850e706312812a06ab41ef300ca973045dd26ed0e30a2b03c84cc1ea706da41a6262507ba2e1718ac137153b01112d3c4845d02f428a0122071dc28f343b083901804941aaa2eb1340a6c828aa0f0069c85d506eb0e113107a9443fc37053a01012c384801ebb06cf83b83b0a16924c2031330a8721805c843d01ab7069c0012e07a884a85b03d81bae1e7303fb29798ac11605f0c95e62b041efd16f079b0707b8cfb41ee106db0372552010a0a01b37069b02e2a171cac1064a01ba65a80091251c1eb40e50dca8480440e60dca548041b3507be028760f80f716a071b428e94311049c1e7b1650ef06e9c7803981e52bc1e6707afa9725ca81003d43d92a41ce70ff06ce4012f12e0e20b807abc0127077e41eae12f0a1f03880084d44881e765e51240a1c43a0ae05a83cd5d000a1c0384607bd8032a54c10a1fc38459440f10f01642b66ab163060c6a5718ec10ae4660ab06e8d6f82d81a795e20f538298282c0f32f8d8ec97a041b36303ddaac00a1f02f82f44a83815bc1a7773b4640e9002f002a5d541083fc2f81ea6069d4013c0ea0c4bc38a55398ac10f66b307a9000e813a0a19c4b0207aec193806ea01b2c0f207afc1be006ab87c01b2e0f02fd0a20029700f00f1098981bbf07a8800a5bc29b4 0x10030850fd00306fa4010c0788800ce0e200316a00377f003201df60031c1df30030a2f400c4e400c1ee7003640084f80084a40085e400819c01c29b7))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
