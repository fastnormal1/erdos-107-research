import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,true)],[(888,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10039403ae59410038c03ae58c100385900cb9650400bf5c032e58c1002f402ea59c1002ec02ea588100300ba8670400c2dc02e6184100000003c1069009876504012700db95604012500db95404012300db95204010032e554100000023c100cb953040240326154100700a98510401c02e5d541003d402a1d441003cd400987550400f1480261d4c1001ec02e595c1001e402e59541001dc02e594c1001d402e59141001cc02e590c100300a9831040704009873504068000007c1009873304006a00b963704006800b96350404c021d4c4100600765360401001d94d010000000bc1007653204028021d0d8100800874340406402e5894101700b962304000000ef04021cc9c10028801cc85010028001cc8401001f8018c8401001f0014c8501001e8014c8481001e0014c8401001d8010c8501001d0010c84010000001bc100b9603040071009320404006f007320404006d007320204006b007320004006f009310404006d008310404006b0073102040069007310004006700631000400650053102040063005310004006100431020407c010c400101c00a21030406802484041018006210504058018840c1014006210104048014841410100052103040380108414100c004210304028010840410082400c840c10061c00c8404100000037c100000cf04000000bf0400002bc1 (cond (Nat.blt j 2) 0x402750db98480402730db97480400f70dc954804026f0db95480400f10dcb53804026b0db95380400ef0dc94380402670db94380401b207654380402630db98280402610db97280400e50dc952804023d0db95280400e10dc94280402390db94280401a407654280402350db98180400b90dc95180402310db951804022f0db941804017a0765418040178076521804022407432180402270db980804017207654080402230db93080402210db920804016c07652080401fa0ba32080401f80a932080401f60a832080401f40d732080401f20a732080401f009632080401ee07632080401ec08532080401ea07532080401e806532080401e6074320804013407651080401e80a931080401e60d731080401e40b731080401e20a731080401e009631080401be08631080401bc07631080401ba08531080401b807531080401b606531080401b40a431080401b209431080401b008431080401ae07431080401ac0543108040000005f0403fb714100600fedb50401803f72d0100000027c100edba70400a017d00dcb9304007e17b00dcb9104017900dba9504017700dba9004007800cba9104017300db98404017100db98204018036a610100400ca982040000003f0402ea6101005a0036e5d010029803661c410029002a61c4100d00ecb650402c03b2d8c100b00fc9650402403b25941 0x100cd0ab32e58c24100e98b9e61d4c24100b9661d0c241007fbb7288241007f3b718824100a8b2e548241007e3b7284241009fbb2e44241007d3b71842410098bb2d8424100c809e32e584241007d7b6d44241009d32e544241009cb2e50424100dbffb08424100db479bb708424100dac7afb6c8424100da7fa88424100d9ff288424100d977288424100d8f2e88424100d87b248424100cfc9832e48424100cf72e08424100cec9e661c8424100ce7f988424100cdff188424100cd7b188424100ccf7188424100cc47eb2d88424100cbfe988424100cb7a988424100caf2988424100ca47d32588424100c9cac2e588424100c97f148424100c8fb148424100c872d48424100bff2948424100bf6e948424100bef2548424100be6e548424100bdea548424100bd48826148424100bcfd948424100bc79948424100bbf1948424100bb69948424100baff108424100ba7b108424100b9f2d08424100b972908424100b8f2508424100b86a508424100afe6108424100af7d908424100aef9908424100ae71908424100ade9908424100ad71508424100acd95084241004cc372ea20100ab43f6e6201005883faa6201005803f6a6201004f83b6a6201004f03b2a6201004e8372a6201004e03aea6201004d836ea620100484372e9e01003fc372e1e01003f4372e9601003ec372e1201)) (cond (Nat.blt j 4) 0x13f7c9875490404603b8cb96549040335fedba390403f03b4ecb97390403eecba9739040425cba873904010ca8024cc0037261810081fc00723300626400527100427e00333100233200fe4f84e932e61ce4100c87b6e98e41010a0e83b2e58e4100dcceef261d8e4100ea0df32e5d4e41011db2e1d4e41011d2ea1d4e41011c8ecf261d4e4100ff0dd32e594e4100dcbb2e50e4100eb7261d0e41011a8eae61d50e4100b93fb728a4100ba7fb6d8a4100b9fb6e98a4100cc3fb258a4100fb3fae58a4100fa8d8bf2e58a4100fa0d83b2e58a4100cfbb2e54a4100f90cf32e594a4100f88ceb2e590a4100ce32e550a4100d8326150a41010c0dc661d50a4100aabb728ca4100abfb6e8ca4100cbbb2e4ca4100ed0cb32e58ca4101098d9e61d4ca4100a83b729864100a97b6e9864100eb3fae5864100ea8c8bb2e5864100ea0c832e594641009dbb7290641009d3b728c64100bebb2e4c64100db4cd7261cc64100afbb2d8c64100df0bd32e58c64100bcb2e54c64100fb0cb661d4c64100adb2d94c64100bb32e50c64100c9e61d0c64100ac32d90c641008fbfb7282410098ffb6d8241008ebb7298241008ffb6e9824100aa3fb25824100d93fae5824100d88aebf2e5824100d80ae3b2e58241008d7b6e9424100cf0ad32e59424100ce8acb2e59024100ac32e55024100c8cbaf261cc241 (cond (Nat.blt j 5) 0x1529873961b0404f4853961b04013f843961b04053b523873951b04013b843951b0405374ff873941b0404ea853941b0405ba4fb875921b0404e6854921b04052f4f7873921b0404e2853921b04012d843921b0404f1879651a0404a6869641a0404ed879541a0404eb879621a0404e9879521a0404e4839521a0404e5879421a04057e4e3879321a04057c0fb849321a04057a749321a040578549321a040576539321a040574546321a040572435321a040577621ca0b040570bac320a04056e0ee98c320a040571521a60b04056f421a60b04056d621a50b0404e14a9873960b040569721960b040567521960b040565421960b040563219650a04047f879430a04053f219620a04047b879420a040536479879320a040534519320a040475879510a040473879410a040534471879310a040532749310a040530419310a04047852d217650a04052b421650b040529521640b040527521620b040525521610b040523421610b040522546310a040520416310a040376fedca6904037bfedba690404a23fafecb969040377fedba59040375fedb659040373edba6590403bcfec9659040478feb96590404763eefcb96590404743ececb9659040369fedb649040360edca649040365edba6490403aefec964904046afeb96490404683e0fcb96490404663beecb96490403bcecb95490404b6 0x15fcb95c94b040637987c64b0405f8b95c64b04067e5f6b96c54b0405f4b9c654a0406ee62f875964b0405e562d876954b04062b879654a0406e9a7db93a0406e763f87db93a0406e5a4db93a0406e374db93a04063987d953a04066a5e2b96ca3b0405fc5e0b97c53b040633b87c53b0406315f9987c53b04062f5f7987c43b0405ad876ba3b0406b2875ba3b040629a87b53b040627a87b43b04062587ba63a04062387ba53a04062187a963a0405ff87a953a0405fd87a543a0406a25e3875963b0405e1874963b0405bf874953b04067c5bd875943b0405f35bb879653a0405f15b9879643a0405ef5b7879543a040620b96ec2b0404eedc6ea2b040574cb9e62b04066f54db92a0405f8570b96ca2b04056eb95ca2b04056cb94ca2b04056ab93ca2b040568b95c62b040566b94c62b040564b93c62b0405ea562b96c52b040560b94c52b04053eb93c52b0405e453cb96c42b04053ab95c42b040538b93c42b0405ab873b92b040630571875962b04053c854962b0405a556d873962b040538853962b0401a3843962b040567874952b04057d565873952b04017d843952b040579561873942b04053f879652a04053d879642a04053b879542a0404fcb93c61b0404fab93c51b0404f8b97c21b040533987c21b0404f4b94c21b0404f2b93c21b0405e887a321a0405e665a321a040561))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x16750e143f169f6d968106a007a9fec6a046b3b194c641003ea58e010fa9538072ea59641cba9529048889e14d006a1edbfcab040376dbfecaa04037bedfb98a0406b0edfa98a040377daeb98a04036bdcafe6b04036cdbafe6b04077c6f4cb9fe6b040671edbfc6b040778eb9fc6b0406e372b987fc6b040664edcfa6b040669edbfa6b0406b2ec9fa6b04076eeb9fa6b04076c6e4cb9fa6b040338dbfec6a04063fdbaec6b0406b3b87ec6b0407646bccb9ea6b040639edbfc5b040760b96fc5b040635edbf65b04032adbaf65b0406b2cb9f65b0407ac6ed987f65b04062ddbaec5b04062bdb6ec5b040732b96ec5b040620dcae65b040625dbae65b0406a4cb9e65b04077ec87e65b04077c87ec95a04077ba8db95a040779a7db95a04077777687db95a04077487dc65a04077287db65a0406fc674b96cb5b0406fa672b96ca5b04067c670b97c65b04076ab87c65b0407686a9987c65b04066ab9ca65a040764a87b95b040762a87b65b04076087ba95a0406ea96ba95a04073c87ba65a04073a87a965a0405bbedbfc4b0402b0db6fc4b0406e0b96fc4b0405b5edbf64b040634cb9f64b04066f987f64b0405afdbaec4b0405addb6ec4b0406b4b96ec4b0405a9dbae64b040628cb9e64b0405a785dcb4a04072187db94a0406aa622b96cb4b040620b95cb4b0406a65feb96ca4b040 (cond (Nat.blt j 8) 0x10754108051cc0cb85439041b6e17252c1b85ec4b05cc41abb250c6415f20a96438048ed285c8d4d908681002a1502010a8543804ed550d886c14e2728232005de1ea48681cba962906ea718ac132457c01de90ac58c1bcdd5a6c36e1c60162eba9c65b05756f56d06e7fe00c962705fb8db88a08a818796be7205362a02e60db85380436e10e01b85c62b06e1324ac14436ea1e0116b87a952a061ea55281cba9609072ea5924100b95250550e586c133b2271b177b0db5438061e9486813ad5318ac1ba5c62b06ea7192c107542180436e94e0153a942a04cd403f476300c9653044ac36e1d2011aa0db8728049d6ea3196c10a8521804dad38c7e7b190c641b85c64b06ea3192c10a85428042a1086015bc003f69d601394b8d7bd1a223e67600fa4f9c3fb2ea010fecb88043fae62016e70feda78043fae82010feba78043faea2012f03b6503fb26201243dee9f196c10db870804c9c352300b932505ec45d88c99a802a72a367f30029d448100a753605fe80294c54101c99bf8032595c100ec6550471bd4fb194ca417f56a200c5320072e9d4e4100c95270429d442014f427801d910d4fe4f859ad89d99d3854c49bc4673ba7c53b0404a543b3bd3b51770e77ea7e267167b66367700c5325042a1c42010a8720804443c0b443e2460c2a594e013f30a562152b00ee10d99b0029d4d01 0x41e01901f419400fa00eca97076bfb26814e64be4a21f013c7ea7a47a07686ba5680609c36a58e011370b72bd2bfcba6539044cbb594c6410064327051dafec6a06ea7b1ac167c00da65604369952010feba58043b82dd28f2e950a410da87480436950e014e0c65432905c8c04aa4a30e30e40e500fdba50403f6e9c16a06aa0e074d0e83b827000c53270422ad4ef1a16fd627012b1db94d89c0ed80310c9c14b377146f67d1210fc53b0fec6480459b6a7b1ac10fda7480436d952012794c3f6a1e01776a8db65a071950c64106c4ec0a66686380a96428047d407e9060ed1e83947061a0025d4c415754a527f2794abeda95390418bb0bc0a74f20a9510804fa48bce840255050154032551416407e34740bf00ec95505ee99dc183d76173d0f1ec95319054909e9aa95913e12f11803d0390fa9cb9ba9af89b036e9c6010fba748042a1c86015a15f106d00a871205d2a58e8100c542504ac1d907f2ea3152c136332d2f15bb0663e52028807b946a66e0a50fecb78043fb2d6010a40761a217e0fec658045fc9bc2a5e882ade0760feb87804ee07f9c32e0db75180570630760c18655b54f726526773373d3333357c180186e1318ac10710118dec8ced72ad44a32d74cc5cc49a498c0250c5c153c4f406285cab2ea18e410a8610804400c964506dd7252c133210f90023b2504241736)) (cond (Nat.blt j 10) 0x484ad7299281653a21b0594e906c166feca410906d53a8ac1b75ca4b04ae04e8ed9bf804ed00dca65056b12dc641090654e986c12ba764014b4187a52b1660e30e4167168061d803aa59c1073061c41a44e0980988384cc8186516e12113a139060d06c11f0b88187d7003b250c1641821783d02ea50e0176446c32e7f60db753807a994c641b7ca65a0524753e97e72cfec5eca942907b2a59241ca9e64b05080ea1bb00721b7ca95a06df2a4e814bd1ada95e64b064e990681fe641090400095413079950424100e954404c91300ea95707a950c2416f6b7ca54a047cc00b9eca941904e94196e6f362b43b00dca2504cb00062c8025d0c412f20af56a0b43fa00183e0b12a3097b4bc419365690b53f900183d0b02a272873600c96470418607e50db743807aa50c641b7ca94a07b2a58641eca962907b2a582413bf4276370f10ee089d43ac18650ec00bc82ea55201e654319072a7996c10018314e2060a43f43f84b44b8a061dd6d15a14b13d12c07d9df9ce9ec9de9cb97d19a19901c44dc1dcc98aa89c84982e43c83c4da10b0ee8b990f18c9ee9df0f80e90ca02f5bf81fe50f14ac1943a52b043dee32a5281ba8c94b06a4f14ac11018300dba93807b2a59641161013b018a67a456c7e413c0b82b40018284b912406080b844dc18fa7a74e52bf2b90fd0e853342b4272713e3 (cond (Nat.blt j 11) 0x418725764ae6263681ec55f884143cb8e65b05ed405744df800259500100e654505f897c128819f96b662e464061b92a9888d90cf931b43fe2745643b25b03aa061e029519bb2e1c6412ef00ba613041f4ba86176bf2e281da8e65b0449dd2a14e81175061f46a405aa3a4061c94f8eb18f1de0b9061270189d0f418675a9ecba73907b2ea5a4100ba87004de8019ecd7951ddbcd59cccc81a95a537f061b54e4e9d8dd88d0e418637a97a5773a54b62b04af83d0e8018761a2a7b543a043d32d7992c1dafcb5a0405343a25a0060a80194c9c15e127b47372d015f818285603a20e76667624b82f67e2015e55e018e65770fed988046cc18e100ed967046c44b84b43b81addb403fb290100feca60403b2a4c1062a1dc86d02c4680aa0aa8de818ad1b61691a21a112d4bc6bc3f632a0db721806df2a4a8100a93210578ccccdbcdc4183d0690619c29029901d7dc1806067a81d5082010c1a97b250e986c17a97a707a019724a65431905aa519483a3170063a4000a9413057c5a066c04ba506882c1941a60b05ebde8599d8adcae50e886c10621706a2a65430906d5328ac100ea325045a002550c01d95ea3b0418bd014f95801852c9d80026104417b34af4234250db841804182013806000eb855047433369a65410905505842c10635fb2984241238543a61b06e32952810002e55041 0x1539642a05cfc7e07edee54c7ae7d92c1060e803020018f65ee00fecb40403fb2d81064bdae99c18c97c96d1698ad81d5427e5264a6062c8fb0e80fd07d81a29062c19f018ba0628bfad94e4143f24994a0db8548053881c5e73e762736065a818227fe2f47f200dc95605832b0677f37ef7bd06c3291418e11ed1b90dc5438044fcbc315398ac116adafec5a0405be3e754913b1662e92805bd5e406e6b266862a5ea5ac57e2ae4fe47e062a8f90de0fb01a21062a19d018b2061e88f92806f81b47b90e0c0d87108052ec1a8c73773b0658418297fb7f72ed2755214bf994c64172e0db52180553f3cb5e62b05fa018627f6322068aed4f98ac175b9dfa5f95ecea1ee46c10611078818b63e0383721d20113313e2e1dafec8a0401ab1322e3dafeb5a044f405733e1063e96fcee418a72372e52968caed7b4dacf9418ad0f6016e17f9680db01847890b18f16f8ee018a64741b25723e0670061a0f8849ca892c1f2dcb1cc019367ec00e642505c8c53b9062bc6ec69c6f0affb2d50a4154ba62a04032e15412647bc7b849ef9ea172f412b1376805b327d5f94ab72b5b93b3061a5a7eb953a62b058d91b0187622c2bc062815b0ee99a8187866206694784a2f441ee1e9a9d2d8ec12f11321272c006091689f80db0cc98f18a14992d021d04201016b98c96d0eb8187c46a1a8468)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x59b41fcde43fb61e01157e01b01a01bc6068f41d89991d908029d50e013752a92f7daecb8a04c809fbf190c641019a17d01a01901ac02150c01068e01c498418fd064d419f2062a4dcc187f067e819fc06634e9cebc183b109a08ec9a568d2ecfec1dc361c8601270060c96989be1ea50a810019f946c061f018681c63f8074109b8e854a62b06152e8ac1061a9a81e90ea04bc0577060bdc9e16e9928101aacf9c8b1ffc0241862067cc18a4063061d9330e814e508681061949c4182906d7316215b906b06536e1710ac13b27f8018edb5de688d41929067c118c18735e70da8718046c0191000ba872048dc18610658c9b6e17292c1cb854290419aa85ba94a047060d110dfd888c9832a590a413e9018d1722e063a819e9061e99061b002a508c15317ff0637275f75af0616ea1710ac185ba42a05fb4e9c06304c8a818e6feca94907fb290a41b8ca95a0654e90ac10019ba1a106780026194410da865804917faea1a411803b2e9810eca87804042b007543405af8ee019bd003063c463436a14e01180068a419b6060d402595081543962b047c1dec0062d018ec4ec476764067cc0066c81863009652205092a16d92c1a85cb4b05ae1091bb99996f95d879c87b80d8521806a16d0ac10019751fc062b418e5060bc021d50410d854380763b2d681d8eb95a05af58d56dcaa54e588681 (cond (Nat.blt j 14) 0x43d85bd6f843223ee47e778578a7d953a05fe7657b0ac101b84390aec19af067d59b41e0987b6a58a4100fec630403fb19415b60fd060b04e4ae8bc0000a8434041a79065902ea10e01067cc19b16a90800ec063e02e81a3c064c00150c441069c1cfdc8d9b41975064c5fac183d57957ba93b52b04197c0da843804197514ecffb14c641fec5109051fd5876bb2628146e2f201ad4bc0cffadbf16c12f0060c91b13e80062858ad1854dc0076421804361086016fad8eb64a052dddac032f2a45a6061880341ae60e95ab067a0365c4201065a82f0e0d8740804ed7eb93a053a939027be53c5365fc062e0006aa40194c94173c069c0806598035d8d013003b2894100ec625075fb29a81d7ec65a072994c641060d8f995e8d98c8c18a4001a7b56b4ef7e5019f81a33068c418b6062c8ea81fd006b8c1978065d9ad89916a1be11f9280196c064d00361d0812ac0fed7480481f23bc3e4061c04d7eb95a04035d4d01064e819265664ea7e001d8dbedaecce4cbd6cd4cc2a1fbdf9c1ab6064e43a02dceed4bffaea5a41ba3c62b075fae8e81019d47065b41a2a062a41d81aba065bdab48ed5fdbbd1dca911d41e0196357b0659d1f429d884432bfeb932907f194c6414313ab10a00df870a02fea4d853a043fb6920100dec40629c2841bc1ac193d5772036332fb00feda204ab0a98de00 0x4ee4372a1e01ca8f65b04073206a856c01b6306dbc5c0d811a01962009652605d0e58ac106c8d3a16c0cac1a285b46ac060914e8019484c1065d418e746b062a418e10638c1a390ba952804197200ec6540418af360061f52ed6d54e418ff543a62b058aa1ee9528156b064cc1967b84c52b0650e98ac1943c62b041ec9a899863ae3ac0630bdd8ec94a040726460062d836e14a01065ac19693242b33672612e94a810c2e5ab0ea01924ca9f65b04027fb190a41fec6209052b96a14b018f2543c62b041cb63b152810018a363100ca95507fb298241063e40d8ec65a04efe56e992810b95a000d85440418e906a0018ea06bf1eb01ae006781ea018fa2f423d4f057a2f706b6342f501bd41afb7ab06afc19bf7a706da049da84a1c1aaa7e74294277f966d061ec187957500872140419ae4f632387ba52a043a87b52b049a0df82a4fb92e9d0050dba8480418fc3e84b86c06ef06bd5e941ab9066e5e841af34f75e106a7a700652110418a4061b15a019a84f02fd426063e829402ea108126342d003f9644de01976068d41ae5415c018a2061f909997b41d8a819300019ff0fd10183133006b8158419794a532926beda960904afec651904187b627423064b561000fa5b432e066b05009521104187d061e599c1937421ec9f65b0533244a0a7dc65a055bdfbc06e55b0066a0ca819b2)) (cond (Nat.blt j 16) 0x1064b41e4df819a33b806194617d3c92c183f343b694e01320a5db64a04dae5a950281cb8540904006cf01a70069b87a2a12e4ec10eda748042a004b506de41925207edfcb8a07b7f2ea81060d43b614e010eda87804bd6176d9281360001b73063fc0214c94106dd018241230a4405b45e85d0076d06dcc182306cdc1a377ff063f41a402ea15c1065d83065c0da802ea55c1565066c4db1aa4076a06db8337a56200a53250418ef67d47d060bd5c52bc390192101da01a7206aec1b6e7fe06cc81a327fa063e01901bbd2c18f4063c818f6009521304025485c16a406bec197a47200a96570529da9c0259448100a96030579cdc8196b0065101041d418286be564b8ca65a044d4186f060d41a39062ec9eff2a582413645e62cf98f9048418280f516cd8ec95a04073e069a01ab106d91fd01b28068a1fc01bb30669018701418f45e2060c1cb11c819aa063902b81b0633536d065998f158252e94a81068d419f7065e57fc9f8ce09fda2a3fca9659042bcf88f81bc03c56d8eb94a049ed0dc18bd001aa973a06990d066801b607f006c901a247ec3685be063c818ee47643c0c036e1c813680d4ec19b3011c0198dd1c01cdc1aa636546d0659c7201b2a4ef5b73325bb6b3060ad6f49065f418ef473062c4029909416b4063a11c01a6024197a06399200ba85004440b8cddd94940ea6bd (cond (Nat.blt j 17) 0x419e76036a08601061d83066d8f80ca56f97a8ee84f41978001bb206add5e4d98006f901d1db9506d881964416c90dc206e7784b4664065c8007376d501b630678c1be5061d41ba906aa41871ba8c52b04fbc193e065d003f25541661edafc9b050f8ca000684630b24a9064ec07ba3b584db52a043b610e01065460375b9fc65a0419250038036150a011280669c0062edaf98b04f906c807b306f841be906ee018680709418b6630069810b01bb606cd0193600b5325041b7b069ec1863a7d963a055aa9f6d4e815f75f1663064c4192f0639d1ec037189412390ead96ec5b0419636310019b006ec8186206dd81a76060f81c2106d8419fe067c92e071b1009531104395bdc19356e90be00651030418f0061e01928062e0fbd8819901bbd068e01be50d872080558c79c2d0c0c1aa148cf436e9d20101e9c1b3a4e706ff019f96f30e1063b4fb019ed06cf14a5946810b9064917f01a3456006eb0183c06dc01a38063e802d8c9411aa721061e56bc9066f41ba91b55396e3061c41bb1064bc1b2c4b1064d428581a5185ba8c95b04032ea1410da852804dc8ed83bced41ae900186d061bc1b283bc061a4f0ee1361a00631a71ad01e801f0ef90061892a0dc17d113aa0ed852804196b30ecc077e06cc52f81b626fa061c96a002d90d4106cc96941869061ac1ba94a906e851064955 0x1b9ec65a045d89c94cc39d8ac1bee57b0ac167066a065a019a200ca213054e9886812fd061b95d80060bc985eec1a336370699c1a631b2230739062a58bd8c41afd43e571567953a31b072a550e41954a61b0403b2e081068ac18ab00feb840418b45700fe87480655328ec1fa65319054b539400609819fa06cd01b300dba8580508c1bb256dfcba9690583f84254265daf99e98b96e01ab4624070fc1ae4070dcdcc1af22271ab3fe3919cff188018b872c233530079065e01f09890a8d42e854b62b0472351a61b8feca96905188dcc197266442a0dba5480695318ac1d8eca5a075fb2968122a1a31fe5be06bd807fd5fd06bacfd57e418b152906dec21fd06bd57fd0b0b5350aa0019704210c196a3f14233efedfcb5a0419612d8bc0edfc65a052b4920006791ce10846d00067ac1b213f553f297dc1ae506a9cfe5884d996acfad7fc6951d6ea7f1ac1367437217c818aa225068a94885e4196a1f74aaedfba8a04031951410ed87480419bf5f53fd06bad536d8a811f20ed5438057bfb7ee968127301fbdfb019e306be4fb54df2ea58e415ee06af17d91b05f01a7e2760669018a6cba961905a9c1c287e100dba80051bf2ea55241160009852105b997d88a01c23293e80210c0c1438521a051f01c2f06b803fb6a2015e93672390da974805d2548681001e01be806fa9dcbfb6a1241))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4006a801bef6a452006098186c06c88266c301b6a064d00061ec1b774aa06a8d8cc8fc654390595328ec1ca9fc6b07fb28ca41069d4006f8c1876063a01a7a06fa59f8032d94c1293e5ffc54a4069f58b424c1cba06db50ed9dddfc18ef00187406db9a809c018e206d889dc1bf206ab11b91e4b84b80cc418ae066c81a7400a621307f2a58a412a1001a757ff12506ba418617fb4f506f916cd9858fd9a56dc1b3f06ceff294c64106a33d064885d403ea594153152b529066b41a6f4f957f3f16a5064bc3b61c60107c76677c76867054dc62a05aac1b6526d32207d07300186c062f81a7027e7f83c1c7400543210418e706ce49b9194c070f988c9677062e41be906a8d5dc7b91c088045adca954290654e886c1069a419ab066a48a0c989d49d80069c108cad6e3b1968132b46eb54ec2b0419b6065f09d654f086c106296e3b25681001863101c36071ac98cbe50d3d950c64157e534066f03d84dc4e10e5cf1a8256e98a81066c549c00618018fc0074313051b87840060f81a60069881bb16660728c1b3806cd9091000ba952044071f81b2b06be58f418b700a963305d9818605f40ba6548051a9bcd8ac18b100183b060e8183c26c2e5570069a818ee63e4692ac73e1d1dc6c003fae9415f55fb56767bd9ec65a0419a8668749621a04197300a962304c8ffae98a4157b015a81a64 (cond (Nat.blt j 20) 0x17ef11bbe1f69928106f8990e946c1001cb933a438741a041d2c0018e2063981aba0fb6ee0e1070e41aea7de06cc81cf006ab029c29036a10a01072e1bc4b841caf06decba01b774bf41bbd0d01ab106ab418670064213041ab20f167200f65450419f100a6545041afa5ee00ba95605dec5d41cbf27c1c5276565061af2a3d92c187ba64a041ae717f0619c1abf1acca9f64b045fc9e9ff80ed8f65b0432ee140062ec1aa563707394adcaf92d4b8cb9caac9ec01e217c068aa54f18ac10019a0ec9f64b05fdc1aff0018b6381ce006ae81b220742b22b94b006db08c41ba4074b41d2f070a419aa00a9643049dc1831061d594e90ac15fa17c4ab06af1eb85d0187206ad3f2a592413b1537539268061d4362962d2656e90a812e00fe03fb104241fec4209049d2a5710ac12b60ba9538045be54f106c101887617b12c127a2b2012cc18e163d06e8ca9418f506ddd1d80062a418a806ab01bfb6b0063e9334cccae8456e205c11fd2e12dc1ab023d72c660068f9e88206dd819246a82a57b4064881ced7b246e0018a706fd995328ac1fec6539055ac193b00653130594f086c12a6064d419bb066e51f5a94ec87889b41b7b06a8c1bff06100ca9670529dab8ab8bb818f02b0067f01aba6b02b10179c322210032a594106a800073801b6d06ced9bdcdc18f50194f286c136a0668c1ce6 0x10160ea073f01b3d072adcd72d50c641a87b54b04036a1c01066b01be2068e1f981d613646bc074b83067e0187e2e1276278065c01b7e06aa8ce0aed5908c8b34e012074b5cc40150c94106cd81b380e5073ddaf12a53d438c1af6075cc1aa2069e17e01a3277e7be074fcd88182211d89d91ff81b601fd081a4cd95888fc8c07f872770018ff0648d006cdc1ca506a9c1a7710ce8036e144116d145a48b95800063f4e074a5cb43881cf46b94f2069fddec1a754a663b0098541041a70069b840719c1c6516bedfc98a06a12d8ac153c26826b002f81cf06b513d4ee225069b402418fe32e072cc19ee06598187606e801b74fec5209041a7f227069ed7dea12d4ac153726b2690019eb062b418737f726c73f1f306cd50e401418f800dba850400c1c2e002071a80063d01ae83c1ca906798197a064f81926063890ed8e0186c06ec01b6c073801be406d801af8201a261a806e9819a806299ed018a25ec067901d2f326069d86062a0981ce1a91bf918c186e14abcaa4cc9fc9fb1ce8182c06cc21ee98a815226f706faded650f146c14ed1ec84ba62a04990006b90b43706bd0193a06da0690187e322064881be05e823b6b606c801c2b062f81b3cfec5429059fdbe41a7106bc4197506eafae94424163200a965104187f06fe41ae90728819a1072e41bb700db87005aa1b89cd3b698c641)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x15a5baec98a04ad1dd403fae901365069f03faa1e01121a8ec95a04006c0c6e19b56a429d4860106aa1ed01d37001b881dda41d69066bee550c6416e66ea00b954505bb42dccec1db8076d81b2b06bf41b2106fd41a7300643250402d0c941653b42b05ef8182076673006fa81d77073dd6d9bd96c96dc183c063e1ad1ea8db82b80073c01929068c41bb90019c3ec1d2d075881b6e7666f0072f1706199350615bc81cf1068b019e00669018b206fd81bbe06ec93b01a6c068f81abe1a92aa7fa7b61aa06ee8ab01d7506ff829d086011ab066956bc1a69763060e590ed46c17a0a7db64a041ab9631001cf7063083dc1d2906da81cb87623d01461d2ed49c1da50768c1ab406991eb1fc01be4075c56c1bc16b09c81836068e1de00073d81883d81d2806da41cb776138f10518ce01d3d4900dbb514ba5260f406c9cba83a01ab306aa58ad8a5895ebc6885f8796a36d528156b17b281ab85e8060b81aa2772001cf4060064cc3d01d2606d9c1cb573f30d38025d0d0100975410401d50d81333074e0d6e60739c1a22066d8197a063a018a806fb01bb406ea0bac1a62068d01ab42a07f07f27ae2a2075ad4ac1d63065f0db9ce819ee201c2f0638018e600db6440436d0860100b84270441bda8db64a0558c5c85d6136d8a81173069fd7dc182306aaddbc05c6e16d86a0ca49d01a72167 0x16ec087a48b1a916b95b16c08a48adbf1306ce800699dbb418bb06f9400a76b835fc01dad5f106ec8de8dd81c683a937d070c01cf857f6a6604ec1d6d0610607327a23ac2fd5b832f06498b14e9873a706ac2d53086c100c6213042150420157e0c3bdff460019760a31cea01922516d0be5ad097ec076a57b4dd8dc8de55c01c6406eb9d71df9fa83b81def09e81ff01a3406d88df16a8dd4cb40065dc2896c819376ef3cb8839903740ea4520019740a1065d8bdd6c5a80ca4e981bac3743700718873a306ba0ddd5b88a41c2a1350759db69cb1df0e8040ec077b433a4064d9bb82ec39594f106c1001b3e06ce85fc2ec2e4007e073bd5d9abcfd04b0edc0065c01f419722f35ad3a26ae0df981da1076b57981da35e706ea0dc0db01c3e37f06b90dcd5a88941cee5755d67781310758dcf018206fcfec4319041aa56e97f506cec39df8cfc84a8ed4007b065c0db8da8dc41c3c6ac301d6306ad0183a076a579023a02f11d6adff9df01aa4001e01e819b107590db4da41d37070dc19ff070edaac1ba50748019a90d3c47f47ed5847a92e7f254c6411b1001d1ed4dacd9cdb81c391e049177357d53b0ddd419b76ef53806ca41b256b56b985db42a047e57c80065a41d600669419ad06b9cdb158c1d3306fed03ddc52e01a270a61fa0e11f83331f600196a0756a606e80de8bad69819a8) (cond (Nat.blt j 24) 0x1265069b9dd08acbe1ff018220c18ac060f82062d0be41af0061a0186e06fa8192e00bb01b6f06cacbd40068888b01c3006ce800e4074901c6b0728dbddea4032d9541069b8899ef81b3a068801c2e005066d41d7d075fc1c7f0699dedd7901ca106584db36a3b16c177c2ff002155e400c19ea004072a400c1caa002077d000bb0b9066c01db60750747b606c2c19fc06f73473873c1263aa06db01b7006de81c643b10720732018300713297a2076fdee02a41deb075a41aa2624064a818a87fa241b6806da8a7285ebeb6fc4b0455eb362639da9ec4b0763ad96813aa85a942a04ec800b40b6076c41c01bdec46067dc485cdc1b7506c7b307591cbc1b6706d77d73306dac182b076e81de65ff06a3a5070fcc901a7d0649418a37f506d8dbd5bdc03f25141953b42b06a56d0ac10da9538041a8ea1bbc7a98b48d48d14a5c5b7002c019a40b106b06a7ac074dc1d2206ef0e91b8802e994c15a837f071c4e995f48e163b206bdca071fc192f143edfdd0995cd3e9aac03699501232edafc6b076bb2d68106bb969c00a80ac0aa181bb737f37b071b523ae06bcc1d69071a41a313a2070d5af47d043af0659425b16a722f22d1fc5a1513ac7900065f81d39064e8196457885db62a048b18948a9bacd881b3700294197c0a90cdf0de0dfd5d9ae87c44f41d6f06306273406da01b641a96f0 0x40083281bb30030626fe0034818790034842a200245fa400d52b900306127d00451ae0010206ebc0101ca20045c19bf00373a002069c4008182e00c54d40f681abd08ac09ccef1af5cf4ecc01831543847be67f061981a606b887b621a041b71004659f00112677004064880141ce3004078e40181bc2a10420100537d0062c184014a56f004254003067dd89800c19a20040657f7004073c000c1cf200406a90010c003680141cb90053f10040728c00c1cba002076d400f761c0f5076e019f47ea067e019fc06fe81a64063d1e88843c5604002a58d41063b41cfd064f6a4ec86c1a93db2b041b210019e75819e6471076b81db0072c01a787e85f5368078841de4072a9981000a8744058ed5dc18e508bc588ddfc8d81827060b4e062dc18693405019e4206075b47072881dac076b81cae069d9f997ccd981dff398e818e42d4e81cb03f6065c01c3c062f81a2e7ec062d8be82a595201109b9590de99bdbeffb1952413706aa678dafeb8a04006785006780400a8532041d6800a9536041c7c076981da8072a01a707e05ed360072898e01caa3f04697786e8061c81a7206bd0bf0bf40066f8d066f41da50769c1ca7069bdefd7b0cfc1df81d8cc18bd073f02a5c4201076e95b82a1d020100a8742054c01c7e63407298fb1195b886)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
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
