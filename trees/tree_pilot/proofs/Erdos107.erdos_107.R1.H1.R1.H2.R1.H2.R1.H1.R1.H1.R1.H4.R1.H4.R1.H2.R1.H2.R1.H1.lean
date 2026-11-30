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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,true)],[(888,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1001f44f40372e4c1001ec4ec0372e441004e4036ea5c1004dc036ea541001d4032ea501001cc032ea441004c4036e6101004bc036e608100400fa984040000003f04036a6101004a0036e5d0100498036e5c8100190032e5d41001c002a61c4100c00fc9650402803b25941002f403ae5941002ec036e5841002e5800cb96504008a002d9500cb9630400b400ba9620400b200ba9600402c02a6184101900c97610405c2b002e5d84101500a97650401002a1d8c100000003c1480261d94100000023c100cb9550403002a5d54100a00a97510400ba00b87510400b800a87530400b600a875104008d002cc000007c1009875304007200b965704007000b965504006e00b965304074029d950101b00976540406401d9510101400d8734040480361cc8101000a87340403802a1cc8100c00a873004018029d8c0100500a75300400c50021c0101d0021d4d410000003bc10087530040000002f0401d94d8100e00b96250403002e588c10019001cc850100188018c850100180014c850101e0043214040000006f0402e580c101b00932040407c024c410101d00831020406c014c4001019004310204058024840c1014007210104048018840c1010006210104038014840c100c004210304028010840410082400c840c10061c00c8404100000037c100000cf04000000bf0400002bc1 (cond (Nat.blt j 2) 0x40278f642109040276c642109040274a642109040272f542109040270c54210904026e654210904012e0dcba880402680fdb98804013d0fda98804013b0eda9880401390eca9880401370dca9880401350dba9880401200dcba780400fe0dcb8480402380db98480402360db97480402340db98380400f60dcb7380402300db97380401bd0fe87380401bb0ed87380401b90dc87380401b70db87380401b50fa87380401b30ea87380401b10da87380402200db95380401a80db85380401a60ba85380401ac0a765380401f80db94380401a807654380401f40db98280401f20db97280401f00db95280401ee0db942804017e07654280401ea0db97180401e80db951804017807654180401e40db921804017407652180401e00db95080401700d7650804016e0a7650804016c07654080401670d873080401650a8730804016607652080401af0da32080401ad0a932080401ab0d832080401a90a832080401a7084320804013a07651080401a90d931080401a70a931080401a50d831080401a30b831080401a10a83108040084d0017e12a0873108040084cc017b1230763108040084c8017812107531080401760a431080401740843108040000005f0403fb714100600fedb50401003b6e9c100000027c100edba5040240372e9010028c03f2e5410028403b2e541001fc03b2e4c1 0x7b254c641008d0ba32e54c641008cbea54c641008c32a54c641008bbf994c641008b3f194c641008abb194c641008a0a972d94c6410089be994c641008932994c64100888cdee594c641009f72d90c641009ef2d9486410088ffb72824100887fb7182410089bfb6d824100893b6e9824100ca4aa3f2e5824100c9ca9bb2e58241007dfb7294241007f3b6e9424100ab4a832e5d424100cf72e1d424100ceeea1d4241007d3b6d9424100be49e32e594241009db2e5d024100bd49d32e590241009cb2e550241008e72d950241008df2d94c241006ffb7288241006f7b7148241009a32e548241008bf2d948241009932e50824100b8c98b2e584241006cfb7144241008fb2e544241006bfb71042410088f2d90424100bebfb08424100be06a7b708424100bdbfac8424100bd37288424100bcb6e88424100bc08bb2e48424100bbaea48424100bb329c8424100babf988424100ba3f188424100b9bb188424100b907af2d88424100b8be988424100b83a988424100afb2988424100af079b2588424100ae89e6e588424100ae3f948424100adbf148424100ad3b148424100acb7148424100ac32d48424100abb2948424100ab3d948424100aab9948424100aa31948424100a9ad948424100a929948424100a8bf108424100a83b1084241009fb2d084241009f329084241009ea5d084241)) (cond (Nat.blt j 4) 0x404b927b2e1d641012dfb6a1d641012d72ea1d6410043fa0042aa0092ab0082b400837600dc9860401c99c0189d80149e4010ae000cde8008dec04a73f63e8cb98759040339fedc65904033efedb659040335edca65904033aedba6590403aafec965904043dfeb965904043b3bafcb96590404393b8ecb9659040329fedca4904032efedba4904032cfedb64904032aedba649040321fedc549040326edba5490403b73aacb97549040467cb87549040465ba875490402feedb65490404233a2cb965490402f3fedca290402f1fedc6290402f6fedb6290402f4edba629040364fec96290403f7feb96290403f5374fcb96290403f3372ecb962904036dcb876290402e1fedc5290402bfedca5290402e4edba529040368fcb9529040366ecb9529040371364cb97529040421cb875290403ffba875290403fd36cc9875290402afedc65290402b4edb6529040321ecb65290403b7336cb965290402a7edca429040332cb974290403b1330cb9642904032ecb954290402f5cb65429040327cb8761904027bedca519040333326cb97519040277edc651904027cedb65190402e9fcb651904037f2fecb9651904037d2fccb96419040260eda731904023ecba731904023c2f6cb9731904023dfeb631904023b2bbfcb63190402393712f0cb9631904023a268edb5319040238fe95319040236 (cond (Nat.blt j 5) 0x404f7b65c21b04052cb94c21b04052ab93c21b04046ea73c21b04046f4efb63c21b040470953c21b04046e653c21b040466a73b21b04046a953a21b040468653a21b04046073a951a04043e73a651a04043c73a641a04043a73a921a04043873a621a04043673a521a04043473a421a0404fa874961b0404e74f8876921b0405a74f6875921b0400fb839651a04042a739651a040428739641a0400f5839541a040424739541a0400f0849721a0400ef839721a0400ec849621a0400eb839621a0403fa739621a0403fe539621a0400e5839521a0403f4739521a0400e1839421a0403f0739421a0404fa437651a0403f2536421a0405254a4b96ca0b0404a2b95c60b040562521c60b040560721a60b04053e521a60b04053c621a50b0405374a6875960b0405380ac821960b040536721960b040534521960b040532421960b040530721950b04052e219650a04052c421760b04052a421750b0404b8417650a0404b6526217650a040524217540a040522421650b040520521640b0404fe521620b0404fc521610b0403abfedca690403b0fedba690404b5434fecb9690403acedba7690403a3fedca590403a8fedba5904064e9bfb6dd64100df7b729d641010d7fae5d641010cd09bf2e5d641010c5093b2e5d641010bff2a5d641010b7b2a5d641010af2ea5d641012effb61d641 0x101b8e5ae9528101bfd9ba1d6592c1019b21e59528101bf2936e4e8101bea136e4e8101a9e9361ce8100d9e93658e8100d9612a58e8100d8dd2a58e810099212594e8101bb61d7b0ac1008eee1f98ac1016936df94ac101aa58a2e5b28ac10189ae5728ac1015bd94f28ac10188ae5718ac101882e5318ac1008b21d318ac1017f2e4f18ac1008be60f18ac1014f69cf18ac1017dae5f14ac10088ee1f14ac1019cd7cae5b14ac1017c2e5314ac1017bae4f14ac10088660f14ac1014be9cf14ac1014b65cf14ac1014b96bed8f14ac1014b298f14ac1014b694f14ac101782e5f10ac1018fd6fae5b10ac1016f2e5710ac10168ed9710ac1016e2e7190a81019d47961d6e8ac1013e69cee4ac1007861d2d8ac1013d69ced8ac1013ce9ced4ac1019ac6ee1d6d0ac1006e61ee98a81013b5cee98a810189e5ae94a81013a5cee94a81006c61ed90a81013ae54e98ac10138dcea58a8101385cea54a81012fdce994a81012f5cea50a81018d56921d658ac10168a1d258ac1016821d254ac1018bd5fa1d650ac10068e0e594a81012c5ce594a81005fe0e590a81012b5ce590a81005ee0e550a81012a5ce550a81016d10dd94a81012b254f286c1014fae53186c1012a294f186c1016ed4eae5b146c1014e2e4f146c1011f2dcf146c1014d2e57106c1016cd4cae5b086c1014c2e57086c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x6e1fb1ac101df365fadac101daf61fadac101fb5db32e7a9ac101ddaa5f71ac101dd2a5f6dac101d8ea1f6dac101d861f729a8101db9d8ae5f29ac101cf4dbee1f29ac100dc76dbf96c101adbb6ff16c101eeee5bf16c101aafb73d96c101ac3b6fd96c101cd32e7d96c101ab36ebb16c101cf765fb16c101ceee5fb16c101eb6e5bb16c101fa4ce321fa56c1019ef72b996c101a836eb996c101c932e7996c100cbd9f36df996c101efccbee1f996c101ef61fb2968101eee1fb2568101ee61fb1968101edea1f716c101ed6a1f6d6c1019e1ece1f72d681019e29f725681019d9ebe1f72568101eba9f6e568101eb1eae1f6e568101ea61f6a568101e9e1f71968101e961f6d968101e8e1f65968101d8db8ae5b2d6c101bb5b82e5f296c101cfdafae5b296c101ba5af2e5f196c101de4ba6e1f196c101ddea1ee56c101dd6a1ed96c101dccb8e1eea568101dc4b861ee9968101cc65ae9968101db61ea596810189bb6ff12c1018936ebb12c10188b6df952c101d9a9f6e528101c95a92e5b2d2c101a8ae5f292c101c85a82e5b292c1019fae57292c1019f2e5f192c1019eae57192c1019e2e5f152c100a96e1f152c101bd59d2e5b152c1019cae7299281019c2e729528101cb49f61d6e92c101cac9ee1d6e52c101ca49e61d6d92c1009de1eea5281009d61ee99281009ce1ee95281 (cond (Nat.blt j 8) 0x16a96b14310603095b74ad0760693eb72323d43960031509410a962080436ea12012361b81b6062f87e1f91ad82a590a015e977a743961b04fa836dd0e0156dd314ac1010d45b539419c5e42a594a0156a5680619d9802a83f69ce0106406b010c90985a91f14eda9629076a7b1ac156400ec655047c5cdc75fd68031949c12b42be0a9730805abc90074302048a06987ec5430904eedb9fb1950241010a45854f47adda91cd2ad3c401d88401366437621a042a5c86016a80a9743806e5fb12c12364e46380874218041d5086011b6ec65429040432ea59641384dc18306ab7337257a42a348a010a0ff8d136572383fae62017650feda78043fae9e010feba88053d0fd802a1cd816f56a572d6ff007530005df460fec98805ead4ac327b240319494124056f38e8c7cc2a1c860100fcc3fb2e20112a4a20fecba8047dc7a4a2755fd1029d486010a9653804502a7fb1a81cba9629056e8ca0056fec65309069f6d96817c04a40ae6b85e801ccbb6ff2ac100fa76ffb2a8100fb7b7ee628101da7b7ea628100fa76bae628100ef6e3b25e8101cc2a372de8100186aa8db97a0403bbdbafe6b0400609de9b2e7f9ac101bfbb6ff1ac1001823eb9fc6b04076cec9fa6b0407ffeb9fa6b0403afdbfec6a0406f4dbaec6b04076e6f2db7ec6b0407a2d97ec6b0407a0b97ec6b04076f3a1 0x72d50c2410ae76b57500cd0fb002d9494167d0018624e2476feb651905cb4ee40062edce9ef9ec03b36bb2e2815254bf0f91e13e532d6750b400608000fecb405fe5fdd7c9498e1c03fae54132106299d9dcddbb56ad0956b47845b42d818b87351a5073dafec8a0404dfd17bd48d2f51c4bfdd8dc95084ca4f854f59ccb7657351a94235ab0d87218042cc68836f86ea20b906f83b81c1cc99b36bfae28126701480bf17b087624200b10629c699de8d7fbecba76907b2ea5a410dba73805cea5828101fb0372d5a34fb2f75e773d3fb0ac17b4696fd3b966b4b53215354736f16e32bd1b706972bdafcb8a0400d2cd19dbecbfc59d495a8c2a5486010044f74656f93b56674b12fd00ba95306a56d8ac11633b967f012b9189bd8be83e93d0ec99a0029949411b36e71b10bd2e563d72500e652504580047b0750a0502846a448d340d191942981c91b41e2ea7b1ac11003fb68817836a5ce0100bcceac1e18ec00fe1a46e01aa0a80618446be43400dca65051ed4e5484b8cddee329ce8177c003ec03b299411a043aeca9629042ea5ce0178bb18d01c4000a9653041991d1ae1ad8283b2a59641015905e8182b0608436a58e017bcdafec9a05fd15d01c96e92c01e41b0fb9c989810f1b1461c8f06f86f018e41fe7ea6bc217c1e8493f229e2c046946306f0fecb78041b418803f6e941)) (cond (Nat.blt j 10) 0x45cc99c89c8945c46dd8bd7ed78da8c6fd5e41835060a5fed2e5c9dfc5af5acc039509413e6326462460060faa36dce812737801d0c5c14724b4061a42a104201a84b53b04052e47f4a176d062881f938c1ac1f13fc9856dd5c436a0860163a149a036594e012e5581864d96ec2b04025949016bb0643e542f0018ba7680794be07723c0750644fa063addd99e97d16f15c12b9fc1f99c9002d50941a87b52b06a1ed52c107c297edeeb6fe5b05be9be03849e86062a8be10d10c819740da84180436a04201a84b63b06a2dc8681060e4b8118838838c3d92a9ce93500779daeb97a0763ae5e8137f1129c50f3060d8743f1804fd685db69fadac11770fed848061369ce81060c90edf0da7438069d2d4ac10ed4a173326d269379771013dc18a87360674ac06522a624494e9680186b508c8ac0182f7f6061770061f117be37237e00a832406a2dd0e812c9145b980d97218059065ad1ed99dc0074100059b32d5042417b5006feb65490487ad27b6e50b20e5479729a8b642a07adbd52c1001dc2fc6472feb6509040061f066e67642bea97b52b05afc1d3adbf16c1da9eb6b0404e7061e0187a760061b0032d954100cb6530550fed98807fb194a416e666600ec765044d42a90dd486810075200043b1d0e010d9720804365cc2010d97438041982a0032dd1c1a97b42b06a5ed52c16e6 (cond (Nat.blt j 11) 0x40066ec18b042e1c1bccf86a422ae199b8000a75440429d50e01543621b05df81b50900066d818ab429081a8ce490c016d06080ae98c9ec03b40066d018b74b5061fc62b94818257ff739610a045affb1842410664a737508d00b4342ec0a741080404b00dea8415381ce860019ae062c52bd38c18a3421061e4f0643312e936f246c65431905ea1953086c10a95438052f1cdaa5770ac100ab877fa00ec62505ce50428173043c0319504241541620b069fb19681fec62090400668418763f4062913a819f84fa4f20a8742804fc4c8ded4fed506582c10cc80fd829d506017ab2712e501ba94812b85f49c183a2d96ec4b05dfc0065ec1870061f9b918f98996e8025945c14b3060e4182f009521504d3e8093e9eb0fc0b9805701128d88c18650e00ad006421004d4ac009641504ac4d367683015b56d0182a065bd88018626be0bd0aa36437fb14824124a61894b015ac1973061d82ec2a1bc9088025841c10678dbf5bec19bf47d46b4693750600a761080403710941a76dc2b069db712c11370a87438047064fdad97e16b0183a06089b98ef0507642180429d086015fca7d964a0404ea77c009642404ad406e6a7d965a04025945010a7510804019440c1014e82a81dcbb4bacb9c8dccd4c9cfe58edbb5bae93654e8100dc62507657b0ac100ec525048dd1bf65bb16c17383b0001862 0x459002ea5d4163d32706484d94186967b67d0619e5ee95281a93c21b072950c2417ac062b803b109416b73391f065ba42a041828001925066a5bc4196c061941837141a2406888029cc8c14e043242c00a832705d8cca59fd8e438deadec44c5d4eb7f1da9eb2b0418bc1ac6a8183fc0060cc19681645a928700da732040369cd81160063a5cfcc959ed8d5bfc432d3ab064a8313c0fc12c00a8320051b005f06fd3a9064a03945804b439c3984a9e853d52ac013f5a4143b69ce0113c73f0e657300a872704369c860100f060a85066b4bf82e120f01200096504055bc38802a1c9410bd00872120405e76e00096306041a31068cc4d95ec48c19ee134063c418e32cc0ad3818fc0ddb51f41a617770096204042ec1a217a04e60a7066fdac19e01e549818ba0a176643c0179019ec0638418ef1341210096104041c50f9707f36e1018204660cdb118829d50a017f72bd33100c981b5fb8ff806b9067a018eb4e30659c036a5d01062c93f0d5fe36833c060e1cd19e1d900190400107b52124a061b4b0619c1e51cddac05bd5ba6b67fc12d0fa0b000feda4043fb692011b7060803fb6a2010fea7380429819e1062b002a60c410638c18b5062f418b107f063b81b81992ec1813d465f7361335060c5a959c5cf4e0064102041d13e9459082810096530041864739510a04183d06f469761)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x54c019af57272c3e25a2654a21b041929421543a21b0421d0c2013ed439510a04192400029884c1060e818282bc434200079feba969072ea5824127a4e15a33159d6a435d48601cba9529044060c4182f2342b30da953804da9db01a71d7eb95a045010c2e9718ac1365d7eba5a041a6d0fed7380405be061e92daea7192c10018665baba9c65b052bc0065b818aa73406788025cc8c1062acdd5d94032a5541063a1ab99e0ab8a814d94cbfb1946410608c1ab77fffec641904db1092a4f18ac142d0b31e23ab062ad5de12ea4e810dca7480694b186c12fc4be064e1d0e98ac147d00a5425047e018ae3bcb74c62b06df19528122a061c806345391a41717651b9a65c21b044a018207e4568129018c881a216f4818ab55bd5add9c4cfcae4187d060d5afc5c001d484011be2a42a0061e84f8da0943a7624f23ea7e2065a581713700ba7438045d65ee90a8100ca745065ed95281060f329950a41222018ac193800a7325045e859c18ff063c529d1e4a0628cd3332b1061d41827631061cc032a5d414287e80be2e22e013697ba52a0406277343e0064fc3f106f8177164feb6529050d49fc40fc7b700c4213053a12f138148367ad8e810785290649c5a4187d14936b061b5ae40067dc5b9fa818284fc4327303bc064ec025d88c116c1f300a973204187a00a9730040365cd011631eb (cond (Nat.blt j 14) 0x1478067dc7fc029d0c012230dca43805dd10b890b2075420804acbfb108241063a8fe82b406ba6b9067b4fd5ab4036ea001120069ec1aa92291f64419326f83e63e2360062f018b6311c819f1066e158086a4064919c0b0aa6e00dca73804532b1fd76f429132995024100a6543058f5bcc78c2bc0065c918018f02aa008244631065c50fc18a9065e69d314ac12a863c063b1390a00192b3bf23c2a527a4231fb1bf16c106593f150c6410019e23e600653250519c19ad5356652fd07ffec650907fb19524174a652a058a01968436065c0a818d018e44bcec6f54b04077c526068a818ac062a98e18d018b03b8ba7c65b04182f7fd3bf063dc88e12e9ce8100ba7320549cbd5f94da419be063f7fb190a4100a9603057c43e17ec994193d74ba52a041bcfc94a01b418e04282780019af0ab1f207977307807c0717755a70688d3063b4edc40628c18a93653b90627e13635ed5ef0db72180539adf294a81063dc00a877007507906e5ba08ed9bb8bb95d93a01864064a119800a776f07407806d5b922306b00ca9650418e608192637a56806a8c1836612c034405a10dcf5dbc18ef43f4a9060cdfe4456914182f435181e14d419b45777313e75a71c192f4272093f528192d01680029944c173b76d063b495af6ed4a543b4418317f700dca2505599946882c1060ad0c5d2594e81073 0x52a15a1598bf0197e27d0f222a2e822d743a61b052d41a3e01cb0186a674566b7ca62a04197b0048c197c0fb3aa065b1ca8006ad9bf9c849c9da419e528bacb7b5067a7b1bf96c1063d01c418f6066f818726a67ec06cbc8065e8ea13d11c98b8bcc025c848100987410436e1060106ba1ba419e300a96510419687267246b42c1982e9c8601068d369f94ac163c2230692f06a4064d14b01c8006ab81b2826a761066f4032594c12e2fec5419051b5eac19bf068063b53bc186967d7e37eb00a9731058b15e01a781f9062f1a804944b18d82cae9f14ac14bf271071d7eb94a041a6706994196c0d74218041aaa0bf2a82b56fd635068b212e98e8184da93a0419611f84e71f526801bc03e9b91913806b849850b01c01b216019b844196a5f662c242d01a89b03ae9ce010ba7308041a6100feba50508ca065dd2d52c418b316f623061fc02a588c15a673c13a424076fea652907fb28824100eca660406e80f26bc444c10901a10241962624066c01af706be41aab06ae769fb1ac12b00da7308043d4288226214180ba405eb068e0cd4fecff402a54cc10b2065b837298e014a7061841b01b4187713157d017f8192e23e2ef078cba7529057dc1e01d818a57e307932901b8419a806bc48c47f9ed1e91d99c80fb8da02c5db87fc9b8cd0aa47b89ad3ab2ea5ca41064accbcfdc02994cc1)) (cond (Nat.blt j 16) 0x12b26f727f16b101b6c06da802ea1c81067a0abc6a81a6c068f8032ea14106af8694698cf01a65068e5e846a089c5e81a761f61ee1ae1e801cfdcf85a09f01b217320a71a606f062c1db1b9143b207826c17418253206a066e0ae81ab13ae06bd51e0701cf418371677310a61a506e76b06c813141b6c06ce1e941a2d062d5fc41a33062fc1a25465064e419fb062bdb8d1a4182906ce81937064d419331c9d81ec4066a4ae4cdcbd4987a952a061ea552812b226001cec18ac6e02783ae2687ee0688919819381cfc819b413401ce818ab6bf2773ad26706cd01825068ec18e57ed06885194193762b62910ccc19a50819b352d133064c4fc403a8062a9af8ea82e5fb01a20464142f419a200dca55054064c59b54bc0060c0bb968b6a7b16c152d064b4073506988182806299ae89c8ea0988025cc8413a57e7067ed0fc19317ff3a3142064859a54ad5dc192b3eb024ee98a8157174ba62a04a9cbc88d19c88dc1a694e001f8c19f743b064b5ddc19ed0fa0628430649cf9c7f12dd2d436590a013246b801dd419eb061fcba928d6bdade99314ac13224b0001a3a06b81dcc19ef7bf067cdfdc1a2d061f5ac50dd427c07c2f506487fb14424151489280a5fc52a576324065d9cd09009731305ff58fd6ad6ec1aab06e8c18ef6b30aa1a16691819730f100ca96706a5318ac1063d4032984c1 (cond (Nat.blt j 17) 0x5990e94192e53801df41bb06cddcbb1676f4b737a0cfccfc4c908067d419e7067dd7e4fad1ad2cc197f1696b7120067942121068951e4e069b4901df1a37608fc019f45f83f21c19f646a065f9ad954b676e37932306799306eac1ba90b50b6001aa7512d592ea103845c4186b170065f4197b062c5c9c19a10065215051891805a08812c05067d025605e6138067904e50f018b843a6e66e45be0f9067c03e8006fd41be9068c41a216ef284ac006ead14b258b9dcb01a3e2b54a600ecb820403fae101067c0b66e2819fe4720699801d4c081181aea06b9b2ea5864137ffeca969054e5842816a843c1e8064d97f84a836e94e010018681bb066e92916e01874953a10b05ef419b5feca109052917d8187c43a3b60022bc068ccaa91e419e56a71929d4cc19316636a1378066ddeed28c4e43c43c019b501db0aec1a322a947806791a999c0506cec39034a628d981b7b0a52e606af528029c19f453252e241930063f1a818901fc6e1ee92884e03d003b299010a00034a406cac1b3910ae418380a20b0068c02a4a9c1aea0e200dba7004073e0862b706dc41b6f1c19ee069c81a64219a9789fb91d84a8196a3be36f2be06d94cb0280076773d14d84ad81aa53621ad3642331c1b6e7ed475069c41a636695e1129065a4ef59fcdb83fae0e01460b83c21b06e57b0ac1063d0076273f739 0x12ba2b02b906ba5bc8006af81abd7b132009eec1bceacf801a295b13eb0699c1f41a6f291b4187b06ac42998fdd941bb8068dcecc1abb06ab4c9cbfcdd47d88f89dc1ae601ec01b6006af41abc06e3aa2ff76450b067b8c28608bad2f92f1389a069b81a66068a01bb906edc1aa2068d8907c6ea06ae81aac3262fe5bc06d3741f5065809d86ad9981ae52251f01f701ebc5069d4906dd41b4bf9d8d328b067b419fb3a92ec00c652305091088032d49c106895ac5b9d6e41a8193d1a800cb213059899c99999d15912f87cc1ae3069f81a322213221ec37001eac1abd141b713c19e9067dc1aee0693a52fa066957943cc20fd6276255630688c1aa706aa41b2f4b74653ff6310f7066843f83fcad9c9c1a6736c069bc9a1ccc19e35bb12101ea41ab706ad81a0be5cf8e146067d8406dc019a45e41f107098193400965160419e72e5066ac18bf7374b74b54bb0699c1a3f06ec01a2f0097311041d01ab206a90bd87b4e8c9b81abd1e41e822f001aba06ae4187f0652f673b2c03b2e88100feba40419e3069b41a65068f41a2d4a14b50096502040254c4410096522040254c8411ec06e901baa0689c1aa7069ec7a0400fec65043cc18a64ae4682ee2c794dec19fa26647a06ad423a772e6f6064986f005f15397ef064bd1ad98c0061d81a261e970bb4fd092f4067e0d891b11e019a0))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x100b071d81bf3065a0183e06099489ff1e81de81ab47b00db6428041a31068fc19a556b0a9641805bf3f2a59641069b50955941a3f0a9741804fb11d3b7f2ea81068dc00de98011eb400c1b2900206cac07ee33d0ac3e87c193e060d12a8ff5dc81abc06aa9356209dd81a2666e069991897805903b97f81ab201fb41afa0ab3e7792a4cf018b706bb4388ff178d3dd7cdfdc18ff441a2b381aab069941997b5c859f509c3fae120100ba842046070f41b22071ad5fe12e94e8184a653a055dcf8436108201068c9fc0192e84ba62a05cd407e60a43355dfc0f80fd47068f97990801c41a607245be069d8a3e3496f1be81a3806d981a244a2062c01ae60bb06efc19704f000ca523041877743951b0650f146c11b33a387ec94a04ed9d2a58a8113613e3b9068adfa419270b072f01f81ef84067f8cbc1f8ee9147c060981aae14193076406ab0fbc18aa4665b25305e46ec3b11c3881ba97aa0e3068a9fa3fb2996417750ecb9eca7a041af512b6fe1ae01ef5ee8cb01ecedce4790608c1aabfec540904fad6f8192c76006298406d816b94b00261c8416e96e7097421804ef41ae437b2a62e52b66fa2b806bc407af7b9292fc1dceccfa0032d48c100ba877057c51ccc9818a106adc2b1ff41a79b54c51b056e1f801a2e5b6baec97a05114a84abea3b25e811fa3a80fea848076bb25e81 (cond (Nat.blt j 20) 0x4007617f2a5924106ab11c800741e45b706aa41a77061cdb856a40241a41ba006aa8706ae03272071a55eb2ea592411f16bf1fa001b8183d0670f61036d9520153f069e41ab900da87104760b8c006e064081ab36b706bc4406fa419770629d1fc1ca2071e1ebddbd0067f41ae743c070b06cc006d0c1b7a06a90182406306688192c061e1599ee88e42a5d0a0126b5a95a522c069cc9dd19cbed1f5b650a9efc006706a064c01ac18475724600a96548041c603a40658c1a7326908af841558cd064fd1ec0069060b01c7d065d8197253846406ac89d3b7f2e281061d40066063064b01aea74356e3a1070f49990f01960069c8aedea03b658e01200065069c01ba56cf06aa802ea5cc17350c1bae0eda978041ab67958818f8001898301aa773306b941a6d06e88efeda9690460cdddba2a5b70ac1066fc07c1a7e068f01aa4554f81c3542f2b423e5b6069a1ac02061896a99c89a81a6052657a00182a794b50e41aa72691d6cffb65924101c060a0025c84c177c067901c6ffed96090402a589410658803b6610136e52706a84006cc1734196c0639818627e65307a44818260074327041a674a100da96304fd15c95b85b443f31f17a806890197afc654090436d94a0146400f481ba30659ddfc36dd0a0100cb745041a29063bd8941a2500fc645054e3b67f1ac197db42a043b65ce01 0x43881af94bf1c18615e5061a578d1802ea5d2010dd0e58ac10c7002fd780b06bd8183e5e2063d0186466e5b67e672806ac800be060f57852ec1af352f0b7fca652905c9800bc669fca96290418f006bc000ba06ddc1b23251c92f58ac03ea594100fa95507e950c241fa65429041b35002d41b2a57e066901afe4b8017479061ac4b818d2b18a51d9647355309bf400b20b34ab7b4478062628475061a91c942310dbd0cec361d0e01071b95ed68538c1a614a06651f723d1af6eb002b42c019760b10600964218052a1ec41a6300b642505eeb2ea50a4162347022dfcba969051c8cdd1b8ba589083e706d5ac0da9438061f6a52810096430041af3006543707b7eea281061ba9fc6b05688197c00196506f903071f08c12c5eb403b6a10122606bb84d95b8192c00290faca8c7a69f6d92810d2d000a00a2461151901ae726e1bd57b06494988a8518ff1950a412bc4b247c00ed8192906b957dc1923461001cb16f22bf001c3e07450206eacc06ad41977060d4cfd1ccd4761fd5f33b4141ae37e94d6ed6dc6d81b419e343c7f1001e41f01f530733b75a40deb87f019a206ad01ab247afca960904007a077070ec1b7407907b0713b55a26d1009760305efdf941b210da942804190206af86d15b818307fe06ac01aae476060b000783857f506ab436e5069e41a77221ca9f64b041aae474)) (cond (Nat.blt j 22) 0x41ae93b100fc6550403f2554157f066ad2edafc9b06a76d4a810a964380567e406891d36d4a813210a03ac004843f44801d210c1d2b064e81abe3c2918a13d82e01cf743b067e8183033f3205f04fc0669801d50c0106f33b675003ec3f83fcd072ac289cd8700a9622041d6306ac4700a6425041a7006f00a9646041f999c2a5086014ba4bd098882c90d4e8ccd8be9bf8e958a9ac01f13d81aaa52c003e83d83e480a96218041d3e069b01ec1f001908481065f41aab06a72f0738018e90ce892e41da1ea592812f6431003cc3d81a3306eb41cbe0639c18f14a306aa4827b5ff1ac1edfcb7a041aa32ab003cc1d9106006cb0e066c9ff81c6230a7f40096420041aa50646f7181cba063b418e30ed06c8cbc42f81c3fb65964137b00ed97405d36d8a810ed74380400e90ec0eb2da06c98811fb81aa06f2074c81a600707f8009642705984506bdc1c724225eb06cfc1b3d426374070d8badbbcc98dd8c817efaa3f1ac16a0069e800ea062d81cf4064adab419230e5064c41afb1c2d82adeeffb658a41069a02c9dc01b325b80030669c1b27181cfa25d0e486c10af069c00073e01b2b064dd6fc27393f206ad400e50d206ca818740e006bd96f818b4530068063c129d2901901968622065b818ec1fda96dc5b0400e3066073d41afa063913818a92942061d81af8061a055b806ca00 (cond (Nat.blt j 23) 0x5984193b062ec18ef06dfc58d59c1ba1a96b52b054b81b7416442706de994260a64220619819b053906bf16001ce807395a0719c5a0598323c4706636616ed06fac1bad2a706cec1b3366b5e74c18e712106dfc1bb162963763906cbc1a7112d641d7c5380749199c1b732ac2f2002073b40482005953d4a081b3406cc0187a660401a6c0fe63206eb801631605d91646e7419ad1f85539068f43ec4fc65419041cb857463253e06eb14dfb7f26281066e40075845804f54161359a01d35070e018666e447b0eda748041bff1b963b1020f906ea58a58b5bcc1977001c71066b3f254c24106ecc013d62262006e994c43d9df0197e001c76213b05f18d41ba11418630dc521804032548c100dc954040138113a05e18c41bbb63363f06c8d6d430f106e858858961f714a81068f949c186a061f800698d6dc187906eec01c4d41cb9062d1ad92fc1ce1073f41a72066d019300649818a606fa13cc406bd9be1bd1d06ba02525560063d05130004d21f6d8a816f406df03b00067dc4072c84c989419b106f941af9069bc18a32c1cb6062c5acd2f12d4d5ad5ab394cc3b6a120106de8faa1f6d4a81520007070cc0181c280074312040101c2c0054310040081d690019ee072a44a42b174ac2c1d33074c5bb0196206ac091fd00c9655041a65066fc19a7064ed7ec1bbf060d41bbb073d81aef 0x10020c5fc19b60031dcc400ca66a00266500206f90017a075e8318f541b4b176179064cc4cc1c37068f419e71f30e6719ede0ee06ecc1ba5a74b63b059e1a4b300234187f00206ef000d9bc0099c0018f385d05725069a419a9073a56941ba900fca95059895c01bbc06eabb63f1ac10ec00da863043a81be4670002069a4008185bd000819ed002070800073a41c6b7818c716c14032d95c106ce81b322aa00b532505bbc1d3206a9c1965)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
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
