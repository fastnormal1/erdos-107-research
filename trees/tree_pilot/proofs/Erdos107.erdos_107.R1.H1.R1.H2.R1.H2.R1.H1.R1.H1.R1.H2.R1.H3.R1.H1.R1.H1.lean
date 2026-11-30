import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,true)],[(2477,true)],[(3038,true)],[(1709,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004b8210c8601004b01d0c8601004a8190c8601004a0150c8601003a42dd942010039c1d950201003941d94c2010038c1d948201003f8210c8201003f01d0c8201003e8150c8201004b003b72901002940372a4c101300edb84040140372a0c100500ed984040281f4036a610100807b00da98204018032a60010040a500ba984040000003f0428802ea60810000002fc100edb7404007d00ba9760406003661c41001f0037298c1001e8036e98c100f00c98610403402a61841001d00369d94100b00b97610402402a5d9410018802e1d8c10018002e1d84101e100261d94101c000001f040261d8c1001a002dd95010019802dd948100190029d9401013008764704044021d914101e00765460407001d9510101a007654204010036a4d810000002bc100da9340403402ea4d0100000003c100876330403801d94d8100c00765340402801d94c8100000023c100ba92604000000cf04036989010000000bc10076522040700290c88101a00a4320040600250c9010160094322040500250c8010120074322040400190c90100e0064322040300190c80100a0054322040200150c801006004321404010010c848100000027c10043204040400288414100e0062105040300148404100a0042103040200108404100600321050401000c840c10000001fc10032101040000005f04000013c1 0x421aa00216d005fc7c83b6a62010021a8005f07f436ea6201005f43fb6de01009c03b72de01009b83b721e01005dc3b6e1e01005d43fb6da01009a03b72da01005c43b6e1a01009903b72d601009883b721601005ac3b6e16010059879c2ea61601008f03b71d601005943b6dd601007842ea5d601004ec2ea1d601008d03b719601004f43b6d9601006e42ea59601004cc2ea19601006ec3b5d9601006e432dd9601006dc2e9d9601004c43fb6d201008903b72d201008883b721201004ac3b6e12010049869c2ea61201007f03b71d201004943b6dd201006842ea5d201003ec2ea1d201007d03b719201003f43b6d9201003ec3b6d5201005f431d95201005ec2dd95201003c85cc2ea60e01005dc2dd94e01003b85bc2ea60a01003bc3b6dca01005ac2ea5ca01003942ea1ca01006f83b718a010039c3b6d8a010058c2ea58a010038c3b6d4a01004fc2ea54a010058c2dd94a01004ec2ea50a01002d42ea10a01004f41d950a01004d42ea4ca01004e41d94ca01005d02e10ca01005c82dd0ca01005c025d0ca01005b821d0ca01005b02590ca01005a82190ca01005a01d90ca01005982d50ca01005902550ca01005882150ca01005801d50ca01001e83ec2ea60601001ec3b6dc601003f41d950601003ec1d94c601001d43b6c8601003dc1d948601004c82d0c8601004c0250c8601) (cond (Nat.blt j 3) 0x100bc7ea5d8241004d3fb6942410049772594241004976e594241004bbfb69024100e8772e9024100c80b9a61d90241004a3fb68c24100bf0b8a61d8c24100b8261d4c2410048bb690c24100af261d0c241003fbfb68824100dc772e88241003ebb68c8241003e3fb68424100bb0aca61d84241004b66150424100d97fb48424100d8c3a7f688424100d843bbb688424100cfcd872e88424100cf7b648424100cec2ef7248424100ce42ef6e48424100cdfea48424100cd7aa48424100ccea5c8424100cc49ea61c8424100cbfe988424100cb7a988424100caea588424100ca7b548424100c9fe948424100c96a548424100c8c3a66148424100c869948424100bfe5948424100bf6a508424100bec4866108424100be69d08424100bde5d08424100bd69908424100bcd9508424100bc7f8c8424100bbfb4c8424100bb76cc8424100bafe8c8424100ba7a8c8424100b9f68c8424100b97e4c8424100b8ea4c8424100b843ee60c8424100afe9cc8424100af65cc8424100aefd8c8424100ae698c8424100ade58c8424100ad7d4c8424100acf94c8424100ac694c8424100abe54c8424100ab5d4c8424100aad94c8424100ab03fb72e01006d43fb6e20100aa03b72e2010069c3fb662010092a40edc9880401a91ad0edb9880401a80fea9880401a61f90fda9880400c5fc0105c800c5d40 0x4c86942c1012f5486902c1012ecc86902c1012e64868c2c1012de0868c2c1012d58868c2c1012cd4868c2c1012c50868c2c1012be486882c1012b6486842c1012acba6086542c1010b0fca1da4c2c100fc21d24c2c100aae1064c2c10128cb860864c2c101285c864c2c1011fd8864c2c1011f50864c2c100986152482c1008fe14e482c1009f6106482c1008ee14e442c1011cc86550281011c48658c281011bc8654c281011b48650c281011ac8614c281011a48610c2810119d085d82c101194c85d82c100fd50dd9428100fcd05d9428100fc50fc85d94281010f485d90281010ec85d50281010e485d8c281010dc85d4c281010d485d0c281010cd085942c1010c4c85942c1010bd485902c1010b54858c2c1010ad0858c2c1010a48590c2810109d0854c2c101094c85442c10108c8550c28100fc1084850c828100d9fea5d8e41006abfb694e4100ff772e94e41005e772594e4100693fb690e4100fdf72e90e41005cf72590e4100dd0cea61d90e41005c76e550e4100cda61d50e4100cc661950e41005dbfb694a4100fa772e94a410059772594a41005976e594a41005bbfb690a4100d88ca261d90a4100c8e61950a41005a3fb68ca4100eef72e8ca41004df7258ca41004df6e58ca4100cd8bf261d8ca41004cf6e54ca4100be261d4ca41004ebfb68c64100cb8bd261d8c641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1b95da2b040377b94da2b040375b93da2b040371c96d52b040371b96d52b04036fb93d52b04036bc96d32b04036bb96d32b040369b95d32b040367b94d32b040561b7da92a040570363b9da62a04056eb8da62a04056cb7da62a04056a87da62a040568b5da62a04056685da62a04056484da62a040335b9da52a040333b9d652a040331b9da42a04032dc9da32a04032db9da32a04032bb9d632a040576b7d432a040330b7ca62a04032eb5ca62a04052d75ba92a04032e75ba62a04056c75b432a0404fe876a32b04056887a432a04056696a432a04056465a432a0404bc875962b0404ba874962b0404b8873962b0404b6874952b0404b4875942b0404ec4b2876932b0404b0875932b0404ab865932b0404ac874932b040327854932b0404a8879652a040363849652a0404a4879642a0402ff859642a0404a0879632a0402fb859632a040339849632a04047a879532a0404fe478879432a0404fc2f3859432a0404fa759432a0404f8659432a0402a9b95da1b0402a7b93d21b04046c875921b04046a874921b040465864921b0402e3854921b040461863921b040462879641a0402bd859641a0402fb849631a04043c879621a0402b7859621a0402f5849621a0402f3849521a040434879321a0402ef849321a040479327651a04047154ba90a0404e321ba30a0404e1621a50b0404bf 0x404afc96da4b0404afb96da4b0406ae876da4b0404abb95da4b0406a5b8da94a0406a3b7da94a0406a1b6da94a0406b0b8da64a0406aeb7da64a0406ac87da64a0406aab5da64a0406a885da64a0404a0b5ca94a0404a0b8ca64a04047eb7ca64a04047cb5ca64a040672876ba4b040670876b54b04067787ba94a04067575ba94a04047687ba64a04047485ba64a04047275ba64a04062a875964b040628879654a040463da4fe3b04043bdc9fa3b04043bdb9fa3b040464edaf53b040435c96da3b040435b96da3b040634876da3b04042fc95da3b04042fb95da3b040437ca4da3b040429c94da3b040429b94da3b040425c96d53b040423c96d43b040423b96d43b0405fdb8da93a0405fb76da93a0405f9b5da93a0405f7b4da93a040626b8da63a040624b7da63a04062287da63a040620b5da63a0405fe85da63a0403efb9da53a0403f4b4ca93a0403f4b4ca63a0403f284ca63a0405e8876ba3b0405ef76ba93a0405ed84ba93a0405eb74ba93a0403ec85ba63a0403ea75ba63a0403e884ba63a0403e674ba63a0403e454ba63a0405b6876a93b0405b4876a53b0405b2876a43b040576875963b040574874963b0403ef854963b040570874953b0405a856e876943b04056c879653a040427849653a040621cbaed2b04037dc96da2b04057e876da2b040379c95da2b040379) (cond (Nat.blt j 7) 0x5518c8681416320a041d50420100029951412d6955e41995ec28cd2f3455fd5a4baf65ba8ec100fea35054dd4bd9528cac1d96e32b04cac500d964507b6590e41ed9430904fc8057307b57178814afc4e54941d508601016a55bdc57107900cb8740432e1ca014e50cb7218048c88e17b81f8b9832e1d2010cb87580432e1c60100ea965052f1390bb8bc0bf832dd46010cb7418049e2a5b8cac10af0a90e9ea9430906a5394ec11baa594e4112cea65439041d50c2016b0b75da4b053dc4ac06b4660ea95309054cc6fdaa406efedfa98a0406edecfa98a0406ebebfa98a0406e9dbfa98a0406e773acbda98a040738cbda97a0407bbb8edc6a0407b9b7edc6a0406e2c8edb6a0406e073587edb6a04073387ed96a04073dcb9da6b04073bcb7da6b0407396f252ac97da6b04011b9000d4c80329d9410025a10026b401cc9bad496e5f69ac101cc1c9321f69ac101cb9c8ae1f69ac101bef236a5a8101be6e36a5a8101bdf1f6a5a8101bd6df6a5a8101bcdbe21f6a5a81013f9bdae1f29ac101bd21f2e5a81013e2df2a5a8101be5bc21eea5a81013af25b696c1013aee5b696c101b96e36a568101b8edf6a568101bc9396e769968101bc2e369968101bbadf69968101bb21f69968101392df2a568101392e32996810138adf299681013821f29968101afe1eea5681013821ee99681 0x15f75f90cb83280402dcc901964a53b049f88b802dd0d015eb06836dd96e53b04006c0705f90e65fb1230ac0ad5710ae63367b12b3735ff965a43b041b95061f56fadf64ca8100ed93507b64c42415af00943130450754318042d403690d4152600da323051ddb735018a97d819ce5f00bd5f20fa0a30a45680a50a6672122066356d8cd802dd090172a594c2410fcb878058bc01950c415d291baadf59528146d0764218065928cac15ab5a9b65da3b07597a8ec10cb6548072ffb5a81017f97902c57983b81dd9983d9b557abb6594e41581dd4ec1e0aa41e41edccdcc4e841d4c8601351e802a4c841b75da3b06dd764ec16fd00da325053e80364c9415253d4a4d365301e0a00f5f65bc0a95be0e606f63e0ee4c02a595410710725e16617f42fd2e7b75da2b06dd764ac1ed96529065968cac11e74ff52357d33f727725723072a965439051b88e2dd368ec1b7d964a05bca54e886c14ef964a21b05bc81d904201a96532905054c82810055e85ae07b5b00b80616300e00652032dd4e010cb754804bb9ef51a2596a4ec16fb571017e17916a81dd6b02d1d62c0bc0615b000986510432e196011418832dd4a0132d2bd4f3525b86d92b05d6188681016982b96901c5a16e0cb8738048a5a6d6a56f43b6df65968100a65350486f16ef6ed33f43d3c7fccc403658d41ed9632907b64c8241))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x148c9c021d09413ee3e406406207e0e83db995d9d065321804214c86010e5b85da3b04398a7e376526f008654006ddb64ec1fa965390432e15201076321804594b0640f2865d93b04b0b8654805098bb86c92b057ac06a4074063c02dd086013e1fed93290403724cc17e52f700b874305ef9fa085340ed0b75418044a83ec591aa96320905bf84ec3a1a0b7410804ff5d21886815e0062863d92b06d3218e81001a402a58d417e0127544f44d5ae13fa9320906d5324ec10f20f30b541080406fa6740647b4fed943904037250c100c964005c840372584187c964a05a95eccba7fb654e4187d964a04b8c021d0d41009864105ea581306eb67f50eb4ba6df259681c8d965a040194c841b4c853a07ea58ca411230ed8648043b61d6015360b75308042dd4c601b4c753a051b51a40194c4c1538621a071f659681fed910907fb648241c86d92b05b8e18f646c174c863a040201d82856d1e9ad3194e81773953a20b0719768ac156500036e1d0177777b0e20cb8648042f5398707f102a41ec066b66362f62b6291330f60bc0e10bf6ab13b0a006f45dfdda5cac1879a9654290487743e62aa748653a040254c9c1074ed95309056a55b6e1b656c1768b65da2b04032e19017406e306625c8c1871007542505ff5cc18803b58884a82cc2d15e02d58e9a884c81f80261cc410b56255e75eb5f5 0x101dd04dc03b689416a66766a200a621304028c80c107f07a4f04f6631a20b04fcc1d4c420100d52130594e886c1061f0f817f0012f3e30928c9d58ed8e55fd3fc1d53c403e2062817e8efbe994ca413003ea59410771fd0720feb748053b45066b8000b8754041981a551cc86810049c2dcc860127a875da3b05ad45b002dd4d01653da2b06994c8241b7ed65a06dfb6568106bfed62090654f58ac106407c4e23b6003f418f5fed96090500097603059f55940298c9410b84218051dc01ff0f81b61ed768063ec2e1d0a010076422042e1d020100764020402e1d1010b874180436e1d2017afb4c973a04ce0021d09813e56a51e1f658a81ed9fa6b07fb658e4166e46a739621a052b7e98c82416d042c5400e932f66ffed9629042a6e365968187d965a06d3258e810b875480476b242c87d932a058ed9fa3b042e1506016a74311210b5421806d7259281002f99905063a57d16d01b658a8c2c13f34a5417620a042e10420101bd82e8183200dca3304ae6d5328ec106106b064d8b07400431000505cc8281417630a0401904041a9631090658e882c15fa0076310057c42e1cc601873da2b040547631a0551d88681963a21b04d857e400aa0096521061f654a81ed9fa5b05fcd8c400a66b6fed9529041f8037254c1b4c953a0407386b20a20d9641805fc5f060061761062063f4f0677f5) (cond (Nat.blt j 11) 0x4198187a2251280ed965805c8658f68ac100af4af06bdfac18770649dab402dd8d0100ba736042e8c86016a20f4654ca3b04182b063e4fcc0298c9c13f000b9736042e4c860100a9325059b419fb67900b7644041a22134062d1a065e819a1644f4037218410c206e4070018fc061b018702e0147dc01a3fed862907b63e9ac111c8c01a007c0bb2f41e70b4074010952fcb0f57257e56ef0b8621804501ee45f439418f125f8ca067e4b7e1304ad2f418373e334e0b2063cd8f46f018f51e621c8c3f3ea590a4126916966067e12e0eb754804512e1f51f312f1f21306ebc86da2b044c618f68ac13adfb61a8163e0618001202233c183f01ec85d82f818ea874ca3b05eee1d368ec1067c32d368ec17b7b74ca3b0448138018ea7e20bb0b33b80da32180402a4c9c1063998c0ac8a9018380b764180449998c21fb12112b6331fc13c12923c005b99b02dd8c6015236e16e712323a0ed86580407a716b0b30063212043ceddb28ec1369060c42dd88601447d12c08d44904887d40167062f589c1cc1d01d818257af062e6e1368ec10096325044c08c8e0610a80a201dd059001cc84810b8721805d062d018b6062e8ea802a58c813e707d096321804fa01bc3ae1d20106d00b8742041c0037258c100a63230418d300cb744058c4efc68982b5143fed9659041b8fa8e0018e92c3b61d201 0x17a41267b27620f706c739521a04bc92e43dc5fc48a54f68ac100182f1ff0e31384b3066bddbdcfc3a0dcc3c194e882c10ed417530a043ac58d6e40060e47f1ba1ca0d88196866c00eda5505c94585e8d7ad2ed6f401fa28bfc182633806188186a33c069b01aa77f27f47f067a38ea8ee8ee01926064d019284644a0062b0ca8713747e1819784aa005310107ea594241a96510904b917843802e1cca0143401fec9f4736f007d0c891f1ae11580321d5017f7061bc3214ca014341cafdbe8863e2401f12ff0698c19ec0678c18bd00b875604aacb9418a00618087f67e87ea7e60b75328042e14ca0100a6435050bd1c4eb44a819273d1d418690ed854804ae5bd2a5fd8ec16370b9732804006790217b4002ef2f51e806091b99b71d6be130064dad31d8e810f842f068edae41881a631750e2064fc1a3964b763a0419ba00b86460419b3066dc01d50d41754ca3b04183b2fb10206707d01fc87890a83f82983983ec2e58860100781af81d133dd5258ec1060ec3b65d601973da2b05cb5bf65ce886c10aa0b731080401ba0628818ba066b019b50f70b7540804b065a450a232d654a20b05da1be02dd48601875da2b0402e32e27f11b5061f4192d67b065941a9acc824a6ab0fd0648cfecd38f068a5a9d00638c1a50ec185fec4060e4ba5952486c116b5b8863da1b05be406b0)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x111e9018c22b723d066a8af8043522a541620b047d00061f4985cfc1c4e8cd9818f1061b4dfc1a019af4a9168062a419b31267370fc066d46a43c151f406afc41f51ab1af22c32e0eb7418043a4cec80ec062981abc1ee5a44ea25ca1ce82c43a0d1f70e4c86da5b04a989848e08c08988b80061e88f818b406e363063b819419ac4a61237341a6066c860ea062901aba0ed1ec5a23a073c061a8df059418a6066c03e5222932b0fa7e406ac0032dd941b64ca3b0418fe4a20ed066d07c57b1ec98f87a1df038c7cc3903c4394af1c884c8aa8cb5fa003ae19010669c3ad95201260008e4187506933e063a418019a737b73706194ddd28458018a1066ac3f9cbc3d019ad1a10e83658e94ac172000dca5306d3294e812213230f27bc730062981aaa7281621650f80ff16332717d12c173007541204cc04c4ea49f040a64ebb7ed96a045bc01d884811ae0f21aa008c9e89dc86a1952886c107631080432595201531a20b04a9c197600cd0183d22d065ec4f91d419a1066945a43a92d52cc037259410097325044e90152bc48c5a02e15020116a06c17e0629bea5cca417a72f60e81f613206c06d77976906e0f7547310a04032e060dc89c1aa312f065d458c197b4ad136315ec19794b70e90eb0e41b513846f0b87538049b485685640b87308045dad321ce81739620a044e4dfc029880c1 0x43a13b91f818fc00acc1c018f73a806c95316f062b41b2f068ac1a2753d2b64401d08501748321a0598418290609c1aec874b92b061d324ac1063dc18f52cbf4c8a58ea4ac1279060d0183a065d1ac0e84dec98c19fa7ee13544032e19810c8654805932e0e8140bba19768ac1065a8ac31fb61a812a50fec748043b195201ecfdb6a040063a4de8192f3bf3bb064fcc99d2e8868176a7f4065a873bc24193c00187d067dc19fb0600639cde0d993f45a1dedc063ac2067a4bd9da4ee4c9002a20679018e1061f019f67cd953f059c0258c8c14f30fb52b51cd418e5779067e5ddcbd418fb754ba3b04dd419f26418e813b0cb84180577bf7bd46e0f68ac10cb831805d32e0e810098311043f1d06010c741080478e595042417e2005410307ea4c4241064f02e9952011fddb85109071fea5a8100a9657040214c401a95310904026f062ac18690678d3a44d1d946dc3ec18b53018b37672018b74f94e100a953105c88d8c320c8601008632305520c868100c8634047c8df8c1ee1fd26c18b8c02691818ad761874ba3b0418b073e33d06af1ce84d402a480c16696a12bf2f55f95fb2661ef37db86da5b047a89a0214c82012be0018a02647620743a6369063d018703a2062b01ac1ae0066f019b8066d819b24ac12916b73a1ac0ff0f31f261cf87dc8bccc4c4ee5a80f12317281c7e0533f) (cond (Nat.blt j 15) 0x1069f8fecf910e0197a854ba3b04182187b965a04290721fe81a7806088186427314215042010875418049b9d52e4ec13e4065ecdd403201c19a42b906181ff818702760f1931a20b042f0196307f7fb0cb96580772e4ca410b9654804abc9c03b0dd8de51b818c19b674b931a0402fa0b7064f8fbc19cee10f991b6063d258e8cac12ac061fc1a717ef7f136c06c881a3f376201a23360373875ba3b04d85f0e875480419b13f674b621a04cddd2d94681338965a21b072db68ac10618400af064d8f9df3b04364418ec069a8d9419b8068e109019a6069902edef212e94e812bc7eb7ed1ad07106bc81a7d2bd33f00a965305fb8da42fe12d94e811605ad2212e54e812f1061e81a3a0652f40630e8654804fb0fa83fa1d20120ff10b0197edcbfa9b0613194e81e8fdc6a04b9402e83bd3a642c061b8fe81a741b157e0b67b0067eb2e7696c15a142774cb93a043b21d2010c8721804ecc8eddc7ed96a0403f0063fcb881fc19263b73ce80fd01976067d002594d41067acc068cc1a3153984b963a054c069479f72e596417ad4277ed7b50cb9748041a2a0e47e872c4e806199ab98ca942c10cb9418055f9d2588681087410804891064c8281931a50b055f032e4c601001cc18fa3ab0cdd0fe819e8062b9d894c038019706a04f20cb7328040071063e0ea41b26094e81a280629018ac2bf 0x419d2881a246983ef0ecb9780612e5ce81753ba2b04025d4c41062c1880186e062e936fa55723c011ec4a819b14625c542c47f068842065941ae506afc2b91c111af06c180129066c1184442b47e06780706ef86817894e0032dd50106aa432d4ca015e65aa068b804c1a73126066b50f97b4ec0193906584dd0fc568d3a419b1011d8da0494f942e5d5201191066ac21d4ca016c025d4cc175b963a056e91d119c8a4193c067d8183a06ad8c56862225524c868100197f362470303fc19a643706e808b418a200a63210418ad22e060dc1ae706b8c254c82010753208043ed79d58d78cb9d6ce16e58e814610cb97580432e5520117e4421d50201691ad5258c681067b08a2132e4e81549310a05b9003377819bb0f4065ed0b07cc19317c2a8ba8c8818bd06abc1aab06aa4ae8df8182d060bd09091e40f0324065fdfecaec7c8afc2e430629c187700a9213043c1ba9dc0f900066ac3c8197942a70ed4edae1b68ac1548621a04f8431d50601418320a05d72e0e810b300cbd6060ac02e59481066c03ac19720ae452066c8be4fed6060981824064a0ac41aa006a881aa61ea062d0b8508c182c3ec1f74602c19a228917fb63da2b0442a03a73aa0c87548041ccecd0f019e6066f9784cb63a059008243215060126172dce8106688df2dcf68ac13ea27200c9838c196a3419aa39ff81920)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x42c401c2f4c062c85cc19fa4ab4740b30a9068e01a3a272064f019ae06ca19990cc2ad3981a6884cb73a04379f3a632b323064941882a5ced886810aa0e2005c019f7244cc2e818af0b60b7068dc02a58dc1066062c36dd4ca41063069ac1923063cc2dcc9c2cc68803b00b71818ac16d067d12951b82b42d42cc9b019a806c899801b24070a89d418a8062981901c26068d03dd1cc010c40814232fd068a4e804c190ae753b92b045b772e4824100962030403ab4b90668c1afb270062856d41afd06bfdf070845a019ef4a06314694bd068fc3b12b81bc3c07b440095412042a45d8186c1e1f2e5681012d8ea019a006be09b4187e5b2165067b01afa47d06bf18b91992e81a3c0e94ab0ed0eb06cd09c42bd8e00194c9c16c1a2b358ad49d4948a0a98193727b27c2418e90639e1d6e8ac10c752180456630e006d068dd2d4321d06010e0749521a051c98f43f02db1fb656811a301d24c86810e80e7012b43881c201a2270954a21b049b418c9b0187e749631a050654c2810e3012a419b837b3c1bf1138066fc197306bb51c01aef6214394ad068bc2f11f9f1bd0cb971804b0a162a00a6531041b92a41a2b06120021d4d0108753180421cc86010097323058cc98018b5063845a1c8421cc420100973110404a037212f066d8196a06b9119c1ae65f84304a4068982cd1d4606fa161b4 0x134fe80194c8c153706894183900a630304192e6225fc060f02ac183aa654309042c994e902c106cd81928875ba4b0403f46f26fa7f2064a80214841afd240194c981071a93d4019509411345e3201b230034fc00a76370400c1a2d0ba63280404fa070f86a41a300f30a018880406a801a346645b606cf81afe067c82e594e01749653a053b44b401a6068b52f81f41c3f0f0069b4300a9633059c0dc13e94e11b91c19d80068f4f9c1ec1c3d1a4068ad2f03b919d1a01a6b0639562ac066fc9e018bd062fc1b3b06ce59dc1bdd06384ec92d0c2741a03b4068bc18ab28a885a470c19271a1060851d55218c6811b536e536001a3b1a2068a52e83b119519819bd06ce4aa818bd285f81a2d2050086312045a1a0782351672fe00853230432e14e01001a37067f4f8430750e80699573ac4ae2a6062dc19b906cd4626e3ae0638cca49b41a2717e0689418b917a068a49f41967070ed2d9185188cdccbc19314cac08c82b85a4eccea5d3214e81001a3517c0688d2d03990fd18019b706ccca9018b7105e01a27db86329041a62509e81964748631a04dc8ccc2a8192b00ef038c19b406cb99b1606981227806588019484c13a64a8062dc1c35178067fca8018b306f070c52c018b94792a44ed0b8068bc21d486010b6007532104a10cb04e82dc1a332cc94c9cca001d8c481063e032dcc601) (cond (Nat.blt j 19) 0x402e4c901fed3209072e768ec144057f06c9c2991c41ba366306e841be506ae56bc1a7d574681a59067a5d85de4025c84c158a5be7ac064a97e1dc8025d50410098541041baa008754404566b7730737e7068cc3a1c8601ed6fa3b061fb59681011a4197f064fc18694fc085421804007a07c4675a5069cd5a81b7963106eed6ac2d832e5460112b0d7997902f9e8868c192006489f817a81c9991ef0193c0688a5528cac14fe015c81e41aa14641280ab7ea4402a50c41661063f403b68d41065e17981a24060f9d6590a81729759621a0590a8c2c1087510804321d4601519420a04c7280019eb0095213056a190159d0e41b81aa1577069954f03f432e5ca0106da98881bbc0739d900b962504025884812c196c00a3101058cc197b7af759632a046062d819e4065a16d16881b6c0c87528052a643109061f2e5281529431a058e800095210041d401d484817b716a0a501f069e81c20069d15a81a3853157007b5402a4c0c10609c18af060ec029949414e75aa6fe07106a91cf00714dc1a68069990a559c1a3552c06ced7ec1c772605c2c418bd006542704025948810096524041b720c96528042e994a0100964200432e54a010cb94280460cb92180475fc630064d99528c2c1060f418e15a7062b403b69141fed43090403fc06da1be9bf097f0063c8192c654da3b0568c1b3700f 0x5d524cac106d9a5d28cac10b9741804332854b962a0418e306eadefc0069b10a90ed0ac79004e50f80fa06cb58a44d019bb00a93230419fa6a662206bc01b3875b962a05fcdd6e90a81426062e818e25215225e16e59281301e478069d8cca81518c828106de889c1add2e48681003c43bc1afe0f3071a92ad106c997f01aea00a743104197967f06fd41b2b072c57898844b01b3164da9af41b11981d6a06aad0ae16e4ca81201a6c527631a054f58b41b7574b932a0421d08601542631b0421d50a0123875b964a0419643800ea0fc0c8521804d06cb94c54a151d8ca810cb742806172dd28106a427631a0400e20e44af06bdd7b41abb0bd0b706bf41ca35b45f30fe070ec1c2306f841a7d6796757c6c82e58ca010b96528046aa1ee59281167479007543104c68663106f8e59368ec1a96430904be41925064dd5983c1d6e4ca8106c8adf68ca814b9069b4f98006b992981c324736a600dba33041af3071e41aed5e306ac56a97a419b500da43704029900c1061e658e902c10649018fa0e953f75ba32a05eac1afb016b42cd2816b81c2c46d06ba179002ea1c01066d419750a8964a30b052f819220e50c19387b87202be063d81cc2e5c8601001aea071c01ae45ba06aa16872e7692c1621063bc1d9082014b9537942a30b04187975b942a06df690a8106bc4047606acf2e74cac1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x59c8c2bd0ed66c06ce81858c41a2413c1b6067901b7c074898cc7c81a6417d06b0f7124064f97ade3540bc0a0072067a1ac95271067a82e9086010c1db2072b44883b89cc3c04e57997801ca96ff0054101049cc063952b06f841a6126e0f4651a30b065468c2c1749651a0438dac1fc82ec381be81c09bdd2594a8100974210594a8c2c17f1419520a049a4013463113606d801b625230e206dad9841b2f5989819f91311ab066e41b71073dd8a079c1a396671720600ec0f9064cd781300ba7500480b0074066066f1a98912b0ff6a26706740f7066985a42f479c1cbf0ba621804388385525886810e40ed75180438819a51fe62f754d32b05465882816eb06dbc2d8bf02fe172e5281068f0385ee0062912e06ce84c18fc5a9823e63906c9c4a448c1da60728419ab105f0a1c567b182f8062812d4fa06ce44bd8f85a5763806c997f48f44a0488025909817e1064b429c1abb071fdd68c86811791c40ba6518059dd458c82810b900a916a2568c86810954218042b819b5001c386e456c239013c41b6b0cb7508056c9f91d64c8281063ac1f42c1edc00ff4ee12106cd98b01afa0604819aa6b006cf01ce25f363213d1f10621f31eb441a24067903dc3901972135286915ac32d486010c1973064842e590a0106fb81b400fe5f85f906ccc1b4182162f13a201b3f52a52b0602d30a4 0x11b106ec01bbe1b357e6c3e81be67ea5276e21ed06db1c00db935041b6100ba32604036e4cc10c76328041897a01be80749a1d2e8ac1007421205307781e89db2e5281167072bc1bbd2b4864ba3b0418f087ba32a05585dcc028c84c106ce8037219c10cb9648041ae200fa93505da52c15f83a01b712af071ec18f1865da3b0719768ec177316e06bec1cbb197881caf875b94b05d72e52810ec8758043fb1d60163a021ed952812be2e356fc8ed96a04b8c3fb21e01015985980250848176f1660639c186b2a2064dda941a6f6ad019c81ba417917706dd95901bac6a81b30e07b04ed06cc832e4ca01007632204de41def296c0772c72806bd8589db018ea072b81aee16100db95505d9402594cc1072a01c6adb53109041db506cfc02d50d417a2722069a01c76064c190e942c10618c19a113e019a85c49fc1af6071b8321d0a01159edd941a6973913b066e40258c9011380199c1b7916e06de01ba7074b41ba167706d958f99f459c2ac1b18f032e5ce0127b1fc00974310470b37357612f03f8124749632a044d81de35b807e06ba9bf822e26b606bd0280006ba4b92994c424100a9545050a54c6811f7736005905894c41b7966f06cf41918d028c1d419eb13f1b96750699c0294c0c138afc3064c019ba060c81c36131132064a0196e00a952505adc4b8013f63c16106dad4b81b76) (cond (Nat.blt j 23) 0x1073a61ee94a81071e17bcbedd2e94a8100a430305bf01a6a2f662f074e01ce2954a30b041a6587b954a0448806e65b91ec1ee09ecc1c2113b261060e41ce356206ed4006fe07b56e01c206fc0a02e9070981dac6f606f91af44d01824561077324241ce206ee03071c881c1ae267500a6503041a29007a41bf61eb06ff9bd01be259ae5be84c8182253f1c1ce006ed81f81e2e5b7076f41cee5e312b073a03ac1e63624073f8d9c5948941ba40fd74b953a043f772e54241068c8025940c1016cadf694e8112b06aec19a3001bf01e51e35b006fe1bd07fc4b1ff14e41b7e6ee06ef1013f18907806ff81da46b55e1201a6c140259494106d8588596e4ca8106cd01b7437c66b1636af4ed5e0071a01c280f51271f51ba073b98841cf40660054211043d4006fb07846fd6b01d3806fd1bc07ec4a1fe14d41b7a6ea06ee0c13b87b932a043b61ca010725bb06991cc01ce25e5965da3b041a9ab001d8c9015f606fd81d7c6ad077a41d28073d18a81e2d06cd0ec8566513d6a76a95e956bb7d952a041c610ee081cad7c1a310ef001b81bee6ea5f90096545041a330fd00dc819fe06ca97b402e58881071cc1c7b72b651a0578c006f846d1abc1bb31b65a106fa5b947c03f5fb54a81b6f20b91f1de101da40e9072e57801b1dfd06e1fa96439043dd780af00321d08106d959b8be12f8af40 0x15bab7ca54a04023d06823f62a23306a893a4196206b902dd8ca01b76da4b041d60762065e81aac541c78071b01c3421e89e811ca1d68cac14559145d8c28117448320206ab01a26065f0c0a75f36f3019916cd599995edd59c4063ac1a2106794006272b52e53352f1756645657e4b5c974a0559402990941063a019fe368008d1f22a069e538019731f8067f4252f52b53052c17256d6615670678c18e90639cc9958dad15880233620065c87dc19fc077fc8a41aa4074e0193806aea1d28cac17f16b26af00a964704500642130419fd942a31b04197287da42a05df41f1789ba11957a01961019618e56a1acc6cd8eae17692c1b7c964a05fa018be0b875180419b7751a30b042e1442010124dba5be5acdac90064f9f986676067d1d99af9a9dab40226070bd1071a5200dca43047ec1d36073881cac071b002e1c4814b400b875204193a259c01c7406589f881a7426c181c346e5319c418e2b8da42a06e1b692c1067a819ee08642180419ab62d062cdd72592816a5064f19fd5d1cf00b7ca42a05d92dd7292c1067a59f1a88007090ec836bd070b1caadf294a81639067941d330050cb821806e3694a81067881d30636064c1be9994009bd405e2070c01c2a076d9c99c801bee6e70aa6302c1af806ae25968c2c1633068cc1d2d67e066fc9069d40294c941069d82c5ca2df694a81))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1060a81c343c02618c41067cc3618ca01181daafa64309049913d43b020631000b256c48a527431a0407e6061889f01db200a999c4a902bc79019ed0d96328054bdfd3fb65924106dfc1dff631a40b0439423018f27e206ba09e400ab0087525046c95902e148601019a9e9018681e917f06de878818c1da2019a53d818ef0e015cd8027d66806a28789e881d7206fa019ea0678927250eb721804186f0619418635b5762283e41d7f1c1d7506e94636c62e1b00b754280430606337330e7fa96309045e81aeb002882e1d4a014ad06c9c1af1019f4306bb01d6801985ad41a8f1b90e272e62e066ac26284734ab1b706bbc06b26b3076b01aee001f49d06e5de43a17b53f9bf019e1066e41867060eeddb252c106767d67e009c81c7d071e41f1da81ec9c18f4c00da32206e368ca815a31b72e34c1ee826400a310504a12b068a01ab2076902e9c86014f800a872704197087da32a048068c41f01cdcb01c7b779b7ca32a04a94036dc9010eb7208041c222dcbd6eda98399c841da04fd06b8966a7074eadf19528106af57840267071b81c6f2650706322ba06b98ff0a07afc1e3f1f106da01b3606ca01c2006fd08ec8a18c68c2c112206aa41a3f4f0066cc1969872a30b040250c0c106ba5d769181a16d9a8432dc82016fb075e81a2c06af21f694a816a04f6074ccf06adc02950941 0x1074881820b76ca4b043d41df54ee5270730689c1a390eb875805aa418b862a7ad0feb7580420e45fd077a57f15a08b179402ef6ba0f81330b22322314a75f95f85794a806cc81b36071801c8025909415e300764200400f56b70f60788c1a237760ecb87805cdc1a2006299fb03a4cc81dec248b88b6d9368ec157075cb64a041afccbed96a043bd7cae364ca81001cf1073b43bcb99ac43c01dbb0a05f922d072841dc0368c901381da0074a802e1c88107a22f0679c1a29073cc1b69062b418ab7a46ba0eb063841c7d0c1c3d201dfb32b1fa067edd72e128172f5697e40e106bd81de422600b883b032e14a010085212058bdfec02194c4106bc01c3a0b8632804a95efdb9000e7077a2e1768ac10085326058b802150c41067d5581cf832e10a01070e802b62b80e16a307cc01dad06726f06fa41c81edef4bc81c712c1ea67615ad7785ae073cdb8c6061fd7c57947d17907c578019ed0d5b01e337705b87d8a836594a0172906c993b000bf06b875da1b05fd15f14fc01d48401070bc1af927b6ba01e94ac42f0acdcf1dcc1cee5a85ac0f7067e019fc3c5a54f56981d3a07c46c06ff01db85a20ed9728041925078fc35755ba0b85428047a80063fdfbd09d4c681167002dc1d632ae6790717b3065f41da30f207b6d253873546706bc5db81bff072f403258801075b84a90076981af4) (cond (Nat.blt j 27) 0x163dc8ed65a0403658cc12b7004f84fdc801e6c069b01e60178081d647f506b7a1079060d81d9dcc4f1d8c1bc1b98fc013d171069ac186177207294019509814e56a91226ac0ec1b065c932a05fd818f30feb87807aff71a8100cbc4e1be81a74063d9f9dee16f16f578dfbdfad7c18e01d3e6396e14e717200cb84ddbe41e230f1101efa7b75bb07c5e26e57ee063d41835061b57d46a81d3d6e0072a42e194a0173317006dcae3b65a815b663663500cac4d44d1bd81ca4353078801a641d9e81866061801b41ca6072881b8182c101dfc7692fc320069a03b594a015b416c2ab06dc61d358ec100ca04c44c9bcc1a81f967340cb6528041a818283221818e41b372d16a063d01b7c06ce1a807074d9f9dd12e060b8d952a05ad00075981c7e077e802e614410640740b9532805f8c18f0074c81830061a01864071f81c7a2fe00954250418bfb7c954a05c9d9e81b7600c81bac4a44a81f2f063c41f3106eec1cb10e307de08e4934c17b071e5ee03b614a0111d6e1d2811210087541041d2c0f07bd7407f01250054212041c744f7075801ac18200bf061fa1769d281854da3b041dfc2b3071f01b725ee070888f01c418b400be01f2d072c40258c88100a9435059e818a97fb074ec06e00ff2f50fe078b08b81f24063981f2606ec02e002a4c881068ac5bdeb15d0036e19c121ecc1d2e 0x41d78526074b959c1d3c074f802950d4187da53a044c188c1e68067900075d45ddce41e61073fc7a41826075f5a857c41bd9d81e791e6072a41da5074a41fe60798d3b65ca3b041df606a9826ff060640175674569483c81c716e506f840369061805d0dadcd85d44b8f078f90078a81ab82f406fc01db406a801cb60075216041df306a8c1aaf00ca870041e3e3bc06fa01d24075e1fd8182907f73f00db83304a241931064bc71e0073e41a41ca31e3ed8fa3b041e720ab742a09fc1e7e16e0ed82180402194841b8d632a04036189012e407176f3c192043133430d1e8005b01ef7069dc3cc1f85a42841cbb0a6079e4ea418fd0a0865a32b0579deb41b7413f2a4079880075a1cac1cab7e8075bc4078cc1aad2e906f94ba81c61070841ced32106ce45904e04e4033d1690759dca81cfa7350c1e3206ab0ba01be43b206ef818640618002e18d017aa0a0069d41e75072dc1f9ab4ba01c3f06ffc1ceb1372ff06cdc033d167073e01cf60676e1064e8186a733075b1ff40165727078c43d81ddd664073b41a46ddfd0353900b7544043841c6062206ec17bdad01a7400ce858c591c941d41ceb0671b57f2078bc3d1b662069bc1e651b2071d43f41cf507ec8d079c4be41a715e45ba069fc1a0192306485d98c069cc6063ddbb21f25968142732a075a1fe41bc1f7b2fea6c10b92701bd)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41d7a10186f7a5b8da53a041ca300a9503041b6a06df84f86d00076cc6d4eb1ddc537f07eb9c801d73075dc1abf20efc1fef7a007df01eaf5a2068941e636bf076edb062e4589e901e670c1be963606bc45841aeda96f53b041bf40618c4e18fc1ae400ea0ea9dd4df41e61062dc1fac6fe00a6534041fea1be57d071f818616403a80dbf05ac1b5e061e018b55c1e67077c5106bd41abd0658c197b136b75c94b041eaa12f2ea00e986bc1dad1b07716b906ae401d8c80157b079e01fa507e881ca8071d81970008753106e1b68ec16f20c1863076c9898d079b989c1bf20063210056dc306adc1d3373a1fd060e807ed0e106ae01cfa07ae0076b1a9079cc19f732907094d0659c1e75074ec2077d41daf06180182a0609c189f001da61a876a065a819f6072881f7f079d1ac81ab206094862224183f079a988c1dba06fb96d01ab475ca32a05cd81de1060db1db68ec106fe81de427f101ea20648ad71d9281fa94309041c2606fb807a26ae07095a982dd90a0106fa80075fc685aada801aad0c1f78071ed7eedd728ec1079896b01be6001d7d37607a843064f41e6b6a912c078c44e5b0628c1dff06abcb12372812077c0054303040370061b4dd01d315760097631041ab8601e32001d7973d37207685a957d41e6506cbc1d230730719c7b41e7d060a825c5078c4193906adc036d17a 0x46fc19e2071b80354c4c107bf407b4066b81caa0043210045c81daf07af403e5077b9ec87c175818a7077d81afa66b063d16819c41eba06cd0dc01c6c1e10f61c1b20081afc07ba81ce83bb072a01b24066901c365fc064b1de47a81865071c0186b06ca01c3800f90f987bdec41ee906cac1ce73ba1e2078ac377e07d84187e6e62320d96428041825070d9cf807af1ed1b96a7072941ce51b50658c1baf641a30b05fb5fb8dc01b68517420a046e403bf077ac18b37ac077a07a81af457a66b4018a1077c199418ee2ac077f01eb4441ce23a206ed0ed5ad9aec1bf606ff1d064c2c16f76f01eb0799c6a56a81afd070f5bb01ceb061e01afb00dca23059cc3b75ca2b041af35ba6e66e96fe0079859905d48281063eca8c00778cee4791e981aee57466528187b077a98fc18e82c1cbc3af06680d9446b46ec06db81b68076881d6896a532a041eaf069ac1c39081af776c5ef070a407a4071e81cba7f672b07bc0187106e899b45e00077801dbf7a31e1201ca71c18780779c1aeb63c063941eab57166206c94d841c3d1b20e77fb964a31b04282b072e0de01c7836106bc01bac0b742080401d04001064f86a42e1c420164a321a041b3c075801a64006eddf4ec02065dc1838060f418390789c1b63073075e41c3107a9d0940079a8ec5df06ec0260c84124e8c0254c84107ec41e78723) (cond (Nat.blt j 31) 0x41a4fb81c693bc17b064f4007885f90196607288f9c1c6c3e801f8c1b6706cece841965071f403f57e2067073e0a06ef8198fac1c681e16ea065f803f4077f1f8419418b6078c41981cf7241bbd06bbc1ebd00ca622041eb6066e81ce4141d01dbc07ba8286307890fa428690a19c61bf065f8197c065d9db9ba1c841b2e06cc01e7e1af07fc8307ea01c7863c06cd3fb618e410718ced97d0193706ae45d403f17be1fc063073883181c819b8076e81ee80a19418818b3078881cf406ee828610a19c41bd065f1db01b2c079f06b41e2e06bb01eba065d1bfd1981c7207b98ed01bf007ae0f9c267d06ad1b6a706cc1e9418ab071881c70628078e81b282f56fb00fc1ef41881ce100a6313044070066d81db807b982863060062c41e20073c81bb80a0fc28650064202046e8197976906ca41e791aa078ac1ae907adc19716fc06cac19776e307b8cec41bed07ad4f901c2d06fac7ec1ead06cbee3259681071b01c3e1700629c1ab45ef001df67b9077d47ddd062b81dfd078a5e072f4de01b2107b859c969c18fb67806cecddc1c731e80fd0818315d461b9c1b236ff6f606e841b7b72e075eddd41a7f6fb001df53ed1f6077d1ee01b206717018ad077f01ee05a667706ce8dd81c721e70fc741cbc00a931305fb01ced3ad1a906cc418f9072b4dd90a7fb4c42412c1b241437f57647f6 (cond (Nat.blt j 32) 0x107cdc1933175101cf3064e41ea107fb41ff807ddc1ee507a9c7d5abc2a41ce3063d01ea307ab42077ac1f6b062a5acdaa1ebc1fad07385fa801907fc068c81a7a068c02d4c86010c1de72c400c239390bc47fa33713a0a0a81a2c66f077a81de60f3060941ee21f2063bc1a78068b81e6a0ed76480419b3241f33a86f93b041cbe079f800c1ce90020a19800c91c18340b64218041cb407da81de20ed13407fc419a2079d801872324287f30a1bc1da90769c1de1076fc3b01ef7065f47ac1eff069c41a27a84f93b07b7ea1e81079e40110944bc00c28390020a0e804207ed22b07bd41b350720748c1ce33f63e3071063881e31541bff07b9cd1c5071c4183f25ed01b716373ab1bf06cdc1ca7071d41cad0c4d832590a016f670dbdaac1c6001facff81c01d213f42c5073841ef33e14c1bfd07b943060f56f55058c2c106e45ca81b3a062fc1e3a060a81c7072c72b00ff1fa41b418be078d4300cb961041ef006d073f8ef8806fd01e2c401be406bd01eb8067881cec341f01de407bc81bfa07b881cbe07ba0cf1fe5dbc1ca222d062d478469c30609c1ae41c03fa077ddf9c1e2622507bbc1b01cfd3bd1c1bf3073acc3c1ec19e10778c2a41ef106f8c1b2f6ab067d41c7f6fc07ddc3b61060106b88512f6f0066e040c1b3c6a50828273e31a43e8066d81c3c00fe1f941a81cfb341be1 0x10040832a75eb004076dc015930198015b257ec014422152886c100507ca00101fa70056002a19541003481d240031df940089062f40081930002079f8008531bc4006246d306389d81a51079a0183806c0a0cc1f206ea06391fa81cfc06095fc01fe87e87e70021c9d9eec01471ad005079c5df401442730e70060c1a330050a1a401818310749c019194218c86010044637b700307e9400c180da4009f077e400d0f51e40081ff30099d0f4182807991a701ff8064f8680f073f9dc06081eb2063fc1e7806789dc45a01fa0077d800799d26d0f152660609c193d17f008643104d073f1b84400b854004e843f81967064fc1f7d7ae079a41e7f063e969818a6062f81cf907e841f6b07bac1bf1070ed6ec500a92010569c1d64001823450e17262064e45eca073e5d9070fc06595eb01e670a0e82838069c418f8105e99f418a40cb541805e981cf67aa07ba16e01bb676cb83a056913b01d6f001e644b6cb5da3b0402dd4cc1008f1ff47450c81ee1))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1709 : CC8.value h 1709 = h 6 10 13 := CC8.value_turn h 6 10 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1709]
      cases h 11 13 14 <;> cases h 6 10 13 <;> decide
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
