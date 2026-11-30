import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,false),(666,false)],[(291,false)],[(1931,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42ea08601001a02e9c8601001c82e5c8601003f42e1c8601003e01d948601003e42e1c8201003d01d948201003d42e1c4201004bc03fb7101004b403b72d01004ac03b7290100900fdba50401c03b6e94100700edb950400ff00eda950400af0fd00dba920400ad0fb00dba900404803ae610101000cb984040000003f0429802ea610100d0a400ba9760400b800eb8740400b600db8700400b400cb8740400b200cb8720407c2c002e61cc101d0ae00b98710406c02a61c410039803b7190100380036a5941002f8036a58c1001b802ea5981001b002ea590100b00d98650402402e6184100900a97650402002e1d84100600a87650401050098765040000000f04000007c100987630400ac00edc540400a600da9530405802ea558101400ba95404006800b875604006600b875404006400b87520407c02dd950101d00a76500406c021d9401001d0036a5141001c8036a50c100000023c100ba9460405402e1d10101000765460403801d9510100c007654204006500da93504006300da9330402402e1cd8100700b8732040000002f0401d94d8100000037c100b8722040600250c88101600943200405001d0c8010120064320040400150c88100b009321304024018c8541006005210104010010840c10000001fc100000cf0400c840c10000002bc1000009f040000005f04000013c1 (cond (Nat.blt j 2) 0x10edc6580402230ba965804017b0ba86580402320ed76580402300ec765804022e0eb765804022c0cb765804022a1740ba76580402670edca480402650edc84804016c1f10ba98480401ef0ba97480402230eb87480402210cb87480401630ba87480402390edc6480401e50ba964804013d0ba86480401e10ba95480401390ba85480401660b975480401f10b875480401ec0b765480402290edca380402270edc93804012e1b30ba98380401b10ba97380401e50cb87380401ad0ba96380401ab0ba95380401bc0b765380401221a70ba98280401a50ba97280401b90fb87280401b70eb87280401b50cb87280400f70ba872804017b0ba96280400f30ba86280401770ba95280400f20ba75280401a90b875280401a40b7652804016f0ba94280401a30b8742804017e07654280401690ba93280400e10ba83280400e20ba73280400ec0b973280401770b8732804017207653280401ac0ba43280401aa0b943280401a80b843280401a60c743280401a40b743280401a20b643280401a0086432804017e076432804017c0d5432804017a0b54328040178085432804017607543280401250ba97180401390eb87180401370cb87180400ff0ba96180400fd0ba95180401310b875180400f90ba94180400710ba841804012b0b874180401290b8731804012407653180400ef0ba9218040067 0x4037bd6521090403799652109040377da42109040375d942109040373c942109040371136984210904036f974210904036d964210904036b954210904036936afe32109040367368fd32109040365366ed32109040363364fc32109040361362dc3210904033f360db3210904033d33eda3210904033b33cca3210904033933af932109040337338e932109040335336d932109040333334c932109040331332a932109040085f8032e32f131983210904032c32d973210904032a32bf632109040328329e632109040326327d632109040324325c6321090403223239632109040320321f5321090402fe2ffe5321090402fc2fdd5321090402fa2fbc5321090402f82f995321090402f62f765321090402fb0fedcb80402f90fedca80402f70fedc880402f50edca880402f30edc9880401fa0fea9880401f80fca9880401f60eca9880401f42790eba9880402e90fedc780402e70edcb780402e50edca780401fa0fcb9780402e10edc8780402a30feb8780402a10fdb87804027f0edb87804027d0fcb87804027b0ecb8780402790dcb8780402b30edca680402b10edc9680402af0edc8680402ad0fedc580402ab0edcb580402a90edca580402a70edc9580402a50edc8580401ac2310ba98580402a10edc75804022d0ba97580402610eb875804023f0cb87580401a10ba8758040277)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x50a7661d52410109f261d5241012c7fb2e8e41012b3fb6a4e41005e7fb6a0e41012af72e98e410129bf6a58e4101293b6a58e4100fdd28b6a5d8e4100fdb721d8e4100fd36a1d8e4100fcb2a1d8e4100fc0fc7661d8e41011e3f6a54e41011dbb6a54e41011d36a5d4e41011cb6a594e4100f8f66194e4100f8726194e41011bf72e90e41011abf6a50e41011a3b6a50e4100ef7661d0e41011936a590e4100ee0ee661d90e41011836a550e410078366150e4100ece61d50e4100eb661950e41010e3b6a50a41010db6a550a41010d3fb6a4241010cbf6a58241010c3b6a5824100e8d0bb6a5d824100e8baa1d824100e836a1d824100df8dff661d82410109bf6a5424101093b6a542410108b6a594241010836a59024100ffb6a55024100dbe6195024100febf6a4c24100fe3b6a4c24100fdb6a58c24100d9f6618c24100da0da661d8c24100fc36a54c24100d866194c24100fb36a50c24100fab6a50424100f93b64c424100f88f9b6a4c424100f80cee61cc424100efbb58c424100ef2594c424100ee8682610c424100ee2590c424100eda190c424100ed1950c424100ecfb648424100ec77248424100ebcecb6a48424100eb4c9e61c8424100eafb588424100ea76988424100e9f6588424100e94bee6188424100e8f6548424100e872548424100dfc4926148424100df65d484241 0x405e4a95d32b0405e2a94d32b0405e1cbd432a0405bfa8d432a040533987c32b04033c985c32b0402a8b5c832a04056886ba92a04056665ba92a0402a275b832a040523865942b040524525876932b040523875932b0404fd865932b0404ff874932b0404f9864932b040326854932b0404f9879652a040362849652a0404f5879642a0402fe859642a0404f1879632a0402fa859632a040338849632a0404eb879532a0405734e9879432a040571759432a04056f659432a04056d758432a04056b658432a0404bf875931b0404b9864931b040326849631a0404b9879621a0404b7879521a0404b5879421a0404ee53921ba90a040537721a90b040535536321a90b040533721960b040531532321960b04052f530321950b04052d33c821940b04052b33a821930b040529721930b040527621930b040525521930b040523421930b040521218530a0404ff521760b0404fd421760b0404fb4fc321760b0404e14f9217650a0404f7217540a0404f5217630a0404f3217530a0404f1217430a0404ef4f0321650b0404ec531640b0404eb521640b0404e9521630b0404e7421630b0404e5216430a0404e3421530b0404e1215430a0404374e2fda97690404354e0eda9769040433dca9769040432dca87690404bafeda95904042d4b8da9764904042c42dd9876490404b4da97549040) (cond (Nat.blt j 6) 0x1019cb21f65ac1019c2a1f65ac1019baa1f25ac1019b21f2a5a8101bd2a5f596c1019a661f596c10199e61f196c101a821aea568101bc1d7b712810129a9db652c1018fe61f592c1018f21db292c1012829db252c1019d21aea5281019c9daea5281019c1d6ea5281019b996ea5281018c21daa52c1018be1d6592c1018b18b61da552c1018ae1e59528101acb6a7f8ec100fabaebf4ec101abb6a7f0ec100defaa3e4ec100de76a3e4ec101aa36a7d8ec101a9b6a7d4ec101a9f2ebb4ec101a8b6a7b4ec100dbf2a3b4ec100db76a3a4ec1019f36a798ec1019eb6a794ec1019f363b70e8100d96a3b64e81019d2a5f70ec1019caa5b70ec1019c2a5770ec1019baa5370ec100cef2a364ec10109a9db64ec1019a2a5764ec1015b2e5364ec101992a5f58ec1016e661f58ec101982a5758ec100f8261758ec1018f2a5358ec1016c661f54ec1018e2a5b54ec1018daa5354ec1018d2a7594e8100fba9db24ec10169a1db24ec10169661f14ec1016fa1aea4e81016f1daea4e81016ea16ea4e81016e1d6ea4e81016d996ea4e81016d1d2ea4e81016c992ea4e81016c152ea4e81015ca1daa4ec1015c61d658ec1015be1d258ec100de215258ec10159e19254ec1015a15a61da50ec10159e1e594e8100ec212594e81017b36a78cac1017aaa5f4cac1014fe61f4cac10179aa5b4cac1 0x4c3d8d07acae4db42e58860167b2324222e600d6425041885011d8899ded7f4025d8c4100d9634046d07629cb7d64b0403590dc14a1588c372dd924167462c2b5ed6430904073a5ec5703290ad37d06000ed96504aa0a999c57dc2e1086012ad1ea134cac1ed9630904f858f88fc02074ab67724788a2c3fb64e012c4dd54675fe1003658c011a8569376a87d63b04a857c0047924a2c00feda880510feda78052919c03fb2ca011ba0fecb7805290aec857a46a5ea1c03650dc1cbd932a044b4e2d0f55817d05fd1cb65ba4ec10b76328072df65ac1011f8ad56808cafed9a051ed0e803b64d415ba429572a7f8ec126442463b1fe2565395b31e826ad94e32b042dd08601cb7d94b0404774a12ae57956d43d5bd2060fca87806a1f64ec14325b33b2a7b4ec123d421634a87d32b0400fb0e742f3ff5b0ca8d32b04a62b238011c0a9d5990d96c91b98e83fb29a010feca78043fb2a201ca7d53b0729f58ec1ca7d93b04a8d1810d909d5d13a96c96a07b47946cf72994e41dca93090402a58c41dca94390772a58e415772b257d4e9dca7549042e995201232654932b041d50860101cdfb2ff6ac1011b3affb6a81018d36ffb6a8101cc72ffb6a810119baff72a81018c36ffb6681018d7b3ea6281018cf2fea6281018c72faa6281019e2a1fb5ac101c92e3b71a8101c8adfb71a81))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x16ae06c01ec01c0516e75b864a04fbc9a50fcd9dbe09ed6f0ba86d32b04d882e188601017d5ef5aac766f4c5076421804a857dbaa194e41a86d53b059e149804b4542931b04cf445f422f43301edda95ab56c57bc3b0fa03b56cd2cb6a190e410b864280400fcb75805e883f2dce017be0fcb72805f8959d4f530f807c79390e888d07886e8da99952d13f53cda9d0d803b54d4100ed635059b4a80ef32e3b56c1cb8ed6b04ea1f0b85418042e1952015a5654931b04007953f5352c3c13f4663d7dec428837563ec2f66651b24eb0a0064cb7ed6b05a27d2796be65e998e01bcbcc000d9431048cd9a1adb72e502412e0001d470744f87b84b74b506f1a500d9435041c72e3652c10a106e66666aa84d63b047d03faa12015b43bf06d2ed63c013cdafc1c8300feda404a4fc01ba481538cd917fd6d460740d2d12b87b05ab2f6a1e81018bc8e0fb82dd886012bb017a49a8ed12e4ac05a18b400706fb6590e4166500c857b9b89ab17d8ad4aacfa4ec58a879579929c19005bf4e96b50672200680650647d2a0b243fb662013b72e163017d4b606b3c60098631049909a02e18ca016a85ecb8fed6a04276f62160af0032563e3750f32e7500a96ed3b04f8d1c4b847c5a9004a00c1a11c122302f72e58e411807793e4338dcb76390772dd4e4153f5f52282e80b752180404ad79f2adf2a5a81 (cond (Nat.blt j 9) 0x47adbb8e94294c948bd680cc509db88e858e83fb6d6010cb8648043b42842d32ffb6281eda8639045c72ff6a2810b54218047ced7619281538d86e32b0400fedb38054fc3fb6de015a95eb0fcb32804e7a00b80a46380a206194cb42f10dcfedb886fc7859b18b9c882f81cc26e84a722537957e16a32b1694290aa6ba2f537776c017a5dfc2dd8dc28c186432c4361be7210bb3fa66b0bd0725795bf0e87e20ba6328042806fdca03f2dd20156856456236a27c27e1feda6e93b051dc3f2d92010fcb548072f6a1a81cbda65a059fa192a4ec1654a93b055eadf61928107f6e7865d93b0407a05b35bd57b0f70aa0feda58043fb69a010f607d075074073060d802e9c881060c0bf41c4e0a2a7d932a04692dd7652c133b3396f06f8dcb95090772e58241a54d93b05f99eb82e9502011559003658d41702b2a1b64ec16365f827346b56c1306baa65d93b040180258c8810e526e3726371ea1764ec127356a1c93c02f07e65ad52a47a0f24fa0fb0fea878048cbd963a0402590dc12e51a753653436d6eaed96509049a09b98c559403594d41a85e63b0480b853280402e857b5a55350a430036a58412214632730b453a0aa6ac4abed96539042e594a0100d652504dab2e3596c10b8521806a1758ac16262af0c02a591413ee46636a01d6e592812b20fb366017f04dcb8649072e365ac1 0x1062edb6539056bc8f49a5e9ba5950e411e306b06c06e01d894850e5c98fb5f909fd7e0e9528dcd0fc5f98dbdaa98884c9ac8e9d2c48e5cf0fcc3ccdcc9f57b8dfd1d5cc0fbdaa19c03b44f43c44901cc78c7903150860123ac5d864a043e81d41c96ac99405e55ff63d3dfcc4bd0d9bdd79c32dcca017f4630063a018e05e15bb3e353f4bd277db8e93b076dfa4ec14ef0cb8328043f6dd2010fdb75805cadbdcbb88c8ba8036549415f476a77a0c75328072e3656c1c7da85a042ca152a4ec1d85e93b071f615281017c5f481a419c6e9fa4485a851062ec18b35b45b05ae3b63b45324b02be26a4e44b8228b7da86a05bb8182d6fe6ec6b476a0725ec00d962505785ce41aad9764ec1865a93b041a86704a0395d574d86e93b04182df6196817832dd5201547632a0405e81b10f85fa0b32b36a6668748632a05d618ca810cb74280432dd4a012b91fdb7da65a05cd5d94198a2f597a4ec13005c6a8fe1b957843c5ee43fb6da015f27204bf23d23b2353ab5b65ac56f7a272a36333d36546143346f6f27fd6ee6666fa3af3ad0a03b17a4b65d32b04c0aab86d32b059f18f9d618868132c0cb75180431d086011f417d17c17bc7d654a0432d95201eda6539072ffb5a81cbfda6a075978cac11fa56000a17d6f44b33eb6b837f7762315aa3374356e63a377832163c5b40e4664339463)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x13b83b43aa0af0a60d8621804a8403b619412290b32280ae01998722b1766f6159e0192862962342b4295253332bf53952d7640628dd899898e1ec080e13392838c1e8444036d94810a400edb65040108a10a14d9d858fdeb58999d5880af198c5cdbcccc10994a9cfd8d451c1dc192552227a7bd0e500fedb4041838064b168ddc01d1ba1c997f588403fb6d816656af18712c205f04e49297a16f0188b061501e4e981e006606646726ae67c58d22722d1706f030192a0648988d7fd7f57ed09508d6853fccb4ae54cd49c9ddcf8187d76e73c7246e67ba63c0726323377aa0c76328042e83fad9201c7da86a042e8f0bf07107c200372e041cb8d93b0449803f6e1411751320b865280761be4ec15bf5b3671f6196815ca06f37c06e01bd1ad8e32107007107207332b26f3277a87b806007d0b92806712c182746a7396351fc16500fedb004b2216667745332b12af2793ff62a6205bf7f63b73b133f3b94b54a74e3766061c5d89db908d08765b8cac14247f70ba6218051375da6e32b05bbdac43fad960137f37b00edb67041d41b031d4860107a267c7da65a041d07bd952a4ac1018ad9a5b06085ffc03b6e1c146113a72e31da94a4a9ca94fd4fcd8817d9fb1dd0eb4e9cebd2ad1f52e5cf018676b03f90ea7ee37725aa99b032e196010cb821804dcc036e1941db8e96b076e38cac1 0x10c8652804df8cc3b67d4ec17a22a1964d53b041c418400716ec7f67207e6063a4197063f4ad63b0cb84280595b8b8ed94a049f5bd81b803fae941fea93090425b917e4e543101ded463e069001adf810e418c182006385d98bb5fd948418aa6f600dcb82049c5491be418e24280cb854805f2770680dce902751a52744e5da6530904006726e6f67707bc060e93f418a66f2065919a45c56cc02a591c1536fed963905094bcd2ec0299514146616e174cac13e11dddb23b65681954d32b04063a6382fe1ea85ba32a043faa52010c8521807a9bf4ec1c8ea65a04069f9419397b376972b2662655323aa5a8128186813fb64c2411c800d9655058c57cc47b401646e0704707b3a6d952a06a57b4ec1fed9539058b723b65a81964d32b0406bd6bf064b58ca9974cac16296272eda65ed3b07aa7f4ec1232ffa9a810bf0139ff6994e416fb23523600906c2a9061fdbd0efc2c4ab5eb9ae018a17b4064998ad2fc18abcbeda6a05be442352340c86548042e85188d52ed5bd3c596e8ca817a3060d518001418a77346b4061f52ed7dd18432190a0156cc8eda6a048c43fb21e01019f99b0d2cc23106188183e4a317c7701deb15acba4b9cac50dd9898e17dc182e0cb721804fb8fa0ddb6df8cac13ef4eb4bd0609018734f977c7786f05ab0fed87805e8d0e10d81ed0e8182d0683b67276e9061) (cond (Nat.blt j 13) 0x13e837a06c0c8632805fb0bac1b02f02b000bc474063ad9f032e14a0100b865104182f4aa7a5061955c018f97656303e65386fd5e0db6543904186e066c01862db86539058b14d05c87d11d000b7061895b418f676206e060b11fcaf95c419b64a72297667a27e0064bc19b46b90625af62d3e32e56fa0b6061b0e064e588d69d1dcd954b480dac4414dd41ef21bb52c1078061e41b96d11d11e8d80b8d4b80060a92958ac18a84314354b54b952f52d5b347901ab9ab003b50d4157217b52c1727061f41df69950e4107700183b73f0f30dded1983b8032195010c1cc00ae564063b5ce419ab6b013c29aa0db000ad060e158c18ec7386294906634a985ba62a042a5d72192810635234692b8002a9ffd1e8ed9bb51e0183f06489ce5688ae02a43b41835560063a5cd418402a50c4157f774061f019a66ab061f92060c860ba4218052b002a509c14276376a1009621104836406e86ba32a04a00291dd5ecc1879065d3fb650e415f9065c419be66b6755fb86ba42a04025904411d69d3fc18b0101c01a65974cac1a94ed3b059e400c864180432188601113d80065c818680618365950e41db86439041a01d800787697a14320608d4b801d508c12a3065b8a881c41d5e406cd3cc00760b97eb43e063b1d850b03f9dc5c9418ee0608419752f82fa2f6060ec62a3300194c8416b86b4 0x7727d96c1ec9f65b0418b9068e8193f06297aff7228147b3bf0feb7280418ef6bab7ec94a0418b25358ec1004b418b8068b1d88195d981841860281a0032a4cc128bdc9f63b04d85ec8012a73b0604760ec8548043b20ca01062cc1a2773d06076171eb43b21ca01dc8f63b0721758ec14f322d427060e2e32a56817f2a758ec1b8ed95a04ce1ea4012173a227060e0dbc1826061c15062b01a2073664183a371cbed98a05da564680b753280418ec46b060d1cd803994d4156e4c187763e3b8c87e65b04477c2e722becfda8a04892a1758ec101198182f18ff0182db7ca95a054ca9e63b06a3b6568100eca86040749532a05388187b06484186b0fc8728050f4e854a4032a1cc100fca840418b053f67bfca930906df2a5281729431a0599000ed061e168c192c778067b019650618818327b877c2419fe0096321040258c8c172472053b06190025909413a4ed9f63b058a4dccbdd0ec18b60e87324354b70a13ebb85d63b05fec3214ca01954d63b0429400e5064b0183a4b57b0061c15ec19247706613d1f418f41419b563b3f12818d58dca04a8036e59c15ea5ec061e45f83b659201066e8186c0065436051f88847f807e42d1e418f06a11c8064ddef0186c63d36336706298186a0c5ec0261904147c1ff1fc002fc18344a776e064dd5d418fe76a066f88061d1c89bfae1b54ec1)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x157a122720516430a0588c01d44081066f56a1492a5b0cac17a177f0eca978042bb293b4ec100fd93504dbae1b292c1ecfd98a07b2bf4ec12bb0ec8658061b28ca810159939819ab5ea007521204e5f16ef00965220418f9005ed4bcf007632004192d0ae067941925069dc1a7900d96310403698c410ed6328057062f94fc2e58ca010ca63280419f506390187a060f019a2063b003718cc1749632a05d658ca815b857e3418f9063cffb5942416b12697e24bb3ff4b947f7f006f064c16fdee828c1cdb9c1e42911cdbedca54c681064f578a1d6992c1dca6409040063e1ba4289e996f418e66ad34193c0c196e092fc016c063ddba1e94c064ec025cc441065b01832069a9e8028d0941a7c0a00a206a880258c4417a50a007e7b32cfd01a30068b818eb060dc9c91b81ac3b2dd601754961b05d5258ec15392b3064c11b6a1f18ec132a7b706407885ca94a06d72a52810648c18250fecb58052b480680ec874804067543f5a5063c8016077500f653505de0995de803194d417a75ae073062dd9f818e9068f41d81d01c8192b061dc18753b04f43ae3ac7b1007532005e062b01862063c1d5321f58ec1150f81a54a880638c1a64065a403fb2d014a53e93001d08481063e5b92dfb6528106c72343f062f8006e4a4061b5dc5dcc18e387ca95a04b548fdea2a1718ec1003254ca01061522 (cond (Nat.blt j 16) 0x419ee06aec4a41af27f75473e3182b43455c5fbdfb41c45069066e9bcdc07542f87ca32a04c0018e073f4e37f16018643fc06adc19747b532257b5e5067b01a757a931bc420b1442c006ae062fc81c93ed29fa90b2a5bf4ec1007c01a741ac42e0f1379007bc28c197007e062f1ced2fdfb5406180fe01ab37b12fe577069cc6adaac197a3f65e1062e019e806ad41a711235a36b76b30f0ebfda8a043fadd60121e8c66eb082acb0aa03fb298e410f087ca62a043b21d6010002590c816612f873d00d91d6588681b76ed3b05581ef805a9298edef5d65086815620078418a8075065881c018ae72d4b17bf1818323ea06a95e8cbc01a6517d67d5b3064c03d55d419ee3c025c84c162a7706a86a485ca92a0438018a06a10b90e407db5c874a041ed5e1cd02958e18d9af1d6590a8102a1f0cac16a1067a189400fec988041df25bb4ec1b5c964a0401b60629c1a3a064941a83a8196173206ad55a99a15b16c199918018292e76f86b4fed96490403724dc16260b57b25dc8090c19e10076212057f58b548dca40061d41975065dc806684193d5a257212a728628526430a058ac35b3719520a0419e50158ccb438c193a06ab1ec41aaea95c32b054b097a87a628bb76ca4b04b3772e730d38f00186f065bc187d0098651042fc193606aa1eb41aaa066881928009651204f62038ce819b7 0x1265065a819b4062b83ac3e41b81a32065f8762d0f00f35ad06db41a76069c819b8067b059dca58c28167006ab53c96bbfb58c241feb960905ac04cf5950c241b7ed65a040068065e17d419300659019ae7ab0065303041911ac60096542053ac2e595201065bc1a3b0678c1963749652a041aa46b1b96ed3b04a060d16e005f7529060dde9419e44605ef06aec5b769950a41495098c2c16ad3e741d8c6060c4182f3e1062b07f030aa0b22ceb8ca65a040066880261484163636306896e3a99681001937068856c18d1d25486810699801d04081719420a0565af0095412041a290018f0066e10d002e6144133b0b95218056a418252729bb4ec1b7ca65a0402285be7740065425059f42ac1a343b74f7060959530cac1478061e5790193b06aa8789b884e81939182844b848c3c0cd418ab116832174cac1a85d32b044943f0fb84a40137066b81b2006095ff5feceb534613ed0a343d85ca32a043e80221dc95429053c1ff81aa41bc42900ca963041870fdc963906a170cac143332c06292e3b256810fb0651bc7f60018ec06bc819e06f906cd99cd9dd6fc19a4068a15058c2c107e662729541a059bdcf41f819760018e9062fc2b01af3754932b0418819780a67630c02d950412b4066dd9b9bd1a0018bc0a9065d829018e27614e57f36818663fe07006ae5edcc915f419a05e716d3fc)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x69f250a8122dfdc943904195390193500ab49d819419138c1934012c92d1ba01a310019ae1818f463f13f132068f06fc197c06706cb41b2976b57977973900a975505bd018a81ac069dc1ab706ad5eb07e99aa1e98ca81671a97c32b05880026150416fd0648018a107e07b07200196913a140261d44163b2c19760617f172f7334f366d069c81941ab21296f3061a57bc019509c1068ac01d90881004d81b660688c2065cde7ee7b666c6e23b100a858d41a220076520041b6c065cc1969065b41b66134068ac1b7f1ddc08269145d529803258c41063c13a59965c32b05090187c4e000dc6350401307ec46a1b042e484d10885f5fa8027b0689802594d41009630305f841b7826212d7e94677691ad62f31cadca5dfc18ec17adc96539048111f90a8e4e41304620ecb72804ff418fc4fb06dfd26677ed6f506a998bc196a0f8da86309045ec0067d04a418f60639a9d7252c14be067ad9937250c2416f106a8908d8ad3dc196634fe4ab8ea96a047cc7d0186c0069419fc06b8c19e4063e03add4a016604f47e66ee069fd8a03ae19601145911d474a5009b819f906db48dc025950c11a1068e87d325950e4176e06bd8192116d16e32a5a81b8ed96a044fd1c018f1fdc9309051fc0068d5dc0193b067cdec03f1ee10d8fb8ea72a18c241062e11b4fe44c50c418ec16cdc863090439c0 0x41ba2348b81aa506fe5ab81c35772063201b2706c8c6141a7f57c0639818e473606afc0325914100d984504036591412e00631f84a91af01aa8976e088a81aa17ee5ea063d04ec196706b4a843b5323b3713c418ee002dd90a014727f457c76e061a802f3181a7e061bc1bf26a716173d729062adedcaf0183b0aa1264361276efb7ed96a042dd906017f157976b0619c0067853f01b7e066dc3062c9d98015084810c06be63e06bedce0006dd42e994a01069bc8801a77061a00250c4c10c197e06047d0a13732fe7f3075431805da15b818600329950e41a65c94b05d9418b3060f41a6c00b999f07e81a7106f941af50e75218045a51d59f5ae41aee06eb419b843731ddddd54ed5a4193800dc437041bb4060e818e22621e514032a50c14eb5819344f9a86c32b041969081e41c498c99018bc00fe4fecf73b0159018367b8066cc1ba81f4069ac1bbd063883b2a5a0147107552b4a93f70659023f9739421287905800066c4313f160c86d32b044f418b501ed07853d8fd6a53f4ec1062cc02ba066b41b620699418364284e61ee77006ec41aa74e70754108041a7e26006e7310ba642804446a06e5243f93fb064f72fb6a281dc86439052804dc6edff9eb9bc81a3b00ad4196a76b06ed06a8a065a019360649b299042414feca86439042e1906010eda8780456e56ed06ae2a3650a81) (cond (Nat.blt j 20) 0x17f66f8332a65c32b052b32e369ac1067c43d0032e1941b8eda6a0419bb42d970cac10698819e20eb654805bd3aff71a8152ec65d32b06df195281002070c41a6f6ec069b47a83c97903ec186a5a4070ac1abd068f5de01b7f4f46f8722063e83f46e8193006d85ab80067e1ba47a46f01ae626906b801c32064dc2c02060943c42adfd5efd88c2c41a6c77f06be819333b806d881b60060cdbf5be5aec2b9ab4599eb419ae064bc192d3f317c1651b556f16216d002bc19dba01be206ca41a25067ed5801941b6306f6ec06fe81b2d0688419fd0689db1733f25c462800a94250419310638ea530cac12ad4e44b000cc41bf7067f819fa6e906891806aa87949941abc7e76e55b946d093fd2bdfd5fddda41ec19a2061e54dd5f47b85a47bc8d80330068841bf6067f53067e41aa906ee09901abb7e6070bd388d5784ff00eda82041e419ea2841631f5162feca939057888e4192a166173574065fc7fbf72a4e4100cb1f881c2b6d5c2dfb69a812f400dc961069934cac1761573b5ca64a04d881979ca6d32b04006ec019ef06fb01920063f93e068d5ebfd98a044e401f9965dc3b04a901921063f418fb0a61684fdca9fd3b0548faff2a281ec9fd3b044d2dfb25a8100bf88c81aa97b44631b606853c56600d9653049fbfb594e41063d14f0bc32ffaa2810019fd2fa06ea01a69068a41a73 0x12be06cd4186006fa41a35072a504e67663c19a40668803b60d4157b2264d4201bb81d3d84fc1a06068c16fc03f70d41964dc3b06d9770ec1ebfd96a041b0013313b37136e06c841960008081bb206cb81ca0065ec307288197d57506f071f12fdcfc1ab406e74187306af8adc18756132a4067d01894d57bd5b41a282a8494001b2d071fc197a00fda3504197b06d06c061c41c295ac2272b50668dce53b84dd5ec2804068a178ee3b29a8100dc63704184197d018c0de4194aebfca6a0467c197b001abd37c068071d52e1ce019c186c0709169d606c9c183206eec1a27071ec03660c41200324c881065e0197600dc9350699770ec166a66262c068dc19eb06bd43b619201061ac193500db8670538c1ba54236dd067f7aff69a8100dd01801c6d4b07c186406a8cd91cc01aa506ff15fce06abc1afd2a806bfc182a964c32b041a28501ba606e881cac3055251295bf4e0067e372194e41da86539043b2192010ba53a275062e0183a7aa06bb4036f060941c6e264381a2c0688819e0a54c32b0729944241ca86539043b6952010b86518044842f8ce1e90036a544106b980501c614a47244c02594cc1060dc9ec1af2071981a6e067b83ae192017200fc47c53b23b067950155f02ebf7194e41fdc953905df81a7164c952a040dca95390559c1abe77b00d80c2c183006fa15ac9d01aeb))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x451f600edb8004e4f5401873061941bb0070d11ac19fb87d632a054f03b61d20106a912a83bd7e8006e068d50903b54ca01072f403714cc106edd076033c071d01bf306dd43ae0ca0187c531a0419b206a943adc8601c8db65a0723699681b7c532a07b6fe5ac1653a90b041a7906a941838cb8d63b06e354ca8143c0177c180a3f7714071fc1b3e068d12f53c99dc1bba070c81b3406bd81aaa067ee99324ec10eda328043b69920127d00d6531041ba8068ea9b654e81a4c953a07fb654241fdc9509046998941a7600306e940299065ec0381cbe01106cb003e60d4100f5003e50d4100f494f00381b2700d9835040341b2300c3803250d4100b3002a50d4100a1daec028196e00a7eb0097ec0080678401c19e20060678c01419e40040679400c1ce1002073a803b406cfdda01cb3064c0ba09a08ec1b67281bb706da440739c19f9067dc19f315ba0d899801a2706de4906b8cd8c353a16a16b2a91c1a3bdc9f53b057a403b21c1b3d064b8806ed40254c4c106d981ce40095435058f01b756fe06b84b901caf067bccf9d909908dc1b63067cdae0ac59b019f506bed3baa1b14ec1068832a754ec15605fa578068ccacf21b54ec1780081b61067bdd809808cc1b3f6fe6b6063b1dd1fc81bb9001dc1b34076065081827065fc18fd06af8006bacea81d4187a06ae41901d8ba41ca3 0x106be01d2706ef01aac070b01d297b17af071901bae085421804f654c93b06a3b596814f906d941baf4fc62626eca6d93b0403298cc106b9771be4ec1a87c93b06a1724ec16a757357906be01a88fc00b04700b60b80ba06d85606acc1c25067c803654c017696e300f9535041cf606ed41aab534601b7d6ee070c5e901ce6073901b3906bf53d13d9bc81c3b1e99364ec1062da6f93b055a46d7b5be4ec1679676068f51a995364ec1677c8ed65a04e21085e8c00a80ae4680b2072f81b334ee4f06ec070d41ce07a63ac2119d1981976edaf93b0418711402a1940106d5344be0db654804ff41addfc1af00628ee368ca814a80028c2b41cb906cb93a53adb9c1c307a7072ec1ae806bd019d4bc3214c60119df073fa002842ac1cb706cb139d3a5b941c2e7a5072e41ae606bc0e97b2fe5ac1ecbf95b07b23e5ac14f10cb5428054ad5218ca810603340028c2950ec281dc41ba2069e0dfd4d81943073dc1977dca9509041ac7c1a990a41ae9439668002841a6a07143907f0a376f06e801a760d863280403e58d41ed8f96b043b60ca0100d8531041ce206ddc1a6707391db035d8ca01ed7f96b043b5cca0100d7531041cb84f652b06c841cf006de41b63069dc1be5394e02e94ca01754d419b1073a7b57e52c100da5330403698cc100dc651041bf200eda540403fb6941064dfa9be4ec1) (cond (Nat.blt j 24) 0x106eb01be006be16d82942916842981b17c41cf406dd81b3a06d98184b0da6528043b699601b8da65a041a7e073cc19e60725e70640638803728cc185da32a04ab8ad43b61520166506dd81e94edbec01d5090106e84d4c1ce10c02dd5041571071c81aa3441c3a003f06acbd48401920001cfe0f14b10f400ba86205600da865041d3f25ccc3066f46945d07fc9801b78875a92b0400f50ed0f74ad0f31c1da846a075ddd52a4ec1730481c9e7a6075b1f881bf306ba41d41d81ddcb01c6f062d990ea42c1064a42e94860163a00a7527054bc18b106dc83b61d601072d45b470620039c3c03c43bd29c3b41b41aea070f299724ec106ce4c06fb568575bc06c948f187a006ee5ef01ae306f070071074d9ca01c7306efd5d01c2f069e978866e816b2019b4060170062c02b41c6567b094ac1bb1003be1d6a4ec1063c21d2a4ec1072c01fe1f68ca81003ac3a439defc5a01cf306ea01b285260eb7428045ab19764ec106eb059ff72a4241dcaf93b0418a764ca32a0400e50bb0e30e406f895d8c5b106cd81841abe070c01d2906ef81aae070b81d2306ae15841b6c06ea9bec1c3e7b13d5e07906c01a6d0698430606a853975ba64a045cd8a8652006bac1b672400e34790b90e10e20bf06da81d217c1abc070b95d86b81a3f06ea1be41c3c347881a6b6a406f801ab653f06e3d5d0a5af 0x106f9b1f6e1a8152f00db83305edfb63e4ec172cc7ed86a043fb1d601004075a002ea19810020769401381624f813c165160778072ede075f01a2a6c19f6068a1a617dcee01968070ec1a3806cac1cab061a81b6159765e881ce5061901c2d249a17e10c92dc2075c01ba74f7726013dc4e84dc4fc5901b2816113413b75a5f60659c1a37075ed93b7070e81b2a072a8186906d81ddc1cba067d587a1073901863070b01a292099d7dd7fd200a95250567e25f8fea960906e3aa56810f406deee32a4e81b8c965a056fdc960905c9c012413013d4f013813413a581d7448ec01c3306c8c1ca3069b904d7bc1960068c0186206ce4e3d1060e0fcadfb656810eb731805db81cb1067b1de01cbb060e892819fe00a96030402a58dc16e5241b3d403b2a4e01b7ca93a041b69101b796b45603effeca609057c4f8617298e810139c49c4d03ec4ac4bc4c4d075ac93a7070a81afa071e8a5e6064dc1a27060e41b30009532004032549411aa1f256c106cd4825af5d901ca706789db81cb1060c00254c88100d953507fb658241067c419f322b6ef4794e07fb4a03fb004a04a44904a84801d6400d963704dfc1c2206bc81c7206e9819ef00a96350419f006fdc1bab06ea4de1adc1b48a01ca706cbf72a5824187ca93a04de4bd0de8f8400fb4bb12112312573b071f9fc41d690758c1c22)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x47066f95d401bd5731b9062dd984a0bb63f06a844b4d065f4b006a01ba35721b81b21bc07b072e41baf601c6d062a95fdbe01a45c803fae141e86f93b05a6c1c610739c3b2a1e0106c855c0b2bf069f44a41979065d6df68ca81cbda32a043b6dd6010ecb21805fbc1d38062bc3b6d5201b5da32a04457ccbe865a041b2e0cb52180401b0062917941a6e6315f9001be01a51af06dd46ac6b41c607e7074a818a74f87fb0628c036a0d417fc66000eda81041b65072f81c74070db1faa1a8106bf0184372c067cbed86a041857d01d2e069a401aa1a61a01a8066061f9dbbb2be4ec10ecb65804fdadb28ca817e10eb6218041d291e8069918e5d9c01a31a51a163606de1ca81c34729060cc18a1ebfda7a05ad9fc8006216f53906da85c468c5fd0139eb8f94b041cf30db832807b6fe62c1071f41b736bc1200709c03b72c0106fc01bb43fb1fadfe5ac1071bdc88187aebfa87a06a1be4ec1a84f93b041c24b5ca84a041a38073e40179605d41c28256b9588ec2df21968106bd3b23e4ec100eb754043ad48601062d40145c85c13174078ad4efae3e4ec1eb7f93b041ba72ba07086df2a1a815a6001b3716616e1703d4985b01d7c06ed55dd7815a4032e19010cb8628041bff008632104183b7a5530073a01865061c57c219364ec106aa81b69072dc18605b5068a88e5d72d9281 0x1072a8006f896c81d2906d901bdcb8c896cc1ae0065066f001f61fb1f95b11f7178073e81bf80759818a7071b01c30118c01e63074b02ac1b6b074d01cec72f066a41ab9075e828aa1364ec10a00eda86804a06af45a41ca4066e4c007cc7d87e02dd6b87d01c2d071a55175073dc1bf5073d41beb734071fc1cbd062901ca16fb5e16aa07d06dd0c0a14b073e1c1d770065433059e9bc01b7f66b0cbf4406aec59c19b775da32a0401f5063c44a18b81ce4016a81c77141ab00ed75480401f21e85a81eeb5c864a041e19d01d6c060bc1829071d0bdfb7ea1e81065f01ab4160071ec19b0843a90b05db68ca81067f9c8801b60a91eb1ed1ec0ac5a31e9073a81be066912f729072cb29364ec1281ca30718c1c27062d1ff9dc01d67063901b28864c93b0402e191816e306dc9cf83141aae13a066a83aa1328ca810079c7a018b0063899b18f21f299681620072d801bc1e42b30759c182085ca64a04ebc4bc9c401bf06eac78878c28c7805841ce306f841d2f073841bb7720061c01c45e86062c86d93b0403218cc1865c93b0519d6a83e83ec49419a165ca32a041c65001ec6ac1ba61ad1bd1bf07e1b50705751bb06c175781d3006be5f0600788c1cb806ea01d28072f01bb26fb63b07199b071c018ad101e2776e5f43a86e25a812a06cec32ac7f942d28afc1aa312f065fe18ea42c1) (cond (Nat.blt j 28) 0x41da3070d400f6074d01c2a773144081f20076881e51008d88d0cf1ba01cfd072e41af207b8c1db1064e9932a4e81070c81cf8076805b49003cc8a88cc2074c41c27770072941c694a777c076cc1d35074945d08003c83901bfa1ff5e922923322f0f70b30b4074c01c2676f072e81af7069c468c19f3074c81c300c1ca4071a12993c5dec1db24eb075b01d2475ca93a041bae06bc18981cbb742ddf003b48b979c3c01a6f074c01c2e075f01d2e07091ab5abc1a7f072e01ccb0a27345fa07506eb400ec22b23022e5e622d0ef074b41c2376c6ac072dc18bc1ad074bc1c2d075ec192406d2c3b6d9601540372d9c1166205081a7c6ac07f7315f707206ea8022d2290e922b06484ccc187b6bf072d81aeb073f9fb99d83b1952010bc6bf5bbecfda6a05eac00e622822a0e95e02260bb0749c1bfd766071ac0372e1c1067079b41d2206fc81d726a56ba072c01e7106495ee18f9eb5cb17c9181eb81ba506dfeda639045ccca138dea000e61fd1f72272250b85bd22300fedb5041e6a073fc1bef075bc1d2306fe5d89adc1da9076941860cb5d94b041c0fbc2079b419217b47a97aa47332506ba45d419e506806e068956f000e31f406fa96e88808880372ddc173f0729a1d7652c11c036a0c411710ba327061bdacc1caa6a7b7ed86a041cb17a4cbed87a0418adc76d93b051cbb3f69e81 0x1003081a7e00327a72c003381b6c00227516e004cc3273075c5c0719c1c7b7b0a86c93b040081d390020c1975003071b400c1dea003076e401098c18a50051c02194cc100407ba00101ce2475005268064e00101ebf00312500b8654040238070a89917e848c98c9809884808e89078d41d37072b41c7b071ac032a0c4106ff41929061dc8941dbe063064ec8903f01e88981db4a84c93b043b6a12010c1d3e070d1df5f95bcc1d28073a81dc19650f6072b81c3e062dc8f93b041dab060b1bcd0a81821061e81afe0778c023f23526223e0fd101c661387261366f400c963004187e069901de106cd019600b96538041d28070f12f9bec05f22362320ed22d23f23523c23a101e7613506c89c8c4cc4d84c9bc4193a061f2e32a52814f2069841dbe076b01b31064f41965074981c3a12c6f94f30fc85ca93a05bc13e13a1ee93d400f8070817bc8948dc8e43a88bc8d018e5079f41d36074c81c2c07089dd41da22a1b2a4e810fc0b80b9081ea0064d1f9c18767bc076cde81aec1c6d27f20ce1299ee018724f3076ec1b2a3c1d37)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v666 : CC8.value h 666 = h 2 9 10 := CC8.value_turn h 2 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
