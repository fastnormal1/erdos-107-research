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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,false),(666,false)],[(291,false)],[(1931,false)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x44ec25d0ca01004e421d0ca01004dc2d90ca01004d42990ca01004cc2590ca01004c41d90ca01004bc2d50ca01004b42550ca01004ac2150ca01004a41d50ca01001ac2e42ea60601002dc2ea54601002d42ea50601002cc2ea4c601002c42ea4860101e0ba82180400ba07652180400fc00fedc40402c03b6e941003dc03f2e941003d40372e941003c00372a5c1003b80372a401001fc3b0036ea481001f43a8036ea40100a00cba8004028032e600100900ca9820400c19000d2002640101c802ea61010000000fc106f00ba9820400ba00da9750400b800da97304006900ba97604006700ba97404048032e1d4101000ba8720400b200edc640400ac00da9650400aa00da9630401402ea188100b00c876104024400b87650401c000037c100b87630401002a1d84100000003c1000001f040261d8c1001e4036a5541001dc036a54c100800ba9540401802ea5481001c4036a514100000023c100ba9460403001d95101001a8036a4d41001a0036a4cc100600765340401001d949810000000bc100765220400600064322040780190c80101c0054322040680150c80101500d32130404c024c84c101100932110403c018c84c100d00532110401c018c80c1008005210104018010840410041400c841410000001fc100000cf0400c840c10000002bc1000009f040000005f04000013c1 0x40264dc62109040262da62109040260db5210904023eda5210904023cd95210904023a9752109040238d652109040236d64210904023495421090402326542109040230231fd3210904022e22fed3210904022c22ddc3210904022a22bda32109040228229ca32109040226227d932109040224225a9321090400839002212220ad98321090401ff22097321090401fd1fef6321090401fb1fce6321090401f91fad6321090401f71f8c6321090401f51f6a6321090401f31f496321090401f11f2f5321090401ef1f0e5321090401ed1eed5321090401eb1ecc5321090401e91ea95321090401e71e865321090401ec0fedcb80401ea0fedca80401e80fedc880401e60edcb880401e40edca880401e20edc9880401200feb9880400fe0fcb9880400fc0ecb9880400fb0fea9880400f90eca9880400f71650eba9880401b40edca780401b20edc9780401b00edcb580400ef13d0ba98580401ac0edc7580401390ba97580401a80edca480400e71350ba98480401330ba97480401310ba95480400be0ba854804017e0edca380400bd12b0ba98380401290ba97380401780edc6380401250ba95380400b51230ba98280401210ba97280400ff0ba95280400fd0ba94280400aa0ba842804012607654280400f70ba93280400a40ba8328040120076532804013f0ba432804013d0b94328040) (cond (Nat.blt j 3) 0x100bef72e5da4100be4dd7f6a5da4100bdcdcfb6a5da4100bd772a5da4100bd0bbff2e1da4100bc8bb7b2e1da4100bc0baf72e1da4100bb8aa7f2a1da4100bb0a9f72a1da4100da372e9964100d8fb6a5964100d9372e9924100afb72dd924100b84cf76a5d924100b80aef6e1d924100af8ae72e1d924100cdfb6a5524100cd76a5d524100acf2e1d5241009c76a1d524100ccbf2e98e4100cc372e98e4100caff6a58e4100ca7b6a58e4100a9b72dd8e4100aa4c976a5d8e4100aa0a8f6e1d8e4100a98a872e1d8e4100c8bf2e94e4100bf7b6a54e4100bef6a5d4e41009e72e1d4e4100bdf6a594e4100be3f2e90e4100bdb72e90e41008a36e5d0e4100bbf6a5d0e4100bb76a590e4100baf6a550e4100ba76a5d4a4100b9f6a594a4100b976a5d0a4100b9bf2e9824100b9372e9824100afff6a5824100af7b6a58241008fcaef6a5d8241008f88e76e1d8241008f08df2e1d8241008e87d72a1d824100acf6a594241007c76a1d0241008d08d661d9024100ab7b6a4c24100aaf6a5cc24100aa76a58c24100a9f6a54c24100a976a58824100a8f6a54824100a876a544241009ec9ff6a4c4241009e7b58c4241009df718c4241009d7698c4241009cf694c4241009c6a54c4241009bf594c4241009b7690c4241009b3fb484241009a89b76a484241009a369c842410099aa5c84241 0x4fae1d298ec1010be1d658ec1010b61d258ec100bf215258ec1010a10a61da50ec100c8212594e81011fea5f4cac100ff6e1f4cac1011eea5b4cac1011e6a574cac1011dea534cac1011d6a75d4a81011cea7594a81011c6a7590a81011bea75cca81011b6a758ca8100faee1f0cac100b826170cac100fe8f9e1eea4a8100f961ee8ca8100e8e1e98ca81011899690ca8100ada1524cac100ad2165cca8100aea125cca8100efe1e58ca8100aba1658ca8100ad21258ca8100ee61e54ca8100ac21254ca81010c0a9a1650ca81010b9d650ca81010a4cae9868100ebe1d64c6c100ae20a5d46810108cca59468100ad20a58c68100aca0a54c681009da165c8681009f21254868100eecfe4c9d9468100fd9c86582c100fd1486582c100fc9086582c100fc0fc4c86582c100fb9086542c100fb14864c2c100fa88659428100fa08658c28100f988654c28100f908650c28100f854c5d82c100efd0c5d82c100ef9485d82c100ef1085d82c100ee8eecc85d82c100decee085d9428100ed885d8c28100ed085d4c28100ec885d0c28100ec0ec4c85942c100eb9485902c100eb14858c2c100ea90858c2c100ea0ea4c85842c100e990854c2c100e90e94c85442c100e888550c28100e8ffb6a5a4100b807c3fae9da4100af8e8bf2e9da4100af0e8372e9da4100bfff2e5da4100bf7b2e5da41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10158d6fea5f71ac1015894f6e1f29ac1015814eee1f25ac10044f000db9670400d4b00094b4056853a53587ba96a0405b3da9f65b040420baed65a0405b2cbad65b0405ada97d65b0404eba87d65b040529b87ca5b040527b87c65b0404e5a87c65b04053652387ba95a04052187ba65a0404ff87b965a0405a0cbaed4b040520876ed4b04057ccbad64b040577a97d64b0404b5a87d64b040573a95d64b040571a9d654a0404f4876ca4b0404edb87c64b0404aba87c64b0403e0985c64b0404e7b87c54b0404ea4e5876ba4b0404e3875ba4b0404e64e1876b94b0404f24bf87ba94a0404f085ba94a0404ee75ba94a0404b987ba64a0404b787b964a0404b587ba54a0404b387b954a040471875a64b0404b5875964b0404b3879654a04052ecbafd3b040529da9f63b040527da9f53b040528cbaed3b040372ba6ed3b0404a6876ed3b0404ffda9e63b0404fdda9e53b0404fba96dc3b0404f9a95dc3b0404f7a96da3b0404f5a95da3b0404f6cbad63b040428b97d63b0404efa97d63b04046db87d63b0404eba95d63b040420b94d63b0404e7a94d63b0403fcb97d53b0404e3a97d53b0404e1a96d53b0403f6b94d53b0404bda96d43b0404bba95d43b0404b9a9d653a040437b87c53b0402b1a8c653a040438433876ba3b04046443187ba93a04046275ba93a04046074ba93a040 0x13553fddcb96090565d4e549cab9c0ba721804029d0901064743e81ec33f41300074300041a0056b06ada74309051b4bf5f060003b1294bb803590d411b51b13ed12b520568060a74d63b052d42e9d0a01749532a0404b42ff0ba752805384c902e5d4a010feda88043fb69e013bf2bb0b9732804cb03f2e0a0133b566795f83fb2e2010b9632806e358ca81dcb9659072e7b5ac13f400ed635050fc31f11ad3750e30b97218051fcae14bc18c04ee00ca97405d258ca81749631a04329d0601269f5952810be7c40087544043cf69d50e412cb88052e3401d0c0c14302e0087542805d5258ec1003135214a96749653a04000d654507b5950e41ed64309041d50c2012b732b4804f512e2b208742180400a45614732f20feca8804b9f72a58241dca96390418d2c098d3cb72a4c241ca9d53b072a758ec1ca9ed3b051890d90853c9d658ca81ca9d32b054c85dca9539072a7596c1265ed653090404e00a923d087521804062cecbfdab04062acbfedaa040474ebfdcaa040627472baedc7a040625b9edc7a04062357fb8edc7a04057db8ed97a04057bb8ca97a0405fccbafd6b040576cb7fd6b0405f8cbaed6b0407f2a7b5ac1015c32dfb5ac1014bb29fb5ac1014b10f2e9fb5ac1015bf25fb5ac1015b6e5fb5ac1015b321fb5ac1015a9596e1fb5ac1015a321fa9ac10179559a1fb71a81) (cond (Nat.blt j 7) 0x10f4ec6fd3b053bc016c42adc653090771950e410e500bae1fb5968116c0e87218042e94ca01729531a0528c0199affb594e4100dc65304e170535002620002160372014c025fe0ed14013e13c3a04363ea3b01d6955f55cd5b4c80be96bd1987d87d14853d56ccae838c2a0321c86010e73f53bb0625e63321f596c10b40e50b70105280c03fb69011d4e401391373a307953437b4313e53ab00eda65055b559cbe96a51807c07b93ed3bd6b41ec2f42891c03880194c4c13ef3b50b95318056ff2e7596c10ad0be0b0018a8943032c52152f37207337e5002ea14813ad5b836b071070595d85953f021d4ca0109b1404f04ea067a75d63b047daa17592c1214f96e8288012e4fb37806e5290d7ac1bc1c424b2074641cc1c0012d4fa52836b377343fb6e2013a65b13f43be4280fedb78057a01b0d8e9d74cac1b75d32b042e9d52010fcb7580551d8ca810ea142ad4d48f01b440b974280616e5d2812fa1801613e907c32300488db03f2e16014fc42d2e16e59281302150860132701b70fe8bd93ad3e4cf1d3785a33364c7007532604bc4025d4c41dcb953906a57b4ec10b95218051f48d400f84e54f333637257d3e03aa1909372e58e411eba96ed3b04bc85d02e590a014ba47970bf55a88ac1c4ecd4a9d2594a8112a2fa07f013813b8cc4f4113ef2eb48db55e16c0cf5432b (cond (Nat.blt j 8) 0x4ec10e90e1ad57bd6fed6439042e48f42e9a9105f01a300dca770480933e44206b133c00fa40150c4c1360c75d63b05ab8b942e50c6013e4b9c754a0550dd82c1018fae32a528118502e7295281b8ca54a059a02e1086012bc429531a058e000aea8c632a06a3194a8100dc63304fbffb58c241006f46dc6bc6cc3ae086011215bfb8c632a06e3294a8100a753304bfeca5390578d0985c89fdc630906e3194a813e6017a86d5a63072a5674f56347c484d843254ca0161a34da8ba81ec7983b58ca0112200dc637055882528281d92b1901798a1e31b1186cc7a7f7194e410703b81211a65b300fecb4045a7fb194e413fc00eca65056e001b46a35a90f75ab3f43fa0fd5b7007521004ecd4bd86832994a01066016f98a00261d4411ba00d653306a5f0cac12e697a532a056c14cd4c7297b4ec100fd535046e43bbb2bf4ec1ec9fd5b065f28ca810ec974804032a0b95328040254c8810095326057e855ec5e45ba0aa0ef0740627539c185f0800d8c58b509b72e55241576006886805d802594c410e3783990fd61b11af87ec65a055d55cc38772e5424137f594c2410065303076994c241fec630904c355f0e6320c88ea71952810f65e533e00025484814f2d654309040195094136400954200772a50e415bf005c4cfc3b98ab69950e41fd6543906e7299681ecafd6b055c2a718ca81 0x16e753066d07600a9533056c55fcceccc4cb57e57dd10097532044fc01d4c50146d2a500cb9630454ee2766fb12c1b30b40bf3a497a632a059b97c57bc380bfc03f58d412782a01ad0fb0e1ec9fd6b047983894ec38c026a5282a057867f10f986d04908f8363d1704cbc1bdd4d0bb02e550a011e5475013a89d9bd43f4073b26776817700a8727059ed4909f0c897b15c85c18e5388ec13a09d0881bac481bcea570cac11ec2390fa66a63aa74c32b05d0ba741805d254868100984ced5bd3fd8f1072e63463647f1e817d6624fb676089dcdb45ac072b26063b63347e17c00fcb8405df4036e55c11e90087522056bc3f214a010fcb5280435671654610b965280402370fb62c17b1a3dcb964904f6bb6e36e16bf46827ada6430907fb50c241fd643090617299281cb5ed4b043945d006e12322fc56076e4e64ae4ee6b70e875280501bc2257bb5635a5565009851104021d4581359918f802a5d5811e81b5a95c63b058c988959c86e6194e45dc46ba43da75c64b077190c24100ce85f4021d518117b1a5435008a13980190c0c142d437134782f00226008721004edd0872a58c241012fc21d482017ac1ad46a4b66fd4bc13e00975260431e96c4f0ebf69d44241003842f583fb425009721204d81ad400bf73967276e0076320041f0e801d5bdd3d91d07c9a85e0eb1a71213ec57013b)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10ba521804446d2744d559bfa9758ca812e4b8eda5a044944a04a402eb2ec1ae00a962505e880258848143856676f5b22e457e5f6fed963904e8d3959bc68c3b0af526377ea6f82a3975c32b05d6590a812676ee4ef00c642505baff7258e41009421204cb29d70cac1273a94c32b048f86ed09d8c2811bc085420804ce03fae16012af2770e5975d64b04017f5bb4b177416600a952505bcd4e1d850e89852981942e148601008521205ba43cee32a56812af00a972504aa13f02ec3cc3d03e09a1ac4a90357ea97c64b052dc2b401b21b34ac1b800ad5ac018260ba601831060bc0194c841199ed9e44fc03150d413a71f50da98ec4c843a1cca0172f2a60c04ef1f51f03393a372e6e622600ac05c80194c8c16743a341c80ead9c19d9ecadd314ec139ea4e829d354ec11ec00973240432742ffb5942413f34a57620ae00aa85b16a0df90a82e9cca0100ba746047811f82e9086010bab8ca74a0729f54ec16b6a4c632a042f371bd4ec1ed6f53b048c89b99ec02a1666375009632205bc599de85ad48e87a88886e1a969d314ec1005809f49f89f19e5bcd4f0d6e76b52b0009652204025d488106c2270604a000a9755049bd7c50e5285685df00365d541fed960905695bf86d08c46ed5258ca81529631a043ae14a011a51e85b25b0669754a63b0403190d416ffb85c64b040272134270 0x4700754240426310a82ff2fd2e50a72f501581dcc025d4481479517630a053e02e144201012d88ecd0eb854804025d50810e52f600cf07fccf4e66906e5b97e21634a15654a551afd7c54e4fddb8d29c7dccc41860b75c32b041981d17981ac8dc3add52011847340feb8480524cbb8bb02e5d52012326250772f373e2b9015b3aff69e8123022e018d14a8bb2e3b656813a5534cac130581dac2e50860146f4714eb7e60b841080506548281007c81851e18b949179018a307d0075324052bd2b4ad01d5cf8c9432ff2e5185a1e6b1537630a048a54e871611807bc1ef2b273c323060a18ad4852ac1cd2b5e6750098211051d17803ae10a0116617b5bf4ec165ab0894886e31d5281222c75d32b04ae801633d846f2ac7362fd16c6ad6254fb4a506db8c975a05689eacbf96e8bb8bc0a18032a5d412c18d2a95c64b06e3190a8152b1fc0954218047f402f97f272218b9ffb298e41b8ca75a05d698ca8101cb0bcc4f437ee6fe0fec98804598688072a53f0b72ab2236f400b975404b980291849f9ca0bbc4f99fd7dd3b51ddf57577e060edcc01842894f45a88084e4aa5bc8b949801916fc18d3e43bc056272157477d5ac527630a053cc8f8b8dbc003ae55012a60eb520807f7190e41b5c642a042853ec7d401b456e7770f812b00dc643050d41fd3e47cc01b15ee4e47a7179541830) (cond (Nat.blt j 12) 0x772e50e411509d3b4183873767b46775b964a043a1d520100ebc9c8ec03a1eac3f1a7a32ba63a6bc5ee5e85ac2f71d3a9399d6e58a817be2a9975d32b040372dd41623cbed97a0429418312ed6742ab2a72a544a8fb3f69e8101ed4ea4ea9e943d9416c063f59e1df4ad0f803f21d60100b9652043f2d9601061d1df0c9dea1195cbd1fc03658cc10098651043f219601062cdca1c9803b50d412e900fd435044dc866a2a127d10b8cd9b2dbb4ec127b75b632a0401f4ec7fd6b05d728ca810ec754804006081fe97c4f872dbb52c10fecb7807b2bf52c100ddd8ad7ccdbdff18fc2a1afc18f9060b01a002a58c416a24306fc3cd98cf856fa6f8ca6ed3b0403f70d417752f47793240b276d0b626db96ed3b049b89d09fc9d55ec037006084dc989818d9f95b8ce8a88187542c6f85c02e9d5810a26b90663611ac4bb22b36507b4b900da63705be17b1fd4714186b975a32b052949981a8ad81c49a0ce4cef29f4cac126906e7670772fe00ba950041e81a81ac1b15d4036c620759e15a1099bc92d8898d817a1fc58d1decc98298bb15d31934cac17700f90a926d26426600da9091bc17f99d9598d9050eb8518042ad2d53fdd811fc294c8cbe4ba4036722a77336865089bb97f19d01c82801e5ac018e84b05e47ed66653c36216e7dba8c00b9851042e14820126e4b24a273d7f777d0a2 (cond (Nat.blt j 13) 0x57ec5fcef459ced7f7258241dc9f63b057969324ca8101080b8c6a7b67d8ec15e200da93104187000b81fcd7d819a27b9060fddb1ecdeddef54b9d5318ec13703c1836060a8182ca85c62b04a4e2163062d6a31cca81a8c742a040371ccc1dc7f63b057b893a82fa7f1549732a06e7b5d681060b49c138002b725fa1bcd8065adec06890f418725e75e9065ed7b4be5ea9eb9fc018bc7f63af063c92ec03725dc156e56c1fec74d63b044e6e171d2c113a061f4192e4bc52ea54d63b048847fc9e92fc18a81fc5371fded7f63b05d5358ec1caed75a0402ae4019637a63237ac7e8062c18dd8958af2e758ec1cb9d64b04bac18644b9461463061a0187634182a7fa77e33e2ef007542604b8caec57eb18caf2fb69e810fcb748053c1d2e4ca8177500f98da4d9418375a801de9e8bb2bd8ec1096981835064bd1c1db1a06806900f8c02a580c16b8feca60905775ca63a0419406b94a55b72fe0018f62a03bc7b912a064c44ac2c01a018ab7b11a02be7b35fc2c025d8cc113e2ff0c96328054e94e0d8401d8c881060b0ba86906803f21ca017e90a22f906494025d80c1060f17f4ad11fdd85ee8490fdd9fc6fc01d50c412fd0618cbe4273a4ee2ff5b81a21a41a526a00ed4183416c22c26916d87ca64a043b25d60117f22c5b52fc00ed1ebc481e7a70649da88af8fa856624e62ae 0x41864598bcde97ccfc418f8269a8c752a04043d0a0066cdfe07a9fd82078060c929c18ba06188f63f73f064f818723783b25018282ccb11b4043c2fe43b381fc19b27f537206791db019b400964250418360819b5063a018e6063913851f4f987fcca818a45f91e01e36f517e3f33f51e6060b8cf0da8009cd05632010e4be8183a2c1f18edcec19af7f236f7f67f8060d0193a061b818683f33743ac060b01bc18b25274af062d8eb8182400d653504c90ac948818a146a3e33275f632936707674b963a04de01c01bc0060dc18fd201e419ac7ef36c6387f1060c41933064c5cc13f11d01e018d6c0025cc8811aa062c19cc18a6009752005898dac1827061f53f850dffc03194d41322461010c8bd1cd15994b82e10c6011a71ac3f70020737e9060ad8808e88f93f88ec8f01888f55c17f818e700bc41c819a57ea1bc7e8060a818c182272d477627623062b0ccc01d4c841066d18804063cc1a4182f3e868192b4f4066b0035cc8016969d695dcc03b5c941236685c9b174062dc19684f6708f08e9f4fa788dc8e0006685f986e11cc18a87296237e4060c01820a75c63b043062d4d323064acef13c08d1692a31d5281061d802e97bd0618dec83b68ca011df88197d1b446f06290182ca74c63b0418377245fe4207bf4721b47fd16c5ac57e4f24ea4ec065b01925060eccfa5d358ec1))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x142548af407c906520180188da8183d00f6535052a41860571321cb9f65b0418a34321ab067f0ef13a0192f2e906f4ac36106789f9019a17a04ae67e0975318047f4dd80369ccc137d0b50b6c9ed75a04009289d8000818f6012817698362067e8186b443060e5a89e894a018fd3f5062d4197b77a6e05660e26784daf87e0187d42c1a5a7d653a051a47d4047e54d8160c18635720619c18e1061a419ed067e0f060fc3907fcf8038c18ef1ee00c9653055e54ac187a525210a418fa1fc1a23f2467062c9056f011f104d433e47a0618419f60619cd067941921a64d53b055bc1864062f9aa4183c33a2d8d4a1fc3bd063b07ad4a418784271a0187e90ed19484f739edc18f856b00974310432e5d20156f3e30cb942804fd10a58c681011d0ce0d00da63304ae56f42e98ca011ea064adb918f002a5944100647233424a6a0dc65109058accc019eb060f001950d41060d41829060959c9dc87982e594e014f75ff1bf063b018e0061b0f913ecfec18a41745354390c97328040111a40372d9c100406180014183d004064e0011ad00119f400dab0008192600c9829dffdff599818a5241fc183976463c214a82990062d43060bd591583f71942411b93f342f060f000c295fec707d0649418357fd006532204cc0f46f0028dfe521419e47fb06285eb84a97c62b04c062a14a41e8183473f 0x42a42a018ad0629c18a36f80665203bd06114192d063f4706284a00da6130558ffb584241065a403b6594115b4af3bc42270f91d43e065d800a50a4062064841a600628d08019e57e45b05286e26620f40659432e14a014206d084fadafc00693aa0a50a30a2061f5b0604fa3b70628418a70649c18f7061ed7281a350e9114f8196509813d3ff3b964f85a43b065cc00d4f5f4f9063f824393818656d18c006709e4f83b5061fd5062950e44065c4007c753dc192e068ec187e3fb521064f01a295b3060a59b54a50c68146f001e4e8c187858187c0fe53d53b85ca94a043b2dd6010edb858051b16a0b106001d8180dfd2fce852f81f174f13ae061e018ee3818fe061c81874481a353f54fb064d8187e3419305e55e3535061ada843b6dd6010c8732804193a0fc265b74d63b05ebb23b65e816652032dd52010ecb7480432dd4a0142b464cbed93a04182f065883fb2160185cb32a047ed4b40541ad2ccdd81c41bc1b8192567623c068a8186d3ea4f0064ac02a50dc1529064c0b4e53a2975d63b041867141871cbfda7a04498fa0e883b2e16013a985ba74a05088193a012b9e914e99c018ff00190e36d152fcdf0186656f5b3b75d63b0419f70edb74804183374ba32a04024180198a061881c92bcd90183e0c19ff3bf067955cd3adf9cc8c1932102e54a419260818e8062f903e2575) (cond (Nat.blt j 17) 0x43c14c41962065a0197a066f8181b1e4062fc18bb06690186969949038183f7bd31181d0a4c6c17384344bd754932b050a821d50601101dc6156e821d04201062c55058c2c148a003a93ac1f4b8909018af003a54a94b1d6e8ca8175ba62a056d0187a062b1d2588681663014a02a029d498eb117f04a44a37303b72620ba6528052c9cb4064314196d066c5334c064d4193b4684704791d2891e02e9952010629405230a50bb5245c33f3066bd13018b0065d41933064e5fe1eb058c6bdd4e582c146d2fa002894842842e42fd48953e4065a419ad3c920a062b819732c19375380d4d9fd9ea92f85846b59d1af91b0ef11f9b88196d08ec8eecca0cedbb1ca819b9666002802851f1594e9000a04c1fc2dd3f82e3f6994e413a43ae47a0c96548051a10ad0a29974cac1063e818a14a9c96ed3b04884007a4f90b806698bcd68d894ea9e854bc007a4f907b0794f80b74fa0b134ef003658dc106294196a00654310458401d50cc1065d0f995fce994adfaddfd2cc4d86899a4e9dacd3f4ec55dcec15298ca812fc32f075421805afdbf419ac639013cd3c81d070ab4f40aa0753b5064a4193b16f0a00bd6700a14fa7e83af133ca5d63b05abcedceb4413c065c0f8a1f29528187eda5a0448404ef4ee0c29d3c01f01f5f904bc5ad0e97f8025d0cc146b5bd6af064e8006f4ec3b04ed0ab (cond (Nat.blt j 18) 0x4a984b96d55ac02994c414250a1060d9df84a0325c860197ba52a0401370fe40e0fd304d04d4a4b846c528060dd1b92e4325d4a01009752404df5ee559419782a0527004d0d066b45578184dd2d402a5d5c16dbbc18635bb068997fd490015084817a8063d0d90d894d02e990a01002576060f800c19fa0077b40067eb00506088010186b003069ac0081a6c0019a10ed12b12556c0ee4307100d6816901838067ed7d17c9783f2e592417e1060bc196a5a15a56e1341a2833877d00197f12612712942e56a0ec4129da38021d5081007542504cb8ce8da53d402a1d4010a10054202041af40d4914142778332067b4186e5a276c3330622000e7567070060c4182f066c050019795640e656620748036990c1da6410904377406d060b8182c066b54a59068101091580388cb819e7061a15f1d98cb5ca65d43b040065cc3dd58002615041060cdf9decc5fa15298ec1066fdbf1db819a732a5a0001c14f14f43e83d4b065b1389b947146e018697e75fb1818e57fd5ad0678818251018e1062fd1a0bc979c193c4fb63f6ad4fa9bf4ec107c73842052e4e82610a706185c964a0405393fc06d0f753a5380f53fa065a52fc02a58d416e100a943105fe16a019bd060809c802a58cc17bd26f7e10618c5a64d32b046a616e9928100cb852042941d5381f999b01fdcc0fe01e805325330b20ed 0x4007309eec017c07317d0710f507217f06e07533a6c196a689d03066fc4cdff0890aa802e5d4814bc12132c57f5ff0629cdd8eb419637e16f7528001b01cc19f317b4a207106f0f317a33861024f997f80261d041193bddd69f58ca81a7d642a0432e146012b33f5064f9f912cd4e12d4bf29d34cac14b62fc12d001981b56e91f01ac5d45d01a43b41a8f817e01a357b60649018e63f300a752505cdd3c12c83c53c44ad2d1ebd2ec006806906b0651705b65b80eb0675642bd441960409a9eb15e1688594c6818f44b37b406391cd93e8321486014fc34585c974a04325d0a014b7427631a0405b17e5ee99281061d8df1ec8006216b785a418c1803905b9c06106453d2b63292819392498cc9818fd6e797d632a041934064cb25fb4ec14f563f36400c975204325d52015716fd28032dd5814a74700cb9758055e4a0f662900cb850041a272f5061c00163066d04a1c46b12958585a5a716600da73504193000a97370418bd064d53880369d541341a3128fd56f1cc96b919045325664eb18aad6e8029d4801063e55bc29818ef069804b470a997ba32a04192662e0048919419ae16012358fc96ac5b1184183d5b9066832e7f5ac13e83376b8064900120066b14463384e42d15fc4844f8fc16a50fc183b5b752d5614e6)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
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
