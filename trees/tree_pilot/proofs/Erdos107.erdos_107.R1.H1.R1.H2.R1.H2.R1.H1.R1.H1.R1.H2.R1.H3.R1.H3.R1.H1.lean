import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,true)],[(1129,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004fc03b72901004f003b2e941004ec03b7210101300eba8004044032ea0010018803ae610100180036e610101e00cb98404028036a610100800da98204018032a608100400ca980040000003f0419c02ea610101306500ba9760400e700eb8740400e500db8720400e300db8700400e100cb8740400bf00cb8720400bd00cb8700403003661d4100a0b900b9873040202dc02e61c41002740069140261d941002700066000001f040261d8c100a00ba9560402002ea5501002a802e1d501002a002e1d48100000023c100ba9440400a300b87460400a100b874404007f00b87420400a300f96400400a100b964404007f009864304007d009764304007b0096545040079009654004007100b873404006f00b8732040000000f04021d8cc1001a802e1c881001b802590981001b002590901001b402d0c941001ac0290c941001a40210c8410019c01d0c9410019401d0c8c10018c01d0c841001840190c94101f0064323040740190c84101b0054325040640150c8c101700543210403002e1c50100a00b871204044010c85c100f004321504034010c84c10000002fc100b8702040000002f0401d9410100000033c1009640604000000af04010c80c100e0092101040300188414100a0062101040200148414100600421030401000c840c10000001fc10032101040000005f04000013c1 0x1006a03ae192010069832e192010069c5c02e9d9201006c82ea55201005a42ea15201005f02e5d5201008c02e1d5201008c42dd952010099c3b72ce01005806982ea60e01006902ea5ce01008983ee1ce01008903ae1ce010088836e1ce010088032e1ce01004cc2ea1ce01005e02ea54e01004bc2ea14e01005882e5d4e01007d82e1d4e01005c02ea50e010049c2ea10e01004a02e9d0e01004e02e5d0e01007b02e1d0e01007c036590e01007b832590e01007b02e590e01004c02e190e01007941d950e01003d84f02ea60a01004e82ea5ca01006f032e1ca01004d82ea54a01006e02e1d4a01004c82ea50a01003f82e5d0a01006c82e1d0a01006d832590a01006b82e1cca01003884a02ea60601004982ea5c601006a03ae1c6010069836e1c6010069032e1c601002dc2ea1c601002e02e9d4601005f82e1d4601005f02e1d0601003d82ea4c601003882e5cc601005d82e1cc601005dc1d94c601003841d90c601003b02ea486010028c2ea08601002902e9c8601002d02e5c8601005a02e1c8601005a41d948601005a825908601002c41d9086010058032e1c201004f82e1d4201002982e5d0201004e82e1d0201004ec1d950201004d82e1cc201002c02ea48201004d41d948201004c02e1c4201005a403fb71010059c03fb70810059403b72d810058c03b72d010058403b72981) (cond (Nat.blt j 3) 0x79948424100ea35948424100e9b1948424100e929948424100e8b6d08424100e836908424100dfb6508424100df32508424100deaa508424100de3d908424100ddb9908424100dd35908424100dcb1908424100dc29908424100dba9508424100db19508424100daa5cc8424100da0ce5d0c8424100d98cdd90c8424100d90cd550c8424100d943fb72e0100d8c3fb72a0100d843fb7220100cfc3b72a20100cf43b726201008d83faa6201008d03f6a6201008c83b6a6201008c03f2a6201008b83b2a6201008b0372a6201008a89c03eea6201008a09b83aea6201008989b036ea620100ca43fb71e0100c9c3b72de0100c943b725e01008c83fae5e01008c03b6e5e01008b83f2e5e0100bf43b721e0100b803fae1e0100af83f6e1e0100af03b6e1e0100ae83f2e1e0100ae03b2e1e0100ad8372e1e0100bbc3b729a0100bb43fb7160100bac3b72d60100ba43b72960100b9c3b721601007808982ea61601008902ea5d60100a983ae1d60100a9036e1d60100a8832e1d601006d42ea1d60100ae43b71960100adc3b72d20100ad43b72520100acc3b721201006b07c82ea6120100abc3b71d201007b82ea5d201009c03ae1d201009b836e1d201009b032e1d201005fc2ea1d20100a8c3b719201009b03b659201009a836e59201009a032e59201009986f02ea59201006a83b619201 (cond (Nat.blt j 4) 0x1ea643290404b1da643290404affe543290404adfd543290404abdc543290404a9fa543290404a7da543290404a5d9543290404a3a9543290404a11ef985432904047f975432904047df65432904047be654329040479d654329040477c654329040475b654329040473a654329040229eda9619040177fedba0904047edcba609040223fda9609040221eda96090401ffdca96090403acfa976090403aada976090403edda876090401f7fa965090401f5da965090401f3fa962090401f1ea962090401efda962090403e137d98762090401eba965209040379987420904042ff64320904042dd64320904042ba64320904042965432090401bfda9610904017398541090401a59843109040430fed210904042efdc210904042cfea210904042aeda2109040428dca2109040426428cba2109040424fd92109040422ed92109040420dc921090403feeb921090403fcfa921090403faea921090403f8da921090403f6da721090403f4fe621090403f2fd621090403f0ed621090403eefc621090403ecdc621090403eafa621090403e8ea621090403e6da621090403e4ba621090403e216ba9621090403e0fe521090403befd521090403bced521090403badc521090403b8fa521090403b6ea521090403b4da521090403b2d9521090403b0a9521090403ae97521090403acf6521090403aa 0x405e35f8217650a0405f6217540a0405e5432650b0405f2421650b0405f0521620b0405ee421620b0405ec521610b0405ea421610b0405e8321540b0405e65b7321420b0402bdfedba690405e4fecba69040369feda969040367feca969040365fdca96904036bfeda7690404f0fed97690404eefda97690404eceda97690404eadca976904052deda876904052bdca87690402a5fedba590405acdcba659040331fea965904032ffda965904032deda965904032bfca9659040329dca9659040327eda96390404f9da87639040273fedba2904057adcba6290402fffea96290402fdfda96290402fbeda96290402f9eca96290402f7dca96290404a4fa976290404a2da976290404e5dc876290404e3da876290404e1ca876290402ebfa965290402e9da96529040477d98742904027bd985429040279c985429040471d98732904046fc9873290402bdda963290404af46b987632904046998753290402b7a9653290404fddcb43290404fbdc943290404f9ea943290404f7da943290404f5dc843290404f3eb843290404f1db843290404efda843290404ed26fd9843290404ebdb743290404e9da743290404e7d9743290404e5c9743290404e3a9743290404e142998743290404bffe643290404bdfd643290404bbed643290404b9fc643290404b7dc643290404b5fa643290404b3))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10199e1e594a81013ae0e594a8101be198e1e590a8101bd939e0e590a8101bd1ce590a81018f61e550a81013860e550a8101bc50e194a8101bbd50dd8ac101b9dbb50dd94a81018c54dd90a8101ba550d94ac1018be61f486c1010ce617486c1012c660f486c1018a661f086c1011de58e886c1018961ce586c1010a614e586c10109e14e506c1017fe1d2486c10108e152486c1017ee1ce486c100ffe14e486c1010c610e486c1010be1259468101aa17ce1e59068101a991de0e590681011d60e550681017b61e58c68100fc61658c6810108e1258c6810179e1e54c681017961e50c68100fa61650c681017861e58868100f96165886810118e0e588681016ee1e548681010fe0e548681016de1e50868100eee16508681010e60e508681016c61e4c8681019850dd94681016ad4dd90681019ca486e82c1019c1886e82c1019b9486e82c1018f50ca982c1019a9486982c1019a1086982c100fbe596942c101991886942c100fae596882c100fa658a882c1018f9886882c1018f2486842c1015ce1d2582c100eae106582c100fd60c6582c1018d10f6086582c1018c9c86582c1018c1486582c1018b9086582c1015961d6482c100fa60c6482c1017d95861e590281014fe1e50c281014f61e58828101889485d82c101881085d82c1017f8c85d82c1017f0c85d02c101794c5d94281 0x101df325f69ac101efddee61f69ac1017a6a5bf56c10179ea5be96c100183ecbaed5b0405e3a96ed5b040771987e65b040060e6e3b71681016f6a5b716c1001834cbad65b040769987d65b040767987c65b040060bb2eb592c101d8e61f592c101d8661f552c101fd32365928101fcb1f65928101fc2df65928101fba1f65928101cde61f192c101cd661f152c101fa2e325928101f9adf25928101f921f25928101f8ad725928101f829725928101cd216ea528101cc996ea528101ee9c961d6592c101c8e1e59528101c861d658ec101bfe1e594e81014de12594e8101ec1bee1e590e8101eb93fe16590e8101eb1d6590e8101bd61e550e810158ea5bb4ac101ea590f94ac101cce1db68ac101e9650f68ac101e8d90f68ac1013be61758ac101dfe90f58ac101df650f58ac1014cea5b54ac101de650f54ac101ddd90f54ac101dd6d0f28ac101dcdd0f28ac101dc650f18ac10149ea5b14ac101db610ee8ac101dad50ee8ac101da50ee98a8101d9e50e98ac101d9610e98ac101d8dd0e98ac101d8590e98ac101cfd50e98ac101cf650e94ac101ced90e94ac1013c65a994a81019fe1d658ac1019f61d258ac10128615258ac1019e61ce58ac1011f614e58ac101cb52be10e58ac101cadd0e58ac101ca550e58ac1019be1d254ac1019b61ce54ac101c8d29610e54ac1019a61ce50ac1) (cond (Nat.blt j 8) 0x5a8874360b7421805c9cfb40168da873290578d1a50fc18b530538401ac0036a59415e56f116546710bb7ca64a050f32bfb5a8101ab1bb85896f9a890d090b743180461e300a9625052f14a10c5882c123f0b731080405bd5bf4a93b136d0a77296bf6752ed1e577f6fb15ba44f46fd6e50d42dcc8601cb7d64b0402dd0d01005194ad0c4713976d016e16e97a1290eb0de8da0b99c91ae99c1dd0ba0781de9dd9bd9bc87c07b04c372d94a412028460fca87806a1f58ac1a87d64b054990b1ce58868113376700d9b2a358ac173952326b006d9ba16c9eb03fb296010feca78043fb2a201ca7d62b0729f592c133fdca8429055e1cc98d1d61086812630ff7334fb07542180729f596c106bdca54290518002e995810ba54380400639bb2ff6ac10018e4cbfedaa0405b7ebfdcaa0407bcedfa98a0407baecfa98a0407b8ebfa98a0407b6dbea98a0407b4cbea98a0407b2cbda98a0407b0cada98a0405a9dbafe6b040062c32ebf9ac1018d76a7f9ac101687aebf5ac1018c7aa7f5ac1018bf6a7f5ac1018b72a7f5ac101eeaa5ff5ac1018a76a7f1ac1015ceebfb5a8100187ecbaed6b040623da9ed6b040621ca9ed6b040627ca7ed6b0407aca97ed6b0407efa87ed6b040061cee7b71a81001871b8edc6a040061bedfb71a8101e8aa5f71ac101f96a1f71ac101f8ddfe61f71ac1 (cond (Nat.blt j 9) 0x43e83f2dca01064aca8c19614792f90fcb7580418ec1e00fcb7380419241e90fcb7480418f3783d01f0384607d0690fed658072e3b5ac107d22246c28026194411bd00b8654053f8d002f078d2ec18c19422692fd77b5b506a01cb07898f801d50d810753218043b82857814f07e16a041bc1882828850753108076a150a412e076e010fc59418215e3006e06d3b594ca41543621b072e3596c10b854380400743108041d50c601ed63109054c5882c14e50b8531805ca2a1758ec101a8060bc060e18c02f99d81d19801ad942c52207d4117a876e06480dc89d81a924327e4548d96c14b1e6130b9654804150c420100d6545049c6a1f596c1726018ad9ec2e4182724400feda4043fb6a2016331403f84f23b60f077472a6e03382307ea766260226081801b928131a857a7bc076013c4ed5dcccddfa48fcced7cddef6a7992c10189418210fecb48050e83fb2de010fecb68059c82c01add3fe4f42c1bf2e3592c10fed64805de1cf818f0362682e1086017b3108955fd3ec7317620a042d0c420101cd02e10c601a84d62b050dd8868156b01b897e19a029934ea3be518f91062c5eb1dd1bf0cf02e0c860123100d6425057909007643005cedce5ccee3fb5a81dcb9629076a1d0a41ed642090558cc5d082812ae0b831080406b828036a58c146f46500ed965042e8a0fed978043fb66201 0x14c1c09a0e3e55298ac1ea9542904f00a621305ba7553a8ac15f400d7e723d6b977b52f76523307d07e0618ce06b13d3daf52b51ecddc8e48d58bc28ed5358ac11ec185c845741392695358ac1cbfda5a0404a9cbfe65a041a057ac2e20077e12376b3201944dd29cae43f11d48cc183d37177552973f22d077078625fe6532904199ea8b82df550e810cb54380755398ac1cbfed5a0400fedb7805e1300fedb58043fb6ce016ae13ccbfed8a051f55dd1c51ad0ec5d429c299fe5ebdd95cbc19b3061d4ef4ad4186f7eb2e122548196806185ee4032dcd01739421a043e5cc6582c143c0cb31080545fb55efc2d00359494113e00964300429c1bd3ed7d42a403995141d87e64b076a798ac1394b5d873a041879b3d841a05dd82d4c8601066d4eacaadd4e58ac12a4eda9109041a1ecdebe152a46c11f4075410804012a46c2a27b40760668859018b01fc27e4f40e107ccb9d64b06df610e8107c0a00b9421807b6a10a41d84e62b07b6a50a41cbfda8a05eac4ad0e5886815e2019cdb8c484406b46343113b06d06c2792cc28192e063f818f51f31eb1e94eb0670ec0736c9cc1e5ce654319049f36a7996c1765019c1b803f818462091c1930064ac18fb4b8063c8aa07c07999b104443e43e063e56c5660712741ec1e87a05999aa17592c15c2e150a0101cddbb5e0fcb71804196c66c6bc)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x14ec00e642504395a9c7bc07720608b6df992c100ea9630403b659c100edba50418ba06288183e7bc36c2b42aa7205a82be7cfe06b47a0036dd541db7e65b07b6d50a41094853bc2f079cfacaa4a95a8d7a46b46b81f81dc1e002b073c7160715e82b6002802f46bc1fc19787ed5a1709bc316400eda65045948b8007d060dcab5ca5fad5fded4a8c3b43b81f81976689b58061ecd942ec6b569499459064a54a147d6ff6f9127ed9610907b65942410665ce84a8c180a721953a62b04da0bd95e64b0407f20787e6060c8aa16809804fc1e4197157a549a1ec09f83a137281a106c73451200a962305a9fb658824100d96250765b94ac1d96ea2b053b598ce8c32dcc6012050ee2a8164063ed954290438dcaedf654e81636953a21b040060a09f9be9ef15c1e989d02f82fc19672c18a45ae1adf6552813b1ed9532904023b489cfb6594a414c18be6a667c2f25d501edd5ac18232790065437042fc39838c006806706581dfc9b432dd520116f6adf6a56817b35670cb743806df6a52816ff061e4eddff49cd5ac8ac4a9bbc18bd0a11730654313ad2f56651386120800d98365398ac134af59bd9b47116c401a4196a16c36bf99681b7da65a06df695281eda620904b80022b0ba65480498bb6594641d96ea5b04019484016732bf2bdb7da64a06df650e81da6fe5b0765394ac16650127ec 0x5a6d971abdb96990c42417be06eb8ea64a07fa988241010c4d00a921305be2e1ba8ac16e57b90018787f00a00730710700bb063b1fa9fe88e01e5f07a0720fdb708043f6dc6010fdb728043f6dce010fdb758041ab106aa41a69069901a2b4313e13292ff7a562916916a06a061e7b6e19641edb8629041817727006421105ce188681748621a04367e00da96104b00186c1fb7a207c56c7ae4cc89888191ef81f41fce18031d5101c7da94a071f6a56815b90e04bb325543620b04000c74340431d0c6010c73108046f0020d0c741080432e10601418620a0405c18b37b10ac2ed07c064e5d2194a816f60c74218042c31f69928100183b77d7e11fb00ea96504bc17c0dd90a8dd0a6ea376e3952c136e36a5281b8da64a04ce7b6e1524132e36a56815bf7374a70854218042ac7f8bc188bf950c2410a00a601e8897b82e8764284a04a418a66957687a453852616236e36a42236c2e42e01e10cb84380431cc86016b8c7d853a0432e14e0112adb8e64b04036e15c1db8e65b049c56d515f91f71be0ae0a70a801de8b81cf02120121061f9235d807b94c13f84e8af0ae06e4498d804a04a4da97e018340f001de5131cfd6c5ff47b54bd3b4d9dfdc077840b73e0669c4dc7b000eb77f3c03b6e5c17a600edb870450819a41007740e830773a1e80bf52a4e8134063b81866060f019221a8) (cond (Nat.blt j 13) 0x10689c03f72d810fa0f5060a1ea95006521305efd5f5ef7b69842412c2e990e0106084014c840153ba61a0462b1066a4192d4ed4250bec7da93a071f6d4e81a93e62b076ff9968176d01ba36a7d96c152f065b40060d818ee06399df83b83a5ff018386e22b000a76030402a580c176853a52c065b003a54881065a4c8c03fa55411a8cbfe98a041e0197d06596a5398ac142e4ba0be7eca95e64b050cc000e6522042e994a0100fe65504a940060a82c8192e10fb818c9060c83882d5fc0182c5a800a6545042e990a013660e40f553e066c81f1dc01f44ac00609c18b706018182f0bf0b2060dc2bdfb4182906ac48b9db56ec90688c9ec19b7063dc18bd061d4db4d8dd64cac1b43ab1f6a1681101f41ad9b002a19441eb86529041e449c19ae76c0018b30608c1aad06afc182b0bb0ae060942ac18337e97003f6e9415b627650c9838c018c80c1061bccf419c1a43943901a08a1d9c18f1062dd700632130469869c019084c123e365065ac2fd6bdfa5fbc9bdbef1f6e128162430a1af1a6943a21b043971f650e81c7d953a04384d9c6a03e04643a21b0767a9928103fa994a41ea6fe5b0419a073e00cec7f51c469c53b166b18029484c10bf065f91b83846a0cd803390c7320805f3e61fa76a1a40c8431804197b667c8d954a042f42eccc91a86900061fc7d9cd418bf0629453350af (cond (Nat.blt j 14) 0x419f1525061d418ad130066a5bad18d0f4183dd8ea65a046b0b8de8003a949411ac1a268f85ca4006288193213a135061a03e446e8066b8fa019722f6cb8da6b04987b6990a41068b00061fc18a713712a27a079202e01f849c19a31320619418a10f41c52f372762323fda9e52b04ef01a2c067f8019509c100962100487f806500187b075102d01e848c197f13312e061f419e7066bc196b3e1463060f43f14aea4f94ac17d7f8ee11d0e7f60630018a1131124274073081c03001878120065f10f04c04ac183e0ec0e32382ec065a0ef9180183a0f90018770649c3fc197b54ed41c44bc4a8183d061e43b142cbad7ac193f062fc32ab759621a0419f0067a03f4ec80061d44b44a0183b2e92350688d7a418bd0ae0742f16fd725067fc1bd18418a5121061dc18b37ad7a91b426612322323b2360b85218048f09801970d85e62b0478d0c6582c1c7d854a0717610e810c53108050d5d4e586c12ad065a0ea80061b419c2981b0187d1250f90f5120061bc19fd066e419a1064f418bb5714ed4f346b3b34353a906dac5a1e94182f0ee1f30b3387d10dc3bc03b61541108b0ba2a5758ac12aa77f064945fd0ef1f550e8100ebc182b4f9382c50ea9532905df13881b8b80c3f83b1f6d0e813f6ff992816e47f83b22a5954d62b0400619018f4061982e43b0196800a965304e85d07c062 0x10018e7063a4a06e9c18a57692691710075433045bc1a34572069e1d1a0063a9db04bb1f6d968100edb630403fad94117876bc7da65a0403b698c100754310419bc3ba2bf7604f206298f00965210419f74b55e55612371620f67f51284731b70e60018e0062f8654d168067905e05cc18a60638819ee3fe062900365954166306af4cccaf01a2b067cc19af17b1ac1be4bd5f5069f41a6900fea55055a3b6548241fea52090418244ae4b01e013013d1230e147800196b1630628418bd2b506784efccbc187d126127064066ac192913c06084fdd2bc6128101b38067a436595201065d10c5482c177f060c41a63001b33265c7d965a0480018b4065981af1061f0ac0ca819a6066f0187813e062e0ee84844dd2a819243f27dff0af4196c122066e8ef83fb61e012803fae9414fa0f60eb7b67b0d86ea2b0450086545048ff1f6196810c7543804006cb036195201065a2196e8ac1060941a370018ae0a65423b0002954477062cc58c4d818bb133066bc1a71062b4a00eda9104187a2fc0f1068e819f6066f8197a063e04a96b94a92a0fc11c8f98186c12b2300f02310f20c2f803fa99410be7bd6e343b1660ae0af17f1675334ad5bf06194594f9c0062e05804d018aa1cbe02891069b8be818f63e40eec7db85a0403ae14c100ed8570419753eb0619d1b44984b48ac8b11bc49c19b94a3))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x54911b018e82ad1c5b45b82365062f818b416717b4fe061a069c78c4b000648c1927251845ad7185b46b4aac7067d51ac18e72ac069c4adcb603fb6560106a079071063baa550824106fe821e41e51e732b060a5ffcaad5a55b47ac4c44a40064801924190f85a140c5a88548a06e81dc1bffaa5524137106cb01b46a4a9c3067c519c18e32a8069b56853a53ac8a468868dff42e02d88a80064806a0443c2a60819f046606388a9c1a6c0661832a00751b8543fc6cc19226b62e037c17f5a04e84ea33f06cac18341a11a206c0b70b52340018ff06514036595c1090e86d86c418e43722ac6b42be2ad4e433d0018fd0721b5483f01ae3286c018e3064ec1a6f067dc196b3712376b36712bd37f3794e9065941be94672640a87390c532180418302e20ad26c2e40019610701b306b8481a3067fc036614410d0d8196800d8754048cc1b2623b1a60018f81b01ab062f84081af636c2f5068b06f86d93d8cdc18aa0003b6a5412b61bc3350018f506cc0196f581901a86b41abb00fecb10469c18ba0098541050fca8819e3276367cb8fe6b072e3996c12b1fe6542904cbc0063bd00641771a71a2062d418f121dcddb44d4928b0c19a9c7d954a04990d8819be1060018ed0621a500fedb1043ac18ee7624bc1346a0001a371732819e531dacf8cba01bab446db65798ac15647fe1b856a1ab (cond (Nat.blt j 17) 0x1313b259768ac165431090432595201001a2c0765705643a300a952104196ffeda529048ebfb698a41067f4021d05810673ec87da53a05e87da63a04197afeda209058c6882c1531a20b057ac1aef0b753180403258cc176bb7c965a040067fcdd9cdc1831061ff6a54ca414b05b45e81bb3220019fd3744b300da952041a26060b8187c7e05b2346d80067ec1954cc18b137273b0679c1a2b7632434ad0983650b51c63b5060a418772ff5b11b80019fa00a9655052ac18af37000ed984044060a818785ae1b50ec731804beca0c75318040067fc1be2067841a2587da95a046b130b577c2f11b0014dd4ac1a2373b00da9530418ba064d81aec2860ed954805edc01d50c010b10ec7438071fb65681017fa9532904e994c018b406b9949018a2066e019fc24f1a87742e1f659681873da2b05cd0183806ad8888006ddc19e94c187f36000c76400419e0066d03b654e010d95318061f654e81fed96290403725841185fddac19b70ed8748041b2c3a637c00cb9630419f56f77ef060f42e594e0100cb73104b8d5d4ce00211d0600c873304193b0760746f37f3377075066fc5e95cc5bc1833c86d92b0619764ac10c86548040006543204ae81c400649c18ed1bf1af07c704981b420b06bb1e906c94decc9019f71e8060b51b45c55b401ae29188ab0192860c16c201a72068e819f6574 0x1062ca1f69968143d0ed871804006a843acac41e41a6d06db42b0281fac4b828b25b68ac107007c23a653a20b05946882c1060998e81b620b841080505d4c281001ab10e55b353115ccc18ad209235069a43b2dc601060897d81b3e7b252c37e079749531a05007c001c2606ab81a780e223c071f96c0fbc0261cc410b0069bc1a6306a9d0981ca97bf06dd41ca3788c9ffd7cc1c3806df41b3b069b41a6b0699c01d504813e6ca873290419b177f35cb5eb5de418a7da973290418f4cbeda8a05497aff6a281069818a03b2dd2010feb7480463743e9749310a06dcfb4ac1b7ca93a0418b5a93d21b04063506a06eb7ca95a040069a42cc1a3d068ff1cf68ac100c7534056ad5fcef9d2777a906695eb419ab42b7de062d418c19bb0f4c7da53a061ce886c1654a21b0457aec96da5b041b2f061076310804eed7b2df258e810019f60aa7a2065f8cc93c94123653a21b07e994ca41dc9632904cd7b63e9ac1620dc63109050001a3a0a41fe071815c818f03b177c065e15f9de81a6a3e9071b1e881b3807199e80031d8c017c800d95250418fe068c81b3271a065f065ee1bf062c018ac062980325894100fd984041b48954da2b043f61d201213c1ef0cc47c00068cc1f55ac98d5dc18f906cb575419772ddcffb654a416c1a2c774065c13a07bc77ba1ee1ec1b5dc96209059a657699281)) (cond (Nat.blt j 19) 0x5db56ccedd1d4019040413f4064f9aa81b620ec853804fd11001bfc06ef1d64c4281759431a051c0006b841af716162b066b58e51b81977481bf1060bd694187f3f83f44d406abc1b2f4611347fb469327060c41c2106ce41b37739310a04e43b3c1a32060801a3e341b605b0753921b0418ad0b531080402d50d01117feca62904193a1c29ed72a4e81021f299281b5ca64a043b21ce010fecb5807b3f6a281001c7806ad01aea1345fe06cb32a1d0a4106895fcc1a31072e90cc498182306ca72fb662810ecb738041bb106fc58a50f819670095213041be07fe5740098741076a5d0a4106bf018f60076422041cef0609d0d4bcc18fb77556f5730075422042dd50e013b8da65429041dedf2996810e2da954290729bb4ac1009543005ce5506810648c1b27541620b06a53486c1739410a04006ec58cc197f06cad7e4012006fc9f801c26067d01ba07340c18e0151c03b61ce010032594e015670a33ef42b003f1cc1ba02ba1d368ac1875da2b041b24317520a058ac18e50019fe06ab83e09c81cb406af90f41ce07f67f05645e65f2067b0af90942917008731504021d4541073881bbc06da81b6800731020401d440813fa5819e67b44019ee46e0a20a1069b819fe00dba6304032dd041071948102e994e0153900a965704196e06e81ef118050bd0a00a20a4003bcea6994c4241 (cond (Nat.blt j 20) 0x11377801b406ab9899880f52e3e006af858adf150e81c5da64a0715368ac12be066d401b0072b3ae550a41073dd3e13dae3b2968100eb85504025508c15ee4647fa0a542e3b69681b8ea95a04ef0373042306ff01bac1772a50a41006a019e606790035884c153d52d06696e32a5681a54ed2b06d53b4ac106b832ffa96813bc001b7a06dd2a1f196c1561dc65429040074bc1d61061e57945981ba95e14370659d44ad5eb06ffc1b11f000d0b01bfe4ac5ea001b334a5074b41965496fd306ec41d10d41d3f061dd78cd8cd06a9c18330ad0d2ad0dd7a401d4c48106ff0006a841b3117b069fcb072d01835293943fb21e01074a819623d6f10074f018745e04a7066c11e85b5fa0ccc1ab44286e821b997b02981cc1c6006dd045ee060c819781ed6b2953d21b041aaf068b8ed95a04c8404efc8ea95a04bfc32150e01db85429040173073e01b694710624eb6af5e7065c4008643c001abd06c9c5c4182f479074841939196cc706e941a01d33061ad6dc4e01b7b067066f49e0ff80261d4413360680bd06a129069065b81ad7881b72073d41c3006fc1d06e46d46e6e806d654d21b041baa5f596c106cf0006c8c1aab475073f419350064203056b81d50820106dfc18908c1841d2d061956c51e019a106094cc5087ca65a0418ae3299681069f43b2dc20160ff41d3c073bdacb72150a41 0x41bf467406ce01b72071c01dea522061c03eceec1d6c06cf15ac306da95c1606163e00db85505b4b606bd418f5001bb622006c981bf26720f9075a95a4186e3b906ce81cf800eda860549c1b3506dbc1c6d0779d59926ef7a50ed8538041a663a92418701c1a3a43042f5d0dfaff716813b15358ac100fecb4043b150e01061a803b29501016895f3aff29681250001afa1f606bf01bac4fe07191df01a3e6e20a2076f9b983ae14e0106f9d99c3b81d3f53e0618ceb81b2f06cac9a01b6507087ca95a041b320d09bf6950a41068bd4f55e41e81f40c8eda5a072fb69681077429060f152e98a81001c818ae06bb0006e8c1bbf63f0e6074dd4d93b41c21075b98d41b23070ec1b3553b318a4706b85cad7b419edfc653290695370ac1b54dc2b055e3aff696810eb543804000dc96707f7258a410689ddac0074941b7a1e406fe08e51b58d989801d50d0147b072fd68d5064074ad78d4b01ab70d38c2f1406ef5a06cac1ab5a54c62b041881a24070d9da019aa1b563606506b067801a8006ddc7858cd8b41bf5075880372a44106ae803fb694118e94187716d5bea550a4152e00edb8006e3659681b8da65a046b8ae4190ba04f419bf006e81ab4eb85429041956c58941aa162b06fb41d3a6a74ea181cf0071bc1c2b06bb5f8dcff23659681c8da95a04f8c029880c1067e85a3b67e9ac1))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x150838d009f41cb16c1de90ba078881cfd071c560b95438041b766be0075432041ca5075e41c73006542504036a4901069f48ad1b9da65a07fb698241225edafd6b0402a58841874a62b047155c95c7d9508241542a60b0480da54380407fa7fe06ab2e5758ac1009b803b68941069ac1aef00d521307b6bd96c100da5260401bc11f845567009a0fa81b62077a42b41db46aa4741f60ae366fa65429042cc3c07a41a6b1f91ba654a20b052d8c5d50281641a20b05589ee80263071dc1b25078ac1de4075c81cb1070d41bb306de5fcdabdad5aada94025509c14fa06106cf01d3400dca93041d6706cd513802150c0154906de8180294f891b01abe1ee0a63e01b936d0ac0699078ad5368ac1b85da2b041dd1ddce148681cbed95a043adcc60106de6e32596810a7dc9fa6b05d008e085c1c2a6aa0749818ec5b2954ba2b06152e8ac1075b43881b6ac8db95a041fd1078008d36e14ca41853ba2b041b6c06398006f9c8c5006cac1ba16734e9077e4192f0708d9f41beb4e67403ae14816fc3f653d069f0e1be5a000ed856043b550e0118277c14dac1a32001be322d654e8b4bb0b0068a43ae10e013ac1c19bc2258ae82c106ef4022a7780c41419ba19f987008a4cd8d881a2d4b7777538621a06e1b68ac10edb8580419b6edbfa9b05f85536e4a810019e7068d4299dc4006ee08881b28 0x106bb8fdc0075a57e1cd57f2dcf28ac15f106bb8fd40071f4b9dd57c7b306ccd7d019b90a507abd79c1afd2ba2d6984073c42078d41d7f074941ce7070f41c3b3d01b61a7441833180071f0a715edec97cc1afc07ab819e40f957406ee01834ca85429041ce101d0e486c15b70719c19a700b88197c0973108041d615f02242235e700b75310772dcca41070b41bb1224070945f4197f0feb7580469089c8a41abc001c732bd070a41cf106407a940194c841066d9200b9851041806d01cb50096530055bde996e8ab41aa2065d019ac13c574078a01d32073e01c30070b95d401d4c84100754210469dc983b2dd6015e50b54318049066f82065d81ba8066807e16941d3602df2a528185ca94a06d72a52815be06ff05f419f0081d325a1065e8197817e1005b7dc87329045f03b21d201001ded16d0b94318041bfb00b9744045fc0077b01bf70690769c1cbf481b6d320534077dc3a19ac4f1bb41e30074ac1ca112a441dab06df41cb5243f02f85e002550c813c1cac116a169f6a508241d654209053a84ec1c7600183b060c6a5358ac106ba01ae4b95c62b06e7b59681060c81b2a001de42a3077bc1cb72f852c0610e0122076ac1b776e5241cad071dc1da10748c1e28281b7d7080c95438046c95da2b05de4357e57f060bc1b2b06c8ca5cb44186500a542504027f072ce99508241307) (cond (Nat.blt j 24) 0x1064ac7fd784a06c94aec9801d372e0637462070cd191a8d18d2bc0072f8ca01881c2207e5bd7f406dd18d419fc06ff01d3c0af07bc01b41a2427d5e7211941b3a06cd818fa06cb19e0aa3fb684241072fe18f686c1081d64281bc8b1df81d305fa00c959d41ed6ea15368ac100ed854043d8499d7ef06dbc1eeb074dc1ea4765068847e56c4ae83e81c2d0cb8638059f00072dcc85b06fec1dd6d9fb58b819f506fd41ee9074d41ea20dd8c19ff0648c7dd6bc02a480c1061b8ac92a48dd9e8adc1c2a001cb52ff5be0755b4067cc1bf37eb4e5641bf92ad6e906dac1d330a607b9c19019fb071cd9e41c65157ddd5f30728ed725d281067807899b87843b61d601061addd44801b2185da64a050a40072c41c672fb079a41c56c1f9d506fd44f419b3071b59c43b6dd601071b99d01c24077e01d3806307b881881cfa5b9074b81e7b06007f067b81bee2cc071c9380aa0d281d24061892061981e7f5f8061c09141d2a768b96da2b042e14c2012aa537410a042d00072b0bd8c0b741080508be990424106be003ea59411f96631f5001ca8070f8bc81a169c19e606f98c00dca96041d25079c97076dc9542904032594010719deed2d41be927d00dca61056b41eb6074b16071899a01bf818183a073d81cf8070d17073ba1f6992811b61ef1b163d1b0fa97429046b81c3a02dd368ac15f3 (cond (Nat.blt j 25) 0x16e6079c81c3e066f803729cc1079b4a075f41eea07be41ef752f67606ed402a50841009542204bd51bd500dca6305aac2d508601c95da4b05e981d81eb0075901cb8072f1af81caa22d77eb5ca74a04cdc9e8cd81b672f50f7322470743a21b041b600667b0075b21d3486c15fc06a063ec1ac3f80072b01cf6075d01ee107ca039c2943f81e3c0b60a65f50e5068d0182c068c81c3466d071072072e01e81c3a2c1df87a2068f88d97e085ee1032f7071a9ae81cfc4e9eb863290418ad13d6d1f01b63001cf433e5242ec3322752be33106d881b6c2fd46b062b058418c0073cccf548cbac1d6d075adeac36990e0100b9625049c802e14d0106da8bb18e018a4062c16a83dc0339070cc30759de9de949c01d35076e4bae152882c10f4001ced33706ccc1c311794fd6654702bd4722ee471071852f5ac40079801ca2073b0cd82b17ac1a2a070a818224fc070070c0b91c801d6a07adc1f02ec19c1a01cae06900ba856059f8029508c1feda429042e81efb078068bcc2c1dab075c41d330729c1f001d94c016ac071e08076d81f43690c601507e9dac02990dc12672aa2e22e3643a20b05d658c681062a81c7c0b85108041a69517430a040098e5795de5798032a06dd81af406bb818f85fe67a2bc074d0e230001cbf3290818c1c2316b07f5be7f56364ef067f41bfd0e7074f41eaa76b 0x1466141bc4881c4186b061bc1dbd061f4198014c40812750a6b5c943a041963064e725358ac106fb80075b41d653af4a24a107a841fb7071941975066f419af06307d8c1941df1077bd3b5ca43a06506982c1270753941b0418f2073e86bc185bf003ab06c0660b027406726f071857dc187b5f81ae073e5bec1801b65077b419b900ea9107da01fb407ed81ca4079f05a87b01ac1dbe2a01e86ef0753208041c67071941c3f061e529c1d3774c72307b814c81cbd0c1b3b1332723699681280074f4e9c1de1062c41ebe072ed1e8196d0668419a7c8da42a0432e08601077943b208601b8da42a07aa7d92c1072f019ec85ba64a0656e992810c85428048a85acb17b00df81e7048037290c16e2079ac1ca7072dcba89d42c049c196307cc6df290e81b8da43a05ab19c418690629c721bac19b327d078a4900de81fa4071d01e6c6f607a881c6e13a6c1da87e87e600dc96504214c86010853108041efc075b59b59d5bc4187d0628c1921072841bb900c642504526c6bb2e3070d01c2ca95f64b05a25b943fc9dc193b954a60b061f690a81066ac1e21001eb3372074c018640086436041efa669075ec183b7bd0759c1d797bf008754105ecae17192c1076b41d6f5bc537421a041cbc070b01c244fb6bd92c1a97f64b043d9af10f8193216f065e217690a813fe001d2036a071901e3c))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1077f41dfb0679cf11ce0183507cfc1df30759d4c5d82c176c6ad074e018600638bd90c424163d0a5064075001da6076b8fc1388d4e3067a01cea066d81ca60a41018be07dd41e706e663383da42a041dbd0ed83180428dcf80073cc1ce707afc1c4036e90c1087321805bf21f290e8106f073f81cf4c8da43a05d8c320c86010cb8318060ee90a81001cad067dc1831078b4007e8818ea060c01f69078b1ae819f400d0043103041e41cbc07ad01df607d28707e8018e806398182e077f01f67078a9ae0307cb89e81824a654109044001f7e060b01e28063a01dae063981f656b6060b99d42e14ca0106ee418f306894c9d50681076f2a5d50241001ce22ea072d81eae07d077c01f7e071e80258c9410a04b90728c273507bc81d2f073bc1821519a1d062adb564001fc1ca2077b92e01d41d20073e81ce42722b266f2b041ff01dba00ee43070072cc1eab068b41c41e81fab079b5bf94f01d5fec1f25076e41d2d733073fcf0774f2a743109041826077899cc18a206b001d6d3b706e072c41ea973307afc1cab17707807f85e07dd4e7f907c941f23077d41db7074ac1d2766c731073f457a1341c754e406c841cc1bbb0e57f10ba72772b00dc9630418aa0ba0f922207780af01a5ae85279b7ed94a042a4182f0659c5c94da2b0403b3075c41ea50689c1ac4f55c8d8529419bf (cond (Nat.blt j 28) 0x4eb41db02ff01184cc1ee4197b741c3f011806b6e32a52811a900b843404cb5ed9cf0197a062c81c3c001dad076cc1fab7ff0608c680e880077c90f01fa0076c01db2078f01fa807ea81aaa764064b819267600074212043b9a07ba42a8394bf84bc18a9067b419e30728d5063cc1fab0ba421804917d7fcb7ea94a06dfb6928106e801c7a4018e6074aadfb25281101c75071cdfcdef72ffaa2816b9061b068fb27f5ac17eb775001da8076a81fa276c062d818b4ca4d62b04ddc2985f41d79180432077a1ce81c7a063a81da2076981da807e801aa0732eb8f64b05bfc800fd643041c6c769062c8dd4dd1ef85e803f190c1cb7d94b045ec6075d01d20b5c843a041a7fc84d62b07aff72281001d2e47d075e81d7e076801f7815ec077a27f217406dc85dea1f192c17b3ebfca8a040076f509dcbc1b75075dc1d7b07dd5c9c1e291a22a10718c1c2500fd96506a53b4ac1073eddf45bdcb83168ebfd98a048a9fb06071981d2214007d9c1e2500b764405f92dfa9928106da41c6347f060c6a5318ac1070e81cfeecafd6b043fb262012e9c94e62b041b4007d841eb607ae0025d80c14b0281dfd6b6061a5ca4bd643109041be2da9f64b06a5f592c1731063881d6633d6fc4a9759421a044eadfb59281070d05c40076cc1dab3f50b6073bc1ee70ac7d317f4e74e8431a60b050c5d82c1 0x116f07b881aae075b01d6a075a01d6406bb96d80259084107bb41e3b062f418b10b676d00da94504036a50c10b3073b41d7f07b8c1e79077e4036e91c1074e3b67d92c106a941d350a0f41f370a0ec19b33ea57592c1063b81ee407a89cd41aa6065e01ea419200ca943041d79dc9f64b06a1718ac17f3538076eee3b5968132d5870128c18e5379079f41eb77632b03f0076dc1dad062947077858b1fb616e90a813290c852180723b59681c8ed95a051953d62b040079e4db0be1d9dcc9bef217592c1368338011ec187f06ba41fe907bcc1e7b077c41def077ac021d4981759321a0418e96e60717b23683c0214c9016e4075a8ef4cf32a7592c11ba075d4800b743605e9c196433d0c9072d01cb2caed64a041dc3a0d800077a9eb6172a4e81339076f4cfb21f592c133e0ec87580404707a207b076dbfb588241335a93d62b04046d07eec03fb58c1063060886bdeb166001b56ee3af7e377f7a40609c1bad59fc40074f01fb8062806df2a758ac10729c1ca50601ac4dffd57a9001caa072a0c7f60119c1dfd76743a0a08c1b37327336066cc6c46980077f1199db81bb4070b8bedd990e41b20072c98b01ff4076e81dbc079981ebe07ec81fb407c801f22007642105da43e145d082810b7621804c984dc706eadb074d41b2307584406dac31ad76c33d32807184cb990f486c132806b)) (cond (Nat.blt j 30) 0x11aa24607de81d24013ac036a5cc106d80036a5d41062b41b61066ec1eed07badd881d2ba84c62b041dba06d901de6236237078c8507dd81d200819667bb0bd3b710ecced004e70a3a41e41d23061fc18a1061ce1329ca81060f83b210e013b0060dc0079e81efa4e47ec074b028e6009872106a5f58ac1074073f8187c061b8183a3ad0e4060d21f298a81071001e767ed074b01cf61fd0028240e50fc0eb1a007dec1f7948182406484282d0a0ac1f7707cdc1ebf078d41e33078bc390c07bfc025d09c106ae81f6c0c19a8874a92b041dc1cf3001e7207dd802a5d141078a4287d06ed41ebd72107ddc27e8076073c41a2b001e704ba07ff81eba16d37d7be0b906fe01ebc00974300428290a0078a41e2d078bc1f310a09c1b277b9066ac1f95a81bc2832072226063bc1967a87c62b041b01bc1daa06fe81cf407cf81b2a7ea064e82941dfe00fd94204282e3b692810aa073807e5e9321364ac10ab001ff907a8028220a0801f2c07ad01e2a078902e41f6e07dc02e83c41bbc18207888e9dee059c48c4f8ddc6a01922069981bc2b81a3c001ff806eec282107ffc1f2b07acc1e290788c2e01e2707dac1f6f0b90f00bd753960b0402a509411ba0739c19ff37408197b06b001e7c07ac0192007ca02e802610c4107dadecc1a82a5580007fcc1db44ae07da01f6a0b40eb0a1c01ba8 (cond (Nat.blt j 31) 0x13507b23ac076cc1dbf067d4192907e6ae0a307d846941da11a70a7001eba5240a1a04c01c2c513441c620076436041d8c860106ff01822fed9609041cb51e207cd428a2341f6d07bbc1e6f3080658c19673f77ae067c41efd185076f41dbb064c419257e107a077d437b6a85c64b041df20aa32d46d078d029004ff07be4b98debf7258241072d8186c078d0e9c1ec2842c000a2ec1a25065a44cc01bd065b9ce550a8107d8c007ac01e2006f1bb070885076a028ae0710769828ac0a488182207588286607dc81f3807be81e7013b0a2075e9d9c02990941076d41db35ac0a27650f1063f41fc1deb3e807e9c28c025c84410a5074b802a4c9410019e0060edfe8193807db81ef612006599d8c3c1d880079d419bf3e7072c418b90fe132074dc1daf1a0060e99e1fe419371a707bd46a1ec01963067943f1d845903bc7a41aa7001eaa0a0cc28394f41207fc1b50a1ac286907ce01efe079f853e90075420054064d460679419e7009620404283e7e6079d9e9c1d3a072b818b62819ae06c801afe074d06b9f81d99694826d0f30a4077c018aa1b03cc07e801d2a0028300a0d93c43f46c83dd306b9428680a1981f3507bec1e7b00b974604f941afe764064c99cc6b1ef80215080140025d88c10678019e20b84308041e71062c450df850dd88281074b81c222670ed07e077a818a4 0x41eb307abc216807ab419af061b43e430fa001ebe07bd01eae07ac81eb407cf81ff60a2b0186b075d01aae0a3b81d263f3076a99990c0307ab019ae1650f80074204043e0007bc81f3c0a2a01869075c81aac076a028ec664074901c2042fda97409054dd88281263066a05843d4007ae4287e06906642b1651fa06c0688c606afc1ae30b962180401d884810a48402e0c40107f925acc4281068e58f4187a065dc28a107eb41f355e61e807a8dfc04f819a313c002878064061067f85801c72493070b81f3a1f53c1f7407cd8325de81ea2081dee13b061e43e8197607f881ec007ba54cc2877071c41f3900a9747041ea007dc87067f10441c2c060c92073981ba0064d86370065e1dfc78c287e07aa01ea677e005321204186a4203f55e40eda85804227e073a01e220ac1280e9077b04bc1834001ea5061a0032a1441079e01e760bd073982f89f4fe8fe4007d85fb47b81f6d1e71c025908016c1f2c7b9065b819fc422061c41f28076f01de8076f80365514107a9edfb656810eb74380427be6b2281dfb073849d89dc2b41e73007a41f681e200a9545041f3b0a2a01965246a4283e079942a418713ae01498286a07af01e72132060b81d6e5954c1c64105070801826181cba5f90a48079c1c2e07b0c283d0a0801f60079e81e66079901df8068a81a303b7065b01cb8061c372a50241)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x4287b079072dc6ac1ae96a806b9c1e33063a418631e4162002dc18ae068e0287a074f81d3c1ba0669000b6062b41a370a1b41f634b4073f428790a6d41cef2e807de41d81f6907dac2963062d02150c60133f0a6b81ae8074b81d2c072b81dbc781f200a4bd38d0bccf95c0d801cb407b981cbea87c63b0418e20a1cc05f23ee017c41961017c3b6fe9ac1017b90e805ededbfa5b0405ebed6fa5b0405e9edbf65b0405e737d0179bb67d96c1017909e005e3070b405e2070c005e1070d405e00718805bffeda6590405bdfed96590405bb071bc05bafedb8290405b8566016dd6a805b6563016d7fb68ca41016cffb54ca41016c41d61016c0ce805affeda5090405ad53f016b04f805abfed52090405a90769c05a83ea001eab5fa001eac73f0169403fb59c10168c4e0007ce0ac0007cdc18a9001f3606280007cd4032a58c1001f3300ca96104057b00fed5504007cbd8f4007be0032610c1001ef600c984104007bd002e610410028b10a3001ef14630028b416f0028b3007654004007ce42fc00a2c001d90c81001e7000dba2304007bf81875001efd72d0028ab079001faf00987110400a29c01d90481001eff633005b02078a01e2617c066b01f68181fa807cb81e24001ebf07bd45ac8801bc1b10c470a3bc186c076ac1d27667075d4fd018a406abc19a10a2b41ff707cfc1eb5 0x10668c28fb07dbc19a53e90698c293137807bf49d080759d10a2a45063ec406bdc334bf41bad06ec41ae106fe41e6d07d701aa3b8ed94a040083a018bf069a41f7b2419a107db41f210a3e428270a7d428bb5028ab0a7dc1df7077ec1909f4bdc1e01be90039c2063e0507590dc418be069a01f7a2019a007db01a600a2a829e607c8028f806688292e07be96801f780a1f82972063943814f41bc1e9e9862f85b92fb06e88be800e6101d63064c4dc018bd0699c1f791c197f07dac1a3f0a2a429e507bfc28f706684292d07be55fed72a12810a5c828f232b0a1f029700638c1af606af94ec1b41e0182b843a20b0432f85b62f706dfc00e336d062e81a6407dd84065f01f68068f028a60a7881efc0a3d0197e0a4a81ef657c0622ba2e00638429770a1f0282c063d01abe06bd01ad4e4af419ec0764eb32500a643505d258c6815b30038018be101ce30829740a18c18f10a6ec1af15620779c287d063b800c2fc18b60698028760a5a828a20ae074f089c5906077c01d260a1f01ba25612f2517320a0406c2f418b4068f81f7007dc828740a5a81f6a4bb0749080a098192800a87450423681bd365063b54fc1d2b002ec18b2068f0287207da12e460a09019260ab141a2a07bb81cfe07dc07c81eec0a7a801d0c48100732100428a60a7981d200a5a06fd70790054312042963062c81f67) (cond (Nat.blt j 35) 0x429380ea0a5983f02d8cbc3981c3c06cf8b23a0a48829280b3067c0297c07da062fcc64d52b044070f41bfd06fe428e5b8ca64a041b3606afae3190e810a3c4196f0729400a4905e051b0181fa41000662829e40a9077c41ab30f70b10ba0e118287d0c96218041aa606cc81c3807e8b2369928184da62a043210860101f0a6fc2a4293c06798297207cf81f2c06ab83c830bc00a6503042a6007294a9807429bd07ca81aac07ca16f190a2b81fa2072902e01e28965ba0b041d81ff901b681b38229064f01b6c2c287006cc03065a8197907c981f2807288197706aa81e26070b81b340760b856887da54a04061b24286e06cb81b36227064e81b6a0a37ea066f81f6e07ea85e152e10e810a4d419bf0a5ac1f3706ce402dd5181069e2df25528100dc9550440a2077b0bec1aa4065a56d05a02c81c2a642a50b0590e942c106fa01aaa064f028be064ec0503941aa17ac076fc1dc701306cb8192e0f706db0282206c9028200a7d01d7a06db90dd4868106cbc1ee507af41fbf075a97f65b041a98bc3b610e0156d0aa0f906ff41c6784da52a04192600e0a4a4037294c107500dcb51041b41f6f101af507edca6209072f69968152b07cf40b7ca54a06e369528107ce9ed819aa00207fc40141dac00407bdc00c29f00020a7c400eb08006384dd01a6b0a5d428a107df41f792c1f23 (cond (Nat.blt j 36) 0x45a94d52b04292b0a2b419210a4fc1b2b06eb41cf9067c09b7ea93a049002d02c49075acd07edc1e7f0aad0be81cf9073cc2969076ac296d06ac4196d163a97d52b041b62078b01f2a0a4a028aa0a2faa5394ac1071ac18fd0aa9c29a10a4b4293b0feb718072e3952c106c941ba700ecb72041cf2067a5889c64c8281a93d52b0400ac141faf1360a8a81aaf078a41ae707ea53c01e770aab0bc81cf10f907fdc1fb507e9c4e6a1f152c1fdc9659042927068841c390718c1fe907bd4ad02b028b5b8ea94a041b380658800a80f006c06858b0670c297f0f7068ac1b650a7a01fe553236d52810789839000a20a606a066241954282a240ee0a6841a2b0a6dc1fa306e94286f07fa41fbf0a006dbc1e250f8453d41e3b0a5b41af3b8d654a04029501416212838c029941c10a2e83258820106b8c1abf0a0fc0298804107fa3b2fea6c10fd53006c9723b59281001e81f8c06200b85440429fb84b962a04307efc1fb5076b96da5b041b6406ba03b41e304ea01e00b8425041b740c1a83c83803a460a3c81c2807b981c600b384db62a04007715b5c1b760a18029760b00ff00fa955041df5070c8da54a0428ee07ee14070902f212e98a8107b8405d306db839c60640d8421804036e10c100edb840612e94a810b9001b803b6954106db028360e100a95230500a7a82bc1df706ae4025948c1 0x10f607f8c1d3d06d941ee3003dc2a7506fd828e007007fe9b946ec1c300a39028e6441b6407aa01ea607a881b205b37f013b07fd0296c0a3b880d1ec2922181ba2ea9f65b043e05e42835003cc3d41fe007bd01cae009421404193f0a78d8a419da98ac00250c4010a5e0006a3c283100ca953047141a68003b03c01a41ff31b4070a428bd0a9b8a06cf41e7f5ac0a59428bf07a841af907fb41bef0a2e41e7b7e900c8544041cd5079c08b8c954a055dc9f65b044caed65a049c81ff30a0af2a7596c106988016807cc5c6588281071e029b8002a280a69c282f073ec1a3b166578272001801fea170178075e01dbe07ac829b40a6802ae707498cb4297e074b1c075f81fee1c293e0a3882826071d81ca006cf05a81f38078f81d7611216607d8329bb56c1288bc1fb23a992810a0b15d41a38002a622af87ca94a0723aa52810a0a55c81a35002f5a07f901eac0ab84c9c1d26076e0297a0650a7984164eb8fd5b07fae59641075b81f380a98d728193c01707f845a04ac3801ea90aaf8c901d23076d4297716f1672c1fbd583071b41c7707cbc91ef07cdc1821ea6fd5b0400bc441d7307f8c2a3a541fbf06afc1e3906bdc1db30a5d429a907a9c1bbb0a294036a5541078f02ab00a6a829362c1af8b8ca54a04413907ccf25bb56c1ecafd5b04b9000b40aadcbf41cfc073d8296c401fba))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x1137134105702c0283a070c8c8c1a36071981801a2e070d8292007d07eea13294a811ec066cc1c290698c18e57241fa071bc29250a58c1fe707f841fe5060941d7d0a2dc5e81b3d07e858b89e0283106c0a0f7b2bd96c106a068a06cd2ad2e40134070bd9068bc2b428371f8071b42923070942921070cc28fd0a684296763d123070c41fe30a3857c00130133070b8296028d00fca84049dca1e65cbf81a310718418e10ab0a0d41c310a3ec1c256c1a29068fcb152d81a2e67f106dc24a80689589c1de3060ac1b7f07af4012f0779b2a7996c106df5dc000a80a0c86e46d8ccc5004ac7801c2927300ec98404784298283048be41a2c070f161821b707dd01f720ccc4012c0709d10689c294282f0e8067a019ae06de429370788c1d01dc29e507e9c012812b40290282e07098bdc1a2a070e9406888c0a4e0032a10c126f00eca84041ae81bd0c94218041bfb068d46e83f210e0100fc984047a81c3f0a3d4407ad41b73077f429bf0c19f906d951f325bf56c107007df80124069fc306bec1b33079fc00ff06ca8ab7b3f66281b7c854a0419f4004801bfb1418af0a8a41e4282306ffc28e90a4b59b41aa1cb9ed6b06a1354ac1066dea7b59681067901eac003e41d41fff1a51a00a0fc1bf70a9e8600c843404032e10c133c0a5d42861070a46fc1ca907dac30b9b84d62b04299006ad00 (cond (Nat.blt j 39) 0x40325d0810a8adb9c2b770018468197c8a82a3a079e02aff0a6d0bac1a7c06fd36994ca410a4cc8a87cc1ebb67820296f07dc41e630a49c0321d0016b10087535042a2762c069841a77118fb21f596c16a0653d21b047f400abedba829304f6b4c873a043069b0017907c881cb20a3c01e6601617866666d679079a42dd48601072c36a1d4a410a594055117517017417107d981e3807af0021d518106f842c801950d4107c881a2f0a2c01b7a068cc1aa8068d93a428a624506b9828ba068c01a37da85329077214ca416660ec85480403c5ac5b85bc7e47883fb212010698599829e90cb8548041cf656372f0c853180429352f707bbc02c59c5a85ac28a81f51be078b81e7e07d06998cd829e60a2c81cf406af9cb57ec29342f607bb80141e6f00520187a0060c0298c8410050acc40141fba0042260032260020abec013e13d161070f01c600a4a82e828641ea0a707b881981a3c32d069801c70381a8f068e01cc60a7e80259494106eb41ef107bbdbc819fc0a3841a6707ec41fab073de13298a81a95c62b0418230a1941fa507e8cba01ccda57ba1f295281004e44f09281842d4283f070dcca01a3b071ac1941a3384c962a047c419b8070e829240a10a5a01fbe185071981b3e07ae01fb806ddaa1314ac10a0d41df10a1843c84d52b042902876077002b671b707ec4280284d900 0x428380a0d82a2207388796d952a041cf76e506ee403f6554112106ef829ee06ba0283e0a0e01c740a38820a7c81bfa07cc84065a81ab206cf01aae1240b80a6320006e81d81dc1e8507fe5ad0406ef42837071cc28e1062a41cf50a7b41f3706fd429ff1200a0f41c6796ca52a0428800750740780700c18a70729c1c650a0cc1ff76b20096526041bba0a0d01c700a2f83c8283006ed028b60fb0a7f03f4283a073c829ea079e9aa05bc28fe06ca81bb26671690f3176001d82a6f07ab44201ee7273081c230acd029e906ac4c8000750711b57429a207e981f64069c4192d671075802a2a0aa91c650c281006b81bc1cc6c86cdb0a6888f48981fa423e079f028aeca8532904207be41bff06007d8c1a6e06eed8ec1a720a2bc2a2f069d57dc1a76074ec1b297740a3c4297b66407cd400711b11b06429a00acbc29e40a59829602fb63a0aad81aac07d881c24069e37194ca4106ddc006f1ae06d0a9a01ea65c297c0a5f88e48881fa02380aaf828b600ca94405a0acb82b2c0a9cc2a310a7ec29e10a5842b732f806aa41ee907085a98f6fd380321d10100ca84006132a4e815e166b07b90036a4d410f076c6ad67822b3b66fe142069b4f6fb6660a4dc01a80610a5e01eb063774a531a042a3100ca74005ae401a538297507ab4297300da531047f294f486c1c97ed5b041a3a6316ea6f8)) (cond (Nat.blt j 41) 0x106d6d9681bc28380659c2ae42a867f101c780c296e07dc852d4d41aeb06d81fa01e38224b8da53a04293d46d06eb40389e098500a79000e4228081f6f0b606b901aeb06ba002270647c8981ac88c20a5901f6e061d42ab27e507cc01c7407ef12a5ca02f0293a5fd06ea82ec022279c548982cc1c676e67a307eec1c73008911225501f6c402b650a5b029623c1c7207cb82ab0206c41c36c8d654a041fa3263d96fa5b0432e3072a01ce01a517d6b3260ecbfd9b04293b0a6fc6a0006322100a543504282d27d543a21b05ef01abf002d9b2818031c6f4193d1029610669ee1368ac1064cc282a00c06fd41ef10a1ec2ab500b26a2742342331ec0a6da596e8ac10aacc28790778c8de136d4a81001f2f072cc293b267002cc7dd41f317b07eb01ab36664790a4e84a49981936072c801f238c147d85e81c336b777307eac1c63007d4b10acc2a2c0065433042a277710718400941e70025099800ae0af1c2c5121e9856c2aaa0c1cbe0a8a325b54ac1602e400ad0ac1d30a73002a5498100a652105bd81afa074a02a207a2073c81aff6be0a480292a06dc06a8197c1ac065d85fc2930237002241bbf0020a3a00142afb006292b401894a90060a707aa001ca06dac01c1f88e80182888d80148b001099000c2aba0020aaec00c28e20020abac007a07907d075267266071a81ffc21adc18ac (cond (Nat.blt j 42) 0x4acc1878141cfb009e44d44c02e82f121390af06cd5fdc1b72074b0037288c10a29c3077841860b4c963a04ba93ac0132509c82e1c0b32763c2acbcc28a30a0adb942e15020106cc418737b20a9901ffe0a7b0506db951cc4281b4c973a065ce886c10171282713c9b42b828266e00b8541804186e7ad0a8fd51d8c6810ed85480430fc06cc4182a06cca17698e81004b09b120a90a0fc283907694a942a3b061a9ea401500edb74804010297c0030a7ac0142841be60050aa06fa4020cb0024bf002429f40080a7d401c29f60060a9cc0142aac0040ab8400c2bbb0020aef000f723b0fb5829785450a5f80372e0412b3081a370a09d8e49c829f50150c36e10e01074f4297b0af901ca50a88500a2fc2af1003bc3dc1b41ec8cc1981d08dcb7774c1b2e0afd81f7eb83da2b04406bd81b6b06cc41c750a5a41bb90a7ec3a91e6e1b696c16a4621075b01fea318520a041ca10a0a400f30690ef0770eb2331ddcc1aef0aefc1ca00a7f1826c081bb60a5981c7206d81d89cf1cf828281018aa003b863829f7067858d50e188681003a03b43b01c7d549a429f10aef029f9101f7706cf41b6c33173906da02b68865da2b0419740b8654804006f0ea743ad90716dc1c907dd0283a2aa065cc19696a10ab98d1f2181c7a48999ce01da21429700c1da606d908941b653e100b84320400e80e9 0x400c20f60fd0619000c8074e400c607e06f0033419c1865002341e2c0021230a3c40081e81d740032c1bb90020a306ee8017a0740760630ff1200f407e06006107f0a206eec1e7fb76ca2b06ddb68ac1b76c92b0428ea3380a3ca1d6886c17fc078cd0dd442813f6003641b6f00216e060d401c2001c440c0190c441001c03a580f5645ac3d01d04098c01fe03482870acf0cc1f95c075a000f4074505a98078641cc5c83a03cc186efa6310904cb8ce5a7f12ea075981864062bdf8defc2b3a001c43a13585a120720741700f20bc74ca63a0402994d417e07b8002e41a838d24c5942ec1b81c142ac62a07ee8776b431a0402d90c410076310042b337bc25d3294e812b30619802e58cc10accc1b6f07ec400e00b50bf0600e80e920d13f2a67c2f438c1aad329ce81b4ca53a06d3298e81074dcd32106181cc6882c1061802b2c0acb818617b507eb0186300c97400725b68ec12ab00227f07e9c0142a6e0050bb0da65480400c2a6d002336002dd027927a0600a0bc4a01aa23c206cf4183807e842a690a08c1db30a7c41f65))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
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
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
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
