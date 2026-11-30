import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,true)],[(18,false),(2203,false)],[(18,false)],[(3311,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100edb940400e200edb920400ac00fec860400aa00fec840400ad00ea9840400ab00ca9840400a900ca9820400a700ca9800400e900d98750400e700b98750400e500b98710400e300a98710400ac00edb660400aa00edb640400a800edb6204012100db9650400ff00db9630400fd00db9610400fb00cb9650400f900cb963040443dc02e6184100900db7610401c032dd94100d00d97610402c0325d9410090ed00b976104007b00c876104007900a87630400770a1009876504007507f00987630406402a6150101700a98520400790098757040077009875504007500987530400b900b965504006c00d765004006a00c765404006800b765004000000cf0403fb108100400a9846040000003f0402a610810018c0261d1410029c02e591c10029402e5914101800765460405801d951010140076542040000006f0403b6cc81014009873304007800b963704007600b963504007400b9633040000000f04021d8cc10040076536040000002f0401d94d010040098727040000001f040261c8c10180094322040580250c8010140064324040480190c8810100064320040380150c90100c0054322040280150c801008004321604018010c85010040043212040000007f04010c818100a005210504020014840c100600421030401000c840c10000002fc10032101040000009f04000023c1 0x401ec0ca98580401e50fec7580401f70edb7580401f50edb6580401bf0feca48040000004f043b729201009a87b83b6e9201007b03b6e5201006d83fb21201007a03b6e1201003f43b6a1201006d43aa61201006cc32a61201006b03fb1d201006f83b6dd201003cc3b69d201006983fb15201006e03b6d52010069c2a6152010079031d952010078829d95201008b06c03b6e8e01006b83b6e4e01006b03b6d8e01005ec3aa60a01005e432a60a01005c83fb1ca01006903b6d8a01005cc2a614a01006c031d94a01006b829d94a01005b42a610a01006a81d950a01005a42a60ca01006981d94ca01007883250ca01007802e50ca01006f82a50ca01006f02e10ca01006e82a10ca01006e029d0ca01006d825d0ca01006d021d0ca01006c82590ca01006c02190ca01006b81d90ca01006b02950ca01006a82550ca01006a02150ca01006981d50ca01006901950ca01004942a6146010048c2a610601005801d950601003fc2a60c601004f01d94c601003ec2a608601004e01d948601005d0310c8601005c8290c8601005c0250c8601005b8210c8601005b01d0c8601005a8190c8601005a0150c8601004a01d94c201004981d94820100588210c820100580190c8201002f003fb2d81002e803fb290100500feba40401660ea00edba40401640e800edba20400b200fec940400e4) (cond (Nat.blt j 3) 0x10039f72dc824100387fb5882410038f72d8824100e976e58824100ccccf661d88241002e7fb548241002dffb4c8241002d7fb584241002cffb4c424100ddc2c7fb48424100dd7ae48424100dcf6e48424100dc6e608424100dbf6dc8424100db6e5c8424100dacc9e61c8424100da7b588424100d9f6d88424100d97f948424100d8ff548424100d87ed48424100cff6d48424100cf76548424100cef6148424100ce6e148424100cde6148424100cd7d948424100ccf5948424100cc6d948424100cbe5508424100cb59508424100caff4c8424100ca7b4c8424100c9f6cc8424100c972cc8424100c8f64c8424100c86e4c8424100bfee0c8424100bf660c8424100bee5cc8424100be7d8c8424100bdf98c8424100bd758c8424100bced8c8424100bc7d4c8424100bbf54c8424100bb6d4c8424100badd4c8424100ba594c8424100ba89b83fb6ea010162380fecba8040501ec3b72ea01008d03fb2a201001dc3b72a20100b809903b6ea201008b83fb26201001c43b726201008f83b6e6201008b43faa6201008ac5c43b6a6201008a4000017c10cba9880402210feca780402af2330edba780402310edb9780401fb0fec87804022d0edb8780401620eda8780401f50feca58040603b72960100a848943b6e96010088c3b6e5601007b43fb21601007fc3b6e1601004d03b6a1601 (cond (Nat.blt j 4) 0x1012ffae594e41012f76e594e4100fd6e6194e41007c7fb5d0e4100896ea5d0e41007deea1d0e41011b7661d0e41011aee61d0e410079ffb590e41007a772d90e41012af6e590e4100f8ee6190e41010dd18661d90e41006f7fb550e4100796ea150e41007d2e9d50e41011fee5950e41006d7fb658a41011effae58a41011e46d772e58a4100ecf6e5d8a41010946deea1d8a410108d0b7661d8a41010850aee61d8a410069ffb654a41006a772dd4a4101096e61d4a4100687fb594a410068f72d94a4101197ae594a410118f6e594a41006beea594a4100de6e6194a41010f76e590a41005cffb64ca41005c7fb5cca4100696ea5cca4100fbee61cca41005affb58ca41005b772d8ca41010bfae58ca41010b76e58ca41005e6ea58ca4100d8ee618ca41004fffb54ca410059eea14ca41005dae9d4ca41010844f772e5864100ebcee6e61d864100edee61cc641004cffb58c64100fe76e58c641004bffb65824100fd7fae5824100fcc4bf72e5824100cb76e5d824100cac4f6ea5d824100df44beea1d824100dece96e61d824100487fb5942410048f72d9424100f97ae59424100f8f6e59424100f876e59024100dbcde661d90241003d7fb58c241003df72d8c24100ee7ae58c24100edf6e58c2410048eea58c241003affb54c241003a7fb50c241003c6ea10c24100397fb648241 0x1017b6086582c1017adc86582c1017a5486582c10179d086582c101794c86582c10178c86550281017848658c281016fc8650c281016f5086182c1016ecc86182c1016e486194281016dc86150281016d48618c281016cc8614c281016c48610c281016bd485d82c1016b5085d82c1016acc85d82c101580c9d94281014f905d94281014f169485d942810168c85d8c2810168485d4c281015fc85d0c281015f4c85942c1015ed485902c1015e54858c2c1015dd0858c2c1015d4c85842c1015cc8590c281015c50854c2c1015bc8550c281015b4854c4281012a4a97fb65da410129ffae5da4101294a9772e5da410128f72a5da41013d49ffb2e1da41013cc9ff72e1da41013c7b2a1da41013bf72a1da41013b53dfb261da41013ad3d77261da41013a53cfae61da410139d3c76e61da41013953bf2e61da41009affb659641014c7fae59641014bc9af72e5964100997fb659241014ac99f72e5924101197ae5d92410118f6e5d9241011849ceea5d9241012cc996ea1d9241012c52eee61d924100986ea1d5241012dee61d5241008cffb595241013e76e595241008bffb658e41013d48c772e58e41010bf6e5d8e41012876e1d8e41011fc8c6ea1d8e41011f529f661d8e41011ed296e61d8e41008deea5d4e41008a6ea1d4e41011fee61d4e41007effb594e41007f772d94e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1012fe92dd4e81012f692d94e8101af61d658ec101aee1d258ec1018e619258ec101ade1d254ec101aadad61da50ec101ace1e594e8101ab151d94e81010bf2dbb4ac101bcee5bb4ac1010af2cfb4ac1010a72df94ac1010a72df58ac10109f2d758ac1010972df4cac101a8661f4cac1010872db4cac101b8ee5b4cac101ad25750ca8101086a16dcac100ffea1ed8ac1019d661ed8ac100feea16d8ac1010aa9d6d8ac100fdea12d8ac10109a9ced8ac100fcea1ed4ac1019a661ed4ac100fbea12d4ac100fe6a5eccac100faea1eccac10198661eccac100f9ea1accac100f96a16ccac100fd29d6ccac1019fe596ccac100efea12ccac100ef6a2d94a8100eeea2dd0a8100f96a6d90a8100edea2d90a8100ed6a2e4ca8100f929ee4ca8100fc296e4ca810109692e4ca8100eb6a2dcca8100faa96dcca8100ea6a2d8ca8100ee29ed4ca81017f61d658ac1017ee1ce58ac1017bd7e61da4cac1017de1d64cac1017d61d24cac1017ce1e594a81017c61e590a81017be1e5cca81017b61e58ca81017ae1e54ca81018897a61e50ca81018821650ca81017f9d650ca81018a6e5b4c6c10189ee5b486c100d9ea1ecc6c1016f61d2586c1016c56ee1da4c6c1016e61d2486c1016de1e590681016d61e58c681016ce1e50c681016c61e588681016be1e548681016b61e4c8681016ae1ca582c1 (cond (Nat.blt j 7) 0x55f72df592c1016aea5f592c101fde61f592c10169ea57592c101fa61db252c1015e6a16e52c1016a29d6e52c101fb661ee12c1015fea5ed92c1015c6a1ed92c101f9e61ed92c1015e6a56d92c1015aea16d92c1015ea9d6d92c10159ea1ed52c101ef661ed52c10158ea2e5d2810168296e5d281015fa96e1d281014f6a2e55281015b29ee55281015aa9ee152810158ea6dd5281014d6a2dd5281014cea2d9528101ea61d6592c101e9e1e5d528101e961e59528101487b5bf4ec1013ffb67d8ec1013f7b5fd8ec1013efb5bd4ec1013ef2dbb4ec101efee5bb4ec1013df2df98ec101d8327b6ce8101cfb1fb6ce8101cf2dfb6ce8101cea5fb6ce8101ce217b6ce8101cdb13b6ce8101ebee5b6cec1013e6a5b6cec101eaee5b64ec1013972e758ec10138f2e358ec1013872df58ec1013bea5f58ec101cee61f58ec101dfee5b58ec1013a6a5758ec10139ea5358ec1012d72e754ec1012cf2db54ec101dd6e5b54ec101dcee5b50ec1012f6a7594e81012f6a5ee4ec1012bea12e4ec1012b6a12dcec1012dea5ed8ec1012a6a1ed8ec101bfe61ed8ec101296a16d8ec1012d29d6d8ec1012b6a52d8ec1011fea12d8ec1012ba9d2d8ec1012ea952d8ec101296a5ed4ec101bbe61ed4ec1011d6a12d4ec1013a692e60e810139e92e5ce810139692e1ce810138e92e54e810138692e14e81 0x56a95b003b58d415333ed0763108057a81d8c8601087421804034c8541b74d32b040063932bb6e6810018e2caedb8a040675cbed98a040062fb2bb6de810018bcc9edb7a040062eaa7b6de810018b8c8edb7a040062daa3b6de810018b4063a663b6de8100192deb9fd6b040061f2a3fb1a81001929663cb9ed6b040060ed9872dfb5ac1001861c97ed6b040060fee5fb5ac100183da97ed6b040062bf21fb5ac10018adb87ed6b040062aea1fb5ac10018a9062ce61fb5ac1001833c97eb6b0400629721fadac1001878c8edb6a040061db1fb6da81001874a7edb6a040061c8182997edb6a040061c0187b87edb6a040063a58972e771ac10018770628661f71ac10018e5621cb9db6b0407ffc97db6b0407fd62da97db6b040061bc1879987db6b040061b6a1f2dac100186b061d661f2dac1001869a87c96b0400619e1f2a5a81017b7b5bf96c1017afb5bf56c1017a7b5bed6c10179fb67d96c10179f2dbb56c10018abb96ed5b040060baa3b6d68100182c98edb5a040060ab1fb6d681001828a7edb5a0405bbcbed75a040061fee5b6d6c1016e72e7596c1016df2e3596c1016d72df596c1001831987d65b0405b1cbd975a0405b5a87b95b0405bfa97b65b0405b1a87b65b0400609e61ed96c1016b6a2e5d681001869b96ed4b0405a1cb8e94b0405a1cb9d64b04057fcb8d64b040)) (cond (Nat.blt j 9) 0x441afb87d64b042a1d4a0176242b59801dc818f66f20b24e60681d0d97f97a0fb8c061d018e04b07fc52e52c1767ee067066d54586c83faa16014981774711b97f906f2003fb6541426468fe9743905852e3a5ca81183fae160101db11b06d138163a21818ba4aa7f65285e20ac5261707e8061066bce406b13172008721205650695fcc1c9d0e582c14623e16d8ca8173856e358ca814385f40018eb063a5d9c39d295fc429d484037190c15bc16a7e26c19a9202550c601b95c64b0418b252020690b16a4641ac4b831a5f257c4283f6439630a04de4d310ece205f61658ca8106900b9850050c5cc0d0018e406389d816d91f9fa82813e8591ef150668d0c6582c1185950fc69c18ad4fb4b31d526b5f95ed5774233f1375248285e4198efd0bcb72e85b942a0440854318050d45f42a1486010018bf062f5ced1bd1e5f941ed3d402ea10411604ae00986330418a72655e73eb0cb8218050e06815c1d258ca814f334fecdb42a1c86011707509ae3590a8172400b98520418f146e849653a052e43fc4a44dc8bc7cca0b94108052e86a95058c2c1087541805d5258ec1854963b044b002a151010018b04a000976330418797f9448dd58c00097417056d55dd0658c281719630a04dd5d258c6810a871080421d0420113e01eac5ac02a1d101974d63b06a3b65e8101e9edd358ec1 (cond (Nat.blt j 10) 0x41c802ea4c410a9321805284021d50017fc0a87328042a1d0a010a8754804aa4cc51edd2e4ca8132656673e0a8421805fbc2dd4ca0184b932a046b5f8ee1f58ec10cb8748043a46a42e14ca01853960b051fc29063ef29c9c8ec0064993d818625740f85724f252c62062e065e07c88d8c8079210e582c1843961b0549018a60b7431804183947d1a14371bd0a00cb721804fa97a9c889d173ac7750ca721806e1358ec1a7cb84a042fc5fc8cc88edf64ca817a700b97500402e1d401064e08a0284186401eb418fb4eb060dd5a43b559d2b539d48588c18af0741b30a242f06e3c02150cc10a01aa07e187988a8bd03faa1e014f91771f9543960b051811c81cc1d4f81781be09aa55358ec132a3b6568176922a3001fd5fd07c4294a71ef0e74e14fb063d4182f0a6749653a054b94b06805c821d50a010875408047c95258c2810095425058b908098821d4860175b932a04077f0605f54bd060a42fd4e468dfec1d019e20614210661a547f1e7063b54ec18a12018c7e46fc93c75b56ed23f87b932a044060981f15220434476067063b8d932a0616e4ca8176b0018ff4b9060942ed4d45fc18e95375f11978c6d4f8480662401d084017694323fa75f0018fd7794b70608c2e54cc1805fd7bc5f5fd41b819bc6c1d50c6011f20cb87580418e55336c6dd1dc6fc025d80c12cfc8025d09c1 0x469d8849ac7ad6856ed8ddaf419b5069069b53a539c193116e3a15538d20ca8748042a1d06010a513046b3ab4bd47507532180401d080c1663853962b041a7c22e3a23a0230532960b0540a74bfb87d65b0429d48601061945ac894183a19d00431000505cc8281731960b051902a1cc601015e018e417a5f423e06662a84b521a05a737b53d62b04eda932d4e8101fc5ab019a45aa5701ba176574063817c08e818b807f53600ba971042a5d5201592d818fe36e0097327052bd88c0258c8016680688c1bc194cd05a94e021cc860171cca582c1739652a058c58bc8a47ec480db40254c9c14ac0ae11d4e58ac10853208041881832606005ad7ec21d4c60136c539621a06dd758ac17260001d4c881415320a06dd758ec10a841080432dd520184b721a061258868137c6fe0019a306684183d6839c3d5b21aad8d4a9538d2c50d5d658ca81774063882e1c86010e8061d60a58c2815225a45a200653030432e082011f407607a4f04e872e3594a8175ffc0065e818367b34d454187a0098653051293f432e152010d9d95f13812903902fc02e610010ae7fb0018323d07fc061d8036d94c1a87d65b041b837f85a12d94e814ddbd39c82407ab065c8026180c147b00ba871053d032e0ca01b8d653a06e1758ec1769087532805d4e582c1975d63b051f03a42c41b02849a9cd8006094196b)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x55541760b05577f0bdb73d62b04743aa4cb73a0418b81018e31e900b85410432a15201006b87d62b0439040002e1c8c10b7548721a0418bc0e1b8d975a040066a1d5358ec100d973304400cb754049e4dd5b842dcc86010032d502010cb54180551d88281547321a05dae5cf58ac1001a2b068b418646ff5fd5a90750f2064c5b5e7323064cc7a598c5fc2ec4d01aec56552b0a97328041b562a616d4c187750e3680f72c29508601547632a0552e4ca817f3062ec50c4bc2c03a9521cca81016a46c42e1cc60136a015f4c8c9d6d764ca810cb52180405385280b874280432e10a015a00019ff1717276e96b153f547631a052c02950420107d417630a055f82a5d06011001b65aa5ea1630fb1353366ac002f8b855ed5d4afd6cc18ff1b562f5e908cd43911bc6140067d84f1c81aa94984f84f45ec5815900060b9ba56c418fd1b362d277063bc1ab61354f52ed5e75737c2f018fb143cc19e162f1650761370a5431805aa0ac8af8cc84dd5e11b03dc3294860106182972e12810bf0019f30fa5270075427042a5d4a010a97428044f848d5900067bc19ed060995ad75bf1331611ab066e5814ceccadbdda854bd3f45c52841b8192f7e306f1360700638d5c41c97cd7c41c49948dc39c21d482010ea560529630a054dc2ae12e54a81070061b800608818e90b00a4061fd59d35169418f1 0x419f20640698018f00b7572009732405edda849c419eb21636737d0678c9807063b432e61601b95d64b06165cca810cb9528047f8025d48015f00019e967b0679403590d413647b00679819ea668985b64b0419200668419280087520058d97b018fb0a9521804f95b732a04fd8000db6330560cb9758041a3100b9733050bae5f58ec13f100a97540438032a5d601068dc18f6062ec8d403fae5017a872267242e0649418ef062c03fa5d6015e1066dcef6d9358ec1364066c25d2d8ec10bc5e106cec85e30619c59402d8c9810c7a82d4d9a972dd2811b522823d010a10d1d52d8ec107da8cb75a041fc79c193a985b62b040067d019ea0f0954b63b06932d8e81973b62b042a5502017be071001a7d069fc19fd069a5dc5bad9bd8e58bd7ec8ec025d88c10098623047bc025d90c116c065e83faa120116000a8740043fa9d2010ab007654004db9988b801b019e8066f87e87990b90b1cb1ca8598bc9090ed055fa3b64300b87418042e0c86014fa832960b0419c2d41e40069d02e4c86010bd56b063985e819e3543760b0419701783c230190b7ec0650019e13fd0750a85418042be152d8ec1831960b0418b90cb8318044e04b832e106010b8418620a042e1e9d060c8281b83d62b040066b819b8547621a05954b721a05f810f85246062c418bd854b93b047b470018b7066a8d2b44d4) (cond (Nat.blt j 14) 0x449c32a10601239849521a0522370fd0cb95480418bcb95d62b04006aa93a01aa606ac0032a1101a4cb93a0440bca8cb95a043b83dd524c8681062d8500025500810095412044a83dc18751b3b93d62b06124c8681001a7e4bc069f01aa006a981d01af06b87aa6e46e2984b63b0419b3065f02a01a6d066f43fa612010b22ba066ae932e0e8118a895371008541204214c86010ef0eb0a941080418aa94b521a045d14a45d40069f81b30067882a5506010bf0e7548321a04197706298390006bac1af300d9633041afa541dc1a01aa8064e19883fc365cca010682b96a14d3dc2e03cd2d428caa13b41fc192349adc19700a7198f44e262dd4a810087422041a670ed98280419f4638984d63b04063c143e82a550a0163906c96165d0a8198b742a0450698400f52b006dac3dc3e418ea066d2616d8ec10620a853280402148481068f662dcca8143c00db733041d8fec18ffa9ed75a059e032a55201001ab86305c01d50cc1069d419250ec2a72760644a30e10a65c1ae700d7633041e019220feb9880432e6120156125cca8158b6272341d8a46c43a43a9525cca81660062f0ef0183ab9ed75a06e57586c13f0009521006e75cca8124006f069ac7539243faa0a0126a3b5d6815ef6f71ae75d0a81003e2e75d4a8100974200432e486010cb9428057a6e5358ec101ef5edc18ef0019f0 (cond (Nat.blt j 15) 0x50516430a0407f27ee4ae975d64b04cd02a1d46010ca875805d6508681070b94d32b0419f4a5cb94a0401330ff0632819bd0bd0f206dd5e8ddbcdcc1abb062e4187b3310618d2b5f9dbc4cc818fb3331a8065a5ab97d31b06e5f4cac1009721006165c86810e8b9d642a05be18651a03b82a1442010cb95180590097512040684a83d83981bee06c9819b67fc7a27367340fb0fc3a0201af806bc8cab6d950e41060e4dccdac80fe9818041cc3e2e6150e4198b321a041c0ca802d8c9c1060dc19a5063fea32d968113c133003d4de4976506aadcbddec1bab066bc196f064f45e0836d36533f0fe9858043fa60a011af0f1985b32b0662d8ca816b13232be065fc02a1d5013a40f77b406299d6d90a810e36e71c000db6370419355b772706781cf41aa377306284be5ebdae4193300db64304aa8021c85012be42d06ade62d90a816e216c085421804255086014300bc3fe2a006aa819e3328008751004be4bc545d8c281066cc2a5442010e995b721a055b000f10bd0ad06ca41b7906bb4197d14ceccdcccccc403fae1010e107a0fe875804385a36797ed63a042e458586a406ad800ed0b90a906ba41b2b06ccc2e01882dc1bb606106aec1ab506acc6dc01d50d410e44f200753270419bc0ef67d00db97105b813065d01d42a5ed8294190adc32e502010cb9418047066f72bb66281 0x4ff4c071cc1937061b45539b95ed3b040258c98136c175372009652005de00073b81bf54419ef4936f3065e419e900d631305ba836e45f837576e729631a0419390002590c01072064e5dec1996001d4cd1d65886816e3779070001ba63343f2068d01bee00ed965041ce61a900cb984044c81d93f0cb002a1d40107007132f3edcafeb8a04a8cb0fca75804193152976f065b419bd1f9070975d31b041c32bb65e81070069880070072fc6881be600d96370419bf0cb9328076e4c4241754931b05b81d524cac1067a53201b790648cdec1965066d5add7f477f15e52ed0d260676706013706276b060d53c5d6590a81324001c3f7e507e00a8756053b8021d50c14a7060c4a7801d88401766001bf3070edf849ec5dc194d0cb9718041bb8009754305ccd51d8c2812450086546041b2107d6fd06be76e550e4173c060982d01e432a0860163f017c01bb247c4aa077060901af87b03356a467a55cf94990c2816bb0ca871804d902c1c654828130016c6b6e5d524100cb97404ac57a81c2e7b406fb81b662f415cd0d1240c18227fe676b7d642a04cb8dec0117a01af07a832d67c67235cc1cd84c21658868119b70d20006fa802a614415e506ea4015084011b832312c67a2fd985d32b06e574cac100b963105eb5600965100470718802d90d010096420041bfa859421a076e50c241))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x13613f43f506e8d306fc41beb0053210059a36e54c641008531504d9002a1d08100a95340402a14d013370a83218045064c1198b07b068b83f29d20106da60e594a81ca7ed6b052d41af2066fc4f83001d33071805d833e4060b12d04d819be06bc6e4f54ac113c000194c9c100d653504019484c1b9ed65a04ac419ee3fc13d06bac4dc006985ee54065cc184ef41a6d001c723e41f41b30b0069f8fd1c902a58ca013ac007632204edc02a595413b032963b069a5d09441ec5b63132b001c6e06fb1c8002a1c8810fea728047b819c32e1ca013bd0763208041d2b241a76070b81c301ae129067c1d914a58c681549632a041936db63109069fb6568100b64350429d50a01875b64b042ccdb4b880069b81c281e41a316e06f801ce806ec01b6c072981ca4065a0182424cd01cee10280e416a25b58ca81b95d63b04dec690e8517a8001b69065941bb7074801ca3181ceb06ccc77fb301b01b654bb07095fdc182106eb41ce53341419f9661096c419737af7b372d06e841d0edc1cc48c1d428000e36f06203a50ca872805dfc7121db9530904006d94196106ecc1cfc071fc01950cc1073981b2e531640b05fd4606cfd2d5fec1cbf53f00ed43505ba98f0dfc5f1ca54c681b95d43b0400698560a506fed7067d5b0738c1a231b706d0cb9728041c7a060805801c3a06ec81c8d802a54ca01 (cond (Nat.blt j 18) 0x4021d4c8106aa90e41c6e16eb75d64b0459c025d4d4132806b981ae40feb758051e1ddd8a419e95f97f900db931043f4006c942e0193327b0f40a86c32e54e010c5a17b9198025d4dc13fd1634210719c1c237b106b941abf2343b11663b806ce11fc0278608e81b22072f08dc3c41c283b246530df4ae01b31201a7c7f000d98550419e3b8ed95a046c21fb65681c8ed95a046941b27a7c854a043fa1d20106fc1ad00271230070850f8ac4a803a8dd8eadac5107e06b430101abd06ad4014c8441008532604d37f2d1d41b22009ba1f2e56816ad073dc32e542010096502046a03907d41c35070bc6b9ab4eac1a40321d08106dc83470325db875290419e33254af143901ac000cb954041b3c06bea931d4e811a732aa7cb95a0548ee4fb4ac10a75318041a2db53d21b040071ec9848803f47b161eb06bac036e54c1481c20228064f83fc02e54941b95ed2b045f01932068a81a2800d321306e57486c1070a81c26070901c204d0a59f909032a1460126a0a8740804a32137467a2f1db95329042a54c601653d21b0418ae5f596c1522067c032e5d20116f531620b041b29749310a045d2e4f486c1003fdd52486c1001ab906c0639c1d681430fd5a30097513043dc022d0cb9818041ab6075976e54424100985110402e61581068c432a14a01074fd51e70e41b30cb9838042806c41bb7 0x12bc3ea4316f724342b3a73a63ac713dffae4ca4106f948c40066dffae4824106fc07063e89e5a3f722900ca84204321d52013e706fa81ae44fc3bf37d466281af800b952407ae7d96c1001cb1074aca882d4eb9d652a040194c841067dcac9bb41be917e072d4acc19fb4b33e0072c5384036e48c1063c832e60a010098213049bc1d2807380ba04412fd3d8fb45d07fc19aa069e8efc1abc3b737543e0095203041aefa8d952a055d80063b44e81cab067d5c8d08419f126c072a41d2500d9653052a01ca40663fa3760a73752c88b2a3596c10e40a706ed9d2548681749531a047f82807ec1aa7069dc2b02a82ac0072801ca4072981caa063a099c4d41d20066d8193c56e00ed655041c7b076c41cab071dc1c2d72743006aec025484414ba069a80254c54100b5325041d62063a818e8067a25d354ec16fd6e7072ccfdcaed2c8fc4db4db02f1d24c86810018e126053b062e6a32e5e8106ead3d01fee5fb56c1068b419ad064cd58c186f071cc1ca3070941ab10698ee5f54ac167eb97d53b04025c8481849721a049a05071dc1c75071cc25cc86016b4b94d53b047b818653a51e60b3419320a040061bc1afbb9d632a058a8017713500aa079402e5d5410097542045d002c1b700e2072850bd3b41939a87d64b052d802a1d54106cb41ce72a32622e30ca853804032a150107a46e3b8)) (cond (Nat.blt j 20) 0x5e94fe54075f50a85854f0fe04a81e75074bc19ff0764218041d2628196a06fa0196e006543704019509c13f2bae6281074e41c3406fc8d9693258e81281b28c96ed2b0403b58941060f030fa3f80a306da829327b5968114006ee019662e500dcb9704196106efc3d4c12106d9f59504241a4c953a050bf257b4ac127200035884c11848c3fc481d258868112106bc44803c41dc3bc3ec000b9325041aff46b7713e8073eddccf9c01d50481075a8fdc4b8193c0610ed074b02d81afa3361b7654d21b069fb596810f9780073e419e5075c41dfa0698c197952d0668c7077c5a8580a87508047d47d9d6590681759321a0499160e706fa5806bd0eb1d65042811f6b94d21b040068f549c19771b20f3077f419ab065f5aac1d6b065cc1ab3077d01e39075421805026006ee47071061d8ef13f19f8182e719320a055098c2c10a74218041ae7719420a069f2e52811ed001d64065b01a36520065d81df6066901ded288e81bb3065c03b01cec066e0c0bd06ba86678009654004ed43988f1d25946810e3516320a05d2544281013ec196b1a60739c19b3073a46546320a0470a754180470b5060fc6a13bdc6550281001ce3066bceb06a99bc183d0619d518c8681db93209041d504201416320a0404be73242c00aa82f56281cb5072e41cbb072fcaf46a018fd16a074ccb068941a214bd733 (cond (Nat.blt j 21) 0x146527a7f2724079f41ae60ba00014c84812fc465066e81df0075d81d78075f01ee0069f01a22068f01a2a5ae5af06b90536d215ee13258e8185c963a04fb01caa0c8521804d7ab060d4dd81ba506aecf8d7bc3800070b81c3f0789819fe5aa4b7075c802610d4100cba81041d6c077c01af8069c819a25e257706ae93b0ea9ef01ab82e37a82f04a33e83b647006e8818fe060b8fb4006af419b3077a41db9070b41c273665743e77a785a963a0402d8c941370db63209041b7e06ad178818443bc47a415ec19fe0ca9748041c55e019ed8f486c106db00066b4d815b95b0215042010c85418055ae1725ce8136adb97429076e5cca410c97418050e4006fe01d66068c81f0adc1cb0074c81a363a10758819a6325062066881c20076f324fb4ac144c5610c9654805bc019f800c963505b42c5b517b0963218045f870c9754804329d520106e893b82a76e5d4a417ff5b713f7e106db41c710cb654804182132e4e810d5a01f519c07b0664427db6532904000db955041d35074dc19792f8076c41aed069b419f3065f41929074b41e63074f41cbf06dbd5b46c02d9ecddf5088aa0285ffc2fc1c6b0c87218056c323b65e81069ed0565b97d62b044d80065d41dad075dcb12c0095320043065e1880a881aa4984d53b04052e0a965480419e5ca9ed6b04006f85306cc4aa91f5e8cfe81d2d 0x1068b8183600974370419fb009754004eacce4cf4025d048123e09532180443394f60688819b8417620a041cf406ddc1bb733e1e8364185c94c9d82c1001a27067d4e9a1254c681087942a01b746aa574066d81bf816c16902125d4e81849752a054dd88681066a01bee332334004a81dbd078dcf81fec4a41cf362507c9c1dbb3b0146531073dcd4bf078e41db97e907a4bc4c306efc18650ba4e3466060c42ad3a01b61068955bc1969849652a041c20065b0a91aa04cc02d2f41e01e25071ef25f58ec1076e81e343bd7f8126073c01f24076e0eb42e50860100984270432a1020132a078cc192b849610a041bb4096d81a6e14b27e741962281b3a0a4004b81a21067f4035945c11b80a2974d51b040064997e81db2078b0ed5fc01cec0087536052cc1e2d076b40194c941069a050853108056753961b065cf486c1060841ec1aab06cc53801bbd4b853f06fc4193d679124001a723ae5e815f30789c1da7076b421af116f52881e41b2f001b3206ab1aa12c1fe92cd4c6582c100032e5d810ef0cb731804036484c1b73d92b04000db93304c841ae207007f06dd16d01ba41a9849310a04c5d882817721a4849731a05c003ac1de8070f01c365f41ba5fa063072d01af60ea84c973a04984ca73a05295ee818640065313047ad206eb421cc420106df1ce588681075001d7c069a01d7a))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14fe46a001ea156707a8c6801e2b06bdc1e2707dc41df5069acba90ac657b060d418657b142a06dbc1be563d63f0ea06ad41ab306aac4cc2c002a1d1811205c1e38073c56b841647b200a7541044c8c98c904cc03b4c94116a070984d04d400789c1af307db459c1bff066ac4c8c9d8c4c904e9ebc4e04d80078881e24079f803b65841079ec700db657041ab806cc81bb26e600ed653041f2d076a57fc1df7070cc03a595c1636069a81a66070e358f94ac1953e52b0488018ea061e98b94b0362f067b93a80077dc1867077ec1e2107d8c606e8c1afd06a858895d9be57fd4ac3aa10601437061a8010c40814e14f000ea875043a9d06014ef13e064c53993b53a40079c14d81e7216f07d8002108401077ac02610841077e01ae4077d0677e0608818f2060c818ba00db93504036cc8c13f500db623041b396270ee6290b406fb41bf3069fc1a7d069d41e8d8ea32e5281072ec4844b9df03f4bc44803f84d801f3077cc1abf077d4d893fc5d031292b609584bc17cc3f43f81ef406cf44d44cc0077c81abe077c01e6a77a6f210186806ec81a725f036012e072e47880079a45981def0097541054f9bc0277c06198de41bb006ce81a706225ee33e36a072dccf44a8bc01be8001a2f27c0779d58d2e52f85b8762906ef41cf836a364001dea07990fb41828077a0ef41de653c06bc01b78 0x14791c1be906bfc1e3d062b41aa5062ac1e6506cc41e67203a86144654a41efd1a847f530079cff994ca41531302a14c601001ef407bc81e64062804841ba6478477078e9fa99891b8de52841a76060c818ac47f065e12813994d13e00073bc1ef307bc41e3d5b80ea8748041be4078e01af473a062b01ae20ff06e90182e4a0561067b198d1e41eb0474feb6329041b3d4754740629c1e6107e8c03fb5941005431007f994c641562071a027e463c4684e037347b065c81a7006298006ec4f4ff07bcd1d614e586c1079a018a8674ca8e65b06e1758ac162b001e3506e8418ad0087412041e2e07ab15c818a807ab86ac1b7a069d8187c2e33f52363a75aa3b22a90098531041b06b433aa074f820ba5a366f524001a743f3078b0187c73c1b5074008cc1a733f23ae12c070841c312342360af23507922e1b4001ee4078a81ea856e062901eaa1a7078c018a8078c81afe078d01eb846700d7623041c2506cd41b33065a41b2f06cac4a82d85d13ec8b08c41c2f37f4fc074e8e988d048c8cc59c8c8e886a48b40078c01b20078b01f76077e81ea00c1aac06b901b3e6f246b07ce81e24071804664b63e52b04a061a55fc007af81e26061d81df8078a82e81f74101eaa06ec81b2c06ac18c56951903b55f94e81b7206dd107fc07ba82e5d520173900b9752051ac1a607fc061d91a11a41962) (cond (Nat.blt j 25) 0x41ae2291841ea206db81b7256b56c27d007641204880025d04c12ba3fb06ef0780d179075cc1c7e00d5213046b01e733a006ecc1bad1b6081be91e11b75351b81be2781b53f0006079f81b6a5686ab07bb04f4357927d27e307f45c06d03b59520106706e06c001d2e079f81abc111bd9f45e01ab8074d81e7c06da1595aa41e74060919f0eccdf91f11b01b7c06aa02a1502014be4eb1714fe4ff5a7076904d0fdcfc29325ce813f56ec071a0006a9db9cd001f38d65320905588fe418eba85c63b057912e75d504241005a8f889941ebc071c83011cc9cc1ebd432320079ac1e6f079c41e75074f81eeb07dd0ca0fa018e96731b6075f179d4f14f57854f9ab45a5588532706ebcf841ebb161974d21b041be2071c32a3b56c112c22bfd6543905ae8007ac41e6b079c4ff595358ec13bc13d06ac800799418b506ab418b307ba41bf106bbc1ab512c06ec4183b4ad569067dc26662419ab062fc1b7d001efe07bf01d3506bb84ac1bb0060e99bc1da207af1280e06da92892841ab406fc01e64062d01e6e5ada87d63b041a7f56956b06de5d956a018b7099ad1ddddd2a8006fb92a95ac19f65f8079997859b41b6807989e5b55631b30ea85480528403aa1101061f01e7600eca4304fa4032a1001568075e15a9aa80073cc1ef706b9c4901ba9060cc1e615bc06d8d1e96419a11f81eb5 (cond (Nat.blt j 26) 0x59534cac1001d6c0624ba2451e206be81c246ee07f901b7413f1b0076846d81af6075d01efc00eca910419cae41eb906e947e40258c9c11f21ee061906a10a5688acea5bb4ac11ee072d47bcac07c00075a1e141901f2e28d892d8ad86c81af2075c01af647507ad81ba207ab81eb207ad01eb807ff0192c647e5bad5fd6816848d4bc06a018c7b01dbf4271ad2b222e1b40dac9d2594a812b3073dc1cb322c1b4001d661b006bc01d6e06fa325bb56c107ae41ca9006692c81af247107ca01eae07ad01b3a2336e613806ff1ac8207a89ab81f7007199ea85e41aa2072c042a5063d8007cfc1d652e9172070941ead1760087534044bd6b8006cddb8c1bf906bbd746e07c941eab077947dc1de17271f8178a87db5b045cc19746aa073901be207a880552b4ab41ea5063d41aed4a046c07c8c1f2507aa41eab07abc9201baf06cd41b6f22e07e6e10758c4cc1e01bf706fc5ab9ab52b1aef29358ec15200639818bc067063801de20f25aa076f8407900b65350579da9c1bb9070e48941aef07ac41a7b175072845d2a1f54ac10109048c688321cc60107298025cc4c12aa00239298a994143001ae53519019bd421076001ea206da01efc063e81b2406fb9ae01fae06cf84a4fc81d6b060c0c07a901b703ff1a81e417d072986f81ca2067f0182c1ad3a11ae1e60a74108046bc6dc6c000fd 0x106cdc1fd2d952f613406fdd39c7cc1b33076c41f6d7697730c97528042b81abca8c975a045ec01d4c8c1071986b45d01e26c8ed65a045f43214c601066c04c41d20001da306cc41e52c05dc1ef34e46f25650718cf06fc4807bb41eef1ed06cb41dab07d9c3b8a763181935064ac18fd26e1a10749c1cff07b941c256ed1b606167f00754370401d4c84112e1a813d0c97318076dcc4241001eee06cb01d12fdbb5580a06fb0283207d898f08d10ec1dfe46d76409e1b5538066981cfa00900db975041b2a0724a907b981f6006ae81cf0071f819a26e612b1af074b00321d501173001b280704a7181ee407cf81c2c06fd81c762624e707bb81ab8064881cbe43726b26e001b2706f4a607b94193d140258c88107cf96bc1a42077bc6f01e1ce81c2a001d770c1f3307b8c193b06c941b52901a97809cf6e5d4e415af2e00a0a9bc58d019d6b81ebc07b807801b20075f90e46ec788bf889116e012506de01d2673606b17d5b65f04340ff1e32e207388006b07b8c1baf06c8c1ee54e3481c4407eec186b6e31ec3e03e1070b47ac7b47b86e488802e4c8c1222076d48907b95e29532cec13e20659c7b81cbf00f501a1380dfcb801b200a0987bd8b8b070a87a1bd01fea07fa01b7a0065323045905986d41eed181a6323e067e402a1c4816e85a85ae0fea718047b41869a75ed3b0478c1cb4))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x107ff0ecccfdd254ca8133f001dbe076e828af18fccfd00258c58106df53f01ea307bfd0b4bdd3c8b3bdeb9f63b0448cebf1fae56814ac0c75318041da027d6aa53a52a53c06c913e8006de41fb10a1ac1d002590dc1741b300093213041dab06b9c1da9076dc1ceb074e55072ec1cb700d943504f8d3d54a4d9003661141076b522528c5881e28077f01ee54361f973107bcc1de17360095322059b4e9d2952a8c909a8bb93a42a150a010a75328041cb4676075e89d43ae5d601079943210860152000b9737041af984b732a040077f90ac032a1d0100ca87204e8432a1ce010ca83280418b1077d81d330669ea3b64e8107bb1a901db46ac729068e81f3857c00b9537041ca9a85d63b04f0c8532804006ad01ca80a0d81d7800b943504eade07694dc41d75072b4186b064cc1aed07ae4321cca01009732004025cc88100b9725040365cd412fe4fe27f1e86a7076c81df9074076a8ec2172e5281060959881ebf064cdbf46f805c282e06cf01efe07be01ef40a44bb4ef6fd58231ed81b3406cc9ee81c620789c1f2a064d91c54d0cd9de01a41bb06f801906fed3ac1b3b0a34ba07bdc286107dc58dcbe81823138141c3f4fa4ea4fd064d519d1a0a881e3166b46512e06b84ff51b81b27078982d81b33078b55bc5851a80215008146a57d073a11b2a1758ac1c8eb95a046880076a41ef3 (cond (Nat.blt j 29) 0x146ed65310905088ffc006de0ffcfe41d6806dda9dbb52c1a85ed4b0419f407cf1dcdcf3590c4241527431a0400a0bde84f81ba41ae177606db41d31067ec2fcfccf07d841bbd42a3e507fad8915fdbc0ff15f5eddab81e647390649419f1074cc1b0fdcdb4fe4fc000a0b81f3e7a0070d827b006b802f828ed3f23800634301f606eed4e81f3d079b060b90789c1df7077ec192b081c4fc57bc1e6806b841d8fb81dd3b0cf1c84006ee94e450b8077e832e5ce01077cdb94196f06142e1f4077d41929078941f3b5792bc0684380065431053981e3f48da01d7a3eb0097211041abd770001fe41c207dd0c001e2707f8dd19afc02a5cd0122d4f027007fb0037259c10098741058a9dfd8ec3d59f9993718c82410fa015801df006ce95c97dc007884282106ebd4b81fb107ef5dcc9ac1bab078a41ab33b1849632a05d9ced01b601c1d287e023f07df0ed4553e0d8c6a325d28106cd5af40224db9743905ae149c1b61063d418f736a0c006ab9d8cda95a9d88ab5add90678018f627106d835950c241001ffa07ed9db0ead7bdad01ba83f506ab0ec1d85aed5a9e88da0f9c1e2f7606b5066f818f407be8427c1d4dc0077cc1f2907ed428b80779d580e907536b9d654a041ef206ab9950c424100a974405cf6e5f592c1729431a04f840077845b89d41ef3066ddab9d32e4a81079f034774b6 0x10a1a81c72076c81c740a4841b3a06a893d95812c57c81ee507ae42072f81b32101bf04ef67a4f14f34f2001fe506a941fa90a38d3a91e81bf34b706c941b716e17fb3e14b94e4001aa4070c01c725e30a1a01c70076c13b92dc3991981b6e06dc01b7207af538d58430828e2072f13a41bf2001b2f065dc1bed2fe0215258ac1954d32b05980eb41ae0276002863071ac1c6d4b27f55392fe07ac93acbfc00a4ec2860582c81b2e42d7e373606ee81bbc075f81a686c1d6e070d8183807e881c7e076917c418e40c1fac081f7c06f80196876f0019b7060dc1d6d068fc37f666f73101406ee81836076881c3407e8178419360c1a3e008743105cc99b40075a95070c81f7c06ef1cf550e182c107dcc1fa9063e4196d42d779001e7400ecb93040079d0af8007a9402ea5cc1001ea86b9001ea76ff001e6f00dcb630400a1adbcc00a1b0025d91c10028687ae00286900976370400a19dee400a0d002e188c10028626f200286376a001e620a189ed0fcdbf01af47a906e801d64068b83c83aa1ca0107fbd0941ff106e841ffd63600a872404fd029d8ca013ef2a906fa41e6706fb568127dde81f7107dac02a14801401d667fe27d07ee81e7f3f30fea528069725d2814aba5ed64a05e85bd819ff06dfd2884215fd3fc0259488177b06e894a50c681074fc907d8c0426009753606a7b59681)) (cond (Nat.blt j 31) 0x106afd4cd5f50bd3b98bc1ef6754962b05df01b626fe3fe52106ec0e95be01b6a066e8d80cfc19000c1a2f381fb30739c19f52380a4b8ac928de0a5f81b7500943130538800a2841fff4c19f3236068b4c0a28c1cab075d41deb072b41cb3071fc1af9064cc1bfd07f9ddc1ee4bd01cf72896b4118ad64e42f5b64d32b041c2807c955a0032a1481065dc007af01c68072a97ec1de8072067071901ee252c16552e3ad38325c8601529421eca97390418a60ca921807fad90e4106c90197207089588007adc19eb22e06be41c6307295788287b0728cb912d418613851f70669d49d5c8ea40077881caa0a1e01ff628192a7b0527630a041bf30688c0354c8c107e99cd01c60072896fc1d6a14e84707091aa44dd4915c6dd74cac13a54f20668c19a172b0a9421805065482814fd56a01b070e01eb60a0f85901dbc071f88072901c7037d06fb81fb85203a10a97218057a018710738c252253a06fe40076e81ca206fb01c3a071f17b4ded3f94801c6e07ed818b407390287007fbad974cac106485e9c19655f50d3b03aa1460156e001db7071fc1be9070dc1c795ea3784fb4fd071ac1fb30a1bc1c77061cc1826072fe5d74cac15ea4ff56c5204fe537001c35071dd2881db511fb90f41be70075212041c7a069c01c78060b92cd1cd7d01ee707aec4073812b41bf2729421a059ed3cd3d00 (cond (Nat.blt j 32) 0x41f3206cfcd85afc018c072a81cec63d068c81a6c076d01e2a0a5ac296d0a9072981f240a380187e6f307af81ef007ae01eb607ad1ee21524cac107fbc1a21401ba30748d89cc98f1c8db65429041c6407cd5ce323ad9681a7c965a04bc01f2d06ce8cf1ae801c1a2d0699c1daf0789428bd5ee0a5a02901ca107bfc1ca50a3cc1ced072e41879070dc282107bac1eb307ac41eaf074c41feb06ccc19fd301877073fccb988c19230c9642804a062f21f259681eb6fd3b041ef6071801c3e07cf5fc329fadac185c964a041b3657e3216e9001c7f073857f81a61077fc1f81c7b07be428b506007f941cf9773381c3b2a0281ce7070c430718c019509417ae067a819e4061cdde86a81cf243e062c15898001cbf068fde07f8c1cf7077f4c070e42d98cc8072c41ff90064303041c624ff073901c2e068901dba2be071901ec1c7807bd832594a01c96ed3b041e3600db313041bab00872100428ae07ee95901b34065803aa086017e1062cd3e01ceb06fa4e918900072e01a385c1fbc073c01df6141c320af62c06dd1da8182f070a01ab2072e90d92d4689e8c01d084810678429a4070e41833009542005ca5506816214f652c070e4006b981df2072d081970c182b07091f072d8021d494163177f100077c01a32441fb6764115070d06073a81ae4067f00364c8c10a29c1caf072c4293e 0x10c95328053dc1f20539085a50c5a912901f261fa2ff068d028fa0a6f1aac1ce40658819ec066b01f384340a0e9fa419f2062c81aba0a1994d818a4365009145ac61c1f25071ec1e37207e41f2f0a6f41dbd07c8c29210a4ac4078b41ab30658419ab071b46881f377e80c97328041ab86a46a22f4caeb97a041f7c0623620a18c18a10060c963280459c03258d010c93218041c75078c432594e010a6d81db6072f028fa66f121061f428600a0e81a24215e81f6f372002e81cb707cd41e3b077941a7f0698dd5d107ff41cf90e11818af0076324041c6c07ba01ee6061cd3d41a3206106f8881170759870a0d828340c863280419b7c86ed4b041f65002d81cb307cc59077842062ac1ee378c068bcd4c1e37072dc1db1071d419ff6ff5750cdb41f6a00c07fe01cf40bc498068f81e360a5dc2d41cb207cc01cb60a5ec1af2073e86d01eea07b901ee206eb81a2e74b0d3067f81c745746fe36ca5c964a041f68002cc1cb007cbb253b4ec1072cc2965074fd5b0282f071d419b10a76218043258860107cfa9db252c10798b21bb4ec107cd83218820136406d8032a19601002078b0296037b0a0a01c6a074e09007341cab073b58f81a33078ac296c0a5b82a81ca707c9428e1082975073bc1d2566b1a907afc1eb907adc1eb50d48c1a2349ee58a4ca1106e9492840719c1f3873b1462f5)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x49a81dac124068a860a1c9da1ef4307fe01ab006b801f62079f01f687f3072882868062e41d76075e1fd9ffc186c061c01ce6072f818327f884b652a041ff5009a02870766079904bc50661a806fa9ee43aa10a01278071dc3a908601001ceb0a1fc1865062fc18bd067a400621a424287e103cc8072d01f38079c0207980192a06aa84b01e6a06f801ca6066d818280f40a1c8286e060cc1a3a068f0286c061881861066e018be072801cb2062cc29818b50618c186d069b01fab061b800c1843c81cb3079bc292916c0a8b081a357057a1605710097311041b387ae0060a49df1a1073e428b70a2d49847dc182367813e16f00a96340459428bc062d03aa5d20143b079eea5bb56c101b0ec07cd406820eb0c1f34019073cc28b523b062d1a98025aaca2d817a073c83a41f2e103062cc296c0eb985805ffc40075839c1f2c00f64350428fd1606a8075ec5dc1cef0a1cc286d068dc186b5ad083b05fce941bfb07e899f96c00061a85cc1e3000feb9507ae7d92c15610fc0a0d9cc81c72e94f63b04283b0a0e4187e066ec18b87640618c186607ea004029e20a2a838403c28ff067dc1d7d6b00a2ac29e10e000e073a028fe4f94626af067d80345bc1ce70a3f4292528953c2c29bf071fc1f2307c9dab81e3b30516c084b118419f500292430816e24a07c981c7e078e8b07cc803259501 (cond (Nat.blt j 35) 0x41cb200c954405ba327b5d6816bf06ab000a5bdbe01b33781ea30a2ec1a7d73a072f428f50738c1fc784025cc9815c4dc1d3407ec9b98c95b916f01ce0070918dbadfd8ec16b8c9eb75a0599c1cd5a40134074c41faf6f7681e7f0a5adbd01b2f0a3c41cbf0740659c1ec6f545aa0a3f42a685ab0097316048ac28b647f07091b857e41ce407a8ae7594e814f207dfc25d4ca017fd069d9ccc1ca8072d9b856d8bfc00771b941698bed6079ec4f44c01d2d07eac29671d8bc50658c0325d1011a40a1e01fa40c1cba07cf81f7006f5327794743e13b007dd8e8819f6075f8287606ef36d94c2410e90738c04c1d0eb47d07f80224073139078c41ea7063fc1aa13ac776072841f3907dc41a716ba0a1cc3bc1da14ec43a0975218041ce8010074fc28a7079d41c44a81d2707e941cb30c9742804193c076c81ea4071f81ce86b75f1008381d3d0a2941e7306f0a6c828751018390ca842804a072c11a4196417e076c0025d08816b56b607a841c7b07395ad17b800749856a52c1b06b85e4417c081f66078a998819622e9001d2511a901ac5e029ae0a1c4a079bc6b44901d2107dfdad1b9d8c9a94bec1caf0691eb661c9ed63a05fc01e72072c800691ab57833e201e6d2214644e3072b41f3f07d941f6342b063c41a7306bcc1ff51e23ad007074d8287e125073d81a04ac293e073c01930 0x1342981f41dac0a3d05ec1d6c0be075e01fb8081925064cdcac28350759819a606ac01e207f300c101aa52028ed07c0bd1a30ea8528041929066c81d3c07bc10dd8c28100914021d51c10a3a42842aa40780769c28ef0b9172075bc1fed075cc29a966e73a1c1dfd5a1077ec1fb3074e429af57f0669419af06385c9a1658c68113b0618c18ff068f8ef07a21725d28100507e0750769028ec077f02d85bc1d6c07fa81d700a6981a7887a964a041df166a736b64db3b076d90c241077dc1df507eb41f7b0748c29a90679c197f72007f8449c192e3fe06fe428f1074cdcc41da5060f818bb001c42985ac1d6807f9829a20a3b85069d01a7e008754604036d914100db541041a31077ed8d49dc1ab5002b87c019d6f4e8c28ea06d0a5f828be060309992a54a17cdca02a7907ef0025d0cc10649c8063fc193c0cb7428045115c90a58c6816f34ad07eac28ab081a2d06aac18af07db406305828a6074a0007edc1a029b10a916c06cfc1c330d79d4ec1ce307af40721064cc1b3e06580329d0a01001942976073e01f7c07e881fa007ad01ab006cf0192e062a428605b207eb2d9758ec13e00689e9d758ec10618c05428c795c5b20a2fc1881ea713c074e41fb70a5cc8d06ccd6fc6ff06cdc28f90739c1f0196f241cf507de41eab2d3f01fa930182806a857fdcf9de456ec0a29402550cc1)) (cond (Nat.blt j 37) 0x1066f0314c82010c7521805e981eaeb97532904321d4e0100181a59d0a3941fbd0a5cdeb4297906dec29770a5eddf81fad06ee5bf5ccc29690a2e40214c9013696ff066d9fa829ac0a29ded9ebc1eae07db81c2006aa252d94e813b507dec18eb008752205bfc19e210fa818a13f9db753290652dcc6810629c1b6c0105c29710a5ccee15ea52dd4e813fb07a8adcf486c17e901159729334296e6a40638428770ed98580419ad068b41a2506dac287e77400dc63305bd29321ce817a3854c63b05bdc286d067a8028e301d3b0063213041ff20a3801ba27a007df9df82a240a2d9c81fec008a078f400c292a0070768401c1de2006077dc0141e7000407b84011ce000c29b30070a09001828300050a0f401028730030a2c00082979001da00e6542b91062ac20658418e37337e60144018aa0a3d42901ee90ad074a46881d730e52270a3f4c06ab4283e20bd48f840c1ee3075b5fe1f941ab70a0f0032e1481065b019230a0e41d22428064d41925063c01fba06bb80082881ee7482ac1d27281aab0a0f062f323c3828f30e3225075f5cc17c8192a0729dcc8ee01fb972c73f06bb49854f42838065ad09c0442a82841db00a3e03881bb40086540050bc1fe70a3ec806a9d6ec45ae06aa4c062981ee5568064b81d210dcc52f0025d488162400e2818a40a3bc2fc1ebd0759dfe45e400a3d89 (cond (Nat.blt j 38) 0x15bf6d8ca4106ad428b3069ac1ebf5d3401ff73d3ed3c4032a59810c18e307aa95841ab887c963a041f63002c42dc03b1d9415c1f2db985329051801afe7204ba0c86548052c03299520187c653a041f27a65ed2b043f21d201c7ea96a0723fa9a81eafdb9a0400a49429e723247d101af1079e41f21062d819e74b1001fc298da829240a99029e6491964d21b051ec32a5920106bb81e7607bf818b3067912b800a207ab42a29062c0321d0601067c52801aa607cc81efc065bd2accd819e5063c000a10a007bf41aa10a1fc1a3707aac29210a3a0900c975206e5d50e41182877069f43ea1d201062b01930241e7406bb0a062b5bb81fe04a80a8654805d3194e81068b3197b4ac1001e41fc1e81ea45a9068d81a3000c97420403b2a141067d018a5069f01f2807bc9d3258e8106591280cac19ba0639419e64bd974b21b052c8036c84c107edc0073079f81a64068f95ec28f40a7d9d3218e81068ec00710660a6b01f24061141ef806fa031cc86017b400db631041b72069801b7a0a3c15dc2a7a3c29f000fc84504007207306d06e0a3e01ff00a6a829ae502a260a8901a6a069a01a3e00db636043b6612010ed98380403a1cd010fe8738042aa7984b53b043a0c86010a7a7213acec100db53506e60c8241068b01a2a00c8540040321d001a4c863a0428e70a38428aec5ed63a041a76 0x173d060fcff41af107dec28697674bb0629c296d4f11f5003d41fa80c1ae60a30e87548042afb07d942e000ef0f30a9f028f206aa93e02a340a5c9ed81f7e241813a4286606e0740720c76218054e41b8283552f0c1f2f7630ca9658041b6007e895fd2f81aae0a5a000f00f6781f6d0630644f206607dac1af50680fc8738041a41a000e90e70ee0e33c193107be41f80358c94107dd82a2a0a8b81fa00a4ec382931d8e8106aa41e829630a4b0036d89c10f3146065ec197e0a5d81f3c06ceae6148241060f4c9d4828107cf8283c06a06ba9a00c984204e0a20028e00a8e81aa806b98186407dc81c660038c388399d521cec10adb82b70063f952a1ce8176000763100418b00c18740a0d81836854b62b04296d0018bc061a50a8186a672002ec3982f03801eeb07007da42d41f7307dfc1f670719c1c370073210041c01f6a4b4281ae00a2f81a761fe0acc4282800852130429f706c2828314b47cf1c1a3b0a4b028f60a2dc1abd063b418f5101971061bd2e018b9731a5c874a0403261481069e428fc002ec29f807ac81b2a063ac036d95414e50a7be93194e815f106007ff000b30b80b4070bc1f6b07cfc1a430664ae4ad0a0ac1f6306ae428b7069bc28fe72b092f41821061a41ebd4b24b7063bc00b20b80b70a3f41c2e07d881f6a07cf81a0031d8d010644ab00db6250428284ab))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x107bc43f02a790a3ac2bb50fa3047ac060ac28e50a39d4985cb3b041afc0a4c02979070c9d724ca81004d04d44c44b44a84c04bc49c30a8e01eee0f9078e82a320a9d82bb00acb02b2a0aca02975120061c01aac06cb040aa882967061cd1068c9eb5e9828e206bc02aaa075901ae6069b4bac1e6614283006786972d928107ce459c1e69004b84ac4b44bc4a04c84cd206a98a07ce0606aa82aa00a59440acb02b2a0aca02b260a6e03f83dc1a30066f41b2a078e018fb061ba56d8ca81061c0e7aa7a30a2fc1aed0aa9c19be06b8c1e39974b32b0418f82e7004944c04a8306a9c29360a9f473cb8c1aa3068f1e902b720a2f428bf329d32cec106bd818a80048c4b04a0507cccd06a8428e10c76328042ab00a780296d0a499e89e85de828ba00854260480709dfdc1af174c932a0429a6003fc4a03f04904a89069f428bd0a7fc29fd0a7ec182506ecc1bad06ef4025d510107cc9ad802d90cc100b84370402d50d410abf41b210a2ec28ed068c9de9dcc28ff62b0a7ac28b3070a41f2100db635041c20070b83fa1520185c932a042aa062406b982929070069e81f3a3400f1082a3f003ec1fae07c982ac03618c81102a3363d652a04287800d86570400fd0f70ec60193a07c8829cb07e802a38281a740aa80293d0a3d8186a06ab820a1e83003d83dc3c8293c7690a5d5ee42b33079 (cond (Nat.blt j 41) 0x138296d142a250a5cc7f43aa4ca010ea95480418680ab841ca5072ac6ec8c01af106c8c1b310a0fffad94241072d830a4f019bb22d1bb01516816216a16b1706fd06fe42a65062dc1e7907384b0a8cc19fb0618c29ff0b080611408283f067ac1b690a0f4296306c941ae7561005a41bb82c19f30a4e8006bf41bab0a0ec016716516a98b753a0419b8241c7d34a004f4595016716b6f8062902a6c062e8183e074a818b66360a4d8183f0c1c641b4062dea7add6810a4f4186306b840164165384ec59c4f858458dbd81bf20a8f818a20a9a818b40a6b41ab9074a029340649018e9062e01ce6062c01e72060fc02e5cc410a9e41836079ac1e6d0609470a89c8004e4c164344fc585bd018a00a9a01e70072e0021cc8810a8a419f1060e42bf60abac1b6107aec28350aacc1baf98b653a0429640a4c01839067a54c5d82c12018b0071d4183a94b732a042a74060e01e681018e30075425041e65008542205ff82a20004ea62dd52810708029fe2a1428531a04012f137084e046ea061d82a3e062a019a7065dc1abe0020a7d4013312d13613513b137242bb80a9f02a3e0a8e82a380fd079901ef40ff62f0798040a3d828fc0a3e81cac6e8060ba5d6d8ec1072b419e506f8c1be50a5e9dec2a2f061d41ab10aa9418760aa9c296ccb7f63b041a36062881abe06aa4013612d132182a3b 0x429f70e3068f03bc1d3016317c0e206d982a20001d06a0283b6c2aeb0ab8428255771c2b79136082831215f42f02aef0f10b60069c5fc6b05f81cda0aba8283a063951201b6a00ed986043b6192011418e90a7c44cc036d91810add42a650a8c61976d2c100c865404292b5710068469c1b640aaf82ae2073e018640a880186506bf82afc0a7bc1f201740ba06cf829f80068069469868c2abf073842ae307eac2abd0ab842ae70acdc18e4073dc1cff0618c18f10678c2aaf0a7fc29fd1364b006bf41a82af30a7b818fd063d85cc9061a031c193706f8d907fcc1ba707ad42ab90a3d652dc8681075b0006cac1b270618803a611010a7d02af800ec9430403261001005e85f41930b73d52b0428ac5b70a2f11805a02ab256107fb81be81620678dafc01744f507aac28ab44286b064bc1bbd064b81a2b06c8c017617a06306217d175177282c220aad81cb82bf0aad02ab80b0802ba000b8753041d2b94b752a0429e10087526041e7f062e01aac061b41cf3060ddfc0183b0aa8c29f34f206bc42ae70a788296d0ae063c418e606e9c1cab14183c064892f5061c82815828a400853120660edcac10aa900173060e44f02066b01d61066b4016b0a38028a24f3531522005c85b0599916f17016e0a49c1e7d07aac292f0a4c429350a4cc1ce57213c1bfd062b42a370a9a42a75062ec18e3)) (cond (Nat.blt j 43) 0x1074c82b24061a001ea06071f1ec1f22002d9480100b6320042aa707bd41beb0cb63280432d94a010a79c192c069a51060e500b094306dfcf2ac4380829b50aacc8fc1f2107efc1fbb069ed6fc1be706d9429e10079d71ed075b81d6c069e16f81be606d9029e0019072fc1fbf0a6bc2ab10175479879584ca06f9829e60a790706ed81bbe06ec03a1cca010a9fc1d6b00c97220429b00a4c02aae0e87218041fe3077dc32194a010a5d01baa0738829f387c932a0404c6f121002d949011019220e00a4c6db594a811240a5c1efc2938185101cb607ed829a60aaa0040f00b6324041cb6076c8296c006e87801def06be01bbb06ee429b90a6cc1b7106cdcbe56c41deb006e82bc4006c02ae307c8c02d951411f0006d86dc90609c2a7d00b5425041c6e0aac01b2f974b53b047d829a10a9fc0186dc296c0050b1a00146b1ce40106acda400c6a82a40086a41b27006a86b46cc28600600abc02aee1c2836356883579082a6e0b513b4ef0a48029287af076e99bc1aeb1670e70a8b01b2a0027c60a0d4c5a172f0a4d428ff0a7e001ab0771b114283478b0a0d81bac0a6a81b625a00abb02aee0abc8283e0ab901ae30dd5218ec1060983901b270f30b5067b400751af1a90ab882826578202b7a702af00abb030a0c890a0d0283c1370bd0bf57e0a3f15fc4a83e81baa0ab982aea081b26 (cond (Nat.blt j 44) 0x10a6e01ba406ea82aa636e0ef005201e4898d3c4a029b9065a82bef069e0206df41fff0a6dc1aa7071d4187c06be429ff07984db41ba962c004078388948987070982a24081cb41270a6e02b2e06ef18a8337706be01b01c740fb26706dfc00c1dcc1fc3489089461260a6dc1e610acb42833062901c250a0c42a2306eed8a65d6ccac137506bd81a81c720f9061d09941cf406df40088881d8187d0060ace0018407f0070730065326040147f4287a0050e8063dc01039d7a800c3981b320020acc801f61f81fe06c07c8c80a6841f390a9901c670c87528041af814193b0a3e028f606fe17fc1bf60a7d829f006eb81b7446706ff01c620a3f97b81b340c1ae600875440429a306dc001f50661f31ed07c80507cd8297e0a9843064e428f4071901af60a3d81bf40a7b9dc8329d4a010a0bc1ca907cfc8b401f10bf0670be1f31f41f90620630660da98297c071881a7d0085320042abb07ccc1efd061b418eb0bf0aca42aab0aaa418ec07be419f906dbc1bad06de429eb0a3c45065902b01d290b0007bc1947dc7b02f07c41801841901efc34e8c1df20086320042ab9144070fc2a262d94a81078c01af00a6f82b260aaa02aa606be01b6c07c982b620a7a028f0063ec18e806ec01b7a063a41ef60a3bb6dd4c241065802a01d250ac001847b428e207fa01bfc07c882ab80a2881af6 0x40083181faa0035818e90032650650639c0089904bc19a3004408ece9400c184ffeb630904008807094019523723b20df801d884810a6c4427700b6425041f7800764200428612b8004988ec42c8e4197a0739818be2b707da000cc079ac00c2a380031819a10020af800088f01bb300b148288cc2a08d5c0c2ba80a8b818b3062b12982bb006fb00087061ec00852344400db06c940108b029419ff00323007fbc00c28829e20041800cc12f0022c197000c07922b07e3b406ff01bf4070b02bae0a8f42a2a0fe8728041ac1e3f074ac29bd00807c488a8891022922c0f512b0a6f01e3e11d0a4a81d24071e01f600a6e81afc1cdb81a690c2b7c0a8882a2e06ec0dc0197b0f1073c01dfc0ace02ad06148281063c0040607a22d2271290a6e81e3c09b071d81afa079898b41d22))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2203 : CC8.value h 2203 = h 8 9 11 := CC8.value_turn h 8 9 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3311 : CC8.value h 3311 = h 12 14 15 := CC8.value_turn h 12 14 15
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2203]
      cases h 0 1 2 <;> cases h 8 9 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3311]
      cases h 12 14 15 <;> decide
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
