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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,true)],[(18,false),(2203,false)],[(18,false)],[(3311,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f9500edba404013c4c03b6e88100000017c100ecba40401003fb25c100000033c100fec950402403b6e50100000013c100edc860401003b6e1810000001bc100edb840400f100ca9840400ef00ca9800400f000c98730400ee00c98710400ec00b98750400ea00b98730400e800a98710400f900db9650400f700db9630400f500db9610400f300cb9650400f100cb9630400ef00cb96104014036e194100300cb865040443a402e6184100900db7650401c032dd94100d00d97610402c0325d9410090bf00b976104007800c876304007600a87630400740a600987650400720a4009876304007f00a98520400a0009875704007e00987530400af00b96570400ad00b96530400a000b765004007e00a765404007100a984604006f00a984204007000987430400a100b964504007f00b964304060021d91c1016008764504006e007654404006c007654204007500b963704007300b963504007100b96330400640076534040680261c9c1001ac02e588c10040087625040000000f04021d88c10190076526040480210c9010100084320040380190c88100c0064320040280150c8810000000fc100a9812040000001f040261c5410000001fc100432120403c02e580c10000000bc10076504040200188404100600321050401000c840c10000002fc10032101040000009f04000023c1 0x43b6e1e01004e43b6a1e01009d05ac3b6e9601005a43b6e5601005883b721601005943b6e1601008d43aa61601008cc32a61601004fc3b6dd601004f43b6d9601004d83b729201009884e43b6e9201004c83b725201004d43b6e5201004b83b721201004c43b6e1201003ec3b6a1201007fc3aa61201007f432a61201004a43b6dd201003cc3b69d201004943b6d9201007d42a615201008a84843b6e8e01003e83b724e01003f43b6e4e01003ec3b6e0e01003e43b6d8e01003dc3b6d4e01007c829d94e01003cc3b6e0a010078c3aa60a01003bc3b6dca01003b43b6d8a01006f42a614a010079829d94a01006e42a610a01007881d950a01002bc3b68ca01006cc2a60ca01006f01d94ca01006d42a50ca01006cc2a10ca01006c42610ca01006bc2dd0ca01006b429d0ca01006ac25d0ca01006a421d0ca010069c2d90ca01006942590ca010068c1d90ca01006842950ca01005fc2150ca01005f41d50ca01005d42a614601005cc2a610601005f01d94c601005bc2a608601005e01d948601005c4290c8601005bc250c8601005b4210c8601005ac1d0c8601005a4190c86010059c150c8601004fc2a610201005a01d94c201005981d948201004fc290c8201004f4210c8201004ec1d0c8201004cc2a60420101a5403fb710101300fecb70404403fb2d4100500edca00401403fae901) (cond (Nat.blt j 3) 0x402f3b9863090403a9b9653090400f5dcb430904023ffed62090400f1dcb620904023bfed5209040239fed32090400ebdcb3209040269fec6109040379db96109040377b96410904022ffed3109040373b96310904036ffdb210904036d0bddcb210904036bdb92109040369b982109040367db72109040365b9721090403633329872109040361fd6210904033fed6210904033ddc6210904033bdb6210904033933bb962109040337fd52109040335fb52109040333db52109040331b95210904032fb75210904032df65210904032bd652109040329b652109040327db42109040325b842109040323b742109040321f6421090402ffb6421090402fd65421090402fbfd321090402f9ed321090402f7dc321090402f5fb321090402f3db321090402f1cb321090402ef0e9ba321090402edd9321090402ebb9321090402e9b8321090402e798321090402e5b7321090402e397321090402e1f6321090402bfd6321090402bdb6321090402bbf5321090402b9d5321090402b7b5321090402b575321090402b3653210904017c1a60edcba80401a40edca880402b01a70edba880401a00edc9880401a30edb9880402730fea98804027116b0eda98804026f0eca98804026d16c0cba9880401740edca780402a01770edba780401700edc9780401730edb97804016c0edc87804016f (cond (Nat.blt j 4) 0x1008c6ea1d4e41012aae61d4e4100dd7fb594e410089f72d94e41012df6e594e4100ff6e6194e4100e87fb2d0e41007ff72e50e41007f772dd0e41008aeea5d0e41007f6ea1d0e41011dae61d0e4100d87fb590e41007cf72d90e410128f6e590e4100fa6e6190e41010e91b261d90e41007beea150e41011a261d50e41011e6e5950e4100d97fb2d8a410078ff72d8a41011cff6e58a41011c46ff72e58a4100ec46f772dd8a4100edf6e5d8a41010986f6ea1d8a41010910db261d8a41010890d2e61d8a41006cf72e54a41006c772dd4a41010bae61d4a4100be7fb594a4100caffb194a41006a772d94a41010e76e594a4100dfee6194a410068f72e10a4101082e61d0a4100bfffb2cca41005f772e4ca41005ef72dcca4100b97fb58ca41005df72d8ca410109f6e58ca4100db6e618ca410108ee594ca41010845bf72e5864100ae7fb59464100ff6e595064100ad7fb58c64100b9ffb18c6410059772d8c64100f8b7261c24100b87fb2d8241004fff72d824100af7fb25824100fb7f6e5824100fac4e772e5824100cac4df72dd824100cc76e5d824100e83721d824100dfb6e1d824100df04ceea1d824100de8eb3261d824100de0eaae61d824100aa7fb2d4241009cffb5942410049772d9424100ed76e59424100a87fb2cc241009affb58c241003f772d8c24100eb76e58c241 0x101780c5d94281016f979c85d942810179485d8c2810178c85d4c2810178485d0c281016fd085942c1016f4c85942c1016ed4858c2c1016e50858c2c1016dc8590c281016d50854c2c1016cc8550c2810168d6c4850c8281016c51fffb2e5a41016bcbf7f72e5a41013951effb2e1a41011e7fb2a1a41013ad1dffb2dda41013a4bd7f72dda41011cffb29da41013b51c7fb25da41013aff725da41013a7f6e5da410139cbaf72e5da4101397faa5da410138f72a5da41014c9197fb21da41014c3f721da41014bbfae1da41014b3f6e1da41014a8af772e1da41014a3f6a1da410149b72a1da41014914db7261da41014894d3ee61da41014814cbae61da41013f94c36e61da41013f14bb2e61da41014b37261d641010affb2d964100aa7f72d9641014e7f6e59641014dca9772e596410108ffb2d9241014cca8772e59241011cc9ff72dd9241011e76e5d9241013a09feea1d9241013993e3661d9241013913db261d9241013893d2e61d9241009deea1d5241013c2e61d524100eeffb595241009b772d95241013f76e595241009a772e60e4100f9ffb2d8e4100997f72d8e4100f8ffb258e41013cff6e58e41013c48ff72e58e41010c48f772dd8e41010df6e5d8e410129b6e1d8e41012908eeea1d8e41012892d3261d8e41012812cae61d8e4100ec7fb254e41008bf72dd4e41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101c8ee5b4cac1011bf2d74cac1011b72d34cac1011af2f594a81011a72f590a810119f2f64ca81011972f58ca8101ac21db0cac1011c6a5ed8ac101afa61ed8ac1011c69d6d8ac101aea61ed4ac1010f6a1eccac101ada61eccac1011a69d6ccac101b96596ccac1011969d2ccac101b86592ccac1011fe92d94a81010bea2e50a81010b6a2d90a81010aea2e4ca81010e69ee4ca810109ea2dcca8101096a2d8ca81010ce9ed8ca81019fe62d0ca81019ea1d658ac1019e21ce58ac1019da1ce54ac1019899d21da4cac1019ca1e594a81019c21e590a81019ba1e58ca81019b21e54ca81019b59aa1e50ca8100fa72df4c6c100fee9d2c86c1019de58ec86c1010d692d946810108696dcc681010c692dcc68100f86a2dc8681010b692d88681018e21d6586c1018da1e58c681018d21e588681018ca1e548681018c21e4c8681018d90dd94681018f6086d82c1018edc86d82c1018e5486d82c1018dcc86d82c100fde92dcc281018cc86dcc281018c486d8c281018bc86d4c281017f21ce582c1018ae086582c1018a5c86582c10189d486582c101895086582c10188cc86582c101885c864c2c1017ba1e58c281017f48658c281017ed086182c1017e4c86182c1017dc8614c281017d48610c281017cc860c8281017c5485d82c1017bd085d82c1017b4c85d82c10178905d94281 0x1a87b65b040060a261ed96c1016aea2e5d681016972df592c101fc21db2d2c101696a1ed92c101ffa61ed92c101686a16d92c1016be9d6d92c101fe261ed52c1016de96e61281015e6a2e5d281016ce96e5d281016c696e1d2810168e9ee15281015c6a2dd5281015bea2d9528101fa21d6592c101f9a1e59528101b97b2ff4ec101b8fb27f4ec101fcee5bf4ec1015af6a7ecec101af7b2fd8ec1014ef72fd8ec101a97b67d8ec101a8fb5bd4ec101aff2bb6ce8101af727b6ce8101aef23b6ce8101ae71bb6ce8101ade1bb6ce81014af2db70ec1014a72db6cec101ee6e5b6cec1014c6a5b6cec1014bea576cec101ecee5b64ec1013ff2e758ec1013f72df58ec101dea61f58ec1013e72db58ec1013df2d758ec1013d72d358ec1013cf2df54ec1013c72db54ec101e86e5b54ec1013b72f594e8101ce21db2cec1013b6a16e4ec1013aea12e4ec1013e69d2e4ec10139ea1ed8ec101d8261ed8ec1013ce9d6d8ec1013b6a52d8ec1012fea12d8ec1013b69d2d8ec1013de952d8ec101cd261ed4ec1012dea12d4ec10148e92e5ce810148692e1ce81013fe92e54e81013f692dd4e81013ee92d94e8101c9a1d658ec1019fe19658ec101c8a1d258ec101c821e594e81011ff2df58ac1011f72d758ac1011ef2cf58ac1011e72df54ac101ca6e5b54ac1011d72df4cac101bca61f4cac1) (cond (Nat.blt j 8) 0x421d086015e9974b32b040060a41831ecfebaa04006588182fecfdbaa040060b7b3f6e681001835caedb9a040060a7b3f6e281001827ecfda8a04006097b3f66281001823ecfb98a040060af2bb6e28101fffb3f6de81001827a8edb7a040063ea63b2de8101fe7b2ff5ac101fdfb27f5ac1001927eb9fd6b040064972e7f5ac101fc7b23f5ac1001839eb8fd6b0407edec7fd6b040060ffadff5ac100183dcb7fd6b0400618ee5ff5ac101f97b27edac1019bf6a7edac100183dd97fb6b0407bfecfda6a040060e6a5fb5ac10018a8a87ed6b0400629818b8987ed6b040060cea5fb1ac101ee818e7b9edc6a0407bdcaedb6a0407bbc9edb6a0407b9c8edb6a0407b7a8edb6a0407b5a7edb6a0407b3061da1fb6da810018b9b9ecb6a040060865fb2da8100187087ecb6a040061ba1fb29a8100186c87ec96a0407f15fdcb7dc6b0407ef5fbcb7db6b0407f5c97db6b0407f3623a97db6b0400618b21f6dac1001860a87db6b040060f81870987db6b040062857bf2e765ac101fa6a5f2dac1001838a87cb6b040060d81868987cb6b040060d2a1f25ac100183287ca96a040763ecbfd5b040761ec9fd5b040061c6e5bf56c1017a76a7ed6c1016ef72fd96c101d8ea3b6d68101d869fb6d681016d72db6d6c1016cf2e7596c1016c72e3596c1016bf2df596c100182c987d65b0405af (cond (Nat.blt j 9) 0x662dcc681186b18d17b94c81b9088eb003194c01009841404210c4201984c53b04098b631a057b018ea478741ac6061c8183e06099fe03fa6120184b753a0560633f63f2061b8195e7ba06023c2b684b530a058fd4dd882810018e5473601ce62dd5281061d0186400754370419bc3f1531760b0616dcca8107098b531a05fa83fa60a012335c0728064881878061d80372e5410fcb98805cb13c84f8187a7300eaa9ecb7a052bc18255331a77ff5296c3bc18bb46939c0ecb82805c56e5f800986150419a1065f8186d783faa0601008610204963962322520182f74fad7ec5cc4065d1f94efc18419b022d431760b060ad0c681017ca12dcca8138f84ef418390085210048985c61b05e8c0062c10f920619206d8c2815fb1fd0ecb85804f2fc59d2243ba3bca8ecb4a057060cc2a10860106082152d8ec177d00985150663b2d681008510204616484b751a0612dd4a81517620a04ebd7f612d486812720003b595415e65603b6060b895fe27401bac18a142f0ecb848043b2e060100dcb6304036d8d415eb395c4d3b33d40659418310fe9818057e8021c84012717f384b721a0662dd0a817ed427630a0663b2d28181b420a049d0098b630a06612d8ec15bf7f31e13a198b732a0405bf00db63105590e9803b58d411a62dc86815ec26401ec65d2d8ec1974cb3b056e54fceb41d8c8201 0x40068f019237b9063fc796a7b2da810fea878042a1c86010a9632806a3b2da813746ea0a8631805d9c9f40534062a3725d0e41c97db3b0418a07642283705b400e87240468c0530062915c99e8192318d0641a04664d6c9b68052f0628d9e4193700b64350662d8ca810e5223062dc187b4657730ec0a97328043b25d201c97d63b04077d063ac18ed0777b37a30780ecb978059c15a14986d0187c5aa1fe061d818901220ecb758043b2dd2010720683e62d90a813c38c187d0fe974805843a3c774b632a042edd52d8ec1062b0676846a97ecb5a059c49fdd2d94e8174b532a05dc406762a22685fc28b76a72c0a9754804183d975c32b055a9d2d94a811e7465087521804076d4c18bb0670687734f7061b46955ec7bc1867539661062f4a5712cc350bce244d5b0fe985806616d92c10854218045076321804b547632a049e1b76053a060d021d4ca015611bf017c02a8187c42a738249a807652c18b57c3b2e5201062c9f76a4ee061905f15c8798183e56800b97410402a5d1016360a974280508c2a508601063d92901a41dd4b16a818b407694b632a0579c98e52dcca81422061e8187406a0a22a47e6061a0c0fea848041c46bc994b752a041a418cff0184186a01cec18a95567614e5060ec5cd5a46f41835062ac18f147f0725275a562f062bdd944943fd753f0715085f55f323f)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x59dc3f25d20121d258868121e9c19ceb61fb596810680697b806a06c3a6b95c62b04006588196c3340b300d6535042dcc86010fc9758049fd0d5d5258ec13a20600087535040060f8182a56000ba97105bc56ac19296f357300ec984041ab54ec7fa0630a900d643504cac2a8199cc6582c12a2a8ec97a042a1cc601063e002e1ccc13a100cb874043b21d20100dcb850721f58ec100197d0a256806b06c065ec1a4196e6c3b2dc6010ecb7280428828c18c3fae62010ecb988047d2e7b2de816e15bb57957500b97120402e5c88100b9742051f018f447e6245d4481ad0b109097e84a42f8c94d63b05d2e4ca813f00fc94280403b250810fa7218051f69ffa52810a742180405b0064a8192607936c0a875480560a8741804d9a1fb256810753218077254ca4174b953a058d88d9d254868176d01ab9ee11d0ba0f8006ad064d403b2dc81064e0910a0a832a063e9ed91c8b98ef803e33f50ea8218057a8ecb7a0406e467c66a719630a050a5d258ca810a87108048f6a3fade8112a0fa8218052ccecc0064a8184192e7e40b6064e5e5241c80ec98580419361445a75d60c18f10715e36630fe8748046d80064d9b064d14843f260a010fc984805300ec9820403fa610153f062cd7943fa192016fa0fe821805a9c1965064851d5e952283f25ca016fc096f9ad0aa08c984a876e0fe0ff 0x16bb3dec5da4ef5cdc1d8c4201164062901978dc9653905a94726f0d9b4698032e5d811321603225a216116416307013a001a77065d5a8d9b55d58ac19a96b777353b38f4bb0fe8708043f522fe0fea828045ac3faa160116047e32a67857e13d33a13f019a41a7372f1f27a95712ab00db633046f989819a476e6b01ea1ec3200ab7b8065e19996e90c108a0658c281242e5c86014e65b25f4cac10ea8108041f00062cc1a6d621065fdab41a63dc9643905989b89da17a03983a83a419f2062a019ee06b8150a57665fa5b45240760ee5c7ad1f801d8c801859632a061258ca814ad06ca82e83f03dc56a72f7065bcfe4f0770fec97d64b05df02e5d060132556500742110468c023d0ec2cfd4cc61fb59281566d643109044008754404197a063d654309040008754104ca4bd42a1d4a010a852180549d0c681002a1d0a0100a8744054b45d807345b40ec98080439c6ac8b4006aa95f9f06680197e065e8f98eb8ee02c44b0222e0646f00eb0178d6c42cc197d280194c9c157c065e0ed8197e3e40ae0668a15258ec16a726907a59bb511c600875430551cc868100a8754042a150601001874576065c8ec3725cca41065dc2e56ec1975849653a0560097540043b43b255201dc975390725f596c10717e0072d65320904eb505cc82816a60a84108061254868100196d3b306a0659c1971) (cond (Nat.blt j 13) 0x10fb47527712fd97f63b05d5258ac10ed9758040063dc1af17bf5d8b59cdae47c41ab90699c1a6b0fc17d17e12112206cf55fd5f44cc5b149452a1111d4a2cc16012a5af063a4021cc98187ed63a040674067c9ef01a2c067a818e65a212f0ee3f60c1813c041407bb6290698c3e03f55ec5a01b3957917a0fe673067c5ad5cd41a67151c41a3b068ac19e9316844b83b4fd402a08481793b8029c85810fea718040068fc5d802e1d081123b8ecb7a042ec03fae101060f04d61fb58a8101999ab1ec91a0e901a320688819e0fd6543907f58c824157637a3ea87b932a04cdc3b2e1e010018e506afc1ae1068d403b2e4812f600ed96504af598c19e16f1725009762305ea8026180c11bb62b5f763d6a306a8d8bc1a350654f30c90fe0e50e61680ea0eb0ec0098720055a15983f8484006aed3c5006bb419a30ec9848043b6612013671a15732670a5421804a885d42a1cca011300ef43b43532f5a9fd6530904006ad4a22606da13ac19b76e7009760305889e212e92e03fa9ca01449f44b01ad4fc0261d041434370066b169a9fb59281fd64309041808f83f03b25ca0160188025d5101066e01e4180006ab4025d8cc11fd06cfd3885a1ed0f815f018a812527600fea8404a1c1aad001a22062e019fc067f81a2d068ac4c97e03f2606010f80f90fa0f50fb0b0069ed9c58bc1a71066b50 (cond (Nat.blt j 14) 0x11a10660670e05ec16132c0ed9828045891ac006d801ab40a10a033e7ee06e068f9da03fadd2013750a17250b46796bf7a5060ac1b2532f06adc1a7f069e41a754ad4a94b3227329178480358c94120bb018b207b6d6b84fc6997995a938801cc400112afd63109044a829504201849631a0551d8c6810a11713b14b7fd65329045cc0064ec1bbc266069b41a772356a56b76fd77d07e1a3103dc7563085bc34b5063852c4eb400f70f80f90fa0019396b506ee89908cda8c1f212594a81069a9be9de85b03e54f92c86e82dd4860116e125171b7ec95a0418aa12616e4aa00193566b4a56f77777e722f07b1324a70f738f1b75018a912a16957d12416b00753100418badc95319045b529c48c0064c81aa606a88cb01b9ef01a684781f62f8069b91f03fa9520106e6670698d285b6ad7737f922b06bcd0d46d293b58e81a5ed63a044883fa902010fea41804294c8601534739652a04025cc9415a656c47c7a25b2739620a05ce58868166c00eb871051fc5f0183723e2300f97614ed8ac1378a8ed65a0418750a85308047ccab9d4e582c10ec9758040064841afd06becccdf6a1067fdfa41841a98dd9f5b8dd8c7ec1bae5e5063cc18f15af13c0f80b97328043e909327b58e810790fa53f2e50fc0fea518042c91f909297b592815b384c932a0418fa0ee061065d0db83f82dd4ca01 0x418ab00b975405967412d3402e614016eb2b0001af63a00e372606a91ed1af1da0186e1e31aa1ab22d1af1b01b106fb18b98b079079c0070c92a52cc18a72ed065f59c418e3069c47e96f5dfddf4c3fb648e14ed9ec006e801b780ed66800b74350402dd8dc10cb73180402dcc88100b73140402dd5001203b2d52010c187f4676695fd065cc2e1c8601401a686e05347742b36743ee2a02a7430014dd294f00b7210057f19901e018743ec4ae0a0065e0006dd419ad06ba42d9abc18610e263d07a6273c1a734cdcdbe41a777a773b06bb41821065a59b46d11ec18730f300b9322043b2cca014ab065d4c47b3e907d4f12802ea1c416ba2ad27f27a26c1c1d030b75428050a59c4a8000097545045a1d0e582c10854308059bcfd448c006db019a46a6168060e02e42a5d4a013e962f121001b6a065b82dc4882d06889c97c91d05b0a957b0ff85bc3b2c8601069bc5bd49c5885b50d41d8ba41d001f31ac179121001abb0a86eb069a457773657796a16e772d060cc1b7b3eb4e942506a8c1a61068fdbf57e4f9cee46a05bc5c07c402e5d40117317406da81bb05f25f01bf1ab1a87f246c75b932a0428c021d49010a34203b8069b8fe8490006adc291b9c1a657293610a37f1071093941a7f068ec19393e3161001b6206ad828c288d81fc01c0de0290182e0af67c06ae8306fcd8a81938))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1063ecac01ae3006530304a99fc06f11b821d4c201001b64389289e1cf8b1371fa3640688859c19f672e27206da0c1667e206cb0ab1ff8187e23d3f2001b673633491662c5947e5dfc1af3067d43b2a1e010feb9380419ff06d8419b7151cdffcfbc3fa1ca015ba87a932a0419adca9db3b04006cf4700ecb960403fae50126f7350ec9828044b47c0ce819f813d067b1c909a01b3e00eca82044eddd41ae90feb978048c4f80f98c89fd818ec066989c0cddb80cd8006f8c1b3506cdc1b3b1243e1062bc18297a97636fd1380a107d06b859071a01b2306bf49fccd41871061bd4b53a4aacd4eb26d26e00fcb72048989c47c43e403ee1d410a87408047e47e1d2594e81749620a0403fae18174b321a05ee018ee22956642e87ecb5a061fb2ce8174b952a055846e999dced48681001bb706bb54ac2e4c86010097327059844a89c4186106bd43e048970ecb738046ad781cca582c10ad529060adbed0a4bb8b814b6152e4ec1106add4e58ac1602d4c8201612f800679c6ac98d0b42a150201172547620a05505d82c1062f85e94c8bb4006eac1ba906506aa41a41aff3a90ec72f06ab5ef5dc402618cc1061d83dd9c96245104cca901a362b7548632a05bc50f42e1d0a010f166e001ba776d5bd070e018736e10f466f0ac1a672b06aa5edc3f1c608001ba676c5bc0fb6e0192b9d658ca81 0x49c9f2f0069c4bb003a1d1010e87428043a1cca01268064f818361ab72a6c3a108601a7ecb6a06612ccac11eb0688f25b6cec1c87db3b04af86c419af0e872180460ea87480402a1d081eafdc8a043fa9d201011dc1bc1a3f070001c7406cf01b36068c0186a065815b14d01a34067e81b28060d819cb0618842632e1060a8eadca0ea82a5c860173397b642a04006ccc025d0cc106481fe8183a6ec749630a049e81d02e1d02013a44ac77a009421305cc4cfa16e50a810875428043903800070b819360689832397f47681a36641ba4be6fe0b71bb33d7761b836900b9842040070901bfa560068a01afc060a94a019ee538064d01c6806cc0183e06ca802e18dc1067dc1af90688c2b9ff5f9d7e529c29d8ca016fa00ecb9404a88b9c021c84812ae06ce8ad262d94a817237213792be5f7527630a04a060b803b2dd0126920b80ae0b88c943a9d52010ec7548041a31ea7fd6b07abf71e81c75d32b0403f58d41066e404a62b817d069a89a8476c001bb776532a7ef2a87f310ae8ae1294adc1b29069a49a616dc868176a5aceafdc9a0419b717a3673e500506ed1d88cd4bc42843add520106cec287adff4ec184b520a056b419b1001b6a36a068a143d022027e16d063c1fa1d903b2a1601067ed013c73327719af419ed1c9e89eca88ae616a5d281c97d53b04fcdae4ab819ef) (cond (Nat.blt j 18) 0x41a7103a3f6da81060dd3f403aa1cc106ba08e32a76dac1621ea59681065d03a194e01064fc1bf3069841a63ca9db5b043aa54a01001bf8063a8183006fd81bfa06ff01aee3c036d9541db65439076d94ca41cafdb9a041a3a0fa06fb372594a41064dc1ac3a195201a8ec96a07a3f29a81078a65cb2b053c612994e810eca8480404ec06ae81c2e06b893a03b2d920106fac1bed4bb32d068a7f6d90e410ea97480402a5d0810a7621807abf6e6810690710001d88481067e01a221fa4b40018040cac81fccc01879060dc18b552d067ddddc1bab77b1f9066bf6d90c2414b24e206ac00072941c69061ac19ad1fa77501d069f0308abc1c68061a818286ba06e98bf418b652800183352967106e9c18b50664a5001c70071e81a7a073901a6c125069c81d33078070801ab4069981a64b6ecb3a04032d8d41b9ecb3a04032e4d4100cb83506e3b2ce8100ecb66052dd1f42d0a995070981aa561e061b4182b5eb6b107206dfc1a79066fdc6818b106dac3b2592010ec9658041843b2192010ed864804187906ae4036a19c1a65db3b0472ed0ea875804182806df818b20ea6548043b195201eafdc6a071976cec100ba82a1906012ea0a865480419adc86db3b041926481d5042010fea75805d6a19281001c60069801caa068c83ac1a3806f981a7a441c34070b12912811a803b2e101 (cond (Nat.blt j 19) 0x419791f600d65250721f58ac16375a30f73621790f87e37bf071c51a1d52e4ec16b836806b73a06c004e818b3070c41869067edac56cc1c6b0709df841b2532d6355af0eb93280402e4c9013363b74bd00b97200402e5d4811e77b7074bcb80e9179c1c352662eb004d4cd418ae070b0eb41864067d81d707600dab16b81c223a37b67fe3380eb972804cc92e56a49e80074981d20074a04cc1d6e73e333065b89acac063e4067d09b09d418a80709852e02e13a12722b27e284b632a04ed5aac3ae612015b44613b106ca12d89bc186e3e30b8754805a8dfdc8bc9c15ec0073f01b3c72800b763304efccb818a707094e9819ef0ecb638046c4186a42342f00b98220616d8ca817aa3634ea36417b17a001e4332a0738c18e5066b4258c8601004a01dc1c37070e41c3d076881c7b06cbc1cb7072d4196d063bc1873061c4192b06194ee43d43b2e560146e0b6feb63290419a900b63230402d8c9412fd07f06b0ecb658054d13e81b2223f3650e8741806612d4ec100b5327041b42e0198dec7e25d2c86c1b975439041a3b0e8754804032d49410659c18eb32c59484b181c25082d42d82dc2e00065c14a8d06bd81a36411066903b194e01471976cac1e8fdc6a040071a81afe069b81a700c2c82c149a1ea54a8106bc4e001af80b1a9ecb5a05d2a54a81013869fb2d68106eb029d48601 0x1277008dd9f0196c5ee101a74061b0006ddc1d73075076e4df818f7071d4fd81a81941c716bf068a4025d84c1068f8afc18f2070a01d34071581d3a54e15bc0306b988d59e82060e8af1bd8da01b745e827c0018ab063c41ca73686e56eb26b5e70600040076210041ca53aa3e86e97a15e5067ac8e1bac0075b81d6c068e8ac8aecc9818283a7066d0ac418a83a63311c1ae2006321304cfd51d88681072897f8cc08c9b80ad615258ac1417620a0499c1a7c36b2ac7760ed985804cd99cca98006e80e80c881c6606288d9018e8066b81a3422b66e6700c1c7e1b233f6bc072a0aaa5cf58ac1360274001d662b37f8060b81b3a3eb1fd001b69072d45c0df8bf84a4187f0639419ab068c41b7100dcb970403fb58c14ff4f94f34f10eb8748043ae5d2010eb9828043ae5d6010629ccc4d7e9101ab733a126071fc5338769377001b62074f85a41801da4369063881c603e15503772f7068a8aacbd84881c3c6aa061e018be06691d00dcb6504f9cfa0db0932f2c19bf06ad4806ac41ab34ef4edeafcb8a0448c27663743eb071f1fb81b321f566200306b94de41dccbe9fae5681001a255aba7ed65a043ae54a010737e5001d36601d7c361062e81c383b934806888a8cbb8f8402e1d001066dc3bcce4bbcdb8186f364741960b04c88cf4d89f80eb418b42ed749652a04ef43dc1c3167f))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1001d69063dd2c0fcd2f5addafd3e12d41ce1004075a018f64bb4e9064911bc6981aa80b0076f81ca24f6072f01c76070c0bd41868063f11cc6d11d8fc9cd1ad98911d51dc1876061c81cee4e54be736070eaa3b2d681985b72b04d88006f8c2b41c610aa077c4ed81a77067c4192f064ac18e5072b4e9d0b82881f41ca96f72c1c7d066c590769c8e9bb418f34ac4e64b80ab30183525894a4351a71f84363ef0a100b9732050ecfb4da5e90fa4183a073a81ce4352e90e5bd0025cc8c13869d2e12471068c5b94f0853218041b221f8141afc2715fa84b952a04183543e76fc75d62b043a9d4e011a5006bc1a705341a31a176c43b060c81b2e06e5f6001aa306684187b36a072f4006ee89062f0df81de8064981ca442507407281bb802a5d181071cc19a7230063a52f002e610010648019e6069b0206dd8a6a6001bb71aa22e0639d2b12e9b841de5078901cbf072e421cc86016ec4ae6e8181a282782e700b97310479d59c60ea854806125886815f906bbca9d4d468d7c419ef06c950c8006ec88a418e24b50778018fe071f0ff41b01c78062d018fa067801a6607923d7206a06a21c4072d0dc5b9212e5ce811e3274563060943aa106014b9001baf226062fd2912c81a41c750698ced81829061bceea12e4ca8122385b932a054fc88c8a81a732265eb6ad16762d06ddd2909fc1875 0x419a263a062e018e0073f8b06db13e6612d4ac17b3073dc1c6b33046252a06584c76f1ef42d4b1004783a81978073b11ad9b81da2064c13d5cb01a3806b8839c53a033237d4203ab078f418b0062b14c01d2837e074a93e002150081071cc8ee616d8ac106be80076f5b0e7065d41ce946866b0738c1d7f064b5481398193b1bd06afc38d4d91a5fa42fc1e78073dc1ca3220072b53a93ac193352d1eb072e418a536306bd53cc0681d7e064b13fc193a1bc065d01ce80e60e31801950dc1101cb7194ae12d94e81073c01c6432906b881a3e064c018b000d65200479d4892a5db5094067a72a06b801cfa062e000e12427292c1cf906ed40501d78064993ad3e4193447f1b6068b83801dee072c81cb0526073b01c60325064b07912996a10893d81a6a06cd01af06e663407284b731a0652dd4e81073f0c5d88281537621a053a8214c420107196616d8ec100dd8d075c418ff4e44f2064b51e06bc1ab10b927a0a60c1de7072aca4ff0087600041ce4071f81c382fd069e01b661bc47b47e3fa73c6be62c47d47f061f8187a073d93b5399cf81c6228b36c002dcb065941cb943863b072cdc841c3d064ac3b2e4e011ac06ab81d6c6fe073f81cee0799c187c06ed92e51ca9d758ec1975b63b0441b5072e836ba43c1ae4614661b01af4b2c75d63b041bbf1b10144f97b2435071b8cb818ec) (cond (Nat.blt j 23) 0x106a790cdbc88e1f5e000193f0659d0a8cb74a048b74d63b040009843105dfc81a50cb942804b0639019158e125cca8100193870a069c81e7e066b01e3c06bd81eba5be781c3e774079e01960075c81d6c075a81d680b577c3f93f1216a0688197e241ca600db97506932dce81b73d62b041ba30b50b83fd5f906aec1b61b94d63b05065882810cb94180400789c19633ea32e5e8142317a064f087f24e106ec818b824a015070d41aff078941cbf079bd98d20cb65280432d94e0125dc45dc32a1020157c064e01a6a06bc0193e849620a049fdb620904507590ff4329d52017eb4ba06eac18b1db9f65b0432e54a01001bf4180079e12881e65074e41cf30639c1bf506fcc1c214bd75cb63a044574070c08a98d9a9928c1d263832e5d6013f66b51fbb75d63b05688006b976e7d8ec1062b032e4ca01001bfe101c24079c51ed9f01cf606bb81cae0c6074c818f01cb064d95b81c2a001e7047a67b073d41aed072b418fd077f59c4197100b6535058c01bfc201c220cb9848043074bc18ed108dca9759055a81c2601cf4ee858c19715690018ba06fa018ea47706bd2e5f58ec12330cb9748040065a58ac1bf9072941963154dc1d290639ff6d9424100b65030558d5941ae906ffc8a2a5f2d6c146e001dfd071bc4ed59400ec0e9060076901960064c8789494607994366606ba81a66 (cond (Nat.blt j 24) 0x57dc0295008107b06f90bc802d484c14b5076c5be7f6d94a41001b757bf3e50658c1e3700a87320402a5cd810a93218041db8067b01e32074b8183e4f1065981be693cb72a041d2706794ef97bc19bd0aa07385bcd69d0b10e81d23064ed0b42c8007bbd3e42b419a406b89be9ee1b078b819ea073c07076c01dae076b03e56f9f81ef81da4073e02b0021d04816af067841ab5621073a65ced8ac1065a4c973a0419a73ba067849e54ed8f57ec1941be706e9652d886811290a941080405419e407a7b207ba53cdbd01b6607498197e064e01c6607190490196820973806fa81d3e1dc5b87ba7b8074e0298021d08816a9066ec193506ccc1ce3534063b6532cca81a4cb32a041ce50ea42180419ba00ea84404ec97cd78ca01eb01b60064c8021cc881074ddcc419770cb732805bb01d667b40799002610d01074ec46a1401b2b4418e5743b60b057baa32cca81064952a00077f01cec073e8807798b653a041c655210b10b20f6dfd8ec1072c80066d44065cd6ec329d0a01781cae06499d52d8ac14f94fa001c64071c09a8197c6e64f2075993b40077bc1c670718c19b15b35b5071bc9e12fc197b001981eb54bf6e0074e9ea01ce406cc81ea2065881c680680cb983805306bfc19b507b8ca0648c1c31716c41c6d181d2f6f5079070f53e430718499c03729dc1065e1b882a92fc1d62 0x41cf1073bc19f10fa061ed5f13dc1bfb66f077cee5f592c17b632b0cb9728044d41cf9155c002a1c881066883b29ca0107df69f2d928106ee00061d41ded6690699c32e61601064b0192a0e5b95d63b061f2e5281a7cb94a06a32e5681074b03b29d6010a8532805ddb21758ec1077d52ade843b215201b85d63b059940313b2e1f58ec1663001eb41c1f3200b86230419eb07cf95a01e750630f1073c41ea107cac19f3179064bc32d886010a86218045a41dff077f41df966f067bc1865060b494fc4b10b44b573b621a043cd38c2a5cc601063b43c52b8ff8007ae019e607ce558c1e70783b01cec075d81f26067a819ee00b7627041aff070e41c2da8cb64a045c94dc1dfe077e81df4060b0182a06181f0cb8748053d81d31698cc3b29d2010eca418069f2d8e8100a84120429cc860113edca96290402950481293b832dd520100db755042245001cbf061841ef90be2cc0ec9638041b30077981c30070d1bd25b2d4a810018f2a7cb65a04019484411ea012985882c41af7021f2d96814afdb87529058980072d41eb10b40a96538041b26077b81dbcdb95209041c25062d5bb5bad8a61f254a810ec873804006ba019bc4760b5001d39066c41b7d06bcc19f77e77295fd3ed43b065ac1ef80778c1db95eb7f12402dd880106b88036d894106fbdaf6932d8e814f93e70eca408041869))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x4032a5cc100eca8405bc4032a1cc172c073882a41b2cdb632090440cb654805bfd65429054bcb0bf5ff001f762b2db75439041d4c82015a0063980069b41abb17307c9418e352e2ad06f941e7b073941ce97ad7a987cb52a05ba15a8007c84025cc8410097326052b45cc1d3907a8c1e7f849321a0548818e442d4fc57b57a5f653006382e5f596c1068ad4b95f01c6352d06394006ba01e6406dd01974069e1ad81d72069981ab40cb9828040261c841b97d32b041b01efb07e8c1bed06184183b0719c187306bed7e41d25073fc1a39074e41cf7078b418217fd06cf5afea5b2cec187cb32a04196d0a96548043b21c6010ec8758041a32066a81f3e7f495cb32a0402e5d541079801d508601db95429049ee1524cac14fca8cb65a041a5fd13a21724ca8101307bb81a36068e8021d09c15a86880ea87280432e10a01301aebdb63109044067f01c36fdb63090418ad729631a05a801e24067f94581ab25c1e2e2a5001a330cb8728041a2e0097631041af306bc41aeb45a8c19bb0ec87280402e4c0c1060fc1c290002d8c14107eac19f3066bc1aed34007be88809874b63b0419f106f941aa36ad067d41c270788610ed82c1471a8ed64a041df3001eba07af81ef207af01a2400d76330403658cc147d00763220419310cb6328055fd5cc1bbe12a07e88406698007cb419ff07dc81ba9 0x41d90c2010864308041efb06aec1ffb06da6a1b2d2c10a96218041b750f9065bc026194c1075d003f64d41061e5ce61b2cca810ec8658040067a8187206ac8288006ca41b7b5e02018b3075dc1ffb06dcc19ef07fe402e50c4106ee01f720e5060da1f2d0a8107987cb64a04036e514107ad41871074fc1be5075ac25908601b64d32b040062b01d70065e81ff406db01b7206ad041bf06c881f6c06ae03c979c25b2701d01d28061b96801d6806588072f729061c6e1f4cac107598006b8c1b75721081c3b062a41b199cef81d6d065dc006ac01afe06c06d06b89c801dbc42e5f54ac1071e419e3066fc207a9ca101ffe1b806307afc007ef0192a0097437041ee31b7075f40066f01aac06be81a01a41abe6fc076e0c00b9725041cef201c751b10b407a8c021d0901181a6a2f90e910032a1c417c024c84c107b89589263d00021d098107fd41e7edb974390419b506a941af306106206addbd41db116e5f58ac10ad07cf0b23207af94f85632db9753905ddb97529056dd0e5194b903c9ca007b3064fc1bbb008b81eba06ac9bc01dac06f905a81aee07ce01aa853b488bc2150420153d53ca8cb75a044f41d7e2e8301ab684a973a042a5d0601db97329055880073b81ce887cb62a05bfc007cb96a989818f00e8496b5bf90ec0069dc1ae50a053106aa5b9c1da316107cbc1f27575) (cond (Nat.blt j 28) 0x41f3c066881f3607cea1f2e568100db9550425e50b823d074801c7c06de01aec07cc99dc1da0060e0ca8db81970002065ed8e01f39065fc306c8c1fbb365061dc2c98d82b01c3d7a922e0a1a41d715ef001f38065f8021d514106c841f3907cec1fb9239362061d45c58d02a81c3b7a722c0a19c1d6f5ed001b6e0a0f81caa06f8018f806ef98948770078b07072801dbc0bf07ce1ad81c2e0a18819340a96418041bf90e0546321a0427740e10e0062d01a6c3ae0c4001f35070adaccb06f8f6e4c824115058c8281062c4eac0077e01bb876a06da01bba12300cb984041929073f41ca30a0dcac01b6107ecc1a2d3c19bf4264c95f077576f06ed418b71c1def067076b41ee30cb87580470669819a406fc9d06989dc81a24a8c965a042fc03f6594106ba969832e152010758ee1758ac101aa41a6106ee432e1c601001a2506ebdd8419b73fe2c282f1c1bb106cfd7d81847bc7f0283106ea41cf5071ec66a7749321a041a3e759321a0428316220b10a87518041be813e4c18a6654b32b040068801baa73c066c8fe460a0a802e4c8c10a0ac1b3906ead7c01ba30f4063ec1cef07e8c1de161107ad41e230ae06f950067dc18a30b3db65429041abe0fb0b357ac85d32b06172cca81075f018a2001fbf06e95cdc1df306cd41ba75ec0a094e06f9418e507fdc1bf5a96cb4b076e50c241 (cond (Nat.blt j 29) 0x46d4807d949f59f2a32e4e81a4cb93a043b290a0100a8422047201d3107c85fa60cad82c126d0a832180407e07ee06ec0006ef59d028ab2732750a0d41fb507ecc1fb106db419eb066a419a784cb93a046b0577707b90f086b5ef9fb01bae019ac28331ab06eec9cd9c827e3072ac1d3106f941a7162e5342721b93a3077bc1af5266267011c59a81baa07fc43b61d20126f0ca874804036e1dc11badb8751906e1f596c117c10321c860106cb801d48401075841de952c02e1f58ac1b87d52b041db00f67f05fb066f29f21968107794ddc01b0265621074f01b286b30f4c87d52b04007ab81f74066e98f01f6e07dc81f7806eb01ce0fdb932906e4f58ac1b93d52b041801c5980590985ead7d45b036555fc0ef066c402ea1041074d81bae3a406c88186e6ad001f7306e9c5897cd8f81ff10d7a19ad7d98b17dc8dc69c1d23076b41da706bddefd7a6172d8a810028315a66ed06e958f08f4c5f00798c1f711605f107db419b307dac1fef071f47d81cbf339061a4186b076ac1e373a13aa006521304f3fa6e717a00975210772a54a4184a953a054e588681087531804262422f0ad0b201af821d506010ad479415320a048e421d042015f9002826078e01f3c07d815ec01d94c015ec066842a1d4e0106df8183e078a8dd372a5964184a963a040078941b7500fdcb5048dc1b2622c776 0x4cc41f34076a840bcc87d65b0594f58ac1001c296e0782c99a99e14c9d82c106de02899ab21758ac1001c260e01e16720e42be06e801db46796bd6b614321d5201a8c875a04321d4a016a82b306f9c1d7f13f060ac1b730e266501ac8286c0788028fc427078a0ed81c222ba06df01db067566d0bc1f26b900b875304021d49410660670075212041d6f0609c1e3306c976dfd96c107da8066307df41881f2546e06606ff42dc7b41807ba9f2e4e816b34530fe2ac201fe807ef87c5a85a6e007bf07b9b068985007532205f075ac1c210739c18330a4bc1a23069fc1af1875b62b041dfa56f06a376ca7d65b05aa4f841821078b41b332a42a5001bf86af0fa2a834f101fe467d6bc07ee801cc80c1dc8720904e001bf52670af079bc1e772a25b01ba6a700283e06fd1aac92c4d02b9ae4283c00db935042a8e08bdc55e96f80f52b00b6079d41e73079846e019671650002e5cd0172200a9734041d6c06d9089406b406fbda98418a0a92f30073212057901e702aa1b31a487cb63a041b25074f4292100287800976370428bb076841f9bc05bc1b67001bea2a262f6206bd62e2a7075980079e4287506fa4a84cc81be36796720c3258ca015fe074f18b1784067743806f9c2846dd0286e18b41f676ac27f67e0a0c449c307e09fbc1d67398ac006ea89cca8c2a400a0bc4959d41be507f)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x42871061c42c860b806994a981f7b00fdca5041c640020a2b5bf5bd81f2b1ab1ac4be348f81f250c0070801bfe32f001c6d071ad3bc186f27f6d8ca41fdb640905cb5e909cc1f65001da6065c0607eb8343a279fdb52090428390018e8ca7db6b0693218e8107d900065ac1d656ae073c7f6d94e41079e818e442a0b40028ed4f80a2ac1c616f80fb2f90766620829720a0b428290a09c28237a9069bc2a9a9dc992c88c547fc070c4291d9828782321630650a92fe2f106e1246e60b60b70b9725070b418691a70ab2640ad0a86ac1a4079dc1d7b23f42900206ed01ebe076f0b0040a5f01c3f0f96f60a29ddc18d4207b847ccbb08900070f9bd41cc1d41b200096322046e8bc400a5dc2979070f1bcc1c428a4081bb076d632381a47c06e41afe0028e70a39428bf070edbc81c09069954f8ab41eb5008632604293663b0a29001d88101007630604296e1c1db40a5c401d4c081077941da70cb9738041e20238732961b076d94c24162a0699000a2dc1c336ea0680bc6746a207afc7d0400b7603041dae076c01da22e207c994ea172d8e8107ad4067f6710a5ac1c306e70651eb06e901ba062667287cb93a05991c1e3001c2e2e667407eb81ba8076f1a841e2c6e506306547f0770e81fe0711ff1e90a1d8293f07fe81ff00617e967a73a872a05dd0984988806fe47c028a172e4e81071 0x10a1a41d7b065e5ab41fa50a4d41feb06585da4321d0a014ff064e818e407bd94883218ca011ab5236ed079bc1efd07c941f23070cc036cc841068db65becec10ea7218043b658a01a7c832a041eba54321886010f4062dd10ca932806a1b6cac10688418b90028f807d981d2c0a1d9fd81d682000620a3b5cf5cd831eb407b01b41f65062c41d2b08286f7f5444d41ab518db01981c2706c8c3e8006106c07d901d2a078c81c206a2069f0187622e07be81c2806c983e400600a3adb27b062b43b83d01e2d07494306ffc321cca01069e0187422c07be01c2606c883dc07828e9649e43b03c81d23062adce53bdfc4d06013133f0c875380407028692c1aaf0a4ec287137107ff41fed0a1dc28e75c9dc29b800c874404321086017350a5ac286b0a3ec28ef065941927062b428b707cf59e432194e01077890ecda01db07ff6d4c2410a18c1eb307abc025509411439418a80ca86480432a55201a86db5b041973062a4072e1bc26f24a01cb428670a1a429ae3028f30a39c1f7b064f418ff0629428af07cd4f8418a9074aee6150e410c8654805f881d65fb65429043b659601063a7f6590e41fd96329058c1bf01cd5106d49a2a321d28100a87400402428be0a2d042647240b7061e82f432a59201064c418e1061f401c28b200cb98604984283b074d4321d020100764020428350a0ec3) (cond (Nat.blt j 33) 0x49b81f645ac069a8193897cb32a05ab001828a60075433053b9ce0bf4008292e00307394008297e0050800ab06a081fae0b6074b01dae0689828a60a2f834fd07d901c7606db858c00c1a41d31076bc1a270a29428bdb64db3b053ec1f62071d01b6e16100293507ee41fbd0a5a4293d0a0d4292c07efc1fab079e41d2f0a28c1db5529481981c6707ddc1a81aef07df4286f07685a076b42879341bb506db5007d841f3f00dca81044d54bd4fd4a69936cec10eca6480471e6265531075d81d300a863280429d4ca010a2932a36dac107ebe9f195281a7c965a041db500293407e881d260a1e81dac0a3f019aa065b018f6070a7c864a04032a184150aa01c14b01db20a1f800a4c41f7f381df70748c2877076a41ffd13426e007421204196807ca032190a0100292e07df01d200a1d01da60640a099707da0282207ce8292607ea81ba606cf81f32531081fa25a3538002825581f6706e94292d07dec1b3d07cc41a6f079a41c37681abf07db41ba7069c41fad0a4e428fc073fc2873076953e4037219c10a0f93fc02cc84c107cb41fff07cdc1fb30638c193f0639c1eb30ca96580510ca9528041a3107bbc287f108d01cff0a1d41da94fa0ca6548041930a65db2b040064f818e61aa1b6cec100292407dc81d3807ff0d07cf94f419600a3b01ff807cc03b64ca010a4bc1ff907cc41cf5 (cond (Nat.blt j 34) 0x13f87f73418661ea7760ca842804206a941d65003cc1ff60fe07b801cb2061bda077d8bc49fddac907e908060c41a7a18ab89bae5f54ec12c325c860107f9003f6d841072e428b7fb6530904007fa43b81ff10f907aec1cad061a81db34a27f0769156bc1ee9072d4b8802d8c0410018a7064d58941ce3124001fe60eb16f07fb83d81eb8072a81867481dee47f7ed5e406a881970084061a019346240738848c0657bdead6ac1fbd072cc28b1122001af6581fbc2a70a2c01de0005b01826065b418650039c1fea0f2381dea075a028e27e9061841df0531b64d53b05053807ed419f7064cc1fb907f8c1fef5e90a2b41cfb076f4a077dc81028a72720c9654804a8c3f52072f01d908601064b4422d060881f3507dd54d16f41a7b5a5065a530618406175213b33305ac00654230402d9094122a07cc81f721a95ba069e0186f065c1d72cca815b5002fc3a81d600a2e81de8067c01fbc073d01dea076901eac061cc1871071f01f6c061e82a590a012372cee5eb800bd073c83a01d3e0a2e01de800754320599c1cb50759616a592815bf061a4823462e3b600f0ba07ef43941d3b0a2d41de57bc0a2bc28ad87c964a041a3487a964a0418320778548ad9358ec152900b6433041fa50679c1923072841db107ecc1fbfa97cb4b046ab72a58e41575069a440754308041cac074f018616263ae 0x42a370a0fc296524283706507c141b81d52077943066dc283b0bc078dc1e3d067bc28ab0ba00b654504600df81c7b07cec32a086010abf81d2000286d081de9381a90e800abb4286c063dc28b00a2801f6e06ee01afa074f1ef829724253ff0678c1d41daa063e8057c0a1fcc08286b42400287e2c1e6007da028380a4f803728dc10a0bdd0b40cb6428043801e7c06646a0a1c93064b91a55e42a62076b8dddfc45063a9fe772a5824106c85cb64a042064adbfc1929065074d0bc0193200192163f2f10a0941a019bf062d00141db8078e81f76078c01d680759819e2066f819236780718019af06bd028f40854208050c819283b708282566d06caca0b566902dd74cac166a067bd99c017117c005c08dc00e4266005b90c0016d43a005b10e800bf067e800bf069c400be06a8001680bd261002f0ed000bb87c965a0400b9875cb4b0400b70aa002da1f258e81002d07f800b306fdc00b23af002c61f28ca81002be1f24ca81002b61f18ca81002ac1d6f004d41837004d0ce8013342e002903b619601004c10cc012f437004b8b9c00a00ec852804012b3ef002825222004a57e000a08d2f000a0b80372a5c100282000dcb8704007600eca8504007600cb87004007400ca87204007200ca87004007fd8192f00282100da96504007fdc02ea10c10029e5130003d41d2a07fe04801d38))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x10a0d82b2306bb028ba701838070819b41aac0a5a028320a2b01faa7f74e8061a03064d80078a41e2b4e6001fa8075d81aea06ba028b86e90a2d1a6bc064c81933301dec0689028e000782d976cec14b71ed07aa8286e06ba028b60828b8068903141e3c240077fc190e06b9428b10080aa4e1078901a200a2f01ae20c2aea064f819e80a1b01ae67f10a2d99a81c7807e9028e600874250419fc06184192f06b8c90a2bc00a2d01e380a6b028e4182a12fc1e2206b9028b2067f828ba06b802aea0a1c81cb806798286a457bd88c29b2076a81e3c0a6f0193f00b652506d974cac1975b32b057f4283f7a866f06d943f400a5b81da40ea067d81c7a06c06d89ff80db6f53b046d4287c0a5c800a4344077c772bee6c14b7077e8e9c19be0a18828660a5b100a0f81b01828076f81925079c83801fa406d8002d8c0c10a0e41d6f0608d9a400a12828640a5a8e0a0f01a828aa07307a0740a8f17077a88066f01e3c0a18038460609c1ed10a6982079076d91b819f40a2c01dbc142aaa5e53360a5a019320b30028a90a8ec28630a5a4d0a0ec1a42809072079581de91c19bb0a0fc3801e3b07314182607a4029a5383b41ea90acb8dc81ea70639019ef075cd0a58c6810a0c01f7e07bdb9f64b0419f10a2b425e20b90a59400a2982a3807d181bc1d93077984066e0283c078e0cbc80028a5 (cond (Nat.blt j 37) 0x106c9c021d48810a6c94dc1dfc07ec91fc32dd4a01753b60b041970076a829fe00719ea018a007f841db300873200429b807ae019a10a4f028f60bf0e40e606d0ec060077e01fae0a98028f007607aa02b72075a02a01cee075d04e92e8192d06ad0406ee01ff00a3901dba0779029ba0cb721806df594a8107b9004af0a30a6ec006d881b600a3c81fc00a2ac2b745c1b216c28ef0a5dc29210a3c41c428af0a9acfb0685207cd41eb7079d41ee700dc9370586bb0a7a02f028a20a6981ae00a406af802d90c411c3b24ca0163a6a5073e01cb00b00b407ff028a40a2881bb206ee0032d0d416a2dc9fb3b0428f26686a80a4899ad9b022c29829ea07bf99d19bd9b81ab8671064e19c000ec07cd69d70cac166b6756a400a441f429253d30a3a41f2d06be428e7069061941ab967a0a98c1af15750a5bc28a706ac4298607ac47141f3300e8754043a148601985b32b04ea8287c06eb002cf0a3946341ab506ab41f2906bd428e3065061859d828802594c4107ab020a7b0296a0a288322e07c67b072a82a0287a06ea800aafc2ae30a0f428630a0ec3a1d4a010c96528042881eaf07f8d9e01da700606bc028be0603bb2828e00ab8029e40a69050a2c8283a0ac9c1c24060f19c41ab0092068b000a68c28b11490a3bc2b3000b54350428be06cf829b0974b53b042abd0a784014c8441 0x1442829077cc1f2106b0a6841a6d0a3c4296b0ab06dac29396380a49c1aa506a9c2961060c8197b06d9c1d819e30639419ec0c19ad97cb64a05aa41e226f8062c869828e806fb8073a067c419e8077cc008d06da10cc29360b8002b71344fc1da9077bca078e44d07079c41aa10a4f46074bcb0eca82806a72dd6813b20a952180418be95b632a0418b00a5b43f41e7b002076905078d04bc4e81dee0a3f12dd1801870001da3107139077a429e10a5bc1d7d0a8dc30a3e42c41bed0a4be632cca81001e310ad0d890eb018b90045397b0078c81bec066b028f675b632a04007f901fe65370030803cd5355fd075f01fe401961ee818b207fcc1de55029eb4d2ec28ff066ec1e710aad41a019b40a5bc2b270a3d4b06ce53d8ec81b370a49c1df72ee0a48cfcc2877069cc1a750a4bc1b216a506cd77298c241dc9630905ec4197597cb65a06e5d4c2410ab065fe5d2d8ac10c1f267ab101a6a077e9d5298ec1077ddba4007a8029fa0a7d05bc1b7a077e19c400aab41f237a80699c1df7077d588c29d50a01001eb107acd4a8038d7af0629c1fe8076e890a78084b00a3d019b00aaa82aee0b87528041e39070dd58037a70788c292306ca42528067c9dfc1fb7075a41bbb0a88c28e5065d4030b7ad062941fe6076e070a6f864ae0a3c819ae0aaa14fde982aec070d8329d4a01078842921)) (cond (Nat.blt j 39) 0x1066a8da0d9c06587460a5e41ba906b943b26060198b321a0418b267667707de429b106b845ac29750a607f841f6506698206d9c4ac19b86a872f73073173206d942b790a8c5a9c28f7016552681f64066942959d41f786b06b20a3b02a7a064c42a7edb5310905acc18e20acfd2e01b6f6f0076a419ef066d82ba10a2c5ab803d806af85a02b2612107fe084f306e899bed8f54ac1b63d62b05ad84845e004c1fa118594206aec501048b3c50ae901ba00a5b829a00a5c01abc67207ed01867066c018ab77f06dc019e223d06799aacfbd9b0fe028be5f9064a0021504813eb4320ca841804192f3ec064a004480abfc3e81ff14ec0fb3f5007082afe07ad03e49ac4d549402cd381f7b0adfc1b7b0a5a42ae50a5ec296b66d07ebc1f6d1429b106dcc1b3b0ff06dafed950e415f60a36f90a6e8186106bf88dc3a1506016fb84c962a057c428b80062420a59c2b7b0acb5a889999901aa3067a95c429ab06dd51f1384008a067d8007cac1f270a5943c80202a6e0070a9bc0182a700050a9c40102a720030a9cc0082bb7001b429a3182929069bdf0a3cc29c293d07c8c1ee1073fc2a350da9109c3881e21078b419aa06dac2067b819ec067ac1bb90a5fdcf41aab0050a4a1e0a60a4f01f2272706c0a6881a6e0a3c920a5b02b01d2052e067901e6206da0296200474294293b07afc2a33 (cond (Nat.blt j 40) 0x40207a40201f81cfc00707e073f40182bf800607a074b40143ac0181f01fe10050af0040bb0030fe0021ba0021c00740700ace42a2d0a6ec6d02b2706bfc22b406bc55b8007407306f0ace06cc1fb41691b80a6e81afe0ad981bb606e905a01b7a0a79032a5d2016b10a88e13298e816b3a63db2b0428eb001ac1c01d01cc1bc1be00a6b9344598f0ad882a6606ee01ba016406ec02b2a0a78029b006bf8c063b02a2007bd01fb207df9abc19f16ae73f066fdac1d8bf6d4ca4184c972a0428f2765141bbc00a87530429a7ca7db5b05b80485b8d395b85ad81dbe0a0d0292484c653a042ab307fe5ac0006a06e0acf029aa07de019b907fd01fac13e0b916076276306dd850aac9ae81ffe06fb02a194e017640a0c7ed94ca41762160dc9fb6b0400650610690660ace029a607ea1cfdcf81b767357380a8f002d8c8410abfc1bad06385a91a944e429f50a49428fd0a3e42a3f84c952a07727ed6c106dc5cf5cf800617430b114a853ed6a76dbf56c10d9d02aa90798c29f157f0a3cc19ee16001f6c306eb106a3066b01b7027f84cb63a053f829ef16701e06265d06ea8e068981bae0a5f05c81ae85a92c297e06ba81fa0062e5eb419f467a19a84da819aa06db81b7806eb109828ecdc963290429776e136c370064c12ecd89525886810689c1939009752307725d4a41361067d0d881960 0x1003082a3d00318190181e1d5a800c2e5f069e800c29f6003681a210021a10036c2b95c80097f40086e40342c82ad8550187a4a0a8b87ac1af40a9c021e456f0a4065e419a70a7c01ea8065e97fc0482c4544d50e085f06800102b4e3154c2a561e70a9f81e3a0abd02a3e0a7b8506ca81ea60a5a81e3e00c984204197698cb52a055ac1c2a01607ffc28215f6007502b912cf0a90a53120ac0a7a81b260abb078c2a3c06bd41a75841b60b055b42a2706bb42a696266360a8fc29f90a8dc03f6d94100dca80042a3756a975b62b057d4292e065c01d62065f6132d4e815645c1ee9070951881aa1069a01ef5069b40182a3800707e065d80242c3e))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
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
