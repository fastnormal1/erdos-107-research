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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,true)],[(18,false),(2203,false)],[(18,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10982108040139087210804013707621080401350a521080401330952108040131085210804012f075210804012d0a4210804012b09421080401290842108040127074210804012505421080401230fe04321080401403b7280100500feba404012006900edba40400fe06700edba2040000005f0403b2e9010018803b6e5010018003b6e48101e00edb860407003b6e101002d8032a6101002d0032a6081002c8032a6001002c039c02ea60810031c0097002b038c02ea600100e00edb760401402ea1dc1001f82f402e61d41001f02ec02e61cc1001e802a61c4100400edb66040000006f0403b6d901002d4036e584100500db8650400c02ea19c100f0af00b98610400c032dd94100d0ab00b97610402c02a5d941001a00321d9410019802a1d8c10019002a1d84100189f0098765040060740261d8c10018c02a615810018402a6150101f00a9852040540261d4c100800c76540401802dd940100400a7654040000002f04021d940101200a98440404002a610810060098745040100261cd4100000007c10098733040000000f04021d8dc100400a9824040000003f0402a6088101200a4324040400210c90100e00843200403001d0c90100a0074322040200190c8010060054324040100150c8010000001fc1004320204010010840810000002fc100000af040000009f04000023c1 0x4023c0fea98804023a1760eda9880402380eca9880400620edca780400600edc878040783b729601009ac6d03b6e960101a0edc9580401b00edb958040583b721601006b03b6e1601008983aa616010089032a61601006983b6dd601006903b6d960100a0edca480402371a00edba48040183b725201005f03b6e520100000013c10edc8480401770edb8480401f10ea98480401ef0ca98480401710edb74804016f0edb64804016d0edb5480401e70a985480401b20c765480401670edb9380401e10ca98380401630edb7380401610edb6380400f70eda6380401a60c765380401a40a765380401390edb9280401b30ea98280401b10ca98280401330edb7280401310edb5280401ab0a985280401a90a9842804017407654280401a50a9832804017007653280401b40ea43280401b20ca43280401b00c943280401ae0a943280401ac0e843280401aa0a843280401a809843280401a60c743280401a40a743280401a208743280401a0076432804017e0a5432804017c095432804017a085432804017807543280401630ea98180400e50edb61804012c076531804013d0a98408040128076540804012607653080401370a982080401680a432080401660843208040164074320804016205432080400fa07651080401630a921080401610e8210804013f0c8210804013d0a8210804013b) (cond (Nat.blt j 3) 0x403663a5b987519040127fed6519040129dcb651904032237fb986519040125dcb73190402b5ba9731904033a379b9873190400fbfed63190400fddcb63190402adba963190402f4371b9863190402a9ba9531904036db9853190402afb9753190402a6ba6531904036ab965319040365b9843190402a7b974319040364b9643190400e7dcb7219040277ba972190402fc33bb9872190400bdfed62190400bfdcb621904026fba962190402b6333b98621904026dba75219040332b96521904032db98421904026fb974219040266ba6421904032ab9642190402240a9fed3219040222fdb32190402200a9dcb32190401fe2ffb9832190401fcdb732190401fa237ba732190401f823db9732190401f6fd632190401f4ed632190401f2fb632190401f0db632190401eecb632190401ec22aba632190401ea2eeb9632190401e8fd532190401e6fb532190401e4db532190401e207dba532190401e0b9532190401bef6532190401bcb653219040063fdcb60904027d27a2b9b9876090406ffb594241009d8ad6e61cc24101bdcb630904057fb54c241017dcb530904026e2adb9872090403ffb4c824100dfed61090403f72d84241009fed51090402f72d44241005fed31090401f72cc424100a847a83fb6ea01006943fb2ea010068c1b83b72ea01001b03b72a201001a83b726201 0x4c9d8c681012c952084281007dd50dd82c1007d54c5d82c1007cd0c5d82c1010fcc5d942810028d49d8c2810028505d8c281003e551d84281003dd4dd84281003d549d84281003cd09d84281003c4c9d84281011e951c8428100fc3fb2dda4100fb87f7f72dda4100fe3fb25da4100fdbfaa5da4100fd372a5da41010c7f721da41010bcec7fae1da41010b4ebff6e1da41010aceb47bf72e1da41010a7faa1da410109f72a1da410109508bb261da410108d0837261da4101084ff90f7ee61da410071f900622c00526000426d00336300236400fe4fd90d76e61da4100fdcfd10cf2e61da41006e7f72d96410020670022ab00fc4fb90b6e61d924100d96ea5d524100fa90a6e61d5241006bff72d8e4100fa4f99096e61d8e41006af72dd4e4100ceeea5d4e4100f80ffee61d4e4100687fb594e410068f72d94e4100cceea594e4100de8fdee6194e41005f772dd0e4100cb6ea5d0e4100ec8fc6e61d0e41005cffb590e41005d772d90e4100c96ea590e4100db0fa6e6190e4100c86ea550e4100f96e6150e4100c9ee5d50e4100bfae9950e4100f8ae5950e410020ab0022a700dfcdf0eeee61d8a4100de8ee6e61d4a4100de0edee61d0a4100ed6e6150a4100bdee5d50a4100bbae9950a4100ecae5950a41004d7f72d864100dbcdb0eaee61d8641004c772dd464100b86ea5d4641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405e7984b62b040529974b62b04037da54b62b0401a7954b62b0405a05bf987b32b0404f7a95b32b0404f9a85b32b0405b9985b32b0404f3a75b32b0404f9975b32b0405b3984b32b0405b198b752a04017694b752a0404e7a9b742a0405ab98b742a040363a5b742a04016d95b742a0404bfa9b542a0405a398b542a0404bba9b732a04016595b732a04016494b732a0404b5a9b632a0404b7a8b632a04057798b632a04013b95b632a04013a94b632a04057198b532a04013694b532a0405694a7a9b432a04056713195b432a04056585b432a040528879642a040561759432a04013f547632a040460b32d61b04043e532d61b0401a2b62d31b0401a0962d31b0404fa539987b61b04047b975b61b040535983b61b040477973b61b0402ffa43b61b04052f982b61b040471972b61b0400f1952b61b0400f0942b61b0404260ef932b61b040424732b61b040422632b61b040420532b61b0404ff982b51b040461972b51b04043f972b31b04013e4fc962b31b0400be942b31b0403f4532b31b0400ba94b651a0400ba92b741a0404ef98b731a0400b692b731a0400b294b631a0400b292b631a0400b092b531a04013b543761b040139542761b0401373e0532761b040475437651a040473427651a0404713ba327651a0400b5547631a0400b3527631a0400b1427631a0400af3b2 0x1019aaa7b6d681019a2a3b6d6810199a63b6d68101ae261f6d6c101296a5b6d6c1011ef2df596c101aca61f596c1011df2db596c10189ea5ed96c101ab1bae61ed96c1018daa3b6d281018d263b6d281011d6a5f592c1009f6972e1281009ee572e128100ac69f21928100abe97219281017d6a5ed92c1019e9ae661ed92c1017c6a56d92c1017cea16d92c101ace616d92c1017b69d6d92c1017ce5d6d92c1019b9ab661ed52c101aae62dd528101aa662d95281019a21e595281009e3193b4ec1009da993b4ec1017bb27b6ce81010bea5b6cec1010b6a576cec1010aea536cec1009b31936cec1009aa9936cec100ff72df58ec10108ea5f58ec100fe72db58ec100fdf2d758ec100ff6a5758ec100fcf2d358ec100fc72df54ec1018a261f54ec100fb72db54ec1008da9932cec101986612dcec1015e6a5ed8ec1017f98f661ed8ec1015d6a56d8ec1018e6616d8ec1015ce9d6d8ec1015e65d6d8ec1015b6a52d8ec1018c6612d8ec1015ae9d2d8ec1015c65d2d8ec100f96952d8ec1007be552d8ec1017a189e61ed4ec1014fea52d4ec10188e612d4ec1014f69d2d4ec10158e5d2d4ec1014dea6dd4e810078a52dd4e81017e662d94e8100f9692d94e81016da1e594e81016d261f58ac1006ae932e0a81008ce93218a81016b97b661ed8ac1014a6a16d8ac1017a6616d8ac1) (cond (Nat.blt j 7) 0x1639170542631b0421d50a0133e2def03fa60a016b40a1427b75d64b04442026e3246e337033e085410804021d48811606310032dd4a01a9cb75a06572dca813680a9520804098cb72a04984fdc03bd42f4b42246e33fe1326654761be1ba1e20ca974805a8032a5520106e0600ec472b74d63b06d5358ec123c26432a32446613c1ee13e0fa00db75306dd758ec1f654219042fc25d4ca01532610b054ed4e4ae5d0b586c10ca942806a7b5d28101f87b3f6ea8100dff72bee6c100e93b3fae68100e8fb3f6e68100e87abf6e68100dff2bf6e68100df5bfb2bb6e68101691dc263b71e8101beb2bb6de8101be327b6de8101bdaa7b6de8101bd2a3b6de8101bc9d9a63b6de81014cf6a7edac101c9b65fedac101be32dfb5ac101c8b25fb5ac101c82a5fb5ac101cf721fb5ac101ceea1fb5ac101ce5cda61fb5ac101cdea1fadac101afb2bb6da8101af327b6da8101aeaa7b6da8101ae323b6da8101adaa3b6da8101ad31fb6da8101aca9fb6da8101ac1c9e1fb6da8101c961fb2da8101c8e1fb29a8101c861fb25a8101b8325f6dac101af93a6a5f6dac101bef21f6dac101be6a1f6dac101bddbd261f6dac101adaa5f2dac101bcea1f2dac101bc5bba61f2dac101bbe1f2a5a81012e76a7ed6c1012bf72fd96c1012a7b5fd96c1013e2a7b71681019bb2bb6d681019b327b6d681 0x10a97428042a5d5201742b61b04eb48d578d3a45fdd2d94e81502a00307ccde404394ab4f22366fd5302a073f47a1ae6e10f20e21a04f00a0287c83725060b0be8b987f0fb2632d0a815bd0c04a94370e04781ac6bf07e207c14b89e1cb54983c11d81c45f89f9cf4e8818418336a92346fb781806c9fb5a8c55be5bc330b42d61b0432f995cb42a047e007300756983b700f98f88b881d004a34324eb4731a76ba1cba4b94bada901adbf83ac2ed1c53a6df58ca8107812632dd2811e937109a2fb06a45764ca46ad6ddf98efc1c401b22c5a8ed169804a042e47f5bf0e74e500fed65042b1398ba1cc40218c80167e46d1a152326d7f167a0a9420804184df0ef12e16c85b8980c900194c8c12d0a0c4281087532805cfe63109044637985e63b0402221a84c580dd12c00c75d63b04e92631d5281428531a059bc02b96fc2b36ec1756a828bac717b7b666c0a954280418216d8ca81528310a045a97b0e82e1358ec1528431a0406aa62a008542204d884b999c1847d881c6e0de8d80046a3f843916d6a0007543704021d51414ed237007542705100b7520052299818f86b59885bc785a90cf5c084310806632d52813731b133900fc518dbf4018c85414e72316e6431165b72d31b0446f96f32ba94cb72a04021d50013f85fd26c2323646eb010f8fb04bd0b45859d138c8b4d94021d0801))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x14b05225a72f7062b1c895a4ab5dd13c4895ce0018c40c106b0bd53c3fe014812b93bc88c389af8a8d694bcc9fcbbc1875061cdbf1ad9ad03904acffc3b2a120153a1f0342a1d52014776a52c80a23b152d1ddb81ae932dce815e05bca4c973a044bc4c41b83faa1201dc9751907abf72681012993e0186b081f15f539c7ec2e9ad8bac9ec50dab1bd09dc1a0a6b00630f0012953dd5f13987e82e5ad4ba89e840cb754805bc8b942e8fd54c479c46aa062b10d41998a5abadd7586c1013d1bc15e4b8c2e0fcd4bc7950a1d46810a106199bf54988e8ad0fb90880214c801085320805bc43081d404f05752bf0b407642f37762500cb8e890c1890047c72e5335354bd1f17240098437049e07f9bec2061b9b85d9c3e03101b48d0ef005332776fa2fd0be3eb0f75250feca88046d2a32dd281002d4fb9dd5dc4bb2972dca81669203cc00cb732804c84199d80ed4072107d3be0c9542804eec6842802e8fcc32d50a012fa23073d3b800795be079c9d5c807adaf198dd0ed3333730feca58048c9da6972d0a8101080fe1cd4254c820127123f0c04bd1245625f25f03707752b814182167b0a9540806152d8ac13e6638b82d61b0402ac17c765b52d61b0401a827a782c804b653b2a5575008732005ad421cc8201078428731a04ecadcf586c14ed5e51a3275642b4043f4a01b46e72600a60e4 0x4c80826a84b653a04321d520107a0fe4f01ac6726746fe07da4c953a05eec9f65b043b2612014f107c5a34e322942f72384cb53a0405721a55f73617f65ad5334fd1dfa91cc1bc80a87328042a5cca0142f4e91a56f7076a4c972a041df25f54ec1013ed6c8187253c2707a35b42fa2fc06e06473f6b66c182b156a13e003ad95417e446b067feb51090461c5810a05e927eb6b8392e2a31d0a816af013dd5a57b8ce1fb54e09b1dfd6c0be018175e86b273b5ae06a2f623a27c12f1623421d08201009742004de0329d0a010ea742805509842c15c4e45cd9e5ac4c542b61b06a71d5281a9cb54a07b1fd96c11f50ec7428046c74d63b04053d4eb22e1235a45a2789c04d94b0981dcd477f0b26a65e23320639dcf4ba1ebc9b891320b067256c0a72e20ea754804329d5201eafdc7a045a439803fb29010ec754807fb2d864100ecb740404e367e7f3eb7f65b04182f52323776a57b2e30ea974804af9d855e1bac1a82c8036dd54112a299dd10875318051f9999992d4f586c167d3e312c12fcaeb74a043aa50a010fec98805cccb9327b5d2813b70c943180404b857156f2cad5df08ed3e48b5d801e9b88484488963f63d3bd1559558c7ec8f47cc3c02c448c80a93a7db7f65b047804959c049dccdcc94d53b044b43b250a01015ac0194c5c142642400d653005e0cb7428049d80) (cond (Nat.blt j 11) 0x1c97d65b043cc07295ea56f659b4ecc71367ea061f10a49061b89cc1a403f6d841063b8193c06688a061e418a1060c4da12e9521cca8113562d008540204cb81ac3b72d61b05be53fc3c46f81904c18840061f41977061d5fd4193a77d76806a0c05695e5063a4187c065d818744dfd0193949395ac5aad7f4abcc77c767069754b63b0405e256756b7781ed061e9126b66548eec3b295201064d0197a0a941080419350e225d9ca76b539ca5d62b054f0186706c00ecb9407fb2d96410a7fecb63904ab5294cec2a1d4a015f406b752b61b04273d016e81871065ac192e76f1e40bb1d9e1a98600ca94705cfc3fb29201762530ca8d65b054cc2a1d4e010624b01ba314a0ce1cc9dccb016d14e56d54a401d8c80167a6a0061ac3b66120123b63500db62304eb01861064dc19630618c19247bb76506498192837c0b54f827a3724ac3fe2fea4cb52a0486e56e30f425700ec983054b003fb25010b64f30b40ecb85806a3b2d681854b63b042a14ca0176832d003ad3a85ac2e5d9ccb0043da4c932a054a4c982a04b850cd08434370efa4c952a049880060c0182e3a73a37620e94af01b8803fb58c17fa4a346b3e100fb653055889b803f595c17a200ed655059c9ad8bcadcb546c1a4cb72a04052a5224fd7321a707e73006488bed5ac9fdec802e1d0011701b21ae0fe9848043b003fae501 0x1a8cb75a04fddf841c0690ee448bd94c4241531b60b04b942f8062f5e6067a018e71dad10a9f3fe062cd6062fc19a47e523a1317e36760605e406153276c4f0084c96a09d1ed84d43844dc9b96b02f005b35b45e5199d54dc180e9552750b50b607d7e20668cbfcbcc032d95415ee061e4187373afd5310904f8403f6d541eb6fd5b042e88c49cc4c005ae62a062e418e1065f9efc8d04ac1e0ac819a02b82b60b60fa874804a6f30764a10b812b3bd62b5e52f92ed6ff062db6d948641060a57b3f6d94e41db65319042a194a01229075310806a3fb1a8106c2a93194a814a0c65ed3b05cec05a45ff2ae0ac065d1ed48a8484ab018af0669418b706e2a837ea4cb63a042b81a13fc88ff6d94641570fdb621904bb6a32d96817780671614f67b907237e015fd7e818aa062c8196f7b02250fc0692a367d06a24aa4a9e932d8a810a67a00631fc1fe56c77613f7b708de0df02a53e98c8b901901941c13d005f85f95af2a167b068063f402d8c94100db63307fad8c64106346e2470a50f873036a2e600d531307fad94e41060e405f25775a9066ac18aa06127b6750623ed095410804ee818750628418a37a50659819684083686386be00cb63504ced6941d8c42014f200d63200403b58d4172a1af00d532305c9d2b5ea9fb81f8efd6b56ac18782bd4f10ef3f92b50701ac1ff22113e0f2)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4ced09d4c68107176c061dc05fd060a0ad4e067a4182a27f176061c018bc1e22843212b917a00ea844049e84ec18775e619a0609612d8428117a13c5ef0b50ff017d99c8b0e02fa061b419e8121174342f42fd5a8f56c73c2210e9424062ac4083f97b8c81fa1e98db0600182627b5eb275a5c984a046bc05f3202f4bdc186a5e1fdb610905ffe10ad86c1017c019e20619c021d0881115a419bf060809d45b02e4bcda84ceda976d9442412f82f60f60f92a872c327510a045b418b80199c19bc7fd2721697fb063dc1b9f6ec436063ad93e608ce1b6a25f2062fd5a1e803dd499780ab1fb85b43e45bca997903d006665bb60f9418fe79bad185fe81b4a9c18f6067b019f87fc271203d85a402a1d48100a8754042c028802a5d58153e7e60a95328042e5c84f9418201a80b67bf27f5b516695cb73a042ac3b255201265017917a018f1452a0ef977f30662a0063bc19e5066d1fd49a85842b8ba16e0a91f9859499849c9724a9ed63a0460873108042a4c42010c5916e43a41fffb24c6411250b54f0016859a44f938d3c43ac05be63906027e063c516be7ed066b84fc9816b1ed85fc3aa15201063a8a4a10a72e100fdb6505bf1fb49884e56c1ef819ae00a8740043b29d20100ca8710419a7067b41d54949d418e4066e819e6061904d1da53a42bb27b58e810e05b013b57a7345be5a2 0x46a0316e7f746343f3771ea060e6dd354ec12fa0329fb5ac132a060d81832374ea7fd5b050fff54c824100eddb00db635059e01925db654390418e2064b9b9c19720be69b6a10bf0e0db6530905a883840150c04106b101a6e08743080419773f0db542190400603b06a036c36e207d46ccba8bf8dc1a8a1f259681849652a0419715e40c9742805a9432a5ca0157c34036cc4c1c96ed3b05fd003a96793657fd3677ff33300b65330419ff2b62bcfecb539041823333335a97cb5b0772994e41dc965390612994a8187a965a041965dca9639056ddca58c6812200ec972807725d0e4100d00db65504036d94c1062e118de8418ac66b0a56693372ed00ca842046ac3fb212012a701aa083786aa0ea8738044d802a1cc81068cc3cd69801d4c80100a743505b81e8802a1d1810a865380418af2f442c76c0189419f7067d4187c060d83bd72ab3291a2695fc708d0e90609c3a8182b5f95fd184b4dc4a94290062467e061ed9187b419f6595f9698021908010ed327db642190419f2060ccaa05fc18b3060c5b89ad82a0da0332a5f61315762372333a4066fdfc08b50c018b7063ccf3765fa49fd1ec9ab07e4695af068e572dd2812b1271002065f8b017fc19f1061d915168419ef060c0a945f03a4c8daf50bcfe5b87f6d8c641db6310904c9cc9509cc4281124202950820156f179633367) (cond (Nat.blt j 15) 0x418e63ea3e43ba3e20ed9838043b66160100e8734041a003a1d5010e87538043a1d52017f80e83208046a1ff58d401d95001008732607ed8c82410ed973804c0e8532804dc0d8216a5ce8185c973a0418ae3b80ec872807b3f662813a217b2714fe43006784196bb65421905c9c2a150a010018710a8069a0600dcb6304ec0e98ee97061c9fc1fbb29f6dac10ca9738043b29ce0133501adc2a8fe9af0280f28c252d10b0197506ac4193f00874260419bc4e54e3066b057611aa629627060cc98878c9e4025d088147a2257418fd33a33672b631a047e418731baa9cb64a0400a56b23f52841509c193a4bf4e14af06ab019b807e068f8373f0f86af065f188c183d1bf2751e070d941871063d8186d6715695e1ea7fd6b047a818680668dfa07986e800a36b03f32002d94dc100b64350508c19364bb4bd4ab064b003a1d10106a9c19b3065c402d94d41065901e01a387353ab3790d7f4b0b61220053103043842d8b006dc9b543a7061a406fc6b207c3ec07107207500a8753041a346ad064e9f944945a01d8c82010087324043a1cca010c8732804197a441962063e1fb402d50d414ae424069f4192b066a52c92c095fc5f473c07e73a00b651304e84dbc2e0207c00e885061808a4df8be3fb2d46411a30ec9748065f2d4e8100be8bb8b8878dcc0cb8325cca0101a9002dd8c011a723d 0x5b12110480073d4b100b65450419e30752ff0c19af3340fb6c2a5952010ff0fd0fe001a6512c00532150418a10065311055895981b312fa068f5aa007a87361290e41ad144c068ff6cc824157c4aa066a402d4c8c1068e819bc5636ad2f700499e95ccc1e10d018ec065708d50c9f06bacaeca9c18ea0ae068a460669418f24302360af2f24b856806068187032a32c4450cea86abf6d90e4112c5774b1068c096a901cc5088adc96439040430063a018418ee42c07460bb88c8021cc881066808c10b5a2b66d50a9068925f2d9681dc9721907725cc6410a975280616a5ca8113f0689c491a800728061957cc1a320ec9758043b1299dcb6d90c6410fc0543108042a590a010ff0e70e801dd41860008754404b98ceb725d4e417e41cde0fc828f725886410c182333722b0fb425310a040068981a24749632a0612a58a810bf01db43b85c83d5588cc81a2101be83b51fc1a7e06d4f797cb63a051b91c81af30668419a9067fd3e93f8af01ecbecdc1990d90af49d93c898cad419230ff2be01dadbe03ac18b73f53f9062c41a7c06be06e0182d66b060d4025d0d4106a4f406bc419bb065dc19fd6aaa8cb64a043b2a160127d46e066953e8547aa9cb65a04bd98ff5950864133e2b727017b0ec973804da43e08f17ec192a001aaf0fb1671a1087510804d9cad09a41c807626f06e6501929)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x120fa819bb062d03801a7b13d6a60ed062e8d91b3f62eb1224a87e8061f9ae0d3818e22221cb52a5ba37c37e061a050c9632804183f228064c48a90e43fb2160116e85c964a04e068c81aa87ed3b93ba01ea81a29061b018be088941f5d7ec0a53b92ac0a301acda848245ec192d16413a01dfd28170e4064e02c4ff032a5d6013e3066d018ad0b9069d04d99fc39818b333d50fbcb903ed285f85ac461d3cc021d0dc187c964a041dcea85dc192916013601fb5dede9058c59018b87be729641a0418736ad67b00db61504036cc4410688169c18e1067b1ea5eb50b5ca5946811621a10a81001d085c107a061e41831069f07ea13258a8118013c067f168c18bd067a0788183f069f09fc6db64109045a421d042010c9642804207306d3a97bc005ac18fd144a804ee54e9c01d505810c96548041bc5a018fa749631a0449807bd76b1e2685c56d13813a89d819f33a327a56c0cb6548055004f1da51a8192207b0ae064a11981c83909acca03949b01a3f468438064801d4af4bc570c2f15982f92f81b6300654300419f0069b95a4cac1e1ae400790ac0629123be4382058b7298c641dc96319045ee1298ca810a96328059069a772a5964148390186506137a26d067a8191d2594e811af01d810c4187d128176d90c241081b651d8a83c5e00cdc24de595068f1ad4042e066c43f4cd8d122 0x101f905ee165d0a8147446606b841822061e8ff5ce90840060d538c49c197b0f407a74a1cca018ff2a223f06d981be006395cec51bd061e47e05980060d1388498197a0f307970918c9c18fe2a123e06d95ab03801a697fc10273a1bc061e07dc5940060c85dccc11c518c5a018b5061dc994fdc99edf595281068cdfc001b873717532e461fdb7439040060b4182e7bc7e51af16a43906bf5106da819af42d148cc2ac6d98854c4981cd41aba06993f6cc42412e87325e80ca752805bcd4dc1a2e3f22273f153f00182a7b91ac43606be8e06d9c19ac067bd2e84b16d94b94d01bb3069f41a61069a41abf5b85bc2cbfd0abfb29da412e572922e53d089a0fc0bc108d6bcc88dd019e21be37d006a8197e53a7220ca54280402e9d44100ca75404000752150432dd4601007542004be8fec006080689ebc4894901a375ae5ac06ea41ab552257e0cb63180432d8ca0106bb832a18a0106ce81b300818334ed0bd1b66ff6fd1311232fc42f06394fcc017e7ab065f83f94981a3b5b05a806e941ab1520068cc33e333a33900c97540418e343b01ea45f16981ba306abc3f13f81a31069b419bf067bdbd0325d520132543942b06384fc4fbcfc8bd58ac183317152d3643f3064b52c4036d84c13f56ac2ee3f60688568807a67908cfac20f95a74fb068b807f77a51787ae4a6743a8193e0b7422) (cond (Nat.blt j 19) 0x41a7e066a419a72710f26372fe00fd65504cdd2f05e419e401fbcbb99f59ee16dd0a81067e03b261601060fdfd6a3b2de8137f0fea8580407ea0608da062f1de018645a05a22cae83b2e0a01060a4197d57706aa81bf251de41a6e0f90ea7528055f01ab143c7aa176dd50e410ecb758059f0183806bce0add06810019b200dcb7305284ce419b70ec752804cd371d50e4101fe41822061ac7b10063c19801aff062c89f49f019a87301cd9419745e2060e84f819ac33f00fec9204af43fb25601201b3a00fca950418ff0668c03fb298127c066c01a693ee060a10955e91f91e90b03fa6160142c63957306bc83addac07fc06195fb8799fcca063a98d01ae9062b09dc9d819a272663a06be5db002d8c9c1b6c873a04196c5ba060c95981a7913606f84a98aa32dbb4ec1063e4197d27706990182357542742856f76514182f0d1cd0a9088de8182967567106ba81abc528631a05cb01a3b77856a42a00694a060a5d941c41ae846ba5c972a04dfc04a147d06a221725ca8176206ba40060f46f4183c12f4eb0668c3f028919c1a20063e44941ae0065062ed20649caa859c306bc18c4984ab10ec18bf33047f47b1b584c972a0407e84e9066843e84b428018d026506dc0182b465066ec1b6c34cb884207eb1c50608d4ed4c438c6f8182707431080616590a814771e106b90325d4a0173c 0x5e06589ac81b3d0ea8208056008420204606ab41a3a7685e463e067c01af93ba006310105fd59b4214c4201829530a043aa55201064900067e418b6061908dc4619841ae407b062956e41aec665064edaac1b6a1aa060852f509c02a5d10127f7f406afc197a067a9da10a0ebcfb325358ec17fb3bc001861060f08d01e018a25b606ba556626fa6f86f606a94620bd90060c032dff8eed091fe9d2d8ca814310018b1232060fc18264dbe0419e076062816e81aef6f606bfd25b463c06afc7064d9a981b654f6a8ecb4a0418f53646217bd82b430a040060f018ae22f418e41cc19336a3070e01aae061f56c41ae467d06fc81aa847d0087520050a1fa9cd019e20018ac22d060e8e6ef6f106a812dc6341c4187b5af63706ae802a1d10106b8419306a006cfd6d01ae963ea8c954a0433720fea828053b818ee33d3e518bf10980062a0183622906d061dd6c41ae6298cc1ab65ab06af98ddbadbb41a7c4b30eca82806a325d281069e0706be0192b67b06ce9fbfb2ff5ac136f7ea0ec982806632dd6814222e13f3743b61b07f58c424143d001b3a43f7736e106be8006788187f060b418a0060d8880190186e5a206ad4192467406ccc5cc5c8196a063997d8ac0183470bb429d8ca012b07a5066eccb9a50b8c506ca8a464463542b31b056c01a390ecb548047cc183d06ba01ae2)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1066101b244aa00b943105ab01b376200a453e06a067819a80063e09e418a606284cec1bbc0bd0639d7ec1b2e07a6a7065f5bb41bac1c18630640dfc589402a5d5014a76aa06cd58817f82806c418740623ff47b06499ea80062901a39063d89dc1901ca60bb065edbac1baa1ea153f4b83f5908641063917e01b2b0776a406181199fd0193062800d65450419b967f06d998951916f43b2dd2010018a0273061fc1867541bb6068fc906007467d06c810070b82dc18e15f506ca19fda847941a713e05fb675060fc1b30068dd17a70ea9328047007543505abd1dd2d9eaea72d4e8110ea0e9823ab3b61ed3b2066d0026f061e568d887d95082410018ec26d06e67706be82c419716e106e81fad0fc19274235ff5b51a80018eb26c061e01879061803fb2e201341b01a6966d0af062e57cc1b2806eb81a375ed06c819e4ee01837068bc967b619d41af8201c26065bdafc1b7e66f1df8cca03a950a01a8c542a041e003a9d501060b8797abf71681066af15358ec10018e4265061c470719defdcbc1999a5266f06bc802a1910106ffc2a019686b806ddc6d92a4ea0e847841a019a86300098c1919b41b344060630a7063c419f73e10608c9667a8c732a04a951f49fec731905edcea4e9771d4c6413a60018be0619c186c23f0a3062b57841819a41aec50183532106e881b3030018c8141 0x4fccdb41a6e067b8f9dbb003594d41a8cb54a047001a690649818b3062d0a9c7e43ac18f50d59c1aa562f06d902a023644ec2158c1d029dac41b34064071898a41b3c6b3066adbec1bba1fa53123e06fdcfb0f85aac1825425065841a3b6395f54794ff12a06af8ff8fe9494006494a9818b2062cc25660a70ea063d01aa462e06d8dae01bdad875626b006ccc18c1c61066a9be81bb94f20fd069c88f4006490a9418b2195843a418f36270a66af06cc81e95a41b3a6b3066a5be41bb84f747552f09ff58c4e4b46b706d898ac6f82bd0ecfb11dcfb80062c419232a40e8066a1be01bb7063c98981b390a56b247406088193e63606f06cb53d94b855606ae06dd41cad06c8c7d93a58d11d4015084c11be6a9cbed65a052a11ac1a367b459e991d1ef10dc1ab994cb53a043f0fe94940063fc18ad2a00a10a06aa06dc439018ee62206cd5ab819a46f4072a41aff06ecc7c88069a024e56303b35604704717fe6a6064e91a58c81a341bb4725e8340063f818ac27f1c1a6706f881a6b06c0a06a90e3063b58841b340668dbcc1bb24b67f7154fc19e5101b3c6b17f54ae5b7a9ecb5a05966aa9c542a041b764b87f1060ac0062a49f0187010dbc1f5a981b290e0063a98918881af50a676e06c66c0018fa27b062a0187d0bf063a589c197f6ef06eb9fcc30685fd07c6a506ca01c01b306a9) (cond (Nat.blt j 23) 0x5aaa95358ec1849532a044c81bed22a006067d401dad8019bac0141978004068ec00c1cac002072b40064c418bf2b20f6066d8192072606f942cc2c81fc9067e0f94182a094f01b2506ac9da98e81b6f6e252712a5ec001930062f8ac41f88067dc2c9aec1b3e06e883d418ff63306d9819b56ff069f4606acd4945061f41a75467677081b6e06db04639635069941b2a4ac0a400192f062f4ac1107d1c19f60f4063f98c81b65141ab25240b16ba06cf41a7c10187c069d119818743f7069e019b472406f8c2c0f8c18286e24bf46b46c5e84233a206b4a54f698c542a040062ec192d2ae0f2066c9c881cb706cb5ed0f07b1419f4063f18c01b630c1ab05220af6b806cec1a7a08187a069c919018723f567406dfc1be16fc06dac1b6963663463246c06c9c2e02858812a52981a6000192c2ad062e81e84067cc3c418fb62f06d88206abd4842b82b419b172106f80f818e4182539adc1b3a06df81cb606cb06c564bc6bf06da98cc79918c18716733f44a80b7069841a3f5ff7b34a546b0018b9064acab02b42b03c019b072006efc33bf063e0d063e98b9ad81b390a106d85ae8da402dd51414f206da14fd8cd8c41aa90b553d3f247b3f447d0018b7064a4aa8b0770ab6b406cdc3b819ae6fe072cc1b2906ef418f81fc195a81aa8069c98c81b6714d9d3bc4069d8fc418760a5 0x4193107b0a05bb071fc1c66066d41a81d3c2001d94c0106ec41b7b0087534041aa906a9c1aa506a8e1ea54e81323668a87db5b058fd8861f294e8174ca53a041941981a00064e01cc196032a070f5ec96d01c7a065b81aa8071409c49116a11f467c032a59815f3069ccb90ac0700db32304bbc1ab800c9c19a6070e9ebddec1c3c066aceac1a3f5ff5f76e526c06187ca95a040070f81933325064ec1c3800a6535041a72849632a0419670c86548041b612697aa00b3215041c71474098c419636bd067a4788b9cec8ba01abb00197f320067c81c33774070d419a4429683f21d2012819a1064ed7bda070b0df0e8dff4de01ab92e2a65ed3b041960c8fea6a071faa5a815a2016941c69070c0197f501c32db654290419a606693ed950e415fb5f15e35ff0ca9658056c06a0197023d064d21f2996812d100c8742041cbf4d7a910018df7818f506457f06bd4196b0718cdfc036d8d816bc071e81af85ec5be00db5350468c3b58ca0162c065a81a62069801a3a2370ca9638041b3a54ca63a061f298e815a7064ad8d5cd41a6da65d63b0419831d4ca010ca6548071fb596813d4f89b954219041bff073d4196e74ca63a0432a1d2010ec8748043fb1d201a87d63b07b3f6a28100c36d071a432150a0113a0ec54280723b59681183fb21e01ecfda5a040181aa72bd36706b84036a5541))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x419fb1e60ca6428041bfb1f10b5fb5421905d85cfd7c03b190a016aeecfda6a0400669c19ea6e023723b642b31b07ed908641b65431904b9d8bc6f87bc7aa9536cec1c54db3b042e02d40374066817f81b74067a81881aa2481ce44e7281b7867666c6605e606a90e722242d999032190a0106a9c32a5920110021948c107000c865404b802bc00c9652804019508016b332d00197967c1fe066f0036b067ac2d419790b45f5072ed2f81b6b067859069e49071d81cb90ca842804c9473e336033f3260076520041abf2b006f981bea3293e33e40669dbdd89c1bfe2e10a21ef071b0406694f98dd0dc4321d0a010e8742804ca000b50af072d92e580c8752804197f6755b732a1f8001b2e0ad3640b3065a01aae5ee072d12dc1b64066e92069c80215098106f071f80372a5c16b26f450021d518100875260401d50c4107188a060dc19b70854208043b65d6011ed00dc977041a3a066905c0307b180321d5810019671e10669819fe06bb2db590681062ec019040c15a0002802897841ca74aa06cdc1c7a5f31791a133f360002941fc1b360087536041a2357a57933d067e4990014c40815f246c2721ba0699019e85a600193307c065a4ccc19b25bd0728c1c6a07199e9deec300b9651041b366a26e46c1a7c2ed265421068e0ae4182a40b5b0068d10ec1ae24a55f42f932a1eb001967 0x1074d41c3a06f9ca068f43cc2d5c06bd402d88541072a418e800b63170402d8c541063f018f0063f828818320ca8718041969073801cbe071901cee073980321c90100e8724041965063c4192137b061ac32a54a013a50b2232067e01a34067e82894cc025d518122d2296240019ec067a99a01bbe074b01def071f41c7b073d419f07660ca875804c6bf6b56e362f26d0e87528041aec0618818b2076068981c6d00c764405abc463906bcddee1f2a52810ec8758043d9aa419c1aed062068671003fa1d60100fec84043fb1d601c8e875a040321d401003ec19be066fd8f01bb2071bdce81c71067901de3073a41d22074ec890ab8036d90c12b93b4524067f4ae9f66f142a49b940688536e1062c4206dadda400f20fc87580723aa5a810b2634001b77066e83d8ed58dc1bad073a01b0aac7d418a1072e01cb0064c48ec7d8dc819bd003d419e20f607a658a8206bd8d9c7f8ccca95bf0a990981c2d001b753ab068a58d41bab068841cee00fecb504197a073d03b6152010ed8628058981d81ab6066072cc1ce306706f841bac6aa6a06725fa23806ae01a200622ed067c9cd876e218032a5801c96db5b05ce82b81a2040bd98f832994a010af1ec1fd652b31b041b741f73c54039c3900066c019a3731fdb54390419ec5c1b7200dc86704037215c11c32a58a01382a018e1069e41ab3) (cond (Nat.blt j 27) 0x40069a01b001a60a73108040069bd3a80069813e8007100eca9604006f00eca8404006fd4e980068c84840077b8026194c1001a3b1ec001a3c00a7644040068e8dcc006984029d8d01005e03d401770fa005c098c016e008532304016d00b631304016d007431304016c0074303040068ac59c1daf069b01ba67a0072cc1a64062b05073dc05c1a2a16606d9d6c8f068bc18f5074d07729069ac1ae306e95dfc197f0668c1cb2081a63062ac4073d8016b585941a32068a56c5ca01ae24ad06ef08e81bb6501b36061e01cff563069a9ea0463b16a32dca816621f20699dafc0062b019640748419b0065f998998de881c73001be16ad6ab2232fd061e4197d074900061d01cfb06fe96bd8dc03f716016206d849063bc1d2e06c9443ff0cc1ec4200a84208040068881a3f77723c2fd00e13d068a81a21068806068992e43ea1d60106cf418eb074a96c92901979065dc8073e9dd41a613f6a5cb62a042a190a01a5c642a0418ee46e7a606ea80244e44e0fbd2e16901cae141a71068adcfc1cfc3e43ab46806d941c6c071c01a3346a068bc2a19520146b6fa3f6081d23074841cfd069c8186246d466063b11b01ba846e0019733ad0a8742805de8013a1343eb076e82dd5b58c002194c81a87cb3b05bd41b2306abc1a29061c5dec1cfc62d00206ed003e7069984c44d84c19c41d37 0x1001b2b1c1dae061ec1b5407b067c41e304fc0bc141b81827072fc3f5df5807cb002a1d141060901cbc0aa06e87a642a0616990a81077e41e21281a7a13b011e8fca6a044f80075067ac1e2a069e41c81f2606c943dc1b3d1281ad46b077d850608527ff072e5b8c1cb70a50ab4e621ddc03fb254106606efe9743904187d065843a5d4a01077ec1a74001b3912406c841a710f206c0640607c3a4187b061e42e0be0bf8bd43aa14a01077e41874069c81dab3f22fb2ff2fc008d8498ef402351253bd004908d0fc402331233f500488fe402314a200481d9c00ff76e003fdf8400fdca9db6b0400fb7ec003eb2a76d6c1012fc1871008b61fb24e81008ae1f258e81008a61f254e810089c6ac0226063f404b6064f804b5478012d06c801fe4bc003ac1a7e007e95d401f906b9000e8dca953904006ae8ea4006ae41afa001ab8dca643904006ad8e9c01f14af007c01b6d012981b7c001b24529001b2306ea0006c88ec404a206ec0006a846e001e906fa001e806fa401e806fd00069f41bf70079529001e5fb531090401e3db53109040069dee54c4241002bd8a800ae0feca780400ac0eca8780400aa62f002a4ea00069c8ebc00a70eca758040069bc4bc00a45330028d7a800a24b3001a6b0ed974804007f0eca6480400699c3b659201001abf0ba001abe0ea8628040069a83a190a01)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x4008d061800101d250040fe0050f0007061a801c1ea7007060c80181861005074f00101d7000312400207b8000b61382c2b82b42e418627b8073e82079ac1e67068b0284ff45060c848d1e54a41b700b75b1076d56bc0282e04fc1de8134004310004fb82b018601360ab7b633a073e01c401d084411c48018a10ec9658044a02a01bfe099a1c805950fd48c183c775066073d00184b04cc2a450ecb65807fb2cc641061f4498183b0a67b13350b2139077884b10d81ba306c070f41ed2f07c25d72cec106a91bf40082c04dc1de012a4340a5060e41cf112f0a47af06a5204e70ae120076a01dac6fc5a65a843a4386634ba070ec03c1de924187a4ff4e60769c206eb818b8078fd3a802018794fe0ac076a81b69060dc1cef12d5a37ad1c190e077a13941b6d0e86548044ec1baa078d56849885078ec1cc1d01c624f506098f0fe8748043aa1d2014d3ea9972cec14f3003061d13e429c1da506d90183212857e7a800ec984048f48077892fc1da00eb0ab06cfc2894b84dd1ec6f41e267001c3a84982901ef10fa0fb42e4670087542044dc3f04e032a15201079c81ce40b8073981bdbc5742d06257a7a40637fe512bf724c424107d078897742931b04021d0901004801f81b2e067d01e33281db1061f81c41c13fc182a7a00e107388c9040ea875805782a3b25a81069f81c81e25362 0x41eaf85c642a054541965072ec006c241901bc1bb40a85bd061d04d859c1cb622b101cb21b706fb01e35175a7c964a0418fd061dc18018710fea758047a1e0629000661818c1801b019c1af706ec53883a150a0106fd01e3713885c974a069725d281060d81d7612d062813ac7900083e807818418db06706207ec81eb107aa41c2007dfdf8844bf4bd16f069c81c220e8540804f073a44bd2801b3b060cc1865071e42fa93258e814e612f4e7001901801eac06fec1ea606ecc348b1302b10619c19e3075f53ac1f640779029d4ca01073d0070180188313f0618c1bf707a881eaa06fe41bc1ea80e007ab01fa6062855564074e45844841e3a06fc41ca10af2af7f906ee41b81879072b460768c884c652a04069879506006fd41ea007aa01bf706d07a982f81eaa07e901c4ab4a078e01bb71c187f074dc4ac2b42c12955883c41bef071fc03b2590106b0ec652807a3f71a81e8fdb6a071976cec107298045a58f06ea41ea206fc440a75318041f39061881e3106ec0187007e901ea306fc9ed019c7060f8817f281bf8fb65419054b4a0135cc10186eb653109043cc3bc9076d82c01904060ff727ed6c110601424186b06e8c4bc4b57901c3113d060f4706200a87420418380fea748042a18ca01eafdc8a041cb30e40a8dc9fb6b04030e061b41d2507e530070d41de20e50e40aa0a1) (cond (Nat.blt j 31) 0x1275469064db2136cec15660ec8428069f210a815632771a00669d5885002f82e81b41ac2ec1e45281d261b006683abf6e281eafd98a049bc19305615602740669365bed6c1001d019c1d42dc1a4b0bb181d201aa074881c3807a8478418e406217d07b846bc3aa10a0163569b1aa325928100ca855041d790699c1db9546074944d4197f4839d4ee9f150a813a12764d38db0070b6070cc1e7c1bc062fdd17807af06b818bbca8db6b04032a1941515076d41d750698c3a9c8201074829f190a81066f419a7552f960036c99400829898c0081db20030800670aa2c32690029995c1989e41d97a80602a028019429d70ab640321d5410709d116c00ca857047073c09911b81ec61ac065c14b01c3626652d42300a8654041d77062b69532cec11c8371068da1f150a8100ea65404dc89264073c000795a4232078e04e804110a3741e01f6d28594032a19c10658c5e818a70ea8728043faa1e01068be1f190a8106a981cec12a066a95d03a990a01070b7abf6da81078b41ce8130234065ca1f255281eafdc6a0419c007807a1c85018b906d075c41e720ea57c070a402594cc1078a43f84b21ea5528100307022200306f9400c1b01bfe00306e4ec00207994006c070301c81bb706bf47a87bd3a08101f3e062c41d691371710bf0e24f91ed85a964a044e018a8072e01a28072b81d7e167 0x4010308c880103ac2a55c80141cbd0050ed063c00141ec01d508810030a406dec00dc3360020e22b50039c28438c1ccd063b020641ea066b81815a95ac00a00d1074b41c6307ab03b259201078061f069400e10e4072581c01f43801f82fc1c6107aa87a818ed183fa9ca012418e81e807a8c5c50f4e074a86d09f819a4)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
