import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,false)],[(18,false),(1693,false)],[(18,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100290032e9c81002f803661d4100280032e9901004d803f65941004d003b65941004c803b658c1004c0036e59c1004b8036a59c100712c00d98610401402a61841001fc02e1d841001f42a80261d94100400dba57040000009f04036e95410019c032e958101100d98550403c036614c100d00b98510400ee00c87510400ec00b87530400ea00b87510400e800a87530400e600a87510400e4071009875504008e003841b80261d4c1003a0036595c1003980365954100390036594c1002f002dd9501002e8029d9501002e0025d950100400cba44040000005f04032e9081001b002a6108101900987470405c0261d14101500987430400af00d96450400ad00d9643040000000f04021d91c1001fc021d51c1001f4021d5141001ec021d50c1001f001d95181001e801d9510100000007c1009873504007b00d963504007900d963304006e008753704006c008753504006d007653604006b00765340400690076532040000003f0402a608810019001d949810018801d9490101800a4324040580290c8810140094324040480250c8010100084324040380210c80100c00743240402801d0c8010080064320040180150c9010040054322040000007f040150c80100d00d961504000000af04021d44c10000000bc100765120401801484081004004210204000000cf0400002fc1 0x402290a9842804026c07654280401b80cba328040268076532804023e0cb432804023c0ca432804023a0a943280402380c843280402360a843280402340b743280402320a74328040230087432804022e0c6432804022c0b6432804022a0a643280402280964328040226086432804022407643280402220a5432804022008543280401fe07543280401fc06543280401700cba7180402200c765180401fe0a765180401fc07654180401fa07653180401660cba4080401f607654080401f407653080401600cba2080401f007652080401e60a432080401e408432080401e207432080401e005432080401e607651080401eb0a921080401e90c821080401e70a821080401e50c721080401e30b721080401e10a721080401bf08721080401bd09621080401bb07621080401b90a521080401b707521080401b50c421080401b30b421080401b10a421080401af09421080401ad08421080401ab07421080401a906421080401a705421080401a517604321080404c03fb71010000001bc100fedb40400e500ecba40400e307b00dcba20400e107900dcba004007700dba9504007500dba930400bb00cba96040000004f0403b72181001b8036ea141001b0036ea0c1002c8032ea181002c0032ea101002b8032ea081003e403aa6101003dc032a610100180036e9d4100298032e9d01) (cond (Nat.blt j 3) 0x6594c864100eb3fb658241008c372e58241001ecaa36ea5824100e9bb659424100e93b658c24100adb6614c24100e836594c24100dfb6594824100c8261cc824100deb658c8241001ac9e36ea44241009db6e98424100dd3f658424100dcbb6584241001876e58424101fdb95109040676d94424100dab65944241016dc931090405f6e4c4241011db63109040362d9631090402a80fecba80401ef0fedc880401be0fedb880402a20fcba880402a00ecba880402eb0fca988040148940146ec0372a5c10032240031ba0021bb00b8c9d832ea6201006f43fb71e01006b03fb6de01009c03f2e9e01009b83b2e9e01006d43b721e01006903b6e1e01009a032ea1e01009983b2e9a010099032ea1a01006ac3fb71601005e83fb6d601008f83b2e9601008f032ea1601008e832e9960100ba83b1d960100ba03a9d960100b98329d9601005ec3fb71201005a83fb6d201008b83f2e9201008b03b2e9201008a832ea1201008a032e9d2010089832e992010089032e9520100ad031d9520100ac829d95201007f83f2e8e01007f03b2e8e01007e832ea0e010099432a60e01007d832e9ce01007d032e94e0100a902dd94e0100a8829d94e0100a801d950e01007b03f2e8a01007a83b2e8a01007a032ea0a010079832e9ca010079032e98a010078832e94a01009c829d94a01006f832e90a01 (cond (Nat.blt j 4) 0x401b33e0dba94190401b13bedba93190403bcdba83190404bafd963190404b8ed963190401a7db9631904042b43898763190403b2dba53190401a1db953190404a54329875319040179db653190404aad9653190403a8dba4319040177db9431904042898743190404a2d9643190403b49854319040324dcb921904016f37cdba921904037adba8219040320dca7219040376dba72190403f8d987219040372dba6219040470fd9621904046eed9621904013adc9621904013bdb96219040363d986219040366dba5219040132dc95219040133db95219040374d9852190404353e29875219040129db6521904043ad9652190403339865219040336dba4219040122dc94219040123db942190403b498742190400fbdb642190400fcda6421904042ad964219040323986421904033a98542190402a1fed321904027f322dba321904027dfd9321904027bed932190402790eadc932190402770ebdb932190402750ebba93219040273d983219040271db7321904026fd97321904026d374987321904026bfe63219040269fd63219040267ed632190402650b5db632190402633e6d963219040261fe5321904023ffd5321904023ded5321904023bdb53219040239da53219040237e953219040235d9532190402332ea9853219040231f65321904022fe65321904022dd65321904022b 0x1011f372994e41013cb6e994e41017c3f6594e41017bbb6594e4100af76e594e410139766194e4100aed3a36ea50e41011b372e10e41013936ea10e410138b6e9d0e4100ac76e5d0e410158b661d0e410118b72d90e41012eb6e990e41016e3f6590e41016dbb6590e4100a8b72590e4100a8f6e590e41012af66190e41014954ca61d90e41010cb72d50e41010cb72950e41012a36e950e41009d372550e41009d76e550e41009d6ea550e41012d3e6150e41012cb66150e41015cd48261d50e410099f6d950e41009a369950e41015db65950e41011be61950e41015cbfb658a410098d1c36ea58a4100fdb729d8a41011b36e9d8a41013876e1d8a41012fd3b3661d8a41008e519b6ea54a41011936e9d4a41014e7721d4a41014df6e1d4a41014d538b661d4a41014f3f6594a41014ebb6594a41008ad0e36ea50a4100efb72a10a41010d36e9d0a41012db661d0a41014c3f6590a41014952ca61d50a41007e76d950a41014ab65950a41014a3fb65864100eb372e58641007dd0936ea586410108b6e9d864100e9b72e54641007c4ffb6ea5464100ff36ea1464100e8b729d464100fe36e9d4641013b7b61d4641013af721d4641013a76e1d46410139d1d3661d464100dd372d9464100fb36e994641013abf6594641013a3b6594641006d372594641006d76e59464100ef766194641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1018da14a4c6c101a921e58c68101bd5d618c68101bd90dd9468101bd109d9468101bc95d4c9d94681019ea1ca582c101bd59e21e48428101bcdd248428101bc55208428101ba10dd9428101b9909d9428101bad5188428100eebfb6a5a4100ee579bf6ea5a41017ed5ab72e5d641017e4ed578b6ea5d64101adffb21d64101ad559372e1d64101acd59372a1d64101ac56eb6ea1d64101abd8f3f661d64101ab58ebb661d64101aad8e0e8b7261d64101aa58d8e8f6e61d64101ac3fb659641014d372e5964100dfd6b36ea59641014c372e19641014c372a196410169b6ea1964101693f6e9924101a8bfb6592410149b72e5924100dc55fb6ea592410149372a19241015eb6ea19241015e36e9d9241017b76e1d9241017ad7e3661d9241015cb6ea15241013e3729d5241015bb6e9d52410198f721d5241019876e1d5241018fd7b3661d52410159b6e99524101993f65952410198bb659524100cc76e595241018fbfb658e4100cb7f6e58e410138372e58e4100cad4e36ea58e41012f372e18e41012f372a18e41014cb6ea18e41012e3729d8e41016976e1d8e410168d6c3661d8e41012c372e54e4100bed4a36ea54e41012b372e14e41014936ea14e41012ab729d4e41014836e9d4e41017d7b61d4e41017cf721d4e41017c76e1d4e41017bd5f3661d4e41011f372d94e41 (cond (Nat.blt j 7) 0x101af32e354ec101cd2e9f54ec10148325f54ec101486e5f54ec101eca61f54ec101cb2e9b54ec1013eee5b54ec101ac329354ec101c9ae9354ec1013d6e5354ec1001822964d53b0400608259750ec101bfaeb654e8101bf2eb594e8101d89d32e8e8101fbe1d6a4ec1004d612a5ce8101fadde21d658ec101dda1d258ec101c9215258ec101dca1d254ec101b9e19254ec101f85dba1d650ec101b8e19650ec101daa1e594e81019b329364ac1012d5b8aea758ac1019a329358ac10199b29354ac10199329f4cac10198b2934cac1012a29934cac101adaeb660a8101ad2eb594a8101e918eb2b50ca8101e9e1d6a4ac101e961d68cac101e8dcc21d658ac101cba1d258ac101dfdcb21d650ac101bf5caa1da4cac101dedca21d64cac101c9a1d24cac101c921e594a8101c8a1e590a8101c821e550a8101bfa1e58ca8101bf21e54ca8101da1bea1e50ca8101dadd6190a8101da5d618ca8101d89d9dd610ca8101d819610ca81019b2e8f586c1010eee5b546c101da258f546c101d9a58b546c101d925974c6c101d8a5934c6c1010c298b4c6c101cd61d6986c1016e4caa58681016dcca9d468101cbdaf21d6586c101aea1ce586c101ae21ca586c10199a14a586c1016b60ca586c1016adcca586c1016a54ca586c101aba1ca546c1016960ca546c101aaa1ca4c6c1017fe18a4c6c1 0x40633ba9ed6b040062d721fb5ac10018b3b87ed6b040062c418be987ed6b0400628018af87cba6a040062b61f2e5a81001934d96fe5b040625ba9fd5b0400619ee5ff56c1001925062ca61ff56c100192cd96fd5b0400618765fd96c10018ff062b261fd96c1017e6ea7b56c10018fbb87ed5b040063e418a6987ed5b0400648365bb56c10018fed96e95b040060cf65f996c10018f1d87e65b040063bc187c987e65b040778c8edb5a0407f4ba8d95b0407f2ba7d95b0400639ee1f656c101dd32e7596c1016fdfb2ea7596c101dcb2a3596c101fa2ea3596c101dbb29f596c101f92e9f596c101fe56cee5f596c10018b7c87d65b040062d6e1f596c10018b30618261f596c1001822062c61f2e96810018af87cb95a040062b61f2a56810018ab87ca85a040062a61f2d96810018a787c965a040062961ee596810018a387a965a040062861d7b52c101ea2ea3592c101e9ae9f592c1001828987d64b0407a2ba8d54b040728ca7d54b04077eba7d54b04056db97d54b0407fe987d54b040778bad984a0406fecad974a040774bad974a040772bad954a040770bad654a0407e5876a94b0400618e1d6a52c10018617ee875964b0407bf7ec876954b0407ea879654a040537ba9ed3b0400618b65b94ec101d82e9364ec101f8a61f58ec101cf2e9758ec1014aee5758ec101ce2e9358ec1)) (cond (Nat.blt j 9) 0x1cb7ed6b053c41da92e54e816307fc1e2327510a05e00cf1ad0cd01f1b981864410c05d1eb81e8706900ceca3a57e14af060dc4c4fd4b6b333307b6e542363d0a75328048a7b965a051d56c59ad58402594cc17ee778071005430104efc4060fcb06942ba7b954a0429d0c20100fb9ab0cb1c812d09071060d819073f000ccc18636a50fed988043fb656010fed97804d37a7b64a4060b0498fa9aa0ca01c1bf01c4cd2e7fb5a813eb064065067a4b652a045e818300a874280509d4c68100dd5ec403550d41984d53b044e5ddc0328068cb6ed5b0540fcb6480592e54e8100c90d89e91098db9ea8ea8190bc99f0bf003ee61010fb9738043ee192015e10a87328046905d13cb8ed6b072e7b5ac10fcb878043ee58e010fb96580403ee59015e64360fb6548041d8c820119cf3654c8241ed53209061ee54e81cb9ed5b0402f373366b2eb4ceec02594c413ae2cdeaa3f2da810fb954804dd954219051bdfdc02ee38af03ee5ca013377734617e90e33a76652e5ed6543907b594864100ed65505ca96f1cb8ecbb594c6410a86548041d4c4201ed63109045a8fb96a043ea1d2014640fc7eced542190402e20fcb988059ac032e594133837c729631a069ed94a817b001983b6bf66c1018ffaebf66c1018f6ebfb668100adfb3ee628100ad72bae6281018deea7f5ac10018b90639a61ff5ac1 (cond (Nat.blt j 10) 0x4afc18b5064dc7ec69c417d5e322b07c3ff64c82410095323040061e818744ec2300a75408059f5518c82810019316dad4187707532080439c9c02a59520142b009981998061c005795274733ff3b3163161067e5fcc18376a70629da857cc29871e3062c418213672730a300ea87a0aa8192c37c1d6e08a088019d9d9988025cc8c12bb2b90ae062a418a52795f13835438c014c8081061a002a91ed179526431a041c52989a07c90896905a4b962a043062ac03a41e22a4067d01866062a902a623e1ea1761c9c099819bf5a2555098c6c12b50a754280429d482011ed066a1287b650c241526430a04006900a7532041a21006532307994c8241532610b0402950d416b51336bd00a7546043f65d2017ed742961b048e81b80063dc03659401241e499003594cc100d6535042b803654dc1ed9320904a8818700aa0b9652804a94fac02a1c901230060f82b20a58c6810ac0019ea6a60073205053b419ac00753020402a1d181ed6530905eea12594e8100da82a8ce1b88d89cd8187a6bc65a6d4b0ed0581fc019d01c52360b96548041a9b629323a4b973a07b594424106094b01631ea998153a47e64ba06189cc818766b85be081868066c991f27d8e00365061d5add43af7eb2c01950d417a451ea18f802550d4121dac4e5495aeccec28dcbdbaf6dd086412fa0fcb74805aa4025944c1 0x106542a724064d018a44260619002ea11812bdb74d53b06e1354ec13e73f33e582a430a0432dd0a0108431080432e08201cb7fe5b072ffb5e81fe5310906e35d0a81d74e53b0403f50668dded74d1a418ab13a573064844ed2dd6fc03b594c142023e0677780ec336849652a049bd1ef2e7f5ac1cb9fe6b0418f50649c187500fe655058f002a5c98128fdc183100a98200441360a90f3138184e7b65d0e4113f0adc8d972a0418e600facfdc8d41979060fc2c5d2594e816e8062e82a5d0a012373b1d97e53b042c82a5cca010bb003a802a1d1010ea0618ff594c6410aa00fbc8b41971066d819b406510187900a75420449c02a151810a9060fd1a429cabdbcc2e00238490881f803ef3c19bd2311e31bd00ba8710432a400cb9840470032e1ca010cb874804bf0c5819503b2060f18b8aa8bc9be029d08201542630b0401b5229066d46088bc93f90750002e90941061fc0290808106399f29e2d509842c1060d56f45e5c8ca8c8841a82dc01b0066c022e05441c00608c02e90d41068b805632270698418eb067892ec29832a72e971b7403be7ec7ba7aa7687360fe3b60753ba2ba1f84113cc2bc1ac0d5888981a60063a819e14ba0a5ed9421904a94b9da65b00193a3b82b81f638a1fe1aa1c85c029d51013a3060b57fc30689c18bd57995086415b417027827a1f80a10ae74185be80)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1fe6310906d3660a8112f01cc8eb09909b02a54820128590196f33b5314f77ab6770ed0620b6526310a055ed931090574270018be00d95330448c2a54ca0123e011dc19a5067851bc2e960ab341861473601a6d062f6d3660e81062c819f4060f8014c84c17676e92f32f119ddddd498c8b4029d49012019667360a73208043d9eccfb4fc50a9d4681c4d872a04196f00cf02e594e01b4d653a06d361ce8116e5f96294273ef1270b83208044c003002e9d14106298029d0881068fd1942b1efc1833068d5dd58cd7854b51bc7ed0bc192f42342106acc18ad0cb4208051065b8196073a6ac2e684a962a04029cc901060d8193843e3ee167b4d872a06e1f54ec107acbfd98a072ffb62811e0d87e53b05cbc046043c066f9ed9fa09e81c81a2a177341d04092c08061b000688821260bf06afdd8438c3d41bc18ad00bf13d92e01cc2b8042d066ec5d01a274392775f75ab4ef4a1064e418e3173172142a594a0136e68aa12d819300658818b00c5d039c4c45d81905dd4b85f832e5ca01010a85c4187e0f006172c063e818853f22bc0f40640fe010a588d3f418ff3f3061f7b654424106272a2b812f2e42ba00cb976049ac1aa30cb97480418a8064e1d0a546c11890019b27aa06616b0777bc0620689802e9d4c157946d064ac18b367752f3dcfd7f53dd0dc29418e5061dc2ae9ee59281 0x106680197a23073e22f5f6155d1bd0c80874a962a041d8c42015bc065b03b019aa0e9ed5310904009a913f0714074a963a061ea592810659c0424729651a0419e50138018740668002a5d0811a9009651504015040c12f133908741080402ea59c1064fdd258c6816b074a653a05d00186c06ab53901a66060f818b20a900ba945041abd065ec192307e00ba74704192c00a7402041f41c01ec026194416c32e19601069b402e9d9c100b76470419395bd329007540205517813032c66e62253a0f743a4623e637e2b4066f07d8fc85062c002a108814b716e3418419bf078428651a0509d44281177012b1d2594a81068e402a610010b80678032e10a014711aeb8d974a059f85c87c0014c40c184a653a04e8821cc4201065d7b65cc6411780be012ccdc4197f0639402a10801162829651a052a42bc5ac32e612011f167410df2a2d94e811b00a83208045c801e51381e71e8001a2aed65409049fc9e4380006b06a8018f00ed061d01a447a652d3614e8100ed8550404a70ea0660bb741a01a7d061c432670b80f316e12236553b06af9485ed5a85cec3dc381518c42813b47cc4c18819784320129418e90e84a10630688419ef47d0640b96c199c06385d069ec1a23061bcc1317393b30668401d50801ed95219046ed65429046e02bf59798ec11393b34f90a113033f065b45d86ec19a1) (cond (Nat.blt j 14) 0x142d0a85428046c4c9018f2066eadf615281068ac196d650d41ec1b6606ba46b04a32ffa628100fe96504182bd85e63b0490a85328047a018a572a961a044068d1c014cc193507506d801ab71a6063ac1aeb061b5bc402ea18c14fe842961b0432dc82010a8603ff2e3f9ac1d84e63b0418220018b324cc4c8c1b2b06aec18f5063dca36306a9dbad9fd5c45cc5d1194e951d61ea552810699019e20609150a586c1b54d63b0715358ec187a542a0432d50a0100ca543041ae9001b81927064e419bf06acc5e1a4060c02ea1cc133a069f99d85a90e91981a3026a00fc402a1c48100a87320538cff429405201730690648952c1aae26706be81881b2d065914b018a6062e1be97d16814d819f64ea06788197406d882a58ca01703e02e1cca010608019ae7f606e9a1ea58e8100d6435041a34062f802a1c8813352d2cc1979067ec3f610e546c1b7d842a041c41d0c42010e60e72a6d84e53b0448004f606bc003b654c106a8c8f1706c894841b3c57f3756ff7b94334310688419fd23b7690ea35bbd7a55d41a2d0b874280419ea06d9419bc066d81b3606593a55086410ec33b654c241303ec19a2842951b04ea49fd7f432e58a010be3b2e7f96c1067062c6a2e5528184b953a04196b013b01a7a23354193000a97220418ed069bc18710628c02ea1c0166c6625b257e562536067d819f2 (cond (Nat.blt j 15) 0x11ba42806b881a301a32fa2f41302b12fe1e41a23f200306d8c1aed32d1c90fa8728056c805b95bf06d84b6caa188c1a3f6ed1fccbfed9a0432e60e01061cdcac1ab33ad06ba4021cc9814e84a22ec060b018b84cca2a3fb5a810cb6548043faea2010fa854807595086415a963f06ae4bb9d214ca8101127e5f9068d5b8ce947c81ae1067bc32150a016ec2e36e600c86540723fb5a8124eb03f21ca014e74e167500a9545046a9fed6a04bec03ea55010feba58043e950a016b00072745ef068adae5c06795af47a0decaeb2ffb5a81a8cb65a05afcea432a596010fca878072bfb66810078818f50649419270b806bcc19b3065c41ac1b6d381bb65f9779060cce945907bd2b41931075481a7b0cb752804da12e92b81aa61f854406eb81a24207067f84f59ebb6150e4128b12352d529c7d852a041a6a00f8edd7652c1676ed94319047c00060b12981a7406ea019fe07542080419f7db85439059c832e14a010a9642805491098c42810f901589e06d802ac19640a406dbc1976066981af0063a16064901a0188533c4ae4aa43e432206060e81bea068d0ee819c1a7a067e0df10d019e01c40cb8548042e6e1758ec140c062c07cc053f0a84c19210668c19529c196100a8742050b81be6069d92a802590c0106bac1835062377066ec18e3b84d63b04a601b3a3b8336009643704ecc19f1 0x4a0189c2a4bd9dec1b2326a0702f70648432e54e01061d81c018e2301c52a818f806688906766406a99ca01b360feca78059ca9ed5b061ea54e8174a952a042881b2a6c18aa0a864280402630a20690cdf04181c8bc0bbc1a6453a6e86aa60ce41d590fc8748041fddfc3901b27331017f818c226e0a02ed261067068062e840694a206cc0825b9018f006988007f2ec7710c183b06bbc6a81881bdd9c1af53f32600667a517c06d7a30cb9658041ec1e41b24061901f4412440006006d07d2ea66506a84fc5ad48f847a317a7a12b842107a078063f43c41f0b883f29ca01a7cb65a0405f8748ec1e81845a4b9c1b2a0feb9880499ce068ec3b96ed5b054063a01afc2ee071a800772e5301a39063bc19ef2e4633069d5bddcfc1aed060fcfac1bac238781b270cb963804dc29f2e5a815018bf0694a306394ca85b01a032190a01283218ca01061e41af91832a1920174a862a072bfb62810fca7480405f886a953a059377001b0ae5cf81ae63c8e8186222d4ccc9ac9ac032195201322365a8cb96a05e00fca840723ee9a810676a600ca9640432994a01001baa54194ad0898c2b23213fb1765d0864157a009764705ebc32e59201016bc1a330612b02222079c321d0a01974d53b04ce418af6a30688405bc5ac39e2ab62606989cc01ab81ff144b4ec99d9df98d9788406ac022f32f22f1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1ecbfd9b0400bf2b3634cbed98a053dc1b7d069a692e0ca810069c1dea1f94ec10ec874807fb2a564100eca8604006eb41babc87d53b040372a14100dca87040372e14100ca872041bb500cb8720458819e837a4f6fecb95904fa40067c01b7a74193e073b9fc01c7c06bb13f003b595011f7fed521904035948c1062f41cb14819691fb069c41a733e34ef06f9c03b6550106588ef0f9002ea58c1066e43fb2120132800ecb8504032e108100cb870061ee5928106ad85287fcdba1ee58e8106e95fcc192d0698419f332200a8731061e98ca8106c952f41b33381a735a9340072e17e001d8c801066941823064a5d2994a8184b963a041a2d06bec1aa97eb2ff327610a049996b8197600a00ed65604193806988192a4be3390087324058b41b2b0feca880729fb5ac10ca7328052c81a6806899ca98c68116b1607f957d06be7fb5442410019ff066ad2f58a41aef3322f5018c01b622730b22ff07932066e07a06ac018ec075581ed2d13071202c41ba006c18192a0648832a54e013bb0feba68041f1c9989832990a010ca87480418b47ac06cd000ad2fa77f06c9c1c0f27b0628c30ac06706826e07438e9d107d2fb373069bd595bcdbadad418c19832a5520130cf1ea81b32002acbe1dccf0619c1afb00a7624049ac1c4b58e901b4c2783fe081a6c25bc0cfcd841981841b300627a8 (cond (Nat.blt j 18) 0x106d9d1f41bf73785315b5068cc4e0df0007088a801968074f01bec313a81cc193600d6536041d2c4e36e5075cc19ef548067c51f7b23d96c1ecbf98b040321510106cf024e42e2327238073bd6c17e01bb206fe0dcc6c01a2e001c33ecfdb8a041abe6ba84a963a0405b8189f87061ebfb2e5a4166f0cb97380406e70ba6e96bb701d69067ad95354ec15b40a96538049e4f5330c873280418743c0321d10167f63ffd65109041b30fed6519042ccde4f988d006e006fdc1ab0064f83b290a0100ecb84041a6c06af930758019bc008543507b23f56c1a4c853a04032e14c106dea9ee1528106cb5d3214e811840c96538055bfb27f5ac1140068c41bfb0698c1aa5066e4ce92b4ba562419f50ed9538058f000728dfc50ec03f5954106ab13ec7fd6b07b23f5ac10ec7428043a59a418a101ab81c7c00fd9550450f26599c03b261013f806ec07b96fd5b041cf90ee44032e54c1069e8dbc06ab87c953a061f2d4e81ec9fd5b07b2ff56c10ec9648041a74068803b2e6201063ad9f5aa4de4bf58f41ba7001d41c70065f9a981cb8074981828072d01b2407490ded4d14a032a592010cdecfd98a04186a42006da0197010a62c068d0706f988fc00726a30ed9848041c6c5641ae073e01af2068c81ba84b406f912c01a2c06bb862721e81a00c1b66fd951090419e30c1e80061b018660bf 0x46b07a4ecf6e14c6411e9472fd63109040072c81d6d7b0064b94f078cec08fc1ae8fd64219046a04071e6e17592c16e41e0015fc19615f3075a9eb4192b06794be14e598598c1ae5070bc1c3b071dd3f4ea8eb4182d1ea57b1e006ee46f46f87846fff64c42416e20060096532041db0068b01a2a6b63b10720739419fc0610af06df01a6e0623b34f206fc8d9d7c004794b111c8402a54c812b706cd19072f803654c81501fc1882b01a2f52301ca81c3a47607f073e81cf838706ef81b7006cd8014c8441076b560689418af067ec1d3b0a44b107f07806eac2bc1e97c45b04984e44e8197b066cc1c3310c00ca953043b29d20112800306db01daa062c01cf64c19f8075077160073d01a22062b01d3806ea17b81c780fa1394a8734ecfba8a0402003fb2d4172b7eb7e70a40a946b061e5fb41c21065f432194a010a865280723ae9a8113b7e200eca84044fbb2bf66c113c001a7d073b4036d95c16f006bb01aaa7c506d8819267e007d061c9ee1da1f981bfa3e506e901976a7b865a04183900cb86505ee29ed952813ee06db41bfd7ef3f013e001ae8067d85067b819ea0ecb53805c60032e144106fea92e14e810758c06e8075e0187a074981b765a609bf01cd16b0068f818be0790e6075062e00075d4fb1b9cd4eb0c1d01d2e081af306b8c1aa15ab5a1529067cc1d6106ecc1b3d)) (cond (Nat.blt j 20) 0x41aff77d0be1210cb9828043ec18f0071e019ee22857206f8109c18364637e60708818b000fdb95042b81c0032149011ed501c640634b40ff594864106333e4297f3001d3d7e206ff818ac063b01c74067a95b81b4ad53a039c6c141e80728018f81032a1520153b2be62c106e001d3a0e406a2b2a8c865a04182216906e57a4e2001a12f5d953dc2d93d470a30a82c1ce31f20648418b5679071bdbcc32a14a01083c55a02fc1a744e0301b01820001af54f514284906dcc1987c018ff6f30cb832805cf028c02ea59417614b94f10a40b20e136e3654e8121e01db41b7d06cec1b2906be43a41cfd0740c3b01ce90bf0ba52d66b5af43463562b0769019657e5067fd9ed9e41c693e907194bc819af70f940250c4c1071b8f8cf9818663e75b401da5dac1b27073ec1c839c1af70600be060955850c82e10cc2d0032e58c1001d2e767782f0388181b6802a5940106ca02aca9580c853280450e6068062ec18217b153d0670718d0b81bed0b400ca8530419b8061e82d46e45fa9f2196811b5741c6d74a852a040075f82998072fc2d42c03008743604de54d95981d41d1ee00596b4f076e41c69101be75a907590183b775fd94219041bba32566a76e070f01ccedd48bf650c64137567b001db6071981cba4c187400654310402150c4100754310401d50981060d001d90c41070d445fb06b (cond (Nat.blt j 21) 0x16a4077fc1860060e803594c413aa385adf35ee4406ecd8b692e1ca81241ce60136f16a1069d41dfa01bf82dce9c2a5946017c1801a350065211041a22218a050054212041ce754a962a04b981bb406ec01a2a5ac00a7526052910e41caf67b769077d019b50ac362001c620b15e206db96990b1a6c35aa06da03b159818eef654219049c804a1435678434066c80076f018b307b430001b3959ea82b41bfc5d25be06da96889d3fb214e41073ed6acdf109d5f4d80906ddcfb82941dc1e918c02550d01070f01a6800d9545057f5b8c1dc18af072c50b0006cd5ec81b384930075322041df20076326041caa067d11e56801b3e0075324041cad12457733afec953904036994c106dbc1d2b741d37169064f418297e377b00ba86104391cb97d838403f6d501fecb86904032e5581070c55fc8dcf88f85acdb8c1cb3069c48f09c988c1949d432e55201ec8f95b07e5508641005e1e841d23075c50cbfb594e413b3432074901a380ed982805acc1ca134da9addffc0321c901662071b92f90d01b80442b81a7301e81e88485fb01c28063d81c7e578060f01dddd03d41be646910ed849803b2e44106dbc1b2d46962e7b2da810e9060f083ad0d1cd7b01ca21e3475001d6477f06f8c3f9fa41c25063cc1c7b575060e41d0af1dc438048cbc031f30ee1ceb3f5950e4137c5ea072907851cc0 0x43d01cae6326ea071d83b2152012321758ec10cb88b992a41b64001ba91f6074f81da1746fc19b30659c187f060e5fc5fbdcad9b41d21072ad85eb401e7d071e41c77074b41e2467146b2e55f30ec8428041c3806ec04e860a9542804ba0019508c106ed03b6a1e012f70ed62b1b1739071bc1ae7c84d63b040079dc1d275c1d6077f0ed852804192c2e4543961b057dc32e54a0100cb95404b94bd01ba9529631a04037215c10e32e02e1ecfdb5a043b150a01001b7a06dd01d2f5bc00db6530419376fb073c4186f6b30a71af35ad45fd79d7d57c4690697fb2a5a415f21a6074e81db706db97804abfb2d8e410eca728043a97b002e98cc174a953a041a60067c99a21ea54a815290738c2e46f4006dc86fc1822636071d019306f4073a8197c768061a06a1fa01d6a13b07607163a071883070c9ae8fd41abe09ea04b04ac1d6c4b216f072b929007bd3f74ee66f7e53b806d9c48c01bd7bc6fe07381aa9f981d684770673f9075a94985b42d8fa94b81cf20ed972805383f65d0e413f201eec2f819c1c2d068102591cc18c00819834af067181ce4075901c2c0bd4383ad5ee2ba07006de81e645b65b2065a81bfc06ee8a918c0af8bd52071b870ab006e019424ae0667e1070ac2f1ee41e2006184183b0d7b41856d41bfb06dccaf45b5c8d0006dc190194407389f801c2a0bb7b86ae))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1078cc5a01b390076437041c6e06cc08a0d076a8183c1f45655382f70ea874807721886411ef1b91ba0076422041b3106abc6e86ec1c2f1bd0619490758e92e54a814b8a4b862a072e7f56c106a92a3b25a81a7ec96a055d43fa9d2010618fabf2e28101fc41ae1068946d0006ed81d66073a84b81aac07a801d30070078901c7c06cc9bf07881b340ec8538041df2078944e81b2b101c2706ec46ed6cc1a256bf069fc1b273f1ec7fd5b046c01d3c74cb53a05fb4694006c060b8507880183a067f019aa063d96e818a27ee079f81cec071e01b24079981cbc074b3f654c24152a072cc1a75064b46cc1ca71bd1e0534326060ac1df00708c1badfecb75904fb01d387ea42642374b953a041da31e50708ccc8cf9ae40075a41a0c16a3f563606f881d761e00d8889086e83f9bc07b01e67068a01bbc06b897f9cf8ef52b01d223b57bc0ff001d68077d98d41be1075d46fc5a4fd0262121dad7e51fc1ea7072841d371c3079981a2706b852a5cf4b981d2b077119dcff85072d41bbb187ac3e80076a82d81b30074a81b00075981df4060b41ea5074d58cc1bbf075cc6f4fc859d1f57dd7fc6769141e64068941abf4a773b2e4074a41d4025d90c16740076436041cb1dc854390418a20f543e001d62075bc6e57ec3b21ca017645f2071f01e2707a801d30073a81da42fa2be07a901aee670 0x106fca19724ec11a5728631a041926001db33c19790096535041b700710bc076c01dac068b1ed1d218ca81071f4024c84c106cf01b3a06ce21d2a4ec1874c93b041c32070b819205b92c03b21901a7ec86a043b19520165cb93a048801ab0070c01c28a74b92b04193b0610ea654807abf6628100ea864040076c01a7f064f41902bc1ea3079f88841cfd497cc19b31fb071941bf1076f4186f22756b5419e7064b772194e4156b075c96bc1d7806bbaa3b2da81568064c4006fc81da2061d01dad079885dc1e600ac07ad41d26072e0e16a06dc01b6806db81ae879ce01ebc078bc7f81d6c5ee065b05072f8d32a24406d91f0c1c6206fb87c01dba061b0187822430b068c81bbc069801d3287c963a054dd5d001ec1f578182a1e2001bf2075fc1cb5078f41b6b7350748c59c1ae507ae41d69281eb22c2a47ed7ac196900a9646041cba32614df41c62077881e3e00da657041b65071d47f11803078c0186700ba751041be8747c51881826008f81da60a51f7696c41b55847f41825068ac1bb51f023d001bea0a41f6078e01b66078e85bc1b60075c81d6e07b801eb81a0070f01864081826115b41b3c1f9001a391eea4b963a041c380018231ba56a001be6075d81da1061a01cfa13e06af01eb0075802801e34072b01b6272c1f207aa401d90c0172d0ec8648041ea900754300419a1) (cond (Nat.blt j 25) 0x1365001d7a0e112c7b47c1b7607190f1bb56e264077c03c95bc1a22089e0196c072816f00a8cb95a04e3a9070f83a418a20ec85280402e1078a42f58d086f60f02a0072892d48a95801f6c37d0ef3e21c1d7607bf01afe7c1c6008007ad01eb632f9743109041e3212642b0610bb517641b700e7248f822722f32819ee06e99595ff01dea001ca9071e59066f419b900a7424041dbe061e019c1c36065b0bb219324ec17d5881801de5061002dc1a201ae565067a8bbd6c89b81c76001eb00b6121076066bc1981af15b2009763704197200974310419b107107b981af53418c1b69309ad98cca01c750e000ec874041b6e23674cb93a041b7d7f37f1077841dbd06cf47070c41873842931b043b218a0106e1e12fc0ca84280419b0071d0e9dca21e994a81542931b041d66067e81d2000190c42013419e2067e81d908201073f56001df5066601b3e0087433041ae9066bd80a80f3072a41c77071bc1c67070d41b37065ec19ab078841dff062cc029d09810ea7428053c49a76e1d0e41076a803aa1d01dc87439043b2e1e01742b819a10fea65804b067c0025951410543108041b3a07088d064c8ac84755073b029d90a0106cac19b5076ac1d2b1e9bb212811400ec8658046b00321914106c97721086410769a96e10a8100183606ac87075801cea0729001508041425310a04b06ef01bf8 (cond (Nat.blt j 26) 0x174b784d41fb9075ed307ebc1e3f076a45bc1a6d069bc1b81a650698d5f4f90a2bb073cc1ce30ecb658041a6076252500cb961043a950a01220066b01c3c53327d7f65cfad80ea8728043faa1e01063bbabf2d6810ea7208041a36a7b542a04007e981a641f5078a8ccdd3e57f012506d80b7909c18be071e802fe241fa5078d41d7f0fa671165079b81fab06ac41ab537d17306ee569d7a95cdccc3b6152011266fa072f84b0036a15c1072ddbd41eb92afecbf65b0402a1510132e075dc1b253fb06fcc33e512485cb63a041bee200075ec1f2607dfc1e2f077a41bfb5aa84cb53a041c681233e600bd81eea078f83c99a44f5d46257523f72b301e01cb7125079a4ad4a078c41e2d0789c1fa306aa41aab11f941b8183506fc41bbd0a300b9635061b2e4e812a7073c41caf06f5eb065fd5bc39418eb0e200bcc1e3b064883bd998488ac84e81f2c2ac3b50e00fc7246f4069c819b8722073d06941c24077f97a7b2ff5ac126a4aadc85219057a01cee27ca4b852a0419a74fe0e006db69fb25681a8ec95a0438cee439019a900bb41e3551c883a4dec7f43b2a1e0163f0fb2ab072b402a595014bf56a1322c1ba276215ee81b7c1c1be600653210425743a33a706bd4bf97849f41ca5003944c0da01ba45726e20f206bd0ed0bf77214c64127b0700728d4bc19e700a817a9ba001d50881 0x41a78ecfba6a040065d802ea19c10a3069d7b2bf5ac1370001dc1ff307a8c6cc1bc1ffd076fd506adc19ed0e90f8078841dff0708c1c670679419e10ec8708045cc2d41938062d81d3c06991f801d2c07af819ba06788b062a018a4062e81c3206fe819fa0c1e080fc0ec642804007fc01ea0062881bf6077a85946c01eb72fc06eb09e41d34074b01d240e4a75b92b05d0eca758043ad5074e94a76c94b043f41df50fe069b43a990a0101932e4e8176cb94a041df1006a019b6169062b01a3a7b6074882ac3b44f41fb8079b03b1d4a010799c1be775ca94a041da826f074103e43c02b03c43b194a01063ed6066c41cf92f175cb94a043c41b78072e1194007f8c1e7306fcc4e09a4021948813a30668819ea0ea852804bb41de7073d43d41b79068fd18a9ed90a81072e01e3a0e3001f2c06307efc1e6f13417f4a452c76d441ded066b5ebc58018a30cbacdb01a6700b9645041b7206f996f418700798803367ad17d066ac4f818a13fb07ef41e6d06fb41fe107da003650cc1073d81ea8066b019ae0b7076d84c41d20073c02c019a82c3b03fa9d601a7ec84a042dc8078f93bd6f81e341b650c424106dc7fb50c6414e5077829dbb52c106cf429d8ca01010d96d01caddc86439042dccf019bc001baf061f41e350689c2c40073b03aa196010a3065c43a9d4a01061d8073d1243b6238))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41b418a63e01a40ae0af065a3abf2da8107ac41ab5078001d3c066f81901dfe0ba0a0d81ee662e07ea9bc01fac2e1078c86ac7d8ce898c8d402e59441fecb65904b070f0026108411b8181c61070fc1c6316c00b964604ce13a01e2406a80aec1be6061a01e6c0e04b3fd53109076d4c4241a8cb64a04cc41e250b2002c8282e07af85070d8282841c07fa0607ab81e361a31ee46306ad81be6009643305cc52b81a7f1ae0748432a50a0187a942a0419612b40f10b90783ec3b3001d30066c98077c82b8282a07ae98881f7e6e42295e632e07e80ad41fe40076426041ea9078c41e2507ec07a481aa1c6070e4186106ac41be14aa073f43b8193f0ef0cb8628041d4ec0fa43bc3075891d41a3a063a81ca407280ca8f64cb53a04045ef8beff5508641001d2a066b07902a01e200c432807de8abc1fab0a0901eb417932a4ba32f3ed2ad079c81a720b2073c01df0252b01ca0329077e86a41c7c0a73260019ab1e30a7077fe1f2e52811a30ec873804282107ac41e390054211041de85f807dd1ae87fc1bf832407ee81e2807e9c5d432e4ca0100b9535055009532004186b322071d44070b4c8d2ccca0a981e6b0ab073a6a32e52814a4077c8686132e4e810019a25f207dc0bbd6d832e19201077841f41ff907aa41f6d6b307ecc1e21077d50b893a106a84ee84074cd19a1e990a81720 (cond (Nat.blt j 29) 0x1069d81b3e2341ce987d41924061a0193407c901ce6183f1da9532d8e810d1ad3908941b25ecfba5a040581b3b064841f2106e9deffb3f596814bd2224be001d795019fd22f08e841863069c418b7068ac183f079f41b39063f41ef306e947909f47e49e92f1ef40067d8dc93068a8183e079f1fc01b24081b2e7f60f62793def01e6a4bb0019f506795fb41fa54819fb7f756637106cdc18fb07bc41ba3065bc1e35061841e69383d4cf9fd41c6b5f307bed4181e395fc6ab073a57f43b25d20107ad019ac074e802d944c16b7fecb519057f25f2d4e81001fb706780d067d81b32063d81eec7f007198192207b901a6a062b8025d8cc1006532704900b653305cbd09d8c681fecb539043b25ca015f297cb54a040067a019b8539141b2a063b81ee40698818a6067b87cc9c018fa5e607af01eee099cd7d5af5c897c0ac81aba72a5ae001d6b066dc4067b41b29063b41ee31f226f5e507bb4cd01b7506584e841e2b062cd7b99f41cb75ef1fb07a9c197f6ab32401f9832d8ca0106fac1d336ff00ed41efd1b17280e0078e02374075c81f2a1e4074f9fa93c8da1d801a3606b901ff6079900075842fc283b07bac1e351b006907fd41e236330798c1fb107ebcb99bd76d50864114d9819e6075d81d6e074f03b2d520106ae5fd56c1ab019b900cb951054071a01abe06dc81a681a3339 0x107dac1bc1be01ff38ed81dac068a81b74064e01f783e226a14ef01824068e18f81ea06e8074d001d4c801732066b5c941aab063bd3c5c982a1082011d09cc4281001db2068b07eca3b2076a01a26076e81acfa0b941a62061d81eb407aa81a3406aa01b70063b81936061e81ea007cd801950dc16737fb2b0d654319051f0dd54943b260a01d6531090436f5065801ab26b9829531a041ef5001dac065068f0187007ab87d443ac077901b32068b8187406da8193007cc01db406a8818e8079e99b9fd91e03d418ea4bf3e22bf2ab371076881a2006ce01b3400ea954044afaa7f5ac10f500fd81a2507cf88f41881bb306d9c192b07c8419a5135068e4186d07aac1a2b069fc7c9da4e858e55d85281db722507da463b506cbc212578287d079e41f2d061c5394aa15b5fddfbc7f98d4193d079cc1ceb4ba001a243f507cf47c5da092243b4076d95d41841a38069f81b6606ec88f023ae1fd064b03064f0193807cb01cea2f04e4060b88841e72225001801a37061ac1ea93c182306cec0076981a227c1a36061a81ea823a06ec01b64064a01efe066884c98d8032e1481181db300ba857041b2a571069e818e206898ac81928061b01f28069b01b384e0060807f47e41938064d01cea07292132d8e81079b43dc1a5fa44951bc29032950a0100ca654040067f0de19068c0186407a881a22)) (cond (Nat.blt j 31) 0x4c98b478241b2ca7cb86a0429d042017b4db86519041de9fed3109052c1d218c681c86ed3b0406193fb064e5ce01ee707af69f2e128100ca846051bf2bb6628101188283b073cc1a296a83af076e41b297e5766071e41eb5075adcd1df41f2f3ac735002835069b81a704614d4009854504286e0a1a8032610815bf008542204021d0881078f109c1a240074213041a634602828354bb3a907fa5f8ddb9efcfb03fa61201cbe984a05c841c2b06c8c1c390729c1db172afe9651905cf42e1952017a006fe72e3a5ac1ca8e96b041c6d67b0feca48041ea800cba40041d3d72676f07c84df9c9c04330a0f4286100a8740041e33060dc182f3e2061ec1beb079f419bb5f0004068f83fb26201002076c00077841f76068f41a3b27522a07a3f706fac1b7f06adc1a63066dc1963063ec1f3964f84bd01e2b076dc1fa3068d4fb503e7731060bc83aa2e5065bc700b98420490ecb8480403b25941068b89dc1f3c067c9cbcddffb19464166687c653a041e7c428074a0007dc089133bb076c41f7d3e726f28f84182907406de4193d07ccc22bf068f4663507cf40076e81f6f068d088d23ba076c01a2e259881ea407df0f989b8f8018281f44e9078901ccfc0bb41b78064f01f3206ac018f4068f01fbe37fea8fd6b043b2612011fa6ea074d9bec4dc1ca20c1f3a07cda1254ca811f406aec0 (cond (Nat.blt j 32) 0x10a55b4071f81d41a41aec00a8421051e48c0df4032a110100ca8740402615041075f01f3807ad8025951c107cbc1cf9075dc1c2b65cb84a048f402190801381f730fec658041e3800a862504b06f00ca864041912f85ebfd98a052f03fae9e01a64b93b041b2107d9c0c7eb86a071bae12810c76428041f3906f9c00a54b30a29c29828260610735a2071b018d1a01c705ff73262053200b8645041d40219088100b854504019084c10759b6e188641064941f63738567065fe9f2e1681076a12e00218c80106a0ca83280432a19601072bc1b39428310a050a18c6810789c04a707a074c8a07a981ffa0670098423041d35575070fd6d5620286e0719c02e55141077e018fe009542204025950c107de0015084c107aac1c7fdb85219053c52f81d384ac1f47d0a14428133e07194007147f078c41fe70727d5b81c382c1d2a00a842304b43d222468079f41ff130ebaed98a0428764327018580096537041da507bbc1cb31c1b39181f7107ce41f375ee0a4e36e194e412350749104a664cd0032a1981074d53981ee906da41be5c7eba6a041f2e0fec75804b001a41e2907efc1a91dc1e76428531a041b33595941c2f00eda95043b6a12014331f843e07f9f6e1086410a49c6fc0364c441d984219050981de80c751080429d4420175cb84a04286f07c8c1bb907ccc1ebd0054101041d28 0x59b01cbc0a3f0193407b8028720ad06e06f076d8197607ed01c41c818f80763b806eb81dba067c01e16e01dfa079f81d01dc1d41d24003c13f82f89a81d21181cff5ed072dc2b92cc1e5707da510098641041db60a4bc63ed1ce0a10feba480418c300ba847046b8b003b53e82ea10a506c1073e89941cfc30a481f64076c80299088100ba645041ee60086427057941caf0a60a3f43882d028ef0a4dc1f6507e9401d90901268076c019ea07ff210a442c13ad077f41e3d06ec41f67653a91b058a14c6810028e50e463e63d070f1307e9950a46c1e8007ad41eb1864a93b04196207df800e14ee0ae5bd0729c1f870a3d42e82b01cab794b81da3076941ef10659460738c3075fc8a53c81b41af50648c1eed075d612994a81002fd3b1c076841eef0ac5bb072941f050a3cc2e02a94b01da3101ce107cdc28e5072a57ec2c1acd8a41ead68d073a41e63314f0e941cad06ea41cb10770748c1f3f633077d41fbda8b953a04ca144281060002a57e01cac5b807298ce01ab063b282b41b245bd07aa800ba4e80bb0a3842a16dc1ca107847d075cc1ac1ee70a0ec1d960620a684297e072dc1cbf072b5cb81d79102993cc3fb296010a3072ba972e128107d9dcb41f77066d419b9070ac1c31077bddc01eef07ce41ec1cfd07d26e060b81e6506dd41aa9002dd3942e01d7006807b902838073)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x7fb5842410168d68405a213a005d15ec006ebd6e401725aa005c43fb21e01005bc3fb29a01005b42d0016c165005ad588006e99bdc01690fec74804006dcc32a5d201005943fb19201001b6f0ca97380401610feca2804006ded080006da832a5ca01001b687a00028b0526001efa428001ef952f001ef800ba95304007bccc9000a3dc19000a4d5ab4006cfda8400a4d56b8006db402e60d81001b3b67100287800632150400a1d90f8053812a0a2f428b9077cd7dc29260a4dc1ceb0a5dc1fe749abc1b3f0a2acb801d6b4300a6999c0a009643504507ed17ef6e10c64151663e0609e932dce81068901e2277b060e01865db87319044d40533123077b81b3a23a76e065caa3259281064a7fb550a41c96ed5b056bc19ab001d620a5f599c1ce20a5b81fbe0a2881e2a06ee01d3a22156c1ae35952817ad0a49c1d6507e841e370c1fab732a8b964a041d6c014b03f9cb58fffb54c6410619c00a6de595086417f5a8b965a05ee17cc00e70805260f90a1b828bb07ae03e17d42d81ce3072fd2ec2c89202923673064ede941ee73350a1e53942d019292aa07576c00cb874053bc1d41db6728076f0197c1838c3c54c028aa0648038428a67af07e99db01de07ae067d01d62b74d63b0578ffb58c64107a8b23b596812aa0a43108051d0fe400a2d43c94803817bc1cb90b04b50c036194c1 0x1e96fd5b0401240085421041c3037762d0ca8728053981d250699c3f01b6b0688428a30772ab07aeda9f23ad9281a8b654a041aa1eb6fd5b058fc2980076dc2a63452bc3f87882b029820ed37722407aec3c80076d82a620a2c81c2a0a5d8407e885062b038c1c3c0a0b029fe1b8072d36e190e411a82666310a38c192507ae7654c4241141af40a2880076cc2a3f0a2bc3a850ee0029a4076c82a3e0a2b83e5dd84941eaa070982972072a01f7e062a028280f2061f81967072c029f8072b098c19600648820698018f90c1b81d2e558f000a1fcdd0dd828ff0618cea00181a3e5c1b000f600a84240428f60a5b9dc828787fc6bf0a6801dae0a8e828aa0e5062e80358c4c107900ed53504306ba0287a061ba9f259281067d52677069cc00f176e5ec06b901bfe0a5a82864060f418fa067e81bbe063ec1df41fd062f001e95ba0079c18e9007996a401e6a8fec6a0401e30648c01e20648405efed6fd5b0405eded9f65b0401bd0649c01bccb8ed5b0401ba063c401b70b8006e32e7b4ec1006db2e3b4ec1006cb257b4ec1006c3253b4ec1016f81bb7016f41bee016f01bfb016effb595241016e41c3c016e118805b7fed64390405b5fed54390405b30748805b20a2016c41d6a016c13f405af0ad016b829005ad27d016b3fb648641016abfb588641016a15b805a70799005a607aec05a5) (cond (Nat.blt j 36) 0x419f50a5bc1d7366966fca6ed3b0400a0ac28019f50ed5b5c8eb96a05cf4906891b9801620602d498ed83a01dfb0aa9c28f7071bc1d6506a9c1a61068d58a5bdc28e30086433042d950b4c6c12e96e50669c3a403219101ba8ed5b05f7766d5c81f41efb075cc1ea3075ac32d90a01666caeb96a041866eb9fd5b043832bfada81b64ed3b0401380a6e41c6318289b078bc423e08f0e00620a2fc1d61065841c257b107ed401370c8f41df00a9f028ec0a6e050a1681d6e0a9c41ef41270a70b86428059ad006d071d43902f8495e001dee0a9e828ea0a6d8307f601d6c0a8d8197c069e84a402a1910176c0a9075a41c1a8800a6d01ef4077b02a780a3a020a2d8d8049c4c81d68003e01c3d0a6cc4c828a5074d418fd7a92380a28c30ba1c28396fa06acdadd2b41a3d1f60b306c542960b041aa6004c029b1074cde9c28a12360a28c18fb0f60a6a429bb0c2f826b507f063f418b51ff066072fc19c3adb0ff0029b00a6a01a3a061d920026b3068e418751f200283c06a918b81f00077942d0329d5201068b9ac01e8197914012a0fe7a10a1ec8c028ad070dc29a3074341e2108193306fdde8c1fa7004a4287cd984319045bceac2a29066a41de10a9b428bd07afc1d31069d41a6b69cd81f4ac41e019ed668ca8ed6b059f419750630749028ee3448818ff7a40a291bd72ba59281 (cond (Nat.blt j 37) 0x1003d83b81c6c062ec4f400a49c1e61069e43ca9ed6b043d03b01c6a062e44ec0069dc1d3b077f45f170a694292513813312f729531a04fa81937062dc1d7a0874208041fb12a62fc32b429310a0432a4ca0107a84058283e0a1881e300aaf0292c073801f3406ac82a78066f8321aec1b7286a954a041d35001f324a9078b82aba0a4a82aaf0e50ed6548044e3695086410a1f87e01efc0abc0c703e45cc1c54dc2a6b0a9e99d0d3ec48283a072f01aae07ae01b387a142107aa03b01eb0874a53b05efdbab29bb56c1068819e81d7e00f0a0dc1cb906aac2a71066dc7d41ef90abb41f2d241e290aad429250aaa83801b350769428b70aba85c03143fc03210901067e0d0a5b9b9dda44c41d2e068c09f1bc8bb15007cc1ef70abac1f2b1d70f416e06c5320a9982a750789c2ab30a48c2aa80be66f20bbc1d6d06ccc2aa63428350a5ec38c1f01ab70f30a2de50b4c6c106fd01bf22f00a2e02976075e84001e250aac4292113c07fc47c41ef50aba41f291550f216c06a5300a9902a730aa982f19b462c28331323b5528106ad03d028b4067e81d783216740a5d1ca99068166d06fbc60ef001e220aab828fe13907fb880a0c01cb206a902a6a066c07b81ef20ab981f2600764200510ee16806652c0a9802a6f0aa882e19a4329d0a01075f082f00ec104a419677610a2c1afc021d0981 0x16ec84a953a0401b823d0b607d842b350a10a8d44f95f018350aac02abf0770a1fc188c0aaec2ab9073cc1f6529fec28e1085fc5d828bf072941d7f07aec19ae12f06789cb9ac1ae41ef5079fdae82931101fe700184b073c890a3801d8287e7fa23c07d904842ab81b70b50a057b0aabc2abe0a8d0183413d07d802b34101ca472b062e1d0a4c6c107ac41eb9241ebf6b072c6ae6b806e9428bd079f419e0a7b953a041ef207f90292e006d1e0730a1ec8073bdfdc1bc29bd0a4f460a2f599c1e710fe0aad42ab70b207d5780aab02abb13a72c6c56b506e7f5076e428fd7a6101ef1076a51883299520172a651a042837070d5ad44dc1b800a4a9ff81fe007ab13dc29ac6e31350e2070b807f30a4e402a590810a2e04983f819fb0a6a8297612813306da9ca32bb65e810687ef076cc1c2d0a3ddac4006c0a1d06b42ac1d95c42aa5133232079982af20a5881ae816d07fb01e70076e9ea05732064f01aa806ac1ae5e9c02a550810a3d428e50a2cd00a4d419c28b700a7431045c93c448c29b407cb01967071981b3606ce9221ca94c6810a3ec18fd0a484a12c2c1c25001d38079b01fe806ca8029950010a4c428b307ca4b00a954405accb241afe06aa828f80a2b802a5088116d4ec429631a041961071803f4c00a5320041b2f429610a0428fa42a531a044914c6582c106ff10a8c4281))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x41d220a3e818e474025884c1071d41f711b607af41f3f067a829ef17872606ad5a9dd32a4a8177606ee06901ff8c7eb96a042e000a4802a2e0adf82a2c0aed42a72073f01ea22b5069c82a1042010a9f41e6f077e54067ee61358ac1984d51b041fe30a7eded829e917216b0a3d43a1bbc1a3c6f0737077ac29bb0a59c283307ff41ff3a7b853a0590b312acafeb8a04193806abc00a3e84d42aec0a8882b6c1791731710abe01bf806ea81e6416b0a7e03e44ac807da1cb84b049c19e307fe829640c1a39077a2196e4ec10fd2a5002a200ada81ba806fd85a43dc4a693258e8107fa41cf30a8941d7b070f51ec29f9068e81f750fc1c60028f61310aba029fe0ada02a20079d82b6c0a8886bc2afd1ae00a96400428ed0a3bc1e610a7cc617416c0abcc1bf306e942a671660a8fc3d04b449803259001a4c962a045e41f6173a120066f01ff30a4f7197b4ec1a4c652a041f6f0a7cc1e6b079a43d4192e001cfc0a3c06a028e8078f029ee07cd802a5898112a0ed9748045c82af50ab8856e92a30c1cae067d41b78084b83dc293807f9000ab844a0a882072b41a3f0a3b42e1afc1a2c6e0076ec30a694013407b882dc1a2b002abd07be4293507fac68c28e31a406dbc81350f86fc732002abc0ad901ce806fc828e00a7b01bac07da01fb01f584a732a041daf06db429a10a4cc4cc1fe9 (cond (Nat.blt j 40) 0x117e17c072ec1c2306ccc29a7068b02863073ac5a81bf9001ab0201d3a7f70a4d8e1f507ae01dfe06ce82a60fd654290595354ac10638428641ac068a59981a2aca7ed5b0458fae7f5ac1774065dc1801ab6003241cc2a610aeac2b37070c41c2da4cb93a046986904fc1b62065d44f05801fa85200071ee0710a9942bb50a8fc1ee1071941ebd06ff41ba9071b41e7f17c13b0add0282907fd41ff300d9323041b62061e92ea1d2e4ec100c9635052ec69428ec0a3a86b81dba2e52a22e91b31ada4c862a069f25968127c066901d20001ac2a3b0ae9c2a3f0aebc2b250ac8c5b01ebf0a7b4292f702b3439848d0a0ed2d028230d2d41eb70719dea01ff14b70a3a41db707794ab09b97841c01cf9077dc1f6f2b074ca82a046c80077dc2b230ac845a9a0acc82a390ae94c5900a4b42a3b0a8fc2b3c72a766074b42925246c460c8740805cd81cf407da81c360a8c01fac239077d02aae0a4a0ab5e841c2e069e85fc1ba2b65ed3b06196a4ec1c8feb6a05da400a0d01d280a4821294ca8106c9c1aa900ba535041dee07ef88cc1c3207e982a2a001d250a3f42a350ae942a3300c8742041be406a981fbc077b01c302310a8a01fa401f0abe42af716007acd00aca02a2f0adec025d0dc12c50a4881d300a8c02b7e0a8c82ba207ab82b3a0a6a829bc0a5b878c282407df81bee0adc9bfc2a22 0x122f0ade07e01cf70a5bc296d17e075d41a7e074dc6fc1b6b070cc1cf50a6fc00600660b00aa882bf03ddc41d7406e88296c07ca81ebe077d86c02b770a9c81c3a20e241b841e40a1901bf20a5c81b74a54d62b041c31fb696811f60018dd31db81b7f07aec1c7f0a9d42b42a7f075c429690add02bed07c9cb3670788e12a54a810095213041fad1e80a9ec1ef100a9647041df0849632a048b019c507f941c330c75328042abc066ac1b780a9f01ae60e37e206d1f0c7eb95a071fb596814d000025950810b40a5981be67671b30bf002871073d41b350a2012602abe0aae81d640aac818210a58020a5a01a26066f81eb407bf01eb0077a02a66073a01c74070b02a6a073b830bd1a806d901b3c2fd073981a350a6c0286c073d05cc1c220110758c18200a4fc1ef11418ae0aae42ab10aaf41d350c7e41efb07abc1de70739c1c73070ac2a69073b42202f06901b3b073941a340a6bc286b073cc5c81c210100a00a9b82a721e51bf0ad901c64071801c3e46e1b71b61b417416d0668c79c1b600a1b81a3333a145f01fbc1803c2b7207f0a9c41ee700a864004293e07bb81d600a874080418aa074c41fa97fc0a4ec2ab50aab530a9ad1c01d42a311441e21bc07184b1b41fd0a0845d45dc1c77066802a6506cf41e210a1ac18f2068c05e69f2e5681a4c952a041fb70032f5002ae31a6)) (cond (Nat.blt j 42) 0x1070982a64586fc780990677106cc81bb807bb16f01cf4079a01ba40aac8ecc323122f07fe02b2a268076d002a1c9810ac853a02aa95263b5062d8ed0006075e077c01c240a9889a141bd101bb607ba96e81ba23b1073c82ab0077884a84ac98e1f2a5281729431a041ea40099511ba23f078cc2270069a41cf10aa8d8d8065b701dec070802a3e078c81c7a060ad022c2a83ad07be81cbe064d5fec1c78062c4700ec85504d07b84ee81f651af227c54ed3b044073c01d34079802aa800ca954069f150a811232270144d70779c1bfb0a8e4907af41e2d071d418262c89ca8cea01ef5072e419307f6071cc18ac3aa654d63b046a88885076a9953b4ec123d1b2237061a05ed1fdfe01a604e00abfea3f996810a9f01ebe064c4ea16baa5798ec10123b10abe829e00a5807fc1877ca5ed3b058aa0a94c6810a9d803c306bf41e25076fc1bf30a8c41c6d7fe06e8f23ae96811fe00a341e23076f41bf10a8bc1c6b7fc061801eeb072bc2aa50a9fc1f371e01f106dbc1b73071e569c293b5ad0c1eb107acc2b3c0a7841ba1061cc02a548011fc5af06d907ac186f00828b071941a6e1be06dd429bb23d00a542204186f0a7882a7a06ba1ca90c6811e806ffc00c29e20020afe40109b401029e50040a78000c2aab0020b08000b10aa942aa30afd42bf1067081c696b7064bc19a4068cc1f2b (cond (Nat.blt j 43) 0x11c307507307980e954d402610cc107b8c1ebf0a69c1c3b0020adc8007458422a2a30af841be906fe429a5082a79070ec2bf822922e3a20a9c4cec1e2b0150760710c2be006fe029a406ef018a906fa002150cc1072cc1ebf22a5303a0001d01c498c2069ad106ef089c006e260279262078d41e312630c2ae1065f01ce5a7c842a041d30239340401b41c01b01b89801e2f06ad01cab271073b41c350afc090ad8c2a41e371eb23e0ace42b31078d41a23277078cc9841f23265075e4a14353c2c293d23d315a0d3780ab9c28650a89dba8dcf6e195241001b0e06b06e23e078b41ab2072cc2b610a7078d47a498c1f210a9b4bdc1c3323c0acdc2b2f07feca9c1ff70a9ac1d2da76b94b042ae60a8902862001a81a41ac1b0c23c078ac1ab0072c41c310a1c42c650acfc2941e331e726107bfc2a6b2f50afb08e82b350acb49e819ae0649c44a907fe4a942a67074ac1dff069942a18ca01065b76e18c641001a01a419c90660652390acf02881e301e42770649019ab26a073981c2e0afa403650dc12360acc42b29078b419fb075c40364c4c1078981aab072889b81e2a2380a1b01efa23c533728431a042933233c84ed3b054f697210a81078fc2abb7e1068e06c400600c1901848d81e7e00a9656056f48c82b350a9941a3a07bec1eed06a9c1e078000627c181e0ad989a89a41df2631 0x401030773ed53b4ec10040f8064f801445b2bfad681004699dc0103d11cc010190613000307c26f00306e07ddc019c0693360064cb0e2005493c8eb95a0401162b80050ea0648c0143777007641a3a0060650740050647280040aab80141bd1ba8ed6b04010f07cb40116062f800d93a50020bb57b001a01b07702fcfab2a3b56c107db818f10032ad005641f660083c032a1c01007589c80282e18c8028d3994b4c6c10090a78c025e0617fc00a0b000d6543040202b8e4220070ad35abc0201b94c801c1b419ef00606c070bc0182bfa0060ac8c01d50060a607d8c0142941f600050a7069f801029801d509010020aa98031007d0b0b41e690719ceb82c22366281d610abec4077dc1e3f07fd47a5ab81d3b528431a052f8282e528310a042a7b0aae41e3507584d94007e7c1f07074f82af80719028a40b1e018ee0a6e829ae0aefc1c62070881e6007b981cae0a09028740a8c01d380739002590c41073941b350e8652804ac02aee0a9e01848fff50c424107087a1bf52c10fe8728040))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v1693]
      cases h 0 1 2 <;> cases h 6 9 13 <;> decide
    · revert c6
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
