import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,true)],[(18,false)],[(2475,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013f00fed9504007300fcb95040140372a541001c8036ea441001c01b4032ea44100c00edb860402803b6e10100800edb820400b900ea9840400b700da980040000009f0403b6dd0101e00cb97704070032e5d4101d00ba9770406c02ea5cc1002f403661cc1002ec03661c41002e403261d41002dc02a61c41002c003b7194100e1c032e9841002d0036e5941002c8036e58c1002c0600cb9650400cd0024800ac000008f04032e58c1002a4000037c100ba9670401c02ea188101100d98610403c0326184100d0a000b9861040340365d84100b00c97610400a900a87650400a700a87630400a500a87610400a307100987650400a106f00987630406802a6158101800a9854040069009875704006700987550400650098753040063009874704006100987450407c0261d0c10018002e590c1001b4021d90c101100765460403c01d950810000000fc100a9832040480261cdc101000987350404402e58d410040076536040000002f0401d94c8100000017c100edc25040100261c9c100000007c10098723040000006f0402e589410018001cc850101e00732120407001cc840101a006321204060018c84010160043212040000000f04021d80c100e00c2105040300308404100a00b21050402002c840c10060072103040100188414100000033c1005210304000000bf0400002bc1 0x7b7084241009cc6af2e484241009c48c261c84241009bff9884241009b7f1884241009afb1884241009a45f32d8842410099c8a6e588424100996614842410098fd94842410098719484241008fff1084241008f7d9084241008ef19084241008e715084241008dd95084241004b83b6ea201003c4372ea201004a83b6e6201004a03b6e9e01003ac372e9e01004903b6e1e01004883b6e960100394372e9601003f83b6e1601003f03b6dd601003e83b6e9201002f4372e9201003d83b6e12010069c3aa61201002dc372dd201003c03b6d5201006842a615201003b03b6e0e01002bc372e0e01005ec3aa60e01003983b6dce01005dc2a614e01005d42a610e01005f81d950e010028c372e8a01002f03b6e0a01001fc372dca01002e03b6d0a01005d01d950a010059c2a610601005c01d9506010058c2a60c601005b01d94c601004fc2a608601005a01d948601006c82a4c8601006c02e0c8601006b82a0c8601006b029cc8601006a825cc8601006a021cc860100698318c860100690258c8601006881d8c8601006802d4c8601005f8294c8601005f0254c8601005e8214c8601005e01d4c8601005d82d0c8601005d0290c8601005c8210c8601005c01d0c8601005b8190c8601005b0150c8601003f81d94c201003fc59c03fb714101c0fd00edcb504016300feda50406003b6e901) (cond (Nat.blt j 3) 0x4036ecba876904036c33afc987690401c500da96704014ad8010aec0108fc00ca8c008a9000858803623302a9cb98769040329371fedc65904036ffed965904032536dfedc64904036bfed9649040369fed8649040336ba87649040334322c9876490402fb363fedc549040361fed65490402ff275cb965490402f533dfedc63904033bfed9639040328ba876390402f4c9875390402f526bcb965390402eb333fedc4390403202ee98764390402ec98754390402e532dfedc62904032bfed96290402e923ffcb96290402f6ba876290402f42e2c9876290402bb323fedc5290402e1237cb965290402b72fffedc4290402fdfed64290402bb231cb964290402b12f9fedc3290402f7fed93290401affec73290402b0c9873290402f1fed63290401a9fec63290402ad223cb963290402a898753290401facb653290401f8cb6432904027d2e5fedc6190402e3fed96190402e1fed641904027f1f5cb963190401f3cb953190402732bbfedc2190402b9feda90904026f2b7fedc6090402b5fed96090402b3fed86090402a0ca8760904027e26cc9876090402652adfedc50904026b1e1cb965090402612a9fedc4090402a7fed64090402651bbcb9640904023b2a3fedc3090402611b7cb9630904023727ffedc20904023d1b3cb9620904023327bfedc109040277279fed210904027522f (cond (Nat.blt j 4) 0x1987c21b0404703e6b96c21b04047d876c21b0403bdb65c21b0403bbb64c21b0403b9b63c21b0404a7a8b321a040461873961b04043f875921b04043d874921b04043b879631a040439879621a040437879521a040435879421a040477433879321a040429437651a040473547321a040471537321a04046f437321a04046aa21c60b040468921c60b040466721c60b040464521c60b040462421c60b040460621c50b040420376b96c40b04043c621c40b04042b876c20b04036bb65c20b040369b64c20b040367b63c20b040432621c20b040430a21b60b04042e721b60b04042c421b60b0403fb876a90b04042821a850a0403e5872960b040424821960b040422721960b040420521960b0403fe421960b0403bb874920b0403fa219750a0403f8219740a0403b5879620a0403f4218750a0403f2218740a0403f0218540a0403ee521760b0403ec421760b0403a1317650a04037f3e8217650a0403e6217640a0403e4217540a0403e2421650b0403e0521640b0403be421620b04008a9002f23753bdfedc9690400653bbfeda9690402ec3713b9fedc8690402eb36f3b7fedc7690403b5feda7690403223b3fed976904032026bfec97690402fefeb97690402fc2e3fcb97690402fafea97690402f84ff6a5da4100bd8b832ea5da4100dd0e97fb61da4100dcbf6e1da4100dc36ea1da41 0x1b65dc3b040271b64dc3b04022e26ea9dc73a04022ca8dc73a04022a98dc73a04022885dc73a040226a4dc73a04022484dc73a040265b9dc63a040261b6dc53a040261b9dc43a0404ebba9c63b0404e6b97c63b04056b987c63b04056c4e2b96c43b040238a5b983a040236a4b983a04053054a983a040561875963b04053f874963b04056f53d876943b04053b875943b040539879653a040537879643a040535879543a04052b547653a040534221b96dc2b040561876dc2b0401fdb95dc2b0401f9b65dc2b0401f9b94dc2b0401f5b64dc2b0401f3b63dc2b0401aa75dc92a0401a8a4dc92a0401a674dc92a0401a454dc92a0401a81ebb9dc72a0401a6a8dc72a0401a498dc72a0401a2a5dc72a0401a095dc72a04017e85dc72a04017ca4dc72a04017a84dc72a04017854dc72a04017693dc72a04017483dc72a040461ba9c62b04043cb97c62b0403eea97c62b0404bf987c62b040436b95c62b0403e8a95c62b040432b94c62b0404ba430b96c52b040429b63c52b0404b3987c42b0404b442ab96c42b040428b95c42b040426b93c42b0403ffb63c42b0404ac422b96c32b0403fbb65c32b0403feb93c32b040174a5b982a0404a1875962b04047f874962b04047d873962b04047b879652a040479879642a040477879542a04046d437652a040161b64d21b040471987c61b04046f))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x406e9b87ec6b0406e7a87ec6b04062fba9dc6b0406633a1b97dc6b04066137ca97dc6b0406bfb87dc6b0406bda87dc6b0406bb6a9987dc6b0406a26eaedcf65b0406e8edaf65b0405fccb9f65b0406e4ed8f65b0406e2edfc95a0405b7a8edb5a04067e36bb96dc5b04057887dcb5a0402fd87dca5a0402fcbadc95a0402fab8dc95a0402f8a8dc95a0402f6b7dc95a0402f4a7dc95a0402f287dc95a0402f6badc75a0402f4337b9dc75a0402f2332a9dc75a0402f0a8dc75a0402ee98dc75a04032fb9dc65a0405b9ba9c65b0405b4b97c65b040566a97c65b040637987c65b0405b1a97b65b04062e676edcf64b040321db9f64b040672ed8f64b040670ed7f64b04066eed5f64b04056375edb4a04062a2f7b96dc4b0402f5b95dc4b0402f1b65dc4b040621987d64b0406222efb96d54b0404fc87dcb4a0404fa75dcb4a0402a0a8dc94a04027ea7dc94a04027c87dc94a04027aa5dc94a04027885dc94a04027cbadc74a04027a2bdb9dc74a040278b8dc74a040276a8dc74a04027498dc74a040272a5dc74a04027095dc74a04026e85dc74a0402afb9dc64a0402adb9dc54a040537ba9c64b040532b97c64b0405b7987c64b04052eb95c64b0405b652cb96c54b0402a2a5b984a0405b296b874a0405ad875964b0405ab879654a0405ac279b96dc3b040277b95dc3b040273 0x5d0f18ac102a12d8ec1849753a043b6a1201007532705d4f24ac13f61600a852180406372e0e5d0a813f500c7425042a1086011b50250f70ac14e1fb652810a874380404750eea87b43b043b6a0e010eda858058caa16d0ec1739652a058f89a4fd54dd90a813ea2d94e810ed75380520875218054c5902c175dc62a0421cc4201372739621a04047562d4e122c4a763d2f6743962b052b15914c08e5d2594e81437621a054b078c2150c601084310806a1ed96c1a8b654a05d5258ec1531620b0421d50601087531805505882c10ed754805d7718e81087410805c749631a0402353674fe017d42a1cc601739642a05ce50868153c0138509ccca13194a8184dc52a054c42b006a5ba8710906a1ec86c1a87b61b05da9da1d98032d8541008721404032c414100cb20106a1ed8ac14ee5221f92f100037189014ec00c62030402751f546a0c3fc7bc06f717c2a046f0003190d414ef4e7643c21b058c7082c107431080405fd00dcb34051a0032cc8c100fa1cfbb6bf26c101cf3b7f2628100dfaeb72628101ce3b7f2de81017c9bce6372de8100ddcf86e7729e8100dd6e3729e8100dd2eb725e8100dcae3725e8100dc2a3725e8101b89cabb73f9ac100eb9ca3b6bf1ac100ec9c9bb67f1ac101b93ae7f1ac101b88ebf6e7f1ac100ea1c83b63f1ac1018ffae3f1ac100e95bf3b5ff1ac1) (cond (Nat.blt j 8) 0x617718a811594f18ac14be217ed232685dc64a044e805f31e04ba53b3e22a800371886010065212042dc03194941a8dc65a0407ac4bf0dc8438055a81956c8032584c13fe07b37a854962b041dc1d88e42d42a10c6010fd439521a04dce9ee54e81a7b954a0418550e586c11bc0a8543804042a62f107e0077d7a15306e86e65200682f3006432704182f07f069113ec1a8bc14fd6d450c1990a18b61f710a811f501df92b52c4182d0a8721805b9150ed871804e0dc871805b80ae418d40676bc00a8742042a1d0a010a874180402a1d10100a74360401d0c8416f6854963b0473c6c8b6e95e14112f05c3b61060160036a11c1491532c60b045ce93714e81017d8fd45c4d0002a1d5010a87548042a1506013e501da91e5ac40194c9c16ae2a70dc984804032588c1875c63b04690db9aee54f18ac1a4b953a04cc0587dc52a045957abd94c82411505cc82811803e600c52030612548681417520a042a10420101cdd1a9ceda812e8032590c12ac4e92780dc9858058a87b63b052cc032594c100cb6430403258cc14f456a6761e927f2336b2943c62b069ee50e81323859421a04c2a60095423041d5086010854218048aea16d92c10a87518042a144201517320a050cb182c1f643209061f710e8117e0150f18ac1f654329061f71528112601bfd2c8032d8cc14e116a3b1d28167c (cond (Nat.blt j 9) 0x10ba133064136759621a05e1370ed97580590b0c2c1c64320904036e5c016a67bab74dc3b0404651670b4843962b05eededce921d370ec16a46a2541630b0610b0c2c10ed502bc4ac4a17d0056906a0dc8518042f82fdd25886810f9a5b974a04295086010aa0e543a7c3d99ee14b0c2c101594186a775062fc2d179d0f81c17e61f714e81009762304371c8601531c40b0500691210767a1142d02d42d8031d08410f000c42070505d882811ac01db5b4322b406c12500c640304031500c10a85408041f43d870f9517420a043e945d90281b42c40b05b5bda76b94b05db1e8250ed0ac136c00b875dc4b056dc05b40b1071425653c40b0594b102c11801d94c4176f765557e579c813d0cd90be1ddf1950ca410028428905d4c2810bc002aa1d710ec1875dc3b056b579ea17712c13f50e5654c32b04bc04e01ec2dc2d80061f91842a1c4201007310205cd21f718e81859621a051ad0e5886810fc33841cdf190c424100c632304cf16f58c49b003710dc112462c5b6632c40b04472a1750ec1653c42b05ce400a85318042e4e0ba7390b833200187a48b859d80150c9413f0332438167430200319484100c542404300c642404fbc58c9850bd8891b4066d4ea87dc64a04031951c162b15032469cc4a18701eedc900318c94107487dc62a043b61d60132072d853962b043b614e01 0x5d4e58ac144dcd30ed743806a2e5528123123a331469653c21b06a2d90e811fd26d4633af1fba8b943a05c943e57b0031884c1087421805d3718a810149078dcb49895e041fd2241fe543621b052c4895aa13fcbb5ce594681008f9ca948c9a0ad6a2e5d2812653f097dc63a06a2e4c68100ed97404c65882811f74aa0874318045e50c5482c101790ab50ac7f150dd86c10dc975806a2e5d68100da852041c0abc4a888e5cf086c1a4b973a0418280a43108041d5bf50987d9bec3ac8de17718e8102ea1cca414f3873dc2b042f44f84fdbdc58029951d8c681547310a048c40644950c6582c10f40753108043c214e586c100fb5be039c8ac8a61658c6810d41e537e175176177517620a0403ea7fd9854329052008754604e00f9dfe819190f14ac10ed8438042fea37192810ff1a64ea84dc62a0548c0a7b543a043d6d5370ac12a2003f83fc4d44e80062b969d8ac19c19230f87b90648439539029d886013029c3e43e029029428c191ad8bd4f9528c707a7e80a8753805ef61f71968136d670c653209041d50c601083e03e44bc4d0036c3b80767eb016812f43cc6063f03c51edec8021d4c4110480382a1770ec14736b4076652c30b04057c849621a04372106014b70780ed063d83ad1d4019484c107a23e16e13b44021d054146f3630a90074102042dd086012402a15101)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x17b20a60963108041bd4c7082c153747972c019c47bc1883b6a1e0140037249017b57ad2e12e200c9213041f56a4c53172836d0c790f0ed8748056b12b90f12a03c42806c8ba0a98b9c5ec2c804a50ed0be1e726d1a12594e81653c20b041d803194d41163849631a042d4b8801b10a84308056bd0dd44281651c20b040065b849d580e2a618c317620a04047a0629d2a94f94e83b61ce010fe873804a8802a1cd010bf87ed95a04186d953dc2b0480629818c4d4ede0e590a8109bdd2a82b49c88f0900186a839652a054f9dacce08e98a9da45b82a0c420100c6425060e5886815b1011f94c89e0bf81e078c991289ce5486817ae23b7663336277641a95af16d003ad4e05f5eb50dd48681003b6152012f9061a818aa16a0a415dd91ed2941e032ff1b6268543762b043841879541c804772f7232224481908894061e819d523f58ea41a58649c8da528449db26547d23576032d627431650b05cf5d23b788f16a00064dd8c0280d2f506198025d8cc1062954e14e81c4b0dc63180401d8c4016f726c2ee0fea818043faa12010fea85806a2d8c6816c1953a91e89989948f5afdd8c9908fd507082c1419630a04f82a2e50681018943721d60152f0742e92eb535746982a5d52012ee0eda818048887d088ea2e5ce814c7c6a16d8ec1061a01860391965cf70ac1543dc2b048ad50e58ac1 0x400763108047e903c7e401d0c44122b00874140406f427926322e0a6060c8032480c1060e4298d94ef001d8c4812889c8c4bcc8ba14e486c114a0a5310805d0e486c100a5434046b40731920b04190025d0d410a54318046a400609c182f362361054310804d88043a0dc6438054a401d90c01859643a04294c9cb95885a8c80ad3d907082c1109a058c2a14c201537410a0401611b4654c21b041d50420100413e1b1654c20b04c5d50281008fc4e87a14c5d02c10019e30097643057a98f1eb60e5906814f92f9079317640a041f80062a0192637d064c8e8c3ec2dc3b6a0a012b72a92b8a8b972a042d83a03c8025cc84141fddfbcc8cc90380c57a76f4244282e74a5d7712c10097541043a1092a2e54e8111785e914e590681759643a04b9c05b83740eb0b826f2bf0085434050c5882c1322085310804d753961b04ac405bd3226fc2b72b52b40e00be5737644af431c20b041d90c6010bf47ba87b64b040061d9c80dacdc4a98298aa4a9c38818f4064813ad3dd3c42a029cae003b65c810ba0639421d50e0100fe974042a1d5258ac10fe753804a9cfb9d7719281b43dc2b0424ee7fb23f23e0138cd8cda49f81f8af9ec8fb49f1eb806e0362062cc18f31f70690098751052c418be20d9c2fcab81ec9f09b8036d954176b5ae07b061f4bced5370ec1a87b54b0424ea0680018ae7ba) (cond (Nat.blt j 13) 0x5db03b60c6010620ed972806553182c1831960b046d20e550a811b400c54250610e586c197dc54a04ad0790d9cecc0068bdee1ff0836d97c654a04cd80068edda8187000c960305cc6582c10dc973805fdc193b0075430042a5d0e01974c62b05b542c60b07d95082410dc5438050d000a742180422ac001a2f7ae2f67ee386f94ad1b4c8255318ac1001a2c068b5cf1eb0bd0031d90c17eb2e606184031d80c1007640005cb82942a1d02012ad1214fb6390dc983804019081c112106bb4027627201ac58c4ddc025cc9413626ec6b22a826c003d4196237557b06690fed2943e169418b230d8ccc0ccd8b452f627b2f44ff1b2537421a048fc9b01971a5b973a0696e50e813715a00019227ac064f83d89f4bc49cea3b65681c6542090418a6954dc2b04c5d082810b95438043c95da0e548681002e5d0e010ed97480479001d50c810751e416426d2730018f7065d4fb08e053242683342721e2262588fc196323e0019743eb2660ec26723727132326133323e1e123d541962001a2c721063d419730f70b30619c183f3733740b41303c2fd7a9efd1d01a8212e6c0061998b4dc818f40d4e53b468c1e0de45b40319514116d26423b26e23e001a296fe370060f019703e70f42382a32e326d2cd848887076378545b9d658c6811bc0ed851804b884ec8ef25d0ca41643c20b0545d0c281 (cond (Nat.blt j 14) 0x101d90196598dc52a052fc07ef061ecc6a6060dc18f1067bd8820c7182c1068d08b8ed872807ef7ed061e4a060d54b0021d5081066ba61718ac141a8818ed5e400c75370419ea5fb00c5435041a2f150e1c8681408a1d4b182c1318520a0407e500dc9800419b2008431206631952812fd950c6414b0001aac7e200c762305ec1cc018f100c7325058f56dc19e26b15ef5ed7a100da524041a23067e473a51ab0dc754804031d40c100c75250418e6438752a066371528106698006a8d8d819bb07a1340819a31853af568013ae617592c1754c60b05dec0538742a056b5df403b6150126d0ed5438058ec000ed98405f881a67001a7a7a9060e4cd1a98021d4dc132e16b066e00214c9c185a873a0459cfa45069a418ac7a60f18ac132f33e2e006794a0a8542804c8819f60b723c1fb09116d63775be41d4b63b001a74060cccb9a8059819b37f333b1690a873080418a86850732610703b373b3a3007430204bd9498bc650f182c1839421a041c59800069b818a40657ee060b98d54fe0e5c86816f262a377001a6d77c060b0c9c18a22e50ff16d1bb625973c60b05bc01b02a5c8601631001a69069a9de5df4182932467613a13c066a41a3c7e53347e9331061c4b84187f44181d99cd1bc02a1d4a010a975280437254a015634b94b506032013e063b8be51a4bae0f714a8172e6ea 0x1001b3412b001b6e009760304006cc81b2e062c4ff46fc18ad00cb6530418f000cb62304fa81965a43b62b050a90c0bd8031d51812782b40c1a6d4614ee0fa0f913857e0e0839752a048941e89e0006cb0183b005432304f94988372552013e600a84360491ab46f21bd5095950c424106bb92f14a91948ec984891d3714a817ad001b25060e4183b062943ec18a106394192d064ec1afa06abc1ae50764bc73e5f857807a2fa6de068f418f9214265144583faa0e0122e15796a1370ec1425069fc0060d92e418e2062881cd7d41938064a9ced8068e854498add318ac1061f55d01aa31b22d7e835e40ad42306986a2dd0e81001833060b818bf0705f828187f5f2064d41927738541a3798c642a04d23e06bcc18ee6e9068c998437294e010eda5380695318ac15e03ee742c60b041e8c6108281067e44e94e1c868100182b0686e213e064067e661318ac12e6008542305d5318ac10985438054f0006681ded5a663710a81001af006bc41824062c0eadbf43721ce01065a54b63b043633501a6800c8737047bd50018220608018ac4a3061a1d53f0648818f47250087210041a2398c652a04e425b75c62b04af8031cc841062f1acc1d17d41a2806381ccb182c1a8b753a0401d50c413e400a84340661358ec1067cd060c82810a5410805521c8681066da61770ec1528068cdd4f18ac1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x59e801d504414e901d5318ec117357a415320a0400669819ac0019a5066bc00668019b00019a3066f400668819ec0019a1068cc0065f81a3c00197f068fc0065e81a600019340dca878040064c8372a16010019314ea00197a0eb9858040064b8db40064b0372a120100192b4b50019290dca748040064a03725d20100192a0dc8748040064903b00064a45b0006484372a0e010019201ea0018fe0dca738040063f46dc0064803f80063e83bc0065902e614e010018fe0dc7538040063d837250e010018f843b0018f90dc7438040063c0372a0a010018ef0dc9828040063b43725ca010018f10dc7528040063bc371d0a010018ed0dc7518040063ac371cc6010018e93a80018e80dc72080400649803b6a5410018e200dcb80040063800372a0010018be0fb0018bf00dca7004006480036e5cc1001b3b00ca977040063d403b699410018f900ed965040062bc037255010018f700b9852040063c88d4006ddc1ac006de91900063c802e61081001b7300cb64504006dc5180006dd10ec006eac026190c1001b7000c764704006db8590006398036e4cc10018e500b983204006380036d8cc1001b64467001b3d00ca63304006d950c4006df8025d8dc1001b7c267001b3d48006cd8032988c1001b3e3f8001b3b00c862304006ce82c0006dd0cb4006ce4ec0006cd0032d80c1001b360fd (cond (Nat.blt j 17) 0x106af85d41a240669c1b3c0a97428049b400d97548045e819bf0ed98380400698c59c18b006ae45bc52a106f065b02999919897acef14a01c3d06dc54e401d4c0813736e1953c60b054d212e54e8137d061b4013d6250097323040075885a419660e1971c60b04598193906e981921060ac8a8b921a06a2e5c681b74c60b05da8196c00193706e90e843faa0a01a8b721a06a2dd0681a8b541a06a2d90a8100db74104036d504106bfdba1bb9bc14f710a81b7dc42a05d7710a810ed5308041b355a7753b60b0400b9462068e41bed12f1f1074275070c0183216b1ff859721a049fc453e4e373317156c859743a045a929cd88c5508281013994e96ac5d10e5c86816ab6ad115e94dce901837004c44c8192e063a8025d09411bb5701bf06085aa55b82a550e0176e72a57800ed954054d879d4d418210019e10ee2ef3a1066f43a169c1a21125128069dc4b819f12c1fc906ef41f8fa0d8d6881a836b0975c62b04e995ed5b56d8012007d06eedd0ed8ac106cc1becdc018271f211bfea2dd528157117537b439752a0401784b5334431760b0400e057f0fd12653d42153f06ecd7e853ac06081aa0653e4e84ff76c1732419da81505d82c14ef0019b30be57d067dc3ec18640679c1a6d12706ed41bb306ec4031d0d4153a17053c5f7973c62b04ea1ff1a92125c86815394fa741c60b04307d 0x579001d4c4812b82e23ea062f8be80069c21d7192c13715a42e252d006c819ed4e52bb06af0be0be41a285f02fb85d974a04031d514156b733001a6b17806c846e01a6706aac59418b27bc73a0689425d50e010ed985806dd7192c107f2fd7f7081c285f30679c1f80070ec1a6717406bf46d01aa722200a853404b5ba7290a0369067954e5d0a81003e01ca906a906946dc3b690e010698c5c01af91b006bac1968061c88e8e141d387ee3f754fd8d84036a118113c5e9066067f2dd3186c1a8b742a0419bf07c001af5065903cc1a7f1a31ac06ffd7cc18a227c0c495c9819bc5e8061e14ac226b0e50bf4a752a466070bc9c8b80006bd06ac1a3e069f83bdb06085ec419f8070b84e0984980aad2b4006f841af3065881a3d23800c7535040325d5c12a60f95e70074212041b6e125d7192c10d97538046b419f2540068cc1aed368066f9ca89d83a09e0006bb0193b22d06194688197f069d85e818e33a70ea17d1a3068c86b4ee03908c5d4f1cac10075212041d7d751c60b04506fcc700ba871042e1d4601269276724067ad7c83882dd6ed1e61365ca814370038c1c74068ac1ae57ba3e31ea3e26feb75c60b054065fc006b8c1932069b45d0ebc2ec8a13b45e41976068a44d01a2d21c89bf20ee5ca8106e981ba4b87c65b06e1f192c12264310619c30b8421804fa5da16d40)) (cond (Nat.blt j 19) 0x41af72e30f816507d06b9c7d18a4cac40cc8c01d0c4813232fc3285b30648ccfd0bc8c0bf40062810d17816bc017106da819bb06ef0bd9cdc5a8dc54a05b919812e9aa4006bc85983cc6071d81ae21ec4e23e31c9ec361d520166c0aa069e41bb906e0f1c97f65b041ce0002e5d5201073e41aaa06ab81aee06d901da613f16200975350418207a00ee4bd08754280599c1a7a0a5066cc1bf846c061c4be41ca64722a8639070ba61314ac1004f81aa606aa81aea06d806070f84ec29c186d063d5df41a643bb1a40d97218041c65cb182c1478318720a05698da2617192c122f13d001ae51e9064c8fd84e41cea13a06a946c81b3b1f206a84973c642a05cf194a81105f5fd1dc81a3d69b702068882e400074327058b02e41c61071d48f1d2643a4764001c2406cd84d05b850668c1a7c1a706ca07a47b41aa006b801ceb18c850d02e5cc601070fd8cdcc7182c12aa33f0fe47c56a44c57e0669c1bb206eb075a32bf775219909299a0198b46e067ed89c0070841b3313116b00c972704197f073841a781a306af07807a41a7c168481ce70b9721804bf10be5f190a8197c652a041c69070e58b4a943e5591594c1d5e419a206eb41ba70094211055f4ae5dbc025504c163d85dc42a065f710a8163f74365d4a01464067c57f40070cd7f81a731a006acc1b294333a15785a61001d50d01 (cond (Nat.blt j 20) 0x106ce88f81bb02660616c1d6b1be1a372d0698daec1d26070d97073c1794b42b6e05ff43b066ac30669c18ef072f0186f657d80254c94163606991ec9ec17e1a881d335f25e566b068881c270a47f0001af42200669c606be089819a90a75438041b3706eb5ba802a1cc8129ecc336a668070917db257d92c1466726001b3406ea819a71323360658c19fb47100d8c7d41b3d77600c954304032548c106fe418e646e6e4001b302341796b1341ce607585c8c1c2c070e81cfc17653806e988f06d01a3906c808a88c48d41aec4a8543862b056bd9ac5f18b0a065f29ced8ac11a30eda73804366a070846065e0361d0e0167d06ad1cb44b1a81dccfbc01f287c654a05ac59ec36a10e0172a016a19941bfc76b33aa7dc54a04006c9889d50ed8ac1070e56948a401d50d81072e96bc1ae01ec06bd07f81caa072998b8021d0d011e9ee14e8142306184036e144163c63e06fd5da93a179d6dc006af01ae006bc01b201bc12c0a6975c63b041ca5072857b001d0c8c1072d0187d00a7434046957e9bc29f19528100c9747041bf76295b762a060c018b0637638060a1cf8030d168074941ab61e11e206ae87a01afa1fe06dc089c1c7e16e46e70e0a0071e81cb02e64324301b11606ed522073981c2406ff01bf666e25a804068e42cc1be866500543270725fd92c10a26e93c006acc6fc1c7742f 0x11b833d06ca1f8c006ddc9ec1b370788819e2062a83f9da01c650a0001bec2a0072f01a710c1c74071e81b3626906dd81dab0f332b060fc006cd498d2062c81da026226806d949bc1b7527606fac9fc1daa06c8c1b2146367f1c1cbb072841c79075841cfb068201a700690eda2180402a5d58100da871041afa381d341700629c308c9c3bc0074ccac02a0006cc08f402ea1d41a75b64b041b3e268678073d01afa074e88f018ab06db89c81bb627706f909e09e8eb05e9c881a771b176f754961b0518003b6a08142a6e06e1a8b952a050b99fd3801a7667e073fdb981a34069e01c39007421105d4e50ac1666132a8b942a043a9d4e012e27e206083abf6de81001b3526206d949b129dbb41cff1a84f8171001b3423e26106d901dc1de52c1d26074881d20073f98c818ef6a80c5073a8206bc81af0071c01d304f76aa170765001d81de406ccc980a074958c41d21063b88f41cff6a700a8740043073a01cfc07406bf88a98e043316f5475063adfd41ce2073e1cd51e81c6c4f5a4b873a043fc006bf08a01b30073a08e88f41b6026406ea09a41bb6067a419ad063c59a818bf078c81ce26396346250da874804695cc818e8074ac1c69070ec1cf500a7534043b69d2015e8a7d853a05ee58e57e019690819ef6605fd5297a563c001c2362e7a443f001b01b41dbb1a806bd88841afa228))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10625a606e98acc1bb62ba070b0b89ee41a237694e9074d84079b8fd0789cd4e881abf1f9071c9ea59ed4bc1da2072e01d6a07598dfa96e1ce81076b6e1f98ac1001b732a1070063c1f0da8758048981b2e0de876bb2628106d84022406dc09f81b418ed71a956801dbb06ec0ad01c262bd0c3d99d43dc19bb1f07a3072e81cb2072b01b0fc59bc1801d602f566906ce1e858ed8b825e03f05c19fb001aee071f45a42e0006eb8ac819fb07090aec1b6e27c06b063ada3a706bac1a733691552a1ce810690eda548041cb606684182d0ba5218040070801a6f0719162b706da81d6c43a872a0449c19a40c1cb30ba421805dec1ae7062ed9c4006d9c9d419018e44d9f19981db22951a5075a41bfd2b43a006b91bc01a6c06680cf87ec1dbc06e9caac19f44ba73a3bc070b41d2724336b36c0669826f86706e906b9818a25b7072a46001d6806d9818b9061bdde44a01ca8001bfb2b106ab81b652732b206e94dac1aff18206b919b818b83c7d92ec006cb01b642720964218056ccdba5c64b06eb61d2810728c020ed091e036506cc1fac006cfc9b5c062f0b67463e076a802a1d481305f01d6006fd0aa81aa700b9732041cbb1f1076c81b7d2a1067a92c1cc0ec81c2356d2702aa07284ef81d2d2e26f520d8c1b2506bdc036e1c41182e1d0a01a5d874a041ab95aa854972b04eb55365ca81 0x41b2d3253ea2611ad06dd81b72985c60b041cfb32b06bc81f00073c802ea154106dcdcd8f9c1b2a001c62241ab106ef12065a41d703a3064d41d68067b4a981b6627d06ea0187b079c41bec067cc1eb42e92f9ba8543905521d4e81543872b05adc1e667300768c8a85841b2606d9c03660d410a9521804196c065b819be0feba4805bbaed95a0419ba6c0289f81b3e275077cc1b6c06ed01961075a01be4067ac1ded2e12723bb33d06da81bf8073a01d0611ac802150cc113b984dc3b0400831c1dea27b06cec9c81bb1064f81d65077c01b6906f8419e83b806d9c1ce5071073b41ea96a606e8418f206d841b7d2a82bb2e2070dcbb87a47841d7d06c80bd1985cb01cb507585da0be80070d867b926e0c1aa106f8019e73b706d90406d981ce4073b09e81def06da01bb0064f41d6406ce81df5075a01bfc2ba073f05f41b622fc001c3515ee09b40329c9c1069fc1bbe06794ed41b620fda218041b63073841ce9277077b01b6506eb4193a075841b37077c81d6506fe4adc1ced0ed9848041b3e2f8001b7b2a906eacae01bbb2bc2bf070c41e018f80675ab79ac0607aac1d61074f5abc1a786a0065b8193a068b08847edeb9aa41da7073941cb7075f43b69d6012ed5e26a6a7d843a04021d0d81062adb99b9c19e909ba1afd8d5989bc41873019dc1ca5661061c8006dd8a901cc18f3) (cond (Nat.blt j 24) 0x4cf81ef806ce590799c1d7606ff8f065841d28070c81afb06cfc1d2053a942a0418e8376a5dc42a06a3710a810ba5208054bc01d480c187a943a04025d4901076c46ce9cf18ac100a7542043f6e9f596c1a7dc42a042e9c8201002e950e01077981be4341cfc064cc1baa073e81c7a3303312b206cb4aa0e1a2067fcc06d8c1b311be0094325041934974c60b04685a943a041db553a972a049d8d9419f5076a54c60b041b3c06d982e5d4a011a6006071ccca4ab01b220ba8728041bbc23a771a87c64b0419ec06cd02ea0860100a9c6801c9d9418f4001c6e32506ee01bf878ac819ff064a41b722a9541abd10d076e83073f01cfa06df86c90ea5ca8106cd9d8c5d418f2067c81c0006f99c065cc1d7a071b1306aeceb4ac01b702a706ed8b8c272a76b06584b076e0193f075c819f7078acba41b3b071f01e2506df81bb2062941e7b0649c1ea11783c197907698ceced0006f95b065c81d79071ad206ae8eb019e4078a81bb52e806ce81c7b2af06dbca981e2406df41bb1062901e7a064981ea02ef2ff32206fd54d819ee065901da9205ba8c65b041d3a074801aef07f0a1076c01dae3a90659590eda41805cda92e4868106ad400719cbf81bad5c18a0381ab62ab078801b79532067a8406f84196e075d4ea019600749c1b6b2a2078981d79070b4bac3aa1520116b739077b81d70 (cond (Nat.blt j 25) 0x4aec40cbe8b00c942304033200eda8404ae0ae81e3e071f02941d7406a841c6c37737e073c9ea8196f065cc03b69d0100eda5404efd7d10fc5853a62b055801e2f065ca1d698ec14ed72285a921a04196c06ce97dc1a62001c76078e1e901fc1d6e069ecde81cec3a2078a9c897bc196f7fa7a96320698d8cc1b396c0070d41f81d6d066916071d41a7a379073acbc01d41a8032509c1581e285a506cdd7b4bb452e673a921a05fc422e90639987fe00ee1c26b0ba5318040071c29d318ac100ca757057001c2d07607594197c33b0738cde41b3606de81ac32a9062077cdcea50a81060805801d3a0660648c0073841b34070ac1d01d63065e81c6ba8c642a041d3806485c06456b13e7c032a1d41060077bc0071078a81c6836c07bbd9c02ea10e01072f4dcc1d3f06fb418c1b2c43e07cb41b6e06e0709c19761ae47400c974505dd0506652d2a47bba84c62b04ec4206cb81d335c18fc001b41c243325e477606a066842ea1d601001c6207891dc01cb806b074e81be8781b2743900c9725041b24079d81c211a8071c4bf5e069981970074dc1df5402a508601472942c60b06e9f592c11cad00329d54153a921a04029d4c815240075323052849982a5cc601001bf8070e0dfa94f18ac17690ba5308069d7192c1537420a042e9d4e01001bf26c1d2a06ee01ca8381af742917916b2ee 0x12a34f5070a1100ba544042e950601160342be12a5ce8107a898a18f81b3b6383332e709894306fc41ba92c1aaf264001ea10ee076f41c6b074ec8061a83bc51fe001ce40ed076f01ae9074e90ea4868162226106ea81daba4dc52a041925001c7d0ea076e4196e074dd0c5c82c1317520a042e90c601952c60b050ea54a81001c770e4076cc1968072ac1cbb068e0b9c1e6106dda1ea54e813281ed2601bc7b7079c000e2076c41c3f00a9742042a5d06013200729c1a32078cc1cb7074b552a5ce8100a754004b840325cd4106dbe4cb182c1085410805ecc0072c42e81da906ad81c370749cef81e730ae0ad06dd92a01ab838be844fc07177e7f306dd0af419b63f60760cbbcc85a973a0418345792b7001e71072bc2e01da7070d52981ab64fa7f107494ef0025d090106fb4bdc79c1f390ba874806a1f18ac1181821066b42ea10a010650084321050dea0f18ac15320ba83180478800b0075fc1c2d0729e16a5d28100ca85505ee0fac00ad073e8ec01d7c070a82801b6947b07da81bab0ab0718019312a2079981d7a07290ea01f2b06095ab1e74be018a11466040600c2a5694021d08410603ef4b7762063f00071881ca20a8698894001c610aa075e419b00798c1cf73ad0709c1f41b6647807d9c1ba80a868bd41d77061f82e9c8601501841ca03a4060842e9d0e012e207c3342bd))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x166b062a8196c2a706c67b37206832a06fc19a00073904c41e20066d4800a9542045f13301d27073dd0901ab207b07ca87c65b041d81cac075f10cc1927141c6306fb54825d7182c1070f04b2a3194a81a8dc52a041deb06598012b077e81ca8073c81d22075e05e0187d06bdcc8c1be76744a33331819a9001ce112a077e41a30075dd0b86073c4ff81aac075a87c63b041ea6260070fc3841d20075070072990910b19e080095427041ebb070aaa1318ec11740619018ff065dcca82ea152010681725c1af247e06f88006c073b04941df4069dc1e78073f01b21072e019a9077c8fe41d724283b137c3603380a14d033f063e418a40ba754804b07ae41eb706a9a12a54e815fe141c251255318ec1065d8197807f1bd0628c187406299506582c106afc18a706eec7001ce7120077bc1a72079cc0254c9c1073d81afb072c819a3075b0d8c2a5506017f200c953504707aa81881bb7a75c63b04c94ce818a274a921a0400759cff4537506fe83e81de7063b81c8d941cf1077a41af6072b4197e3f33f5669843a62b0418710a433d184e41c99ed9c0289d2a54a8136100c952505206ec59e81f0186c001ca90f607794197a073b4fc41cbd4fa974c63b053c81eaa66476c87a954a041dbf66b01a072e8f94ca215298ec132532d072943c81de1065d81c6f073a4fb4fc01d3f3f53f6332 0x46f8a84ebc4e18d8c01c072f41d2b43914e9e1ea592813a885a964a041d394663c1f25172078fc1fb007f801ce1101d25431481938079841cef075a51b51c0187c6e921d2a58a811650ea6aa0629418e96ba2793b1018072e41d37464341f230759d1ace170078f41fae07ef81cbf00dba73041d2242e3c1935078f81cec46d2c26a87e60628dae01e3a2770e53af0e80639c016e07eb01fbc581cbd075943f41d3506607bac4f0369cc60107481f074905a8032ea001072d519c5818d152a58a8112e0da75380442f9061d0382e17192c1b8da74a041e65001cfe42c072c06064b459c1e36073901da6467076d11a91ac1d2e071f46c0790ec8e84193d5676280799189ee1718ec100d072b81d2c43984a963a041ef7074ed0fe12a58a81064a41cea37a073e90a02a590a01073d50842a595201161078c019e500ba872043d41e3706b801eed53a962a05f84eb02ea14e01a85c64b0433321310b85438051e419aa061987fc1e2101ec8186e061bc1e26065d4baae3715281004e41e28072d81d30434073b028150c1eee53c7b0061b01fb77380ea183b0186d0789002108481065c84d88f5f63001307e073b84dc1e26068f41cb4073f90ac1d2e432435076910ec1cea06ae4288f07ad09b81c6d0ef06cfce00b95400402e951811a51418723ea319528100ca845041ee60619e90f18ac1) (cond (Nat.blt j 29) 0x11c1ae3367432072dc6dc65e40095437056b9efc1cf6072f0369c86010b87218061ea50a8106ff4fa01e7a162278065ec00759d1cc1aea075ec6d01ea338a07cec1dab07a841a20062a01a380b207d9cea43841e8f9c59c0075e86cc1ea234907ce81daa07a8019ff0629c1d66068dc40b107d983f87cc1f300c9f89b8684c066942e1d0e01006c41e7e2c8075911c01cfa067b41c5c063959e400828303ed266074dc9ac1976006bc5803f0fa81da6079f89ba5c62b041e7bbada75a04029d48c1075cee9718ec107cc819f7061fc036e94c1074f41a2e46947e4a5849652a05ea01f3e06cadd2a54e810f326307a0679018fa0799c01a7079d81d2407f941ff5074e91981d6e47b075f92881bc1cf0065b41cf6067074b8f90f3e22c4e01eac7a607cf01f3606ca43c81e41fc1f244ed369ce8111bbc2e1d5201065ec1d262ad65fdb4a0402cef81d7a1a306b065a41d2a3ba075a91dcf811f84d1e881f3c061a01faa1718ac1073ac1f3774a963a04efc1dee4a43fa071fc2ea1060100842110552a58e817a500ba842041ea207eec1feb073b12841d34160007542506e369d681072bc2e148601001d3043e061073898074b10e1917907edc1fe7073a0193f079a01cf6075811b41d70474076e11e41de647d28eb8eb216a58e8187a963a061ea5968107c841ef361cea58a810fc3be081e60 (cond (Nat.blt j 30) 0x10779cd5fb0f33e50a0b8283e4c1d3f47f075b41db706607ddc1a6856a481e3d4f3443f51e8c767179204b438cfa06bc437d073f819621ee073c81cae090ac192d0e40e507abc1a2a011e41db61ef07af81a41941f76077981ebc068ec18e3076881a730ed181fa20b537eb8c654a0401ed07af01d6a764077917c57c01db406706307dd01eba0699559cf3e5068e418e1076801a71078e93c0dcc2e1d4e011402e9d1010bd37a42684a952a043a01cec0fd720001db01e907ae018df07dc01de007ad81a35062f41d7c069b41e364ec429066f419e1066fc588192600b874405d0e582c10e50b843080401e507ad01d62078c93a41cfb375262066ec01d1cc7901eb1781a30075ec1eb323a075dc1a68078c41ff007ca42a550a017ea0a75428041da55b8072886c81d2013aa7c642a046c81ea6069bc00769c7801eaf69607d9c1db707ab41a2c062d01d73069901ee50640be07dcc1eff101d3d068e14e82a5d4e01078b13897a8ed0388398ffd7883f0dbcedc1c2b063e05f81ab10f222f6f50f3073841c790fb06dfccd00076946f81ead61407d941db507aac1a2a062c81d75234075c41a6206b901c0f0bc07dc4607bf41eb500ba8220402ea1c010fa301f392a727773a542a0402a5d0015e50e13af00a076806e41ea84cf07d801db007a981a25062b41d7022f06afd1f81e264bc463 0x1781a666570e60712064110a300b87220428fe075c402dcc94107abc02e1cd810e007ea9c320ea58a8147a065fc1ea7068c019fa075a01ee9076ec2ec2cd1ac4bc18e4001eee461071ac1c3d4bb078f81e34065c01b6b069e58e83c03cdeb42e10c60101f0699d7068fd2402fd1cc1a65077c81a770bc60198743f071a41be14b9078f01ebe07ad8197d065f01b69072941cf90ba83a961a042e14c60100b8534042e0c4201531760b040641a3f069851068e41dec069c42d82e1d4a010a644b242e018c1ef33b93c2a58860187a962a04399bc81cd52e1ca810b872080518419634600a3b41f310073207041e784ad0688419ebfc97309041d38075d41eb9076aed765ce810aa43a07ea028818a50e6001b3006af0031508c1078980381a36181a2e068d01f65077942a594a010aa1830ad079f90a81ab90758529c1e240a6065ac1c2f85a962a0402c1a3300dba81041a3000dba86041a2907d801de00a600b87540402ea15810ba5428042e150a0106ca49d100a642c0658c1e6a47f066f41d2d425424075f8e981e90d02d41fb01a87f60040689800c1a27002068b00077a81dba076a87cc1ee207b801d7006d269069069ac1f7a56d54300a754304dc46dc19e6007c41ebe06b068f41db84e5077a13b0e5fc082c84f01ee80a1c41b73781fa61a27f0001da31f007afc1a7407af41a81a3c)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x54a01eab07a94293a07cb41f25066f419ec067ac1bb806ce81f2b073d0031084c113c304a04b8d129060073b419a90a0c9bac80610c48950f086c1062f8ba819fa381a3f067f8d225002acf07ca81cf1765067e1bf1d6a5928173b00ba75405cec9bd4ea58681a5dc64a056d400a30a607fd54801f7907d95ffdefdd83a5d50a4173400ed9760400a3781f7a5350a1981aab06e8c607cc01efc4a3072b41c7f070953f41ea0079d81f2207be819b2067841bad06aed9f01ce913285a961a0448c2a58c6010fd3c4cc3f83d9fb5afc1ff044afc19ef068d019f3a5dc63a047e6eb71968107dc81f3e7b8001f81b7e0fe0a96438044b81aa50a2ec19ca0a4f0293a07ca01a2807ad002d8c9410f807fac3e8e066ac19ba33912b0f70a0841ff943a962a04f88707b981e70078f11dc1ab3076b41cb9006543005e981ee3079b5f8d3841f39742c50b041d2d060a2eb7192810ba42080693718a81001d5f0a4d01eac12407fe82a588201067fd5942a594e01125653dc2b04031950c1201ae5a7dc65a059a5dedec44fded0407cbc006f06d64292e07a983ac1fbe0ed56006dbc3bc2a590601241f650a2b028230a0853a13d41a26ba7dc6b051a41ea284ba73a043f80359514107fc0037195810dc5428059881f26774065bdec9e904e0d8fa9fd96c10ea47a0ea74380419b1001981a6e069b1d 0x11018aa539621a041a287700097521041b710739c1eba002fc3881aea141dfd067fc1ae207e85ffc1a200a6c81f6d069b43075e81f6907cbc1abc06db81a25068fde8002d9094107de819be066f400bd0e006ba03077ec19fd06b801f7f7fd0a4f01e77068818901e7d0a0d41ee9067f81839068c4286b064f4a0a2ac1a2377e06de1f8ed0f18ac177f002f82f01e41fad07ed428fa0a3f1c079c41af60b213b442a0297d07bd44e8282d13c1428735384e006ab01a76ba8dc6b041c53812e81da707d9002ea148107185ba73a045b04f019380a18028387419e02a17751634819b7272076c4bd8cf139c00ba34290297907bc44d828291380a5dc1f657c19c1a65601e6d06bc84dc2b85b01ae20a3e019e9067e0ddc5a44d4283f0a0dc5b97a0707de43008754405dcdf9419be06aa41f60002d42e028f6581e6b06bc05a82b04d4b06b8019f60a20a5dc1eef1340a09c4d8dd419e71670a0f44cc283516c5e6141f77067d418317fa5fc0a5d41f63741941a6306677412df7196810a28819fa77520292d07ac802d90dc177601bc018fa181eac06d8400b45a506818358c07d9dd6a58a81067dc00b207c27813a30307c8c1b3e077981eff2f1075aa97718a81005844c41f69066b000af06385ee81805f800ae301e6106b984ac581c06907e95580287106ad828ec07c9d2b81cb8072c01c30) (cond (Nat.blt j 34) 0x107ef8183c3fd0f0069f1ee419c1ebc0a1d01a2e072b4182b072ac1a2c4fb06bbc18650a2901a3ffc6432904183f072981862069b81b72739003e83f41801afd07ef01eba0a1c81b25078e01a3a060e81a6c5ac0c29e507dd01f78072ac1ca5067c0286c068f41eb44f90a0e0282a060a6d53706c17e1003e03ed135e06bec1fba069a81f280a2a02d828be069f419aa06cd41eb806c8c1e36068e018380a7841db7b53c20b041d64a87b53b04286811cf01a600759c1a610619829e907e901eb04f506a9002d949c10a0bc28250609002d509417bc003cc3d81afe641e31068d01af607ed4186f308060e0707acc286b060c81e207bea8b731a045060a81aa8070cedf718e810619428bf0619c3b5cc60106a81cf718a81001cef070c41ee4003c01af84c1e2b060b01af007ebc1d6006a94282f069901bfe068fc00ef481aef07eb81eac0a1901ef806bdc1e2a060ac1d3f06a901a2d067f8286e0a1b0286aba8753904182c06fe821d502010699c1831549630a0400e80eb381aeb07ea81ea80a1801ef406bcc1e26068a41864068f02876102868060a41a2a77b073cc1c79067a01ee207d895fc1efa06dded0f082c109643080400e50e80a5901e7f06bc0b0788c1a2606ba01fa706185e90025d50c1ba87549041a230608ddb5db82841fb5573064e818280087536041a390a0d01a25 (cond (Nat.blt j 35) 0x1065f818b5004d44d87096c018203644776e50a6fc1ca807d841ef507db41c6063606bc829f507ccc29f70a0841ffb063b41d60004d04d465af7ffbaed98a04d891d5b8c18ed3a0067c429bd0eba7580419ea062ff26150e4107da41c3c0a7cc1aee0a7c41f2f07ff418e9074f00094d8013012d06ce01cc1e6b06cc01a6e061b01fef07bb418a90768028a506b941f39401d32074b01f2707c8c1bbc06da050a1fc1cac072a81a23071801c3e06aa81a2d069fc0190c0c106b085430806ea14ca41069f9f004a44b0c074b81f2306ee01cae07e8c1fab52c07e941bc1b2c07fac1ee90a2841b340799c1a6a062941a69061a418681c28397b206ef3fa5cca41069e82a1f95ee81941de9075dc1bb9759641a06a2e54681087510805465902810048c4981a41b2607f9418a6181d2207be41b3e072a14981ef307b8c287b07cbc38428e906aa019b506cb81e6106990187f0698c186307fac1ff9061881a3507fd56cc1ffd5b8062c419bd069ddfb13cd85d9ba75329072dd4ca41060b43a9d5201eafcb7a0400fe12106406c841fe007af8287607ca81b29078f01a3f061e81a30061c01a3e060f9ea1ea4183d0bc07fc16b974c19750618d2159cc1a5eedd0a1c1ea8307de01aac7e70a7c41f207b55be0a29aa12e4ec1003f03fc2e81fee5ac551065cc36c286e06c9c1881e3a068f01aff 0x41c6d7aca7dc64a058c55e41b2c0a4942835060e8e829ee10e810699c19eda75b63b04faae3719281063c4293001d16c0a89419fa0a2dc28bb197d55b15ad5a01b3c0a2fc1ce607dc58b43064941a29068adac41a23077c01ce0575067fc1d60072d01ff3fc63209044d41921068d41b6b064b9ad02836071b4016a072f028e93f6fc65329041bbd0fa06f941b250a3f8282e3f6a74b63b0419ee0a3bc18a90059859d80a88019f50a2d829fe5e16f64a83755018314d20a7b828e61028bc43807dc04e01ce34430a0b03ae9d20106d981b22067dc4c01be23019230161641654a64028e40a2d1bd0dcd6fc182f4429fc00753160429eb0a2e41f6d3819b80a7f419f2435135075f81ce00a2bcfc002e9d54142b289075ec1cbd081cb70648028ea43006edc18a4067a401614c5882a3206bb4dc1bc429fb067c028ad067cc182f0ea87480419b3063ec1fe8063f01ff406cd418f7068b81ce706798183fb8ed95a069fb656810eb8748043fa9d20106d8fabf6e281004ec1b73066d01fa407cb81def063a419ad060a0013913a2c1f635b406090da11edba428a9076d018fd00642130419e8063c01976072cc1b7107e881f2c632c50b0418e6063b80204dc19ee061841fe407ec01d33072e41f2a07ed81fae06dbc1825072c41824067981cab070fc18f4076bc18a3066d41aeb06aa41aea))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x11aa1ab07c0a99028fa068e42a2e0600a4d828b8069841f626da62573a4ec061d436741401d8c9810a08c1dac074b01fa10a0a42821070d8182c07499f9019320a1d41a3906d981dee001cf3072cc0310c8c107e9401a61a51a7078702932068f54a829f7065e16621061c41d13a1cd828f60a2d01f3e074842a60068d41dbf5c28f20a3e819f7281cf9078b41a653f306a943aa1d601067e41d019e3067d180c1c320096437041ff2078f419e80678c19eb0068c1d469028ef66d00a7634044dc286e5fd061b5391cc828f00a8f01a310a2c01f3a076ed0e8292e46f470068e530a3c81cff076f5ef42981970067c01b7706a8c1aa2069f01d2d069ec1abba8ed94a069fb6528106adc3fa9d601b84dc2b04190006f17d17e0a3b530a2ac1f35073e0d4bf5f8061a02a37068b01db672d067b828eb43507cc42929068d0e46a0a3a428fd00875340419f1067c8036a15c1281b702019e107dcc1c28073e01db60728819e9069dc19fe068903ba8dc5b04017a06b0a194283f064b9ed295370ac1064b8192c0ea5438043faa1e01eafdb5a040175064bc19f30689019fd066f41df3067dc025909c1069bc1c7a005cc1ffa2c1ded064b41a22005c018c5c870a3f41a284f50a78828bd43e43f0a8ac1a20008742404287e0a3817e95d15c95c55c15b81b610658828e4073b41d01f7607e801c65 (cond (Nat.blt j 38) 0x107bfc7002fc7b8191f0789018ea06da910a5e55e5adc18e8357ac1bbe0c28b93eb06fb81baa069d86e05c93c82875643c62b0401ec0bd5ef6e306ef17a5af428f90a5dc18230ef00fc645041861061801a6006c941dff21aa829286250a3b00214c48106fc030a1c5fbc1a3c07bc01a781b3073c01c6607bebf1950241002e41bb85e50076212054dd88681069d0197f077981cec07188287b06b87f1950a41007902d5fec292d0a3c41f7b0639418e37fcfc6420904286a7f30639c18e5007846fc2cc78984c1df8062f018be0a4ac1b3e1428ef07de55b55a018e325fe5fed9f030a0bc19e600c740305f9c1ef57eb0a4e81a35068d9f981e790639418e3061841df3065ecbb019f1006fc6f42c47807566591077d818bc0a4a41b3c0ea8738051cc36a1ce010a5a41c6a7e6062f42877075a9fc41b280e87438041df17e97b806ae81a3f06ae019ea065d9f981a24068c418330a4d8381f9cfc81bb106ce01be30759c28ac0a285b943a043fa9ce0106bcdb002ac6e46e829d02c1df0062d829653e8066ac02a10c010eba438051b03ae9ce010a288ed03ae94e010feba5804036ea14106dc05a04f402a14c8106ee41f640a76438042d5d903ae1d60106ea401af1b00a1194ed6c01d3262a73f5364f107d0a0bc187a7e90a1f4287b0eba51806ea3086c106da802a14401985c21b040 0x54fc28b9064ac1bf80a7521804283ea7eb95a04022322007fd029fd066ec1b6f1b706a9828f6c9843290429a5065f81b6a065f41da40a0f402210f207de81bb9241dc282443e43f063f4296a06df428686215fd06fc4706cec21828f40708441eb2b30a2a05171071f5181f8c1f27003c41ff10a68c192b078f81abf078c81c7c0a2cff19482410649cca8197c007f81bee5fa06ff8680ac3f1950e41007e41bec5fc075a819787b106d9028a3001beb5f70c1c56981d6f0748c1cf70a68801950cc10fd007e07e43a81bd691b8829a406a078bc1b75182a650a985a98292262253a066c978028e85f606fa41bff6b10c3f05f4186e06fe41b330a3901e2d42e0a5c94e190a810a2c560608418280618800e81f41f707dc01baf0a0f9ba029a2073cc1b3106aa41b6107bfc2067bc28e206fdc7845f4287e53e1a21a0439007d819ef061981b620a1f5fcd53718a81070a5e8c00e51f41f206a065078a818f006dc170a484297f57f6bd1de8c29b75f85f106fe82ab700b87320428fa1037190a01060b44f01a700b75438041a79073dc1a734f5066a81bad06eac29a60a2f1098296a6ff064cc5ad7f419ea42c01dfd7b41be607d8429396e10f318186606194296d4ae078902063cce0a1dc18200628818f22418f462a003817b42a6777e5ec06f9418ee078a41b30629069f419a8073d41c6b)) (cond (Nat.blt j 40) 0x107d8551d88681060fc28e1004a88e41842bd790c66206bc1c89fa04076ec28b8079fc306ed42066e01aac004a4206ed030abb028b97e72c1bf40a7b419226616670600ae5e312207ab00237128081db90a2d81e7d078cc282a071bc28ae0abac28b87c2b5788a66006bb9f98196106fcc292a0a7b1999c80187f07aa41931065c01eab0649402361277e5258fd9959c1e0ac5e1727079b01bb2064c819300a5fc20a6e41961069fc1a2706bd489c1e68067c01935064d8282b0a3a419e152b06dc002322351267e40ab079ac192f06ec5fb41dd3a4806fc429280a7a98f99919bdd5e04be066c41c3b739620a0429f906efc1973067fc1ba506bcce0799819ee071f018fd0a6cd5b419393c02594c01009653704286b539652a07f254ca4106bd82f828e3eafc98a041c212c1d4c008b43fc8b960a45b907ffc28314e206ea8192a0a5dce7bd5b456f43c0fb064a1f8c70780a0841c66066e41b6806b88c0abf828bb0a2d41bb90c29b118292143207b070981c340eb873804022b22a22c43a064dc1b760659c1861975dc2b065f719681064c402282290fa07f0a0b019250a5c895af7be06e950dd2f43d81cd5a96d117b80648e60f14ac107fec1c60066cc1b6206af060a2bc1bfc0abe01bb30a2c428b5064a41abf06a4b1070b81c240ed06e064c418e90087535041e390728c03fae101 (cond (Nat.blt j 41) 0x130d4dd2a2254078801daa077f01b2a3392018bd1ee070c0ca81fa0468070b418b113a4a7071c805835cb30e06021244a8429e40a1d81da9077ec1af900a8541041c2e32806bd0cd49d47b0be4601310b19524a27f30800d87550419a806bcc03b61d0106cd01af106f802b310a3d81c2b064ec28fe063c41a3906398192e0688c054a25245b0c5b0d27c304060ac1c7267c67967807bd81a6d06bc01df60769029233ff3311344212fdb8dc65a04ccccc800c29f90030a880010c077a800cc077ac008f07bb80101c240080ab800202ae500b07bc8038293a00e270071c00385803aea1e0100c13e3f400b13d3a900a13c0ba8738040204e90dc01c4e42ea1c6010051370ba87080400c4d4bdc0082922009809884cc2e01a9506ff829f70a4d4a662070c9ccc1e784f64ff1c2a2506ff01c684eb0a79419a3065b59e0197d00fc95507f150ca411003f194c15390dc6548059c14801ba8079c81b78008f44b8563d06572e0b3079cd006fe42930082a200718d39829e0065a01afc079bd9b01a2e639677064e429a6064f97a01b630a3b81d6553206ddc023c12d118e0f6760b263c079c819380a694193d070b019179d9941af366b0659819360679c1b76096079b819f60a6ec28ef0f4531064ac012c23b0d8edcb18f9cc81c2b381bf70a7c019250630b15e666406bc81af97fd06be81afb 0x10020c1c01ef0003501feb0030a1b400c29260030a78400cd06433400279f06da400661819d90612b138188021d50410aca840764218058c028aa16300b8544041e2a068f540a284296107398a880065062541b26076d4c0a5a81af600274433c00206a42e002612069ec0181ea5078ac031484c10a38c00c1982ea14a010024829340018d94142a41755429e70a1e423710c1a6106c88a065b8bf5bf89e5a9002a315934e0622d106bec3070c50981a74017498))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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
