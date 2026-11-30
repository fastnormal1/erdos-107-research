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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,true)],[(18,false)],[(2475,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ba92080400b50ba91080400b013b00fedc50400840170ad00edcb50405403b72c01004d003fb6941002a81b0032ea50100f00edb860403403b6e10100600da9820401028802ea61010000000fc107f00ba9820401003b6dd8100000027c100edb7204068032e5dc1001d802ea5d81001d002ea5d01001b003661cc1001a803661c41001a002e61c41001a403b7194100700cba6104007f00db96504007d00db96304007b18032e59410033c0094001dc000023c100cb96304018036a594100400ca96504008e001bd800ba962040340366184100b00c9861040241a402e6184100900d97610401c0325d84100500a976104007f100261d941001f4000007c10098763040000005f0403b7154100000037c100ba9540405802e594c101700c76500404802e59141001b8021d9141001b0021d90c100f007654204006800876350402c01d94d8100900765340401c01d94c810000001bc100b9625040000002f0401d94881001b8024c8501001b0024c8481001a8024c8401001a001cc85010019801cc848100190018c848100188018c840100180014c850101e005321204070014c840101a004321204060010c840100000003c10087603040400308414100e00c2103040300308404100a006210304020014840c1006004210504010010840c100000033c1003210104000000bf0400002bc1 (cond (Nat.blt j 2) 0x4013e0dcb85804016d1eb0ba98580401700edb7580401e70ba97580401640ba875804016a0edb8480401320dcb8480401611bf0ba98480401640edb7480401bb0ba97480401380ba874804013e0edb5480401b50ba95480401320ba85480401331b10ba98380401360edb7380401ad0ba973804012a0ba87380401a90ba95380401260ba85380401a50ba94380401220ba84380401bb076543804012117f0ba982804017d0ba97280400fa0ba87280401790ba95280401770ba94280401af07654280400f51730ba98180400f80edb71804016f0ba97180400ec0ba87180400f20edb5180401690ba95180400e60ba85180400ec0edb4180401630ba94180400e00ba8418040179076541804013d0ba93180400ba0ba831804017307653180401370ba92180400b40ba821804016d07652180401ba0dc32180401b80ba32180401b60c932180401b40b932180401b20a932180401b00d832180401ae0b832180401ac0b732180401aa09732180401a808732180401a60c632180401a409632180401a208632180401a0076321804017e0b5321804017c095321804017a085321804017807532180401760b4321804017409432180401720843218040170074321804016e064321804016c05432180400e10ba97080400bf0ba95080400f707654080400bb0ba93080400f307653080400b7 0x1009a7fb14ca4100aef2e50ca4100bc661d0ca41004ae6150ca4100bc0deffb72864100bb8de7fb718641003c0ddffb65864100c90abf2e58c64100ba0dcffb70864100b98dc7fb72824100b90dbffb71824100db7fb69824100390daffb658241002fcda7fb61824100ae32a5d824100ae8d97fb71424100d8ffb59424100bc09ef2e59424100a832a59424100ac8cf7fb71024100ceffb69024100ba09cf2e590241009e32a59024100aa8cd7fb70c24100ccffb54c24100a98cc7fb70824100af89a72e588241009bb2a58824100a80caffb70424100ae098f2e584241002d6614c424100c8c9ebb708424100c87b688424100bfff248424100bf48e72e48424100bef2a48424100be729c8424100bdff188424100bd7e988424100bcf2988424100bc48d2a588424100bbf2948424100bb72548424100bac1ee6148424100ba65d48424100b9fd948424100b971948424100b8e9948424100b87f108424100affe908424100af72908424100aec1de6108424100ae65d08424100adfd908424100ad71908424100ace9908424100ac71508424100abe9508424100ab595084241006983fae62010041ee0031f30031ba0021bb006806983b6e6201005fc3b6a6201005f43b2a6201005ec372a6201005e47dc3aea6201005dc7d436ea6201005e83b6e1e0100588372e1e01005d83b6e1601)) (cond (Nat.blt j 4) 0x5c86502c1012a4865d42810129c8655028100fe61e58828100fde1e4c428101285485d82c1011fd085d82c1010c50dd94281010bcc5d94281010b51e485d94281011dc85d90281011d485d50281011cd085942c1011c5485902c1011bd485882c100f911bffb729a4100e98f891b7fb725a4100eb11affb6a5a4100ea8cbffb2a5a4100df8ef119ffb721a4100df4ee9197fb71da4100e8d18ffb69da4100ec9187fb65da4100ec3f2a5da41010a90f7fb61da4100ec10effb72964100eb90e7fb719641010dffb699641006dffae99641006b10cffb65964100e990c7fb72924100e910bffb719241010b7fb699241006910affb65924100deb2a5d924100df109ffb71524101097fb65524100ec8cf72e59524100d8b2a59524100dd0ffffb728e4100dc8ff7fb718e4100feffb698e41005c8fe7fb658e4100da32a5d8e4100da8fd7fb714e4100fcffb654e4100ccb2a594e4100d90fbffb710e4100fb7fb610e4100cb32a590e4100cee61d50e4100cf0f9ffb728a4100ce8f97fb718a4100f8ffb698a41004e8f87fb658a4100cc32a5d8a4100cc8ef7fb714a4100eeffb614a4100da0bcf2e594a4100cb0edffb710a4100ed7fb610a4100ecffb590a4100d80baf2e590a4100bc32a590a4100c88eb7fb70ca4100eaffb68ca4100b8f2e5cca4100e9ffb58ca4100cd0aff2e58ca41 (cond (Nat.blt j 5) 0x403a9839752a040531879652a040377849652a0403a3839652a0403a1839742a040529879642a040363859642a04037b839642a040523879542a040377839542a04057a768542a04053d437652a040538323b96dc1b0404e8a96dc1b0405344bfb96ca1b0405324bdb96c21b0405a2a9c321a040339843971b0404ef875961b040329853961b040333843961b040325854921b04032f843921b0404e5879651a0404e3879641a040337839641a0404bf879631a0402f9859631a0404bb879431a040321849721a0404b7879621a0402f1859621a0402fb849621a040327839621a0404af879521a0402f5849521a0404ab879421a0402e5859421a0402fd839421a0405344a5879321a0405322bf859321a040530759321a04052e749321a04052c549321a0404bb437651a040528547321a0404b443fb96ca0b040521721ca0b0404ff621ca0b0404fd521ca0b0404fb421ca0b0404aa435b96c60b0404f7921c60b0404f5721c60b0404f3521c60b0404f1421c60b0404ef621c50b04047e429b96c40b0404eb721c40b0404e9621c40b0404e7521c40b040476421b96c20b0404e3621c20b0404e1621c10b0404bf521a60b0404bd421a60b0404bb521970b0404b9421970b040273842960b04027f831960b0404b32af821960b0404b1721960b0404af521960b0404ad421960b0404ab 0x100ac6a771ce8100abe1771ce81011aee769ce81011ceeb718e810119ee7718e8101196e7698e810118ee7690e81019d9886e5b28ec1019d17fee5b14ec101892a5b10ec101aba1db10ec1018de1eea4e81018d616ea4e81018ce12ea4e81018c5d2ea4e8101a921da90ec10118e1525cec1018961d658ec10188e1d258ec1010f615258ec1019e97fe1da54ec1017f61d254ec1019d97ee1da50ec1017e61d650ec1010fe125d4e81017d61e594e81010ee12594e81010b6165d0e81017be1e590e81010a616590e81017ae1e550e8101898fc6e5b70ac1016daa5b70ac100fb6e5770ac100faee5370ac1017f8fa6e5b68ac100886e3724a81007fea3724a81007f69f724a81007ee1f724a81007e697724a81007de17724a81007d5d7724a81007ce13724a81007c5d3724a81007bd53724a81007d6a771ca81007ce1771ca81007c61371ca81007be0f71ca81007b54f71ca81016f95a6e5b28ac1015fa5db28ac1017e21db28ac10158ee5f18ac1015e661f18ac1014fee5318ac100fae60f18ac1016c14eee5b14ac101582a5b14ac1016b14dee5b10ac1014f2a5b10ac1016a14cee5b0cac1014e2a5b0cac1015b616ea4a81015add6ea4a81015a5ceea4a8100df614e5cac1014fe1d658ac1014f61d258ac100dde15258ac1014e61ce58ac100dce14e58ac100df610e58ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101fd2e1f71ac101fcaa1f71ac101fc1dd661f71ac101ec15eee7729a8101d82a7729a8101db9cdee5f29ac101fa2e1f29ac101db9fe7b73d96c101fdfb6bd96c101fd7b67d96c101fcfb63d96c101fc7b5fd96c101fbfb7f2968101fb7b7ea568101fafb7f1968101de158ee5b716c101ca2a5b716c100de6e372568100ddea372568100dd6df72568100dce1f72568100de6a771d68100ddee371d681014cee769d681014c6e761d681014bee7719681014b6e769968101d81baee5b296c101ba6e729968101c961eea568101eafb6bf12c101bf9ea7b73e92c101bf1e9fb73d92c101e97b6bd92c101e8fb63d92c101cc13eee5b712c101b82a5b712c101daa1db712c101ca93d6e5b692c101aeaa5b692c101c993c6e5b552c101adaa5b552c100c9ee372528100c961f72528100c8e5772528100c85d772528100c9ea771d28100c96e371d28100c8e1771d281012fee769d281012f6e7719281012eee769928101bb99e6e5b292c1018b2e9f192c1019d6e5f192c101ba19cee5b152c1019e2a5b152c1019bee729928101aae1eea528101aa616ea528101a9dd6ea5281019fe1d6592c1019f61e595281013c663b68e8101ad9286e5b70ec10199aa5b70ec101bc21db70ec101ac11eee5b68ec100acee3724e8100ac6a3724e8100abe9f724e8100ab61f724e8100aae97724e81 (cond (Nat.blt j 8) 0x17e367200feca5059cc76ed1eb0874318050c5482c1c543109072a548241a9dc54a04181b900319540a05953082c107ac654209056f002550c810756bfa94dc2b0405ad5333ff2ef759621a0403b90096323040318c8415391d6a54bc03710dc1632c40b044a95d43b041c5da194f10ac101bc04d1c6803b13b513fa95dc4b04989bb84c821d506015dd7719281754963b057771c6432090406fb00a932504186e0037188601a9dc62a0418732e500c632505cba1f718e81010e548681005421305a9021d08601a94c62b04025d084101f951f8032590c14e753d1ed22f233a93c62b06a57192c137b6b90fd0ed75180421d44201008753405464c8281432c60b07d90c824175dc43a043f0043500dc954053911e82a0032548c100c954307d950ca41225a9c543a05bd9ae1ce594a81739542a056cbd9508241739521a04c65082810873108040c6543290550f18ac1a9dc65a052b80061c7b7f2a28100186fedfc98a040061b7b7f29e8100ffee3725e81001869edafc6b0405e9ebafc6b0405be06197b67f1ac101fcbae7f1ac101e8b6a7f1ac1016d4183fed8fc6b0407a4eb8fc6b0405b2060efb5ff1ac101eaaa5ff1ac101eb01837edcfa6b0405ae060d7b67e9ac101f8bae7e9ac10169c1831ed8fa6b0405a6060bfb5fe9ac101db56c6e9f71ac101df1696e5f71ac101deaa5f71ac1 0x4fd89c09b82e1086017ab200063bd6e803258cc1667327754c63b041a87e87e02e1486010b8541805dd8df1525c86814bb003b610e0148ded0e5c86814b80018e6062e18fc032580c15745e86340b87548042e5d52010075412047aea5f196c1954c61b05e8dd95dad3d5d06582c1a95c62b042e1c86010b84108051a52bdaee1f714a811aa0002e151010b85438042e10c601543961b071950c64176012b00c854dc2b05b901d5086010037190a0187dc64a054883b61d6016352e326b7ff00c654505b98ec2e37196810ed8538042e150a0185dc64a040060851075431804f531620b057c42e14c6010ed85480617718e8101907082c11802590c812eb73b0b8730806a53086c1739410a04000c64350590f086c1631c20b041d0c42010250f70ac1074731018816991c8d88fe0057f16300c7521059c825d48601010a81c454747e062827ca93dc2b040061bc032588c10ac753962b049e1ef00739642a04259086017ab063e4ad40190c94102dd7086c1b75dc1b0418fe62301d254c681419530a0421d0420100ac0200025d0c417b40087434042c87ec06f81f2439621a05001fa1df02a5ec9b99fbd9f8e6a00a800c6521058ed594c0ac084310805ce594681739541a0429ea5770ac15f95eda95c21b05953086c1651c20b05bc87c150f086c10874308049439510a05bac07bc6ba)) (cond (Nat.blt j 10) 0x43d54e504281004f900e41b1062759631a05d6590e810f3017a0196d7ee12067022c7f2510d99e09b8f81c91cc10e99f90f9aa078c5dd71392051ea7719281061a418273210da404f10e59468113c13900a5c4980065a5791043a6a44c3f19b06fc8a1fb90c99d09a8cb0ef1c81cb018e2062f8e817a94dc3b0485418651240019675e27e8390d19e05c4026150414376a1403e59a46f0895fadfe4183742f6712673b96fd72932a7710e81a93c21b04025cc4411071256ac476a50ca41653c21b04e060f83f400094313050c7082c10fe1b0004c42150c6012f91b000193b5b600dca900508d9948ec0259498142666a1630095424050a59cea5770ec10ea63a1ad1f67bc7ea27e2fa3aa6ee6fa062f0183a3600095302040258c481653c20b05d2594e810b80b4096431805fb44a8485fc43fc4ac3f069007e826c539621a0421d4c601004b5d650868127473e0e2021d370ec12e8666654c32b040064a419311e87a27ae7bc7ec0bc13c87dc62a044e44dc1b002e1cd8100a9635055cd4ec18616ad4ff4336b100c6525049b21f7196810b906100c6425044c01d418a00b8743805d0e58ac10018ee0ed87180403b66101015f83721c60100cb877042dd48601087521806dd718ec11ffb87c65b041868953c62b042e1c420165eb1c6508281133542c60b050a80063c97d42959add0f18ac1 (cond (Nat.blt j 11) 0x44e8584063f0679121776e72a3061dd0ddded7942ad2c5bd4caddfc3410c5882c1410b800678819ea63d0a94ab6ed2e34002a589417ac1746e42a006198b0e037e5344b26fc3a44347a47784ae6f23286e82a60e4061d0183a1cfd8182e5260963108041d4c420152c1350c3843b61ce0153542313d07e136133125002f02e84bc1f44f1089ce59068124012e0b87518042e1d4e010f606b06c1e610150c4201743921b044f82d84a405b7731960b044f42e1cc6011e9018b819b31666b6272060b0183806199099dd93e01e9291bb8dd9da9ae89d018300609019c186a060f8bb8c175743961b065d370ec106a3cda01d86f83b5d52010875408046e95258c68110281d7718e81135549310a045d01a4ee407625ac76e531960b040254c4c11710663b60188c19a86af13b6ab26d0ab70b8c3ec1bd1d5ae4bbc18330096540051c1ac8aa0183e009653204187d009651204999fd8991ff8fe1cf1699da13a91d9b80da1697dc65a0403b65d012580f5060f8ce85dc021d0c810085436050c6582c10eb08531080421d50e01753961b046a43b5d4e01017d8197b063d0f2b6060c81872063f04b99f88e9fd01891a1ab0b891b1ad8cf8fb9cc9cf881bc0095101044121643c20b045b54650c28132d5c00f82818320690fa539641a04025040810f5006759641a043e03cc3d06060b821d4c201 0x106be41a83f0e066f8c19d5258ac1533171469066943177063ac18bf13f33d33706a17d46b543962b0419ac016f4a884f801cc408101aac1a3061ea5ba49b418e31e506bd0187d6fb1636bf00c9653058c018f26641732019b81018a8062d1cc81ae50640f60854218045f519cfa419ab0771a107512e12212d2683a5063a650f086c100183b62136da9dc42a0405fd060a6a7714a812f801a8daa54c58a58ec3720860100c82030419316da8c3b4032480c10093202040324c9414a44a047e3ec125645d83b6a1e010eb820804193c4383be436065e8197252652413a1774aa4a61c46385f4063a09814e8183a00c5425044c6e3715281021e9486811324a0b8eda5a0406762632ea00c952505fe56940068857e98b0192406198e6762b8063a818bc62e13d2c8b003188181a8dc62a0489803b6a1010f10806700ee2b4062a0a0bc2c5a10b10a8196e065993e93e04b85ae17718a8184dc62a0440ef00c6505053ecbcdacce8c69c3c1996e37192811220059499849418b762700031880c15f1719620a055c03e40667067d019ec0b3305fde9dbcd2f52e52d50fdeddbbdc9dbf5bddebde8cac4aacebccccbb43bc187f061c418656924213a7245990945a440c5d4e4230ba0ac0ed8748043a00060dd7ad61725d0bc594501591d258c6810e90b8741804390ff8e908ec19600003194d41163)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x157a0a31ae01bbc036a54c113aa95c54b04ac49f1cd5ccdcadff45ccdccba179d947102c1001a78069c01a3e061ac29402a59541064d818fa009652005a941867009654205b886a5fa8dc1ff1f985c08890a03b614a010a21b94a31b3067955c406e63018fe06cbcd29ff90b818b80a06e8132686b81922063d870c1d96064c018e652c4a02e4066f02b7f254c64156d36f0648c06ea069a41f81fc6f12811f819e2066e9756c1740dc8538046f8dac5f46c41d53b615318ac17e07206362a485c642a04196f4216c6d40069946063e0192813d7be6fe1a12a267a1fa1a94e6634065b9a0c6886d0dba55318ac101af81a6313b7bc1018f66fc2a01f8064985fd9e069d3918c8196c61ec818bc063a01b2714030c80017f542507712926f3fd066fc2ac2a45884d85849f0ee418fd943c61b0406bb062b41a321277e12ff1056f96ef068c061a06eb1c8245f9a9da945c85bc19bd01ae81a77062b01a31126660009760304199d85bddbb4800da97306a5f18ac1a97c64b045ec1a2b0b97438042e5d0a010b97528045d9b8d9fd9f45a859c19b501ac81a377db98972216a73a7b063866a065881b1ad03f818fa063a99b05ed3e158030626e22b04b400da87305ff418b1064fd1acd0669c5539179063bc18ed33b16101ac01a3575b907636063e19a85e54f818ae063a1c805a1bb9ce1eb818a2 (cond (Nat.blt j 14) 0x418714a10688cd702b4aa41969072065d54cd167326f6bb061a50949cc18ad361064ad3cc6ec0361d541875dc4b041a2d00db857048a0c34622f360366063b003ae55010eb8748048a13c2d5370ac1068c43ad50e010a5003fae1e010feb7480538c1a2db8ed95a042847f000065327052001b7407206f0618d1cd3941a210e55ab49eccdbc19633c187f3330619c1fc6dc9eca0659e54f70ac10107b136d0658438cd6ab060e4fd498da9418313af061f4cc4cd4192706dc81c01b4186147106da0186b5ef0619419a10eb8718046e402e1c48136febfda8a041ec3fadc60106cacbdc80792750658455f55a50075310046c254f706c1b7ed95a0407217a9365063fc192b064e42ec5b43b478cacc1a231a61a55a31f8062dc5e42dd0860122fb7ed94a0400628018a4246800739621a058901c46b402ed4e5067840069fc1b6306178183246206ce4183c5e000c320204183500c632705e065813085d5fd9cb06e59c01bdac878569878c187c36c001a7c7418f5061e42e1d4a0106ce4192e064f818e80b0069a4c24036615811c27f37291b666d06c6af1be5a35b1061e41c41ecda4dbc19a307c2720b06690658d2c5acc19f31ab57f5231b301bd02b9bd8582e3718e814712ee066cc19a917400c6527056c28f718a815a30774357ff72b42700ed986048a82ac5cdba12b029419ee1a6 0x419b201dec1abe750ecbad81e73bf376066cc42b5062c5ff52c51bd1a41a7b7e1a43dc2b041830420530875a43b041a67069bc1b4c95dcd58cdb8dc007783bc066c0dcc1ae02e81321e4060d8a0feb73804cb403190841060b0c942068f0db41ecdadbc818fc061f8da0ff007753b9065fd712f1e15235655693292ab063941b756b5009621604706a9198018344bc081a722bc10db418244b63fa0059d4bc010c40812b6001a6f2b9643c52b0499c076f36a2bf446ec1af7113f4a941b6f0093102041a7e63a060b92d86f41a380698298f70ac124076c06be41af4a64dc2b04d3b1065b4ebc19750668c4946dc1a313620097323041bccfca8018f04fc33c0699802a594c1061dcfbc7b9e85d8418710ed7438061ee992816e374dc62a04c90006aa002ea1c8187ba63a05decda61e994e81fc653290401e612867a4ee276001ba80f9064c42981b7e061ec28c18a1061dd89529c1a290667e73a3065dc18db85aec18b3061bc186736742b3e52794c336d1e52371270fa6794f947f4fb4a1275068d41a3d5e75e923a288c48ac8e48e018e5338063d42cd5533233539954dc2b04c38d3682800647e53a1065d43dc185afc186d429277062c4d94da41ba60a40a1061d5294187914193d00b8752043ae1d6016ce8d60feb7580400600f37e137d065c5d6b506184efc2801875064dc1ba207d)) (cond (Nat.blt j 16) 0x419407e70a34a10f43311018b7060d5fedfb4fa4183b060a50e41aab12a06acc19f9067ac2d419656f13b6749521a049a8edc1b96a96d01abe3280a03b087c654a0407be066e01b630a047e32e645e08a9806ca0a241bb006a90ed41aacb73dc2b045062ec18b17fb7f127e3a113426c2a2067841a33067d419e72201cec8ec02c6a4f186c11bf06581cd15b90c05881ab8339b7dc54a049801a2907477974dc52a042ec07b93291732253fb3fd3ff3b400b97360419f00678819ba069ca5cf70ac10bc3ac2ed1ba064f55a4ea41ab3063950f48f018bf7fd0707334ed0722f17af23a3752ae01ed81aea067a81e01b2000db8710403b2dc8147416e2203002e1ccc15613672e90648c1bb306006606b8d9fc18734fba97dc3b041a7c066f1bc81801ab087b743a04be40250c84100943250463aab7dc63a04d9037fa43406ad9fd32a5502414e36400669819e046c3a71070bf00d9751055d4bc0cc407aa066f81b2f0098731047d5f9def4db4482df19528157c3743a02c07a7066841b2c0694672f70098751047c803ae1d4106b88198b0628c1879060b5fd5f8dee4998032584c123c069b0da03ec9a419ec066f019ae73e0780eb72180475315773372b9a93c60b043f9b88024c40013c1ab1069fcba6a754868137a00dc527061f715281001a63374372064843e5bd4fc57e6df714a81 (cond (Nat.blt j 17) 0x419b7173445e4e914f40060801ba526c06b987067f818e406dbcfdc6e84942dc1bf206bb930e21770f419198fec1a22067d81a300967a2065d01968064c10c8cd93b16c96c0ce81afc06bd05ccce48a08a85c8ec419b6405e0e8d4f007ff3fa068bc6e4182126b3e23365b10ba7538041afaa7dc65a045c092252273ae75dc62a049fcaa4cd9fd8193201fec1ba00688499c1ae1ca973290419f80689018be06da4fc4025cc4c10b0009732504b0ba1b27fa063d818ec0628018362b9973c61b05c3b97b13f93310ba72180419f8067b16a0cb41af227b101aa476a5fa00eda74042b87fd895884a88197976d7b146906984ee48d4fa0021d518117a3b23717b20698807f31ad23fa92c60b045b85b0f9dce5086812b93b00094203041a2052c0854208045885847dc0067a1fb82c08e81a52b8e2c1936301a7c14f943063b0187606088ad8acea7194a81068945a4f8801a64303a406890031884c10f001fa819fe06dbca064c9ad02b08d81895e08b01f5ec81afa6b6062a94c84641b29067d050c5851c1ff8187a060c2a4f14ac14ff7295b90770790019fc7e82019302340aa57622a7b007b06be1ad018a8b87dc3b041b260ed870805e5419f04a62350953108054b41aaf00dc92404032484c1069c5ab56b42dc8a0ef818e1061ac182113f2ab3a712a71486815b6070061c81ae032a3bc 0x1063c8187e06efc53c6d0cbc187a381ab6069e9fe8025d50810dbcdcdc1b6b0f86213200854108041a6a7aa5fa42b0018672c1a77063069fc6c01bbc061dcacd2ac18ef1b106596a5f182c1061c81b623b3543972b04606acc1aa57f7009743004c8e50f18ac12f77b9561068e59dc03b6550157e06bc03b550e011b97b5673001860101a7c2ac701a784a4061f86ac18e806599588ffcbd58b81b34267539742a054e508681060a80060f41a63070bc1b2b641a754a1064ec187b061c4aa41931a97c61b04c84e062b018e4065893b0c92a5718ec13ff06cb49edd4f18ac162206cd8e9c8069e8236e066f86d92b81ae83b77fe192500060e4a951f4186d2fe061dc18e1064b41937064fdd7190a8106088031d48c100952120418e606b90ecc6c150f186c11ad3dd5318ac1010e5d4a813ee7fc00183127da9c654a04eb50812900060bc1bb4060dc6987a49ec1c2c0631241670dc7528041abc5fa069e8025c84017ef06ca4fc5e8c031d40c16ee439652a05fbc19330dc7438041a6a754c60b04031d09c13a509754380550f10ac100182506fdc1af33fc06bad80e71bf271302f01a2318183946b06d901a27067ec7b4300dc62404a94ee84f0fd81a70060f81b0006ea0032595c11bc12761e91df8196a064c8192a3384ee4a85b433c0f606bf819a83f7372068c84ef2550ca412fa229))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x13c98c19e7064cd3ace0ba7318069cf70ac10b546e4ed06a9d3bc1a7f63906df4f88c801aab63b06e94ca41b730dc7518041ae006bc0bd07c754319047e8fd54310905080021d510106ad4c57d4213bf14cc81a2b477066cd4ad0c5942c1061f019343aa46206b91192a5314ac10018a24e606ae81aea50bb81ae62aa063b96890cc5d9106b89094306af91f4fc81a28009752104cb802a0063531640b041a35066ccee40070ac8e1006c98c6588281235066e419254e106a9c72694e3069fd8bc1b79322069cd8b41b712fd06d9c1b39069ec1ab526ee973109041e8a065f9fe803b65d814760dc654805950c4241066a50f81ab52a1565539642a055e10a47068b81ab80a83fb001877063fd2ec1a7506a841aaf06bb492312e3009751105ed0fec1cb70ac0608019ea066e819be066e12a1d98eb2a57706c106a9454bb069dc1a6b6273aa06dc401d4c58127e2f91e70074312049ed5cd093250c42412ea06ac8fd40061c418f94b5069bc8acfd81cb2066d5d841a714b9067951fcda51e51f429c19b906aa4af4fd54f4eadebc0258c9c117013513613716b008a44c428866f5436071d43110d42063dd2cd2d41a6d06994e900061b81aa20a122815bd01c74435007531304014c408143212e5fa4200e42b842442f062f1eaaa5f18ec1069a40061a8890ad81981aa24ae1b3065a0193e (cond (Nat.blt j 20) 0x14720b9421806e79952810018ec065d139d4c01b2407e338067f019a2065a85dd9daa5710ec142506ed41bbd621477064c41b77571146fc6101b731c0063a818f21c1d018c197252e06c881f0cd81cba62a065b93064d81cb4064b16e01bec064c019b6067e819a03fb6ae6b037006ee01be057836c1be476953c42b0594b102c106dd01b24531c40b050dea7714e81319520a041b6d0018e4063a8196c52406e0ba75180549c1ae106bb41b2b07506394cbc3721d6012ae4a80d87518055a9dc63a04d2fa18fd91463481b6647006e98192c2136aa068981cf236d060a75dc2b050bc3ac1b3b4a4519420a051901bac6a266a628130064f019f6073c96b990b0c2c10764218040062ec18e30658c82f53d1bc19528544ff06b941b232753270688c19f70f1273294658828106cd85009754104031d50c1467063f819e8065b88d4183ca95c42b04d9170018b606bb81afe32249198fe9507082c15eb4323ef065941a6b4d1cd1d40062d0c80846806890193c78a813e81aaa4f806ac81abe06bf09b81b365ee5f00094211048ac89518c4067ec19ef0e926b749621a05065882813f500188f98025cc8417f106dd41abf008753604ff819f4381ce033b0019355c9e53cc1aaf4f106adc99c1b3563f06ea4cc83009431205094bc17980062ac18b3070e15062b49dd8e41b71265741b33 0x1001ce03fc001ce700a9603040072f0031d80c1001cf327e001ce22c1b710722ef066f42fc1b01ba106d957d49b01bb133610399bbc1c2b22c7bd0e7064dc1bad22e3e657d1cb94ef178cedf254c4241fc65109050d14ec8980061b01874009532104f888ac2dd506010709801d4408106e8edd770ec1b7dc65a041a65651c30b040064ac1b31068066cd5bc1b3506d8c1b730bd064b4ddc1cb352647b0605f74ba46536b1e13b2a4c424106b46007c06190186a06fc01ba287a643a055c4ae4ec076f346e54dc00250c8c1074e81d3e070981bba2a03a246c4e64e84ab06ea8a419520a07194c8241652c30b041bfb068f61d770ec1001923060f4192506ded5acaccea959c1b6b07506fa41b2d0618c1b3b36f065fd6a41cf9070bc1ce3068ac19b306fc72a54c241068f18cb142c11b14686e3a94d53b051901ba2419320a040063f81cab066995881b3646e4d7a90e01b280b02b836a37e06e98dbc7068b019385a4063b81a26631c50b04187997dc63a04182406b2ff3a20ed7418052d5d3718e812ec46333447d642c50b053bc006bf81ca5066813cc2a802a54d4106dfc0254c481c65310905195137506efca4a433553906bfc1b2d071f47a5afcda1b8699770ac1069ebf194824106ee50f81bf133c0ba6538043a994e014ad4f74e400fea65041b3006ac11b92b7f9948241)) (cond (Nat.blt j 22) 0x166466057253352a323b53dc2b046a8dc65a0763f196814b752f3b90fd8748054821d2a4ec1062f41d3100790fb01bb813e4be0ba5318043ad4c60132fa53dc2b07aff696812fe001a2d0dc9758040068ac3725d201001a2f0dc87480400689c37255201001a2b0dc85480400688c3725ce01001a270dc873804006894cf4006898371d4e010019fc0dc94380400688037210e01001a201ef0019f70dc9728040067d437254a010019f947d0019fa16b0019f10dc9318040067d43720c6010019ed00dca97040067ac0372a5410019e94350019ee00dcb80040067b00372a001001bb400dba7304006ea0036e5cc10019e800dc870040074849ec006e84036e9841001ba100db953040073f002ea14810019bf00dc754040066f40371d481001bad22e001d371b1001d36328001d3d2e7001d3c267001d6100b865704006e9802619441001ce500cba4304006eb80261d041001d2b00c9647040074a55980074c002a590c1001d2500c7647040074f0025d9141001d3a009764304006e84eec0065e803724d01001bac1f0001cfc00c9635040073e90b4007484fd000748002a58cc1001ba50098431040073d129c0073ecccc0073e802a588c1001cee00c8623040073b4031d89c1001ceb00c762304007488025d88c1001ba9009852104006e9c02610841001ba5009832104006ebc0261c441 (cond (Nat.blt j 23) 0x4ffc1a730fe073e41d3b1ad319650a04700c520304031480414220f57be26366907488ff8c65d4281077981aab00c3203054c41b76076f41cb4072901c76068990f4d8078def89e0a081c3e53543e3ea7e0075e93cc197c3e8007f41cf3931c20b040325cd411419ef2508c2859adfdc1c6b074bdfedcf714a81075913b43627a9d654a058cc007299e811b16fc0147dc2d41b71069fc1a79068d5aa57f4988fc81d695f997dc20a05fc919c1d2a0ed731805cf718a81007ccfec1e41ae917e281b7d3ee3f97211e5073a468836e50096527041af006a985d49e1dd12844f92a12d0011ffc1d2d074c4fe47c4806decfdc78c1ce706b9c5f0fb1bfd8e9a8c1c7706e9c9d4d90ccd6ac1aef17a531c20b041cea5ea06bd17b51fc3912902074f129c009ff41d2b5e506bf41ae5181b793ea6a3075f0fdcfd41a2327817a6fd63806e95a841c67071d56912e11ed1e41cbf001ae4141b783e96a2075ecfd8fd01a222771796fc6376a0071981ba42721ab1ee074a95c53b072a54ca411704a906ac81d3006ae12881afa6be5e9324079c038001d50d813b14b54b3072fd5f46946a56d81cbb00fc85d418b81e206b819f01c70072b81a3a07016f12e0a9077ec1cb4072901c74071a1be10e4dc10e0dc41c2a3ef079dc1b7a063f849c7a55b9fc81d2e06380cbc1c76124065815a41bac724666 0x15f377c533009b470758c1c83cc1ec1a615c1cf74b706af41e7e0ab060c403b695010ed5318041a6f0758c18294690ed831804318c65c8281421073bc1bd2a05901d23069cc1ce76b93f44a9060ac0063c818f0076a81d76061981824072b00441ce5074841d499c1ab70ed669060b59e018e966d731c20b0419f01a4067d8031c80c106c8c1d31076a41da713f061b6a1718ec16620ed4620ed8518048181cbb2673fb0c1db3008543405595ed800619c02550cc126751065c8281074bc04660e4ca97439054c01ca9076b58f400788c1afa075c81b701360619019e6074a01ae806ab03881da8061e2169d0e81007543305ee8fcdee02e5cc60107294cf819e5075b51cc7959a29d758ec12b2001950cc1a2b23706a9c2f5cd5563966863d066fc1af506b8c1ab9073f49ad9a6a7190a81075d8ff89ac255086013ca4201be00c5321040315084106406dac1b6106cdc25d4c6014f7a87ec5b0538159003b6a1814e6073d01cb6072a14942550c6011419bd52e081d7b219dc05e34f7a94c63b056fc1cfd17d002c98b9a63206ab8ab98f419b40a8062b81af206b816b19ad4fc1cf0072c81ca4719320a0419b952a117821d314ec1a94c53b056ec1cf9179008a01d744499800ad54562962d06b948ec1d6706aa6a7194e81532c20b07d94c82411ad6e6002a515397213488c19f70689c1cfb))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x107c806ac18ac438931c50b041de3481c25074e5e85be1bbd5f80073b81cf2073f82f0ab84d06981db412c1c1de6062b818ac062a81df85f7077891074e0306fe9d81bdc2ec1d3457d00d973304fbc1c2706cd41aeb4fe0b900ab04a84c82e97888d9ea85062a01de01a407790781d4b182c12401d0c9c10b3109b4207581cf01b3606cb1af16f4ba59dc598a80bc1480012712f00ca9330402a50d4126a2a70b56b46eba95c60b041af6064e10f81e63074b1cc6542c126a06194bfc2c42c81b3106c9dadc58cb91b989edafd69837150e01006dc2c4a8d2ac4a42074e41cfb6b15766b00ac002c12a86b001d90801572007542705307cb41c30126732a97dc1b041b215b22bf6212bc2e7071c41d2d6e776166a001cbe061e81db207388187c077801cee061f81de827e4a61241f60096537054e594a81073e9ea90f4e074c8bcc1bf072e06cb8025d4c0106f9c1b27537642a050ccaa8a532431760b043c0300c7425040074b5ca41be30ef282949dc3f4031c81c100c9720040325c1c100c9601041a35075bd0ed0e4025508c167f07b001fc9c43ddf95fedd0b182c167d6b4001f54f81cb3072fc9bc3d41921427078b01cf5072ed7d0afd4d01bbb4b9068bc007c26e06af83d01a62069c81d66601e7f073e12e02b08075e01d64073060c8182c0d1b04147286426072e82072c81cae (cond (Nat.blt j 26) 0x100c5423041cf76377215bc0628ee1f592c152e00816a405e8484bcc5e41d6b00974320597a4076801c3e06df9bfd81419f407882e3190e81b8dc43a07d90c42410608c02ee07f00c742305cc41bf10778d5f00243e871e62ec172063d93d43075901c6077e4a4201d01b6e066e01f705ff5ee078d81922531760b04c818e9fac00f81479018f41712ea4f21709743109056f25d318ec10ab07db01e32738b84c63b056c93d17ac1b695f51a506794006e91bb5bac1f3e003cc1f63077956d01e2508b945ac1c3977747d5f806d06e8c1f692f95e70758c1e352eb5ea003c8b905985a81d245d5070c01ba206dc01b66931c60b041f35076e41dbf062a5bd019650ae365069b41aa74ab4ad0a136a7729e812e647a47b5f5077d025d08601663661732c60b04031d0841a75c62b0499c1be2531c60b055b029d4c601431c60b0425d0c601081d387b82ee2ef077e800e713f6eb5e3075cc7dc1dfb0818bf07a2e00ad229076a40078a01dd6ec182c00adc1c23061f5cc7182c113c0e46e706dd06c01b3806d881d2e0cba80254c8c1074cdf8c1df9077dc1a656b307a078004e8389b941d6a274077a01d2c069881d3a068f04c02bc7a01df4074f9b9818f6121d318ec16686650a70768c88d4cb182c10af23b774002fc1dfd0aa6f9003073c01cf40be2b07626b6074d81dac6b2065d81f22 0x41a37663077bea1318ac1013518cc1bed072b41bbb00db873041dc8d88f01aba672b8da95a0598c1c3b201df706d9c466b46e73b076941eabb7da94a058b52a4361d0e01068a403c1db6073232238068981960063998c81e7c67ab7da95a041a2d068a41dad0d8543805d2e14e814f607a840298a81be4072901b3a0087216041a3706e22d23376026106ad402150981074d32a7d92c177ba87c62b06a17192c1075f41dbb064dc1a25079cc0086e40081ba5003075880081eba006c01b7a32a1380c1ba852807bad3a18801df0077881c7a06ac819be06cb9ceddd81e2207883f24c42410639c01360632220bb07ed41cb8068e81cb21ae06509ef17cd7f52801aa663e076c81da64b301552f701e73067fc1906b84d41881e3d0ba072c451ad071cc1bb306ea48ec7c93807941deb076f41dad075cd1a41b2f6af1846ee664062dd4061bcccc1db5069e4ba9d650c6817335fb07de1581d80036e1dc10788419f36f04ef5fc004c82dc1cae00dc620041baf1ee1a9452f01da96ab00d64250418a207afc1c6e2363225612e706c982e41dfa075b81ba41e01a47be00ca603056079b5e06dc55d419d0c6982c1076b837290e0172c33e009742305ce1ba495ad3e9f710e81a8dc43a041df2078a83ae0c6014ed65cfe0f710a81b8eda7a0690b182c106b814e21e908681062e57b0006fe8182a)) (cond (Nat.blt j 28) 0x402e1c401741900075062959d41c2f0738c1cef073c4282506ff42e81eb527927f077e59c4361d0a012002e1d081681bb7201df36a5550f81c7d6b307ab41981a716ad5bd081e23077d41de95bc5bf77d5b9002dc9f01bf83a07e615f077f01e2c066881a7407bb0007206fe41801f3e073b428210b607ac49ec1ce70709c1bfd681e6167a6100616a3201de706fdd4cd4d0dfdf94365c86012610d9742806a1718ac106cf00361d10106ec41df70d8421804197ca84c72b041ee5078941a6d001a81ac1bf2649d02bc1eaa06fd93078e914bc078d81c2067325e66e069896b9a919a81c24699f01a7a077f81e2e073909b8025d49c1009753704025d514177106bf41b7907b85e89aa1992e36a4e81b7da93a041817079fdee41a3f0698d6bd6b82e0c4201081b7a075c01e2a78006406bcd2f1de940018829c1ea2259881bf406fa81f2f26600ca95505a85df4365486010b95218040365d501060b8186c67b181e2c077b81de07b2719540a05ea8fdbf29502415a657387a543a04196f063d5e8c1eb101a06f881f271f163a06fb01cb4072d81fea06df01b6e4bd520077faa1f196c16767ad077a434a5074d40601bee072918e01cb206da01bea07d23c26227440dd41a3e076e81dae181d3406db01828077f07d9dd32a7d96c1b8d954a042e550a017a9401db9065a418ef07aac1d6b (cond (Nat.blt j 29) 0x5bcc1bfc074d81abc6ab7246ac6e453552d06fd01e28074c000af0f6181e27074bc032a5d41071b15c8ef81bf407bb29cf18ac1b8da73a041ee606ae95c41c646a9061a01ae00b97218041d3906fe40403c46076914f8442153207b9026a506ad81d30062a01bfc071a81abe064e00076943061a54b837194a013a96e76fc06ff01de0078e9bf81d3673c6f40658800aa073fc1c3f070d4ba8b9c9c5b981bed06ef41e69182e1d0a01079b01bba06589f91ba41dbe06af000a80a0ccb07ea4032988c10eb2aa2b007ac0015084417ba072c59f81ea36e2079941e350789ee36a5e816a1076b9a80507dd41cfa070e8b881b7627906ee81bb67367e86e5072d83715060106adc2e1efe1f710a810726f26b4066d217710a8107bbdbd01aa1001fc1eaa6790a0b0394a90aa9bb5bc89cd9edac8ed9cc96a81e38276063a9bcc1c38074a81aa000a9403041eed06edc19b16e06ef87da62a04007d0e2070959f41b01cf7070dc1c2f3548c1eb5068fc1aaf06a9dfcd9e19d8df1bbc926e560078f41df306ebdaf83076cc1bb3076a41ab10798f257d92c10762207f006ec01dc1a81e6c001eca943809fc1c2306a2d9ec1c2d52107acc1aa56746ed1c19af07bc41a7d078d41c3506ab59d89b14f81df1069d56a01cf506eaee3718a8100b8214041bf507ae53c9a9edf719281065079903b2a1e01 0x107cf85b47ee1f714e81062fc0079e8192a541960b05fe400ef060ac4d4ff81e6606e993fc1f2e07c8819e80729aa7190e8107fc403298cc1067a01c7c2b8141e3827c2f806bc12dc021d0d810669e1f729281060c290f18ac14e60679c183d064ac1a37060b418277f0003ac1fec12f07ca8bb81b9a601d60072801c763280f42b249c9c1eb807aa81e7a079b019c1bfc53672b10906094c901b7c06e881ba0008732605ba1bc98818b4f1e9067f419a3060941f3f068d5950c8241003984b0bacbc401508481077881bb606fa818b2062d002950941728b8da54a057ddbc819f884dc52a041f396f906b9400e3401c6e29bfdf079c819836f40b272206da8182f6e162c87da93a0400e1381c6c21bf5d079881c762b5401909c4494b90ba8bd847200c6a1ce82cc1b6e067d9cc1fdc1f3a87da94a05af1aec00bf2f46fe079981e7226fb85c62b04b071a456fa68d0611222e12e785da93a041f2873576d3f76217f387da95a06176a52815ed720067b96941f30002dc7074bcbe81c6f25d0fe2bd2e3078bca57b3e757c07bd448cba74c62b04bb8da74a04193707bbdb94d881abb7ee06fe44901e6fb8da75a05badba01ab884da73a041f2f0ed84180419ea06cc9cb81ba20698800d70f82b72bd7e2061c54e40190848107ba9ab56fdb816f5ba01ab407cb01f28067a019e672c5e55bc6a8))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1079a01f221360217699281158a9af01c700799818b207c804d0013817e07de41ef5073ed69699718ac1377076c81c2e076c1acc1de087da65a05ae4197b6b77e975da64a0699318ac1001ac1ea2068f01fa007ab81a3e07ea01ee4073c17d823255f75c1cea72f0629818ee1e507bc02a0a2c013107b8d7d41cef072e42901db106a07fa81ea1068ede981f7f07ab41a3d07e9d218286e07b9c2e950e011e21e372d5f546c071d81ed085da74a0418686216f307ba695318ac1767064981dfa46854da72a04006507aa01a3807e88d07ba97c01cea07f076b01e7c068d81f7a17346c0095430041ee506190b071c41e630074325048063982817c035ef0b9753805c986f001290a0b1d9f2a5d5241722071df29950241fc654090436994a01062880123076072ec1cb106185d883c51dc1931a75c64b040121060e4eb81b019a3003fc4801cc1da033400543250550dd8ac1061c82e9d5201a97c54b045ac60c18340670da743804197d06cdcea1bd8183473a07ad519000f90a2ec1c60ca74109042e9d0a01003d82e9d06010b974180418018b11610728c1e2da7c654a0400f3060c01f27067a4207cc41ea5067066003cc4e4182f07c9819ec072807e41ff61c19ee075b0ccc1d6a2c1e3e2f8422523079d81e6a07cc81bac06ea89ec507db81f6a07d99c941a281f27b007bb8db83432 (cond (Nat.blt j 32) 0x1062b01e6a1569dbc4196a074a01e725e2005d85c82841fa90622c2b01eef069fc1fe937f3d9801efd7b546d3230a1dc3c0928e8cc581ef77723521ba07ed53e9de81e69202062ac2f845a66f0063b41d2713f5e1079c401750a006139536a4e810678418251b807ecc1ce3077dd6fddb12f11c81f39077a41ca9070f4016f1710a907bb01a7c07f98df1f4c1ef476f281ebc069e01fb00a1d03b41cee0bb2dd3698a810eca73804193e073f9ce994a81079ac016b16d2fc0a507ba01e81a7807f8828700e92150e98ac10dca548041fa064025cc9c137563607bcdead18ddc01e3f379543862b053bc1a8b07bb1d9c2e9d0e01062c41e7f064dc4cc187f0b274da52a0418e0579005a05981f81eb507307ded4201ebd7f61028690e21ac07e9c1f23074a56cd00dfe4cf41df3074841cff072e5b89176c6e975da62a0401661640a19c1c5297da93a041ec1eb207de0507ae9fccc07c801eae069a81fa207d90bc86a5cfc46e4065f21f7296814a1061fd7062b81efb501e79061e836950e014ea064c018b1062b818b0004f8581cf02863341d7507807abc1f753802a5cd4107ad9fbd2ec1ff7069a1ecc1eaa06998da8025d50c1067dd8a5c061edcb81f2307bcc1c736b3764062b85076dc3079ac1c6510197f75da42a0418b66e0004f8a07407fd01eab06995ec13958b418740a4001c72 0x41dee201be00a0d01af232e0d87418061f298a8187ca63a041ea9fa63209041c3e417320a043610420101b07bec1d2d3e133619207e8c1ea5629070dc016b7e4076b8d0a0a80065a5907be41d2b0a2a01d3f067a41dff06fd47e81ff53bf0a58c1ebd0064213041ee007b901c200087426041ea1067d6df610e81069b00298c94100a6525041f2407b99d6e98e81141ffd0608c1baf0cca401f3481ef2075881a3406bd818313af06180a07be81d38067881d243b23b87fe7ad6e106b801c2e06b881a6807ff0282406eb81bb032832d7e42057bc07b901ebe0ae85ca64a04029951417f2b8ca65a04007bd01ef6b8ca64a05adbe990ca41064d802c1eeb073f613298a816b1079d0193400907ba41cfb0a1e01d2f066e41d39068acdd07a8ea4ebc5d0283c7f57a40ed872805b91ade1d6e92c187ba65a041c2287ba62a041baf06ad56cc1a3b079bddf01ff707ac69950ca41064c0192e7ec06bb25771928154dc62a052d52d800b40a0d01ee709df1af41c2f06a8c18b8005f42cc1ee633707bd8287e0a806a981ff006958a07c063b819ea060b81a02181eb224017c17a07dec2f61f6992815751fe074a0196646787a654a07d950c641005e02b8282e07b9428c1a7f7ea0c0361d44107bc01aa007fa8e81066107bf9ed8c9028780f128b0760635c1ef87734c1faa306ec1fb60619c18a9)) (cond (Nat.blt j 34) 0x140ef81d7b449a90a41b390a1ed08444e2060801874066cc1f81b6f0a1c41b6d501ef3541daf068e41abf067b50bfe9950a41061061c029740a0a03e8c55082811419723796a00099d0981b360a1e0d3bb0a607d981d78381dac068d81abc076d81aa83fe067a8286207cc80190c9c1543642b0418b206da8dd8286c2b10f6975ca4b065f29968177e1403e99141fa65409041f20075aa5f290a8116f00507e07cf81d70067881e6e066a819a80ed973805fce5f718a81654ca0b045ac1d65001e81f3a079a81cb6439076a81a7c075b1936e10282c070a03074e81f261a387ca64a040141e01f38076a01a7a5c0361cd010a0a41c257330669c506f07cf4607cfc1d693fd1a80608469c1ac1bed00a642507e9908241201ebf1ae071dc04dcc019a40d87318041ac1f39b8d873a041f3a07207cc81e62072b81d643f8420b84c62b041dfd073e4536c0d843180419c1eba071c90dd886811a87e7317420a041be400c729065f4d841941b41f2d078f41ca942c075cc19fd074fc8b8fb4fcc1beb06cb428630a0e41aff54b873a06d361ce8133b07db41fbfb5d873a0402e104810a0b41c69fa65329041eb287ca65a0617298a810d87528040361d5010d85218041d2101a07ca81881f22075a019f2075c81a64074d088c1ffe3e23e83bf06ef01b26061c18a8293e07fe018617ff441972289 (cond (Nat.blt j 35) 0x107ed850a2c81f762f7003a41fa907ae41d254a8076ec1a2d72b0769ceec292a681c01ded0798d1bc2a2252dd328ac100b9746053b887e257085b973a041fb20b85108041873068ac1ce300b874404186e101eb6067b81f2e94ca62a041fa5f298a813bb3b2061cc1b6e0718028b8001a01de5467767768062dc187306db41c3f0a2dc00e007e801df006b890e01d908201060d829f807abc1cfb47e076c41a23721075f4b1fd1310eb9738041941de207a901c7a464072907062b4ff86067c019ea067a019ec00ed75405d8c18ae95dc62a04186a7280ed954805a882e83fae120156e29c8428aa002e41f79079fc1dab067f44add4f286c13f67c1dbc071d01c7e0629ceb91994dd886810a6e4808742080429ef07a981cf24756f8075d002e5d5011f30a6850ec1eff06e74ca62a041be57298a8106ab418613a16ff0a554ca62a041faa2b584b973a05be028a10173e50b007dc01de006ac90a01da2067d01db6069809c50c10d81c2606d801ae66028a22d3a41827061ec19ba0a5701b7614806a7ac10e88bfa5d7192c10621217aa537421a0404330708c2b41f6d076cc1a3d06b8d43e2075fd526e42d06cf4287f076f41aaf425213981824061e019b70a200654330440667a80075423041b6f0a1941b710a1cd607bd57973c62b05a8cdc81975062dc47f5002a41f69076e41aab 0x1077ec50e30ca65480480790659028e207f3f0062801a6e07fd0197542507be12b81d462b107dc81c6406599c8419a1543621b0616e50e81067c50a418220a3b9db17842801871001d81972065850884941fe5078ac1ab52e60a38456ed078d41b27064cc2b01e2907bd52ac3c8c07dbc1d230ee43c621a05bf4da019b6067bcaf9d0b282c1065c41ead0a0ee17710e8107b0a3a81f02ec28a2001c84841fe1077cc1a650789c1e313f3381fc2806761974c62b065f295281066c41faf0a18c21d50a010a107fa65fa4b041de707df47b41fc00fc07ef01e763ee247077b81ec606980da801d50c01101a6107fcc1ac28eb0f8072c4187007ddd5d8706894193cfa6520904c5d4828100500975350428e10f707edc1e713e9975ca2b041de807547306707d077f01aa611edd30a2a81c7c061ac1f72061b10dd48681067fc18b80ae06ed400f407ed01de6068e0d891c41941ec1df807b901d304b347a736166076c8a141fe0062881a3a00b87340500a29c187d075ed350b067f418e8075f5cc7282c13f806d820f298a8133507cec1cef003c01fb0077881a34079a8f8818458860668a5d328ac172f062990c41ebf074ad2b91f402e1d50185b974a041a3373907f95509d82c17040a2f0be85a4182a00ef5c0eb07eac1dfb06bb518c1ebb0749d2a81dbd068bc1dab1e072c068c65f299281)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1070d81fa207dd81964006ca943290419a20a0901da407cd00081a7900307af80093b404e63214e01600a0801f30079c01e32075f01b620e70b1060065b818b7201a72069b01a6a06ed018b253906cf828ee106141dee063f41aa60a0b030a4a82928060b5b060a80250c9c1067941df10a4d419f1062e1bb9bb0013e07ff81e300e5181a68062c01f2e075e81a6a2ff794dc3b65ca01077ac18fa06a8c28350ed9748043b65d601079841aeb0a3ddc8c18b05b606b9c18b1069b41e6b06cf41969062c82b13841968060e58d019e0062f1e077ac1fed00953250419ec35ba4292a6e7062cc013907fe41e3f06ba4be828f565c8418ae078ac1a7d4b91d08c025d0d011be97ca63a042ba5f194e810074323043e0292b0f906f9d7881d6f063b25d718ec10b30a3f83b4013307fcc1e3906b8cbd028ef4dbec2912e49062b0187a0a4a4412000a6535043afe9950e4107dec3d028ab57418196900bc52c062ef3f84b6062a42926066d829200a10b746513007fc01e220a5fc28ec06b883a818e6066d01a760a0a212e98e8184b953a043c43e81f78571549621a0419653fb415320a0418b0004ac1feb078ec1b2d2c193907c0b246007bec1d67077f52c428fd0628c1967069c428e507fdc288fcc7103943066f41dbd07edc1fbd67106cdce19d72992810a3c90841937002c10f84a41fe9 (cond (Nat.blt j 38) 0x41f2407bb01dea072f01c24076a97b41a230648c2968070e01c3a5be0a680297a067881eae068c09cc1a2e84dc63a041f98cb282c100287946f3f1974ca3b04286607ba000633200a5b4297724287746d00b9752042874081c6a1c4079d81a7c0a19167e30018c1841ba506d8c1eb307e9c1f2d0a18c1df7a97c42b049c80066c84079cd50a186df699281ca9742905ef9dd0282901d066bc1abe0b507be0282a0b045dcca8c07029610a59ca00b54340429643e14380a5b8299120286606ad87071881bb0060f0509017106af01aac07bd819683c196700bddc17eb5da64a0419660a3a01a7c063d802e1448107f841ef9075dc02f3641ef6069c14801fe0067c4058bc81b7506ddc9069bc05c2a3406de01b3607cd81ea6070c02836060d819ee00bc0293f07f0a4f401d50c413b94300a598293a4b006fe040669419a285a643a042a3106dd41b332c1ea707ccc1ea307b942921076941c2b070b4283306acd5f41be9060cc2935067d3298c824101240bb01f216f0070dc1ba507beee17712c10a68c193c064eff190ca41643ca2b041a6607ba05c41aaeca643290402cb9c293e0639019a8066e41aa60a49828366f706fc01b7c10197a0c19e50e886c11c1fa9070f40241b68101ff4001b6b06ca41e7907bcc2829a93c42b040181b65066d02a275a0067e41ef72f0070b40190c4c1 0x10a6c029b83419a507dc09d029b607db81eee06ba82836241dec43285d973a0419e485d974a05b9d76791b0002a42b029b52c28e92819a207db41eed2002e5d0810a3995809c001d904815360a8c818781a600db87604be02b81aea06ae0036e14c107d9c282f0779c1de5547621a046ac2938065d7f190424133d0045314b00a38829ae526875ca3b072a5d4e4107c9028a200cf02ae50a59c29ab601b21101c6f56356207ca41c2106fec1f27069a41f7707dd402a4c841a65c32b041ded225064e4033a07f698081ee206b80193a5f20a0981f3e068dc03386570ab84193e009752305306bf0287c24553e07ea01bf666107c882abc07fa01f70077b836988601a95c32b041a74a62c30b0429295f4001dccd4ccc50aaf019392029ae3c1af80a1e144829a00a5d81c68071a81a3e066b81a3c066bc9e445fb067c02b72a4c8241fc6320904194296406ab81c2c001d8cc01ffd0a0841abb06ab47b0187f00cbc19a01029aa2c1af440e0a5f14f01cfc071f81f3207da01ff007f901bee0648d0f41c66068e819aa068e217698e810a8a63c21b0419ea06190007132d07020287134b009743504025d0cc10a5dc1ec19280054323041f7007db81ac031cc84153407cb41c77007543204fc4021d51410a9a41bbb07cfc1fef0649c1fe707eec287506f94186a06b94006b0691840a5d01f7a)) (cond (Nat.blt j 40) 0x41b25001de207ed028a6138067bc1daa073b01cf6065941ffa003a4e991e41882927061ac292106417b0a7ec1de10a29419ac137069b04cf2994824162c27006c88014e8c39c1fab2f600754350729d50e412a4007532304bb429f67210a3f05d800e60e40e30aca429ed0654ef2ab06206698707fd41f7f07d9c1e65074dc4c01d39071fc1e23066f029e30605040d854180419b3067ec4fc1f65cf28ac11e70038c3803841895e0aa1a101ff207df01d34079881e204ec074d82b267c19a312d066e5d45907282c107d8c1c7b0a7944d41cb30a90a60a5bed771928100de82f42f9f2a5060fc28fd0a7a428bf06cfde07e841f69066d829e107eed51569c286d0a0c41ce907df46c5a417620a04283a6ab344c81cb0077d028e8063801b41b38317620a061f698e810638800bc3760b93750a795b0a3e428bb68e0e1441eff07d9429bd060f01ff507aecba01b3b57100764220429e21c28620a1981af21e61a553297da62a0419e5f698e8185ba63a04b9c19ed0728c28e10a0f429edb8da64a041d740668019a884da72a0400b20b337136e36f0a2d0a07be140a3c81f3e0a6d829be4c19ab07dd81b34060d029bc1a63c1df2438067acad61769ce8108475e0a20a6841aeb071a400b067f0054102044944b400ae0a3b8af49d9dcc6d329cc42416ea43d002b02bc2b4407bc8e0a3b01f38 (cond (Nat.blt j 41) 0x4b06cfc1bfe069802aa50a4e02544001c7f87b954a044b52dc03ec12e1303ea0a5841af500da972042a3e06cef29950e4100654350418fb0678821660a2e828b4067941b641803e606bbc2a3b06ae01aac067917cc287d07fac1d3507fa41a3f541620b0419610a29819b506a88193475da63a0418fb0b80049db8c60018c4a01ab419b0a3e45841af90a2bc28b306db49cdfd003e112706e9829265ac07fb81f7406ef9607dc01dfc0a1881fea07e80297257e07ad81da6071b81a7422f0798a99314ac1066fc2e990e010ee26766b066f1ad81aa101f3be12406e8d50acb42a250a48c0150c9c1071e01d20066a41aaf14296e060a830da6538041fbf06ce57a428a9663060e81aaf06cb0022d5c28ac06ab81b2b06a881839a65c21b041d290a0b400e02bd06bc028ec003ecedc293b061f41d029391828fd06df4ca953419f4ca975290419f50c29bc073e81cfc0a7d82a2c737ca7432905044c84058ed4435fb828b406cc819bab7da65a0400f90f7503d81bc29345220a0a01fb207cf81e7806fa05073e00194c941653ca2b0445fe0689019b60a4b001d4c8411a54c00f50f20f3061d13f81fae075a02824079d07996842a241e5069d44801dea2b136448019484c1067a92844f84ec19b4652ca0b0419a8003bc283106ea41ef707ed4c86a5f14ac100b3aaca6532905f8836995201 0x1069f0283e3ed0064211041c7307a94042d069fc1fe606eaa1e990a81fc6420907f1950a41075420804016c0a9428069ec2801861281ba5005ac1c1263044296c082a7e066905a419c1cba0650a5c81b79069e800c5074ec0082a68002941d250738c0314c8c10a0f000a316842216606b121301be70a59c1983063b470ae941ef70a3bc28f30f30a28c1b7f27306ffd6fdd2e98e811780759829a20a5f01b41a74010810842841a4a06f94296562d0a0941ded077941d6f0a08c1a210a0e428290a2d56f41934072fc1bfd06cade07595926e36996812ea0a5e8196f17717653fa63c20b0429a7549630a04016007d3fc6e407a841aae064d098429f90ada419ea06eec1fa50a98d4f0297736a174141d6184a653a041bf807ea8282484da63a0698f14ac1004f01e4fe01c29070060c41c2b06dd4013d07813b0a1b01ff607ef81fa207af01dae073d81c2c077e9afc1d3c0a9b819c3d81d2c070a01a6a06aa48f02972067c85bc19e706798007713c13a7da0a9ac80a1ac1ff507eac1fa107db41ebb076b550f28ac1071f01c2a62a067cc1e762f753657c11bd41cb0066dcca8206cb098c292a06aa05f15b0013a076ac1eb91ab749652a055a819c187106b981b63004d89d05c40319504123006b8c1a610d875380400701330085431042a635d20a4cc1bb3396f002194d810a8c8282e))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x45e090a6ecdbc2a270638c2975069f01c3b33900ba752041ae763d069941a221029a40659b2a550a41064fc2a290778e54f086c10a3980472759642a05d6990a81072d428290a3e4287f62d653c40b04181bdc00680a8ac1ae00c19ef0a38c286d0a08d9073d49c5fe579590b282c106c8000691b0101982a29075fc021d50c100b8751047d5443d0699c2b22069946006b43a86bc18c2a26008754105fb82dd50e01442aff0a6c81ca00c1c78069881a67066a21ee54e815a60a6ac28bb0a1941f2b077f41ee701194241c0a1901be2070a988952e50069c6a46a91901ab6079f41ab1007542404297230b8443b80076212041fb10075212041f240a4b829600a2d81bbe33d07098cec006ac8296f101c2565ca64a0428b407fd01f28073981af25b62660a5901c7c26497dc42a041bef267010f41aaf0a5b0282007ed0032991c10a6842963101aef0a7b4580293f071df197f12c197da42a041bbb263010e55630071f84f01ff20a1a029ea32406298a017d01ffb078fcc0799d7d41cbf071f4ae01fed0a19c1bfd24017b17d17c06fd81aaa0c1bfc0a2b0283607fb01efc07be995328ac1072f41a7806a8c1e652a4005e41aa806fd01ff8381d780a7a16b819a01e800b873204032e1c010a9b029e2078f81aea0a4c801d48401069d060772a432cca654290699710ac10a484c5d50281 (cond (Nat.blt j 44) 0x42a41ce0481901a30267069c95e40319098106ee020a7cc29230a2b41f7707994197f065e401f112e1f3101bea081b3f068c01a7b070e0297a01ae029630a2c42975067a01a28068b01a2f4c01ef1ee1f14ab2418d7f02941a6e0ac982a225f81ad0a88040dc64380420a7bc1c6f0a2c42929065b81970065bc1fef2e1065ec29770a5ec1c2707294a7e3007bc7b028fe0a2a0282007db81e641b12e0065b801291eb0a20a994e0afbcdfd4e97d429ff181801a6b085430805a8029b6065e01bbe0c29ec0a3f028a6743ca0b048f4196b007a12942b200aea06b028ac065a801d90c812bb1bb0a5d41c21071fc47bd0049128c799b07d0a98090afa81a660af901af52051840a7e8de82bf4535753ca2b0418bb0a6c428a106ffc1c2f065cc1bb90a79c1c673c6a428a9071ec19677bb2b954da62a0429720078c1f11f81e8500b9756042e550e010a8ec1af06664c19ff102be50a1841a614429e30718cddc2a2f063ac297d06a9027fa069b81a2b3429ad065bcb065a42a33077b4c0a3c400fe06cbd4bc1dec0a2c8293e068b81b22006fd1e81e03f51f01d91067f42a390086541042be20a0f81a3e5650abd85f47074c8e0a7806f4dd02a2c063a0297a06a841e6e0a590652d753921b05d4e98ac175b943a0428ad067e0287b073f41a29a6431090404741b90722c1c02a330a0e419f7 0x41ca46b10b0901b2b7e507680806b881caa13f0a4e82b3a653ca0b041e290089c8a4d0a8c81ca26af0b0881af706ca5af040a4e028e207ea01e7a07da01b26541ca0b05d07282c10f1067e41d7c002f4891380a0a8bc1c7f06c9c1beb06bedab02bff06bd01b260729450dbb41e2f0a38c29a167d06eac2e995201136075e84981e2406af01b2707df0022213f202a2d071f5aa82bfd06c941b2407afc1eb706ce020f80788c1d790accc1abb13800706cdc1b2413412976206c9c2a3e06d912d000b92204bc072842a21182a2b071ec1b2306f9c1af706cc41b2229ef01ab706be801950c410a7c82a3e06ba840c2b3006c8c7c88e81c62070e029ac06bca13698a81002d87fc1c7e0a7f81ebc0acc01dee067b42f81c600a69804b91fc0b5082a27071dc1af36a40afdc1aff0a6ac296f0a2f41e2723706ae419ee0a5b419ec06cbc1ded012dc7ec2c42a74069e87742bfe06f3ec06c068e1514d068c896c1aa711b902c2a0a5b828bc07a801e6e0789828ba0a5f81b302e00a39828b60a5e19d1d52486c1070981cfb071ec1b3b0f87e8067e729904241007e07e81a42b81a770a9c5a0afeca19806a9120dc65380403194981068cc02150c810693e6065f019a20a78020a7d81aef0a9881b640a4f81cf67ac0a4e81c2107eb0192f0029250a1941f77074dc1ab6060007d47ccd141a2a)) (cond (Nat.blt j 46) 0x1142a7706ff82a650aac41bb20c2065b45cc197e073941efd7ec06bc01a6606c981c7006bb87a8bfdf8c80a4bc1bb30759403cf9c306dcdee028a8005fce4fe34197c07dfc2aef07bec1eff0a2dc1c7b6f5875a64b041bb07e906bb41a63071b41aeb2fc070e83cc017d23f309813f01efd181ce10a985cc428b93f50678cfcc5b56b8bac187c06dd83614c601069ed7b8ad01b711fa22206088ccf190c4241ca64209043bc36990e01071d4023d4f71c5e08e81cbc0a8f01ff20a79029e80a6801c7e071d01d3c06dadbd0efcc9d6a41baa3ee0aaa0fc000828b90030aac80082b6f0030f0078a8009bc406c2013c08d88cc1b24102a67066dc1b2c0dc946c029bd07ed41c77071b4296506dac2a35072d4296f0a784283385da62a041b22008c4206ca82a65601b220a7841ea51ae0a3b428f50a8cc04ed2315c2a3c072b1ae42c2c06ccc56fa07a901e3c0a3c028ec0a6881cb211fb41da816616406baa997082c1078c428330b843080400e722e0828ef2140a8e41ca906cc41bf506c944901b3c06b941a654c8d000e622d22f4e91d30a8e01ca806cc01bf406c901b3e06cbc40a8801b3b06be01ae4082a2e072b81b270a9b1106cc49a029b60a6e81c7007199006c80022e0d206bf01b2e0a4f4283f07eb41f6d07da41b2b66fa65410904c98016722a401ee706d802e14c20107af82a34 (cond (Nat.blt j 47) 0x10754108043e92d01b6c06ab81fe207ad82e41aa943506ab41be107ee00587b4d06dc86f418ec0abbc2ae30803512c1e0f07b2af414168581aaf074a82aba85ba64a04a8e993086c106be81eb206ab01b39072e4200907708406af4d9c2afd0f500c60031080c100a0a190029500c4213040201fa50080749801c2aa5007076900241b81fad0096fa00b0a7c402829fc00a0a4e4028296800a53906ce402840a2b002c29fd00b5350a4e002df0096524040241ea100807ba001c1ef90060a4d001429e50040a88000c2c7f002738009c06ada26e07cac1f2714297f0a4a428bf07fbc1db107eadac43066a01bbd37806dde1d7292c17f50ada01c7933c1ac0a2c99d81b7d06eec1b7f06be42f4ca001a926e26b609b030a5f41fed0a2f4292707c941f2973d67f5fb08dd81b7532b3ff2f706e88e06aa0b841b7e2bf0bc360009b06a09a9526b4c28bc076b9c90297c07fa91f16e41f3606ef0ff8532a06aa01b220e8009b1499626a1a7549a41f270a9ac1ceb182062d428210a7cc29f70a79c29af072b41ca70728c1d6b06de81b7106ee4182832f0aaec6cc18f347b0a1d404d5268441f22141b7206a9825d50a01073a42a6973907e9438cdc91e4306edc1f330aad4361c860106d8439003428bd0ea06c8401a2301ce607c88b07e882076e828bc0e906c800403f0b1a107c84a07e842af1 0x10020c1b510ae4092a600306207bac00cb881a640031c1afe00307120ed000c707036b0040a906b88010af51c40142b2800606b0c88401d8251c001970a5f4018ae002e5cc810042b66660036e90020ac8800c500207d06bc0016b07c2d107d3d5c0181038185a07e5cd07a841e2706f981bbb))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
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
