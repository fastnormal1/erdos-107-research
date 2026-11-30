import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,false)],[(3567,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004901d94c201004881d948201004801d9442010019003fb70410042403fb6d0100000027c17c03b72d4101d00edca504000000df0403fb648101800edc950401c0372a541001dc03eea541001d4036ea441001cde00cba910400bc00ca9800403003b71d41002fc03261d41002f403261cc1002ec03261c4100400edc65040000005f0403b718c100f24032e984100a00dc9650400a100eb96304007f00db96104007d14032e59410022c007a000008f04032e58c1001dd400ba9670400c02ea188100b07300b98610402c0325d84100906f00b976104007000a876304006e00a876104006c078009876504006a076009876304000000cf0402ea54c1001a802a61481001bc0261d5c1001b40261d541001ac0261d4c101a00b965304006000a98420400650098747040063009874504006100987430404002e591410018801d951810018001d9508101200a98320405c0261cdc101500987350404c0261ccc10000001bc100b9635040000000f04021d8dc10100076532040000003f0402a608810060098727040100261c94100000007c100987230401001d948810000000bc1007651204068030c84c101800732130405801cc8441014006321504048018c84c1010006321104038014c854100c005321304028014c8441008004321504018010c84c1004004321104000000bf0400c840c1 (cond (Nat.blt j 2) 0x1edc63090402221aacb9630904017aedc5309040178edc43090401a4cb94309040174edc6209040172edc52090401b3065cba910904016eedc710904016cedc61090401f0eb961090401ee176cb96109040166edc5109040164edc4109040162edc3109040235fe32109040233f632109040231e63210904022fc63210904022de53210904022b6532109040229f432109040227e432109040225643210904022354321090400c3b40372e881003b03c43fb6ea010020f7003a43b83fb6e6010030e600dcb820400e50ea0fedb880400e80feda880400be0feba880400e40fed9880400ba0feb9880400c2e80372dc81002e42f83fb6de01002f03fb69e01002c83fae9e01002e03fb65e01002d83fb61e010020f5002b82cc3fb6da010030ab00dcb520400aa0af0fedb580400ad0feda580400a30feba580400a90fed9580400a70fed8580400c1fc0372d081001f828c3fb6d201001e43fae9201005982a61520100307700dcb3204007607b0fedb380400710feba380400770fed93804013c0a985380401660a7653804016407654380400c1a40372c881001a01b43fb6ca010018c3fae8a01001843fae0a01004b82a614a01004b02a610a01004d81d950a01004d01d94ca01003640372c481018743fb6c6010130feba180401200a9821804012a0765218040343fae8201004981d950201 0x1cb964190402be1a6cb8641904033133d98764190402a6edc93190402e717bdba93190402e5177cba93190402a0edc63190402ae173cba63190403222aacb963190402ae176cb8631904032132d9876319040276edc43190402a2cb94319040272edc9219040270edc8219040323c98721904026cedc621904027a13fcba62190402ee276cb9621904027a162cb862190402ed2f99876219040262edc5219040260edc42190402f39874219040331fec321904032f23aedc321904032d12dcba321904032bed93219040329fc93219040327260cb93219040325ca83219040323c983219040321c9732190402ff2bf98732190402fdfe632190402fbed632190402f9ec632190402f7dc632190402f52a6b9632190402f3fe532190402f1ec532190402efdc532190402ed12fcb532190402ebc9532190402e998532190402e7e6532190402e5c6532190402e3fe432190402e1ed432190402bfec432190402bddc432190402bbc9432190402b998432190402b797432190402b587432190402b3e6432190402b1c6432190402afe5432190402adc5432190402ab65432190401e11b4edc96090401f50a7cba96090402390accb87609040237ca87609040235261d98760904023323fc9876090401a8edc650904022c1b4cb965090401a4edc64090402281b0cb964090401a0edc540904017e)) (cond (Nat.blt j 4) 0x1469dc9876904008ee0008adc04394653becb9876904037f3aeedca9590403acedca8590403aaedca7590403b53a8edc96590403e927bcba96590403b13a4edc96490403e5277cba964904042927ccb87649040427ca87649040425431d98764904042342fc987649040378edc954904026bcba8549040429c987549040372edc65490403f637ecb965490403a226acb8654904037936cedc96390403ad23fcba96390403f1264cb876390403efca876390403ed3f9d9876390403eb3f7c987639040360edc95390403a1233cba953904033cedc85390403efc987539040338edc65390403bc364cb96539040368230cb86539040370c986539040330edc9439040371223cba943904032cedc84390403bfc987439040328edc64390403aceb964390403aa332cb964390403361fecb86439040320edc54390403b398754390403292fcedc962904033d1efcba96290403a13add98762904037f3abc9876290402f4edc95290403a7c9875290402f0edc65290403742fccb9652904032f1e1cba942904037fc9874290402e8edc642904036c2f4cb964290402f12e4edc96190403251b7cba96190403691bccb87619040367ca87619040365371d98761904036336fc9876190402b8edc95190402f91abcba95190402b4edc65190403382e0cb965190402b0edc94190402aeedc64190403322ba (cond (Nat.blt j 5) 0x40429b42c61b0405b942fb32c61b0405b7932c61b0405b5732c61b0405b3532c61b0405b1432c61b04056f987c51b04053e4e6b96c51b0405ab632c51b04053a4e2b96c41b040567987c31b0405364beb96c31b0403a3bac971a0404e086b431a040533876a91b04057d32a961a04057b32a751a04057932a741a040537875961b040535874961b040533873961b040531872961b04056f832961b04056d732961b04056b532961b040569432961b0404fb527876931b040565329651a040523879641a040561329641a0404ff879631a04053d532861b04053b432861b040539328751a040537328651a040535328741a040533328641a040531328541a04052f532761b04052d432761b0404f0427651a0404ee529327651a040527327641a040525327541a040523327631a040521327621a0404ff432651b0404fd532641b0404fb432631b0404f9532621b0404f7432621b0402f5bac320a0404b3874960b0404b1873960b0404ef321960b0404a14ad876910b0404ab879610a0404e9321860b0404e7321760b0404aa217650a0404e3321650b0404e1321640b0404bf321610b0404bd321540b0403b73e6edca9690403e4edca8690403e2edca7690404203e0edc97690403fe4212b3cba97690404653bcedc87690404632afcba876904046146ded9876904043f46bec9876904043d 0x1014ded765ca8101586d365ca81014fed361ca81014f6d3694a8101482df654a81014e6d3654a81013f2df614a81014d6d3614a81013b2e35d4a81014c6d35d4a810148ed7690a81013cadf650a81013fed7650a81013f6d7610a81013eed75d0a81013aadf550a81018852ceea718ac1012c6ea318ac1012bee9f18ac1012d2e1f18ac1019ae61f18ac1012a6e9718ac1012bae1718ac1018d96fae5b10ac1012aae1710ac101286ea30cac1018fe61f0cac1018b96dae5b0cac1011eee970cac1011e6e930cac1012e6d530cac1012ded7260a8101386d3260a81012ced729ca81011beeb25ca81011d2e325ca81012b6d725ca81012ded325ca810119eeb21ca810129ed721ca81012c6d321ca81012bed3294a81012b6d3254a81011c2df214a81012a6d3214a81010e6eb1d4a8101296d3194a81010f2e3250a81011d6d7210a81011ced7190a810118adf150a81011bed728ca81010cae324ca81010f2df24ca81011a6d724ca81011ced324ca81011c6d320ca8101086eb1cca810109ae318ca81010fed718ca81011a6d318ca810059e16a5ca810059612a5ca810058d52a5ca81016ce1d658ac1016c61d258ac1016be1d650ac1016b61d64cac1016ae1d24cac1016a61e594a810169e1e590a81016961e550a810168e1e58ca81016861e54ca81015fe1e50ca81013a371b946c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1018a6e9f70ec1018bae1f70ec101f8e61f70ec101ec989ae5b70ec101cf98a2e1b70ec101d818caddb70ec1017f6e9370ec101cf18baddb64ec1017f2e5f58ec1017fae1758ec1017e2e5f50ec1017ceeb660e81018fed3660e81017beeb71ce81018bed765ce81018e6d365ce81018ded3718e81017eadf654e81017aae1f24ec101cbd786ea718ec1016feea318ec1016f6e9f18ec10178ae1f18ec101de661f18ec1016dee9718ec1016f2e1718ec10179add718ec1017ced5318ec101bf56beea714ec101db661f14ec101b996aee9b14ec101ce9b8ae5b14ec101bd569eea710ec101d9661f10ec101cd1af2e5b10ec101686eb260e8101786d7260e81017aed3260e81015eeeb25ce8101682e325ce81016e6d725ce810178ed325ce81015ceeb254e81015e2e3254e810168adf254e81016eed3254e81015aeeb194e81015c2e3194e81016d6d3194e8101596eb250e81015aae3250e81015d2df250e8101686d7250e81014f6eb190e810158ae3190e8101baa5ae1ce8101bae1daa4ec101bb952a60e8100a8616a5ce81009fe12a5ce81009f552a5ce8101bb61d658ec101bae1d258ec101ba61d254ec101aedb9e1da50ec101b961d650ec101b8e1e594e8101b861e590e8101afe1e550e81015b6d36a0a81013f6eb660a81015a6d3660a81014eed769ca8101596d369ca81 (cond (Nat.blt j 8) 0x40063a92d2e5bb52c1001862dc6ec4b040063992c2e5bb12c100183edc9e64b040060f3723992c100183adc7e64b040063b661f992c1001836dc6e64b040060d3717992c1001832dc9e54b040060c371b952c10018b4728b96dc4b04006181caae1b712c101cd2dd7652c10018ae722b96d54b04073fb5dca4a04072eb7dc94a04073bb5dc94a040739b5da84a040737b5d984a0406fab8dc74a040733b5dc74a0406f6b8d974a04072fb5d974a0406f2b8dc64a0406fcb7dc64a040729b5dc64a0406f8b7dc54a0406f6b7d954a0406f4b7d854a0406e6b8d754a0406bdbad654a0406b9ba7c94b04006095adeea7192c101ad6ea3192c101acee9f192c101ae2e1f192c100186f987c64b0406adba5c64b0406b2b85c64b040061a661f152c10018387e0b96c54b0406a5bac984a0406e5b5c984a0406a8b8ca74a0406e1b5ca74a04067dbac974a0406a2b8c974a0406bbb5c974a040677bac874a0406b7b5c874a0406a6b7ca54a040671bac954a040676b8c954a0406a0b7c954a04066bbac854a04067cb7c854a04066eb8c654a0407f9876a94b0403b185a974a040060861d6592c101ffe1e59528101fbae5bf8ec101d9b72b98ec101d9372798ec101e96ea798ec101d8372398ec101cfb71f98ec101fc661f98ec101ceb71b94ec101ce372790ec101cdb71b90ec1018aeea370ec1 0x10a8210804182b982c31b040064c419adbafed9a040066aeebfb26810019a9bafdc9a040064aeebfb6281001962dcae98b040060deeb726281001925bafed7a0400648ee3fb5e81001831ba8d97b040060dae3729e81001834b8dc97a040060a6eb2a1e8100193fdc9fe6b040065ceea7f9ac100193adc7fe6b040065b365ff9ac10019b3b87fe6b040063bc1938bafed6a040066b2e7fb1a81001938b8fec6a040064caebf71a81001934b8fdc6a040064ac18fedc9ed6b040064a418fcdc9ec6b040064eb65fb1ac10019a1d87ec6b040064e5fb6ea771ac101faeea371ac101fa6e9f71ac10019797eeb87dc6b040065dea1f71ac10019750668661f71ac1001970b96fe5b040062beebfb568100196c536b96ed5b0400639371bb16c10018e2dcae65b04006383727996c10018bedc8e65b040062f371f996c100196f987e65b040062e371b996c101eb6e9f716c100193a7aeb96dc5b0407b0b8dca5a0407bab7dca5a0407a5badc95a0407aab8dc95a0407b4b7dc95a04077fbadc85a04077dbad985a0407aeb7d985a0407a0b8dc75a04077eb8da75a040775bad975a04077ab8d975a0407a4b7dc65a040062eddb6ea7196c101daeea3196c101da6e9f196c101dbae1f196c1001925987c65b04076ab8ca75a040761bac975a040766b8c975a04073dbac875a040063b2e5bf92c1)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4193b7b5063e81929065e419f0060e5ca5a859a59958b54fcd9c6855d41d55bcf84efdb95ad48d45e4b32b32500a53260429cc420114ecc29d4c601e653109054c6582c112836a002a1d4a01071752961b05d5258ec1063073062d0006195d8dc658c2815780a871080400638589818ed3cab890680fa732804c9cbecabc03714d4100dc635044a69ff716810fdc658042eceb5fac3ee1d6010a75328059fc006498d6202bc7aa062e472a40a8320805dfc02a0c9816e06fc060b019ac064c8ec001d8c8015e3c9732090520680fd97380440b90619debc301be01828064b875fa3ac062cd7e018bf06591de16c90a10989103f718e012ed656fcf0650619660b186c101dd59b40318c8c17c29d8ca010bb0018ad5f2063a018f2064f81974063a818af0fdc9880599d8bc2fc19a35ef12345dc56ad09d0950842a1c86011922fa2e600c432304182b729076432805a6a0487b909d8c6810a874280400b96e97f95eb5715b300c732104c9d842816ef0a52108043f71ca01060d44ac4c41975852c61b042a1d4e01ed732090418fe564985d73b042a14ca01002bd7fdafdfbc187c5e1063a5d8c18b7063849b49d403718dc10a87328040290c9815645a65666e40a4210805ba43fc49c6f46fc2a1d52010a8743805509d86c153c0a95428042950ca01954d63b0407f26f0217630a041d8c4201 0x406af06cd9bcdcae63194e817b86fa00dc6550418e3068958dc01d95001067801870060a0192414021d51013b51851cc219ece6333c948a50b23901aa85e9c987e2a1f716c17b37776f5062fdcbc68c1a21633067fc19fb066f419ed061ac19210a973280418f406398ec8eba5cf146c1984c52b04ac021cc42011a6318ca816741d8b08974c63b04a431650b04b97c643a048bc06a00679018e07be3240a963080419256b70842108042d82a5d0a01749653a0421d0c2010874318040190c041e54310906a3190281225002a83eea1e014c02a1cc810ba0fba738057f4373f1e1007532005df0186013e0669000a56b53c2dd7f5ce588c18a563d07b0a873080401d8c001068959c43f7216010fdc84805dc5e00a8754042b0d5f00689818ac7be77c0af060909c09aa61718ec10b5065c43f6616015f0854c62b0615318ec10a8432804705432080661358ec10a10669418b7842c61b0406a76bf37133d15b9c2b040650628de85ffdf9d51d8ca814760780770790b26f80542108049941e41e8012e0fe06500193036539bacce5fcc021d4d010075326041a631ab6e3060ac4bc4ac49c3ec18fe00a8654043ee1c60100ed965041f72614c6410753108043564062d02a18ca012eb01fb818ba2f40fb85280726148641075210804006698f88187613c00306500fdc9404f0018ee633) (cond (Nat.blt j 12) 0x1066fdc84edea324ca8101ce6a325ca811fc7ac06bec197a061e018f43be729631a058a5d658ca8108721080419bd069edef6a1f196c1a8c652a05758073406ad43f72a201067c059c4903f7256010fdc97805eb5dd42f1cd48843eea02010fba828043eea12010fba858043eea0e0106ba01b7606ce01b2e06d9818ba0a306e069c021d4ca017b198c652a041c91065a81868063904b0ec818aea84c32b06a170cac1202add542631b0549d8c6810875428050071975c43b05ee81d90c20100dc64504196801c85d95df54858c2c1066b021d48601136975c32b05ed0a5ea3190a810bc421630b042150860101be81a3e7a0260062a01afc064b81de5d718ec1a84c63b06a1718ec10a97528042a5d52010fd9758040210c9810853208040214c9811419736bd6e306a98c732a04192a070d97e63b04dbc8065f419b0409754c63b0406ed06c9dcc5fc41c021484201137527641a044ddfee55318ec1a8c643a06617192c1085432807990c824166c432610b042a5d0e0198c743a041935d97e64b04999d4b186c10668a6371d68101afc1aeb7e300853230418a66620087536042a5d4e0198c753a04d7610065323041962062999d19c088263195281061d46ec182b7e984a953a043f71d201a84c62b04aea5d7192c16021d50e01062f0210c82010874328054c9842c13c192355d0b186c1 0x41b6f0bc0bb07e17a3ec1a806ebc1c6f065803f728a01060fdfacabc1e13841823062bc18e7067dc3f729e010fdca58041ab406fe4025d0dc100984350612594e8172e72c061b88b802a0c8811ef32d32f7a90fba3280590a874180402a1d0811fd741960b043ee9d20107c32c4c2a54ca011e7060fd59c8a87754961b05d5258ac10a54108045f8f901a607a20fba528050de9724ca81000325d40132c0fdc758043ee942011e971cc281a54c62b050d85d81a380002a150010a85408043ee95201754960b04c8c0062a9be3994c82414ef2ad005a019b8843960b041b337b37e37ff061bc18a766f5354210a7430804eb140fba758069d7192c1a7d985a041d50ca01854963b042a150a01182a108201842961b041d08420106895d9cff69f24ca810019ab060542960b049fa9f255281029318ca81a7c632a040190c8c10fba428043ee9ca013af379749632a0429d0ca011b04ff0019b6064c05c999a8b25c6810a87208043ee88601729630a056d8076f7a77ab7e3061ac1b3277506306406506662a325d281a8c975a0418fda8c973a05ad14a87c63b06a318ca8107500873260421cc82010783940ed729651a05ca590681742961b041871061dd2a8c654a041faa1f192c1a85c64b0421d08201141f44f9fe6542090550a586c123fa8c954a040060e41e9aa4afea3250e81001967)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x12aba7c852a0418e9001c61061c8187c00986530418b7064fdad69321ca81a5c872a042d0842010ba42080509cc4281fe631090403fa5941ba8fe6b06ebfa62810a86548044236233007542204cfb99508641001c35060e01932061060d8590ea8a8c2e950a01028b1cc6816e7440070c4554ab0192e741a3e181832063d81bb5781a0927a281cb106081de8b77630194183635a8100c9f91c1ee82e90ca0101dc1bd10007432004ed41a31001c2d44bb0aa0186a412062895068e8025d80c1060b4192906ec03f728e01062502a590e015bf5a32772bb0a87318049c82ea1ce01769072a1fddedddc6ebf7228176c00c973204182b0fdc738068f21ca816730ba3208042e884201327410a068b1d0681fe6410904e98006ff83064c418b77ad5b3267001bfd06e843b940ed06f841872060e9ff8b88025d90c10af0aa0c03190d41064b96c1ea8990006fe81b7e0eb0ea0ad061bc025d8cc1063d911001d90c01a7c643a055c09906a157383fa734001bf63f506de839c3982a4694d06ee8186b7f72bb0a44ed063cc025d84c134e0fdca48041e81c78065a432419f777d761377261a7c943a05591cd069113f673001fcdffc182b0619c18ef06ed802a5d001a5c974a050a520620fba438057f0d9293260e81a4c973a047a1cd1cd95d8a1f82362d68018418761f633a00fac2a50ca01 (cond (Nat.blt j 15) 0x44e04dd27fc06f00a732404ba7c842a04e3242c18fea7c953a05ffc8192f42e94ca010c1ab6060810da97250e8100dc0cb018ee0b42c4b42ea1d60152500bfc2e950e0106ac4643b001c310e50b132836c063a82c0285b0738019226385819aa21fc819418e6524065c9dc84b8029d0901169f150a8177e069a839295318ec1065ac1deebf716810019a507316b3a912d002852a0193c2640018b50aa321063ed4631070a82f41d81a3d0668dfa42f8d9418e30a907a072e4f07400c74340418be4fc06ac81868638064b84d402a1c9013c01d080012f807d4a43ee067d018a800c872005bcdbc4b8c2d4842010a0428524a2c871a041aa37f712d23d123843961b0419340fd07431080549d0c681a2c841a041849e2106582c1061072913c01d504201062e985419040065d41aa506ca44951ec47bd217430a042ea1ca010ed477233001aa2060f018ea2ad0ba721805d9c3d81af94f1001c730773322ee062b018d89818fc065c1ed81aa0060e01a2a06707f063a01bf70ab0ac0a00aa008743404ab82ea1d2017fa06b3bc061d80321d0814afa5c874a046f0afc5421730b042e90860136931cca8173f4ef06bc40071ac1870063801cc186c064c01968653b826be24d2a6001879061b5ebdcf429c8420106888f4441783be547210a042e950201001c6d2642b272936d237068d7a6148641 0x403261481061f051eb061f9d1b20ba8548047a4cc880cb1fe1fd1eb1ec0087324047b47e88807b81a60188848b0187e1a87d0d00064e42ea0ca01065a81a2e0083202060a59428106da2a3194e811fc227061e468da42f001d2d3a8064b87881a2a061d96064c83f720a01064cc1d26138066841b393eb062cdd4e586c140c0ba8208042ea08601829630a0402148081829631a041b69752960b0482320ba752804214c420165a731960b0439e0b1cc6815a4001cfa37ba8c732a047a29d718ec11b60ba7548053516801ab60018fd1b100853240402a149412271e300dd019f6063e86bc186200ca8710418fd2ae063fc1cf2064d4196d3b73b1070bea3150e81065991807942a550e01064fea3254e81061800150c9811ed6819ad1b33c1993f449418992312661b4743961b042ea1460144150c4201859631a05285c972a06171cca81ed63109069d358ec112ebf71e81ba7fe6b055b41aa30019e606bd82e9d0a010751a5721960b04aa800648c18e7063b4c065fc193b066ac19e34402a1c9c100a75310492211a40ba8508042ea14a01859610a0616588281859632a041b3406cb069a9cb186c1a87c62b046a80066e4182906afcb43f0216590e81759643a042ea14e0116d002eccc818f0063d0192c065f019b4376070ec3bc3c02e82ac29c1a6e66a065810801941cea77c66252e060)) (cond (Nat.blt j 17) 0x106988f801860062f0b941da4067c81cfa06507a09290ff081731b52d800197f069e41805d819b93bf5f106984183f2e40768c19b5067c46065dc19b10a96538042a5952010a96328045c01b68341bfe14efcda87d819fe852961b047d9fcc58c4e80075d4197a068f0ee8183a074069d1b171065f019b45ec062d8afc1d7e066c04d81d3b073d1f00fdca4046b45b06b9b44e84f72972b067fc24e11c0072b07c40399514106ddc0066885b41cf06d1e9313b3f20fda728044e06a98a7c832a0418645f206ca80075b819732b8075dc19e51ed1a8166069b5416a065d41a353b3060cc18af066a44bc19ad06d2cdec906c9c18b37237250d1cd0183f69d2010019711a70e52b6075d419e31eb1a617b1a5168065cc1b7b06cf403994d413b3067ca14e582c15b7a7c854a042e9d0e010a36f5427530a043e84b0ad87c03fc1bee00be0ec47063d401d4c881247281b3612e20007590197f125065cc1a63062b418e50098535041da6a7c983a059e40214c88113b3ac0fda738041de2da7e65b0418a606cc04f82a194e0113e127327510a07f9944241004d8d075f818a4001d3c066c4591084193d074801b7f06be4cec182f1eb37400a872204eb802e9c901139001cbd070945c85c48a84f4ec8fe0ed01964068d819ae065c8193a0a306580188193e383f720e012ee00c98220403260c81 (cond (Nat.blt j 18) 0x10ba7308044a94c9463a3e153e0075321044c800778c1da7068807997991c01ae01ef06fc06e019e406aa019b2064b1c91c88a065a8025d4d4100b53240402d4c881535160504b868a9725ce811ab766101920062914a9d06811b10dca5280419b843c1b456606f800076f01ab91e8066f4fe10a49e419655f90b54328040076e819bd066ec1ab70648dbd5bec1be71af066a454865255274671e6067cc19f73223fd3e30097530041de0063e18b81ba8063d17213812e891b72802550d414375fd305e8d387b06a419616543209050918b80076d81db4071f8e00ba874054814891067b85d01a2a1bd06ac87841be21aa478067c801d94c01073a402194c817666fe7223f6066c81ce63fc063c98a019600668818ee4429d50e0100ba32206146582c1ed651090401950d4100b4326056a18905bcfe90aa14681064d437290a0117ca4c653a040067881d6d06ad81a32064d9cf0fc80071901c7006a941b03069b4fac186b0639c19e13040be1c50819bf001da5066a81c6f0718c19e0075ac1aa406b00cba8104a3e9063941a6b061a42f050d3cc1a2f73900cba71045fc19aa2ed076b05901d2206d405ec180ec1e00eb429d4420106dc81cb87360ba3ec066064c00073fc1a8dd52a6e9f996c14a64203aa062f1ff8c1b80fda328068b1d4681dae653a045f41c290019a0069e81845dc19a2 0x41ea10648a086582c1072cc498388bd4372a1e01068a14b152a58e8166f001e2b077bc1a6822e070e08801db4068d01aa02819fa4747e0072f0a9c1c5a817b8f17c0d8b0fa0a8820707b61b41b52518d2a818fe6b0072c00078a81dee0699c8b49070dc7fc19f94737bf072eca999fc5ed8ac32a1d601341a2a06f666076c81a325ec067c18a01a7e0a84218042a508601849632a04025d09c1072a84fdaa9a890f52921f24ca810dca758059906b1eb800c1eb23e50054324040078801de406b94025d88c10762108041b73068ec8857f41a2b069cc1afb063078c5ea49f8423427a2ab06abd9cd7ec02a1d4813f916e2765fe060891e8ee91c85fc6806845f4183e06281fe83e05df61398ec14ab1e10019fe073564076fc1a381fe067f09078f8dddce87d032a1ce015fb5650a85438042645e44067d11e07c16881bfc001df8077d81af51c8901a35065fc197143b074ad9b6152586c1066a00067e419f773537206bcc1937078a41c232390b5320804025d4dc11f456917a162356600077c41af006580026184c1065b41ea0078941a81db6068bc7d41bff078c4193b064e50ec19b7064d5e9c1bf557557b76576776987c943a0402e0c88100b7324042dcc420100b5326042dc842010043103045ac19301710b11760ca8728043721ca015ea46856e52a841a043729ca01a7c843a04a))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41e7a0f406bc402618cc12a3072a09c01a7c06ad01a6a4e4060b81d26066512dc8ad799384307480196e3274b36b8390f55218ca814e60768c182312f180079dc1e7906ac81ca626e069a1388182c074903c522295e44bf281901a3e069801bd788026180c146d53d069e41aed29bf5bddbd5df53dcb70c2e0212c06c85521730b05486182c1472076ddffc4ac85d4c281002a5486012c025d49c15e7001e71071f81a386ee2832a1d201265068fd2e5bd53bd195bbdb06653500ec63305dd02d50860148372952012b52ad0dca74804bb81aa57ff073dc3901ae106da419b10691f95b94757f50a875180579001d484410ba5218040079a01e2c06a949ad99d30620e05b106a841c7523d068dd2c5fec1cf32ab06ba49b5e073ed2881a2f077c41a7106af41b2d06d941e7b066a4192d7f300984270401d084010b742180401d50cc11ed5d1f002dd51016ac075421804032a1c01064d15f8025509c1854962b041bfe073901ce2521960b05aadccdaec3c952a4ca8185c932a055324ca8153e67e0a85218058b43f721e015385a4dc5f63b04c130a8c532a040078d81a390ae57f069bc1c6322b068951fdfa41ce127906adc1eea077e81a73239635301ce926c431960b0419fa06aa87a0010840c14707bf0075431042dd0c60137a67b078e550e582c1541960b04ab46e82a15060146757a (cond (Nat.blt j 21) 0x49c98c81eab06c90ba9ba06b41ae806cf01cf4336372533634061c13c0007b981ac1b3b2ee5632e0d85e63b055d01c7e2aa549632a052994a58c681254bc193a4ff061b0a94198006706bec1bbf068b4252b061d41cb16d78cc001ee106ef8bb41a6813962a071e01a6e0ff47100a87340436a1ce010dc8738051bc4dc0372a1c156c081be65be68680007af04d01c732b562706af41bb906895ff4ba01a634ff067ec2c81a27125061073a5c861f25528152806990ab002d0c9010b432080693254e8127a17a12e12912d014803a61f254e810eb0ee067ec012d5fe682ac1aee06ca81b7a06ec81e3e079e402a1d5815ff46323f2ad264067e419a7071ac1867065e4183f72b0e9071cc1cbf0e600b742404192c062881d0c82012cbd41b336fb375064e418b306dcc03721541215801c6a72ed54e63b04193d00ed855056a3b64c8241076809ee95364ec100da870040369d541008881c89dc1a88840329d541001ba5067cc1c777ef5a9003fc1ba423f067b0cdccc97d03c839419e2007320204b90be8007a8c1aa606e88d89af81a3006af89901bae5a60a95108050aa54681071c8598cb45909a8006dfcd941abb06bdc1eb5060b5be48901c49b5bad68c006a901b7e07706bd8fa41ea82fe2ff3640f95ea2e40054323053981b21853961b05ba109d4c6810b74328052e41828001e7c 0x11200709ccd81b6306acc1d355777a1001f27070984e0206a881a01e3c001f281a06710ad0fe06df4cc01c2533406ca41d3507bb0dac2a41ba9581e2955b00dca8505d4d5a95cc9e03d549418b256328e90032614014bc5b51cf8cbc95d1585d8c18a754a873a04cd82d50820100b5424041c640699859cb9ca8dfe94aa0c681831960b04007bf81b210f606dd53f99d42942981b2d06ff41ee44e32e20a7067072fc1cb9060e418617f70699c1a6954a832a055a0ae4a2b8063981a64001efe301b730f407f2d150a56a0d85328041dfe0a232506fe8ca41afe0dc85480436150a010fd8548043615020185c973a055992e803f721012b006980ae56981a3c560072c018bed87e63b04007a06da81bba06fc81efe066e0187e4e607517e2b70639800c4061fc1efd0783716eb001e01e7c06bf01b6806ee01bf03040dc8748043721d601066d819b4061e8dc93881c45e9d001ef006fb45a18e4ccc1e7906be490098537041a360e506d90db01eb306ed03c41d03c81c6406bc01cfc00ca8720441bb00a854404533c1d4e41a320678018762a5072b01b418f47e436e32f74a832a04007bac1eaf06ec03b41c03b81c60163636a85c62b05627a36b066bc007ba42fc1b3e079c81af200d985204d945818c4cac1b692f006f946d4d994b9594b881a84577072848a92a82bd4d03061c52d0013f)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x107eac1ab51cfa81abb0e1ea50e8106489db01c26002e1cca0100b8734041afb0b83208044e8da4007ed4b071941d751b1543961b044dc02550cc12e906fdd58052bd87a542a04cc8600b87240418632ee82a531a045001f6206edcda989c1f26076941ca3073fd0a58c28123c068d019e20b87218042e0842015b2001e3507b9c1b6706ecc4d162802150c4106f88032e14411c45780639c2ec3e42e150a010b7542804edd9dc007ce41f37106441b3e0be12f1b106eb82fcd841c3636506ce81d6607bf41cbc3f60074213055ccba03a5de41a7d071e5a8c19a9060bc2e0ae018e15345a45355a63245418b95152a18e81368069e81b342fb17b5d6001f3634e06cec1efa06fec4e02ec4e41cab06d8c1bab070ccedd3e4be019fb07d066a4dd8b98186f069ec1a29069f4bb81cf5067a4193d060b5edcde18073bd7946bc18bf5a26af2ef2f00020ba1ad06fe95ec8eda80284b94ed819fa001f322cc0b91ac070c458c1fbe06ab41e671bd08bd81ec19af0628d8dc1d23001f3307cc41fbd070c05881aac079986f0cfc1aba576069c86ad9f01a7e0a95308044a002150d410054327047201b350b5074f41f032a1520127800a8534041893ac2b4db55a9db401d0844106ae02a4bf81a72061d818740761f30750a71a65bc0c014c40411ee13f575069bc017c1ee1a06321a15aa001f2a 0x617250e81064f01b2652b2e7a74c63b04ba0bc4adc18b182a731a04007906fbc1bf3070ac1cb30778c1f7a06de41af706584180182d06ec41c256ff4d1e4198182b246481af9065ac1941c6f4757bb7e10640b87528041fba10ce48f86842e148201527310a04007506fbdc06eb41f76072bc1af30709c193d06fac182907085becf4750620609c1dbf06dd401d500c1341966071a91c00372a10100dca80041e6f4a063e741fb416c781afc1f576a56d008754105ee41c610b852180616a50a8185a432a04bb5086582c1075a41d6332a061ff69398ec185a932a04197f329610a0690b186c1077ec007e941ba806807da41bbe7fc06fd1bba1ea5528106fb41be1381b7f3a906e94d7a9077841cb7070f5cbdc8c1b3306be495be075ed48018b3739640a046522319640a04451047382a931a041fa6dc6fe4b04b9c7060a41a2b06206de51e4d2e86f7001f7d07dfc1ba206ef0e901b2e4fb739641a053f41841ba50098643041b2026d0764318041af1071e4aa10bc1ae762d47500fe64504b8ff90c42414a80608d2cc1a294622fa272218730a04007de1b06ed61ea5928106dc8df01c743a307cec2e1d4e0100b8754041afc0b8532804a06c8c1abd0729c18f70dca858050c80541baf07cd860649ddc41c2b01406eb81c6e075f81f35470075420805743e6bf6a10dca82804372a0e01) (cond (Nat.blt j 25) 0x41ca97290097513055cc03f9954106e8d2fe5421904bd41b727b44eb001c270608c282907484ab41981bc19c1c290682c39c1c2b5ab0a0d5290d181bff6ad301e310b60b7241942861065fe17190e8153106da82ec2c0257347d4674763207c1bfc0609919039418000a0881c3f42763c0a1bc1c3b078bc1fe60065433041eb45438d7829651a057074b5db55339001c38070f01c742a685a964a0612a58e811c8241e28001c2d06ffdfec2821073e4a95e00b9856041ffd0660b874280402e1d5414ba0bc07081680282a4790ba8428041c6d078941fbc6a10aa0ab0a194283506cfd9526402e150e010bd00b8544052e4606d8d0c02e10ca0156106d801c764ee47a753960b04ba8cb50854c2c1425310a042d0bc4bb5c074cc18eb002822077f81fb500974330402610cc142500b8434041df907a841ba50a60b0073ed0c9442c1a7c654a05d46582c12a282a751a05cdc07e807fb81ce62722c1c3e077d8021d50014651f24622e57eb1a16a50e813fd07400b8534041e7707e0a8325410a060a9d0681425002830070e01ce0077c01fa706cc0ff54d5d0e582c12f0215430a04bc428cb80af0b0748818ba001fe006f8c1fe5072f49a402e149010c87428041be30dc8528055901c323e53e9077a8ec81fa1007542105485d82c15b84b90a107d523073f10e20aa5068106d841ceb067 0x5999d65842814ac2ad07af18a818220e20028660a0a81d2b268269076ec1dbda75c62b04da443fe0b854080615298ac1626444b00074fc282606e9ce941eb70bc729610a053ec2e1c8201064cc00a0fc6071801aaa0a08c1d24261262076d04881c66071f01cb4074f002a1d5c132b5350ec23c3a252b529075fd3d5521cca8162013b06588187a4fa068f024f90a8075c16bca002820075f43fc2836074e4294da8dd4db0dcdafd0875d398ec1003f42834073fc1d37070d41c3987a962a041a7e52672a961a0400a0d43e81c3e074d0998e801bb00cc9c1c74072b040e500ca852041c315ec2be42d06dbdb941def07b9c18b13b606afc00a0cc1e621be071881d3206df01c22065b0ed49d40074c41ba14fa56f7b7078dc0070d81f9a4f40f6070e81d305ba0a1912cdc071c01ca807fdc2838541c2e6bc1828bf0a70b8531806169d0a81859642a04dcb71908241077b8182e0780695a106df000a0b8282c070c41e550f1070d41d2b5b50a0fd2b97401c296b70a0cd6071ac2c90cc1ff22b707007b1c1e6b075841ce77bf527640a041bbc06ec199c19e237453b5a94e72fd078d02e9d65902810af07d8d5f14c9902c10075405041c790708cbf69f194e810eb0bb073001c2b070e41ccf0a0b41d252b15f76bf38282a403ac1c2f5af0a0e52a11070a454e84bd0ee4d3ad3b01d31))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x428a1073f028f73e127a37f541e66071f01f2c56e065f01ee4064921ea4ca8106cc459d507f943ee086017f4b87e63b0418a9072a5ca56a421d4c601d75e63b0402dd48c11c015084411741690b7541804406d12d069071e81c7e5f174a963a04329d0601001c7d072e41cf17f30629cf919e81f2d5b9003b41f3b75a932a0418f713d0a1d01c7b073bc1ea70a4a8d74a932a046279745f88f83b5fc1fb1ee8dd59dc1c783c015080c1061c4372a12010b8420806129cca81015f489c187f062ac3a01c730ed122002873071d84d81c7a07a8028e326636b3ad070e8283707f901d647bc221075801cb0478073a11ec1c7406d98bec4d0321c8601071b5f841c7757753e5a17e96340e63b400a9850045b03fd89d4a54e7727d0ec107acc1efd6aa074a418755775780c88d3f018ad00286f071c81e7c070d8283307f801d60072b11d01ce4477071c01aba06bf8ea418f8063b01efe07bd1aa41b6206ca01d2813007ac81af47be061d15dd5d021d0860153a4fa57d062ad8c05b000a1b4283107ef81d3e7b60a3dc4c01d3226f071b81caa073881d6a27063e3ed5a5077881b302ad06ae0dcc1a7c066b01bb650f0a1c8dca169cca813b33ae0bd0be53d074941e2b07cb1bec186b0658419650789429839418e9da7e63b041bb8068a838438c1a62189a5bd002a5d4010b87508042e1d5201 (cond (Nat.blt j 28) 0x14bf1305f848f1ad073c49cc9d50a4ab41d3f270073ac28ae060cc506494d84a952a041cd6dcef01f7452c5e2075a83d8b3e1218630a048614c28107ca97d000a3981ce907bccaa4182f4bb12c5f438b1a90095425045881e1d2a54a812790a2a01d214e929bf81d7d0638caf81ceb073f428f5749652a04025d094127ce65210904fecad1f88ee69f254a810649ea3254a8146c0b84218041a0182b84a752a0400a2f01cbf081ee94b1073d428a0127483a838d8b998c3a59901d6507d9c182b5b500296b07db99508424107fc400a2e41cbc07b992b83fd79c1cf6074b8287d07ff801d508010054212041d2663e1220be060996d9ad54a83dc1cb00f65b06293ff07da000a2d81cb9179072f41cf34bb074ad2f81ee34ab0a0fc1cbf072dc287a0a09c1da77ff26406a072941c7d40b265263217640a05ca0182ca5c972a041ef107bdc4a019a906dc4e84600a542404416157d0a03ab1ca98021084812650098425041874005cc28aa073b41d25072ac1caf4a713a2a507d85888bd930639c0172074901cc9ce1ea58e81262072a400a2ac28ad072c02871074892d42a5c86016ff07bbc5bc1cb307ae48d52841cad0f7421760b05086182c12775fc6310b34eb0e90c4e16d88610c2815733a1005ac28a2073f41ca30729cb3000a29d907ad01c6e47c071d8286b07fe01d780a4cc5a81cae 0x15b2139072d8584f9058c187a83a751a040074b01da0078a028ef00b9420041c2506ddd0a58c68107df81e6a0063103043a019fd0a93108043a01e62068881bb81a11bf5e1069901c700029260a3a81deb328329079ec1b290a92108041e741e8074b01d26074c81d7a0788829b70a6d5699aac250842016e74e60054210040150c50106f9c0210c901077d89a01b6406db81a62071a94061a81a702d7b01e6206ef045ef5b80e53ee5b66fe56606bd825fa071b01ef0069a818220078c032a1d415b24223f33fc7ae7a207ae01f800a3881d73073fc1b6b5e9078fc1bb9067cc1e61077ec1c6306b942a0c5ef0aa66a84a932a041fbd7ac071a00324c94107ad4b0b2341abd06b942ecac4be9e954b1d5298ec10b40b8740805d258428187dca5a041f6d2800a3dc29a74b923e073e01b64281a66077d01a38071819f428bb076f0be4be81e6c1ba075b1790cb001d484c143a06fa4021d490132700b7524041f80372a0815e407ac81a7c26c060921294ca8107ec9e8419e70753208041eaa06c16bda5e63b041f6506ae694b186c1001d270a2c81dfb076fd6a41bbb5bb0028ed0a3ac1cf0606c01cf4074992b01efa4e2073b81d620a2c44cd7ed5484074f01f26075d9fa8196407380861942810a0cc1eb107f5783e407dd419f70649c19733d6921298ca810750028e80a3a81ced541ef7)) (cond (Nat.blt j 30) 0x48dc1b68002974079c56801d75073f528868019af001d74079c058189db952840382f42981b46f4b0c87328041d7662b181d72079b821428311e313e6256e347f0029700a4079b429ad072dc63c8c82934078d4dc8dcc1ee506dcc1dad07eb41ea3166829641a0518802a6080122000296d0a1079a829aa072d03308bd5e42e01a06e10062f1fd802a10d01075b43547f84e5881af91e80079a01cb606ae01ab007ce8186c00296a075b4292c00ca643041e66575073c1ac42d01f41906d0c7f214021d0d816220a6941caf078b4da83ee0ca0119ff88a4721a8891f916682a641a05ad95a16a868800a5941d680b00790601b00798829a2072b01da256a078a8d9d5c41d660a4a41cf2073d01cae079c81e7800a9732041aa15fa062b43729ce0100b8324047e87d07c03b01c18cc8901ae506b9c28227f1401ce96aa205062c4bfe6431907f99086415620076420045ec4f968dabc00b874380402e1d101073945a006e50b8431804025d0d41065d000a4e01d3b078d55901cbf6a00a78018a182a951a041e600a5d01c7e1ef07d914b060b8310804014c40c1431760b04da85a99d15d45ac5c56b85a52b58cc05761e0360062a800a4c81d35061ec1f41e2f53e07cfc1cb967a72f190f5a88025d51c15755ab16d0da7528055c769f992c183a741a0400a4b41e2a53907ce879c1974 (cond (Nat.blt j 31) 0x107acd7881db76e5064b4182427c0029b30a6d41db8063f960717311200e90b0278076f01e2a5bd07ac8f917841fe20a5e5a8d2a0615b8db91acc182307bd81aba6e166c2b21be428731a050a1842814b20a0a10a0c4281380078981eae7af0dac19d00078c418b15f307dfc00a6b49c81db60fa07ab029b64384ee07890cd429734bb673073e86e1aa10a18c6814a407bbd0a14c6816ba0029ac0a6a81daf0a7a4d0098431041e3e00a8431041ea73b9074949b41de35695b6076dc296e438651a054ac0210c4c107ad402a61001066e818f01313ed43a951a059d2a0f186c1543761b040150c4c107ab01ff86b24794af539610a0421d4c201001da371bf03ac2d01ec7ac1da1076e4296464407ab41def07ee41e29061f42cc1d2b739651a0428b60a3981f6406fa1c99bf81aa6261727319650a05ca1bc07f9ca88c0192f16b00297d079e96a43a02c41e07a01809801da4076e96881d7e077c81faa0a58418ec108881914a10c681078d419b7067ad2ed8e45a98f418f30669c2150c60177967a5ff56606788187c00297a075f41e775a60e50ae0751e57418e9076dd5fc293e259cc207ab41e336b34e26a80029790e40ad0741e419bac01d50d815001d0c981079d168da06080c075e01db4148a489429428371655f1063b818a6062e1dd11b52fc03b69d414bb07de48d35d7992c1 0x50881df1075f41d6f2a973e53f6b46b6542610b041d7a6f46390029f2078841ef12b7077ec24e4074ec1b2d0a084df41de10aa916d8cec00a7ccad829ed0a0817a01e2c079a01ef013e401e26077b81df2479314aa58681063142aa20dd6a58e816ea074f0287c06ce96ccce00280329d501235071916c400a7b8ac41e272c1de91c1e2b2780a7a01ded078844e41df507bad7e864f973e6b175a964a0419602b31f052c528741a05d2a586810ca7438041a21075cd0c002ac078886077921ea59681078949c91bc29e20779c4cc1def078f41ee507fccef5ce96d05adf9419fd0ca7528047cdd6a586811ea428751a047b800a79028fd12f07b842a21074ac1ea93e60a6a03e0f9c1f3906f9c3801f3300cb921042f88b8190021d0c815c40c90b80749c021d09012aa001de3077e429a407bb41e69075adda1d9c00a6f429a3078d0d9402190c01079dca841de50a59c1de7076fc1ebb0085432042d50c6010679c197f067e58f19e47946a93ec9a94a18c6816e707bf00076f419236c1d9cd84943b82d48941e2f07adc1fe7189b09a05903a1aac29bf0a7a5c98287a061a58dd8e81d25078ec57b77b8081b63064a49c07841fc1cfd33d16557e7b4002a26078b81eb607f98297d6b24af2256b8061899f01a2000b84260458c9e879d2cd2dd5f41ef92224bb16e0da75480400a6d81db9))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x41d33002a33281a3263f0076510041f3f075c41d7f2e60828a7185062f41d7b2e8002a31078d080ab858f41dba7716ee1eb1e9062f01a367a019bc9cc1d002a300a8b87078cc1e6b5ef079bcad018fb43f63c075dc1db3076bc2a6f0a9b437260e0107d881f3c0dc973805df4197f065e5df81dab726975c61b0418a40a2881e365c1af4375076d8283876d97c654a0400829b6002a280a7b8283707c9c1e63078dd0e57a4bb41e31613e81d71076a41b6307cdd72c53726aa501a3d0a1fd1c01bab5f60a8c53995cc407894af5be2a17186c107698ca14428123e00ba81e2e07c9154f7075b94201e34008432005a981a3946c06e9d7c82a2d4e256f068dd7dc1b3f0ba8318041e3e0a0c9e43a961a0616a58681076802d0c4201318510a048dc00a880b8c1e27393c0d26b0768429fa07bf58b01da9081dfb077fd65c00a7fc29fd0788829e31c28742e207898d4ef078e16f81d7e07cb0c26a07bf18ac1da80e3065b81d7c0a0b01da073f66042e075e88078f0a8c1da207cc81e2c075981b3600a873704ac42f1af2a13186c1a75c61b042827328410a051a909c1da2075d1d8d5918fdaec215042010029f70a7e41dfc189901ef662507689ce5ad9ae829bd078c96e0af01e201d3a41d7807c982f41968428075d02ea10e01078d49f01d7b07cac1e25074fc1b2f328610a042a584201 (cond (Nat.blt j 34) 0x107ae81e280065217064b1946817f5073e03724820106363a0065315050a594681078847d0025080817fc7a05bd06a0a2e01f2e542630b05f8ddcc00a9cc1e7606a0a2899a0193e07ab81fa007d901ee20a2b01efc065c0031945c1077fc1de3074fc29a906ba401d940010a6e01c240a0d9fb41b780f37f00f42890abfdfedfc9fe01dfc1c18e8063b130a0d365f94ec1068e49f1ab0372612010dcf18c65cb146c1070cc0218750a041e3f0a6edfb0000fba8405cfdd80ba85b8799fc01d21078f407eb7f57ec067e800a9a01e6b781ea3064cc1ef106fec1f75077d5f903a9f9dc8829af07adc1abf0a5fc197107afd9c01f2f46a06bbc28f1251ac98ca07ef418f973973c73e7ec7b6002a67079a9d07af99bc1f2e4690a1d98f0193207a8828bc07580019440c10076100040319450100e6512041df00a97108041eb107badef8297906ae429a906fd4391bf1f844ee5f18c68106ba028eafe532090518c8ef71bf96c107ed018f07307337357e37ad002a3e541929079f41eb566a341d7d759631a04025d4541759641a04025d444107d9dfc81f7b07db41f65066941b2f068e486701828af1f41f2063941b3500c975505d91cc828240dbcce85ea81fee06c99e97b65d464172e062bc0078e818767aa7b397c653a040301d742418e01ee2a12e1060cc183247b2a9067d0ab803250d41 0x41f75953c61b041aba0629cdbd29c1d50c60108b845fd0f47f40066901f300a3a01c643364a97f366307fe8ded6d000a1b41e69070f6553186c117a334001eb90ac0688419ff066841ef107bd41f2d07df42b363770a97318042e1cc6010769c1da307f00c9735041c680a1c81fac076c81ba806ac88b929d98c18627730aba01d78070f81b2a065900325d1410a1ac03990d411818a24e6732952c61b041c7b942c61b07657992c10729d6e765398ec10a2e1b8c00a4dc293d6ef7e9430d95e63b05f941aa0002aaa0a107ab41b419750a9a41f216b20a2e59fc186214407ac41935064603079e418260750a4d5e8ded428ed0a19c18fd7761ff7af97c652a05eb400aaa01fc1eab0b875180419320875108041814067bc1efd6ae07db52a019716b24a907fec1caf773102a5c82012c814384ab8207a06bd0182c7e5063801e2e07f98ac5ec1fc5df81df0002aa407b07a9c192f7f37f47a3065bc1f6b4a64a707fe41cad771972c61b040325d4c107be5aa828ad101829062f59b5fd81fe30669c1a677ad2ae77b7ee077b406630609c1c6607581ddc18f8064cb65f996c1563006f83720002a7e07a841ebd6a3065a41fb1078b5fe8fe41a43001d0192806a89fb1df1fb5de828a807ef9fbdff800659c1ebb0a2e41f352725e4775002a7b072079f8196607d891f51f81ff0071f85dc1eb6)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x10048403725481002af500c96530400abe802e195c1002b226e3002af000c96450400abb8032590c1002aff724003d403724c81002ae900c96330400abe9c8800abe53ec00a984032d8441002af4525002af5721002af247d002af36e8003a03a41f69069071ec19bd068ec1a63068f41a615429b6343725ca010e40dc9748041e393a60c1be528296510bdc6d5a81eb5ef9523327a078ec7d09077bc1a2700c9535040066e42aad07d9429310a2ade801de12af0038c3901f2806d901f64071e01fb4076c819b807cb01ca207e981aec072801b62071d81db0153859e0187c7ad078c81de0065f828a67440a9531805cbc37254e010addc297671db14801cb6439781aa85f67428f607391c85f003841e350600c1a217c18bb4ff6c1cb500380e37d366078d01e360b7532805d9019ff06088007ac8a9c52a8309881e323611f7002ae60bd741a37078068d41a31068bc1f2506cec1f3d071bc2dc28f56bb066c42b880a4ec2881eb1849610a042e1c42010ba8708042ea10201078e41e350a08c1ff506edc1ae1081e2333f3777fc37673e078bc00ab85bb4690ba0698182d427610a041e2b26b1f01e433a002abf0b60b50a7581a3000dc9820429a20dc9828041a2c068a01a2607bf01b3207cd01c6607e901da0066a028ec6e9201e226cde99a11b1eac99c7d46373071ca1ea54e81 0x10ac9c2aa00a99419f80a9841e01cc1876061dc1c02bee062ac0069ac1fbf0a2282bc1941e3d062e018b90a2cc1ae90ac06307c9df8db06006bac28670a80a6bc2b86066b429350748d0b418b2441ae506eac19bf95c643a0429f407a803943c19f43225954c73b0419ed067b1d801924075ac1e3d0f4061d02937068bc026ae6431090418018be001a6607ee81f450aa060078e018b3062d028ae06de829de07c8966c1ae606b9018818fe1019e9067a82061063f018ed07ba0297e3b5062f50a01ae000ae401d0c84106fb018b643f062cca001fef07f064edce818fe064e81d3d078dc18ad061b82931068a40069881fb20a290286807f9829b00a0801a7407c901ee8079902aae06fb82abe074a8293c790b419e0071f87e4607df818f61301fa12f0648418f8741f2212d067b841390a4e84a02061074f01f6873900183197c632a04186207da0016b067bc016a067d00169067f4016806a90016706a94016606a98016506cac016406cb0007df02827001f7b0a788016106684013f3f7004fc37261601004f43725d601004e8bb8013a0f5004e41cc007d901870004dc4c80136075001f6106298007d80187d001f3f061a8007cf818e2001f3d062d8007cf02a5d4601001f3a2ac001f390a973080400a7b403b6a541004a0980012800dc9840401260720049403725c810048803729481) (cond (Nat.blt j 38) 0x112a081fa90a9ac285880192c063bc193b06e94073906298197c4b713706d075f04ac18fb076d01f44b41f627ef0040700a79c3983911b89ec1fa707ae6a131cec1065e8f801837003882af757d6f5066cc1901e4196f07cf419fc01f06bf829e40e306a801ff40a0b03842bba06c803902be007d07a078075070065b41f3c7f84e707bf1a948072a81cb854c00b875605184196d074ddbec29691220a1b51a81bb307bdd1a01f21090b50a108453fa422556801d3f738002fc1eb20a5802a2800fc98405bc8c42c0fc850804db8196f065b40008752104ff11c0812d0a8900069e42b6d07fb42c028250b50a7c428ef0a5ac1c39517630a05af818ab6ef065bc2e1442010639019ff0a8ec1d819e60a1965f190a8106ed818b3062d00501af50aebc1af30b60b906d07cc5fb52f01ef167a0650ad941faf06a06f069d41fe90a6e41c7f072941863287586061dc4a01866ed972190429fe0a2f01aee6e9527610a0551d8428106e990d0372142013f33633e03ff065881ef342006590006a0b307dd01f6c3eb0a8a81b0ff8fe418ba06ba80069bce06bbc2cc19df0b007cac2ba906bb5f9d2d81eeb674101a429b30b207984307dccfa81ad4c8fe01ae9062e550a8a65718ca81001e3f069b4c06bb42c4195d0ae07ca42ba706badf952d01ee96720819c1fe10a4062e83062ec1ba70a2d4006e 0x43a818634f1a5dc84a0419b7066c819b4068cc2a69002b01bfa06af82a221211200a0c83d5f0abf17073c0286a0fa0a2e83ec3fc1ffc066b41b2e105068801d8c820107aac19b40b9772065d534bf65cc6410a9993001abb06a841aa50639c1a77341a39001ff806fd81aba0a7f83f43f0282e0f16d30a2d83dd7c82964077e818bc073b03e83ec29a8381f7e3019c4068f41eb07b17a9076b152184281548210a042a62067fc00a6841bf37b9075cc40a984019040c1068a821d04201066a0407dcc2b80066b01bf006fa02769441e6e2aa001ff11fded97419042ac1f707fd62d07b06eaa50f186c1984c63b049a800a5e41cb1072bd8918957c1d918e01a231f97a60a8e65d3186c1068c429c1bae7b007db18a41d6a001be10a9061f0e981965063dc4c840a8de5cf186c1254a1cc6810018fe064c419600a506ea84812f0007ff43801aa90a3c5f841f6d063dc187a07f94295cf818b5079dc1da1068d41a6f0a5dc18f3001cba07507eb01faa06898e841fe4062d1ab41a340829fa32907ec829c1a4007eac28c1bbb06f8c18f70a9b4192e064f4288cc96d95bc1c01ba794c632a0418f00a9800183981f41f61068801d450a2841e7d0720a7a43a01aa507fe428316636fc3ab065cdc842c3e0a2cc2b01a0292f06ee42a7e6a76f8062c5cadbf95f018376fa069ac18790a8bc2973)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x10a6c81e620828320698c1a740699c1a7e074d019fd0699828b4067b81b7c067b41a77002aee0fc06bfc3068bc29b1079841cb50afa429e70a5ac2a6d0f70aba83e428a70abe83f41aa106485ed418fe063fc19200b0bc1d819260b1dc2c390649419af066901d3700c5323042b700a2d0c6b0064b01961066bc1927064983b81928065e000abe03ec2be30a0b42aec06bf42be50f50aba03dc3e81a7f060b04b41d25283bc021cc8814bd069c02c660a0b818fe063ec18fc063f41cc2c740b0d90ac8c819a1064e02a7c0670669880eca8c752a041931063fce90197bed6531907d94c42410aabe63595281dc7f65b0419a898dc74a0469419750e7001a770ab903c81cfd069a42827063e018f706bd42af00f363d0679c2800073d03b02abf0ee0ab8c1af40a3a02a340f10abf83d82b30122069d818230abbc1fac07fb81fb40a4b8292c0a5e0297406da090b0901ac1b6a5360a96528048a41f37063d818f3063d019360a9cc183c0b1ac2c2d84a962a041efe07bf05b81ce60a93208042a54820106abbf994824106bfe631d4a8198c754a04192f002abb0e906bb01fa40a4901b680a3801fac0a5b02bb40689029b2073d01bfe069b848c18ee07ff81bf8067cc1a6406207e8261718ac1066cc2aff066d42b39081a66061a019b206cbc00aae41aea0a2f81faa0a5a82a2a07f903882af0 (cond (Nat.blt j 41) 0x106cb41ba958183306ad0006ce82b296656ab068a01c36070c3b190864106cac00f10a5a8286a07fb02a6806ac01c6a001b2d0f00a3842869074fc20aba5ba82aa7073dc1ab50a7a41a7a079e400ef074f8286806ab41b360ac941b2c0a380292c6640a6e820689110688c18a606e9029fe06ca000ee075c41b31069a0286766406ab01a3c06cd42b2406cb428a7344981a7c0b1c428f70719f26108641281a79063b028fe00a76440402a191010a86428041b2b062ec19f9642c31b07b1908241062cf2610c64106bd81ab67bd7bc7b9fec3109041e35d84ec3b0400a8bc2a3b06fac2a190e0100293b06a881d310a7ac28b30afac2f01a6fc97421904297a00975450419ff0a7bc1af906dd41bfd7ff6784fc002fc28fc6340a6a828b0067d1fcc19f354a962a0429ed7ea06289fa41aad0a68c1af9077dc00bd0a2b82a660a0d8206e80307ff81a78074b02a72068d01aa20a6d81a670799800bc0a0d4293b0a2dc1b2b07eec2b750a7cc1a77074dc00bb0a3e18c029a2078c81aa2070b84e42834070d01a7a07ed819ea069a428ac0af902836067941a70068a41a7907ed01a73081a68069ec29720a5b81a41e019e606fc1b06da19cdfe98880069c828ab0af8c2835067bdfb819ee077a429eb068f81dc19e50aa85a237002aef0fd0a2a01b20070c82bea102a6e0a5b029e8068c01fbe 0x106aec1ab907298293800407106fa418fc12c0b0dc28a30a39429a50aad428a5068c81ae7068cc282d0ab8429b1071fc1ca506bac2827068ec2e82068e95e81bb7061ac00af8028a406b984ac2c360a28829a406bb5b8c1c600a90a2980084a828fb0aacc28a30a1ac1ae5075e42abf06a841aef0a88c1ab407acc012906da130b2901bec0a3a050af8120a3b8031951410a39726150e4173a063d42a6a06406afe61710ec100494f06fa01b6406d882aae0a1f820a1981ae0076801d74069a42afe0a491bfc1860074b090a7f802c490e0a3f4296506f9c2c7f06d8c1b6106d9c1b6b0a5859e41a670a7c429ef0699802a1890106ba818f6060dc1f3a74a962a041e31079943ee1d201982c51b04616f0756f96f8068e8031948c1ec65219059530cac10a98029ee06cb029f406ad41a7806deb617b0ec1062c01aeb00297c06de82be80aba000fa101bbd06cdc2873c654219042be06f20a5e81b7807fd82aac06a9c1c78002baf063a028bd068c8006cd81b3a06cf83dc28b00a5c02aa00b080287006ab01ab54f507fc13d880b2c41ab20a0e01ff80a7f829a03951c433114b994cc3074e01a225b007df82b7206e90182b542861b0418350060b2bc1b340f50a9f8286e06ac028360a2b81ff60a5f8c4c50aff829fc007432204cb8253006aa5a941a3306ac81b3b0aca81b310a5b42a23)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x4bd82a7e476069fc0682c6f076e41de506ab81ce31429670a4ec2c730abfc29fd0a9ec1ae10a5940194c0c106cbc1af6069f42a62070b0cec2b3a17b0087542041ef107fac19e07a70b0126066ffb65d4e410bc2e4066f42b2e06698187b237079f80592fc021d0881065e01ba84e00abe82960065d499000a5cc1db30b3e429350b1b42bfb282af90a7dc1abb0a5bc292506ca82a3d0acd41cbd0709c1eed07f9c1865066d42b01a2517b066d0517c469ed97439043060d419a2079e25cb0c6c10029320b1a819bb06c984a45f400a2ec29310b1a4706bb65d30cac15ae0854208041a73071ec19ec06c8c1a6a17ad97fe3b0765f8cac10acbc010292c06e881b7e06de14dd0812d0dc82af20758909d8c2810a8cd0dd6a66130cac1071b802028b50628c1835060e81a390ba871805fe802ea1c81076e41da50b3f029fb07afc297f072bc1b2107ebc1bf90a3d46ec2a2f0a8b5c72f074f403710d4107de81c3a0acb81e3c6bc064a02aac74192307aa19f3553b0ec1061cc1b7f0020b2840082c760028aa1310b0f029aa0a5b829220a3a828a8241d81bf406fb81ae606bbc282a06ba486a60a7e01eae1151d90a810699152a1ca810a5e82a60068e82baa068f01bba060ec18f30fb06be02afa07300612e0a5ac56a30a7d428e70a3fc28a70698c3076c41d7d0a7840318c9c106ae81ab8 0x11b7069882b350a8d41dfd076941b640a9dc2b6f0e80a0842c370e60a5ed60f37773293700819f4067e019f54a3067d9f1b006ac800a08039510a6e81afc7bd0a5b82ca6066f1c0c2bf8985c32b041a26067b06cc1a3d5819ed07acc19eb062c0006b0a6e01afa1b43c2d350b28019ad674060b1c3331b3061b5907ac0006a1029a5073cce0b4d0296b0b28c29eb0a58c5d87dc4e03881c3d060d5ee4182b0a1953068a03e82b2f0a8b42aab06bc401d8c0810064303041b3e33006ab01fbd0a9c42b691b5069cd91b047d598066dc186a5c1ead0019c29300a6d02b200b2801b231818e00096434042af70a79c1bb31721f5134070e419bf7b50609c5d43081af507eec6bc1a6b5690aaec1d7312c12b066d400651018be171070e029e613306098021d48811f1060bc283f0b1f42965063bc6a8aed399d4a9735066f41b7706cf402ea15017b20abd07c81bb00a4b02afc0b5a42aa40f70a8e84a44a01ef0066c800a4ac1afe0679466c2c7b0ac8c29f90a48c1cf3071dc1c6107641080428720abb02b2c0ad802ab81aa5797b1065f42bfa077d81ff0076981bb40a4d02a58c60176a2ed7682fb0a88c28b70acdd2e019bb067b419af2601a70fb97580419fa0e2070f018610aad01ea4d97e43b0400a4981df0081af9079d02ab60718002420a5dc3001de606abc296850293c06eb81ba8430) (cond (Nat.blt j 45) 0x5806bb42933642ae90b3a41b029350b2f47c44901a3fed9731905fe42ae2376141bbe53206e883fb256010fd9828041a31067f800a40a8b42cbd7829bf07d6c333f181a25069d47a428ad5150b6a82a7f4ee0ab941d2d0b3941a029310b2e41c6b071a56cd7b01a33067f4186506dfc58c03fb19411640aaf8007b6530b6a02a7d4ec4819f10b3842abf0ab8dc0a6f41d2b0b2ec2a330a7dc2e028b10a2ec0194c8012b61ea069d41de206a903ee5d2011e806fe428ad0ab9418e42b307b9c0402da50a9e960f20a4a81e13a4f067b82a760ab8190a6e82a280b2e02a5942017a77a600a9654047142b7427d101a6e06db478818e106a9428a607af01ee4984c62b041961243f66120107ba81bb22730aad8007a0b2cc1cd12c2da00a9d5390a067a49e82abb5029b50b2bc6f01a6c4b50689cbc09f82b27067d42aeb27d073941ee1528062f81a2833852501d0a8882cb21750065101046e81a6a275068942b252e3067cc1a6d066d19882aaf0779c00a954080418b2954c62b0469c0101b28082bff070c44a818b0003102d790a9a8032615410ff265068b00071082ab220b0a6b1506a0aca82ca60b2a828e20a3a82b780a3986e83b42b6c0acb9f8c3a5de4cb04e01a280adf819ec4b7067f82bfc070e01aac5a000a0a6bc70a964280429aa073e01a029700a6f02ca806bf80190c841778 0x54b989c20aefca9c78198c1920137003842da052e101db885a962a058a96e01a6106c981a680649bb69d8e4107c9000e01c7e8182f0a6f5db105d8c2810b54108040102f616a58e81066ec182b0070b08401c7d40187e40147ec0108a400c7bc0088a400b20b3b42b6d0a8f42b41e01b829f3141c27070841c29070957b17801982db40a38c29250abacfe82aa90a99428bf3fe5f336f0f25f84ef00b8752041ebc00ba7560418ee064846b81ba20aeb418f682a961a041eec002c01a82a42a390b3942ce90b3c429eb0670610b6d02af1147fc1ba91280afc81a29068a81a260689c1a280aeac283b068fc2d7f0b5850ac3981aac060c1ee3b194c64108bec1a2a1b1002b81941a029e90c49828390e47b71fd0afc02ce30b39c1ba70689029c1a260b4fc1a250b5f41aaa7c2aef0689c1a3d0b3b42aeba84d63b042a36069841aa00a2d82b3a1f2069fc1a7e002b1c0a5063742db20aa9d3d82aed0660a7ac2a5906010a7982a340b390a3663481030ab982061b01a458800a8cc70640a7a4185c6890a3365301aef08fb41a6e1f00a2d4e06dedb0abac29e50b2fc2d31067b19069a41a66002a460a8c82ce20630a79028818083642c1a2a069e87b828b20a4d1a0aba82cea0a4d82cbe1c1be006e904141a220688c1a21068d400a8142a310b38418829e30a17c7363281a29069e47b428b1))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x42b2e06dc42b260a1a02a2a07ee01bb81a23b80a96218041929064b828750a18c6101df30b6d42a3b0afa42aeb216430a054990c68106db40071982e81eae078c02b2206ed050b6d01bb50a8e02adce98b0585098c42810afe40071901c6a0b807bd81ea606dac2a24060801e2e0ac801a7607ee04adcd41ce000b75460407c1c62071a09dc50aef02abc07a901e2c07bd01b690abf82a2207ec05e9ff83f81cbe0c1dec28283a63e6a60b75218041a730a0ec1a7a067dc00f30c1e2a0abf01fae0aae84230234075989d41c600719818e652e5ff066e95f1ca01bb0742931b041ef30aac406c222e232075881d641c9cc1c3e071902c82df90abb0853b5fd7ab437182b7252c7b906dc400f0074fc9c81c3d0718c2d2d1418e352b5fe3028e10a9d428a90aac48a88bc2be307bc55d4293b0076314055ed50dd82c10aad42e10c201573001d3d0dc6438041c38070f850ac0b7cc2ae608e993802a7c6230a3e800ea0659418f7063f02b2307bdc28316f000b743405ae42bfc0b7320805dfc1aa90a2bc88000e7269076f81d38070d01c3a0aab81e76077f81ee606cec2af00a7d1fc0e883c018f9072c21d30cac162f7240699400e30e5074e099c1c36070c81c38062e17c94816cd35f3070e97c428ee0b6f945f40b09d0ad5b82e1d06010a3bdeb080aeac2b270aaac1dfb0abb41f7f0b6 (cond (Nat.blt j 48) 0x10fa26806b925cb106c127d07dec1af1064e002b20b790ae42af00a7e829f626f060f41e829706640020b5d40133072981ca02419266606610b88050aba8296e662081ee852807866b26d0a59029f8004c81e440759c2a7107294832e0b8b598019250aeb42bfd0abfc1bee516430a041e242280a99a1650c681004bc506489b071f01ca20e163b476102af6079982b3807fa821b54f453c177602c30004b830abd42bf5072844064841c7b63a06b0728d5a49b41d710a8ad51d8c68106f070004b18071e419a50aecc1c7f0818ff6384735ba072858e98e56c89ac1d6f0aac5fd0293507063b004ad7071e0f0b8cc2af20aca82b26060d4246f0a1c82aa8064f419a43e6066cc58428b800e0abc42e32071f56cc1f371840ab841d652c01908401ed54219041ca50001d508c1071e56bc1c730abb418300b8b82b2148197f632066b9d0a2cc2c2f76613c068a41cef060bc4f8006c125071c890abb0182f442cec0a7e02a4f801bf606680193206cd82d34181f3c077f019ad0aeb01a2366e0ad901bbb0b0b9bd9df01a242390718bfb0c8241065cc02150881c954319041c7d5ad0ff5a807e95ca10c6817b8001c6d060a069440b8a02afb0a1942ae707cac182a0af842ab7074d429770a4ec1b734b22bb326410a041ce80aff994b106c1003f41c6a071c02f82de407ac81eac078d01efc 0x10a5e829780eb0aec01aba2b4066bce80df81fb20180b016a0b267827b0abb474c2aa5077dc1b2912b0b9c82b6107fec2b2d061d03b83b418720b094406bdc1ae50b1dc2bbb06ae4db41db55f85f05f50c19ae069b02c653b606a99cd25cf18ac107ae00589e42aeb73107ebc1eb73680adfc2c3f06a90ed00542c82b49e81b230f2070e02aea0afe81eea2ac2a9074b8297006bfc1c37263068b01d280b0f81c7c32f0ae8818e733f06bf8ad0ac001cc40410a6dc2c3b06c8019aa952c71b041fb4002ae10a8940190c801061b40402e740c22c2c230abe42a23077cc1d77123061b02bed0ad942b250a6e42cfb07fdc2a3506bf0186a3fd0a5f59c01abd0a8949cc1afd06bbcaa400a70afa0297a0af9860abc8186a3fc0afb99bc1b330ab909c8296c06cc8a9c1d2806c9400a81600a70ad38298d0aefcaf402ea15810b7b87202be60a5f01a6a0a6802c720af902b220ace84534061a0fe96a59ac2bec06cc57ad7909e4192a064802ae40aeb8296a4a42a527006c8f25f992c11fd0fec988047f82ec2b78004f028ca0a5e42aff0af8c2abd22a00a87550418fc063b03e0021d44812233aa001d6e0c013807f066c419210aae4192322600288507d0b9a42b3a07fa832b40b798ae42bf80abb829f863a0a5a03dc3e0186152c060fcfc96842bac2a00b0d82afa0a6b99bc297206ac81aa6)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x42ba30a0d57901f2f070d42b610b1842e418a52b4063a42a770a8fdef81c360aae44b1a9822ab6236bd070dc1c6f06efc00e40670bf101f2e07ac02ba2070d01b6d320dc6fe3b042c3f081b22071b42c7b5ad7ad2e416a16d0779400bd082a7007ab82ba00a0c97842b3e06b981bbc065e4ddc1c3407ef0afc59401760be0bd0640bf5537c2ab1082af70aafc990293f2b0716ec1961063941937064d81b3e06adc1c217ba133064e819380aedc2c6d06abc8fc9841b232a70018c5d5449e0aac01df6068b44d8187f56a6a10b9f42b3806da42b705bf290c0b097f92f1ab5a8988d7ecad02c2a0abe829e60a5f9a902e42e9fdc183d06ed41936070d83001885d02e8187e1350acdc90f70b0bc187c45d0aabc1df5068b02c270abdca941b772bc15a8c2e02e5fd8183c06ed019350778430829e50b1ecaf41b2b001bb80c00b84ed070cc1b732bb0ec01f0b80bc0b72a70b1b02c68061f0d941b67065cc1dba07fb81ca63670aeb00782d85c02e0a842af31310b9e02b670aeec29790054322042c7c0af8002d50d412b306af4dc402e15181197ec19b15f35f8069bc2c683b906aa5cdc507af00682dc2c8b9c2c290abf42ae11a23b00a784297b0ec0aec41abb2b56a437f27d06dbce84ad01fb30a5e419b00190b60b112c0acb8187567927c06db8acc22e60b0a02afc0ab80684ebc29e0 0x41f2b00e0a890296a0ace14c82cb817807bb8034b0a43d21230a3403f02a231401d8c9810acd829601eb062f42eeb072ac183a0adf02b780aec0292a07f8802590c01066e43acba5fd02c31ec9431904b9c1ab17a407706dbc1ba8131078a8292a0afb8eac00f82c8302b330a4f47a018bb2370a5942b7d07f8c1ef107bb42bbf0b2cc28ff0a3f42ee83c1ab50b75208041b300c2e6c6e40076434042e42aef0a4840143d42af4077a01961ed94319040142dbc0070af9401c6ac197e0061aa36a0051a906ee80106a019ba0031a7066d00086981a210100adb02a7e07cd01ebc0aeb828601ff0b5b82ab222a4600d0c829380b2981c7b526310a042a7f0aa85ac8af99cc38c00ea382a7c07cc81eba0aeb07f42d6c0aac10f818ac0a0f82b6a0af98606c89f9c021d5181096f53a41be65670a9fc8a0b84006f0e7302a7a07ae02baa0a0f02982b78107d01f301fb0b5a82aae12512b0ada018aa06c802c7843c0b1a05a528c8997ac2a7c2b2547630a04b8a5d718ac116906c981b2506bb819e337f07f98006c14907cccc942c7500c6317040310c4c10a9d41f2b07acc2ba51f60b5942aa9437070dc2b6306bf426aa0a9dc2a3f2ad070e02abb0aadc4b9aa01b6d10b8c1afc005ec193c0a9d01f2a07ac82ba41f50b5902aa82206716e30a26202b2001a05e83842c710b1d450a9cc1eb1) (cond (Nat.blt j 52) 0x4ed018395fd0a0902dd042010b2fd5058c2c100f06f13c13e1f6697641c05842dbf0ac8c1eef0a5b41af43aa0a5dc296323b6550e413ed00985410429670658cb884062ac1af77e406dcd50b186c1069802bba079a02968dcfe65a042c2d001ac1944dc29683e90b6e82afe0a5802af60b3e018fb0b2e01eec06ddc2cf4060876578cac1001a01a419484829663a30a5c0293a0a4f05101830060b4607998031885c1954c32b042eeb005101981942e82db50abe41ee50a58c2af1072a02b2b0a4f41aea06dd96d42cb1072f41ba800c3818a2070f828383be003060ac1828176079840082ea400188b782ea507afc2abb0ba84da02b270aaa49b420a50a5842eaf07bfca942cb50afe42bf10ef0a4cc28a3070ec3b43b806c5184b5d06120a07af82aa80ba902aba063bc2b7e0a888293e077902ca80ba802ef90a5ba50eccac10b0ee50ad86c107de81ff8d95e43b04292d0a4e4dfc2a3b2f8061ec1c370a0c4edc018296200536d0056829a40046829a70031280a6a000c2b02cb50020b2e004d6482a290acf4296b0a59c7c818e42c6072c82ba30a4c4207f9c1eb30adcc1df10a7dc2cbb56e0be0120a8a0296a0b9d820a40adc81df017b0b2e800a84155113c4802a270acec29651f00638c41429330b19c2dd50e012ed07fc81fec2050bbbc183e0aec01b7a0b0f83c95aceba54f18ac1 0x10020cd17d07400340806c003602caa003342aab0030a7078c00082cf30020fa01308a1760c2d630b2d4199094010d8c010c00954360400c83e70020a50a688006c22a06e0a5105c0d06fc829f7067d4db8be020abf42cb7064c828630b4dc2a650600af84ffc3cc2caf00b06c302df0064c970aee81eba0a9883c8014288297d006060007542604015e53000507ee401819c29f200507732c00407a0b29000c18c29a70020bcc400620770780790727c59018429771829eb0a68c282d07eb450609029733330c28330b2ec1d770a9cc2c63062d41b21d94e53b04fc42878001d81801d557459df16206be840a68403150d410a7a0282a060841e7033007ea8297000743240429730b49c2c6b062c41afd24fb82c350a1d4fc00072481bd90b7882b2607bc8432d))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
