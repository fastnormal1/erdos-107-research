import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,false),(837,false)],[(1931,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10018403b724c101600db98404020036a600100600ca98204010032a60010000000fc10b100ba984040342bc02ea5d81004c0032e1c01001e803661c41001e003261cc1001d803261c41001d04a002e61cc1001c849802e61c41001c002a61c4100400edc65040000005f0403b718c100700dc9650400a500db9610400d60026c00a1000008f04032e58c100b00fa9650402403aa594100700da96504014032a5941003340092001d019c02ea588100700db86504014036e18c100d00c98610402c1b002e6184100900a9861040240325d84100706600b97610401402a5d84100288400987650400a0000001f040261d8c101000ba9560403802ea550100c00ba9520400ad00b87560400ab00b87540404c02e59541001a0029d940100000033c100ba9440400a200b87440400a000b87420407c01d95081001f002e1cd01001e802e1cc810000001bc100b96350407c021d8cc1014007653204007000a543104006e008543304006c007543104006a00654350400680065433040066006543104006500b872404006300b8722040000002f0401d9488101d00543270406c0150c94101a00b8712040000000f04021d84c101200c321504040018c854100e006321304030014c84c100a005321104020010c84c100600432110401000c841c10000002fc1003210304000000ef04000037c1 0x402761340edb8780402741310dcb8780401300fedb5804013d1ed0ba985804012b0dcb7580401670fb97580401650eb97580401e50ba97580402660fb87580401300ba87580401200fedb4804012d1bd0ba98480400fc0edb7480400f90dcb7480401b70ba97480402380fb87480402360eb87480401200ba87480401af0ba95480400fc0ba85480401290b9754804022c0b875480400f71a70ba98380400e60edb7380401a30ba97380401a10ba95380400fd0b975380402200b875380401fe0b874380400e91790ba98280400b80edb7280400b50dcb7280400f10fb97280401710ba97280401f20fb87280401f00eb87280400ba0ba87280401690ba95280400e50b975280401e80b875280401630ba94280400b00ba84280400bd0b974280401e00b8742804017f07654280401390ba93280400a60ba83280400b30b973280401b60b8732804017507653280400700edb71804012d0ba97180401ae0fb87180400780ba87180400a50b975180401a80b875180401230ba94180401a40b8741804016307654180401a00b873180400790b9721804017c0b8721804013b07652180400640ba87080401760b875080401740b874080401720b87308040131076530804016e0b872080406c2e9c4201005a82e1c4201004a41d94420100400fedb4040000009f0419403b72d410018c03b72941) (cond (Nat.blt j 3) 0x100e9cad72e4c864100e972a4c864100e8c5f7260c864100e84bc261cc864100dfff98c864100df7b58c864100deff18c864100de7b18c864100ddf718c864100dd7e98c864100dcfa98c864100dc7298c864100dbcaa6a58c864100db7714c864100daf294c864100da7254c864100d9ea54c864100d97d94c864100d8f994c864100d87194c864100cfe994c864100cf4cfd950c864100983fb728241008fbfb718241008f3b7298241002fffb658241009808e3b7258241009ff2a5d824100bf09fb261d8241008cbfb714241008c3b729424100ad88df2e594241008b3fb70c241008abb728c241008a3b718c24100ab88bf2e58c24100c879950c24100bff1950c24100bf69950c241007fbfb704241007f3b7284241007ebb718424100a808872e584241008af2a58424100af08fa61d84241007cbb7144241007e72e544241007bbb70c4241007d72e4c424100b9d950c424100b8ff8c8424100b87b4c8424100aff28c8424100af724c8424100aeea4c8424100ae7d8c8424100adf98c8424100ad718c8424100ace98c8424100ac794c8424100abf14c8424100ab594c84241005ec3faa6201005e43f6a6201005dc3b6a6201005d43f2a6201005cc3b2a6201005c4372a6201005bc7fc3eea6201004f83fb6de01005e43fae5e01009f03fae1e010031a000413d0031b10021b2 0x10129109b261d8e4100eebb7294e4100ee3b7254e4100edbb7194e41010f0ef72e594e4100ecbfb710e4100ec3b7290e4100ebbb7190e41010d0ed72e590e41011c8fd261d90e4101294ea3b7150e410128fb6950e4101287aa550e41011ff2a550e41011f48af2e150e41011ec8b766150e41011e48af26150e41011df25d50e41011d4f8a61d50e41011cff9950e41011c7b5950e41011bff1950e41011b7b1950e41011af71950e41011a7e9950e410119fa9950e410119769950e410118f29950e4101184de6a5950e4100d8bb7298a4100da0d83b7258a4100dcfb6a58a4100cf3b7254a4100cebb7194a4100f80d872e594a4100e83261d0a4100cd3fb72864100ccbfb71864100cc3b7298641006cffb65864100cd0cb3b725864100cffb6a5864100cb8ca3b721864100dbfb65d864100db72a5d864100fa8db3261d864100c83b729464100bfbb719464100e90c972e59464100bebfb70c64100be3b728c64100bdbb724c64100bd3b718c64100de85e36e58c64100de0be72e58c64100c8f2a58c64100ed0cda61d8c64100f9f9950c64100f971950c64100f8e9950c64100b93b728864100b8bb718864100da0ba72e58864100afbb714864100b972e54864100c9261d4864100c8a61d08641005966150864100ebffb0c864100eb4acbb70c864100eaff28c864100ea7728c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1017a4f8e0ca586c10179dcca586c1017954ca586c100e9e10e546c100e9610a546c1016b14ba1da4c6c1014b21d64c6c1014aa1d24c6c100db614a4c6c100dee10a4c6c1014921e59468100eee0a59068100ee60a550681013fa1e58c68100ed60a58c68100ece0a54c68100cf61658868100dae12588681013d21e5486810168d4c9d86c1016850c9d86c1015fd0c9d46c10158509d94681014fd5ecc9d94681015e50c9946c1015dcc87182c1015dd50e982c1015ccc86982c1014fa1da842c1012fa1c6582c1015b4c86582c1014e12ea1da442c1012e21e58c281012da1e58428100be6164c42810158cc85d82c10149509d942810148c85d94281014f4c85942c1014f550d842c1010fbfb729a41011910f3fb725a41011bd0ebb72a5a41010f90e3fb721a41011a50dbb72a1a41010ed0d3fb71da41011990cbb729da41011e7fb65da41011dd0bbb725da41011d7faa5da41011cff6a5da41011c7b6a5da41011bff2a5da41013b3fb61da41013a908bb721da41013a3b6a1da4100ffbfb71964100ff3b729964101088febb7259641010b7b6a59641010aff2a5964100fd3fb728e4100fcbfb718e4100fc3b7298e41009cffb658e4100fd0fb3b7258e4100fffb6a58e4100ff7b2a58e41010bfb65d8e41010b7b25d8e41010af2a5d8e41012a32a1d8e41012990a3661d8e41 0x661f14ec101aa98aee5b14ec1018d6a5b14ec101a9989ee5b10ec1019de56ea4e8101bdd52e98e8101a825add4e8101bce55298ec101bc595298ec1018f21d658ec1018ea1d258ec101bad1f615258ec101ba5d5258ec1018d21d254ec1018ca1e594e810129612594e81018ba1e590e810178b72b8cac1011be6174cac10119ee365ca81011ee61318ac10198978ee5b14ac10188a61f0cac1018f96fee5b0cac1010fee130cac1011c66130cac1018e25ae10a81010f61525cac1017da1d658ac1017d21d258ac1010de15258ac1017c21d254ac1010ce15254ac1019a97b21da4cac1017aa1d64cac1010b61524cac1010ee12594a81017921e590a810109e16590a81017821e550a81016fa1e58ca81010c61258ca81016ea1e54ca81010b61254ca81016da1e50ca81018a50dd94a81017c0fbae5b706c1015eea5b706c1017b15b6e5b286c101696ddb286c1018a21db286c1018e58cb286c1010fe60b186c1018d5ccb186c1018cd4cb186c1018c58cb146c1016f14f6e5b0c6c10159ea5b0c6c1010ce60b0c6c1016da5ad0c6810189d8caa46c10189d50e986c10188e4ca986c101885cca986c1017fd4ca986c1017f58ca946c1017ee4ca8c6c1017e58ca8c6c10159a1d6586c1015921d2586c10158a1ce586c100ed610e586c1014fa1ca586c100e8614a586c100ebe10a586c1) (cond (Nat.blt j 7) 0x40773b8fec6a0405b1bafdc6a0407bab9fdc6a040738730dc9ed6b04073672edc9ec6b040761da9ec6b040773d97ec6b040730728dc9ea6b04072c726dc8ea6b04076dd97ea6b04076ba97dc6b0407e8a87dc6b0407e6768987dc6b0407e4766987da6b0407375a3b8dca6a0406f8edcf65b040573bafdc5a040571bafa65a0406f2dcae65b0406f0dc9e65b0406eedc7e65b040774572b96dc5b0406ffa96dc5b040732987d65b04056fb8dca5a04056db8dc95a04057198dc95a040569b8da95a040564b9dc65a040565b8dc65a040563b8da65a0407606e1b96ca5b040720987c65b04053fb8ca95a04053db8ca65a040738536b96dc4b040537b8dca4a040535b8dc94a040533b8dc64a0407306b1b96c54b040531b8ca64a04052fb8ca54a04052db8c954a0406ea879654a040726b96fe3b04067cedcf63b040722b96ed3b040720b96ec3b040676dcae63b040674dc9e63b040672dcae53b0406f84f6b96dc3b0406a3a96dc3b0404f2b95dc3b040767b54dc3b040765a54dc3b040763954dc3b040761654dc3b040521984d63b04073d54dc93a0406e6667b96ca3b0406794e7b86ca3b040663b95ca3b0404e3b84ca3b040733954ca3b04067e987c63b04063bb95c63b0404bbb85c63b0404ed984c63b040729b54c63b040727a54c63b040725954c63b040723654c63b04066e 0x10fda87804dff6a3996c15e45a4e654219049ec1bc6e4183601e9c3fb696010feda88043f728e010fdca48043f7296010fdca78058f83f72a2010610fdc98805f8d2d9288fd8fa0ed0bd147266ba67800ca83104bd47d5ca5acc7e50ad47676f16ab37337526d1f12371615b95e757f1b7275a94c63b0418390ba43280690f186c1074310804b397bc03720d4100dc935043f721e0187c932a04347d0e90095320055c0000ca951061f2552810608950a586c160057b602e9086013605f6a4c932a044f405783e43a200ca9710599478da85ec0ed528da9cb8dbdc79cfe6a1f196c172033a7606be2ba00a721405cccd856cd9dc4b4af690b186c16e60ba4208046423a7c542a0799508241542960b042e2a3255281003f7152010af542c31b04800f9ca16f093c4f1eb0a36b300916e17e42667013aa85dc3b044cea1f70ec100875360403714d416ae6680e80b40a822a4680fe0ba54280578c1d084201c6542190404f26be47856600a873405fedb841e42e0c820100b832404cbcc9d84281155f08e804e31bd6f7060b95b528485d8c2810763108042e0842015a426201ceddc373aa628101ddb727f9ac101e876a7f9ac1017bfb67f1ac101fc3ae7f1ac1017bbb63f1ac101e87ae3f1ac101d8bb73e9ac101797b67e9ac10179bb63e9ac101de7ae3e9ac101ddee3fb5a8101f82e7fb1a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x403fb68010686bf52f56372b00dcb42040261d4414f527b2e1060063a5eaddb427670753a30730018b4472560009761304f942e10ca012a415551cbad31d4a810c7532805d0a586c13dad4053a00e6535047080097f00007532205ea8da8bd090b842180509cc4281197011cd29faa54c241ea953190509d4c281427531a042e1082012e867e302d0842012ad3254a81011aea5f996c11681666fa0fdc74805d3254e81749632a05d3254a81a95e63b059d7aa54864107521080407e8434462248f86b818e15ec6002dd5101b7da95a052a2df25528113b4735e35616272bb06f06391eb7994c4241217430a04de42e003fe0bc29af8c23c7666fa1a82364b238b4007e16a500dcb72059e01834750f13f10b8ff83e9bf9af0ce88e9db9be08f88d3b6994e411cb1430780633eb24d38036a554147e011b52cc3bc2e995201019cd0dc8cdbbd38dbad527700da85504947a0109d3d4fddbdcccdd9c8dccd56ddbe76a7996c1010ccfd5acc8c5bbc8adb85d254ca810b7532807b6a54e41b7ca95a04066a4ee32a73c0ec42042e7362281785b64a80b74328043f719601b7ca54a0437252482a1da8e63b041e58e000e74a33fb4e93eb6eb32773b22b4296a92276e56fd06644ee50e4486df2a52815aa5eeeda9439061e94ca81729430a05dfc06603f64e43e66e63227362264242206bc7746fe 0x10b841080402fc37c007532405cd42fc006480fc12ca1f2a56817b5062a13ac18ae4ad5bb4fb5a96af0fed9880402a58cc1875a63b061d698ac144182f87ca53a04fb8f88e3f6374378102e001d4840172946d0619c9be1f28ca8101a9e54e982c15b2952a61b0450a9217530a05486982c1061861f294a8100187747f7790704a70629029ad3654a81524d95e63b043e98df72bf9ac101fdc19350a007907a07f531a60b040063fc18714b57b7064cd8c41d818630669801d4c0815fc181b10c01b4bc19c9c9084785a67723b206984ca53a0437210a013e4b4ca53a041ec02d0c90101ec4192d00a961104db1681ad21f299681653a10b04ba01942e10c201363437520a0594a842c10002a5944167b5ad1f14ad4634295a90707f133787ca63a04e9800dc953806df7256813bb0ab018999f0cc1ca58c281060cc04b62b44a800b85440418fd1e12212ab52b1ff1b1018f8ff0881e800060e5bf41e81e50465469061982f92cd29403fb6881077094f95c9ce914727342b27700712ac2f2063e9ef1df937780a63b40a4001837063941dce467061902f12c4abc025d8cc157049990025d80c146d73739bacb063b9db42e1502010b8542804ab5509d86c1547632a05cb457d51c84281b4c972a07aa5c8641010adaddee6a5f98ec100182b6ff6ef06c06b00fdca4050d90e818370af4a4476) (cond (Nat.blt j 11) 0x588d96272672650f52730dc8708043721ca012a74fd3f500a630304cd1d800129008421404210842010678c021d04c17ae007421004fc418e700dc96c17b040678018a2060b9212b12a46c873a91b044a32994c6410b22680074819ee5ad3712e1299ed7ec69499f728c42415b0764654a31b0403290501075410804029040c1001a169c624dacaedced9d57d45fc984400ca63605cc0ff18c68c2c13e54a7067c818bb1e813100da1690ae19c85f075ee23036a103809d17c88f9ce023223e41419f1062e8bf84c12a079c03690645a36bf77f608bdcecfe61cf286c110d98ada9950864166f0bd17927110bfcefc2e550a01067b4c8878d2900066bc18710fa0f90f4a6531090404f7067061ec02994cc100a953705c0d0fd1ccfac02a4c4c17326362f030ef0d3c03bf061dd5e4ec5a5b54f7063d14ac03726001063e81d5086015ba9948641006521307e9948641a6521090594a886c1652a31b0419311fd6651aa0ed66162d77537bb74ca2b04b9a1d728ec17eb7e33b10753208044a07980298c8c1632a10b041f03fadd201fea320905c8b257a8ec1952ca1b0594b286c10fec98806df719681b7ec65a0403fb19411b56737b339d70006181588de80299494100a6535052e9da87065e8ad8a919a1991ba9988dd19528cac1652a30b04cf0cf83909c98868c2c1061ad19505d48281 0x13e33a737573320192f069f18c58ec7007654004d9018b60698019221ab007642205585098c42817f67f4520a65c31b0419cb9d9468c2c17b600ef4dbdcb40314c8c1064a01a756323a0068d4029951416772e36e57b3642a31b041f99528c2c1463461069d0193d1485d50281721a30b05984029d4941063b80085210804995d4a8c6c14fd063ad9068c2c163c078001a2f6fb3e53e368021d51813023326b62fa2e61c196843e7e04b07003e3008542604021d48c106989db401d0c80107432080418f506a00192e06994ef1df9ac0bd0b815a0196252c62423b7ba063d0c913e96a63c51b04f9cac61f29928177a643a51b058c6942c11ec001a230b43b3063c4c9dde5aad6b4aec193d5272fb5ff7357b5063bc18ed4cbfcf8c48018bf5295ab0094320041820063a2a5f14ec1a94c53b06a4f146c1062b50dc193306495ca4c4281729431a050c5942c1004fd8657067eda3ab6cbfc192177142b53d0019701419fa062f03721d2011644fb189dd9c7a99442414a0427510a04006684196c062d0ea8e068b418e42fa00c9653059f55fcb84ab4192f4f900dc984057c1c99e9818e00e538bc0032944c13b34233fd4f9475461642a51b046810a8857a7f05a01b7062ba50b146c12e9b7dc94a044adfcaa1314ec1575edfca8a0613718e810ed84280402e984ca63a04494037f5b907a2ed)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x43898c7142c10e30e20021f10b30eb06ab50bcec4187d67d065ec006c8d033600ca6530418a906abc19214844b3469a65c32b07299486417e913a77b1603bd001aff7fe7306f4678632360636067896b019b0065d9ee9db8183a065d0197242c0a84724ba063c17a93d8ac47d128a5d314ac117a066d418f5749210a06a1f14ec1a8dc97a06a4b146c10d8a418e3260b4da92a058b80b4dc63a061f718e81062fc3b61d2010b1001aa1063cd7ac19e84cf8c506bd028c44af3e90c23a143b0a512e2fb7a9001aed7607f26265be0a92a50a4476001a330a14ad06bc80210c901303b9ee90e1fc05d56f0a8c0068c579c19e4069f418ef065e4b21d8c452d53700a961505bc002a544c10a46fb36337b07f0eb16b7b7066a40068b81a7a063b0c3bc4285fe201f44173065895e9bf8029944c137900a951705be05880069dc18e924eecee41973005421105cf030641bd0794244f44ea6f633e376064d058109cc8281064f42c90b40068a01dc1881a7d5f800a9657043298ca01007632204218c820147c064e02b50a059c194192e017cd6d56f41a6f0638403298d0100ca73404032a4d0100dca3504de5bcdce40298c4c100a7313053ad3a41967469111dc1ad706c53709632080429402e10901276064c41831016c019ad0699818b85fa3e406f241930632366069881a82d821a6001a6b6f5 0x56bcbb04c0196b84da63a0471418f000d0fa654804c8a17698e813c03f698c1632c10b0418eb061eea771968153206590b9404a906ba819690dc8758047f92a87fc192c536772762063c00141aa900a96530400c1aa500a865304060e0c4f42cc021508814a200c59ca4dd5c94da41b22060ad1edc8c1ae6292853f41b3c062ddebcbd13943cc4fc1ae2065847d82e14ca0118187253010cb0cc217718e810ed854804049c84d8c6725371201afe0609cd953e41b387ab477062ccbc13843bc4ec193d47f0dc9758051f01abd1f11f506b85d52842c1061b65cb286c123072036c064905fed365ca8136300d7220d3a85c9c80db01abd4283f67b8060f1ed05d12c04f06054210805bb5b945d419bb5b71c600b6fe36a06be5ae91c02a01abb1c1d9086010fb0fd00a642505090fc8187e060e1ec05c05c92b04e0215086015b36e96e1066dc2e144201751a30b040141af17fa7fc12a0a04700ac0854208047952b4010c808106abd2c02fc01d4c8010f80668c006ae819b6064a9a062d0d80a0653853ba4be06ad819782215b8749652a0729944241063f02fb2a5d46410018f419633c2018b006aadce9a898f0da998019ec5b65b406681ab9f90186606190197e065d0eb90d95c11c919819700a45b826000b9841047b02e50ca0156c0e20b1278065b10a58c6810bf0e0062c58d41821) (cond (Nat.blt j 15) 0x10dc6328051b50ec187d2ae27f1aaa84c63b0469bd95086413626b71a606784196f1a4ca9f65b04007f52347352506ef9985157f27b06eb01a754373a2063c4bac006c981f82881bbb53c5be3f422a063b018224f44b44a2724009632705cfdbf418e500ed98405180196a501a2e47038506d8d0d90d1de3fb698e41759530c6c11b206589d28fb15d019f8069c1ca59068100197a068a81aed2c9d06e5276a069f01a419fe0074202061f7252815250b0c2c1601a21571a94c31b04a0b85208054a504281259070c2c1001960074065c950693a606de5ce1406da818be7f44a6474060e15098c6c16ef7e9064f4fa56bd000b9851049a86bdd8019f421f181a203110ba6428055a69930c6c10b85218054a5906810109d8c6812766fa0668005a75eb0087426055810858c2c1221771928187dc64a043b614a010ed87580578d4d4a9c0064641b6972818fe019e000c6545054e590b0c6c100192d06158ef403ee98c106ae8ab8fa65a04ff4fd4fcc19ff066ed6edafa6b052a0cd17e94e94e003f6a58100c631304cc018364b67b24644b200da95006e3b696810eb542807aff65681064a8006ab1700dc8650503684b86cb061908988b88f4cb21f7196810a40ed8728052d14c03e04060b8372996010618ddbd8cb282c153e1325b213301118c9cd8c3e994e01113532610b0418a7 0x1182fc18c186a4f40ee7ec61390192257436e338349b01a6806ffd5d92a0b90becbb01c06e01bf70720ed00ca95505c070066dd7cfb6bd96c1063c839213694e81065a59c59ac1a7b1f23a53fb1f0fc63109041ac00eb06d901f1e061953bc2e83a5f9d34bf063f55bcda4ccc82670698c1bfa5eb063955c528cb9d2846cc1b55b41d4c42010b85318042e54c60100631030419633a80689c392a5718ec1066bbf18c82414cfcc2fc3b800e4067803a17060f8c4b84f400dc656041bea4e756756900ca65004ef1f90186e00dca5504af4facde419af00db855051eb194c42414e9342ac19a7431068f4406e8819ff00eb954053b0faae3b65681066cc07aea95dc3b056e5ca54c68106ac0006cc82f42e4c060cd2f42a02dd4eded41ba9069ac1a2d1b1007542204bc89f9bb819a628032594013b1c9542190436995201067d72a54c6411019ec06091099a88197c2bfedafc6b05587f194c641002c4ca9d2594e81062f80066c41b280b307e0818294b30ad1a72756e5065f41a612b742507f1048819e750af5fd4006c9c19b00b20ae07d5ee442b0ad94c1898a8c406df81a601a62b92e82bc27453c653c31b0419e56e3a97c65b04197a001b240ad0ab394c4021951815ea0790a862227f0864328058b49a81a37691f41bb02c0190c5c10065317040318c44106f00c64150403194541)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x106db81be816406e068c8ebd2d8bac1a7006ed44bc1bd489a641a81c6b065c8182860025905811b8066ed9fd9bc0259050100942110402a48441066d001908441063ac02a440c1063b9cf8c0dc854804cd4cd0190cb43ad509842c1064062f0dcc2dd0820163962122f2fd06aa41a7d5bf334162062944532760b04aac4f617298e81002d0c8201547320a06d365ce81973ca2b04013306edc8070e9fdd3c432994a015b400a96350418b1563531062a419b3274526310a05cd82e83721420162785ca64a0478c006e881b3712d6032994e01070cdfc1fc96067e8ddedf2996814e97690f6416b418e553d0b7542804197006288182206ac049446a01f11bf6220bc0b4527641a0549d042811e5001b3106df03c9a9cb901c2684ca73a04029cc0c1062fcf068840372d48106fc01ab233b742a30b05085cc2c185ca74a06d729d2810dc85280402d5090167c0b5210804006ed03f0c8832995201064a52e4bcc02e150812f30a800b7546041a3b009631504dc8ae95e07b0006db03cc388290198186d4f75790f17ef6d39d5dc192537133b412ac9bcb9c1a6b2fe070897cc18ed0c19e100dca650418321f96222b3676003c41b6a064061ad3d43803bdfb594e50648d5d4dbcce4e26d069a41c205f15774a92ed1b906fe119c2068c4ec8196f5fd060dc39c19670760f80ed0fa0f9003c01b69 0x1061cd3d4606dfc1b2906c9d98402a5d541ca9743905394187b4613f52ea0eb4ac76776d130b95ec3b07fb0c4241001c6d062883bc1b3853e06ce818aa064c81cba06d901bfb536067069d02d080d8a90f81a2c0e80818786a42e706df16b83b40071994e51f53b56c50c401a4064a16a01a2a546310a048d99f41ba7007520205ca550281076061cc0259488106c98016116212667906dd401d48481729541a0654b0c6c1061b81b22001a7d17b3a32c3991d4193506aed5bce071ac1b7906cb41aef7693a6629066a46d50e01b3506cc433b55fd2018ff06acc6ddd2548281201bd10019a70bb0e60e967f06ac4ed32a5cc6413ad001a7906ae58069942941a6912a3730a236b1d606af41abb182066a44a51c50063f4bcc3b019f30a306abcfd4e957ec1b29005d97069915a87201b2806ba81ab676424e84b624066902e54ca010e224ebd7df2a5d4e41063e01aac742931b046bca068005d85c9306981106ae0015084c107f067c5c8418e106aa4a0bd5650096542043719520106c841ae306ab41aaf0bf1ab4e3ca952190402a54d410ba3fa0b9520807b6a4c641ca9310904e901a307cbdff698c641001bb4241a361c1aae076068e81a78071bc197a0fa462063baa37196812e35e93f400b753404f80ef002e5cd8113b0b93208052064bad36a4e81025d50864133e069ac18b1001bb9) (cond (Nat.blt j 19) 0x11604e300a5424041b7c06da01cab00a9523059b418bb009542005295281b981b7406df81becca9431904ae91b6a4f186c17fa069800181c37ec6421904258c42010c63108053909d4186a0619018743d006b881aec062fa5d7192c106ef41aef408b9146e48186b007801af21e20ee06b801ab20a106ab9230b062d1998197e073a418b206590186c062a01b6606120cf02ec18bc06bb840b54e2285b818746bc0feca88049cbfb190a41305001c651bf3c197b0eb06abc53390b8062e41b676636390738890739818a55e1065841a2b0b107e06aac1abd0740698dbf45d41b6d541ae7752931b05d6590a8117e177b5dc64a0438838401bb06bac6e41e81aa72c4062ac1b3f6850738818a163f5bd062b45ec18bd0c1a3f17c652c31b05ad05b801b906ba46dc1e01aa52402615041062a01b3c5c02195081072f8187d63b064e41973062a438c1ab50aa4b71630619dac41abf2680754208042d508201062bc1baf06b85d6508281526ca94219050fad76a52814f8006bc1c01a7d5250bd33a06abc1c2406bc59071d94fd59c47c3e92a5506bbd68dcfc18ff781881bad06d841b2306b9c036e5441543f87abb654c6416253e706462f0a2064bc01ae06ab96071cc18a83b456412306d069e82e81bb806a81488cdc1ce2073801b601e40f5758542a0448c1b69064dc18af067f41b3b 0x10be06dcc1b710618c1971073f41bbf06e841b6b06db5abc1b3d00a76130402a584c1465061fdfe5ebd0e654e986c1071850d51941b623b56b87a843f43b0b43108065ce986c1d97e65b043dc022a1b80a63108044bc18a900890019084c1066dd70b3081b3b106d57dc2d01c2106ed41b6323f0b60f80aa003841b6606da01972177a97c95b0429c0220071ec2fc1b6606699a8818419a0060e81b7e06ce1206eb10a594681065d445f30b006ff41bb106dcc1b3d06cfd0b5d0e58ac116f4e51392c1a7c00dca82051d8193f4aa1f347306cb441419e7001c7774197c06de8e06cd02ec1b62066899f81d23068b856e642ac974219041ced06fe41b39201a790658c9a01b2f064f52a01b2b06594306795d24c82811f0474473463135001baf0b70e71ef111cc00b706cf99071a018f85a4073941a2a4ae073fc1be4065f99e84bc1978060c81baa67c4b04762e00094311050fc506eb42069cc1a717754ae4225bd001c710a65cca5842811eb00c961304193c4b1064d829c1ae606cd0f904fc0073e8032a4cc1341970069b019340bb1e806b90df45f0f8adf6a528106fd58f403b6a4416f406cc10a001ef41f4a40097421041ba05e206880af5bd81ba406fc85e0b842dc9069a0006bbc1827074e8e074841ba1063cc9065cc196d673008542404fa0aac1cb357a06698fd18d801d50801)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x12fe0096422041d90820176676406ff01bfa06fd81c6e06fb98f81d73069f0019508c1064bcce01bff10506cdea5f192c106f981b7233b0aea93c31b042883901ae1438061ed3f13b4026a1396284621f46ec13b067a00265639066a418e9874a63b053f1eb819ee157980073ac1c710a406006cc4806fdc5061e419a70639c1b633ef7c591ba419e36ab43f16a074a188da9c02dd48c10853108041dd806fcdbad3e5eac19eb0ca5428057880263072e81c6d11c06cb42818850edb9403258cc1067899d018e02f1066e81b3e0ac2f713fb5ca64a040260641b2a071b41f5a067b819f0067e81b7e5c19e4067810069b93993941c73397f80329898142f4660dc94806dcc1b654696e30668c1ba100dc98605080cc80072d08f41beb007542305af031d0ca014ef4b500c754405ed11f96f018c4c0197800dcb70041b27008e01cf0072b81ca2067c97d90bc1c6506dd92f41c6b0756fea974219041d2506da4406e8c1b77430431075b50f4031d84c1764065f8197a065d01aaa0fa0dc9748041b613bc060bc197f0fe0fc3a62380fd008d1ae11bc1b765343f6328001cb6072dc1c3d0718019ed06dc4a066cc34b94b8071996c41a6106194197306cfc1b213ba105542a61b051f50adec92b97f81b724694ac43921ac9eb01be0190f118c3f81b661c0231072d01cb522d070f81d21137621 0x1074c0aa01cb92180e9073e84062f819ec064b01ae0301f41f85060b01c36181cbf4331d2941bee060803066999f01d78070e938c187a3a2fe65109040072d01d2d074b8a9819ea07c07b58192a06af839c1cf800eca61049062ec1cb617f9908641060a01c32da8e64b041cba42e092801be97fb47872506f9c1d81b754f26255236735214ae727070d52c52f41bbb4604e24635a746401ca018bc076d81c3647e066801d69662624065f9c8018c51eb7a010187c43f070d01daf071e1c9884ee43c5a50619804d22a12a545decccc1dae071dc1c250708c1c33675641db5301cb2062eca072e0972772547d663b8ea65a0598018b6064901ab86fe42b0d95428043065f456214390600ca532804187843b4ea5a1061880062cc03fa9941437474009fdc851dd8f41ab3065e7f98c42415fc060f1b57d061d139802c1d2127d29dcc1bfd32b070ac1caaeda8749041caf774424075c819206ae063f01b207c1ae263a0ca642804182b3a122d22543d070845cc5d0ce002761c877006fe8ca01c280b766a075fc193ca87c64b04506bfcd076901bed070941c6b071e4b070841ce706d8c1e4e06fcc1b7f3690bb52a06ffc1ae100dc6350418f6465065c01afa521063f85bc8852f5ca504281065955058c2c10f60030b23c5002074b05009bc02595101064d81d77001d2926d072fc025d90c1) (cond (Nat.blt j 23) 0x52b52d0806d94030c414106b00c630205ca4018c404106ff01b3616f242ed50b186c1070e41bf34e9071b5abdcfc506d954e4ef2df715281942c61b056c01c653aa3ad7e11402b819d801bfe060c12b5ce9298d06e981a03e41d2a13d070f850b7070d81bf04a94e61f3071a9d89ab14d99508424106d84ee250b0c6c1071895acea9ef821c8420100906e881c3a0669820640f5074981c680ed7b2066e81b3e071801caa229070c8ea12955a40074ec1d2e2b3201ba10f40749530f00631a707606c841a37064edadc5a8193506ce41ba57f326b071941c636a706c265070c41bbd083e01c3d066bc6b928c4e01c390ec066941c3f7b1260072dc1ca9061137062001d2d1c1ba00f30749120ef068d8189ad81b387f226a071881ac1bbc075064d01bb206c809b82c01a6400c6327041939069946e53ddde65d70cac1072b01bbe2fd759210a054f2a4b0c6c1064e2d76a4a81001d340749cac01cba31c0ed063a81ce7090e01da606f06be81a30064d1b88193006cd0192e2683a9068a19b86d81bac36523e1ad0704a81b31a31b41b20618802af6c1df60ec731119b46d529d1fc1abd23d5354b61e506cac1b274a8060bc372f0755290764f36311a5077070941b7d076e818e75bd7ab46cfa6320904ec402ad72f66b4a5646cc8ec78c1b294a606fb41b25533070ec1e92dc1be1001d2f 0x54f80075f0f321454b1ebd4d44b81ca71c9d88f01c315ae070e4182753257806f8d4f4db0dc2a4b186c100bfcf00542100594b186c1654c61b05fd1bc14c01dec001d762fb1280096526041ca0065c0197c26f235071981c32062881cb67a611f915cc1b24060d99dbb63d96c187dc53a04dac01d7c001d0848106ee01cec7fa00be4bd45071edadc1cb5071b41c3f070a41be7078b41e24077b41de7064ac18af7a17e306f8c9c97b9ab41bb7065ddfe48c0010294c9800c1e3a002078ec02f11320a106606efdf401875071fc9064b41929068cc197306c9cbbce061a41c69070953981e200778dfe5b956981c7d65ae53f09c055b2271070c59b48b09c90a54c6813f3531c60b04fd213714e81001bef2ed075a1b7733018713b212e141b2300c960304196e06106ee819282ea061913841924241c64077edfd16841c78421960b04ea93cc1a2d4e7619ee54b186c1001cf72e9217781bb712a074ec1be906eec7a94e06073f0192f00eca9104032a5cc14bd071941bff06fc57b52e13d5dbc1c796bb76b06be419e556566b52f00cb951054c2df72968107691699cbd6f4006f99276a0c18683a9064125145d09e8e8c1dab6742a04ec06cc11730009542404041706ec01c81b600096314047ec0075f01be239d993a824e8070901da74bd4bc00afcd501bad06f12076707095d841837))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1593078d41d63071fd5e55c0183d7f325aedbf49d06b94ec652190403194941fc65219041b70070c15f9a801868081abc2b02a8070a80361060e41c714ec4fa6abd95ec3b04db81b201ba00c632106a5f0cac1061801c7606b887948cc033d06d06b2c1e2d571060d52a401948541071e81d3a073881e23076b01ab206ed81a7eed6521905be4018840c1a87d65b057b10d95d57990c53f04060fd6d050c1c272ae274071c41ab90e61e0749610a048b4187a06ef8033b0673370789d5ac182f6f94f211400190cd81a78071981bb007899585f901d3406d88cb16b31b6a46811f3081c232aa06bfc1c6d13c00ce01dbc3346f6077ec1a786b612a4bd00ccc18c180182172762c1f19484241521610b05ba41bab00cd0cc0181d072d9bc81df77126e86ee5e342d00dc9820457fd723628682dd08601078d4019509c1181d23b7d954a05606de81b78060b099c1be406fe939819624b700cbccac1db36cd6e36ed077c81dfb074a41c6942353f5f20608c0372a001101b2206dd819ac00c631704182b521630b041c385b54b4564066c819ac37706fd81ec9f4dcc1c60001c2332b541da2074d4c9d7077dd4c9ed54edffc1cb90749496bf4d5d84d01cad6e900db853041deb077b43a6dd718ec10609c506fcc193b4e0070d52c3f994864152b6a64ad4b63a1060a80294854106f96d3294a81 0x10097523042ac1808e402e54901577074b56dd6b8187b060c53bc1abd06906cd5d85cbd8d9280b071c4be01d21072eca061b65d318ac1073811e8fbd9a485be0b92108046875c63b04aec18a606ea8c84206b8928c298ea40073d42bc2b4dfd6a8182d5b307494ae818a506ead5882981869075f4187706ae4bd01cb70098521041cae62bb4d852a057d01f48ec1bf706d9cdcc6900077b81afc129067f95b49c41c22072b18a41a260ef3eb00dec1873070f41d018a106f9cad800aa6730a40732b506f9803790a9061c41cff08186767206c0a3070ec1c8e801be7061ec1c35070c499419af071ad4901b94cc037c078801da63780a8061c01cb647053e066b81abc067f14cc1ca852316e52452507557f061e9be94854a8fd4187e076070e81dd6d00071e4ddc29cdec61f83ceec95219053899bd2901b2c06ca81b28061807754962b049060b51b41cbb072d53c14ec8a14a41c61feca619040071d4dcc28c03261441347cc1b2a529651a0490a8212f41e3066a06c9c1b25060ec03721541072a91a2e3f71681141be906c84019440c1954c62b042e944201072b0fa47fd6070e8036f07b36b00c9523041b20078c47ad2d81afec9521090598818330729ea1f716c107291ca9c809dc51c1c361fb072a1bf25530cac16af06ca57d1dd59c4aac036a074366076720728073b002550941) (cond (Nat.blt j 27) 0x126e0778418ef1818eb072941ca10729c182ddcaf63b0657298e810b95218065728ca8106ffc19e3001e6e3ea5727fc069a81a6697ca65a04afc1cb700dc974046c003e307c98c07cc0a266076e41db70639cbf81c7d0638c1c317e706e941c69a95c32b04296a570c6c1066ac1da3073e41de9749521a041dae007410205ecd5098c2c116d719420a0402550401a94c32b041da70018ae75a532a041c6d4ff003a01efb4e65fe062f818ac26c06e88007be81c4182306de5eec183f549632a041cfc071c018385fc53e001cb7078b8ed4394ee419018d13a40c8d81b5485ab938c1b69061fc1841ea7073cc1cf14ad073ec1ce972957b2e40728c9a01d23073d41bbb06f060841b777b97e3060dc18b762f06eac1ba95fe6e56fd52b662b7ed95a05af80072d41e2c074a438c384ecdca4e88d996074e418a3401bc3ee54a01403ee14a015a5074edbcd7956f018a9060fd9071fc2071cc2a818b706ffcbb018b3071ac03b00e0062a13f02dc1d367266a95ec40187a076b81cee1c1ce053bb4dc62a055a053ac676d9ec65a04ff7fb188641eca9219047b803ab0628c7d01a01bb96e9062c41ac03aa3ae062885062c3f2a54e410c7c81a01b236b72ef3fc071c61f6996812f6001ce537766e3fa4aa001ce406ec01bb432737666d4a93f9001ca70b33a50b54cce14077d4f074ac1875 0x459c75a106ccc1e21062fc183b06fe418f5759621a041b300759128dd6508681061ad7851942d508601074d1b86d772528106af4a901e41d2106adc1c7d94ca62a056d80160161431074cc18d420b62049f8df854b892b20096532050009521104806f8c18fb0bb075c58a81d75a8dc95a061f725681241e018af0c1cef070d40254c841066d9c941972063d94911fd6d8ec4b06fd81b726a2074f0ba8042b13b07a98372546010096512040194844106ef1ee1ee837254a0142e6a15f7074ec1cf907be418f1720521960b041ce013b071801c3c3ab42e42f006dc4d47071cc1ba9060ec18290fe2a306f9c1cab6fe66100ca3230418ee954a32b053ed1d96b4ea003b6a10117506aa01aac471074c800748c6cc1e7c4c37255201009654004032615414fb7ae7b007d8c1f613b433634021d48816634d7b41cef281db3063cc2e1506015f02e4106fc1c6a060801aa2069f86ac1bbe07190e8568818ba4250679217718a81621c30b040074ec0215084107cec18d5fc1cb2072b8b92a1718ec17ef068b41ce5ca9f63b053e4ffe1770ca813fd067b41c2b001bbc0729819f607bba17724e81070b418793fc378015e8206ee81eec061e81874074e00754932b0418e4074d806c1f32641d2f0097543043074d0c0789c1cbc6a1098d15d818e2061c01bb607ba0000a9751041f2f4c2dd48601)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x51f80075d86881d6c1a407cc18076e0866d063e92a19c803b65941071958d91f81ebb06b94ced9ec1f3a66e076d41d7d0778c1be106addf8def41a3f547610a041da2071b81c684794e333ea85d63b041ceb6fe00ca613041abc4bf171074f81ab21f485ca73a041c3f066f765f98ec1078a00075bc7f85f51076c53f99d41f34478075d41d7707d9c1c6d06fc418a3061c41869070d41c2f091f5aa55ed9ac1963064bc1b2306bfc1afd668074ed7a19b0bac1aed2e7301d7d5f847b06bec0075b81ef417c179061c01c2e064a81f66070d0193e401d72061881d740619818a2072e97e11dc1eb406af81df407df59d01f33075d81db0078d05941cfa073e108819203c1d3a06bb01af0072d818fe075b17dca079881e6087ca62a0765f8cac15ee547621a041a2f06e0dc8518051f615328ac133e5190a8c2c12145d08281974c32b040075945cc7075ac183d073c59ac1f2a077ac1f74072c44f0fe418f7061e41d6d181d3106b8d7b81d63072b41aa50619c1fb0073a41c2506046e07aac1ab516e972c31b05d8d3fa5d28cac106bbe1729ca81b5d974a04c9cc064940061881c20072b04841af0078c9cfc007ae05b4d5a74710d54218051b01b38063901b3606cc81870078987fc18600dc9728041bfd063e46141ae106af41ca33e000c930304184fe9c864c2c187dc62a041e2e001ebf 0x518401ba07d981b81dee79a8c19304be6a8081d64076d01ce8541ab6079900076ac6e41ef5341b5ac41f7074192f6a4076cc1ded6e56a8101d77ca972190402e5c9014449c0076a06d86d01eb407bc9b899a41a9ab81f6d68192c6a1077a9a94a4b1076c01ae8241db66adb4ca72a04029c84c1070d044c1d20068901fb307aa002e5c981123365ca842c14af073e8007bb41da31b107cf41eaf07ca06bc4076c5aa0506507795567a0649d2d59fdaa41f6867c00b9752041da44ab275066c81bee06f901cf836db4ca63a057d00076806b81f3a081881de2499dc19244b267c4a907b981af03666a607d941dee06f91ec81ab46a8071e01a6a36a4a5001d7f1ad07ce41841de1459d819234b167b4a807b941aef3656a507d901ded0ed9758041ee0081aec0d2941d6a06ac81bbc066c019b2069a128cda12901c767ae006ac1f37075f46a5f6a307d88f064859bda981dbf6744af6790769d899ed418ad071b401aa07cd81d7c79a881f61077a81da406fa81a664a1381920675076f896734ae67807bf81c7806ae81aea4a385dc73a051cc2071b41c713e77eb0758400d2801e32073c819b2001d791a707ccdb076ecb670063f52ad9d52881ebf06ba4cfc1db967f07cf81da10779c44a50769c1bbd7ab7a16a1071c41c6b0698d1f8d8c2841aad07596a5f18ec106b921765ce81578) (cond (Nat.blt j 31) 0x173e0022317fa00f070501b4b07306c89607ad81ef632f06883727d8ec1076d400c1ac19a000206b067940101e6200407adc0141b418200056c19c69401819c1aa00060690640606e80060616ec006077fc0141e2c004078fc00c1e7000506222a004708a80101880372a581002076ec04d3b1c68e59f3cc1fa641efd101aee06be0707a881ea8079a81df6065e1c86582c1177076b41ee1078c419ef067ac196d06e9c1ce70768dd9418ebda9e63b05ccde98196872e7347ee7685e2065b801f91f759329c06c8dc957ddab019ebb4ca93a041ce406a070b09b01a34072e2d324ca810639c04e64ea407d8d6461f44c1ef706cc81af207a881972076a02078b01e2a065a0cf5d80f801b6a073f89a9ae4196406b89be819e8067b01d7e6e806e899e418e47ea73067b76407af0196a6775be0151cb318281ae700875430401d509416e107ea98075edb951e418e37e785c932a04ea80101eef73000407bb9b9c0107bd3cc0241db0008077b4024196200807dddad00281f766b400c7fd00b7fe00a0608c0241aee00806bec01c1b3c00606f9c0141bfa004073b400c1ee300207c900076c01f6a1be1bc07cd41c9ad81e36077f81df24b907dd41fad07bd81b200626a7064d1389a88dd9ab1ae46075c01d68075901d6a4b5063d0de9d845075f03941ce600a7603041aa9521760b061728ca81 0x100314e6e94b186c10046c282d3694a8100407d06f27600428fda5e63b04011a7b100450384a532a04014199ea80141a0372a12010050a3076ac0141edef4019566a1f18ec1005681f07d80143447d00152073ec0181e6800507c9c01430701ee00707451da40193526562005073067bc014876a004233631003232)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1931, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c10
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
