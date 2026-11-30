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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,false)],[(3567,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100500dca9504006700dba910400650b300cba9104007e00edb8604007c00edb840400b000ea98404007800edb740400a900cb9770400e500c98750400e300a987104000000df0403fb5941002d003b7194100f24032e984100b00fc9650400b500db9650400b300db9630400b107600cb9650400cc0024400ad07200cb9630400ab00000cf0402ea59c100700ba862040440366184100f00c98610403428802e6184100d00d97610402c0325d84100907c00b97610400bf00a87630400bd00a87610400bb07900987650400b9077009876304006b00edc55040000009f0403b6d58101200cb9550404c02a61581001b00261d5c1001a80261d541001a00261d4c10018c02e59541001b4031d9401001ac021d940100000023c100cb947040000003f0402a6118101a0098747040600261d1410160098743040076008764704007400876450406401d951810170076542040000005f0403b70d4100900987370401c0261cd410000001bc100b9635040000001f040261c94100184021d894101f00876130401001d945010000000bc100765120407c030c84c101d00732130406c01cc844101900632150405c018c84c101500632110404c014c854101100532130403c014c844100d00432130402c010c844100000003c100876030401800c841c1004003210504000000bf0400c840c1 0x1fec9609040224feb9609040166fed8609040265ca87609040263ba876090402611ffc9876090401f313efedc5090401f81bdcb965090401ef13afedc4090401f41b9cb964090401eb136fedc3090401f3c9873090401ee1b3cb9630904013ccb653090401ea1afcb962090401e112cfedc1090401e6db961090401e41a9cb961090402271e59876109040124fed51090401a3cb9510904012ccb6510904012acb641090400fcfed3109040126cb63109040220ba321090401fef6321090401fcd6321090401fac6321090401f8c5321090401f695321090401f485321090401f265321090401f0f4321090401eec4321090401ec74321090401ea64321090401e8543210904012c0edba880400a10dcba880401280edb9880401260edba780401240edb8780401220edba580400770dcba580400fe0edb8580400fc0edb7580400fa0edba4804006f0dcba480400f60edb8480400f40edb7480400f20edb5480401260a985480400ee0edba380400630dcb7380401200a985380400e80edb4380400fc0a9843804013e07654380400f80a985280400e00edb4280400f40a9842804013607654280400ba0edb3280400ee0a98328040130076532804012e07654180400e80a9821804012a07651080400f506000fedc50400f37803fb70c1002a83c403b72d41002a003b6e9810029803b6e901) (cond (Nat.blt j 3) 0x403322f7cb96549040329274fedc639040272fed9639040371ba8763904032326efedc53904026cfed65390402ff26afedc439040268fed64390403222e7cb9643904032398754390402f7262fedc629040260fed96290402fa2bfcb965290402f123cfedc4290402f62bbcb964290402ed238fedc619040236feda619040234fed96190402eefeb9619040263cba961904022efed861904032dca8761904032bba876190403292e7c9876190402bb226fedc519040224fed65190402be2a3cb965190402b5220fedc4190402bdc9874190401fcfed64190402b627bcb964190402ad1f8fedc3190402b5c9873190401f4fed63190402ae273cb963190402a51f0fedc2190401eefed72190402abc9872190401eafed62190402a4269cb962190401f2cb652190401f0cb642190402ea1e2fed32190402e8275edc32190402e623fcb932190402e4ba832190402e2c9732190402e027798732190402befd632190402bcfc632190402ba1becb632190402b826cb9632190402b6c8532190402b498532190402b2c7532190402b0b7532190402aef6532190402acc6532190402aacb432190402a8a8432190402a698432190402a4c7432190402a297432190402a0f64321904027ec64321904027cc54321904027a6543219040170feda90904022316efedc60904016cfed960904017a12b (cond (Nat.blt j 4) 0x1732941b0404ad329751a0404ab329741a0404a9329641a04043e879621a0404a5532861b0404a3432861b0404a1328751a04047f328741a04047d328541a04047b532761b040479432761b040477532741b040435427651a040433473327651a040471327641a04046f327541a04046d327421a04046b432651b040469532641b040467432621b040465326431a0400b3b9dc30a040328a97c60b04043f321c60b0403f13b6b96c40b0403f2987c30b0403ed3b2b96c30b04033bb64c30b0403e93aeb96c10b040433321b60b04042a876a90b0403e6875960b0403e4873960b04042b321960b040429321860b040420768210a040425321760b040423321740b0403e1427650a0403bf327650a0403bd217650a0403fb321650b0403f9321640b0403f7321610b0403f5321540b04008ad802fa37f2eafedc96904074ba3fb6a5a4100bd0decb9bfb721a4100bccde4b93fb71da4100b8bfb69da4100ca4b83fb65da4100c9c9fffb25da4100c94bbf2ea5da4100eecaebfb61da4100ee7eea1da4100edfaea1da4100ed72ea1da4100eccdc7f261da4100714036a59c10052e50042ea0042790032b30022b40021f000ea4d9cca72e61da4100ceca9bfb71964100a93fb65964100cdca8bfb71924100a83fb65924100dfeea1d924100df4cef261d924100cbc9ebfb71524100cdf261d5241 0x1233b64dc2b0401f8a8dc72a0401f6a5dc72a04022fb9dc62a04022db9dc32a04056f534b96c42b040570987c32b04056b530b96c32b0404b9b65c32b04052cb94c32b0404b5b64c32b040528b9c632a0401fea4b982a04053f96ba72a040560875962b04053e874962b04057e53c876932b04053a874932b040538879652a040536879642a040534879542a040532879632a040530879532a04052e879432a040535437652a0405271e3b96dc1b0404aab76dc1b0401bdb64dc1b0401bbb63dc1b04056b632dc1b0401b7b63d51b0404e0b97c61b04042ca97c61b0404fa987c61b0404bab95c61b0404b8b94c61b0404b6b93c61b04053ba32c61b040539932c61b040537832c61b040535732c61b040533532c61b040531432c61b0404e34a8b96c51b040431b64c51b04052b632c51b0404bd4a2b96c41b04042bb65c41b040429b63c41b040523632c41b0404b547ab96c31b040423b65c31b040421b64c31b0404fba32b61b0404f9732b61b0404f7432b61b0404f5a32b41b0404ec876a61b0404f1432a61b0404ef32a971a0404ed32a871a0404eb32a961a0404e932a941a04047e875961b04047c874961b04047a873961b040478872961b0404bf832961b0404bd732961b0404bb532961b0404b9432961b04046e873951b0404b5832951b04046a873941b0404b1832941b0404af))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1badc74a04032eb8dc74a04032ca8dc74a04032a98dc74a040328a5dc74a04032685dc74a04033fb9dc64a04033db9dc54a0405f6ba9c64b040662b97c64b0405aea97c64b04067c987c64b04063cb95c64b04067563ab96c54b0405eaa97b64b04032ea5b984a040672875964b040670879654a0406645afedcf63b04056eec9f63b0405abed7f63b04056aec4f63b04063c5a7edcf43b0406612fdb96dc3b0402fbb95dc3b0402f7b65dc3b0402f7b94dc3b0402f3b64dc3b04056087dcb3a0402af87dca3a0402aebadc93a0402acb8dc93a0402aa87dc93a0402a8a5dc93a0402a685dc93a0402a475dc93a0402a274dc93a0402a054dc93a0402a4badc73a0402a22bdb9dc73a0402a0a8dc73a04027e98dc73a04027cb5dc73a04027aa5dc73a04027885dc73a040276a4dc73a04027484dc73a04027254dc73a0402abb9dc63a0402a9b9dc53a0402a5b6dc53a0402a5b9dc43a0402a1b6dc43a0405e55aab96cb3b0405e35a8b96c73b040538ba9c63b0405a4b97c63b0404f0a97c63b0405be987c63b04057eb95c63b04057cb94c63b0405b8987c53b0405b3578b96c53b040521b64c53b0405b2987c43b0405ad572b96c43b040522a97b63b040266a4b983a0405aa875963b0405a8874963b0405a6875943b0405a4879653a0405a2879643a0405a0879543a040237b94dc2b040 (cond (Nat.blt j 7) 0x5ca58c681521630b04e00021cc9812aba87b63b055ac0a8ec97a06a1f196c1975c64b0421d50a01012a41caa314ca81570013f459a9cb0c6c15fe08721080404666f1edafc9b0406efedfcb8a0406ededfc98a040422badc98a0406aea8dcb7a0403febadc97a0403fcb8dc97a0403faa8dc97a0407766e1edcfe6b0404306bfedafc6b0404346bded9fc6b040777eb9fc6b040775431db9fc6b04042a6b7ed8fc6b0406f0eb8fc6b0404276b3ed7fc6b0406e4ba9dc6b0406f8427b97dc6b0406f6422a97dc6b0407acb87dc6b0407aaa87dc6b0407a8766987dc6b04073a6a5edcf65b0406a3edaf65b040722cb9f65b04067fed8f65b04067ded7f65b04067bedfc95a0403f1b97dc5b0407333efb96dc5b0403acbadc95a0403aab8dc95a0403a8a8dc95a0403a6a7dc95a0403a487dc95a0403a8badc75a0403a63e1b9dc75a0403a43bca9dc75a0403a2b8dc75a0403a0a8dc75a0403b9b9dc65a040672ba9c65b0406beb97c65b04062aa97c65b0406f8987c65b04066aa97b65b0406ea635edcf64b040633ed8f64b040631ed7f64b04062fed5f64b0406e93a5b96dc4b0403a3b95dc4b04037fb65dc4b0406e337fb96d54b0405eaa8dcb4a0405e887dcb4a040338badc94a040336b8dc94a040334a8dc94a040332a7dc94a04033087dc94a04032ea5dc94a04032c85dc94a040330 0x40062cc21d0ca0108742180506244802d94d41008432405c0842108059dd3800754932b0565f3061ac02f13255e0061e4033c33822a642c31b056d8007700c6435052ecba59d006316a33a43605a567f1344c8aaa2d952810a60b3542610b0421d08201749632a057d58cb042c1a84b63b04601ebc032d8cc1629a74b63b05d3718e810843208042150ca010eda748043b5d0a01754963b05d0a586c142e0ed7548059c95e16749653a0403194d41532610b069f7196810a7532804057c00dc634041c401f537d57a010a13295164318dd5c58cb102c137130a06c590bc077a356f402d90d41431061ad6a96caa16d8ec1008532604184b313c83d5e4ee07a085210805ca5946811d5a8031904c136e36a527641a06a2d94e810630ed752805095d7718e812c076fa87b64b058a87b54b04032d50414e70ea1b0134138759643a05ca590681739642a05a660087320804021d5181087532806ea150641325410a040763292e83718ca01a8b632a04258c82013c898638306354bc0ce18a54d50cb042c1229019ad9b598c6b08a1bac6c97e4e3c031900c1521640b05001cec032d90c100c6433046c53917e14d8494b30928e35c3c073800cb645052baa1ed0ec13c6c21f718e815a800cb431055dc1d90ca014be759632a046a83f97c54bea2d94a81a87b65b040318c0c100c63130421d48601)) (cond (Nat.blt j 9) 0x11e83e636e5f52323e82ae72952e06f5ed515063e5a84f906e160ed982805672c0639c19a086582c113e0a7421804e6e1f71928100c6545069f7192815c3b61d601a8dc65a043b69c60174a8c2a148601a7b821a06e3718a8137c06285dc62a05e8a152e4ac10ed85480403a01a01a240031909415d528b06540e0168d684cd96fc6d89f0aa18d50d19b4df8cf178c881d5bb00eda95043b6a1e01063959b4ec1bd46903b66160100ed984059e5bdc18b0062c85e85f2a3718a8100a872404ec0a074210804f36165886810a97518043b65d6016a5f7192810a851080590b0c2c1517420a040070842961b06a371928100a842404036b421630b058870c2c1759621a051e02a1d46010ed8718061f719681261654c32b041d50860101ff05885a14ed6842bc2c1edc3982c4b1d5dcc205e898066613202e826c076320805699ae98c17e078c79d386ccb0c2c13663fa759642a043a83a6a1eccac10af0ec0fb0bd01585fdd4fd5882a83842ac2b15c85d48ec4f458d4d9ec83b6a1601a8b975a043b6a0e0162da8b973a043b6a0a01a8b972a04036ea0417b700db643055983983b61ca010b70ac6310760bc062f850f107500ed765057d17980365c8c10a300ed9740558000042103053b5bb1b81a98aad0f6a2e4ca8101a906bd6f16815c8eecca4badcaa5868187a962a042a58ca010e74e8 (cond (Nat.blt j 10) 0x1542630b0550b0c2c10a854380402a1510100dc654040318c041a7dc54a05de02a10ca01843c60b0429d0c201017f019750a30a7542805b1700754328041d50c2010aa76d00c43010438cffc6c42a1cca0100a873404c9d902815780a832080726150641839642a0437260e01001922064817d97c18c002618cc10097633048a48c40371cd016bf16516400c7303046cc2a58c6011b50710a873080485d8c28122207065ffe0a58c681a5b972a0437260a010730a5210804ef18bd4a18c681527631a040310c4c1060e019615258ec12f80754318040062e17fd7f418f10b92220658c03258d416b66363b73b13236ea07d0a006b07fbaed98a058f58e5dc5abd0b01f49e88c15d80310c0c14ad00c931304025d90c12f30097603053981dde0e10a872180402a1c8810670074212043ae9ca016c3ca16590a81399070c2c1829641a042a084201217640a055ac55c19a152582c1521760b048550c2811906330002a1d5817e9d6d92c1654c30b0485d502810056ea17712c1654c31b042150420100a0a85208061524c6c1527410a041d5042010a87528061d7712c1016f16e8dbd7e07bcad4b859b91b5a98edcdd57f08e41d97d1b7019206a83eb1bf75e6746b6201855098c6c10b72cc38f3e40a85428041d48420185dc64a0614a586c10ed85280405b55b32ba67f3ae1747a73685f1 0x12e962142b870a045d0b1e80b3064842a590a016290b42e17760a532080418bd00db6410696d90e810019b66a4068b85f81a5f00c6205043a98f039529019f62c489d4ae42c1527640a05d4a582c1062f0031901410dc975806df719281244b6617192c10b743280468dfb49e325fd92c101ae4021d09411727401d080810b94782ba0e4985c62b045849d437190e01125127062ac5f429d0ca01136064c0187c72a2b30fea5b872a042bc0065adac819fc5cd2ad2b52c18247626bc32f13413373c6f217a314ec90dc6538045a17e83d02a14ca01985c43b049b818a5148d888c8c217718e816670780f90f85b10aaa5b973a040294c90100197d07e20b243a80065f019636aa2ad6b40ed9838040325914132573200c9413056a04a45bc4a019f13001d880810da8728041e0a8860063207048859632a042a5d4a010e1527630a040227060a8dc63a048800319414106b06863100196f67d63d2fa6bd7272a06a70ea0a87208042944801bc3718c201729630a0401d8c0810710dc9728041bc2a25d710ec143c070258c70c2c128063963b6750f907e0665ee6a90dc7438043721ca0100c8747049d419ab00975440401d50d81065b480b75950a21a572067a2ed5b10f20bd6fa684e07c50d47dd94f106c1829630a041d4c42010a60ed820804030c414107b82dc31a04098542190719508641)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x1001c07286b00068d85ac2c1c52b744844b84bc2d6152586c16a41302b5180762068c87f05b01b83b69ca0106e062d42a85a85b058d488cf019e576f7ed42e068066064dcc7b776b32e0098613041ac019508c11a6114996129065b5a80182f66cfc64109042c8c9d04281077001a2c12e469061c08eff190c24106ca5b642a0485d0c2810743108044d3f18c424106913417a065b50b84dc3f800bb0a013f1611600ea8728046e4ce06dc6886d87f4f3018690074320042843f9fa0a1771c31aac6421090458003351b327212e13f859432a07f1908241642c10b050e8c8018ad2c07b0c98521904f16c062bd49d84281010887883c83944ac5c800065433053c216590e810e50f20790f666366b5cffc0735061e4e904e1ec44de60b106c1001ce96e50a81323942dc1b07abf6e281a7ed94a043fa9ca01011169c643109044f549cc428100bfcbd6e9f71ac11449c3fc000a76440429d90e01065060b006f77212e443f19086410019672ae2b46ed0019e66b41ae0f67280631780fd743fc39598c1e5e068f81bd2d439c1a272ef2f70a0008754104fa82a1d4e01135142a58c2010780790e90672ea0e81c5c818e74b83be2be0ebfc64319043b149d0c6810019e06ae6ee0f00e10076530043d161a70725cbc09d02b4880cd8a00b9850043726160116c06395db5988ee11d803b65941 (cond (Nat.blt j 13) 0x1a8ed95a0568018ed1261a0954dc3b071950c641a7b954a041fd2f7194c4241829531a0407e7578224381ed94f102c1c65430904192142e1ec5782bd06394006a89dd9dd1dc1f909a86e82f01c03e44d43e86e48d04f81afa1b257113d1a33ad3b30bd064901bc6ac680398dbc19ba066981988c89e08811850dc18402590c010a716c541921060fd0b018ff060e4031d00c172312800cb41305ab99a8a061fccb95ca1cf106c10073202058e94c9902c11280fb1e9220853960b0614e506c1095ac7ac2b069840085d4c28113a1b6631c40b045f8076437f3a116e16f007632005b89cc9a985c0af83725ce010f600a5326045f614a506c11eb0f30f16e9532740b043bcd651c40b065d7106c1327510a04073f069b55881d059459837214e010eb0c025d84c15dac1af02a11c00069a85fdae418fa5b700641030418f5069854c10b04594b8d4dd90a811620ed9738042a5d4e01327540a04b9365d5064100dcc7c88e03d42e85e45ec5e9c7b4062909bdd0bd06613a1b31445af063b990f042c1061527430a045ec6b4063c06f00789b0ea06490076b72b28ca819610a113b2251750772c1e018bf0b417417616d52c069f9f85dd4ce18e18f881c6ec6f06f48cca802e029d0420106798c9c1932061f018a26633690b10a754380437250e010b60ab43ffc941090458c6a9d4a506c1 0x11e52702712730ed8538049c41925066a41d4c8201432610b04063b1710743208047a98f81b888c02550dc127d175085cdbe400668d980cd4197f17232617400182042306c8c196e062a018264337b7069a1cfca885e018a4060c0a9419a81ea6a36a74f12ae6fd1a25e70ed8428047b0bf90c9942c184dc63a04ab06fc07fc1fe5bd2b63ff2a0225113d4196a06290182242f7b173b27e269065a018a0060b08b0798b913b47d49b0df578d8c7142c1643c51b0438c006ba4acc88c4942e45888888903945d49f47ed6e8ff0182d181a8722f26d2481b326a5b8067ac30609c182b096c14060e49991d8f997818064b4780026916117d1621e21e373973b33a3818a23e5345c007bb06b9dedcac45f01a08b5d6a1ca81007520204182900986530402a19501ba8dc6b0419e41f400a8754056c04e87e87f05b49946ac7ec3f42c44ec5fc032a1c010bc2745b11eb1e02c6e86edcbc506580187a652c40b041ca9d7106c1839652a041c86e8023d4694dcbff19506413be2b3086e1af86e98a82f4196901cb7195042410780ad654c10b061d3706c106594023a2377fa5ab507d86fcbf4b0c24632215ad2f2063e802f8064d4186f7c5dc00698995370ec1fc6543904ca8ed65a04eb82a81a6924014c4141fe6310904832a5798ec10a954280407f05a122d2ff194c241064acea10e29d7712c1)) (cond (Nat.blt j 15) 0x107556d302a1cc6010dc8738048f0ffc1be913f7b7763872c21b061cb106c1064b818e66af064a818fa2601a642f2f2067b93b41a660ed873805fb1a88afe0ca582c163b160066886a859c6a042e23250a85308045f14dd08281001b70225065ac1d508201179561001b7a3231752e926b06e6a006f90192b67406a56206f88e80196162a46c62e6803195041061e18581a206f7064f8bb418f206bdd0e50d5394ba49b18bce94197c1b50666a336d57306799a9dabdce4bd9d2d9c54fcac08bcac89a0acc036a15c1a54d63b04822067b2ad0ea5428042baea3716c10ac068d83faa1e01a7b542a07abf6d681b54dc3b0404622e016b2bf4a82b34b020000a87520480eba758046a7b842a044e44eee3b65281183ae1d601138438019dcfdc1a2aa7b942a042884d4f13727e2371fe52e26e0ea8758043fa9d601eafc98a04006bb1fcc032591c15bd3b33653303311682a52a65f963b063892bc9e9dec18bc1a31ac1a50b327d0018312b3424060ec19275f833001fc0183006d84ba84f0ac08c9566706eac18f263b457d41b725295f143317c2a04fd2a11663ef2a40688862b206ab108c18a606499c8dc86e3718e81a7b832a04369c86010a72108049f819f4179001ae427c47400c9643059841ba5063b09f57a58cd4843177207c4707522a067889c4a94abd50a586c12401740658019f0 (cond (Nat.blt j 16) 0x10ddd0fe00341c41ab04bd18406be018f83350a96538061ea59681067d900c1980067e419f75ba5b2065a42a590e010609c0062fc18bd06c06aad2e0ad41c3c06685ba8fd8ec4806fc00190c801064b81956d43aea1e011cb2a454a963a0423ef6a1063882f4ceccf00069cdd8819b1360064fd2a13b96d09d5bc02e950a01123baed95a040062d818b806506a912c48a1d0ba8728045101bb66d9f96b83067aced89f8260caccdccd928818ef066b4ea402b606fe819b006688ec8b36f001874062cc189a0ba8758041aa04ad2240ba87380575aa67a00ba872041aa6b8dc65a041bb00dca878043719520106f82e371928114cb4cb8c88cf4f302ea10e01066e49d0ab41bf15b2065e41a21854932b041825063842960b040062a81ba906eec1920063d018e26b56b326a17192c185a963a042e150e010b853280419be069982e10ca0132a84a963a04cc82ea10a01002ea14a010ba854804ba8a80ba099c1a680003719101062f8fec006cd8187d061ed2801d018a74fa2fc2ff0649c18eb062f4bf59d18d81acdbdcb00061f0187a241a68badc65a047ac1b3906da46851d11f21ea59281067b0192a062913dcda5f8cbe41924062e9a842e94ca0133972263285a962a04da818317273b8a5dc63a054aa586810eda528040060e01874060d01ba547732e2761a00792f46ab06fbc193667f 0x4edd8ec1a20731854962b05bb819755b226e2da06706a0679d23b4071e41a2153042d0a421080612a58a81984c32b043b6a12015323a507e0a87548042a1502014ee429547210a041b2c271a4b972a04f00192a064b18c5b94196c5a92656bf065a14fc1882a594a01067d5c990741801c680678c19bd7bc0a9610804018c408106add4b0196118ea01aa10635244bc69d77192812cee8ed90aa58681152fc35283eb3e70b04670b20b3501b82b41af306584fb0c965cb4c6c146b3f100192506395f528064f43b661201629066d9ed4ec8021d09814bb3a43a54fe07013370c9cda90cc3ae90a0136b0dc974806eb71928136b972c31b041af53692f92fb0018fc063f819366b1064e94c402a595011616226b6064f55e88d819e76f80a9621804d95dc64a0403b65501069b81873513f4df1137b3794f5085421804d0054212042950860185a964a048ecea43b548601a5dc64a04ed21f718a8100da522053ccbedc721960b052c0bac1ae70019a206990fb4db443a30019a1066e41a633a736000c652504face84150842010018ec67f064a13fc2a5952015f0066d5b9854ee0648cdb43b61d2013a16f324e8801d508010a8742804007406acd38100819e16a067a5ec0649c1923066c55913e81b9781150dfcce0f8d6f8e8003c1cc1ab24bf3b80c1bed4d0d41b402195081562063e4196f))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x40071c93940071a403298cc10019ba00d9637040071c403258cc1001c6e00c763304007298e9c0071a0032d88c1001c6a00c962304007190032d84c1001c3a00ca61304007190032584c1001c6000c8613040070fc031d84c1001c7722d001c3900cb603040070ec032580c1001c3700c8603040070d8031d80c1001c6e3a400197b57e066ccff4ff1a801a657760673f672e06bbce066dd6b81cbf0699dea01e01af30b53cd00a8744042a1d06010a842180612594a81522101a069c2a1506013ec547621a04fb90a00065d19e41a3e76f0ae577066b0fd82ac1ae807142b77d0a7652c30b0505d482814250a84108061258868100196f065b42a5c899d01ae300c5303050854c2c1462295981b39068ddda01caa068d419a95a006694fb01a6706b955a15b819a77551d8ca81a8b974a065d34cac1749652a050d1d993d11e91a93bd3c821d50601395058c2c13fa087410805d2588681001962065919a41a2e73f6f7066815ddbf419a45e106ae159c197c3e53e63e306af01f94fc9f41e9a06806907665054a962a04bf8ef83b69520146574a962a051b91d8c4ec3f40a952180429d4860195dc62a0553718a813b6a5dc62a05d7718a810623b10ba5218043b55020136f3ad0bf3fd06c94ff8197397dc62a0551d8c281422468001934064d818f6067b9ba4197256906c2cdf14e4196e (cond (Nat.blt j 19) 0x1004e5ad875347b806df418ae17f1706ac072c4183606d94031cc4c1077d81b7e1ec6ad0087545056ad509cc6c12e0485f468869068c6c8006abc1ab5001aae06ae0006ab41ae5001aa606c80006aac1b21001aa606c98006a9c1be3001aa806f98006a8c1beb001aa7070980069907d800698c372a1601001a623b8001a600dca758040068fcf880069883721d601001a3b0dca848040068e837261201001a370dca748040068d85d80068e43721d201001a320dca548040068c437255201001a350dc7548040068b50f40068b0bac0068ac37254e01001a2f0dc75380400689837290e01001a252fe001a2a3f1001a2343e001a210dca72804006880fa40067f837294a010019fd0dc9528040067fc37214a010019ff0dc7528040067dc37250a010019f90dc8428040068d42e610a010019f70dc7428040067bc3724ca010019f10dc8328040067c4371cca010019e90dc9418040067b4371c86010019e50dc9408040067a4371cc2010019ff4a00019e400dca8004006880032e60010019fd00db973040067e0036a5cc1001c7000ca9770400718803f719410019f432b0019f400db955040071a4032a55c10019ee00db65304007288032d94c1001ca400c965304007184032a51c1001c7c563001c7f1bd001c7c00c8643040071ec031d90c10019a100dc932040066f8036d8cc1 0x106cbc1de7388d5bd10857b48e41ab4072cc1c6d62e23c2a10738c9897bc98086270ba742804895085d82c1076070fc06f907790b232078bdbcc1e7f0764218047fd7b021d0c60106d98607389bbcff21ea58e8122074a963a0616e9d281070073b41c396f206a802e1cca0100ff56d56c56daa16e52c10097421057a806e90719818818a77f30ee06cb81bb876b1ab6e7072e94074a9dbca0dbbd9d16c96b99cd6bd9e59dd6ac18ef5a0a85b64b047d402121a96e507389fc41bb60639c186f071813841a652266ef06056e2236e76e922500a8742045cd085cc2c100a9746047cc2a508601a5b974a04025d09c11a21f65794ef1f400b1a26be0738c18667ea06ddc032cc4c106eb818bf1fe077ec7e290acc6c10c7f001d908811fa5bf063ac6f801fb6e4546f9f981b73065c871f556f1bf679061e81b21073f5d885f9ae81cad06eac0310c8c173d0964328041860182fc1b776ba6e006be599568d5fd9c9692a16ccac157f62a5fe975dc4b057d92ed6a2a2d90a816215b91b5005e1ad01ca7060f1f801ba500cb32304186d06bd9bb41b6c382e81b726b51600daed5e15f86a99c95fea12ccac15fa5b1065b13fd6e8013e7bd06da8196906e8818b3061ac1af46eb1f26bb314e87bc1c2c1b51f113f186a55bc18e10668d48194b0c6c11611600a842080419f3427510a059470c2c1)) (cond (Nat.blt j 21) 0x13ae3a8427531a05cb87a88f87ac027a2079c2a1d0e01074954841af6072b430649212594e815280e506bac1ca8001eb806ffc1cf1073d49dc50730ba8748051a19a436a1d20106e073ed9b96bd9c12b19c52b818fa22c282f4206ba01ee4072942d42e96d889c02747372d490a6bb06395bdc9c4006c27373473a48b07af98b83081dab074957f57e48a57ec1ca15fa1ef62c06b998c98f59f5afd3073c41cf951aa41db967f66a011281ebd0054324041e2307b941a9cd1cc10f519d8a49f0018c8041073b81aed073a81cb2072909b09d49d195318ec1073d4aeda94af5d6a58e812be0ba7548047c9d5258ac10aa6eb0b406acf25fd8ec106af82a5cca0100873006226907991ca878d950842410054213041d6127f073df194842416200864328042073ddc909857f41c7906b8804365ee1fa6af1e0072901d6c63c073901c78062fd085942c106e01ca5b26272344e075e81cfa073d17b17a07e17a81c705e91be06ad6a2dcca8120406ffc1cbf5f362db7dc63a06a2d90e81076941ced62c5f9017281cf0074b81cb6725075d97a086b06ff5e45e55e9a8b542a04c074fc1eb3678072cd0a58c6810eca8b942a041e2a7e466b3ef06cc41999d00246073fae9084241720075c578c02a108410ea441cea074a01cb000a832105aa5be16f56f97881d3900c854105006cb17a19bc0101d37 (cond (Nat.blt j 22) 0x401d4c881a75c73b040101aec070d41c7f5a42e706f7b0701cbd6bf06a881c7d077123067b04bd8bc1d2b6a62e406ca89f99901b30653c10b0401d4c00100b901b0b8d80bd0632be1325d0864161ae41cb912b067a1ae01d27241b26732960b0407a42e12e006075a874a0402a5d5813e90b81f206107c801c672bd066b8ed57b132b9071dc1a92c419c8b1e81ea04c216e5d281071d01d7e7a30eb873804b075e4ba9df1d8952a1ce81070901abb564054320804c9d84281074889e83b690a010c1b6927c5a3984c63b050071d1dcc0bad974a069365ce810ba43280400ac77477c0b34ed143e17e81bfb06dc5d981ab2071bd354dc63a0655318ec10ed542805e9401e20076430055d0e06ab41ca207b801cf8060d43acdc0db92b81c7200298ab5db9b2ac558074e4e3038ce8d6e8b06cb81cf5181b20069a07e01cbd0097435043ae5ce01072c41cb30f0baec98a043fae960156f0a92402a858291347a67b181d26a7dc63a041d2120a994dd40ba732805bb43ddcbca8e5d084241075841de727576aa5b874a0401112a32a20075422042e0de16bca074b81ec6d5d8d8e99b04761532074f82882950ca0127156707e0e6072f402a0381f0b4726731ed27f07bd81e46cdd8dda47065f401d8c8811fa56e52f0a97548048d41af96e80648c1cb2007521204ef819280065323059e19dd7 0x1179075e03b65d20107494b942a10c201141f3336a0b5652c10b0765d48641437520a040543610b056b56c199c006617d073881ce45bd7ed7f5784281896fc1841ae5077c2eb660e817ea0ba3208041ab7001f41f646c1ae06735ff26b0738418c5e81cbf7ea3292765b1341df17ee00b8734041941b2d071d82cdfac6b05d5eb42c610e586c1077adc30290c42012b9542a4af4025d4dc143843733d6a2480361d101001f3e541aba265745d01cb97e43232705ab1c1deb7e80ae4f5072ec1802cc1a0aa01ddfb01d330c183a2ba4f848d2b6201de736f0eba54804dc17b0406ec80074c536c5c81cb77e2782c552e5ce81077b0c802ad3c81cb80652a50f92330a207d841ca80740c1bb01a9765ce81001f39401ab5260605bc1cb47bf2fe26b5a684b973a041de57e241a06c881c6b0f623007f0a80717e62e05e70a6066073a41cb955ec819a244ad292e1ca812cabc023d06c801bab7aeb5d973a043fc65109041aaa46400abd3b42b47532760b04aa8d9692d4ca81bad975a041db9008d81a1edc5b8585de41aad076e292e0ca812a6542761b0599bd95086410743b9c97f65b05dcc02ef23c577245801ca57b00eb974804b0e722107007cbc1c7606bcc1c3c1603e50797b7074d84a819f3070b18d8ac58d56e01d320feba48041d89fe92e5ce8162d0a4320804ec5b95ccb042c15e6))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x13418c3ae9d201331074e81d2e065ac1de2ba7dc5b04183407984ca4b852a04d3c9b8ed95a055803ae1d201060fc01723793782e60656290ed2ac55607484180490183a06189bd0cc11bc1faf07de84b82a18fc65429043ae5d60132a060a8182c33a6be6616e53290ab32f40cc4cc01dbb1c0062626385bcdd8dd4b8c3a8aa524c1cfe744845c83aa1d201060d87e47886e9fe8c9c1e3940e076e41a7a06ca8c068801d61281fb4074c5dc81eea060a10a03fa9d20121ba21254ca8132606580cb692e54a810cca51a049cca9b80cae5cb706c1003905a419f5068fddb19fa9fb65681952dc1b0402bc17e07c0cc911fc19f20f3009fcb9d73232bb17d067c43c909cc428147d001d7e0618c1be1072d05ec1ab7540369060c9d89ec019f43661a16b100a00c61030400ba13f2794801d8c9810762108057d0d903c0182d00c621504031945416ab638829651a058805e40318c5416a87a733d00b5ef33f2ac33e138060a109d8428116f2430678c2067a45d818376a6072a0cec1aab7a5001d290787361802f3432547610a04bcc007c941f6e27c072881ca8068fc69c5fc19e5075f8bb01d260757330c19bf2f1430754c10b04bc403f9427530a05c885a21258ca8100cd42f4a883844b89a1fd9fe02dc1f76072f41c81bc02e5d081077f8907dfc1b33068dc3b89d81d7e071f01a3b1701a1 0x418616a2079e04f06f003bb3290a766b147dc1b700074311046ccbb4ee44b8b3b414ab41d362e2061b41d7656a772281c018790a54208041e75a54b63b040204ac6c0ba828c1cc1d01d3f3b73b63b506a992b5b90ec509d8c6816663001d0c841160061d8187e6fd3786fc67f3b267b7fc1350fb101dfd06ae8018c40c1077e0477fc98431905df418381b3079bc00ac7a80543108043906c55844a41866004906a4b8c1f01b01b41d38061cc59cec04ec4f01871061e4d5e66ea20d9ccac595a11be1bdd9e9bf8d8a5f718e813676f0075ad51cc82813670618d1d1de4388bc01df20bd78d84da00061b8484698b801e41a41a81d3528536416200b9752041e6e1f43273e43ac63c0087436044d879c183e0759d1d419fc16c0b800b87310403a91a513457b77c7a45bf061b01d45801faf3a80fd1a21fb061c81f70068b80321d541062fdc95e90029d4d01060b0e901d69075c429cc8201079a81ee86ee060a418771e51e20b7b8d853a04ff87d82cddecce000f817d2b7070060061074b18d0e90e8dc3c19fb07298187d068bcc068a41a736b2149dc1837072a01d60fc6531907f194864127a73a12806184cd41e66a4b652a0402c807d943d05e4acc1b1c741d28069bdab94e98c019f7072881879068ac1d6c06895df0e80dfcbb419c1cfa51812b17c30186936366ac984219054334) (cond (Nat.blt j 26) 0x1268001ac18ed17a26526237136806ecc206294ef05b8ee8f99f9000fc06a063b05e47f818e80738c9a9bac36a152013447e284ba32a041eeb063a10e42e1d4e0146312c004c44c04c8690027100ba742041ee91e0173063886d87d05e81c418e41790ed07b9dfc88ee12dcca81061f4d81ef04b44b86844bc0063801d6b235070883ac6d01bc006bfc1dfa074b8fe003fb07fe08801d31060d4283c0768c18018e207eb45bc18be341eb907adc2e950e01072d818b95e642137e3a07bf3f40ba743804fb0a26a181941bf8076bc1e63074f41b7e4bb23c23485a973a043b694e010853208054ea58a81019062ec1fa6062ddf9a16a5d2811e723677907accae4187207286e369d28122e072c10d08fea1318ec1765435001de67e67e222c3e12b6776001ee9073a4fbc1fec1f4060a42830075dd4062d818b0285bc36950e010a0e4036a158100da854041d7862500b65450402150c010da843804307c841e7b771060d5dc0d946acc0097543045430064b5ea480018a64333eb7e000f981fe31eb073f018a700ba54304794025d08c17a500b95470430628ae97712c13e942a006062a018a207be41e737677690749c6dea1ee56c1767a8b943a05ec421d50e0106df45cc1e2608542080428001301b52ef3bc061f4eec59c2a01e19b0807907590d3ba3b606aad2c9ba461f87b2081a2d221 (cond (Nat.blt j 27) 0x10aa14182c00c6437051b41dbc7fb071d4186f2eb061f02e9d4a01a75c43b04036477b75a964a043b69d6010029419277e87e67ea46039fec1a7d36a06485f9dfadfd2a2dd0a810618dfa02c4207e9418fc7f06692206302781ff061c801b2077c81863061901d3843e30021d0901062ec1864063f9f98361d0a010628c18760a10a0e4183c060c01db2060b1fd8506fdc1bfb061c01f8ca590281329610a0419e36627ff00c6101047ec1e7d06d88043818182c060a1fc81e3607d075f8182107a801ba706cf41da8079f0197f06290186207b060c41967a8b953a043669061a17bd4e590a81061b004350c182906095fbdfe93dcfd01803b5d4e01070c4033d078063e869c8b10cc18f464307dac1eeb07b95ee4fa5eec8a5ee8ebc18377ff7bc0779c183800843260429018387f0070d41828076809b8ec1f8c1dbc7ff7f97ec078c00061ac2872076e41d81fe3063c17f4edc242d075fc9a41c362f71ac060906ac0061a82871076e018ef07507f897f162293b6607974c63b049dc18241e375a962a05007be06881d281e0433b7dc65a0418280b8754805ffc18f12f207bd09a212dd4a8106085fa4006f07ef17d802e9d101063a11385da93718e812214331fabadc63a0418610a1a01daf063b85ec9e0b06142342c42b4341b9201dbd08bb4ef4eb05bd1a8eed1ddfe1f951d4f9c1821 0x10a974380428ed2c7d89ec1963060a4182d078daa2dd0e81063cc18ff063c4187e16200c6511041dea1c1e7e1818ec0e30097541044077bc19e2067901a43069c81e79279068a1aa50f802150d010e007f901f6006b070f41e6607b982a5580023f062b81e29062cc1a0006fc41bef062dc0067881bec077ac00a3941fa407dd01861141e76078901a25439652a042ec00bd064fc7b11e01939064ec198d060cdd21c062fc36a10a01063d4a07e841f714af005421104186f2018207fe1c193507ca018217ff060f41e2010186e061f5ce594a81060bc1ee5062a50c9442c1002e0193a1857fb064d04064c81f257fc0e507db478819bc1e74730615c18f17fd7fe062941f2b064d828741f60a1b8021950015c1d280087422054e54ec182c189a81dbf2a9065a81822076ec183e06ef0182b233071f800c1f6a1bf066e4193378547046c477076f8aa01835071f5efc182a060841860061900335073dca9d1ac046e702e1d0a01064c81f2d064c02a5d0a010629828ad077d02c41ffe1e026507598607e90cc81cf4063ad8f81cfa6380662ab2a82a547100ba85204369d0a0106fddd2a586814704b823c1603ea061bc1823432960b041e6607980ba82ad9d57a072b05e91000758550628428a8077bc2b0192e07fe46ec98119c28647ed201ef9064998cd2d91b11ac8d0186d23a060841e65))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x107ca01c29061d01bb9065ec193a07db81867063dc192c06fac01200668964710618c186522f2b44bb065f10061d45065e81f6d437061981864079bc18b3064b41939064ac18b806aa819270c7067a81aa807a9c025d4c41063c000fe06681446f065e83065e01f6b4352b24b90620618c186422d061841e6d064ac1937064a418b6381873060fc18600a2d09d41de3063ac18b82b3062ac18ae061fc18b106aa01925064c95258ca81576079d81876062901875012dc28b2309cc1de1061c43f0197e491b4183d061841808acac01978061bd2cd2f12ed3e8aa92a01e73061d018a8062a4196a061d418a24e207bec1bbc06f920aa586814760749c307da0183d062ac192f73657406796a2e5528100f0629c3e428666a000dba7704a802ac18a90ba4208046804079f9cc818e84bfb75d63b0402e9d5810019724fb97dc65a052ec8c5509d82c1003c419731d18818322a53bf065bc31ff072ac1ea2079f01ea6072f4fb81ef6077c82e81e3456e07d801f3e0085436042d81deb0b74a70b00b57e247e4f70b2003bc19711418341fe4aa065ac021d0d01141cae0a9651804021cc90106598192507ce418ae060c803c9fc1d2e064dc183e079880383a8283727e081f37065919c4183d4a14aa0ad06fe81ea30e8063077d41e7f067a12b000e9065ac182c060a8182e4a40087432042ec1966 (cond (Nat.blt j 30) 0x58900150c80177cba8c64b042822320079b2a1f592c1066dc19f0067a818fd135b74c63b043dc49296dd0a8106ec018370608e0a5cc681528731a04f8c283b985c63b04006a06e07207906406c07c07f3018fb5fb064a5cbc02150cc1009543304aad50e586c17be0085426041bae3e3541a38064fd4a58c681660061f818e206690bf0bf819b1b54e63b04192c0a3cc18be2a806e901b72429731a05cc7182c100194185b7c1cc1c9d0750762f0063ec01950dc1063fc1924a84b62b0418f07240a3c50981a3906e941c6906b9c2550ca01b54c63b05d5318ec1a8b754a04036dd4413018e706b80193b3b136f061ccb0608d980a0054327045067dcd0dc53280550f186c1531c60b05ae00f65310907d950c6410843108040065108d05067bc00642e7065f431004490635c191f063a5bd01ba946f065b8197b542c61b048c419ec067d2a371528106aac18aa2e6429531a05d4f186c1064d01c6306cf5d3714e81062c418f1329510a0418f2751c60b051dc1ce6068b805cfd0058fd4058fe0054fe0050fe004cfe404cff8048ff804508404108804109003d09403d09803909c0350a00310a402d0a802d0b00290b40250b80210bc0281974009076b80201db1007076f80181def005077e00101ee10033af0020a0b80065f4ad48c048419a30655c1866081e2a066d41fea0a1d81e26 0x418bc07706f8000bf0eb0b9668065062dc1b2f061c0ca800ea0eb0e80b80be00da873041a35078f85ea5cb186c1062e01bbc07306806fd0e9d584c9d4e8186d665062d000b50e60e70e80e50b3070b4bda55318ac132557f06ca8180031d0d415a3070068c41945d81c25139002d8390283fa52b61b04283a00a7526069ee54a8106a8654b186c1002f029c2982a03882b42cc2f4b06099dc14d025d0ca01064ddec0021d0c01007432404297006cb81b3a066a41c26063989d4ffcf801a20063bddcdca82833063c418a4061c41b38060e8182800a7544041ef6061805720061a989ae1358ec10a2ed98426372e9062981a78002dc2e9aa41c7306facaa1aac1a6307084dc53a0400b50b8069dcb99a9c1be96a906e07000c5435041a607fc002941f82c81f42d5d9910630a0c819320610e060196606084db81b31063e81af506b9c1abf3dc9c71e4b43c61b05d0f186c1943c61b0696d0ca81064a82e50ca01060c41b22065f41ca83b4061e1ffc1d346b6739061d0007907807707f0af0ad0ac0b074192c7606c2e9206580da018f406bbc972142a06b8650b186c17fa06ca8ed8a0a0acca591d5b01876874c63b041aff3b115d910c7182c1f643109043710ca0106a9000a7065b8182a6fe72b06ef400720ab0a507c0700780a80740a6581925739502ccb064e4d8418ed06ba1d0b186c1)) (cond (Nat.blt j 32) 0x418e83029b3063fc3502a54ca01341c644692a03205a4003e049c4c84c44941c82a6243d3790a8d41ded07ee81d350053103051b4c06aea547182c1281ae5301e01c2d35aa41da50819c1a7b07a901a1ad96a019625a1004881ab806b910e97b018f60d6801961742951b05ad10f41a6f2fd004b44a0490c27aa4b932a04bbcbfc1ab9932c60b06e1f196c1327069a418785e506f9400f60fa0ef0fe0fc12812007443446107680186f3700a8e5243d0693818bd069b028b70759028ab46b7b906a071b94066e95f4036a14c106bcdd4b186c11c1de207ebc1d2a849753a041aaf06ad41abba7dc53a041b5780029cc9816aa87dc53a059f0193557400a4324055e8bd5a2ff069b41870004843b03983f801d4c80147a0aa07f070fc182311bc41c3126d5710c1a2a069ac19f4975c63b0400eb5bb06394d881c61003f42cc2d42c41aa6003e43f1eb15c109402a0c901064bc1a3326a3714e81070ad4cb182c1265003943a43ac3dc18c183e430075bd1c003210c4107aede9c1a3a0a1c546270a1e4fe818e5439601c3c00a87400419a70a6982a50ca0156906be19e01d70459b84062a402a14901a8b952a041ab04c00bf0e50e30f10ef0f20759c18e0070dcb06abc1ab17e7066b01c35216bc18b9752961b05d4ad86c13f60a1c0815584015084012b256700db871041bf907989525cc681 (cond (Nat.blt j 33) 0x1071a9a94017517316d17706db41a6c0a680297e0729cb31b0a4d8600c8730041d7846a075d913ec4c1fad0a4ed7a01ee907b94e0a3cd7e10a0c428106fbc9f0d8d521cca814ab0a4844da61770ec168016e17216706da01a670ae070f8031d4d4106eb4806ce428ec241801beb072cc02614dc13af32a0a3f550e186c1005a85b059058c5b85bc29770a5d41c7e087310806dcf186c1402e018b337406d89ff57841e28077f81d704a90608028ff07b9e617186c10a3c05075b41c370a831080660f186c10a4b81cab077fccf84b8ca144281002926a4b732a04021cc8810d97328056d8292907acd0a1d46815e500c75130663714e8107da8012712e13613413c1601387f10ac0a2072981b019f20629d6d51e51b11901aa4076e0ea0be428e3349bcbe818e5141dfc076f01fe907591ca4b953a041ae9067701b31074d418b10a7310804cc81dbe973c61b04cec18ac06aa4012e12813c122130064adfb56c47065be90ad86c142b362070c41d3d0c1b27067f8214c42010fc068bc1a655f8062a4abc1dae004b41925060bd094c4281853961b040134136066cd6a0a8c9e81c682a407706bd01af2063e8182c0a4dd4a4c4281064941d2f06fd4b074cc01221280fb12613413212a069e028e3075c028b70a0061ed180df11b41dac4777e5076071e818019e65a90a995e4690098541041d19 0x1072ac1db5859732a041cbe4712630699c1afe670006946886846bc5f45fc6c4606bd4292c4ea078a52d52f4d0aadc1932062ac1a76a85b62b04197d074f818610fc625669068b4ffd886952d8ac16265f3072841db1849732a041cba064b4206b858901a626264b50e7006b41abf063f01aea06be439801aa1ab1ac202ab20b521080402d4c901065dc01d4c901069b83d418f0060e97f81cb93b1075f418790a4d840a4b8292c3b507c9018f8077cc1dab071fc1c79071c4ec0293442a871a0552e8ca816600069068c69869c296506fe019ff072d90281da81314c863f0068c5ec6946986843c418ec06652d06deceb450a590292c3440aaa41e61076a41d9388183916a07c801e3b0630a4a8296a5f798c653a04dc4282db8dc53a041b2d005f868068c688a0ee063a418d4aae1318ec10a4a0ea429600a6a829a8075d41b77072c438c18325f6069d8292dd718ec11c412b121428731a057c4b8e92dd4a8106da01e4016f17d17317b07be82e41c69341bb94b406d94292c0a3e01db906fdc02a0c9813bb064c41c76982c61b041d255ed3697643ab3aa06cbc017a060ac28ff0a3f41eed07bd4187e063a43075075f1aac1b3e071b1a9c0175177179681d6d0e506380e841b6f072a429a20bb060a97b8d74c069b81f030a3f828fc07bb01ef4061f4fbd4aa1c681073075e9aa41b3c)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x11ee1e01be1ec1f8062a5ca4197906306c8c1b642429bd13007db41b3e06b941dfe07ad81cfaa8dc43a0663710e81a5dc43a041a680ea83280419a91cf6c19e40678d4a1d0681067e65d3186c107d84365d0e01007986d87b47b01eae06fa01b2722e2f297c654a0428ac007907ac7bc7b81eaa52b07ab14c018210d97538041c3d07cf019bf829751a060a5d06811b0b75c61b05d07182c12350b75438041abf754c61b0401ae1ac1b91e21e31e606cc81f37442af0078b149690b186c107cf03ee90a0106bbc1ab156a0a6ac0150c841062e41ab806bdc1ba106ebc696a365d6811230bd0a53108041f300e2066cc01b61e01b51bd1a71a91b21b42c2aea079d02977067cc1e7e52213a078802975077981e3e061c429eb67e064bc7f81c32070f82aa7074b13901b240a1f41e380a1dc296f0a4ec2937074b81bba077f01be487dc43a0480658019ae1429e006c86e3710e81c95f64b05cd53e01822062a41e3906df53901a780ee07494361d4a01006ec6bc1a28066ac1e3185dc43a05cd02e03ea9ee54e810fa078d41b77062bc01aa1a90f61419a500db841041d6506ecc19af0069c6986a06906d86d06a818671220a99d8ac18fd0e3073a920668c1a7b064dc1d641c02a1d401234293852e41af90a4e02930060dc5067a01ec4a296e10a8100a5426041be306f9c29b406295ce81cf9 (cond (Nat.blt j 36) 0x1063b53cc193085c643a041d2d0a3c01a29064941b7b008e5507182c1f6541090437150e0106efc023122807bb01eac072995b401fe2362251f92342272292282332c19e8341e710a7901ef90a1981e3507e07b9c29ea07bc55d42aeb27106347a07e981fa206cf829b0281acc18507aac1ee956c064c01aa613186c1667328410a0478c18f007bb41ee356e0a7901ae617592c107ba8022b23022122f22507a07bb49b41fa20a6b02b395711a9241e6d0a7801e311c19e47c1f7e1881ae066c296dd0e815b1007430204194010c404106c070801dfe0ab911cc18bd069d41cf80a7c59065f81cfa7c1a32067853971b0400ab881ee20600a7bc19fc073e001ff1fb1fd2292260c2b2307a8d58c5881e2b073cc1e670a6e81d02b3307b9d5ac68caa81a7c069cedd3186c1071d81eb4007f489c7dc7b47bc7e47ec1c82b3107b955a46841e670a6f01e2d062e06068b01a70069b19f01a6e06cc9298aa01e01aad4a800db741041aeb0a38c28bd07090ca01c20074a2df710e8100b97370429a563f13626506bb81c2875dc43a04ab01af8079fc02221f21ee06d078a018c1f7d141b350a5fc606bd41d8025cc8010c1d232a96e4ca81007d47bc7f0182a1ed8ac100873200429e206d8c1b6906807aed4fc282c06fdc031d04c10a2ce5f190e81b7c643a0663190e8146f47853c071a419ae3c0 0x429ae1a4073e41cf5281b2b06e8dd770ca81009d09841f6b73106885ba5d254ca8106bec1db60a6ac1b2d073c81c325b257d8ec172d06ecc027123723823e26e2680a9e55d019f506ed029e7556d9c941f7c5e707da01921076d81cee06cf419620065435041a74067f69ee152810a6cc1e2a078b029a7076801cee073c0183e47d5b7070b2e3b25681521960b042a6b0699c1a6c85dc32a04026426626723226826226b3c1f7c073893802afe0adfc18fb2fb00c9745041ee5d3182c197c653a041b429ac0a6d05b01ae0064e41cb906cd01bab069b029be215f819b300c9757040150c4c1474060d41d770788c19f3062ca10e582c1f6543090550f182c10a84318041beb221008f48a48a08b898450660a6b41ab9072c95901b2d07ce018f3072f13e41a28521740b041a3a062d01962943c60b042977062ac1cbe4b3067b01ba087dc32a041a35008c88c08b88e08f08e418ed0a707be960acd81eb6079e81e3e5760a7b45d5406a9419f1074a0a072a81b81ac28f9242a21066b81d2a06294507c901b7306f0c1aa24a30d8743804193107ed81fb0074bc29b8068ac19ba069066f0023623a22c22e2222370a5501e780a7ac1e3c063ad206a8c1d2607ad15d080691c19ac0a7fc1d28067bc1b028f70628c307c881b7106d072a02b34173072b14f81b7e0a6d419b9066ec1a295a5)) (cond (Nat.blt j 38) 0x1068fc29ee181a6e0aa801ab02019b85b9009f8aac9f4ac4a80ab8a8cac8a8819654579198a9d7192c1332074bce00da8710428270a0b42a2f06f96a1ed82c10760adc54b08f829f606fa01fe362c3b92625fe069a450a6a81d31068ac29ea218730a05ba81e380a9ec015085811a6318ca816be5b2068cc02ae2a727b2ab0725fa069941fbf07e941e271019a306aa002150c4106206ab01a311395b073b4b4421870b057f802a42a82ab1d6e82ab106f0aefc1fbc625235064ec1c7606bc13076d95a8b921a06dcf182c1219730a0402a72a027e2a42740d6d81ac1fb807df82ab1067d41a6e060ed3f01db607ec1485cc2c1076c56a41be906a802a20066a159029be4e4074953e81a2a6c1be706a9402a526d26c27227c06907df019356c2aad5ea5ab5e706fa1ce41a770a7fcb074801b38754960b041fe506de01b730a7c01b344e20d54328054ec1ae706fb81a3006af01e62078f9d46582c10a6e81d2100f6435041901ca0069e03b5442010aa801be1b8dc32a07253d8ec1a5b821a041cb400da5120402742632607c1fac0829e70a7a41de637c067a41ba5009c09cc9e89808fc9949dc9c500aa881bbd0a7c1e5bf72e5a00aeb81fab5f422407df42a3c07dc4192a06794a06bc81b2706cc01b2b0a6f8706e901be506db83b6a060106b84025d4cc1a8b731a041b70076a0036dcc41 (cond (Nat.blt j 39) 0x12f52bd0740aebd60087540045068e41ae20add82aa362762d00c8757058942c02e81fed067ac79214f182c127672d620722291f94d82a2d1f7075d0290021d4c81063cc1c3506ff81aa17af0b700af8bb0bc0ae0bb8b80bcd13ca06f6226290ad0aea82dc282407fa819a300ba855041bb43f973500da851044566364532077f02a95f47cdcac2a356fe06f941bfb073997f10f51ea54f182c10a8a018ef075bc03d94d41069f01c7e0b27aa00b98accba4bb8bacc6240b207fec2ab207f942af867906fe0283c0d7e5dbc5a82a3206f889218530a042ab77d50a8941d6c00b94ba4b9cac4a072fc25d50a01077e070075432042b82bfe431760b041ffa13b0c79025d4ca010a70a8b01b6d07900b90b9c55fd0635f60abb42ac59dd4f182c12776fe6f300b8030610a92273220a8cc1cb809754380402bb2ab2aa2e32bf7c29c1ff00aa9c1973074f880afb02a2d0a8bdd50842412ff0e956207edd7941b28859743a044072b1d53182c175c643a04282006ecc0066cc1aa907ffe1525c2c100ad4a90ae0a9ca8cae4af0196c617ad9a4933a074dc2801fed6361fe00c74310550a0d41bed242a370a0bc706dad3e55cc1d3457966407798282918212906ad41aaa069cc1d201002b72ba07ec56f41abf4e198dc32a041cfa0aa8dd0f182c1218430a0402af2b32a307f9d8c029ae074d41a2f 0x16ea0a9721804021c8481640329c9c197c632a042ea086010a2ee887182c10aa802a7e077941deb5baa8dc32a06eb70ca8197dc32a041ca00eba218054b01ba63e07ad85a931a05ca5dc32a043b61460161e8ae9fb12c1ba7d63b05529cca81068b4fb0ebe1765d2815e77e701c7ccc5a3223276cce8286587a932a0550abfc2c6d23d67e63f07281fb522065c1864075b8287f14ecc40087544048071941beb75a943a041aef0f90162fe332333488901db1073dc85640aa881aa100cd4cb173220a180282c301c3d6393b3071bd001932b2fc58cc4c859e5fa02e1c8601071f02ab10d87218041c79638382af80b1988d8283d0d9e81cf30e60875318041c3e0708080a9f58d568c1ba9181be45e306f84041532c33032732d48be01c776757e4258fcc1fe07984283b95c643a041802a7b06e9dd0e582c1181ba700a742405d969d318ec10b95428058bd4e5d6a4ca81069d41ae2076941c3700ca4932038b2f6071c19b9ef42e9c8601637107d8283307ffdd2a4ca8106ebd8d02a3f071842da9f70ca810718c1bb700bf8832034c94bac50a0d95e82a690a9942866079b82f98fdfdd8d2553182c187a954a041bb90a95438041b7a0a9c001cbf01cf00062fc075ac014bf01e280040a1c00102b6f0040a9b000c2a6d0020acf002f22f40bd0a0a81d58a020a8ec2a3d302c95b802f82e5))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x4eb42c1ac17e42c6507cfc1bb906f8818b247e00cba800418a00b0c818a107be81e2a07cf018b200ca85304032e15c100ca85504187f0ac901e2906bdc18aca54c63b04ce802e15181b8da54a041d64074d16dd5dc19710023aa0a7b000ce943188420100e94df4294e84dd4db4df0de0dc82b4e88287c0a2c82ea0ca010a027211a901872061dc1875a8c643a042c6e07cf82afb0b0981f30077f81b750aaec18a6741e22a85c63b05e062841ba6074f41cbf13100de0de828428cdf429cdf0e84290df81f49bc1eb20a2c97d828ac0a1e01a41a1cb86982aed2076bd0097532041c3a13a072dae9f196c10b006ba8197e5ad005430305406c07787b954a0421d0c201541cb6077071070b4037806209ca0e3f90c3a428ef00dcc1f4d9c28ab5ef0a3801cb706fc17b82ab200dd41e4dc01f8de41ecdc8dd81f0b721c60b05f27a069ec1b2f0a28dbb81d099803254c410a4dc3714860100c7527041d387e007ba818295b60a2997a85e82ae10b2a4a7b854a972a043516081a26060801bec6204243e700db0dbc1d01d8dc0dcc28a45e81780aafc9fd0fc1dac423135066fc036b07537236f07a0a28d79d9973c60b059c81bb5a87c63b041ee30e028036b07036607736f07107436c072368589c41a7206c99bf29d718ec10a1e5b90287f5e31730aae89e803250c41542ca1931c60b042863 (cond (Nat.blt j 42) 0x50c01ff87a0221a72c61b046f81a3606f587ec1c361c1cb652a941a054a9d068136e9f192c1068dd8a003e30f13e106a0ee0ef3ed3ea743c0fb83d82cf70a1adcb8d8028ab42b07fcc80b3d41cb20a953180616a50a8100c9535042f5bb01c2f07fa02aa1a87c64b041d350a93208041de21a1328740a047c419400e858f98f9c3b4ef03a8f8ceea553186c177a0a18e1ea50e8172507fa86063d45941c60b041ae206ea8295042010a7c6e97192c11ed063b8287d072e019f4072d01cf80a0edbec03b641d3b40e23a93bd3e10e43e00e6775a52c61b0418f00bd0b3a4193c078cc283d72033287a942a041cfb0a1f0ff01fe40a0b1caa506817210688870a9d01db7a7dc43a047a2eb710e81571281e37129081d231ec17406afc19ee2b6067881d7f063a003bb4a12002e9d501a74c60b0419bf0639400be3ad0bb3b40bda7c643a042a6eb190e810b95328055a828700679c3073ac4881cfc0ba75380400b93ae067981afd5ec5403783a237a38dfce942e8ebcec57ec18a00629018a30b19c282307d841e2f07bf42c3507cfc1e2d17e06eec18b53c1be4062d0206ed8db41d6f07dad7801afd07edc2a681bb076ac03773a137e3a43790b93ad6b1062882c340628c1efc078b01f3e062d018ad062902b295fa078b81cee082a6d0a99c1efe062bc7d01d6c00dd8df4de0e80c3a30b8 0x112a072912f11fc19f433894c653a042508420100a9422057d8e898bd9a81e6432b63466d30bdc282c0aac693714e81076c401284250a342312a42642407612f12c4270cc3333757e363536106dc94d41cb7062fc1d3d37926206ca98b424b747a4f33a0728071ac2e01e66064a4aa01e623b163207bf004220750a2127071f81abc741cea7276c012a0740a14243f812642242142512728cc403250d410a0843b01d6037273372a075ac1d6f071a0187885a932a0612a4ca81073981c7e332374072d91f02a5082016ac098bc1b6c52f16e0b676414007c06f1203fd3ff12242007ff43a01d3c067a03f81c7874a953a043d254f186c17612e672a931a042c803f10ff3fb0fd06b0781213ef3f73fc0fc0b49428b90a1e50e5cf1836e781d3810f0fb0aae08b5cd41d630a1d53881ceea7c654a05199cf8bb1caa5468100fb83f03f8fb03e8fe4fe0fd41a0287655ce428b643607ff9ccc1db20a1d019250de141ceb5ae4e20a1c8286685a943a05cc556f9226060dcf00fb0fa8fd83fcfcc1cc3e02d200a1d1cdcda428b47380a8941df01fb06bd42aad1e3a5c643a041cdcf01d066f7072e8b00fd0190fa03e8fb03d9cbc2870076b819210a1c9107fe888019250dcb81d3c5f20d87328058b41db5601ce84720be00fa03d8f98188fc83ec1bc3d0fccfbc3e42cfc0a1c1cccd955074bc28b0)) (cond (Nat.blt j 44) 0x4183800eda54059ec1f3106edc1cfc07b9c1ea55380718c1c3b074801ea185a742a041ce3a74d63b041f2d00eda74041cfb005b42dc3910ec5a01b57485981ce011ddc1daf076cc18bc081ce4073f1bcc1cef06a06907e005a459d1981ce206684a953a04286307c0118d1945951903845a02d11805b4e158070c4e961ea54a8107680df0307381276d062e01d79598a8c653a0438000b11624600be43f46146416543d1672cd9111f94b5975c62b041c2d3a12028640662c4fc1cb97ee136073ca5d7186c1079b59ac29210a9a846b5187e6e9f596c10ab9d0a9d46810779d9917005890f10f44f4188c079a99a0283e069981f3232e66342a951a04043a13e4360a0f9ac19d07d0cdc2ae307790013a4390a94350b613c328074b80254c801701d6e67d762072d58004e50b50c44f42d04ed0dd0d429c580700c9545047061e9e94025508817b2009541205ed40255008173a675069989b588418ab5fc077dc1cb036c0658212a5ca8107c91cf018a70a0d03901dfe2bf064e001331320ae13442f0a142d13542b13713a4315ccf883c282f38c00a95400419f90a9541804187314e881cac3dce418a40e1075942671069889a57e01df3077ec193c064d41f212bc0a0c4042c42f42e137331975c60b041d22328750a0428300aad42a8cd01db60109c1ec2a04b50844bc4c50a44b10ac8446 (cond (Nat.blt j 45) 0x428771494d9a887ba0b0b9ec403294d4107d801dbc00a5322042e0c82010a580293a06adc19804711a61a94a30f3477082f028a107ced8e4287f0a9068981fe97bd077bc28fd601d76064fc1f39011d83fd1cc6a03c91c06952882a1c7bd0a3f88064ec1cac073fdbc4283209ea41dea077b81d366f5063dd707988288193e6c28a0079901d38075dc1f64003f869069528429c7073f81cfd1018f60a184a973a04287e00c97350401a447246c4a00f80ee1a70fb47e1a261ecc4064dd2982af77b90a3e81e38066ac1e3ca87d62b06a1f58ec1066881db93293b50a1f84a81f6e06380046547e0eb4791a147b1a417f47c54285bd82a621818210779cfe04b6a1f186c1073cd4ad3b8fd01eb607ae9a98197d2fc33e6f00a1f01f7007d99a843e10aa5c681328710a065c7182c1005f03983cd1a85e85e51d91dc1e307ab067cc19627b10a3c819a307c072ecb28287413f0750738c1d3b071981e38076b81d6b101d2b3f07a656307ae81d275790669d52a5ce8152a931a04ce04a97a401750e30f01774734604741764711790a1c41c81d3813c076c0e81fa139c53e21215298ec15a11280777b6126081b646fe523076e8046e17846f0a416706ca13b0043e46e075901d21073a41d24521777010f41ea900c9747041cff77507488016f43617146100eda84041cb1072379060c41a81f2a 0x400830760aef800c1c588800c1c81d780030634fb26c0034fb0621f3003067577003071571003353b90ac00cd4ed076b800c5d41dbd004174075d0010185c85ba72a0400df6930030b1c80082c790021c1e3b0020627a40044e30a5a4011fd400dff4008182601c393a47d018d2e5f0601ef0624e116845634807780db0fb93ec2067c41d7c067a419b5067ac19b7316a82c72075a0a001853a1d553a5c5059d24be1f30624b8165cf18ac1181d6277b77557a00fc97504dd5ba819a10b19c1cfbfc74219041f25067a819e8067a401e71e8653987a9a1ec1631ef4bc792d100c1d3f3f320ed5cf028e86a111ca1ac41d63067a5ad019e8066c819b00679c1d770097437050841f236e70b19004ba487a1b0a6882b7b52206ec001e74e31e46cb4b724e160292d07b173b267e7390a3941936073da12e9ca817ec065ec2c69064cc19e8a85c73b0419e1b8d975a0404b53c78d60a5ec2b6806bc9abc00c794032e9dc1002060800112bd3074c001def8019f9401c4d41df500b061840306f0036e9cc100b0a8c402d1f0197900a1224a3074a00251e01974008477120065d001d1f43fdd800183f91dc19ba0060a7f00193f40146c029f8004077a000c29f0002060b401aa1ad0f74a347d1ab4a70ad181d376ac0e00a2941f3f63d0a28c28ef))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
