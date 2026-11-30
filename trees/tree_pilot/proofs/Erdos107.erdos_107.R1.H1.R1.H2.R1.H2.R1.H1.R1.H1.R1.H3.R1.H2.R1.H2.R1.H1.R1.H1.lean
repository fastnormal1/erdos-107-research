import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,true)],[(2765,true)],[(1930,true)],[(2492,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x432e482010049c1d948201004941d944201004e828c84201004e01cc84201004d818c84201004d014c84201004c810c8420100000017c100fedc504012c00fedb50400c03fb2d41004944a003b72c410038848c0372e9410049003b6e4c1003840372e4010018003726101001a803ae610100400da980040000003f0402ea6101002cc03729d81002c403729d01002bc03729c8101200dc9740400630ae00cb9740400e600da8740400a700dca640400a500dca62040240372590101a00eb96004060288032e59010032c009201407e00cb9620404802ea58c101400f98650404803a6194101000c986504038a00b98650403803e5d94100c00e9765040280325d941008000006f0402e5d94101d00b87650406c4009876504064000007c100987630407c03729481001e802a1d481001a4029d95010019c029d948100194029d94010018c025d940100184021d9401001c80372d0c100f00dca4204006a00a8742040000000f04021d91c101600765460405001d95101012007654204000000bf0403728c8100000037c100cb9360406402a1cc8100800765360401801d94d010040076532040000002f0401d9490100e00a871204050024c8401012006321004040014c848100e004321404030010c848100000033c100a87020401c00c840810000002bc1000009f040000008f0400001fc1 (cond (Nat.blt j 2) 0x402730cb874804026c0da874804022d0dca6480400c7a0026191c1007888b032e59201009a432e1920100894372952010089832e552010098c32e15201008f02a1d5201005fc32d95201008a435d952010089c31d952010089429d95201007d43f728e01007cc3729ce01007c437298e010031ac00986370401a61f00cb963804022d0cb86380401e90dca5380401ea0cb953804013b0cb75380402200a875380401630cb65380401ed0d765380401eb0c765380401e90a765380401b90dca4380401ba0cb943804012b0cb74380401f00a874380401330cb64380401bd07654380401661b00cb96280401ed0cb86280401ac0cb95280401b50a765280401a80cb94280401e50cb84280401af076542804017f0dca7180401ba0da871804013417e0cb96180401790dca5180401b40a875180401a30d765180401a10c7651804017f0a765180401720cb94180401af0cb84180401790765418040177076531804016a0cb921804017307652180401a80cb32180401a60c932180401a40a832180401a20a732180401a00a6321804017e086321804017c076321804017a0a53218040178075321804017606532180401740a432180401720743218040170064321804016e05432180401270dca7080400be1280cb96080401650cb860804012f0a7650804012d076540804012b07653080400fe 0x40325e987329040177fe963290402fef9863290403362ff98763290402fd98753290400f9f9653290400f7e9653290402f498653290402f5987432904012bf9643290402ee98643290400ea98543290400eb965432904036c262fedcb190402e698654190402fe2e798763190400e0e9853190400fbf9643190400bc98543190400bd965431904033e234edcb2190402f22bb98762190402b698652190400a1ba942190402b598742190400ebf9642190402ae98642190400aa98542190400ab965421904032c222fedcb090400a7fe965090400bffe964090401fcfedc2090403241faedcb209040325edb92090402b627f987620904027a9865209040278986420904007796532090402f81eeedcb10904027298631090400a998431090400a996431090402f0dcb21090405eea484241003ffe5884241003f7a5884241009926188424100182614842410018659484241001de61084241001de59084241009f43f729e0100ae09ec372a1e010022800888000878802b31b50cba8780401fa0fdc96804022b0feb9680402700dca96804026e0fdca5804026c0dca7580402ac0cb87580402680dca6580401088c026195c1002230007f099832e5960100a8c32e19601009b43b5d9601009ac371d9601009a46c432dd96010099c369d960100994329d9601008d43f729201008cc3729d201)) (cond (Nat.blt j 4) 0x6196486c1010de1d2486c1010ca192486c1008ba152486c1008bd952486c1010b218e486c1008a214e486c1008a594e486c1008fe10e486c1008fd90e486c1010961e50c6810108e1e508681009d58e50868101290ffe1e4c8681012887e9d64c8681012807e5964c8681011f88c5924c8681011f0aad8a4c8681011e9960c8681011e1520c8681011d9518c8681006dea4b2c2c10088e10e542c1009fd886502c100f9a196482c10078a152482c100f8a18e482c10078594e482c1007e590e482c1006ea146482c1006ed946482c1007c6106482c1007c5906482c1008ad8c6482c100ed61ce442c1007a610e442c1007a590e442c100ebe1e50828100eb61e48428100ea21a4842810069d9648428100bfbfb71da4101098bf3fb72d64100bebfb72164100be3fb71964101080bdbfb72d24100ed3ae1d924100ec8defe61d9241005dffa59524100fe0bbbfb72ce4100bb3fb724e4100dcfe61d4e4100dc7a61d4e4100dbfe61d0e4100e90db661d90e4100dae61d50e410059fe5950e4100d9261950e4100f98af3fb72ca4100debae1d8a4100cfba6194a4100f80adbb72d0a4100ad3b7250a4100effb6e50a4100cdbe6190a4100db8cde61d90a4100cd661d50a41004c7e5950a4100cba61950a4100ecffb6cca4100eb8a93b72cca4100a8bb724ca4100eb7b6e4ca4100c9fe61cca41 (cond (Nat.blt j 5) 0x40531a7cb65a0404e4dceb84a040331a85cb4b0405ac32fa8cb94a0405aaa7cb94a0405a8a6cb94a0405a686cb94a0405a476cb94a0405a2a5cb94a0405a075cb94a04057e65cb94a0405bba6cb84a0402fda8c954a04056c876b94b0405b4cbd863a0402f7a85cb3b0405722f5a8cb93a040570a7cb93a04056ea6cb93a04056c86cb93a04056a76cb93a040568a5cb93a04056675cb93a04056465cb93a040562a4cb93a04056074cb93a04053e64cb93a04053c54cb93a04052e876b93b0404f5874953b0404f0864953b0405284f1876943b0404ef875943b0404ea865943b0402f1b76e92b0402afa85cb2b0402afa94cb2b0402aba84cb2b0402a9a83cb2b040524a6cb92a04052286cb92a04052076cb92a0404fea5cb92a0404fc85cb92a0404fa75cb92a0404f865cb92a0404f6a4cb92a0404f474cb92a0404f264cb92a0404f054cb92a0404eea3cb92a0404ec73cb92a0404ea63cb92a0404e853cb92a0404e643cb92a0404b8876b92b04047c864952b04047d873952b040478863952b0402af843952b0402af643952b0404ac475876942b040470865942b040471873942b04046c863942b040268853942b040269653942b040466865932b040464864932b0402b9639542a040229a82cb1b0404a486cb91a04043c863951b04047443d876921b04043b875921b040436 0x10fdc878041ad2a4029508815402990981009421307ae4842415a50a62108068f1d8a8137d00fe82c928802e50941246ac484e5a11cfdc00ae3f80b052423a63c00a8656051f52e50990fd1fccac4d44bd5954fcd9ccec7a42a150e012f80f40a543080464280790fd0feb8580429d90a010a76438049b8eba152e4ac11a3195e4fbc00a63ff3f00a84b24fc2323241285381e22f20ee33642c63247643812e53e3600a75438051dccbcbde1d6e52c10a7530804295086010feb87804994e9c5f55ccfa7a50842410a8642806e1ba52c1015ebb73ee6c1015e3b73e62c100f97b2be62c100fa3aebe62c1017afb7ee6281017a7b3ee62810179f73ee628101797abee62810178d5ab73ae6281017876bae6281016fced72bae628101593b73e5ec10178fb7ee5e810178558373ae5e81016ff6bae5e81014f373ae1e81014ebb73e5ac100f9fadfe5ac1016e3b7ee5a81014d3723a5ac1014cb71fa5ac1017c2e1fa5ac1016c363ae5a81016bb23ae5a81016b35fae5a81014a373ae1a81016a3236e5a810169b1f6e5a81016929f6e5a81016897821f6e5a81016817a8db6a32e5a81015f97a29f2e5a81015f17996ea1f2e5a81013e3b73e56c1013db723a56c1013d371ba56c1013cb73ae1681013c373add681016e8cf6a32e5681016e29f2e5681016da9b2e5681016d21b2e5681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x14fd2b92003fae541feb9329050a46cc6b578d6f4f94edceec99c29d2c7fae50a41eb8f96b045cc5c41881fc3d43ac1b45ec4d42883f714e012ee22afeb920904012a5204701285326b20700ba40b5b82623b01030096431054d41f8190dd4198012812446e1265306b03895b63ae0a75318049fcecd2a48fd5e4abd3cd58c1b42dd2d571119c1c429d48601261d6e4ac11a90a15b93bb07d3730a04690a20a30a4004911a8489ab0a156c8ea81f94b0ec12981a81cc3e13c02d13c97e97c94d8842813b9568f218a8107a07beb86219041f401204660fe5722a84ec6a80660b047500a7532045f4e946cc02e4c9415f2381a002950d0126f3350a754180400fb06a4610f956d2a35234703d00f10c0250c9c12321ac5a84c00f906834e0ef43f0f756b2a14e57c2a51a11b8cfcc5a7485de97250e8137ceb9320904298c82012a819b0a541080402990d01416320a04ca429d90601003c51810dc3bd58c9e4da5ad570a1466a54cb3b044d16abae50ca41003b9d00c8752043f71d6010e24654320ea4b84f4528481f11851e80194c84137536f0b50a7631806931d8e81a5c763a05b57c37e22971d928112b333eb9421907ae508241536421a04c59082810a531080400e10bd4270bf66b4524fd1c1c52bd30a5431804d100195084132b508ec95ad436210a04a3a6002f508c2ed2a402995041 (cond (Nat.blt j 8) 0x15385f832e0ad7305215324f767a6366343b8303c02a43d07f88907898b95910a81959808434713893816f9bf042b73fa5e810dc86280451e42761220614e8005fc1cd6c53d03b48fe9432904484481399f274b74e92b04371d0e010c017f06f4f00e92655253773fade81dcfe98a048d7fa4842410159dc8cb84bb4b8c029d850107f00a751004ec578d8cc1f42ac6f405647204e90ce27a08ff99b0388ba81f4ec03c58c82a8057f6ff0f10710752ef0e1016f81985d95895f9bf939ddb00258844143100a7634057e863fe3fa13e2403721d010dc873804371d4e01873b92b042e99990982883a06d806630075320042e01a8016d16975bf5bcd3994553905ac4dcfeb8a044d8eb0fd829d8860163f4a5005a96d8bc01c5bc13845a110fa4e356afeb9439046dc2f454390b24ad0064213044a9163c636430509814e9d8a810feca3805581300595bad2f058d2f86cc2e8c0f55b12eb5c7c41f068429d08601287894883fb2960154a763a057f0fc84906264874b92b050e9d8a8157056a743b92b072badd28101318ca4ae4150c4201004dc4edb852c84e52d03721d6010ea5a62e0307981c5ba82a194e015e75333e117d0fb0b40cffeb921904c90ac01dc01336e70a86548054d9d4ee4ac122bcaeb75a044f83fb292010dc5438046d8fa179801314bf4a647707712f0e16b95f35a3539 0x6d93a4ac19542109041d908601003cd196d97a4ac10a60a7003c52b588d9ed2fc0214c9c1853b92b054f57859f52ccbb58cdb4b961c0754108042899fe941090406767b22aa74a653a04422b2277375ed15763a852a04dc14e05919e0ba007af12b1676af1632a736feb9532905d2a14e81223007c8399efda8959c2f95e1481281d90312807432080481c30660aa003907c15d82fc2f1ef5a815948e850650a9078eb8632906e1ba4ac1141ddaa0da92a01c41d4c4201145c148c19401ec2b4230ec86329044e418dd2a18e8136a6a407543180528c00bc1e87b353d7ed6e26bc0fe47a46a2c8c88b81d0c4201141a81bc24af242d801e65fe688c826dc22a12d78047554500dc8640401e30b76b71964735e9157ec8bed97a52c10dc65380773fada81006fc2cdacdcea18a8139ae14cd2916906077101948420127ae194a411d5f11c807a62e527ae1486411ea2407a46ad2e36b30dc8548043721920146d0764308050d484281ec8521907ae54864173a852a047880ec865290467a307621080400a21ae6a807d53446807543080440660dc865807b21886411ef0f20c01aa12d0ae0a86438043c0007c4fd7345fe5e85b45783340b31d0d90c9c882996a8c9056a24620be1241f23fa7015084201387fe9421906dd7a52c1001e16993e53a03c828c9d182c4b75e92b04c001d8688f122)) (cond (Nat.blt j 10) 0x12e175a864a04b91d6a10e8152f2bd0dc7518040210c9410b43e35bd06e1e507836f01b89ef89d83bc9e1af8186c3fe1a162a060c1eb18819a97ad480186312a7260af50e342b4499cc07906b0b80af0c00a8654042a194a011635b836652e0a8521804032d95810cb543804cfc30f200dc85404ad058c7c8da96e0f01aec9bc58c65ad7e10ff6ab1282390f70f80f21f21f15b73953218a81b54e92b0458373fad68101adc4fc9ad7806842a1886015a87bc0fa1b86a66fa0086325053e402194941008653706196e52c173467e00521010420e6687d43f83b490e81e71e8009909e8aa140bc3740098c18306f35b80724f36e106f2ad2a906c6fd406c0ec41d5086010637324b867a1031c20ba0ac3720b339cc004f72a536925234ea4a2006242760c2a884f6004cceb5cbd6d07bc3e03623543921b05419b4f45fe01bb7ae544241198e17f0da0e913cbee5482410763108041d90c601431520b04023707ceb8642905c902bbae548241365008d04a1ab13900218c8415a81a12fb5c800b95450402e5494136133d0a962d0dc863804ce03a51b86e54b0795084241439542a0401205a117a5f0109e19c9990ce95432904c2353230dc6438053817a81d070e3016b43f57b599d8bc032194410680dc8538041a038096a9e9521090403a59541b86e95b0773fa5a815e30ac0a64b9062639669 (cond (Nat.blt j 11) 0x10fd7ae5aa5ac6ba143d523fc3ecfeb9529043a9adcba7e550ca41eb8f95b0400f0421950b05acffae5424100bb46e59cc01950c41864b93b0402ee2ea4868818018e2feb9319046d818a51a572b009543005e99c83fae54e4157957d6fd39decc2f97fd0feca78059c05e8cb0cc092002a194811b166b664653b92b06192e4ac13250e453a642a04f6e0eb6f94b072bad968100cad5bc1e83fcad40feb86490598d4cc1f188ca7212c07700ca7538048dcaf48e0c95b9c5bd59d5ac9f46cd98402be3327622f86fc0fec878045c4f5634ed875b93b04cf1da89883fb1d6013391791818676326362b9caeb87a04be08bd498299086015fbf94210905be3ae3e52c10018a300ca75305925f9e10ee4ac12fe63a135c7eb84a058bb1fae9a81feb832906996e0ec1005fcaad880490ab5f85bcd8998d418a143359e8dcfc81c59044078512e92f148bd5356153ae10ca4151d6990e813f55ef2f71f70aa7e93a10a00018a472a73c7a07667644e44e218cb06bc6d87d833faeb8643904962d2939dc8c02a6159982e03ac6e05d42b4ff002a50fe2a762041ce5d6a18e8106281c99df1bb0187a42c7ba5f92018a47627604e04be0dc754804290c9c6a86c47c430a86418043b03cc2e05c50e06d02a40ec8642904fc83d41d9042014bf415320a05be8027d7317756270054323046c801d50d012b9 0x16e40dc871805384980ee5fa42847c42bc18fc7290b733b3bd0747ed2f16c6c5be5000cf0ce02807c02b8bb08b47d0dd9a2030b71b06f86f26384e632222e3b47e45889470818fb7260b632400ceccdc1fc7bc2b4bac7cd922c0a86408058d8c802d46b9bd8dd066f04e422c3b27e25088c51d6f8ae0a0065437059e431d48601234096f82c5f99abced8cd9bd87d87dc1fdfc88b17a007e71e75bf2f522b01bc0cc8dc002a190016eb0b04bf2273ad7bd6f1863b92b04ac99e06a0ed0de9081f903bd0a87009654105972192810065427056843f00321958167022422b33e6e01637e65e60c85438047f8a94cdc032a6fa1f96f432c865b92b0486bd0647ab13266b7e3439643b92b056f95210904cdfadbe56c143a852a072bad928173201dbcc8d2c47e46cde8d1bd28c7f53c443a736d7b71b112a3254796b71f2865b93b05e804adef04f10c94c6482c13dc8400a90cbb13a9dd003230671b70751bb2ddfd1ac7e43062f8d94da5dcc31d442014e800bf47c86e5cfc9a91bddf47dc752b33b0a842180418b846c0fd07e0c76418050ed39cb9c7c5dd4290371d0601feb842904df4e8deb5ecdb5af1e50e1475431920b044b00062e1dcc3e01e4ffd506482c111ae802f972f746b41ac6c5cdc7a818ed1e217e3403a589412d4c018b3214d1ce9b91b89af8bd8b80dd1aa01c9e90de1ea11)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x11c5b48ec7dd980791ee80061e5eb4be92f57c4b801908420100e8c39ccdccccdc42e87d0e850e5eac03a20e62360f43418761823363323700b91f33a062e7aa001875627061dc8e4237f064a5db43898dc037c061c018b2060f1dc1c98197e0659c6fd5d89a51991e87b8371cc201862b91b055b1b00df4186d061bc1871061cc3848c43bc18fa060f5dd5ce5bfdcbd5d57fd8a58acc8de95e8cdec18af76d0b41fe3312352663b747746f73a842a043fb1ce010742108043a71fae1a8166ba63b92b041f1ce990a817693e100dd82e88a83a1b2837326f807432a0ad3747e877e7204e052462233200b92130418231441c600dd190b82280e61cca0d882ac794dc9f99df1bf948a196c86c15ff32ffeb21090418200feda580720facac1a5dc83a04036e36a093493c87f1bd02c88883808fc8981b09808dd50e91e23ea66a7fa06800db4da52453c49d07edbcc9c0aecfa5fe4268713a1e13ad00db018b0447e9bc904f026f3e87f84680fec63804032e18017a27261a36a60680dc6218071bae4a8101c84d9cd8cc2d3ac9b8ad4a544c8dcc7d5bb49a8f8dfcc0190c9c159a983c10c04f0182e0092101042a47e42dc1dc6acccd0a7fae442410f74a667c238103a47d21d6e46c175a861a057a1ae5fc02a4f80880033d3e142d7f123c16353a862a04db9ce81df2bae168100cf8ce831ec (cond (Nat.blt j 14) 0x14a806080bb091e13a62c3fb68e013eb065edfecda0db4bb58fd4d90828132f942b10b05e6fd062fcbbe8f618a81862cb1b0403ee3ea2c18eb1818f13e80fed87804ee4df49f11fc18795214ff0da863804187237ea7d863a043fb69e0101ffcfa4f951ec18757f52bc30d693dd3f5856b143b21ce010ec8758043b218e014f847a062d922cab9490fe0d01c0d5f4f8c9ec07ba3e42b41280632bc7f04760626c23e27ec2fb339630411e1cf4aad7a89e4adc84f257c27a01ee4efda475061bcaec8ddfbc187f0609dce819e1066d419695614774d13caac50903311e032d066814dc41b0015893d86bf21b952c1ec86549046bc182200abc82fb53f4ef4f3060f5edc7274eb9f54b07fae50241f54210905486502c14f97f5feb95490401069dfec6a002a85ac076420804c94aa8197432126c52beb8654905eb80061953b6e50842412f02f12f21e400ebca8ca465060fdefc2a18c6011751e44ba4e63202a52ee2fc10183015cd088c78099c07a73ad7e72a120aa489518def4025908414b412d6b82fe2a32fa009521304182d0d48c5c8273122017626401191ad018280c027d7a517a17426200c55082811705fd7bf01e80e98a887f9ed819ab061e8250c420114e9c18657797200669c1970064bd5fd2ec025085c12e3eb941090441fd5f35f51aa089e9ca47957e5eec02761235f2776 0x14203f63f84607ec07d0f6101e93890f819ea369064a018b8060c98816c1a881c43c8192036a7660f54aa18b0b335961086812c04604644c284196117c347b4cbdefd7b0dacc6e837a064d818ec5f6063c92f1af8cd8d9d0f8fd0fd81e0cac1ec3d03fb69a0142f0679e9f61968136767a063f0d9929a97721281b943209042b5458c82810a7510805699d61086810e97710ec843cb2b07613acac1a6d843a040435202a1946015e033f7ba00b8633045bdec82a194201073064cc18e2123feb632904197708bb4c9cbf8cad1ccdf98bd6a45f4db07e1a850cc4e9eb07e419bb16712f1b00018e07b6064dcf90f98a941ac1810b1cd1d863b20b04006f064bc183e4e406a064d4f88194e81f0cf901a50a8183a6da4e8ec8630904a88006090182643042c4e2062f1d1e4060f018c02e508c167337d06c064b019cefc3cd6b4c9ca8c02610c410da86580436a10e014e2063c818a6060c0ff03fb5ce013d3a40219084129a73614c538421a041d818f9538210a05cf6a0a81567014b86e90c93810f802194841638542a0418a2b9542090654b2c6c146e014e10828106a0da85380419bc4370086541040062a549402e548416fc6e200b42030402d480c10a606f56e1bd012ac18a50608429d8c2014ae5b60ec86580402e480c1863cb2b05bd407ea3f43f01d1063c4c063dcfb883e03a42bb)) (cond (Nat.blt j 16) 0x418773e27376e77b9065fc193b064e419653af370a5d763a053b81aa50ec86c14790f67bd1382d8e10868106d06e75d843a040062f019324c38c19a3378082f44d819ba068a929149018ae064d1cc80062ec19315ad0e2066886bd2c4186537672507433d4bf48dddc9d0ad0a56e5a066d4182f060ad28d39c03b29d014019e0061d8183a7ff2ab17025cc149a996e4ec1064cc3719520100dc65405485af40371d401064e83fb5d601731d7eba6a0435d90e01001ac2e419793344b6060c85a019b8060892f818a02b8d7eca6a0538c3fb5d201062b80371d0814ff064bdcadcb4b80183b543920b0550e442c136d134565852b91b0418f40018ab064856a40258c8413663656f425ff91c9fac18240619019a457c17e060d01870068912912c876fa720324063b89e836994e0100a6532052e01928061b12d83062985f5c98183417edaeb86a044f8ce8d9d7945b48d001c6b9b886bdce950a81064fc0067f81920063f85a53b8788182a0ec754805bfda9419270019fc0668369fa5ac14e1067d418bd061cc1837063c5f996d5bdc021951416a62fc4a8064f81924daeb87a05becef9ad46c5eac6c818a91b3002941965068cc1a316ec6f4063c01a6006399688333a4e44e04e87ee06699f8c4c419781819f4eda7529040068c5bc81a3e063916815d818f46ea063b819380a30658c1969 (cond (Nat.blt j 17) 0x10a843080419206e85e61b3105e4ebc300a542304ac09e0186c4f3061fceac2b57dc0391bcd46a013bc3884c019f03ab063aca9821b4063b54dcd58c3bf469063cd1b85cc1837013b819e606688183626b065061a76badd28106200da646053b94b0ecbfad8864100da76404eac18fe874b62b0429404e806b997b1eb0f836bae128152100b8545043710c201daeb85a05ae836950e011a452b063842063c56dda060ace8019bb16a1a8013881ae043a862a050e9886811670018f94bf065b41c0ed44c8b0cc08eb0ee4e9d8d5ab443ef012f84c40190c481062e46066dc197b065dc18216fb54a863a04bcd288ed0187e061c16a12f93b836948601061a4eeb6badd681076754b93b04ee418a101db16f08a4ec064f20018f14b70aa4419650683e2062cc4a83e019b8069ac7feb86590418e2063812e019ee061a83c4bb51b019703723ab13a4f44fc27173a063f079c50a84318049f40190c4011b24225b82250dc4318053b404b200865350418bb4f72b2062b49b018e93a6062f52cc18652e8065ac02e194c100a86320418a520a8073275bf62f1bd3fd338061cd38c69c6a003a549411bd064c10e994a814b51a87ef062ef6bad9281a4c852a0436908601016c479c6dcdd8186d26c012a09953b0dd4c818a0007a0e8066a01a019019375bf1819ae43b43d4a50e213b0bf4a3068bc18b3 0x1065887137d7ec86a047133061a44dd9f40065c94f14e04ac5e41a390b2067983a518c28909109d0068fd3b13b94d908ceb5117316a1ec17053452806b916b293618e81a5d863a0419ee067a1fc1f812c90d12d09ec0150c4810054302042c250ec42c17fd0618c33ab864cb2b051cc68c1a24434167168014d5394ff1e8c7c21932cec1a5d864a05d76192810a54208052b03b5d4e010064203045f13fc1833067f68f5d8a810019635290733f83f52b50a3066dc2e8192517c0fc16a068a8f94ffc40feda480458c4e86f01ae0069801aed06ac16c14a95c16a819e0066e9f89ed11f508024a14a03f0624067e818704a76224a23fb534015e55b53a418b1001960067a14982801e018fc0f91670689cf895a15901c03d4025940412383fa3f42b22b1066cc2d90c0192100eda8504199fb3fa50c641478d85e94b04036194010fed65804b3780da64380498d58f6bb21a8100fec850444ff00a76430418771a106a989e419b008fa48819a004fb06d063c54f418f72392670c183b268107805063e595630018a84730b656c013e41ac18ef53b063d48dc9956fd1a099ba1be52c1dae865a05553f063d48d819ab274061c93e418a53b10b35fd0019300619d3d81af40e9137067dcec94d019a40a73ec068063b018f21691b522c7ba3beed64319052ecfb56ec7b8e00ba8470499690ee4ac1))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106ba819f61e51a406b81cd01936092884ad8b005ab074067d5ccc68c36a1920106ac4a63e061801aa4069a01a647ea06898197657e13574da83a05d36e4e814af00b932304182108189406a73b062ad9ac05a6067c1cb80254c9c117d1be5b55fb5402194c41068981a6e00865230654ec82c16600629805a106aa01aae06a1791ba064e41a3d060ccb5bf07b17a007643604da0fac4a1ab818b477473a57436717a12675db94a0401d50d81068c8ec8b8019b6060d8b5ae00b954704db402e5414100b95230402d509811a200b9101058dc18a9209069b50e0842811766bc015dc1a3306016f1b00da86280436a186011682891ded4aa8182d06cd8196106d9019f30da854804cf0efd5a01a2417c5a4b943109041845b59fd8c4ce818a3173638521a041b65b95210904f8c1a650086211045b9ad0056f1b0162068afee50ca414fc133943b92b0650ed0ac1069cd5069ec3fb66201ed9432904036e518106bfc19b36f147416106684021950c1865cb4b0568c5b436a146010da852804c0629c6d819e72819fb067e48061a4662975da83a05976a0e810e9064537066d43ac48decd8943590860113bd6ec84a044a80518320a05bc41a2f005b6486c82c17256ab068b4053c144d019747b22fb1754767ec7e4066e81964205904e045fe0e275da84a04053a0c4c84b41a32068b9fa81a24 (cond (Nat.blt j 20) 0x401d509810699c1d484201063e214b2c6c1468017f8196a06c06e6220700733aa00ca853058b58e5aec18210b607b4b00698c1aeb727b95421904f8a54b2c2c10dc9548055f805f9065941a019c1a41ac1b9f0a42320701c032a154162866e6346b60751ff1f806f9c1a3006b981a7a06aa294b2c2c172300a952304ef0299e06bc036a55201b9543290405f3064fc1a165d81eb647e42815062ac1a2b061a4506bad1b5cb418a30638d0cd8ffee508641696e9976a52810ed65380405ef064ed24d40664418a53e60ab06cb41b23065e479c1931069c5c8cf09585b9d8d4fc005ee063787982a81930069c1c88e0654018a4103b590e010ac0d64318056d094dab9da879405eb6c18078c29c192d069b5bfcb6ab0623418a10a64491c56ad1ab06aec1a3d518420a05db6a5281fb942090500019bf70781db6a12811bd065b81e568805e55419bd69c061ecb3ad3e6008642305a986f46edd881dc18fe3030178d806c841af7065b496216291bc3ab3e4761063f4a64da92a04a008c819275ff0da84280405bf064ad1501b01ec0372a04100da86204037219811b40eda868041ab5069e418fd7fb068f41aa3068dc4f9ab5dedcbddcfee484241edafb9b05685976a4a810ed654804008b060b80101a390097b60087bb0077e20067f3005061b001018ab00306aa80081aac016b07b41aad075 0x41a30662068d019f4070ad28dda818e05e64a90c9d92a818f64ab4acfb95219041859bc8018f82cc2b81b3206ce018f8068b99801a32070a418be5e452d24afc18ae4b0070c4400652130529d2a418f34a8014c19802b42b18f072bd4b606cc01b365ec527062b8663e068c11fc312b2724b44ae5a3070bd2c21972cac1063d54a800ad0af52e63e0ab06206cd054b45ea525062b0463c067b81b2e4ed7645be5e82bb062a8b949a129018b0063c01a724a5063c929928c8f5ca8dc95a05d2a14a81001be30689d6cc18f1018e82ac29d8d81b2a06cb81b3064d5225250ea865805dc418e1063bc192f481ba55aa5bb5204aa062fc85f15e15b95e712a0ed865805285dc94a061b7252810a75428052969fb616814a85770fea738049951c80068a028d8c82881fd8b81b26153e818ba06df96d13e418b80dc87480418ff4a206e9579c19b706c9d3f018e77690096531041b206fee54ca416713700d8f51f419ff26146e018a81fc1ec1afe341b2206ef818ba062d01a36068d18b0182a067f819be4be06fd51b51e41be4760062a818fc5b0119670674007642604947b288fc18f72d19837194a01471674064801a6e00f07c07806bfc1bbb062c418b7068cd8a41b3f06bec19fb06fc818a7edaf98b0403b69d010fa5ab73b942cb1b0419b806ef818f61d1cd7b16a1575dc94a0597725281)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1068bddb72528101a943d43dc1943e844fd158ac01d90d0146c4a5066c0de05cd1d53e53851eddf0246b7fc5c3ad9b18a02e07004c4be806a20f74fa098a1bb830018ad063bd28806a06a40f20600f54f86e45324f54bd068a91dc371946016e57ed4a049ddc39999d88c2cd93724a81019f5d068ec1a390f10f24f5141ab506cec19e342706b84bb8fa9aedb85ba403e5914100f984504fa58fd8845d52ed3c17d196a10e81064a99f019f906cb819f56bc3f2003b439d9e4306ac41b377ab0094325054c9cb8ad19e81b2862c067cdec11a4fd44c81b2c5647b4003b19ec3959dc39d706abc1827066dc19b306f9d7f55893e04c558c34ef6bb166006421204b9d685ec9cb81b2a001ae10e86790e30e7543a83959d419b1639621cb0b040371888106aac19b306f8d7e53d04b50800359494100dc656055901be962b06cbc19419234f6ec8f96b043aa18a014ff921cb0b0419243402a19101066d4dca13718a81298a18d17e17c17f83b5d0e0100ed654043b610e0174dc62a043b550e0123052854dc92a069fb212814240fea75804fac0068f4366300643250419aa063e14f82a43d5ce1cf148d085a88fa419bd002d99942c42c99841b3b06cd4c4bb2e2081a79062dc18b506ec579d4b12d818b31302d2d52e598d6a01a352774a4019802d42c452cb8418b02eb06cd01b3a063e818f8 0x15ee52618901bc83d84f4d1601636ee654cb3b041bf80e1064943a16e019293b5061d41c310618c372486014f35f50ed54180418b9a7dc65a0553724e8100c9203043b69d201932cb0b0419e84fd5f8863dc2b0401340a46fa0aa17406d98009b8c4cc28c197d065e5fcd6c94b5be42a45cc1b6501b884c9b984dc4d02881ba006be81b11e49065e07065d89f41c326a66685ad119f99b99982be1b724a8107406184182d4f951d7719281001ab912f1321346e306df46065cc1c2f6650b3065c41c37679069a7b1fe5ac10ec7438056a1a841af5643cb2b040319514123f5ae5b716e079060ec18274f346472500389af84a04bdae81881af206de14c9e682d59816959598b0192a4264c800ca860045ce9972d2c15a40eda658041833129b72528163a1690ef76e86c943a053a4ca17dc01296b81221261246b4701aec6104d898d085b96801830064914b1463a57f06dc892dda9db01b644e82e45f632701acdadc48c4a14ad74d8e55f9b06bacf49894c7ff071c81b7152806084306c95da7fb5d8e411c59450b063600495ad5ac44844994a55458dd289906ba4d4188ca060a54995f1ff41c700648c0150848106cc969ddc01b6e0d76318051d9a8c3b5d4601102a50c601943cb2b044fc2a98c000fd1201392650b2c2c10e30dc9438058b400fa0680fd6c3bc0325094166362b) (cond (Nat.blt j 24) 0x4352f4bb5fd069c9c062065b01ca6071f9bc9ba04a5ad02f81ab85f95a3071065a87f4b993b52b59175062914d58dd70657bc06861595980cf801a2067841ac1c7d6b3001ac6843b05f0196c06bf1cb81ae0073981ba814193e06ec9ac01966074b01be67be065906a1ac81a55d95a4abc317306280e88187e57506eb92b8371906011a97b77e9554e52b92003a81ce47bc1a66314fa7fc7b473a06eb031d08601069ac3c8072c06717d1300e817a065881c33070c4fc03f17cc18b0065901981d2806f894a539dee819601a4123416a55c95f41a68068d0197e06e901af872a72406af04917302ed800c952506a3724a8131d7724e810ed0d7420804906ee03b5d2a0868174a621a0419b2069920872c2c1a6dc92a041ba265dc82a0403b6990112f01c845bc5b41c283e5062943c5ebc5e41871373061bc186d56606dfd1fc3b5d060117a74dc93a05ee5652947e853cb2b0406fd12116e1641680b961be45a41c240ed064c43d0f8418a17ab175070cd7901935477070f47a11e164a65e8068f47342a4610580186f5206220dc541804f7a64bee4c824152e62932701bd97f5f99952e4ac17735f472d52c06aa406f80fc13f4c58c5a45982d1bd178c8654db3b052801a3706ff839c192b0ee5be064bceec187b070ddabdaed9fc3b5d52010a90bf142940324c94175dc92a061b724e81 0x10040c4b024b9004743d0011b0ea00306c943bc00c6f0e9000c6f1bb4009be8040e1b744d125606e96b94f8196b53c1c6101be71f543f521cb0b041b2876a564565060f193714a811aa17772b00d2c6d04886dd00c3d56ad4ec18341a972a6e61ac65dc92a0400853b606f880187406b03fcb061ac186753056086cb54a06d5084241006b0507b086122069994b549418b45230033948c0101bea007073e8021ce189001c1d26008075067b801c1d00150c9410060720065433040101c119800dcc16a00081beb005e45f44d868dcc86843b81b5cb85f819681c19606b206ed02074b81be8)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> cases h 7 8 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 10 12 13 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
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
