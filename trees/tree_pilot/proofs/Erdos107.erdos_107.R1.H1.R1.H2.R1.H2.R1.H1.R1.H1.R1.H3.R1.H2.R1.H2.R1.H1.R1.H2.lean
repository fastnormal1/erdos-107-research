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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,true)],[(2765,true)],[(1930,true)],[(2492,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401220a8730804012b0765308040129076520804012707651080401350a321080401330832108040131073210804012f063210804012d053210804012b04321080400c03fb2d410048c49803b72c410039c03f72901003069003140090003883f00372e941003800372e80100500feb950401c3e403b6e5410050f700edb93040183c80372e5410040f000dcb9304000000df04032ea501003b003b2e001002bc03729d81002b403729d01002ac03729c8100390032e1d0100388032e1c81002a0036a1d0100298036a1c010029002ea1c01001fc037299810000001bc100ba9630400b500cb8640400b300cb8620403403a6194100d00e976504006900b876504006700b876304006500b876104006300a8761040061700261d94101f680261d8c100198037295810019003729481001f4032e14810018c02a1d501010009875504006a00a765404006800a76520406003729081001c4032e108101700a87440405402a1d08100000007c1009874504010021d91c100000003c100876450405801d9518101400765440404801d950810000002fc100dca3204000000cf0402a1cd0100a00765360402001d94d0100600765260401001d949010000000bc100765120403c018c848100d00532140402c014c848100900432120401c00c840810000002bc1000009f040000008f0400001fc1 0x45e032e99201009c832e19201008d437295201005c832e95201009b032e15201008c82a1d5201005a42a595201008e435d95201008dc31d95201008d429d95201008943f728e010088c3729ce010058032e9ce01008e832e1ce01008803ea1ce01007f836a1ce01007e437298e01004d832e98e01008c032e18e01007cc37294e01004b836e94e01004b832e94e01008a032e14e01007b82a1d4e01004942a594e01007d435d94e01007cc29d94e010078c37290e01003f836e90e01003f832e90e01007e032e10e01006f82a1d0e01003d42a590e01007941d950e01007c032e1ca01006d836a1ca01007b032e18a01007a832e14a01006c02a1d4a010039c2a594a01006dc31d94a01006d429d94a010069437290a01006f832e10a01006902a1d0a01002ec2a590a01006ac1d950a01006d832e186010069c35d946010069429d94601005e02a1d0601002bc2a590601005fc1d950601005c82a1cc601002a42a58c601005e41d94c601005b02a1c86010028c2a588601005cc1d9486010068432cc8601005fc2e4c8601005f42a0c8601005ec35cc8601005e429cc8601005dc218c8601005d41d8c8601005cc294c8601005c4214c8601005bc1d4c8601005b4194c8601005ac290c8601005a4210c86010059c1d0c860100594190c86010058c150c8601004982a1d0201004bc1d950201) (cond (Nat.blt j 3) 0x442270032a400ba9330402b237e0aeedcb93904037c0acedcb639040337332987643904033098754390400c9e802ea48c100aa0dd0293b72e4a4100dc828bb72d8a41009fc283b7258a41001fbb7218a4100db01f3b72d4a41009e41ebb7254a41001e3b7194a4100d981dbb72d0a41009cc1d3b7250a41001cbb7210a41001c3b7190a4100becbda61d90a4100bd261d50a4100ade61950a410099c1a3b724ca410019bb720ca41008ffb658ca4100bbcbaa61d8ca4100ba261d4ca4100aae6194ca4100b9261d0ca4100a9e6190ca4100322c00ba91304023a3265bb72e464100c914edcb6190402ba98753190402b8987431904027b986431904022b33b724864100897b658864100ad4ac261d886410031fa00ba9030402282f413b72e424100bc8000017c1edcb6090402ac2a798762090402a5987520904026898652090402a198742090402649865109040262986310904027b987210904023e98621090402a50fdca780402a60fda8780402a42a10dca8780402a21be0cba87804027d0fdca6804027b0fdca580402790dca7580402b20cb87580402780fa87580402760da87580402710dca6580402aa0cb865804027b0dc76580402790cb76580402770fa76580402750da76580402650fdca480402630dca7480401a00cba74804027a0cb87480402600fa874804023e0da8748040 0x1642b91b0401ab542b91b0403f987b961a04013984b921a04013774b921a04013583b921a04013373b921a04013163b921a04012f53b921a04012d43b921a040177543a91b04012754a921a04012553a921a040430875921b0403f3865921b04042c874921b0403ef864921b040428873921b0403eb863921b040470648321a04046e548321a04043c427651a04046a547321a040468546321a04016f3ff876b90b04016d1a8a85b90b04016b865b90b040169a64b90b040167864b90b040165a54b90b040163654b90b040161a53b90b04013f862b90b04013d852b90b04013b652b90b040139842b90b040137642b90b040135832b90b040133632b90b040131432b90b04012f16aa81b90b04012d841b90b04012b541b90b040129831b90b040127631b90b040125531b90b040123821b90b040121721b90b0400ff621b90b0400fd521b90b0400fb421b90b0400f7521a90b0400f5421a90b0403bc217650a0402fa3e60f6fedcb990403e40f4edcb76904037f0f2edc876904037d3e3edb876904037b376fe987690400cb8002ea54c100bb8ee83abb72e564100ee03a3b72d964100b9439bb725964100393b72196410032b600ba9430402e43b00e0edcb9490403ae0beedcb7490403ac0bcedcb6490400baedc86490403a80b8edcb5490402b50b6edc95490400b4edc6549040081ac0)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x15a5876b92b04027332ea85b92b040271a75b92b04026f875b92b04026da65b92b04026b865b92b040269324a84b92b040267874b92b040265a64b92b040263864b92b040261a54b92b04023f854b92b04023d754b92b04023b654b92b0402392f4a83b92b040237a73b92b040235873b92b040233a63b92b040231863b92b04022fa53b92b04022d853b92b04022b753b92b040229653b92b040227a43b92b040225843b92b040223743b92b040221643b92b0401ff543b92b0404bb87b962a0404b9a5b962a0404b785b962a0404b575b962a0404b3a4b962a0404b184b962a0404af54b962a0404ada3b962a0404ab83b962a0404a943b962a0401a32a4a8b952a0401a187b952a04017f86b952a04017d65b952a04017b84b952a040179a3b952a04017783b952a04017573b952a04017d274a8b942a04017ba7b942a04017987b942a04017785b942a040175a3b942a0401ad543a92b04042253a962a04042043a962a0404b4873962b0404b2874952b040475864952b0404ae873952b040471863952b0404aa873942b04046d863942b0404e2437652a0401e74a9876b91b0401e5864b91b0401e3a54b91b0401e1753b91b0401bf653b91b0401bd22aa82b91b0401bb872b91b0401b9862b91b0401b7852b91b0401b5752b91b0401b3652b91b0401b1a42b91b0401af842b91b0401ad 0x16fb65cb84a04043ea8cb64a04043ca8cb54a04036543ca86b94b040363a76b94b0403616ad876b94b04033f436a85b94b04033da75b94b04033b875b94b040339a65b94b040337865b94b04062f42ca8b964a04062da7b964a04062b87b964a040629a5b964a04062785b964a04062565b964a0402ff420a8b954a0402fda7b954a0402fb87b954a0402f986b954a0403f8a8b654a040666875964b0406ac3bcdcbe93b040329a76c93b040327665876c93b040325a75c93b040323a74c93b040321874c93b0402ffa54c93b04067f75cb83a04067da4cb83a04067b74cb83a0402fb3e0a86b93b0402f9633876b93b0402f73bca85b93b0402f5a75b93b0402f3875b93b0402f13b6a84b93b0402efa74b93b0402ed874b93b0402eba54b93b0402e9854b93b0402e7654b93b0405ad3aaa8b963a0405ab87b963a0405a9a5b963a0405a785b963a0405a554b963a04027fa7b953a04027d74b953a0402a537ca8b943a0402a3a7b943a0402a186b943a04027fa5b943a04027d65b943a04052c54a963a0405e0875963b0405be874963b0405e15bc876953b0405ba874953b0405bd5b8876943b0405b6875943b040579865943b040362ba8e92b040328dc5e92b0405f765cb82a0405f564cb82a0405f354cb82a040336a8cb52a040334a8cb42a040279334a86b92b040277a76b92b040275) (cond (Nat.blt j 7) 0x112c0e2075421807a5950a4101a80be4025951016234153142ca019f8bdc29d4c601592d815084201315420a04818701bcd9e8bcdddd4c0032e9c815af12c1600a743080429d0c6012c29cc4201738621a053c3a58842416b81560b3c8d965a04ca3c852a066150c6410d5ecca805f457e435210a07a59486410045f157b431520b07a594824100c6543109042a029d50e01029ed90e8100a743607a590ca410f703a50842413e90a5a7cb42a0401ed0096545043e02802a150e0156a543762b0400e100765400559c581995897fa54ca41fe95419045e03e96e406e07acdcbfe9b0407aa4badcbe97b0404b8dceb87a0403e1a8fed6a0407a44b4dcbe96b0404b2dc8e96b0407a3db8e96b0404e4ca8e96b0404acdc7e96b04077ddb7e96b040735d87e96b040733c87e96b040731b87e96b0404a2dceb86a040771a7cb86a04076f72b87cb86a04076cdcbf95b04076a47adcbe95b0404aeca8e95b040476dc7e95b040767db6e95b040472dceb85a0404a6a8cb65a0404a4a8c865a0407304a2a8c765a0403a14a2a86b95b0406a34a0a8b965a0406a1a7b965a04067f87b965a040732462dcbe94b040733db8e94b040476ba8e94b04043cdc6e94b04072ddb6e94b040728438dcbe64b0406e3876c94b040725a7cb84a040723a6cb84a04072176cb84a0406ffa5cb84a0406fd75cb84a040 0x5cce97190e81008a9cbc6c00258c94100964250550e58ac132d23f6ac6fa72e0696781b3169076070006b1fc18f5dcddbddac1d0842012f33e9762664067676007530204ae059ba594c24107521080403a595410b5e954329068f194a816a41af4f10a8653806a3f71a8101fa12b87f0aa90c0867b5bd63374021d0cc12fb007432504e882e01822a5cb74a04c34e0c6d44bc2edfccf492b4273e5973af0120a64cca806260a900965250429007b74bf4b37e3069065102f18921ed952811ba62167520aa0df10dd482810aa01db01896a41ed7a418cbb92f02b5bccb81afded1f801993b002dd8cc14f500b7623055d002dd80c156166e5b059513112d6603c69468469c2c5aa99c02a10c6010a84308050dd886810c02e15181018852e0032e14010fdc858051f04421760b041d4295086012f801ca90dc84281a3c872a061cad86c1001fc01d90c0129985b9c9f14dd90a8165a537421a04c5d082810a5310804073557c00cba52057c4032e8c8107c6ba5950241076a5b643a05afba594ca4100765300589858553e1ed90a81a3b642a05a99be085d5028101cad5a1a5a800cba4204ab11e81adac5dc91b802e194c100b864305df002dd90c14b100b862305d857a55c43f721e01008743105ce190a81738652a050066e96421907a59082410764308041d90c601758643a0450065433046))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1da8e94b043fb5ce0106406a0feba7805dc84ad62350da86580436a18a01261666d7eb86a0435d88601014f9cb45b87d0036e1c810fed878047c002508541f94210905eed4c802d0c94173063c6e6120060f19e99b85a29f2d0e810da721805ea1cf2d0a81397b001d50d817ac26da5cb43a041bda061f19940190c9410feda580769fa5ac1daeb87a0429d90e01eb8f94b06ddba52c17eedcfeb7a043fb1ce0166ac76e94b0407f31221bd52163e6b67a414672a6a81b965421090429d50a0123f343bce4b3165521640b050611019885ed6f5bb00152b08906c1085942c17320a864280655084241235006d13e1ab43a65948424100542110402550481009654706590842410e3b86e94b0761ba52c1137a7d865a04371d4e0125d72d0a81000250c9413e82a87650149d8a02a508601005421004025909c10a75218043b451e10bd00a75340401d4c9810806216790a86218046f42e42cc2fc2d807b40e36bf66f66916069b1fa0f70e573b3ba3b4e9521090439dcc0bc43c02a1952010ee2e20e40e501ec418d7e01f8b946f5c6b82f31f91ed52700e9645043d032d90e0140c0e3007621205c9ce883d084a00941d56b900b857a97d0032594011740fdc65805a8959d4dd88681a7c643a0457300742fd0736fc01fe06d01d9086012ed0a86438048b17b42b42b06e19f57cc1e10077562 0x4b98bd83d829d90a01064a50066c179c2dc036e9481064d8b1fe2a2b87e94b044a3697a52c13e40b907122edae965a042ec186217d14182d97a52c157a13d309218540a0436a086010080cb6528049b03a002a1518120900ae818fe0f14a237c0609def4183b217640a045d55bde90388afc9d76a3a5ac11a117b01fb1cb85ad59402e026c5687ef0be0e00bf2f400cfcadded0036a15012be444c405bd5e75b5271062e839c3a1df8192b060e01d4380015084c10075212042a5506010a400985470403a551411e906eda8e95b05af9f814ea10a810a85428042a1486011ee76d85cb42a06972d0a810da5218052078009421307fa484241152da8eb6b076bad9681120653b42b0406b206098186c0feca780453f0b85e94b0437214e01dcfeb8a040767063d018215a27ad7650feb8580614e58ac10ab00e9625054e190a81cae964a0429c0761063b9fee14e50ac143f73e03adbe52c1070daeb85a04a9a16d90a810a1015e95c88b98f2d0a813717747306b6687b76bae1a8167d0fed758043718c6010da621805d7718e81a6cb42a05fb9c998ad8ea1068163a821a0437194e0127e31580d801c1edd8e150a8198521090499836a14a01015b1ae418e8984210905dd0192c008432505589bdd0f85e91347f8186b061a5bcd50feda7805aa0e95cea10a8100dc73205db2d0a812742681fe) (cond (Nat.blt j 11) 0x436a14e013312bf0715e9018e01e4c0f00f40771375e407c068133018dc99c19f863300a432504c0eb0629c98cce85c49e0d984d81865076066c83b03b43e5da58b83fa9d6d0ec1062c0ba49064c9dd1db2d0e81062a42f018a300d763405ce83e83adda019a1004210304183b5f876f0b96ea1250cb65380418f20680fec6380773fada81c65e94b042fc0063d437ba067b81b419a90e30e400dba7204192d1380ef018ac1ac19a70e1060d15663067b03881965064d8c84cc4cf44c44ac3e4183a208ec4e13a44dcef4186e0609018780695fd5b783cb72a044a432190e01109ac1a09b43e297720e8130187f1ba7e932487cb65a047996dc0160fe96409048fc006432a12a2fa064f84fc22938818677fd0620635b01230188c18cca44a44f899432d90a012be2f80c76428049acad4ccc4841830067889064ec1897e43a43c02e4196900dca70043b43a41877061c46c90f9f84bf08aa9f6d9681a7c865a056b89886f43721ce01061821f2d0a8101b3211362f1121341926064d43ac2061d8dc4dbdcd1cb9a22a0fa0e55a7640066eda32c0fa005432504a0da543804193e5f02ac3f02fe1330fe064c992ee0648c19740ae0608402e1d04162f1a953cb42a05edc32dd4e010dc530804bc0a9802e9d5c15a55a17ac1b2062060d818c02e1c9410f45e20a8652804a400062e103220f07ff 0x143d0f652f061b1de01a44fd4c4197e13a0640b5067c44ac187e63b16e182b97704a4ddccb4d9cdb46c190e50ac11325c2b036150a012b51affeb64090588b63ad9681019c19e82a550a010b8081a3017c4350639159418260657a44370f0061b018c49c2e42ecde45d46a98019b8188196b7ad126064123062f5e8c19bc742b819ea124061dd8d01a2f12566613627e1350bf1313227a17756caa018e37038141819a006095eac3d558058403a5494112bb8e954a04c905b18ea10a8128187a0608018e600eba6505c88285a01d06599ea01a2a6611312792fd5818be7c2a419e50ff12012c77c0aa4ab0c633b47912875a863a051002a1b06591e981a2863f12f2772fb5018bc7429c19e30fd0fe12a76e2a177c066d56061c18b468bfa58ca41061ccda109059080aafe96509043e1f90bcc186213e36f0b101991dc429402ea19c1641a240a3066fc3e43e8499dd89cd70fb778066c4a9440ff0a275a843a0429802a1950117a1600f413a167060f82b4dac06382702f4438581a210a0066f03d83dc48ddccf061a58981e436a1060162f218640a04db0d80cb17a04f859190ee0ac175a643a04186b062dc2ec43342e20745ec00f064e1de819fc63312326b2ef2018b0433441ec19b70f10f20fe76e637183c018ac26836b33f1c4ec5845d818b6061a89f4547d101d036a18e0132c0b9)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x17ee066a8bfd13710086523042ac36a1920100da86204688036a1901065c819285b3008632304037219817e416bfe9520905ad1533a33c63cb52a05932d4a810f5a6cb52a0459837190e016aad7eca6a05ee9e8402e0c9410fed74804b74db83a0407be065e8182654eb4215086014ec062a4193f426064b53f92d1d2194e81064d949cc0ec2818fa00b6523059a9cb0015080413a10a8420804e0084321050e1486814e807431080436a0c601318520a0405346a0f952109051fcc8c03364a820020840c10084210040214848166900a84150469836a10e01438652a0406a1069881dded81d44e541ae53b4691221842e3083802e84d4de4c9c2e58c4028300e9644046952069806b119418f4575060d83801d5ed119c481f17e0af0ec62b17a0031770be067e84d018a70a86b6074061d5e841c85a1153a25e94ae1ecc1a3f1ab4660ff061effa595241061f8cac3a83a45e0e9c1e4067c06b0bc067e04c818a50a66b4072061cddfc1c0598f5381de8cad86fe94109041a3c1a8461063c15c418320bc133661062d818aa7fa1b4009541307d50842413a76c2e3a5bd52c15018a5176019dca068e06910f418ec56d060b82e02dc19f312d06280285abc1b4186e77a06b16153300cba7005df4ac04b81958f0206295fd46bc5d8e9180b51b14818a3174019d48068d86890ec18ea56b06b7aa 0x137b3bf0717cdccc2040b906a950c41c81abd27d1781a3dae964a049c189990e54ac127c01cd81ab24a8066bc2d8036a1141282a10860117e26c36c5e64f80648c19b7843952b0407323e0148d0dd0ee01a8ef0df129019ab6b8069a8db8187337e06ab01923061fc187b62a066c431c5c45f03c89a8021940c15bd72f065d00229371ce817c072e067d943683703b40660ae42607b5660648d28019a7578069e94b8021d48c106994da4186e379065d01a81f1b943b4ed5e9c5b0dc43fb692011e400dba42041a2c1018fc1c90cb731806936dce8134e00196f065076066ad5f15d1fa7cb54a04cd04acc89ce14868132c32200196c0659818f6061d018720dc8748050dd4868136313597a4ac117466666287cb53a04193e0293594e81a7d653a04290c4201065b8c5d4828153a064e4006794cf4e841ecfcc1a14cc18f03a536546d065d01a33337060a818220fdc738043f71d20100cba6204032dcc8100cb742046064f53f1ab8c00a865604197e064b0186474c520a058c2a3f71681a8fe96a053805900066edcd8ba9b9c02d4c941101961a7cb53a051f4dac0254c9c122601b8d694895cf2d4a81368010f4196432d3715354eb21a37365d94cbc196e2b153f87cb54a0407f67f46e9069068d4f84021d50c1069b08b10e8021d4cc1069dc193c065814c418ac4e700dba81040372a041) (cond (Nat.blt j 15) 0x100b8737041a2c067c0295eac289cd47b0c8007ac7a206dac1ae43e8063b4fe10a0306cac1b26065f418fd063e41921063d5cc01a1485d82c1066a90f4ab419b0066b9a8cfd41a2a07c0a01ea27b1bb2757337a901ef9ea9e804a81a1e91f0601e607742684cb52a041ac32d50e0106d9cfa8addf062ac18001d4c9410600075425041b3606bd01b2a067ec8e4ba819a323a64a852a043a9743a852a04196da4cb52a043690860100da54404036991014019c1e81aa10629c8e06ff6ba55281daec84a046d0025509c1f954329049f8025484c11b61abc86e95b0423b41ec1802225bb5a90dc863804af57a87cb6bad9281eb6f95b040eb8f95b06e1ba56c1063a0182f2af0bab64e92b0459000c182b0f13ddac61c6b5e20187424a06afc890196e767874b52b0544cee8eb81973349c8076f341b2e76900a53250402a14d81066e83b40150848100a54250469d8008742704186d007521304021d490106ad87ec0214c9c106591cf41e019ea0679938dd2a14e811418af06aea9f2d4a81688bc8d48d8196ab8e965a0499803a54b53e9066f16b419a407b06937d59ce41d12381ab71019e60678949e932d4e81fe9531904ef40760068a0f0e04380ad4dcd802d509410653793a13e5577064d0fa4ea5fe4371d0e01187d84cc1a3f0cee9d32d4a815c4002f09d3fa550e4162746b0a74218040 0x1064e818a90668819a0065f91cd19c1afe0659819240dc754804ad02dd0d8906600853210418b3062bd8d41a3c74a653a0614e486c1985310907b6994a415fd2690763108041b23066aca9d799f98a997889d7eba6a04713f0018397f4065e51a818fb42e06bd4ab01975068bc1969062068ec2c81a6f53c2c99803a4c94152d068f002e0c9c17e21cd76c62cb83e92b049e8ac83699520113a5f674da83a041962da8e92b0592a08681026150424140a7a9101a3800182f73e854921b04420e7a7341a36da8e93b0407f1060b059c1a6e069a958c18fc060d4edd6ad4ac1a6c060cc1a66549068b85ec8403064f01924061cc1a22065b10f418ee4212392dcecc07641080407e55c1a6c06d853068b028d7b4506b9818ec27d3ff0ab009654304026150412fc0da85480488407eb06098f068a17a41a60069914f5495694a068f003a54d410a95218045cc1a66063d0182d5214ff0a754180453f8230fe9320905cbd054c82810a7410804006484e80ff870c86548057edcec0006532104fbc1aa53f10feb8780418fd062f4df0ac8febae18ca41a4c863a04007113306dc81a1eb41a47bc28082eb0d99419a2081b2f5770a1068d807b21cba81b710095325055cc1a266a3065a01bc1ae700e98540498c991ea818c19019fd66600e96540594e54ac12b006b98fa818ef3fa065fc18fb6a663a)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4b80de2dd7a4ac13620029d886013a10658ae1ba4ac1531620b04aed195efc0061a04982d8ad41b9a892a96a848d306d9dab99892c0a9c1b419e32ab07a50ae06c8183ca5cb62a05d72d8a81d7eca5a0435d48601012940150c5c100754120431d506010a30753108052fc50dc74180419a75aa24182827d1b30018a21bd06b901ae05b9065c818ab42d6d9d42ac1aa406b8818a906eac185994e859b41abe5b55a106af11fc1ab806ad15381b3a0da7548041869f2d968175cb63a0568819a3065851d0406ab5ef16a082f90a8641805058c82817f607c06a941c400f567949fddd2a18e81060a98c09d41d47e1521886810d75418041d50420175da83a05060c828166b001f81a77638472eda753904bfcc80029d508107100eb8650419a40747afa5cb63a0519818e0b63e92b0429d8c60127c76c00182906bc41aa006a907077069c01aac06ab818755a5064f81b7706ac01877358c41b61465065a91d4036e1c012ed56c06a9d1a83f4bdcb801b7c1fda4cb63a056855ec1a81b9ea51859a402d8c9417e6a5d863a05fe41a81adddc8277d86e92b0400608c1aeb06a981c41a6a06aa0186f57f064e01b7106aa818711d8ac5c43851941a3e00865420432d9520133a06000b6525059a802d94d415f956d23e7f3069c8addd21886817be1f306357806401ff45f4fb42ec1ac9a81a64 0x1536421a052b8196f6a106cc297610e81a5c843a049153c69ffa528147ce943209053e41939a5c863a0456f6284001bfb233fe9432905598ee8dfc2b818746f4516320a0477ff758421a04c8840018e322f3f35a506790ef8193156f00a8741045d45ec19abd84e92b041931516420a051c829d442014e57f92fd00d00b642504019084810018a733f06ea0dd81befa5cb64a069f2d928143016c064bdac419ba001b6c06290cf01ba53732b734193e0f206bad3988901a2147437006fc80150c8416e71418770a40a30694ad3b59854329065950ca41875b62b05b067ecea84f52f80064e41ae64e10cb62180402d94841063dc30632a06b5060d53841a723b66f16771b41772a100a7434051dd1e52891e00067e0029d510125290eb11d4197367e4a0543621b041a264753b24766730018bd061e01b600e606afc1bb04b4066e53912e87e01aff06bf41afb06bdc18e45f45bc0087435058dc19ac0700096327041be406390ced1982c13c81e99f87901d1ab9a0e0064b1ae0316b36532e06faa93618e812a806dd81bc4d0389ae5b0704b9111a8186943b7b90618d2bcb9d1c41c91c801320e22e107a6ae06aec2f9ad819a9064a99f01bac4b00638832dd52014b5442e92b4c066f819bc2a165adc029d4d813a40da7538051981b783613622b0181865f96210904025884c12bae3e5ac1) (cond (Nat.blt j 19) 0x402a14c810c7b14e1086813ba06cfc1b5ba00068f09f5c9c5072d4371d460109da832bb12f06ddcdb819b412406cf405e15e54e84eb0790669dcfc1af0069d0186301c91da032b9063a81b751019b206cec0723061a419f836b12c15d9c02e109412b7063a01b7353a821a0419af00653140402755bb4394e20c31d442015be4e407206681ce01ae9069b4183c01d6a0868175a621a0418e1da6e92b05b881bfd237009bc1c6106c901a343e1068a8183f1cf8019773610a6421806e13a4ac15b1001bb6068a41a33067f419f34b24ad3e856273806d8c1b210c45b4065c1ce96001bb3063ac1d01c23527068b14dc9ac780ee8e8c7841c3306fb1cdc5070941bff068a0f9d5843901b6206c80ec002950d81060e9961086815b173749374196d33b0fdc8680548800639c1baf37f2bc3b607013506cb94a499d4b5bbc191784185ce5e062ecc065bdbdc18a300b642304ee10acaf819666e252a281aa7067f419fb0dc8758050987d1495bc45071c81b2247947a0a8310806976e0e81a5d643a04182014cd00065a52ba1f2d0e816fe060981b31332a7d643a07593a4ac101089add6e419674ab069a8fc12c92e92e52d00063c01ba4062f01948f13f84a81b236e465600b864705ca4dccac16d4ea81c2306fcd3dc19fc5273ea064f4ffc219086015b05ae57a067bc2cc1aef06a8419fd37f 0x42c42c82d5e9c0065e01e83b48886c8ec5698b911cc1c7806bec1ab906a856f01e55f8c0c8421804021908c107a00c8646052941bf40cb65180430600af518420a05c95be44701ba000193e07606dc41bf122b5f23fa5f8d76e94b04c9436a1460124f99f06df419f465cb43a041bb6063f44a9460c8281774001a66071ec1a64064e41bc1c73069d83881aae067d4ae56c41b95cc1ad6bc1c38069e01a6c381b34068f81c6d00ba863041cb41f6762209d05dcdecad89e0037219010b63607a50da6438041b2b5fc5fe622067891e835d90e0152206bb837194601524762843921b041a3275da84a04e91e3bc6fe13e001c73067071ac1a6e0ba06a9819ed2b15a906656b0635a7069901aba070c05fc1b78068b0606cb01a3606ba07bd206ea01aee06ba87067a41ce106dc8b152f14857e6e97a52c162a063a993ee52706483fae10a4113a3b80629c36994e013a073416106b8cef80071bc18c1c67069a82d81aa2067a4ab569418959df5a306ad87ac0261954106c9c1a31070ac1a3f34029d4c41072ec5e41b72068981ae237800654210419b6066c81aff4f70a953006a944d402e149410628418f937b13cb85e92b04ee0ec41abd13972e00193b2a743600e94250460753780a9431804187d13052b4fc06be819b1001938433638421a047c00215084112d3be4f9fe942090402a0)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x6d53a4ac1075c8fad0ebe594ca4116b1674eadcfeb5a0419a70dc543805532d8a8100cc17c89b84e4398fbc1b47f81bf77b85233fd2019df4f47e04f5060884193a41a6a061d04c01b273e642016a066913984e01964324168001cfd5f14e113f00a753205ec91fc1b67129539068e16e04b44b81b2926b0002a1d40106b841abf7b8128273009a42a14c6011330e03e906732a1f806fc5ec93f4fdc2a194601060613b5ee53b9fec1a630076436041bfd7ea7b20738179032dd0e010748d7a4b53c2fb169005431305bf11c8cfc02950d016bd75cb64a041ab70fff9643290590e486c10fe06acc369d0e012685bb4723f3134b74e92b041c614750fec7580498b1d3a4ac1001ceb4e2141b6c9843109055dd8f81aaf75a864a04cd01d50c60106fd43e5f801af501f9c02150d814fb008543106590c4241431620b05ab6e3a5928167e064a1590fe552a18a8137c0019a677c4a1067d0021d9041067e599d8c402e191410b806a95ef8192a18447746106ad69db252c176a843a041aa106f8ccb5ec04c072007774f00bce943109056994841a7d5320b6067c0073372112d10500197e069dcea4ca11e419ec23706900a8646050954e5ddd2b42c58fd8a41a7e0ba102fc5069c168c1a42e1cc5bfc4ac2a18c601316420a040067a02ec1996801a77069b54b29d7252c15a953a067edcb41bbc 0x1533061990e4036e90012ee01106d959a9fd81be92b663a378071fd8b031d68c2950c601060ad5f19ec19eb066067001b6306f9c1c7d0074323041833070c9fcc1d7406da818fd066a55e8c5d882810543108040067c8b06d8c1be3061881d2a62e06ccd8fa976dd2814e043056906c881b3e663075c801d90c81370075a0af58c94990ea18a810678c1bb8a4cb62a06132d8a8126cdaeb84a04ad76badd281060e41a7adfe5ac10dc84380518c006bcca988d90d41c2f62a36817106a88295fc10073bcc901b213b022742b4a70739437219601074d4598fc1f85ae58bcaa84b8b5b70dfc5ad43a818390668d6d41c621a91ed318420a04182033b0019e506bf9bf41cec07388d94d8c2d018330086432051b81d3a6ac6ae0620feca58043a3b23e5ac1758621a075fb21281066d035d0860174cb62a04006ba0506bd81d2b16627b1fc13c00da85204be003721581288a41c220787e347a7b54285fd0ba06994b7e5062066bcce50e1886810089c1c200767e10ef1622774265fb3393f852c4f2441c01a13f5fa53f8182b0cd0749cf069f4b7c5fd6a41ae05f3297b5fb41b781e142b1ec081cff3e2204d1eb41b72066a438c05fa22606ffc1d5f803b8fdd3c4584ce14ac9d9095006f0674fc7e84fd060a802d9514100cb65404722f28c069e88716985f01abd5f0074917a9fa81b751be428) (cond (Nat.blt j 23) 0x16a408cad1d52ed5b12981a2a1f001e941caa076a5122f061cc19f5417320a0419b40a541080402a02f047f06b0708c1ba306dfc1c79076c41ba7060e9b5c1cb17a20729c1874066d81dac06ded9d01bad10356b0eb7b4067f87e089d5901ca9060d8187806fcc2a54c5d82c1001b3b068c0bb89f91f41bab0c1aaa201a41b7d060b81ba1672251bd9d0c94a07690d2ef0689019fe4029c1bad061d9e981cab001b3a068bcbb49f51f01baa00b8523041aa806790606706ffc1b7f06dec1c75076b41ba3060d974c1b7d6700c746d33d159c8c8d398186c00b873304ca819ad06ea818317a34273291ef064bc0068b0ba89e91e41ba7062981941bfd06df41b79071cc1dab06e841834551072addf01ca167e076981b75075919a01b6d66e5655627ae068806f47c8798922753e47c1888489818305e1076801b7306fb4192c3214a6daeb75a04188006cd41a2a069bc1db71672e80a85418041ca8072a81881b76779071f81827068bc1b7806de89dd1d81c7066b00ca8630519ccdd9a19b0bf437215201075ee936e0e81a4d873a06172d8a811fe065899c819f847600fed84043fb61201547621a048bcc807dc3fa1ce0106df613594e81875e93b061fad96811bf063fc0067f1fe81d3463806cf59a0186c218c550e18ac100db74404183806ddc1b75070ddff9ab019b02ff2f817a2fe 0x1063a17b41cb5065a81a70073c50ba93258e816ab06ee0051780186e5ad5f5072cc18fc5a8072dd9dffa594a416a906ed978c1aeda7c653a0693194e81072f8dc418ab372072a8006ee5ef01ce1076a01a6e061a81c3d0728cfb17dd006288c197c41b01d8969fe0010c4081e96320907a58c42415801d8c481062981ca5001a670087545041db206ecc19ea071c401d509c12bb4b2076841a673e55f0061ec57b5072e81863069ac1bbe2598d6f96b418bd062fcaf832d506017ec4b40708c1bbf679067801cbb4e10738c18ea7deb8ce41bab159f81a6c001a63141de206ee01bb07b3072e018a5075fc1a650618419e7069a41c6e06ef0700a8634055e01caf6605bb5aa062e018e8062e9fa81ca5072e41a60067a90891c96f5bd01c6106efcae018be4af4b200cb7540418bb2ba070819d92f81ce071eaccd81ba8dae985a059e81a68001bac060f41dbe06ed01c76073a030659c18ed060e419f310d7c1bbc007540205bc17dd6b95dd5d8186607294067f2ab072901d81dbc076dc1c7406eb81baa06ec81ba6060edeb41865072c8187f0660c5065941837067c55d905d882817be28889c56e06ee41860001d23068edee552a18e8146d479529001a392a72f74a6072070a81baa06e981ca0076e01bae06184189e072e1aac1a3f071c19ec1bb020021d50017b800db852043fb61601))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x106fbdca01b3e070dc0075ec182d06f981b6b074c018717f506ddc506d9c1b6346c6eb06fe01bb86776aa7f35ad063ccbf81ae306ca4ffcad19b0bddd85ac019da9a93214e81068538631a04042e639074c48b040800065323041d21078f80075d4542b636074b88a5a06f4666e506fc81bb266c5a7063dc18ed11ae4d49794021d08c14801d508c1676078b40075c81d2b06fbd9a418f406ebd7541ced06bf9eb8451a8c0074a81ad6501cec52506bf41e2319ad44375085d514f95db841bee001d29541e220cdd01a856b47ac06eec1df44c1ceb52406bf0fe9a842c29f25928122406eb01c206bf060bd3dd032b073b17071a1ccc8f43f0042406862f20dc4182800a843004a001de406ba10881998b4636f00a96300402618cc100864300402990c011407ab77f4b9009643705ca802550cc166c071c00071a41cfd78fe818a4064b17f4409dc16d16f9ad0300fe5891d06eb8506c8c1ba0077f5acd6f7fa590a4100fdd8881cfa1f56c6101cbc4f5071a9df41bac077941b2d0c1b7e6b14e9fe9620904bf04881cbd238209f81bf5724070d47f9e81aa80074fcfd58801baa06bfc1c22073e0409966e5ac6661fd72567f001df060fd01e2f1ed6725bc5bd060d1dd81cf7361843962b0418f3071880581dec0718c1be106efc1bbb7e20739d01c1bef061d9c91fa01aa2073b58b436705ba 0x58859fa972592815e206fec18f806791bd1f981b7c6b61a26bb5f4063818ad8e418f622e01009bfc1bf67ad060ac1933075b00078982a036e25621183d1fc1bd4d819418a0066075adbc8212b1b20ef0798000f116a7fb06fe018e1061a43c01d20001af608d4625f15f3066a1fa81c7d001da906b84c0a5461074e0615bec1ae947c061a4187d4f4075a16c040c1bc19a9dae984a041cad33f064f80074e828c40dbe51e8187d06fd10fded588c1a1f941cb0061941cfc062f4a061edaf41a99903b03b4043e09be02881d390d1e4187c06fcded188819df80eadf901caf062f01cad661064f998daf000769c2074d01d38202850f41bee06f919d1e9418237fd7e5066ec1d646eb064ad7dc1de25eb6a31f206cd418ff22a001d37079e470a043c074c418a2060b1fe81bf1100190c8410964218057d48a4899bd01beb06f85e89fd9fe81928073bc5b88a88ac8c0006bf81d2e060a41bee07d00963220440096320054d42437074f81d3c06c95ff41b2306fa17edbc41814a4bec1cf006884a80a94006bec1e90d998419418c906df01b70060c818760e0074ec1beb00e9635041b2306c857e45074c81d3010306ef1bbde2f9fe96539041ced070cc9f41a360a2001d287ef7f3070e0bd81a35002074b41b6c074c418727f606946d6ec06fe41bb96787f47f22f52f72f82b506ca8bfc18f4) (cond (Nat.blt j 27) 0x41e61065c81cbf065d01ce50739c1e70965421904183562f2fb0698d5955d1dd4f368f594a81067db597a52c110006406206774194566d7600bb6e30642108041d22fe94219041a24072f4182606189b88025508c1073c01d3e7e14b301f079c0181e701df606cb818c1853a42bc1ce500fe965041b3507483f990ca417ea3bfa588641067c419b3067d419af501ce80cb4308041cb700dba320429084201060c019a006888182e0feda380429484201074c41cf706a9019fe437610a07fa59464167efe9610905ec5cd41a3b074801c7e542871b0614a586c10da54280438404944c1cf20862108041d884201436210a0418f607ac818fa064901c69070c52f18d41bb6079a81834546210a051bc1d50c2010a8540805be802c19e0065d81ce300306f8401c1baa00a06d942a484201008076a001c1da9006076a80141dab004076b000c1dad00207ac000b05cc0602d5a88075b41cbb066c067264a707753e068984072941a380c1cbf7ee282a1042011772ad06e841c20063a5fc42c01d22001afe078b02b8956811c914f020728c1a3629e4a506b072851a97e58941cc1bc7a98b88c5f81ef01bff1a0001afd505075a819ad072f82b4372346d072b09752901d28201b3f4695f81297258e816230711e82301a267d001afb076c520c1d68066ac1cbc181b3d1c2ad19d7d81b6906fe01bee 0x41a37003c01a76003c5cea18a81003c54ea18a81003c07bc00ec73a852a0400ea73a652a0400e86710039dce990a81003941aa50039d1f800e306a9c00e51b800385de800e077800389f9000e106a9800e2538210a0400e0438210a0400be736002f54d884281002ec2ac00ba7a8002cc1c34002d41c39002d1cf400b3070e400b3070e800b21fd002c5eb000b0070e400af2fc001b7b633001b7a63f001b79073001b78635002ad1ec00aa4ea002a9c002a41e000a806e0029c2148420100295afc00a408421080400a27400a1762001e35764001c77528001e33721001e80194c941001ecd00a7624058d47940369d1016f10da430804007207507706d881c1e91fa01e7c065801981a6a066801e7a77e0728deb9c63107bb01eaa30af5e9959a1f2d928153b074c81cbe066c5dd82950c2017746ed85db74a041a6512a1deb4006e07106cf81cc1b01e69065e81ce735e807066c0ae81ee60738ccf81cbb06589ab7fa548641069adefc1a35074b86f4196987db64a058b0029d09015429c84201a3d872a041a3f001a018c1b41b38066079c81936701a600798c1974073841976060b87079c1dd1ba58a81d291b206591a9030759ddb81a6e7b443246f1b853c62877c4a8f218a8107b84006606106806b06cd81dfe064060b057786726e70749c19626a2069a9ba01cf7064e9a9418327e8)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41fe312807dc41875075e818a51d0c83801d6e0b70779829c187b6293ff0a75308042c41d2606d801a5106289d8818622b5643b41b6c1290a97600049818790bf07f841945077902f41f382c19370a73bb072c41da40b80e207dbc1873075e018a34300be075b01fa5075060e02f14c41db2d8e965a041830442c81b60004901f6d061c41d7606284342e0bc077882841877078a90d42c43e41b63d86e95b0429001220fc0700c19390789029820f227d06b8c3d8007db03a41a41de5064e01e230a5441a3a068c02fc1b3a0680778d9c41d14f9dac1def061948064e99a01dad63b0a1003e81b81f3c066076e848018730b307e0f427b062dcfdc3c02076b8183b0638c2d80068b81f3b065076e418723ac07da82f41b38066077859bc1d03ac1b36072077a4eac18a207da0186c075c4288192c061918e41df185cb64a05ad01a76bb21681067224061f9a9c995b6a8076d4013f729004fdd98013e060f4013a73da82a040136a3d862a040134a3d852a04012ea76c92b04012ca65c92b04012a754c92b04012812ea73c92b04012e126753c92b04012d124a43c92b04012b122843c92b040120129743c92b0401227a2004868f2d8a81003fc2ec00fea3c762a0400fca3c752a0400fc068a000fb068a400fb068a800fa068ac00fa068b800f9068bc00f8068c000f8068cc00f7068d800f6 0x1764013701da30ec0c1df713d062c02a50d0ff9cfd70e7241dfb0bc06da9dd40190840113e0070a4291681db90ed0f7076843a81df90ba13b06f77f07daddd836ab0ac06dd0fd021ee7b1078ec1a7c12013d06df9ca02d400ef0e62f117200814196a139062b1ca41a64062c840a72e708ad018f00019375e74a86ac0b86723e41700d75438042f90901b6c0f17c0541df41420659dc9819390b807f136062a47a5e8d7941b7b069c43e4010b501df30b4135062a01dbb0768da0ea0086541043941cf1077b9e84193d07bd01e2a0fa06de44d82bf69ba52c107dc4cddbd41962064c01b760ad720063f18b11c02e03b41b686c0211076c03903b81d7807ec41df00af132062941fe9078e01de44630a1061901dbe141e74076e170e7077b0182f0bf12706dc41b6d062fc1ff90aa0a80f0da6e95b05ab018e0008621104cb01b65a6cb54a0575a80e9004b818a143f07a09ec8d076b0380407791cbcafc1e3407d077b02ac30699c1de807bc14e568818bb00c075cc1fac076ac2fc3a41e33060fc1db907712d062810f83077ac18ea67d0ae62606db01a3e0ed001f5ec01b65069943a81ff300a076a42f44ac187e0e40e207cf50081fe20778590e906d915201828060d81e4ee000e107cf0f241d70077a0193b0ab1430762a5069cc1b697ae0f00ec064b41b6f758642a0400bf07ce8d0e1) (cond (Nat.blt j 31) 0x15ec003281926003079a80101843ac0103bc00c19ae00206ad4009f5210033c00818f60144da6c30a08c196306ad41aaf164160062dc1bbb0e3081fb80798018791230739404da08196206ad058c18b61250e80a70c0398656181bab0e70a60ed0ba00874300419780fdc848041cb30bc06ed44ec49c029d490116f06ac950dd86c1078a8020d31350b07ec41e39077e41de1061c84b44a84a403218c010fdc638043079c41e6d06a984dc1bb20ba072f01ce60fa0fb062b818a2061d01875074c04b4187e0c6430804494020f407076f44981c41df512907eb4186e078d458449c4841e2706ec02e018a0073904ac3e41877061c81873061f003ce1c807e8818f9063dc1dbc061b449418eb0b706ebc4d0283b06a8c1aa9079b81c04800101d220050bd00612e0060e20060a50050750041360050a6005136005076900101dad003077880081e21003062cc0081f66005981941dac0f570c181e300c1fb76b67673909c0329d44100a077f934019756818c1daa0f3164062ddfa02c10ed095d982061fc1cff0c4a80481881de10f50ff076a41fe2163061d43e41def531005881fab062bc1841da80f167f062d4800a7530041e2b40d065c9f9457b70af3ed076fc3ccbb01dfd00ba747041ba100a5426043f81b7c077f42f85855077e42ad0d9081d8419a82edb75e94b043c4289de50881df6 0x1003081979004182817d801074ba5504241002141ce100507ccc01550fa743804015e530005074067d00141841f69ffa5a8100407106fb401140618c01187e10034818330031280051290076066e5006065121f2552810040951a800507ae00141ea7005340321cc810040ee0040e70060695e80050685e80040670fdc7580400c19cb)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
