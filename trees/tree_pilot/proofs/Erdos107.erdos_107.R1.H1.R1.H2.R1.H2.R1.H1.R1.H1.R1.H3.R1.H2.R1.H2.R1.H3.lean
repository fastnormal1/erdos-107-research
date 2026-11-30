import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,true)],[(2765,false),(1930,false)],[(2765,false)],[(2750,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x403b6e5c1004f803b6e4c1004e40372e541004dc0372e4c1001880372a54100000037c100eba960404003b7214101b00dca87040640372a141001a403ae60810019c036e61010019449c032e6001002d0032a610100000017c100edc750403003729d410018002ea5cc1003f0032e1c81002b003a61d4100400dca6504000000cf04037298c1002b803ae5881002b003ae5801002a8032e5901002a002ea58c1003ac032e188101b00f98650406403a6194101700e9861040541f802e6194101500e97650404c1e802e5d941001ec0361d8c1001e40361d841001dc0321d941001d40321d8c1001cc0321d841001c402a1d8c1001bc02a1d841001b41840261d941001adf00987630400ab00cb8520406c0261d5c1019009875504006c00d765404006a00c765404006800c765204006600976500403c0261d1c100d00987450405c021d90c101e00765460407001d951010000000fc100a9836040000001f040261cd4101400765360404801d94d010100076532040000006f0402e5890100000003c100876230402001d9490100600765160401001d945010000000bc100765120406c024c848101900932100405c01cc848101500632120404c018c840101100532120403c014c840100d00432140402c010c848100900432100401c00c840810000002bc1000009f040000008f0400001fc1 (cond (Nat.blt j 2) 0x1005943ae9ce01004c432e9ce01009cc32e1ce01004b432e98e01008a83ae58e01008a032e58e01009ac32e18e010049432e94e010099c32e14e01008b035d94e01008a831d94e01008a029d94e01004b43ae90e01003e432e90e01008ec32e10e01008801d950e01003cc32e98a01007c03ae58a01007b832e58a01008c432e18a01008bc32e14a01007d035d94a01007c831d94a01007c029d94a010089c32e10a01007b01d950a010088c32e18601007a035d946010079831d94601007901d950601007881d94c601007801d948601007e8328c8601007e02a4c8601007d8360c8601007d0320c8601007c82a0c8601007c035cc8601007b831cc8601007b029cc8601007a821cc8601007a0298c860100798218c8601007901d8c860100788314c860100780214c8601006f81d4c8601006f0194c8601006e8350c8601006e0290c8601006d8210c8601006d01d0c8601006c8190c8601006c0150c8601003a432e60201005c035d94201005b81d950201005b01d94c201005a81d948201005a01d9442010068828c842010068020c84201005f81cc84201005f018c84201005e814c84201005e010c8420100500feda50401c03fb2941001ec1b803b729410032403b2e901001dc1a803b728c101700feba40401003f6e9010021004859803b6e8c1001b80372e84101f00edc97040160 0x4bffa618864100da4cf661d8864100286ea54864100be661948641001f6ea50864100e88a8bb72e424100ab4a83b72a424100cf4cc7a61d824100df09f3b72d4241001cfeea5424100bafa619424100dd89dbb72d0241001b7eea50241001aeea54c24100dc09c3b72c8241009ec9bbb728824100dbfb6e482410018feea4824100aee6194824101fba9420904076ea4c824100bd661cc824100d80983b72c4241009ac8fbb7284241015ba931090402ad986310904046ea48424100ba661c8424100a9e6188424100bc61d884241007fc3faea201008a43fb262010089c3f72620100322e00223e00ae079432ea6201007d43fae9e010078432ea1e01007c43fae9a0100af03fae5a0100ae83f6e5a01007ac3aea1a01006dc32ea1a010079c3fae9601006cc32ea1601008cc3ae61601008c432e6160100a8032a61601006ac32e9d60100bb432e1d6010069c32e9960100a903ae5960100a8836e5960100a8032e5960100b8c32e1960100aa03b5d960100a98371d960100a90329d9601006a43fae9201005d432ea1201007d43ae61201007cc32e612010098832a61201005b432e9d20100abc32e1d201005a432e99201009983ae592010099032e5920100a9c32e192010058432e9520100a8c32e15201009a035d952010099831d952010099029d95201005a43fae8e01004d432ea0e01)) (cond (Nat.blt j 4) 0x404bdedb654904036beda6549040429f986549040427e9865490404b23b2edcb9390403bd3b0edca9390403bb3aeedca8390403b93acedca7390403b73aaedca6390403a8edc8639040339eda8639040463437e9876390403af3a2edca439040433e9874390403f1f98643904043b42f987643904042d98754390403eb98654390403a3376fedca29040474374edcb92904037f372edca929040370fedc62904037b36eedca62904036cedc862904046dedb86290402fbeda86290404253f9e987629040364fedc52904036f362edca529040463edb9529040137fba95290403efe9875290402ededa65290403abe986529040436336edcb429040361334edca429040435edb9429040129fba94290402e1eda842904042fedb64290402bdeda642904037be9864290403b99875429040377986542904032f322edca329040320edc9329040421edb93290400f5fba93290403adf9873290403abe987329040369f986329040367e9863290403b13a598763290400e9ba953290403a1987532904033f98653290400e3ba9432904037b987432904033998643290402f12e4fedca190403e22e2edcb9190402ed2e0edca91904037d371e9876190403bc2bcedcb4190400b3ba9541904036b9875319040329986531904036798743190403b22b2edcb2190402b0edc92190400a7fba9219040 (cond (Nat.blt j 5) 0x100b820ea58a8100af9cea58a8100af14ea58a81015d61ce58ac1014ce19254ac1015c61ce54ac1014be18e54ac1014b619650ac1015ae1ce50ac1014a618e50ac1015f14dd94a81015e90dd94a81015be1dae46c100a9ea4ee46c100a96a4ae46c100a8ea4ad06c1014ee1d6486c1013e6196486c1014de1d2486c1013d6192486c1014ce1ce486c1013c618e486c1014be1e50c681014b61e548681014ae1e508681015e94a61e4c8681015e139e1a4c8681015d9964c8681015d18e4c8681015c9960c8681015c1920c8681015b9520c86810149e1dae42c1008fea52d42c1008f6a56d02c1008eea4ac42c1013fe1daa42c1012c6196502c1013be1d2482c1013b61d6442c1013ae1ce442c1013a61e5482810139e1e508281013961e484281013e085d94281014b90bbfb72e641010e50b3fb72a641010dd0abb72a1a41010d50a3b729da410139509bb721da410138d49fb6e1da41013852d7fa61da4101481083fb72d641010acffbfb729641013f0ff3b72e564100eb7fb6a564101094fe3b72a56410108cfdbb72a164101084fd3b7299641013c8fcbfb72d24100ff4fc3fb729241013b8fbbb72e524100fe4fb3b72a5241013a8fabb72d924100fd4fa3b729924100f9bb721924100ddfb6a19241012851d7a61d924100fb4f83b7295241006dfeea55241011bfa61d5241 0x100fdeea7e92c100fd6ea7d52c101be97eb72fa52c1018957e372ba52c1017db723a52c101a9e61fa52c10169769ba52c1017c3717a52c1017ed7bb72b992c1017e57b372b952c1015f76a3952c1019ee61f952c10179b73ad92810179373a5928101681db6e9281015f9d76e9281017af2b659281015e61b2e9281015dd972e928101ae5db2e128101addd72e1281019ce1dae52c1019baa2e59281019b29ee59281019aa96e59281019a216e59281019a61daa52c100e821ea5928100dfa16a5928100df1d6a59281018d61d6612c1018ce1d6592c1017c6196552c1015f3723a4ec1015eb717a4ec10159e5bae8e81015961bae8e81016872b6e0e81018c61db24ec1018be1dae4ec1018aaa2e58e81018a29ee58e810189a92e58e810189e1daa4ec100cfa1ea58e8100cf216a58e8100cea12a58e81017ce1d658ec1017c61d258ec1017ed7be1da54ec1017b61d254ec1016ae19254ec1017d57a61da50ec10179e1d650ec10169619650ec10178e1e550e81014ed4bb72ba4ac1012ff6a3a4ac1014ab717a4ac1016ee61f94ac10138dcf2e8a81013858f2e8a81017861dae4ac100be6a56e4ac100bdea4ee4ac1016e2a2e58a81016da9ee58a81016d296e58a81016c9d6e58a81016c28ee58a81016ba0ee58a8100ba6a6e50a81016b61daa4ac100b91d6a58a8100b8952a58a81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x40060b372ffa6c101cdf72bfa6c101cd5ca372bae6c101c9bb73e62c101cc5c9372bae2c101cbdc8b72ba62c101bbdc8373aea28101cf5bfb73ae628101cedacf2bae628101ce5c9f2b6e628101c95be372ba5ec101b95bdb73ae9e8101b8f63ae9e8101cd5bcb73ae5e8101bc373ae1e8101bbb73aa1e8101bb3b73e5ac101bdf72be5ac101fa1ba372fa5ac101bcdb9b72ba5ac101b93723a5ac1019d76a3a5ac101b8371fa5ac1019c769fa5ac101def61fa5ac101de721fa5ac101ae371fa1ac101a95adb73ae9a8101a8f63ae9a8101a8723ae9a81019ff5fae9a81019f71fae9a8101da1ab373ae5a8101d999872bae5a8101d9363ae5a8101d8b23ae5a8101d835fae5a8101cfb1fae5a8101a8373ae1a81018f1cf61f6e9a8101ce3236e5a8101cd9ce61f6e5a81018d5cde1f2e9a8101cc9cd61f2e5a81011b1cce1f2a5a8101cb9cc6a1ee5ac101dc372fe56c1019ef72be56c1019e59b372ba56c1019ab723a56c1017ef6a3a56c10199b71fa56c101bde61fa56c10198b71ba56c1017cf69ba56c1018b58fb73ae9681018af63ae9681018a723ae96810189f5fae9681018db73ae1681018d373aa1681018cb73a59681018f72b659681018ef2b61968101bd31f5d96810179e1b2e96810199e9ee6168101b8aa2e5968101b829ee5968101afa1ee5968100fe21ea59681 (cond (Nat.blt j 8) 0x13ee3e00ca7218040258c941a7b942a041bd93af471351748621a05d61886814371e33fb1730ca741804329d46017250a20781b10a4e95432907a5950a4167b0198053ae5407eb46b67f5ed6cea58a5f8d0b5bc52f4fbd6844fddac3f6a1e015aa06640e98036a19414673eb0ca87380432a1d201738621a050b0790329cc6016fb063a7b643a0440ca875805d6190e814dbb800cb6538045cafdb6a0432994e010ca643804fad1e59fcb3003e847667e28b018dc32a18e010a86218072bf6e281434015d15fd5b44ad5dd828fb4dcc1edaa5edd0dceed1fc966b5f55b91cdd4d69b00a873205e00a87420418128dbac6cdb85c853182a190e010684723e60764218059d795084241018dcae96532904c720015b159448c3f2a1e0136a0723f06b44a00a86318055d4e3e367f4753b142d77a7ad3e56a556d5b93ff351ee9cee4ac16200fca73804db4da43f6e0e010a762080429d886010a76438049efb6588241e96210905bde90ee4ac1e964329043f290e011aa014f8dacde43f2a5a013b667236e37a6ec67e3ba1faa7b943a043f29d2010fca75807a58c424100943270402a5d001a74b93b069ee5528100a9750044e69d6e4ec1a75b94b041d0c420107531080403a5d14100e975507a550c641e96531907a50842415fc0a86538041d50860142e01cf5cc3b73eeac101bf5cef73faea81 0x1439521a07f9484241018a57fc6f5b0a35671c9fc39c29c288ddcdc53f53bea1ae52c10f11429c70ca7538048a43cc1881d50820107907a6f4017ec6e58958a5f958b41f02bc1e81c04a41fc28d65c18b106294ed59bd4b5876b39537336d3695e94f94eb061241f538d29519dce190a8152019588329d0e01279e964209043801ac2981b02913e93f1ce10828107e0ca7308040007432205ec03982e81bc1b404935155980c0190c8817ae71b652a9d72a793a00542e41fe9ae5528106d6e8181f43f6996015334f57a90a70ec017e17b86b093a852029988b73e076061e01bd7f05804e04f03f69d2010fda758041f4b302f8384d98d81db1d893a92f14d94c120bf681e6996e52c16e3985430907a550c2410ca8548046c005f172f2ab77d5f95e71a5703d432a1c6013a04f800ca874058e69dae4ec173406c061b81a0187a7ae0655f2e9632090540740ca86480432a1960100ca86404ce8cd0026190410098651052f003a5914100e9655069dae52c10b8e952109041c9bc8021908c14bb346523a64b93b04150c82010fda648051b92b032995201001d90c201061843920b06992e4ac15750018ad18b99d981d9be1247843a3fc24a008764104a2c8bc2846ec291cbdc941dc1a802190c015432a10e013f31f35c05ac16a2ddd8d5b67f64386fc4e84e4062a5d89bd0c430270)) (cond (Nat.blt j 10) 0x55f0029950410e3865b94b042c93b031d90e01c7db86a0449c3f71d6015bd00ca75005fb85b401250bc6a56a73c3d45060c4182f0542108056e8fc3ae5086411220ab01f3e83687e400c959f5a85a8c2e9eacfa45c070db95380435002e509410e10b7129019f9a80fe9088329946010a506436936d39e97a54c424100700b954504e061eb9420904ff4d94da4a7a1315420a04006495d8401d90d810b60660e57b838ef002e54941eb9521907ae548241435210a050c5482c1141d8c42013f4019847fc1f0fec1f43959ad9bd9c5ff5f95f8df853e53d4ce5dd42b4c0a8779a65b92b07ae4842413eb3ed0ba0764108044c3a5504241eb93209055b836e55201415320a07ae54ca41018e07d81ccfc81d03802f1988706585fd1ef1ee13b8cb8ca8329d52011360095327040258c9c12610b30fb07a07c76dba8652904321952014f71e70ac5650ae1250018726321f006e0ba0b663c66257a68ac83e8a67c1e600e96530432190e0100eb65706a1ad52c147ad50ca41eb9432905c90ca2ea1952417a10c865380439406291e706567d0643e363353b0667792c19267bf77107f2ed963e42b044526db9fe4b04efff90842410078c1859e4180efd4dc189dd4ba658f94ac10a856c30a903b01a02b01f01a870f01210720764318042b02ec7308bc3e41a080a16fb6c3d93cf6e7f96c1 (cond (Nat.blt j 11) 0x10f15300e373a3ea3e806190183e653942b06ea18ca410a20780c8631804c5908281536421a047840062c1ba0a983faa1e016f77bf0b50b4ba8653906a1ae56c1a86eb5b041872060f13e02b0281db0ee818640b8643952b042d82d0022c6e22a00fd47c06106216a065b1bb1bc84844888061f81866061901862060f82895e95d95c0aa1fd9dd08c83f71d20100ca74005d3214e811b10a400b9325042811b2152486c10a00f60a4ba853290406bb2790f647516c0680fb0fa2250f772f69b163065944fdb9588d89438c5a4d065ddf9decddb44a42e66150c64122a0f30fdc738040329cc810d6a06ad50e482c1119ec7176061b40065c82d0491eb9f89ad9b981b803ae54c127b07b543921b044061a81c5cf214a81ba852190406bf6e19542109041c85a048001f913d6bf5bb30b0c290eb5f9423a97ff017b10a1e06407046006506d01ac40372e441062d1ad9aea9b6e52810f140385972e52810da653804f403f7196015ec431b6e52817fd75c643a0405b16b36b5060fc183d417a4ffd11320bb007b84c884f46ae6b25b60e17f43fe5a20ea0ba284c47d17a0c7fa345e406a32610bf6f70be43d00ca872043f721e01129064ac494193712406589aadabc1a84c838038438802618c410e20e30e40e50605e85ea0a812e34a5b25700bd1737f00fd5bcfe9632904fe5ddf6ffa6281 0x52a4fcc8dc6d48e488c58ae1b90ac167822826d16ba5b942a045a4000ca7560419a426137937500a875204984999981780031d4c8100c7534041881cc031d510100ca5360418ae98521090531ae00ca7460418a067e43a852a0538e8ee54a81060883290c6010a8743804586e1f952c1fe543190405eb062bd9ec19a96c632936b062d47e84d96edbdd8dc183753f061dd2f46f02a1c860116623146613d13f017a418ad6795ab0669c196e07d0e500ca742040321d08151775c863a04ee8e8818ba366062c08887d44ac4c59896d87c818661f301ce4bddd8dda46f47842e05d05d42e53cc2dca941e0a9c1c84bc32194a0100c8654044b81a590c86418051063c818ba062d97b0480d8a594842410c852180480f64e0654921b046b83215060107541080431d50601222ba854390490f406f416320a04706301cb5cdc1c2a16e4ac1a75b92b06a1ae4ec10c7521805d3218e81c7da85a0419c07267c3f03f582095ba73073666e12e3a6180329d4811a11290ad4ad667275062fc031d91010e64031d08601a74b92b0407310096433043d5c82ea190e410c86428049a03d00321948100ca65605c99cd0ca07ca5950ca410754308041d50c6010c754380432950e01643921b0419a42667840b8964210906952e4ac11f30018a9436210a05cf218a81ba862190406ef6ff061c4382ea190a41)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1218650a04fdbfa59424101fc802ea4cc1271069cdfd4b00ca86604500a963004700ca6340432188601063fcaad4840fe96319045943e419330ba06aa488ffa594e41225009901aa27ed162062949c99f6a1ae4ac101a8d99c192d1610628d2859ec032a0d010ca83180418f74f900e962507fa588241fe9210904c6188281a3b921a0470019bd5e500feb95040061ac182b7ed7bf7b53731bb07d0678419b96375ef5bb2eb2e32e16355ed5bf063dc19ff661063c4192509467926727b22c4f34f1479063bc18fd4716ed5e1061cc062267e067f81ae1065c0196e065a81966076210805badb853bdcdc18710ca310807b658864143a862a040290c4811818a762b2ad26a3bd3af0a87538042e14dd90a8142f54a862a07a59086411360019606e2061a02a1cc20106595bec19f3543761b04f67c3743b6075210804893a5948641524065007430204fb61ee55281fe543090468806b466c067b01982398996a818ea2656ba268061813812f96b90f818bc018b418f16bd23f66b067ac1aaa06aa019250648418fd54c863a058c18b91982a1d0201060843290860116a17b26d26400431020431504201547621a042a1d5201007540204d94e9fa59502410a86548059bc18af1be178a4b952a045d4062106395ac4183b5e363f727066fd72480ca7528044f9485d82c1543762b043294860107b (cond (Nat.blt j 14) 0x13e72b51f5002e42e0df17e01f46c819fe0668019a2851920b04ef5c941ac7d419f1007543407fa50ca4175ca84a05292a12e4ac10c842180400b13752a26212f81f4feb952904a982c47947981841c0ec0187206ca819bc066d9ea80218c8c1065ecbc855f7688902a6a2e54e81a83b92b054c6482c10600019b10ab36f27c5fb1ee0ac1e01e1701aceacba41aeb061b4024840c17c29ffae44241863b92b0403a5494153f423307f060ca8528043d819741fd3b6415a18f2e4a8163ca21a05fa2886e42c10002ea14c1a85b91b044ad8f21468112227e54842413e4eb8f95b04098531090418270650ca63180449698ee4ac163c852a04ea03f718e01001d8ce89b019a2770065881af02675e62bd1b92b406ad8abc1aed060e16f8025484c1853921b047a419627a0c6482c100865230460fd001c4cd419c69869c1c8989787fae4ca4140dc8aa418323740fda86b52b0419803218d0113afeb920905afffae4864100eb925058c6482c1061b16c3fac842410c831080431cc420100b521306a0ec86c1c7da83a0419321a21e775ca83a047c0bc594e486c1009ec1aad27f0608c1a633802ea0d414b04ae68a9c18ba4e84e6598e18a8196c1f91322681db2bc71d008621205d20bb2a2e50a81843921b04025084c12662aa470fe96429040278069e9ff149214e58ac10ca82180432a14e01 0x5285d956b41a3547f6f96fd061d41b636ed2e92051099d6bc1a2f0c8b4ffd3c4ca83eccb1b969ee54a8133a008b051129cca804a03f226247e061c9486a42c147947b77d7615a9068c42cdbe4506cf41b3f6e942b431188a41a2b22a73a952a05cf294a813264a3011f0fb88f91d91e1de91e9cf96981a2e0b0061b1df03f721a0106ce419f527e2909d0b61f298e810f787ca65a04da03f71ca0122206890b30031d48415e314285500ca530054f28868153a921a056e03f404b30be0fc5bb001aa0062ec19ec06cc9af0ae11c8f908d11c1cd15f01a2446e77000cba76048d7fa594a4157c0a96538053852f421d4c601087521804fa57cc7dc3d03d4032dcc810f5531620b05cee4868108731080400f50f43b8062d8cc88a4b948a99902942d0fd0fd9400ba8630402ea194117f0a20e4ba6210904d067f54f298a810fdc5380528c71e116e16f27c0096525045c05c7e594ca41311f43621920b0428001760b5853b92b040feb950905ac9886542c1065ec03b63ec17206ca819a2174168005895ae1d6e4ec12222663baf96210907ae3e5ac100384e943887d87dcac98c41c8284acc18eb2ff06c8418a32b62b744021d4cc17ee5727b8a85b93b041b7a365feb94390419e60ca851804ab019ab181c82e803a4c941865e92b0549549c19b10fdc54804e54ca83a041dc19f31f77b93a9)) (cond (Nat.blt j 16) 0x12090018ad065f41af506be41afb071b06a51b4f88f8cd6b76b10629dcf50d8b4e34714674e90dc864804372196010629c18a10dc6538046068d01bf83aa2a32f90dc85480418e3c8eb95a0432a55201b9543290400618d972a52812e106388017f4630628d3bc80f713472d14d8063f446f001b251a017e4626c5fdd06ba9573e4641d3c8edc32a1c2016ab731feb9429044c440f406281ca9cf2e4a8133c0dc730804fbd1a8041ce4032a1d8106ba10f93b0ed8187033206b90ec59f019a206b981aea09220d001ae717b0862108041bfca76b92b045b00219484146436a1ff065f0186e13e76ca82a041ab5538210a04600c0a04a10ca8628043e8021884c163ca82a06a0ae46c1011b01f5cf298a8107d2694ff43b4713f706ebc19b322a227001ab2060b81ab42a00fdc838049f92ed2e52dc032a0c017bc061b19999805b3fa588641a62b91b0519a0f298a810003b2e44142b4b32790058c1bc1b764b6720064c90a1c2780fdc848043f72160106dc92c92c12b81b7c06299ed1dd9ce9ec9b998e16f95f01a660e8483069aa17298e815e143f277001ae0062007532305d4ee4ac1753a92b04594032dd4810cb754804193100ca754049d8eb50fa1329ce810fd069ad5b55c45f0329d0a012f40854308047d5085d82c1437620a042150860112e62e001bea17500753250404a33f5265 (cond (Nat.blt j 17) 0x13c5905ec4d8906e1cfb055642210ba5205264630dc75380418f9c7eb85a041a2213dc7e965a044c4007180371d8a012ba4eb4a70019f652a532653a92b041d01c3f0019b60643dc06d912c07e12f0995cf2a0a8107d0ab4b10c82108042a0021484410af00c8624048913d14a1d7298a810ae001aa006cf81a419b406d896ca14ea4ac1a85b94b0402150c01738542a04fe25950864113b0842108040066a41b3775708f1c19e5070adc9418819ad06cf419a306e4a31eb4af1922a73ba5ab00024840810a921080432a44201060ec00668c1bfe06ce0b30d068a8197e06947e1e64aa3b5068c1e901b326ee61029c811873b92b05c2019fd0669c1a270638c9c0e8cd38248753d1691f70bd4bb06c00197c06747c0eb9548051b07912cffa5486410dc7438054ef1fa552810b8380065f4197c06fdc1b3145be550ea4ac10688002e48541065d41811d46f52842a5952010098657066150ca413a906c991065f099421484201a52b91b05b80025485c100b95150419fa067f802ea44c106c8ce8fe550ca413af52e1384b40ac3b60fec7380594aa46c1c7eb86a05ce194a811292a23f7001afb06bfc1b21071c819674919c18b30668d3fc3fb21e01194891d03721c2010dc8738043721d20173f873a92b05ae1ac818a831ff90dd3913a831018aa062905281bfc068e0eb8a9cbf46063a07 0x146f06b85fe5cc48bd8944b0a98aa4a9c0067e83953e89894991ed6d94a02dd6d019a87e84fe068c81b627c19f40f3071e01820073dc256237a23d6e476206db01ab476472e06b811b9cc1fe08b98904aca94aa0a980067e43913e49854951e96d549c2d96cc19a77e75b1066953f56bc1a3106d85e067cc3c81c777ff073d8337923c6e376106dac1ab376372d06afd1b5cbdfdd722d00ca65405888a98a8ca90006f841b3f067dc3893dc8fd48d1e16cd4942d16b43e83d42b4032e99816d6b819a2456c0183867a062c01cf31e6071b819f256a5640fec848043fb2160184ca63a043f41b6f06d954f2d8a810fec53804b11d5ed6c371d520126227d1c6248c5e964a04498be404385a444bc8025951410635c0371d50123e0dc543804bd6992d8ac154ca62a06172992810ff00c0679c2c939c8bd3cd1a168d3d42915fc1973621b90b05fe1681ff15f01b2e067802fc1c647eca65b91b0402e994c1a65b90b04019484017e04360dc7218071fad8a81eb6f95b046a83e83f81a770048832994a0112d2a70019e2066f029d2f08913a01b6e0760706c1a03069e10f5ba15e08a01a724ea7220795765724e00bf0be5245300e00fec838040067801d01b9973c06606db81b72066e82952e8889399cc1c98025085c100b941505c07706fac19fa06788fc81cc18f8068a8ee82a8193c581aae))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x41a7013b5702b857c0b5069a85a41cee061d91c81be4075b46075bd8b1ce002a1d5c167d57d4e4062181d1fbc1a650fb0e70dc85380426245ea129001a730b2075a9cd53881c81a63621940b041a6600863250589d5e437218e01075a4182806b801b56c16c81a6a13556a23a1ad1250dc87280449d7c5bbe1d2a4ec12b11e8feb9409041be52ac00ba9530402ea50c1843a92b047c61ea5528187a943a061ea50a810dc84380403a50d41c85e94b048005432504d843c8eb032d952010064212041f52a61e990e81643b92b0723ad9281018ac1f01a3712253706cb61e950e8146a36187a653a045b194ee4ac133ef9421090723ad96810cb642807adbe52c1013495dc1a2f0fa52f27753b074068a44a01b2d074b01d2e452900258c4c14c6d002e4c5417ad0b91b4117a61d6a4ec153a0dc8758057845b87ec006f068a83d54a89c94d81a344ac4b000ba867046b9c8c7e559c02e50d4175ca63a050a03fb1d6010dc75180560dc75280418b86b2758642a041ba532d065a5d61086810aa1b8c7eb84a051ce10ee4ac101b9dbb52940067f83a53f89994a818c19f80f7073ec1c3a4e226717e4736e6068a1290ce1bb08b41b720019fd0e84fd265529062067dc3d81c7b0608c1cfa06d951f96e41a3552b0ba5b7066ad485fac42620096213051c403a589017636e506ad41b6d72f765 (cond (Nat.blt j 20) 0x5acc495d72d92810f00f20ec5b73e4003f81ab91a45b93215e506e84bac8ddb84e90e8c006af08074f81c2c0fd06ac81bb6076d41b81ab81a35b83205e42e8853a62b048d88f53b802e1d54123d1655f4070d0480eb44848001ab906ad42e42e003b258c15fc0f906ab81bb206406af82b06dc0329888100c9626041db1405f56c8be96f90bc5b42902a5d4e01074dc1c251aa076b819c1a0e6390fb2d2c8434b8614f24ac122f23617423713f0fb070b83fb1d2015c05f62270be5f40f306ab85e56b8bd96e8600ca85204afc03721501538642a043853e438c2f5d72992815a73b40002ea15413eb0db003b01aa71725a70610639dc06e8c06ae06df02e83ac1aa61715a60ff4ba0af5313ae0733b83b10751bd3b007407607701506abc1aa51705a52ed5b12b76ad07706fe41b6d2230ea069fc5f90885801da26dc62d2253bf00dc874041ba207c1a70768e98ee46c15250a70a65eb00543270484ec382f8f401c30070811543b92b053cc189bf6a2e55281c8eb54a04a3eefeb5109054a801908401a64b51b04037f0065425041bf836474ca63a05d21486810dc7418040181aa0069d85855d8af96882ec1a7016f3f3131075ccc357f87d8ec01b7406e1794f806806fa81e81e56f16f9381bba65329042c402994941748653a042c81bf16cebd0e194a8123d4c2d1b001d418c021d4d01 0x100ecb9305af98d98062f82f52c479c7a18b1aa018b6062c8be938c37190601070ec1aeb4e15217fb64ca93a040254c4c106bd40066f1ae98c94062e98d01958a18f9a901a647fe072e81c7606bf04062a018aa062b83f837194601201aeb081dbb070cd3893980066d87a41ca206990006c9419b96b762f4418b763b06dbd8941af5fb921090402a4c94176ca92a0403eea54175ca93a0435d886015f700dc75205a883fb5d6010019b06ae33e622641b3206d80bc8bcc187c28bf476b252f062b8bbd972e4e8100c8656043214c60127d27f2a50728431d44201061e9d72e4e815579c006bd81b245fe0dc8718046c418a7865a93b04b9cc90006bccba8ba4cd819a706ebc1db5076c41c2106ee53881c3b0096321051b0b958e832e4c2010d7e490a217f061ecaad2a0024c404100b88cc57d41b6f6a556a56b061cc1cdd32e4e810719852a1feb954907ae7ed6c14714227e4fb54329055d12d12d803fe195cca8418744a1001af75f107a46e863a91b049ed1fc427f001b6727e431920b0432e54e014bb2783fb015902d19e97b003255e94fb065dc1b7f17f5ed5eb2b62b93b22bc3f1002076905a0384006afc2b41c2f0bf0be62312006ad41bb906b06b942cc6f88d03acb075841b18841abb1a65bb3235e71b41d7ad8948ed53f54bc3a23a34aa3bc0cbac8e84261181c3d2625f90a3)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1652ca1b05ca81aee07a001d6507e73b6b50e6068dc1e3b07a980150c5c107a8c484b074f1aa1ac88fc1d36063c81b280ca95380402550c4106b9099818f606f992900190c9415a407642080401950d8160025080c1542910b044c81b0032e450106da002e440c1001d3a06df81e790737306a80aa064c08d81d6b72c67e6fa06ff01c72607f88f802ea55c16c1ab5ba5210905484186a00a5425044b01cf34b10dc643804906da85e456fa06a066921b29528164ca52a042190860124e0036190e0125f8418bd625626ba4210905ec21b290a81001d3f7206720719a1b2a4a8145886d5084241f5421090467dbbc36190a010d86218061b2a528186cb54a043e8192d06bdc0662065e01af87760da942805086542c1001d2306e9d0ac1c636eb6e30dc652805b906901e610065325059c41b793f732269bdc2881e6206ad41e21072b59bc7f41d326f366506acc025509414ad332b95210904ca17cc1b33c6eb95a05932a4a8163ca92a043b190e011a1b2a56810d8653804395af41cb53590ea4ac163406ee2e9be56c1003ac7d403218d811c1a7b06d9c1cb119d3720e816300fed74804006fe9ae81df4071f99819881b6a073a81ce41bf1e51f75671f4852cb1b04462d06bceea3e56c1863a92b041b3f001cff6e00fed878043fb5ce01d8eb95a05cf614a81001ce906ff41de1070ec1deb 0x41bf800dc742041e77ba8f96b05dd9ba82f00076b41bf12ce075a41d6b74399e8dbf44b81a7f6fb0fd0668caa41dbe77f6f1727070c41c6f00ba923041be02c19744b606bd85d12e035d50601864ca3b04a079c81bb206be9dc9b983b5d06010bd76d74d863a0436190601641920b052d402e480c1863cb2b041ba0001da30bc7796f127f101d3f062d53641cf70f3065e41db47756e76fd76370806edc02a4c841065a81aec16a74ca93a041af16bd0b57656c2a0806dec1d69001da0402e5dd9bb83c16065c81cf427c076c5dc9b91d81d881c24071881c7e0054323041b234e1006532105899716900a652305972a4a8100a6321041aa506ebc1ae5242bdcfd5865ca3b0619728ac139eec1d6106ddc1b75ba543290402a480c1a53b20b0418a1b294e810650d86318052ecec5a9c0069a5abd94f28ac106a801b7407391027636d4fb6a5001d711c1ce56eb0aa7676e10f20698c7801e676bf26b07689d8dad5cc41bf5075a41d67066ad09d5a92cdd72e4a8175ca92a057e4800b9213041b2c06bd01b286aa26d653cb2b061972cac10a0074730001d6b0a47616bb0ec068f41e616b92666af72b06fbc1eac07aa88128481d63074f52b418f906cbc9bc70c1c81b3106c845809a81d3506bc4025480c1541e41b81b76065d00075a5ca4371952010a173e6b6263075e5ce88fc36195201) (cond (Nat.blt j 24) 0x1073d0e06de0f85ca94a054e035d50e01d7ec85a054f990e442c112700a910305cf618a8106ffa18b286c1001dee1277e473c2e964192a13e73e16f077fdf81eb81c7207088815acc2f82190c601075fdec44841a6972906fbc1a7b38ffc1d61081b29060ec19e153d3cbb9101707481cc1eb01c700ca943804bc85a8bb1bfd0c00077a9d9048df81ce85ac19ae224541daa72e072b01ce85310096431054b41b6b75ca94a0400779c1bfb4520769c481ef5cd44ddcdc5a01df87b972b071ac1ce50e0061dc1b69066dc18ff075e4653742c00a9421041b2206fb1be81afe722ba43109043e61b290e817a807142153706e864ca2b041be1001de2301cfa06fd8894d073d9e921b2992815a1069b467250ba0fa7b772f2bc063f44c41df27b37a12e20e97a50f5068f5bf41a6f06bf4182f06ee402a54901066d3e9084241521940b0597290a81074c40078f87073c01ded7ae865cb4b05ff41bb106bc41a35865b42b043b81da477ea52b40b042c61b294a81001bfb302073adbedc95ddcadc31ac2b606bfc3d01eb9074a4ae01d632be065b41bbd2bd5aa06fad6c819a5001db66fa7247760ef06c074a819842b60dc862804ad01aa906e65cb92a0590f106fa03b00076cc1a5cb43b1ea5c8c4d01aa5222721123066a4abdbdc1c3700ca862053075b90f9654390450f30631a84435d48601 0x45f5db2a4e81077984fccd82941dfa06ef8c81a7fa073f1025dd8675dc63a04684182100d76440435d90a010d74218055f807a37790a07f5075a4cf0037194810799418260ddc05a1fe00361958175f2246432a710cd127ad073d41de52bb06ecc1b0ccddb84b15ec79c0078c9dd9807d7f207598ce4037195012a554ca92a04cc473c5a4182677e1a0068985c9e806c5fc81cf2141c78263875a94b041de176a2bd57723b072c432990a01ba6f94b0407ec07707581dc0ccccb5e981cba76ca94a0432a50a01250077a9de81ce0201dbc15a941bb00f512e6fe9842109048d432a10a01ba8f94b040078981c41de613f7fc7761a7073a01e7eea19241f96432905ba407730729c1ba33bd67f076001e2276677c13b7f87702fe06d077881ba62e821d32a4a81074d4bf1dc4689f841ca5077dc1df30742108041b7e066d0bf5cf2a4a8106f9ca9c1c6700dc73204cad7325007530204a2fef965309041ee406df1f919e04c41bdce00077ec1c3f066074bc4d1fc5da4bd4bd9dac5f01e2c7ed73f070065381f64077c41ded068d41b79066bc2b81bb9066f5cbc1bb573706eac4bc185efc48c30eb0f4864cb2b041be256e001df9064074b418c4c9fbdd9cbccc068cc19bb06ea5f078a9fac1bb773512d7bd00d86540436150e01771767178077b41b7527f00a9215041de87bc076d9ce81cb8))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x12275c32a58a0164ba11a49e01cb9060943e09f41c7d3a6075073b432e50a01201d8adc9ec1e3607980cc97981d262f85e8257b0ac01dc1e0064191e681ce60739d3061ecdfe9654904182a37c06bf9ef91247c81a784b94f637e37d07ce8182e22359cddce09a8af048879c1e3e078d17903060e01822fba6529050edda80073901ce36c1841e327bc079e8a454403718860100c6521041ba62f237f5ee4381cea43c41d2086cb94a04b0739578425e52a9070071001cbf71ee01e76345a9edfee990a4106c2a019788055b62d064b02f8e97ee90824106ac40072f01cbb4d9601e2a0ca96580475e73253a2fea921907faa482410cb943805d72e52814b85b77a71f2001cb5072d8d4c032ea4410ca964804025950411e70cb952804032a590107784bbc2c3ee995241264060897fc5ac015ed4014b4f10042803fae4c10024ed0027a400336e005079cc0101e6300ecb97040081e7a001e60179079c41ce406081ec1eb9e901836060c8784cec2ac1e20065f0199f181be2101978077c96c0d843941db40c182417477c06bb81c380ca9528042880078f8191e89ff81ce21002a50941176060cdeb46f82a01dfd06efc1975077bd6b4cf8389eadedc1ceb1ad068cc5fc4077a419f3232131701d71075d436194a011341630a23fc069901c32001e3b68185dfded41ce9174060c5ea46ac1a31 (cond (Nat.blt j 27) 0x114462d07a9c988b884f4371d02012b2074c87e01afa2b15244a617bd7eb85a044e8062e4c00a8074ac1d2a0a207107b07707807923f07a062fc8dc1e7921ce4da57bdec019032e5460107d91ec032d90e0100ba64505bf8d62c1b524bc09e03fcbbcbccad6172a4a81d8eb65a0436148601001d2307b0a106a0742b83ebeb9fb4b044881ab362ffb42109041e327a718007807e6ba72f078c4ad44800073fc1d01f41dc1981c07f53e0025484415264f9078bd8ac02d084c17a3a65b42b040073f01cfb07007307906206c06806ab1eb1fccf8dd92e9950a410641f84f17a04fc2367eb001cfa073e41c41dc1e7606706a066006432706e990ca415fc2695f77ef643920b053b5532e4a815fb326063800068073d01cf506707206c72d1c1841f69062a5b40183922106a9d3a1db2e4e81078f1490eb0183c074e88c418419019e81f52e34792ea2ff2eb1f7073e1bbc1a7406e88bb07e1dd53ac1ce4079c17e02b41c342ed47537684ca92a04b91d32e4a81ec8f96b041e35fb21281001841881cee06c066073bc1ac18a354a060cc7ec1aa14e24ff3a73a53a607d8c183722c6c1ea506e841b277e769218917f00c862307eea18a41501ba5073c41a6d5b30792bc2a02e30dc54180490799150f28ac101c741ce9073a818419d6061f9014182e3a006c89f895347d81a7c4bd4fa3a23a1 0x56a13fd4954a168d4a4ab93bd3ad3a53841f2707ebffb2542416a2ea8f96b04186f00ca956058b58b9cc818a663063163910ddc9bc1bfa27007ba35faa1281072ac3c8fb5d3298a81001d69075a02bc2d46d9e176667d7ea85a041ee023274da83a040075941d660bd0e30b877d077a01ff6063e82b02cc2d82c8af4ff89c90841db006be14e55d81ce1b2e4e8107ab430b30770086545049e01c0be42cc1eb23a8481842b9dc9a3a27e9658a12e9988e4e507af04a49dcbdc5e41817075a08b81b3053a1b14bc171600075882e838018f726f06bd54d8fec2c02cc1e677a750907acc800ba951041c7a4bd4f52774bc068c01af0fb52109043298860107ae19d9f9a992d4ac11e91f11f8eb9f54b069ae50a81001d3c074ec2e42cc18f026806bb94bc2b1e80d07ab002e995410a707dd4be81e3f3f63f30a10b93fb1fe61a90b8c6c451e507acd7fc7814a5480b9002a549815313762f50687a20d8421805eff63ad92812fa002a81d360a9074dc2ac2b82d028c18eb274071c432a58e0107fc81e7e6b007ea8187e37a0a0061e8fb82981e6606b93b6194a414e82ea0cb9548049c0032a5501081e617b82bb6ec7612305290788d3a99e01822001d31074c82a42bc29018e626f071b0dd8fa81fe206a07fb81e7a261525562ed86329041def0770a107da65b93b05299dd12c7b63e5ac1)) (cond (Nat.blt j 29) 0x10769c3f84901c85ed4b03d3fa590e41070c8193a2e30ec0f60f22a357c2ab06c99aa42c018ea37c43e2b20f006ca81b386a532a5792b95b607bf818756a42e07ea07ad1972a4e810761fa063dc00fb1210e4864b92b04aa00076883e43fc3d01fa8064d8afc3b81fbc076e8032e180107a9c1e3f0788c1de72a606cd5c981ce3070ac6c81aab57407bf41ef9864a92b041c2e070c0acc1dae3ab33f1ae2a126a07bb8187806288d9c0372190143c1e007abd8c55914f09b00075f81d7d0f00fb0f50b60ee076d83a818a606f8019342a37b106cc15c4d0609c37230a0c81ea2078a01e267e25310ab73706b07b981eae6e753c539072c18c158c182e062801e785647e606498b060909a01ce074dc63a041ef5001d7c0ef075ec3b83cc3e42d0b7b40629019327af06cb83a01bbe2a1396ed48d5bc6b49e83a43b01df20ea2b00eb07c3ba060841bee069c81cb8865b93b041ae9061f54801ee907b949f01a2900dc750049f82070a81ef6072f0182015f880075e41d7700ca974041de40e47b676cb94a0418a90778400ed0d76438041825d7eb86a044a0cf01e76eb8f94b0400e90ef06ed09dc187a76d5ab3265a6321001d71075c038c3903a03b83ac19252ae0b70be0a90e10bd7a83018790649dfb5e901b2356466057307adc18b7062d55999b1ce80321910127507aa19d148432e48601 (cond (Nat.blt j 30) 0x4b9873b712d1819252ed06dcd6d0bac1f2f07d07c9c4c43e4f802882b041214a80a40be06dc69ae54a812722f4639542a040076f44c019721171e912e14186406e2ae062d83c2e9bd52c10ff07b8499c9bc0076ec4bc48829dcd97cc1f240a1e80076e84b44b8282f065bc298cc819230638c1a6b5f5001db912d131137065b849d508afd4063f8cc4012b076e04d84c01db912c132284942906b54f83c8196d2f61ea06b0a2a97e01ae3d94e92b0470c1c66875d94b041f33101cf9067001db4129076d84cc1db512d1231261220680a2a4e1c79c28a706b8057f71656ba44196a7c3f01dee778062b54cc1e203ddb2e4a8100ed874041901afc00864250510769c1df92b5072dc181fdddb01ee366557807ab55e40078b81df0064a89dc1e3a07cb9952a4ec1001db0076bc49c4b41ec6914d43f01fb6077e8a0620a28c80bd07be02e0f355ac236107ea018b80603a2004881dae076bc4844984b03ec1e868d4d01fb5077e490610a28870bc07bdc2dce31f9828a006ae43f0a0658c3fc18f3467181f27069f4b88d8bfae54e410dc7428046ec1db186cb95a05d2194a8127537d7640bd7ef001da9076a83f048449c3d81d45f94bc1fb0077d0470287dfeb9319042d81ef10b12067e01ba064f403721c010f50f86be26d53b078901d58278062802e81e787ec43726e003e43e81da60fb 0x11701761028b707d841804c5f88206dad380307b065ac1f0016a06284ea429c0077dc5b85d0e228789f8adc24b416313007f7660629c1efb2b07605720e4001df4077d85b45cc5a0d1620a80a39c1b20227741fc1e62066a81e6c07224c84400ba765041e330659d598192743f27c2b00dc650804680182c4e7078f81f622b406ef81b62077a0180bd4ea0bd81ec1f0196c06290be06a0ef018ec1a91aa001df2077cc5a85c1a19ef04fca0a50a3981ac58c1879079a4183b0e40760ca6508050c1df12ba196e4ac1074b41bab06eec1b3f07cfe0f2e4a813a475dc83a041dc187f07a3b72f317f0639c0077b41dee16516b549b04e850a00a2fc032e488100c9325047f44ca19724ec10f707ce50d5bdc1e294b2384ac0077a84f04f858459cf44197e3271362e72ef06da903e0064b8bd81b7c5bd2f428196047f07e883078a001950c4112e001de813c13a16513f3c8064e89bc197c3252e506da0bb4e3be13434192c2f406de96ecbc81f3607d892801d2847e0610ca9218052906073a428797bd14187706ddd2b849dcd89cc1eb7064edcb0adc2d01bef23100eb95505932d4a8106edffad48241004e85809d57a82981afb001de1134077884e44fc212e2e7065d8706498bb81b745b507e07ca086c7b42b41ee6103d0bd8ac97064d8a980077801de113513313813e065d4bf8af81b61))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x12772724b55b72f9862a90b059f5505882c13600d74108041be6006cdbcdc957f81a63006c86f46dc18c1cb807dd18cc9ac18a15dcbcaa584f80a3b8df428e264287107ee057742b600d865205000dc65604bc96c1109d884984006bc1ab306b947c819341f1006cc6e57bc1c6877207af001ad1b81b20a2bd400dc765052f01fb2741cb207db98b4995ca4a8c286b061ec03299081442877070d4031951411e424bb16aa13298a812c3b8a3f2303710c2011bd064b610e442c1843962b05d77212815ed5b3337843b91b056cf5fae12810068869069c6b419e666866907390cb58981eb0079d1ccd8a5cb8150c4201006810f298a8143f0dc4318050f25950c6414b4068b4183c005f068469c6905f4037218c13354e14e036600dc8610428392c1c38071901ca0072f81db0079e01e3a078b01a303bb875a64b061ea486813bf3be06a981f7e5fdec92109056cc03a551417283bb067803b018fb3bf84ca52a06152a4ac153a07cc9eee19724ac106194799bfc79c017222b06ff01c78072d81e7c066c019aa065d95c4bc03b21d2010788c19733b22ab07ddcb900077f85a86084f88061065c00077f05bc1dfd17417a066c4188506584ca5416986cb92a0489c707b8819640750a2e81f6407db02b839c4d0ec3fae506410be3aa009421004ab8ab01efe704b0cb8ba85a4196e0f7001df8 (cond (Nat.blt j 33) 0x41990fc407ad81fe24395f042900a64250418f50a4cc5c81cad07ffd3d5aed8a58910894858c403214d812bd6311a437a3790a0a028c1d019a77b4001d270759402a1d54147d52007ff001ff16e0a6900298c9410af075881e34064b1664fa40361d501069841c735bd00dc873041a3c441efa07af06981e3049c217640a0615298ec106caa992e42c10a08c8d8643e7ab21616f0088c7f47e07e42a429c28e40a1e41cfe07ee81dae679072d81d3c078b81fc1f8cc8ce40361908100d86440428b5063940371918161fe81a3506ce61f299281068e01bbc071a81e28074d81fea0d8742804361d0e0107bc01eb266a5af16884a952a04e4364a707fec37210601854a93b0612a4868153a008541205ae98dc1a371a1f298a8138361c8601071c52c6196e42c15b623d0d87538045cd6a401e8068a01d2a077f01e41d2c7ed06ec01bc28a75e800ba62504ca5bcd8d49e8361d520100a5213056c41fa3060b0042d0d8431805b437621a05788052d0d854180617298a816eb5bf006fc6f878c7a41bc1ce407e818fc18ad0650a1f428e04c19028aa277071a0ea549028ee06373b07ec8d077801dac06cd81b3a2a10a5bc1fe87e60bf3361f3073e9e8038801d508814762e1069948c0b1671dd7618e81d7e965a041a3907edfe5950a41a54b93b057a03295060113a72c5be63d006e41a01ded 0x1fe953290402e772200bc0ba85e402ef2e91ea00bb8ba1da002ec2b700b899ac02e15ef00b83fa50864100ba0b89b9802bd77800b98b813f402bbfe954090402b9fe953090402e12bb73a00ad9e8402b5fe952090402bd2b76fa00ac9df802b0066f8007cf0a8c02ae065d002ad066dc007ce4a9c02ab065c002aa065a4007cd96f802a8066c402a7066f802a6760001f3147d00a90197e001f300a964380402a10ca872804007cb0994027e5ff009f5ba0007ca42a594a01009e8af4007c982a590a01009ddaac02760ca841804027473e009cdcb002720ca85080402700ca820804007bf09a000a2fd984026c064b8026b061c0026b00fe965040268064bc0267320001ef44a9001ef200a96520400a5ad5e400a5a8026194c1001eee4a4008fc032a108100293100b984604007b9c02a5d081001ee600a96420400a4fc026191c100293d009864304007b85bc4007b80bc4007afd5b40064b41bee06e981f7e0a0b01c22008d08e91c41cf746c07ecc0064f50b0282a008bc297d3b84ba008dc8c48b08b42f41d3207fb9ab419e2067f81a706bc008c08d8036151411b400875470429390098545041fe643d5f41770a6b4b0a3d02e41cb242d00dc84604037215810d2a01b7c4bf13b0dc7508041922075841b3b3b7072858cc282f7b766d077cc5ecfc94d41f478c5a87908e802242290b5)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x15a642c5a2064c93a001d904010e52aa864b91b0401fe07e8dccc1e730a4bc2901e2b07ac45f5f801881947e41b675b61a35b287ca52a0429726b2874b93b040070801bfc1a206cb001fa077cc52b80abb85b01e3307ab4292757e7355fa5a96af061fc4e840b85360a6bc30a19c1ffb874a63b041c765b01680a5b968d6b46a96c4bc8780d2be063e96f8e94e00ad82aec0a4955f17e0187d138621910b042d54cc29ac1f7077c03fb6120113707f9c3a019ee08bec81380a4fc00a4895e5cc1aa95a57d41a362b307f9839c7d41f7a006210306186a42c10dc8618044d42ae61641370b800d8540041bf0561062ed7f018f20d542180418f256d063bc007f803844c019e75ef061d04c8ded6b14f028ae00ba85704b061d4b9d6cf63a99681ea6f94b04036533f4ed00d90cf93c8036333d52000cdd488033663500d80ce9a9c03346ae00ccdce4033d33773a00cc8cc5f8403313307e700cd41afb00ccdcf4033306dcc033206dd0033077f00cbd7d0032ae96f95b04032c26300cb371be52c100ca55f4032e32827400c8fa5bd52c100c81db2a128100bf9cec02fd65ca84a0402fb74ca83a0402f967700be17c803222fc4b900bdcafc03202fa1f600bd7fa5d4e4100bcdedc02fc2f672400bc7fa550e4100be4bcdcbc02ee6e200bdcbc598402ec7a100bd4bbddac02ea063c402e9 0x41da60a7f8186d0fa0f60f707681ae028c18ac5f36fd0f806fe81bf806fd81ba806eb81e6207eb01a7476373e7647a442500dc83204e5360fed838075d7a52c106ebc0361d5811ec0d854280418ad6741b1003e01e7a43f3af00286d0aadc1e3f0a18c9881fe70789ddc41a3b7770ace82871a852109040214c941078e41e790a586196a52c11d485902c100a65210418fe0a4b0287e071881c3e07f80021d4d8108754280428ec1b20a5e81cbc73a642a04193b004b4edc2cc1b78674069901be006ea949800acc13c44b08e01fbd06fac3ec30a0a41d9886a42c117a178129065a029265bc0a6b16f448d6bdf90bf0197d0a4e01a620b167206dd8006fa43e42ae10fe0abb08d81eab0a59c1e630065211047067d419b7074803f829aa86a952a0610e54ac1060d03fc03610d0112f1b10a596a2e54a812f60e40aa4e7839542a0418324bf07d001be21345a312313c062f837214a0117722e07ecc014840c10a4a81e2a0ac941d7e06899d46a42c10abcc29230ff4e50a495d840294c941078902b5fd9486442c14267ec0ba0b70e80bf06e06f00f9655059e41a999080a5f90f294a811fa0c286b438651a057d83cc1a327b457f0a4a0bb0196d001bb90e60087543042ab40e80aac0193600c865104021950c10e806f98292407d8929d2a41ab03b4065a43e55ec006ed4395d3294e81) (cond (Nat.blt j 37) 0x4036a1c011220085426041900219504157306f941be3008521205cf4a8d0c59b06881ab00629c1b270b9062a59a82e84c83c419b4669a8eb65a040004210504a881e7b07aec29a30a2b428a30640729c3f01be106efd9a4506ab4606c91ef6172e52810cb940804ed87740250804166456c1390eb663377001e7707cc428b907095b955ad4fc1bef001f2e0a5f8287e072883dc1bbc27d0a088c079d81aa80c1aff7b833e661101b6f66256a072a83a4dd617290a8137500297c06a981f2c0a1f06ac29280a2a81ba044e27b07bc01d380a780186207ef81ffe079d031ea0728029e46256a60f5065f01bba33906bf509ded88b16dc19a400dc87204dcc2a2f63f5670af0ae0028a40abb81e761a90a49828a80a1e81b7e3cc27907ff81e3e7a57a30054216042b780054315041eec074d029bc079c01cf20b075ef852429e00085434041d37073d43f4197706ed47e9089ddc7b4037214811ea0fed858047e41bbd009cc1ff8421a90b046881a6b06cf5d6a50a8106e801b636b2071f9d7290a81009bc1f22062e1dd019700a2981ce40029fd0a7ddaa819ee6f5062f460a88c0215090100754240418700fd073acfdc3e81aa50a50768daec1bab06fec1bf9062bd7d81faf7661fd001b7017b0a5b0287635c902abc0a1b01ce60a1e828f80ad8c015084815e02429f50a7cda9a0ea50a81 0x418ed06eedab91e81ccaa8b22d176073d829e800c54340419e9344c41cfd06780db01bfd06b817a4292f1aa1ba30bd428b93725e7001c02be70712e70a1b01d82be507cf029f816d07b801f204c2a320a8c0187148e0a1a81f781c60a48069c4801d7c077a81c7a071d02a2c0a3d81b698ed0ac10769e16a50e8107df02bc5b05bdf9801d88481073c41c21f290a81070268070b000af8090a195086e42c100b4325041f712cb80286506f00a4325042aaf07cd029f007f901eb8076c1aae1d724ec10758c1d6106e8c5a028bf632066fd1bda8c1ceb073a429255370a6f449ddb290a8175ca43a05db2d0e8106ce56ec2a2006acd6f06906b418730a2b0d956e8014010840c10aedcae41f2e0a7a84fc1eb20a4d8292a071a1a3ef5e0066e83c98b4025040416ac5b86ab5310a3fc5d9ab56e42ba333f3f5360865b91b05dc0013507bb41da7071943bc02b507bb829e24f10c4e41eec65a942a04296d0a3d44ec19bd06fcc1b3600acc28380828ec1730797fa074902b26079e01eb07bf7bd06106500ac8283706107afc80a6fc2b312518c37210a011062205fe853942b0428b106aa00321904106e859d05c43e41cbc07fa12b1da401a42ae0a0cdd06bac02990841066b9d94aac292a074813018d85d8ab01eb90a95428042b2a0098547050ec2aa107a8c29ab201c3d072a5be8036a1d01)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x418bc3f4658421a04aa07c01b26009a82bb41a9070e81cbc6341666f90a190292e0aaf018c18ba72306df9c8018a7001fbd1b9162659210a051a0a8c00a7ac2bab2c3141fbb1e40a5ad94e482c1006f41f3f653940b04296800d6fe1f20a9c429e726476d0a584a7670adc4283f1e8182b360adbcab42ba7142967074ac28a90a49ea12e42c106bf41d245b522306da8021500416720d7540804023219d8c2b6d0a78c2a6d0a0ec790036a18410acc42ba20d75308042b692a70a69419fb653910b053946f59b52aa992e46c10a3fd4c41af60029be0a9a028361bf0adc81efa06bd829a20ad982b68070b003721d8100dc763041cfc2f00689019f613117f73f7e600293f0a7cc8e08b429f90a7940210c8416ad0a5981cac062b07846f06e47f42bac0ae9028360a588b8c7302b2906a9ce891ec035d8d010a0dcd9035d0c6010a8c06f018fa132064b50e1886817f06320aaac80a0b41aef0c1c25073bc1c2d067841cf73a70678fe59486410089c1ca71f80a4f4747600da761042b231b30adc829780add1cd00371d58100dc746041d602e10d754280401af0a9f85061b11cce80e8c1c2676e001b29074ec1bfd0a4d400718b5dba52c106cc4dd000a8d82a7a2eb07d81adc6b82b760a7f01dbc06ec028ec1710619c1ee40a1c160af8c29f80a8c82beb0afa4015084c10054211041e03 (cond (Nat.blt j 40) 0x1542761b040245d81f3c1fe07fc07f41cf00a6a9bc5bd429ea0a5f81fee0a5d81e600a2809a02978082ae606681ec41e7a060dc7b0c901c7c0029c80a5d41dad06fa47f41fef1fc073bc29a96f00a5ac297d07fb41e3f0a2fc1ef917526a1fe0aec41f39061ac18a314186a2401d508410618029720618c1afa068bc19bf06ce01a3a061982150c601079d41a3c0619cba01d211f576c767071dd532d8a810098c29730a5e41fe906df41f371f907cc41db71bd071dc1d2b2b476800dc850043901ca02b500d874404b88fec01f607ea82a660a5d81fa807f98287807cb898029702631f70a5e0281c8418b10a1b01e26077e829361f80ab902a7c0054321055bc1a86f81af506880196a06cb02bbf0a1c41b4bd41b6d0a9dc1bb2075a41c73063ed3a9c945d8ee01c697226357270aba5ca81ba33e506384182e3e7066002bb40adf82b7c0a8e03bca07e088f87d029740a5b82b2307f981fa80a2d8287607f901fa669cac7fc50a5b07cc5b0af41de8076901e36073982ba0066dc2a784b66320c2962113d818fa060b4cbcaac2ec1ab300907d0adec2bb30ee0a6dc2a370aabc2b7d1ac07b941a2d1b84f526f1c9c1972a1fe182afe0a2d4287510296b1f216b0779c1da3078d41ce50adfc1cbf0a9dd2d58c7275d8a810a58219324ac1063dc182a32c2a80b806ac0007a6fb0a1982930065 0x16e6193d8406fd41bf006edf61ba52c106ff818ddb6a1281002e89fcf0afd87ac1c7c3061cb36f0acfc2874142c9b8c28a6701c631f52ac73b0a5c08c82bfa33007da028220b0b07b41cae0a2b98c40190c8c15240a7b48cc18266bc1b0066919b9d85cf19bdd901bbd47b47c335061a000b827d342bf41e9071e8a1051f32aa0dce48c028aa7ec0a291a07184296e24db428f20b0a87ac1cac0076420050801bb113606fbdae828ab73f23106eec19a200736b07d901ffe0b627b2c2bf21e7071e080a94218040250c8411ef0b09879c1ca6072a029a22291a2076e81dfe073f01ea00aee01f68073e01cf606fd82aae0a6d82978072b828ac07fe90dc193006eb9bf41baa73a06fb0b941a64775728087421805dd420aac418690f40f5072c4b99342d2f4004061b1ed8297e6f1068ee172d928106d8c187434bd1dd418600050afb07841c72082c221e3072902af47b90a1f08945f81cf807d901cf6073d01cf20a6c81ff80a2a1be41e7c6fd066a0cb0183f0030a5f45f41cf3073c428e70a29c1ff5081e672a20abc46064ac0085f01f622233630a3a01f28061c81e81f400a1e41e0026f26c2282220a68888c297c07fd028e40a2901ff207ed02bb607cf8d0a5e85e81df607bf81e6407d802aa6064a050c18706542109041e801ff073c8297807ad02a82aee066881864060e41afe0e7)) (cond (Nat.blt j 42) 0x41bbd06ff81a77065e81aa5071a488138938dad01a79002c380e62ab6c2c221f91f7072e81ca86124c8851111a41b2208282c2352286a21c1ef86a1003102c3c0b0dda1f8072e4394aa82c211f60729d745222046806c8500a2c419c1c6e0b1c82aa758de81f730a78c1ce12b77660f366723d0b0941e6b2240a5ec1a01865066c01ca923f23c0a78428b928e9c1ef91f106ff41b08e41e730ae75da84a059e803828af5b30aafc2c41e69222076b41da5602bff1f4072955065071b038caa0f407f8ad5d90297950de01f71066063981ced2a16791ae3fc076f42f41c340020a2e85002c33587d01cb50e12a60aff47c81ca34cd387f11901afd319f43230223651920b041ef267b0140afec7c01ca144a079947f8189037407db428ab5af0aaec2b41da90bf2a42cc1fa67b3f86750a907084ac5d8029752370affc184cd418f00b0c47c81cb306806ee49801bf776c0a2cd4a829f31b6072a4d8484f80090a2a96b82aba0ac079907f41da84c2bfa1ef0728100600719cf0be2a328b1f92b073f0a5d08d82bfe334063bcdcc1f6c0a6f02c301f1072c82b610a0902076881921064808fc795dacfdc2999d01c2006ed428b25290a7c86d41ca83601d3dc00b0bd21f0072c42f4a882bf91ee071fcf24a1f846006be4e37207dac29bb072e4abc873e0eb63f0798c7f02b620a1dc2d41802b69 (cond (Nat.blt j 43) 0x41cab067ec027f2e507cf01b6400b6cbe8fcc188a9c2c390ac9c18230ab9c19a80a9ec400954270419a60aba01b7113e865a92b0419a80a7947dc07ca902c360ac9182f7060802ae4066942a783f007f982c720abf850a9b98ea54a810819a30a78caa82ae51f506290007f9162f5742c700abf1a8a1aa5528106490ed01cbb764001fe61019b950bccfb01fe246407ef81b6b06eec2ae200ca64404197f068b10ea54a81068cc2a7a0112f03e907fad1841fbb07fa429350b9210805727c0b0b82c6a0abd82afc009432504c12107bfd8ea50a810094216042e50c6012772760a98a16a506810c1fbd7e106edc60aad54e0025504c106ec4007f84607ecc02a194c1102e550a0106963726f06fa41ce71f623c27f421650b04007ef519c2e50860107df01ae70095423042a7112a16c06698d84a84021484010080b0ec2ae70a0cc8f08bc6e02afd0a8ec1d310098201048a0a841ce2060d01f743a10a0d01fba07eb830a68860819a30ee607b82aae63013f0f71fa006d8aa48e82831074bc60b0e42ae50a8e489c1ce1060cc8b41f733a00a0ce1ea482810a68018ed0b0f9aac894446d0aaa81fac060d028bc072f82bf00a7f088d7ed3952f10981baa0864208046d82a6b071a81ae0069f91a01c2122064a952a040082c350ab84282d0a8d488c6c82bed07385ef41cbb0a6f48a48d82ae7 0x41ffb06fdc1dff0a9cd8074b4187d0aabc2a3f0a584afc1ff70ada4684b94ba42c7b007543305ee018a32e3077f029fe074881e222237a50087544046d82b3b606d41f3b5c18f62ab074ec18f74b00ae942d42f4007a3390a14320a0a0181f0b1c01ff806fd092060a9a029fc7af7b000874360422e1077ec2aab0a9bcb50196558d0020783374300a098719e06bd09f01c3a074e00067067f01dccd90bc28251830a7e5eb42c5d702c6d07fd41f6b74a652a041bf4001f0b842c7310026150c12bb07433342c0a0882a550e0165806c4a307ff5db01df32e006bbdde81c35277074cc00796170b1a01ff006fb018819f70720633310b2b02b380acf99066f82b206870a2a82830074c802a188c10a64218049e09d09d81df2079c82aa20a999cea486812820a7c48c01def7ec2ab2e34402b607ab81df4079b0193a20b6543109040701ccae02c6a164009842704026084c12e84419b640f0b1801fe82ee0cb7538041be30a89419ee0693284210a08c2b35070ac70a7e429eb073bc183907994f89dd01c776f3070bc19253667fa064c418f806ad41ef9754a92b042a3e7e5087543805d0ea4ac1543621b0421d0c6010097e40719880a7fc18d1cc296706a0acbc1eed067e9f8128a98ae42c110ad9ccc1de2a53b92b0419e00ca53180407c1982b2b1fd0085321042a7e065c94e1886812ba))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x432d94a010ad8c282f0a18c1de900a8747041d3a7e97ed4300c1b362419f74fa87da64a049e9c853e80077981d38075c02bbe0aef018e9065aa0f294a81063980371cd0100dc830061f2d92811e93ad075e000a0dc29710a6c428270a0ec70b1cc1d3b075b4a0ad369365060e482f30aa9c2ab5071bc1be40618c1d730b3cc2b3b07e8418ad070ac1cf6182a2f074cc1eab3ac074fc7a021e70aedc1a71064a419280029d486e42c10e574a952a05d32d4a81067b09b4006ce9e85ebcbd40102b82ce10adb4cb91a8abcaac1c622bc2ad0a0d42ae10aeac2b2507decbd4025951c10a0c0b8c282407093f990ca41074073b81e3d0abbc2ab706a98193c069f82bb10a0002902acbc02ca20adc0cccb982a662e71a80a0f08181bfd068ec1e242f82ef068b1dc81c6a08b80ad019803322e60b1e4282106ff41e25074cc1865076dcb902b6f0a994283b06ff01e232ee771117a81b210a9e4ce42cad0a59cb941ffd1a70758c1df73b90729c18316f25e0081e772f012f063f818f9060cc2baf3e502590c4241073bc19418fc063dc18310aeb41cf606c8c007a99dbca981d600030a632e2e20b1d41ffd06fe41e21074bc186118b842bf00a5d42a610a0dc283907f33e0aab42a6d0a8bc2a2107495ed01e7b07cdc1e2523965d5324ac11b51b2139072b0192d0e8001f4cf0290cb0b802c73 (cond (Nat.blt j 46) 0x1072901ce60c297c066d81b3e077d82aa63252a506d88cac1a790b49418a7076a018a45aa06cfd8acc844061c01e2a078c81b65066e41d3732d06d909f400a0ec3a1b0b29c1d6f070ec1da178384e802bad0a6942879548141bf80729c1ce40728c18620a5ec19b506cf42aa53242a406d842077d41a7832a0b49018a60769c18a30dec0186f078a41e3106d9019b8074d8cb01b6327c01a076801861741ca206cf01b600e70b2981d6e070e8380dfc2bac0a9c02a620759818b007de1fac18a5061c41da662406289ebc1e8197c1e8063d5cb89ec1e2a06d881b63074d40641d7f0bf0729439818a17ae62606cf4df81df3069d8ca027b027a06d881b61074d00601d7e0be0729039418a07ad073882baa33232927c754c17edcb400bd37c0e43290b2ec2ba90a9e41dad1e10629418f80a5068b0021949410a9a00219084106c9819e93222af063882b290029be0a1a02e8de43842cf40ae802bbe102b28062f42abc1420abc02ab4076a8291bf5afcbddb841df40030ac9d3075dc50ad9c28630a0cc2c7f0759c2aa3076841d790b9071fc1cbd0a5e5fe4bfc20a8ecc886cc1b6b4818ea72706be018e60af941d7b2a0223520012075e018740aef0c0b8071f81cbc06db0bd41dfe077c9fe029bc061b8ddc019509c10ac9418ba0aae694ae42c107ea82b32075f018b60b1f01d64070d01d74 0x41bbd2f622d1b1001d7b078941e230a2b4287f071f01bbc22c1b0003d0ecc2a7607eb01d7a0ac8876210fb0b4b9bb801d90c010affc2bfd0642108041ab6064a41fb00649cc881e24078881e200a6e028ac0a1b029b60a2a8287c071e41eee065b5bb4196e1f9f954209048ad50aa46c12b522b87ca54a041db93ee003b8eb41a01dae18ccc1e2046f72c0afe850a6b9894cd02cac081d64075b99ec19230a9c019250050ed067076b4eb1cac443037853946e062a82c230a6b4ccccc98913fc2aed2b07300ab9ccfcc2f20afe41a81d02070901caf381b69078841b6d33607694aa0aa41e3f3c187b0040ec066076b0eadca8342f37753836f53772f0ab9829ac332060b11b42bf8064c81dfe331076a83cc2bb80ade82b6872607f8018a8601db20065430054bd3881932063e1ce41abd2b263453232a2018f40a9b5a001cee6ef072c01dba0018c1da90e925932e4a81081cec6ed072b81db80039ce985442b35063a82ae90a1847077dc1842b63076b52f9cd41da54c1fbb0add42beb43cb92a042ae40a6990a4182606de8cb14c4c8c18f307880ab41ea652d42f62f325063bc30aad02a68075b1fed57ff06da2132e4a8152b002b72077e01b7632d06c8c18f5076982bf022e0030acdc025908412e70ab80283c0e9702ca8075c01c3c07689f0e23a10aeb8666906fe41ca806cf41ce5)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x42b6e065f81df03236671c47790a2901da0076a94c00372198172e06591932a4681065a01c610aec8310dbddcc0176698d11078ecdc050b0cc1fef32a12707eb4eb02af10ae2e32e407faccdc4b82bf3072901ff532c07280da829e10adac1ded37a065e4197b320664101d2a0b5842bed3710698163393730b4941dfd1bd5321ab072cc1c600aec661504241f954109042b292eb001962072ac287e077e9dcc058decef42a82d7212a0b4f42be918fa01b7c141c7c36d07098c9826350cde9ff00142a4d884a42d3c0afa153e706dec4071ecdb01ff2201eb207f122078d8e9c1c7c0b5cccbcb8819fd0aba81d30068c4bcc1a30002a0d844a02d3b0af9d410f981b7a0c1c7a36b07fc4707abc2bed3640a6ec4841a3a4a20a89cde4eecdb42cff6332310619c1be80ae84bad8e150a810789818f1064ecdd19f81b300aeb803240a2dc1fef0adcd298047f0a2b0294232a2ec4a372e1f51b92f823d0103753b7098bc63747f63310a29dcd16d00078c0e89fc42ae40b1d11f428b60a333c3c3f05ac4d01d2a72400e9425042d2d07afc4b548c1c741f707aa41a290a7fccf818ec06bd05bcdd690ae42c10b08146108281011e428720750ff3640b3d81bbf0ade86cc1b3a06ca0984db09dc18e900a6240fe0b4c5bc450a9e41d7d111e028b10a2941ef30749430c8743804192b060b0182d 0x4c801da90789806d64dd44f0666418d0102b773ba5be0a6942a37302b7507a9c1ef3069d41ab43b400a87560470b0f0021d44c1074cc193937a1310b6e41ca807aac1d2c0affc1a6c06ad0bc4cdc05c3f616a552810b5bc2aff3b007a8c05502dd61468e0615b90a68050b0d01ab6063d0dd82a320a9541804ed02b710c025950c163807bb01f2e0abb870a0901ef22f8078d91dd0f81b680679c04d935a2ce2477916c8496d8297d00d7635042c3006ac818f037200d7437042a2d0a9b402a550010ada82b70074a81e2e5b7063f818fc071fc02994dc11f80b1a428bd0b6c42c6b0afd40372100137f0b106aa4bc81ea032c078c0b991b02ae8077b0bac187c065f000c907298008d8004d2281faf84a953a04e982b30079d800c293d078842c23369002101ca200f381fa707e8ce8c2b2d079cc008d940182bef008401d6a0080a2d401c28e80060a3cc014292e0040a5ac00c2a3c0060a4fc01d2d40202c230070b0980182c270050b0a00102c290030b1800082dac004cc2d660afc82a5f3a47266823b50a3a81dec0b4882f4cd01ce72fb3270a2a82b660b0b02bae072a828b636373c075d42c380acf89d0079c942c84ac4c8ddc2d290afdc5e98e15078fcdd0ec02af5242c37681ff32e70a6dc1ff907fbc1ca833d32e07ec4facba0cc0cec1ebf07290036a180136d37d0a790197c) (cond (Nat.blt j 50) 0x132e0b0b8df0fd4cd800752029c1e01d82a160a5241ec7065c41d774f30a78c1bf80ade4fe01c20079e41c2206db0ff01b2806d9e152e4ec10b1a81ab206ba0ddd7b01e6a7fc064f5899d7218a8173e00c282901d428854cd072382941f418a7782073a41d740a780fd41bff06da42c7606be818b24f0062d0ce81da12fd00948291d0b0fcbec0089073c002828429bb0090b6b80241f41c0ccc0202db800807e0abec02109401d0ec0210b401d0b4018f9c014fa4010fd00101c819aa12e4ec100207ad4007206506a06907006d06206f06606c0600730acc02b2c0ac881e264a257f07ef82838062c419b90b19819b64ff3a807ac02a640a6c81ae806499284c4a432c079a824ab47206df019fb001cc1bc1a01a41901b01b8195f072078942b2b57e066e13f82b2107ef42c65062c019b507abc29b106b9c19252ccac1aae0aa8c2b770adb41f25068ec1935072d828f50b0b4c8c0081eb800206f37e001bcd3e3082d680b5982bbe0ae89127807bf11d42d6a33401806e06606106406b78c3e25e60a6b450afac1ea907a8c1e6b079c4b98cd5fa40371d9c17e2079b00361d0817257ab062a8dbc2afb06ab41a7b0086321041a790b0f82db20140607990665dd2178829a92850ac8c2af9077f42d6d07ed418ad066b42c3d37f06afc1e3f063f41a3200da73204037210810b0d40361cc81 0x401c3180194c0c10070c1c50614c2810060790bb06be80182e33006480218c0c10060e0074b40190e80182cb8006241caa0ee42c10053c292900420292a003201d800c2af000306c481aff0030ad0ba061ec0082e4efc01467740060b1c40210e401d0bc01c2a8182c0060b59c0182d02ad6c0019f00a8640040141801aae0040a80a70af5ab0030ade40082bb60021400aa07d3d15829ec3f53e8061ae106482c10a2ec31d04201018681d029c1f42a81cca34807a6d718ddd1f01ef30d18d8981cee5fb06ac82ca50afe42dfd0b1945dc01d8858106f981af9))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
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
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2750 : CC8.value h 2750 = h 10 11 14 := CC8.value_turn h 10 11 14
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
        exists_eq_left, v2765, v1930]
      cases h 10 12 13 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2750]
      cases h 10 11 14 <;> decide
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
