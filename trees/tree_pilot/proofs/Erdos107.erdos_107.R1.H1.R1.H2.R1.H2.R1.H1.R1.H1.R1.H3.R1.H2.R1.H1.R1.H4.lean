import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,true)],[(3021,true)],[(1400,false),(2749,false)],[(1400,false)],[(598,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001fc03f72c01004f803b6e941001ec0372e981001e40372e901001dc0372e88100000017c100edc9304013300edb9704013100edb9504012f00edb930402803f6e10100800fdb820403403b2e08100b06600dcb8404008600806300dcb8204018032ea14101200db98004040000027c100cb9800403c02ea5d8100d00ba973040580372d9010028003ae5881001f8036e5901001f002ea598100b07a00b9865040601e002e5d9410019c02a1d9410019402a1d8c10018c02a1d841001852009876504000000af040372d501001b80361d4c1001b002e1d441001a802a1d4c1001a002a1d441001985009875504008b0018c000007c1009875304006700d765404006500b765404006300a765404006100976540405402e5918101300b9642040000000f04021d914101100875470403c021d514101400765460404801d9510101000765420401002e58d810000001bc100b963204000000cf04021d4d4100600765360401001d94d010000000bc100765320406002d948c101600a652504050029948c101200a6521040400259494100e0096523040300195098100a006542404020019508410060065324040100194c84100000037c1006521304048024c848101000932100403801cc850100c007321004028010c8501008004321204018010c84010040032102040000008f0400001fc1 0x40163edc2109040060cb921090401e0987210904023f96521090401730fecb880401711ac0fdcb880401aa0dcba880401650fed98804016a0fec988040203faa62010060eca98804010372a62010000000fc10dba98804017b0dcba7804013e1790dcb8780401770dcba680401e11750dcb9680401381730dcb8680401710dcba58040086840085c8013216d0dcb85804016b0dcb6580401bf0ed76580400c4e802e61081004a8594372e12010058c372dd201003f03721d201004fc372d9201006a436e59201004ec372d5201006bc35d95201006b429d95201004d4372e8e0100312600b98320400f61310dcb83804012f0dcb7380400e80dc873804012b0dcb6380401750db96380400e20dc86380401250dcb5380400be0dc85380401770a765380400ff0dcb43804017307654380400fb0dcb4280400f90dcb7180401630db961804016b076541804016907653180401b30b932180401b10a932180401af0d832180401ad0a832180401ab0a732180401a908732180401a70d632180401a508632180401a307632180401a10b5321804017f085321804017d075321804017b0a4321804017908432180401770743218040175054321804012707654080401250765308040123076510804016d0a3210804016b0832108040169073210804016704321080404003fb71410058803fb6c41) (cond (Nat.blt j 3) 0x100cecbea61d50a4100b9e61950a4100ea7fb6cca41009cfb728ca4100e97b6e8ca41009bfb724ca4100e87b6e4ca41005abf2e4ca41005a3b2e4ca4100defb6d8ca4100bd4b9a61d8ca410058b2e54ca4100c8cb8a61d4ca4100abe6194ca41004f32e50ca4100af261d0ca4100aa66190ca41008dffb72464100da7b6ea464100d9fb6e50641004c3f2e50641004bbb2e5064100d87b6d90641004abb2e4c641009e66190c6410089ffb70864100ce7fb6c864100cdfb6e8864100887b724864100ccfb6e48641003f3f2e48641003ebb2e48641007e7b7188641003db2e54864100bdf2d94864100bd72994864100bcee994864100bc7e594864100bbfa594864100bb72594864100baea594864100ba48de61948641003932e5086410099261d0864100787fb724241002fbfb2e424100bc7b6ea424100bbfb6e50241002e3b2e50241002db2e55024100ba7b6e4c241002cbb2e4c241009cc8ca61d4c241006bffb70824100b87fb6c8241006afb728824100af7b6e882410069fb724824100ae7b6e482410028bf2e4824100283b2e4824100acfb6d48241001f32e548241009f72d948241009efa5948241009e725948241009dea5948241009d478e61948241001c32e508241001bb2e4c8241005b7fb704241005afb7244241001a3b2e442410019b2e504241001932e4c4241 (cond (Nat.blt j 4) 0x1012c594aa42c1012bd94a502c1012b594a4c2c1010aa1ce482c100ad210e482c10129d94a442c1010921e50c2810108a1e508281010821e50428101198c5d94281012bffb6ea641012b7b6e9d641012affb6e924100dd7fb7252410129ffb6e5241009c3fb2e52410128fb6ea524101287fb6d9241009c7b2dd5241011f7fb6e4e410099bfb2e4e41011e7b6ea4e41009a3b2dd8e410099d1d7b6dd4e4101087b61d4e41008f3b2e50e4100facef261d90e41008e32e550e4100fe4ee261d50e4100e9661950e410119ffb6e8a4100cc7fb724a410118ffb6e4a41008b3fb2e4a4100cafb72a4a41010f7b6ea4a41010effb6d4a4100c97b7294a41010dfb6e94a4100c87b7254a41010cfb6e54a41007f3f2e54a41007ebb2e54a41007ffb2dd4a4100fe7fb194a4100fdffad94a4100fd509fb6d94a4100fcff2d94a4100fc7b2d94a4100fbffa994a4100fb7b6994a4100fafb2994a4100fa72e994a4100f9ffa594a4100f97b6594a4100f8ff2594a4100f87b2594a4100eff72594a4100ef7ea594a4100eefaa594a4100ee72a594a4100edfb6194a4100ed7b2194a4100ecc6cbae194a4100ec6ea194a4100f87fb6d0a4100aafb7290a4100ef7b6e90a4100a9fb7250a4100ee7b6e50a410068bf2e50a4100683b2e50a4100ecfb6d90a4100cb4bfa61d90a41005eb2e550a41 0x100efa1d2e4ac100fa2152e4ac100eea1cee4ac100f9214ee4ac100faa10ee4ac100ed21d2d4ac1016e6996d0ac1016dceda196d0ac100eea14ed0ac100eb21ee90a81016c596e90a8100ea21ee50a81016b596e50a8100fb20ee50a8100e8a1ed90a8100fa20ed90a8100f9a0ed50a81014c61daa4ac1015861d6a4ac1015fe196a4ac1015f659690ac1015ee5968cac1015e596a50a81014953da1da50ac1014d53d21d650ac1015cd38619650ac1013c21ce50ac1014bd3ba1d64cac1015b52ee1964cac1015ad94b246c100d9ae53086c100db2152e46c100e9a0ed9468100cf21ee9068100e8a0ed9068100e820ed5068100daa12d8c68100cd21ed4c68100cca1ee4868100d9212e4868100dda0ee4868100dd20ed8868100cfa12d4868100dc20ed4868101580c9a1ecc8681014f9d2cc8681014a594aa46c1014ea128c8681014e1d28c8681014d9528c86810148594a506c1011b61924c6c1012f51f21d6486c1011a6196486c1011e21d2486c101196192486c1011c2152486c1011ca1ce486c1010fe18e486c1011aa14e486c100be210e486c1011aa1e50c681011a21e50868100c9a0e508681013e11921e4c8681013d9964c8681013d0bb2124c8681013c9d24c8681013c1524c8681012890dd9468100adae4b042c100ad2e47042c100aba1ee48281011ce1d6a42c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x53ca1ee55281013c21ed9528101a8e1daa52c101ace1d6a52c101c8f6e7b0ec1019821f72ce81018fa9372ce81018f21372ce81019dd38a1dae8ec101a9d3821d6e8ec1012fa1d2e8ec1019c52f21dae4ec101a852ea1d6e4ec1012fa196e4ec1012da1d2e4ec1012d21d2d8ec1019d92ca1ee58e81019d139212e58e81012ba1ee94e810138212e94e81012aa1ee54e81012ba1ae54e81012ea12e54e81012921ed94e81012da12d94e81012821ee90e81011fa1ee50e81011f21ed90e81011ea1ed50e81018b61daa4ec1018f61d6a4ec1017a619254ec10189d7e21da50ec1018dd7da1d650ec10178e19650ec101a976e7b0ac1019c6d97b0ac1019be597b0ac1019ff6e7a8ac1019f76dba8ac1019a7197a8ac10159771ba4ac1019df6dba4ac1019d76d7a4ac101987597a4ac1018ff197a4ac1018f6997a4ac1014e772790ac1019af6db90ac1019a76d790ac1018d719790ac1018ce59790ac1018c619770ac1018be1976cac1015fa0f72ca81018ad976e8a81018a5976e4a810189d976d0a810108ae5728ac10188ed9728ac10188659728ac1017fed9724ac1017f6d9710ac1017ee99710ac1017e659710ac1017dd97290a81017d597250a8101684fb21dae8ac1016c4faa1d6e8ac1017bcfba196e8ac100fea10ee8ac1016acf921d6e4ac1017a6996e4ac10179cf9a196e4ac1 (cond (Nat.blt j 7) 0x100183bdbae96b04062a060e76dfa5ac1018a32dfa5ac101ec761fa5ac101ebf21fa5ac1001831dbeca6a040060bf6fb25a8101ea61fb25a8101edb63ae5a8101ed35fae5a8101e8ea1f65ac101d92a372da8101d897d2df72da8101d829f72da8101cf9dee1f72da8101de61f729a8101dde1f6e9a8101dd61f725a8101e8aa36e5a8101e829f6e5a8101df9dbe1f6e5a8101db6a1f25ac101dae1f2a5a8101de1da6a1ee5ac101d9d6ca1eea5a8101fa76eba56c101dd61fb2568101c92a372d68101c8a9f72d68101c81dbe1f72d68101bfa1b72d68101dae1f6e968101da61f72568101d9e1f71968101d961f6d968101d8e1f29968101d86a1ee56c101cfd5e21eea568101cf55da1ee996810046f900975270400dda8009dac073473757087b965a04053bdc9fe4b040570cb9fe4b0407a3edbfc4b0407a1edbfa4b04056acb9fa4b040669edcf94b04077bedbf94b040779db9ec4b040663dc9ea4b040775db9ea4b04053ecb9ea4b04063ddcae94b04076fdbae94b04076ddb7e94b04076bdb6e94b040769db5e94b0406f5875e94b0406a487dcb4a0406a276dcb4a0406a065dcb4a0406ed526875ba4b04052a865ba4b0406b7522876b94b0406e7520875b94b040524865b94b0406e34fc875b64b0404fa87ba94a0404f887ba64a0406ba4f687b964a0404f487ba54a040 0x40060bc5cc02e5cc811e21b45b85663e8739421a05ced4868140ac1800dc4c5631bf01ba5fa81a84d83e01ad3d1f78891dec40b013e06d0a86538048e418c3ea1ce01005ac3d53c599d7cc1a5e908e48dea2d94e810a87318055e96510904014c404154210c42013ae11388da1bad4e9d2d94e811b52001d509011e42801632a75eb0ed4e912b0075214041d484201437521a0401d440810a87438042a1c42011b71bd00e964507a5950a410cfa41d50860152e1aa03a5084241fe4210906d7250a8113801ced946813666ed0a83108052bcc5d48281004c1ab04c402e194414aa00b9536054efb2d4ca413e23e073b0a86518043ea1c60146022ca8fe96a043f6dd201009432305d2d9468173d0a8741807a5950e411a600494c34edd4c46ec6e5cc880ad00ecb65052a87c3a594ca41ec65329069ffa5a81063a7dc65a043e9d4e01003f9fe5b94029d8d011dbf082b35f1003f18f92c98d82b29f725a810fd8718043f61ce017f46e03ab5251af00a75340429d4c2016f6653920b04ab17a80631dcafe9b040061efb6ff26c1001879edbfa9b040662ecbfa9b040061d76ebb26c101ddfb7f2e281018d3b7ea628101dcf6bb2e28101ce7b73e5ac100186bedbf96b0407e587fea6a0405fbdcfe96a0407e1d87ec6b0407bfc87eb6b040632061876dfa9ac1018c32dfa9ac101ee761fa9ac1)) (cond (Nat.blt j 9) 0x13b1060f83903980d86e94b07617a52c10a86438043f614e01643920b04ebdbac01f51f6061c9cc15c1cd96a018610feda78043fb6a2010fdba88045d43e029870fa0fd8748043e9290ae17f8aa0a98ab1ffc3d41825fe95329045e72dba56c12702bc5132e65e42602e20a7543807fa50ca411b406e0018a9061bc7b55f44f439002e5d0810fdb7180403721c811b217413e5700fed838043fb61201489c0ad11065982a1c860130182811fd02ea594c8241181adf71b320a050bc2a401e42e427a4fc5f06a62343ac47c421930b042f42a898d9524cac100780784ab5753b2a700b953105fa5d2d4c681653942b042e16c81948f89e08b8295fc41a25950ca412b3006e06f0025cc841873c92b05799aa18b89c039507e70ad3f671b530a041f40064d10f0db98c801b716153d17f5671270ae0fdb738043f6dca01063a82a1cc2017b506c0fe87380402a1cd017bf00753020402dcc841007531205eb0288be43f6d4e01201c41a994e442c10b896531090594e486c16b767f743b91b05d0ee4ac10647ec2353b2cfa4ac1004c54b45bc7ac89c20023a833261881688c00695340b5ff3371a59508641fe9421905ced50a81cb5e94b04073b421a041d084201cb4e92b07fa484241005ec025084c1654921b04181ced50681ecb5429040060c85d8519cee50a81cbe942a056e8fa8550ad1c (cond (Nat.blt j 10) 0x116f3750075200045a01d50820116e062a02e9c8201e964209045b85bdce990a812a6063a7c942a0407be00fdca5058b58ad94ea4ac14ee47e654a92b048ac03f6990113e1650fed878043f594e0116500ed86507597a52c1009e45d1952a4ec11c9c8027627727546b46d064ddee58b5ec57c49b5ed6e9f25ac122e0feca88041860597ecbd42908948857a58842e995201ecba629072eba5ac100e965505db5be45bc4c4cfe1e994e81e9621090418a0061c3a550ca411dd2994e81437621a043729d201126eca7329044e42e9cc6010021d0c6010ba7438050c5482c1a7c954a0421cc42010dca73805ce98868101ff47a8032e994106e63ba62a04be019a3061c7b2e94a41543a92b04ae0023a7755b50fea878043f6a1e0100eda8704d061946399916f87886f019cad8bc8186b157e0fa0c0fd864805cac1963060899cc1d90c201543920b0402332342418610095321058fd6e5fc002e58c01065a818393c39bb618ca41653b92b042a18c6017236a9631920b042912010c49fd88402e25626381334be008adde9e9402ea1c0100ba7570402e9944100ba87205da56f5d8421b717b0bd01e84899e8c1979ecb6329058e43d83f6196014c4b09f8a90b80bc01837122067068da8e96b057dc02a195812722f40a85438041d50c2010754318044e943109041d4c42010736773b3 0x127e67a1b01821d0c201435210a04036f3aba95432904192300bb4bbea58842417ee062e4186b36e3ba1aa0a80aa0ac1bb2e596886c1cb6ea2b07fa88424100183d2e9060919c88d0186f0628c1a2b062d4182c00ecb910402a549414be2e000eba9105dfdc9d7dc03faa5415ac534062fcef8f80699bc818ed063cd886a42c10a606666b3b11a136507f0a10a373b621a047cb6e92b045a00060d41967060f418312e2064f9ff0182667e2a01cf00fdba404c064c9de5c858b57c4d0bb4b7062e8ee4eec19b06ed063a018ee5bd1418ac06b0a21ed66767136123107012c1b82bb00ba732041856994b8eb05f06801e83e1d0e0107b1ff07d3f973a921a0458c0060c0af41962060b080b7060859e49ed7b4edc18ea5e33616294b37755a16fd064b8032ea4417f618ad96894a92e9e545f068c695086a42c1a65e94b072eba52c11f947d0f87208040064f018322b728036ea14100ba8520419a45b106499fdd9adfbc1dcb064318ed995ec5cf4fe46ccd17b3a11e1385d4f17c062d90445f85fd22b70744c02b37f02b47f8670272064c1fb98b9fd99a9407a065d019722aa26c7f20e20607fb2ea4241ecba91907b2ea4a41ecba93907b2ea52415734a74a5062a0e9cea4ccc2b1aec18b6062f19009654504d0dca65804a9c032e99c1ecba64905abadc96a058c1e99cc8fb86a2597a52c1)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x5d947edebd6fc8a4032e514113f1300da87080436a1c60100ba767058e57cfb2d0824122e5224a60da6538076bfb1a810019fd1f04d0b402d94c81db6fe4b046b07dc192273b520a047bb2d790ac1227036bfa5a8127d123a8dc65a040339061c6590842412210075212072dba52c11705240018b006290cd4187f0a8066f029829c2844bd0bcee41a240658bb2e9d6410dba7380430dba658043d02a0385ae07e08c0ff82b019330ae0af0018a0066e04ac187b0a242b064f828ced428549c2801fdafd4bc2cd5fc2c8036e99011f71f00db6538047e01d53d41dc032e5dee94a2596a52c12cc6b5346fc19622773771ed0639829c7d0e3cd8d01b93ff064b800629c187b32c0619819aa066a0197500feb86044d81a803fb684100feba40403fae98106800fcba20403eea141072120067d5888e0096543049066f4bf4b8cbfc02a551417b04fea96542906a5950e416aaecba429046cc193626b36b1e1062e81ec7a3fa908241a94210904cd40250c9411aa3f0063fc0061c0bf4183f5418375ded5cf59a58b588d84f30a53a16ad064c89b42b05a0bdd3ec1fd5ac1dc7906f7fa50824106206400a432505cee90a813ea063ec02f9060cc400a96530429429eebaa5a816a74802f52f606384183067067e260062bc187b5cd0662ee2b47a24f2ecba32904e9419220e3a96532905c804123 0x106a3381a900dba750419fe06d06bc01889060ad4fc1bc80700619ffb2d4a41064f550ee4ac1065e9952e4ac1275f94210905086e42c1ecbf94b0419780018f90648cea868419818245380686d3888bd3070065d448882732710018fc065f81ae3688c179c9c0032e4941061f1bc3b2c842415495298ec86c14837298e01065c2997252c1ec654290418418803a1065dc1abc7286fc326236766532dafeb8a0418757fb6e9721dafec8a04b99d88193b06585199898e0763108040063b4df41aef16c7aa06594c9819731756f81660fda748043f69ce01320a7b954a069d2e4ec1a7b953a048b54a45b4186d7f306590714600ddcde01ae91667a4065b5bc836a1d2010da87380513f443043c066a44a4499c1fb543921b056cc1d0c4201061a14c6482c10018e1063acdc418e53726f806890a1693830095421055d55cd4ec3ac8e0894a7b767538bd579d4bc4e48c4f4034b337523b0018e3062fc18e9370069f9db0f90f819e8416422225ed9d91aa19d0182c064a459d7991c18e0c230065f46cc890341bd8bd0513828dd19936bf2da8130d52d0019b3066d418c036c36d3b76e73633f1062ac2fc1b4cad59c036b3bc6a446c065e44e9de11a819733b66e6064a44ec33623f0062a82f81b0caa58e90ac10018bd36a062e418e33ba73e6a246a065dc6b419fc0dc6538041a7713d1fd2ed) (cond (Nat.blt j 14) 0x1963a20b0539c3618c20100ff12c41a2477768fcc193b202c1e8c19ba1bf00ba63204fd82b453ba16e16a16b16c63a942a059a57c4aec317d0e71752e2dbafe9b043fc58058978003f877f77358fbc19371bb3f34af0689823b716917a0c1aab0b11019ec06790600fdcfe12b81a2577254fb819360ddf81aaa7b4125064f02c036194e010ea067a819e21003f6fecba9904c9cecdebc03f3065b4fd12a81a214a877a065f41af520197937e76e1cfb0ec8491ec048488c361d0e01064dc19e82801d90c0174b953a053fea590ca41953a21b041a321250019673ed4a2067d5da0b3e4064b1dd06c0fa01b311b200cb76504197200cba750402e9d08137513a13b6395e11ac2abd8fec6a0763f2da81521cbafe9b049b5d2a4868154a921a04361d060146100f91da81d4f106b0da037f047a47c067c42a1952012261b42dedc18b7060f479492392879c03e26765ec2b600f84efc57ed6ef0096321059d19c97a81a25067941ecad003fb6881eda8639040064b019363bd206d01e5d8c1a6f06e473a65b93b0419e91ff1ad7b0062c0183672465b943a048c46fd0c6482c11bc654b93b04371952010da654804ad81d803b573c730067bd9541851f03067dd4e48428156b060bc0064b419233b30649c03b2e54106c90685efdce5649d46d06798189e9de4a5ec9432905cb11e10c01b41a64 (cond (Nat.blt j 15) 0x41a641f1223ecb73290436dcc6010019b3066bc1ae723a386c18d86b9c901ac3cc6c869514f6069b5a0f1067e4212c0671aa43a63e1e11e252c1211ba069841a231652bf2e00019ae066e90fc1ae61ab06cb84b019f81a0067908e4d1af63506a0f21ae1ad00ecba3058068a52f836d952010679081d4a4be47dc57ed3b31ec3b100fec84050d84b403fb60017216a91631f72fbdbfea6a047e15d05f4afc0066b019a8066f8406b808cc71a906417e293b41a604ef069981c8d9763f2de811e2010dc51a7213b41a641b83351e41e6010d874ec0698d000b65420419e23284b50c6941c418c9dcbc7a594c6411b51e31e10019a6066890cc44e906980d06bac1ae100cba9404197c3f042c22975fb84fc1a77065d8495ee84f52c8df003fb6081066d8df4bb5f0019a342f4302819ad0e100ecb93041aa57e17a906cfc183b73d061e48ac7f41a286e3069d01a36068c836d9460176052c4bc00db6370419b2009431304036e8c4132406ebcbc89a819fe4ab325087410805080eb1054c82810659c8dbb68c82411796243e60019a006b8d09909de85eb5b3b1067d802e5c4810633fc065905060c87d019ff6b8068cc5dc361c42014b53e3719320a072e8c82415ff01085ea0eb1df1f3f806580d0699c6981ae0066fc1b344b8068bc65fa5aa060e1f885cbb2e88241068e8fe4efe54e882c1 0x4f24c84047b063d589c7b81b14c41aa824af98066e50dc1d419f812c53506ab8afc233363157106af0c9458cd88047a06b53006a9cdb54d01aad2be00b5430041a6212a2ab063cd8ac1cc19f61fe594ca41ecbf96b044a8dd4ae8e068c14066d50cc19e406fccb829cee4ac1068c4484fb03dc3ee9f6d9681dbfe96a04bd4bc4bc8bccbd002819f8068b10066c50bc1b44914fc4d0cbccac1a363364f3099d57fcbe418ed001b2e067b51c81b0f066c10b89067dccb8cd53c8ca41a6f133068d54f8c9cafcd8cc981a2b321068948368101aaf739210a04cc418eb6e7623062dcbd18f4bb8bbe8ed50a812f0001b2b0678819ea46f0693019ad42b1819f432b3324ef3603230bd060954ec3e88130068c8c9c1a282fe1200610669cc832d7a4ac11322f373b921a04bcee7a50a812fc3340019be067991ac1948066a509c2067c0c9ccb93ad394cf0bfc2e418215370f6104b01a2e2b8068903f01967063cd6bccc0cc44b8cacccccc80066f419e50679019b946a1c19a84266d4801a7706433b0fb0b806080032dd5417e53bb0659418f15ad3673295375352fd3203210f4338a8dc96a04c8ccd8bf8ca5ac0036e1c410750db74380539b2dfa52c132b32d32c0019bf066cd1911892553e81a71781aeb06f1b41b023e0f763a06ccc4c453b67f4063b0d881acc904d94c04d44c8036e9d011f5))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x4f9c19af013801aef06bc4032d94411285ad5ef068b53c62b04fea936d4e811400c19f600206cec0068d52e82d0eac1a370ab57006b9c1dc19f8476071068fc1a0ee018cbd41901aff16d103e14e81f8298ed0df459019c1a677262b83ad0feda4804beccbc193333106bf0290c820133d562331012dc2c41a340a856d06b90194180184ed41d019f5473068905a15381931663099b41881a7216242d13813c47d2e970bec19ef06be804b6502c01a330a756c06b8c191f0603b4073067d11c81a2356a06af4ac81af706ad4efd1f022fa06ba55c84f45801a3d13a42c137001a284b507206c901a2c0a656b06b88c064be94ee4ac10dca53804590184bd819f146f63f2260ad068c05ecde8487b2484241a54c92b059a41a76854c92b04e06dd9968eb4ebceb8aa4ac037150e010da5438051c803699501275172dafec5a04cc7153a4ac1012a881fd07b56006add82ed067067a119819f70a40689c4ec1bb43203313322fc0a75318041d908601291bbb2d90a413a10da7318069ed90e8153f643921b041ab72a62e80128c1d14e41ab044b99a068a01a3c060067850fc1f44d0dd823292e333b012881f019ff07353806abd02cc1353a0641a277c19e043e133063f18b8837c36512c068a402a1d08100a87440401d504812f73f59654109041ae10ff0a841080419b51216e30a75218048 (cond (Nat.blt j 18) 0x11b706300e3d47ba001e91b41b265e90d3945c8600b9325041a66001aa053053132b0629c1939067c5f9dce5fadfed6bea2e5528142a0b4417520a0405e4065881c6a06afc1b21070e85b45b01938064d81a3400b932305384494ce4c463064b5eb492c0069ec1cd4a11981b3f06dbcc8c1aff070e0dc8e3380eda738043b69d2010b5ba73209069ceccac11afa74b53b041a3b061b41927064c52e50f4595d2a18e817a27ac06d8460718819ea064ea1976cec10053100043f03b619201068cc1d90420177a001c3906cb868c1937cb53109041af5001a6e4fb4fe0644ff36506cc16fc1b3206d88be41ab04a74b3061d419275e95b55b35b9a84b93b041b253f80fa87480476b3067b419736217a128432117f0a7310804dc8aa7db63a057a4187d013e81b271a82ed06bbf2d94ca414240bd417530a04192607c732001a66069e93ddc06bf81b2406aa12ad1fc1b2606ca01b3a2f100ba84704d8ceb8d9801d8c4811419e55f9060ed083fb0842417178ad8f086c1a4db63a04187401184706c81a844bcf9c30a5a4b921a04824006a8128d1dc1afe06cc8a37462340936d8f24ac12cff16a8fed6a0693594e81622013ac1b2e0688c1afa37ca4b521a06936dce810eda41804006ca802484141069dd1e91b81af506bdc7116d002d94c0163d27f248424130fc804e3c9653090594f24ac1 0x41bb9009521305524842812af07118057e57f063d5ce59a419f51eb3f506ee0006bb55f55f81b2f532063d01ceb005432104ddc1b68201a27063c954329041bb506dc57e81b50fc60caad0f02a10c201727665067c479c05780bf52ec962109041aab0a6a76dc2b059f0cb5cc85015dc0325954122597086c163f060c42a10c601002e95cc2e15c81b2406ed81ba4192b4185606e801c270648cc8d9ed1c41be900fec950403fb654100ec952041f41b6537c953c21b0548d8e418e5001abd06b842cc1ba106ec4da01bf506d841c7a0eda87804036a1c8100da874047d4899795895ff4032e4cc1065d19069c3fb24ca41edfcbaa041a7c2ec7e60da7418045065ec4fc199f9c36a19201064b0621392593086c1b93ec2b041c4006ac8cf4ce81b700819294005620d8654805d2194e81d8ec96a045001aad0a553d53e06e841a7606dbc1b7133833506bbd1e1306cf4c071d81b6b0075326041b6432b253853bc19655f71e4060437061510cc60e17a314f881bd9c41b760db5308072594ca41b53c92b0518019ae004779014e0a417320a041a31372625014d41ed4d81b67062b18801c6e06cf57d81b6506de4187c068998e81f9d06333a1b83ac064624065062e0006ac14d01e81b62071b41b6606da01b7806b985cd099b94196b062dc1a6906ca82312f53a5b062ac1a256395ff1e3062)) (cond (Nat.blt j 20) 0x54a53074e94067fc1bbacb54329041d3b0723e506dfc02e54841064cc193b06eb01b785a157fa8db54a0438c8aae9d0ca4106bb41a79068841c24241963067f5484773373186db54a041ab2068e81ab03f200b92030402e484c1b53c20b045921b6d4e812733b83b9001bb0073c43b618e010e26e03af18bcce801af8266061a80074c019c19f906ee01a71064a41bae073bc36e552010db9538061b6e56810c1ab24f60be067f0eac1d90c6012ee26b06bcc006ea41cea3aa26c3a906426b068a818680bc068d93d0006cb16f04896f41d2800643210419ec074a49b00250c8417ced41b6c06bec3fb68e011223e656256e064c019e27538003b72441068065a54a52159e6ea10ca417726a206bb01aa86bc06188394342e2666a623a0a431080419390e50e60019ea06eacee82f82f58d92c0006c916d16d41aed064acebc1ba01c1ae906a9424050bd06ea805b4060b8185a260632477061c10dd44281651920b04006c80eac4c82899ac02550d4123c23e23d001afe3a906de81ba273b1dc9c1aa90688c1a7d7ed7f1473144c0280021d0541541920b0401d0408101800a843404d991e0006be0e8d8a4446c591a8006bdd69d6a018fe073d4c066f0e881d2e06f94eb28f6dca81246067f419fb7336ff627a8b654a051a4c3fe437520a050dc8428106ca41874b72c91b041aad016841b6d (cond (Nat.blt j 21) 0x5b99ac818ee00a9323072ea4ca41068d81b7c005d98c18c4e5ed06dbc1c683c1aef404071d01c6408b6e3301b7b5ef068d4182d018bc5d419a65e606eec19a806efc1d3c26c1050076412055945196bc3ad013c018b419a45e406ee419a606ef41d79073068f8623c0ed8748040361d08123b5620fed74804bd7ec96a040628629065fc1bb4071801ae777b5e506d9c1bf4074d61e99528187a954a041d6acba9529041b705e4065e019e42376a206db8fc550e882c106bbc006dcc1b7d62316906fbc1d30075bc1d713fb3fe2e0072ac2c82a01a41a34502e02e4ab8abcaf99f9b89024032e5441065ec1afb06a841a35fec9529042ece985067a03883916832590ca41b95ec2b04fac188cbcef04b4a8a58f086c1001be9074a836a18e010b86f93e87ccb0ee41b3127f0628c0163068d99f01d690a00728c1be767a6e2109266ba65329041a7f06fc06068dc2d819e10bbd8ecb6a04df82cc1aec069c8aa0a98a9c006db17e44f81be407e0a400cb923041d6507c071fc1a78120065f01bed0b137c0c1a340b3066f82e02ebfb24864118a8ca94a90006f841d223e160c94a881b2a017d04f17d44e99d41be019e8c18b767323f07adaecb6a041fddb36bb25a81fec92090401385f05f107f52b54300b952505e81ea88b95d16893f819a41a9068b8189ff01a7623952c001b3e1365ee07d 0x59b81bf0075fc1cbf7687627accba7539041ab973700ba72204029d08412c1bf900dba9606a76e9e810660a800a97420402a550810658c1c4a88a8ffb0c8241ba4c32b06e970cac10dba418050694828101a941aa9066d418a1663001c77064f94081cb173477e06aa01c80075dc7a1a8c025d51c1009654004700a97430402a5d18100a9645058f0036ea5415b1067a41b6d12c068b52b57ad8f59ddd84ff94ea48281072d4067b1e206ebc1c2a071b81cb218adc1bc1c0ad419e7673639ca9532907ea54ca41954a20b04e941be05b076606d881b9fb35fb2da81006ec1baa62c073b81b667a077a0ea1a326d954c21b04abd98c19e10bd66d124ea9532906552886c100fea9404ea0007190192b06e958b41baf070881bbb06076b071f8c2840989d806d849a0394006500d87440440019b46242aa0622a85a4fcba92904006ff47141d780624a5117e8aa0361d02011c01d90081001bec66906fe840dba748041ba6401db3067db2e990a4148a5652a35bb001be906efd9981ba438c88fc419f412c4401aa075c57072c81bad06ebc1ba306fd09fffb2a4a41d7eca6a046cba640906993086c1d7eba6a045b6ea7b0ac1001be163e06df060dba6480402995001067a836e952011844b114006ef58e81b7800ba8420589579f2e94ca4106799d294c68184a653a052b005f106dce1d2a4ec1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4369d0e01da7ec6b0400728498dbf5bf81e6b0631a20ee0fb6ba0e6073a41cf10612c2898c81a6a06dd01bee1ad0fd33906606706ab99b99b1be01e6147f65a921a0596a48281069b81cf1074ddde1ef946a48281092d433a70019b6156d4ea004b32b44b5b7c954a052d81cb173ba51a040326066c81c7b5b1b7c953a0419ed2b501bd1bc81e61178072fc1ce7076b1bb1ac9bb90941ab006e810844cddc81c380054211041d2c073a01b6906f8dff5a069ec025880c10074321058e53081b63427061dd6c406ef6f000a9523041aad070dc1a3f2c1c3506fbd08c1d2a2a596882c1951a20b0442fd066a41c725a8531a20b06df294e810678caac04a42a54a6543a21b06df2952814a607285cee54681008ac021d0d8106ec7fb288241061a0347e27f2f24a0b74ca2b059b52841c7c060dd6c002f2065f81c6757db73ca2b04c5d882812a000bc4cacfd406be843a92b0418677a7068a41ba96b567b2be3ea073d80075e1aedaf002e5c9810ab0b8677072b81e3d073f81cee073b01bef7a50a708742180570f9068801baa7e4009520304814377d09ac59dc198f981bfd072b8fbcbac01fd6b85ec0689059dd069a01cf16264396b2007f002ea55816765ea4e6165001c386b56b4071981c01bf307d06606e6a166307c07e0698cab02805ed7819950694c281068a0ebac954a0406b11f7 0x10ed8718061cea4ac187a921a041dac071fc076907adcfe859dc981ca806d072d32ea50a4107ad02b86b81b7948de0a20506efc024841c1073cdbf990e442c10f90d843080407647210728c1e321e5743921b0589402a5d0011c3f000779dd84a9c01d0c8c10087433042a1bf01c7e072a84ec1ead1e4641e2d073c4a5fb0f26f672c06a984a55b4718fb9d2a54e810f8ba7c65b072e9d4a41cba7329041aba62b2b778073b73a727124074c0885999399bac3d01aaf1250a93320b50a801bd81c780789c1d25074b46ac6fc6b8fa2e9f256c13300f212301cdc9f44d5bd01c7607a94fa01f45f9b0728849c1da5072806f04a01d23074ac1e64285e8f943610c6014f106dcc036191017b612f7b406b9069c6a83e9b90f908d4aca643290592a4c681074a43a03c763b29a810718c8ed2dfb7f2da81069e03b59520165db93a04072e077481c790740ff12c6eb071b41cfa078ec7104a1eb41abd3bb4fb0f3cba9219053e590ea4ac1001db172c27172b17b071a85073dd0e8ce93e1b89be1ae81a7206e88183006ae94e46b0dd90ec8e6e97086c11b743a510a044e08129078001dae26e073d1394c0f91266e50719c036ea001072e41d630052100041c3b3b31667a5069b4182b0633355342344e56b5543c21b041ab443a651a05ce9946810dba43804fc6eb195281ba7c54b041a7f) (cond (Nat.blt j 25) 0x4f073d402ea48c1064e89a869dd981ce827052b26c00a6542046cc5bee9724ac101e9de98b065841f29075e86905dc1dba1730ee064cc1dea072fd1c43bcb8819e70c63e31392790d841080407a40db9208043b01db106ae0183a0db7218049c83c81a3d001d257a272c18193c07794af41d7517f172076d45b8186c73e073805a8309cc0506cc05b4cacaa9b80d980061ac3ac3a8186501e81de1cf849c4b52b41ce6073901db9075d4186e0e2063d003b288c1001d2f1392b9075c44dc3a85947c8dd40074d01d2077d16d17a739072ec59402ea0c81074b41ee90e122007f07398d4c380186600a8431044d81bb2e90ca411330f4181ae00e1f6e928176572716016206c9cdc0590399a9002bd073ec1ce2078a01d2973407b947f04cc4c43b41cb61600bc06b068881ea40699958c1de5073804d53f0312e129749210a04007b8c7e9cc81cb416f06ec01b2442313a424062075ac1901bac23601dd01cf82bc18c172731072cc1e01cbf13d0ba0b9068067fc4a4594183f060d402ea49c107b850906e858c7e01ba80759c1dab078a9ca86ccce07a07d72e8842410f0874a21b041bac1e73ff36e56542087a931a0419ad075981ca12712790622311780614f5060001ce32b5770073072e82d45e45805b5cb01cae078b81d3b071832ea4824117e7251ae0659c7d08bc7e88c43b61ce01 (cond (Nat.blt j 26) 0x14725a64ba5a852f5aa01fa9fac4cc1ce9cba5209055d41f2f0ba721804689d298868100a73210508cb777072d407e606a065c86d878de881d24076e419a007da01e29077e41cfe1b24b012d101df306be8187c061d818e00642b516207cf81aa0074c036e48601cba9309044cc1aae001d667e37419c197d078986cc18ad1e077f074846aca76d093c0aa5b84db0bac37a17737373a7068cda072c5c8475645fc195c1cc4007594c9dde01e3a76c074806a818b01ad064e81b701f17703dbd8e063001d787e07e1201d721be77d17c5af6c1db41b1065065ec1df41ad078901cf9066067073fd3b8a9dafd7f1dfddc5cd5806f9c1caf0ed841805586e9324ec156c5dcb46945e2136e8e811385ee8f24ac174a521a05068c82813b200c85ee81bee076b46dc6a9e065d01ded1a607ce8196a27a06598fd86b85b0784454010c40812ab2a2072cc196f0629c361cc60162d62a001e3b2fe7b76c1967277076a86d069c1971077a868c6ac6f803b66101401df90628019f6ed921090450818a34e26b377372331ebd4d802f9064a0192c1e300dc92105b9c037289417aa073e84e402f87b1074d0bd95067c46b9db45e4196b077d01ce984a521a0419602700768c6801de317c1a41b75bf073b81cfa18187e17b064a01b3e00c921304bb363ae9a812bbebafc9b0418b3d8feb6a0407ab2f0 0x47f86f07fc0075f4dbc1eaf3c1d720fb06880ba0d0c1db57f03f41fc00cb655048b8006098b075c03e41db7061078dc2074f81cb00798d6c41a86fc1c7a6ded90d0007aa81da0075d0182436a060078d87d4a07ab17fc1d6f0f8067ed5c41ef40fe077c13bdb94906de4032548c100c952504aa01d4d80988cc1cc403b1494162fda7ec5b0421b342f0eb6e2001d6f06081ff81ea75fa067d9b81b13c078841e311f0077adeb9ec01bae073f8aa11ab69bb0ac10946e01b86ba0e46ee37a003fd6e12916e93b16f16f80075e04e41dfe078b81d670f007a915a41eec0e5546d97481850ac1c717eb01fec1d71075adff0d841ea35f6075981f76cba93190418f5078a002ea18810ed067c8ae87d41de507c981f651f31e71f407cf41ba8078b49fc0294c8417a7061c56f8a91d0ed1bf2235e400cba55072e9486412b907b52657b334edfc96a05c903b590e0164db92a040077074f41a8e0789078c7c1ebc1d31076f81eff087b0187106e851fc186b2350e701fc1fc41d81a32009621304197d4bb076f0c078881d3b0685b61b71e11ee7ad074bc1ebe076884b41df21c21aa0b906d94342d1a32e306c005116a91f00079d1fbccd0a12b077c01ccb074e41981e20065ec6fc7b1eac1d2d0e8076801dba77f7bd06e8c032594c12736fc06db17ec3c020ef1a76af0b36a93696bd01d0ea4ac1))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x44f41a6232a664069802944269088f9232c073d0007bb81db8061a018693ae239078d02901e7a0cbb8aa0d0670bb00c9651041be606ef01eef662076c84ec1a3e161077e5fe01bfc073c9dd9ca19d4dd45a81a4007788eb01867078c81db12c4e81e7862c22d1a307bb96cc1f3612f53522007c4750e87438055d1881fc01834060a01cba2f5066f82fc1bf642a7ba105906d0594b543910b0588c1d6f73a521a041a7000186343a521a050e948281075e41ce706cc41ea043a210a05df81d6a678ba2c91b060f6e8a81001dac060f4183c07b918dc1da7077b81e281c60e10780b4079b85e4406fd41bb15e852b1f65a00725fb5f79543109050ea486811a9139001839060e8ae81d42f819e609fa81b01d38007ad19c48dbe80076ac1e23078ac1e6f1c1de506080b307a8ae53907a04880060d81da637c07684400ba935041ebd63023107a8c1d7e078841f62062d88bc88c8c01be4079a4a9d389f9018ae2784e312a0e80ad1ea1f30e14e40ba5ba078ad012565dba3a0449400768c1daf060cc1da737937b07aed6801f2362e075f81de3077fc1e2700cba3304c2b306100cb95504032e55c1681dbeba7cb5b05fe2eb254e811f53fb00b95420552e486811e606a851a0706b9d2e48e3f2e8ca41feca329042f46d47e952a4c681087dc1e3d4b70b54b8074e96b81dff06dc03e43ec3e80 (cond (Nat.blt j 29) 0x41f3b06184187d071841c3f074bc1a7f077ac1de7072941c2b7ef4b1007643206d9328ec100b6540041e2d1240bb068b01a00061fc1b797b7060f41c3900f942401e2d060a08a09c89cca949d0cf81be00689803e4078b81dbb060e49e81e2a4690770609425273fd7b7374001def3e3076e81838279078a51a01d81ac1bcb2a333c074a81c62068b0a9c307abc1cb833700a864405ed4ae4afc0077b4f8418362770789d1981d0a84ce81a2a0718363b2d68107e9c1e282230ed7548041e29060801e6b06706b06cc81fa4072c8193207aec1d7e072881dacd7fcb5a05eb41af906bd43f5d06016a274d853a05ebc36a1520132fba85329041af346b372001de53b90788c1db0060b89bc1dff43e06c7fa0610650deb018367f63694b0074801a22060f09f4dc01cae07ad41ea507698d81d2a14e81079f81af90729c1e66001de33b7076b8182c26d060e048d7d01e637c1dfd06306ca90f01a81de132432927d071e92e8192a067f81ea327500186e077901dbe061bced01db9078e81ef626a0766697018ff681e7c4c5881a6706994cbc526823c26907ec81bfd5f007a88bd1ff58d0be88d41e01e43a03cdcbc9e4eb0cc6ebf256815f277cedfba6a0419bb0ed653804007780ec81ef2072076d4f13e0698ccac2077e0183343723f065272001db9076fcebc1869061a81ef1071076d0e 0x106b6b308ac81ffc070ac193506cb41cbd065ac1eec2b167e064dc1c255ea062c40062e01ea34cab018a0061b84f03cce1f407b8c1eb9301876071c81db807591795fa01ead00fed84043fa1d201081a2c060c8f219c00062d4fe818b3241f6d062bc1873071c41df9070f5ff42822076d4015080c10874208041e7e38a9c187b0ee241ebe5e007aa01c71077e418ab1ef07ad0a8d7065feca219047be58a882c10801e14e20018ad062bcfd018ae0c1f67062a4186d071ac1df3070ddfdc1d3b28a8c1877133068eddc11a83a87ac1e7a076bd9ad9b5dbd7881ee00629d7817a1207194ab8183f1c6e01d2300a9213041e67068997917ad1c819ba00fc818ad20a8418750e81e907ab81e780c1eb813145f073b41bf97e107594cf01c3d7fb0629c1afb06dcd8b81ea21999d9a4266b0018ab3f1062b1079f80cec1c3c7fc1ca8018741300e71e807ab41cec7fa062981afa075901b72079dc02150c4107ad81bf762c07a80446666507fb01a3776b5e7079f86e47c81c61060ecaa8e0c1cff7300688edd324ac146e0798c19bc5e7010f54d41e621b20018a7062a0fb4cdc1c387f82a707ae41a34720769078b5d8dddd1a2dcf24ac11b32b6535001df53eb06298fb4a07cb5a818204073981bf27ba069f0cd41c367fa7f427b062809f01af40d75218041b75fb2d6810bf0018a3181faf)) (cond (Nat.blt j 31) 0x10750730c472d06a065f461c872e75cd4907ce9ed41b3d1e706b941bed079841e3507db90d88428128b001c402a1950172a0677be0638003b61d0107aa06f41ee807cf8c24197986db94a06176e5281007543405ca01a1cb83b614e0107cc81a12881abd06f8c1e39078b41f66416210a05cea18a81862dc1b040079d019215ba074e41e2f0096431041a2006eb0472807cb5c905763181ae206ae01db0073a11e48864db2b05bc41de76f23370018fe073d8196c065901d36078b019fe06ea994e506c107ca9c842a14c60173fcb43109041abd077fc1ce3316420a061b6d0e816eb00307cb41d32067d801d90d81074bc196501d079a50ec18f67801950cc1070d725950e41070c9ce25950c241070bc1c2d0a1d41f3607c99ee91b019ad7323aa3e2073ec1df9073f4f9ceac1e2707b9018a977b06dc429d506010754108069f6e5681004310004ea41dff009631104d078b06416320a0420608c1ced34a2c187f3c04336f867006098eb850d8641806ea190a41010c01e27061fc56f566d0608ceac36a196010d8631806ea18ca4101fec1ce5143b619601864db3b0418751002818e2078c41c207260a191ea5c8578418a007bd41f692b16bc2af001dff37a061f4dd40182a1906013ba641920b0618f6cac12f50769400c1fb023b003062ed8b800818ba5b6001e2807ab01ea4741f60 (cond (Nat.blt j 32) 0x40067c44e6a5950641014d0fe40067b81e740019ed079dc0067b01e78014c3fb108641004c419e9061980067a04c325950241014acfd40067941ee3014a7fb108241004a3e5908241004a019e09654209040523fec9109040124066f14fc0066ec1830013fd39c0066e41ef1003f9a8404fe0ecb7380404fa464013e403fb24c1001eee00fdc9704007c8c0372e441001f216f3013cc03fae1010028302a4001ef900ba87704007bdde88007bf002ea19c1001efa1ac001eff6f00019a31b60019a200b96510404e500fec4504007bc58dc007bc0032e50c1001efe363001efd00b87410400be00f96450400bc060ec00bb00c96450400b92f6002e403255141002dd9b400b700b65450400b500a65430400b3008654304007c807b80065a002594d41002b002590cc1002b001950d41001eb536b00193d0097421040064f40259084100193c5ed00193a57d00193a3bb0019392a2002841881901f6e06cf41af906ba419ab074dc1d21075c41de9078f61976d2c1068e81508420137407cb01e6b315420a041bbc5b80018eb1e807bd01f6a7e9101f3442b06cec18e90a0c1d9c19a5075b41e39581a350a7643804183e074b14d90828100193206f7e6063a03b61c20107bc01f661c1c27141d6906cfd2068c41c23075fdce41f3e00431010619370ac1772733076fd4d90868100192d 0x1018c76bb2d681018bc9c0062cec9fa4b04062aecaf94b040628ec6f94b04006b848a6597e52c10089ed97b12c100896997652c10088c1b2300889976e92810088197725281007f9976e5281007f2d97292c1001ab21fa965ca4b0401f8b65c94b0401f672b001aad1f5965c94b0401f306bdc01f2a65b94b0401f006be801ef6ef007b8182f001aa506fa401ec654d92b0401ea654c92b04006a801bfe0079dbc801e6060800069f41c77001a7c071e00069ec18be007881a7a062e40069e41cef007801a78654931b0401be069d818fe001a75063ac01ba5f1001a71629421a0401b6074a40069c01d38001a6d621940b0401b5069b5952482c1001a6b065d801b0061d001af1ac006b990a442c1016affb2a5241006af2ea55241006a969ffb195241006a3f2d952410069b2d950e41001a3c1a4f965439040068e868859c0068e4685ce0057d3f5001a3657c436001a35076b00068d01dad015e41db2001a330778c0068c81de4001a31077940068c01de6001a2f077a40068b81dea001a2d077ac0571fec9429040171078900171cb6542904016fca65429040068945b7e5950a41001a2316b063a40068885ab25950a41001a201686fe0059c1dfd0158d2d80067f56980067f13880067edca00162067e8183e014fbfb2a4641014f3fb2506410019f513df965419040067cc4ef25950641)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x107b80f982a31078e818240a49c6d43bf2ea506413e987a953a042e01d322419f0cb421090432e4071f41c7f0a18c1b353e516ea710ac100ff0b841ca7ba9fc4b07f10842410028ff0a58c1ae01ad0f607bf01f6e06cd03ad5a81d2e074b14e508281539421a042c1ccbf2d082410679ddfa4210904ee42a81ae4086801ae2073916e9f91b005f8286387a943a07f2ea524100b068e01f2c06ee0292f081e2407bd01ab4074982a019b600a068dc1f2b06edc8b01b7107a0648c30799c1ff307de41ab30db943805d9c19b4064902b0022a06dbc1931201a3507ca41bb50a4b05d45d912280a4981cab1818f00a51230a1f01a3dfcb632905aaaa36d9681a8db63a057c818fc0a3e5a9c1cb00a4f419e3165770073b32dbe52c1001cc1b6a068c05c019ae724069fbb63e5ac1079f44b190f5066c019b90678028f676d07394016e2231e0241dfa078f81f20068981b6806eb83a02925072c07d036b1069f01df8078f01fac0690819af7ea0a3d41e20068d81ce80f4137061c80064a45b45b8907d0fb637068cc19f87be5ed063dda881cab0a4e019be13f76b14606c8c7001cae1f2066a87b418e707c0fa063d81a34072a81ae8061c019bd3a9fc94209041cab85dc94a04293507ea04f1da1087242c10a85218041afe85dc42a040081aa21bc018d81a29018cfb2be5ac1018cd3e406324f2 0x10029ae0652b91002a30a6b4a84297f23d07706406fa028e206cd81bee07ae85a86b45e41cfe06aa01a38068fc36e50a01061e4006ab01be6066a02a71079c0c0c297742906cb01b2006d881aa4166064841b26061901e760e714186873a542a041ab317100a0a5a41e6e0a7ec7b41aaa0a6a41c66071821e950e8106490187607c841b2126320392e97252c14610dba53804c982dc1cbd0b80ba07ad41fafba4c92b04cc94e90868187a210a05f8ad0b246c106dec1cbd001c3e061bc1c3806ef05069e82dcc850ec5901fec068cc1a29068b060029f21e406a841bbb2660a5e0196d0a6803c45bc5c01aa95953fe3ff0ed8728041c604c18eb3ff42006d9029ab064b0287e67200db652045fc943290725084241069d4dc81a2e1c03b595011400a1e419270a7b06f87d2e9b252c187a642a046b01a2a203b550e0154db92a05536d8a81069bb2d88424167c87a621a06e9b24ac103b7f2d681edfc95a06d5324ac1676010acfa8391dfc193c001ae106ca58fc0070a1df0fa41b28001f6d078dc1c3506bac2962084ec2ec1af307c9c1a6b2753e80a6f0fb46b92001e3606ba82a33078f06dc18262c1a6a2743e73e80a6ec6b510c287e06bc81e32079d84a05a42e05904d41b7e075a01cba0a1f019f4264067ef7290424114e0a006ced0881ca32e8001e3406ba01a683e50a6e46ac18e3) (cond (Nat.blt j 36) 0x429a50ab841be406ef8bcba6219043f051fb1be07807906ed694f24ac100d8732075fb296810c05bc5f30fed73805cf698a81001c321fa069fcbb419f40aaf5e2eb0a7a4a9c8a818ac101de006506ef03062c12969ee50a811ae5938c006cb81af41ae22c00ba829f42280064325041c2e1f6069ec89818a80a99499002a1d0412362b80a7a84d8e2e60a7909901a6406a9b650842410764af06fe2e9f252c14391429bc06987a643a041a41df69ba52c106ecc193a7e307294612a0a1c41bf30a5d818ff63ba42a040262220181bb126b064e03ec4a8199f8440a1bc1bf1063f418be075ec29700d8721806df290a8106d841bed00036e998106dfc18a5064dc4903a4006c801bc18a0064bc0060941ac1f3f124062881b290a1a43b418f7074c402b90a6dc9d4aec29e50af07c07080aac19e2066c829bd641eaa60b0a49c29210a3f428ee12706db199836a1ca01060e998c1d77072941ca1181929069d8025080c10a28020759029ef0028e30da7218047d41820a7b642a048d02c440a4a01869065f001a6fcb542907b6be5ac10bf06199bee952e4ac10a1e41fff7ee133066ac000ba943041bf50a8b3f2e9d641538fcba90907f2ea46411fb061c01d78201a62142069a45f8494906df000639dfd436e90a01cbaf94b040009432705cea50a81071b8297d006b81de9cbaf96b041b74 (cond (Nat.blt j 37) 0x41c2b06a8c1c86f418ff52f2631838800aadcaa48b0284cec2a65383e41c2a874a92b05390032e98c106f0d742180419d1d858018fb06a73a421a04196fd7eca4a048f690f24ac10bb528001c79341af0228071dde88cd01a2b3241a207a068d82a2a073fc1cfb202ab02a62a20b7cba542907b6950a41141c21066e0036994010675e00ef06fc81b6152a4ac1066a46c9213e00d8656043b1b988d802761a61fd07db47b03b01baf060b419a74f1002a23073d02a2122117b33b32d071c81a242fd0730a5e4296f0a5801bbe1dadc18bd067a819a60c1e601af2e10d86438044ddb8c7e48f0d061a06b41a2500cac2a21073d82a611ff0710a580293446c076d01e85f4d77313900da6560439f6bf25a8173b00ca01c6d442af42f80a8a85d8cd81b81a2a23506ae8f0a5a8293b06ee6a1ae52c16b16b206e0629c19a0077901aa32c18e606af01c49942d81870072738642a0436190a01538642a04a9429f812f6bb0da8538045a4032d90c1229a85b94b069ed94e811330d8543805cd363b19681002b6723a226ba86219042a320769cac088d7a1acce73d862a040070f428a10076426041c3e22606aacbe4ba429fb0d7543804598981e0a9d0a94c0a8b82a2c06ab41d884201076e20e950a812b11ff1fe4be082b2e065b01e390a1b4fd5fd4282b1f306edd2e4196f002a712634bd47f 0x1181a38201a3600cec1c2d2620abf8bd02b660ac9c2a50860116f06cf41f7c074f32e9d52410658c1c610a9d802a5cc81381b24068c8cfcac6e9710ac1ba3c42b04c69482814400e1069f4dec1ce00ec36b06a882901a71069c82b6b0ad9c1d01b3726eda7e96b0419c40abd951cba21f6a52813342b6eda9219041af07c026b1e53a50a6e429aa070a01c5c8418f7067c01d3e07888cac22a766372e0a906c07d1f907c0a680d84026a062c88881f37069bc1ac369cc2011a072c26227c0761f6001cb906cc0aa89a02e508601373069e82b63069a8d8c2a7d0abbc19f32e1381bf206fe09802836070e92071882a41936070d13c0029cc8c10604ee0f51520689430a4d47ec18ae31a540a0491804a90f614c6908281002a7062c0aad850929c60a2dc29310669818aa0688401c36e8c601140294c4811f62a627b067f92e4ff404f11281f5bac943a040294c0810dba3080400ab88ae01cab06c888e8d981bc2b32068f4cd86d02b0306194036195012019d8c56077123074074b000aa066f4d901ca9069ac2b3406c808e019e416f6fb2311c1d25064ad2883070cc507a00a5430043a0192653644d0e9149a878c007f946e8192807e8c0070c002994c810760e50648d4cce28399ce9506810a2a06fc033e0728c1a650acb81afa232066f81a3532e0af1ac101d2500a94320596a50e8147a))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x11b57f6bfada81001c79065a01d7b12e7720698419783e80abc828f5076f42aea3783613e607dac02e509410a780ac463a60a7c040cb842ab106398e9c1c3a064fae53b0ac16bd32200fcc4ac1c7676f068f9df030ba1400a1fc28ef6bd0aab81f3f3a4064ec0129071d1db41a3c77a76e3e10aafcfc418e23ed3f33ab3f206af0efc0071cddb01a3b76d0b098ad8ae4fb1de4fc2ea1906410b6001db50ab88dc0ce42b3c32e6c036a1d81068e0e203074e01d361b17c1b7b0d76438043b4aa0ac83c1aa800ace4cbc2ba10ad895a81fb837637407ad88e01f6006de421908601062ec18ad7761bb12c120bb402a5c481719420a0400acd0ca42b6f326365076b42aba22e00c9423045fc1a372323c0250848107ce42aa0181fb153a921a0418a623b0dba718044e5c69482815800769c2ab4342b2e32033f2fa0a4dc1eab07aa48b418b11bd07094acba9409045d81fac26123722e574341b660da7208048dc3077fee9f10ac1181d70065c93b41a6400ae45e6ea7b12c1eb9fc4b043faea201001dfb201c79005ee0ea50a8100d8734042a77002b222f70acf41c310709429350a2f41cab0a1ac8b088cbf01e7d2210075202041b3a0a9bc8b042b006d907ec1df41f6068941c2a0759819f5076d82a7b4b44be081be807e801c74079e000ac80bd42b3b1fa0689019670709c1c6566e9b10ac1 (cond (Nat.blt j 40) 0x12a20a794d077a4aa4ab41bad317540a041f2a06f88033b3fe3691640a8ccb881c7522506bfdce803fb690106ae4b3fb0abe4edc18770afb41cb8072981c7a0a3e828e2076a01d62075801af406ee4186b2f13332ea06fe0187e0ad9428e833e204076f81baa086e8c90cb49f4ee50881be12aa06f801f2800ff04089f01f2906efc506f801ead0a79c03380a5981b7507a881e24101f3806ef8033b3303373fa10eb86dc1ea10db5438041de406e981b60317420a049e41bbb06dc81f350788402fe3272792a2077801b3c06ce40a8b543a06a2d90e811b12762fb002afd320201d383e306be81ba5069882af50af8c1cae071c0326e2ed7f006fb818740aceccd01b66074982330331066c81eb606c8800ac982b2406e9c1eb907adc1d272a010ca8500bf81d36069801ba323f06de850ac942b2306e981eb207ae0be82966a8ec96a0419b733106d8c1d23074941eb5a3db52a049f6d4b246c132600be81d3206dfcca8cac19ac06bf01eaa07ac05f01bab2330748019b40028f90a5c41de107b8c2aee2670aaa01c75071a4297b0a48c1cf12722693622f706e841bab078ec9cc1b78066cc1dad077fc1b7907c941bb006ebc01313eb0abd41c4d8c28f8077802aed302a310a7f81c7c775065ac1aa80699040a5c01ee426607b9818ea076b02b211f6070f86c81e7e065f82078e802f5221 0x4cdc2b73378065b018b22bb0a9901ebc4ac0b09ccf0e84d801cea00dca9504361d0a010075422041cebba9210904abc1aa023f062c4fb01c5ac1af8dc569cce8af1c85c80ec82a6a57d1a707189c8859dc8ccbccfa95324ec15a46f10043e00050aac00102c2b0030b0b40082c2e005d850660a9bc1ce32f92f833a2aa2a93260a9b42a690a4a428f10a3bc1db527b075bc9d02b3206fb01be232bfea4219041be4064b87fc23a8074e08f81cba7e606aa0042c0aca8fa03064075e41ce13240a9b4a9c28ef075b41bea33806f801be30689469c7f82bbb073f4bd82a670a2ac1c6b067b5684aa02927076cc2b303292f70a9ac28ed272077d41eed0ac9019f506ebc1c7d0aaf08f6df250a81005c82a612f042a0aca0f990b0ddc8cc1ca306cb5076806ba1a0c6004210204fa81ba30a3f0bdc1eb206cc90c10c4aac2976001f2107bfc68c2e01faf2ad0a76218041dfe072c82b2b2e90a6e0a90abc2af31f7a8b953a041de306fac1bb506fb0042737216d0a8f0bac1c7e22e06ca1d8cb06b8d54250ac8cf84a07aa02a3007dd881ced4aa001d4c40106ecc2072bc28eb141d6b06bf400afd41bfe0a763180418717fe0096313041dae0a8a000a3fc28e70a79c1dad077a41afb064f800aaf41caa071f828e6075981d6406ef4186f2ee0a3b019e800a80e9c1d6937406c9c1af7425426)) (cond (Nat.blt j 42) 0x1075f000650643433b5337072dc1d631dcf41cf30a1bc28b507d9cbb01aea33e070c0ae86e41a3b011063064319102b694630add41b6a08ed0cd8673c339073e01af33320aac81cf6074d01a360ee0a3d9cc47904c47b4cf46dc7dc498ec47d02b3d1332e706c98e8c48c19f612853a00e0624018d6152c52c81b740738cf94e8cdecba0e80aecad8cb8d98cd001d501015c1c2d0708d9a01abf008743404dec1c250e10ad981d75ca42109047f8ba06901d221e0071e07a41a3201f78f182bb600dc9660424c1970072981d3232101875b3c40aed0ca0da01823072f41cf10ae904a12b1cd8ea4361502013b47362f4feb920905cd81eeb0b0d92ec06993560c23aa32c072c8197a7336f0065b0bb818e07343cd84db8b9cba4e8cda8d941cfc5640a6d0dc16e42ba12b907ba8e981d38074c92e96bc5fc9c56dc5e5c9140050a9ec010f8800cfcc0146072f00101cf50030afe00082c24012445070c01bf90678018b6062dcb9818b81c9a0293e3642e137b36233d060b41dec2b00a6b018ba0ade42b650ad8c1ee237e062ec1f7c0b0c418e2073f01c3c071d01cb00a6a8187e3a27fd06eec187a079a8008c9000c2bac0020aeb4034e0afa01ce8065b8196014b8818b40c62bd3390add4de82a6607af818212b4062dc18be08ea41cee066e419bc060a4990024d301ce7064fc01d50c81 (cond (Nat.blt j 43) 0x1069b988840c207588ddcca02ae80a1076e01db6070c028cfb800671291ff001981acfb8dc0dcc1b2d22707e801a70075f01cf0001a81f41f01e41e0195b3ed36f073c483e9101c3e069ad7fc1c68072742ba247c0aeb8fb8fc0dc81b2c37606a8c1c28fd94219041c6942e3b2074f81d3a00ca923047a4007906707a06214f99c77207598c063801d7060dbc1b2906f06ce5a4790aeac1ba00aecc1d2e4623b637f3736e5074f0029d08c116700a4321041d761bd075a01a6a76517513a165bac653a059e45984ec8b01b393b613632f003080074068070e41f25070d829ef3b132407a4a901f07307406779c0aedc1a540ade51cc2ba548da5676c0b1841ba50b3b50f8eb4eacc801d360a6e8e881f64086b889c6bc1d6407f9829b801e0720730666c2bb62ff0a6e41f633ac074d5576b141d670b3b029f3ba9c62b05043c3a83a9067482b774710ae8cd9c2c3f06e8ceb8be429084201075bc6b08986d802950c81672001bc1b81b0d45d9c1cfd0d0e4eecbec29f307dfce942bb207594ed8bc8025040c106bb0187132b0a6e81f62001801b0b141c310052102041f7207bf02bab3650a799972506812fa419210a051f804560680697890adb91a02b7a2dd84733e073f41af8105074e41a3b0849c6010cba540904bfc7dce98ba80065075881d283fb33d2ee36b0aab81c31069b019c1eec 0x40083481cf800310a2a300437d0034740030b27aa00314c07934980008c073a80081dc307d28722e0022828ac003075bc00c2bbd0043a10040799000c2ba400407b072f000c1e828b70020790a2b000720a40a506d06777d06f881d3306337a06cd063b037136c0b4ac2bba0aee01d67075ec1c701733300768ceb07a97ac1d757625ec7230dba408072e950e4100a540204029504813393ea3e0065f17a41ff7002801fc1cde3f0372073d0189de0dd41d3447f0750aec41802ba52cfb07071ac1c61))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v598 : CC8.value h 598 = h 2 5 6 := CC8.value_turn h 2 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v2236]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v2749]
      cases h 5 7 8 <;> cases h 10 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v598]
      cases h 2 5 6 <;> decide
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
