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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,true)],[(3021,true)],[(1400,false),(2749,false)],[(1400,false)],[(598,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x421cc8601004fc1d8c8601004f4290c8601004ec250c8601004e4210c8601004dc1d0c8601004901d950201003fc4881d948201004801d944201003d01d884201004b428c84201004ac20c84201004a41cc842010049c10c8420100000017c100fedc504012100fedb50400ff00edba504006200dcba604006000dcba20400f900edb950401803f6e101015680372e10100220049700dcb8204040032ea14100e00cba800407c036e600101d28032e6001003a003b6dd4100b00dcb720406402ea5d8100000027c100cb876040100372d9810000002bc100dcb6404007a00db96404007800db96004007600cb96004007400ba96604007200ba96304007000ba961040141b802e6194100f06c00b976504060f0098765040640321d4c101700b87510405402a1d4c101300a8751040445009875504008700e000001f040261d4c101a00b965604006800976540405802e5908100000003c1008764504000000cf04021d514101e00765440403002e58d8100a00b96320406001d94d0100600b96260401002e589010000001bc100b9622040300299488100a00a652004020b00765240401890076522040100195094100000037c10065325040000002f0401d9458101000832120403801cc848100c005321204028014c8401008004321204018010c84010040032102040000008f0400001fc1 0x10fec988040283faa62010080fda988040183b2a62010040dca988040000003f0436ea6201006b4372e9e01006986ac372e1e01006a4372e9a010088869c372e5a0100680694372e1a010068c372e96010021b7005ec680372e1601005f8372e9201005dc5f0372e1201005e8372dd201006a036e5d201004f43721d201005d0372d9201007b436e59201005c0372d520100317c00b983204016716c0dcb83804016a0dcb73804012f0dc87380401660dcb6380401bf0db96380401290dc86380401600dcb5380400a50ed65380400a30da65380400a10ba653804007f0d865380401360dcb4380401640b974380401ad0b964380401bb07654380400c4f002e608810049c4b0372e0a01004a8372dca01004a0372d8a010068436e58a0100490372d4a01006942e9d4a01006a03f594a010069837194a010069036d94a010068836994a01006802e994a01005f85c42e594a01005f036194a01005e82a194a01005e05ec35d94a01005d85e42dd94a01005d05dc29d94a01005942e590a01005cc1d950a0100398372d860100390372cc601004f42e588601002780184cc0181a0014c81c100413f00753250400858400c5a80085ac013f16207652180401710da321804016f0b9321804016d0f8321804016b0e832180401690d832180401670a832180401650b732180401630a73218040161) (cond (Nat.blt j 3) 0x1cb942190402a9fedca090402a7fedc9090403a7fedb909040164fecb9090402a1edca9090403a1edba90904037ffedb50904027bedca50904037bedba509040277edc9509040377edb9509040134fcb9509040132ecb9509040371edb65090401bffe965090401bdfc965090401bbea965090401b9ca96509040265fedc409040263edca409040363edba40904023fedc940904033fedb94090400fcfcb94090400faecb94090401a9e9654090401a7c9654090401a5a9654090401bbfec53090401b9fe953090401b7ec9530904022bedc920904032bedb92090400e8ecb92090401f6fec52090401f4ecb52090401f2fea52090401f0dca52090401eedba52090401eccba52090401eafe952090401e8fc952090401e6ec952090401e40b4cb952090401e2fa952090401e0ea952090401beca952090401bcba852090401e9fedc1090401e7edca1090401e5edc910904027626a9875109040133a9651090400a0cb92109040264987210904016cfe5210904016afd52109040168ed52109040166fc52109040164ec52109040162cb52109040160fa5210904013eea5210904013cca5210904013aba52109040138f952109040136e952109040134c952109040132b952109040130a95210904012e22098521090401bd0fecb880401bb1e00fdcb880401be0dcba880401a50fed9880401ac 0x1374521a40b0403b2952a10b0403b052a940a0403ae52a910a040363632950b04036a521940b040368521910b0403a6529410a0404a5417650a0404a3317650a0404a1217650a0404affedba990403274adedba769040325ecba7690404a9fedba590403a5fedc9590404a5fedb959040262fecb9590404a1edba95904026447ffedb75904047dedba75904047bfedb659040377edca6590402e7fec96590402e5fea96590402e3eda96590402e1eca965904036dfedc94904046dfedb94904022afecb949040469edba9490403f5ec87649040465fedb549040361edc9549040461edb95490401fefcb95490401fcecb954904043bedb65490402a9fe965490402a7fc965490402a5ec965490402a3fa965490402a1ea9654904027fca965490403a4e9865490401eaecb94390401e8fecb929040427edba9290401e4ecb94290401e2fcb93290401e0ecb93290402a5feb63290402a33fdedb63290402a1ecb632904027feda632904027dfe9632904027bec96329040279fa96329040277ea96329040275ca9632904036e98543290403ebedba9190403e9edba5190403e7edb95190401a4ecb95190403e3edb94190401a0ecb941904017ecb943190402bbedca2190403bbedba2190402b7edc92190403b7edb9219040174fcb9219040172ecb92190403b1edb621904023efec521904016c)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4047f963c52b04047db63c42b04047b963c42b0404a0953c42b0405be83c652a0403aa873ba2b0403a8874b92b0403ac864b92b0403a4873b92b04046da63b92b04046b3a6863b92b0403ad843b92b04037c874b52b0403a0864b52b04046337e863b52b0403b583ba92a0403b383ba62a04057737287b962a04057574b962a0405733ad83b962a04057173b962a04036a87ba52a0403a783ba52a04043163ba52a04036487b952a04037184b952a04037f83b952a04042963b952a04056e33c87b652a04056c74b652a04056a37783b652a04056873b652a04037383ba42a04033287b942a04036f83b942a0403f963b942a04036b83b642a04036983b542a0403f3963a52b0403f1963a42b04053683a652a04053473a652a0403eb63a942a0404e8874952b0404b8864952b0404e4873952b0403e34b4863952b0404e0873942b0403bf4b0863942b04032f839542a0403bb639542a040520738652a0404fe521437652a0403be852dc1b0403bc952ca1b0403ba952c41b0403b8952b51b04032183b921a0402ef84b621a0402fd83b621a0402fb83b421a0405202e984b321a0404fe4a2879321a0404eb437651a0404bf437621a0403a6521ca0b0402b4b95c40b0403e2b52c40b0402b0b92c10b04037e521b90b04037c521a90b04033b965a50b040339965a40b0403b6952a40b040 0x1019c9afa1f72d68101af21f6e968101aea1f72568101ae21f2a568101ad93821eea568101c8fb6fd52c1013832e7d52c101bff6e7b12c1017ef72b952c101bef6eb952c1017df727952c101bdf6e7952c1012d32e7952c101bcf6df952c101bc76db952c101bbf6fb19281018ca9f72d281018c21b72d281012a2e57292c1014de597292c1019d92821d6e92c101292196e92c1019bd1f21dae52c1019c11ea1d6e52c1011fa196e52c1019ed1da1ee59281011d21ee95281011ca1ee55281011c21ed95281019921d6a52c1018fd8da1da552c1011bb2e794ec101ab76df94ec1017c29372ce81014d693594e810118a1d2e8ec1011821d2e4ec1010fa1d2d4ec1010f21eea4e81011a612ea4e810119e12e98e81018eea2e58e81018e69ee58e81018dd0ca1ee58e81018d692e58e81018cd0f612e58e81018c5d2e58e81010aa1ee94e81010de12e94e810109a1ee54e81010ce12e54e81013cea2d94e81013c50821ed94e81013bd0b612d94e8100ff21ee50e8100fea1ed90e8100fe21ed50e810139e1e994e81016fa1d254ec1014d772794ac1018d76e794ac100fcb2e794ac1018c76db94ac1010a6e0f94ac1012ce58f94ac1017e28f594a81017da0f594a81012b658f28ac1012ca54f28ac1012a6d8f24ac10129e98f24ac100efae4f14ac10128ed8f14ac10128698f14ac1) (cond (Nat.blt j 7) 0x101ad7b5fe5ac101fae1ff6da8101fa61ff69a8101f9e1ff25a8101abc1837db7ec6b0406afda7ec6b0407e1d87ec6b0407bfc87eb6b0406a7060bf6dfa9ac101a972dfa9ac101ee761fa9ac1001829dbae96b04067f0609f6dfa5ac1019f72dfa5ac1019f769fa5ac101ebf61fa5ac101eb721fa5ac1019cf5fb2da81019c75fb29a81019bf5fae9a8101e961fae9a8101fd76fb25a81019a75fb25a8101ec763ae5a8101ebd9975fae5a8101eb5dee1fae5a8101de6a1f65ac101cbaa372da8101cb19869f72da8101ca9dce1f72da8101dc61f729a8101dbe1f6e9a81018e69f725a8101dae1f725a8101deea36e5a8101de58ce9f6e5a8101dddd961f6e5a81018bee9f25ac101d861f2a5a8101dc5cfea1ee5ac101cf55aa1eea5a81014cf72bf96c1014c7727f96c1015a32e7f96c1014b771ff96c1015ab6dff96c101e8fb6ff16c101e87b6fe96c1014fb2e7e96c101df7b6fe56c101cb21ffa968101caa1ff2568101ddf6ebb16c101dd76e7b16c1014e1dcf6dfb16c101dc76dbb16c101dbf6e7a96c1014b32e7a96c1014c1daf6dfa96c1014bb2dfa96c101be361fa96c101d976dba96c10198772ba56c101d876eba56c101491cff6dfa56c10148b2dfa56c101bb361fa56c101bab21fa56c101ba13cae1fa56c101cd76dba56c101b921fb2968101cc76fb2568101b821fb25681 (cond (Nat.blt j 8) 0x17bf5fa2240662b6001c53e418168c50756e364f8c3f690e017ed27e46266c2e60a87218058d61f254a8116601ded3d41adbd4a7e02c1b5c7f92356c1abfa590e411fed87e54b04abc3f61ce0101dddad59bd9ddfb43fb692010feda78043f6ea2011221384ee061f419156ee5e406912a062578066ecb654907b2d946417b7ecb510904b0604c8acc94985100e9543047d07c9ebc03fa55415e9fe95109048b12515c002d90c012a36f17a20a87308056642950b0590a546c173b420a056cb4e52b0588007402a1d1010a8741804ea5095ed1df82a10420163222e3bacb3e52b06cf254a815fa12c01d859fd9d1bad2ed16bb5b10fdb63804186900b8741047e4bcc8bddf8e4878c7847f402e190410fdb73804ea4032e54c1643952b044949c42a190e0176f0fa873806a3fa5a8173b642a0659394ac1e964219057b41d08420100cac985d8807324ac060ec889dc402d94c016ab6bb1f1fe54329072dba56c10f9e95432904032e54411eb003c12b11b08b889818336fe76973b3702ee0a8743807b25886411e4771ec964290725b952c107642180795084241017ff72bfa6c1001877edbfc9b040061d7b6fea6c1018cbb2fea6c1001871dbaec9b0407afedfcb8a0407addafcb8a040622edfa98a0407a9daecb8a0405eddcfea7a040061976fb29e81001863dbea97a04006187b6fe5ac1 0x58dfa50842413fe01fd429418796f306489fb5e94e49eb5dbdd846ac192e063e82901f03fb61e010096321055b4ba41838206f41bc695f8446794310bf42f1c3801866ed864290761b952c10f10f20018393e82b40095203043a198761ba56c13a40fd863804076073072177c6f64f41b86ea6f2061e4a2cc6ee352f10ecba929057543a92b04d2accbae95b0407b272c7786f24f01b46e66ee00b965104f94bfcbf4ab42ec02ea54c17fb060a418210ba874804187211b9cf9464b573b4488c801ce1ca1be5faddd1bb93b06c1b89ba82f1d061c402ea0c8100ba8420402ea1c816e30feca88052c04303060d418236b4440254c94101af9ba13986abb2ea56414ad00fdca7050982d513a9f2552810087434043e1d0e010fca73805fcc3e0fb0becba65905aac182806090de7b698864101ad5eb5ff003f72941638620ec95409060ea54a8187a953a0612a54e8187a954a0418207ea7f273a952a04fe03729ce01342e9d0e01ca7e54b07b69d0a410ab08742180407ae6ec6bd6a652807e7285fe06f062dde8018b5060b1ab802ea11c100ba877045c02843f6a1e0100eda8504a1600dc964804586db7256810fda738043f69d2013d8929ced4ac1a74b93b05fc5f8c1a8aebb2d90a41cb6e54b041f01f407a14fb0716fb41f991073062062a9ffc30f5283f61d20123a27006006f)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x42a88c8076d06394c53373120192c231060b55bd1cc03aa59414ddc8db059159818a7ea96429052b4c8c2e02ec572156a5b94ac1176061810ea6210905d3298a81008cc8b4d2807a20639ddcc18650095425041fc18bd11907d07c52b5370af0ad0ae061e018a00b04a700ba732042c5ec849901b20b413d2e40b23c07eb060cc18bb00ecba5054a10e0dc8dc0c8018ab061f418754a443a0af7b012400ecb75046bc2225533342c44e8b842bcc010d818a936e0619c03e1cd0123772336f061e9285cfd58467650af4330c8ac894574ca52a04047f73d6f3171d394ac11680dc7438040662133283060a006611286efa96e54b069d394ac10609441c0767063dcb52874a952a042802dd086010a0f542109044b58dfa5bd52c1421650b042a590a010018b073c7f17601403f6e90100dba85041953cdc8dcaca56f56b2558c7c46ec78c180032ea4415360b853c2ec42233a061d4183f42477a26217a6f8566666077126141e071807237ed7380b372172907072d52b1ef3c85691c6e46ec7842dd4ed084ce43dc1874060f818b00637254230644f3ecba94905de3b29952412e923f1774356f5663075217540a069f254a810ba721804006099f9c18660096543054e81960005421204187f0aa203f61ca013303ec0ae53a31dd003f6d90166b7b93af3ab34186c00ed865052e3597a52c1 0x1013b8fa0192352a5e6621a50b043062f560018221a637e366646a06b80061a421d0c20143b620a04186517a141871060c402dd084173ba42a044c5086942c100895700ea625055fea2109044b4029084c10aa00a642607a9bd52c1001863061949f56dc0260c84100b8321051dd1bd2958a4af403fa954172676c4bc47c00e542504fd45c402e58c013b43b06ac062a01826063be486942c1962a50b072db94ac112e4f331b620a052c8183408731080659294ac1006420305cee48681364087420805fe65d294ac1cbea97a040063cc18f1063b51f91a0025884c1962a51b0599bb2e9464142f46b12c6f52335c006495fc01e02e803aa54812f100fea9505be9d0e9063ac07b20638818a0062881dc1d018f9063f5dfc03b2e44177677c00eb95304c0af7f122d46746f1260fe07b00a5203040294c841009521304cd81824ecba20907b2e8ca413fe3660639418b776ced92109042a0b9eea764ac10018f87a406d06a06b0af063bc18f376d7770697ff0c3f83d83f61c6013724ec5f85e823a3645e2568062cc38029459ccc02980063cddd4622315bdcb8437610801642aa3a27e20629d1b00063d1efc88418eb4819c2a418bc062e11a51f458c2d5bad0b45b7b29886412220018f27bd063bc03721c81064ec7f81860065d5dc019029818e83b2dba96c10c18b8062d10bc2dbaa588641) (cond (Nat.blt j 12) 0x1b7ca52a04024bcdc876ebfa6c15b40c03a948817e30780019ad061a0192b6fe5b2697f848058d7c819a400e5325043064f827f776d1761740e806598187956d279178665063ec1dc5e4a0f600d804e81878680066a818360fd16117142d00e953304ce80063a4192625fe4584242342f52d32d7770018e821fe019e71ca063d81b81931624067a4197e064e40361cd012e12b31419fe32bdb9fe5b0597747ba441c01d1bf1a1a10818726c7b1d0773bc0018e5060fd4a508c193e5650629c415fd47063cd88419e626907bcb7e54b041e47885c83c83c1a0690018e300a96530402a595417f10c18ef5fd0678802ea54411cb061b1db8ca00063f018bf1370fa158cc98d094186b064c060018be7f2065e03c83bc19740a607c1818ec0f90f80ee6323622aacbea95a072faa5a811a6141cd0a3fa9952417eb064b08fdcee54a81061980062e418f6065bc197307400a9651044c8ae81bdfa04c023f23fe4fc2fc766001971065b41b97cc4dc192817c2a31c27650a72ff4ed0618c0063cc0294c94100a542505cee94a813f73ab060fc192c237069533fea65090418740671600be0e05c800196b17627d0648819670680ae5f17f55ed00ba65604032e94c17616e5ecb650904ac93c9e88fb18701927cbae54b045a14b4186f18473ba62a04183806206113a0b80ba0ba6428048bd0 0x153c0f673c526063b0c0629c1876a73b92b04cf436a1ce0126e5202650c49ced8c9b6bfae2811f100193a56e061b831752246ae3243225661f0064f9fc36bfa62816bd010b8186c0659818fee954219050c5c8c8a95dc42641f2c87e54b04c836bfb22811eb001bccf0cb09e07a80062f4187e06b8419bc066d819ba5310eb7314fb0e3066f96cc1879067d18e46b7b2e952410ec1a01a61a80dba73805ce950681578654a51b046bc18f52ff23e446dc0067b418b80710618858019e40c6895066dc19b5066c54b020635326f60e733063e7c6cdf900062dc187e067b01878061f01c01861dbfecaa053066d419af066cd4a8391ca93d158019b75ac13e1a200ba862045fc19e17bf204f9ad59cdc00a9520060ea50a810f51ee2d0861d2a4ac1175231063bbfa508641865a94b06d97a52c10649cb0019a7066ad4882f1c881ab2066bd6901d0c42015373af3250f4962a41b041860ecba419042e1ebd4e403fb608136436a0d8743804fe538ea550c64122706393fa9086413ebb65ea4b0418fed8feb6a0402818380c65be7fc72a00ea95504e940217f1fb0224b001934060d5facb3f9064eaa4f94ac12f84284266760eb065bc19670649018bc4f65760a00fb0628868530f41210f8001932061141833066acc876ebf96c14360659490621e20628052f663473a060e17d0be036dc8601)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x111db859818acdb6fe5b04efc2929f6d8e812fa26d00dfcdf49b002a18d01073067fc017e42d37d07926a0019e8063992a040064320041a2c0096425052f07d1d800072063d41a630638c43af0639dad48a41f87f41fc8dc18b9543952b048de1e950e81067f80063dc19e6067a418fb4a206381106600a75340402a1cc814e2388897f0ab29ee54e8106cb53ec97e76fd269060d58952a4308afd5ec98cab0dc4014afd7891900063c819b1062edbed29df94c348e4036a1d010da72180442bb421950b04aee9ee50a8143f0018f1062d8032e5541060b48ee992d4ac1069d103b6bf2da8140e9f19394ac1061c800669c18e8067f019bc065f47cca9c02ea1c0100ba7650418af062dc78c4f818a9062959c41823ec92109051d003a59541164ba7e95b05fb95881a6c064a018fa00feba40519d6d437298e01643b92b043fa98e010dc643804b33b22520aa699324ac10da6438076bfb1a81dafe96a07193a4ac1fe92109040146b4197a068a65e94b076bfada81064900439065b49b10f54bc197727f954210904006798187b066d8252f5b97ef1af0018b100a87360419b01bb26f061e418f30a873180490c7e8cb8400cb655054cdfbc02a620ef1390186c060d95b8da80066b0187532b12c0b4061ac863f56d0a74218042a0c42013108d7bc1833234001872067a419e70679419e15be 0x12232c27f04781e1062f90a8ab5ce0063b064ed8ad3fc18b546b1f7633521066dcfcc1b6e2ec0d873080401d0c081152c509ea55086416ee66a068cbb2e902411274f1c65ea4b041a24680064d41831769543a90b05bc1cea50a810679418750f94f3641a215c006a957f01aa1fe96219041aa6064c46d5fed79419ab3af0fec838056f01aa7065883a802ea48c10c05e2066a0192e0658c19320be3fa0bf0e10e61e52b03e4001a35064fc192d18720196c47f06db4a26622e2be62a941a0599019be7e80f24ec4819fa400065b01962069d81a3313a064ac3a81aab064f5300ba7570436e942010dba5280436e94e010dba54804196547807700a5201041b6506d8c02994c01ecba909048908ec6cfb2e98a41a6dba5a058e5ac402ea49c100dba640403729981776069d41a730679019e266a2375b20ec066c0abc38cad12f8bcc19ecd8fec6a0763f2da81c65e94b072ebfa6c10e000192b063e42a140999439c988bdcec41a363e51b0063f418ef6eb23f0b526e0019fa06db81a3f068f41a3b27252276a009632305dcc4064b018fb27c3e3a84b93b0471494002e5d001064fc18eb064f57acdb43f159418b50019266e623a22e0dba748047a418e90019f4068dd3f00258c94152b06d9c36a1d20100a874204ac8acc2a1086012018e462e5e47f8621950b05d06542c12b1664) (cond (Nat.blt j 16) 0x1065fcc8119cbf82b04cc006adc19ac231065c0cd0193a1f409198197e76c2e01362ef0019b0230065bcaeccf0cf5736f06ac06e198d9c5d8418a333e0ad6f10019b3069e819781a765306e0819e40668088db5b057e2e10a206081ff9b91fd0fd81bee2f20a5066b4197c2fd4640a91302fb42e4363f222f1b733a32b0019b2069e4197f2226803fb2d81065d94e185d15819af065e9188db0f57c0a07f256e06af4d06cd819f2067901a3a243c0a42a2f40da8728041933099bded42edaf4006afc1a7f065d0aa088c196e736063a03d14e818b6530a86b94b059f403a50941303bc1a3a0eea65b94b06992e4ac1069a8219086010f4001ab933c0e62a206388057333c0999c37ad6b5001ab72a006599cb818e0532062b83c0006ec41b7a6a96656a706eec187536d2f70b000884c832dbf96c1064fc1a63064a4cdc6fd69cbc00065a090c8065b0cf90d019e2142ac60f10f9101aaf1202ea3fe0f40f26240638000e606d369069843b00065e1f06695bd81900527066fc021d0d410a700a8734043d0f8529dde41aaa069ebfa590a410f5364001978065cc1aee7332a727b2a30fd2b5064dc18ad7a12b6573069f80065804844cc0065e819b50659c7a803fae541064f81ab506acc1ab106ab5aa98a0788e060a0ed97b97c819b6333066e0ef0f5ea441aeb00ecba305cbc9f403fae941 (cond (Nat.blt j 17) 0x40069841bc1b6206cf81b3a7376b51b93e93352324b732b067bdbfcd0feba880464a6cba651906e9bb16c106cd4193e7a58b146c142b4af00fec9704cf5e0b64622dd7c18018418818c19019419800d1f5abdb941a5f84fc4187733600fec95042d0196646052c52024d6b43de895011ed2a5ab5b8c19c1bac00dba94054e92c1a9b2a58864127e266067bc19eb061d7fa9886416b0432064e854ee4f86b825de8c380068d41b3206cd9cacef52acbfdbcc19e56a906cbbb65886414700feda880419e1411b46ad1d5af41842802b50e50dc3fb60e010da7438060f69ca8130193c522da6e95b060f6d8a8183da62a06d8b246c1b62ca1b072e98864143a4704f06a40d4b0196276e0678bfb28424103faea46413bd76ffec9109040068941a7b06c99beceb51ec19b32ef0e87438050f85f11d07d41b2167806bf5a98bfc18644bc4b6009651304192306beae9f14ac1fec510904c7a783dba2a0436e9c601ba2c51b04029c844143a210a0421c842010dba43804021d0901ba4c52b04029d08c10003aea50146d064224fea5109040066e019f306694197d2281ac0730601c206bd01af006bb1ba599c1b45acded0d4fe51a48d05a8af419a1063fcbb8184b8c1891ac8800066dc1a7e1ab0721819e80669089df065f1d5c50c1a36067e10d10c81bb77fa16a0d8742804aacf9c2a1fdc19b0 0x402548041e9f952a07fb0842413c03fa55c100c521304f068adbac1a376b106552b0dc963804de5de91d83e52b054dc360c4201ba9c52b060ea48681001b3906aec1aa0069a4e9419836d8860100db76505cb41e41aaf0e7069a40325894100cb92305aed3ac1f9600ec957041a363fa066d8ec6db254a81067fc19bfb255241ec9fa5b05e8c1a292b372d0c8aca523d94e52b05789d90006a855068fcdf1e9defc1ba066559dad8c6542c15285240043102041835feca95904361042014b984a621a05ac880dba63804022237d08743180436dd0e014f843a621a04036e50c1ba6c52b05cdd3ac5e0182b064c4ea5bc50c6942c1b74c52b04a94aa41aa52ac001b7706be12e8188014840410678c1c763001d88401069d82b85f8ad803b254c1721581a25067f5fb56855fc1e8206db9dd47dd39419255657b96f90036d8c601741a730ab84db63a058983fb61201a63c91b05281298361c8601ecaf95b05487ca52a05ec40068edba9c816069b0293258842411332a3a962109053a111ec00d874205da43fb5d20106cf529bfb248641fec950904f9dbc819f05622426be14712b4e60018f1fecb65905886e42c106ac4047642a6703a9a4db63a040069a8cd019f8728ba6c95b040ca6210905886a42c1472feca9090406b8e96210904485bb52cd2951a418f3cb621090516e45419e2534))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1074982c9e941bfc00a84310418260087436041b672a70a7974c52b04957413500ba623044d80298848100a74210436e8860100ba724047ed5ef6bb25e81fec962904006cf8cc5e81de818ac066c95f9dc8dc4cb4ca13a81b6007f28290cb01b2832f001ba306c941b7b1330e5314bc1cb806d071d0e06fc1fec9f4fe12b4fe41f41f95d55ed5853bcfbc1ab30f32de9d08019b5063af6e7e96c15b62b5009650305fcc1a790688c1a6d77d3236f56337b51f64af427b64c52b042835d394ac10db6438041b22daecb7a040369d181431650b04369086013221253251230628819a87682fe001afb1290bb08406f99fc528d5c41aa93e50f80a6062525069f41a7b5f307a4dbfc0065f0187e060c9df01b62069e3b2fe56c1001b7406db803b5d9410b7521155b46c82b12d50d10d59d42b559403b5954172006990037148410699c037249415a653c7762c1a76001af306da41be807e694ac2cc4841aa33bd06a8592d49ca069d5dd4432a069b41a6bb9eca5a056abfb28824106be5bc4006d981af03ba1c1a723eb772069f9da826fe141af8066800069841a3f57feb9fc5b041aaa0afba9ec5b04006da81b6206dfcab802950c0176500c9655041a6c76c49bd1be10f41af267e27b06ee41a3446d7e06bc5fa06177c64006ef81b7e0f70b0061e41e7fb24824100ec9230403b249412ff 0x56c56fc1d7312623053100feda4043fa9d20109fc41a2162306f22f061069c418e306aedded3806061cdd9c00708c1c6506be00214c94100a8534041cf342c06bc01aeea7ec95a058fc29aa36d8e81770004ac5e4e067103e83e59956ec506afc60c1ab56d7f5fb402e549812095e0001c3e06f9c1b6906efc4a4c0650f80f766306af43fb5ce0100d8737060f6d4a815a85b6072d42b83981aa8074ec3c439c1cf917406bd9ce055bc5a243006bd04d003b69d412370df9d18019f5064ad7dd7f41835069941abd36576f7bf6751a1f6d8e817f60bc2370b34f04680bb685b45ac189f001ae906b941ae36650fa5a9067a58a4187d7bd001be00f05a45b20aa00db742053a52bdd36d8e8174b921a05da5d8c1ab10ef5f16357e106b8400e97e80fe16c5f4067d0e06aa1cd01860096d12ad2b12b418b0001c7206df41b3d072a83f5f9d8bc1abd7bf067b4192906f845ad7ccd06a9ccf59b5fbc8c11859cdfcdcbd7fc1ab5068f419f30e800dba800402ea088142506ba44a402a0c841435ba3c52b0480818bf5b17f36ed6e9070a0182f0b150072e060e836e8c60100dba66041964da6e52b040298c4810ae0ac060a81c236e884dba3a0429029c29400709def18901ab242d071fded019e2063f81bb65e800fec55041a7b3316617e32244356677e77277235f306aa41a310679c2c41a73) (cond (Nat.blt j 21) 0x44f84e569168819722803bf3c443006f8434e3229d314ac100193346143f438070fcea41b7110ee01b775b56e736114d88ec81a67012bc1ca33bc301932a73c52b04443f43d436070f4e53706dbea5b152c106ef0ed41b745b26e433eb7ca42a04cf8eb81a63004c12ac1bf0075ad5912f0efcf8c1bf20bc3be0c9d8182a13157c57a065a803fb2941001c6073b621a050801bb757913312e00192a3b4da7e54b04a94029cc84107a00c542506e9f152c107494523c2f6ba6c54b05ce990a814ad73a962a050c494b126b0761b71b41b6001922064c95892ad0b05cc193c3fd4b00ed06eb90c10b9ae81c2e42f5ac33010527f13d001c72066d41d660719018657b97a56235bd5f55abfec932905ae0cb84064c12a50a8fed2b81bacb7c942a06df254a8127b139001c33261071b88ccbb41c6e9b24ec11224a5073cba9509043d898ceadce988681001c2f073c01c74071c81c6e74a953a05cd9d82e9314ec123b060ec1a3123f5f9063ac192722d0dba418041a43f01a1d298868141a320a0421d04201001b2a0c1872071adcc08060d802ea4cc15f30018f006ec91ec5a819245ecba7c51b055ac192900a7210041c41bc1ad1f0ff0feaeb190a81ec6f54b04006d941b234607296fd4727a3063ed79c8b40070801bea280218c8c1070d08d84cc6857a53cdbfd3ec8b88bd3813848b41869 0x1063e0eb1df01ce51a222206c89ba81ba2075844157c819aa16a4227365760af5aa0e706ec01da51f00634e83d3a548480c2a548c7ba7c65b040072cc1d35071f81bf06b40f006da9081cd15d1881fe9ed01cef063d96a01da36e806e805a01b20074fc036e1d8100ed8710419a60ab0e31ec7cb06eb01dee3a8778073857b81ae9f195281fec650904000cba7104329d0e0147833f001be3072acee8032dd54100cba5105ec01ce5063b09e4dec5bcde94065b128cee41aae071e97d1952a42c10709c0071a9ed81cbb062801bf67b80738c18ea4ba076a99b0506db81b6c06da819366e86b0feca409045b1d2e54a81413da95084241071d41ae373147e62337513f06a001c664b600ba9560599c1d6209ec41cb6061ec1bf107694f4f3106001b3800ec522042f40664074fdeb81cb3061e01bee7b0072ec18e200ca75504a164200070f8468fa8e06aa0029940c106e87fb294241001c6b0ba54280419befeca549041b7d00da6df2952813673a64700719c1ab5001c365ba5a430e9cdf91981c663ae4643bd01e941cb0062dc1d244e263906fe4186910fb04e969568c19732c0072d41c73067a81d7b074b52b81b6e160676066b01a766a20b006b801ab41e007190193606ce01b2a40f81ed9bd8194e44ac9e062d81bf83384b30729cf0a858d074cd8e02069c0df41be21139033eb)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41cef5f900cb653056e01c220751af00ec960057b81901a636ed0799c0150808152f1c1cee619fec94290403b25141fec941907fb1082410628825b06302a83ad063c0193e066f81d7100d899d44984074c818f3066f419e1075b01d6a1461c05f05b006fe81a3c1ea1ae56c17b930cc98b41d300feda38056b018f06bc06cd81ab2776066e819befec4109041d680759a8f6d8a81b62c41b040073fc1cfc078e93f002194d01064ddecc1ae3001cfd072f85fc1e384fa6207ea3725a81073861b7256817b0641ae0064d005a34fe6231c36a18e01072f2ea195241001cb8070a41be417906fa1d9019ae0a75428041ce5075e2e9f256c128eb0ec41cb82444f91b63b25a8106397fb2502412c06a76a106c8caa65c94b05ff81cb00748d8e818fc3a20078cc078d53a0035cc941180361cd810638c1cf8001ced072b81bf9075bd49019a406ef9ceb2ea5024106ed403e5954106ee01cba4e85fe5fc0729b2d950241b65c94b0538419ecc942109043b5c860173087a942a040361c881001ca54e0067d418795e7067c460ed8638061b6d4a816790729c2a188601865dc4b04ba41aeb064f4006ee3b7f2ea8167f0eda8780400709c1d3ecba9549053c148400728c1c7b16d6255f5101ca9067cffb1952411eb00c9653058d40072801cf7072d41bf2074dc1c786226b60f206db1ff1ed81cf1 0x1230291065941bf1066f480db953804187e672345edbd9bc0409f901bfa068981c7a2ba001e3667700a9632048d80075d01eaf571062fc18f106ca56071e6e97b12c106ad81bf673600a9532059ccd840075c41ca3071f41cbc381db5076e41df35a6065eb2e995241064a4029884c1064b93a01964076e56990981eaa56c063b818bc441b24b65ec4b041c7306ac5cc72ea48641873a92b05a5f200d8732059b85bdb93aebf26c1ba9ec4b050c10941ce8001be5069e42b41cbb72bca963190658e906c1071a7fb290641001d25075901c70075881de657b079fd5855801c3157d0c1a757ed072df29084241065a9c982a42a16a81d6d43e001d6057b061a4192f43d075b00074881d61074a81c770b600cb765041881e7b53d53c071a81c3972162b5125eb070d42a111f8069bcb564159a59f41a0f9819c1a4183b065fc1d23062f41ea5076a9b87fb10864137c070b2e57b12c1a7b952a040073f41d7c6275e7070c41e77494e1a5e56f5069b58073fd4f05070a403254941066881da30768418a2d65ec4b0546403250841067d0193606ba00074d95c41925a8b953a041d63001d36070bd88402d950c15c1e705326380770ed8728043b61ce01071063b83073e1fa01d01af8068e01b3e065aa1b6e5681066c41d7c06f0166e8069b18b00070a57ec1a3f2d95241081a324c0075b81c3e) (cond (Nat.blt j 25) 0x1660340075e81db6066b81af0079b01d7207bd019bc0065437056d01ce6072c5de42066d50c5d858ac3f08001ce7072c1d881e730b900cb943041bed06fac1be7072ac2e83902f40076c81db55390b7241ef8077f41de1076fc1ca2069b01c663e300d8634052bc18e1063a4193d06bac1ef90799ca9c1d6d41cf436a08601181ce1072b1dd18983dc3a8b942a041be906f9cb0f45b6001db107bb16b81b765b33363ac075bb6bb2da8142206df7fb2d5241068c81d62001dae076ac1dad072e81cff0065435040150c48107b9d6a41e2e0e15e32c39cf841b3f0e5ba5c94b041972068c002ea40c1fcba90904df363b2da815ac06dcfb7f2da8165db94a041cff001da5072c41ee05a20760bd0789c2e82f96f03800076901da2075b41cb0072d01ebf00543200568019018c1e255ba2599418887f0101deb076b41a3a47e0b8062c21ea50e810ba0094325042e80073ac1cac075841d69072c01da006019989f52406115fb54078c1fac8881e225b75b507aed5f419752a20720b862b071d420b9068dd0e42d40075dc1eee077a46501b556a21a36fe076077078438068e81aa8feca949041f48fdbd698f106c1001c6d06ffc1a27077901ca1065c41ba9140074f01d64073981d736c1dfd5b0715dc1eb6601eea0778c1dbf076310804196f0668e0e950a8106bb65ca4b0588c9071b41931 (cond (Nat.blt j 26) 0x41f2f5f15f06b643506ca41b2506c9c1b230b12ac7ad0bf073b43ed7e019717750b60b7001db4077ad95ef067a0a07c201f6207a081cec0c2b02c800679c90e41c1e3c30381bd59f41bdecc394d0b723f001d3c073f41db25c8067981dadb2a5681060f45078e8a0a60e20be6f31f43ac066bc1e3456912806c9c1ea3076a44e01b41d3d07cad89589c1ce9067e41e0032e9d410a30a05ab07176873a210a0403b2594126f06ca01e01f41e80077b01d3706784312407c9d7a449420ab072e41cbd06a8c2f41839121079b92958840076b01deb073ed10678026760bd46a0ed07c997a179dab41afc06be82a0a8c1d3e7a40b6073917bc3c99d019686f40ad0f30ae0f476c075a80076ac1cfa403b17981ea67750c8f020a96ac42b06bf41af90a72a20b50738c3c40072e90060d8039dcc1e32141ce17a9091b8377106bbc1dad061f400779c1f225e4067f81a2606eb0187c011b0ff9bbc3b69ce01001da5076f0a0668c1e2853d07ccc1ac1e2e076d5780032e994100ba612040298844108280186a07a001cf2073b01e625f747711cd430740750ae076647901da36e347cfcba94904007394182b06dd41c3d065842b01d1b9478800daf3fb2ea641070ec1829001e29334001dba074941cec194f81ef55b70729c1a71071ac2078f03bd7bd1c51d91cc1881d7d0f340197f068fd23b45b8 0x1073f81e375e607bd54b41d7216c6e620cf867fe73e00c9651041c3f16c761105ab6ebf26c166d4b4cba7549043997e90fc0077fc1de20675fd35ef01b32158e81928067b81e275e209ce818ac079a41e33529075b85a01f3c7e417e06d906981d26070b81aae06aa93c41ae24f0001dfe066077857f0c7bb06cc44067b41e686390649c1e32528075b459c1b3b7b506cbc7913bc1ae1081d277e3070f41aa95f8070bc18ad001d2b077f41941de05fb2dee81b300c19ec0799d8e01926078c549c1d6c16606ce9ed01b2e1e34ee0e8073e1ef0cbc1b386361656694b006fc01b28768062f81dbe5f7176001dfc076fd7e8a7b906cbc2637064941e300e7073ddbe5bec1b3906cf5eedf845901ae16684af0097aa7b81c1e65067c84d426f806c801c76061980078f01dbd062181e665857bd6e12018610799019f100cb6510458dce9ea04cc1b32078fd7dded81b2c07cd83c4cd43dc1964339077803f2a3fb5a810e10f40f900c9423041ab4067d81ba8001d63081e3c0798047a507d061958b41cf1068842a5ea41abb329001e74076e1d0d69de901f018627b2079c01f32073901aae073881860070a9180182a00edc91041c27062a4ca04b819236e1078a01cef067b44801d6306f941825069ec5a800c1e3d082d01ce6061061880076d41df407491a081dfe4ef063bc3d81841e3c)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x72e990a41001e680790780e5776073f05801b6c061f0ee01cea072fbfb1502413f22e82692ee00a6423041eb300da644041abd3603656eb4fe064cc8e259314ac173e52cdaec96a0419ad73a421a04bf41eab0db731806dcf24ac1019e9bfc68ddfc36190e0117da86b54b04006b075fc46aa075b0aba9c54b048e46b52c00069769c542109041fbb071ac18eb4ae00ba943043bc1a6c069a819a0079edbc01ea1a8b943a0402a1d0c1430075988a53f8007ab01eec0769c1d780630b20641b353b33763f07afc1b3106cf5db418676a26a307885ad1ad41b67368ec9fe5b041cb63b687a952a041ea473823a33d6357ff6b90638d2a08b40078a8bad9b5bcb63b2568117577100d8534041e2a16f079c4590da40060075f41d7206173db64c92b0402e99181181819ec1d3d07cd05c2e9324ac136600ba7460402e9d0813b687a654a05abc0078f402d4c94107b81ffdca5afc187b2aa3c19ef064b40321d14187db64a052f81e78843c92b069f6d9281643c92b04663d6e2d8ec64a05d84361086010da843806a12e4ac1005d9cdc1829a8db64a043b610e0143a84db52a040228733060943b61d20187db52a0407282cd992f9daa9ee552810da7428040141db1004077e000c1e6600207cac0078901ea6074f41de706c62249f841b37298fc19f30ef064b41e6e078b08d802ea1481 0x40166cb54329040164fa54329040162ca54329040160ba5432904013ef95432904013c060d4013b073a4013ac954319040138625006990ec01a50748801a4074ac01a343900688ab001a11340be006801d79005fced0017e3bc005f41da2005f11f0017b4a0005e8ef4012b720004a8182a004a438801282ab0049d6a401280609401270764308040125076420804007c846c00078e00372e441001e366fa001fa5335001fa16b4001e2f73a001e2e568001eec56800598cec0078bc032e55c1001e2d7bf001e330f8001ebc231001ebb563001eba37b001eb90f5001e3272d001e6100ba837040078fdca4007bb94a8007888e9c007edc02e5c90100282600764200400e500b54250400e35f900389a9400e1009542104007af93b0007af5394007af1ba8007aec0218c841001ee000c532504007af828c007af57b0007af1bdc007aec0254c841001eb92b8001eb1006432704007abd3a40079e108000b0007641204007fac01d88481001eb233d001eb1635001e712f9001eef631001eee6b7001eed378001e750f21f306bb4dc0dd45b59ecbd9bed4b8196326876f53d066fdcea4868107af54b73c52b040076ec1d643270c02ea19c1061a53a9bed3e54800076cc1d246be324780076c81d7f6bd00ba9570512f10ed643804bb81d3f321ba9fc5b0418246a7171edfba6a061e990e81) (cond (Nat.blt j 30) 0x106e841ebd062f41a2f0a2941fab06d06dfc3e81ee51381657f60f2d90ca411b8061e86a418fa0ba1bc1b91bd1ba1bb010f05f06b0bf42c400a1c53c9d001ebf068ec3a44f81e7f5b506dec1eb90f50729c1eb707aec1e6b1610ee07bf1794197f0dba6280460dba728048c0d11fc0326506585399395d3618e8106a9828270bd542f85dc1b72001fa5669381ea906dc44ad1001eb207ae81a3607bdd7801fa41c3a43a036e99201065e44b04e01e79a93b92b056b81eb40ef0799019bc063a86e61d2a4ec106a8428220b8066068402e41f2d5b643207a941e3b12764db52a050162fc92109048f86800cb6f95b048eb2ebe56c107cc81c6606ea000bb0a4944b41e73721a90b05cf61ca8150aac8d8f8818e1002c036d90a010aeb6c954a0407be0828c2941b29176426101ff607fd01aa93e64a84b40038419fa064e0b992cc595d36d4e81643a92b041ff30018b9edfc96a0469c4c81aa4643a52b041ff0002e02c41eac0a28c1aea2bf07f959901bbe007e0be401f732f007d8cf001a733e006987d0df801a51f337f007c919c01f14af00689dc001ef462007b8fec01ed47b007b3b1be56c1007abb27d52c1007a0de00178543b92b0401767ad005e10dd90a81005d150a842c1005c550e442c1006f86f401bd0719801bc434005b06effb150e41006e41cbc005a41860005a3f150ca41 (cond (Nat.blt j 31) 0x1437066c819aa0fc06e900081f3914287e1a207d99888b982d001029a00a1f41c726f007ab8684306bb03b43c41a62069f81aeadba9219042c8008287b071c14e9bc81cf2067a81a7c064b01eae001efb07bfc1ef9069ec1a61101dff068fc1cb317016406cc41b3306b9c28600a1a1cf41c6f07ded3cadf25528174ba52a043f8187b001ef43858c5ec1ebc00b9425045b9913007bd41ef707a9c287f75c07cd01f23067ac18f50dca878041a664c19fe1886a806806d07ba0192c36b13da8db54a04306afc1af5964210904286362f06ed87dc7d80063c419419296a507b9419e71f81f7069bc18a7077bc1ce7b65c90b0405aaa6b954a043d83d4006ebc1f771802190d4186c954a0402a190c1678003841dc1ca107ec40066a81f6013b63e5ac11ee06ba41ab70a0e02669019d19b019a426c33f0019a507cf41ba707ef469aa1b256c16663210a0d41922061cc3b69d201001ee428907bc04ec59c1ea8181ee0079d0fbc1ae406ac828330e90770ea07cf81b7e07ad81c0307ce819a4643b52b05fe86889bc007af85941ea6139101ee220707bb8fb41ae20a0c41d41f3c06e07ad01b7a079c81ab00e70074212041ebf062fc1a310a29c1fad06f07cb53083c41a3d1af076b4007af058c1ea413700b9325041ebf14407bacfa81abf0a0b81c81f3906b079bc1aad0e40e506de41b77674 0x4c690828100a0a2801f7807d9dbcc1a2f3374666eb6ec6f40f806c941c7d0a1e819772a90074320041c2c36b0689819f8079a01a6a077e06f85b84dc6dc1d2c0fc0a2bdbc01ae8139072e01c6a101a2007898267607c89aac1cbc1606ef06eb88a48d000a2c828b0064dad8b146c1063fcdac1c6c06bb005791f000c96450428ad13c3a200417f003071f00086a4007b8980a6d028b107299c90307af848c36e5520106bfc193f56f0160a2ac1c380a2bc1ca40a2b41ee03c1f3c06890193606bf83f49068e070838c1bec07ea860bc0083950a2b83fc28ac1b21b517107aa41dff0738c1ea7067ec19653a43a507ba6a37256810ed8548049f01ca373a852a04032c2790658419e907d001aa287db54a043b803828a3070c028a707ae01c7c1c1f34067f0192e06bd83dc1a780a3b8287f1ab0c19e806a921f719281069c41df322257412e5780e157a07b940141f321613028a50f60a28c6a46b0183d101be21680e707a803e819f2066e07c818e243d06589cf614a810da8548041ebc0090a1f81c2b0a2881eb3071dc207cbc19f7064a41af10f2069cc3c04f8287a0a1f06a418e86bc2ec5f343a0bd066d43fc4845942d81f7d0af064fc19ab334576336004f450a2a880a28440ed0dca548041c750a1f81eb11a70a2d81981ea9132067953d61ce94ac16f63212e906bb83b42b41cc1936))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x5bbd1d01d727a0001b01ac1a468c6808fc5fc1b2b1f91332240a4c86d429a007aac1aad22c2216ee17a17c075c4cc19cdcee50a8100b9434041ffb26323e73f12246a001a4180292f1ba0a2fc1c7a063cd2b81b64072f0184b0a7f028f1065dc69481a383a642a045075f434b036273db92a041a3c06aa11a04dc01a5135075ec1a21094a45d05c01c2146756b001a2c0a4ac1a225b54665271390019028ba4a9072ddc071d41c6707ebc1a6b5bb060e96f4182233e07e9c1fad078c52b01c6d06d841ef713c12d06aac4801f3107fec1a27963ca1b040064eaa5908641cba9519041a6701f4a45829251b0063a41c62085d8757b6ac069991a8017317106cec207ea41af9079e41c7b7e201d1710a48c6b818e74682306bf73a01c17106ce45c21fb15281069e83a1c860107e948b00651f81b340a2bc1cac441960071a849d00a3fc6a818e3071c81c24229181a7e069e93a41a3864db92a0418a02f51f7b64ca2b041a3ecadb92a072a590a4107df80511e41b2f0a2a81ca730193b0719448858820a4c01a334e4061f1388bc404c28f91a147800a8741044f10c868c02a0c8c113f4a817607ca81b2c0a29c1ca4241938062ec1c621715ae07f901e70069e0192807ce1f9c1a38068d01d6612072611b987da99314ac10689763b29a81061dc04a7a6dba3a052a002990c014385e27e15e4 0x10a81f60610a4d428f77e806aa028ff0a054f6b47a50a6b428f500e8734041a71069e4980296e1f10a6f07a189402e5480122c204e9007b981ae826723c1b51b7076b01c602620a7c49d0a801a7c5b2141bba00743270401d0c5c113c74a962a052d5bc400a306a884d8c06b906b46c41ee22380a5a478c29235ab23c5b0009210504193526887dba4a0400a016d069c41a7f0a5987817f428f60a5c028710a0c4bdb63b2de812002e9c881072e41ca3061f9fc56cc1ebd47c6eb064b14fc8cd3d41db313252c069cd3ed6a428fc4aa0da6218041d22060c8206de01974066901c0007c1e50a6c04c568d4b14bc00a3c41fe606a8850c296b0a0b01ffc11ceea4a8107ae41ae122f07e8418300738dfb4286306dd41bbf07ad5684182b52d060c8182f004b0206ae81ae01a707e80182f073881b7406ef0192c0a3dd6981cfe5a1001dc1d41e01be506ddc28f6064ac1cfd4365a0008bc1f6a0a8a06b0019084c1062a41d315b2075845fc1ee3071ec19f507efc282757e07abd18c02202220a2986b04f069c6a86a46a01b34142977069f02e990e0112f00a9645051a41fb6a942109041fbb7fc2019f90a08d5e90fc1f2707aac4a01d3d001c41b86a068c28a21e70a4dc6c57b99f1db467bd0639c2822063fc490197600db732052e04068cc032590c1c96f54b044c4a98012017f17512e222) (cond (Nat.blt j 35) 0x14f40c2072801ab83a4064bc00e6074f4297407094991ccd4ac99c361886015210a1a81ca2531535064b4361d020162243574a920a045f07c000e20759c19e9065901bbd003803842074d89070b06bc1c382b156f06ac8df81929002fc3808074dc296e070ac9b47dc7cc207bfc1b7f762070d4e9000be0bf0bd1c1bfe074d8296d1f61f426c1a6065841bbc07fa81d2806b987cc28f026a22507f888dc1c2a1ad0a9a07f01abe06af019275f6066b0ac41a2c42b2b00d86428041aa310ab41c7b0ba1ec43bb9ec54a0436e50a01007b478c5f1cf437250a01007fcc22d1ab148bc7c0407eb880097213041ab706ad57bd9dccdc021cc98106af01e81ff4002d82cc7f09087c098c61a80a8a02a690a588293e6251f2061cc1cc1eb506ad41ab33b03354fe06aec196322707fcc1c41bc00b51a70a8942a27074a830a594293d624061c81eba06ec01d2807ad019bc0678c1ab45652a5063f72d908641371002cc31a507ed88e0206ac847f20a4cc292106f993e000b200b9524041c3206bc85946dc00b00749429ac0a0e41aaf066dc18f8065e9580a80db41a7553e26307ebc7855cad93b0ac17ba002b82ac29241fb0a50a5d07b8198293a0a3f1fb41aad694182a3dc6421090418e0074c89886d8287407ba92e01eec06dd25d08424106a94193a43b952a043f6d0e0107bccb8800a90a6 (cond (Nat.blt j 36) 0x4286aa64d52b057fc03b6990187a921a04bac1fff0f30183901295d6e56dc032d48c13bd7bd64a952a05eb7fb6a56410a1e17e7f2ea564164da92a04f88b94031027fae542412347a4eb9f54b04198010a800141afc0040a2d400c28f2004281e37004241e2c0031e80020a8d40083e0fec00850f70c1af606bc01e28068d81d280a007d8029a3229064a82a82928004181e25003078b000829a9003100088e000f00f10ee239074881c3e070f0297d0a5bc2967075d8183d0a2886904a57e400ef0f0236601d67070ec2a790a5f86f81ff3441d6524287906bbc1aed064e189c19bd068f430a5c01972067dc1c672e0401ab53ad2a30ba22100eca25041856b4aac7a41bec003b43b83b16075942a771c1aed625064d88d0297c07fc49cc1c39070b41c2152a53362b0a4f18b0dfc1ab50c7f0ab003b25541073d10f8a8c1ff6071f07e56ac00ec0eb501c371ba141aeb2320758c297a07fbc9c41bff62962a06a954a08e82a7562300874260612a54a8152f0a4e0282706b9c19b7064c829e60a4f88f0a881c2926926d0729c1ca10728f63b14e8106ab07e47c46949f81fee074c86801af0116f000e80e722e401d3f0a5d81feb26d070cc6d81c2726626707c9c1b2906cbd773522d1f61f307fbc1fe1074c41aefa93b52b05bc871829670a5941bfa52352c2272350a0914889a19901973 0x400c20a106b9c00d57e300307a1e500306df000c64c1a340030a2c800828e20070881730a8e41bcb842a800c1b7900507207c90018f0fea59064100507c06ae40101ec1ab400428de8014be80181d0e800141cc0361d1010030710d87418040085901ce20040a79000c2af2001a028eb001ac5841c04fc19019c5801bc1de6237061a01c3c069a03076e02aea0a7bc2864109bc28600788003f2d54106dcc1f6b06a9c28a94e207c9c606d9c1a6806ced3982a262a2125067acc909dcc89f98780c8cc84006906606106d13c0624713be06a981aaa06d9019ec07c88287c06d99b001a018c1b04f81941de3061941c39069957b8306a942275076cd7b0cb8fec006606307df89bdefc1bf20a2001add13a06613c06206a065060073cc1de10618c1c370698c8c92f91b4d249cc9b89c41bef070e41e690a29ccb82a222ab06d8464e406cdc1a6486db54a041c2607dcb2d08424100b9503061b6d0a817a54bc001941809a76bae4e814bd0a5f01f7706fae8ee50a817b70190635dd062357917882301b3b075f4283906dac1b693f21b42f501d604cd9076a01a3b5e35e106c8119451e70a7a92ec287e06ce0bdc2870a64e52b0589403b6998120bc828260fa015699753130591883b61c6015bfeb9fa5b07ae7f56c10a0c82828075d81b342c9901da25bb068d41afa152d41b322f1))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
