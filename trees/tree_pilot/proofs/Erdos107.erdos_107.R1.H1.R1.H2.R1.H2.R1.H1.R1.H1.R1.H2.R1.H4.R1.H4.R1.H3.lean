import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,false),(2219,false)],[(1930,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x101b00f9865040640366194101700b98650404c0369d94101100ca7650403c02e9d941001b002a5d94100e00c87630403002e1d94100a00b87630402002e1d8410060bb00a8765040102e402a1d8c100000003c10b9009876504012100cba570400ff00cba550400b000a87570400ae00a87550400ac00a87530400e300f96550400e100d96550400bf00c96550400bd00c96530400b800d76500400b600b76540400b400b76500400b200a76500400b00b30097652040092002b42c0025d940101700f96450405403a5914101300d9645040440325914100f00a96410403c03a5514100d00d95450402c025d51c10028402995141001fc029950c1001f402995041001ec1e002595141001e41d8025950c1001dc01d9504101200a98320405c02a1cd41001b802594dc1001b002594d41001a802594cc10019401d94c81001a401950d410019c01950cc10000000fc100a98220401802a1c9c100400a872504000000df0402a1c8c100000007c1009872304054025949c1013009652504044025948c100c007652204040019509c100e006542504030019508c10070096515040000002f0401d944810000002bc1009650504000000bf04019500c100e009210504030024840c100a0072103040200108414100600421030401000c841410000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x49a195084241009d7f8c84241009cff4c84241009c770c84241009bfe4c84241009b7a4c84241009af64c84241009a724c842410099e5cc842410099698c842410098e58c842410098654c84241008fd94c84241008f7d0c84241008ef50c84241008e710c84241008de50c84241008e03fb72e01008d83fb72a01008d03fb72601008c83fb72201008c03b72e201008b83b72a201008b03b726201006d43b6a6201008a03fb71e01008983b72de01008903b729e01008883b725e01008803b721e01007f83b72da01007f03b729a01007e83b725a01007e03fb71601007d83b72d601007d03b729601007c83b721601007c03b71d601007b83b719601007b03fb71201007a83b72d201007a03b721201007983b71d201007903b724e01007883b710e01007803b71ca01006982dd94a01006901d94ca01006881d94c601006801d948601006d803fb7101006d003fb7081006c803b72d81006c003b72d01006b803b72c81006b003b72981006a803b729010069c03b2e841006940372e9410068c0372e8c1006840372e8410068003b7250100f00dcb95040340372e44100d00eca930402c0372a54100900dca930401c0372a44100600dba91040105bc032ea54100000023c116c00cba9304016a00cba8704016800cba7704016600cba750400f700ba87104016200cba6304064036a1841 0x40376373c96541904023a3a5cba931904036fc9653190402f6c964319040233fdca909040232feba90904023037bdcba90904027732cda87609040377dcba40904022a375cba94090402e8fe96409040327987540904033edc6540904033cda6540904033a337f965409040338335d965409040336333c9654090401fa365cba930904032fd9653090402b6d96430904032e32b96543090401efdcb92090401f033bcba92090402aed964209040326323965420904032196532090402a896432090401e3dcb91090401e432fcba910904026ac9751090402f7f9651090402f5e9651090402f3d9651090402f42f1965410904027896431090402fffed21090402fdfdc21090402fbfe921090402f9fd921090402f7ed921090402f5fc921090402f3dc921090402f11a5cb921090402ef1a6ba921090402edcb721090402ebca721090402e9c9721090402e727f98721090402e5fe621090402e3fd621090402e1ed621090402bfda621090402bdf9621090402bbe9621090402b9d9621090402b7c9621090402b51b498621090402b3f9521090402b1d9521090402afc9521090402ad1ec97521090402ab27996521090402a9fd421090402a7ed421090402a5dc421090402a3f9421090402a1e94210904027fd94210904027dc94210904027b1b997421090402791f09642109040277)) (cond (Nat.blt j 4) 0x100ebf2e1d924100eb518b6a1d9241012b772e952410108bfb65524101080cef72e5524100ff8cf129f2ea55241012972e9d524100f83725d5241010d36a1d5241010cb2a1d5241010cf661d5241010c7261d5241011a3fb5952410119bf719524101193b69952410118b72995241011811c72e995241010f90effa595241010f10e7f6595241010e90dfb6595241010e10d77259524100232e010d50c8be32e595241002333010c90bcbe2ea59524100bdbfaea4e4100bd10ffb2ea4e4100bc90f772ea4e4100ce72e1d8e4100bb90e72ea50e4100cd4fb661d90e4100eb3f6550e4100fa661d50e4101080ff7e5950e4100ff8fefa5950e4100ff0fe765950e4100fe8fdf25950e4100afbfaea4a4100af109fb2ea4a4100ae909772ea4a410108f72e98a410108772e94a4100fff72e90a4100ac8ff72ea50a4100fef2e990a4100bdb26190a4100bd4eb661d90a4100db3fa550a4100dabb6550a4100e9e61d50a4100efbb5950a4100ef32d950a4100eeb69950a4100ee0ed7e5950a4100ed8ecfa5950a4100ed0ec765950a4100ec8ebf25950a4100ec0afa61950a41009c772e4ca41009c8ef72ea4ca4100eef2e98ca4100e97e594ca4100e8f6594ca4100cabe590ca4100ca3a590ca4100c9b6590ca4100c932590ca4100df0de65950ca4100980eaf72ea464100de0dd765950641 (cond (Nat.blt j 5) 0x55ee1da486c1015e61d6486c1016c16b5952486c1015d61ce486c1013e9d4e486c10169d94e486c1014b990e486c1013d1d650c681015ae1e508681013c1d6508681015f596508681013b1d64c8681015e5964c868101481924c86810169c86dd8281012954ea1daa42c1011fa192a42c1015c9952a42c1014d21cea42c1011e218ea42c1014c21caa42c1011d218aa42c1014b21c6a42c1015d6086a42c1015cdc86a42c1015c5886a42c1015bd486a42c1015b5086a42c1015acc86a42c1014dd94e502c1014d594a502c101291d46502c1014c5946502c101586086502c1014fd886502c1014f5486502c1014ecc86502c1014a949d9524c2c1011d9d464c2c10148d9464c2c1014cdc864c2c1014c58864c2c1014bd0864c2c1010b53961da482c1013f13e5952482c1011a1d46482c1011f9906482c101494c86442c10148c8650c281013bd964c8281013fc864c8281013f4c85d82c1013993ec85d94281013e485d90281013dc85d50281013d485d8c281013cc85d4c281013c485d0c281013bcc85902c1013b4c85502c1013ac8550c28100e83fb6ea64100df93a7fb2ea64100df139ff72ea64100f83fb69da4100ef938f72e9da4100efffae1da4100ef7b6e1da4100eef72e1da4100ee51bb72a1da4100edd1b12e72ea1da4100db3faea524100da92d772ea5241012cf72e99241 0x406ac87a543a0406e66e3654963b0405f36ab876943b0406a9875943b0405a6ba9ed2b0405a4ba9e32b0405a2ba9dc2b04067ea87d92b0406b5965d92b04063c964d92b04057aba9d42b040676a87d42b0406ad965d42b040574ba9d32b040670a87d32b0406a7965d32b04062e964d32b0406b7ba5c92b04056a6b5ba9c42b040669987c42b0406b1ba6c42b0405ec975c42b040679965c42b0405606abba9c32b0405e6975c32b0406a7bac872a040674654b92b040538a9b872a04023c73b962a04057d632876a92b040630875a92b040574865a92b04062c874a92b040570864a92b040664654a92b040626873a92b04056a863a92b040622875a62b040620874a62b0405fe873a62b0402275fc87a962a0401e15fa87a952a0401bf83a952a0405f687a652a0405f487a942a04053886a942a0405f087a642a0405ee87a542a0405ec87a932a0405ea87a632a0405aa643962b0405e9875942b04052e865942b04056c753942b0405f9653942b0405fa5f7654932b0405bf879432a040564759432a0405f1659432a0405ef965d41b0404b6ba9d21b0405eb965d21b04053a975c21b0404f95ae876a91b0405ac875a91b0405e6654a91b0405a8873a91b0404ec863a91b0405a487a931a0405a287a921a0404e686a921a04057e87a621a04057c87a521a0405b65b3654931b0404e3))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x6e3b71a8100182cb7edc6a040060a9c9e1fb71a8101c961fb6da8101c8e1fb2da8101c861fb69a8101bfe1fb29a8101bf61fae9a8101bee1fb65a8101be61fb25a8100ed1bde1fae5a8101fdf2eb65ac101bc329f65ac101bbae9f65ac101bbf21f65ac101bb6e1f65ac101bade82a1f65ac101b99faee9f29ac101b9ee1f29ac101b89f9ee9f25ac101b8ee1f25ac101b85ddaa1f25ac101f872eb656c101dcaa1f656c101ea725b5d6c101e9e5b6a168101db2a1f256c1019b2ea7f52c1019aaea7f12c10199f2a7b52c10199aea7b52c101ab61dbb52c101eb72eba52c101deb597a52c101eaaa7b71281018f2ea7712c101dd1dc6597712c101e8f2eb652c101dc3197652c101dbad97652c101db2997652c101da99761d28101cb2a1f252c101d9ad97252c1019cdca21daa52c101c9a1d6a52c101d819aa196a52c101c8a1d6992c10188aea7f8ec101882ea7f4ec101cd6597e4ec101cce597d0ec1017eaea7b4ec1017e2ea770ec101d872eb64ec101cae59764ec101cb195364ec1017c2ea750ec101c9659750ec101cdee9b24ec1017a9cd6ea710ec101bfe59710ec101cc6eb21ce81018b5b8a1daa4ec101b821d6a4ec101afa1d2a4ec10188a192a4ec101bd9952a4ec100b8dae21ea58e81009f5ada1ea54e8101ad21e994e8101aca1ea50e81017da1aa50e8101aba1e990e81 (cond (Nat.blt j 8) 0x162d4f64ac1b54d93b041d4c8601075432805adc06b843a17e6c2a12903fb6e2010ff0fcb878072e365ac10b865280418a40b8653804186a0fedb58043f1e1744ac1ba4e426a56e36206500b8752043f2dd6016ccf9d7802dd91010b7642805d0fcb218059fd9a589cdc5e0b74218042b09e09db2f69ca810b87308042e1d0e0136b0b8721804d8801cc80411c3f2d5201b5da74a0552dd8e81743a92b04150c860101a9c407146d0e76a14b3656753a92b042d4c8201019f91e06992c08d94a94e9a91c803fb2ca010fecb38043fb2d6010fecb78043fb2e2013f34c38c2ff2f658a81cbd963a072df65ac10feda8805efdbbc02dd8d010b76328042dd886015fc6645ec3360b75218042dcc860107023823ccbda73a042e1d4e010b8731806d721ce81731a90b042d4c4201cbda75a05d4ea46c100f9599cfa5f812e50cc3fb662014803eea1010fb8758043ee1ca013fd2390754218057e0072cdbafe9b04072a061d72ebfa6c101c9fb2bf66c101c9baebf66c101c90186fcbafd9b040722dbafc9b040720bafed9a0406febafdc9a0406fc0619f2ebb66c10018666fabaedc9a0406f80618f2eb6a6c101cf369fe5ac101cf721fe5ac101cedfc2a1fe5ac101ce6e1fb5ac1001839cbae96b040732da7e96b040733d87e96b040731b87e96b04072f7e4a87e96b040060c2ebb71a8100182e 0x4be57acdf538488c187b0681215270a90e212f52b1a70fedb48048932f6196812c3c42e1cca010cb87380401d4c40100753200520a513b0640a7b4d873a058e8ed0d882d0c82016715e100e9425041c761ba52c10710b86428043cdbc007334b51f7061bdc0fb07d0b61234ff17b52d26526b15cc41c81eccfccc6152a4ec15340cb8728042e150a0128072f5612f32635bb36d4b11f3529239061ad80f10790b20ff4fb177643801da14ea4ac1ed9532906df614e812418e95b600653250418dad48dc32e1d2010b87418072ffb6281cb8d95b0401d5040148df3617a4ac163f001b829c3d13c05b1c916c0d9801cc840107c5352e70b44a523b332ffb56810e4303fb6da0116b0ad0a0075431806df550e81ed9432907fa50ca411b500cb654072ffb5a811a7b7d653a0547182f42366b63780b9634d54e92b04006207b0e84e41600fedb780419858428dbdd1e46f53c54a418818c02e19501064063062b5a802e1486017818311ff1b92af85a932a0616a50a810a3060f41f83f2dc6010fcb738043f2dd20100b87120402e1cc81b7da83a0402e1d0813342241f862a00d9325072e364ec1349441d0c86010b832180594ea4ac1571242e150e01854a92b04291a859e60e990a81da6e94b0400650b24ae12c06e6e21224bc6e06b46aa282e98ca011f1da6e93b072f699681003f2d4e01)) (cond (Nat.blt j 10) 0x17392d3b5d872a04eb8ae058c01d94c0106598a6ed6e90e56877a1547632a042e18ca010b542180761ba4ec1b5d864a0407a90f312c1795751f12832e1d6010bf0b116a5700a11aacbd875a042e1d52010f50691f05b86621250b43218042f83aed36a0e8106d832a90b0432d50201366547320a0400a91620ea12317056c1e80aa0631ea12c7a01e052257a5b262c062f0aa8990ef8ce8189f2b230193f62a2b006f25ca8a1300cb5218043e1937deda643904de1ce84f402d5084100b4324044075702a02e1506013f16b5181dc2f2d3614e8137a06d76c0e101de55cc38c3f05a5594785894edc6e452a90ba652805c8801d484010f03750a15a93311274588562a90a01391e1123381b8efca8dac42bc03a4c9417680b70b601dd58c5442b4f72ad5c18ad23956f27f062c41f84dc2fc3e05955846f41fc1d43906fc4846d569c2e950e010b75438041d02ec32d50e0100cb75507b650c641fe9431905db432dcc201226da5e94b042d2df694e817c0294c9410604317eb2032e1c6013b26a86a4b54d92b044a1c942e990a010a6b7da65a042841b832d94e01d65e92b041ac0744d85e94b041f8011d895d0bf17b8e81390898187e06b12452a0ac0e513252e1aa06c148a03d8720929b0ae00cb8550458c2bc2b8a6633bd36b6eb2d9ec3c57accb7d865a041ecc07c343fdbf0073f571 (cond (Nat.blt j 11) 0x5db0a76878320c42010fdb538076d3a4ac12bf83b421a054ee90a814f10003f2e181137b8fcb7a044e40066c018251a81f55f1265009643305d066b56b8182a26a5a633c30321cc6012e50b7643804c6be5ea73cdb7e96b076d7a4ac10fdb73805cee94a8173b521a0538c0060885fc7b17a0989ff1ae12b15f94d1fe8433400182117e1eb5e72617fb5f532362d3b357d00763200450c8732805fdccc405f232057a62a3323be7f60c07f75f12ff5796290610ccc4ef5fd41d8c860101fd589c3f86dd6f44fc5e07957848f41d81b83b87dc5901bdf67f0a40623b323fb5da84a0610ea4ac157506377b0750643e913f1a617f2333ab6af0b8631805073072c00d9425042f32e3652c11c4b990ea4ac1b5da62a042e190e014b10b9537621a06d7618e814000b8431804f8c2e990e017a46fc537421a042e10860117dd84e92b06d7610e8101f8c1903b06956ac4b45986cd6bc8adc0bc1e5759bcffc2e1d460100765100419bd5bb2e91744c4c08ac5b48857ccde40258844142843c63a921a042e988601b5d871a0432d4c601b5da63a07b69882410cb51080545d8828101edd6c44983805e55fc4844e869d68c7fd8402c06e4773f45920ed450093213050b03b832d506012e1b5d874a0407b31361a357f0fd1fb50c0ff5ad535275076432804b801fddb84842ec5d15e82ac6d02e1d4a01 0x42c018aa6a40af0677220700096437040258c9410b262a36a3b06ba4607646701ac2ae342a802dd8c010a7db7e94b043f6d8e01066c819b01f823443b762a0402e1d18100db86404183e0096213055941a4d1f60bc7bbdbea84a04a891aa10aa42c1075cbd874a0432d0820100187c6760a165bd018868019fb6641ff26c17f067f4bc8295c9829818a26682e23a45f05fe6ae738062b08a41f03f6dca015019802e9c881501a14f07e019b40c87218054450f431cc8601c7d863a0460fdb8780479803b6e141db8e96b076e3a56c133713f1ae1601af060bc8c80061c87d49899b01dcf6ea605d4c981f18f8ac818782b85f43346a472e87ba43a061ee90a81414e028910764308061ed90e8142e43a920a07b6d90a4141d983f6d960140ff43f21d60122932e00186f1ec2396352af061a59ed6f41cd8c598cdc47d81a43f6dd20100ba74204794321d0e0100ba732041a82a4c86016bc2859cbe0a91798c99c80188d06c17751cee90a8173ba62a061ee9928177b529525073076421805ced886813ffdb6e92b0432190e01c8fdb6a04006798194183b1be22b62727b06184a856f4bf59b5bdd800b943004dc990730fdb4380570fc8738040321cd017ccf478819e05e1407e57fd7643f6dd60100ba730045a002e1cdc100ba75005ccaa42c173a921a05cea50a811e675a943a041d4c8201)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x43f21ca010fd8728058bdd2f52b57b701eb96f1bb13c21ee8ca81062ecf9c0069ec18f06ea6723b2504fcff8f0fa3f8064819a082b26b807d2f2181b23063889f85903c03f6dc6010a82212245353fbfe931090431d0ca01163c7d864a0403c3d418eb6e53f36fd064dc3d888c44b115d2e18e814ae0a327b0ea277001a74063a59aceac4e0826c2b96b53af6e33f16fb4a17a5064d48d08d48d81ab9109d09d89dc9e018bb0618d6b4310c86012792ea4b4c4d873a040069c418e66e06683a81353f42692b66b22312321b306288010c85813253ab00b86520402e995811ee0096435042a50ca01247c88c802e1c8811f50ae75b864a052f4fac19f91e01f71ae1fe00b8542048e400e72602ad062f58fdaddd9c3983881e9cd428c7800250c941068f4cc9327e2c7b003f2dd0122c0a9067d42067633188ac1a3272b37f061bc9e80063808f4aa9a98c8018ba6ec62e449f1ad02fc1ddcc82806f41a3b247ac1d08e01d5dd83f2dca0106057b06100dcb810418c03f2e1010660a00038018b663837c6e8772063998b818c7a4898785d6e18e8156b3791f01fc0fc7308047c069c9cf1f614e810619c5c4027473c0bc062e08d4a899f8be018b26343746e446a76e56200cb876048f32df656c100dcb83054f42b82dd8820113c68889cc95a8dc8ac32f618a81d8fe96a043f61d601001a35 (cond (Nat.blt j 14) 0x7176992810c742180530c54318053fd52e18a812b8063810dd8868100193e77052416d6e04240b8650804193f067cdf2fd4f57f9065b4197d00a6325058c6a42c117d5ff061d42e1886015f6d86e92b0401948041c5d863a071f6196810c531080431d482011694ee2e7004f4ad8c8dbfcdf4afc1933373064e4de5ad4fd5cb50edfbd78c197306d999ac4e04ec68919d19518418670649c19252732c3fae1e0100edb870475f30b952f063e49c841ac1aa1a427d1fe1a5063b469c31508601c5d864a040064b9ac1ca0193e4383f20c75328048bb1f69968143c00ab8bedbdc192b72543367f7e706bcc2e9c86011fa66a2765e217e0019292ac2f96f5369064bcdbdf956e59844c50ec18fb2696ab3eb12e178064ac19bf2cba5bc4dccad5c8d0c5ed55959f4cb580feb858042c001d884015e96675eb85ba72a07b698c241101aaa00a6525050d190ea42c10668d9b4006488a94bc9bb8d8819281abc8da65a0418ab0c8521804012906494a88bbdbacd9418ff7bb202ac1a040aa068b033829cc4af5e106900ba72004b80291b983f80127182a43f6e1a01068a429c18018fc27f2ec6e833c06488d89bd82e49eddd1c910b03f21ee996810e60c8754805d52e4ec101c063e1bc818fe2418403f6e1010a20c627622f6ff4232f90fd8748040063ec9e0b95b84cec18f56773b707d 0x55cd7dd6952ec03b619c12f5137063a0b98a84031d4d010fb278060dc03b61541438c7d543a071f594e812b22e436907f06598ba098c01b3078079066a5e8d2c41dc6d019ab068fc2acda5dc4ebc1a2d00fdcb604cacde1dd1ca91b9ee819f42f4cbfea8a04390ac8bd4bd03fad9601064c003b6d9c12b10686c1a7c101ae14af4692b32ec2780b853180588018be2a026fc4d853a049bc2f09c0182d064fcaf8d88afc032537276e3ec32e06689df12a86b4195800eda630403fa99417224662ed06dc019a2068d8288d81da0e89ec9598f8019a63e64621fb3331fa301920120063d018f0062e8a060a88bc18431b9fea640904af5aec9a849d5d40066801a340a033e7663a032136e76a3e8065f9de1ec019a4066f92b00190c9c14419391b8c84d62b0761398ac106c431761d2811a85380c843180717610e811b2062b01900065ddea5dc51fc6894f419e32f60b0202c478d4ed51cc8681002e18c201065d81a2a0763342f73647603be320065d0ed1bd90d9e994b019b41b76d51d886811bada6e92b055a86f8018c8041062ad52e18e81009421304150c820112f52e1a200b8644057ac694d17bc5da84a040065adbb50c4ae402994d412b7063d10b1df1488197a066a819b6c4da63a0717698e8174aa8284314c86010c7521805fc14807d4be54dd90a81064854945e45df1f699281)) (cond (Nat.blt j 16) 0x47dd184e8d0ddde52e5dac18b3068dc99853760c543280449419e8c5db74a045f4cd5addcd43c5d2e9ca810b2143c9481ce00067cdfb53ec19f93763e37bf439062489941baa0fa43b067d41aa90f53b37bb4330609418af068cc1a3f0075433053f8321d06010c874280419aa20036e14810fed85804fc01d42fc98419e01271285b287ba63a041e18caa42c10c541080505cc828101d9c19ef36c3b97b542f1c9065c43a83c019e94297fb5a17e306294628ae1ab430770019ea069f83a8ea1ec019e836b3b87b4428067b90b9fe9681f8818a40b61a50618183ec0e15c3bc81819700e925ab040763670c8541806152e4ec101d8c2cc19e7069ec39ce95eb553e90be00ba8520419e47f6067a8d9ced1ec10a9300c875404321d4e0157a061f9088321d4a01065a438a16e98a816a41f50c8531804ac81e47a419e3069edd84bb7b6e50a4185b943a05cc42e19fc5945d1edd3947a11fc19fd0619c32150e0185ba64a047b41d90c60185b643a04af0af51b76dba52c116985ba43a07176d8e8167e43a921a045d818ef575b63e92b045e323fada810019b23353a277e3f2066e0fe1cd1f90186e4760b86665746f037113a67a5a8163065a1198007f066cc1a670b33711bb3343a177d3fb33d066c4fc5ccd1ddeadf8c19e10a00a12432e196012292762672a02a700eb863041aeb4b9473 (cond (Nat.blt j 17) 0x17b40feca88041ae707000feba504ac42d4aa41a2800ee1094182147f3e1068dc1aeb1373f57fd435068d51d41a3b47b0619d7b418f1069d4032e1c410a300c875204032dd5817018bc2e1107b418cec019ecc5da74a044883c552e98a810f26f4019234068d4ec8ffdfed1d41f81b91dc1a3106b944c4fbdfdc1a2f46f7b14f10618418eb069bd7b47bc406322d081841890c4e0e90eb067ac92693c3ec0068d0ec4ff9fe91d01b01b819b612f06d068b91b818605e6063a81be16e98e816f106f262001a2c7ae4ee060f963af3fc7f846c1ec23e073232068c91c81ec1a878c1ac1a2e06b884b8fb179018e8069b03c5bc09841b911ed5ec387c018641723fb5a81075431a90b041d81964383db17590e81001a283ab3f87f44681e806391ea93a8d1e9642a90b041a2d46d076066060e56fd122d0ec6eb23c2395e506077d46f06cc01a2906af44a4f9dfbc8c41a6700b8657058dbeb85a04036d94015c3fb59601425108871761ce81317420a043b4006880a2260e57a24e21478402990841060dc1988901a2106ad4484efc1831068bd78c6bc6a01af1f590e81064e3593a4ac1001a2237f3ec7e8462067f018b87f652400a763004522100a632304029cc9c16bb1a177b63a942a05b8019ac1a94a20019f77f14ff067f4de8f9df8d0f4199626906eb888419f906ab43e4eddefc1b22 0x17362ea1fcfe93209059c403f5462060f92f0ff81a724b27f4061b01aa257c536250c43068b8cac62773b908b16767c3b0068980069c4186b57b149d8ee01aa17f35375352031d50a0113b709e81a7206c985c90c018380b75428041bb926f30f00ed865050b41a743f143e060e92d018a0064a9c88ea1eb0ef07d8ee9990cd01a226324fa1f70e5001a6d3f043d060e52b5fbd4c4442c068a4c992dcfe54bc18f92bc00543200590ea46c12ee13e001a6a061f1891fb14b81ba6398a01864576581a6c06c805b10a89d0fb50e818364b43f64aa069e81c64071881a28062b99d98b018ac3a6067d04a538002e994010ba653804fe048f1f61528106ffb6dfa56c1c7db65a044e8036e1c0100edb6507b6990a410fed8780418a927a0b60818eb379068cc1a293a13a200c069881af61624200698018ec069c0decd872e3596c16bd065ccc9419796a13670c73108042d0006fa09068fc1af313f3fd060941ae10b63e042d060a41a3d7bf523060dd594186f069b41a7d06aa4ed4cd0cd4518cd8ea419f717c43f3683aa0e40679c4b8da59a4406de559d4857dc01d50c010075412043d818e56b1126065d4b98cdcac4abc1a2d1743a20b932e001be5068f01af013c3fa060881abe0b318cc4ccd0f13d980b874280419f3069e43804a81a39060cd584ec401d90c011773bb42806090e901aba))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x490e500dc87505d718ca813b71be4ec138062153d0775fb0c76328052801b3a1e6dc7f96b057ecdb118402e1d5010eb875804d883b2dd6013bf4793bd06cc02d50c601077b5c864a0699364ec1b7eda6a06e3b69a810feb75804cf3aff72281c86d93b0400715a72a6072ec1a6f53906bbc1b7b06add38ca06abc1aab00d963506e9b64ec1ca7d93b0403e58d4152b52175a632a07b6be5ac106306b9e1698ca81b8ca75a04fa40062c01c67068060e965c1ced073bc036a59014c0358c88100d9322041881a7b00da6370403b64d4100eda350403f64d410818af5a106af51c549d1c805245bc75a932a05ac43ae9d6010eda75806ebb25a81baed96a0769cc4241068a801d8c5811a71a44264ff435471ec9fd3b043b29d601a7c932a040070d1ad4bf8215086010a9421804025909c15682674fa06ac01b3c624ba6d32b071934cac14ee4e64e406b981aacb5ca74a053d6e17192c12e111a81d2a4ca813fa00742120402c1971feda93905e89df03b6a16010b8510806169886810060eba64804196b061cd5addf41abbfed320904aeed7299281ca6d32b04006be41af706ad41a7b069dc1a7506cadfc41931061bdfddf57d53706c94fe119418614bb1770ee435060f42b818018595a110bc10a0bb8290b9cdb8f841c2c47700d8752041bbc0720f3072949e41a662e307f16a2e85a2166 (cond (Nat.blt j 20) 0x53b8fc41cf75ee06406e90036a50c163b073b81cb14a852900b8734050e81901b8e1520edfb65a81010811473155650c6482c10018ee2c19be065fbae3e5ac14ab47a4aa00ff01cb8067897881b78342951628075d41c9f90a38f061f00073e81cf8072fc18eb067857841b77066ec1bf30edb87804f9c1ced5e46802550cc1368009743305a8990ed943806e3650e813f64e047b4fc603b2dce0100eba84041ab29b652c137eebaf96b043fadce01b7eda5a045075a4186c7b8075410804186f83a641a04c5d502811800ea066c81b7c074d81ae8068f81a3afed920905bec037248c1a54d92b044ecfa02e0c42016ba83a521a0400087527052c1d61486813e0020ea50a8172a0eda838052b15f4187106884066a0eb8738057dd96a50e8147e0685ea067e8197c061b93bd2a41ae67260168419a9060fcde81af906bd41829068dc19f10c1ab906adcee0dfd8fddbd7ccc9d506814763f306cb19980072817bc1d605a106cdd5fc02548481005321104014c84c10095324041ba7072f8025d4dc16205f606be81af65724683ed0accbeda8a0729b64ec163e06c9003650d41374068e533699764ec1da6f93b059b8ca65a05d72992810b8532804ded1a18aa1f2996813ee0b75328041b36b7ca65a0721764ec14a30ec854807b3f6a2810188529c3b6996013d8a11816f31d7652c1367467 0x1065dedf654a810019b5066cd6e56b55c40064f0183e060067e81830060c832e186012019252be47e0728419b5065a41c792ed06e065ac1a39067c419b3066c56993a14bd6dc1ba3279061955bdf85c8d6ad86231c21cc86013b70eca738069f250a81ca7d42b07b27f52c106db8006eec19296bf070f40069f01aae061d019c0064f41d6a16b27106360182700942110418340c754180551a3075b0182f2decca4b553668adc18f9063ec1e0cf4ff8025900c106ab01aaa06aa018b85ae72c961a043b658a0106ab01c32fed940905b94037250c1063f01ab04b9009431505bbee3250e8147b0a94ef0a2feda909043dc18692aa0019326260c1aa40668818f25a61465f25e21c1974001d60064c499572018292c1a75661281b63063c47625b87c65b06e1f10ac1065fc3a1c86015a25ee5be0feba8807aff72681065b80139074e8192b066ac18d3d48fd10ea9218058e81b3c00c432505ab41a6d00954030418e80608021d506016ed0da921807fb6a52417ef0b75418041cf04ff4b80fb8718043ae1c6017747a25607c025484c13ee6230648c1c234ea06cbc3fadc6017ac6f65ae0b9070c65d42b0699750ac183a921a06e3194e816b40655320600018fb00a94240419ae6fe070901b2c0edba88058ac05ba4e62a0431014a9cf41abf069d5fc490b731080404250738401d50c81)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x42a4c42010097317043f2e325ce81001a26066c46fc1d32187216b018230b1076841db84d78c4069b5bd5bdd1c836e1d60116434036ea1010ec068fdea5ddc5a81b671684300619ce4079c18bd0c1aab76100183446f062d0b0b4001a22074b83b69ca0100a972204025c84c15a57fc0aa5bc05431080422726ed069941a29060bc18ab46a0019fe066a06d83b698e0100a96320480096431041a2706895bad1984e5d6a486810e106c89df81a3476c631920b044f81b3b13c00d3213042dd8c6010b764180418ae72a069f00067c81dae1ad061dc1db007c1e70793c1cab072a41c3b070cc1c290edb968041881ce65bf3e1201a76069d0182c069a81a3a672069e91ad3e1ca9cb14e01aaa521061f8700cba610448df841a6b06beffb6a4a410ed0ae075310804187956b0eb6538044d003ae99012ea068a400769c1d291a6069b99b81c240095423041a330699c1a6bdca642904037298c100a864305cc84e10a839ae3b65a81fed9429042a01f8017f061a41b81d3d06b0729c1a25064fc183b1772e1d641514916c43b6dc6010698c1a3f7b34ab63b57c1330eb0ecb71804017b068841837060e41ca3064ec1971065f419e907284186506a074e419c940192d2019b36ff7b15375ae2a17e565a942a04ccdf071b9c982fd8901b01c6a064d8973b952a043b6dce01115dd89832dc8601 0x5bb419f906aac1a6d0698c1d27072d59c41cb31256b70eba728041be80ef0fe8758047061cc1e10062dccbdf9d7f01bb543e06c959af2e190a41e8fba6a043a190e01001e24079184068fc1de706acc19fb0096423041ca0067f9ba90e41a660fc66a0736b00e8751804073acb875490419f7071f402200742c4068c1ce01a2a06ce8a072801aae00b7534045d81d37061dc02e1cd81066e83b18896ac5803c01864001a61067bc7f48076fd2c018068c1e6f06c00db984044ac1d367b607306e99ea65d21b0400697fa009321105d6a4c681760070c0072f7af069a40067a07d81a81db45ba068981a2272e068801ab006cc01c76071d01a68074b819fe07481eb83904e01dfb3018b257c0e7125067a9bc03a46845066c81ce6da653090699750ec1066abfb50ca415e0061d40067907c81db00665b672a068881c72074a83801aac067e819fe071c01cfc06991ea819fc134077dc8062b95e038c48419e60e517d0e26226e60e8067a01c6e7a806a80186a068a81b285ad471061c01ce4101bf20e7a63d42b041ce5b8ca63a043895f418360001508481539421a041ce1775064bd7d43b8c5d482811270019ef066f47ac19e10719c1a3d069e402a549010e27b07f2063820e508681061ac2e1c42010b90043213043d9689b840254c84106193fb50824106acc1cb7719420a04c5508281) (cond (Nat.blt j 24) 0x16be325fed93290432dd0601b74d93b040063d819498ccc00079d01a67078f09d41a6b7ab06e941979075f41a350768c1ab70698daf41a3d06b8c1d7b0e9074077d1a072414d01a210ba732804b730728673515c4c941eba071c97d8025d49c16c3a1486010bb6403a1d5010fb00ba75205bf83b6dd601b7d942a06df64ca81fed943907b67d0ec13ff072dc007bc41bac06ba01aaa06aa03f83d803b6a5416ad52c0eca658041bb2dca6439041a25574074ecf07aac1837228071f40266068f08d01d6c068d81d6e068981a34068b82e8194010c84813fe7f10f44aa1c18e108532180616e9ce8185a943a043b6e16010eca85805bf03b000689c1d65102cd40ba753804192edca7549049a83b5bc43a4023c0b0078d41dfe741dbb6d8772481d7d072e01cba075901b6c06b881aaa068f81a74067f1d52a42c10aa7bf65b9439d8e9ba47068ec675a942a0421d4860112b067dcead3f0fc9f951fc21d4ca01067d039c38038460e30f40e265a940a0419e5008d81df8301cb206af02957076d41d77072d01a6e0aa5546e00e26350cb751805b8c1d3d067d5ae41aa37b965a921a04186a06d91076a078b4ce82d51a5d82dd7652c164a932a04a8032d946010ba4f0cb6d94b05ced946816224b543675b643a0421cc42010875318041a80067f4776107f30a076a01ded068c41a656f1 0x5dd5d946a81af700b881ee307b841ea806ca84d838429c1df0077a81de806fc81b6806cc01ab806aa81ab006c901aa206798183e7f806e009542704ac0025d09c13e61b24b41294f50a842b00a7521041b692eb0edb658040372d9c124036a580106e881b3a06bf05a01c2e2a97200750ecb658043b2e1601137dcb642904dcc26ac101bb306eb53815fc1dab07b0f74fd0ad015dc1a640063213041909c0006cd1aa41cc1bb0372001eb406a9c1e7c2b506aadfac184eed3a8a912a41dbd069d41b2306cec4a42d01e3407a065fddc5da5ad03b6e12010742e156b00ba842041ee00668cca612a486811ff0a706cf9d5714875d4fc2e99060136b0632380668c9f8cfd76f50854318041b72362068c81bae6fc1e80843218043f21060132132dce8100ab01b7856b06a89f88ec93841db4069b01bbc2fa09e2336f0504b44001aa17e106cc43fdd6e90e8142636a67d36553000aa41b2f069fdefca2d24d8d54bcd90da4d9c214c42011432dcc6012fb731920b06dd364ac11bd00a92dcf64ac1b7d943a046e8698007a80a841aef7fd34e9c1a777b74b6735076a41a6173d061315814801b6d2704755382f706cb41e206a006c9c1bb10f51303294a532a36133c14029d900152674a921a058ad9c887ff3fb0e8741805072c206009f43c4196775ba64a04cd92c0e22308541080421d0c601))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x41dc032d14ad5dcc1b6f7f500ca852041de67a8076a9fa9f81f88bc9f98c901de22fe00fed9506d721d2813212e0401b66062a81c202ba6b600ca41ba706e8df9cafcc84007bbc1afa505f018642ae2377a416b16c196ec721bd41976074e1db81b6a72f07cdc1f33067c8ab58897b01ef9079bc206e919ad206fd81a24001eee06be419f94c5ec18632ad2367a316a16b156e861dbd01975074dddb41b6907de41f775bc72e07cd81f322ac5eb07be01e6e171101c7706eac1aa306a9c5dc1c0c81bea1698c6810064321041bf5001eeb06bd8c91017806180aa88cde8059c5a0036e98c176906d95fac1da15b6009751504025c84416ee065bc1d312a6728067bcfc81f3007cb01f735e507bc81e6885a921a045bd99cbe41aa0072901ca007289ed1ed8b98ad8a076d88e0b91bcc2d4c8601071ded729ce81517320a069cf64ac100029d0d410ba73180401d0c4810001cc84c12a60a3001ae706cf42e85a43d14077c41d711ef06bbdeec1b7506cdc1d7f73b00eba82043aea16010eba6580500ea0a20f00e87528043a1d4e0100fea84041f61065f41c6d063ac1efe066f41f3f0e85108041ef90e8531805688b9ee9b70ac1071e08063bbabf7268185a643a0403aa590106fcc1be51336bcc963109041d200ea631806e9b70ec1001b75ba6dc4b053e41ce8001ab506c95ca46a41e7d (cond (Nat.blt j 27) 0x110780cec0370067f01cf4073e8da4192a071001b6107cd8dbc1ec78c18ab62207f841fbf624618981b81bdcf019bd075fcbd49f9ed41bb1060dc4c03070d41baf06eb419fb6387b37a7073e5da729bb4ac136c001bb107cd01b3f36d0791e1062a4bcc9f1ecc1baf060d4032a150107be80329d4010789c1801e25517e01a3d5fe07ef41fbb620622077a41a81adce019b9075ec6b85c01ea5068d4182906094d8c3b21d60100feda5048a41b2f1e0360feda6290418e4066e91e6e36992811e562647a5f35e6065e419a16b32dce81be17b5edfa85a043b55060154da63a055369ce813ec5f9fea6329056983218c6015e4cb8ea6b05da3b23e5ac1065ddce4fa8cf42d504201001969070ed6fc01d0c8411a62e4b5ca84a041973077c5d8f2e369ac1317620a051d01a69001ebd06ca81eff3380641ac061d17ad761c9419a6075a0af899ddf81b7a06080af5cfc1a2642907d9c1f6317b17c07ea8029d90c107a815282990ca010076434041b018e516f283d9cf41def00eca650401d8c4810dfc5f9dfb4cac1de973c2e973ef96310904033106dc41b6f066f41c25775769072ed372bc64ed2b06d7190e81001b7207bd41b2068688186a2b423d7aa17117231784d39bec197c074f9dd01b7007e801f7e5e373507cf41f39133079a17c81eff079d41a201c6081b6e070a1ff9dc9c841c60 0x4cd8007dfcee019340e417d0c1ffe1662217a5068a99dd8dcc07bb85c4b0a0e52f81a22068d8a9818b00ba3351f4207a0007df8edc38c19333f47a317c0ca6528041ffc1641ff7a3068a19d4ca4906a9929c1eff0dba658041b75241eeb0e40ca6518045b4032994814489c1aad0718418e9063ad1b97a1999ddc5950061c450748c196d22a074f4cc0eac5c8addef81d8c4201b5ca63a0698f486c1005d032994e01069f8c84372996012d30b9066fd1b4432a3a5da64209042b545d082813a400ea8029908c107afc9a7fb690a413f600dca4306df690e81b5ca43a05ea9ec019bd3f97ad001be20747bc24007ca01f6a24029d91c10ae1671f607cb01e38078e8032994010709c1bef06ddc1b7964a921a0448818b6062e02e9946013ac6eb6327a6063fc1f801d50c4107e76b067a019f04a463d5b3771066c87ed8902e19060113673d06eec1b5ed43fb19601001f6206db429c1ee21ef0699418b762e63f73f3203217a207a075dc02e9d5816746fa2a907ea41e82e95060107e91d9819e7076a41898981a6b2c02a151c112e329928162308dd41e2d06ff41be55f96f86ba63676a018fcbf819f66b90719003757bb06edc183d077cc1fe718182b07f958a98b01a3f66fdca620904dcc4073f87941a700718818f06b75f31bedca6329042e98c6011e207388197e07362f36b00192b)) (cond (Nat.blt j 29) 0x1270063901c28070f8e88186232b00285e7049c9bc1ae107cbc1f2506fac520caca2780708c90a1cc606ae41ab72342d70fc31abdab81933070948941d31071b4cf421c1aa1101e6b065c401261bf0698a0e994a817e606ebc1b3907ba419a306ed4be9e98012406af9b07e3281d907c8b29b712c127426b07cac1bff081ab306f9c1ab51052301d30f821aadaa81df50ccd1ad81a6900286412226a067b01dfa62b06fc8192c338072901ffb06bb88b1aa4880006aed807bdca64190401d90401dca640904c881be24c3f86dc9981ab006ab88ac01d04081343c826a56a4064a41bfb1fb067fc1d27071fcccdeb01b332e7069bc197b7f92f222632c001be20fc00b87140402e144012bf2fd2272621833e706cd01d24064901926517640a05a80007dbcfb03e0af48946c402a194c176a37026b06acca9c01d4408106cc000f5075b41e801d4400175b510a0402e1d581001bb73e5182ea146011a53bc00865100729bb52c106283fb504241069a403e007b8bfb69924123d001f6307e94ef8191d0ea1a323206aa01f274890ca650804a3300ec0fba658041ef20a089ad85a8895ea420d0fdbfc2d0193c33972823313e00eec1d21072a418f906484ec81b2f06d8c1ab9077bced0ee019770bc066a4ecc007e84ee83985fc50a0805a088de9ce07bc18060068b19e5eb43119836990ca41230 (cond (Nat.blt j 30) 0x436994a010119d607ced5075f419a1060a018e54028b3061e81f710709cdc01f7d3c88dec4e0a2841aab06adc1aaf06ac41e3f078f41e71079b41ffd07fec1971065d5187c652a04fc81ef2326feda54907b6be52c106e801b7e06de2e3694a8187da42a040290c9410cb821804bc8da43a05ffc2866738652a04320c860107b8dcbc2dcc8201b7c653a040650e81f2e005321205e8c81c1d6f065cdfe818b70d86528041f6e77c060941bea7aa075e81d78075d01aee063d8ae3b63e5ac132e0ed873804bc9f8c23e237806591e010d41d752f53eb06cf61f6996810028342fe06dfc1be5069dc1820001f7051643207d981de807cf01f68065a81c3c075b08f0032a50c10759c1cbf0728c1c272ff0eda82804dc8032509c10094200041bb407af01eaa0a18c1b76201c22064a15c49abfb50c241065f4407c841b79069c41a737fa00b8724041be206db01efc06fa1df9ee5cee0868122e00b42a301a380a1b81e2806a901b6c067d01b74367069f01b787e506aa1fb018a83b62aa2fe2ff362321066d10dee9b64ac1060c60e98868123d363001bf920cd8be03ae1ca01069a81a6806aa01b7206dc0bc01efa06b98197cb65c92b0419ff069dc4d09fc1b7327e7e07b300306ad00101a2f005075f80141db9004076e800c287a0020a1ec0271129081e7b0c1e796ea06fcc1935001bee128 0x418ee06c809bc1ee03e6012d42d82912076ccd43206b07accfc81ae50a3e41fbf071d4ef8286500d9625041a744018e707b901b2200da64304a07ce41ca900dcb87041caa06bf12fdcd81eb8da6f94b07b5be52c111fa81a3c07c88186b7f7653d92b0432e14e01062001f333fb061b418a87ee428c86d94b043b219601002ac1801ea83e707ae81af8069a8fb01e47076a001d50d0106adc18ad07ecc032e1d014203b80b207ac8036509c1c43d92b041af0067f01dbc07d0029818353bf060d110028c2a01c760a542100dca67041ab1641ea10629c28613e006accec81c81fb7078e41ce506cd42833060fc1b25074841cfd073d4196106bb43b6a12015c1a207e506bd00324c94144182d771060f01a217e87ec060a802e1d1017ec3ee7ef0ecb74804187e3f707d8772be5ac1141e24b4c853a042e10420184a521a0460dfec007e078b01e2a37c062d04006c85d92b047426183fadd2013aa011d81e1fd6e3b696812f53adca5d92b0694f64ac1b4ca53a040471068941eb707abc1eab06b9419bf0679403698cc13b6ed6f93b0432e15201b8ed65a040076c81d3a06f981aec061fc046b681fa10a2dc1f3f007542204187d4a60a3b41df0601da006690182b10ec5e8c19f607af01826076d81ce82ea32608fd8197806ac8183706ff01c2206ee819ea076c004690738d180ffc19ed))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10bd3a47ff87ba53a040069fd0e0e881fe3072bc00f32f1064e0a074d019ba066e01f7007db81e22075801ce8181b28074a81bfa069d819250729018ae070b82c8207f9836f6069f819fa1400739cd378065e5dd4ed819f96f6013c01f6c0a3ac1cee078801bf8073981cf20a1bc1c2a87ba52a04ed01979065dcdec19fd063b8197d943d92b04de01cee3aa433070e81fbe379072a8ddcdf4dd80066cc1f69066d41f6b066c4bb199c1ce5066841e2f075acde5a06abc1c7f062a41b636383a1069f729f64ac137b37c73a652a040072f13a8fe403b6e9c100edb82043b87d65b041937073e40072e039cfd4192c074a019ae07d902d41f0707b901af6a65d92b050891c418640629c18650a3c81873008532404021d4dc10c02550c41069981d34077369019061f4187c07ccc1f31069b41a37077dc1b33070bc0072c83881d81ebe3fd0a498fbc2bdd076f8efc18ac141aa000d952504b4217e00da5438041b2e069c2ebb6568106394ef8fd000e00bd641dba07206bb02ac286c079b82063bc1da2061b0cf0186b060ec0072b42f02fd2ec1e6d063fc3b2e1e010700a3f8036588410a8581db7450d9706b9c1eb7062f4fd8fa01fe30a4e81ee906c9c0359090100dc647041ebb3a1068b4242f3e707b841b21077b419b12f3069fc2b8fe400ba07b981b24079a018fa079981f3c062c41cac (cond (Nat.blt j 33) 0x41f714e0b7ca32a0403721941dcaf93b0538801311340a3d4292c7a6064d9ee41cab079e41aaf754a93b041934064941f76014c44bc1e673ff074941c7b4be064d12f00582074f03fc1fae00282b550e01fb50a4a8a0a08c3f41e65069a418f000db8650420020640e30a0bc00a0819bc03ae1d0112607bb41b6f06dd4707c95ebedf194a81067f01a36068d01fa80eb6528049ca5d94b041e34b7ca52a041c61001d6b12512752606cf14b028e4064e41bba06ee018753018720a088dec286007eb01fb4075801f2406cd818818244632ceb42ec1f3207cb01aa406aa81a38068e828ef061ec18e207e90907de018e1062d0a37f0f03a01dd4b166946a0eb7218041e33421071843aedf290a81c65d92b0772be52c1ebfdc6a040075954801f7207ff0dd4283a07e98f802f41c3c17a0bf0e0b7ca43a043a8fec00ff4fe0a39c1b34064c41aaa4614633be0bb0d86538041c390bc0e70e8001cee075853f04801ff83710a0d8fd81faa078c81d6e06880fa81ab407c81306be98fc1fae073c01eb20f6003f01ced07fdcfd41f7706cc4be8206784192e3bc07fbc28ea06be41f2707bfc1b65067fc02f90c1f76b87c95b04ee81ef306cf404f80a3c428f32f70a1dc2820078a01d66073b81cf6072e01c20070c81a7c072a83ae94a01062cc61390b3cb7da6b04e82df694a8137e76c0c1f67 0x51015e85f8287c0a2c14541f2a0a2901d3a0a2b81dbc062a02b908c1921001fff06a4f1005dd5e01fa80ba4328040190c9410ba43180428770a2ad0d41cb14630a1d428a722d00fea95041c2a06c801fe672d063b01b24470063981f7a064984c47b8407607fe801775730a1d428a946106aacd381f230a1f41d330a29c1db556a43307e941caf133064bc1ded06bdc18b65290a7062e11f2e3699681015c45c9e8c28730a29d0c4287b074dc036e9cc16bb0a6a01ca4074c01aaa079b84c0b9c64790608c193d063dee3690a8106a9c4c03ae086010ae2351247ba064c01f6c0edb5380418fbb5da42a04192206188056b16f12b0a1b428a114607bec287f076b50addc1dbc361c86013f907ef0207e136078010d4cc8cbc1d25015a05b05a4286a0a1f803fb68c100fda95041ef60a1901ffc07fb003fb2d012370dde81b79c64d92b05fb019e20158c28650a1e508c286307da41c7fecaf94b05f005881b75fdc642905fa019be00286107d941800074c04fc1e91b419a4076801a2607ef1abc1fe407fd01b74075e029200a4dd3a93a53ac03add5010769c1e6b0eb5428043ad4ca0106adca65a932a041c72071c19d5611f801fac7e27b906db81b7476fb5c863a041f3f071d721b64ac1553997001d29466079941da1065f41d79067fc1fb507ecc1fbd07fb5fe8192a06ae41c7547d)) (cond (Nat.blt j 35) 0x10a8076bc1aef07ba4187c066b01cf708e841fb7075dc2a2372b07c8c18e6069b40078995e8a065881b22016dc6e528c18a60875428043a1d520100875440421d50e0172e07ce41eb707ad41c770a4c81a790a7fc1a610874108041eb0069b01eb8fed931904282d07ebd3a4287506cb428b907b8419b0069941afb379075c432dd520175ba32a06dd764ac175ba62a041a31073ac3b6dd20107390bf8182b74b621a06d8f64ac1cb6d92b06132d8e81006ac6a169c29350a2a428bd06106207cdc28b10759c28bb077a51d55f919c1bb506afc6066e829f3079a41c2706ef4193707e954f42ec19ab6b64254b06f03d3f560a1b4193d00c874205cf41935061f01b260edb548041ea3064c41ce307efed768ca81edaf93b0401a65a20a29028b847006ae9c741f320a2d81de407ec82076e14e07902d81ee206fc01d34065bc01a55a10a28c28b746f06ae41fb35a70a4bcf07ec41ab76dc07cc443ff0a5f850619090c1eb506aa4029500c1060902cc1d3206fa81b2c065b470a74270a1d0017e1a357f0a28428b565a076f51b41ab507ebc196607cbc1ab707ec5694ff47065f8292d3436990a0100a64330418600a5e84e42a2007c8d0f41cb957406bec1c2f0a29c1d3d184072941d2f4270d0982a6df690a81072d84e4287007e8908c057b0a7f81f210a1f428b143b072dd1a5eb41922 (cond (Nat.blt j 36) 0x1001df222422106a067901895a428f43e80a9881be200b752504c0a3ec28a50a1ed3e6dd710ac1b75c92b06dd7252c1cb7543906dd70cac107ed81ae0077d01ab207ec01fae00dc92104cdc1feb3aa0a3842879068dc0370c94100dc42504fbcfd4ca12f1d698868106cf81afa071801c681ee0a088283637b060ac19e9061f01ea83e93f15ba3f6da81017d07d47d160a3a01bb6797005421604eec28fb07c8c1de9076ec1db706a9c1db306ca4e90b3780676cee81d29061e41d2b061dc1afb281d2f060a01c27060acfb89641a90b0401504081087510805d6d886810670cb643804e069c883e637e2ff4b32a528df5d4ee4ac1282a84a828a785c643a0401eb1ee5eb1ec076ccdf1354d0a2fc1bad069fcdc01871077841b2107bececcec8186f06bcdd6e90a8107499ffc1bfe3e5060898e1a95d6e9ca81073fdc0a3c41da947207d8c1dad308753b91b04eeccfc8633069b323b6da81005310204ef8dd92ac9f7a3f71a812f8c87d92b04286171906810a1f403b720bcd0801a663b6b64d92b05ced90681006fd6fc29be25d52e4ac1066881fbc07ee8fc42a282ee0a984bf01f6406a981aa206a90283c36f0a0e828e800a754304507bb41db3dcb7549041d7c076e81cf606bc831a46ec0087534051a818324644e93a9067fd1dc1dbb4740749c1d6b46646500282c0720608000c1e27 0x400a7f0bd8007af802a58d01001ebc4e1002a3a00975350400a9c0183d002a6f0608c00a9c15e4026c062002a34009752504026900765200400a9a18e000a99d3002a664640099001d908010099002e4c941008fdec002656000a8fd3e4026100932070400a8f01ea20a7888ec8f88e98f590a6c1044af12c829770aa9c283b07bc4843a0a9b02a687829c28f30a2e584ab0638c02990d414969c27aa075c8282e4fc06c896e57884a83fc0078b41ea00a2dc2aa50a0e4facfa92c0297553552036600873240445e0b87c32b06e1f24ec10a1c0287806e801caa002a366370aa8428355a24c1eeb00964250570a0093d96cc8124008d81e27233635564069ec1e7706bf428b30a1ec2a7f0a0cd68028eb201c690a195607f075b41d73068e0762c281bb142400dca33061f68ca81063e8286d85ca32a043b61d601063e979428eb1fb5ba00dc8630400a8b88b40299094100a762004907b850a82a770f05aa018b188c2a8fec2866008bd8ac8a4024c8481067f419b607be01eaa0f906ea828bc06bc17b81976c93d92b053a5d06a42c1b54c93b041d3f2ea729001e6b6262270a28828bca64d92b041eb51829e536806547a0a4fcedc1c3907ae4283500643240401d90c816be062ac3ad90e0143c0e87438051ec1c330699c18af0798c1ae906b9c287f5a7069fd6b42f93849e0bcd9b01a2c)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x41aff7ee425741b3e39df800f20a0808841b25069066e820a7a029ae42406fe10d01b39065001b303f80cb75380419fd06306fb13b53c1fb000a9942a82a31005e01b6100a754205c1a76aa003981fba0a4f159818e00bc0add8292a6770ff0bf128066c01cf0071904b53d420a8a029a80f046a06ed01bf20766b16b2079881aac0f806be400fe0be0a8cc283b06a0798c1e61079a52f42a82a00372ddc106ca5aa1ac56d01eecb7da32a043fb1d6010fdc7eda6a04032737d00c98fa40724edbf98b0407226b801c84bac07203bb01bfcaf006fe26f01bf45ec06fc4b200bec4f802f8063ac02fa0749c02f9074a002f8074a402f7074a802f606a9402f5754a92b0402f3074a002f2074a402f1074a802f0068d802ef06b8c02ee069ec02ed065b802ec06af402eb065c002e8075ec02e70768002e57e900b90196f00b8dfec02e8079b802e10668006e207a8806e107a9c06e05ae01afcc8406be6b501af51c806bc53d01aed18c06ba4e800af5ae7fb64864101add5dc06b657201ad7fb64c24101acca9c02b46b25ea01ac7fb58824101abd3ac06ae6ab01ab4283700ac0283a00abc283b00ab8283c00ab4283f001e7a5a2001e793b500a943b6a460100a8831d8860100a801aa5001e7306ac40079c96bc00a6ec032e5dc10029bb00ca9670400a6dc032e55c1001e6b72a0029b6268 (cond (Nat.blt j 39) 0x4bc420a1b01afa6b40a6d01ce2077880b7c543a043ad50e0100eba5407aff7168106e8f15364ac10be001fe70a1c41abc0029e20a990812007fd029760ade432990e01081c7d06de0282d5e0070ac00a9802f46067c4cf036990e0107fdc5841d2706fec29bf0a7e41c210a5cc40adc9d6990e8172506ea01bbe07e907fc1c284346e706cb91901b02834067c0184183373a853a62b04047106d9d1f81c260110f907fb41d2306a0a5bc2b3c07fbc4ed2071dd41600ff0abfc282d101b08b81a2806cc8a0760ab8030a8ec29bb4a217f13e5b906e941fa107094e06dc1b947f07fee3f71a8100f0680a5b42b3a139412081a81a26202abe0fd0a0ac8b01b300740f707fac1c7513e0abf41d210a9941f1280d17d00e12f0a5b02b391383d10fc0a0a81cb8066ec0298c84106b943d41fe9071cc4f02afb0aab81feb0aac83941cff0660abf53f886ff07aba3d92b042913b11f5ea01e7217a0b9074075181b3906bc019fa150841a2706fd93e830700710cb74380419607f54b55e84b24b77ad4b3001b2b06b92152e8ec14e14bd4e0130003d82824072c819b5067066f8183b06d06ca401c2af71310aaa1be4dd8e8c29f31f207f942aac4f812807f079b41c03bc1fe30a5942b32201c6d1360dba758041cd399bdc1b7a00da752041c210a8d480bd07f9c29e90a6bc1bf912906906a 0x41b7b6380a6078802c829e8002a630a2f48a41a6d0ecb54804399be81ee40ab068cc0060b84f41ffd0a08c1a6f13f1dcc44b01a785ee06dbc2829071a41d3f0a09428a90abc8032dd501141d262790ce069c41ba906ed8be429f006eac3a81bf4071901a7a06ebdbe11842e9c9520fecb48040069c45ecb54390400a1d01ff20789830029b37e10749428eb07bec1eff06dc81def002bec0afa02824071b02a220a8d83f04d81ff60aedc1ff8066e5dc41a6d17eb54ca3b0552e9ce8132216f0bf162009632104377f5ff00dca65051e1ce41ae377b001c44fc2f15b85d028e5073941fe907bdc3c9cb03fa9934cac1729001bc2a330a8fc1ffb07ff41c650a7ec1c330a8bc3d41ff5722074c4287b077f42b001d508c10a93c286a0a6073e01ae80698c29e2069b2d329ce811ad3298e81062cc40aab4c873a041c330a8ce15324ac1069c82c81eb00a588389bd40069074ac29bd07fd41c35061d81a7143a06ae8182276f060803840074a829bc07fd01ff6070f829f4070b1d801ff05f4caed96a07b298ca4146c0730e3854a63b05cdc1a6d478061c801230a7b829f80a8a02b630adac2b24072a87b1bbcc0a8901c3a070e03a829f02f02b336d6b60eb87480418b4267662076ec1db9076fc2843add52010eb732804c90296d0a5fdb9c1de1073bc1e3106e88bbc1d630a0c6d5324ac1)) (cond (Nat.blt j 41) 0x16604fa0151680adb02a780ade82a7a0a0c01fb8072a8ec41cf8069d41aa606e99d9dda01be90b0d02c2a1630afc42c260afb430aebc28220a08029b20a599dcc1c2606ff0684585eec1bbc76f06ebc1bfa078b01e34b7eca6a0568829eb0a7fdeec19f606ed0286963e0a2ec1a6e002a7606b8c5982b78072a01aad0aba03fc1ba457206f9c2bef0afac40ae8148d4901aa40b0a02c2462332f0a6f1d941b6007ed81cf60a0b81c7e071d01c7a7b872e47706d85d9c1bba72606efdcec1bb313f06e981ba70e70a6b029f00ecb438041c2906ea32f69d2810e80f406ea800af57507ff41c7106df4f06a942a2306ec020ff0bc069a828b3002b95d01ffc06df04ac3f01fb2073c82ae40fb0a3b03241bbb13b06e8c38c1ef40a7b01f851ed3698a811c007ec01cf00ab883e428ea06e9d0ee1ca8107da41eef0edb438041ebeb4da72a041af80a20a79f2f6992810cb42180400a656c12307ea81cea0a3902976077f98f83e6df698a81068e01eeb0edf6992810740679c1eee0a6e08dc2d000cb7428041e03b01a3c0ac0028559c1fef07ff41d2b0a2fc3a03801ebb621068b81f6306eb81eed06df18e429c1e210b30a7a400a0b028280a0981c6c0abec1a7206dc9ccd7c41a7b0ab0a6a958040a9901aa40a2f81ffc06db81d2a08196506dfc18b306bc41bad0bf07ae9e981a2d07d881eec (cond (Nat.blt j 42) 0x41d7d06a801c670a18c1ce90a9fc1e6b00d9420041e7c0a4d8584bc18c14881f647f84707f935fe8016e17e071fc4e86fc28ed075ec1a7e13006fc86801c651770a2b4f164074d46103844d81a34064bc18ba5212e7411bc03721841a63d92b0418247a82bf01fe82e1e9002d50d010a68c1c26001bed17b07180283c073882a7872a6781c1e6800eda65048902a290b47f13757bd06b8990f64ac17eab7ed64a069d364ac106efc006850f341bb906c17406fd06d01be206fa02b6477b176070ec2837072f42a737a207fa48078fc5ac1a790dc9729b64ac1079881aab0af7250a3a8048d06fe84b81bb72b70eb531805de05cc1c3816a1b106efddfc1fe6078f003250941b5c943a06d4f24ac10621c2b3eebfd98a045901d241280eb5418041cabebfda8a04ba018c5ac1beb0accc19371ac0a2e81d68069ac1bbf06ac02c347ea43c123fda632904a91da0ab8013006dd1bb0581ddc1c24001aad0b0c42c2d06fc02bf876f16a069f02c3b079d41db9074d44f429b900ed3250469c1d2e06ed41e3a0a8981bbb0c03b607fcc2a650028e00a0902bb3069e41aaa06ea81bf776b76c06fb42c380b0b859c2bf5079c82c2a070b01c20074e0292e0a2e84e829b60a0a1dcc4b42e14c2014e71a4164072b6ddbb52c1072f92d81bb10a9881e2e0a7b819f90ef4b5069b2e3fb1a8106fec35a4 0x1641faa0a8b02976075d87086dc6d81c7a7ed762070981c270a9c01b29070a4183216a176070b001310b20797e406fb81f81dc1cfd601b230b29c2ca30a8ac607ea42975075d5f947801ca51b70708c2bff06ee07fc292d076ec1abeb63c92b0428a0074982abc073d02a3a06ef81c6f1be0b5071941af1202ba700ba636042e8c8601081c23065b01c3b53e53f4ac062e018b9060065d41b01f7406d1a62ff7b9002a6b0fd06c901839004b01ca8166060c84ec6904e43b550e0107dc553698a81001c2a1b8071f42879073fc2ab50adf92f81b386b50643ba136060bced8ecc1bb916c06aedd9e16990a810a9981aff060a32d7652c116b0f00708429ad784fc1bfe06b8c19260f5537538b5c843a046a43d92b052bf29364ac10ba4218047bafd64a0429f602dfb69281b8eda4a05ee81abc7bbc84d92b04085a421a05d690868106089fb54b48007a028f6076901aa707b06fec189eb86a41c6e0a1a81cf00aa9819c1801cbe073982b6f06fb12bc1b2906bb02c700b1b01fc1c2f7ad06aec79c69c58c1bf50709c18f9501ca872a177c63d92b04716c242079d4c0e26a55050a3f44985ddffc59418210608000a2d01d3c0e813d068ec193600c6430042a2b5270abbc4a13dc0371904101ccda850079c48b82f8297b0a3e4489fedf9c38dff5495ff149949e9cf58ac1003cc78428ef))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x41827076dc2a3f1e90aab42abf23207be41c600a3941ee5076a41ebd061a42a790a006aa19005902b01c790b2842c7d4c2ab80e50b10aa074c1fe07cc1cb80a2d01d3a0abc01b360b2e82cb67f7070d81b25208c47c41c3f481ee6081fdf84186806ff01ee4002ac1b35072887c520e40b01c8c01c3e081da7071e07fc2ab306ea81dfd0ab8c1b3407aec1c357f71f20a91f0443a01c700aee019bc0a9b5ef087bb072dc28b3074e42aef0adec6c188c2cb95c1d88b018ad101aa633407fadfb829b77fb07b8c1bfb002cf50a69828e2075981fbe07bd3f10c824107b841de5005806e06c46bc1fac07b801dee076901dfa0aaa02ae017206cc42dd0ca0123b077bedf61928123c16c004f41c721f90aab41ba406cbc2a677b60054326042c790b1d42ab07b40a2074a1fc07ac1cb00a2b01d320aba1fbc1bea0b2c82cae070b83847f81fb40a8e01fe20a68029b0076801df6077982abc071b01b2d0b54328072dfa5ac1077a9fc4811da81ce81b406b1682380ce06d069f41ba97f20e47f41b207e8019ba87da62a041fff070d006e47b51657fd060f801e6072ac28a7074b42ae37f23293210a5cddd83ad4860152607df01bf84fbb5ca62a07f7298e41073f1fc001b81b7763071edfb8007a7e61e10729828a2074a02abe0b307f078073d81cfe06c902ca80b291f941bef070901c33 (cond (Nat.blt j 45) 0x10a3a41d6d302b230a1fd2d81c3b0a184007888283a0a0d02cfb0096301042d2c0b0902bfa2290acd41d650759c2baf0ac8479029b50a1ec1fa907eec1dbb0a0c41aa00eca7280428340ca7328043b6dca0172e263072b01ca11d7f03b2dca0122b0739418751ed1ec0f262062b0abcc283906d9019f300d319fc2bff7655be075a01d660abf82afc0aea828761bf081d2a19cb01a34074b81c7f0abb07bdca8694a858d18c8030b7645bd075942afb0758c19ea2169c1d670abf59f828b718186aa6c932a042074b01d320c1b7b06cd5eb82ce207fa07a4016f0abe42873076cc1d650abed8d1ca42ce70619c2a7b060fd9940075902afa0ae986ec1d620abe01d38074c18f01ba90aab189c0216e41d610abdc2871076c41d630abe42ba51ba67a0afe82be407495c9c1d37074a41c7a63b1ea1bf72527c62d62e62f1e707fd41ab062600719cfd6e02b2c00dc933041d610abdc2ba31b8074fc2af50073211041d3c5a06770afdc28b00c28b81e71e4071dc1d2c2790a572206cbd8aadf658a8107fbc01680abc8286c076b16d01d3e0abd01d26072e81d24071c98b4183f079a02aac002a37067e16802b710abc48f07b88f48f82aad0aad41dbd07b9c01660e70b30ae06c9c1b387f97fa071ec2cbc0a9c07d42ca30b2e01cba0b1fc28b6074f02af20ac074c957bf2c30b0f403f65881 0x10a4f4293b3ac079841a39076841da3075e46a818a007d0ace47f03d05fc1e27072f01d7166f67d62a667065dc2881ca284ba63a059940298c9c1073c4196407fcc8c07d698fa4ac1065a00215048163fc8ea65a0419630ec8418058d58ac00636b50b0d42d3d0622c1e323428240abd02af60a7b02b7e077b028f8075f81d7a075f02b340acc82be00a7981e201f507ee81ff40eba328042861662072fc40b3802aff078842afb199f81d71072d01d6906df01feb67562f071a41ab006091456dd764ec1073e01d07fd8cc2b2606ddc206ba418a1176065b800ab8c2ae1184901a2563d0a1ac07de1c90abc02af20ade828f4075e82b30075d81d780acb829e207ed8283e63f061942ce10ae88329d4e010a1b59dc075c06ab02c2b7750b4dc51c2af00ade028f2075d82b2c0a7801d7407ed0283c63d072e81fee075e02b2e0aee87bc1ffe0a7981de60aba82aee078b1abc2c2f0abd8186106ddc1d6a072bc1d64074f82b6a73a62a071907fc7edffcac5988183700cb7520469d8b828711a81b30ac846a41b72060e432990a0185ca64a042abd061e802370a7c828fa0096303042b27075c428fb5e90a0fddc005daa41e262c9a4283e1420a7b0292873e0a9e828660b3b82b7a2600adf81dfc5ba0a1a07e029f4076981b6d0020ac9c1d710a3ac2a7b0aed5d9000aef37298c241)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x163f0a7a02d230af99add895cc9ae01d7e6e87a40a4b0f06484297c01678accad4281bc89d42c380b0d82b792c2b7d0adec28e926b078a4a071f48fc9a41d37074bd8e81cef061e81821074ac7e41b23182ce00a7b452ab0abf42ae306ca07f82a656ee0ed9324ac106be58f5b9429e66e7623730075f1b98292a3418ff0a5e80e8fcb6a041d766e8001aa806cd01e7b77e002c3364ab8ac0523a074c8187567f07b1803b2e081071dc98c2b730a38c1e2341bb01da1075ed9c9b957f4890c00feb8405acc1b21074982af60a0a03ae90a01077cc00adc028e0078802bf222907700cb875042c2e3146e8081d7d141a19ec1ae42ea67a66e07ffc9808808075dc1afe5f97ae0a095ac01aee0abcc1df1002b6e0a2f81dfe0b0ac2b700b2d429ae0a4a01e34061e5dd01d2c0aee89d41e6e7787f60eca63805dd828ff07bc41b2c063d02ab70abc4296f73a621a041afb6ba0a8e1c900402b6b078bc2a828bb077ec2bed224201c9b901da16a526d187f0406be8282100a43270422332e51b5067d1a85a8c19a23f7077b000749c1d71061a97d10007b4691af48e48e01d70e8fd96a05ae400ad982be81ff06d075f1a801d740c29be0b0fd9941bed06bd018bc065e82804dc2af008742180418ac63006f898ec19241a707fdc7ec0249f829ac078e81b3d27b06b0b0f41cb1071a98c00190c801 0x1063841fa94a207384019a064f00198076420804011606da000d5073e40082d7f01438f412342d7a2ea0ad802b2e2394e50758c1d34070b829f80a7d81fb023f23c0b3b81df80aeb82c3a26f2c1d2f07791ee81aaa064f58fc02e99501574470060e0032e1c010b4e43ae196011bd069c03ae15201073b01eac00feba7041d654722a10a3b6e1764ac10fec878041a7e072c8eda5a041862070a42a26072d02b620adbba9be4ec107dec1abc00420a0acd81d390a7b82bb827e2350b5c02b24074a82c240aeb02ba2061f81deca64c92b046d02d387a000518df80148ac0108e800c2cb10020b2c800cda40082d21002a8201bec19caf020a8b02bf80ade09d428f6077886f42ceb0a5f0293e63a0b4acaa81cef0ae981d626f46ac62c0a8901e740c29f807be09d98c02abc066dd8cdf858e0506cc489db6f707889bd84074f800662bb0a86fa7850afdc2b772740a3d41de11bc0b3a8293d6390a7dc2d2a2a90ae941d616f36ab62b066d82a23079cc025cc9c107bd89d18b82aba6317bf6360c1b2f22565bd41e206f4fdc4319041d3b002afc0ac901dfc07d8800a40b1d8500cb7650590610aff028ec0a2f828e4073d772dd92410a3942ce27a10a7bdad8206ca82aff06ab876b47a56b26b906895ae000a10a3882934074e18ede8029ba0b0889b028bc0afe9f6f32ad0a99830ab901afb) (cond (Nat.blt j 49) 0x41aad001ac40af941e2f078c42be7062995902b674ff001b1406506a081e26062a830af901e2e0afd81e300af982c720afe8b80bc42a7e0a7d829ba53a5362fa07c802c3c07491588183207988293c07af8ae81aab53f001ad5082be3078b42bf50afe4afc2d340b3f42aa90a7941e6d0adc428f90748d2fc2b6b06c801d3407eac1fb10acfc2a7d0b0ed5841f31079842b69001a41a01a94078b82be4078a8293c401c2915fa420b4cc2aa87f2102b700a3e019a407ec01ab1060adfe1fdc1df60ad99fe400680670694c18847e83c1c280a9d428a10a4ec2c6f2a4077e41abf0a5f4286d0a3dc20adbc1e6d079cc1b6a077b4182a001841fae06bf5fac182907bc02c38077c91d4ab00442d300aa95fddfbc2b6d7f30750030800637920c2d3a07ebd2894f002cf38190293606c941d3f0b4d42aa20ada828f207ea81d2d0018418818cd709070882935079e429ad07af521018a206be02bb10ada41cfa0b4b01e6d2730c86538041d20c8eda6a041cfd5529028ff01978180a70f0a9b028780eda42804036990410a4c840b5b42930079d11ec1967070dce535061f82d7e0ace12941fa447a4a706ef82b6026c4ac073e81e6223d4ad4a185ba42a0428fb06ab91c8ed65a0406c65192050a6942a673e207ae41cf3071e029b507aec1832074d81deb062d0286906ac41c640b6d81d24 0x1003081a4c1429000cbcc010307dc40102c7400510183c0050afd80102ca30040780a498015ac401029b40030aad40082d3f00181d071681b01cc1e370afb42c792ae282bf50afac1e35061e09078b403b6a1011c1ea80ed865804036e19c1102dab07ee81fb61e85210add801d50d81061ec1e773f30638cb88b8418ae07bbc1d270aef41d2627f074b5f91fafaff65a81))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
