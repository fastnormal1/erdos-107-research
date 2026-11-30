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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,false),(2219,false)],[(1930,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4800dca8104013900dba8104013713a00cba85040086004d04dc032ea0c100400ea984040000003f04032a6101004b802ea1c01001d003261c41004a402ea194101100f98650403c0366194100d00c98650402c0326184100900b98650400bb00c87650400b900c87610400b700b87610400b506000987650400f500ba8550400f400a87540400f200a875204045800987570400ba00c96530400bb00b76540400b900b76500400b700a76540400b500a76520400b300a76500400890025c00af0ac00976500400ad00876500400bc00a8742040000001f040261d1c101300d9645040440325914100f00c964304006e008764704006c008764504006a008764304024025d51c1001ec02d95041001e402995041001dc1c402595141001d41bc025950c1001cc02195141001c4021950c1001bc02195041001b401d95041001e402a1cc81014008763704006100965350407c02594cc10018001d94d8101e00765320407c01950dc101d00654350406c01950cc10040087627040000000f04021d88c100e00965250403c01d9498100d00765240402c01d9488100c00654250406002a1c4810000002bc10096515040000002f0401d944810000002fc100654030402801884041008005210304018010840410040032105040000007f0400c840c100000037c100000cf040000005f04000013c1 0x660c84241009ca5cc84241009c258c84241009ba54c84241009b194c84241009abd0c84241009a350c842410099b10c842410099250c842410098990c84241009983fb72e01009903b726201009883b72de01009803b729e01008f83b725e01008f03b721e01008dc3faa1e01008d43b6a1e01008d83b72da01008d03b725a01008c83b721a01008c03b72d601008b83b729601008b03b721601008a83b71d601008943ea1d6010088c3aa1d6010088436a1d601008883b719601007b03b1d9601007a83add9601007a02e9d9601007e83b72d201007e03b725201007d83b71d201007c42a1d5201007c83b72ce01007c03b724e01007b83b720e01007a43aa1ce010079c2a1d4e01006d02dd94e01006c829d94e01007903b710e01006fc2a1d0e01006f42a1d4a01006a82dd94a01006a029d94a01006dc2a1cca01006901d94ca01006cc2a1d4601006802dd94601005f829d94601006b42a1cc601005e81d94c601006a42a1c8601005d81d948601006942a1d4201005c829d94201005c01d948201005b81d9442010068003b72d81005f803b72d01005f003b72c81005e803b72981005e003b72901005d803b7250100500dcb95040680372a44100000023c116e00cba9504016d00edc8604016b00edc8404016900edc820403403b2e14100e00eca85040300372a14100a00dca83040) (cond (Nat.blt j 3) 0x403792b098654190402e6c9753190402eb987531904037336d965431904033c2e7d987609040369fd9650904023037dcba94090403362e198764090402bf9875409040367361c96540904036527c9865409040226373cba93090402b798743090402e9d9643090402e7c96430904027298643090402afc98720904026ed98620904026cc9862090402fe2a998762090402a7987420904026698642090402a3987320904026298632090402789753209040321965320904027298432090402ee279987610904027798751090402f9d9651090402349865109040271987410904023098641090402f72f1965410904026b987310904023298531090402eb965310904023c984310904023b974310904027596431090402f4fed21090402f2fdc21090402f0fd921090402eeed921090402ecdc921090402eadc821090402e8c9721090402e623198721090402e4dc621090402e2f9621090402e0d9621090402bec9621090402bc1e898621090402ba1ee98521090402b82a796521090402b686521090402b4fd421090402b2fc421090402b0dc421090402aef9421090402acd9421090402aac9421090402a81ea98421090402a61e997421090402a422396421090402a2fd321090402a0ed3210904027efc3210904027cdc3210904027af932109040278d932109040276c932109040274 0x51fbb6595241012891f3725952410023af011fd1e4d872e595241011f51dcd82ea595241011ef72195241011e4dc32e195241011dcebbe6195241011d4eb3a6195241011cceab66195241011c4ea326195241011f11ff72ea0e41011e91f72ea18e41010d8f87661d8e41010d0eff261d8e41011d11df2ea14e4100eefe61d4e4100ee7a61d4e4100edf661d4e4100ed7261d4e41011b72e9d0e4100ccb2e190e4100dc3e6190e4100dbb66190e4100db326190e4100ff8ea661d90e41011872e950e4100eef72550e4100db366150e4100e8661d50e41010a508fe5950e410109d08765950e4101094fff25950e410108ccea61950e4100be372e18a41010b10bf2ea18a4100fa3721d8a4100f98dc7e61d8a4100f90dbfa61d8a4100f88db7661d8a4100f80daf261d8a4100bab2e190a4100ca366190a4100c9b26190a4100ee0d8e61d90a4100d8661d50a4100fa4f8f65950a4100f9cf8725950a4100f94bf261950a4100a98fcf2ea4ca4100cdf261cca4100fbf2e98ca4100ad32e18ca4100bcbe618ca4100bc36618ca4100bbb2618ca4100e80cae61d8ca4100bcbe614ca4100bc36614ca4100bfb25d4ca4100c8e61d4ca4100e976594ca4100e8f2594ca4100afa6194ca4100bee61d0ca4100cb76590ca4100caf2590ca4100ada6190ca4100df4dde5950ca4100bc661d50641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1865932b0404eb864932b0405b25ac654932b040526879432a0404e5869432a0405a6659432a040575768432a0405a2965d31b0405a0965d21b0405b1a8b751a04056d4f8876921b0404f6875921b0404b5865921b0404f2874921b0404b1864921b040578572654921b0404ec873921b0404ab863921b04056c653921b0404fa643921b0404e4879431a040566659431a0404b9759421a0404be879321a040560659321a040564546321a040479865940b04056b621940b040569521940b040567321940b0404a7842930b040563621930b040561421930b04046b861920b040471851920b04052a651920b04047c741920b04047b759420a040535321760b040525533217650a040531217540a04052f217430a04052d321640b04052b216430a040529216420a040527321540b040525215430a040523321410b040523fedba89040521524dcba869040522dcba7690404bb466fd987690404b9464ed987690404b7462dc987690404f74fadcba859040435fed98490404f34f6cba86490404f4cba76490404addc876490404ab3b7cb876490404a9434f9876490404a7432d9876490404a5430c987649040464fed9549040462fdc95490404e14e4cba85490404e2cba7549040426f987549040424d987549040422c9875490404aafdc65490404a84b8cba65490404a64a0fd965490404a4 0x1c65dc4b0406eab65dc4b0406e86e2965dc4b0406b1876d94b0406e4c65d94b0406e2a65d94b0406e0865d94b0406eb6eeba8c94b0406ecba7c94b0406eaba6c94b0405afb86c94b0406a1876c94b0406e4ba5c94b0406b2b65c94b0406b0865c94b0406beba6c84b0406bcba5c84b0406baba7c64b0405fe987f43b0405fc987dc3b04067e965dc3b04066d876d93b0405f6987d43b0405b5986d43b040676965d43b0406a76aaba8c93b0406a8ba7c93b0406a6ba6c93b04056bb86c93b04063d876c93b0406a0ba5c93b04067eba4c93b04066c654c93b04067aba6c73b0405b7975c63b040660965c63b040671674ba8c43b0405b8987c43b040537b86c43b040638965c43b04066cbac963a04066abac943a04066654a873a0406215ac876943b0405aa875943b040569865943b04063dba8d92b0405f9876d92b040563986d42b040561986d32b040622965d32b040633636ba8c92b040634ba7c92b0404f9b86c92b0405eb876c92b0404f5b85c92b0405fc654c92b0404f1b83c92b040628ba6c82b04056c987c42b04056a987c32b040622ba6c32b0404e7b86c32b04053d975c32b0405e6965c32b0405fabac862a04016a75b962a0405b153c876942b04053a875942b0404f9865942b040536873942b0404f5863942b0405b6653942b0405a5530876932b04052e875932b0404ed) (cond (Nat.blt j 7) 0x14ea217e02e9d0601a76d94b04e07643280529619364ec12bba7d862a042e9c8601002f848029d906010a7431804e9d1e4ae8073e00b7541042d5086010b64318042dd0c60153c53a3a2a74d93b0429d90a010ba7428042c006d52a18a810ba5408043b695201a5d862a07fb618e41157a42e9d5201875d93b06ebb61e81010fd51d8ca810ed87580449003d9b5eb8ca900a8651805073d77053f0a863280721bb4ec1c86d93b07fb4c424152b1f8c86d32b0723b65a810a8621807fb64c24126400cc01d8c86010b5321804f82d7218e8101588ab4a8c1859fce80c90aa4dc02a194e010a865280493ea0f97614e00a7621804a883ee9d60100a875004cc4b901d4c86010754328054cc063177ecbafd9b04062fbafed9a04062d77acbaed9b04077962bbaedc9a040660ecaf98b040771ebaf98b04076fbafec8a04076dbafd98a04076b76ecbae98b04076d769baedc8a040767baed98a040765baec98a040763766cbad98b040765baedc7a0406a898eba7a040761a8edc6a04073fb7edc6a04073da7edc6a0402aca8eb96a040735ba8d96b0406f1c87d96b040731734ba8c96b040732ba7c96b0406eb5f7b87c96b04072eba7c86b04063b98fcb5a04072772aba8c95b040728ba7c95b040726bac875a040724bac865a0406ef722bac765a04062f985fd4b0406ee6e8965fd4b0406ec 0x16226205fe0b71f30af54a832a043b6196010be071a5d832a0405b846a4660e60065211041ec182f5ad007321105ba1c99e061b8292d5324ec13b724c82411672ab0f200f9dde8186d0a55797998d6ccd4115fb0a5432805c1af0a0b5c764a0549cda01d4a1640ef0a7631804a9ddb20ca815f55f35f1dc8f93b06ddb24ec1c76d93b043add92011280feba5807aff71e8100ef1dbc38c1e9080aac1bd0e96a0018c84410a863180418c02194c413ef0a963180402618dc15eb7fb5796690781d7a579d7946e81d9d6a0ca81583ae9d60106c483ba9f60ca810feb758056b7ed86a0400b827627a0bd07642180419e9f650a81a7d932a04bd42c000b46e36e100eda9505be5bd4d841882943cdcbcdac6858a90817a82d50ca010690653ef019b75c94b0508c1d50c601002b8fc4d9addb252c113d0a6431805b6750b762180459d3b899c2e9882015b55b11a665a832a05daa0ca810eda658058ca9b60ca81074ed8f93b0400a41803fb6d41b7c862a048b83b6dca010feba28042f0401ee19b80150c881001f548847a03f00086525047819e599482f8b76d94b052d92001e8db83b01d1c801b41f2df2196810fb2a37bb5620b75218042dd4c6010ba521807fb650e415342b375a862a04037250c16ef06eedaf98b043b69d6015c2dd50a013ad721d281b5c864a04021909412e57e84e8))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1dc9f43b07f725024185c932a04e9404637f616a4e10629d8941e9d85af5dfc2dd8bc2a42b02b59dc2a801cc84c12d0c9886c16a16a56a367f0a76438048fc9e46ec2e9cca011201c4e43b81d43bc2a83d82ae9f650e810ab1a1fed940907b63d0ec1ed9f43b04df01ba1b64ca81015c4a90ee9cbc04387eb6b46b262407e0a10a266c4b607f062f018be3270f65ea0086431041845a950f107347d57917a00ed984043b60ca0100dc83705980906f3b773820becbbd9999919880324c84100c9425048d403650d410a81fab5ed94a043801cc907bb5c832a041ec1b86b84e41b2ddb24ac106f070072006d83060070483b05198f4828bd98b41f800e66a67b34aa5f84a60641261b50ec8658041901841b9000ec98404bcc03fb2d010eb5218041d908201fec843907fb24c241b5c842a04d9c05ef392842d50c60147c47800a8652046a8032194817a500ed96405aac5883b58ca010eba6580403ae95010eba5480403718dc10eb541805529886816242a300fddea83f8187d0b55a90a05a32e6475060ed6e4e6f573306b5e3741801858ade0063213042a42ac1b429d04700f017f302982a0b182a190601182f0b8189d89588c7e018070e40fba5480439080771c3ab61be4ec16ad0e60e7bafd87a0403f17a40f817a5bd46f0eb1c28c2842bd769b625585c03ec2d0ad001908441 0x451211241256ef0658418a07b77ad3ba658432a04dd4e859d99a1ba82a42a89f44d02f804b9061b07062d418e90087541052854894d818fc67a0ef7b67327f412c72e6a40fe1211226ec064f82e06c878459c3b85a040c8dc7883d4decbfdba9ba1bf110a80a6432804ea89e99942ec4c401770c01e112037a2b86e7006edd991d45ac4805c47dc59c1e0e94fd5bc849c1e804b3061986e99fc3e43f03f5b9c18f7675531281c4032dd5417304e01f95384bc46743f5f83251bc0a865080429c790780019480416b622b0fecb58048c02dd48201ec8fd3b045b87903e29f20ca810eca758040724064b84524277072dc943090403250d4142b0e17ac36f00891494681fb9ed43b6e1e01060b59c83b03b40219498164dd058c71e61eadc862090468c684c6aa6b40a8640804db8d9860064201046b3b27f4ec10754208047ec6ed21ab013f45e1f802c81fdbe59ac28cd36a36206686c932a046a003724dc11f86a90e900eba7405532932775a621a0530eb75180435372190e410a52c2a8603f7250e41fdc9309061b250a810ed3bc0754218040063e58958fc1fa1b18ca816ec4f00b80b96a46a26a00093213049ea19324ec116d62c21b88bb45e87ac2f0975a864a0490e8dc6f93b049fdbe806e735ab5ac5aaceb86d43b0721b50ec186c943a047943ae196016eb1aa0feba7807aff72281) (cond (Nat.blt j 11) 0x405a257eb8ed96a043ae1d6010149d69c196d0648418ff5a15240543218041862772624060e14f14d13acebd9c19b02a190e010e83c8ad022f5b55ed0063203057e85dc1d4c82010a5320805bf1be9c89d6a18e8100dc645049cee9f71ac138f4e9ee50a81a5b863a076e7f12c1b86dc4b052013f13e819606be57a6e81621331657fa4c18a56325744f700c96330403258d411f347b060d1d908bdcb0183b7f0060a96894992f4e8d8f8cd43b6e5a012230ea8658044adc91c88030c84c1739061bc03718d412ef1b4224131267864dc3b043a9c82010a61600fea75806e9f65ac1a7b932a07abf726810edba58076e7f0ec16a4a5b864a07abf6e281b86dc2b0405686b61301313822651f41273ad6fc6fa2f51e773c013a4187c1f056734788182a065b5d8d75fb065911a9efd4cc192b2c90fc6b90639418f9492c92a8192d6ab1207e7060944f5ad44bc4c84cdbf44c14545e4584806c0b000dc93505bd0dd428061479dbb803f64d41ed9fd3b07aff6628122807e008941f81f4006d07e3b472101bd1bc908cbac6fc1f81e888c1f01ec0865c93b04e9c3e40008652405f88aac2991856012f418702d49c18ff53b064859fc3d1eedcddfe44c5ccdaa448c49849dbc450a50c8e027e17ad4601385400a4720062e018ec1529419626ae0ce8c766a6ee21516c133012ec186e5250a36ff 0x52ec6c002a195010a81b32fa1fb13400ba7660403b661812b91e04aa00dc867044cc8ec70a6dc864290430094325041f81888947ec03f03f22ad075310804bdc63109047b806a44b31381ff00ab1b0679da957fd7ec1d0c860127e13c064a52ec6f58f996dd7602e70e14a90eba748047bdd2a18e81754a93b042dd506010754108048bb7218ca41126206a802a40a25fb7690757f72fa00c96340403258d812f644193e061dc18632a54b26211b441250b89cdcaf9fe52811e81a419c4ccf0065431059e97c001d50cc15e30a43218056e08ed1ec7660416320a042d5042010a541080429d0420122e5e04752741b70ec8748044b57cc047754a763a046b8029504814790eba4180692e18e81009d018694a400c932505ca11ac49019315f200dc93307fb64ca412ad16e421009421307f724ca41060c0187006138732b0a64218057dc0190c84112762e4731a30543108040258c4c1dc93109040060f91843e81925060a91b4f5e82a53f9dc94209055009643104e9cea44845f57c11a4c590828100c863204294c420123d7c3b21d60117f5bc0f6014e098803ae61016685ee43162c0760a5421805bb4294c860117bb94ed2b04c8296e50e8128023c4600a75318050e429d5060120c14cd1ac58b7fb50ca410a7510804bb86ed4b050b470018e0b7ed96a044150acddc2d77250ca411a5)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12a30019f20feb658049fadbb69281b7eda6a042d9086010b7643805af0006680cc84c0014c8481060337b75c93b04ae51c8688fa1d6a10a81060a29d724ec1061d5d6a10e8163e875c93b041877065d0aed984db018a332a0c9321804032a4cc16a17ef2232fd2a454d982e8ada9d764ec10eda748050183e81f8286dd324ec10a17a65390b7410804a74a621a047ca6d92b0406fc7740075434046b5be5000da6450729b652c1b5ca63a0690f64ac1a63d92b06d7290e813729364ac139d690868100be403fb64c17a9fed9209053b54f4a0002e9d4c11731f20eb754804ec01b45fdd6990e810e56ea003c19a41bc25e6060d4c817dc8ddd2f32f76bf6292f800bc41b819670ef668061901bc280e4ef297b9c2f22e42f34f55212230a10b62f64e72486aa516320a040194c8410b751080430e00643218042ed8a01a07c81c000054321052008a8384281c0a10065e62ea4ed42942b2e66da882808a41fc0065d0ba0398183b141dc1958fc026188c1702e460770096321040250c8c12e242500024c84817780710018355c2d01852d8a007651004ad19c9790bf44fc3ae9c601172160068b13b81c8742042400c943404af018b8113851dc1d8c4201077315420a0400780eb8638056d85b802829c1ac8ac58002b9060b0e6019394e94b106b16a0ef0cbdcbd724fb4ac1064d9d952a002b8 0x14e91f9288063b83002b8f8932e2506ed5f0183700186a2fb43d0a8421804037248c17b21364ac1335779070a76c92b05ca8192c1340d1a49f80061942bc193717e3a66b10717de3e84404393e138f00df85f0e91accef818f537c0ad47a0a83218040214c881775008543404021d51c176bb5c743a04193066d6103ef060f9aa81a972c1b818e406784ca01a392f33294bb1eb13b47f00dca7704037299c120bb433b307fa76d92b04606484543000ae83ae946012b042e00a7512046a029d08601568c74d92b041822001fc19276643c73e6060d45b8dd9a84184e00eb874041a2f6a43af0639819018ba4b11e10650094327044c11d0db0194c86012e12b7181d4ea44e43ae9420112b00a650204006aec193f0ba751804ef4076100b54340721b64ac1c64d92b04be2d7190e8173b018dc18ec2aa1e33755392a87f83b722f366001c45804911a0da19dce88196b16d4a41b43fa062cd7062b524cbacd8018f96b906e5545818a9060ed106995ad44d0673907042a0cdf87808063ac78892b65382ac7f7b64c92b0403603f85040698dcdc1b90a19c419a82ef4a22ec0c1ab1064cc2e9946011bf3f32c033e4a02ea3f64b7210ca4106981cd01ad0941a59b819a52ec67237d062b818b47b60650704a36c191d6a086810627f30617c536e1ba00eba640418e40eb643804abad9320ac1) (cond (Nat.blt j 15) 0x1001d8015084013b73a05a9a75d92b069d724ac1283b69ce01064ecda0cfa99364ac1060ead72992811360ef0b7310805ce988681001a7b3ef2cc42f067e07b43f93ac1cc19a606d56b0edb838041a38065ed4f977b706c84fadb89d941b3406cc8183176957e2ba536062dedd724ac11e137cc94d92b0419ab3773764a4653a82b04d943bc643f06b00a7623041842e9d4e01064c018e20e642d3298e81771302d9f85efc2dd50e01272001a723e6066940261894100d982505090197106a80196f00a7532043b694e010eba53804ebd08ffb618a41c75d92b06d31d4e810b4320805ed82e950e01a5d864a05ec82a5d914d908681062cc18ada5d842a04c0039c196f6ac42e1b6061f4ef85e8ed9bb5ba42a52f8fe0192f07707606a06f4c41aa72300a7542045f8e8cad97a50acfe5de0ee90b5c763a0403b51b33bb6ea3f5064b0ecc3902a819200a61774bb074065b1aa50ac187a6e607306706c401c0ed0294cfa1d764ac10aa00d93250419fb3623634f522546b6e63eb0664af5d87ac65a7a46cd062b018a6008432706d7210e8100dc84307723e52c1ed8f94b0443b1324a76d93b04bd4eaa18f64ac101daa10a81064d4de0b989ecb9fb1fe52c1c76d92b04192f00694eb5af0f9c18fe3a50b64a32cc7a034e7783c1841e05a52b4198193e67b3fd061b1ae019597820699c1f018f2 0x106dd9181ee8032a19c10fd863c92b0698f24ac106a901a7c066ed1e869819a7853c92b043ae98e011b52740ed853805cae9d324ec16fc00a8656046c6df254a81060cc2a150e01854d92b043439865c92b053f41a342ec66f0059419ed0b45f0653c92b041a819ba3a62bb064c8192886c642a0771be52c10058419e90b007b063dc70819f13a8060856a12d0197d0ed001abd431181b41b91c41a3a00edb72048b84fd4b02d019e70ae5ac063069e85a910797f906d8d0b5c901b6d063ac18f5b76d92b047ed0c9bb528c037254c13e82ac00ba756052a519c60e8001ab842c06806946c068d48a84ed4a02c019e30aa5a87c1a76066e4598d0757f506cfd0a5c801b690639c18f106ae9e42f3a24a01f83e62aa0644660e714ed8e301b6506095dfdde418b10b43218069f21968106a99a065c6d329ce813b8683d44984b418804284703b07b97277f73b715d39380de52e92fadf194e8136f2822ad0109818ff063e41e4ea7d842a05201091b896f16e2df218e81068806063a9cea14a813c636d63a2bf001aad42113b00d96250418e53761ec6be0697e912f066ddbd108d1d1806cf418bb3ba71d460068a47f93f02901f95f13069a819777773aa00b75340590b7321805b90aa5ea5fe4eb43a87063dc35b05b43a706ca4b169f654a812ba63501100d9425052ce9d7652c173a842a046)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4183b7ad7ab061e53881aa3069ad3f9190b1403261181437371066809886064f87b53947b0cec191aacde81bb40a7061fec842905ce1086810b7012981bb94a34601c2f81a7f067ec1aee7a54357a9060dc18b706ead4f880630a80b7540804c8d3846b46bffb650a4106aa4025080c16e70aa1e70085417042bc2c9cea106810128019f506ba1dfd0bc1ba57627a363863407d07e069f52f028c19676c1fc006bad1fd0e5e892fc19f0067d01ae777e42e06e91d84183000cb86305588fbc732400eb8640424b9064c01e88b802fa32e68ac6df250a81064b08b0006c991e89e038c186306eb51dc6a55d83f81a3176e06edc1935064fc2d82dc3e12e97d81aa506a8c19eb0ad06b901a41a2361736647d4ee5819ef42206dfc182b779061a50a500af0a053e5323ebc85d94b054bc3ad94e012feb7c852a041974065c0196a064fadf190a81b7c842a058ea10a810e6069c43943b698e01a65d92b043942e994e01baed86a04c88d87aff71a81ec6f94b0719764ac10ec653804006bdd1ac29c2a12ac1a7426917a5670ef068883a579c1f81ab576a3fa06dc1cb41ba806499cfc1930067d0cdd1b92fd095f8988c1a002a18c810680ec8638052943adcc601c8ed92a04a0eba738041dd790006ad05d019fc739064a838d4067b8cc51a12e42b8182e0eb7538041ba1063fc3adc86015b7261 0x1239014b08cc1c3e068f5fbc18a387c921a0426a90c8dda3270142a93262342362336f201fb1a9da8c8d41af2325009520305eb803254901013b01801ccba84d418b506ffd3a418634ed06fec18b706da83526528268065fc7d90b1bc18c6482c123d013a87e41aa1133061853ac1bfb2419af4bd3f96a4235781c418b32e8207c8197d1f406e8946e86e06ee7305680a85418042a14c601007510204d945b8021d4dc10eb7108046b7c921a04012c060e939018ae06d847c81a7a06fd37254ca410669d2d4fc59f01931581a4b8018ab06fd52fc1bff065f4e06de8ab8c56037407d23906fb41baa0d8d8ea8288dcd0d819c8e8bdd0b08e01973864c92b0418ba2b4235013841bf34bd069dc19756ba6e46e00eb7418048c41e06e48d418b82332b208dc17855f418623ff27827a00ac4197326f0ff7250a412762f323922c3fd278010c2df250e810764318050910c6482c1228fdc920904bb800a75218049f03a9ae8196b001b33065e8f901a6c7a952b060b10fc1c90f9ae459ca84ccc196a065990ad4ccdf61d724ac12e9063dc4bc19ff0feba48055d56ec290c8201062ac3b0183d0a54208049c8019080c1066942a190a01c86d94b04006be540f6061d86f01a642ab06fa81968060910112b9280cf90d54bc18781b506a06cad3a44a29fae968100eba760404aa061cc1bbd4a773477e) (cond (Nat.blt j 19) 0x4182857806abc1ae506ff96e920ba5318041ae206bb819ec06ae8d00b7531054d02d4c42011380668a94f24ac1063dc1aad4e34139120ba7318044ac19b4177671182e9d0e010074312069d364ac1066ecc5d08281322065d80da743290419b6b5ca74a05090052b32923a067c12851914a1906fc5342506ac01bbd52f062881c68067993941bbb06ba14dd8868106306af551d88681061391f4b53f066eb18f64ac11fe46d5642b87f8568069fc1ab55aa0ba5418041ab206af9fec19bc501aaa5261e00638819722f927d0fd4b6438a54c63b052d8aa81a7f4e9ca7d96b052e83f505cc8281a73d92b04006f9148819ff067ec19f5537642a045c003e611414fe1705324ff171467175173468001be14ff00d9845041b7c7ac7a40619c18e34fa52a5262f0369578063c54b8bc4db418a3a7c942a0519c19f2013f0a06f8843eb22b06acc19b1061cd3f5e98be81d0f91ad9ad0025084814f94fa069c94edea599549c19e8366ec8fd4b0404f9066f88a01ab07ed1c1bab066b867a32f7061c06d321b50ac1066ac036484c10669321bb4ac12b4061bdea95993e41be3061955a8ba10ed3e818e953453252a2e9061ed18019eb0678cdefb27f52c1001a3f52e66a4394f7568008881aaa7e72f113c062f01c264f007a06721fd9fc0cb5fb96e41aec06ad14b559ce942066a019a40b3328 0x42ec2b58dccb10c5df402a506cb4186a5ec0a4366070f01a3b07e5f86d7a95e418f5081a27068a4ead6c92c8057568a901b2c068a81a3a061a57a55e1c950f58bc18f45b506bb01b220a306be018f05244616e707d06fecf06bc81cb2068c01b660075211041c3a5f64ff063ad5d41b313721ed6bc5651b53002d94c415710b632180419bf064cc2dd8c601b4c763a046d019691b554a721a0440719018f8086d87f9b066d0ca8056e069a41a67069854e9d0a811e01ac1b500196523a2d28419634642f01b2067dc019040c11aa5c19be53a761a040569077068b89e01b20060f4e5bd56c6b153a3676670a73218041c01bee00c8752041ae4c73d92b046fc18bd070b10fc1ae9063853d538018e55a606af419fb6f642e4321b1b5c873a041926066b8298c86017766700ba62180518061e51eb0c18ec0b76418051dcb94b9800b30b76428041c330628c1931064320804053e068dc1a31a6d842a046c0053c06a06afc1bee06b9d5802062ec18b75724eb067b53b079c006906fb54fd2801c78067d93d418c1a2026a06bc8182f067c01a16c402e1d48106bb41af706fa8ce18d86f88c018b14b04524730730725377d2b9c57a57006ac419eb0da4a453866d7250e811ec014e01981bea53c062bccd81801c75067cd3c81be8067f41af53c1c41aeb401c099d2b91c54d5d4ac695b819e9)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1379374064c1aedcb58ac19a206cc93b48d615324ec10ec0ff2e04694fd3a208193f67637136f011be96dd92817ba0a543180405b22e106da418a66280e007940192d443b6dd6010718c1b34560561064c17c41b2206ca1c761362064a01c775b27b57a57af06e88ebc2acef0822f1e66f923c1b71a375c921a056841b3b418481b2d1f16ae23223f2290691034f04e6072f41971067e5fb6c743a041bc193856b4e43323330043371f93a00630728c1937067ccda400790063102047dc01d8c541001c6e5aa55ea02902e01c3c06cb4192553953a064a57a81b2173a064841c705ab7ae072e41b670097535041b3c2b806d80187d3a727f197f53b978d794ce4acc4987f54fcf1020752ec5a87ab01cc6482c10ef075463003b424b7539378065f4047d3293267ed56853a01690acc1b3b061e17e82c836e1d601063fbb6fe62c13ad35e801f019215e206be5cc818f9071a168de99dd81cb13a027867e06cb429d84201256ed6f578ccc4aac3f8024c80c17e2ba7d94b045082d52d419606bf4b84b90e753c7c192853b4b4322323002a0c42010690086317055ec05710ee4bb54a863a04db42c1e80cbc0063e16e41af0063d96c5ca418f00a7070fd5e8477d777072a11c8aa01b30061b57bcda4ddd1d92d51dd9e51a83ad4c601479552a419394ae77a577fec862904cd418f06ed42a0e0 0x419bc3bc065b94ccde89f1ccc1ab6072bd6f1ee41a765ea7ed122066b979c18736275ed5e50b10f40f55fd001cac5e834193f0f6072b97a41cdfb01c7a2f706dfc18bc06ab525eb63c1c2c9f983894f81c7812106e941801b6b06decf98af818ba378281b3f20de45954c86082cd7982d07ac19ab57757814bc89983982d42d81b617e80e47263ba0bb0b70b80b97ee0ba3bb068bc0072ad79c5301c818b91cde14c45903d41cad071dc193e5e87eb120071e4bd81b7e062ec1aac457a98ed4b1884f94af4ddf21764ec100c8650041b6a53b1c1b3c6354fe5e27e306e89d06da01b780a17e50b35e406681f9c1a3057432857508bbc9f838cedcced3d96a0da55e8388075f0178c18b50c580f84bc8ae4dcc3c41c7506de818b706aa0d5e66375285fd06e7e100ba754042f01939072a178c1cf127d0682ec001c6d0ef071ccbc01b78062d41aa62d7918d54997ed8c43f21d601536cb7d96b041b363bd4f85bc064d81ca55e006ec0be4025908417787767ea1305bc5bd0e7c86fd4b041aaa016f0bac1b73062c18c83a828c1c6e06a8465bf6300dba75804183b2d4817d4ee54c53d16e01932072856f01bba061d558772dd92415f600ed945041b301367737710608d6dffb5082415b70e1016dc3941c670627b50ef064b81c7d5b87bb07398b981b6e062ad8b4e9c1f8ed5d9c66bd6371ab) (cond (Nat.blt j 23) 0x5d8c18a506fe805ac5e1631099f018fe73a0698c1b6d0629818f40709c1bab7b467006cbd0b80713076a16ac1aae0054316041d3706ce56fc1ab357762f53c6b00729106220da8628057ece301aea061941b7a2c1c245ac1419625bb4b85eb67b115b12952e56d03add4a0143b57700fd945056cc040e5d6981d3306cd4c0768d8d875a10163d7f41ae606dd8025884c106add9e018605f6296d45d12b57d01945b53a9b90556753e6760a7632804306db1c961d7252c14a43f04b3019bd7d4ef41b287bd017f98e18e97d17e40227061e41afa068e05bc0073ec02590941074f45b41bf8068d81877001a3106aec1876074f01bf700c071dc19fe062cc1968061941be66e96ef06bf81b325b0068c0187506fd81d3b7a306ae99ad7cc01c18ef3f900806cf001c1b6700606db00141ba100406ea000c1bfb00206ff000c18726305ea071b818f306ac57c81d32002074b805ee06594506ccd8b81963071b018f1061f002e19501064f17b97e5b9c19b80ecb7580402e1d4010648018b35f15f206c9000749c1aa5065841aaf3e82f906e8418be061d03e01c7c071e81d5fa048945ed63e5a452f6283c35f6626071a1cd019333bc066f4ef4196f53437b06add9c024355fa0f64390ee017a4f9cbe0afc1d0e0f7071ec1ba0062f41aae4d7b18f54b82625065801c67071e5f9c48419323bb 0x4066d077077b09069e01de10639c1d62075d92bc192f0a85328041aef43206381bd01ce800fed43041ba806e99eaedd710ec106a0b763280418fbb76ed4b056b56bd9e80066a81da2069c818bb075915ec029d90c106e8c199e9800786ed073841de44d79d7f1c075d01af0066e019b6066d01b7606ee1add8e58fdf6670769c1b2e0628c18865aa6b96295f906d88262c56449b9c04250a754280588c18400755a76b662606cfd7d9ad01ca606edc1bbb3e95324ac12ab6217c007306a066c5ac98e819b366207688187e069cc1b2906ecc19a76346be5ed3b94be0075212057a07f579edf18ca810c1ca218406edd39295324ec106ce93846bd1cc19784ee012f58c86b81b6506ce418204e2001b819ac6ad635066b98f41d7d061e4e981bae06ed830a8542804fec2941b374be1ac470065d53ac006c06ed019aa06eb1aad8cc19ac62c0769c0258844106bb4e8d8e81b210a8521805ebdfedec615324ac106cf41bbb0eb8548053851ac06a662662817f57959aa01b7f517e1ce01b3106cfcfd5fe0006275f0666336bb072bc1b6c062c41b7006db81b724f406fd8c853b403f7114121aa1a91a992998b0c6334256345e107585cb01b6706abc1d7406bec1b63327641a0418676254ec068e92fd38919d3816e6d7218a810b7532805485d6a50e8100eb754056f4fe53a7b67f52c1001a3a))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41d290819f006ce050aa2f75ac07a72f002fc1dab141bbd06681bf9a80299a99606fa41e2b4ef064893f5d91da02a10ca010eba628041b310a7001da80bc065f5beda8c3077ac1b68074941b6a0639c1b72360077dc1c81b3e0096437041bb967c0a206f941e2763f06ccc2957b419dbf1be19b18f01ba506566f068cd69dca00077bc1c720ba752805be800759c2d01da6075a1a94025d0dc106ecc1c710095437041bb607500875310419b10f20098437041bae06ef82a5a99398eb419b862a07c06f901dfa06da93fc197506bd81deb071a9af5bcc187363262d754a81b0419eb6260a4637002a42c9b076a01d7606788193b064bc1be2679063d4f62c093c17c17cd8a01c6806da000ad67e0b10a8681d75064b802a18901725073e41dd8b040eda7280402a1c80107690b064fc1d704bd064f5a801aa6063bd9bc1def063d419314ef061854f1ef41bb406ed81b54a41c3e62352c06a52a4b1019e82b5629400a754704029d904107684193c066ec1d6f064a19c818ee06a8c18ec66c00a862204193306ee8d07f077da9d7712c127d0720be6ac6b20fba628043ee9c601526730077812a53943ae18a01061edea7710c4241019c429028cd0759819b4075a0192166b0639c1aa66f9073b41ad880192d06ed070796211429d0ca010c1c3b0ba76280418397294e00019206245b30b66aa 0x41de60fa0f921b9c1c2a070c0025d880106dfc1ce1061981c3906ea5b8019a26f4073dc18266e32002550cc1075fcbfc19af072d81ca2071981e3606ab1fcd573172b4a7fdc632905dc818b4ebfdc9a041bb406dc0eb57fd8b6d93b4ac1a5b643a040076fc70096433042070c81c220b5065ec1bfa676001da20e80ea0f16be155fdff81801e3d066c9cc1ae02e1afdac5b801def077b41bf3063a01e2006e9c025d4dc106fbbf50c4241063c81b7d06dec1beb0bc0746b006b941d3873066b577099902b42b96b82bc2c19b12a15e15e400ea0ee066bdcc54bd5a41a55ad5a95c13c401419ae72c0c1dfc072ddaf01ab7068b419b90be064d8f0094303040076dc3a03883ac3066b0c075d1cb1106fa5ca9ab02c9ac89078dc1bf563a06cf418f606ddc1d34341b6357b0b507956a6bf0b10bc5a9629b75c84b055881cb453a5ab067c98f16981954e13b40076d473c1be706fcd8078d41ce7071b41c65070a41bf906f87250c42410689819710ed9328047edaed7a188c03650c4106bb019f4065f403f50d41064b81c79070cc1bb1072bc186006082a3b65a810af001daf076c438838ce06f8c90a23040719c1c2306fe41bf300c96310419e6071d81c300076520041836077c01bb306dc52c9aa1bd00076b0380606ef81bea078b019a16ff6a70a76a11c1def06dd98c81b6c063ac1b6e) (cond (Nat.blt j 27) 0x1060b87c1c9d3e19916f5c856ed399de0007899c9c4cc4c41a04e90067edde4485c84706f981da36b612606ef0193d0694fa6bb4c1bba5e46b56781ef26d72532a53a862a04333332d0a006fbdaadabdc9c18e0089cc1868373071c4cf89e5f81ea1ac4d986e5bd00078904c44d04bc1984e1c944dce067e5ddc3fdbfc506f901da16b46b326b32873a862a04cc418600edba38047adc841953d9adcf0738088dae5ecc2d5bd2eb61d6817bc6ad1b5004d01e2012f12b06272106185bf80218c9412419f477200a863404e8c3e4025909c1079820f258a81b3c962a040258c94107399bf41d41cb40eb321804183476e06cac19fd067e419f500eba3405aa09e9cd5acc1f81967065a4c80192d5b6001df7067c41d29071ac1c3b06c9c50fe078e82a5886010ed96280401908481078f5e8c1cbc06f9819bf061d41965073c00541df31261271230fd581c37066c16b81c6706a8c1c3d0749418346f13c1bb706eb5bb81cef075b8187406788c0ed963805d8418e9fb65a81c963209043b6e9e01072ac1c71070f43a9c860106a901a26066e4029cc9014e3574a7b943a041aba06ef81bbc4e90ea6538069ed94e81eafdb6a05dd800fc0fb6e90c1c2c070c8406e881ce4061a41c3c06eb1b8c19a5069e1ddc1bba63356f12c066cc1cba072981c6a078e9d6e50e81734062e12ac1b75001de8 0x55f018267ba6200150a64c5c85bdd945e0c06ed01d76068e5edc4fdcfcd06b070901de16f40603a40065327041c2d065008653504c344b01bf66efb4c863a05ba9f90e99badbb48b01b3b6efa5c862a05cace983b294e01ed8f96b05c985101cfc0ca753804eaf2bb61e81001b3d23c72d7ec005b859dbbc1c386ee6fb00a21ce85b45901ec1d6b068b9eb04d1cd0018c84817c1bf8076d5ba0018c84010096315044801bea639321a04fa576e26e47ee079b41e6b073ddcdd4a5ea81b677ec7fc6ea008642704db43b618a0133206033733932f06691bb800c1e320ac002078cc2c00078c81e3073116413b07206d073061c5cb9a06895e8c2a18820172a12a523078ddb9019f20064202041eaa06eb8f12e065941bee076ac5078e12a50b8ff57a5cd5e8c306f897b1af49d4cc8c2ea7697612a20feb73805ad8c9c1b3f6e8065f80078b81e2c06e137160581a2106f0c1e365e77a106942c73377f727341bee076ac196306cd9481b859061b5ca8e76910ba01c2273a942a0418e632f72d27232a068a57841a270ba562001e2a13e06c1355019ff77d7252c1bec076a4196106d4fe6bf5c186b72815d9c3b650e0106ffc31418e436a073adcaddf81a270eba72804bf42dcaa99e81a245be53f004ec1a44d11067f1de9c88806fa41da6764127465064f9df8186872525cb93a9c98186a)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x43077a01cff7be073ac5bd3ee9d318ec136b4f906df000707a20e31b51af1ac076cc1a767f4681c7f73650ee98b58a1da5df01a81a5f071adcbdcac2a01c6106b06c16b070dcdb81d2779506407d06980dd5ff85b01dfe07307be4e3c1c3506d53253114426c3e23e70709ded01ba5650451f120feb74806dfb6168101dfc1b46c8381b076c01a737f17790670a5070f93068f4dc9fec199c071a05a41a01a45a01c32c85d92b056071edcc903b6629624070ccda81d23441801fc306e841b77253d0add3da14f64ac14f438077c06a1a81af0bd1a6076b41a707ee776065066165070c6d5324ac1070b81a3936e7f73630eb543804d8cb33562c077ebfdc5a04df315364ac1b7c543a0400b70641a97761a3741bfb0769c1a6a7e806707bb5dc1f060009610307fb644241701d4b074310806d3214e814ea853d91b053a2ebb61681002c1d1a27ddbc5e45f01d2c07681bedbf418271c1c6c3ec0698df85da57075070b98644e01c2458cec1cf42c03721841401a4b070dc1c21653f93f41a2c3617ec2b95342b82bb3bb06fcccac1cb973cdc8f96b04fb0eb4183752e06be029d50e0106dbc290c42010b431080418723ad2b83ac6a701da45e190aa5c5f05075e81a3d7bb76349313206ff90335073b943fc45efd6f5bd5bdc0190c9c10742ba070eee1b652c100c864304ae43d0cd01cb1 0x10ac0ae57357255fa52d1db0391f85f8969418e95ba0ad1ac071d83a41ca20b407ce81ab5060cf72184241209f829052692bc6e10d0bdd075d551cc868101ec5eb9d52186c17ab007a02b9ef82b03fc7c47a907bc077bc1ab2060c1ee029c2a069c1c7176a76c061d82982fdef4cc4cc01cbb43b43d42e0a956e00dc865056c319364ec10e2071ec037218c107d06f06ab4182b7e15b256a4ac5ad47543a862a0610f64ac176b4be06eab2bb612816271919c2dd086010628f29f652c1b7ed84a05bebaff72a816fb00285ecc3d06fc7986f457b143b077901aa706095eb41f01f958d5895d418b907d17c071981c6874a862a06dd324ac14612a00eb743805fc9bb5bb000f007d7af1bc1bb1e2076077801aa306085ea41e01e45e01c62071901dc2d41c6e06a842a8dec1bfe074d01ac1881c419c1cac30921e80a15ffc182fb4c873a049e0fc94dd0868106e9a1d364ac13f173e77376c001edeac3b01e46f81dbc069fdff5e941cc2c41c6a067078cc1d01d45d01c6021d4f24ac10749f71fe5ac10075323041c3b06f374074b5b06a753862b05de21cf64ac17fc576781ca306fd42841a6437906089cc9cd01d217e06393e62f4061a292e1ce815662f417006df8db407a40721b70e5701ca1738076d41a787f677e06c06d06e16d070dc1c3906b370074a49f41a623770608163bc62f62a) (cond (Nat.blt j 31) 0x17f27f3072e8333c7362ca33e0619418ef063dc18b307289785ed4aa96cd8981cee873c92b041c3f33e5b106c1bb33f3b806fa400be0bf0bd2221307e90b80b91b80b70f5072c81d6207290182917916606af4ed41d640ba4a26b7062d5fc41cb81b90659dfc00254c9c100c9525041ba400a8636051c03b41d670769578c186a7f25630e73ae3b856442c0eb8538041d70561062b58841ca806f90ece15318ac15ab0739c1cbd83c642a04edc01fb0b60b80c4a41d3d7e20b10b347b0b21b10b00ee072ac1d3b071f5ac018ae7ea072c5fa41d33062a1494183e0729c1ca9060885c84fc1ab63ae0e9079c01d6307890ccdcb4cd4183c063981da55b87b97ac2a15b70739418c25e3062a96a96a4ea9f1b332107594ec01c6d06006fad9ec1f8cd819000b70b51fa1287e10b00b11b00af0ed072a81d3a071f01d320b247a6af06085cb018a10629c183b7ab073911d84076b0183d074f018ad7e9072c0cc8cd16dc1ca60e8079bdb99c8c9b99e96e5f0c1d78002d87e42d1f987c849c1df777206ae9dd0183c060e02ddf801f3d0af0ae070e48f02c42c039c3b15d86bc1ca5575071ed87ec5a87e45bd063b10c44074c41820062992edcadb95c896d8183a062809b59e5ea96e1e0738c1d77475743c92b061d324ac1076a400b11ed1f61ef7e3124077d01ab7060d5ef42ac2a82801cac (cond (Nat.blt j 32) 0x4b31e8018f5111edce9dddce44d818222e20eb5328043ad50a0162b060e1fac1c2a060c83b464e15f74e80a90aa4eb7764e5009add48988c21107317906440e2ca24d4c6c81d213a346c7bd060e418bc062e0193e063e818bac7ed96a057e43ac1c200ec7538057f0fcc1cbb4e80d7ddd5324ac10ea070e03ac193d3a366a772073991dc0459060074c41d293a63a700323e063dc014e06600439be40141ac186c006285c15b001490738c0199061f40141eaa005062840101d7d007341ce8006301ce90052c1cea006287bc0183d180050f44b70050f11290042351230040ef0eb0031610ee0eb0031600e700213f0e70022307f7001e6b0ea13d203b1ff0032a18c106c901aab061b5f201ef207ba81eb106ea81b6c06bbe58f10ac100dc9660418a306b9403250cc15ea07584182606fac1ce9079c0cfdd899fb721d5241163c43d21b041db3075dc1d750728c1bf5061896cc4d1cc851361350038c4d839507f5060bc506bf81aa50619c218c860107bac1ee307aa81ba306d941ae80096323057941d3c074d92981be8073a8ce9cf59e44fc1abd077901db0075d01d7207d901bf2163060fc18390678d6c01abf072804c5cbea3fada81132131008902fc3844c8182b074f01d66075b05edfac5a02e82e41abf0bc0bb0f73b74a41ba072d01cb2075901867079bc1ca652e6b9062dc18b1 0x10020c1c81d280042890ff004541bbaff65a810042530fb00306000eb6540400870f700206227b0f50031d8bc01082770f70046400c18c1dc3fc0101c6300406827346700460192a0041a85bd0041a7469004592940141a418d6f00149d81a058001419c9d44f401526f3004456dc00d03fa00317f0619000cc062ec009b061633009b81805f1a0765019d32673c994e450))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
