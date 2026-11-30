import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,false),(3567,false)],[(564,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ad00cba8204013700db98604013500db9820400aa00da9840400a800ca984040000004f0403b71d0101800edb6504012a00db9640403c02e6194100d00b98610402c02a61841001980365d8410019002e5d9410018802e5d841002d402a1d941002cc2a80261d94100400edb57040000007f0403b6d5410019c032e9481003c4036e5581003bc036e550100f00d9851040340326144100e00d97510403002e5d5410028c0361d4410028402a1d541001fc02a1d441001f41bc0261d54100238007a06c009875304007d00c765404007b00c765004007900a765404007700a765204007500a76500400730097654040000005f04032e90810000000fc100a9842040600261d1c1016009874504074021d91c101b008764504064021d90c101c008754704068021d514101d00765460406c01d95101001d8036e4d81001d0036e4d0100000007c1009873704034021d4cc1010007653404006b00db924040000000f04021d89c1004008752704000000af04021d49410040076526040000002f0401d94881001900290c901001880250c901001800250c88101e0094320040700210c90101a00843200406001d0c9010160074322040500190c8810120064320040400150c90100e0054322040300150c80100000023c100db9160401c010c80810000002fc1003210004000000df04000033c1 0x1004b432e54e01008cc35d94e01008c431d94e01008bc29d94e010049432e60a01004ec3b71ca01006e832e9ca01003fc32e5ca01003f432e58a010088c35d94a010088431d94a01007fc29d94a01004b43b710a01006b032e90a01003c432e50a01007dc1d950a01003b432e4ca01007cc1d94ca01008d832d0ca01008d03290ca01008c83250ca01008c02a50ca01008b83610ca01008b03210ca01008a82a10ca01008a031d0ca010089829d0ca010089021d0ca01008883190ca01008802d90ca01007f82990ca01007f02190ca01007e81d90ca01007e02d50ca01007d82950ca01007d02150ca01007c81d50ca010028c32e58601006a429d946010069c1d950601006941d94c6010068c29d94201006841d950201005fc1d94c201005f41d94820100780310c8201006f8290c8201006f0210c8201006e81d0c8201006e0150c8201005c41d944201006c436c84201006bc32084201006b42a084201006ac31c84201006a429c842010069c21c8420100694218842010068c1d8842010068429484201005fc1d484201005f419484201005ec29084201005e425084201005dc21084201005d41d084201005cc19084201005c415084201005bc5c810c84201001d05bc03fb6d410022000716003b72d0101600edca404016800fed9504013f00dcb9304013d00dba950403803b72101) (cond (Nat.blt j 3) 0x1008fb724c8641008f3ee4c8641008e82b2ea4c8641008e0cc661cc8641008dbb58c8641008d3ed8c8641008cae98c8641008c2e58c8641008bbf54c8641008b3ed4c8641008aae94c8641008a3e54c86410089ae54c864100890abe614c86410088bd94c864100883594c8641007fad94c8641007f2594c8641009bcdabfb6d8241009b4da3fb6d4241009acd9bfb6d0241009a4d93fb6cc241007df72d4c241009eee614c241008fa6194c24100b9661d0c241008fccebfb6c8241008f4ce3fb6c424100cdbfb6442410079bfae44241014fba91090401e5dcb610904042ea5842410078772d4424100cba951090402aea4c4241007c83b72a201007c03b726201009c83b6a62010021bd009bc9b032ea6201007a43b729e010079c3b721e010099832ea1e010078c3b729a010098832ea1a01006fc3b729601008f832ea1601006ec3b71d601006e43b71960100b9036e59601005f432e5960100a8c3f9d960100a843b5d9601009fc3b1d9601009f43a9d9601009ec329d9601006a43b7292010069c3b7212010089832ea1201005ac32e612010089436a61201005fc3b71d20100aa836e5d2010058c32e5d201005e43b719201007e032e99201004f432e59201005cc3b715201007c832e95201004dc32e55201008f431d95201008ec29d95201004c432e60e01004bc32e58e01 (cond (Nat.blt j 4) 0x100f8d2fbfb6d4e41012f3fb654e41006f3eea54e4100fd86eaea5d4e41011b50fee61d4e41012d3fb594e4100d93fad94e41006caea594e4100ebae6194e4100ec52b3fb6d0e41012abfb650e41006abeea50e41006a2ea5d0e41010b6e61d0e4100692ea590e41010c90a661d90e41011fbfb550e41005faea550e4100ed6e6150e41010bd08661d50e4100dda61950e4100de51d3fb6d8a41010a4feee61d4a4100fe6e61d0a41005c2ea590a410108cfd661d50a4100daa61950a4100db51a3fb6d8641005a3eea5864100da5193fb6d46410118bfb6546410058beea5464100df0582ea5d464100fccf96e61d4641010ebfb59464100babfad94641004e2ea59464100cd2e619464100cdd0cbfb6d064100f88ee661d9064100ccd0bbfb6cc641010b3fb64c64100af3fae4c641004abeea4c641004a2ea5cc64100eb6e61cc6410108bfb58c6410048aea58c64100ec0e9e61d8c64100ff3fb54c641003f2ea54c64100ccee614c64100eb4dfe61d4c64100bd26194c641003d2ea50c64100de661d0c64100bba6190c64100c9e6150c64100bbcfabfb6c8641009ebfae48641003a3eea486410039aea58864100b8ae61886410038aea54864100dd4d9e61d4864100af261948641002f2ea50864100d8661d0864100ada6190864100bbe6150864100988adfb6cc864100983fa4c8641 0x1015e61e590a81015de1e550a81015d61e58ca81014a1d658ca81015c61e54ca810179d5be1e50ca81017959650ca81015e5d6190a81015ddd618ca81016fd5d5d610ca81016f59610ca81015c61d76c6c1011a24cb6c6c1011998cb6c6c1011914cb6c6c1011894cb2c6c1011814cae46c1015961d6d86c100abaa4ed86c1010e94cad86c100aaaa4ed46c1010d98cad46c100a9aa56cc6c1014e61d6cc6c100a8aa52cc6c100a82a4ecc6c1010b24cacc6c1010a98cac86c1010a14cac86c1010994caa46c1014ad3f61d6586c1013ee1ce586c1012ae14a586c100ffa0ca586c100ff1cca586c100fe94ca586c1013c61ca506c1012861524c6c1013b61ca4c6c10118a18a4c6c1011ee14a4c6c100fb94ca4c6c1013cdd610c681013d90dd94681013d109d94681013c8f98c9d94681008daa4ec42c1013a52ee1d6442c1011ae152442c1014b12de1e484281014a996484281014a1d2484281014995208428101388c9d9428101489518842810148bfb6a5a4101483fb6a1a410108d3fbfb6dda41012cd297ee61d64100ffd3ebfb6d9641013e3fb699641013dbfb659641007dbeea5964100fdd3cbfb6d9241013c3fb61924100fcd3bbfb6d5241010a87baea5d5241012851cfe61d5241011fd1c6e61d524100fad39bfb6d8e4101393fb698e410138bfb658e410078beea58e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x50a2a5ed96c101aeea1ed96c101ae5aae61ed96c10108aa5ad96c101ad61ea59681017a29fb7128101ab21db6d2c101abe1d76d2c101bbf2b6e528101bb7236e528101baf1f6e528101ba61f6e528101b9f1b6e528101b965b6e528101b8ddb6e5281019fe1d72d2c1019f61d7252c1015e2a32e5281015da972e5281015d1d72e528100f82a5ad92c100efaa6d95281019c61d6a52c1019be1d6992c1019b58fe1d6592c1018f61e595281016df6fad4e810199e1d76cec101a9dd76e4e8101a96136e4e8101a8dd36e4e8101a85536e4e81018f61d72cec1014e1d72e4e81014d9972e4e81014d2932e4e81014c9d32e4e81018ce1d6e4ec100df2a5ad8ec100deaa56d8ec100de2a52d8ec100ddaa5ed4ec1017ee61ed4ec100dcaa5ad4ec100dc2a52d4ec100dbaa5ad0ec1018861d6d0ec1017fe1d698ec1017f57be1d658ec1017b61d258ec1015f615258ec1017a61d254ec1014fa19254ec1017cd7961d650ec1014ea19650ec1017861e594e81017b61d76cac1013a2932e4a8101399d32e4a81018c69710ca81018bdd710ca8100cbaa5accac1016f21daccac1018a6a2d0ca810189d96d0ca81016ed6b61d658ac1016ae1d258ac1016a61d254ac1016d569e1d650ac1013f219650ac1016b168e1da4cac1016bd6861d64cac1013da1964cac1015f61d24cac1015ee1e594a81 (cond (Nat.blt j 7) 0x101ea32b6a6281001836edfba7a040060d3b7ee5e8100182bcadb97a040060c3b6bedac100182eed9fb6b04052eba9fb6b040060abb63edac1001828ed7fb6b0400609bb6be5ac1001824edfba6a0400608bb7ee5a81001820edfb86a0406eaa8edc6a0407ae87eda6a0407ac87ed96a0407aa87eb96a040733c97db6b040731a97db6b0407a4c87db6b0407a2a87db6b0407a0777987db6b0404ed77e87dba6a0407e367fcbdb96a0407e1cadb96a0407bfc8db96a0407bda8db96a0407bbc7db96a0407b9a7db96a0407b777087db96a04076e87da96a04076ca87cb6b04076a761987cb6b04066aa7cb96a04066876687cb96a04076487ca96a040762a87b96b0407aeedafb5b0407aced9fb5b0407aaed8fb5b0407a8ed6fb5b040638eb6fb5b0406a97a4edbf65b0404a4ba9f65b0407a0ed8f65b04077eed7f65b0406bab97f65b04077aedfba5a040778edfb95a040776edfb65a040660a8edc5a0406b0c97db5b040727c87db5b0406acc97d65b040723c87d65b040763cadb95a040761c8db95a04073fa8db95a04073dc7db95a04073b6f987db95a040739a6db95a04073786db95a0406f387da95a0406f187db65a0406ef87da65a0406ed87d965a0405e8a8cb95a0405e6a7cb95a0405e46e787cb95a0406e587ca95a0406e387cb65a0406e187ca65a04042aa96ba5b040664 0x4ad4e7c2906fdcf16bd2c54cad82c16a136d4e81842961b043b610a01012a08f818e900d96450489c02e590c1964db1b0460713ff2b52f31b707007800a7524043b61ca015c1b5d90e9d6ae506cc2c101f916d494a147523706389cd829d4ca011422b00002590dc100b963505306e0702f1016c1bbe592d0ec1390ec1d904201062063016b41b8029d5101f654219044fc036d450100b51030429d4420136c00b961306586c42c1476542610b0468c29d082010ed87480548c0964db3b06592cc6c14aa010dc7b54990c281943b10b04076576700feb95046c403ae608100fe98405da4032e59015e70fc0fa0b8a7cb65a0432d952010cb6528056c803fa1d01965421904b9c39579144336f46b61e9a5c864a0402e50d4100b9433053c8ff029d90a0147742776ed94a04500db414055b402d040c125499042812ab280942db1b0650f6c6c12a2526431a05bf8000b3103064cac42c1526310a04a8c29d4820101aa18f829d50a01b96543905ee8384072a52852413c0f242e00dcb5304bae932d4e8102d94c8241f653209054c9842c11640ec560a7db53a04b94072272e16a0b43741c0115a400dbfc032e618101bf5bf8032e60810b116700dcb6304db800619bb6bf66c1001864edafb9b0400618bb6be62c1001860edfba8a040060fbb7ee628101eb0183cedfa98a040060cf2b6e6281)) (cond (Nat.blt j 9) 0x57427530a061258ca8106e004f325b6c6c1873db1b042c41bc1ac0b65421906d950c64106e07207033f00021484c17f200a8524041d4de2a3ad8a81a8ed95a04ec8ec13c802d8c841a85db4b057a9ea65536cec1004ba5976c6c1dc965190598293258e810c96328058cac42c17b8001825060a0182c00feb97044981833061e418be2717226f66bc1350e000b9653043b65960107312a060f989d4a53f52ad1fc2ce90ad86c100b96230402e58cc107d42007936a3282b807a7ed77da54b63b041a88ee54ad86c1954b63b0418dcd0a009532004a7313f8212b079802e54c41a8b532a05ee437fd94c424100991abc18260dcf5a062f6543190400f70609061c94cd3204407f70f62fd0075322042a1cca013ef06c060843b436d4ca0142a12d8ec1843961b0402a109810a8420805eb60a58c681539154a7cb54a05cd4bd87427531a0509cc42813800eb00754200432550a010a874280725758ec12ef281d0c42012000e4728a8cb54a049543b61b04d842a550a0108431080402a1c9012b4531b60b05df20a54c6810018fe37f542b61b0431a44aa36d52816fe0018fb22466f5b40641ea2d952816fc00183c64029d4d0128de402a1cd816f90a832080612594e81282c05f001fd6680710720cb6538041caa32d968144a0a600a7542059542631b05900a854605bd658f6c6c11756f02b3 (cond (Nat.blt j 10) 0x5dc819b8061a8eaea5b6cec11a00a96548047efed950e41680065c418eb1eb06c13800b6533055e002d94d416e7009843305dac02619441066c01862060c019ae53963d5d40a3168625540372ccc10731ee40d77573572ca74cb3b069f2596811e30eda7480725b6cec10eda878043aa1d201a7d865a048843b615201078062c418ad0a2a4c532a042d5bc614f6c6c1c53db1b0442b300184ca0dca8db5b047ac2a14ca0162c01c91ce802ea59c1ba6531907ed94c64100fb965046ec3b699601653b31b057bdabd89c31d4ca01065e4182b5220639032a596017c32a1d20100da961076a7edac12281ea2032a552012e907d0ec8748040321d081c7ed95a07b3f6a2810fec748040062813dc7f4e005321105a898c17d829d30ca9328054429310a054a93db1b0418dad40062813c87e019697fb7e91a57e37e10085431042fc02a1d10100c874404214c42014ae22e2ea00b651305b872a76dac100b531104adc32a5d2015b65ea749653a04025d0cc1743961b059cea536cec1a96db1b05d254ca810ca942805a9421d08201429530a05101c8c3b6612012b71eb4bf0002590c413f17be0e9064e0af44b54ac19ac965b43b05dfc0439652b31b04ef018330018ef36d6650720730075324041d4c8201009653504025d8cc107631080402d8c4c157fa84db3b0482f80f2079159d194ec42c1 0x10c8740804321d0a01225060b16d5827f2fd6f9060f9952a4ac101ef89c5784182676f4402994d410a75fe0a8068e418eb062e5788b99fcd700a96500402a594810b900b963706d94c4241ba63109072a76d6c100da965051729492f41934ba65219041d5388193b064ac60c97428058b432a5ca01729631a05ca5946810a33da880749652a045d945f6001a2a062f02c0dd43699520106588361d0a01074654b93b04037298c100754220486fc0aa654932b05ef007a723a7bd0a5ba65439042943259520174014c408143d063b81da996cc6c167400ddcda5e982b479f236996817ed2620c85328071f6996815e873e0c7530804023077d77a7e77b307b5a22a60ba46417d0da97480421cc4201062fc5b98f19d1580325cca012ee99442412436994e01267008b4187357c2a82a20ab242d10f85dc2a594e010d96538042c419e200c984205ef02ed5c42b83b6a12017b76362647b52a22a0132a4c873a054ec18b4fb6510904c9d44281015d09e9e94a81c819119e01bd81a3070066fc2d88a802a5d08123f7e9f6596810018ff5ad1f700b96500402e54dc156f2750679818780753108050d4c42815b1421004310005ebc1d5042012d8dc02e4c4c165b310a042bd952cc6c10a965080612594a81061ec18250639d52cc4281425310a0448c28c4bdd0a4c6c173707adca96390403f55a5)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x69976cec16ae0649dff9ec1cd14e2996ccac10e0066f019aca62b31b06546cc2c11c29a9b65968156c00ed9650419b40ed9828042b60a5946810aa066b05daa325ca81060d00067b4bb41aa02f2c96db5b05aa08620542b31b048901e41a0df4e9419ae060c729f6d6c10a10ca742805caa54681a7db54a043b69ca01001a76066e019b4184e01b4dc658acc6c1a4c962a0418722f5ca8db6b05a802a194a010019e02e537233c0609880bbdca6539049c612a58a810ca620804dae58acc2c101ee41aa4064d81a7c069f98b41ec1a6c5419019818ccdd40732e34290eda64804ca803b6a1010fe8748043a1d02010e87428043b61920126700764020401d90881361333a64b20b06992cc2c1ba6421904a99f89ee019a34e6865db3b04197a4c3a195201067c8eda6a04490d9cc9f72bee6c1060f7a3f71a8184c652a071976cec101fd4aa1e981a01a3900da76505048f067c003eea5415c1a6f0648418ef5f82fc1402ea594166106d06c281b9b7c021d090166a0659c36a5ca010607c1b8389b8402a200dca91041a6a063f0cc4cec8cdfc8ab7236a5a8100ba86506ea194e410c865480419407e9060cc02994cc17fe06234399000a953705cf13b819654c29d8065b40083b032ad0b72a100197a7be0b627700a87420405e6774581a3f2a80e91bee594e41066e8cc4cb4c8c18320ed 0x4fa069018ed1610fe392e02a594a0100a9654045f06ec6a43c8a843c08802a54ca0117c12c7a5337488c05e4187b068d8ba08881af61681a9068c8e94ea72bb662811a90eca7480614b6c6c1ca7db6b0468018f21a2dc9fb6b04ea4c852a042a58ca01517d8a22f206a7abf72281c85d63b040068f4cf418a71340f2175063803c5abced428c183b066981a7e1b100dc96705517716e0b42bd1f70689c9063ac18ab062885e0cec5f49d49c01a2f068ae93194a811f334cacde7aa3edac1061b87b43fa9d201849532a069fb65681c95db3b04aa4c952a040060c8187e6a63ac16c062dc3a04ac3a4d1661ef067fc69459c1e86a01a750731bb1a70ef3b007c2e62402cc40410619c4067d83bdca54c681fb6310904436f1a6311bc51a81a91aa1ab1ac005887ac19fb1a15aa5b4fb6521906a576cec136c1a3251b254b6c6c11a41a51a61a71a8001b7400b3205058c6cc2c187db32a0439419ec001af10668d9e818307e27665681e000965200568419ea206b86c038832a54a010e50e36f65ee1b729ca550681429510a04015040c11b30874108057b8025d04c100c80c855e819e3217a99c8dd818af06198bfc68c8e42fc18bd972b31b069325ca81067b58c88c9946cc2c16b3427510a0418b122d12900becbf0186537300dba60041ae3065d432e1d20136f37700da6530509369950e41) (cond (Nat.blt j 14) 0x51950dc8941966001b750689c5084e11908904e81965171436065dc5bc5c8186c00eac1b3111bec19600f17651e306dd01a26067d1bf5084794192e13f1f9061ac7807e17fc6fc1801a7606f6f707d06ab76a7adac17320da87480588c6d88c045ad069b01a7c1ae16707916316576f16400ea03b878019f16fa3fe10ec1cc0f904a0193f00da9640402a58cc11f3061b9d896b18a18989a86ac1a71069a41a7907607816416216016176c00e983ac6f1ccc18a30ad6f70ab70a06dd8183f7e35e723d069b019ae0ca652804243a428063cc03a373f0b806db019fe379965b31b042fc19b3081931063a0380e841a712bb6b60019aa7c21f40e03b30e173f00ff21ea58a8117a0698a12994a8172a651a041a700b80b36b10b70b5008e41b65067dc19e506cf65976cec12c90e732d0ed4295373713c18671a02fc2360ca654804fb963109042c01a64ca6db3b047387ae1e994a813f3068e85c9ca98c68184a632a042c01a68a74db3b04aa02b0006cf019ee0bb3a13ef06ac1cc4798da72a365ac11c006cc81920062dcdc07d0aa819b4101a7b37fc84db3b041aad76a72600c8640043068e8a8c192e141a3e0e7540062d0db4a9c6bc18fd06cdc19e906cbc2e8c80380ff14a8d92e594c6412282a10a86548041a37068eceeae59486410e344006bc0da818b41a2061a01b33067941b316bc (cond (Nat.blt j 15) 0x4006c88197206c941e819fc07927006fa01a783d6621410b45b0900feb63041bfc063c09067f41a6d7382aa060b0ff1074cb53a050066f09871f6d4e814200ec732804fec7fb6b0729fadac10feca8804ff4ca97e0d42c3b000196a07206fd419f4071063a401d8c881267067d41a3106efc1a6f76e00fdb600403ed94c100fb6550403f595c1063a018e626992d4ec15f30da964804ff84f4672a27c7fea6db53a05d298ca812323f20ca7328042c419393f22ff5ed87db53a05080e90006bc4fc41bb406992592d4ec15ec34dd01a394663f53291aa16d4a2974b53b041ab2064d509c2b4d5449d74418f37f7067ba58ed46c138ab64c6d42c1001aec3ec06ebc1a3f068d5188fc5cf08ebee590e41b96fb5b06e5bf56c1fb9651907ee588641062dc18b56fd1bb009743105790f6fa2ff27716347806aa4192c0a40fe2019e51d78bee58c6413690ca964804a8f2a754ec1fb9310905caa4c68100f829d2d4ec1435179fb974390419bf74a963a045e5cd772a596413f226c0ed742805d36d8e8157c74db53a042a418797e123823767d001ab83b8065b4ef41aab06fa44432065a6132d8e8184c962a04187e249e8006ad41aa406aa0196a3ba0c873280440658cf9889ea1ed4ec1065983d9cad6bcefc9dcd94187b87db63a0403b106ee83be932d8e81a4c872a0725b54ec1061d98b80 0x1071f01b3f069bc3b02b4b8dc065a9d065b89069b41b2106b84182600b5323041967064c41fd4f52ec1b1eac19018ad242882d02ec014c404147e2b4590a06066f0ba44d372a546414f187a953a049bc99e12a54e8106c91b0669dc969cf6c6c12700a0011c41b6c070d01ae40065437041c6806a941a6906bccbb418fe071d01b370699c3902950422b96510905c06ae1ff4691d3258e8100b65300402590d41a8c964a041aae84c963a0419fb4e42e1111f3b3ee6281067e0b90cf0cff1fb65a8106bdc187240a065f00061dc187f1eb0a8653807b23edac1ca8eb6b043fb2920133633987d963a041af10af260011bd28c18790d865480406f14c8f42b00066ac1b3906cec1b3e43e7b00b3070d81a73068dc1ae12bb063b01c6206c941a350b20732a900ba65704192f00b9657041932068c41aa506ffc1928061076320805f611fd57e9532b30b04192a532b10b041961065b40372c4c134699db109d8c681742cb1b06e5908641009651304186a3280bc067b72576c6c1781c03b65920100ca953050e4183b2b1f654e8126e4031cc4201a7d953a04f710450b4ce8187687d953a050ecefc006cb01bef069fc1a754313651770724be74da53a05d3654e81065c13a13a83a0197447c162a96db5b04ef5d2a54e810651bf001f019fe07b068801aaa06ffdde435c036d4c01061d97801b73))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x7727ed6c118bfd5f88a8ed96a046941e05ff21b6d6c1012ec7c01bb04e946d87da53a042b95e15e81a240b22e58b6c6c10096213069fb65a81070a92db1b045101a25067f29d32cac14b417d2f6eafb98a0404e526a326060015b1d32a4a8132832c069001b7f06e8c7b87cc1a3f2ab4e252c323001baf0738034a784cb53a041a3f5280fb6a80bd4bc460012b41c7006c802f94ac1bfc066c418b5ed532090658ad46c1632b50b0446a60fd0b51ed1e84b22a5068e5498bf4ed92f1a90006ea419f62244ae0fa141a3806fc859c8c42de9f6d8e8100dac3658ca0133a7fc001ba54aa0f60ef068d01a361e44ff2f80f2a87b63b043cd2c10d8006e8d28c1b7e7f50f8071ec1ab8069f01b26320064c41ca706da81a7a0f70b806bb13e52a0198c11ee5edc9dcef08f4cd08802f94d42d41ce906d99a8419e906a912ec8fc5843a46ec3a99943ac39c19a7062ac3a24cad42c1631b50b04cc4bfcc81d94006dec1ba0241c6306bcc18d57f20f5071e01ab5069e41b232fd064b81ca406d9c1a770f40b506ba4c9818b64818a80ab0e44784a82be47e1034324ae062c19e89f8361cca01002b4510006cb81b2c84a963a051d49dc1a2b4f82ef4ae1bb062d17001b7b4a03a70a952d1390678407e0278965b10b05cac19ad0019e506dcc1c3b06badb35fa83b41c7006ab41a7106becbd41926 (cond (Nat.blt j 18) 0x45b41b2d06bbc5b0d8c2f019ea0bd067b81b7b375066981cfc06efc1af1073c01ce106dcc1b61061a84b41d81beb06f9c1d290748470be06790506ebc182e0700c732080421cc82017bc7e8063f9288197822b068a8954c963a042a01aba06ab8b0f406794006fbc1a6106fd05a41aeb168073b0186606ca42e419ea33f0b8067981c830ba067801be7074941aed06ddcdc419a2073e01bbb12937a064a0192a063f036a58e010784eb4fb0772ee0a756f066ecd9828c006fb41cea06c9c1aeb06dd4dbc19a0073d81bb906ba459849c2060a02901e4bc12901922520001bec4f106fc41be0073e81be2073f01be4074881ce906c981aea06dd0db8197f073d41bb806ba05944981cba06db002550d414f5068062061f81e819e07e40b8225066a81972068932536cec100dcb23040325500106ac8313a3f956757f069f81a3313800ca84204197407a5a62a3001be64eb22006ef81be00738c1b2006b901b6e368065e41cef06ec81ae213f120569441975286a43e49567078065dca8830718d6ad6b51f525a9068d4b9838f6a7ed6c122d5a448d84d8828cd90d94000dc95104036a54c10bb74c952a051e01a7f4f6c7da96a06a5bed6c100cd89b49ac5fc2d85f968c006ef53881bb1073ac1bb706d94cfc1970073981ba906aec1a71068c41a28a4c953a047fe93218a81312fc037254c1 0x1c8da64a0613694e8106df40070d8a06ab1d073e81bbe3b8067a41d3f0708819e37a5070c01b70075e8f6f32c197106fc81a7d842951b0419ac76606fb418b2341d7b064e81d2506eb402d50d411a77355654b10d2bf236d528106de40537062a56b595ccadcbcbc81a3b064fc47353e7942b51b05ab9ac81b774b484db63a05ed42b0053406dbdeeb276d928106fd8f400070c94c9406ed41b67075c466ea00a96550419a373d06f901d72064c41cfc06e9018fb1018a35a744c954da1f2d928187cb63a049289901a33064dc18bd0a62dcb5c9dcadebcba81bf2300070b94b81b63075bc192e073e41ba1401d6d006543505b94187f5a334c854c9d21cca810ae1794380087324041c206355b987db64a056f01bedb954219041a6f87a954a046063c85b61f25928187ca94a048ec192e062d190ed46c17236fd729431a04afc05bd87a964a04ae44cc18b0001d3806794021d0d4100187157d17406ea082f8101835091b01ab63b32f653d0aa2fc013f81a6b0c18341731cbd81b673a806bd45c8da4187057406ebc1b61a8c974a041a633a43a6064ad5d4bec1a672f22fa5392f3001bfc069a53f0186e57217106d9453a62b600c974404bcdcbc1af216f36606e91480bbc5a109d5d56b41aac06984032610013a14673a3074ad5ca5e994e8106fb0ba8182d0a42ee001bf3069953e01bf8)) (cond (Nat.blt j 20) 0x1068e432e19201075415ea1f2d4e8106bc9dec1bb60778819a1075b01bf407090ff81a2f076941c6806deaa76d468142cb51a05f862b51b0590aa46c106ea01b3ec4db53a041c29246b4d6326222c1aeb0c86538041b6e5ff5ad6a9f9532090432994e010ca8648043b618a01ba6f95b06a1ae56c15a10019ddb8a06ea41d81d3306cdc1cc4e41ae7069a837a06c1bbb240071b8906606ea01db4065cc1d3e06f981bf63f0075074c81ce9065ec1921069a402e544c1952b51b05daddfddf5ef41bb80719980d90a546c1401bc506b8c00c86428042a590a0117e6255f306af80071b01b818be57174506af41abb2d5f81bad20a001c6b071995ac1ba0076b0196b074d81bbe06fb8fa019f9075bc1c3206d076a9f72306fd018bd5e9570072b01935067cdb06685ed419bd070881c6077706ec86071fd5a8aa8baea5b2d6c106ae4588036a58c1069cc1aa9a7cb64a041a6c062f9d9002d90d410631c9e1289f8c39d2a11e41c24001c61068074941be93e3067d01d6a070b419ee7b0070ec1b7b07695a6fe58197c06ff41aa8341da7065981d3106ee41930062e01aac0ca8428046a9406ad8634b06ae032a1ca01a84b53b05efc1ba433236d9281065a990ad46c1001aad5606a4068c802a594c107680193f074a81bb2064a4aec18ed068bc9d04dc1f032590a0106aa15b8abc18b25fc4b6 (cond (Nat.blt j 21) 0x41d81f818c05ec078ac1ae459936c078b419ec076dc1c3f06b8818fa6f06f2241c7f06806906c9018e2181fc1a6a4549c3b6a1a015f3daeb95a048a593694e81864b93b04b634001a7d062070001bfb078942e9df81abe06ef41dfb874cb2b05fc41b3606aec66e966f74c853a041b7d001ce35e33630715bb0790b606fe01e240678c1dae070d83941e220b777b06ee81bbc076ec1935661073c5ef6a76d4e8164db53a043281cb6077d9fb46fc1ab706de802e5954166a001e20066fc1daa070c81dfe06adc9077e81cc1c43b590a011a41ef7ec864b53b06192a4ec167206306ccc1b2bcadb86a057b432990a011c792ea3e56c1621016e01cb806606fb41df70a00ab5b0601b290a106fe5ec8ce01b82e82b1dc01ab0008543504192962d0b73ab076a81d76069b5500b651704e06de42d45ec02e585c106ca01aab0737e1071a01bfc4e806c9179c32a15201743070428651a041e89007ac5916e8fcaa36d4e810ca8328060ca442c1328510a0402e440c1a85db1b041ae0001afe12a1b6d6c107184fa845b2001ca95a9068fc1bbe077a01c41c81bea3295a1077a819a9075d01bfc06e801ba21ba698fd8cd8bc1af806d88f62d5bb3601a7452070f18c4406df04dc1b3c3a4ba86519056c01c3ffb95109040068f01a7c354ca442c16b34772a442412f0216c01b653c0071f81ca35a4 0x45e1f3b50ec6428041abb3f69a81018f81d3e160071cc1e7d1327f60ec3730f4131079fc1a3e078a41cb106cd82a01ce7077f419b03be07c06cb8193226606b805c41e41d3306e22327506cd04d9998186c061a81cf1072948981b72227063d950b6c6c1063dce22906306213c137064b984219051f01bad06eacfcc20f80641ea067065071f5c801981a0006ea81c70079f01a3b078981cae061a5ae4deb2a3552c11f500a8422045f83b690a010ec86480446756f7cad964a0693654e81071b802ef2230feca780765bed6c1ecfd98a040630071dc183e079ac3902a190a012f0b9643190659354ec15682b5358b0db0032a1941a86c53b041b7aa64c53b069f2552810ea6428045a85adba05b03aa1ca010fea87805ca18c681eafdc6a041ce5c64d53b069f190a8100182f0086422041b660bc3b71ad64a953a050fc7066a8d954a072bb65a816bd017f018280718cdf1ed08cd890cc47a190b6c6c10fa0f5a7c964a050e81b6962c3b10670a30eca878041b81c3b2bee6c10fec878044070e81c38a8d654a0723b592816b9001ca71a20b00621a617f06752f065008431306a0f6c6c1017c57c81c2606ba432e14e0106b8003ee154117906aa418ab36f078c019ef076e81c6206f981be8074b01bb26a76a567906d801b3e06ea19d59cd884e9b2a76cec10740760c02e54c817fb17a0a0))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106ee1952c42c101a881eb7063e81b60874c93b041bf2062a5c9f21b6cec106db1d218ca81001e7806c8002e484c1001d77075f05f81cff4f912a674101d710b700cb524046b802d484c106bf00075e59e44bdc73306fa85ec1cae07ae05b418311273ae4c48432a58e012b567016b07ae41a780798c1ceb071bc1c71079c019ea6f6076988061c82e0aa5c89bf81c310fe276074ac212a0ba062981b3a3c0076ac1b2d128120081b6d06dac3cde9448cf8da8c4881bb1070e03ec0076a83fc1c695049402e545c106a841bb7074b03b9a84f861b6d4e81183218ca0106e9d8ca442c10e6019c849d472b06f881ca607ac01b690bb076942f8ab82881c68079a45cc1b61064b428ca076b9bedbdc1c2a0f71c1b271220fa10294187d3c03ee55410748c1bb267e2380749cef01ba4865db1b04006d981eaf06d91dc9df03e82acee81d2167a0ea00fba55041ba7070d150aa46c1019b1bc41eac069ac1e36072f81b6307c07a983f88c4187906ba439c1b61009532304197806e89db9dc01b2c0a70af5a506f8428002ea15c10a006cec2842b1acdad4aa02880668071f47c81b2206ce03f8b72206ee4a945a81ea713c060803d8df4032a598107aa01a67078c81cba22c27e233b964309041b3c0764208042b0010c8001061c832a54e01a64db3b048a83d41b763e300dc8650418f9669 0x1071a2a1b6cac172a3c06f76f81f9077b01d81f2c065bc1bb5077071a01f01bf5748532a072176cec106edc1b41c6806bc41dee06bd41f32077901ba307be41dbc481e3a3832e196014784b7654db3b041bb372172b583b5d520116ea18864106d201c25723862b10b041c3f0a7620805e9400ec865804a95cddd3218a8122d567071ef1fb596816fd53c0ca865805d76a4e817716f152901ba01baa07bf41b7806fd81d73073c41cef005320005df5dc41c3607281be5d3214a81062d1d32a4e81516c41ba56b646506fe5bb50525001de36e4076fc1de406dc81ee8076ac7981db9063064f0024c84c10661f607be01ba1063070d0032e4d8106e91a06af8192e064b01dbb07bfc1db1076e419ca9cbf1bc373ee62815e1936cac10086425043b61960100ed86404021884c106db01ab20ed6548041d66073901ce265da93a0654ac42c1a7ed86a071fb61a816bf06fad3dc196ba82db1b076bee62811db9c032a198164ca82a05d32a0a81339071c54b699764ec14290730ec6528040070f81c2406ff8dd69972cec11fac65d93b043a994a013740a901aac6b41da006a9c18f506ce41eaf075c8b95ae41ee0062cc1b7734a0648c1b6900c9635041b6c874a93b041da206aa41d7838fd4fee1b6a4e81748652a050adabccf539ea1b6cec112f6b8070d41bf51e74e3862db1b0429d50201) (cond (Nat.blt j 25) 0x126606fe01f31241e2b072dd69139ea16e4ec10ca8628047ac1a6c06fe03f95c41ca63a177076a5a585da93a040072b43953901bb8075c41f2d3c9881ea910e00ba9330425680728c1ba306df55b9dad2c43ed2ac1bf500982a1ed52c10e2063d41af923c301bf107ca801d909810788c02594cc1075b15c81ae90699550a4c6c1642931b048c87b01aeb86db54a05d907880181d6806fbc8e418ef074901beb0bc7eda7c854a053883a9d0a0176307e012806f52de196a4ec173f06ddc0234078ac1e27065f04654b92b0402e58941065a81cfb7ba073a4072f078b81e2a2310789019a706d0b2077a01f6406fc429c1ca206fb41b81dfe07ce01b2b0b4070b5a078a01b2f07db01bb300b92170402e4c84106f9c2b17077e81df85e8392c21976cac106c881cf9073dc511cf81cbb071ec18f8a75cb3b041beb0ea754805ce01cc05691c1cf4076c01d8ec10d05070f45d85f41a65001beadaeb98a071f6a1a81078f01cbf5418f4781be672e015971fb69a81a85db3b043b1d520116f75ca82a041a6506c001dfb0a506ff8a077ad6ec8881df507f065e1e0a3874db2b041f3406f841dc192706bec1df806bfc1f3c077b928d388d06efdcb403b61d0106135672653e0c1f01a66070c819b207a23f441cad06fa9cc02815a86d93b040077f08bc1e431d50201a75cb2b05d7218a81 (cond (Nat.blt j 26) 0x41cf9063921f2d528127f4bd87c954a041be4471004a8a9c193d06b075c01db60745bc06ccc1af70608dffcb07e840321c8810ec8728041da0060b4da14bc9ec506ccc03b6610172087db54a052dc1bbf4271b23b65a81524021f655281c7d954a05bec1de27ab06d94006ce93b9ea8898006a076b01c331204444ff5c1b39093b41e429c7a0195eb41cea003fd3f81b3827c069070b81f677c1e61076ac1f6b06ee168ce06a901aa27ac078ec1ce9a7c862a040778389e819c1c2c07d95d078fc3f41930dc96539041df81c1da85af06ba4415ff50b0633c42b52b42d26f252d81ce60c1bb55a04b4069fe9f258a81078dc07750fadc86539050a41ae628037218c100da867049d0192a7f84265aa526061077cc0150844142707688cd89a434b0073804c5762e070950f03c93a45a69f194a81721078c55fc5b0fe0006b85fac3d09c4192755e076801c271bc1770c1bad3f547a06d3ec428531a045c88a81afe17101c0f25a406bec9bc1f2c5764a3842931b05ac88a0026d681bff07ce10078c83c01923441b27075f00372a04109fc13accbd3d8989dc96a8fb098d29d0f41ba8009ad806ff41f36381e30075e83b93b41b27101eb229747ffb54219041ba64ba081a723c7c81d317760f9003b01bbf075e01f34581cab515d81bfd123003ac1bbe06c9002194cc1501d7606ff436a15201 0x1141ab606ad01f2d0ed7528041f284f71c398306dac02a50d41072e81da4580067c5967f0619c00a1b41d20073c019f067e06199db6a528164da93a041eaf00a0086522042ec8001eb406ef418676f006fe419ad7b70a007ac81eee0ff07ed41fb100d95350403655141481aab07c893b41ee207980015080013a00ea7528069d72d2c10768c18661c1d684f1060843b214a012897240c2d02e032194a01001aa307be01b3b075d7f64c424186a932a043bc1835265001ea707aa5ffa50ac42c1852b10b04150c42010ca8528041ca4fd9431905bea1ea50a8175da94a04182d66701fdc1aba074e8006095390006090187a001823063f40060881920001821c9db65a0407ffc96db4b0407fd63c01ff0cb807fb73501feb72590e4101fe37250864101fd81cb401fd77258424101fcf724c424101fc83f807f14f801fc032e1ce0101fb832e1ca0101fb032e0ca0101fa55a4007ba1fb407e700dc96304007b90032e5981001ee27a0001d2f62d001ee17b901f80c88007af8032e5501001d2a00ba95704007d857d4007ae92001eb800cb9460400749002ea5141001eb55f0001eff009863304007ac8b94007ab0024c8541001eaa0ed001ea9006321304007a9c018c8441001eaa0c4bc18627a0661078941b6a064b80372d0c1001ea87a807712d5bf06cd9e80aa81db9065801b84))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x106f8829c4f407a87780ae06d941bc1fa2001c3a063904bc694ee02875060b803b61081009842304ad45a403a1914107594d864db3b041df600ed866041a631fe1fb2f407890be01daea10824126f062e019ce6f0441e2f1fc409c89c4012806d062941f2a070cc18bd234766071bc1a230ed8708041bec2310fd17d76b763076b04941dff07c9c1b59f01a83d41f6307fb402e195c1068479965b94b06e5950241075ddb8d8ffae594e4146f0096543041bfb0710ed95280418819241a27791f4701b3606bf01b3206cd14e5da418790a3c86db4b061bb64e81076e803650d413418b700ca876047c5b36065ca84a041e302ea07880e07888507bd831d90a01c64db3b049810e898898c3fb1d601001c6ba76db4b071db612c107ba01e26c6ed94a07b3f69e810fec6580400749c1f620f2168077c81dee077a297210a81a65cb4b045fa10b6c6c16e50eda75804507880183b00ea874041c603e107b8c3fa99601a6ed94a0403bba76d84b043fa9d60107b88ef08b803aa1981267001f7f6fa06fc41f3852307be01e76079d06d4edd0981da1643b1d4a0165d72a5281076e8187d27306275ca84a049cdcac9d01eab528431a0723b65281060d400e00096545044d50c87adbf41c26965db4b0403b659012a7fb9654904183907af81be7061c419b7166077a9c81be02e81db407af32176d2c1 (cond (Nat.blt j 29) 0x42b81941cb50c29360789c1e290638c18e447b070b43a41b6707de03b5d42012e5075b01fbd07d942d16a0b7e307df41e610e7064903a401e02767ae16a0af0639c1f6c071d418ff7a60f613d7a8072c41a65061bc5a01e622311380ac4bd3f3381b8032a1c410bd064881e690799480e6578181f63062da9932cec12e80c28f50bb061b08e01fb0865d94b04ba82f49bc01d68c18e007ed81b77a5c642a05b06c2352e907e00287e063e41cb7101f3a07da81ef4079d91f56841e0187807ed10e01bfb07957ca6ed84a041cc1d4007594af01f3007cf29db252c107bc41e73b965209069fb61281062e610f6c6c106dcc013d0a2062e81f3f071a018f226977b072901a385c1c222671e7079ac6cde85de41f3d641e71078cc18f62c28a900d76430419897b422fa86db4b042e47e45a84db2b04b7a20a3d2e50c424106dc0cc41f6b2ef528310a040072a81f291371ad37a71db2a12810680799b1bb61281062063004d01e418b107cd81c3f063a4981dc81c7b068bc6f81e621aa778770132078b01f81b2f06cb41ec1fa207d101d350b1004cc1e018b007cd41c3e063a08fddc41c7a068b86f41e611a977776f07ccc1d52984c41e2b3bc075b81f2d17f27664ab41fa10b014194dd840c1b2e06d901f403619041001c3c06399dbc1c78068b06ec1c7407e8c1e15b81e81e5d941dfc639 0x41df407abdd36a4e81c7da94a041f750130a1b01e7e06584307af019bb3828741a81fe074940219514106e901bbe07f8c1fa90779018ff077b81e62065e01966064f0dc41eb50f127a7ef0e507107aac2b419b800a075bcc1a4079f91066cc698ac8293307ee01f3407cc83f019b7d7eb96a041b3e074881da40086543041ea80eb301fa60e2073ac1ab71c1abd079f8606cba8431907ee50c64172e0eb7fa120528430a041a818e0078f1d72a0e81336001fa10fc0705650e8003981d7f079a43ec00c5ec1e752019aa17d2a917406de01b7607fbc1feb652931b041c2d0f21e206cd59d5a9863ad064bc1ce7005e41e731819a80a0fc5eca9c28f3076f01d6000b932305ca9ee41b7307ca83c01fe8066dc1b33070ac1e7000b9431041932073806fe1976d2c16a2865a94b04ea01ce2064a80174079b8a881cb91767350a0f1ac42ec18f37b407107ec81f7807dd81cbd072841a710bc064ac187b2201c28ec076dc1d3b0f8965b32b05c941b7006db81fe9070902f01fe3852b31b041fbc638a7c852a0432a58a01079a32a76d2c1064a82e83bdfa401e627c7b41700b5063b41f72071ec19257ac7ae072dc1a6b061d41b1cbdaac3f0572000db3140650acc6c106ff52a7c942a041fb5007889e1ec05b02c418e907db81c7706485ea03e1ea81cb30699c7d81f6c07ea0283206772b6a7)) (cond (Nat.blt j 31) 0x106bb480be1c196f06eec197000196707f9c1d7007fcc1b260a2e71d76d2c106894292807c901efa00dc645071fb65281c74db3b041fbf0c2e710f6c6c1065a41bb3065a8286007894016c065916d4024c40c10a180283e0668c1eab0708c2c210b646c16250fd001dc3068a49887b0183c0659c1d6707fa87a81ee4067e428b8066b41eec064d81e29064e41d3f07df11d41e2707ee2971d0a81077b8283b0658000750a2b87a84b11cc9801e252f607b81aa419a306e141fa473406cec297e07fb01b41ef0064d41b2306bf41aef07b901eee07ef019fb06bac1d3d0f007ed81e27f964219041b32a74b93b04fe2ea3e5ac15b40669000710a2a81ebc065fc1a87901ebe067cc1f700a2c91bc8f01e2106106fd5f2a4067d4206958023b1e5060d478c1ebd070067c8032195010c854280419f206907db428a700b654504bb81d3d00654310418322760c75428041d5082010a3c419f007bfc8066c0197400ed65404aa03b550a010b33f7201e78101ea81d536a4e810eda85804196a00187c25d3218e811400a694957e28bb4507aea152a4ec107688196a2a10ad3f1642b10b045079c618f6c6c102ea190e4118fb5098c4281001d7a07fb41fb306ba81eab1fee4c824157606eac0258c84112c2e43aea18c64175eb94a0419260e7520804006b91dc8196a0f4064e95e03c85a81ba60e8 (cond (Nat.blt j 32) 0x106ae4ef3abf7168101b22507d888bc1c330a2a9ac4182d067b4c88d91fdddcc1877077f41c655019ad12e2ae238062a01c3d07af41c25075fd384297e274612060c01ceb4c293f074c41f2e067c51ec6d91076bc307cc01afd00ca87004186506cb002ac236062994074070ec18af076b5907d80182b074bc1a3700dc8570723659681c8da95a071536cec1067dc19e10ec54280723b656813e114efdfdf2bb6568100da8550432950a011003ca888b0187c06c861e950a810609e9536cec1ecfda5a0401b40a0a8282806d941b351c3e41d7907c81cc05c4183c007f81c220a1e41cba066f03b614a010a4b47e429a306ef41b6906dcca8c0250c4c1064a81efd07bec197a072d0ae019be0fb0a1ac18d1a0031d4901854db3b043d0282506d805b1d7219281075cc183672a007e01bfc064a4192506d902869064981cb0007dc1bf90a4d8029d89010649c2867074f01b62072b819b40649000a9541a3b07eb821f50a306fe428700120a8501a3a07eb41bea0a3a419be07bf49cc7f4186d065e01d7807fec1b2e00b943704183b0a0e029321fa07bd01a29065981e390a6f829d8ca01077c0197107ad81968075b81ff1075881c2a07cb429330a10a2fd290707bfc507fa4021d0cc107ac41dfd632064e05dc19745e075c842a0419aeeafb97a044a84b42d80065a41ff506ca29fb65281 0x107da99068e418e36c18ea7b03f6728531a05b0a2ec189600df8183107507df1eb418b1078dc9948e0ba09c818e207bdd3ec9a41c6d0a391badec81867073201d7d0778428740638cc9c1deb064d180b00d8542805eb403619581068e45071d41cff063a428b81019f6372a3596c100ca855048bc7c41f644c1a3345506391d58fc002e326d062f41c72077901c01d6607ce986b207d941b325c187b06d88026c062f41c670a2f81bcb8818bc4f5075941a710a2d8197106ca41b27068c41a2f72407cf41a6b201f394b006d841868061e9eb818714f06e21018a0153b818060631c006e07dd49881c660a2f5b9018602317ab073f8ddc182a7a6062a81e30070e01db22e126b062ed3d01d6407fb41a200663028b5065c01b6606ca21d36cec106c94286c068bc1a2d062ec1a01f3b064b100a8069a5e98607cdd2b81b3f0619818787ac061bd3b9b8002a54c41061f72976cec14ea703f21ca017b23f6968100994be81a0aec18b53710769828f8067aea32596810da872804f907b818b9a8ed65a0418b4063ec18bb078cc192c064a2a5758ec100db01ee57ff06307da9dec187f078948dc1c3b0a2c9ae41835067d41801841cf3233070b41da722e2b6260062c01d39073bc28a82418246a51b40ee00ca755069f150a811e107cac2860854cb3b069532cec12c19e20a85428043a950a01)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x14e90a484edd743222d0a3dc1a6813d07e9403ba061b42c41fb87e9063b41e73071ec1df527b3240a2981a231741429200a3f8db07801ce30699db981fae1be0028af704c01be60b006fa802a59141341a3b061cc1db7069841c79077cc1ba733607ee81fb6066d81eff2793763b8061adf9c18eb079c48e01bb907e90032591410a39c9e4c854d08a01eae4250a1e428a50a28c5c4036191413680ea8658041a6257d07ea41f7f061b69db2d2c11e1066c42b81f63079f45ac2c81a21072f431d48201002a41fb0061ed53b206195f8418e5079acbf0a9818f6078843981a220e80a6f0f0da581c37ba85439043bc1f7f07dc01b7a2400a727136252d2fa07afc1dff0a7d8bc028f23c28f62a4063d039818f53b00e44c186307eb9efc18e3079a41c71077ac38c8ec02e191c10a6b01fa506922133a077f01c340a1068e01ef600ed854040218c8010e54791c1924079a061436a59601068bc18671714e3842b10b050a0c428107ce50d00077b81e70072803b0007d9daac3844068acc9c18630019b600d9635041c7d0e507cd41975528631a043a0dec1f641f10bf0be0689802ee278063a01df3067d01ec2781df1070a41a3122307db8183c0019fd07a07e84186c0a4c88d81a26060f9480bb41eb2077c801d50981276063981c7b063bccac9a4e89322a172cec122a36596811ff1f7 (cond (Nat.blt j 35) 0x5dec18ef07eb800e3181ce127b10fb0306ff49a41ea10789d94ed06c1071a0186b0038440c9652804af559828bf064b8197f0043102041c6b061ac99c186e07a8403e7061e82f81fe57f62bb564072a018fa078881ea0282a630a4b5cd018b00c2069c019e006ed81c828bd065f4192c00ae958c1de5078a428bc065f0192b002f01fe327f202a610a4adfe5cc81a0f9418787f4063e01e7e32f2b9064a41db223d562560060d02a337f5068c09b81fa4141f74187652db1b0419770c1de30a2e81931078c41f83d81a01a41aa1066f41b41b7506dbc0260c9c1069f01cc2a01fa44fb2bc06eb01b7c06394032c2b606498194f89fc80254c48126a00c953504197307dfc02a54d410b607ef420a8ec292572c062a02a39061c9fb818f2079e01ca0077e81dac0a0d41a68066e02b81bae06dc01b6a0a2d41a78064b02c41e43c41bc2901fa04f72b806ea01b780638400613be061c42d41fbc7ed063c41e772b20f1109fcca01cbf23e0c186e72bfb642190428ed0a2cc4d02923072d01dbc06ef81bea072b01ce2181fa907be01a29485069981f6c069805e4dec18781a71003bc061bc2cc1fba7eb063bc1e75072f48f1f071f41df72b00ef00b9647049f0c9418a42828b10a2bc4c81dba06fb01bbc06fa01a64066e4462207e9cde501f5068f818760649c3068985ddaf81f6a086941ce0 0x114037214c106dd81bae066b3ee54864132806aec28380a9801ff806aa029b5072bc1fa3066d019b50768c2066981a20066cc19b00a7f41e37066bc1e39066b819ec0a598038297b0a5dddc5dd01e382e901348d06ae41ff60a0d81aa60a6ec2878066881cad0a8844faa32152813717666760a3a428ed0a5d419f3072b819fd542961b0419be066d8286e281968fb9530904286173e06dd01f7e00f381ca92bc06ed436d94e01069801be20688c029d4c8107fc82ae007de41f7b00a543507236d968100a75460693214e810a3902aa60a4b01ca50a5b01a7a066d81a2f2a906aadd0a586c106db028370060a0c001428690040a1d000c29a800306ef40081be0001de706bccbb83c540d965280420a1bde941df806ac828ef062a400ef481ced0a4d9cad007fd8ac8bb04ac1de52702c2a3e0a3b828e6062a0183b27a181aaf07ef41aeb149dc1f7b07ac4187e061ed906cc2c1729641a060a590681060ac292d063dde8c1fb6001de12e81c28ea06290e0eb07fc8ab818370da6528041aaa07ee01ae62b40d86528041aaf3f21c18220739c293007dac0194c8010096524040258c801722339064cc18a2267071d02a44841e01f72761065f018260a49c182577d063c41fb00030e5201ce30a4b1c8463ee062841dbb266077a41bff26b07dbc1e29631b40b041c68065e818240a4941823)) (cond (Nat.blt j 37) 0x15bd296429531a041a6b070ee94ed86c106ea01baa0a2f41aec33d068e05068d81da2001a56e01cb30a48060a8b81e6d06e9c1ead00ba533041fb806798035950c187a532a0419fcca9d65b04297e0678418767aa001901871061d43067fc19f80095420041d37065a4297c072bd6d802f83325a10a0a40063741bff064a8032a1c81573071b81d200a09c1d3c0a6ac1cac068b55c819e40a3dc03215101c8da94a041bb8077f819b6063d01d32067e41a3e067e81b7c01f7990a29019ae0a79c29bf06ac81ae500ca9630428610a08500a7ac1fb407ad81eaa078e01e2c066c028ff071801cfa071a0297d0a4b472020a69c29a50a6841cfc065d82abb069901f7806aa41bbc77b066ccae1df8061c7576429bd1019bf1c1ae30a0a82a23066c428a2068fc1daf0a1802a6806ac029b3063c428200a7e01dff066b01cb7066b81a28067841a2906788296e84db73a041c70067e419f40abd9ccad82c106fa419bb066c41da9066e419b8078f41b77066d419b3067c8065469606b8028270a88019ae0a1fc1a3c0a0f42a6506ab429b0063b81ffd0a6e819a90aafc28f10a3b429a1064c41c360688419ab067c96ba50ad86c106f9419b90aaf019af0769c28e0066dc1e3b06dd419b2066c419b40a5a819b3067c00498067e58f428ef067d005164574c29b50a1f01a390a5d81da7072d41ab9 (cond (Nat.blt j 38) 0x107ae0a0819a9062edfec29419ac073d01a607ef069881a2606fa01bee768766001eb72fe0a3c01aad077dc1b42865337065079a424521c07b86f707fe01de0064f00329d10106f941af70a4d9cae936d4e81063e9396546d82c142a951a040073fc1a2d063f818b3060c4d38f0a3e828f8062d5ce41f6340007e07f0a3a41aa6069bc70a6ec2961365077d880a6f41fa00758029e3067e428ab0660a0f94073b8507fc819fb0a4ac3065fc2a3107ac0bdf29f596c10c00a007fc019f9065fdfc419a6065d01ec1cea581db60669c19fc065d400630a0ec1cfb065f1b0a8b81ff76a3201a29063e818af060b4928b0a3d828f4062c5cd41f3f30007a07b0a00620a3941aa2077c959402a10c41069a8021d09810a6d4293b33f00863260429b607de41d390a6f019f20a29028370a8c81cf706ee4bbc036d94010609c8065dd60a8a41ff267e00b95350654ed86c10688818f3062a01826931b60b065d2d8ec1a74b63b0428ec0a3a818a772b07cd72a758ec1001bc1c01cc1bb10a1f212a5ce81077a04072f81a3f065c5f8c197806d072f01bb2201876065e59901af406f901fea069802879068fa132a4e81068a41da706598007206c06d0a2dc1a74068f4283907790bf01eba0aac429395a0067841cee071f96fc292b072e8800984310402e10c41072e81ea400db6400403595141201972 0x10678019e2372071e41c6b0639ce749632a041b780a08000bf0bd0e20e307af4dc01c770a2a02e41d7f0a8881e3300c85240429f1069a01a650a49cdd41d3e076801a710a8ac1826063b01aad0b20669019ac06d92a76d968106ab4287f84da63a041b70002fc1f270abf829a60a1074f56802879074e57b4e07cdc02d8c50136b1019b9cadb64a04e981c710a5a81fb90a2882cd7c07a029721c19a7068cc20ad382a26075ec00bc369071c028a10b207e57da8db65a041c6107cd4286d101d370a7881b2c063f6a16d8ec185db63a041b39065c000b87a406af81c7406ce000b50b75f70790a1c419b20ca973804ca81c3c0a9ac1cfe0c9532804282306fcc308286706c9829bc074c5e841abb071c41b35002b81e28069fda9029fd075c805e3069fc1a3506ccc00b20ad0b00ac074c01d028f7068841d2c37306ad01e245829eb07eb81d6e0a7c41c028b91029fb0a7e41d700acddf0789830689e12a54a81073e5fb8282107ffc1de706fb41bef36506cc59e01ab70a2d9cd01c257720028f7071801e26065f019750a2f41c2c0028f406ac41d2d0828ec070fc1fc28741ba0709c00a90a80ae0ac0a3cc1ab0069e419fd070074b0dbc1e204829e707ea81b01d6a0a7b55bc2aa60a1a0d981a2306891d0a5ad10a794b0a6cc29630a58419a600d8544040361d1010aa801c320a8e42822))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1542b60b041c3a63b003f43f029622418323e40c1f75962b61b041db80a8ec1afe0aaa4283607bd828720aea5c941d260a7ac1a6b065a01829072f81d760678c1b41ba20e00e6069c428ff0a8fc1b220ade4183c06d9cdd8182a003ec3e87060c0f882960069a81967072f41d753a8072841caf101d7706aa019e20679c1b2106e84292806df42a710a3f828bec7db65a05ea03b019bfa4c753a05af828670a7f01c3d06da8292a103c800f70f80f210182d0ae95c841d220a79c1d763a5072b028bd0ee0b80a6b5bc4293d0699c5981964072e82ba10a7fc29b30a9850dc28bb06df96e58a1e85a963a041ae2066ac193906dcc1b68fb961090400f53b60c29e4073fc1f67073dc1f3306bb02ba407b8c29ba077bc3618ca01071e81ee406b9800ed0f30f10b50a2b42938069881f3b0acc829ba2039802594c01075e81ab36f70a9fc286807da829393780addc29f7073d81cfe078902a390a68c29af94b653a0419ef0a5d01cbb0a48819ee429651a04297d97b653a041f75a4b653a042a5cca010a70a5b8193f068067003b03982b81d6a5ad0a2981d66381ee63790db6548051067981c7f0a2c03847d8321502010aa07a98297f07f9860759880a7c41f64009631404287b0063103041aec06ce419610c84208041929067feea14c641068c81b660a1b8197d065fc00e50e30a70a1fc1ebf (cond (Nat.blt j 41) 0x106ed8e9019ee2f80a00a2d8e964c6cc2c107ae40078801e360a1b0bac1bb4067b00137501e31073dca07dd45e41e250a1b42825077fc1b790a9d801364c1cf2102a25075801d3c074f8fd0283c00ba641041df707c8c2a74072ed1081cf707cd41f7306ed41b7706c9c2823078bc0078c0a98a900133073bc2b290a0ec1f7b2601ab0a9c85073d5a9802e5944106a841ce23e40ab8428f706d941b66128070b01f7c06da25950c6412a323c23f260268601e7307fa428e90a4f81fe306ec53a0bd18e190a4c2c126407af028b800c12f073bc1d7500a9635041fee07cb828e007db01d3a07ca01bae0096414041af33ba072cc1aff0064103048ec1ce017d066a028f10a3901ea6122237004ac80a7f00258c5410096317041a7c069e0fb41f23074d41df13b6072bc506bbc2a68072f41e790a3b8dd03fc8d04073941ceb07ca41ba906bec7c41e2385db64a047c41b6a07d981d32077e029f7642b31b047c81fb9004983069e41f2006c3ea077b82a650db6528041a740a3b18d819b916e077fc29f41ee074bc1b677af07d8c1ba1173004903f82969069cd0073981831065c0183900a96320419ab0aec0fa802990d4172b00a9646041d2b0a7c01d7f1c2aae0a1dc1f7907bec1b23181dbd141dbf0a9a81aec0e50e06310a399be829b60e1073b41c790e9069dc2a50820106acfd9508241 0x1005d01c85d41fbd06fec4d0293a0a4f01901ae4073ad09c1c6f06ea01ba907efc1babf96543904b98fe13fc8d4a8c9ec02ea19c1071bc1a27070b4500b96310422a3072e81cbc0609428ae2ac5740153698e810a2b95c8aa818230a4a01bec2a2001da7a54b93b049fc1cb4005b4032a1d01063e0296d67d079984ac29310a4cc2a3b075d906c1abb0acf8ff829e3071b01c6606e80f1428764a827166923800c8644049c81c672a80a4f02a20a84b93b071f6a12810a8889bc1d7f06fcc1823005a01ab73fa06df170ace82a3107ce8ff070a4ec2a3707cf82a710afec6071901be64f300eda74041e2b0a1ac18213e40aa9908c1a762029f2081da3239075f42938074d42a20005985941be83f806de81c624f1079a81e303b506eaea1364ec10a3b4dc19d4d9029360718c2962338ecfb97a041fa433f0a88cbf401630afc9594606ac8fd41b770a6e920acd42a2c07cd4fdc032d94010a4d42a310afd4a9430aa8428662b44eda86b93b049f80078a01e22069bc2874fb94219041d7b074c429300a7f81c3d07dfccc8013e06ab4fc01b720a190b078802a7d01a66e0a8b01d671c1e370a490fdc2934078ac6ad3a01b3577d00b964504ac41f70142bb40a9ec2a774e00086420059ac20a8801b7d2ee2a7067bc1bb701713a66b078d01b322af07db81aad07cd02a29075902a277e45a1)) (cond (Nat.blt j 43) 0x10aae82a7c06fa01daf0a2ec1be90b1801beb2a407fc428730a9d080abc02aee07acc1e79420c84d93b042071006bc6b82b7500ba651041c302a43b03390e9bb212810028bc06fc429343ab3a9c84e93b0400a2b01bec06fc4cfc1bf0006a46a01af843b0cb6508041f3c077074e0296d072881bbb0abd42aeb07ff019e207ff82c2573d078d15e41de800b9215041f63654910b0428ba66e070a0292e53d576006902886941c2b242af20abb82ae80b0d81ff90b0b81e7146b0a2ed0915f15c55c15e4296c690d4296a0ca7548041bb707fb99536cac152e181c81af20a3dfe5950a410acc41c7c2a90c28b60779029af0a90699c1db4a75b93b054901c2b005fc1c7c068d02b7207fa8296706ff01ce8070b0ac948c3b55020152607ced48c007b0b09c1e6a0a2d15a81c429751ec06dd828be0a2c8bc95d01bfa0a2b15b41a32005f05f41e81c230a2941cc1a0296413c0a589107f94aa82bbc1f54b60aaf02ab8250dc2974076a54a01af006dd428bd2b852107ddc02d90c411e917207ec198462ab2a70a1c0794f9c1efc067e4282e0c1a30087c55c4ad9a8c182f0a4d1ef01bf806f7fb001e02972060ac283b06fdc7a4007706dc81efa067dc282c5693381ef6aa061d90a18c2811e9963b10b057ec2920001d05dc1aea07dc4019508c10a2881b3c7b66370609828360bc7f5068a81bf2 (cond (Nat.blt j 44) 0x10021000e31e696b653a041ba8072ec01e41e30e10600ace829e70a6c429a70a5f81c37069e140a6ec1df006cdc1bbc0a4901fbe0065323051c01d690bf06fd41bb83e30a2b41e6733807fdcd0a39508c1bb4070a82af81c28eb141c2c077b418230a8101c29682823061b41bfd071956801bb506e941f3f63306ccd196a1b24ec10a1d98a219364ec1002f429200a28818bc2b30cedc2aa7002f0283306e941bbc062ec1be40698800a0981de8428625002e86f46f190a78029aa0a68029770accc1c30069c4d0a6d01b3007edc2e428fd46a06fbc70a2fc1c24526320a04019480c10065213041d6e0a5fc1bb24740ac8c2afd079e01ea65b0061a258ac42c1428070ec2961c86d93b055bd6a1db400b41b71b64c29ba0a690297a0a5c42b2d070a81a6b1c29ae06ca81fb1464075ac297c06fa428f706ebc1de34710abd82af4079fc1eb70a3accac1c390a3955b96b297218a810c2b230a0a969c1f72546320a056941bfa0a4f401b30b11b44029b70a68429770a5b82b2a0709c1a68111b829ab0a3d02af307ad01b2707eb91841d680a5e41bac079f0ca028e25a953c0a3a01c3656b07ad82af10a2f01b210054213048ac0295090107fe81be90aaec7d87006c42801b200a4942ba3467075841d3f463072ec1c0297606e981be406f9429b00a6901cab078d4906bf81be706fe81ff9 0x10020c4c82835003062072d000c19c1df5002232077b800c276200322f072d800c607eac00c2a310030ad80010a1419be00528bd401527c18bd0060adb0021f4018b600807bbc020c59518c428100625406fa80192c40195222129007441fbd0085429340070fc5818af0070fb07ff001c2a2a007541a350075001d500810071f8071ec0187d53ac019106b8c01d0068b0018f0d8740804010d06fe40107c81da60041f11270031f0075d80091f00101fe80041ed06cf000c3a41be40020e806cf801ea1440c7a4247c0a7841cf6073b018b206ff4293e067b01bf00afa41a23071b01aaf068901e2e0a3f800d1b80082c25))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
