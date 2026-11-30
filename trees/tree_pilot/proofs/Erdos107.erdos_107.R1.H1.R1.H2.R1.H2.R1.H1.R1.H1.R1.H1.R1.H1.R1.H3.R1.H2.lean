import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,true)],[(873,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40000005f04032e990101b00f98650406403a6194101700d9865040640365d94101700d97610405402e5d94101300a97650400ac00d87610400aa00c87650400a800c87630400a600b87650400a400a87630400a200a87610400a00710098765040081b80081e8007c06d0098763040000009f04036e9541002b80361d481002b00321d501002a80321d481002a002e1d4810029802a1d5010029002a1d4810028802a1d40100b00a86540402402a19401002e4031d9401002dc029d9401002d4025d9401002cc1d8021d940101d00876450400720087546040070008754404006e00875420400a900765460400a70076542040000001f040261cdc1002b403658d41002ac03658cc1002a403658c410029c02e58cc10029402a58c410028c025d8dc100000003c1008763504058021d4d81014008753404007a0096534040078009653104006b007653604006900765340400670076532040070009643104018021d4981004008752404000000af04021d488101c00765260406801d948810018c0258c941001840258c8c1001880290c901001800290c80101e0094320040700210c90101a0074320040600190c8810160064320040500150c9010120054320040000002f0401d9448100a00963130402c010c85810090043212040100258c1410000002fc10096303040000007f04010c8081 0x4022e0e8752804022c0c8752804022a0b875280402280a875280402630a765280401320cba42804022208754280401ab086542804023b076542804012a0cba3280401fa087532804023507653280402610ca432804023f0b9432804023d0a8432804023b0c743280402390a7432804023708743280402350a6432804023307643280402310b5432804022f0a5432804022d08543280400ee0fcba180400ec0cba7180400ea0cba5180401ba0c875180401b808754180401f307654180401b4087531804013d08653180401ed07653180400bc0cba2180401ac087521804013508652180401f30a432180401f109432180401ef08432180401ed07432180401eb06432180401e9054321804017c0e8750804017a0c875080400a60cba408040176087540804017408753080401af076530804017008752080401b90a432080401b708432080401b506432080401b3054320804016608751080401a107651080401ad0432108040000004f0403fb710101000fedb404006900fcba404006700ecba40400650a800dcba20400630a600dcba00400a400dba950400a200dba93040000006f0403b6e101001f4036ea141001ec036ea0c101600cba8604050032ea10101200cba8204007300dba7504007100dba7304030032e9d0100a00cba7204006b00dba6504006900dba6304010032e9981) (cond (Nat.blt j 3) 0x100eb41d76e58c24100ab76618c24100ca8bee61d8c24100ac36e94c24100bde61d0c241001aff6e48241008977298824100bc661cc824100df7a58c824100def658c82410018ca8b6ea4424100be0ba661d84241009fb6e8c4241009e365cc424100dc7a58c424100dbf658c4241009be618c424100af661c84241009b660c84241009b25cc8424100d9658c84241008a43fb2ea01007b03fb6e201008943f2ea2010088c3b2ea2010041bf00dca970400c6fc0087800000003f047f032ea6201006fc3fb6de01007e03f2e9e01007d83b2e9e01006e43fb6da01006983fb71601006d43fb6d601007b83f2e9601007b03b2e9601005f83b721601006b43b6e16010079832ea16010079032e9d60100ad03fa1d60100ac83b61d60100ac03f21d60100ab83b21d60100ab03ae1d60100aa832e1d60100aa03ea1d60100a983aa1d60100a9032a1d601006c032e99601008ac3fa19601008a43b6196010089c32e196010089432a1960100ad4329d9601006903f2e9201006883b2e9201004d03b721201005f832ea1201005f032e9d201005e832e99201005e032e95201009a03e1d5201009983a1d520100990321d5201009882e1d5201009802a1d5201005b032e9ce01008f0321d4e01008e82a1d4e01009d429d94e01005903f2e8a010058832ea0a010058032e9ca01004f832e94a01 0x1010fb6e1d8a41010f10b7661d8a4100f8b6e9d4a4100f836e994a41005f76e594a4100ef36e9d0a410108f661d0a41010c108661d90a4100cc772950a4100ed36e950a4100caf72e4ca41005c4ec36ea4ca4100ebb6e9cca4100fd7661cca4100eab6e98ca41011fff658ca41011f7b658ca41011ec5877258ca41011e45876e58ca4100de76618ca4100fd8f9e61d8ca41004f3fb6a4641004ecdebf6ea464100de36e9d864100fbb721d864100dd36e9d464100dcb6e99464100fa0ee661d9064100b9f72e4c641004b4db36ea4c64100dab6e9cc64100ec7661cc64100d9b6e98c641010eff658c641010e7b658c641010dc3ff6e58c64100cdf6618c64100ed0e9661d8c64100ceb6e94c641003df6e50c64100dfe61d0c641003d4cd36ea4864100ccb6e988641003bf6e58864100e98dde61d8864100cb36e94864100cab6e9086410039f6e50864100dbe61d0864100bf66190864100c8b6e8c8641002ff6e4c864100beb65cc864100d9661cc864100fc7e58c864100fbfa58c864100fb7658c864100bb6618c8641002cbfb6a4241002c4bc3f6ea424100d98cdf661d8241002b4bb36ea5424100bab6e9d424100ba36e994241008ff72e5024100cf0cb661d90241008ef72e4c24100284b836ea4c24100afb6e98c24100ecff658c24100ec7b658c24100ebc1d77258c241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015b54fa1da4c6c1014f21ca4c6c1013aa18a4c6c1017998ca4c6c1014da1d2486c1017898ca486c1016d50dd94681016cd09d94681016f18c6542c1016e98c6502c1014e54aa1da4c2c1016d98c6482c1016d18ca442c1012eff6e9da41014c50cb72e1da41014bd0cb72a1da41014b52d76ea1da41014ad3f3b661da41014a53e89bb7261da410149d3e09bb6e61da41012b76e9d92410148f721d9241014876e1d9241013fd3c3661d92410108372a152410128f6ea15241012876e9d5241011ff6e995241008f36e595241008effb6a4e41008e91e7f6ea4e4101383f661ce41011d7f6e98e41015abfb658e41015a0fab72e58e4100243a015948bd1bb6ea58e4100f9772e18e41011ab6ea18e4100f8772dd8e410119b6e9d8e4101187f65d8e41010ffb65d8e41010f47ff6e5d8e41012dbb61d8e41012d3721d8e41012cb6e1d8e41012c1287e61d8e41012b91ffa61d8e41012b11f7661d8e4100eaf72e54e41010c36ea14e4100ea7729d4e41010b36e9d4e41010ab6e994e410079f6e594e4100dff72e50e41007950936ea50e410108b6e9d0e41011a7a61d0e410119f661d0e4100dd772d90e4100feb6e990e41006d772590e41006d76e590e4100fb766190e41011a90ee61d90e4100daf72950e4100fbb6e950e41006b4fb3f6ea4a4100fab6e9d8a4101183721d8a41 0x101c8b65b98ec101c8365b94ec101bfae5b94ec101896e9f64ec10188ee9b64ec1019e61db64ec1017fee9764ec1015e329364ec1017eee9364ec1017e6e9358ec100ee17deea754ec1017d6e9f54ec1017cee9b54ec101ba0ec2e5b54ec1017bee9354ec1017b6e9b50ec1017aee9750ec1017a6eb618e81018fe1db2cec10168a132e8e81018ee1dae8ec1018e61dae4ec1018de1daa4ec1018d589a1da50ec1016eee9764ac1016e6e8f64ac1016dee8f54ac101ab258f54ac1017f261f50ac100dc96c6ea74cac1016bee9f4cac100db2e5f4cac1017d261f4cac1016a6e9b4cac100d9ae5b4cac1017f61db4cac1013fb2974cac101686e974cac1015fee934cac1015f6eb658a81015eeeb64ca81015e6eb60ca81014d2132e8a81017b61da8cac10049a16a58a8100491d6a58a810048a12a58a8100481d2a58a81003f952a58a810198dd690ca81016c21d258ac1016f56ba1da50ac1016ed6b21da4cac1016aa1d24cac1014e21924cac1018dd69a1e50ca81018d5d650ca81018cd9650ca81018c551d0ca81014d6e9b646c1016ae1db646c1014c6e8f646c1014bee8b646c1014b6e8f546c10188a58f546c1014a6e8f506c1017fa58f506c101496e974c6c10148ee934c6c101486e8b4c6c1013fee8f486c1017d258f486c1013eeeb4c8681015c61da8c6c1017b98ca546c1) (cond (Nat.blt j 7) 0x59c58af65908641a5b864a0415084201d96210907b4c84241d932109042a188601cb9ed3b061ae4ca81013dbaebf66c1013d2ebfb668100a8fb3ee628100a872bae628101cb76ebe5ac101e8fa1fe5ac101e8761fe5ac101dfe1ffb5a8101c8ae5fb5ac101def21fb5ac101de5daa61fb5ac101ddf61fa5ac1019ff23b6da81019f71fb6da8101dc61fb65a81019c32e365ac1019bb2df65ac101bcee9f65ac101da721f65ac101d9ee1f65ac101aa9d961f2e9a8101d8e1f2e5a81009f1d861f2a5a8101ddb2fa1d6810198329b656c101b8ee9b656c101b86eb65d68101db98e32f61d68101db1af6eb61d68101aeeeb65968101e95ae6eb5d968101d9aa2e1d68101cb61dbb52c1018bb29b652c101ac6e9b652c101c9e1db652c101ab6e97652c101aaee9f592c1011a2e5f592c101bc261f592c101883297592c101a8ee97592c101a86eb61d281019feeb659281019f6eb619281019eeeb655281019e6eb595281018d21f2e9281018ca172e9281018c1d72e928101ba61dae52c101b9e1daa52c1008821ea59281007fa16a59281007f1d6a5928101cfb65bf8ec1019976ebf4ec101092ea7f4ec101aaa61ff4ec101cdb25bf4ec101cd2e5bf4ec1018ef6ebe4ec101cc365bd4ec100fe2ea7b4ec1018c6e5fb4ec101cab65bb4ec101ca325bb4ec101c9ae5bb4ec101a961dbb4ec1 (cond (Nat.blt j 8) 0x10a964280576802950901421630b0429007e633c0a75a3336660009753104ee17c58e4de588dce55f96b41f01f43fb65e0107a060dced4d89ac0fd41e402e594010fe9658043f2d96013ea383941f03fa6120100a864405a876610c6411f2dfb5ac10fcb75805d6e59281db7543906593b4ec10600292dd8e810b7631804290c420156200ca8e955c4c918a01d4da15f96a01c10a5b964a069ee592816783b94418c64e14b9602a1cca01542950860146d427631a0509cc428153b015a8bf58853919f550dd82c137d3ed6a06fe2b60763218040358c9c152bed6210904e2c010c4001417320a054c10802a1cc60100c8cdd8f99588bd57e57fd5e4025d90012c01d50c413ba3aa0a87418053d974109050d974209042950420100964250429508201547621a0551d8ca810654aa6ed00be199b6590c641d96430904da54d4ba189018636ae05431080549149d8c6810dd964d32b05e060014c4b91e882a1486013b456700764200616d90a813c2a1d0a010fcb85804c3762bb6885d0c2810b872180479c00fed98804ba58dcdf03fb64e017bd0fed96805498ae56f5ecd7d4182057553d6bd5222f6594864130d38767ea8fcb6a06a3fb5a8136f00ed63505038294842012e96d90a8100ae02a190a014fe2b15b57ab5ed7f80fcb988054d365950e410096525065974cac100965450765950a41 0x428def55e92b10f156397bf2270f1975d64b0765d50e410fca758044c5ce3b5908641db642190729fb5ac1cbfed6a06972d92810feca58040060b85ec32e592010cb97580418676e76af663d9752090765d50a410c852080449448c3f032190a01a8cb96a0723ee9a816694643a985a642a058d00793063c1598485ea400c03fb6501070017c4e91b8018eb6a8061898a05f17f99c9ac97bd67fd2bc16616a17e17806180c801e4590800d9435048dc8f46acf063c1de5cfdc8d6c97a84e4290842010fed858065d508641854d93b042a150a01017a8df5a858859ac600d932505969de1dd9dc9df918d0fc1dbb64842410a76418052c5d52486c1602ac05e53786b4062fcbd19f018725fc1700096321059524cac12e80a7632804c355e13b8243817b1490e23805e13746b05f80a764280696dd92814c05be3716ad062e17d45a401d90d01185d85016f0dbdaac18b65e95f3061b943be2673ea060ac190ef095803659141768ed9430907b650c641254990c6812bd0a762180696dd8a81216430a042d4036d3ae5eb30ee84ed1d92e958818665b436766b06185a8c2e0eac2a590601381907754932b07b64c8241ed9321905058c8281546321a041cc007406125098c428127b64c42410ab752931b0403623a346b4af5375a933c6606780ad3a05b65e00a76308041d81c4d8dadfb6590e41)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10f70f10f20118da81c1b86a26a400321050400c840c1790f42d9a99af4885dd5bd42e1cca0106684032e6101061dc7df2ff662816819664384bd0b863280418f7063f59d9b95be4cf47e429d8c6016394b532e4ad068cbfe98a0418eb22d22b0fed75805cb832d48601b5d962a06d761ca8167254a721a0432d50601b5d874a048fd9321904dfce843918864c2c15ff09e983948c0380062e0076431053b69d2e4ec10b70a74218043c802ff0a5b5d932a048abfa4c824177fd76e93b0539ed75d928100507d66d0fed32804a8c0360c8811e625aeb2ffb62810109018ad0790609561651660eb16406200d9831053b91f81dd440b061e879e9f2e5a810cb972805ccdbef65c8424128188321c86017bf17517400ed835043062e1ae01872bfb628100fda1ea4ca810feba88049c8043a5f25262a12790f9e532109045b5cfa5d74cac147e7a90a96528054858c2c1010d018ba0600cb9658049b57b148085d8c2810f20a9721804598bcc03f04314301303f87664ab46b4bb065385b02dc4c9fc43fae62017eb07621080569d853d4a756d0763108042bc30fd2858190e91770a974280501f2010b0aa54e9c9dba5b84f945cdae4cac21084201542631b04d00d6540042a5952010fed548051b7b54c424177101094490fb1ce84982ac5819cbfed9a051f8d47c0ca9648072bfb6681 0x106e0cb52080429801266f672d062c8d061bc186d56e258917894a9498018c84010a6321805eadd8c19a30639c2ac1d45a52a4a9d4801969065bc193f2a127f73776b0760feba58041e93dd4eee9ba4ec107a0a512e13e3f9d76e92b0428bfa48424116446d0a74108040061a42983f9bb86a419ee5b25a82697a573d065f5d52a4ec10a473026454a763a05dec9e49ec8dfa5950e4101398289ba9bddb881f87e818c197e67a32b13d0ae3f17eb242c02c4183729c0f910599fed2ad29dce5cb402e9d581062f0196000ba8550404e307f060677642c5b8c56f46bf07b1f73280ab7e8182b42b818341cc991f83ddb9c59059846da2ea00fe6350419107353ca1b12c2150860147a2e4726013801f1d674161163582b9b802dd8ca016f06bb0771f33240a77e4ed96539042a02a4182fb75d32b04197513400ed965043c1b8153b917d72300d6425049f81b4fa109d8c28131cb6e1f4cac10a87218051c5d95bf4edcaec2e108601085420804696e35d52810cb7548072dff9ac1cbfed7a07f9884241d75e62b04006b3198c507d6af46a0e36e8464441a9da86b0ad85f860c542180761f8cac1c5d874a0404ab067218fd1982fdabdb98cf12fdbf818a234199190ac92ec1924fe32109048ec8e5bc765b8cac173c4b10a9621804eac32d50a014ceb825d48d3cc3b9912a0002590c81) (cond (Nat.blt j 12) 0x1542630b0431601611620ab5c18b51058c518056656707606489b47213906206a883ad39848c5edde1eb94a0b88187c0ac3ac1e71c7a0a22216a13b32a061dbb65d0e4114a13e13f1600a95418b3cbfd97a0458032dd0a01b74d53b0405620fe741a7d0e62bd0a7523061dc78878c1c418fd4e1591b44d3b658864110590c90187000ed963045d1d916b936003fa59417b20e401906d27013422d43d7fb7eb4f7014f43e580e17a44fe061c8ae06f46f9bc42881b05c5d85db87e05802e1d0a012364f14f506095e84cfd0dc18770852108048bc029d48810609d6e84c41835547630a06dd7592c182a540a0432dd4a010cb820804292e35d4a81ed75439040fd965390765bf96c1061f7f94c4241014b83a89069a42c93bc18632a91ae1af0737418e9009321504585cc5da0cb90e818220742108048804bff99086410b5210804bb6e1f592c100a742405dec70e34a3d87e64b042c005418e10e213a72a761067a98e14f94e99e1fe5de41a26063f43842ad2fcaf54d8197f0669419752b72b576d7a10ac7f37b952e4003b64cc117c43000a762405529d8a810a72108048d01f02b99a84402a5498c428152a761a045f11e403b00a8b5d762a051e7fa4c42411459c190c4201d76e94b07fa50c641014858ac2a55d559458029d0820117301accd80d89529cca810a73208054a98c281 0x12f23b69a812c3218ca016aa863a91b0400607e06e60c76328041aee6b534ca31fb65a8106285d6a4ca8175a632a0596b800fdb9504cc01a227fe0fec75807b3f6e281001974601ae76ae6be068e5bd001d508c106b8418ae06ba819a8217ecd2ce00da8740418717e7065ec0372a1c133a43721d0e4149fedfdffb64c641cbed98a05ea3b3f662816af1323204761e81ea01ac9ad89ac18b323c08bfd595de818b9277275007a0889106acc0190c1c172c00d06af1a8dacdba41aaf06b8001d90dc15f0874a93b057adcfc02ea1d010770a700a742204196e00a732004010c8001061d36e1d0e41061edfb43f1a90bd4da46fc787e5908641069f5bcff64c82413fd874d93b07b63e5ac17e101ec1de46a44c42901930070105a1a8452f46b57e8065b04c14b819ee7bc2f01ba06a9dbac01d909412e300a764404c9018a2060982b018aa2660ff6ab001b4284192d12e1a67767a97ad247b81a2a2f17e5065a44b54acca419eb067c5ee5fb4bb43d86dc018c8441db6310905d90018c40c1069fdabe992d8ec1065f0af5cf0029d91810f2066f0bf8187c0710f3060e81820d74e93b041b42941a818c18a327eb5d742a043ddacc056956a065079064944985f9db9dede06a953a51d44f040678d48c19617bd2e952f0af6fe3af28187f347a88947acdbcdac4f85b41865061ec21d08201)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x4d3a5501b3877a5b70b37f200c7644046062d81a28366229172fb65a8107387cb64a05d72d9281075061c41d800ad076061a0752606d801aae76907706cdc1926201b3c24192406380a3ddd41aac069f17b019f8061d0e8019ef061b01b33723139066d96c9fb590aa46c187da64a07b6be5ac1062bccfc1a770a0064ac1e1e471063dcfe4fd690b646c1061b31fb6928107006f0029c1aa807006189081d8c1c41b31064800194c5c106ce41b3500932110418fc062e0029d4c41181b2a0096423041b2706298029d50410668c19670639c18e5005420204fb0dabb650824173806e3b506bf119c18e1063d461ca001fc1a7e069b96f819ea06198dc81b2e6f506a804ac19a83f872d721060462063818fed921904c3733e93756ee6fa46500a6522041880298c881065f41961062fc18f152a430a054a90c6811019236ec3eb3a7526410a05dd7fb504241577531140077643910b06590c4241254a8c4281525001cdbe55069801b226e9068e8196a062e0183606b9d84ec6ef00a94370419ef06184f9432d8ca01a65d92b0418f91985ccdf1fb69a81b63d91b05ad3fb64424175a910a0406e7061c1cf5acd8c6a42c1643a91b04ac007e906bddaf83d0197125bb8a068dc1a39068d403b6a541330283b64ca01062a41ae42d2fc02a509416e142c3b8061a8ce8ed018eea64d93b041827 0x5bc1be83b29d601066ba9f21928123c00ec86507b23f5ac17003b2d90100fd6450418b900ecb8405bad8b8e80dfff5084241374533375019dd9d848c036a580106c06c8def83b01bac065e4197b06bc41aef06d6b86b600a753304029d50c147906bc4193f062a4e9002a5c881061066a01d9082010c7642804d8cf0f7301b7175a642a05b901a79063acfc432d90a01a65d32b041ae1062f418bbfed320906d93b4ec1131fae9a81c8eba6a042f49e4399b9003a24a0c8feb6a06192a4ec1276003c8036590c1fed643907f6590e416bb3350064313041aef06bd41aed06cf41b3b067bc19b3064ccf8cf94eb5adbb2ff66c10ca6428043fb29e0100fec84043fa14a0116153b4ec1ca6ed3b04c72a631a04d018e439436b93640649888d4a9906811381030038cca88fed3109049964d31b05ca990681002fdabd0c801950c4167c5655630668c19213eb1bfb50c241248550c281729431a0421c842010018fe3ae065f92c12b818fa52a631a04062a0b762b06ae1dcc2841b61064c01ab606d99cb4280187206a9802a5d48116242f5f506884187d1018205712fd2fb064fdca109dd814f419b7063e4f8ffb50c6417a59750ec1707c8006ac81f0186e06a897c819fe061e81b6272906a802a4193406ad04fc19bc76f07d06cf4192a063990060f01b357390076326041b6538192b) (cond (Nat.blt j 16) 0x4321d0a01063f91e42d806f506af4684dd9db5dc401d9088133b070cc1b77064ec196f6fc7680b50740750762b20b4064cc18fc06b9dab45b019e93ee0ea101ccfa3fb4c8641c87d32b045ad6fc8ecfe0fb8017d06ae4193876d3386f90ae76976706f9839c1b7c3a2541b2d47443c739202c41930063e41ae46aa6bc16906798196816adc8643904f90fe4f9ea3b2da81a8ec96a05d83253b4ec13e63f40ecb85804fc9a84fa1a3e987c942a040064c5d98cc5bc81b6d06595cf83801b750ad0fec858041966064ca193b4ec1874ed3b04fc043bb18be617190a81064ace67fa8fec6a04193a0019b90ca7528059e8ba0300ee46a1aacef900feca88069ee50a81ca7e96b04329c8601005a419247393246e507a06d06d80193873106ec82cc1b3006cb819ae06cf8ec4321486012ee064841aad675064d5b062f84bc3fb19601c7eb96a07193b4ec1b94ed3b043f190a0124032d90c100fcb64045064d81928db86439044ecef4f2bc44ee8ec36508424127487b942a04023335cac2e190a0101cac2dd90a01062c0ced99c1a7f75b642a05f33bcb6ed3b0446b000b863304ed0032e190172422c0018ab064882a18c6010b86318072a3b5ac1cb8ed6b04ab418f8a5c642a044ae1ed90a813a91ec37f01a881e018e96fe2e96aa065ccdd818f106c9418fd6f606300ca964043f7b2bf66c1 (cond (Nat.blt j 17) 0x4f900065b0196d06ca07b11c018a81360ea561066e4973b1a60eda758046d86dc19a61e206cc0036e59c136223f590864112800fd965042069adeb078c6d419af066ac6dc6e0193e01be8fce9f2d928106fe1cdc2bc3b2e620100790197f066f42e907604774fb3f032b642d31b055d848807361e2071d5ec81c2b37d0a93b70630f23a24287ae0f40f3060064e0f8cb06ee4197d073066c41b31060b1cf81c367aa284b01990a8ca41904857d49e918e50b4c6c13e33220a577d066d819a80a41cce8d0787a10076210050c258b4c6c11f985b962a04d901975065dee1f4c6c107e6ea0ca8718050e42ac006688cdc1bd7e8032ea0016e543406bfc9dc6d50a80068f909dde5b90506d33201cb06e163ad0e80e9964d53b04ff0ff5e9c2e9837206e902d5b881a3c58021d090106a4af4ab32f77e0ca7428043a82e81ab6069e87063fc18313fc3c1a2400654210482f2fed5319076594c641ca6ed5b05d2994e81006bdc8c2b41a3476f067b81c621110ed28b223068a0bb40194c4c142d425310a0419fe01db019eb070fc03b54d410e5ca9ed5b043943cdd2a54e810f0067aa54c842410ed067fdd5298ec10a7067d818b91001a60a4068add9819e5070e480e50e400d53230439419fc0e60e20a50ec0679818b7779421530b0448c19f301bdcde02d5dbcfa4d8c2cddcc40c1b700a16b0 0x418be06e85da6a2e59681068a11a0fae172dd2810e64f9151a91ee9721d2813b5caed98a0449c18bc0a86328040db873190418af067f089000628a9ee5968106cfb6594424101e948c5e901841ab67f106e804c01c369908641068d52d0019084c177e070f4197971a32743e3770ae47d23b07b22773c73a069f019e85a685a742a041abd301d83884fffb588641fed6309052972bb65e8143f42216a974d53b042989925d34c6c106a891c421d04201fed6539042a5d4a0197d654a04de55058c2c106af40777065b50c831d8c60142afecb769048c88cc91354f8064b4fe08ed1a4980036dd541424069bc8b4db55a5ee81ae1db5310904900fd65507b2ff56c1ec7fd6b05d32d4e810ec742804076d0658c18ff48fc11233461238236069a0898d988f765bf56c106ae7f54c424101e91dc87941bae066f402ea190177d06ce801f406cc0193e763070801970065a81b3b7211e04624237a277a066dc791dc850ed974805d0a4c6c1007c4197206cb504757601ab06ff41bf2062b43bd5986ec19ac1c7a06f01a3a06cd86f4406485dfdde5ddc9b4fa019b8066d061e00669019675301e13e776ffd93109051a83b65d6013e0007b8196f06ca9cf46a03b044725631b91ba066a47941b33068dc18aa06fbc6e04e0cd50d8352923ac87d64b0419b4066c06f019a00658d4b06f4f8c18f3467))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1063e81cbf08731080402a055bd4196c06ebd49ffb48424174a621a0729bb4ac101fc09f01bb8074ac18f2063e819227eb17b0728c5f52fd952a4ec1068d81cf10659c1a6a06ea94892f41879061cc1c330a700da864041bbf266061d81874069841a3d26926a067c0027906ed419f57a606aa81ca006f809941bbe068b15f819ef7e807294f8018bd0609c18217ff071881a3c0ecb758049a1fc9fd82a84061a06ad0d0010c4081092952d9181190de003e10b54654b7019e90ccbb96a3f650c641009cdf8821bd1713ba071a81a2e069881f807e6272070bdf845c41c6f06bdc1afb0097431042c0182f062069d84063dc1f11801a7427d00a97400402a1d08107e6720639407e226e16d071ac1af70ad7c1a734f206bcc1d21064e8ed418f0063b1c9418ea3ec0ca632804684606f881aa0069c01a281a374a632a057949e01abb0e054a632a041a72063cc7a01ae20065323042ec18ba0ba06ddffb54424101ef09a0ebc18e6071941af10a74ec063a8f985f01cfb064d0bf81c76291a459d9069b418e44216818fc007632004019085c13397b506ed42bb6dd08641760483d86005421104015084c127d0065412061698ca814e3067e86009801cb43f93a7062f818e23be174071bbfb58c6410a706eb8bd5181ebb6dd486414b42ff4a10c1bab067dc3c96d4edcbf4329cca0146d062d40 0x53501aef072a11073b41ce906e841b3706bd41b7106db43d42950cd7856f449c18b00b8065f90d41c3d06c9c1aeb06a8cd074d4c387f8422f421650b0459019e1d965309044dc0060e4b950c803659541407fdacc5061f03299520172a651a047f25974c6c122000b801bbf06e87fb54c241d953109044d44d80060c48181ce206d982b41a7806b901b7607a065cc029d48c1074a41afb201b2b4274290fb06ba56c419e23200e54b306df488c3987ddaac05b41b01ef0eca648056c419e66ab061d12c41b7b2210bc0e41f5a6cb53a042f4006d943072fc6e401950cc1069c829c009e064001bf1064ec1937064cc19ff141d680631ff066841a68068f81a31068ac1cb246e0076322041bfb7e106cf418fe4e12a006b954883cd509d86c15374be4f44e3064b7721cc6412a2069d402b1072fc1cc19fb064bc193307580182007588a4f8072e14c0fc81925185a54b93b0418a2081a6342c1e4001e05f8193354a863a040067dc1d3e5d3d064bb4ec480074ec1922067d81d3d4f314ce01a675801084181064c41aa2069e01c637b80628c1a64854a93b04da4215042014ec4eb073fc197553006ee002a8074e4210c4201441cb506976c064941929072a01ab806ad021d0860107f070f1ecdec55ed5955f41a22064886e84e83fb212013fe84ca63a04329d520184ca73a04306a941838) (cond (Nat.blt j 21) 0x1060e01af8001d36068c003f64d410658d1ad4f10f873e500183b3fd2f723c061cc0060e90341d90860106ebc1bfd067f81ae9072074c81c3e06ae41aa2069f05888887f01833061dc182f2818a20076312054f46063e41933530a5b874a041bf75aa5ad56dfd3210905e91e9a593f4ec1428ec8f96b047e0006cb41b151d8c68106b88852d53e2e9562064e41a3d2ef0649c19350c87418054d402fd06b807e41826073982981a42941a7306ac01b2a18186c074a4fd52c41961062ac18772ed4b912e061ed4ac4bd399d524c6c12f953b4e80040749c196d0649418eb060c0019084010642108041bea4bd5a277800182b070d01901d24076ac18d1181aab06a841a74069b84d18b43a01c3f060941ba12e406d841833060b4182f075b0fc01abb6fd2e8d9431090418b33f8fd9421907f650c2414b8774a5b942a052e15b92e800c1b20081834141cea06b880061941b27074e41aff781b3106c941aad1f426f072fc8f59ac7c08d15d85c45cc00619418640769019bd757984074c10f82a10f01b6806d803071981b3006c901aac00ca870047c89b48ed9a48c95d01b7912f00bbda6c183e0bf0fa06de0f9c18240018622ee1c7b4036594c100da657076950864106cf8183056dfed6549057855b96a44a403b2e14106dc81ab0073998e879c19a3062941aa47666ee7fe47000183c 0x14b84f24ab13f7ad00dd41ce2072e81f81ec1c01ba2063901c6c069b41d6c06d901bc6801841da1074e83841dc190189b5a3696a17f9fe01ae557d46d06ff8193d06ce01d3c57600cb756051063b002a191810a842180494ee4eb62513b4e806a801ca84b44a72297a9a7b932a069ee0ca8106e00d3213072e3f4ec1eb9fd3b043bc1b34cafeb8a06e1fb4ac100da8032e9401a5c864a057b721bb4ec12371e9a5cb84a06e134cac1001875364072c41ca906dc418b3070ec1a3c074ec1b33785bd0075c01d290b00664d106d295c895775ed43c06a06fb41b2500fc984048c08c48c88cd2fc9e41b2a00fcb84044ab6e1d06410074210051d4ff21ee4ca8175b8b2e7f4ec1a5c964a051bc192900cf02a018ab075a81a280c1974070bc4064b81af54b8061a41b2912522b065f88a4033b06da018aa070c81a33074c81b2a545987201d200a774a5c9075a41de357e069e7fb58ca41065ca15298ec106bc81c7e061981b26081b20328229065ec89c006d95f8c1cecdb8732904ccb6e18ca416488d5b48955d52c8196201e071916ec1a2157800cd018670628ce0a0070ac1a2c074ac1b2313f40321cc601301afa06bd97910ac183a2fb073e01b7857b1ec06d8150c85418041d6024998c8832e61601985d32b0766150e4107088d6b46b000fd63505182e9ff5ac1223ecfba8a07b2be62c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x136c06dac3b6a1601062f8df419372344f346e001b6906cb1c9d8ec197c6a7001b310648cebc66a4076d818f200a96560402a54d8100a65320402ea4cc10b40f7075e1c9018ec2ed06cd01c340a6065dd7d1a888b58d80063f41b2a0b30f6076d81d71075bc1c6106fbc1bbf06edc1b6d078d81df10065311043214c6012c1cfd06f9c1bbb06d8c0329d5812a9324075d81d742f27202e900ca855041938070bc2841cef2b85ef06db4db0210db4db81ec192e07262f0a436a7250018f82f0071e1d64c8681430066d80063d8e8c1bb0181b3e6fc0ac06ee01dea0ef075c0bb81bb632006f88a94b941f97b01be87f422511e9b1dbb4ec1066d0182156b0c762180589d8a00063d018f33a006eb4306cedbe42a41bb50779c3b01d6d2eb06eccbf41bbf2a22e207b5e9222070a4196c06f95fc49fc1dae101dac0076314045f81ac8e98998a0407d1e036306fd12d064b74c0063c8df81bab06f8c1c750758c1d650a70ea27d076b003698dc1063b01da9069d41d7406db028c1c260780771a807f47517c5e506c23606906a3640635ab0625b0626da32109041bf1181b69062a41b356f385a932a04aad790196700ba93107fb590a41077234ba7ed6b04c4b200ddc18e6071b81a6f075b81b660711a2074f01ba40e30790660630640a075695c5aa07d070801da50caa3b5bf4ec116b6b3074 0x1068ec1b3f0e8068e4cd5b803298c6012b417c57917f215b440708c1bbb1cc779753a62b047e01cb806cdd505882c10019b30688c1a3117b0ca74180551cc8681632173001bfd06ed467731f3072cc5005959e36594ca410076540041cb2415320a045d07bc19f674a631a041bf80019683f4160478073841adba41e66073d41cb900532100401948441537621a049902a594601078ce12994e8112c53662200ba655044c41a2e7fb84a953a05b93fb54824100ba951072e7b56c100193d06da4fa418f6074d01bb006d9418f4401804d48801df700db63704b9c1b01df406ad09a92ed9c76cc8424106c0e5660070f02fc2e81b2b062c001d8c401141cab0daf59c4be8b06d27a070f4c53f101be90ca731805ec80064e01af07b5523d532109054841c3c065f40063bc1b3e063b5aec1d74149dbb2ff4ec11e67bc75cb32a0588c3b1d5201014df2a7b4ec17e03a162013b0199cbc018def49c1d2a4ca815fe53406ef84e4197100ee916af0e3077a01ce952406a988f18cd9e460769418e7063941bbb06cd8182d84a632a0402e98d41069e018254fe069abf65886410699dab8bac9ac4ccbc613298a8100ed41b36073c4c06490dbc1b6e1418e23a106f98193b0a100ed01b35073c02f42e82bcb0648cdb97f421033a00a0064e8007691ca81d6b467064bd7d803b206ccc1cee241921) (cond (Nat.blt j 25) 0x106fe81a6f3673aa198a07073e01a80078e419b243e0b538db81d2f36f6fd068a9cd46a93894ac1d29067f0dc01a2e074c5ccc19ad0086542041e606bc06e245d4dc4ba4032e1481854b93b041a6b6e65f2649321a04d899b41d904201516320a0498d064c8281075881bf275a941a040075c41d24074a02b04f86841be806ef81bb1068a419f5075f0196253b421dc874290419ba06a819c04d801d90401672d96410904006ec81d6d4310a817d06680fac1e3f301bea0a1064f8ff41c62066dc4cc4b45669dc8732904306bf01a70069b81a6a06db83dc1d237272a1f2592816ee2bb66b36366606f899b81a23001bae06ebc1d6a42e06584906f9c193b17a0a5065f4fa01f8fe819b412a666070fc4c02a150601074136264078ec1981e396606702af06712b63bc87ed3b044904081bbf268637065f4006b33f87cb32a05c8539c1b3656c00193a0fec98804ad1ee61725928100197a07d12f077dc1df177d076f8193377b4ba0709c1ba21a1793079e826fd069981a2a639573066a018295f35a5068e01cbf5ef001979065e10941df0064c81c26077d81dbd12e77c4b977a1a0741cf207c6fa06e852079e41a275c1d7006fb019305ed065d04638230060a01826070a01a376b000a974205d24c868132b1fc5ef001de0422065d85b89d41cbf073bc4ac5f41cb10097643041e1bd81e2f (cond (Nat.blt j 26) 0x5dbc1cf1723068c1d2994a816f85e4546310a049cced49bcae07e4017e447078ac2079d81ce41f00ad006078a90090f82b00067982e81e7f3dbf05f001508481526074dc2072c41c2d3743bd4360e4011c43065f0197e0789c6079f42e0d16f1696fa063c01e7f2f36ea0610e817a177073e85b01a3d0e26b17681216f83a5007621204c90c9d7a4006fbd1bc3981e7d2cbc5ba1cb841a7070d81e7b0b616d1672a60a80a96f87dd906ec19be078e802ea1c01072dc5d09e5ad81cf70646b9068e8be9d9536f985b932a040065fc1da80b3205a81e786f506ce1c0e31751b806ffc1bf506fa01be22a8172076cc1979073d459d0e01e39071f41c37068d9ab018ef067c81ab86f35646af2ad67a5296f187c932a07b27f4ec1a7ec96a04bc03fa9d6010ea721804cd03dc19bd12aeafcb8a04054206f851065c81c760119070798c2ed4074d41a3073b374375068b8dd81a34074cc1d377391b0378194f19dc1ba2069f04079ac598af9b8d81bc06ffea3259681481a232f70076412056ec19c0461066d41d323730b8068b5ce0dd4dc4dc81a31074b81d347361ad073e81c72065b8196c07188bd41b96e81eb51bf0698c1a61073071901a41b41c88e8019504413c043f066c82d8f36f074c0dc1bf8dc41a2b73637337606ff05dc1c26168093cc1a2f734066b81ea406a8c9a818607f41f6 0x41d2c074a82078a01cf2073981c6e1e43b54303fe060b0fd5bf06b804b21bb09599b80407b81e6c4a46e03fc6b41bbe06ef01bb82a76fb7a97716bd0ac07194cf8f9800dd063881ebf69d52a4ac16f3071ac1be00fd012bc1ebd6d81267a4067f81ce0066f01c2b581cb22ba09b884012b81a21541cb1077f41cbf066ec1c2a4da067f55997ad5bf2fb65e81012b06d41eb8614072f419b9072b4a157d93072bc1c28066dc1e62078d01eba00d763704035cc8c1121075bc39de8463be33e081a60074843a07061dc426e6230019fc4a9072e819b41201b207ad554419b6072a8784a932a057c81d6d0e577f0709043bc33c067dddf4f072acacc1e3e07ad8898ce49fbb5bd4ec127c117a57981d205ea97d652a04a800067e41bab060b9793d4c842415e2073f53a00067dc19f607094a072981df2072d019b006ffc1ca4066b8e881eb11273c0368c8c1073dc3e46ac02a5cd810f7061b002e9cc412fc073dc1a3610cd3fb2dce41fecb939054fddd54d81d63102ed7a00067c11f419f1101ca02418682f9073d01a331fb073d83d1dc81eb106e841cae066a81c7e078cc2a5d52011a5067ad7d49c89d96e46c01d6184a752a056e56e9794006ff019ee47a072ac19a706fd868c1e7b1f5074cc1d750f176f1818b307a980364c8c107a9c0358c8c11e40be22d063b43b8186306df018b32f4)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x10758c19a506af018710769c196f07dc81df54c1db507b8c1a2b079a41ce57f1079801cbd064ec1eed7a40ad3b7141be01a4070801a65751930b057fc3214420185a621a045ec19344ad073a908800684fa7ed078f01cb9072c418fb0ae4bc63c0a2498bc18b9073fd2dd2b01beaedaf93b05087da32a040069a81941841cb2064a01a01ee4068901e62072f9fa81cae073b118857ee07af01dee076b81d3c072e9d6a482812c5c8197d4be06ad01be806cf81a3f070b01a63061a5d4aa42c14b900b9325041cf9075f59d88351a5de8b301d69061ec0061071d41cae064901901ee0068801e3e072e9f981caa073a0186c073d91c81c7c076fecb91907fb2e4241fecb9490459818f100ba9130402ea40c1075ac183f57a721075de192e4ec1201eb2077901d32072c1d698c2814b0752a91b052cce901a38073c04460771321a90b07e4c84241074f81870019adcd5eb7f6d90e410144e6075bc0190c0c1075d01ca007ac81c6e07491ee9ed81e3c06ab41c7a060c819282053ea87a642a041de5076a41d274297ad42bfed943905caa4c6817f74b00748c18a1563018e52f6172d9281ecbf96b04007384029d08c17b2078d01c66071e01e3006c1b875a421a048dc1da1b64d32b0432dd460142c75b632a07fb2d8e41005070dc036e58c1003078e40081e3a001a261ff1bc12a7c50c1f3d 0x1076841cff641fb0066d548118d3ac391a062bc1de546a1877e207413f6d8c2415235224ed070ac18dc86a42c107106366f0029c1c694fb07c981a6607a901d20060b01f2807ca818207fe5204f8521863a90b041c2a002941f24069901ea2073f8182a4f04e5001c66006310405df553ee071d52a9e89ae147fa002894d01d6707ef81dab4b1073bd3e41df9075e41d770e306095ff41ce92818a1063dc18fb075d4029d0c4147c076e11f4006a942814c81d65073b419630a307ef01da94af076ac1eff068fc1e7d073e41825079d018ab47d074d52c41d7143407ce5c3818270608c1a7500edc80041ce6468073b9fe850e05e5077d8187e00a7521053d41973065c41bac063bc1d41de5472181e3b22b51a420a0590a4c2c1001aa047807be82076d81f2a46f477014b01f7506bd01a81861075b52c0706ea018ebfed9309053e403b64d41310bc02990881078a81dee075d95f51991a19064c2c10679d4a904281013ad69c1e27001a78073064d81d81ef2068c81e70073b1fe0187e47007bb01dfc076f01d6a4ec6868419ac06b8c1878076b881819285b175a931a053a13982b00364c8417ea4e6063892c6d9364ec1079fc1d276694280093103051d81c61001a7352007bb51ac19a706af81873076a41f7406dd81a67642931b0508d0912c41ae7426073b8006c069c53f81eeb469) (cond (Nat.blt j 30) 0x479546990281649320a051e80571073cc1f3e069f8fcdfe87894d479c006b8c2f837a4101f3d069f41ebb074dc186307cfc1f614bb07cdc1e27076d41d331ec067dc1b2e0638c1df920207b9c1837060d41d75537538071881bb806d981ab90e147e6f34e57f626e0a7063b41de5001ae256f0bd00d632205e8803658881141f3a069e01d3000eca84041e630a10788c7a0fb92981ee70cb6308052d81db0067c81b29062f81df407cc01f32069e01eb6074c8183e07488653253306ecc1b6106ad01ab8db6f93b042902ed4b81d6f0a24707f04bf001abc07cd92d01dae067c01b27062f01e201e5069d81eb4074c018e20c76308051b01967065ac1c28071a81bbe066d5d528cac10691e77ed669002d1598fa14a4795d7a9527630a0419240646e7075a9ec94893dc1c3506eac03b68d414b921fa81ec00b1563201cfe07cc01a7007ab81d2a060d81cfa07cc81f340063206041ff907fdc1c720096201041c635237747a45ed077c0e071940298c0c107af41d65060d53c01f2707c941df7076941d237419b9213bc6062cd4a01de952746e5235bfb6482414ed4fc293c5f941c2ffeda309041d40368c881002a94f01cf707ca41a6907a9c1d23060bc1e7e073ec1cf307cac1f2d075ec196d0ad2c1ff3071b01c3e4fe76f5e8077ac9071801eb9075841d2b060c53b01f2307c841df3 0x13c186f3160789419a1063e41e33061c72ba1d281241e640eda54805700dca570715364ec108c880763854d63b05a8018ad0ec5428041d27ecfd85a04007bac3f5106bc01fa6075f8187e07d9ceec1ef4062881d76061e81da62018a0060d0ddc1d6272becbf98b0405ad073bc1a3c32a610a043b61d201078816a819a4001ee60f85aa00d754504b06ba81fa0075e0187807d84ed41eee061f01d70061d01da000dca85041879075ac1d6d00feb850403fb214100fed85041cfb075e01d6407ccc1a34ed7f96b04bc90a9d8681cbed75a041def670baed74a0552e18e81626078b418bf003b41db2076881d3a20507fdc1bb162b07aa01e72078b81aa40063215041cf2072f81824742a91b0539c1e223fc0e87428041a8186d061941d31767063a41963001aee0e557b0e9073f41dae074d840a0941df24f8077d01f6806aa01ee607588186e07af418f4075f93e81dba47d074901fa206064c061c0186c061c81abe06b0c282e06f3fd061901826079c01dbe074e07c4197c0b04b253f07632080419394ae577001d34084a03078f8006bad38c282076162406ea800e506ba95dc1d3271520186c07fac0194c981076d51e01f634e10065321041980294c90153906fc12d81dfd06cf0193306a841ebf074ec1867074ac18ed07d8c1d774f37fa628101e671f006da0bac4e81e7f078a41ba6)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x107ff41c3a4914019bd066ec1eef077cd794907c941ee9754d93b05a881dfc0608c02950081063f418f9063ec18f5f96542905d52482c106f062ae594842410b3ecbfd8b0419f718329486011c013a13c5ee07006cbc1fe5076f418bd07e98fe81f33063841db524a2019b5077ad6f419b30789c1d62072d8018c84c106b90187307db41ca157063f754d92b05f077cc3fb29201063d019ae063c81a2594c8641caed75a043294ca0100286107ac1dcc1d3b001f225e6132134070a8283e068062d41f7e076f5f062dc1da906c9c1fbd076d4fc81f2b062e41dad07ebc35b50778c1d3c36f5b6062cdb9dfb41eaf001f211335e5131070a4283d067062d01f7d076f1e062d81da806c981fbc076d0fc41f2a062e01dac0c45e2fed9329056d16cc1d3a004c44c019418b20a1f41eec670077a8182406391dc401305e20a1a01ca0064062c41c266ba52c0a1d41cb0072a8206b9c8576001efd12d12f12e07d8418c18b007de41db86818b2076901b2207ee01db03ed07c9818b4076a01fb2076e81fe80ed96580403b661015aec8ed96a04ed259508641075f01d333ddb41876079a9db153218e8134c004a56ec1ef7741afc07ec81daa07cd0286e0728d4c81f3b062a81f73076c94062b01bff6b352543a072a42861071e4f9c1f20062b81da2062981fac632d91b05d0b646c10699990b646c1 0x418f8101c3362b72f3418b206aa01aac06aa9fb430ff06ca9cac869d8281069b41eeb005d45d02a418f649f801bb107880282e0683fd7bf079060d401740ca0a8063d4cb801908481062b9fa41aa4001f601726241700a6063ccf7bd068a41fbc077ec1f418f50779c1b6507fec1df343007da418f7077ac60778c215efc1bf4064dc41624e65f306a841d7a7e85f47ea330005c588c70a5063c83b659201065957c01e6f06bbc280007cf45bc1b3462116d0a306d881ff8077c018f007ee50b41f66063d01de86f631ee81a2606ef41df807a063c81de4079b01bf1064d04fd7c01db4075dd7c4cb0eb8cb9f90187b001f3c16e62016c0a09c28818ef2dee41ca676b101b6107fdc1def07ee10b01f65063cc1de7063ac1df7079063c41de3072f84897b97bc1db3075d818a55f0061850c5fbc016d16b5ff0c28418ee29ee01a2407edcfa41b6007fd81dee061144f5fa97b41930069f81aec07a99f8c1f41bef06bc01e6c7ba0086425041963005ad7f41fc18ec21ed81a220728c1d2d0a0d41fb53e706cf81ff4077b019be066e819bc7a8076f019223b10a6320805a84192bfed8639041e22074d41ea267a06faded83062841cb942a631a04193f0799c05f9075a48698c28107aec1a3f069844c3b63e4ec10058859058d7d81e01b3707fb41de5063941fae42207cec18e9076f41e61) (cond (Nat.blt j 34) 0x107206906bd8e0be1771de8c600ba955041ea700a95420552988681549321a041ab637b001899f07a8191a601af1242e41833173ed9fd3b07b67d4ec10668421f737807bcc1abb070c85ac8901f3f0aa0079d00a1d01b01a99e540668018ac0863218049d828bd0086536054e1d068146f653932b04a8ca801f3a57d3ba06ad80547891699d1f41c068cd0a41de807d841a71181e7b068dc197b5f10a2c41f71087321804029cc8c1069f41a7b1341d94e482c13f34e200d5213041c7207cdc040181566f06107cf01a6c54a321a055298c681069d84bc03b6494106dbcfb9528c428106cb80181bbd267006504dc01c1bbb00a9712040241e21008079a001c1e7700607a880141ef500606ffc01c1e3f008077e00206b0192d009141c250080a2940206a419240081a8064ac01c192e00706d940181fed00907aec0241ebe009078fc0201e600070798c0181ea000507ba40101f2a0030a0bc0082832001f6817a62c1780a0cc2b81b6d063ec282307f901dfb4380788c1f710a5063fc18fd077cc1def5df941cb240207bfc1efd6b07f906ff1fc1f801aab0695fb076fc1da2070817f0186b6297f8001f6717962b1773c2b418fa07f8c1e220a4063f01dee06db02822077e90dc1f70063f81df2203062c4206872c5fa5fb0768401781770ac063e41aa97f367c064ac1e31018a45dc60ab (cond (Nat.blt j 35) 0x40181f620060c02a4c981005319dc0141de70050a806b8c0101aba0030b606af400c2a42e159400dd20ca8009c1d5900081f610020a6666003501dfa003601e3b002602d958c008c62c001f41ed60b70ac0aa0a20b43db91000972110599861b96b11ba6c2972542931b053c4885bb81aad53e07cec2923071e94d7fb654e41420535068a19464c2c15ff07cb50a94428106df00076281f01ec93c1e829900a90a40b16be07f069f41aa506a857e41f2b63b07cd43d54bc1d2e066f41feb06ee41bb700ed95507fb6542416e847406ee50a8c428143506dc01ab80020a49400c1ec02a148c10031c1d6d002224066f40081ebc001e0607c0a40a60751402995001542a91b05ff41df2074b91a01bb707edd106abc1d720030a246e0020a58c00a242a3c201ab82801b81d01bdfe01af9219f0694407ad402a550012d524c428106db57ac006c07a0716ab07307e0671f942606c80b07ee9fd4292b06aa01d6b06be1fc4025884c162d100364c9c10e62ef069d14941f22071848cd9dc19b006ac194a4c6c106488007607a06806f6a706d0721f50634221dfc41fb60a49c1aa40759c1af47ed074dcbc81a6643c06dcbfb6546410668d3dc307ab41a69066b5d294ca810bc001941dc1d9a901a8ffc407ecdfb8292406a841d6406bbd5288428154a320a041b3506e9d8d8075a8419c1e23 0x400c51802a508010074c1a5086542c1))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v873]
      cases h 3 6 9 <;> decide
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
