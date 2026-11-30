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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,false)],[(1400,true)],[(873,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003d0032a6101001c0036e9d41001b8036e9cc1002bc032e9d01002b4032e9c810018c03a61d410018403661d4101f00d98730407403261c4100180036e994101e00dba63040480366184101000a98610404402a5d84101000c8763040380321d84100c00b87610402802a1d8c100800a8761040081fc01460098765040081f80000000f04000007c1009876304010036e954100000027c100dba5304006200cba5404006000cba5204007d00a98520400a000d875204007e00c875404007c00c875204007a00b875404007800a875404007600a875204007400a87500402c0321950100900a86540400ad00d76500400ab00c76540400a900a76500400a70680087650040000005f04032e908101e00a984204006100875460407c021d510101d008754204007a007654204007b00d963204007900a96300400770098633040075009763304044021d4d8100f008753404006f009653504006d009653004006b0096435040000003f0402a60881004008752604000000af04021d4901001840258c8810019002d0c901001880290c901001800290c88101e0094320040700210c90101a00843220406001d0c9010160074320040500190c8810120064320040400150c90100e0054322040300150c8010000000bc1007651204000000bf040258c5010040043214040000007f04010c8481 0x1007b432e94a01008bc3e1d4a01008b43a1d4a01008ac321d4a01008a42a1d4a01003ec3b6d0a010078432e90a01007f82a610a010088421d50a01006ec32e8ca01008fc3658ca01008f43258ca01008ec2e58ca01008e42a58ca010058c2e18ca01005842a18ca01005882dd8ca010058029d8ca01007b421d4ca01008a81d94ca01008c032d0ca01008b83a90ca01008b03290ca01008a82a50ca01008a03210ca01008982e10ca01008902a10ca010088831d0ca010088029d0ca01007f821d0ca01007f02590ca01007e82190ca01007e01d90ca01007d82d50ca01007d02950ca01007c82150ca01007c01d50ca010058c32ea06010058432e946010068c2a1d4601004f432e90601005fc21d50601004e432e8c601006f42a58c601005e421d4c601004cc32e88601005d421d48601003901d8c8601006e02d0c8601006d8290c8601006d0250c8601006c8210c8601006c01d0c8601006b8190c8601006b0150c86010058c321d4201003f432e90201004fc21d50201004f421d4820100688290c820100680210c8201005f8150c8201004d421d44201005e810c8420100000013c100fedc4040000006f0403fb6d010039c2900372e881003942880372e80100280036ea541001f8036ea4c1001f0036ea141001e8036ea0c1002ec032ea101002e4032ea081003d8036a6001) (cond (Nat.blt j 3) 0x7b61d824100af3721d824100aeb6e1d824100ae0ae7661d824100af36e994241001976e594241008d772d8c241001876e5c824101fdb962090402b2dba61090406772584241019db961090402a2d9861090402a42a598761090404f6e54424100a9b6e8c424100fdb931090402e50fecba80401f80fedc880401f90fedb880402bf0fcba880402bd0ecba88040107dc0372a5c10031f70021f800bd8adc32ea6201007a83fb71e01007ac3fb6de0100ac43f2e9e0100abc3b2e9e01007943fb6da01007803fb71601007843fb6d60100a9c3f2e960100a943b2e9601006e03b72160100a8432ea1601006d03b71d601009f432e9d60100afc3f21d60100af43b21d60100aec32e1d60100ae43ea1d60100adc3aa1d60100ad432a1d60100acc2ea1d601009b432e996010068c3fb6d201009a43f2e92010099c3b2e9201005e83b721201005ec3b6e12010098432ea1201005d03b71d201008f432e9d201008ec32e99201008e432e95201009d82a615201009e43e1d5201009dc321d5201009d42e1d5201009cc2a1d5201008b43f2e8e01008ac32ea0e01008a432e9ce010089c32e98e0100aac3b658e0100aa432e58e01006cc3b218e01006c432e18e01006bc2ea18e01007ec32e94e01008f4321d4e01008ec2a1d4e01007d43f2e8a01007cc3b2e8a01007c432ea0a01007bc32e9ca01 0x403f6dba753904017fdb975390403f2dba653904036ddcb943904017b3eedba9439040369dcb84390403eadba84390403e8dba7439040171db974390403bfd9874390403e2dba643904033ddcb54390403bedba5439040339dcb96290401673badba96290403b8dba76290403affd976290403aded976290403ab13ddb976290403aaed876290403a8db876290403a63a7d9876290401373aadba95290403a8dba7529040131db975290403a4dba652904012f3a2dba942904037bd98742904037edba642904012937cdba9329040123dc97329040123db97329040371d987329040374dba6329040372dba53290400fbdb953290402ebdcb96190400f936cdba961904036adba7619040361fd9761904033fed9761904033eed8761904033cdc8761904033adb87619040338339d98761904033cdba75190400e5db97519040338dba65190400e1db965190400e1334dba93190400bddb9731904032bd9873190400b9db943190400b932cdba92190400b3dc972190400b3db97219040321d987219040324dba62190400addb962190402f6d9862190402f82f9987621904027bdca52190402fadba52190400a1dc942190400a1db9421904007fdb932190402ed987321904026ddcb960904007b2eedba96090402ecdba76090402e3fd976090402e1ed976090402bf071db976090402be)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10149ae9758ac101492e8f58ac100ab6e5f54ac101482e9f4cac100aa6e5f4cac1013f2eb594a81013eaeb590a81013e2eb64ca81013daeb58ca8100a82a758ca81017813caeb50ca81016fa6350ca81014c6132e8a81016ea5ed0ca81002c612a5ca81016da1690ca81016d1d690ca81012fe1ce58ac1016ad2f61e58ca81016a61658ca810169dd658ca81016961258ca810168dd258ca81016855258ca81016921650ca8101689d650ca81012a951d8ca81012c2e9b646c1012bae9f586c10129e61f586c1012aae97586c1012a2e8f586c10129ae8b586c1011fe1ce586c1015add258c681015a60a58c6810159dca58c681015954a58c6810158d0a58c681013fcca1d4681014f10dd94681014e909d94681014e0c9d94681011a149d8c6810119909d8c6810119e1ce582c1011961c6582c10118918e1da442c1014bdca58c281010f085d8c281007bbfb6a5a41007b5183f6ea5a41010dffb65da41010d4ee772e5da41010cc79d0eb6ea5da41010cbfb61da41010c0ecf72e1da41010b8ecf72a1da41010b10cb6ea1da41010a90aff661da41010a10a7b661da410109909c6d77261da41010910946d76e61da41006d50a36ea59641006cd09b6ea59241010936e9d924100ff36e1d924100fe8fef661d9241006acffb6ea5524100ff36ea15241006976e5d524100694fe36ea54e41 0x100f96e5f596c1016d72f661681018daeb661681018d2eb65d68101ae56bf2f61d68101add8c2eb61d681018baeb65968101bc98b2eb5d968100edd8aaea7592c1018a2ea3592c10189ae9f592c100ebee5f592c1017f661f592c1015f72d7592c1015f7297592c1017f2e97592c100e96e57592c1017e2eb65d281017daeb655281017d2eb5d5281017caeb595281018ce1f2e9281018c6172e92810078e96e61281006c616a5d28100dd57a2ea758ec10179ae9f58ec100dbee5f58ec1016f661f58ec101782e9b58ec1016fae9758ec100d9ee5758ec1014e729358ec1016e2e9358ec100d86e5358ec100d856d2ea754ec100cf6e5f54ec1016c2eb65ce81019dd6baeb658e81019d6d3658e81016896aaeb5d8e81016a2eb654e810169aeb594e810179e172e8e8101796132e8e810178dd32e8e810199e1f258e810199697258e810198e17258e810198693258e81018fd53258e81018f69ee58e81018ee96e58e81018e616e58e81018ddd6e58e81018d692e58e81018ce12e58e81018c552e58e81014fa92dd8e81004ae16a5ce81004a612a5ce810049d52a5ce810189e16a58e8101895d6a58e810188e12a58e8101885d2a58e81017fd52a58e81014b1529d8e81017ed4b61d258ec1017e615258ec1017ddd5258ec1017c951d94e8100add4aaea758ac1014a2e9f58ac1) (cond (Nat.blt j 7) 0x1a5b972a0485d0c2810a521080402f63744a42ee53456c0612e44bc4fa007543104d847b42a1d06010a874280533af36144bed63219040358c941559bd8cfb5884241a4b973a0551d88681739621a04295042010a873180505cc828137e0149c01d8c8012601c295082010a54218049b0a8909cc4281ed631090402b33af42f4712bb6fe1548539c4ac4d480a8732805de1890928b5802b146f2b96fa4a732d00a8546056d0eb10b1bec02a5d5814fd4e357717d17f7756356210fcb84807b58c82412b1125954d63b042e1cca010a9542804c85d82c1542761b04c00adcb856ddcfd194abd3d5bc13dc4dc3f2e620147c4ba63643e00ed765043fb58e0106ecb9ed6b043fb5d6010fe9858055a45be96e592817665f25b4d6321090766150e410a42108042a150a01d7542190402b45aa00d64350661358ec10aa57c00a9fb3ee628100a972bae628101a9765ff9ac1010deea7f5ac101a87a5ff5ac1019fee5ff5ac1019fba1ff5ac1019f321ff5ac1019e99ee61ff5ac1019e21ffb5a81010a6ea7b5ac1019cf25fb5ac1019c6e5fb5ac1019c361fb5ac1019bb21fb5ac1019b2e1fb5ac1019a99ae61fb5ac1019a361fa5ac100fe59b2ea76dac1019aae9f6dac10179f29f65ac10199ae9f65ac1018fae1f65ac101a958f21f2e9a8100fb5982ea7596c1018faea3596c1018f2e9f596c1 (cond (Nat.blt j 8) 0x10ef87cb63a041508420156dd9742190723fb5a810c8742804ef99c29f21928115ed002ea14810fca75804db72bfb628157000e8616a592810feba88043fc06ea0740750b40762bc2b80ad6ac2fc215430a0421c8420100db4cf4ddd9b432e60a012a60cb98580432e6120100a9754042a5d4a010a975380432e5d6010f821b81ac99b2617592c1062069d64ed3b041a42a01a8ab8284bf8214842010a8521807b4c842411a126d3a50a97218041a4032f7b53bd06bed65439042c4e882a5d06010a9742804c1c8990d0fb842b4085421804215082012f6076077001f41a01c151cc86810854108040101e906ae06906b300215048106c1210ba841804f987f00734323007632204aa8a06c06d42a2ee06e06f00c84ff51f45dc2a81d897ed67707807907a08421080400c03fb65013804bb32556b4f3208a4212300bf12e8c915a9d953c8ca048072260a12a40a85418055ac69c752f46d3ef3a1781d0517d7e166d07f073e632109042a5cca01d97e63b0405976a56003264ec3220fa5661a200ed965052ccbf56b5cf81c0bcd5f48f53859fd8a44cc800d6437041a17989d09b8ca920a852080588c7ec8527430a0403214af2f95a906c2ef4e70fed958043fb662013295ff069299e588c4f44b696e5d281075ed6431907b590c2410600543108049ac98d8242a1c86012b42a6360 0x45ba0a94c6813c2e08420100cb754072ffb5681b8d542a072dff9ac1d54e63b07f98c864100fb16a1eb97c9091bf05d2e1f592c16f54e55655e7627168296d56fc036e5c413e843e26023a0f22e2720062d9dc9d82d5358ec13b11610ea182c42cc9532760b045842a54ca010cb542804990032e550103b65d46411e376f06100fc8f88391dd41a819c1a43d02a52f819418647246a263062a0a9754805bacfa45f57f4316a974d63b05cd834e01e023676c0e878ea006e96c1b032e5d20119db03f5aa0cd8cf8fc028421d0820158de40194c8c11296b0425310a0765d4c6410003b58d416e229ab365d4c241421530b0421d08601974d32b065d358ac13330a30f4127729415320a04ac821d04201431749621a040974d53b0765d4ca4100d53230754c842416f300d632705c803acaa90a8ef14e588681749653a0612a54e81ed653190468003a54a54393ebb97ed5b04690fe1cc018636f0678079ed6510904da424b52bb0661007b33a20732f20076210042882afb548424107f00d53250429c89c03ae7ac0b03b86ae060d802190d4107fcbfed9a04184b98032e61015a15f37790fed978042adcb43fae620156974ee765d50e4100975450765d50a41975d64b0432e5ca010cb973805bf5bbdaa428365cc82414c03b6194112dcbfed6a044e18883e1cca010feb85804bab6d8c8241)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5ba402a60c01641818c99f12b9e987f82b1e819c85e018645cba81901b018c32e10a01176b85d64b048321960b045a43b1d524cac13077663806d8ed8b418336774a97a11f90a777bb74d63b0419282662e2063e9b981e8187866c6ac6fc0af17273a37012f82a961a04193b7717a50cb821806e365d281379b8d754a04a742961b045b0c85942c1171ed96509042a594e01653210905ceedd758ec1d75e63b0432dd52011401655ffb8d742a0432dd0a01073cbfed7a041d35d398ec1017e99908d14e01f45832961b04c0cb832806e365ce81014a3b6584241339327610a05f800437633061d9fe57ccb6372ab1ee365d6810cb85380590cb852804ca8cc0cfa169cca815217af732961b0405ed7f3637199b41c047a7087321804ca3b65cca41010b98898a81b57a9fc18d1199cf86d8191ce1127e76406600a9752058b4a84189606db87d63b049f818b66a25818346686b876612e384d2129cca81ed9730907b65cc64113281a730a060a9cc28108731080432e042010cb820806e358c681b8d632a07f98c42411284c4890542731b05b00ffd6edf857ede62543772f1a755ca7b65d0e4126e0cb854806e1758ec10e64f6532761b04214c820169cc150dd86c15ed44e00b9752052915c89a818a266e00ba86605ffd8cda8c3e45802985bcbbcbc418e30843108058e83dd4c5d82c1271 0x12741227f60b629700da970043b84a7b65d4e41d97e65b069d358ec11bd061d12a9ef1ca02b7994c864133bb8d653a045912b12b87b82f365f94ec11e6e5321090400ad6ff0658418a526033512267f6ad061c4183f060e42a4c86013ee3e23ba54025cc9c162d5614f306d0cb841805c86582c1849653a061258868184a721a0403594d411fc2b53eb3ed6e12a48681062a1486582c1ed92109041d41824b75d92b0400a0672061e1af13b9f988f83b1f80196e0ab2ac3287280616b26f20f51b86a0079407066dd6901f8ed8ec85d4018c40c17b77eb0e0085310804f811e01a7b659464106c532610b05e981b7b5d4c64106e072012c018726ec3227226c1cc6e19e99b1ad93a1f808e0399ee8184193a7260ba062e0192e73c0605fc1e10a586c16ee1358ec1062743961b0418c2e01b5cc6582c1061e8c820a9cc681782a81a40061b1b98bf1bf1506d064d1c802d018b21ac6660c18780bc50bf82f82802a4021084817006642fa061a9a91ab9381ee08c01c8d4ba5f407d6e46fa4c1ac21cc820166f0bd7b1c74d63b0419242230e56706b800cb74605df4188181fb5de4014c844136d3654e81ed952190451a384a952a0612594a8127aed652190404b05ea31884a932a043d894404fc5e83a8754962b05ec44c48241a216a4ca81013532960b045e43c81964012a578c18396b32e9) (cond (Nat.blt j 12) 0x154a732a05ebcdd4dc532f9fe63209040068b4fddedc1a614754f15757ef066c82e1cc601b4d873a0552a1ce810073211058edea402950081ed87219045a4d9cda696e1ca81547610a041b0bbc9ec4a45d614a586c1d85e63b06d3614a81007cc31508601c5d984a044068bcaf4988b8cdbc1863463c5d874a05ac361f98ec12b12af012c12d82e1c860100b8722042e10860100742120402dd094100b8746040065885c14f5c954e5dfc18ef73732723d6c9c08c1fed2e52a4a819f57fc9a002a1c901db8731904d16a0604ad00a84200460a842180401d0840174a421a0402a1d181014a45a018e72ff235561060e5a8dbf54c5f8490a8210805085d82c1521760b041a07ec99032d48601b5d972a0449c4e88f48e4052b065b1dc52acaa018e172953b060cdeecf3250b0db85439051f08d88e07c49bd3b0016052d6f55297b913c48300a874404cc90a08d08d48bc61c9b484ba001c44f94adbcdedc18230a842080610e582c1843961b04523a42422b07431080432d48201267b5d982a052cc04e4264265013fc196077d062d5bf57c43f42a14ca0152e06098bb16899c04d5489ba83ac9f83ec994ca03e8032e1501007321304c9d8868126b7f7db8721907b658864106407d0c4b069c4a6d7661281061e81882e42e00854962b0552a1ca812f1731013b09a44adaa018ae7286f25247fc 0x5eedf8c1829065adfb5ebdeb4af47e9dcd79c2ac9856fd64c1ad22ba062b418a90629c18a55635333315f1172e3f9ac17266a80ab570063a833e43e2b5d872a0418690b5200067a57801a237b8062a97b818e806289a98adccb95b94c02a4289c91f8018a6a8fed6a05c94182553f067f87d978deac1fcc254c4eec1867182ced758ca810b60af0b00b87428052f761f992c12edfe643090405ba067f5ec94a9cc68152a821a050902c000619c19f827e0b85208055e149cc42811ad01fe94d019f53310819f77ac061f978818bc06190eb8f99899498b809ecb895d86b00062f47992d4eb405ba5b27bc77c1e9064e9d881e88c16b8ab16d85cbfed8a05977d067d1ea419f2069fc36e55ccb9336d58eec18ad08eacf8d2cc18bb0019f37a8069f8db153bc062c12c0b98b9cdd19f8018c84c16e3572ff662815aa1e10b71be064c018baa5b874a041835286e761398ec106c984e63b042e1cc2012f8245affa5842410f30a6b5d842a04ad81f001cc404152a871a07b61c42410003fa5941329cbfe98a06d765d281065afa5d0864101dac19b837f067a86c83fb59601b5d874a07b590864147c3a8061f00066f9dcdf84bb19a598cdf5529d8a817b6015f419bc7717bf541a694f947d0854373e52ef2b0001a6824b98b31ed0de9b98e2e82f40b421080692e1ca811818ee01ad429cc8201)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x5bc56e419335f10d1ed1dc7e0ead59c1829437065b418adcbed98a04192a0635fe52a062f8d811916880629069b01821063cd8dc1931579338061bd6a41a6a7da0ffb590e410654345ec064a0cf94a0062f6275770a872080418e608bb0ce145785f22e45fc37c3367f6001a2e62d0639d8941829067972a7b5ac10699dff018ee632064b1ba8becdad6c81a65061a9690e8418ec0679818b4066e880ecb98804a84b872dfb5ac1524574064b802a148813271e60eca528041b0696972dd281136dd0864128cd13f800689818b932106981fd418e762b0649418bf6e32f43645ab068f8186357d37a062f418ad5f33737ed0d3fd5bc1929323433328069d643109046a883324fc001a246236217ab7eb062ad6f41a3e7f3063958a41923062f5b84bc8d896a4186157b062e402e61481343b6616010ecb85804d5f4fd6310904232d06b33b339013d909949d0c681fd643190405fb062ccae4c95594ac4da4032e59417e276ca5b632a040067e57e17d81a31060d95c1580bfc62e7337062c9cd16d81a337e8062e97f818f8736062b818b006280389485cc2c15bd3252b61d3bd58418ef3202ad0ec985804fe8d93f590c24177dec9fd6b0405f3062ac9e4cb8015084810af5b82b1562fed6309054eca9d6fccfcbd1ee4042a731a04869cc2812740169cdfed6319050c005eb067b178c1a26 0x106c3c18f3061ec684884032e11017ee76e46a1662af065b0f8cfb0ca8d2019fe248f44009854504797f65842417fe3418ec01a84cdc287fb2e5a4166c06906a42b961a05a064a6d365ce81015dc4a11c418b1001a2a4627660b206a06d80fd19d01878067d819a02354a8db8610904ccaed98a04f6660635d5b87d61b053cd7064ac06780ae06606cf0fc19c01a3c6723ef10cbd9983148019dde66f06ac0fb02b41941b3b3ef06ac818674bb2ed66b665401981a3d068edf8d9c4fb9dc59a7b2ff66c106490ef365cc86413bd2fb1552e5ce81854d63b049fb2fb61681001a3766373d061b419eb065d48a91f5fbc3fb2960114d5ee842d61b050aa1c681caed84a0418f9064e4dfc0ca8ed6b072bb5928142a861a041935063d52ec0069a99801aa13bd07e06a8c18386646340ae3552e1ce813ad067847411363732960b04025d84c14bf1fe063dffb58424132a871a056fd88cca9c4281001dd8e41a7c06aa01861060c52f509418f332a761a04ca9d82817bf62132a610a07fb6442415b701dd1788029cc8811418ed4b7018c81a75060a81c0806bf8ec90f8193253236847e067a0ca9cc68136f063ad2847f92d4182f21897fb658241fed9619057d422bd0691bd0638d1a4006c13d8c842410681b3ed9f63b04196e566001a3462b069b81823061c419e1322063d418ed5ab37263976f) (cond (Nat.blt j 16) 0x5e0790b747806bd41936062f81ae07b20bf2be1e3257881bb0067b0db93d83890e50da972e52817fb0c20e20018bc065b81aff06ea0fd10956f86a03a857e22a363a00e8cfbd8e697250a81c94ed3b040db8521904394efc2f84940062d9ea818fe06be419e60a85408050d0acd6ed51c842814275781bd43242c0b1a4c972a04de01831003c9ad01af7062b018fa06bd5481306e916e0d316d85063c12c9aa0b0ab081864001a636b3063e5206e8d6dc1af406bd818ab4ff30b5b51018ef4b10f10a906dfd0cd2fc19b35b3069ac50de8ddf43b21d2011c006985aa43bdac418f7401ba15b506bc81af4062a53f4a256cc02a15081063b12b9a9070a7062f94a81b6e0a6064b81a6800dca8704ab50806c90af21758ec10a20ec854807b3f66281d97f63b05fcceacfec0241b7a6aa06bb418a24f60c25ac064a01aeb0698018a82a677c2a72a81ad001b790639d295506395fa44dc06b01c1b780e66a8063b8192606ba41a76069d1ff1df1aa909d3e1a88a98fe4d9cfbc4ec6ad9f8fe1c0639261758ec1423a5b973a0418e406d903294ca016d3fd3f72bb61681062c83fb2920158067a068c83801e01b6e4226a206b94fb01ae33ff3f1181872060c81ab24b800dca570419adc54d63b05688fb43b150a0147becfd95a05a800068cc2ec1cc1b693fd67d06af8fe888929c19791e8 (cond (Nat.blt j 17) 0x14324a806fe9cb81b7106df4193606c836d8c86416c1bbd06fedf845fc192f064c41973066ac1b6e06b941fc2f03b661201134eafd98a043b2992010fea758041981f819257f932722c0d0098ad2981f51e978524a513e0613c193712751bfc0064901aaa068d0185d53c001b6822a0648d2dc192b3ed4396a300a5324047782e4ece972d8e81a8cb64a04d065d91ac3b295201067fc1dc18331b684cb63a048b41aa40fc842804ebcb889ac18a501ca0196606d8418f00fe0ecb638056fdbd5f8dd84032e584142ea5b942a044c8306fb41a293ab428060dcaae9fb25281432067f17f005ff5fd14194182306601c881960066a801d484c114e9d1d41be95fd5fb06d5b185cb63a044b500ec97580419250f57ff6eda4b972a04006a95bf4196906bcfb1ff5ac1063c1f9002d90d4106e8c1b36063ac1ab700dca77041938066881b3346346f5f4069d019fe2c706c9c1828a5cb64a051a83fa94a012297b1d2810eddc7421905ec81bb84241a74355ee3f4dc87319043e44e43c80063a018f000ca857043b03b214a010608868c18ba061b3b2ff5ac12aa3764300019f4069aa9725928157b00ca9610439d0b54aa586817fd2a6062d41869078064dc06ea441b641220bafed632904f9c3adb8c18e707200d632307fb4c864143b06eb41b7106c9018b906a8c193f06c881a77061c43fb26201 0x16a212606ab1b284e72a3b52c1069ec02a10881068c844f4a7b964a059953d998c1a7d321065ac1a7167d1fc4b352742ccae974a0407a3065fd3fd4d41bbe067b4fe4edbae7f5ac1065e10a54e92c32bfae28167942d069e729fb52c1001b7d06ee019bd061ad3a13d19e41aa343b0709cfcc1baca5c874a053be96e192810609d3af2e3b5ac10b6062c02dc2e007790b452b0648c1b3f0708c197700eca85043fb2160100ecb85043b84a4032e14810b885b964a076e150a4126443185c974a05388fe81a783fb0ae062a02bc2c0006dc41bac26e061f4183f06cdc1e41bfb3e7065b4196f066c41baeecafd8b041857070e81a78069d8fe10b83c0530400a864407aa3f5ac106006f06201dbc1ba8066b4183b26a501c373f5069d43b7661086410ec8428041a710659c19f506ea01a61260d9843190418c1f019341624bd73a0629b2e7f5ac146e742960b051e19885b91d1ca5b842a0597a7eafcb8a04076506e883b29d601065881afe3003fb21414bfec8fd6b045c53a93a297219281a9c864a06a3218a813eb13a0eca538041a2e223068e03b290a016375f146d00e8742041a283e500ea74604dc160e801ce98e18d92c52952c01bf2102a003b261014b51684bf3f60e600cb9630419605f801ce57a5a1660695c193f12f71c9c006b81ce01f41bb016e126fd632190403f6594106c))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x106eac036a1541236950864106a8dd72d9281101af84a1632572479ecfba8a041a3d067941be787cb64a043d41aea2880215298ec114e00197f7bd06ec403725dc1062e002a150c106bbc1c3b54cb63a041ae474cb63a047070bb71d50e410ed069e0fe03b1d0a0177d46e3fa062dd6dc1b63d654219076d9442410cb65480400d4b019fd0ec7548041bb60e70032150a0113a06ffc03b1d50106ed4390006d981bbc7be7bc06db81b6c7b612806fe41a34067f01c25066f81ba81f41ac072901ca22280aa061a81c6612300d8632041c350f352f0f40a700d6431055d83d003f619410a656500ed4350428c18a63b0391c07954a94f03ecf985a0459079819bf066842819dd4a81c6f06af54b59b54884cc07b67b846e00c98520418a306ded5c41bf206ff819b70669c19b3067d4193f7f2fa6168152456c00ba961059ad106ab5ab538c54fe43c3e067706cbc1ab9605985ad206a859cc1a6142a761a045b329fb5ac1064c4329cca0136b001939437525233071e41c6707195a959bf2d3b4ec106790032e9001667125123cae985a04006f98aa01b71567066a419eb00d985505a064d12562150c948109f66150a41071843d03b419bf0ee062be9321ca8112052643e4f866466266837e0fe066bb2ba5d68122052b01e983841930061d01b6c562070c01be3065e019a4067981be14f14fd 0x185cb94a041a2c068a0406ce119321f592c1ecfdb8a041a3000ef0e9bb3f6de81074019ec1cb3069fc19e906fac1aa7070c4d068941b01ca906cccc0a5063dc183b1ba0cb9428050a594681064a470699c1a2774a653a05d5298ec136b06b957fd50a586c174a953a0432e552016a0001c3306ee418211ed673072ac1a7706fec1bed06fac4e0ec8f84edd1919ddbec1a65070dd0e4b461064858841bad654d63b041b3f594424106c13f001bb6670072a019fa061071f81b28066f81be0069f01c26fecb769041a7d070a41a396fd6ff72106e941a3d069841be906f9c18ed5f1070cc4d0eb90d4ef5f8c73ba3b806bc423b636336c10ecc6b019a91b8069dc006483f6594641069d46d807fa43a00d9653057e4ec8d43c368146d18ec6a01ab542a961a04057006043200cb7560407f506ad50d7d95086415f4d97f65b050d86b80066dc19b67f2073981caa073a01941a7206ff819b2067b81a2e071e83b0036a59c100db967043ac4c3698c86410ebdb64219046a41a68285ac1a6a067c81bf43c48c1af8581a2c61ed018f2241b245443a70a9654805bb5bbc1b75068b418bd6d675cb63a041aac42c06b81733b5ec065e10bce88006ff5fac1b217b1062e46dce8590ca9748050b5300ca963050a489818e90ec9748041b7497cb65a053012958d818b437c0019a5125067841bb9) (cond (Nat.blt j 21) 0x16ac5640c852180435665ae3cac6172d92811b4001873068dc3981a3306406cec890183306c00db945041a6e072c5fb0f073d82e0026150c177b1d4e8183b53fdb42109054ec1d3206ce9d06cd9ef9eb3fb2d0e41fd32109065f2d0a8100fd635045f8aa400629c1b35061fc1b7706ccc7f18e5f8c18ab7e74f806edc1827060a54b832a54a0100a95220432e54a0152a5c9c5aa36d90c2412a317f1a7001b30066c9ef818ba743960b054c13c9f84182106ec54a149c0071d41864074981b2e069801ca37be068901b2c1f5441876066c158d5b1ef01ce406de81b6e00974310418af142a5082010d4b52953bddb92ec1b224a71c1b3631d4e582c17fd4ac524001c71061814fd5a018b4065a14d4182c5ac280071c0183f06dd41cbf074841b29068ec1c7e7b9067fc1b271f03019ab53e5677b77ff421960b0548480c1afe53576a529065c019665aa0097420040071b4183c06d981b26061b8192a53b5647e447c1214e586c1753961b041cea06cb90d51fc19624b347d0018397e14790753108051f8187e47c47b7b8001b21625db63109049a032d8ca0117500186806d801bf86a65bc0ca93280598ffb2a5a4106cc003b2a1016b517024406d9c00a3067c01bf206ab81c38501a36068b01d24073a1f6a25b8072e99801aa606cb9ad0806da01b664ef06b0ac060a8fc0785d72e5281 0x106e9c1c7d47046e001a7818c076981d6a5c4941a72071d01b30072e82d81b32072f81ab806ab81aee26d26300ba963061ee5928156f7b006ee81be6075f1ec9ef16c41af046d4676a477cfd96509041ba30b96538051a00062b47076841d65327484801b2d072e41a6d06aa41ae94a1074901aad06af419fb6a10c9a08fbf658864112856b0c1be25ad7b02a862406bc16d1ac88a80062ac50fe06cac1cb747f06aad9ec69c19f950c950069ac1ae706c955d819e3116b01d7784a962a05e8819780794797201754a01a4a7cb63a047a40062a18a9881bf96c00072e01a6b0629cc0fa06b8c1d250699c1aa35a6075a41b6f06db418255af2385a81c900db935076cc84241113955c0182d6fb57b06f6f5060f4de95d9f8586bb2ff4ec12e197cb32a046d40072cc18a2069a01d640cb93280402ea4dc10f306af01cfe7fe5a10032103041a3357e5a7069edfec1beb0054210061528c6c1073f53a5ff5381c9418e34f306dc40070b03bc1a78072ec1a3c06d074f81b6606d91fd8196a062c19a88b41ba806965bb1e9872e10665b210fc01ba60dfe01b3206cc02f61fb592811bb2b000187a065a0fb81ba2668062b81ba6db64319051b432a5d6015630676ae1632ada7cb64a046dc0061d83a41a72072d419d37a019b982f01cfa06d8018aa06e881a3606cf889d991fc11314fd5841860)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106cf81d3006aa94817919cfd94c864153e16c06bd41d38077cc1823075e41c23072f560feca88041b78074901ab8703d43d81b3807389bd8329d520117563642c4a82e40629cb081bb3120441a63100063d9ce8920ecaed97a057a94d80751960b065d7586c132a510a072fb65e8106ecbb67d96c17a101dc1cd01bea1c90032dd4e014ac00db75106dd7586c1742d61b07b5fd96c142a751a072bb5d28106e881be2768004e01b217e553f066cc9001aa813706c801d6206a901a5e33e61306cf8036e5941067ec6fc95795e4469076bda06cb5eec1a2f066c418f50739d2c909841bd2231f857813243d0f806edc2011ab594c82416bb004cc1afc074f819465e1076b1a33a3c1b3a067e17063c908c18ba066b81aa0072881b3e073a0391457646647d0742108041daf7314254636b9068954e5d32e4e81532961b041afb06ec71d758ec147712b0b3015076bc1804b81af763d2b772d00f6435044ec8f64b041bb90c8421805ee10f01a24466001ce9458e41dab63f6e706ed5cedca4606cc51b81a37331067bcb704a81a77071e41b35072fc2ec1ab306aee1f2e528106f81488406888025d80c1463390f1d2a4ca814f71f306bd05ed4b429c1c7e5ab46e43a06ea11c51bc0081b2d351a81a336351c1da7075ac4981a73071d41b31072ec2dc1aaf57246c7b506fa51b41af37bf 0x11c1e246396b0660475077b9aa802a54d0106ccc1d76078c41861076dc1c61073e41af357646c4736b94ba0708400759c1936603620078c018641a906cc81d75061801db6071801bb6075881b72073e1440414181ca81e24070e13ece5af62b063f0206bc95d53a91c55d16d01ce2001dae0759819355c6a01b31075d01e2f060fc1db5070fd30618cf7c1bb50758401d94c010ba753805c9cb5ac628063e53b01a21069fc1b6f84a753a041cba00532130401950d410086546041c3d06ecdc9c19a700a6540041b72069b9a8002a549815f719f841bef00a932004ca9d4681329610a0582f76818ba00192917c073b41992064ec4c41bf366843efed6519043063b945fd569005245e81b23075981e21060c41da7070c41ceb064401ba7074cc35a0064e41bf119999be50f15a3fb6596414800649402a5d0815f906d9018ea722068896881cb0001923077f45060c45d81aff07588182d0768c1c2d0739c180c06e8c1d2f1a1342064d4ca15f04e804bb060901b620ca742805bd419ff0639c1cadd96510904017206bec1d3e077e41829075fc1c29077ec1ce370806dfc1d2b076cc54b9101b2f6f96c1deb0729d8811b81aaf06a9d9e0606d8dcac3067b4036584c14e6060814f41b3e2eb6fc17c200063f52df594c86416f6601de85fd077e2994c864106cac1ca346a06a8d50a986c1) (cond (Nat.blt j 25) 0x55d025084201068d5284a532a041dfa063e82f81e6c632071c8e06eb019fc0962108041ab10b81dae92c1fddfbc197306efc1bbb06dec02a550014b3754a62b0723b69e81073e86549610a055288428106388d8c192a0019751e806ec41df3299da1254ca81066d98a819f4074e02c41f5ce8de43fb212010fc84ca92a0432a552014f7069fc1cf3549210a04006cd41e2300a96520419b600ba965040075f46fc1ba806e641bf07645c366d078e0984a653a041a21001d7b1bd06fa81d76074b829c1cc31e806c5c1bee76206d981da9079901874077a81c745e07f009bb14841ae816506ea81ab87be6e21e9001e2b070cc4dcdb80075e419681bb06d901da7079881872077a135b406e901de6081b245a747d6a76670639818e86704346694fc4a54a4001d78077817079841a581ba06d8c1da6061c59071d5406fadcfc19bf681bab06a9ca00a7523041cea441de6071c01ba20779040065205042666293f0c100077881e304e5061901976001d74401be773b06b84913e76106e8c0075ccf06f99ce9ef01c2c063800298c8810629418a7065cd9881c23072adfd402a484811886594281001d6f24180b1b106ef81d6a06de81db530d00a7534041aab078a58fbd4c842416b433206ff9fc05fed650907b5bd4ec14f121a650a04187d0728c0075a419381ab06ee01d64685181aa60c1b74 (cond (Nat.blt j 26) 0x1072d0025d4c41068848c81da106fec1e3d53156b072d453e0424fed653904197e065f002a50881175071e41c6d06095fed5098c6c1073c01c7c063a000638c1c01caf1a222e06ddd7e93c95bc193b52f5ff09ca1bc588418e7071ec0071981e74075f01974065d95b6e365ca81001dea066e019ec073901aa63a422b075f03d43841bb46a15f816106689cc4ef4ff41b7406dc97dd68d6c025bb6ad060a1385abc007384fac6adbac0077a019b6481aa43a2067a81ac3cc8a41bb2077d41d7a077ec1df9076b81d34071b01c2006ee0032a1d8100c975604c0c8532805cb130c953280418a8223067d16847b48c5066b065a018ba072e0324192c064b84f83214820113a065ed09523e30019e4072f01a7e4e57380609019a8c7ed64a041bafc7eda4a0402a5d40106485d6584281060b8de41c68a42d61b040076f019aa1fd06e986066f81ded069e0dd81bf47231fb1e5663062c81cb00e7077bc3fb1d601070fde071fdb06ee48941d6d0b26e82a36673ae238132c7eb94a05d4a586c1064b41aeb675067ce16a50a810019a5681c7b5c1bb506894b06aec1a731f806e841de406f841e23075a58eda981e7d4b8079c41923061f4018c854157357a1c1de706fb81ba60c873280432150201062b8a00fca8404193712a06e872a7f5ac1547310a05fccec4067f1f106ee81a6c079a8187656d 0x5a074c87072e01caa071b078163dd070a11b15f42074f9cf8187857c00193100a543105bf418a80738802a5080142a310a050a584281066d4fc00078d01a222755370b7073d9ca81901a643ee077984fc4ac1860061f81d3600a753104a8041e8975d63b04192c284b01ce0072f3fb654e411fc0618c0067f8183c074c98f9ddddd4277300183b0608c32950a01067e32bb65681025758ca810ae073bc2ac1c29061cc1ced1360097522046fc3060d81874074b10a94c6810648c1cb3072dc183b1f4001ca6070ea9758ca8100a7522055298ca8100a7547040369d541072c4029d0cc1079063f018722a807498183c01ffc1ced524061841beb06ff41e6f00a8743041838234060881870060b01c7c06fb9ca90c681071f5d6a4ca81431960b0468c1d6f52a310a054a584281065eced80077e419e807d072f1b9dbc0a068a88ec1daa06f901e27065896d419fc073d01ab6076b04943c41bee441881d6c071f07724073c81cfc0c25fe060981ba4071e10b468019a6001f01cbb23a3e86fb06e8d8993b53f9cd0e0019fa073c8fac1f85b21f2a528117c06bac1a31529310a054a50c6813f0001df306789b85ba88d41da406ef81e21064f16bcb077072d840689019f6073b81ab0076983fc3ac6801a2e0dea0f9c9e81ca172a52810658c1cf70728418ed001df106781afdba05f81a2c075)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x15720601de16943643742870016600ca75405ed01800068e83bc1d300ec071a81d2e2ad077f85dc58c1bfa2b606ca01a6e075982d829510dde4182043f7b82f20ca9738047881ec1a7b1f00e9236073e41965075bc8b01e41b7d06a94186907c8c19bf227076f41da506cfc1dc1d91980079a828c1b262ab071d01eb60b45aa069b01d644240ed074b01d2e077f05d45855b5f815f81a30060c8372619b5c025d4d41626005ccaa41c32066a002150981062dc9c0187f06286169d0a81074f8bb15b42f40068cc1b210af0699c1d3f7bb0618c1c770ba230073cc3a01d29579060b41d6f00a9512041cb407388a9559c3901c62241af80af07d06df81df616f13b070b81e714f30095211041eee06cfdbd0222d064ac193d070c58806e818a54364274a1073cd698b00a8c1c2c079bc1afe4f10e5074995d8182a1e8069901d3c7b8061815941a2806df01df416d1390759818a009fd90d4ba01c00060fc1d2d0097437041d641019168d5e94a90c68147d3fa062bc18a1061e41cbb36ca72d61b042d4076157f074d41d33061d4183f062b41c2b07bcc197f073b41daf0630623f8066f40078ec1a2a0750a60bf074802f01c3a06aa82c01b60068f81d3606be01b76073f89f41c26079a5ca41eec0668819a400a632005cc5bb1bdc1ceb06b069ac188187b53e7b10ed63280418a2065b81a20 0x52e88690c281074cc18f9001a76066e81de012b075b04a01ca6063c1206f899075a819fe0a46b6072e88d818f221a530a040069d0b9c1cb0079901cf407a801e381b117d2f2401aa8076811d418a800a8741044a01d690b6581c6f7f56bc4b3763069a419ad00a7212041dbc066c019b2207076f9af819ee067c9ac818e2067e9da00069c4d06a941d7d47250b901c6d211b420638419f16b26bd4b1181a6711d88007a881a704c746c125075982ccc06a901d7c47106ef06f01d64092c01c5ac5ac1d9419f856a766001a6f06995d825f590a8197d652a050858c2c1521630b05d841db7067cc19e76ab001e7c069a8d181bb61b67e27721c03fb58c15f70fe074f4af01e2d1a61720719403f58cc11818ba0696a97316a873d062e158d5881d7e73e1c19f054a932a0474e1072ac329486017a7065e800699480fa074e4ae01e291a216e073941e71071841d2f0658c1f397e7461071941efd57a062e41bb37247bd075eddb4b901969072a418e13e9185c41980365ccc16a4ed7f63b05d5358ec1caed75a0402b3073801e6c0f5074d0193e0718018340c1d2a7e257543c43943d21a960a057b419a1076a400f3074d03c01d322b1078885ec59c1cbe079a81c3a071e85074a0193a064f8193c00a9656041f3307cc59901f29070f41ef573e06cb418316fc075cc19610728422bb77c4ea) (cond (Nat.blt j 30) 0x114c9c2a1ec03a81aea636063e818fc064901ca8074e02f49801df45f0001eb906a06306fcc7cdffc43266350c2060a418f9063ec7d01ce7001eb806a981881bf21f206909681df0313b075e81a261a3068b81ce61b006ba8007adc1aa507c941daf076ec213a075e41a01841bf11f17fd7ad0e706b9c695bc41af7072943e419b126507595bc0006006fc019c4e41d782f7072801ee3073801f22079989071816e418260688819fe6306710c1f24076e8266f638066c09901a2407591bc1bbc007ad41aa3081f23076b4198bd885b806095b89f06fbc7bc4e01d775ba6a66e3778068ad5f5de4006a88bd41e64071f81ee10651d6dc1824067f19bc1d2207ab81e661bf1ab3206eb77200ed63305b801c3d741ab5076b44d81d77133072c4bf41c3f063c419ab62e7b6763077b419fd66c6a47ba772066f765f8cac176bfe32109072e7f9ac100fe6350402ef073f01ea8079806e4694be81e6c601ab0076a1f06fa18a81c7807aec1cb847d062c0a07690c1a82418ee063c188c2063b019a623873e228063a018fe181de60678019be4784790018ed79706f9d8a44c01d6f076c43477478066f41de509dc55072fc18f706284723b001eac069e9d1fc581be61e67f27a25ef06da01e52f01cfc074d81d418fc001eab069e41daf707ed506f94795fc5e857b819bd0778c4074e5dbd50dd82c1 (cond (Nat.blt j 31) 0x419e406bd01874060e01cb666b06bf8183c001a41f26495781941b2506c8c01d50d41201b707ed6e52c18390ca5418041fa300a76340419b80f2060e42e019b0dc6320905e94936f26909fdc19fb7b752c061bd4b81ca902a1718ec1a85b63b047dc1cae42e00f06bf5d6c1aed06135606cfc1f2a07ca01d310739419f3067c4029d5081067981b6e368067e09d454f1061a92b43b29d2017b17b6067d41b3f06eb5efdf9029cc86017e4060c5dfbf58c82412614290115583c19ec06da019e2060f1fc90b8182b072f1c9c32d5060106bcd7e18ac306bbc1b375a2060902a104201068f0182d01511306b94e42b7240728419f107a9c1ce13286e96b06e86b77b97bd005079f0037299c10042c1ba800307aec0081ebc00207484010600a96400400cf72800706c9c02019e200807dc40301e2600b0789c0281e28009078a40201e2a007078ac0181e2c005078b40101e3e00307ecc0081fb4001aad320079c41ca91ea1b6162076841c01a41ae1076e4a1c18fd18182f068b46b4406bc41aff06384329d4a01068a08d52c5bd5f85df1f9419e60ca721804007af01aaa06d0c182c2fd072981ee91019b42f013f075f81981bf61f606089ec83b01aec06af81db6079b879c6cc1d38072a802a5c8810fd068941df55f1261260074e52b818e776a001aa807ae84f41d7c06b06406fd07d01820 0x4aa000ad00431020400a906ce42981ec2b41e41d82a82881ea506d06ed41879241da707695de498c1f6306d841b3d06fb41d75074d41cf907edc1a392283b506ee5d4e58ac1085321804294c8601148dc621090418765402d8c94100c632504ec41910e50dc007b6767a3673775062c11e01cee7716e6669002841d81e81f01941bad07edc1a3d064dc2060ed1dc182477006cf41bb7064d41874068ed3060b01829079c5c8c1873001e41b600a007d0700a106cf81ec1a3c064061c1c4465367f67fb068e81bb8063c81bf2061cc1a28db6210904f075ac18e306cdc1f78074edff818bb0d1e12d418efa4c973a04046d062de172d8a814a8001d01ec1cc1cf107807c07ecc1837063d41fb10096545041a36061a8807e941d60074f818a827a067e81a2a075901d66a8b965a05fe03d96210904186b06ed81bb4527074b800700780770619c1faf0b962180696e58a8185b962a0440bf3ff4bf4aa3a73ac068b818b67285ab001cc1b81f3507406c841a2f067c41865062841ba13fa06f8c1cbb0097623050d0186553ffd6210904007cc81c01b3026c0a9068b01b7c06194e00a541204010c40010e4078f8207ca81f6f060901a287e406488906f88006cb41a01afd078f419f107b9c1b7f37b417620a043b2906010096205041a7015481f954841bbca4cb73a042a5cc601db73109040061))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x42c02b82ac2b03ac329d06010a74108042bc2835070cc1c31070bc1bddb01e67077ad361c072ac207516707db4298187a0f40019f04a8066a03b210601332063d1c0f207dac18780750723d5a401785bc005c01931005c41aa6005c01aa7005bad3614e81005bc1aba005bc1abb005b6132e4e81005ae132a4e810059c3bc0168522005941ae8005981ae9004dc5a10ec01361673f30058c1aee00595ac0016106bd0016106bd4016206bd8013f3ef004f4afc013f06be4013e06be8013a730004c69d358ac1004bdd2a54a81004b5d2594a81004e9528c8681004e1d24c8681004d818bb004c9c8c0131728004c1ae8012c070c0012b070c4012c070e0012b6ba0048d48000fb073bc01210f000480192b003fc3cc39800fe0f5061a40125fe621090401230b20048818f2004843c028801200a8003ff59484241001bba4f5001bbb5b1001bba0eb985804006ee0186e001bb7061b8006e99f9800eb0ca941804006e8c1877003a4321d06010039c2e1d06010039418bb001b7d0a6003bc18e7003bc2c800ee76b003b419000ec09532180400ea060002f1f94007cb13b8006e8dfe400b43ee002cc02ea1841001b6f763002d002a5d001002cc02a1d081002c40261d001002b87bc007de08d0006d982f800ae0629400ad4400aa00874120400af00743170400b22e2002c8014c8481001f6e 0x41ba50ed975805ecd4e9c868107ec41b003fb65410c8531804029cc481062fe973190723a5d681006fed6219045ac19a90658000e007a841c0621de81ab90eb06107f942a81a6b722973d62b0551d88281fed62090401240a307be54071a41c81e7d0028ab072901cf2068f81c680a3c81fac079f039c2cc1b41ac1c72739652a0400fa0a11720a3490076a81ac1e7a07ff81ffc071983ac28a707bd81eac079a81c41a643430a00e6064b41b26076a02d02dc19290700739819641c1f42bc2b82b41d200688019f2067a84c95902ce9725ce81067f40076a01a41e78071901eaa06f069881f7a0a4e81e6807bd028a507fe82843e001d4c8410748cb064a89079841ce7181a23102b02a821310b10b4064981b419fd073f419ef0679c4bc2c178419fb060001da6067079d81c620a28c1ff813c065801f7a06c0a00610b1063b7fae58241001941e74071801ea6065ec2a588601065f04e44f01f77076f5e0018c1e72070f81ebc07df100668d4dd886810a531080400ef075fc1801e6f07fc41c3b07bac1ea107dc42931066068e43078068f43841d7d681f730799c4d44a4d07a065d9aac1cbd001dae076b01daa076901da2078e01e366315af077a800640f30730065211041dac076901daa0768028018fb078d84b9aac1e64001c830f40f70f207107b9c01d4c941070d9f079a800ed) (cond (Nat.blt j 35) 0x106aac1d35072cc1cb1070063999883e41898b41a25caed65a0468898401c2c81ee1072b428ee0660a18c1a0280507af42d01ee907bcc2e01aab074065065d01aaf06be44ac2841ebb06ee61cf58ac1348fcb081f49072b98a98fc0142c83981901981fc1fe34c1ee706ac4035d88c106b0af07af82860072a828eb07d00ca840041eb907bbc2d01aa7070061065c0a07c9c4ec293506ab4036588c106bf04a01eb407ad81ee60629110d9fdbec1c7c068b81eb26f80ed07d10006006206bcc4941ec1eb307ad41fbf07a0a2844b81cff074841ded06fd5f24283d0729c28e807bb41eab0ab065b82c8286707b8c6841afb06a9419e21271c3bc1bb3208e866302226250ec101ee50628d0985d62b058d41c7a07ac1bd81ef61798ac1002a01ee006a9848615358ac10746200729c1c7d062e801280f3061f82b000ea0a1e44a44a01d41eaf07467e067dd4b97fc3c819640ab061f6e1758ac10e7068b05b000a1e41cf90778c4982e98681cc1fb71c1aeb0fd07ab41eb3079cdeb02882806074e59882dc51220ff06bcc1ebb1ac0aa0658819f5441ba954a721a0419700c8541805068c828106ca81baa001dbf51606b9c3e41eaf07e0097325042c81d34079b81ec28b10a37a70a1d01cf4073c84842d41b81fb200a7412041ea713a853962b043ac193b067b8c07c801ef200a5321049301ba1 (cond (Nat.blt j 36) 0x12da59d4df0633c19dc6c1aab5b921d6588681060d8196320283e0a1f83f21060117d1aa4f0203c86dc1ea3076841ea70ca9518044800254c4c137006db41db90a0dc19c5e8193e00ca756044e44e84e148dbcc7fc024d51e7595c513c006521304193d549621a0428371771a40097521041f2e075e83e819620a0c8ba86cc1b66064e44cc021312200b1c3f0035a062900301f3000b0a09c0303b40301cbd00b073d00281d61009078b00205b80205d40201ce3007073900283940245b002029260080e600716a00616b00717000907a800201ea100707ac80181ef100507c900101f3d0030a1f0008287d003bc1b41bc2a01fec70e0b90bb07ba01ef0072d01f3207be85982fc296006ac81ab82025a7074c03ec1d401050bd1cd0b807b9c1cb30a3d01b0286906e0a62c1ee30ba07bbc1ef90be06ac41e81ac197a07cc4594293f06addfc41eb70ee0a707fadb07afc1ee1cafd98a05c943f29520107abc18ad074d41c83e83ec3e43e069840689d8bc197417d068f40101a4a0b507b90286606b0a3201ee00b707bb01cb007bd82ec1aae07706807cb8588293c06ad1fb83ac2901fe8601ebe074d81cb4072c81a2f0710639c4883e818d98c1a2662e1a40c98c00c1a090b407b8c286506a0a21c1ebf0b607bac1caf07bd42e81aad07606707cb4584293b06acdfb43a828c1fe75c1ebd120 0x401440c3b1d4e0100507d0a422600507a394cc015c431d758ac10041e400440f980101f75004301bec003134002134002501c6900206e16d00207dd40111071900101a50b75d62b040081f0fa000c28780030686a700306b16b00318190ec800c1e04fc00c1c01cff00406c800141a8183a0050741390046c035949410021bd001c01841d01981b94385c4b244dc584286c1403b29d010feca78055b58f9d72d8a8101706606c741941c41887144cc4f42868139076e90285b01ae216406ab1c843fceabb2bf5ac1ecfba7a05d7298a81568001890076a01af2749521a045a804525c191a7cf2841671b316606ab86d06886541960b043ed8d4ff9be85c4e943e01d3706bbc1db317e435419320a04006054e))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
