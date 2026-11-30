import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,false),(1691,false)],[(2749,true)],[(18,true)],[(2203,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x425884201004e81d884201004e029484201004d825484201004d021484201004c81d484201004c029084201004b821084201004b01d084201004a819084201004a0150842010049848c10c8420100500edca00401403fae9010048c400edba4040121000006f0403b6e88100000017c100ecba40401003ae61010000002fc100cb9840401003aa61010000000fc100ca9840400a700d98750400a500d98730400a300c98710400a100a98710400e800db9650400e600db9630400e400cb9650400e200cb9630403438002e6184100300cb7650402c2f002e5d841001880321d8c10018002a1d8c101e00a8761040701ac0261d94101a06900987630400670098757040065009875504006300987530400aa00b96570400a800b96550400a600b96530406c0261d1c101900987450405c0261d0c1001f802e591c1001f002e5914100000003c100876450404c01d9518100c009873704007300b963704007100b963504006f00b96330402401d94d0100000007c100987230401001d949810000000bc10076524040780290c90101c0094322040680250c8010180084324040580210c80101400743240404801d0c8810100074320040380190c80100c0054324040280150c88100800543200402c02e5854100900b9613040000007f04010c80810000002bc10042102040000009f04000023c1 0x117a0700edcba804006e0edca880402721730edba880401790feb9880400c69800869c017516d0edb9880401730ecb9880401760fea9880401741640eda9880401720eca9880401701660cba988040683b729e01008f84fc3b6e9e010160edc8780401380eda878040483b729601008d84dc3b6e960100e0edc8580401330edb8580401390cb985804012f0edb758040183b729201008a84ac3b6e920100000013c10edc8480401260edb8480401210eda84804012a0cb98480401200edb7480400fb0eda7480400fc0edb5480401270a985480401200cb98380400f60edb8280400f10eda8280400fa0cb98280400f00edb5280400fb0a985280400ec0edb4280400f70a984280401a207654280400f30a9832804017e07653280401bb0cb43280401b90ca43280401b70c943280401b50b943280401b30a943280401b10c843280401af0b843280401ad0a843280401ab0b743280401a90a743280401a709743280401a508743280401a30b643280401a1096432804017f086432804017d076432804017b0a543280401790954328040177085432804017507543280400a20cb98180401320765318040130076530804016d0a4320804016b08432080401690743208040167054320804012607651080401660b921080401640a921080401620a821080401600a7210804013e087210804013c) (cond (Nat.blt j 3) 0x40139ba8531904016bba75319040139db65319040127fed431904012ddcb4319040135db9431904012dba8431904013fba74319040330987431904012bdb64319040121dcb92190400fddc97219040127db972190400f3fed6219040121fdb62190400f7dcb62190403690ffdb962190400f1dc952190400fbdb95219040127ba752190400f5db652190400e9dc942190400f3db942190400ffba742190402f098742190400ebdb6421904022e0b9fed321904022c0bfdcb321904022a0e7db93219040228db73219040226d973219040224fe63219040222fd63219040220ed632190401fe0b9db632190401fc323b9632190401fafd532190401f8db532190401f6d9532190401f4b9532190401f297532190401f0f6532190401eed6532190400a8077fed96090402f107ddcb960904023e0a5db9760904027507dba8760904006ffed65090402e907fdb965090402e707ddb96409040069fed630904006fdcb63090402e1077db96309040063fed5309040073db9530904007bba9430904006fdb971090406ffb5842410018772d8424100acc1a76e584241008e49a261d84241013fed5109040063db951090407f6d94424100dfed41090402ffb4c424101bdb931090402f718c4241015db6310904027fb96310904027e17f0fedba80401a00fecba804014d00dcb670400cd00dcb97040 0x1009b08effb658e41012d7fae58e41012cc9a7f6e58e41012c48f772e58e4100ff89976e5d8e41010d7721d8e41010cf6e1d8e41010c48e6ea1d8e41008f7f6e54e41008c772e54e41008bf72e14e41008b772dd4e41008d76e5d4e41008f6ea5d4e41008aeea1d4e41010c3661d4e41007effb594e41008a7f6d94e41007ff72d94e41011c489f6e594e41007cffb650e410088ff6e50e41007df72e50e41007d772dd0e41007f76e5d0e41007d6ea1d0e410079ffb590e41007d7f6d90e41007af72d90e41010f47cf6e590e4100f8cfca61d90e41006f7fb550e410078f72d50e41006ff72550e41007a76e550e41007c6ea550e41007cee9d50e4100f9261d50e41006ff6d950e41006f86b7fb658a410109c6cf72e58a4100dd06ef6e5d8a4100eac6ceea1d8a41006df6e5d4a41006beea1d4a4100687fb590a4100fec6c76e590a4100ec261d50a41006b05effb65864100fd46aff6e5864100fcc5ff72e5864100d8069f6e5d864100cf86beea5d864100dd7721d864100dcf6e1d864100dc45e6ea1d8641005cf72dd4641005ef6e5d46410059ffb594641005b772d9464100efc5d76e59464100ef45cf6e59064100dca61d50641005bf6e5cc641005deea5cc641004e7fb58c641004ff72d8c64100ec459f6e58c64100cdcd9a61d8c641004c7fb54c641005876e54c641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100df6e4b546c100de6d8b546c1012f18cb546c100ddee4f506c1016fcdd6e5b4c6c100dcee574c6c100dbed974c6c100dbee534c6c100daed934c6c100daee4b4c6c100d9ed8b4c6c100d86a0ad86c100e9e90ad86c1015921d6586c10158a1d2586c1015821ce586c1014fa1ca586c1011fa0ca586c1011f1cca586c1011e94ca586c1014da1ce546c1014d21ca546c1014ca1d24c6c1014c21ca4c6c10139218a4c6c1011b8ca594681014aa1e58c681011a94c9d86c1014ad0dd94681014a509d946810149d190c9d94681011894c98c6c1011814c9886c1013f21c6582c1013ea1e58c281013e21e584281014f5d6484281014edd2484281014e552484281013d4c9d94281014d551c84281014d7fb2e5a41014ccafff72e5a41011dbfb2dda41011f8acffb65da41011f3fae5da41011e8b87f6e5da41011e0ad772e5da41011db72a5da41012b4aa7fb61da41012acabf72e1da41012a7faa1da410129ff2a1da4101297b2a1da410128f72a1da41012852c3f661da41011fd2b8a877261da4100aa89e7fb659641013cffae59641013c4a9ff6e59641013bc9ef72e5964100a889c7fb659241013aca87f6e59241013a49d772e59241010d89f76e5d9241011b7721d9241011af6e1d9241011a49c6ea1d9241009d76e5d5241009b6ea1d5241011cb661d5241012e49bf6e595241 0x1013d692e54e81013ce92e14e81013c692dd4e810129ea2d94e81013b692d94e8101aaa1d658ec101aa21d258ec101a9a1d254ec1019d5a921da50ec101a8a1d650ec101a821e594e81011cf2e758ac1011eee5f58ac1011e6e5758ac1011c6a12e4ac1011bea1ed8ac1011b6a16d8ac1011fe9d6d8ac1011a6a12d8ac1011ee9d2d8ac1011e69d6ccac1016f51fe96e60a81011f696e5ca810129e92e5ca81011e696e1ca810128e92e1ca810128692e54a81011fe92e14a81010d6a2dd4a81011ee92dd4a81011e692d94a81010bea2e50a81011869ee50a810119e96e50a810119696e10a810109ea2dd0a810118696dd0a810108ea2d90a81010f696d90a8100ffea2d50a81010c69ed50a810118e92e4ca810118692e0ca81010ce96dcca81010f692dcca8100fcea2d8ca81010b696d8ca81010de92d8ca81010d692d4ca81018d8faea2d0ca81018d0ff69ed0ca81018c908e96d0ca81018c216d0ca81018b9d6d0ca81017a21d658ac10179a1d258ac1017921d254ac1016cd78a1da50ac1017821d650ac1016bd6fa1da4cac1016f21d64cac1016ea1d24cac1016e21e594a81016da1e590a81016d21e550a81016ca1e58ca81016c21e54ca81017c96ba1e50ca81017c21650ca81017b9d650ca81017b1d250ca81015ddda1d0a8100e8ee4f586c100e86e4b586c100dfee4f546c1) (cond (Nat.blt j 7) 0x17ec987d65b0405bfcbd985a0405bdcbd975a0405efa97b65b0405bda87b65b0405bba8b975a04072bc8edb4a040729a8edb4a040727a7edb4a04072587edb4a040060856dee5b6d2c1016a7257652c1016a72e7592c10169f2e3592c1016972df592c1016b6e5f592c1016aee57592c1016a6e5f552c101ea261f552c101fbd696e5b552c1015e72f661281015df2f65d281015fee759528101dbe1db2d2c101db61dae52c1015cea16dd2c101686a5ed92c1015bea1ed92c1015b6a16d92c1015fe9d6d92c1015a6a1ed52c10159ea2e5d2810168696e5d2810158ea2e55281015d69ee55281015ce9ee15281014f6a2dd5281015be9edd5281014e6a2d95281015ae9ed9528101cf21d6592c101cea1e59528101e86e5bb4ec1014af2e758ec1014a72e358ec10149f2df58ec1014bee5f58ec101cba61f58ec1014872d758ec1013f725758ec10149ee5758ec1013ef2d358ec10148ee5358ec101486e5f54ec1013d72db54ec101d9d3f6e5b54ec1013eee5354ec1013e6e5750ec101486a5ed8ec1013bea1ed8ec1013f6a56d8ec1013aea16d8ec1013f69d6d8ec1013dea52d8ec101396a12d8ec1013de9d2d8ec1013f6952d8ec1013bea5ed4ec1012f6a1ed4ec1013aea5ad4ec1013a6a52d4ec1012dea12d4ec1013a69d2d4ec1018b53ee92e60e81013e692e5ce81012bea2e54e81 (cond (Nat.blt j 8) 0x16e079ffdff418f4063c08f1f1f80ca8748043faa12010720018a615d0a586c1842961b0580ca842805df43014a538c18f37a432b4652006a86b96b8587c1dbc03fb594100d964304036d90c11636e90ca87080432a1d6010ca8728043faa1e0100dca8004ef05e0c98dd8c883d9999e8c6c1eed7cad0b586c1008543304b889fb2d398ec100a85440650b586c10cb4208042baa3b65281b54d63b05889080aa05c950a582c1f654209072365528107d01a90036d8cc11bdb74d63b04329d0a01440060ec025d8cc1627537729630a0509d8c68123b7b8018914d1c658c2813750a871080400639bb3f6ea8101fb7b3ee628101f8f2bb6e28101fa72bae628101eff2bb6de8101ef723b6de8101eeea3b6de8100183fa87fe6b040062d7ae7f5ac10018b3cb9fd6b0407f6eb7fd6b0407feb97fd6b040062b72e7b5ac101fb32e3b5ac101fbb2dfb5ac101fdb25fb5ac101fd2e5fb5ac101fcaa5fb5ac1001829c87ed6b0400609ee1fb5ac1001825a87ed6b0407eaa97cb6b04006086a1f2dac1001877b96fd5b0405f9ed9f65b040629db9f65b0405f5ed7f65b040061bee5bb56c101dbf2bb6d68101db723b6d68101daea3b6d68101da69fb6d681017eee5f6d6c1017fea5f6d6c10018615f7b96db5b0405ebcb9d65b0405e9cb8d65b0405e7cb7d65b0405efb97d65b0405f3a97d65b040 0x421cc420153fa87d65b0421d4c601531960b07d94c4241b7d953a044f00237177849732a057b11900063f0197d065007543705d5258ac143b1d4548cdeb1df51f61525cec1849532a046239a8ed95a0432e55201954d63b0402a517b4230ca854805521cca810018f173620fe01e097a5681ed0d82e97801905d871ee1ec0cb974804182200ca8440458937e32a442006f07000cb7540432dd52010cb5428041a80063adcc032dd06013f10710cb7428050b96e1c16e00cb74405df1172b061d8032e5d4100db971044fde89de11a4fcc1c4e0722a11ef343faa0a010fea858046e5fe8810c9c280189e647a5afc036dd4c164612416e7b5d2812f501c99ca02908f8182375e00db94505e307950a5d4681060b75d61b05e6b97407220a023e00b7540041e9a1210ca5428040062e9bfc1f5db01941988dcffd6a4d7763e70ca8328049d1cf1dec025d84c100eca80045881d003b72001207ec32e50a010706b00063103049859610a04210c420106e0ca850804d1a60fadb5431905f9806f413a07222c7ab3f457e00db653046dde80dac32a14a011a20f67e306b241a509d842816a7742d61b06d0f586c1a8ed74a060a50c6817f62eb1bd9508641c8d754a0439c06ea0682227e77002d5088167f542761b054c9842c11a7087532806dd758ec10050806e51c02e5d0817a300db975041800)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x6a1718ac100cbd2b42b42b02acdcc9063e807e3065f5fc9f8818fd067b0cb12a98b018f36e0072063fcdd8182d0649419fe00ba871054ac4fcbbc39403658cc1060b5ffa15258ec128032a108106a0eca848043802981b8db4bbddcc18f4752d61b05d4a586c1a8d753a042892d93f01f83214ca011612b50610fec848053e323ae568101ee01823063c419e0063cd4a2a32e5e817f70f52a9a4cb73a041cdbc80065b9ecc18f87a71313e1006321305ac0037188c16b5066ec2d53d49fcbf4ecd1ecd3ed12a1f18ac15202be164062f5308732080484ca76501eb84b0c0a875480402a1d50131d52e4ec17e71377eb854b63b04d0a8540806932dca814be547610a06dcb586c173c0019af5232733a747d62f1b32f54713b527d4e92f146f062f832dd4a012c2a1cca010a8752806e1f58ec12fb12d0a75328041d4c82010feca4804690ca584281a4cb52a05ccad4b586c1004b930b60b50019347790f70fb06389dac3fb2a2010e00e40b506a060d5f9d0e832e1d2010b900db87105780a912f818a767a67418c9018a3061062e418b3062c4ca819a00ca840805f802e15064b75d62b042c034f24b8332729651a057f4c1a10ae2e343f01dc96f018a367000db62304c95ef03bc9fdefa12584281849752a05c94d6caee5d358ec1438a8ed97a0432dcca016e64e4b73d61b05d2594e81 0x15ea064b5b805a96a81f42b0aa05d5a71e7d6d03f294a01065b88d5566f82b431a06e17592c1062f00067ed7f802618cc1067a8021d4801528631a04191be4db405fa3ba0a874280419f2008742404196908742080419e46a1065a9cf55d55fc1972065b8facfdd0b5ca58c681429630a05bccdcd1943a9d0a010df81df08a3a9ff5ac112f010b86d46cc7a83b2a160112d5a7eafdc7a04186ac74d63b06971d0a810018616b50686ab4fb0075321056f018fb066e58f8af818f35745ec7ac07057a5f40765802e5d481271061bc2a14ca010a85428052062b832e14a0100a8522042a14820100a8524043aa14a010fa8528041a616e5d281527630a04192e5711f51bb063c987ad0fea52804150c42013211a2b85d63b04efe631090697b2d281a5cb74a04187882b731a072df98ec100182c5e0527631a059fd26754e5007532604025d4c415e15a50639019a26272a7062f14f5dd59563852961b054a1cc68100b985005cc6582c10ecb8580418301b46ac182e5d0a012ab2a90a542080418ad12221ea07b83d61b050a0c42810019b8743961b044d14a10c6810cb842806e1358ec1014b999048c015084c10b9754804e01eedf9d8c418f86e5077375063d171652f5064a81922067c46065c14acad4cccfa52c590b106b77d77f154e418290600620609c5edd4ad86c10ea85480418fc) (cond (Nat.blt j 12) 0x100b9840043b2e120127a7720648c2e5d06010074211055f87dc19273701bc16e973d61b0439d2f43b65d2010e7067a403fb65410e4074fe97319043ac2a43a5d4a010b206b428531a04057d1eb3ff0619c2a0c42010e0001a6a062fc3bd7e41a3866b2315f30bd2337693bd365063e8196a36762d729060ac1ae1064d07d818002a108810a84208043892849653a0610e586c15f927b00a54260612e5ce8100b8433041919f9d8019bb0782b64a12e54e8157312e1247170b3001a6166242262a065b48a17a9891c801a2f069bc7acc284f47b01ac1a996a86a006ae17c0b98b0bb06906507b250a58c6810ab00b9424051c8e066b60a58c68100b9820043b2e0a01063e8985aad9ddfb8d654a041971542631b05628063a3fa6f81e3457a0025d0d410620610699878c1aaf0cb832804025d0cc167d79a0700b0068917e44c99d4aec185fddd0e582c10ad5fe06585aa16f9cd00194c5c13a73b300a74220530b97528049327065a0e08754280550a586c10c600a8426049908a0197d6fe72c1f31672a61090a000cdccb7595082412a000192c0ea842804981ca0d882981cc18e9018acfac2e1d0a015b80634945f2064d5fa819819c197723e2226786f87261ed1613602a00c1e81c418e73029078c2a10c201018a1b98290c42010693bf754963b05d4e586c10b7542805094c4281001a21 (cond (Nat.blt j 13) 0x17419ff2b67ac236062b81abd831960b0418fb5d9eee1318ec100b842204b0b875480572671700ec9858044062d7f58c42412eeec9fd6b0418fd0261358ec13f90ed985804d894ae0c6816651f70669ad765d2810018fd066a00372e14177e66806c06d5ea1326e0062801ae547e2cc1bf1e033cc87d65b043b21ca01132fb6628163f2f93a3b4d953a0419ad0018f10ecb42807b3f6628137fd97f65b04006ad98fcec419b6679066801c066b727d12927f061dc4c050f6111d509d4c681d653109046d0c9c1cc006acddc87f05dc5b44bc3b00124064ccadc4b5ebc063a3ac0c02a10901067067f80064904d18f81a7d6381225f47a03343ac06785976e23a428751a05968193c2b377d0c1aeb456eee3594e81077001aac76b1f5635061b42e5cca0154b973a050ec19ea327610a0418a4201aab751960b065d7586c1009854506e365ce812c1bee17586c1328510a04006a89d847ad8ac1c42e5d4e013280fd5e20b91b685b973a04032e1501001a7c069f818f36270f15e312362d21cf48a4928a8ddb4bc59fc99499ddec192c069b1df4fc4776f32337b009861304798183e06ae96b03b96a84d019d21fd1418781f20f11fb542861b043e832e152010780bf0853108040069e418ee062b83f98a1ce01ab65a6063060e81a6767a2606220ec2627783ec428731a043a569c02e5d101222 0x100a754304ad402a5d58128b26234006cd4197206afc19b27f40f50662e03d99018f65001cc8541007310305a810ae1c681067e8a06bd9afdbadaed0bc1a640a9067a80372d5c10a11a46767322f82fa27a060b81820c54d63b04e8c02ea54413ac06707d2ad854d63b042a550a012620ec5428048e32fb61681ecfd95a04196100fb98067edab2d365ce8100197c06c9dac039d0901af57282ee17a2f0189d0192462a0e3069fc2c5f9982b20b2077068e53a002ea5c4126f6e90639c1af60a97328047a01b624ee21a6b40c182246043a510ae0c6810636a7065067a1c0642a21202393a501af8196941132a48193a43e79d001b2006c89af5f8438932ad3daac2b02b41c8ffc1a341756677232e92eb4e30a626b6e506bc861e562b4eb00743130530fc17527f0a61ba066ed3801b614e586c14b70cdd5fbff594c6413266819360019ac1ed0aa1e33237fb001afd06bec19ab7bc0a12666a6062f81aed62c4ae068f43e19d950dd86c1543861b046d019b5620327510a06146582c10c7a0296e1f596c12fd062fc00df98dd0db0ef10ee14681067a006b0064ec3b26120100ed96504be83b661201064a4dbcdfd651090400606793eb067c058debc19ba0a90ab0d09cc42810ea5f84a01b25fe001aee6a96773eb3e90a60aa06998585bbcad429d09d8c281067b5ac019b70a706d9019bb))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1581827eafcb5a0403ff4210ecb878043b2dca010ecb7180402e5c48118dc2a3b5968133a0ea8708043aa1ca016f263a065cbf58c824152334c00cfe1ed50a812b506bc92f5cad4c6810019e30679419bb06fe49857601ba22251b71ea06bf01aa200db65704036e554100dcb53041a3f3e447c00ecb540402e5488132e401b94a58c6814018774f90ea542807abf59681eafdc5a042bc19807755c1bef06d89cf41aa07e7069f119c8dcd381b781fb069e001d50cc100a754405cd52847060c5bbcdddeb4f951cc58c6ac32150a0114ee0f0fec878040329d54100ca870040064b9cd81a793727bc422069950069c5cc01a7547c006543705e9cefd1b402550dc1060a950e586c10743108049a44e9da81be406cddef10f08b001d50c410087534041b6b1ee46a3bc7f206aec18aa532101a25b87d64b0432e1ca016705fc06ad418f05aa3230019792f312810c88186112512757706ac803ac3a82f800feca40405a427606abc4920ad4c6811a5cb5e63b0406e773f7fd4ff0fe1b143b0e86a3069c02b81bcba43a419ec619b42d4422d0ea0bd363009753504182c0a8753804194006cedbd81ae5063f1a54825aa1fe99a83ec1b0b981a02adb910e01a6d1ae6a073c32232406cadba8a0688d36f41cd88d98197254c973a041d41d031f363f066317510a04006ce019ad069a9b8537f72a1 0x41af606f892601b6a62b19ab418396290659443f112db8ec94a0590eb875804d77f5c006de5fc036a600632150418ad0b106bd81bfe37906ef1edc1afa061853858681b264fb2b239406d9989d8bd9a534e506bc9db461284a55310c814b1cc001bbb7b606be418600b006bd53817641b254fa2b135306d958b97b19a120689018ac06ff4de01af176c7ee06ef51681b3b5f21b077c00ecb84043b210a010ec8758045125fd642190448f21f592c152b1a9fb2d28140006ed1ebc1af2060e42a41aee4b94f32aa18c06cf9306cd1794cfc182d5fd064e5f9c6a4b4bd06ba9d9493aa3b252813e40fea758041ae40feeafdc8a0721358ec101ea81aed066890c6582c1d643109041ab747401de4d06eb1e9c1aea060c42841ae64b12c1b2c00a8722043aa1d6012a006b8149d0c68133406ccc18225e05f276a064bbabf2e281a7ec94a043fa9ca0101de81e81abf4e606aec18761a8d654219052dd0a40770067b1df81ae177806af53901a81ba3060a12a01ab906e94666a4b600a872405f8509c1b22d65431904606b0ee1200ec9828060a54c681001b7e061bdec5cbdde41abc0608c1ab84a34c1c2b27306906a06ed08dc7a419e706ad12cc7f01b2e792dddcd2fc1af4739065c41ba0009543504182c0660672af1bf5950e413ad0e9a8ec95a043b254a013612956b7062ac1afc52d5f1) (cond (Nat.blt j 17) 0x721bb52c17697218a81019381bb106d84f06cec1b3d06fcc18402dd904106d894ad4bd9e4029d910106298fa81bd90b4c6c1469069845ca7ed6b050a03f29d601431cafeb8a0407ed481ab506eb9bbc1baa069ecb329f2d92810669bb2ff5ac10fec988051c94ed3b0697250a81001a7106abc1ba86e906e901b340087544041b2f06cc41be54cef03993993f948832e5d60106f3bd0a8750805df0fe83b29d601a7cb94a0729f592c1061ad5ac1aa1eafdb8a06972e4a81061721a7ed64a041a2e00ed63504006fbc18e0062b018227ea7aa06dd41b2d061d03901b2906c941c314f43ac2ddf90982b81964061c01b3906cdd7b12d94b93e13d81b6b2e53b41418419c1b7967c62263a6380097217052dc784fa8836d5630bb067ecfc43fb296010bea5cb42a05b3b54ab001a3206fadf981b29061c01b254f00622e1422061b0eb018bc071e0b81c981c2d06d85ff8258c42010b41c18f91b7fe64319048dd4b81afb06be72e3992c14a50cb8758042d01a7a67685b932a04dbcb8419f301ec818418b60ba071c81be57e006c8c186a06bfd3a8ae9c801c2706be41be7068b818c1b2f06cb54913b0aedc182bd49cc42811b123206bdaa3b2d281064999c19d01b6d0ecb758049892b44b7f590c64112e001be07bb06bf818650b506be9395c781b2a4ff5cad93a41a29062c41c2237d (cond (Nat.blt j 18) 0x4506bb01aea72a070a43b2a0a0143336b5ffa94c63b041924066d83aa50a017139c006bf8187206bc81d21070b41a20074d80258c8010cb93280402590801420378062f401d90c01064a1f007642005b070901afb06dd01bec5402e58c4106a898e2a5b2cec17c1a2f06bbc02d4c8c14e836042fcb6ed3b041921fecb63904036e5cc1063dc19ed062fc1ab76eb07e00dc97704325d0a01009752005e881bf74b40cb95280402610441829741a060a5d4681063d105d8c281c75d31b055802a104201095410806a31d5281547631a04006d80aa8984f06fb018e96bd0a974280418f04b4001f01ba406e8801d0c481071542731b041cff3fa483803a1d4a0133d00875240549c186956b06fa81ba800db6410419f2063b018ea0639818e800b6435042a590a010c96428052b41aa506acc606b8f72a5d241dca9639042a5d4a0127d0629032e5ca0100182aca9ed6b050ec1811e4325d4a010628832a5ca01278729641a0725bb4ec1765069d4006abc1a41c2307106ac81aec06f941be17266e478036591c100d943304f071ec19e2062b019bc00b94370616590a816ec069c818ba06eede801d90c6010864318041834060b8183200a875204fd5a650cded5b101a6d73573fa7cb92a06172e4a81741bb006afc189dac182d146900060c0fc90c1aeb2d3b4ec100ed435054a01d3b3f6e281 0x44e81dddd8ba81c75001cb0126075c01c7c069bc4e41c41c8fa8192f4ef0af071e1806dd41b6f382dcedcfa0cc81b6547a3f4076064959c42d57ec1e81c3c2150ec752805d72d92812f42eb00b654004706eec1964070ff6d4c42411dd32d4e81ecbfd5b040ecfb97a04944bb8b942a595201064f94e01c39fd531090400fb0a0061069d8321d4a01073c8ef8c06d8c1b2b46767906be41bb02819654a42e300cb97404ea90c4eec1b3846d3e700dca77057b41c2e754b63b04b9cba108832314bb32a63818d93b3f6de81476062dd4d4fc81ab10039bb1ff5ac174cb63a043b1d0a01001b380f106e8d0f81af047c07606c899c03b29d201581a6b07907188ed01cea0087522041b3e420474068c019c1a06070f4980cb1bf17901c25db7543904af822fc0727294b2067ac8a13f4bf41b39001b34472181832081f4187852406cb019be317d95904e00565066e44dc21d442015f406bc8006cc43a8fed1bc1b7c43706ba51d4018c414106be01afa06ce01bab46244ddb7421904182d006510704506c98e061c9fa20aa5c68106b8c1abfa7cb63a046ce0a9cc681001c7d33d06aa01b2c0d3e13b0ae6a32dd281001b2846606e8c1aa806ab81abc53a62662276a32e528113042306f814c5d82c184b753a0400097422041810a056214eb066e40074941c3106890dfc1b2a06df41d3a288427))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x43a40325d08100dc9750771d08641dc7310904188dcc3ba0a5cc68106dd1689ae82f0006ebc5a01c2a072d93842bd906edc3b41d2217006ec41beb06fe8d063fc0372a141063cb72a50e411253ff42013fdca74390402a1d18107190406ddc1b754b107c302a01b6506d8d1d53893bd3a4df4ef81f4fac1c764c598317a1a384cb63a049f44d00063a449d4c4ef55949f001610708cc901da2065801b6e091c8394196452a0058019ab184dcda41bc7dc87439076e1d0e4100ec874041cb512237113f0028c1caa343844f01bfe06edc50669c4ccfb442ff075f41b69742931b05d4a4c6c136e072c8006db1299be81b383624e3001bab06ecc1ca6244e01bfa46906bec193b0c40cb95380469c1b81e47f004ff3a136a072b8006df04d519819f64ba06ea01bb006fdc1ca34ae07c06ee01b6806d992881b5ac1aa81b3407906e101c673bc092ccc98fb91801b00228066ccdb6a32e5681001b7b379a5cb94a054e99d81afe001cba06ddc1b6b063ac1b7f0b513006de41bf2075e8fd02e41ca6064e41ca2069e41d81aab5858d3e41ec1f0b0a54b5065ec1a710a60750b40a70a847c062ed59c2a41b6f2828c2901aad06cec4883eedcb4c6c15ec119e0653aa8c742a041bfe071f01969829541a057d82bcbd0bf40c74d53b040354c8c1c74d31b052a42901c77736a8cb72a041939001cb1 0x10076422041b355169c1b390ef52b0f600ca763041bbc56856732e4ee562065901a6e06bf83d8a0c196806ff03f83f13f97981baa06ee1c815d2a32d0a81006ec1c6d52806ee9598cb01c2400a974604a00a9724041cb353707495ff02583e018a05e206ed0006ffc193f53d1b807085298fa419391a96ad2f2073b9bf5bc55d94910a5cc6812f6dcc42412ab54cb73a0401b4071c14841bb30638402a0c90106f901c220769ea32d8e815e94a03e30a9754805a994bdd72dd28107399fcd532d8e812a400ec75407b3f6d6810ba56b2e7004c4b186b05aced47e481a5007421305ca90c6810638f729c864106ed81c30a4cb93a0401a7075846bc1c3900987410419f376706bfc1a419f11651eb53917e00a87260419a41a117ca8cb92a0418f700a74240478018a0301bae001cc49c6881d3c1aa06fac1c25070d01c6400a9821041cef0e8073b53e9a00c743505d32e4e8106c801bac00b9431041829842931b041cf300a842004f0679c1885cd0b401d5084106213a1e03a4073dc1cf373c874b63b05d00a54240419781751b62c8061e01ba413ca74ed3b04029d09810739c18b012972d9281a5c872a041af06601310729419ea01cd4197300ca857045d41bf2138546a80733065c6172d8a81a5cb62a041bef172484d469c006ee038838c1b7a171061b05b0006ea45b81bb7070c01da0) (cond (Nat.blt j 22) 0x41a626f0472060d0fbadd7592c13f6001d730ca8208045fe0a5042811a0001c3306bfddf57995ec183d075c006c8841dbb2291a6110a819b6068a81dfb063901d772c1e39074c41a76072904a47e09154e41d6f6578c021484015e1658c681067f819fa5ec440069ac3856c57bc05c1da9141cbd00dca87046847f04914d16f86b41e6612e1234e01a5075c819e9077d819b1075b81d2c4c032a088156f4272019fa62c5e80fec828040066d1317e1f91215315bb1aa1f0073078c4021d0881062ed085088321d0a010749cda01d6d077c41a20066b01d69069b06b4e423067d819f25e4247a44a50d041e35bc21e90206dc818f21a4070886b804226ed3e63bd0f46ff072b81ba9073981a374e90c965480418ec1ac070800070e5081cfc19ef06cdc1a631f300d6327056901bfe0ea6e8972d31b041ce2074a32bb65e81068b16d8329d4a015636fb069ccedcf800281d4b06da886e400ca852043fb216015fec8ed97a041b2f975d62b04006fec1ae77691b65af011d10d01be8536001cfe14f901d6406ba50cc016c1e7071a81c360b8066061077fc1cf7068f1c077841ab0067c090075426041b041bd477759642a04fd81b606ba073ec021509013e0075801ae542f001c2a7fe068b15a01a2e859742a045981d3e3ff065b76dd48641a8cb75a041bff001c26060d81c2e1bf070a01c71 (cond (Nat.blt j 23) 0x55f475ac075f80077cc99f2a7592c1ca9d65b041d3f3397aa7225b100cb954057fd5e723b652815a7077075e6172e5281001d615ed37ecaed98a0404f8764067d17ac0067e41ca30729520698589d6ac5070e56d178c2d13f819a306cb5add6c4823e073c01c3d5e9078067958ac8c01dea52200754270501ed00b75200419f10679c1d205e87657615b65bd57a57f67d3a857ec9ed74a044e91074c5f9000728419f5078e08e81df42621bf074741e72075a8400d6435041ceb341a3c6225a6070e1790ef419e062622b071a96f85c82bc1b7a06a901afa065f99999918b045e5078d5ed88941d35c8ed64a05f06c785181db4075b9ee55f07061ec7b05b40071f819f2078d48dc1ce92c1a3a6205a4070d9788eec1c419be62422916f071a16f05c02b41b781bc06a88197c07090dc59919881c7a62a6380ca8618057881e327b3222074cb23add28106985c972a061725d281076bc1d697b40861e7168001a3506bcc1a81ba10c97548040329d5015ae5760001d508014f01620019e8071d01db722d0779c8d46c819d0079941d3d076e41cb0073bc1eaa063c10d90dc1da3068d819e2075fcd5b2066d01a7806db97e81b05c86c4690025cc8011fe076a15e019b71786370ca942804036e4d4106db41a79248f44900358c80100db631041bf5227070cc1921101863b74d53b043f81cf7 0x16bb001d6100a98410519c1da86231f2001cf4076cceb41ba6632db74319041ebe069dc1dbc06f9c1a3306db4ab01d2f074f81b3d1d49d842810d6be165cca81078993983a9dfc1de03af0e57af5ff463001d3b07c997f90841def077ac63ae06efa125d4e8100975400518019e85b25b006eb80078c0a981d38072951841da6076880321d101100150c4c13a9005321105ea038c02a2074941db8076d9dc4306fdc1bb507bd4193f1ee4e04be6b706bc41c7d73f0659c7ed4a4c4281001d32071fd0ec1d7c07680032e51011e0781d714b066c0b36b0728071e97d8053700a874405580e881d7d0778d0e0fd41c7c001a67076b01bb706b9ddb402e5d14107bd81da337706eb8021d518176d06dcc193776f53e4b62a50090c1c3c069910c5d82c1076a01d7e2ba733007277078c49fd6a09ba5d0c4241075f840769801d90d81b64310905d9c8f14e02b0006991d814dee50c4241064c40271065156884dd7ec1c7e0093103041ef7071bc1eaf91b630a056f0018c4181001cb426d0789c9d47c829c1c01ea50610b00064213041be7066c41d7c077e01cef073f81d2e1e15f106cb41a6f067cc19ef1a5635639071f56e41c6b5f75944c1baf06cec1c673d4f8e5ea31fa72a3592c10759c509f9819285e45bf076e5d8018ae076856bc026a07590181ebd894025508816fc1c032e558107c))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x167b06eb01bae073c0d2e81f9079074e81da50cb740805d258c281181c2407322e4c1e31077ac1bb8072f0db99b81adc819bc1868114816f5f90186600fecb5041e244756ef3f3783add520101ae43f0480329d52010aa4e70788402ea417ed9d01ba506e9c60d68c321d520157a0fe5725715776b600ba0e5f9071841f20077e00190c4c106fa1d258ca81071cc1be9d974219041ea766f06e801ba2073901f3e3e52bc1ed079fcbb41d770a99754219053803f41e2a077d8952b0758c666b0a52e60819c1bab06ea4aa4503721cc641db87319043b21d2012a5001ba8570060c90dd5a0321cca016ab0f30f2001d7106fc81847f01dff076e41ba663c658f43c98f9f88f881df37ac85cb74a053b43c1aa40079941d22069d81d200632bb074901d3e075b41d7766006df01abe06a981a621c1deb06007bb41de13bb4019fe0073211041bb306fec774e23223333f0cefd8ac54aa072e419e7475076e9efc7bc9b825f25f31f90ac076b18881d296a72ac6e506ea41bb7072d58b58c41875076897e806e273006ea0007ce41dec0ab7755f0ed6431905b800073f41a712b606ddde06ae41d8c4201074e1a0759c1ee7075c41dbb3b506eb80261cc415c8067dc019440c11e906e816a852c25cc82012666371c1a393ceddedc1b7ddb75319056ad7a428d8c41d2063067eb7d653a04a881b7f 0x10ab069d9cf8325482010953208041c30061c80075e41f286b707e00b7637041cbe070c01cb425da1ac50b41b64070a868518d51d8ca810854208040075f41b3707a539089c8ac818a9765070b40075f01b36079070b81b783245be529075b16d93f418aa84a963a054ac1cb9dca96590772a58641626527006532305aa4032807b88cc01b88c18e4bfca66000b87470440c1e2f53057f070f81f16e01be4076f41d665f5230232dc74319048d40070f84078a4b917a4bf819e42ff070e00101e2c0d7a1adc19e36f5070dc9941e24db8431904006bcdfd41e32070f40579d974319041c3706eec4c1b9402ff0652f663007de01c76071e01a6406781aa5b07cdc1bf2070c81cfe06ef01bba07b841e2f5fb641c20681cac3c8e060e06ec12f6a600ca744041be7061c43594133061dd6b19f8032a100167c070c81e3f013e0029d51410798504736f2780288cc1d7f2fa06062b066ec1c2d0cbf17a07a96ac1e2c5b3b7543190402f807ac8c80823100db87505d628071c01f2f0789d106fe12072901bfa066e01c2a07cac1f70068f01bea5f36a106ed01cf607e80bb81d60076a7fb2d86412212bb5e1f2d8e81082e5212e7ea0b4526075d1cb81bba078016b43b1d52015a475cb63a055ed9c81c27671078d002f15d8881c6a07ca41e212c1bf2301c7e066c81c2407c941f6a068d81be45ed) (cond (Nat.blt j 27) 0x41be25ae36b07c94dcc507ccdbc8ca98915d10d86b8467c3626f50a700974230559829c1c27070941f2c072fc1c6b23712b0b6426310a044a01b705bd077a08e41b6e36b0aa32e00207cc0c9d0cd885bbc3c01856acda01deb070a41b6b6e60b4235071a57bc00ef0606b65aa367077a81df9070c01b700b3071a17b8c06bf19d476780c18ba0639018be6646f307181bc92e99ac1d66070d12fc380214c820106a9c0076b01b2007cec1daa36567606bb1cc8cddba83b5e5a8077a01c665ec55ca01cf2073a01c620a9632804bdddbc32a5d2012ba0c97328041c3d63f4743fc501b756e0132001da6076a0606bd83a41b6a0ad071881f3b69ac1690fe4d841bac33853d5310791418be063b1c901cee070f81d8c820107b549632a04cad5a99a81d54f8f901c6adb5320905af8033d077bdba5794599ba01e41bfa06fe05c9ca97ac00e406d942a01c3d55aac357f3f433c3c206e9c1dd7b41ce95e5062e4033b077b438d46aa06a801c2e4f5076a95f81dbe06d9029c1c3c5e2070914d8250c420166b2418ad062dd8dd78c1c3306bc41de11b30dabc1d396e553076f070dc1d35061fc19ff6a6429310a040075fcce19a5af438110043102055e81dba06d8028c1c385be0854108040150844106ff94c1a901d7e0779c74ee6b36e04a86390af074d01c22072e12b59818b02b979c1ca2 (cond (Nat.blt j 28) 0x1c8eb94a041a38b43d51b04182107784007d9c1881cbe3bd07980018c844107494197d4740bb5d98c1b8197b0753108041ebf07bfc1e6d06ff018ea429f654319041837441ced13c87cb94a04ecc1eab078c0e203b2a1e016e676a07384457346f06ca41eb46e300c854405fd9e911a01860c8ed65a05cb41db1001db4071c81c707347a2069b99891981cbcc8ed95a05aff6550c641001e2507db14e01e642f3ca8d65b041eb156c076c01c6e071b1cc05c97a43fb29e01dc85319076e14c6413730ec854804078eb01f664683f07604b50eca72805df00079981ffb0098431041a642f507aa5742776325ca50c281424069b550d842c107688007e918065956ace98282907af81e7666c062cc1c7b070f41bfb00964270402590dc10a08c1eb207fdc1a3f0a8632804bbd13e7737421fca864905ca4c4281a86ed4b043f29ca01069c01cae076a10536410a0418ed729530a040383a01fe1065841bbd062ad518c4281562081eb35be062a01cae07ec4007de03981ba307efc218c42012cde401950c4106ff41bed0a75428041d508201009864304d068a02a190a010a8720805c9f72a18e41729540a041de406fc29f2e568100dbc1e2107ca4ddc3dc1a109d6c8506f9041ea073a0d945c8193006ef01bba06fc8da01c706333673661ab1c29d08201759420a04d9c1ce2003d0194190c4201 0x41fa30bf4757e5601c7410025508c1072c41caf0ba2fd0e1d985439042947c00065cc1e3b06d941c6f064f41f66072d5ca550681184078e00358c4c106c958e1ca504281077f0600196fb94ed3b0457fc07f001f2c0a741080419e8541630b041df7001be0424079b81ee74b4a7c954a069f2d96813762fd53d3f43f5c95ed3b0727b59681495b800b24200a0d81cf5071d41d750064310041aa606aa01f7507df41d68526431a040259480106ab82a594a0137507db82a91e802a59141729431a05bb58981fb7077c6a5bb4ec1516430a041e23729510a041aec00c075bc28730a8074bc3d41efa6b9241c3706495950c42410a1e01f2d064881bec077801bba531640b0420a0a818a51a30c1aaf069b5ea01a86d40078e8294192006ee8fcc1fad3ed7341a2db43109041aad066e41a6b07d912b91c1ae36e1d52410a23ed43a729531a069d7b52c1064f81cfe001ebe066dc2871076df550c4241431650b0418af07be0007dd41d640a1a0fac1e34079f41c10073b01d34066b01eef4a30ea6ae0664790a0981efb07498f00654350402594c01066c818f42b3072f01f31077b81afc843951b0429cc420107b9c1ee30cf84ede9f2e4e81073e4506a841de907406abc1980078e11e06a8cb64a072a3552c1cb6ed5b07b550c641001cb307ca01ba125dd1eb41a7b06bd51c41cf307cc01869)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x5ea826360a2d81c74071c01ea206189499d7e9065a9495c9038819a67c1ea0001ea5067d5ee818b9caeb95a0418315ad068061c01e7ecafeb5a06d53b4ec1011c01ef307c88282a9854219058d92e9fa41ea207a81ef01e6e7fa6607fb77a067b018ae07dac183c0b95200ba0b1075b1cf3ae7d96c1011b5ee43fc1eff0a09ceb81f6d0d8d12e1f9c47ba063a8183e079b08b9fe18f818aa6e7b8d954a04007e8c1eee0f5223073b01cea3380fc6f20a2b01c6a071981e78593001eb00fc46a07acc1efc0a0918c52d5f91edccc818e7079a41f6e7f563b4646e47750bb062a434a042f5b36e500fd9650568c0079e529cc996890e4007ab81de00f907d072072a01a019742a207f941f7f065d919c1eb007ca57076f028ba009842104ec81e73541b2106be41b7f066ac1cab072a41de107ed8b90029d4901301afa77062c4b04ea079d81d6257f0638b6d508641b9ed65a072fb59681b9fd65a061f2d528107a8e9f2d5281ebfd65a0431ffa8cb54a042b81f3d060b10b91ccbec00a57e8060a419b94ed07ce323ad5281001ea1281c7d071fd0e81ebd076bc28ad3a60799e14a4c6c10eb281cba072e0eca1f2e56810e907abc30a17ac06094192d4e94e80a56e7952d31b04f07988007fc19c01eb9323236e150e41dc85439047d43b214a010a43f8001e790a294df8036e50c107da41eb4 0x106ab81fef17d0054310041de10a4941ffa074fc1cab0a3d80150c48107cc8c5c1efa4741d38c413213a42afecb659041fe83a64fe4ad062dee1354ec106488fb004e6060c81f780a3c01eeb2c1ca30729c18b35770c1ca5064a42874074fc1ee9061ec19a7942d51b04a9818a2061c40062dc498187007f801a610019343e2069b138c1f751c28ed07ba0807ae01ca40a3bc1f2c078e01a3007ad8fa0ae4488206498c07c98a004ac3001b7c0e80a0cc007cbd2c2a72d92810fc13007ee41fbf068b0df4f913d418fa062b804be07dc0014c40410a39c1ee2842951b04192d3bb07ac41c7d0a3a01f250689c1a6307abcf8432a58a01467063f83e818f6078d81efe4abeb6fd5b04312312b0f73bb062a41fba4f084cb53a040062ac18a5ca9ed5b04186356884a953a0723ad928107ec404f8061a04a818a70176bf06da82825001c6d4a4001c6c5ea001c6b5bd001ef6060d0007bd508c007c896a0007c85cc4007bc56e4007bc54bc007bc0036e54c1001eec00db65504007ba9fe000a288026194c1001ee700db6350400a2801867001ee477400287e7e70028274b000282600532150400a090014c84c1004a81cb90669c2063f41c6d073fc1fb0001cb8066991dd0a02882b4dfc1df012907be81e019a407ebcac81ff54428ab7e30bf07bb8b0fca878042fc722e0095420041cf4232) (cond (Nat.blt j 32) 0x46062dc9a4282d07cb01dea077a028ef2ee43e115e1bd18d81e2e061e81aec1730c18ac0a1b4a07aba132e4e813a507eddfd19bd3c49b407f11c6f01e320112dccc18b407ca5d2594a813ef062c028e80a87408042830060906e8c7a50a5802838075f54a028e27f742c0096540047f8183207eb81e74749520a044672078b5d254ca81062902865749320a04df41ea5001ae2875b93b041e2307cbd498c42810070a0a1ff06c8477d520075ad2c450a0e019a5074de1ea596817b0074f01da600b6535041e2b079bc1f3d32a16406ebc1f2f0a1c01b1fc52b41bf507db41f29063ad2d41b40008754504283407fa001d5088107689c9019a0006b029204fa07ef0c0769c1ce5075941ced0659c197300b97550419b4066e0286f0a0a4283d07ff42831075e01d6800d5435041d71079841d6d0649440689c4bd58c1d7f56606eb57b0197d5b05655766650a19828b55683eca95ed3b059534c6c107c8404f507cf81d36073b828330a0c41fe507f87f54c82410b1067b450a2e8a0fc972804293ac96fd5b05fa7c964a040102c453f17c0079a0296c1a14ef07ce12804943e81e029340a0b4282b07efc01d8c9811460a5cc2864077944941e370a4a419fd07ff8193f0758c2ac19e738413687c964a042b81a3a07b80fcb25bb56c13ed6c00f62d3ac28a507df4484f0a3d41ef041d941ee0 (cond (Nat.blt j 33) 0x42f418360a3a4c962a04046d064ee1f2d4e812ac004242f81e2d073cc1cab07ff0b8c19b9067941efd07c9c1aed724061b81e3d072c40081af80060a6dc01829bc0060a6fc0181dfc0060a79401c28e30060a39001428e50040a39800c28e70020a7b0053d07fbc1fa61ef0a58cb0a5bc186e0610af073901d70078a802e5d4c1066d569c6072851d5aa01e2f2a4078ac407be5bd81b250a1f8283c47b069941f7b07d8c014c40c1662060e01e341fa6370659b72a5d6410a907ea41927007ac293f5391c186a061075b036a507980296b7419b25a4077a81feb0a0a401d4c801061841e656a50698419bb6f163466a078c401e90a4f54dc5061a019b0072f829697604bb4ae066f020a09c1d72075d81962065b82981fa60649001e810296873f15d8429e14ba0a4f14d818670668c2a0283c0053205041ee806b8818fa082929065b0186d07e90cbc707ca00534091e418a01e60a599cf419b906194298283a07df41ff6078945cc1c7707c9ccb81aa106dbc18ad0a28801e553307df1a0a0ec1d7e43b181e26075d01cf4073c019a4071e0282307b99cf0186b06b8002a1d4c17e307fa018f707dc50ec3974d53b04cad09cd85181ffd0f00075c42820066841ee306af418f50a1b81f2307b8729fb56c1065a9ff50c90c10f90bc01e055252e0a3a1ff42836060a8f062d5cdcac802a1d081 0x108183706cac182e2e9060d0eec19b7541ee9001809073b81ea606d981f62064b19a8d981a2201e7c189d201f616c49c1ce50a975380419fc06cd01cb21818b40fa07cd81cec07a901b640a4f4187207fb09ec1f3006c80182c060d19a01f018666ac749610a043061a8da4cb53a041c6816007df006c3dc1f33101f3b066fc307fa41ce907a841b61ecbf65b0559152e0017081f3b078f419f1072bc1b330166d812406ce81eee341ba0081879070b818ae0a3bc296b061c01e6e0167d570c12306ce41eed0a7a028f207b943d81f2f06c9d3ec29a407ba41c210a2e81e6f074fc1d3d0a3901ce30a4d81fe5062b4186b281923075060fc1cf12060b508f07cb41ae70cadd5841f292bd2a801a6c1f7e07db81c6806b9ae1f54ec184cb62a04ad14f82824071a0aeb21f58ec1015079a828bf074e8398183fa4cb92a04a071842ac1f79001d380a09c1e680a2f41d32065a0cd819b8984d51b041f7700d4c1d36062901e66072e81d30074d01afe060901af87fc7fb2b60658018213a8066925d358ac107ad4044a30b403e01b2e07b8829bd0a39c1eba0eb07c901afc0a5e41ebe06fd81f280ed203d81cfa073e01dbc0a08c1fba22f72b079901cb8061d41ab8079d81f22066d06c003b595410c193d0658c2e818f77f887a953a05ff4ac819a00083019a9079841cb506be5fdc19a7060c43))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x418ec077c01bec07cbae3b25681a7ec95a043ae1d201281d6f627001fcc3c1f81f53c001d4c9010a8a0293407c9c1c610a4f018a4064f829780a1c0282726f062b612594a81063981f2a07cb81ee41bb2231594b4c6c1fd65219041fe65ac12a0628c6ea93254a81001e0907726a0a1ac18e206be81de4068cb29f596c16e1063a4283f5b4074b418c3fa9d201072d29fb5968107f856d40084c800c1df5003071070a000828a201508006906b07db41cf907ac41b714c296a061fc8154a51e83073841f31079b41e6b429099d4c1796b9061e0bc55d400694845280095321041f2f0a306518c47807d8c0365d541072f81e68079a9107da81a262a507ce81b2a0a0f4183e062ac18360c197a3e2060ec0066065401f6906310a068941b3d3ca901f3906ca4283c07d9c49048c19eb067a41f3f181fab064ac3060f41b31062a81835060d018630c8753804197807cc018393e000e07d9448819e70860c0301f62073a96801e6a0018c188184c073c41ea906da4284207e9c192707d8c19e72c2962061dc1f657c666d06885ac418b90a507ca41f50842833061c1bad5b4ba4006206128b27f07cd01b24073c01ea806da01f64784a81ce8141a20062e02060c04060e01cfc0a000181f066281f63744a41ce71019ff06cdc1cb52418b70fd07ce41f610fe0678c19e527e07ccc1b23073c41973 0x4406ee82a3e0a8f01dfa077e15bc1f7c0a6cc1ca8072a9c0a5e76e1d4e4107dad6fe1f2d968133a001a02d42861075e4287b0a6c829e0062c418b2060c03061fdfd0577e5ef060f05a81d7f06cc56f5bd09b01f7b85cb73a0400b80a8dc1fa507ddcb9dd524cac1077e17b000b30b10a0f428770a29a1258ca81061e9fbc1fa007df17a979019f685cb63a0419e1266002a42bc2cc823a0a7841eb0079f01df2075e81cfe17206ec01bf4070e818aa062ac4fcb883076801b2606fe01eee07de81cfc067d81d6c0a0a018ae72c854962b0458000af0ac0ad0a80a90b107ab81d7806e801cfe062c81c3c0a6f41e7a0a58c1f36062a1d52d8ac1077bc5bcafdfa81bf113c062a01c710a6f9bc5cf6152d8ac1062a81d6807cb03b25d601081d697275f907dd41b23002902ac2b82a42a01d74079d81c6e36f56a07aa81b7c073e818ae077b01bee1396ee1418ba070e05b82822067c019b506bf81b220628c00a3682a82b570a70a82330a18c29b2341a0196a06e8c18b00075322042a330a59c29eb062b0293f07cc81c6c14db42f43895a13ea9f259681281ea7077a41d710759c183606fac1bf3136181a3f068f418b76eb84b971a0420759019ec6a6066c51061e80502e83aa1d2015fa3267286233e9fb2d6813c1b21066b804930a20a10a6c41e2206fd01dfe2419e8067881ffa6fe134) (cond (Nat.blt j 37) 0x10fa181f7d1bc070b429ac070d428f0077bc1c33064ac29e6ca4d62b04cf428eb065a8192f0e80a0d11a51ba9cb586c136e06398329c8201101a24067f41e36003d41dbf06abc28e8064b40103d43b83ccb0f907de06dc1c300a3ac1ef0078c01db81a806f981c380759068c1ca207cc81b6ca75d63b0418b3063d919419b5068a40081f7c0040a6a00141de0006078e40141ebe00407bdc00c6880082a2600a0e30e90ed3029e0066c8306390b07ba81eb6078b01a30741d380a5fc6b01c7407db8bf01b6000d6325040078201e439ca066c019fa0a6d42a2d081e6406a99cc89e4fa818f8061841ee407ac81e38072a81c340a69c18770070740ea0780e52419af067ec3f029bd17e068bf2a3b5ac13e8063d82a19520106a8c1e3f068e4035950c1fd654290418ea079f41a210f65f20fca7480400e20bd072c41be307e8c2a63001c43802f828a40a2cc29bb0818ba062ec19b4301839067d019f23c18a87fd7a75f8061941a2e07eb000b90e00e20be0a7a174028a3185bc18e84790ab07e841cab854932b041cae0a5d43e01f680b30c18b8062e4b062f17d81d7a07b801f60062f919e9325ca810a5a81a29073941ff9002f01a82fc2e428af0610a88c1eb606ef01caa078c001d5008107bf56cc297a064b41d71073e428272a20fc0f60f70649c1f69002e81a02ecb0a2b5f0a191232e (cond (Nat.blt j 38) 0x41f34079d81df4077c81fb2061c878c03b2dd01071941f733a2067f01bed06fac3a9d4a017fa0628818a57adc75d63b0400677c4ac4c028e00a48c19220a2c018fa84a962a041bed5ff07ff41f800650a298193d069d01920002f818c4b04b9f12d7019ee0a88ca069cd8e82920157dd5d51fc19650a7801a7f06f9c1ea107fec1c71065fcea4025c84c107db81e6c3b9068e86f018fb84cb92a0613258a81075a18882876002e9f12c644a980a7fc6069bc28ed07b636067a84065ed98419713a23a0069ec1be3071841fb90719caf87a41ff707ebc29e600db32304e901a3685c962a041fe51b75ff015744a581210b7077f029fc0c1a6c0a3a81e01975077b81ef8068d06d81a7243733807fd01be406ef818ef063d018f500c8754041a7701b5048c49160b5127077e829f1067941fa81e7341c3e3690a3d51245077b81dec070c828f70a3a01a32854972b04196d063c81972070e429e0062bc1f6106e96a1758ec1065b818f0954d62b04abc0120404843fc3e848d707e9078c1c3c0a3de9d758ac1070e428f0077d41c630c1eff0798418e31aea87d63b041f3c003f8480c065bd8d43b4196546e374002b0c0fc0ad0fb0fd066f4907e806fc1c360a7a45361079e029f2421564201c60060b02065b840ec07be91c81a2a063ac0078f41db91aa063a81f39471975d63b0400f80f9250 0x10020c5a83e03bc00c293c003181ffa0030a9d800c2a250030f507b9400c1ec1f3800207a06ca4007207913c1611650f316207658907f988941c7c064b01e3a0a4a86078b01c700a4d429264fc12e060066b028241419600c1be406ef019ae0669c1dfa549320a05fe81d690a1f400700f10f01630721c1ebc101b01a2107ad01e2a07f90282c07df8dc818ec00975420429fa066ac1c6f001b83b84f83bc1c02078a02931066a0507ae81a9207f888841c78064a01c7456d0a7ec1be0063a81f7c003b44f81b44f44dc3b05884f01d03b91101fe1220071dc1927078d42925071e429340a4b81eb9067f81c2f07284e07cf41e7f077f41dad1ec073ac1f7b06b06eec1bb5065a018fd00b752206931d4a812819682c1a24062b8007106a06b13d381ab014234b0a9a41f3a077e01fe2063b42bc18fc06c881c700649829f7001c04f01ac1aaf0a3a47b01e2307cac28e306a8c30a09cdac19ae4eab75d32b041ab007fd97b0013213606e13c0a3841bf5073ac1921068801ab1064a1cdd9a428210039c4d819f7081e2007aa82929065b801360e613806c13413506b5ff0a7a01aab548752a0418f6067d41ca407a990e48071e01864247142a63))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2203 : CC8.value h 2203 = h 8 9 11 := CC8.value_turn h 8 9 11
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 8 9 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2203]
      cases h 0 1 2 <;> cases h 8 9 11 <;> decide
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
