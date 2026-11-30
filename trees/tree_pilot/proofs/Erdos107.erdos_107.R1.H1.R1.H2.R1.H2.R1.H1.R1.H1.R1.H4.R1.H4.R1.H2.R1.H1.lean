import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,true)],[(1400,true)]]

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
  (cond (Nat.blt j 27) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x14c02a5d94101100a97630403c02a5d841001d003a1d841001c80361d8c1001c00361d841001b802a1d8c1001b002a1d841001a840098765040068000001f040261d8c1001b8036e5581001b0036e550101600cb95504006f00d875404006d00d875204006b00d875004006900a875404006700a8752040140361940100294025d94010028c184021d940101800db944040000008f04032e5141001e402e591c1001dc02e59141001d402e590c10040087645040000000f04021d90c100f008754604034021d5101001b401d9508100000033c100db93404006500b963504010021d4d8100000037c1008753404006100765360407c01d94c8101a00b96250406002e588c101900765220400a500732120400a300732100400a1006321204007f006321004007d005321404007b0053210040079004321404007700432120400750043210040000006f0402e580c10000000bc1007650204006f009320204006d005320404006b0053202040069005320004006700432040400650043202040066008310404006400731020400620063100040060005310404078014c408101c005310004068010c408101800431000405401c840c1013006210504044018840c100f005210504034014840c100b004210504024010840c1007004210104014600321030400c4003210104000000bf0400002bc1 (cond (Nat.blt j 2) 0x425cc8201009d821cc8201009d0258c8201009c81d8c8201009c0294c8201009b8254c8201009b0214c8201009a81d4c8201009a0210c8201009981d0c820100990150c8201006c021d442010098c364c4201009842a4c4201008fc360c4201008f42e0c4201008ec2a0c4201008e435cc4201008dc29cc4201008d425cc4201008cc21cc4201008c4258c4201008bc1d8c4201008b4354c4201008ac294c4201008a4254c42010089c214c4201008941d4c42010088c290c420100884250c4201007fc210c4201007f41d0c4201007ec190c4201007e4150c4201001c403fb7141001c803fb6d4100d00fdcb404006e00edba704006c00edba50401c0372e98100500dcba40400f900ecb950400f712b00dcb930400f512900dcb9104012700dba950400f100cba910407003b6e1c100484036e6101003fc036e608100400da984040000003f04032a6001003e0036e5d01003d8036e5c8100380032e5d41002f8032e5cc10028403261d41001fc02a61c4100000017c100edc63040000009f0403b6d8c100f00fcb650403403b2d94100b00ecb610403003f2594100a00fc9610402003b2594100480036e5841003f8290032e59410024000fb0a100cb9630400f900ba9620400f700ba9600400c02ea188101b0f300b98610406402a6184101900d97650405c0325d8410150eb00b9761040 0x401fe0dba9880401eb0dcba780401e90dcba580401e70dcb8580402ef0db98580401e30dcb7580401e30dc97580402e90db97580402ee0fe87580402ec0fd87580402ea0ed87580402e80dc87580402e60db87580402e40da87580402e20ba87580402a00ed865804027e0da86580402b50db98480401a90dcb7480402b10db97480401a70dc95480402ad0db95480402b20f875480402b00d875480402ae0a8754804017b0dcb8380402a30db98380401770dcb7380401770dc973804027d0db973804027b0db95380402a00f8753804027e0d8753804027c0a875380402730db943804027808754380402b8076543804026d0db982804026b0db97280401610dc95280402670db952804026c0d8752804026a0a875280401390dc942804023f0db9428040264087542804022208654280402a207654280402370db971804023c0d8751804023a0a87518040238087541804022f0db921804023408752180401f2086521804027207652180402be0a832180402bc08732180402ba0d532180402b808532180402b608432180402240d875080402220a875080401f90db94080401fe08754080401fc08753080401fa087520804023a07652080402a80db32080402a60d932080402a40a932080402a20e832080402a00d8320804027e0b8320804027c0a8320804027a0d73208040278)) (cond (Nat.blt j 4) 0x72e59424100d87fb71024100d8bfb6d024100d83b6e90241011acfc72e590241011a4fbf2e58c24100fb72e50c24100cd7b718824100d9bb2d8824101184f9f2e58824100f972e54824100f8f2e5c424100cafb7184241010e4eff2e58424100fa0e8a61d8424100ce32d94424100ee72e5042410129bfb08424101290bffb70842410128bf288424101283b2884241011fbb2484241011f0eb72e484241011eb2a484241011e3b5c84241011db2dc84241011d3a9c84241011cb29c84241011c2e5c84241011bbf9884241011b3b5884241011abf1884241011a3b18842410119b7188424101190bcb2d8842410118be988424101183a9884241010fb29884241010f0f9ee5884241010ebf1484241010e3b1484241010db2d484241010d329484241010caa5484241010c25d484241010bbd9484241010b399484241010ab19484241010a2994842410109bf108424101093b10842410108b2d084241010832908424100ffb2508424100ff2e508424100feaa508424100fe26108424100fda5d08424100fd3d908424100fcb9908424100fc31908424100fba9908424100fb3d508424100fab1508424100fa25508424100f9995084241007fc372ea20100c9c3f6e6201008b03faa6201008a83f6a6201008a03b6a6201008983f2a6201008903b2a620100888372a6201008803aea6201 (cond (Nat.blt j 5) 0x405a3529ecb96390404eb527cb97639040530cb8763904052eba87639040521cb975390404ffecb94390404fdcb974390405754fbcb964390405244be9876439040461fedca2904043ffedc629040460fedb62904043bedca62904043cedba62904046dfec9629040565feb96290405634e9fcb96290405614e7ecb96290404a94e5cb976290404eecb876290404ecba87629040429fedc5290404bdecb95290404bbcb97529040423edc65290405314b7cb965290403fffedc429040420edba4290404b1ecb94290404afcb97429040472c987429040428ecb64290405234a9cb964290403f1fedc3290403f2edba3290404a3ecb93290404a1cb973290404f947fcb9632904047dcb943290403e5fedc6190403e3edca6190404f1477ecb9619040439475cb9761904047ecb87619040471cb975190404e946fcb9651904046dcb974190403b5edc64190403e6ecb64190404e1467cb964190403affedc319040463ecb9319040461cb973190403a9edc63190403aaedb63190403b8ecb63190404b3439cb96319040437cb943190403b2cb6431904037dfedca0904037bfedc60904037cfedb609040377edca609040378edba6090403a9fec96090404a1feb960904047f425fcb960904047d423ecb96090403e5421cb9760904042acb87609040428ba87609040365edca5090404733f9 0x101ca886550281002e21258828101c91d64c828101c942ce164c428101c8dd64c428101c85524c428101bf14e0c828101bf1485d82c101be9085d82c101a99be085d9428101bd885d9028101bc94dcc828101bc1bc885cc828101bc551cc428101bb9085942c101bb1485902c101bad458c42810158ffb729a4101593fb6e9a41019bd7d7fb2e5a41015c94f7fb71da41016854fbfb6dda41014e7b729da41014ebb6e9da41016bffb25da41016b7fae5da41016ad79ff2e5da41016a5797b2e5da410169ffaa5da4101697b6a5da410168ff2a5da4101687b2a5da41015ff2ea5da4101793fb61da41017891ecb87690405e0fea87690405beeda87690405bceca87690405bafba87690405b8eba87690405b6cba876904010bf4015298024bf40252c8037261810082b20072e90063220053330043680034b30024b4016a15895f72e61da4101397fb7296410139bfb6e964101387fb719641012ffb729964101383b6e99641013c7fb259641017a7fae596410179d5b7f2e59641017955afb2e59641012cffb729241012c7fb719241012cbfb6d9241012b7b7299241012bbb6e99241012fffb259241016dd4f7f2e59241016d54efb2e59241013f54e72e5d92410158b2e1d9241015832a1d9241014faea1d9241014f13db261d9241014bf2e5d52410169d4b72e595241011d7fb718e41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101fae5aea4a81007a61ee98a8101f9e5ae94a81007961ee90a8101f8e5ae90a8101dca1daa4ac101caa1d258ac10078615258ac101c9a1ce58ac1006f614e58ac1006f210e58ac101d99c821da50ac1006e2125d4a81006de0e5d4a81006d60e594a81006c616590a81006c60e590a8101eb14dd94a8101ea90dd94a8101caee4f186c101e8dca6e5b086c101c9ee57086c10068e617086c101a82d97086c101c86e53086c1019f2d93086c101bf6e4f086c1019e2d8f086c101f918f0c868101f8a5ecc868101f821e8c868101ae21ce586c101ace18e586c1005b614e586c1005b210e586c101bd9ac21da486c10059e14e486c10059a10e486c1005960e5906810058e0e550681004fe165c8681004fa125c8681004f60e5c8681019fdda588681004de16588681004da12588681004d60e588681004ca12548681004c60e548681019d21e508681004ae16508681004ae0e50868101dd049e164c868101dc9d64c868101dc0492124c868101db9d24c868101db1524c868101da9ce4c868101be90dd9468101d9951cc868101bcd9e6e5b282c101d99887282c101d91887102c101d8a486982c101d81c86982c101cf9486982c101cf1086982c101ce9886942c101ce1886902c101cd83a2086582c101cd1c86582c101cc9486582c101cc1086582c101cb9c86502c101cb086594281 (cond (Nat.blt j 8) 0x10018a1b9c654a040062a8be61dae92c100bde1eea528100bd61ee992810018a4876a94b0400628a1db70ec10018a9a8db93a0400629e9f6e4e810018a587db93a0400628e976e4e810018a185db93a040061fdd76e4e8100187da4db93a040061ee136e4e8100187974db93a040061dd536e4e81001861b97c63b0402b9b87c63b040060f6e5718ec100183bb97c43b0402b187ca93a0402af87ca63a04006180abe1dae8ec100ab61eea4e8100aae1ee98e8100ab61525cec101fca1d258ec100aa615258ec10018347ee876943b0402a6849753a0402a4849653a0402a1859743a0407e6879643a04027d859643a040061e951d94e8101da36dbb0ac1001873b96ec2b040764db3ec2b04073fdcae62b0407f3cb9e62b040269c87e62b040269b87e62b040060861f6e4a8101ffdd76e4a8101ff5d36e4a810018617e7b96ca2b0407e5b95ca2b0407e3b94ca2b0407e1b93ca2b0407bfb97c62b040237b87c62b0407bbb95c62b040237985c62b0407b7b94c62b040234984c62b04022b874c62b0407b1b93c62b04072cb63c62b0407adb97c52b04006095eaee5b14ac101ea6e5314ac101e9ee5f10ac1007fee1f10ac101ff5e8ee5b10ac1007fe61710ac101dfee4f10ac101fdddf6e5b0cac101deee71d4a8101de6e7194a8101ddee7290a8101dd6e7190a8101bce5b190a81 0x40065aea5fb1ac10019b0d87ec6b040066b8ff6e1fb1ac10019aca87ec6b040067e4197fcb9ea6b040066a361fa9ac100193fa97dc6b04006692a1f71ac100193ba97db6b04006682a1f6dac100197e87dca6a040065f21f6a5a81001933065bee5f29ac10019783e7b87ca6b040062e3b6ff16c10019e3b96fc5b040062d3b6fd96c1001965cb9f65b040062c36ebb16c10018aedb6ec5b040062a772b996c10018aadbae65b040064ef2e7996c10018a6db7e65b040065aea36e5681001935b97cb5b040064cee5f296c10019ab064c6e5b296c100192fb97c65b040064b6e729d68100192bb9ca65a040061dbb6ff12c10019a1b96fc4b040061cbb6fd92c100e836ebd92c1001921cb9f64b040061b36ebb12c100186adb6ec4b040065d6e5bb12c1001863dcae64b040061936eb992c10018f5cb9e64b040060f771f992c100183edb5e64b040063ea1db712c10018f8876db4b0407f5a7dcb4a0407f387dcb4a040063ee9f6e52810018f987db94a040063de976e52810018f585db94a040063cdd76e5281001937062f6e5b2d2c1001935062eee5b292c10018b9b95ca4b040062dee5f192c100cbee1f192c10018b3b95c64b04032f985c64b040062bee5f152c1001927062b6e5b152c100c8e1f2a52810018a9b9ca74a0400629ee72992810018a5b9ca54a0400628ee71d5281)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1569064bd8d498c19655ab66fba5c64b046e02a1d0a010a8743805180295086013276fd437621a0404e14e9068e99a4183943b21fd569520db854804fb85c62b05bb404be4e700fd98405ecd994187d0076500059a83f659601068d018334350a8521805fb8182053c064898a14a95f83fb662010fec978043fb262012bd2a54820b96e51872019272331ad23f064d50013812d9fa9ff01a2f538063f98915e83fae6201065b43fb616010feb8580467a50b16e1547621a054dd886810a8541804192022cb85c64b048dc192d2007e27f40689f25d50241754963b065d7192c1759643a042a1502010649d7efb190c64185db64a041ec05a4d96ec4b041d9086016f6001976edbfcab0404a4dbfecaa0404a9edfb98a040064fbb7ea6281012976bae6281001929a8dcb7a040064a6a3725e81001a2fbadb97a040068b6a36e5e81011c6e32a5e81011bb72bf9ac1011c36ebf9ac1001971ec9fe6b040069a419efcb9fe6b040067e361ff9ac1001938edbfc6b040466dbafc6b0400659fb27f1ac1001a3feb9fc6b040065cfadff1ac100197143edb7fc6b0400668ee5ff1ac100192aedbfa6b040064efb27e9ac1001a33eb9fa6b040068c419b7cb9fa6b040067821ffb5a81010c36ffb1a810019bc87fec6a040063f36ebb1ac100193d063eb6dfb1ac100196fd97ec6b040065b6e5fb1ac1 0x42cdce5886810db753805c872ea58a41cb754290418a9543620b04031950010a96548043fb1520162b779063ac006ccced01e5dd1da1d0e58ac100c652506d0f18ac1b54c62b04c98186006ae4187e1ae2fe0db4308042a5d52010a972180550dd82c173000954320436d50e01954d72b041a7c001a3453600c9643053e616a5d28107e85a964a0436e14e01cba961906169d0e8144052752f5a9065bd9d55dd7ad8edabc1aa200ba872043f69d60120194a8419a3064d461f7ba8c64b0418018528018c2a10860173d73136db84c62b0436e10e0101481688196866e06027c065f81a796a8061e11e819c18665705e4441e586b65fe4a007d5ddc8c8804ff5a10659d9b49ec197d56f5e33251f5401e1dc5707c5fd001832067f43fb192010fbda7ec6b0419818267ee0a7610804029d91010a76428041b9b85dfc1977743961b0429d08601517c405204f62d5e0193e66424188197c0feda5804b253c4183b1c5067d03cf67fb1a8175f9a97658e81c9753290418f6013c41a6a679061a51ad8060dd5cc193963f5615b5449b4b065bc03b1914106921a997b91c01b477622f2013e13bc3fb2ea010feba88053a41a660fecb88059d018644664c18ac459e818320feba58055b4193363953b5af4d13819ea2c99c19691419036a106646b2ed0a8721804033d00c642505bd89c18064e004e7) (cond (Nat.blt j 12) 0x163eb97ec5b04af4196fec541090405e35eb5af665068adcc41c20069841a3b33f84a963a0612a5ce81122085410805ccba965904280d84906ed32e14c641ec65319041b7bba9c65b041a2084a953a05c841e80254c941069f418ac7e84fe12f065a036dd5201b75c62b0405b7639066e59ec1bf00689c19e9b85c63b040318c9417e3759621a0448c28405b306ae56d96e03992061dc1983a0a95400cb641042995f98d019fa72073a06006ead0060c14b818260084325042a5d0a0100b642604021d0d8127e06ddc19f2066b01a71063b018a006d739642a0436dd0a0106fc5ee94d1dd1ce9ce594a81074b7c654a04183a064a2dd7192c1069753961b0419f885a963a0616a50e81cba9609040250c9414ea001aa95a65a306df02d803f6e9410619950b7274076624067a9bc100fecb58043fb2d2015100094321050cba932905006788d00dba76043f69d2010780fda7380402a5d00100a97300445567a761a75a963a05d6a59281067a418f510074a963a041f81b405740a92666380a70fecb7804e3d045e8438d24dccd45418bd5976196637b10648c057257a06dac99021d086010074321072e1cca41066ceea7192c10a94218054e58c5bd403b69d41eda742905e0ac0854218040150c841cb853290419b83c2a5d0e010874308048d81a290629036dd0e01b74c62b06dd314ac1771 0x4735ac81860069c75e62b0578419e5018d81b3e6b8069f9e908241b3506ba8f281d157be5acf190a810839175805b0062e16f0369d0a017e1dafec7a043df1d7992c10638419af018c1ac81a7877e06ce01ae40da9638076bfb268106cb47342a01a36069f836ea120106b06ce41b7306d959f5bc5ed47da7fe6b045f01981866060e81834753962b0459003990941063f02e6e5f992c15a507a018a18c1aa81a707766ec7b06241681293a42fa12506a981a381641655a41671260618818364721271280189c1b2f06aedaa41a6f7750b00dba75805ba9eb80369d5010da7528055f836948601241f436ea16015fe16212337e2f4ba7c64b041a7f068c44f44f80369d10157c13f0da4218041839060b6e9318ac143a962a0436e90e01001b2306abc1a6b0688c5ac1835060a54ea58a81ba5c62b0436e94e01017dc4b19e41a3f76512a062bc3c41b3b0c3f36a7b1ac11ec0f2064e01fc05f55f812a1280ef5e90fda858043f6a1201072062dd6fd9d41a3b7616636b70a1441844905b0606d0a96438041a627a87326f02ec572537641a045b8187d0bf0618c19733f166b06ad02a594a010b057ab75c42b04197d016e801d90c810a70aecba964904dd0dc81a3c067d01a30067a84125ec6420905fe42a84ec192919b8d98c21d0820106dfc00764208054dd90a816c1c360a97538041924)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x44805a58ac59858c5d802270e101ab5ad41be972f06bd4b9c197122d34c065b48f59940372994106099d888f803aa5d417f300a960304fc97a81aee06aa036e08601ea9731906e329ca810679418a90d5e5ce98868106b8040018b3062b51b69cf98ac156eb8ca73a041abd01a88af003b2994172306a8fb298ca4106ef0196463a06ba1fb99abb2a58641eca965907b2a58241eca96490402ea5c810ba9738042ea5d2010ba9758041b3b2c706298390f801a760ee0ec1b136a101a260e10e01ed06bd86844d04d44a018fc5beca9e64b042ea50a010018bf5b9ca9e65b042ea54a01002fc4c40298848106a8c2e9d460106ad01ca9753a21b041c2f0018a672612d3e406ac8012e00a96230419307221ec064b3b2a58a41019a99c81b7007417f6ec06ac9ee1ae9cb85f43e03a83ac3fb2ce0106e841b716c906bf5c068e41b68062065a5d0681c29c38c1aad06ae4581a18032589c1061d818601a72819f412246c00b93210433391b94ccdc019084c106ca419a40f60fd0f3005d86f818b70741e2763019901b6a6e606ab1ec81b6c06be165c1b637580a3069c0196487a963a041a610a106dbc1ba90dba8380402a58d01068c5ac4032588c14360a96218060ea58a8173a962a041841bf6068cc36e9ce01061068a2e31d4e81ba7c62b05d146cc1a5fc0cd16e950f18ac10da72180419a4 (cond (Nat.blt j 15) 0x41926cb7e62b052c41a3706aa5ceea4a8173ba62a058bfb2e9824101c8dbe5c849948b85e85e469c8b1decccc1b612240b0070d42b418003fae9816c03b298c107700fea65043bc19f66ec06ed8981800eca910419b52a56ad06a061bc1823739060f41b002a590c143c63406ce01b25ce986c106d068c58a450c182f5b573a641a041b2c07001bc5be4cadffddcc1b39066060e4806da4928f8ee3190a813e02852624741e701bdc36e102010db8418058ed6d418a94b501bb1bd08b6e329d68176d06cccc9418018337f9b84c63b06e329d28106d85d0e986c11068c032106184196b621375b8ca42a0402ff6f777b060fda17517c74a652a05d5298ac17b106a9c1a2d3bf9950241543a60b04ca6e329528101afdb9cbe403fb2901782dc1c9cb9e88186600fea9305a85100fba97041b70182c02ec19fa0fa3ae7fb5e81386c85b8eac8b44b05d58dc5c85bc68806e42f406e06fa88981970387136a3b1ac1ba9ec6b0419b61ec6b401addafc3e46bc4cc1b6b72777b0b00ab0b60f5072c15c4a1b73a916a12a06bec1ab57fd17612d06de819e1066a418e51e01a0173b8c654a045cc3b45981d255fc065984cc1a32068d04c418a412e06c99d4e506c117501ad1af1a801b68724778060f002a5cc810da97380419f00fea738042f003b69dc10a90a40af0ee85a973a04698237f162221 0x106db478da739421a041864071948b4197c0668018f206af9ac0025d90c173d0d8721804361d0e0153f27527242b6c1a31067f69ced8ac1a87b62b047bc1a67dafcb8a040729068e5f9402150d010fd854804ae8bfc1a7701ec1c981aa206ea1e801b621ba41ce548681060b41a710096540046d8d06bc1ce590681061fc1821220065cc1befec9731905ef81ba6062b01a320708c021d4c0106a947fc1ca32e90da853804e0689019f0a85b64b07b2dd4a41a75b62b047c8369d4e01754962b076bf2de8106a885985a84b63b041baf0018ba066e99f0fa01ab20018b9065fd9e4e841aa9001864543961b079950c64106980df80067d41861ecba96907b2e9da4173a961a043cc0070cdeac1b2d3357ed6ef069ac1b711ec0658cd76906cac68c8067b4032a59c1067f81bef6fc067d8183c062c01c3600ba96504032e988185ba63a0403b2e94106de02d06841ab61e875ba62a0406e806fa418aa069d99a0906990cb9f981bb010ae8ae0306da81b241e5064f0cb7ca62a041a3f01b9819f67a206c90cb1f901834073911e85f44074f4193a06cd85c4006ed456e5067d5e841b2332b7e3060cc40738d1c45f01d3c06cd45c188c1939064ac02a4c94100a6325052d51c41aad061ed8d4006ec80372a54106ed41bab6e106f8818a3069bd98436dc8601068f0c99ef81b6206bf06f41934)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x14650c9741ac1aa32a1dafeb8a04076506ab418b3069d4182106ad4be01c212ac65dcc1a6d0618c1ae717906eac1f81a6306d85bcc1c7a06ca47c019b11616ea4e817ee06a881a3487a964a041c8007b06980192476206bc1b881a727707fe0618018b0071dc5075818d05d87e41be0076a41db906da01bb21ed6a0066c819ae06292a4f18ac14b54b34f3502069fc1a3113d07001df802ea1dc15418c1a7b279580073981dc1a3c73e070fc192006bb1af81fc1a6e06a981aba06c81fa1076c7fa060f018ac071cc1be006de8e23b1f00638019ae066a819cf061c88066902814c01ab606ca019780a1070c1917206e912d8ba4206ab912f106fe8a9525702a62a343c06c069881a2e4d4222069e95001c2d73d06bfcd062fd2d41c3e063fc1aeb6bd07e07f06ae4e061c4183b23a066b41c29701c6000dc976041aa47f8062ab63f2de8143bd87e62b0542282af4f4072f0c881bf60682a1068f81a2a0dc74380451b1d398ac11868c594006ee5cdc1ab37e106dcc7a41808061ac1a418352340669c1af91c18b90708d60699c1a7f070e1fcc18a5329485ac1b7d4af3d3c41bf327e231190dc894acbb2dd0a41072e0bf81901a3a0689a9d2d8ac1a85b93b04369d0e0117e680072e9cc81a7a06281fb81a62060c0190c90d16606de01af406ed0025cc441062cd2a494eb06fb49e01aad7bb 0x41c6e0a85a685b421a04be01aeddafec8a072d398ac10a32e94a95e12f700800cba85041d31073dc07ea081b81ab00680e32007ab06c9c1835077902d0623d56f06dfc00f0060d1ee1ea81b260693a0062061074b1600cba80041a790feca8807f2e9da410c1de00b00064325048e15a81b7a01e941b21060bc3062e4186b475076070e41c27fe64319055a007a307290036e9c010bb06a801ab206ba81b307fc060b0183e062801ba24a2eca9409049bdd2594a810aa06db0025d48410629c1aeb07c20ccbf9950e410a906e802e9d5201223cb7e65b041c3473075a962a041ae1eca9319042a5d2ea4e8101de01aa806b81e981aa0061d818e6070d01b202bf07e06626d74a962a0616ea52810a501ecddd4d30d841c76064dc1b236f50b6060c41bf9063fc1aa506af41af17ef7ff061cc18e35ea1ed8ec17aa06fd81bb00bb2710722282260679019ba063c01f81f41a4039949410b55651a8a87b64b041b3e1203fc06baa9d6e4ac146123fa74e62b041abcb73e62b044dafeb7a04369d52016cc809cc1bbb006e06dc1d2a16e52c1070849801dc1c41af300192c76a06be1ba81a7a061a01b302bf1f5562066c14f007a7064adda41af76e9069e41ab17f3060941867062dc1c7e06d941b2d06bf41ab971d65882811f3759642a04be81963066cc19ad0700708c5f14f4ab90ddb5792af) (cond (Nat.blt j 19) 0x41c2206fa01c7e06a9819a021ad01e67071981e795bc067a1ee0d074cffb18ca4100ec655045feb63290403298cc1fec5209047ddc958bc516910c8c60ff061a41ae706be4700183c062e81c3e4ac064801be206a800194c9415b506785ec418b3070d51ac1e76069941a6b344cd95fb3216fb075ac59c2a10420100a96530612e98e810fa061901ae206bd32ea5d64100183737642a43084d973a04a00183550dd018b62f4073bc1e39070f01c38079ac21d0420172f749621a040258c8010096327041e6d079ac1a3a068c0df402d8c941d93e62b041b3a06ce09b81c3a3b40feda880480fed84805590036a108167f5f95e90ed262fec6109041a2e06ad08b56d2136a4e81435cba9319041a3806b924ee98a813bd01ec363b2de81d8eb97a04ff8197c060d3fb188241789901ba90698dcffae7d96c106db80482001caa0758803fb2d0100fecb6041926062d818740618818327e67b83ae070f02a81cbb06cd01b2006ba0196207d38dcc18f234b06aa0406f3a4065067070e81bf42a62b50a926c068a019fe063b03882901996a81ba446206806c901b432be07098dac371d520106b1bf1e4001f82901fc78c028b065dded41b63735061c41c39064fc1ae506bf5f8c1abd062cc1923073a81d6606ec41b7906cdc1b250a806e260751960b069d6d8ec1366066bc19ff067e436144201 0x4d8c021d0d01077ac1ceb06206ae41aaf7c1d6a06fdc1bb14353631428d90c1b6d135137daecb7a04eacd8c1ab4001d6836174ba62a041bf40097421041bad06f841ee8069ac1ab50074326041cfc40f0e50f2372e9d0a410ed541d35a94b62b07faea5a4127a264d8eba7a04fac42a9da9e65b041aab73a952a059b19a15881baa33316a1ba06f9800da943806176a52813301b706f8c59c36a55201a95b62b04af0a06b8c060498032e9d4137a33206a8c00659018ac1b114490006ec72e99464106299ce59468106cd418a92b3daeb97a042f0480007ad01a3706a9c1aa57ab4a3479621067ecef18cd3954d41bb70b232613706ee44f41b7d4eb63106af50e548681001b3107ac81a354650628419e9069ec6a98f4ca82f41bb506e9c1b3b4b7943a60b05d6ea528173ba52a041bb47a213812806de18d80061c81c4ec41d304a14e1064d41961070c41bf718025d0c8106ad1190606ec3fb190a41069d536373242fb7630728c706be4be81b2b0608491a428b300061bc1ce006e3ae325738439621a041ba3072841bad074b11f52f41931062f4193d070b41bf3070a4365d0e0106ac365fb16c13ffb150241320660a8b743a04bd41af3ba9c54b041b247fa0ba7438045f29d314ac1feca6590767b29e81001863063401b6500975450418ba472063812c8192606db01c3c077e81c64))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1ca64319041aecd7eca6a04007aec1aee7b06fe06ab01a6207ca41d3c0d76108059975dbb0ec100ec325041ae176f77b0a9610805d6584281074941caf00a9323041972067c01ba006ec8ebc006607a881965070ac33ac7bf33a074c41efe073fc1eab0085303041f270018f406407a806cd0a5cb4f403cc187d43307cc01ebe06bf4c06bccd06acc1a39381a2b665075941cf92c1efe074bc1d2b074a41eab00a753104d8c1f23073f1d65086813c7078f85f8361c42014c23f4796b01a38002781be5001eb9068d19801cf413716606de17778481c2e4b44a806be81af24ee8f18ac15efd7eba3a0419805a587d943a0540018ea07ad01a2f63b073bc01908401068800190848106bc402d9094107c8c1aa6079cc698ff0193606ff1c8001d084810d7421805091dc05bf65398ac13aa1f652c112b13a0b60c5bd5f0c6aa67e06ba19b0b953b81841af26e52e98a8106df52c4006da81eab068998c81ce6079b49070815e96800361cd010fed758041ceed7eb94a0528d1dc1ae906b8650e98ac167e5be06fa9600ba832075fae928183a421a04ad00076d81ae2943b62b059fd9cc1abd6612ba06dbd61a4401ae706dcdb9d29c00b6061801bf406eb0f942a1cc2012a30074302041cb00cee297650e8156f069940daecb8a050bd9cd1ac1ab5002c0183a078d8ce10941b81d2213e3e5 (cond (Nat.blt j 22) 0x41c6e0ba654805efd946882c10097511041d6f001f2306cd9d981da0075e81efc6819e207dd41c66075b8025d44c1060ecb3ae0b57fb07de01db913100974130470fed748042900361d08167a0c1aa6076819a00370c94106ca5f85eddef41c655ff062b41cfb00193f67813e47e4ab74d963a041cf9101b257bf7b5062ac1c6300193d13c47c4c1852a41cf80719a1f658e81d96ec2b041b227bc7b2062a01c6000193a064dc1d7507bc4f07da81d63069060c41d71068075bc4e51e4407c40e7802a1cd4100a983105aa41c2d075941da9452d5ee41ed0ec1aff069fc2953001937064d81ee107bb84d91d81ea566a00db852045076adaa615364ec1854ba3b041ae3069e764fb0ac107cfc1d7206be9ea1ed1c6c1d60073a9d066b81a2c06ef01bee3eb00193207af97c41ee96656e972d131471069e5a9dd7650e81075c0c069d81af875d963a04032884c17b27b0074f0187a2e622507398aec02a5084117406edcf981be9067e419bd62d6314a03daac0064b41e6e075a01ee40075313041f3c074d5b0608c1d6112b46bd7eb93a04f0097633059ec035d8d01075e8035d0d0106b069bc4072fc1bfd061cea3650e817a8d94ec2b041aed019d81d7607ae9af0aea1ea50e812b000a942304306ef8eec1bac065b85ad1dc1a6cba9642905a840067b019b0620624475067d99f990e886c1 0x1068f19e81e2c06c81cb81df806bf8806e881ba049300ec62505cf41f82a43e844c1c237fb553fce841dff077ee17658e814bc4fb4ba5b05345498c1cac87a942a040529141a22067e99935dbb12c1077dc1c7d074c6975d8e810e24b6144072a00214994d908681067f819f607f841df4071e81dba0e00c1d680729818fcdaec98a0418314b36bf01ad019fa181c38001af5723077b41af307ca86b41bbf07cf019ff009652404019484c1074c5e9c1f63073a41ce70779c1ee753117f4a826a2c1aa110031084c12354ff6b0067db2ea50a41070cc007d9c1b7a7a406dc81b7000dc4250403b109416364fb0094213041bf175a942a06a5ad0ac1da9ec4b04db00066886853848e508d0e81c3fa75b64b04182006ba81b680d96438041980065fddc8e074901d2806ec05f92f81cb4068e019e4069893cc1a74352d4025d0c01072f491190f086c112e6fc57007790365d4e014e3001ebc06eb01a344e1078e4025d89c16613e942b6f5cba9729041de007089380025d4c81a8b753a041cae076a998818320019761754b5072dc365d5201355a19cbfb194a4101d98031484c1073dc1ca7068d41a2b07cc01b630609401d8c4017f406ca01ba207e941de6077881de06e0009743505b9cea001d4c5c14b64b5517620a041db3009754006a56d8ec1071c42a5442017e201efc8bd50d886c1)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x156f0aafeca629057e878c1ce21b8066e29d7192c10ba7538040073b41a7b0798c1b6906af425d08201007542605ba5a0a61b37a15f5079a429d5a40068881c320693b3073a81a78079801b6663006ae81f2a07be42882b5907fc54dc48c1b6a1b56e806bc25ee992810a4ec6432905299480036e99415f387d964a04e072e158050feda7806a5ed92c11fb5780da9758041be1073bdd0019f9067c1fd01aae073a003b66101079c41e6ffed962904d57006aa81ab2068f98a14b4a91b832e1d0a41141dc3e01ebf190c6416f806ef16a81cb0096d01cbe001d41d6106adc4181f66073a43b69d601570001ae7669566070e40264a7d964a04e893c40076901fe806dd01cbe5742403b6a1010019e407eac1bbe062801d6a0076510041cbb07cd81f3806a841b31078ac196f069947d018e10fb7f2e281001b2f078a41a61072cc1f7d1e912c0ee001e3e07ff54d5cf01cb242106a894bc007b9c3c01e7307fd0ecc1b773fe001cb607e941bb87e806fe01e720ee201ffb078f01e36d84ec3b0436104201101c6e3b047d84a921a0436a59201200073ac1f2c069fc1a3d528078843615060106c99cd0006fc41b290c36a59601477071a01a7c2274f526c001befeda9629076a7b0ac12337f32694f2001eb807bf019bb07ddc6e81a6c4fa06207de41bac009721305ed41beb3720096424041f3a 0x106bc8ffc1af0067d01aac06c801f250ee0a0941c380ae061881afc071e15f41bd3e81a2c00cb7450450eda858059a95cd5e61f6d928106eb5f8c1b395b8072ac1caf6b987db42a04000eda8504d074d81a34001fa107cf5fdc1ae7073dcfe01ae906bd439c1f6f6632c1cf15b5301cfb4f8001fff06ba819ec074a01ab6079f81aa406be01efd060e81c700b5063896cc1b347c50690ed9758065f6d8e81079dadcf086c1255c84001f387f2281ae2073c8fcc1ae4074901af406bc01c6c7ba46107a8bf2a58a415a15af46c073d58f53c81ceb18007de81f367f006b801cf007fe41ae43f106b881aee0e000b6435065f6d92810bb4e81e763afca9729041ce71b45abedfcbaa052fc1cf0001cfd06aac1e7306de41ea306c7ab47300b753504007dcc1a32481be907a201c633e4073ec1aa9079c41b77078ac1aeb0b91d5c48c43e01bf93c1b2118307a841a9ea4025d50810bd578074d98901e761f0772001a30068b00261d04122e56e071801cf806ba0663e07e9428c1fed0708018e65650b34791e34e0009743405ea46f81e6907cf41e75075b42c0ee95d42e41ce92019bf1ea289001a2d07db81cf6070f82d0025d490107406f8c019080c156a22a2c3c41bf2201afa3bd06b9029d88601639069bc1fa007e079f402590c817a87a642f434075a0025d0d81079bc1e633b41bc0b3) (cond (Nat.blt j 26) 0x1641a20b041dbf539410a04006a986301d610a0f41ee1641dbb330062cc5e41b717a55fa06dec1fa543206cd41f6053d07784a957942864071dc183d061e41cb7071bc1c6d00dca250403b1494116a074edabdafc49418b51a675ba64a041de42c4ec1da640032a55c106da41cbb078a4006a854076d8283807af0025cc4c10a0e81ebf06f941da127f06cc56fc1ef107bbc32747b784d963a0419201650719800a0e01e77076e59df63b25e8123c974c63b0400a0c81eb6381db0325076e03b57bc1b7010ce41d7c0a0e41c6c072b1d0e486c13210f90a0981dbb521543921b044c41d7e1402c1db55fd26b0a0bc1eb3076b49dc1b29220daec97a05ff25cf086c1070f40069d48076c97e89a0282c07ac01db0076a89d16d040a0dc1b3c1fc0d96548054c04e94b01c3b074c418efa7b654a04007ee81865078c41df7070ac8d41ca974a952a06a5ad4ac1da9ec5b059f0007ebc9b45061841c7f0f506c9c1b3106af5ae41aeb6b76bd078b41df3076ec1ffa0778c28252310729c1ca50798c8b8187f973b52b048ddaa01ebc074a168ea5ed4ac14fd73b974b52b041cee4f2001a6a061941d3306abc25a9656f01b3f72d07dcd6f83bc1cb3072dc2c0187f07495ba40074c81ae007aa01bae06c881c7a2c1c32294b51ec1c16c2a5b70ac107abd2e420a0001fa807d9083e407bc90f42827 0x1070c028b70064321041be507dc428a4072dc1e41de706d2c1f2907cb428f62e506ddd4dd1f52f02a14420107bc8637232d076e82072b01966064f9fd04d97a00441ec812a06ee58c81c2d0a2881cb5241f2700543130402950d010a2881867061958fe976d92815e4001fbd341dc412606ed58b81c290a1f81cb1141f27065dc60a3c01ee92bf06dc51e028a0081ca71290618dae58c58900065825d7086c17ef062622001d0287b072b8a753921b041f23065cc02150d8106e076f018828eb07b9071ea066c8ae81b6c061c81fba075d818e846706da86b802a4c84106e941bb37b90608d8b81eb306ebd8a031bb1bc07294032a5941075b0006adcade16e992817ba1a23645fb6b06c9da5d718ec10020a1cc1ca6062c01ce6130467073f830fb778075c01d22734063a8006ad419c1de90a1c81ca5062bc1ce550412f466073f41cfb0096426041e26062f9cd96ede91dd97d81d36074801e28063a049baebf12c1075ac006ac510a1a01eec064077981e2c2b05f0061a018a407389707ec01d6c43d06d80c160078e81b782380c1df2169168785a89a65c21b046001aaf06198a1a106207790286607ba8f541d6a339062f06881b7a7ae62306e90d981fae43b06cf81f69566079b0ab97b8198025d50c123b3250e886c11aea64c21b041deb12dd9eca6a041928feca42907fb28824176e))))) (cond (Nat.blt j 40) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41c6e52b06fe84d19e7b7ee5e81075ac1d6f31de5d76d0a8101006edce0bb0ee076cc03c1aae0b80a2fc1cf207da01996e0e06b983b614e010a3801bab06ed41d310db64280466704b11d6b485b8002d41b6d078cc28bc073bcaf01d2f063fcc06fd4b060941f3d0718c4d829419b1543761b0418f806f99eb028bd06ea01aaa06ec85cc1972066819c61f6d8e8106fc41f373b3065ec36d90e0175db64a042dc5f98b99fc407d855a96c43b5d4e01568edfcb7a040141bac3a9081da00e33b20b30018f7101bed0dff41f35070ec28b606e841ae9081ff75670f94ec0018ac0c1b7c076b02f16b59a81db0002074941dfd1280fc12c001d24242077f049c4ac00a90a2c01ce37d70a4881efb2f11c1cb9541ba30a507cd41fb42d9dcb941f06bc1969077dc80a4981f6506ddc1d904201065c01f66067a01f3807ead307bf81a3c068fbb6a4ca411fa0db750804369d420107aa5bec5b9d52e8ec1076a81be65a5076a0007fa41aec081f3b618ac28c28aa072f4197f073f52904d418711b21a817c070c44901b81df52e06e5001aeb0a20a2a41cbc6100a3ec1ef4067881f2e07cc81f81dec2ea06df18a819a207244f13106f818e41c341568c1d743a61c2072c86e4807bd81de0303f400658c366f3320da850804dd81a322c0079fc1dbd068cc4e419695eb7f701407e2c4b41bbc635 (cond (Nat.blt j 29) 0x10688c19fb66c0759c193587db62a045b01e2c6b6001ae95ef00b974705da81ae0077c81af207fe57b018b606be81fa26b0077d81afe127077b1cf81c3e06f901b7206d8add3186c15ee060dd4e5d06810974218041e6f076fc182307ab42a550a015a6a9db75a040141b3300986210400c287400976230400758819327c1c280f278183807dc01c762c28bd079c8a1794e35b818556707e807a57b41c60081a32070817880281e710a3b81d21141931781c2774183707dbc1c75115981f7f0b8078d42878075847a17b01bf707ae41d670a2f091784e25b70648c1d6376374db52a05d901e300b6303b5d0e010028ed6c1bb808282e1301c1e38736681af206f893e030ec0028ec681bb7181e37735079b4192d0708d9060cc1f6b063fc1beb0e306f841d3d60b076d43e01cf5076f43b6a12011ba066baa5b716c107abcfacf06fb41f7907d941e3f1e22b1a8b654a0419a4002079f41923581bf155edc1bfd7f967c076ac00a1a01928541bfe50182e07d981c6c064881bf07b606bb028e706ec82f86b828e5073e05b81bbc074e04fc1b762e50ae281cf018282812a095e13f439838dab18d58ec391ef01c70062981bfc67b075b81d7277c0e5002820241cef141d370a2d01b7717a17b07aac2f41b750649d406ff53060b41f65071ac4f8192106fbded428e4073dc1f6d06b18032d9141 0x10074325041af63c19f4076b002d9494106f9d6b41ceb0a1832dd0c641072a819e207fe9d81cd1cf1be836d9520100eb742041e780ed84380428b784db62a07b5ff1ac1671a8db64a044dd99d8a5536d8a81158f81f83b550e0100e75450403b5d581001be57e507adc701e901afa078b01fee06ca81b2c6f2161079c028b2feda769055b15b4206ccc1b376e9078bc006306ca84fd3c036a5d20107ff45195b4286456e075d55b007a006bd81e2806ca01bb6581838071801860284f4818306f81f801eb2c6543190407c1b2613b07fa01b246ec079901b624ec07fe95941be607eb81cb406ed05d9687fb6a5a41edafc9b054996f8283f07db01d7057e67d03f2a5d24106cb9b801e260001d9500107b8828f5077b17c003418370a4e03081deb07afc05c1bbe07d80c060b81de41c1b7e077e1da81fe6078881fa6072b01bac077b8607af01bb657957807d9818e60a3a81cf457306e801abe5205b862c075c14f4193e06ce85d99d5b80b078d80060b41b7d077ddda41c3506eadae97b599c1c3b0a3c81bb557800a9752054dd0868117207eac18e3072b45c29f6d92816f6012077ac1e211c182906de41df37650a0801aef5f50fd06ee41f3b06e9c1dbf077a41dad0064327041eb600b4325041baf5725710a4f81f3f07cec2972062fea16d0ec1a5b643a041ceb0fa07a06ddc1ab5763)) (cond (Nat.blt j 31) 0x41d6d002dcc07bf029b7068a002150c410a5ec282167c077bc1fbb543962b041eea0a4b41ee66a400754330429700054325041b6e46406dc19d968819a6062d11e18b81dfa1c666a46d066a81f22141e22439652a05d3194a8106fc81be80ea74dc62a042cc07f87f60e80b10b2001e6506cf41d6362b759f9f062ec1d2d07cc429b406bec0671664079901b3c62b075881e2062a002b02a829ac06da4287c0a1e81d3907395fac1b61079cd806c67b65bc9c681a2d06cbc1a01e6d1999c30668d9f0407bec182b0e0439752a057e97ec00a80aa0a6a81a99e4287a7e906cfc1e715976f0074dd806cb41981e6b077841dbd7bd54006ee029c2a41b660a1dc1a5907be802dd514131a808079841d350a6a1606cad9dc28787e706cf41e6f5156ee064079a6a76dd28166206db819f86ae065d8197e07bd90e5c8681076b45664a85b74b045c6a36dd2816a984db72a05aa561e9001b3f1d9d1a20006ec01fc28429a10616700a1c5f801b36079a0d39b9c1d2e3c1b24742830079b01a2206da01cba0a1bc19f26a806cf81b74301db4065c19c5d0f18ac16757ff0769d9d02a5d4a0100b7525042c8036dd50167511536dca8166e53b7f2d681001e6506db5afd8e2e971d2c167500ba850055f81e69ba8c74b059f59f000740760a5d966650a199ed41b2b078f4032a5dc1ca7431905ae81d21 (cond (Nat.blt j 32) 0x1470edfba8a0400f67b906b0c1e2f33f3600a7d81f276e50a4f478c2adab43e5d0020a9841de407bb81ab467512607d801bea003d01eed07ce59a01aed6ba0a0b42a2c0a0fc2a363300a6e400f3072b01a01f38601f66071d1707d901eec501a600a0f9ae42a3f078b01e2606cb01b2a0778828f57b6076a81d6e07ae803f2a54177707af420a8c19c81f3d0a4e429c4a9a12907e9ccf01ba366d076bc00ef0f17b40a3b428f30076320041941f35068f4283b6b6078a4fc4025cc8c13ef5029ef07c81af81ee80a8c41fbc0a8fd7b01ffe4b185db63a0436148601259a0cdc1e7a063a8d07bb21f7192817307a1141ead060a403fb69411e7ea9fc6b05a919b43aa50a0106cd800aca9db64a046cd2c99a216a50a81079fc1b33669001da2101ee40b9062901b6c72377a0c2a6a5b712c11b0665001ea4060806fd7fc076bedfc98a041868067b81e38003801bf006f9d507ae429e0068c429b407f9429a763a06da42a2207fe41ae76343bf077e41df33e10a2f1e8c3d41ebf47c1f9769226067a7b67f1ac1070d818b81fe079b036590a01001fae63a068d829ef07f881b3c0a68800bc0a6f1107bb5aac1f21068b492870a5e01ef50a68429230a09c1fe16a2077d46077cc1def77f0710bf0ed754805d36d8a8175db62a059c01f6e079c01e6c0dc65480418b9078ad8cd8d41b67 0x41e240a59802a591016e506fad8d98ec8c09c88800369d0c11216b5ed7f64b041db10a2a42a386b206df45a81fe7160004c429780a791507607e881fb407e8018fa0648018f831dc420a589291b881be86e826f633518e08b40130501d41fa10a8c02941f616ff1428bf26e00eda74041efa2bf13207bf086b206df1b9819f40ed751805d6a48681078b8012c0a8b01a7d6a60a0c428770a107cf5bedbb90641e6507107df41be96ef0ef19b8dbc13841f2107be4312fed7fa6b045901e662cdfcfa0012a07f5c1e634bf07bdce06f9c2a2a07cedbe5bb41f6f07174da92a05feaea718ac10798cf8ceb001270096420041b73241b3b22207685aa41eed07bc7f2a582417aa004908079441e3d0a8901f356f307bf41f7b0a2ac1bbd0a2b4297e07ec41fa107c8d3841e714a77af069b5876400fa9670418fc078f81ef426985ba62a041dab06ee41b6b07bb52f85361733067e418e90ff2ea5a4107bb81eba4ee4e023f07c98dfc01200a9b01def0a29c1bb90a2a61ea58a81181f2423d37d001da707a9c1b6b062ac1fa1001c8a081e30001c2c0fc071241b33075dc1ee3078d4a3653663640758c1ef506107db53adae82a68077ac1f6f071f429fc07cb5bac28fe7bf77d2de841ee7202a3c0a0d4707bed2e48d41a6579cb48f440e000da963048e5d6a586810028be26b07bfaea7f1ac1))) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x41bbd2610a9e81df3006a86841df20a0a02a7906ef801720e707f0aaf81e610b707f8c2a7207e8dd841f6b070bc193b06585ed8182723e7720a3a5bc9ce46a9bc46ac01715280ca7438041fa100a9741041f01ea872d7a072a06ae1ccc1a667b300cba7704fc0193b0608c1f2723a0ed852806a16d8ac1003801f640b007ef07b81bc2a6b07ec029fe25eac196607ec8296f0680780a3c8e079e9b069883539421a04ea42aaa0a28c00a5b429fc0662c1b42a690be07eb877a907e077981fe0236077a02a6f06ec8183a0760a3c0c079e190a7d5ce81a600aaf41ee407bc81ef8063c8197c87db43a048d81bffb41c60b04286c7a587dba4a0690ed06c17fa4ec4bd304a01efe87da94a0430129daf819f00a080000fa6430403f190c1065cdbe81bf707cac013f0b407ed818c1b028e600fec67041e6d0a58829f16ce068d4f8c2a3e0a7a9cbc1d6f07dbdcb41fa306abde89ae1bd5fcc28a90a18c2ab207ae41b6d5256b9fc64109041ee607bb0180196406fc81f244e600a94300480c3fc8e0fa9bdb2a7d92c107c99f8000af07ccc1fc1fab1bd064d41fb50638c28e92260eda438041f2400da7410470d8fdbc9891cea50a81002ac18c2aa2078941ec1fa707cbc1f2307bbcb984a09d028ad1246b6076d45b82a3c16406e841feb002a81f2e07a07e986e0193007ec018be0a7a01882aa1 (cond (Nat.blt j 35) 0x107db51f83c81da5075f44e01b2522837a0a0cc0060067d0de42832008c91bc023146c008c13a4022f4fc008b84c0022d57c008b212a58a81008a95f4022954a962a04022706dc0022606dc402255f4008901b730088dc80022206dcc02217f0008801bf3007fc1bf4007f81bf5007f41bf6007f1f8801fb539621a0401f94bc007d10e188681007d0186d007cc183b001cfb075ac00748c1862001d23061940074801839001cff7ee001cfe7f6001cfd0db8518040073ed89c01eb0e962180401e90d962180401e76b000790bb400a5f97b80073cc036ea00100297b570001ce856c001ce600fdc63040073b4ee400a79c032d94c10029e800c965304007394aec00a788032d91c10029e000cb6430400a785ebc00a8ec02195181001cbe3aa001cbd00987310400a6e0032d8cc10029fd00976350400a6d0032d88c1006a0025948010069001d9480100690025909c10068001d9080100681280017f009621204017b0076212040070e1d886cdad06d00065b41cbf07d85adbf2a5924107d91ff8052f778232264005dc297b07b0ec0a40ab8c1e6607dc02f01fe85661fa070d02a7707ea1d99ce81fbc0a3f81c300a8a81d01c6c55edc197207fc8d52e1c1f2007a064825d7d92c1edaf97b0440a8841ef02630c2060a8985dd428ec6f573c1ad6f41ae005d02a740e907e95d8c1feb7b27b8 0x10b00a9ac1d6206688dac2830002a6a34407e9c5ec1cc1df5066b41abb0a6e429bd4c0318c4c10acd01ee2063c81eb6077e8ed4283806186a5f70ec1074fc282d36800192e0ac0a99ca0a7a829f00adbc2baf0db6218042bb60ad902b6207ce41ebf56b06bb6136d8e817b10d842180450a28c28a1065f42aaf074f47f461ae3b11b00a3f430a0cc18edca9fc6b04c0a0b81ee2075e81c7c067901cb21ab0a3881fbc067a8007ffc2a217af7e97611aa072c612a54a8107ee1ec40063801c770a0f41e710020a788cc98d09a400a7a42b621b70a29c28730a0ec18869c28b316f0ace81f7b563166202af50ec1200a99028c03fb18c1064a01924062840371910175dc64a0403b18881062ec2a30edfc97a045f49d4283c6c5a09c88c42b6b0a5b01fec0a5883a85b418f20a0a039818e212d00fca65041a63006c05a01f740a28028b20acec2aea4a50f907be01dac0c1caa0738802e500c1201ef30061ae0a0c84f429040ace4287e16607dc928c3dc1daa17e0a2b01dba17d07bd81cea0a3b81da21a10bf5c29680acc54e802d90dc10acc81ead061d818ed0829e73240a08c4004061d42aa213b0a200c6427042b361ab0a1ec58c1f6f4a00f40769c5ec28a9076dc5e81ef30739c28eb075fc5f82f02b3007aac7cccc9c982f5c902a677e6073b5ce007b622777107fb800acd06a42879161)) (cond (Nat.blt j 38) (cond (Nat.blt j 37) 0x17f90ed4108041af0064e81dac00d841204184ab8fc4fd418c6a01fa90a4f41b6b7f81ee2e100c0660e11b40accba96390429f13ee0adb4187a078cc0501902a26081fb80bf1b2268078d899000630a88c2be810fc01aeb17d06e842bb00a5ec36a48201feda9390400600a8802a3c172ea10e4114f0a8942ba40af901d3d072a428c0210850112007ec81d01b2217826217f69f9c293471d76a4a817ed1e47ee2b700c702ba10af85de018a2573076816e9df428028a20aa8c1fb03fe06dd806c29fb0a89428e10758c1d610cde019290a2841d7f09ca5f8c2a377770028e0075882377066e81d300a1881d6a075b819200a19800a2fc1d6107c9c2a680ef0a7a590a7fc1af90a7e42b7e0aef81d370a8a4283b0a19440a9b81d6d066b419b100da97504036a1c410a0c41e31077ec1daf07ba41d6d66906d9c19f7216061f55b81c6706bfc1bed07dfc4073e461418e60160a7f01af60a70a2f01d3e07c902a650ec0a68060a7d82bbb074d002a5cd017bd0a5b55b09f01e41fa97e906d941b73071941aaf073ec1f7d0a5d41f2b06fbc1866067d41afd1f8b75c63b041cf6a8db75a0418e285db72a0418bc0cee404429f10a7dc2bb60a9d02cc19351428b706bc41eff0658418fb0ed85480436e77b8235277567066981d02af10a3c01faa073ca176d8a81062f800828b4066b94063d0283a 0x10a3cc1ff5068dc2b211b0066ac7f8880888296f0a094282f0a4d41a3d01e0680780a8f82bfd075d890aecc1fec07cb8a06cf0b0608428a4076075c0182808296e6ba201ff4066c002019c1feb24a0a28c193d0ab9dd1828f9101d6d0a1fc6d3f2a59641074887eddb02826ca9f65b04006407fa01d02bf90a8d82baf07ca81b365b2682bad060a01b220a3981ce006ec82a3a06ce1ff41c828ee06bc829ba075c81824067c2df2996810779c2829068c4183100188307f981c82bf70a8d02bad07ca01b345b0602bab060981b200a3901cbe06ec02a3806cd9fec1c028ec06bc029b81050a1f81d6a077a15c5b801ffc07fc81a30067b87dc1f2e0a0a01ce8068d81cfe0a4b80075bc1c42a375c20aeb01f270afd81b357fa06f060841841fe50c40a1f41d6907fac18226b32eb07fb47e019a31fa0160701be0b6078e029fc0a8802b7807c981e3e3f90629401270a1a4287d541bc2a2f0a8c42a350aed02bf40aea82ba807c94182306ebc1b3306cc41afd6a17f80619c28e106d1828eb0a3a42afb065841da52b606e26d07ce41df162d1f467d0a5941fff073ec19f90a4ac00a9a94781b82a2a0a8b82a300a8d02bb30afcc1d6c2c90afec2ba90ae9c1fe207df81f24060886a01b3206cc01afcba4c63b06ea718ec17f50619028be00dba420429a3069974c62b0403b6910106e9c28e5) (cond (Nat.blt j 39) 0x11725f10aef429a85f20aeec1c200d97218046062d418e31428b70ba8418041df00a3a01dbe082a7c1295e67615e75e85e9017d212994e81078d800fe0a8f43f57844982c3e0a9e57c1bac0685ec29ac0a2a9eefb1bd52c1070c40698224079b02ae50fb0a8e84c829b00a6b01eea40e0b72c2a6e1220fd4ac06df8293e0a9d83fc29664b20d08c1db80a3881dea0a2c12c41830061d96e003f19141065e8286d017588881e6a0d7869d718ac1191b41feb014220068c8ff7fb29924173775a642a05ecd6c82550860106bac0429d710ac13f94745af065c80387e81a2c079d029f61845bc5bf1600a8d83bc4804a05bc1cb26ec0b0b4ce6a16d8ec10a2941dbf0a2dc1dad07aae16e9ce8176d00c343b82a2913b53b067b419f347f064f83d61765ce810a98002891f5079bc2a3707cf41a27078f43a43a84801b3b0ed06cd4025d4d810b0842a3207cdbfb18c641071ec3b02bab762067a40310c9c10b09428ac0d971080528019665fca97c21b065ed8868142a2f606dbc1fb96a407cec1b750658c0081d7a0035ef0020ed0018c6087ac1e650769419fd06cac2a2d075cc1f2d0a29419f1076b4287f0658cee828a9076c40141881b01f02a3e0a9882be10b0842bb70aed41ff607fc01f32060c01b6006cf81b2aa97c63b041824061cc28ed0a2d428a3079974a62b0402a5d541077b41d6f 0x49065ac192c01e0af0b060a07ee818af065841c3c0a2881a700a1e81ee20feda4804197f66fa4d973a069765ce81a8d975a042ae40aaf02a7437d062a82a150e011630c19ad335a5d974a041f660001d084c10a3c818bd06cf005429429cb47b062981938071ac1c331c283b4ee0a1e41a690b1f82aaf0aaac1df10a97108042c285a1073e81bfa10197616976d8e8197b642a041af2009061c819ed0609429650100a00a220284031884c10a0d42875065c59841a73a85db3b042a1c4201066ec1bbf0a9cceac1b27a5dc64a041f6c0a3a16e01d3a5660061d8ec01c3073d80181fad0070a09801828270060a1b80142c2c0040b0b400c2c7c0020b1f4007207316616a1681321b423d00ed967041eb607a902a7e07e909064901c36066c444b40a7901f220648c187146647713a0b0bc4e04ec2c6f0aa98e941bba37b06ef81b26ed6431905182a17592c1060fd8c0006d06e06f2391b0181921070b459059869c29fd0a7965ed94a810a6a8ab57f8286e061b81a78d96ec5b044e41a6326eeb6fc5b058b1dff6a7adac1001a48d01a660abd46a429ba1ab4401d484c14ab070e41c3b00cb75704032995c10a1ac286d11eac1a270a3a473e9a97c52b065ee94a810a3b42867069b4006206322e07aa02a2a2d2980194c9c11a20a6cc1c350b1b81a3f0abb848c4d46904ed7bffb1952415ef)))) (cond (Nat.blt j 47) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x10028ce9818f7071942a77003d83e01f81fc19aa0b2a402a5c88100a73250402a5cd810aaa42ba00a2e470b2a01fff0b3e8287d0ae881e75557f41ff31802a5d101065b0c4c2ae0060a819ff101cae072a01ca606fc82a20532068948070d02b360aba01d72943c62b04ad8ec94a048168001fc3c41dc1e019a30b2901ffb0609c2b7c0a2d57e402dd09410b28402dcc9410a2fc28e1069e41ab185db73a046e81a38067fc1a760da85480763add281070b05882b2e84a972a041d690da84380400e90770716c19b96a91840a2e41a73a5db74a06936dce81067a42aff17f3b8740072801c7a071d81be806db829b80abf819e8543971b045f5b001caa371968106bdc28b7071cc00e0070060b02b3a2018af17c065d001d0840107efc2c7407fac2b6e079845065e86064f36bb25681daec65a0428b1071be55318ac10a6c000bb0ba0ada81e3d764067a01a275f94fb079d41a7f0668c19e1001941901a82f14ea5ca8185a972a0419732ab064d42bf1a54b62b0493aa0abd59c213694e810a2a99e41c68d8ec95a0429bb953c62b0400a89cbd028e506bc400b3062742d1c0718028a6069d81a740a1f802ea5c0107b941f6373d0659018b24a7341fbd1018a2067f4297b0a5d42bbd163065f1cb01873069e59a819e40abbc2a0036a14813a30ab982a7e0da54380418a5062bc5981fb5 (cond (Nat.blt j 42) 0x14c307aa8780016806ca428b307b9c1b25154dc1c39480361d10107aa06f800f01660f50ed0ee16706d8c296307de41b272449c1eab0a3841bc0299094166d062a829e838292e0afc4292a06ca02c640a2c0d072982ba87ee0779029bc23507bd829ee07b901b2284ba72a054cce00d9744061765d28107a8c36508601069cc6e252e9ca81d8eb94a0400e80ed06c848ac1b3b0628c29e10a4eea5f18ac197ba62a06a5ed8ac10a4b3aebf1ac10a784013922700ca975041af9060801e7d0a48428b30611019b4079e429a30d9742806a5f192c1004d44d82fc1af600d9734042ae706be42c333770fed54804407ac829bca93b62b046d5ea93a042aae0256e9ca811803ae5501002dc1ebe67c0da95380654edcac10a6e06002cc4ad52e9ca8185ba72a043ad50e012f93f90b0fc2b646bf002bc2c049c02ea558106e07ad81d8297c3f72780ad88bddaf42c3d0048c2cc4942bb207a941f370a1bc2bb0061bc2b7d0710798c1fb5072066d8192400a97540419b60a95218042cb60b2d01e670a39c282d0a1f553632ca06362b302821515f419b006b841ae50a3cc7bc1aab206f41a54f6dca81063bc3fb54e01d5eb74a04355086011b70f6badd681062063003f42941bdaf571670acd41ccfb800fc066b82cad0ae9c28e0382ae80ab90ca5db73a0419eb002864078e82964064bc1bae 0x14b2061948c81fb30a8c4012f1a61361321a51a80ab80af82902ca6066e01cb20ada01ba40a6902c3507ca028f20b0cc2bea078989dc2b7c070f0ab4b0b5cc2b740adc00150c9810b6981826073bc01d0c9c1b74c63b04f8dd0e98ac107b903066ce16e9d28107c84f9c29f93bc0d2b1afc1e65069cc1d3d071fc01291a20af901e202710add8a889c82a3006acc1e60069941d361f80aab82c42c0012812a1a117f12e077fc2e183ba1f70da8518043bd9078f81ab1074d01b660af0aab1d8e50f186c1005f04b04a01c322a60a3a01d2a0aad8025d480107aecacc1e41a2a066b41ca70aa84025d4c010b2bc1a310b09c2b3cb73c62b041b770a5dc2c2807bec2aa90adbc8d40254c8410e5282bae26807ae819fb24bb82d7f074b829220aa982c9aac2f82ec3a827ab060881f2a0a7c001220a38c907ae42c77067d03842a2507ca42a2107bdc7005dc5d82cad070c01a270d954380459767b1d68107ad829bc0dc742807b1fd92c1004841b6f0a5bc28bd539721a054e5d0a8107ac419ec54ba62a0419c28b0079a800fd16e0f516f0f60f807ffc28b907ab42c2007c9c1ef90b1b41b6b0a5ac1fa1062cc1b2f068e029f100d9752040365d5015bf5e600da7560540d9521804d12b07abc29330a3941cd9c86141fc2e81cab069f02bad06cc41de923a0a20c29f3064b94f9e82a12d8ac1)) (cond (Nat.blt j 45) (cond (Nat.blt j 44) 0x1973c62b041ae92743670a5981c7c07fe01f3a00ca423055882b3d75ba42a041875067dc187427b1b70aba02a740678c2a720a5881ff407bb018b4001d7907284186b06b981f373640a58c017216d067e02af60abe02c2a0b1cc293207fe81be4460075d1f073d81d780aec8300a8634042cf16c1a23071fc3067998e58f970a8f56c01f7707d942a6f002be60ae881ea0077e81f24005cc78c7905bc2c270abd50f5c071f42a550e010e10a08802a595010b38c19f3073c42bad0a4b41ff50b1b82af1067fc1bbf06d0774c1c21feca7690767b29681241f3f0a9a41f710a8dc03195141d9ec65a0403fb19410a6a81d6e0b3cc1ce80adf801d4c9c1066ec907bec1978079dc2bbda8b543a041a6b065070d86a81c340db5218041efbb5c742a0401b81b706300ba756042e950e015a00ba75280419b4753c62b041ef30600ba52180695318ac11a107bcc29f9a5c742a05f004fc6c06bc29ad579062cdce85fffb298241754a60b041ead07afc2aff076941da30a7d7b2bd92c1006b06ac1aaa235066ac19ac5ff06db45b3fb19024107bc0025c8481078e42afb0aeac1d7d07be42afd066e18882a2107cec2a3307ca55d05ec5e1cd05dc013413006e9a98f18ac1066e41cb3074d41fbb0adf42ae10aab4afce0a50b29422af06a981a370669c2c42d740add42923061e82da807bb41e33279 0x403fae101067cc1cec0ab90cfeca96904a87eca4a0401b31b0229227069982c390b8982bff07bb41de3074941af90b0f41d2706ce81a395610b2e033630a99c1f330a9a4296b57a6670628c2aeba87b94b04186c073d82a7e069a001ae2252271b1069902c370b8902bfd07bac1de10748c1af70b7882c3b07494fe01b38068dd4fc2b670ad9402e50dc1202aae0c1b230a9b02a72281c6e53c5770a59818a007c901cbc85ba42a042ab3008886c82aac0b3c0dfc031908010a5f41cb30a0bc18f4a43c62b055cc282c0c2ab085ba43a04ef4297907c8c02ea077981f64061e401fd0b2b8237a0a0ad5c18f450ab8401a71fc0acf02cad72506bec2a64ec9f64b055b98ec18770aafc1cb3060c82aab0a9cc02ea1481069ccfd001a10b1d4bd029752a40dca858042830a87c62b041f3d061c801f51f81a60ac9910aab8ac42ae60097541042b270a0d42af93f80b280bcc2c7e0afac2d7b0b0b42b210abfc1a7b0dc7538042bfe0aee01b687b6382afa28c80bf81a32068b82af47be73506c9c18a10699198c029d50c10a9fc02e9cc8106bcddbc50a981d729928153e0a7bc308de82b65069a81eef0a9ec293300bf01a2a63b069a440a9e8007bec2a31068c5dac0364069ac1da4071e8017d062b5c80292f06d9c2afb0a6ec1da3066a818660718c1eed73ba42a0401eb17617b0b5c42baf) (cond (Nat.blt j 46) 0x11f11ed1ea1e92624c2a370b0dc9102dec22134025d4d41069fc2e3f0b1d82c38063859e41d6007c9a17719281078b42aab0a9dcef01ba1008fc9807a47b900a8c81c200a8c01bea0a8d02b700a1f82b6e0b0d02b6a6b206b902d68070c8287c060802b6206ca518418eb08eec29ba073c01fae0a9e82bb2077063a8bc42aea068e42ae806f8829b8063f81f62008f87988fc7b47a02b6d0ada42d673c2a310a8cc1c317ff06ca01bff6b17ea742961b0419f000a75410418e80a8b41be706b842c2b0a3fdd902aa70aaa41aab6aa5a80ab9c1bbf06cf01b42ae5068a94ea50a8106acc02391e423b1e92c6ec29ef0ada42b6b761006542705d8440a1d8bcc80acf01ab50b6f81b78073902c620b3c018b1b94ec2b04c94b9403fad941007948d82a2906fdc2a2706f842aed0d97528044c8036a5cc10f71f507df42ab300973250439801e12311ba2320c6cc29e70ad842c272ec069c01aae0b8c02c67072f42c290a485cbe17650e816fa006e08c48b82c2506a0b2e02b330abfc2ae72ee06ac5a069b82e2e0b1942c610b09c18b007bd41deb074c41d2f074b5d801b62060981b21241eef0779427f9072dc1ab206a94022d1b91be23022e07bb81de40acf04f9cd81b2d062a8b9c1ce67387390aaf803b2e08176b062a35fb252810abc0af818aa06ef81ba80aa9130a898aee1690868173e 0x10609cce418f633325e9018f50b6ddeac7f02a300b6f43fb596017a1d64ec2b05e8c035d9181202ba177e0a5f41bb4643ca2b0403b289417670a9cc1e7306fe42aff0acec1b6f062ec19a4007fc9d889140b6c5e94377c77d0660a9a01ba7070f02c6a0ae902bb00b8941801821333063c0cb5dff5fad92813217802721fb2221fd1fe2740640a999206e941c3a0adf02bae0b88de06ac42ca45a00b1a02ba27ff331063b82ca80b6bde8c36150e010a98c1bf70a99c30a4d5de82abd0aafc1bad1f6074b75fb192815a806d89ac1ce01bf40acd0ee02c300abe818b60629c2ae8068d81ab206ba419fb07df0fe401f81ff1fb1f527126e0ba801842a633c1ba2070dc2b790aeac2e206c1aae0b2842ca5402c654fe3ec2429eb074842aab201d6d06d8450861c2b337ad06eec1c81ce10aa9c01f727026e1fe381802a6206e841c360aea82dff69d4a586c14600a8fc1cbb06fc429e7fec4209041f7006f42a0abf00074e41e6d07ec418e6007c82af4068bcbd401f40a28c18e707ebc18e4009a07c47d07b89a49a87c099c7e07cc2c3e682a3c201b7b070c02b720ae902df95093e5073e82aa44f700b6430041aa60b1e42c7d0aecc025d45410afa81f7c1e80a7f01e3400b932506e4fb0ac193ba42a042a7b0a88ccc41ba5072c4025c844106cd82aec062f41b342ed77f0689c2b26063800))) (cond (Nat.blt j 50) (cond (Nat.blt j 48) 0x4286007fa02d6d0af802c320b59cce81aed06bb002632bd742cbf0c18f20b2842a2d0afd41f790fa0abac1cfbec9f65b042be0283cc02673be3e027b07bcea2d94e810b0d00268709909948fcae49a590fe0aa9cee018ee0b1f41936067bc1b2f063c8187e0aab42ce3735fec651907fb194e4100c652704031945c13ed0065320041ef2101fa40badc2cf2077f01dfa0659028b00619d1a8ec97a042bb7973c51b04045406c9c2a210649c3060dc1b350802b240abdfc41bfe061c8048ac48fce3cab81b257b70ec0fea83804182ca8ecb7a042d3606cc01b2f0122ac2380b9b52e42afc2743b613fb19424107fe54e81ee7a8b643a042c24008c8f242e6a4b60abfc2e6c07ca429f907faceb01d755700afac7882ae70097422041bf800c974504018aa08b0522f23124e9418bb0b1a819230a19803fae901066ecdcc2d3a071a41c71071e42ba90add43faa1201061981abe064d01b6f0b3881b73063e818f8a7ec64a041af90abbc0082dac0072290b4d02bbf0adec2e3206ef05fc2b390040b7d8010db800c2df70023aa002224076f8027b27d22b2260b1c42bab06d1fd0a9bc2a3107195b06eb81c630af9c2bb70b8b019c182833a063dccd0a7a377906dade90836906507484237a062c819270acfc1b3d062f8027a27c22a1c1b02a6c0a9b9a06eb41c620b1c02baa0aed82e2b066 (cond (Nat.blt j 49) 0x11fa1b4062f82bb40aca01be706afc007b2a107e2a62a72fb2a42fd06cb5b0b0d41e2b0b4bc2b773fe0623fa07306dc4196f061064c02d25201b7e0628591f9074e41ce1160fe6531904207de900d1074b828a6536062f0007927f064b82cbd0a9a42efc0b4dc19a9078fc18ae13f07ecc28390062a107e242eb707de0e3c1b275bf52df654319041864eb7f65b06a7add281002da106548196a00a801e41d029f90a6dc1db300643100550d906c142f577001c09d89ecbc09fca809f01ccfbc19250b2d0196d0a2c01b01a263be06b135061f82ae4062d42abe00e6325041901b65064a1754192540f0b0a6e5798ec1081874065901b717c006d273064882cf72c2d7ab97e65b0450b1801fa606bec20bbbc2d2a06284197c009d09d41c41f6b5be00a843406a2dd5281001a09b8ba018fd0b2b02a380a0a02af612e078b9d842d260b2e8032dd4c1743c61b053efb1fd96c10afcee7b1d281009b0b94b8c2bfb0b0b42be70aecc193b0659c025d4c4106ec41f240abc02d20077a07062958d0026a2670612e00662e1067269079cc2bb5065d430bb902cff06ba0197107eb5e079f55076e47dc40a894286307fac2d700af8c2c350b5a8cf41af006bbc02bf2692e20600652e00662683ef4c2cbc501f22101e720aed01974954c63b042ee20b3e41ae60778c8cc28791f5a8ec95a042a22 0x418ee002e7907db01be3120002ccae41842d82e4af0cd4af819019680b4f42aa30ab07906ea494620b4d42cf10b3a41ff5141eef07ba41e3d222101ee10a7c42a3f075c428b75e800b9737041fe207da05bf57ae4e810bce0287107b8c2d610aaec2c370b0941faf1b806795ed02d6f26b078dc9dc18f44a53149000b00b62b82e03303320afa01ca4071acef840b0a05d45073e002bf0af0b52b732f2bd3310ac842b250fb072e41d23071a81d6d0eb754804036a0c810b0942bfd063d83fb60e01002b8ad8aec2accb42a8ac4ad10a828c1ba1065fc1c41960202ce5060ec20abfc2b210f7073cc1cff075a418ee063b42bfb063bc1bf6066ec19a10b5a41bfa0182b50aa0af2b00b02b332c1c2ce40a242d6ce0a3883aa152012fd0b3dc03614d01101eba1b10aff01ee4066f02d66078b818ebd8eb65a0763ae56810f10a2a8ed42bbe0130a82b00a52ab2ae0ab32624193aa83b62b042cbe060d01f01b7a427542c3e0c2db1075881ba7302ee307e91a6c1b335eb539382c323c1ebad9eb74a0479000a22a840294ab4ac8c88ac0284c910841b78065d93064dc2ce60b0e02bf20aee802e5d581009732104eb818e907af3a9ff9ac1063883a9d0e0107890ef42ca000a8caa0aa4bf4ab0bf81f4bfc1f01b2f0633fc064c82ce1065e82b79068cdd0c18e20aaa41ce3161a7ec65a041cf0)) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x1063b018f50b1ee9d318ac1078d018f7ecaf65b0418f5f654309041a6d078d81bf900be450e806ff028fb0afcc28e9065d5ca02c3d07bec2c210759c2b671e8082cbd06388cd42c77078b403683695a807ea02c200aad028a80add95f42c7607bf81e322290a4d9ec74a0400cda019280030aef400918000710e62f336307444e142bfb0b7c028e7101bb90c2b370acc6eb95a041ef406f941a818e80a0c802ec0e12e73623632eb0e7065d82d6b0c2bf90a9b4c782cfb061c41d23063e9ef02d7f634001b8ba8398d8420bc8c2d58cc1d227bb00394b9cbac1b4d80a341c7a0b28c30a8ec29f10b4dc2cb30adc4bfc2982af1082f220b40aec4282f074841dfd06388006c2e90be2e40e10bd2ee33e3603020a7c02cb20adc019730b5a02a6a25b0b3e0186e06f061981bb4062f0fb01f7e1a30b4c018f7002f4b90b9438c1ac380bb4cf4baccfcba0b8cb981c780b2b48682cf500e8634042e60065c42cf6061b0a06d0b4802de50b1802c2c06da81b76141bb23ea0649449c03f9d941063f82df374eb62a04ec43f9d0e010b5dc1c280028a60054211042aab0ada54e800bc2be0b60643381019c2cf40c1c710b0b82072a87282acb073f800b52bb0632bd0bb0b80b42e53353370c2071c02c2d07dc4198196a0b4fc2a610a79c2ca90ad9c1f6d0aaa428a306eac18b33e307dd45e82d27 0x419ea06ed9fd16c418fa00cf4f0aeac28af0769c1def0abfc2be1077a56c002ccd44c8cdce33c142dea069802ca00b9840371898107cf41f33063ec2b7d6f60b0d41da5074bc2ba995ba62a0403323c2d7b0b79c1c7807fa42c790779c2a3b0aeec2cfd00a3aa33132e33512b3383a8075c0196b0b8f5198021d0c810a09e13718e8107ab0ff42f7b0bea40318c5410b8f41ba206584031884410ace82472075a05842c740a1b803a5244990d05b8008cc82b720023a3074e40142c760040b1dc00c2ce20020b3b4008c904881cb700df0c9448161213230b0cc2074ec1d3d7f616866e0bcb02f7e27906e888bcfdc032a37a3293243260ff583e4480df03f02c32075e02b78069802c300a3f02ae6064a02b6e064fc1ea607ca02da20b4f080075435059b1d5298ec107ba06f82f7b0b6d8ce028b806dfc9d8292a0b08828f80c2c6c0ba0a191525c868107ccc1e7d064e8b8d5a94d49c42ab90a1cc007ca01db60a0c29cf186c146984ba73a0402ff3233223c3c83e4dcc2c2b075c4193800ca613042b6607c8019200adc02abe0badc2cb6731070942c660a4901ea20aff02d3e0a3c8197e753a62b041eb70b6bc2d63543a61b0430a2c82be60af80025d08013370b2c41e3b0e50a2f4287f07d9c2ce100a0ed0f136f36e0f40708429200afe028ee7e90097544042c25075ac1be3141bee) (cond (Nat.blt j 53) 0x10b9c01bf50b2dc2cb5071a436dd060143106fd5e0a2c02f6c0b6d82d3a07e882df007bb019a97380aca829e20a3c17a41bf312400f06b069068441c68064a002e9d0810a6f82b2606b9c19fa077d1d2e94a810a3842d370097523041f740b2d828ae954a62b041f7d1c0341f8da01ec4fcdc01f01eec0b9a42c6a06de8247606f95807188193100190830f84d0650613bf381ecb281f41eeb0b2bc2c2546e072e6ea798ec10b6e8282007ae82de80b99c1bec06f99784183a06fa44071841bedb73c61b041c3f0b4c5543784db73a050d0074ee81dcef4716136407adc2d7f0b2ec19a5064b47a8197e064981ee107db42df90b2bc1a6f007743a04f5e07607b982e63070c0021d088106fd02f7a0b0bc1bef53606fc82882d7d4be07a941bf6071902cfb0b2e428e506a941af606fec2afb0b18c008d903a8014d9c2ba50053653b6065ec010d942ba90033603b406588008ecc7e003b3135543816075d0b06fac2d762819350c1c280b0a02c240ec6548041e6f0b2d41beb07a004ccce44d8ec44bc1ac1c7b248068981d70070c81d72064cc2dee069902ca406fa42dba0a9b91982cb406e8418ff141a341018f3081d6e0b0e805113b112e06a1323b013533a06b338202ded0698c2ca3075c47064c82a6d0b2cc1be80b6e41c7a068951941ba0063f84068cc30afd4025d08c1075d81ce1 0x10040c294217e58ebc5421065f400c6841c740023ad06494007f34ff01ac60b1b0296a3e407fd00081cc008518d30ef80082ca30050b407e066c00142d690050b43b90044e9004201ca80031c9ac00860a28000829350057cfc0598011e3ef1390046c197f004641f7b003072078a80081de90020b3b8006e16c06c09edc1c3f402d3d0b0f5d0b2f4054f9cfa81b81a8de1216b50207bd02cb80b3f8192c0b0b89071ac1d3a066c84066ad1e02feb0b89819a407bb828b207e90006c5133e93e7481ef3))))))

theorem ok : empty (outer blk 54 700 55 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 54 700 55 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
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
