import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,true)],[(2219,true)],[(1110,false)],[(564,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x44f429c84201004ec2d884201004e421884201004dc1d884201004d42d484201004cc21484201004c41d484201004bc21084201004b41d084201004ac19084201004a4150842010049c2cc842010049428c842010048c1cc842010048418c84201003fc14c842010048003fb700100500fecb4040103f003b72d010000001fc10f900edcb20400f700edca60400f500edca40400f300edca20400f100edc960400ef00edc920401803aa610100400ea980040000003f04032a600100d00ca97004070032a1d0101a00ca87204060032a1c010164c02ea1d010144402ea1c81001d9200a98710403402ea198100b00ba8640400c0326184100000003c106d00987650401002ea158100000027c100ba854040000008f0402a1d5810018c0261d54101a00b76540407c0261d141001b802995141001b002595141001a8025950c1001a002595041001980219514100190021950c100188021950410018001d9504100d00987350401001d94d810000000bc100765340405c01950dc10150065435040000001f040261c9410100065423040540250c8c10130074321040440190c94100f0064321040340150c8c100b005432104000000af04019504c1006004321504010010c84c10000002fc10043205040200108408100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1007fed41090401bf986410904023b965410904017426c0fedcb804026a0edc9880401a10eda98804016e2660edcb780402640edca780402620edc9780401a70eda9780401a50eca97804023c0edc87804017f0feb87804017d13d0edb87804017b13e0dcb8780401ac0fea8780401aa0eda8780401a80eca8780401a61a30fba8780401a41a10eba87804013222a0edcb680402280edca680402260edc9680402240edc86804012a2220edcb580402200edca580401fe0edc7580401210edb758040085d0017116e0ba87580401f70edc6580400fa0edb6580401680ba86580401a60ed76580401a40ec76580401a21300ba76580401eb0edc9480400859c016013d0ba874804013b0ba86480401390ba85480400ea1e20edcb380400e50edb738040085b801351320ba87380401300ba863804012e0ba85380400fa0ba753804016a0b765380401b30edc4380401260ba84380400f20ba74380401ad0edc7280400b00edb7280400859001200fd0ba87280400fb0ba86280401a40edc5280400f70ba85280400e30ba75280401330d765280401310b765280400ef0ba83280400bb0ba732804012b07653280400ec0e90ba87180400ea0e70ba87080400b30ba75080401230b765080400af0ba73080400ff07653080400ab0ba72080400fb07651080401610b8210804013f0b72108040 0x40378dc64329040376f964329040374d964329040372a9643290403702eb986432904036e1a1985432904036c365d65432904036a363a6543290403683619654329040127feda919040125feda619040123fed9619040121feda4190400fffed94190400fdfed641904016e3229875419040331dc6541904032fca6541904032df96541904032bd965419040329a9654190403272a998654190400edfed931904013d985431904032196543190400e7feda2190400e5fed92190400e3fed621904027c2e898762190401322e6987521904027798652190400bbfed421904013d2e09874219040271986421904012798542190402eb96542190401602b8987321904026998632190400ff98532190402eafe432190402e8fd432190402e6dc432190402e4fa432190402e2da432190402e0f9432190402bed9432190402bcc9432190402baa9432190402b80fc98432190402b6f6432190402b4d6432190402b2c6432190402b0a6432190402ae96432190402ac2a5654321904006bfeda909040069feda409040067fed940904027dd9654090400b5985430904027996543090401f998652090400af98542090400ea2629873209040278ed43209040276dc432090402740b89843209040272f643209040270d64320904026e267654320904037fb68424100bfed910904027fb584241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x614e442c100ba610e442c100bca0ca442c1012850ca442c100ce919e1e55028100ce11961e54c28100cd918e1e50c28100cd11861e58428100cc90fe1e504281011f8cc10f61e48428100a9dd6104281011e996084281011e14e084281011d90e0842810119150d882c10118950d842c101181509842c1011950c9842c1011b10f151884281011a94d884281011a10d884281011990d4842810119109484281007ebfb6a5241002f7fb29d241007dbfb699241007d3fb659241010f32ea59241007c3fb655241010987bbfb59524101093729952410108bfa59524101083f659524100ffbb259524100ff37259524100febea59524100fe36a59524100fdb7219524100fd07cb2e19524100fcbaa19524100fc36a19524100fbb2a19524100fb0dbbe619524100fa8db36619524100fa0dab26195241006bbfb658a41007fcecf261d4a41006abfb690a41006a3fb650a41007e4eb661d50a4100ef329950a4100eebe5950a4100ee365950a4100edaa5950a4100ed0cda61950a41005ebfb68ca410089cdffe61cca4100894df7661cca410088cdef261cca4100794de661d4ca4100caa6194ca4100eb45bbfb50ca4100eaff650ca4100ea7b650ca4100e9fb250ca4100e977250ca4100e8fea50ca4100e876a10ca4100dfc78f6610ca4100df47872610ca410021f900de86fcd8a61d0ca41 0x13e2b5c862a040420b3c862a0403feb3c762a040378b7ca52a040376b7c952a040374b7c852a0403f6b3c852a0405a943c852a04036eb7c652a0403f0b3c652a04036ab7c942a040368b7c842a0403aab5c842a0403e8b3c842a0403e6b3c742a0403e4b3c642a04033eb7ca32a04033cb7c832a04037eb5c832a040338b7c532a0404f073ba82a040566654a92b04056b643a92b04037d531875962b0403ac52f874962b0403b552d873962b040376853962b0405613a5843962b04053f543962b0403ad525873952b04036f523875942b0403a9521873942b04036a853942b0404b14fd876932b0403b84fb879652a0403b64f9879642a0403b44f7879632a0403b24f5879532a04037b738652a04033d758642a040377738642a0404a1768542a040337758542a040371738542a0404f8654d91b0404fd432d91b0404fb432d61b0404f9432c91b0404f0654a91b0404f5432a91b0404f3432a61b0403764b9872961b040322852961b04033c832961b0404eb432961b04036e4b1872941b040462862941b0402f8852941b040332832941b0403664a9872931b0403784a7879641a040362728641a040360728541a04033e728631a04033c728531a0404ae543621b0404b3432a90b040321479873940b040334477872940b0402e1475875910b040426865910b0402f9471873910b0402ba) (cond (Nat.blt j 6) 0x406e4c65da4b0406e2965da4b0406e0865da4b0406bec65d94b0406bca65d94b0406ba965d94b0406b8a65d84b0404a4b75ca4b0406b44beb65ca4b0404b0b86c94b04047eb76c94b0404f5a76c94b0404aab85c94b040478b75c94b0406a84b2b65c94b0406a6a65c94b0406a4865c94b0404ee671987c64b04046eb75c64b0404b0b5ca94a04046ab7ca84a040468b7c964a040325a7c964a040464b7c864a040674965a94b040672865a94b0404ab63f875964b0404e563d987d43b04043ab75c93b040474b65c93b0404bf637987c43b040464b86c43b040432b75c43b04046cb65c43b04042eb7ca83a040470b5ca83a04042ab7c963a040428b7c953a040426b7c653a040424b7ca43a040466b5ca43a040420b7c943a0403feb7c843a040438b6c843a04043eb5c843a0403f8b7c643a0405ab5f7876943b0404615f5875943b0405a6865943b0404795f1879653a0404775ef879643a0404755ed879543a040437758643a040621943da2b0405ffc43d92b0405fd843d92b0405fb943d62b0405f9943d42b0403beb75ca2b0403bcb73ca2b040433a76c92b0403b8b75c92b040423875c92b0403b4b74c92b040271a74c92b0403b0b73c92b040437873c92b0403acb7ca92a04042eb3ca92a0403ecb5ca82a04042ab3ca82a040428b3ca62a0403a2b7c962a0403a0b7c862a040 0x10ea3b65a810a262a19188000d9645050c36594ca4100d942305bb42e994e014f20710ef0003259141dc9621904788cd0ea81d50c201018810b1b9d3bd2e59b5cf4b5a97a007541080401d50901007642607aa1042416bb6b5652841b04bec2e994a01dc94109044cc07356250ba6438051b8046042a16e6386e34f70e8016f3aff72a81015ebb6bfa6c1016e3aebf66c101f856daebb72681015d3b6be62c101bd95cbb7ea628101bd3b3ea628101bcb73ea628101cbd5b3b7ea1e8101cb7b3ea1e81016a3aebf5ac10159bb6be5ac101693aebe5ac10158bb63e5ac101583b5fe5ac1015f2ebfb1a81015eaebfa5a8101e955eaebb71a8101e8ee3b71a8101e86a3b71a8101dfedfb71a8101df56c69fb71a81015c2ebb65a81016b69fb65a81015b2ebb25a81016a69fb61a810169f29f65ac1014eae36a5a81014eae32a5a81014a2df2a5a810149adf2a1a8101da723b7168101d9ee3b71681014bae3659681015adbfe61f196c1013f2df2a5681013eadf2a1681013e2df2996810149ae3259681013d2df259681013cadf219681013abb6be52c1013a3b63e52c10139bb5be52c101393b6bd92c10138bb67d92c101be3197b52c101bda597b52c101bd3197a52c101bca997a52c101c8f27b7128101c86a3b7128101bfcde69fb71281014d663b6528100dd69fb6528101b9a997712c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1631717d4195d9c18726dc8c1e803b659814650613099d0a4a62624e84dcdc806018b5aed9942c58bc1edb75a060a970610ed943804fc5b9d37727200610625e007773e764267289956e2a3b59281c95d64b055a0194331094662214df4dbdbf2a3b50e81015f254f58ac16ba060002a98a3725842415fd376374c94d61b05bb9cc0fb5d257f8a010f88e829d894bdc96419052d54c9906c1c96d43b041d4c8201332330c95d43b04c990428107e5f73783746e77295a9f254a81952d41b0403212f506e0723fb233c96ed4b0772590a4153e736012f41ed7e52c81803060f1cf41d0c42012f106c015f55ddac018404ba7889dd4af01aa03fa9d6014a122516373c574006c81d57cc4652a889032f87b7250864146d730017bd9f46c29f2596815929c02610c416a81fe2201367be6c1c57bdccdb8401d8c9810075326055969f258e816fc722213d299710ec16bf53d67ca8ed95a07654c8641a7c953a07257b52c1095146201996fccf0c6f12c06aa67533d5360651470178d10675e51d3a424c2d18f018d49c0d96321904607632080418029448d1ce59750ec16b5325410a05f5b833515ba84016f4b0615bf5cd4ebd96521905771d0a13330ff6e85b6a7c962a0658b506c1016e51fc716ca75c94b0401d50d8111bf5aad4fe9f250e81671538a8ed94a0405b400fed950401d4c8812b9 0x45daa1b252c12251e5a7c653a06594c86410aa46767ec64d91b050a94a1906817b2770074a8ed65a0594b646c101a8d1b8183157b5bf6bb1276a500feda504029d4dc100ba7320402e9cd0177f7730eda7380530eda53805ca50d10b198ce90ef05b19cd8dc2e8c8201c94d92b048a2a17252c1a52d91b047d29d7652c1060d5d882e948201a3c652a042dd50e01852d91b07e5948241635b7d865a069fb6168113001bbd4d9aa03d180feca68043fb29e010623d9c01f01ec186b382bc1c0c7b437520029d8dc176d0fea738043fa98e010074302044f46ec1c48ac1f470bd7aafe94219041eb659086411af3a10bd1ef7fc00db83ad9a42710b02c81b81e01e9e9c4003a99a14841c07e42bc1e5ce994a8108385df42a96a42d5af804e94e56bd0b4017dd6cc1bd6d4014c84c1449f5cd9bcc1f42b42c860a25ec07927b0600039598c1b8183e2403fb24410628d8c98981b09edcd01d41d82addc9de003b250c100fe945056d0507ac95f64b0772550641c95e43b058a4db89d01f81e190bc6350ab3b20a27670a101899bd46958902f98f019d8801c1dc8187d06672e0a5061d018780fec988041d0b3d8a49c9706c07021cbc9b81c496b20753108042a2a1b10ec1004310107658c424107a0773bc0b500d431505d803de9f194a8117462d016981b1b941ac0266d96531905aa428000b3) (cond (Nat.blt j 10) 0x56d50b5084df4e9d5fd5e5ec967e1a84d92b06a3659281060f82f1256d1efa86e94b050f3719086413046f8503670461a85e94b05ed08b93c8a0041497b34f10190a442c112df659681a8d965a0457af4b5019a594e442c10754208042dd4c2012b10036594e0100865320598dea10d2a17652c101db07d194e10ac17a9016dd6c0ab82dd0c2014e34aba82d91b05b9406ee4b97261726f006d060f0c00edca00457a86755ae3ec060dc1833295818a72a365ac170cbc18a276536357d0feb73805e88582dfb69a8126b0372a10a41ca8ed4b072a3652c1060815e58b0ac72a350ec1139caed98a05ed8fad798182a461012b9bec59c2adb943fb28e010740750735fe48cbdfd072a329ef9eb9ddc3c51d5890f9cccd5c4bd48bdae1fd81a1bc8182c66242500b5324059a58c59ccbb9ed4bf803721041c84d91b069fb50e81547dd2ade906d5ae218b506c10129c581af97e0c3297ee00dc963044cd6e53a0ee8ed8bd1dd818217af6652264301fa12600dc9410404a46f113d6bb5f524d7f13267eb32e7f527a0ec062a989d3a8037254c15890f37fe66a1c1e8037250c100ed947059c16e15a519d94a506c142e532941b05ee1de9ea82885ff19750ec1011f44d9ad17b8037248c1a73c92b05fd98e1dac7ee9f190e8100dc641069d724ac17e50ba2380f60f807643080449bb650c24162b 0x106594ec4d85c904905b85bcaaca946c4217457306a17a167377014f9399dbc18a1952d61b0509c07750f47af7ad070096899cceb93a13a9bfc18670692b401dd1f99eb03cdeb81bdbf0182f1f87760ba0717260c026194410782a67ec06099b9de3a63b06f554077253d6ae7aa0f17ac06d6fa060b4af4ecdc98eb568c18d6ea8321904c76700d951404025440c1061d440629c01d4c9014733a13ab5e752d41f9c9bd960c8281061ac076c061883ade99e91ab8406052b16e005320204d802dd482010003b651415ff66a37d5310b44bf7e1762061c88cf197506c14200045c183c061066892a590b646c1208c02cc6061f426670b14bc3fe061bc0060e929c722f0b2a8d643a05715b8ce809f8e270a85d43b042f82fd94f646c13fa4ea061ac04654775b9a86d94b0407b723f060f0182e52d6a2070061c8ef4052873d060802f1ddddd586e57f800da843059e06a8182e3370098321040214c8010b53208041e7fa4c8641a85d92b053d0186b26472d6790b75328060cb646c106084da29d7a4ec16b400fea74049b03f9d4a0175ed83a0404fb66c2dae1facc6e436b5616a06a40a979f8c7ec963274aaccc42dcc820100b73240418384b372c0dc913b53aea3650e817ff02a13646c146c328410a06a3594e817fb012941d5feaa3654e8101c993c46a9ca19881d85d01870061b01868)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x42e01934064c0192c4e90fb0b74318059e0946a0fe7538048e2a3b50a8175ed94a04d94036588c123b2f8345c4186d7a301aa89a1f98567f1f000d9433050a90a01a28064b419296761ee6724be0c8cc94fc088e4b061adad4bc05bc063d3ab064885ec0060e8b899c8187800186e2647e21f45a53f3061ecb064a819264e74bb1e700d9425048cc036588411818712eb0085431043985a58e0e9818fd45c8c3ad4e108281a86ed4b048af659082414f3002176063e53e1bfd600fbcbacba43856ddbd84d1ab05902e150e016325018f76fd01ed8f9cfa48e9ee0037251c172572f1eb1ea063b418e77803659041187b47009621504025905410096417054815e818bb4365ec1b93e800fed4505ea86c1c986d938c5d9184006188af1c8c1e80060f173bf6fe1e306380f8479018e61e2061a419eaea842190403b2a0012307ae1e5444a0a0bad6532190403aa18c11fa3e100ec86704036585415e56b61ed1027a21eb07a1e93a51e800036504411ed4fd42b062c002e6a85ed4b050f54a418ae00ed8187906e1a53b82b8c8ed96a0403b21941105c879878c02594d411690b8652805d9c5acdc8b814990e018a9012acac594b506c117c1a57776301a117e4ae016bda8003b5914100d9651058b4ec45e81945f0ab45ef25b506c14aa77317d0018263ab6e81ae062c1cb0ecc6b018331fc77a 0x45c15ac1a6647d47b07a06c3c03b2a0c1067981865066c418757b12745a23ea57c1fc66a5908641b8ed96a04c80cf1ae83b614e0116a061e9ce8bed90aa46c185da64a0406285640094217041c819019b5066a9b85a9508c197c061d802a504c1942a21b07ea5086417397732e83b200dca2306dfb61a814a216d018841b1e0668819a4066d48706067b018bc062bc1a2d6bb6a56a3381976061063a447aa0766e753f065f00372a041172063b0aabf65086412e17703b11a416b4ab16a00197d064a5eed1a018ee7b3ea8f94b040067066c3abfb2681065f3abf722815c19a82fa53faa19241441a3b065d0196a7b6063a7aa3f52c1ea8f64b04591e91ed8fdd1951a57f964219049841f41a340658ffaa14e41fea854907aa3d96c1ea8f95b042e150a011018fc17408cb58cc9e018c0f9653190555ad4bd064b807b743ef65321907e54c864143872d63a328541a056949c0192a6314ebc8d953a040063897a54fea862904192dea8f96b0598c1968065efabf7268100fea950403fb2901008732105da1a8d3cd4b7faa0ca41065841939eafd98a049bbfa5886416a4fd96219072a3a5ac12633ec47472f061fffaa0864112dd764ac1324064a7e5948641001862063dc02e1d4410f700b8524056fbfaa14a41061fc06b10608c9bdfb46cc3f81dc81351e023700ed94404cec7d818a53a7) (cond (Nat.blt j 14) 0x419e121be11d9bc818e96b600dca9104eb5bb402a5954133ca9532190437ac862a41b041c54c988819b5003802c81d41a01a2d062b019f8423c95da4b041cd2a06fc00be0b00730660e87419ee060c019637370fa068ac18aa4bf6e506aa93841aac4e3068c8c067d818ba0e8653804190a0ff3702418e1062cdba1f0ae1819b15fe0c19dae1ea46d10898b12a018a517917c061f54ca442c16631a0065e005fc6e273406a89ecc32e8d96410904c9589d0ac0067a45d4b91280b8c0731069fcadc19b4067a01aa64bd17552747f4a33fd3e73e37aa0de93fa5042411202e42e12e2019a45e4187a6b12e70ff0019ed062c5c3680c8653805cb41a7b0b40a6069702f932b3066c01a21062812d5aec1aa04b7068a03fb21e011403b6a5410fb96da94a04dd8fc9dec18658a906c15f14ff066900069ed2c81a7d4b44b0067f0187b0688c18a96aa1e22036990e0148677ac86d94b04fc91e05a45a819a15fa08ae9e9d780dc9dc40a96410905906a42c136f060a80066e57a8780197d4721660019b87fa064b48c4cb59f403b6994100f965505df028402a190416a206f00dc653051b549c58019782b15f1f9641090406374a30648c1a6e0a2066e8187e4002194d012002190c01064945066a819a46ed6eb6e9b8ea96a049fea921905e914ec59036994e0106284c8800d86538042e194e01 0x4182d17e01ba41a646250e31341260e90bc069815fc1c00194c8c113dda86329042cc19b7158d5b06a98192c00da86304037219c15337a907e069a0acc7e45e54a5ff019a62301fc063c08b07ec1868639227066b6dfaa16816ea222001a84b848038c2d84e0036a1941da6532905e941aa007a1b80a8da86419076a190a412f4068c81a3a068d97ecda0183aca6ed4b04742257e1fc19bc80066801904a03e82f42c04c81a75063d01a7c0766dad418002550dc17819a46f0641a37068cd7e17b0da50890900325948113a27c06595dad2e41a300096433044064a47d36a1886411fb2a7579362627c86ed4b04183301add7cc2c5e6eb77d1220f40b70aa12c069d81c018fc281836356cd4d9042811900b30b1941a10b04de5fa818be0ed86580721b692c1862da1b055c8036d7e027e862a91b0721ba52c156f017f032190e010a1c8da96a05eec2dc28cdf01a80060aa192a46c1536420a05695ee3193686c1c6da94a0418b0942a10b040062d81945001967009853104196b00965310441418272b70c18692b63ea4b42637bd1a92fa501ac18b31bc0b864380418f00613717c00609402550d410096533053b11f0183f23f2aa3e64b21a51a6532610b0419bc2ae62101ec4fba592906c1060e93a4073e06ab03942dc1e81b43bc1a32062c41a39062fc1ab3065993993a819019f52e4)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4183006aa01aa43fd65794029908414418a9006421304029084c1624061e4031d910112700dc761056a0ff819e90ed7538046481f03d41836653a92b058c11a8e75da64a06df6992815ee0b75428044063f1cf419e03004fa46c0c86408057842dd082010064201041c218a842c1060b41927101b4182b75d864a04af807f71671390fc0ef06aec19610a37e23067fb3ec2018e3069cdffdff41821171069c5eb034f44665bc2622bd732063c41b436a59601060a806fa7f5069bdea81a6b1651370fa0ed06ac8193106ae42cc193f1ae141bc186b0e8060a49fd8896890fb2369968123f2ba5e3063b1cc419b6852a91b0406f71621340f70ea06ad8193c07e7bd1c1aaf064b82c0e565301966101b6d069b01a6a7a73352b83a746143f060f01838c8ea96a04f98390037298415fd439004fc4c43d039c1aac064ac1ec90658c7069bd8c1ee01b6e2f2069ad5881ab3064e5ee8406733a781b202324b643643e0b853080418614e906c10609c000dc86504197a00c865204053c15ec8187327c32332243600b753404ab87d018283650b60693bd0ab014e81cc37b006bf84dc4a43b02fc1aa40648c2061c45cc9e8c848981f8c801fd0d0d90ab4182701bac1c841361280eb0be160142dc19bb25f5390065431041aa2064841aa90a3069958e0ca0206d801a3f068e5de87ecaacde8183b432 0x4183706cac19aa12c06bd82dc0254c8c1009321704d067806064e02e0187206fac1aec06ba00250c5c13b0626082e18c089018e10629cad4bd41a605fc2a1068c4aec1abf2a7065ecadca9818f36e42b2068e02b5dd8ab8000643150401908441301ae27fd0018672019bb0b00760f30a506bbc19b356a0c6006321304a06f94eac067e67a6a067c068e81ae5068c89f0b3b9064ac187db8ed95a06a17592c11e700186256506da419a8066d86c869059c4e81aff065f81b261203f43d4ed2bd52ad3285c193a064c1dfc6a01a2406afb6a148641618c00765061801bc6c06885944e01afd065f01b24066a9806d9d58c506ed81ab606efc1abc6733a500962170433f15384ac2aa325064dea550c24176f77b0688018ba22f40a2cc42734196c398b4f01c89de0fc00501b630a506b06e946b05f85844d01af9065e170d2a4af0fb99c41abc0eb532961b0528018730e80fa014f418bc0075426041aab1a917b13e13106bf419a300b754405b2fe229781936a95420905da950a586c1064919c419f806ac88fa96219076a588641961a10b04ff3236a5681065803b615201620852da1b04006cd85fc5c44d049c1af30ed0fa96480436a5920100fea970418fc172852a90b0723a596815f900182972e6018330076433041b7117816a12d12006bb019720b47f374689fc43981abb063d0182c) (cond (Nat.blt j 18) 0x13685261405003e59141781881b33065ec1abf1ff1f11b41a706dcc5b419f92a9653a91b0723b596810ba5224a22a506884006bf091fc1ee1b11a406dc05a93a419f600dc85305a78ab01ab706aed7e83813e872b9560c5d943a0617650e81067f46fdac91f81aed0b676c65a943a06a594c64100da943044800063849e1cd8cac187206ba4cb59e002135c1b28065987d07986a45f01b613a6067801b68162067b81b3f00ed9860460ed8438040365514126200dc84704193c238064d000ce49bb07bc7846905dc1b3c3a1066ec1b6313d2ff4314303b83e17e66b0061c8186c06bc57b0ee8ef0eedba8ef50e819b373473006b8d9a99b0eff23b6568100187d31006c84193f069c81bec06bdc1bea1ed1bf1a217506ce819b906d844ec19e706c9419e906e91b997c16801be80659c196306585084d8d0cc1ba23ae3b92294ea4e606bbdec803b298c1eca610904ec403fa9941842a61b0614a986c1721725727fe63219041abb67067c664c8ed64a0723650e81c85e63b048e13b42e14ca01400068bdddc18721e21b417716a06cbc19ae06cd819bc06df41b7b009854105db17981a337a8064fc18a106bc41aed6a64d042356a4be2bc7a27a07ae063b498818dd00a962305e439eda620904197d7c1f01818f80061b9dcc6f86c05cc5981b32066e03e818390a307d061c01bb71e8 0x17bd001aa20a40a8071881dca26227906de4be998819afa85f94b0538c1aa9066c0cec1a68565078066d002a591412632351f81eb06edc1a3d066fd9a86dc1c6206db419770a100a8535041a7c182dd90a0176da94a041924775832a91b043f723690e8106cf1bd405284019211630fb6b006cec07f107b07f06bf01b7023c22e1f11e406ea41a2806fb54e461019623762f0675069801b3e0fa064805e54957aea5948641066ac0219488163900306fa81e01f01b6d066ac1af923922b1ee1e106e981a2506eb469c1a3306e9019c1a01a8197d5f82b606cec2a614a906c10f6068f01922063f15e45d4a854854dd79d8dc19a8001be806b07607a06dac8dc8a47b06fc1ba43e90688c1bab1a506dbc1b3741ad1ae03fadca0112dfb65a8157e00d96530419a027c00c6b006c9ddd1df01c81d8321482012b206af43214ca0106f88192f063f6a1764ec1068d0485a943a057686b7da96a0529c1837008b47fc7886d41bbe4f806106c07006d84197d065dded96f893d4b819ed3a6b7da95a052d4036a44c10ed852805cfe17690e8101ef419c1acae41ae406ca08a07e86f46c01bb94f306cf1c066901b75067d01b7c176068893d55064b8d06ff41978065d01972dc93219040364c9415b700a9545056f321764ec10e9c8ea95a04fbd5a1eb3faa4424106788377506bd9aeda9717590e81)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x172c841a04401691d72a5281161013854a91b045a9cb2a468172c541a0403214881feca90907b17e52c106ce6106a42c1c5da43a052c83b14ca0100906f8819edecaf94b0568c19f27e1066f0187506fe01a7c33b23e52c11f00659419697b606466e0ec832804cf0182706206981f3ac0ec853804d8323659681c85da4b041a65268002067b81bbb061bc1bec069c01bf2069d839c1b7806dd04771141c65677076671067b019e6635195f41abd0658077b1009ec2009b08bc8881bee06f9c1a74069982e42f41c7906eb81b3a067b06403941b7606dc801d8c90176e77e00b6324059cc1c99b419e80679019e2631c8da94a04db81ab8069ed5e0193bb6da43a05eac00b40b806ea42a419f10679c1afa071d01b7f27526722a1fd06fa478c1bad56c2b10feb758059c59ec19e0141a78da8421904bfc1ab6b7ea86a04bfc1b3a06cb1fc419a0068c81b70c8ed94a05bf000a40af0b306e909c09888947e0ab19b419ba07206780e071bc1b7a067b19dc19a456706aa819e206bd41bb357100dca43043066d5e9003ea1141064c93b41841ab338f001ba166a066dd8f0837706dac1979193b13e2a1be52c106c901aaf065e8006aa01af907d0aa0ae06dfc1c68071a902683200fe27f668066ec19b7066d4d888069bd3a95b070087521042e1482010ed752804ba1d76a528175da43a0419e6 0x41ce1481b479c0321950147722b141bf5060e8187000a96110419fafeca61905c817f065f8a65321905391c853a818e30028c1a376fa4fd06ffc2881c3c063c01c6d06bc4ee9bb821019240e376c7a026e63c0679c00a2070ec18ef071b01af0070f418676ff236069d82bb276992816e8067841832002817ddfc41c39063b41c6a06bbb25b692c100a96410419e2feca6490594a906c15ef001efb27d92c1581a686f7001b61079068b596f04f306fd41a716f8070c818e60718c1ae7071a41aed070d018282c8c114cf262fec9549041cb1008754104c946d919c606f94eb9af9b89aebb2bd92c1fec94190508c1a6342652a941a05bc41bae767063943eb2b659681001c81825060effb2586417fe5e65e406787b2be5ac100187e00a921505cb432a50e0106eec02a505410609c006b067fcb6e24e506f9c1c24062e01c3506ae41c3b06afffb2a164122100eca9507fb2a5a41feca949048c216a592810b2fec9649041a3b101b7f3740af0086533056ef217652c11a20e90018819f606fec18af070b01ab0070c81ab62e61a466d2632291a122e001841a2d06d801a396e0067d41ce106fe81a2b068942dc03e551415bb603b210e016b06acec8f95b04dd4dd002dcc8810c85438041baa00b53260419eb07206ecd4d819e10ec7328043b1d4a0114cfeca919041829c7da43a041b3a) (cond (Nat.blt j 22) 0x106cec1ea50ea46c100a93150614ea46c1842a91b05e91bb8036a4c017e927900d9435041fc2f44060f8032191012faec8f96b0406a923d2bf064840063b01b740bd2c1c6b066c10a8cd01c677fc1a9060a0b981c760743610718c192a072b41b310639840da9438041c04a1b9ca9419fa0740688819fe068092b0da8197b6e907a071808c88f9a9caf418ff0b823b002ec9071841c74064a01cab06cbc1abf064882e07cded00063a41bac0ba0638d4c819ad0eb753805fe069418242e2071c81926072a41b2d06e064914067e434a906af419f3361063d07b87c02d7ea5842415ad002dc182200a9423041971071bc1923072981b2a065d5b8c1c3a22c2e22385ab233b7ec86a043b21960106ebc19a9002cc1c6c064801ca306c9c1d330699c1cdca94b5b07c067301a6314f887d878002dd4901069a8fa019fc070814e4186dfa9410906506902c15a506ab02b02b800af201c680780630ae0698c18fc071fc1b23072e97c87064c81a235a45a20c186c061a83b618a0106ff07e4c002b41c66063e81c7706bec1c7d06c84adffb290641067c19cc2a95aedfb216815700eb732805bd4006cfc2a41c62072072d17b1d068f5c8148c1c25063d81c7906bf4deca1e87261c1a7d06fdc1cb8060f17f0414006dc02a01c610717019e6068f1bfd4881c2406a8018f5071c81af6071e01afc 0x1064d49ac1ba4dc9532906e3b2568100c06dec19b07a6081cb9072d419fe061a91e0888196e001be13a12c1b7a066bde941ba806c893e8ee1cdd1ef6a59064106bbd5b5e810e0012806de819ad7a3061e4036a5941676181d78072c41ca706bfde985f6a57592c1da94219041af5061b9e881ca100a964307699486410a7676004881ab6061841cb01bd271feca629059d00064bc4801cb9065b42dc1cf0073a81b7406db81b81cae072a81ca63a4061ac1867060fcd074aca7e166366f00a92130402a50841feca219041a7bfeca4290419b77ab7a9c96da2b05b901c77672fa952190419e113a5f15ef061f43ad94a017f80f76b206febfdc6a051c80064983dc18361e30af0b10e0fec921904299c85ea59b4186f071c8dad94aa46c10a66680019fe0f4062071f81833075f558c1cad1939079c1a70069b81a2e0638d1a4192d1032a59601ecafd9b042ecd8d8003c41caa064f81ce106d9479c6b17986b43b2152012270018fe0ef4dd071f419e25c1c75071e41ca8064f01cbf06d8c19ae6fc071cc1a7b7f81c2e01a2d00a9211041a6c7710c19ef5e309a6c1be90678c02bb271061a8bc000b9c7da94a04371d4e010019f306ec418f80e9066a01c6d07300a854505bd41ca1064d41cb206cd8c0679d6071d819bb435075c53d41c70066cc1c72060cc1fcdb14dc1c6e0093210041cb7))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x40070f8b06cbc1cb306dcdfe9993f72552417d7e5bc4253736c3be10dbddc59ed8cc0070f01c7600fdc45041b3406cb01cb006db94b97c81cf4201cb25be5f40d89ff7250641064c949c1ce75a963b5296a2001b3a065e47cb71be52c1319d81c2e639652c91b040070d81b6b06c9c1caba7c543a040329d94107206fbc1b2f063f00372514100dc6450403715141a85dc4b057f1d901c266783fb00854340589576b50853208041be1065b98d3f7244241001a81bb9075bdf062601cf3401bb5081baf0d6e81ce55e301df5d8c1b2606ce837e50059c1a01bb7741816073c4e06ecd1062f81c7f12006f9c19ec6be2d8c01bbd1c19baa96dc4b044881b24a85c43b06a5710ec11fc0ba9528058dc9521904016106206ec57690073ac806799ae01c7906eb4562a06edcb0759d6c969c036a58c100dc967041b377be076c01cbf0f806efc18b27bc4a206cbc1b2d065faa17192c157957e3ec063dd35ed0e500bfdc96490418f57b95eb06cab727d92c1004e81b26070e43cc1bbadca9649072a3592c17b506ca00137181ce106cbded9806e9cd403c01bb7066f1ab9ec81bb5c65321904fc14c9886c15796a2ca8d65b048acc06de9ec4b808907ebf725864106ea57f001324c1ba220b066ddaa5eb41bb006b981a23061c41ce006de08a772a58a41fec962907f7258a41da853290419715f7 0x41df0060f1fb032a5920117906eb81bac5ae46c0a7735070f85d869c5a45b85b403290d8132a961a041d2a063a4006e9c1cba0769c2060e0c06eac2900071f46e81de0281b6e62b634074d81cf200ca735041a41da506e941cb807106ebcbcad643a041a31ca8dc4b054d9bd329f50ec106dd01b7c06dc999403f651416803f591410cd381c2a6a16b10ba9658059dd8f00060b59ac1a336eb001b6562262b06ea5685380bd04801afb63e4e7073fd8e0196c676006c01b64073a01ba8060bc1a0182d7b516b06e801d10f97ad9e41c260a5160136065a58fc0071c86bc1b63076d58801df062807495f075ec1ce706e9c182e0b0070b41ba556575507094920182a56b068c03078a8276e06dd58f98c01a3c3b03c4e04ece84006d8989c1d246b96bb6673af7a5068f58bc0071c01828068b81b61073955a41ba36260748dd075e4025904c109addae5994cec1afa7a3118b4006cfc1ce3561624074841d7706bdddab7190424106dc01af063163936c62b3aeca8641904ce005655ec5ff5eb0069c1d7306306cec1cbf06df54f41dad5f86210748f2a1486410a7070901ce0063f52c48f9f841cbc00b865605ac861018f65fcdc65219045807079ec6fd4b057a81b3f001a231ae3b25a81006801b6606d91cffb1be52c1b8ec65a04017d6aa06cc41cb562c4b5ec9fd4b048881b383a0622) (cond (Nat.blt j 26) 0x1063841c78073ef7214ca410658803258941065b40325094106bd01cfa062f01af06790ba9438041cffa84c92b06a3259281075f10bfb3f662816ea5771735ed6aa071a43073c81cbadc86329041af1168073dc0574dca8649057dc1977007e41c7906eb41bbf061c19cc1d75141dfc0749c1cf0066e01bb11a55280ba5328041863a5c943a045badfb29681007d4186a06f841cf406ea41db66c1c615772a152411b0078bea325968100a8644055aced01bf2328540a041d27571a8c943a041bac075007bd5070ecf0a70f0071b41c6f0c186a0fd5381a70fe6a51abfd96419041bb4765632061953f40071b530a50ee071aca53e06ecc186408695cc01df8073a13f16a801ec0728c3b41c6a06e812071b0953d06ec81863666075a0ad81bb8073ac02a15041feca549076a150641070d4906f841868079a42845c834604f81380eb8528051b1694ee81d36069d4fa41b2e3a83ec0079c1df272a1a10f63f80c1d350668bf65042411726a57b90079418b8063985c85c40072b07901e6406dd81c30101bba076d01c380e5071881bb00738c506e981bbc0618c1b7807c077fc1dfd16e47206594dccc8d6d01d6072517c0f31ad16d173074c93ec18b9060aff65486411bcecafd4b041ba606df8182d16e4ff572073f018bf574007843881c3f06eb41ce000da84504037291c106df41bb7077 0x41bee72f0778818f91b226d009941d7d5fb078997cdbd01d222a656b063981d3e6bf6ab6f2077841a68624fec910906953246c10f0722073f02e80069c49881e23457c05b41ce2077c01dec077a01b3506cbc19a1063f418ff061072d90186a96f018f57b9076f83073fc19bb7bb612df723e5ac100183500a8655041b3406f9c1e3965be0193e060d9ff81ce7168dcaf98b040074901a6c23d168072f4c077f97ac1de72c8074a4bdcb9c1b73074d018f8074b4197c701deb06cc01d360778c462d061a9ba81ca9063073e9c8c1b32ca6d94b041d37b7eca6a040069a41e65063b5ec6dfb6568176a076d41bb97f8853d92b041937b7ed85a041bbf4ac62a73a001b60078e41d2206db02e950e01076e41db506bd295324ac1063ad890b7c0065c925fe061079b819b67f6073f41be55ac076cc1c7f063b00069848c81b3c072904f4032a48c1077a81caf072c5907ae81dbf076f41dbb6a0065f0197000a94250503c31235fb7819b306db01be20085430041dad074b91001a3d22e139065e4e0608c18eb072881b210749c18e906bf41def074941cfa301b642ff650c64100fdc95050101ce95e7066a421a25fc6b94af071e1694006cd4196a2818e60eb74380569018e1060b5bcc1daa400229341ab200c8655041afd0748c3ad94e0117300eb86405683aff66281001cf6224073c01b3a)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1079801d250749c183a59507cc01e35078c5bd81b7a06de019e6076801ced635241bbb368075c43b2192017623fd0ec9648043b25960107ae5ce81bb206f83257652c15fc073bdcc19cedfb2568109dacf062064fc1cf6001cf75fb12173b862a040341e2906dc01ce562d061d01b6c078b56078f803b65081073f81e37063ec03a5914135ccc03b259817b57631d7edf5f506100a8640041d380eca658041b6306dbc183b077f81d750740ec6538041c275f4b6ed94a04183773b642a046817c4006a94d101e2006d9c1cbc063cc67af73d624078901e2f073d01cfe061b43941b6b074cd5f019f3425a64c92b043d7f7248641073a9cf40281e320609803b261816ab078ac1cf0073c81ef2070f81c26070e81a2b070d81d71234076a81d3727a5f1073e81cbe061a42e01d69070a85074bd5e04077b81da26e36b80c18ef628421c96d94b043c41ce773a0fc001c6606abc18756b0001eef06fed598d8418f0061f01c65001d24072e8183d073d81865074cc1ea556040186706e881aef079a01cfa21cc89b7ec96a041bf5736077a41ce327475b842a06e3b25281001a7926a0788c1ce8073a81e2b175657e09070d81bfe075a41da200ca843057a01cf9073c41cb5061802bdbe01838075dc1d6000a8546041a21070b01c201f826206b070f82dd90e010c9061801e61073cdcaf723e52c1 0x4007a0dff0180b0758c032a194163b06ceddade9802e1079e81d31240372a5c1074f80372a1c1641d31074fc1ebb06d800372594106d941a2f064e41d7bdca8629043901e317790688019fc067e01dbc0799c1e391a61a413a072b44ac193a72000c964305c80ca19068167a077c41de963bdca8539041c763721261387a713d074c00079c81d29074dc8101cff7a806ea81b7206db818ee0798c1e35075d81c77172427061c049c02ea590177cc96521904006f805081ce00688419f507d85dc9c94ddc193377172372b078e00075ac406cd969c1d723d5941d21074d41e3f077b41c7b0fb071cdd90192c0778c1dac6e372f071b41e316fb069d14a18c681069a4195de77258c641064c01a286f66fb001cfe074e8c069074f0a77b0c1d6f081e3c071e03e0192b076a41dec071a8006de81e350719419fc078fdc981ba6062a0480006ee819c1d26130341bec301d3a079a41d2e074c01b3da8ec96a0402e1950153c101cb80718819f907ce41e3c6fd06e841da7099a59e5ced0f59f8dbcfe9094e001bac722423078bd0f32a190a41001e64074a41b384ac154ec1d2b078d41de3071c43c41ca1668071a5ce81922076e50e9689bc5ae448c1e270b8632805bc81a6976f001ab80c1801f9606e8819200ec9438041da10a8132660067cc1e24078c81a670ee076d8006ec41ab6781e66) (cond (Nat.blt j 30) 0x5d7299281061001ce607ae01bf107ad81cbe068ec193f07b801c25069f42267194f89fca001ce507adc19f24c1cb5068881bf007ad41ebf070901a70069f10a08b71faa5a812fd7800611610019c8e0006026100194cb08ec006432becaf98b0403297fe00ca0182300180c9cae00326ec7f96b04074c90bf403232fd0154f001a32120064c80ba4006cb954fc001c2876d001db457400e6aa001db150bed006ca81caf07aa41bee07a841a6606fabfb2a1a4106edcb1402a61441077c01de5061a81c2f6666e906bd81bb8079f54aa50b686c12270fc066e452ab1802a440c12e3074bc7cc1d3f00f2f62c1caa07a901be9069841be51f71ae075d01d6646446500a9656045108903e488c03b21d01070c03b1d4e016e306ec8b801e771ef001bfc1f3075c01cfc07df5d841a31068f548c1e7606ec5b881c6e06b858ed58c02818601fb00bc09072901e7e06f8c1deb065ad9801de71a8060cc7e87fc8e01b6d336003074f400c1d6200507adc0101ebc0042eb00feca504008ba41b36001d6807f4080640651426610ee06eb41e6c004071ec1e75068c81bb607a801d373c80759490610759c1db1076901f2206ec01bbc0f4079ac1e2d076f9cf13e01afcdc853090418bbdca8219042f419fa001e7d074d0c15e07b079b81caa064ec193975cf9cf41e60078e82076841c3a064f5d941dfe 0x10020c1d000cd06c840108065c00142066e40141b0019000b542404010a6f0004181d2f003141d3400307b84010b06784010a073bc0101ef40040798000c1e780031d79c00860629c009700306fc40081c28002077ec0746141e34078a418ae071cdcb4196a101ee7074a41d335f3073d419b4066f81d270748c1d2166370dd5a3b936c076ecaa96062e1b077f8dadd7210e8106bac1dee071eb1f6a5a81002078981c706818ab72a0c1cee181ee86a7070b4009923a2c1db707b8c40df75aa979c00fa06f948e41db601707d8818a8287bc187a001d6007f859069d41c72071b01b25078888dc7b81db426467f2d69c06da06fd01eb907384207aac1b787f6078c01922001bf307ae01961681ce807b881c2707ae81cb8068943552d01a234c1ab153a56e38f)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c5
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
