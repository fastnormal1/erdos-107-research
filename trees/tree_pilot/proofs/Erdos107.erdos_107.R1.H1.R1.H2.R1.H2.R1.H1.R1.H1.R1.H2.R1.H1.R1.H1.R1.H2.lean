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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,true)],[(2219,true)],[(1110,false)],[(564,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400fc0b7650804007f0ba72080401320743208040130064320804012e05432080400ba0ba81080401310ba210804012f0b8210804012d0b7210804012b0a72108040129086210804012707621080401250b5210804012307521080401210b421080400ff07421080400fd06421080400fb05421080400f90f204321080401403fb2d010040f800edcb4040000007f043d403b72c81003cc03b72981003c403b72901003bc03b7288100400ca984040000003f04032a600100d00ca9740402403ae1d0100a00ca87204020032a1c0100606400ba8740401018802ea1c81001d4000023c100a98710407402ea198101b00ba8640401403e6194100300d9861040000000f041a40261d94101200ba8540404002ea14810018c0261d5410019002dd95010018802dd940100180029d940100600ba8460401002ea110100000027c100ba842040500261d14101800b65430405802d9504101400a654504048025951410100096541040200261cd4100c00654350402801950cc100000007c10098725040000002f0401d949810000002bc100654230405802d0c90101400843200404801d0c9010100064324040380190c88100c0064320040280150c9010080054322040180150c801004004321604000000bf04010c8081006008210204010014840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1005f89c83fb72e01009c03b726201005e89b83b72de01009b03b729e01006bc3b6a5e01009a03b721e01006a43fae1e010069c5b43b6e1e01006945b8372e1e01006983faa1e01006903b6a1e01006883f2a1e01006803b2a1e01005f8372a1e01005f06e83eea1e01005e86e03aea1e01005e06d836ea1e01004f08c03b72da01008b83b729a01008b03b725a01004d88a83b72d601008a03b729601008983b725601008903b721601004ac3b6dd6010021770059468c2ea1d601007f43b719601004903b6d9601005f42ea19601006cc3f9d9601006c43add9601006bc4d02e9d9601003f47c43b72d201003e03b6dd201002173004c85c02ea1d201005b82ea19201005b02ea152010049c2e9d5201007903b724e010021740049c5942ea1ce010058c2ea18e01005842ea14e01003903b6dca01002171003f84f02ea1ca01004e82ea18a01002f43b6d4a01004d82ea14a01003c42e9d4a01005a82dd94a01004c02ea10a01003ac2e9d0a01004b02ea0ca010039c2e9cca01005801d94ca01005e03690ca01005d82e90ca01005d03210ca01005c82e10ca01005c02dd0ca01005b82d90ca01005b02190ca01005a81d90ca01005a02d50ca01005982950ca01005902150ca01005881d50ca01002c03b82ea1c601003b02ea146010029c2e9d0601002a83a02ea1c2010028c2e9d4201 0x40364a9654390403622f398654390401a333ac9875290401b4338c98742904033cf96542904033ad9654290403382e99865429040126feda919040124feda619040122fed9619040120feda3190400fefed93190400fcfed63190402bc324987631904016b32298753190400f6fed431904017a2fe9874319040134cb643190402b19864319040136cb5431904013e98543190402fad6543190402f8c6543190402f696543190400e4feda2190400e2fed92190400e0fed62190402a02e898762190400eccb8521904012cc98521904012b2e29875219040277986521904013a2be98742190400f4cb6421904027198642190400f6cb542190400fe98542190402baf6542190402b8d6542190402b6c6542190402b4a6542190402b296542190401f60a0fed32190401f4fec32190401f2fe932190401f0fd932190401eeed932190401ecec932190401eadc932190401e8fa932190401e6da93219040084e801e30fe27798732190401e1fe632190401bffd632190401bddc632190401bbf9632190401b9d9632190401b7a9632190401b522098632190401b3d9532190401b10ad98532190401af96532190405ffb6a4241002a08fe61d50241013fed930904047fb58c241008fe5950c241002808de61d48241007b261948241009feda1090401ffb644241005fed61090400ffb4c4241)) (cond (Nat.blt j 4) 0x61ca4c6c10108618a4c6c100ac214a4c6c100b8610a4c6c100d891921e58c68100bc9ca18c68100bc1ca14c68100bb9ca10c6810118950d8c6c1011815098c6c100cf21f15028100b990da1ca582c100fae1964c2c1010e19524c2c100b810c21ca4c2c100aa610a4c2c1009d21464c2c1009cd0aa1d6442c100a910a21d2442c1009ba152442c1010a9952442c1009aa14a442c100a9a0ca442c100c88ffa1e55028100c80ff21e58c28100bf8fea1e54828100bf0fe21e50828100be8fda1e4c828100be0fd21e58428100bd8fca1e4c4281010d0bd0fc21e484281009f9ca10c281010c15208428100fc15098c2c100fb9509842c100fb1518c828100fa9518c428101098fa151884281006dbfb65924100dd8efbe61d924100dd0ef3661d924100dc8eeb261d924100887721d5241007fcedbe61d5241007f4ed3661d5241007ececb261d524100ed869bfb59524100ed3b259524100ecb7259524100ec36a19524100ebb2a19524100eb0cf726195241005ebfb6a4e41004affb29ce41005dbfb658e41005d3fb690e41005cbfb650e41007d8deb261d0e41005bbfb590e4100cb726190e4100cb0dd261d90e41006eb26150e41006e4dc261d50e4100dd3f5950e4100dcb71950e4100dc068b2d950e4100dbbe9950e4100db329950e4100dabe5950e4100da365950e4100d9b25950e41 (cond (Nat.blt j 5) 0x4056564ba83a04057e654a93b0403bf576875963b0403f0574874963b0403ba854963b0403ec570874953b040574654d92b040572654ca2b040364b74c92b0403f8568987c32b040360b7ca82a0403bbb4ca82a04033cb7ca62a04033ab7c962a0403ee87c962a0403b3b4c862a0403b1b4c762a040332b7ca52a040330b7c952a04032eb7c852a0403a9b4c852a04032ab7c652a0403be87c652a0403a3b4c652a040324b7ca42a040366b5ca42a040320b7c942a0402feb7c842a040360b5c842a04033eb5c742a04033cb5c642a0402f6b7c542a0403aa87c542a040336b5c832a0402f0b7c632a04036bb4c632a04052f2ecb7c432a04052d32eb5c432a04036a4ee874962b040334854962b0404a24ea876942b0403314e8875942b04032f4e6875932b04047b865932b04033e4e2874932b0404e6654932b04036e4be879652a04036c4bc879642a04036a4ba879542a0403684b8879632a0403664b6879532a0404f13644b4879432a0402fb758642a0402f9758632a04032a748632a040328748532a0404e72f3758432a0404e5658432a0403f2932da1b0403f0532d61b0403ee932d31b04037e4a0987c31b04037c87c931a0403e8632a91b0403e6932a31b040328478872961b0402be852961b0402ef842961b0402bb472875931b0402ec470874931b040474654931b0402fc46c 0x69fb71a8101392ebb65a810138aebb25a810129adf2a5a8101292df2a1a81011fbb6bd96c1011f3b67d96c1012daebfb1681012d2ebf2568101b9d2d2ebb7168101b96a3b71681012c2ebb65681012baebb25681013859e261f596c1012fd9da61f196c1011badf2a5681011b2df2a1681011aadf299681011a2df259681012d61f25968101192df219681010fbb6be52c101ab6a3b7128101aaedfb7128101aa6dbb712810199a597692c1012ce9db652c1011cae97652c101983197652c1018fa997652c1010eae3695281010baddb292c1010b2dd7292c1010dae1b252c1010a2ddb252c1012869db252c101092dd7252c1011c61d7252c1018b10fad97252c1018aa997252c101182d72a528100feadf2a1281010f2d72a128100fdadf299281010e2d729928100fcadf259281010d2d7259281010cad721928100fb2df29528100faadf255281011aa1f25528100f9adf215281010cd7aa1d6592c1004d7253b4ec100faae1364ec1004c725358ec101082d5328ec10189ae9b24ec100f92e1b24ec100edadd724ec10108e1d724ec100efae1324ec100ec2dd324ec1010c21d324ec100faad9324ec100fbad5324ec1016d195324ec100faad5318ec100fa2d72a4e8100ffed32a4e8100e82df2a0e8100feed3298e8100f82d7218e8100fded31d8e8100fd6d3214e8100c969f194e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x53009631404056050b76507456227d6b0289fd2e4cc57aaa3b596815dc00fed6504ac47d7655086414f36730fc95480725798ec12b0532610b07725842415352f0942d61b057f8b00b0fc9428041a94e1cf582a53f10095422041d508201382f42e950a01a54c63b0695324ec14eb2a42725bb4ec12418d4b8bd650b4c6c15f5a8ed94a0402a406152f7343c9f1c1701744b84ae27200d6323072534cac167727e33edc96309077258c64136a426310a049e5b526dc9543904ba83f254a015e6952d31b06a3b65681009e9d858a59dc593659086411921654d452026526366e66a962d31b043f258a0137ddc96439049b14990c68102a1b252c1289d56f806b65a35743f43ea66f63546c0ba64280451210f90ba6528057dc98299324ec1dc9320904026d56f3ef66a3e55b21461c8237258f8adc026c527253dc1b81b03fa9d6015b056d3ed3e36685faa75c94b0403250d41ec9431907725086410543108048c3724c42416362af00dc8d982895997cceb0190052aebfdcaa04073b528baedc9a0404e8edaf98b04066e4e6edfa98a04066cecfa98a04066aebfa98a040676ebfa97a0406754beedfa87a040673ebfa87a0404baed9fd6b0404b8ed9fa6b0404b6edaf96b0404b4ed8f96b0404b2ed7f96b0407214eebaedc6a0406ffa9edc6a0406fdb8edc6a0406fba8edc6a0406f9527 (cond (Nat.blt j 8) 0x13a66f75e16a3072170c54d63b046a7c642a069f194a81652d31b04284037190c1471016f4cd0e819f4ee9a8c182346c517c57bc01950801642930b0594a4c6c100d964006a3659681a8ed64a05188cabb58c8241011c02dd50a0100dc9330428c2840295090177613d00a85230715364ec1008542005e2be6756f36e3666a84c93b04d84fad2b5682df659681016b0c8d6f83816b90ec037250c100feda5056f8036a18c17e76af6ab6fd1ea0b71ac0ad1784f66b966b0b65b3f9642190590a4c6c166f3a857b3280f44aa5a10ba5208069fb61281c84d93b0610b646c1a5c842a0402f80b52d68db6867bf6a76f51e20a00a50b0ec94309042c078ff25086410b12e22e057d0b26eb6e736233e07f63f6e307ca7c962a041e8fec280ebcbad4990c281002c0657e7a3437465628a7c965a041f4ba8400c9635041c81ad494b8cafdba9b98dacbac19c1d01cd5e02b4cf4ce58e9af81de9f254a81075014ac2b03fb262015793a633e2ea23022e22c5316217ad241981d1b9c87ccb8ca98f5aec1a842e83d3c327b5968147b5721bd7e9f250a81018954d63b041869f150a810670f94f3c54ed3b0405236a600a743405dd0018c4041541d0c4201075310804b876550c641dc95319069f25528100e8dafaa3b65a8107b5690654300fc965804700962170725b4cac1dc9621905390018c8441 0x1018f8ed5bdd3b5fe4187c7b26e65af165ca6d94b05ad803fb65417760b334182e72272e009842105083fa50864153d4117244656341432994a010fea6580568e9bb692817a14cce80636061d1ea9af969dabdcf02b41824229a75e94b05000fea7405be116af57f49df90337018ccea999459d8d42a9ead9a5700edca0051061c1db1ce1e992a49cd5fd56fa4e147d0a8ca7d94b072a3652c1408c403f29c8106085bd5fa9b89adc3fadd60100fea7605bfcfc97bd5f9aa14c02e98ca01ca8d93b0729364ec1ca6d93b05bcc3f290a010fca658050c87e9886dfb69a81a42d91b042dd90a0176eda4a0404f167bca8d96b072a3b5ac147b1b3ca8d65b072bb662816a84a92b7017f50e0dd18bc4c429d7fc1d18c5dd43fb296010feca68043fb29e0112612007207a5394a95aa1b64ac1a86d94b047a5cf9bd0a9c1b52cda9157644cf4fb066a86d93b069d724ec11daada816f0abe15364ec156a548632a042dd4ca015af7631602b4b7ed85a043fadd201017c10ad8884917c9e52f2ad06762417d0b2a85d93b054c0373f32c36e00d9623056d97014e95b1591ad56172a74c93b053ac66e4542961b048980760009321504eb0e90cc9aa5bd5ce45d958150a4c6c116d0a000dc95104033d4215f80fa5e852500dc923052819c69d724ac17304731b50b14003b64d415b14e63be3fc)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x50dc0572624007542604182206c0085211049c803a145016330fb24f8ffa4c4241c54e93b04066550cd9681ca95b018b800eca8704791ac85aaa3b64e8157850ff9126826c1ac00ea8530403aa154100ec85704c062e1fe1fd3b25886413e87fb00b742404ad76a10864117c3b00c21a147a3fa1761a31a237e6a71a5018a4feccfc5f44f0bbda98eb45e802ea178137a54ed3b07213b4ec13aa46c3b42be0843108045b57f4018c40c1caed65a059f80635007532604f94bbd8b4063300b73240402dd4d014ccc8f898ed13f85fe1403f31b067e0096437045f58e48e03a11062a8fda5934cac1a86ed3b057e803ef6aa1ac67a062d9df9fb13bcae4f07b0818622792311f91a70f91a82bb1a91751321aa3bb3b96761ab7e47e01741784374a97ba3634f517a3e50fc00fb9aa5ddca905a803650d4100d943305decad863f67e12dedd1896803a86ed4b05bb47d5ce16fc000a864405db84b36590c641019c039da91a8aa13b4ec1da84319057bc6800364c8c166b3b200d93130402dd490142a7ad019a9294f85dc0aadda9db99f05f99b03859f96a53e52d4382a17652c126a77372970a069072276765a84d92b04187c7320ca63656b4674210b751080403e77b20b75208054a10c68146d9643109058f54a0c4281a83d91b0406607600b76746b90c9b4785dc9c910dcf8d8baa1364ec1 0x45b8cc0ba8353c4b87210619f10f586c143d018f96f98c1fecf2e0060e40150c4c10649c8d9c918847a87fc7a46e11dccf46e405f077a1205bc064a1cd550618d3812d13b8f1bb5ea00d9615040364c44130ed9af4300d963504186e46747b0b20a667f00ed0ee12f08c5bfd9a8f1fa6e1202dd0820111beb654c4241a85ed3b0539400cad859849d094c4281621007e47bd1987c003ad00b754404da8ac88a07dc7b51913987b878807ec1a82ff6f20a601bcd2992c9789db16b818f80b85f65f20fd0b54bc7b92fe7eb3aafe96319045136a150e4113a0085422059bc07792a866413c00183e060f163b53006ed5285bc7660ec5a8063c9e7213b2742c98b03d418332c180188312b17d3fc08183d42a54f018e598d9ac18c9c44d4bdc85eb12201bad499bfd698ec092785ba76462a0f3060c42c018f066c20183b0622f6a8eda4a0455ed5236e82a90b4c6c15742303ea4b0fd631090449cfdd8fc4849b72b65528101485b9818eb0ab5b573f6250ee060b1684eac46670dd2f1060d89cc2a04dc18cfd4663d5e526b0fca8d954a04042d42107818c01db49f0a5224e8a82d91b05af006e14fc5b073a6200e90609c298e9aa3658a81fe96219048d80372584157d3b95790638c192b6bca82d31b0419267f900ea813046060b1097b64c82410dd949d13e82dd5020102a3a596810ea6a0) (cond (Nat.blt j 12) 0x401d0c5416b46b256c12d3a8062ccef0ec01c723b59681737150c6416a07af4aa00da843042bc037211c106807622f7753b4260c95d63b053b400639c18e5066b53812d10b9c90036589410797341fd00d9321053e93c8cc9bd82f321bb4ec15bd5b9463da862190618aa46c17a666d76a96da93a064ca842c1001a003fb2901063c45b418f51f8770063f03fb21e017776286ba07f0b80e4062e448cde0ca8d7a1da8521904036a14c100da85504389184037215c14700d7d003b6594107d52f66d4771a70003b215416216b30b10fc323062c818e9165063b5da155824b7149809890ec06b20bc063a059018ec767536da54219048f323a952810bc0bd017f41969066908bd1c47c82edd801a80065a098d2c17f1ab82b03dc2e0037259c1218fc18725b686c100eda9504036a448173500a9611058e40372984136a2f6642a10b05adc89c05704f04601f23b5928100eda670590b686c1daea61a05cb4029840c1017b9a801f8187f4e842a4ea43a56a064e9799cbc6c8ed95a0723b65281952d61b047e509558d0d7257592c13764a06ff570017a59ec1e4187a4e342500dc855053910d15916e09d94f17c1bf723a9968116bc84d63b07fa9842414390608150a986c16a02fe2ac01ca018a017f00feda705ce5cec8ec6c43d403f7280100feca0042b97804905065a59818f18c971e77fd 0x1067ccf14193c0fe5bd23534e06080cdea3e5968158cb9ed43b5d0a01631a90b0580018f05a7009310305f85ba8c6a20f3062fd1f84b98c019757f16b606181cd14901935067e52b91d1eb47d475b0c86d93b052d41d618b646c100da913043b61960138bfbea588641018a9c91cb8192f4b22dac0183a67cf96310906a58c424148cb8b30f0018e60ed9658055f1b80021c84410658def8037258c13780e7062cd1c9ba003259481060bc48419687e4c8d965a042d0c42015ff4656bf77e4630e01e600dc761042f1c90192547e29dcdddcc9836a596010ea9658043b5d5201116dd6e43b5d0201060f47f1f9cbf9ab9d3698e8156103faa442417aa53f0ef75da63a05f8cbe806fb063f13dd3954ad7cf18f686c11b7863a91b05f81a9de931b6a4e817000a374192d1a9064c5eb01938799e41823665066bc19b10648946f7315a54f5aa4b0feb7280443660b51f6062842b95e9181d9f658c42410065323042bc06f3661066b49b85088e90f42c42c02ac02b82380093105048ac0258c081018f419a76af0a1062e0187a2690ae4f7b7ed95a048e08dcef00094cd9fd8ed9bdfe41e530648c5fc192e5019277a229bb43ac19a5483dc4d9ad5ab41fccf4efc18b626806f2672364f53bb237018e81e12064885f99b9fe0192d4c19267a1242c5bb1ea419a40669818e14b800742110500f5)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10018ee067981a3979ff1bedc844b439c19b723306788183e723062b5bbc19ac4402e1c84100ba7260419740aa065c819705f176f00dca2304a067ec5e09f88fd9e98e1ec15f13c1dd019a1065fc18a65220b76208053dc1e8dfc1f46c8da96a05d76a4e814fd7bd862a10b04da0182506b862da1b0400ee00eda9305fd1cb41ea18aa42c15a64f806400196a5e7062fc19ab6ef373181a2d7f06f16f5227066d818326e9061fdbdc18a16e300db7610402dd89413a524a375065bbb2a4c6417207280720b44b83e02722337a4077065d419735b44f45a2060003f42dc19a739bacdbc037298c16f0222066a818256be20e88300dca91045b5aa46e12d4ef407b56bc18690b6e86ea6ee0fa0b40669088019a80608c19af060adbc01979068dd5a802dd08417ad47d4750fec6580418a222fb7da96a06dfb65a8141e994c95e830019e61058dcfd9940061d31bb64e81553a4eec58598d885cf42a5fd002dd8901ca9d91b04ddc07ab0f00aa065e87d8197e7f90669418216e6061c1ac81b9d6c3f6596013b37436dd520112113c061a818ed63e4ac2819371784ba16cb7d962a0402dd098153c77a141827115c18e0198e0093205058e5384024c40410a07eb38d70f40cb007ac7b00db01323812d00ce5ba6df698e8157c01a9c19737ee48ea43e018e44a34c1861239065e9fd9441aec1865 (cond (Nat.blt j 15) 0x16ed12e06ae019ee067c818a67eb201ab6065e04d9652190440650b86328045017b95065f5bc0c841879067bc18a3064ec7474b8ed96a04e94e992e4ea018743a9376635561066e00063b8fd9f801939017adef5bd49f76a190e41da86319042e194a0143237422dd94310905498c428101794c065d1b8ce9db9c18704af060e8196e065c859c48419f106799bf5ae4b908991bc192e2612ddc457b722a005420004326d27647a065a76a10824122e06a8089c1936001a2606391ed8192f37326643e00186a5e12019706e3061b1be4b811ac196e222064a8776d067888f51bc3fad96014aa6b422e6be3a206a9c19bd065a419a31620fc067b019b5066cd7a96b92b88adfb81a39476ca8e93b04193a268064c88fc18f067356b7b90618802990881263b6eda4a0403699141064fc981bf098805fd6271fe06abc0061c44f03d819e6069a1cc9bf898818bc067c419ea061b43dc186506d72c77e060ad0061dcaec037219c17213483fb4231e20f81723819ae00db857043e43d83066bdf805c8192709d91880aa019a353c00ac48895bd8b419a2001a640609d4f94e0a99d8b21764ec1b54d93b056f002d50881066b1eec0062b802e1d4410eb7548042dd506012a50b8532805b5f47b673a066949a53f85d40063c01a206c5f4a8c467f63d7b5065d839019a45254fdc8ed96a045d0182f 0x163962f0a0067a1cec18e4dc94319053889f402dd4881065f8f0727e706c80bb9fa42d4c4201068dcac8192f7ec066dc02619441064dd6063c93fc99121222a376dfe943190477b8128b7da94a06a590c641061ec03aa5041066e02dd8ca01b76ea4b0401b016a068e8f00dca83041a64063801d019b64e312b843a91b054f819abc86d94b0402e19101018a4a063981c019b2f94310906a50c4241473b5da94a04197f061e50c6a42c1018905063841ac19b34ee06bac1a21069b0eb076f823d3250f686c116f33086da94a0418a3943a10b040620067066bd3a88bdc8019a90678c6884f01a2c0688418b541bf04f5c2ac4b6255283b7658c824100d9645048cc52377b20668f21bb52c1b86ed4b0520c863280405fa06106b8419f7066a5391617c13606898a6f61370668dbe8a992c031039ce89fb01aaf067ad7c0f2296fc06294ed4e983f0e9514600b86428048e06067919ac006afc19f51f9067b419eb6225e65aa26323462a1fd3b3061fc05f77819a66f906289bfc5e44cdbdd32a30688c76f31344e122606b80196e06681fa41aac067a0c72118197c4b700ec865041ac722f3cec43e03668067855a95e8dff197b4ec1061f006c19a36f6061fc19f5062a53aae1bb4ec13af061e98ecdf019be567005d04b9906685bc8e27e1dbf1f901aa70678dbd0187d6fa067f80372a1c1)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1064e01b62069e01a3e3a162d1dffc48d4b5697ea5086411b443e063edab6ed84a0419fc7b90c1873864d93b04bf93007e46cc1aa307806b06ab8192a0be068995841b3e069d01a205376790f23001f81b206a881dc1a81aad064a42f419ff52c064cc1b3d069cc91e27fa842a91b0420619d9fd98c1a680629d89cdec0065bd9d02ec1a23776063fc1d419311c781eb0dcd3f818e77a4550bc180197666a1f61b006a801a01aab0649d4f8a8c19fd069d41a692b3790801a3f066ec3fad4a01864a93b05ae9ba14cad76192817fd1356e313b132467465b5ed84a0613698e81019b82d4f42966406f064ac19fd53827d770063e41b35069ac19f71f01aa069e81a6f0f616252000a963506a590864113700a943305e84037290c1c96da4b053ac4e4b943d06068f8aa0fd41a347a9fa9643905ac1ae8bb90b109002a4c4c153db7ed86a05fc01ba19368ec1007986801a70065601a7b063dc19210ab06cac1a610689c183666e632068dc187c67e17e5fa4287ee063971bb61281c84da3b0610b686c15f30198029c19e91e217c069b018544f6063f419ef762063ac1a2306985fd89067853a8af12c04060c99a98b81a3355891f9310f686c1c4da93a0418bf178018f429019ec73f063a064e77818fa5270679870669054e10678be590c6412d0c04c2d76992817bf643a91b040064d018e2 0x10a50a6068b5ae9af03b2196012f4ec8f94b043a429c06ad0f4068f1ebc19380ae065a9006a8841f97e53ac53706698bc81dc19f4081b70068d08067e81f90e4183d0a50e801ab0f0f3068edeb819370ad065a431f87e43ab536076067cc18307bc22e1e806ae02801aa10e1576068d5b081cc1c41c928006ab383c81a3a7ad064d82b01968087ddf8cea94d4ba81a7622d1e706adc1fc1ae2064f9bcc1837068d15ac5bdbf41d419f26c1aac6418fe5752ba46672117516c4a147f75c01aa8d22c1e606ad82ac1f81ae1064f419670f1068e55d0ae5eb01935068cc4c94f0181f801854b0ba41a756f2181836081a2f56a16e1256fc07917546501aa4c0f0068e08ac7941ab50aa06599f7bf06052b2e8069d1bc45060d5f84bb81aaa325066886069f81b7006a9818a306db837e90618d232f464064fa93109051b006a7068baddb652c1067cc1dd0c818360a00e101a94298196200a94350470eb068cc8987801ab069ee9b5262e3069bdbb1e060b802a4c54106a901b512e82ff393dc1a7807706ae8781e8c1a2c00ed984044bc3ded7b65281067b95841920652910b0459c02a440c16c192042b07d001fc193b0e5069859b03062c1ab07a818ff00da932046dc0069f438c1a2b77e0649ca941af10bd06d94186e069bc02d4c9012f76676696a51fd1b706a9c1f01bc1ab2064b81a24531) (cond (Nat.blt j 19) 0x57bc19a806ed81af06e14af2fe244edbfc1ba5612c01a78567b6ec94a0403fb25412ea2419b45a9181882c8fe4192300ed93107b2bf66c100eda350568819a1da94219040068c41888063801ae16b2069d5fa019792f70087521044cdbdc1b7d412a01bae06ba12cffb210e410f506567e066a42bc1e018700019287c56f5069c9f9419766b90648579c1b64069981bac06b99add2955cc197a2f55e5065f9f85f8c1a6e3e7ecaf98b041a39b6eca4a07721086413685c18f84806db9c1b77292881a6e7e1065c81b7c06af01ab8473068d1af55b5fbff7250e41111f9289cc01a2b0c19a94a47f2065ec3fee3b25a8101b91806ae41a6b7be065bc1b741d1fd1c01a3156a47c4a0730068b5cb01aaf6ba7ecfec9439053a51d158c1b7806ad01bac068e81a70dca65390772a15241633066898a90c681feca4390406be06995ee0196906db81a6d069841a6306e8418740a7068fd5b15a95a15901971066dc1a2b067902bc186e2c2b0306accc8c18b20f9067803e002a1914136f38197a01af10061c81a3d0698ded819670a5562067894b01b6c069ad5a0196f7b406df41ab7069f418ae6e66a806abcc0084313059fedfb21281fec83190710f646c1ecfd98a059cff650864176ab7ed94a04193801ad08fa94319042b51f51e43b83d2dbb212812f7dc8431905aec011ac07f018347e8 0x418ba3f16263819644be46b5240640654ea526ca863190419fc54b863a0428800b92c1961062a52edcfd3a19b4197b73306ce819c037259414ef0669dcf1d8371908641fdc963907fb258e412f457b4fd4b87ad06aa8032a1541a85c64b0772950e4100b8542053eee3b25681067c4006ce01b3407089cb58fc1971018f0206ccc18b672c067941970001b67064c5cc72a590e410c1a270678d3e0183a0ba9658041ae6062ac0069802a819fd736061d8192c0076426041b26064b5cb59bffb2a0e4106cf019f150032d9041fec6439058d018ea065a12f5c801b27472a190e4100ca8650402e19081293addec1a78a8c965a04ff83b194a011819e2feb64390403ae99410eb6528056e12e819772990e414e7001f1ca01914981981870a85c94b041ab4001e9fa0cb3fb24c641fdc93190772a10e417d38419b8001a6706891db0187a4be4bd0188c18b906df81a7000b864004183e137066ac1a2206288187806bf52eddb92f00064f01be006a981aa206be9fe5fddfd418f5066a99329063c5ca5bb5bacca01af2064d52e41b746b35f95fb5a75a5067fc19b206de019ae068941a7a06cd0b1604edebfd98a041a4192e57442437eebfda7a05abdaa7f6908641fa8421906db6a12815b04bcdcaf98b06dfb69281ebfdc7a041a78c74d93b040068e019320693cbfc1a7c7ef06681b8c192b))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x460ad00c93150402a4c44100eca9504032a448100481fd01b7772a728952a31b054aa4c6815eafeca9390400fc068fc1bb6240372a541068c81bb10648418e1062a5eedbcd7955901a6406df01b36066cc196900eda81041976063a2d53b0ec14e20ed8528041a07b403ae1541b54dc3b041a37fdc3109054fc00f47a00a206380198197c071ad05386a406cbc18a0061f99a98a82dcebd0dca426101aeb50efd0d0706dac1a2f0eca728054c54bc1be367342872a631a04edca814e400f10640eb64280418bc422071842cc196e76a7a006dbd9c9cc81bbe00eb864054ad4b41a68b7eca6a04288fd81f7aff71a81066a719364ec101ddc3add065cc1c621d4bd9ec1b2662142e623068a9984196d06ba019714ff47906aa18dd083b23e5ac1dc8f96b04037219410688d4c924284323f006afc1af5b7ec64a042e9df5d87b3f65a81478066880073062c570659dd06d8819a773f06af0706c818ec3009642304196a4f852a06a84fe549c19ff0038ddbc1afe6394fa06bf019a573d062bcfd44060c54a81ac4e2dfb25a815f80eb75280400e076c4f706689ce81b613b352806b7b8701ab51740660ac0a70aa52a0a806884006685ce41b6006d0638c18af0649c1a6d11b7018b91d6c430086422045c81ab90655267b243a06cd5bb93ec18b2564002f418e1069ac18ad00b75420445ae (cond (Nat.blt j 22) 0x15bb52c06ac81a250b5420804362023000ba656055c95d15cd6dc1a3e57d22d0b500d066993bc016d20c070fc19ef3ed130159093bd0e01a2106f90adc016c2d8e18f01c1cd001c5185aca067b4fad984032a18c14ec43506adc1cae067f81be100feca5055f4acc00c1b2900306bd40141936004065a400c1c7e00406dc80101b77003071bc0081c70004fc1ab60ed064ac1901bfb069d82c4a7b97b73f406885bb4967d1725b114032e18410ec86480419e346f06eb7ec86a041b91916c0019ecc1801bf7069c82b456790f97b5067f4032a4d810678801d509016af06ff01a780e7864ca3b048fdf985e401370819b506ed9ec5fb5c06fcc1a6e0a906fe81a7667906a903cc5067cc5bd3a5dd401366c1aa30e406edce06499ab0767410357d1a71a9ecaf96b059ec07e013406ed4c641aa1159c930fe66a3ff06eac18280e21f5605bda819d81bf0069ac29bfb2a464116b0ef6a93ee06fd81a72426fd931090418342a24e4060c03b210a012a706801ef04c01bb121a981920541bf3069bc1a7d1721390fe63e0703fb1a606e9c18241761d6996885aad7b21281115d81831da93109045e41a6beda31090407b8441bef069ac2e819721a7da94319059dc8c807b613312412f571001abf129381be5069801ec19b17af069d8032d504106d8c1b5ae1a9bfb150e41536feca3190403b29541 0x41a64069981b774ef13706bcc4fec961907b27d96c15215a3006d41bc1d01b03b819a967f06bb0d062ec1881ce9068fc1b741345e2063e41a634ec06984032a14c1dc8f65b057f41af4060ec1aa277f06ffaa1718ec11ee3b5968106ad9cb5defb23d96c106bac03b724411202d5d4db56b01ae0b8ec94a041838061e8186a06ee41fb21354ec1001b81a402e151812aa06ed969ea1318ec15a706e9418760018c19c1901a0180388197d67306b816072f41a2b429070a8182f52b5b867b40612dfb256810f90eb74280503e7067c5dd55c158d7bc01a6065060b03c9245dd0197856906d94f4bdb8ed95a043c81ae0600066781b211a40636c2f4197866e06aec182a5b30eb5428041cfa06b9003ae1501071f4032e1441067ec3b8ea80214c80106dfc4fec960904a062a72a358ec14f206f9c1ab956201c66300ec954055fc3b150a010ea157940519442cc196e66406ac418205a9061b8187206fc41b6f7a67be0e7ca8543904e882e150a01fdc5439053ac263d0e857a06ae039978401760e2ec9fd6b05ff41a620123d33819f63f406fd41caa2b72190e410ac0659d8f41aaa5aa081cb72274f5665065d41971065bc9e82ac31c1ae04a806bc81aae5bd06ad08cc60619d3bc1bea7a30102d44913080ab065998f01aa95a9072a14856994806cc2a89e76a550e41141abe4a606bc01aac)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10ad1f40ae0af441c79074fdf8019fc06cac187206ad96c16bc1b2f470065c883757a606df81c77069b1fe8dcc5062981ae506b9d9e04acdc4db54a4dd803b2a0010ec8538043b2152017ed06ce01aec064ac1965534376001c7b0aa1f0341c73074dc196e10c7a8071d419f806c9c186e06ac94f6a1b24ec1dc8631904cf81b3b065a82f46a801ed0a9281c72074e1ee4183fda962190658a8c6c133f06b801b28068858f4187d1e9c86da3b0400a80a60a41e90a3181c6c4650659c1a617ef074c01c6e0619c1c72067ac1ae6067cd4b3b1fe5ac10b40ec754805e8c375ca93a046882d01aa23aa7ea062a8cd81878007942842071a8186306aa41aab6372ec1e30079028c2842881fc1a66071073e0d072801b3106bec1f0272c6b606fc51c0ff9599ec01c3b074fc18ea32e2723723734210078c2941f8288c071fc1afa06cc01c0186710ee8d00c9615056fc384388ef050818680735646ae6b2072073d01aff3be06bbc007c0698c1a73064e5ac4fed088007b07f1e0241c7c06bdc1b2d069891801c61062a818a8070dd2ad1b1fb0fa480bf6ac117bc1866069c81a6c6b0ecaf65b07fb29864172c3eb001e01f01a3f46943d070f9cb43b254a0106ca954219042f41af87ff067c715368ec1001e06e41a3b062841c3046506452d7fd069954904729006e01941cec068e81bb5401a62 0x1073a01af3001903ec4901897121417f418e875b542a042fc02e550c1ca95409041ce000eb95404706efc1b756aac954319041a23063f5c9c1a2b1b300ba956058941a3006fec395b918fd0a2e3aa5681a54dc3b041b7b166ebfdc9a0400f7648e10062f999c6841afa141930070b438038420638068c691a886a41b790120f6073800258c8c106c940258c5816396386f56fb07d003d88d03c8f0f317d062e998c3946f19f1be91cd8dc18bc63806c8c00f2583d48ccb28d503b41a33068c4196106eb818354e8072d070e4141af55b6fec930907f724c2410096321041b336e267a66d06dc56b0bc19e0b90bb98f85d80483b90291183068bc1baa068b418f16340e26326bf00ba6540400ec401a2d06ea01ae1062b41cb206bbc1d787b900206dd40201cbf0080e906890028e00dca850402039438468c0202fc0329d541006224067880141bb700ca7650400c1ce00030738c0081ce400306cf40081ba0002e02e42ec7f02d99072941ca10759c1a24061e9fa01b3306af96e1e9854b16f26ee071f419fe06be41a26068a18062c04cc4d1f91bb03a01b69a85c93b054c01bf0665dc85219054fedfb21681002cc2dc2d42c42c95071f41a2006cbc187606ae81c7b074fc1ca1474065d8c51f81ec02141af506891053b06d954e14b41b33002c47dc032a18417fa0eca65804ee438c00b3) (cond (Nat.blt j 26) 0x400cc4479000c1bf8003175101f4010180507b0060a94a000869ad8020573a0080640b85408040181c6e00616d06a8801c9676009641c40206221008169069e001ddcc0181968005069b40145941aa60051645c1a4015bc00101bba00306ff40081c220028c408a801e01e860a113a0ddd018a207206d881c57f08a1ba08a5ba81be126833433e6ae1e6001d82884f9af018b1725069cc0402141e513c4f5ab419da8c773e7645f2129002073f800c4f8a700084f44b0013307c201d4c341b9863506ec54bcfd41dbb073dd9b418ec073ff295086415e46720ba5408041aac73c00611a008135076ca95439040184d9500612e4ef0051340eb54080400c1cc1978002066c40129127070067b024af5f0071ec188c060e98a41ba567b661065d018e0073cc012c07006e06807106f1266d8a06070c18a403258dc1854c93b05fddfc59c019af070a81db6072d81c41cf00e00c18f1062c59ba55318ec172a7305be0f5001b01841db4073b8f901af506bdc47bb5b46620c1a7d0e56b306ea8006a12106906b0605988c19e61c606dfcf8c6c58ec1b2a062e818bc066c81ced0709c1af4065b81af6675066b018f0060d0183206cdc2dc2f437ba5b3661fdc9619041a7b0e36b106ea002660681257819c2c4037254c1dc9f65b058a9ab99841ba5064c02d01c3f06da42edf801c6f0b7001a6b72d 0x10020c18da0a1)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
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
