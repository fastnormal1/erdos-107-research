import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,true)],[(1400,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4032a600101700ba9730400f100ea8730400ef00da8730400ed00da8710400eb00ca8730400e90f600ba873040081bc00e60f300ba8710400b600d98750400b400d98710400b20ed00b9873040081a000af0ea00b987104012300edc6604012100edc640404c0366194100f00da765040340369d8c100b00da761040340365d94100b00a97650400a200e87650400a00a900a876504007e0a700a876304007c077009876504007a075009876304044036e14010029c02a615810029402a6148100e00eb7540403002e9d58100a00b975604007800c875204007600c875004007407e00b875404008c001c41ec02e1d481001bc02a1d401001b40261d40100900c86500401c02a19401001e002dd9401001d8025d9401001d018c021d94010019802a611010019002a610810019c02e1d1810019402e1d1010018c02e1d08101400a8743040100261d14100000007c1009874304010021d914100000003c100876430402c021d518101a00765420401002a1cd4100000027c100a873304000000bf04021d4d810100076532040000003f0402a6088100400b872404000000af0402e1c88100600765220401001d944810000000bc10076502040400148410100e0052102040300108410100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1005902ea10a01005b82e5d0a01008d42e1d0a01005802e950a01006d02e150a01004f42e9cca01005902e5cca01008ac2e1cca01004d82e94ca01006a82e14ca01002229007e88902e1d4601008882e1d06010068c2e14c601006842e1486010049c2ea14201002220007bc7e42e1d4201004b82e5d0201007d42e1d0201004802e950201005d02e150201004982e5cc201007b42e1cc201003e02e94c201005b02e14c2010079c2e1c8201005a02e1482010078c2e1c4201005902e144201007dc2e884201007d432484201007cc2e484201007c42a484201007bc2e084201007b42dc84201007ac21c84201007a42d8842010079c2988420100794258842010078c1d884201007842d484201006fc25484201006f421484201006ec2d084201006e425084201006dc21084201006d41d084201006cc19084201006c415084201006bc2cc84201006b428c84201006ac20c84201006a41cc842010069c18c842010069414c842010068c10c8420100500fecb40401068803b72d010000001fc117f00edcb204017d00edca604017b00edca404017900edc9404017700edc8404006500fba8404006300eba8404006100dba8404006800eb98404006600db98404006400cb98404012900ea98004012700da98404012500da98204012300da98004012100ca9840400ff00ca9820400fd 0x65d508241011fed32090403ffb68424100dfed91090403a0cba910904027fb58424100cb0c9e61d84241005fed41090400ffb4c4241007e4ddc3fb72e0100dd43b72a20100dcc3b72620100cc43faa620100cbc3f6a620100cb43b6a620100cac3b2a620100ca4372a620100d9c3b725e0100d943b725a0100794d8c3b72d60100d843b72960100cfc3b72160100bf436a6160100bec32a6160100be42ea6160100cdc3b71d60100a803fadd601009f86c83b6dd601009f06cc372dd60100ba83fa1d60100ba03b61d60100b983b21d6010021b500b8cbb43ee1d6010031b40021b700afcba43ae1d6010031b20021b500aecb9436e1d6010021b400ae0b8832e1d60100bec3b7196010098c5e03b6d9601009845e4372d9601009b83b619601009b03b219601005ccbc43b72d20100bbc3b72920100ab436a6120100aac2ea6120100ba43b719201005983b6d5201006d42ea15201002276009f4a9c2e1d520100588b803b72ce0100af83b728e01009f036a60e01009e832a60e0100ae03b71ce01004d43b6d4e01006902ea14e01009c82a614e0100226d009a89d02e1d4e01004b03b6d0e01005ec2ea10e01005f02e9d0e010068c2e5d0e01009a82e1d0e01005d42e950e01007a42e150e01008fc32a60a01003f03b6d4a01005ac2ea14a01002260008cc8f42e1d4a01003d43b6d0a01)) (cond (Nat.blt j 4) 0x6a594ca410059ffb50ca41006fb2e50ca410118e61d0ca41005d72d50ca41007ce5950ca41004f7fb6a4641004effb698641004e7fb658641012b32ea5864100f87725d864100effea5d864100ef76a5d864100eef2a5d8641010c90ef6a1d8641010c10e72a1d8641010b90a7661d86410049ffb69064100497fb650641010c76a1d0641010bf2a1d0641003fffb59064101088ff661d90641006bf65950641006b6a5950641003dffb68c641003d7fb64c641010876a1cc641003c7fb58c64100fd0ff6a1d8c64100fc8fb661d8c641006caa594c641003a7fb50c64100f9e61d0c64100397fb6886410038ffb648641010db2ea4864100fb76a1c8641002f7fb58864100f80fa6a1d8864100ef8ee661d88641006db25d48641006cfe5948641006c765948641006bf25948641006b6a5948641002b7fb50864100eae61d0864100cce61908641004f25d50864100297fb4c864100cb6618c8641005a71d4c86410059e9d4c8641005965d4c86410058a994c864100582594c8641003f72d0c8641004a5950c8641001cffb6a4241001c7fb698241001bffb65824100f8b2ea5824100bdf6a5d824100db8ddf2a1d82410019ffb69024100197fb6502410018ffb59024100187fb68c24101ffed93090403b2cba93090406ffb58c241003ba5d50c241003ae5950c241015fed92090400e8 (cond (Nat.blt j 5) 0x15a9eda876904057e5a7fca876904057c5a5eca876904057a5a3dca8769040578573dc98769040271feda9490402e0feba94904026dfeda64904026bfed96490405becba96490404efdca76490404f1fa976490404efda97649040566dc8764904056456dda8764904056256bca8764904056053bd987649040239feda939040237feda639040235fed96390405a8cba9639040231fed76390404b7dca76390404b9dc976390404b7fa976390404b5da976390404b3ca9763904052a533da87639040528531ca87639040526521d9876390401fffeda4390401fdfed9439040570cba9439040527da87439040525ca874390401f5fed643904026ccb96439040477ca86439040479d986439040477c9864390404f04eb987643904027ea97543904027bd9654390401e5feda9290401e3feda6290401e1fed962904046bfa97629040469da97629040467ca976290404be4e7da876290404bc4e5ca876290404ba4b5d9876290401b3feda5290401b1fed95290402aedc975290402abdc965290401abfeda4290401a9fed94290404fccba94290404b3da874290404b1ca874290401a1fed64290404a447f9876429040231d96542904022fc965429040179feda329040177fed9329040175fed63290404784739876329040239c975329040237a975329040234d965329040232c965329040230 0x1652931b0406b26ad876921b0406ab879431a040635769431a0404bf759431a04043a542761b04046b532761b040469532741b040434542731b040465537641a04047a527641a040478527631a040476527431a04043c532641b040427542631b04046f526431a0406aa32b870a04067267b876a10b04067987a910a0404ab65a910a0404aa75a610a0406b885a210a040462752940b0403f6754910b040427753910b0404a0759430a04047e759420a04047c759320a04047a759410a040477659410a040476759310a0406a4859210a0406a2472759210a0406a046f659210a04067e749210a04067c439210a04067a438210a0403ba542760b0403eb532760b040420527640a040437517640a0403fc527630a0403fa527430a0403ae547620a0403bf537620a0403bd537420a0403a8547320a0403f0527320a0403a4547610a0403b5537610a0403ea527610a0403b1537410a0403e6527410a0403e4527310a040636378547210a0406343a9537210a040632437210a040630327210a04036f542610b0403a0532610b04037e536420a04037c536410a040367546310a0403af526310a040622363546210a040620374536210a0405fe436210a0402a9feda96904052f2a7feda7690405312a5fed976904052ffec976904052ddca97690405a427ffed87690405a25abfea87690405a0))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1b7c842a0404f7b5c842a040578b3c842a0404f3b5c642a0404f1b5c832a0404efb5c632a0404edb5c432a0407f254b872a0407ba7e3876a92b0407e1874a92b040737864a92b040564754a92b0407bb873a92b040573753a92b040570653a92b0407ac7b5876a42b0407b387a642a0405a275a642a0405a075a932a0407ad87a632a04057c75a632a0407a987a432a04057875a432a040777874962b04052a754962b04053b753962b040776771876942b040537753942b040534653942b04077076b876932b0404fe754932b0404fb654932b040564759642a040763879632a040560759632a04053e759432a04053b659432a0404f0543762b040521537642a0404ec547632a0404ea547432a040738876da1b040736876d91b040473b72d61b0404a2ba9d41b040730876d31b040560965d31b0404beb32c91b04076032b871a040728731876a91b04072f874a91b0406a5864a91b04072b873a91b040729872a91b04067f862a91b0404f6752a91b0404f3652a91b0406f8721876a41b0406ff874a31b0406fd874a21b0406fb87a941a0406eb873961b0406e9872961b0404e6752961b0406ea6e5876941b0406e3873941b04066b862941b0404be752941b0404bb652941b0406e06bb876931b0406b9874931b040661864931b0406b5872931b04063d862931b0404b0752931b0404ad (cond (Nat.blt j 8) 0x4062bb5c843a040629b5c643a040063e01921876a93b040063fe1d2a4ec1001875864a93b0406a2754a93b04067f654a93b040063de1d298ec1019f1d5298ec10018f387a963a040063c61ea50e8100186786a943a0406a775a943a0406a465a943a040063a61e990e810018b9874963b04066c754963b040062e818b5876943b040062ce1d250ec100183b864943b040062be1e590e81019d5d6590e81001837976da2b040062ba1db68ac10018b5a87d92b0405e9b76d92b0405e7b74d92b040062bea1f58ac1017d2ea750ac10018aba87d42b040062821db4cac1019de5974cac1016eedf690a81017aee7650a81018a1d5324ac101696d4f24ac1018ddd4f24ac1018d194f24ac1017c6d0f24ac1001877a87c62b0405fc754c62b040579b53c62b04062b753c62b040575b5ca92a0405e5b4ca92a0405f4b3ca92a0405e1b4ca82a0405f0b3ca82a0405bdb4c982a040569b5ca72a0405b9b4ca72a0405e8b3ca72a040563b5c972a0405b3b4c972a0405e2b3c972a04053db5c872a0405adb4c872a0405bcb3c872a040537b5ca62a0405b8b3ca62a040533b5c962a0405a3b4c962a0405b2b3c962a04052db5c862a04057db4c862a0405acb3c862a040527b5c762a040577b4c762a0405a6b3c762a040533b7ca42a0404ffb5ca42a0404fdb5c942a04057eb3c942a04052b 0x177eb8edc4a04077cb8eda4a04077ab8ed94a040778b8ec94a040775b9ed64a040774b8ed64a040068b6a1f712c101d86ddb692c10019a7976da4b040067fa1db692c1001a25a87d94b040067ea1db652c101da2ea7592c10019ffa87d64b040733b7da64a040731b7d964a040067c21db292c10019f7a87c94b040068f2ea7192c10019f3a87c64b040729b7ca94a0406f5b5ca94a04077475ca94a0406f1b5ca84a0406efb5ca74a0406edb5c974a0406ebb5c874a0406fbb7ca64a0406e7b5ca64a0406f7b7c964a0406e3b5c964a0406f3b7c864a0406bfb5c864a0406bdb5c764a0400678aa6e1d2810019aa066ce1daa52c10019b985a984a040066be1ea5928101cd1d6a5928101bbaea7b4ec101bbae3b58e81001925976da3b040065f21db68ec100197a876d93b04006686a1f58ec101b9aea750ec100197da87d43b040734965d43b0406afb7da43a0406adb7d943a04067bb54ca3b040679b54c93b040065c6a1f18ec101bd9d5318ec10019b4ba9c43b040065aea1f10ec101c8a59710ec101ae6db2a4e81019aed72a4e8101aeed32a4e810199ed729ce8101aded329ce8101abedb25ce8101986d725ce8101ac6d325ce8101abed321ce81018eed7298e8101aaed3298e81018ded7258e8101a9ed3258e81018ced7218e81018c6d71d8e81018bed7290e81018b6d7250e81)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x41930063ed09d8c681432761b05cdc2e10ca01a84d63b0405e862266e6fa066ec19204ac4aa73472600dc63304037190c1a85c63b06a17192c1064d418f647e3e6067c40061c3aebf66c1001b73061baebb7268100186eebfdc8a040061b3aff6a28100186aebfca8a040061a3aff66281001b297f3edfa98a04006c9c1864ebfa98a04006c972baa6281001b6306beea3b71e8101fafb67f5ac101fa7b67e9ac101f9fb6be5ac101f97b63e5ac1001ae8d87f96b04006b981aefa87f96b040060bae3fb1a8100182cb8fea6a040060b2ea7b5ac1001a61ca7ed6b0400698f25fb5ac1001a61a97ed6b04006ae321fb5ac1001ab606afea1fb5ac1001b2506086e7b71a81001b23a9edc6a04006c85ffae3b71a81001affb7edc6a0407fab8eda6a0407f8b8eca6a0407f6b8ed96a0407f4b8ea96a040068aea5f71ac1001aa206aaea1f71ac1001a23ca7da6b0400689725f69ac1001a7cc87da6b040067f729f65ac10019ffa97d96b040069db21f65ac1001a74069f6a1f65ac101ec6df6a5a81001a7087da96a040069b81a77a87c96b0407adb7ca96a040069aa1f2a5a8101d8fb7ea168101d87b7e59681001a70c8d875a0407abba9fd4b04073bedafa4b040739ed9fa4b040737edaf94b040735ed6f94b040733edaf64b040731ed9f64b0407a0ba9ed4b040068ca1dbb52c1001aa1 0x1854963b05bec1d9042010ba9658076a58c641da9641905098c4281478026150c641da94319042d50ca011f80018b7601b3b00feda50418e00864328041de1bb692816721a800da4330432a5d60100ed43505fa568c190c4201560062b81a63a92d31b04dbc05720b54308076a50ca411ec005573275da93219040069e01d8c82010b5320807698c86412a001fa45c4036988c1f94321904e8616a50e81068d772a506414e3001abe063a003faa1010372a4c641ca9ed3b055a8187a00aa4ab41d8c42010b864280418770bbc64ed3b04000da9130698b646c147f373068a0085a962a0616a58e81067a403658cc1575060dc006d6ba06885ed0037188c1a85c62b043b6a1601063fcc94494037258c166a762060901a3b065fc5650d970eda54807718c86415e6732a5d973a0489ce065e8012062c73e068ac19711c1979dc7321905ea54c73b05da05d819387818019690543208058327610a0772584241018999808988807c00318c9c177100c4323059076432804196666b16f0365cc8641732961b043b65d6017230214e58ac1a53c62b052d86066a419ff56ca3c982a04182f240069f81b6e066ee15258ac137fa54c62b054c03b66160100ba54604197b0ba42080558e93260a81060a260b586c10019f1064de10a586c1a5c984a04072d637327641a049f0193b0189dbfc1b20) (cond (Nat.blt j 12) 0x4196a0372a4824100a942404025080c1018e7b2a486414b206bdf72a502410d88e58b506c106aec3c800e3ca9ed4b058b0193e0299364ec12cab8006aa81a6a67d5bba72d91b041af742c0018e1069c8a24b06bd0c57f0b9060e4e001af306acd7999e2590c42410214aa46c185a642a04c06bad90a4c6c14350618f29b64ec10018b9069aa590c864185a643a04036990c10ae00ed6450729b652c17ea060b329b50ec1632941b061698ca81002dd8ca010b7643804182e2a6326410a076a504241013a41c002a50d41266001ab60063211052e830b76318041e8cc404b876b532a041e0bac006480197906dc8193c741ac192a064981bed0ba975804185fbdd8c5ac1ab00618f6a58864130d069fc206bb41ae30e63e2069c53632063d80063f419231690680649daedfb440f7067b48a97ed4b05ff9ed83cea5f50ec1068a8006db1ae1bc9fa819360bc726146067fc70ca2c423a0710632e63802d0c901068901ab25750018287a40f14e206aec006da5ad42e5c8ea5f592c100b9744042e50ca0173806a941838a97d62b0402e5c901069cdf88192ea94d63b06a5f58ec123000b97340419fe602e4c82010ab854973b0418e5067e2a4b586c15683ae06a9405b1100061b00150c9814a12fd060001aab0b54208076a50864122600193e4a700cba910418b2067bca054310804010c4081 0x41afbca7d63b041c6700da633043801b6306e8c1afd07906c84da05ad9c818eea7d643a040190c8c1133330a74d62b069d358ec106bbd9c84368dca96090772a58641657f1c88006cf1bac2a990e442c15e8dca91090400063217059a549c1b74001c22070f803b58d41063bc186b06eb0193b46506dc0192313c299b41aea06a082b9facaac6844f400819bc16572e3ec06cd458829c2a0066b06ba16cf2a74c6c10a306dcc1b330fe85280598d985bc5eacfa419b385ed74a0772a4c24113d742d61b059064c2c106af9bc57fc006de41b6f854a62b0528c1b206f3723a72d31b0419b2017ac1ceb06ca01b38829631a0418e20cb729610a0419a90216a5ca81741b6606c981b6c6eb631431960b041ab963885a974a065d358ec1001c6900b8534041afd06afdba9af9aa019a20b83208065cb586c183a972a040070e002a5d101dca942905ea8ac94d0fc018a6065881b35063a0036588c11772a59241009764106165906816a206bec012c83a962a041ab306d9d8a80070bc4ae1650ca8167710c8641065dccf4ca50428185a932a040069d81aeb06ab5bb05560063804d96421904bde16a59281071b41a6c53c06d9c5c48240069cc1ae86e9062f41aaa006532105ad01b3706cc612a5ca81009721304d854a92b041a6753706d880210c901d9632190612a58e81003c43c90a4c4281)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x401d8c081732c61b0498b7258c241fec610904196b1a922637922506cec98c07f4069f81af006c841cbe7f622f1f9002ec2cc1d01c2a001b7e6646e206dc401d4844166b075f41bea66f7f1071fc1a69783b29d6013401d0c9c106385ca74a04ea01a7a17c1ab427610a048ec1c2652953153d2f1101a39a72d61b041b03b69d20115edc0069d8bb8ab32a7b5ac10fec858060aa58681ecafd9b07f6584241018d9ad01b636627b806da42a5cca0159563b0097431045fc182000743130772a50e4137a0eda758045c4ebc76b906ce91ed18c183bdca96390402a4c5c11e50bc852a31b04206e9c034dd7698c4241da7421905ad41b3443b62d075767077018e092b27f4066e90ea152a4ec16b3258c6a42c1001ce7071e81be06af06e80c341baa395f5ce5ed41c63068b40372a44106be81907a91b90ca442c1065633627761641a90b0769904241066cc3b6996010001d0c8c143a16b06ca4da1d0aa46c1001cbe071c41b77071f1206eddaa001d8c44173573b00b85220402e5498106dfb72a4864157072c074a500749c1d2c0085427041bb8070f5df43b614a01071d0f854a63b05de41b419f11cdd45e19fc18fb3c485d964a042f42f910b5431804cf401a600d961304691d0a586c1381afb06743c67e01dcc2bdac58ca502c10f485d963a041b0006bb81c6c00d76330401d8c881 (cond (Nat.blt j 15) 0x106bd49947d41c2006f81fcdf9d9fdcc41aad071b83846f5bb52956bc03721c41181be506f8f25f58ec15a712c972a61b049e062ea87da63a07e98c8641009c9cca986c14a400da61304cd40073f81be1071ec1ab600eda64048fc3813942cc1e41bf606ed9fa5ef5c9c1aa3071901b19f55e533370bf070b08ec1bb81e04f526e56d85a973a04182a001aab063c418a533b201c3a241c7808ee41bb006dec6c8a8c42394f31418291b000186a062d019aa1780764318049f819bf06ee10e400628818ae2a0075f41bad2a11ef1af3ea2a2001b6d3370628401d50c4154a973a0418ab26606ea81bb41ac431001beb06eaded1bf81a7a070ec35680018630679419e96696ff064841c7207198ec599d5a41d7806ea01b73a82d61b041a78060437610a042e1082011f2a84d62b04f840073c818e6279070b419e022e0c1aa02a0985c62b041ab9001cec073c018e4070ac19be22c532076d002e5c98106fe89d88b08b41b3c33100dc961043d8182406ab81b20060f01a30060988448a5fd019b606581981dd9bd94d003725c41c64d92b041de80719c2d4c42013b163b0054312041b6606da1d0e586c1a5c974a0407ff0739c9b818bb0708819b522322406c8cca5fe41835061bc1cb50739403721d4106cbc1ab02a406aa14b94a83faa160100c9852041c3d070c403fb298122c06ef01b7e 0x41d28067d41d0c42010b3073ec1d253ec281d342eb63c141a740096213041cb8060a590e486c10739419702766e42e8066b92c0acc1d90c201060ac000da923054201cf02e5067d418e14ad6f9f9642190590aa46c136987da64a0403bf076b41cf2073f01cfe00eda950492f22e006081b832a14ca41853a92b041b2c12ffda921904f8cf949f01de306dd7b3f6a2810fec758071fb65a81638069b8187c1fd066a12881ce72610046819bd2870ed9658043b6a5e01065e41a6142b19bac1ce206e001dae07688025d91c10768c02a5d141066c8eb802a508c12e506ca41975068f509e1d364ac16e6072f41a40061fc1d7f00da963041b26073e018a8074d81b202b100da966041d3706ce4365902010d96438061f65928112185c964a040190804106fa03b614e0106cb4dfc4073901cba2bd5f1962a10b061cb686c106b9402ec9853219041aeb26b432610b040075c4025d900164025904c100a964506a5904241a97421905ac819e60b74108041bf0072e098e1d3686c1a943219041ab987d943a06592842c106fd8c9d90281001bab06fb81cff06c841d650600054325048887d81cb3a963109040258c4c1a9732190419eb06fc2d5364ec1874d93b047dc1be4427630a0509cc4281963a10b061cf686c106aac0071c57e802d50981a964219050a00073c41af3063b41d2b2b3475)) (cond (Nat.blt j 17) 0x106b9028028404c8bd0c59d41cf8063941cba1aa1e36fb7ab0770c589a841be5103c8506406b8c006ff5222e430674073dc18e4072e4b841ae406de9be9ea81d80329d48116067f06f8e1f2992810efcaed96a041801abf001e2c072f01824072d5da01d41cf306bd818ac3818e0079fc1e6d36607d00da967048a7699082414fe14bb4a806e06e4f90025d80c10097613041a7e1f24ac0eda838040064981db4dca9749076a5c8641069a0a8c1ba47f6067e3f5908641074f19b4f865f2992810fec98807b2bf5ac1001ce6062cc1c36072a01e7a075bc1b7506df4193742b374069cdcec01d08401dc6421904037259413f206e80dd01a2027200fec1929ca7d64b04036589c173500d6425040062fc1d3c06acdcc41c61174310841deb85d974a0418aa074bc1d39075a0bfd0899c01b6c58fd81aa863a6a15364ac162d6bf074b04983070ec8731069b539418b5063e48a04dc1b65a72d41b040062ec1aaf72d0054302041c3c06299d0e442c1743a92b041b3885da74a0489804c18a2065061b990a442c117f06cd53224504bcdec0074b419ee074941d2f074c46067e019401d90c01701b69070c41d3d2f46652e58a906c1681a38009642305195c94006e981941d2b074b46063d2a590ca41067cc1b796214e50ac15819b2060a91983b6142011e17650e81060c0006ffc180fa41ea7 (cond (Nat.blt j 18) 0x5295bc5fec1d7c00b7426054a14983950b800e806adc19a3077bc197f078b41bf7065b580778802d4c8817ee7ec5e006098037244c1732a91b041aec06f9002dcc80100b73220569818a442a910a04187f6770043202052d8da80073a89381efea5886410f71333f806ef002dd4841070cc3dc1d7001ec0b07ad450709060e50c1d3b3b02eb0f5962da1b041bf106ee40078e0eb0b9c196a077d003b661816a9077f41be933407ac832a5960106fc01bf2070801cbc7ac0064213041923141bed2e606c06de41ab300da97504ea80261c8412f0062f418f50626bd075881cec073a0bd86d41bb942f4290ec8538045fc000642030401908541064dc03729cc16ac00a721504c23b698824106a8003b6994100a962104029d844112606ae4dfc18336ad0e30738b25f592c1074072edd0a986c1025f69928143b073e1aa401d080411a5ca842c106e8c0da642190590a842c143606e81a925cb686c1001e38079e41ce1774073fc1b22062e1a064e01de606ec018ec07a9c0372a4c1064acc2ad00a9752041926c9d975a04032594010709184e223e074ac1ae66825280648078cfb85d8d0609818bc075b41ba0678169001cfa06bf418b3541cbc067107941d6c7a5060940073e418fa06bb81c69072ec1ead061e1ce1cd01b2a061a0b84aa41d6b2316b8230438091893a19a81bf207607e07f 0x5ae81bac007076d81881b75071bc49c4b82077f018b506cac18353eb06bec007b8861267a20779c506bf803b659410ba08fa5abc1f6d076e86e86d4007df01e30066b9c066b01e4197472472a961a04007de9391388f99cb9a06bd81972060e00078bc1f79072ec1c6b070ec8985320904580fe03dc1941df5069c0ba4f944d81bfc65b89b91b99b071c01cac141cfa071a16b3236a52814b97f776f72b06d842910b041b7607089d82d0b646c14418c0078a81c660c3ccb941bf854fd01a6c13c070d81f744d0e83c510759801d08441001ca0101e28075f4197e06dc819340c025880c12c1bf5071a526bb001c7e075ec197c06dc01968070c81ce300dba91041e250668c03725cc10da962805eccc9c6077d81dee077a9fadbedcac1cfbfa97219045ccee50c81aea066e90f04c20e590a81fa642090617699281001eac07da018ac061f81b240a506fe81aee7e806ba0196642e16b074ac4b08a40075c8197306d9c1929070a4206e9c1ba3061f4d84c841aed12c42d06fc41c697ed001a3e075c4197206d981de3730c7da96a05442b0719c4a42cc012c3e40e31c1de1068f250a842c1fa94209041c324aa06fb10a1bd84a01c64001df5066941e3306ff41d6a075b01971066a41a3506af43b95d41d7c06cdc037248c1194ea58a817bf853c92b05a981a360e8070b90ad4c281))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1066cdce908281068d96d01dfb077e43b69ce0100d642305bf81ee60964208045c80067f8406df8025d04c106a941a81e70076d821a638c1b5071f54065b41a313e37c0074d41f2c076d41e6f067f00365d1010097541041aa20095433041d7306bd4025d08c10768d5b0036a51c1061079e41a3100dc96704199d5fa470067c91e4036990415a942d47a3f8367071ef2a7592c1f64321904f981839001cf4076ac1e6506dc81aee060981e27062d9f078c41bea069e9b8819f2701e7400db9610549c5e90a80365910152c1a8071d87068910a0842337600ba96604d981835062d42e98ca01368301e2536452c77a770fdca94904a253ac1cb30b86328051db21b50ec1017a9ab11941d7f001861076881e3c06b95ff41dfe581e2806f841a716b9070a41b6942100eda84041efe1e33eb3fb072d9cca506c1067f4cf81d7c072b4d861cf506c1b7eda6a0698b506c10cbb4500d4325057dc0077f41dbd063b819a2631940b0402ec32c33806bb81df732f762001eef6af066fc035d0401070f80365c481719410a042a504201065e41db856d076d818b506ddd7bc3067d4b0097643050d004ef1623f13ec2e53302e43b60019b800da973042c81e3907e8c206de41905062ec1dae0b00e907880197b065cc19f55b7070ddcac19eb0f4229001dbd076ec192c009421305b94cec03b65141 (cond (Nat.blt j 21) 0x1a8d974a041ef20649c4b41e2d4b5068ecb98b84007cc424f45f267006e801e32180075a41f2e07fc76a14ca415260f306df87001ab912307cec4e01f22060cc1f2c07cb81eb0078801ab1069f41ca53ec0648c1c7b078cc8b4ec4fb4fa0182107c832a588641063a9d0e58ac11b0078b4007590657f6590a415eb4ed0ee0768c207ab09947bc007c9c8bc7f48a01e7f071d81a2e001d3700feda3040074d403fb64c1001da912d001dab46f001da700db94304007698036e11c1001f7300ba84604007dd002e9d181001f7b435001fb2009864704007ec8898007ec4025d9141001faf0e6001f6a00ba54204007dc402e55181001fbc00b854404007ee802e15081001daf00b7541040076b41ec0076b0021d5041001da900b65410400769c02595141001da50096541040075b4036d8cc1001f7500a763704007ddc025d8cc1001fa700b8532040076bc021d4c41001dac00a6535040076ac9800076a401950c41001f6c009762304007c9802e94981001f2d2e0001dba00a7521040076dc02d94841001db60075421040076cc01950841001db22c0076c0cfc007ce4029d84c1001f3b134001de626a001de40065211040076a81a2707107aa4298d441d01b2306e9d007998b076c81c81bff06fa4036908c117a2401d4c841060ec19297fd3ab3f8079b81df806e77f0a9420805ca508281 0x1001f696340628019aa0d7801ae6079d818f272407d8c9d4006ce41be3723069079d4007d9d8c899c187e079d019a806b90007d981f7007dfc1dbb56906f849b41cbf1aa060cc6b01de1076e46958c46e0187d5af077ac9981e736eb4f523d06b8c1d75872d91b04007dc1507db01c2d0a3bc1f7d0e00739c18eb06efc1bbb076e4de094bd101af5261079c49916b41be10da9758041a70072f1fe91d41c206fa07cffea508641012063a01bb8076d860b94308053bdaefea50ca41943a21b0569c1cb50778dfc40381f7606bd05cc1d01e686e02030738018e406bb81bb44ec076ca6150ca41001f7406bc85c4c85c974a041dad11af41e65061ac193b079a53a41ab7290901cb31604af0d4f552a58a81076b81aec001b81f7106bbc5b8186906ecd88c186f065e41c371051702a05a1075941dbd2a1001b81e620076432041f6f06bb45b1ae41b070619c282326853906eb41bb11610da97480436a592010a2ec2d504201141cac177179076997f8186aa854329053841aaf06b8c5a81cb557b437620a041db627927a074f8007ad81e6106af41931072c403f9854921b041aa707ad0007d981ae416307cb4183e07cdc1d7212e00da94305b8c192f38036590012870ca97480440eda848053e2a325d28123a3b707594da01eae3f206a84007d801abe13d6aa07cc41f33070d81baa5f4)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x12fefa9641907ea5042410b641080405c1fe306d847801dff4d0281eb76f167b87da94a041a6a2fa2fe2fc2ff874d91b041ef4076ddcca442c1001dfb4cf2f120907dd01d6d394ec1fbf06cf46f0c181eb307334bc83064067ec1ca9fa9610904ba57b81e2a001df944d2ef075acc5392fd90c82410043213041fbb06ce46e089743219041eae074c838c02dd090107d880150c84100b5424041f6c4f32baa97f64b04bc9798a841e223bf2bc852961b041c7f001d620b107a99bfa16590e8100b543404b8c00a106cbc1fb107c981ee8122068c41d3b074dc1d331a3125076b436a59601541df206af81c7a06beaa58c8641071fc6cc193b5667b15bf07a8c2d0c82012bc076066267001fad06cac6a81fa007df81f74062941a0194507c881e7406c8c1aef073dd0f818e1073b46e01861077bf1db652c1085f86c41aba064f15e9107dc53a0b95bd8007df0197507eac1b291a807dc818a307c801aed43c073ac6d8183f077b41e7007df818c1be9071c41c50f419b307dc018a927e27f2fa5e75eb1ad0fd853804006407e9c1f7006c947c0187b0f106fe4037294c106cd81fa800dc9430418e307dd01f7807de828f907948b07ce8196f062ed39c906306c841be5071b5c941921063f4a8019b1065c40329940107bdc032a1481062cc1e23076fc03721841118d834fa007430205bbc1cbf 0x4283306ec48c1df4184025d0dc11b9073f01de607080025cc8c107ce81f41f64061ec1faa069a41abd06dbd298074196a7fc14607fd41e82d9dc800e3079ad8fc03ea594100fda6704407f89a0659dfe7ea4c8641854932b041ff00750b176d018e82f81e661a02635f807fbc2065901d02c1db00079958e42f45fc9897dc1fee0fb53817307c94a13d00b632505ff1fc86342b81ab40d942080440ac06ffcffa97319041ab007cb4dbbf58c42410019e2069d819e63cd56b001e3f0b717923c5f10da94280440096422055b14f558ca06aad5a01bf9302981a73018c01e3c12d76a528156a56100a963504706aa0806fd890a3069c00078e58b45cc8d97ac1fe206e87ea50c6414f90a206aa0307c96d761d2811a25660b953d06fcc45f60028fb06193ea5d0e41fa96319041f42d8c4201069a7ea4c4241001e3106906532707fd4fc01bc1b731f2062701ee92dcdccc4b81ffc1eb857100b5324041fa90ed7659281061072f587c1a2f3fc07862378032e06180010c854100da946052fc4078f18807075068d0c004310304df42069d53a5bd539c0073d094e76a401beda94ca81a7507c80c94cb0c9d0428132a3270778007d10789db2fd501d790f90f469556707e80d0c25fb078ddbe41a732ff00286e06ea05069c80752e01b836a5ce01068b06078d17e0267e4e1073b9d985100) (cond (Nat.blt j 25) 0x41ee8060a007330ec07b9c1a376ab070001a66062803b0a8000a1e41bf72760a0b8196d0a0c028320a6fd400da97604afc1ea407ad04b1007ca8388015080c1009542104015084c10a78c1cef12a0e912e005321104014c84c10b9076cc0150c58107f27d064881eb4241fbf06f9851aab5d963a061658ca81062f01d3a23e6a8fd63219043d078cef40076e0197e070f0382d7658a81068e658a8c6c1c76da3b041d77002f8286a0e40fe465079d01ea606fa099c181c5ac073d81eb60bc7f8068d800a1a42820072ec037254c11782e307b981ea40a08616590a811670a6bc1fe407ff00372a581461079c81be426316d7b07a87ba7e05fd072a01d30070d08d1a801ff76345a8859631a041dab0a0a81d77c64d62b051cc87b400dca63041d2b18197d0bdc94d63b05cd13a4206f23432b06dc01fb7005ec186f0e31ed00286006ef88f42e82d04b10ec1e7c0b037206c484c95bca0828f007bc91a5ed02b17dc1d2a01f079ec2bcdc4283f43a155e56a828247a106d942a61b059e01d26fa6421906d7699281006c41da507a9c3bc1e7757d070a42b4d991981a401d8c80107d8d18c1f6d181d687e806b901a2637c57637a3a20ed873d91b05d0a442c1078b8007a8c2837432079cc1971854942b041f320d6855e01c2436146107cfd0fc6f614a4c6c10f30758df8c1abf375000250c9c1 0x4297f07c8c2073e4183f06dcc39800f716506cc81fed6a4fa9643905dd4b944c0af5d060e41e2d62a5fb721112dd536a4e8177e0ed54280400b10e70096321058896cc1def001ee67e877267e06d8909ea590c641964a31b0401d9088106d8c1de307f821d368ec1003341ee106bcc3650420106be02a2013906cc81fe10753ea0eb06cf1b91f881f2000b07bbc1c312377a5072e41d2d076c46f8025d0cc118706cf8282b20a9028a307fa450096416043fc8f7d90c42410074322041bed07f881ae7001c2c2321b9074a0025508c1141ee9076ae14a506c10a0940150808127d07f881aef13006bc43f01cb1063e41b3507adc1c633e10e206ccdaec1ef74b47b54bd0769e58e906c10028a90644a407ad41ee50a188283e446986ec1c6166015dcc1caf0748c1da7063dc8bd4c01a3b36f0a0f019b908287a12b27b07ff81bf500283d066b16fa43219042d018af0629c037290c157b076895f8dadd8800a29528087e71ac34283a07ac41ee10ff0f90b1066fd30766b76b507ba41ef17b373d66914286a942a31b04fc41db0067a02dd90a01c64da3b05bf001a8077005432407724c8641060f40181c360a1f81bfc27b0a0cc19720a0d429e447907aa81eba1ac1a107cc03a07b082429ec073e02e5042011320f11362c1dbd0aa2a8061a4d064b41ebf1030b7964a32b05ab01d26))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x41b7c06de98d859428b7626283073a847b06b306ba1ac9ed81e32064b018aa0a6c01f2067500ed93505ea43c41ab5067ac2868374070ec1c6b4eb56a07bec00a3e81c782f7063c8d27216e064e01966063f0282d6b16bf00c27116d0063215041ce6c963219040258c541009632305ea5ebd9b9aac1ef9064ad3b5e8d39428625b9070a41eeb00961030400c1f3f189ac59c28f1071bc1db9072f4ce81923063941abf326632a91b042825064c1190472e008f442691650a3cc1c7500dc87305ed029320a6e4a9c1f6e071a81d2e076d81cba068f81a6006bc019200a28c1fe406db81abc06be9bb028ab5fa067f018ea16d064b9cbbe58c86410028ee071b0bac1efa0662642637061a20af07fec26fe327069f05cc1dbe2ed06db019e40a2a406c1ef9065142b87e41ff61a507f941ffa1a116113d0a3b42a01c6b07633407ce43b615201081ab813e064e13f85c41db62ba2605f743a0018c9841e35641ef70c2b0283806fd41ff817f0a3ac88c1e21061dc1cb906dec1ead6a20a29a58a8c2c1067c00541f255c4f44e4fec1848fc1ef50a3a4025905c10096211041e272f2188d44c019770064324041f2800964350426f507cc5df44dc1a81ab1075bc1871008c88e81e2e0fbfa96429045a0ba41e3f067d4287e0100f31361b4681eee0a29c1fef0ee5f1241f2e0a391bcb217692c1 (cond (Nat.blt j 28) 0x16ea73a4e96ed001a50f41e202aa072d0bf950a3ecbfc1e763ec324072c01ce409bb019b84b00a9c028bd00506843c3230778c036a59412ac1a86b1077f8aa01bb40a1ac1d22072c8bf130a3e4bf41e74426141cae0a1847c018b453e4f04ad5aa6b572a0a0f5bed0ca586c1065f428661a667e1c1b6b061d4640807cb420a3b028ac560071c400a798917e2828e7069a81a722cc060b01f7672f73a3800644382ff076fd17a72a91a56ea077eca941bb1073fc1caf2f94028f62fa079c508c02a589c1072a8283d1ec0a4c0cb41ebc064a1bdc2863063c01b68063801f342e71ef6e64a70a8953b19edbb9c982839061c83b610a01065e7f72a5a412220b7432804a329610a041f26b43d61b041bb70a39028e085a432a041a6aca4d63b041a61a42d61b06dfb69281060841f6b00b843205cbb21358ec1001db2ca9d63b0418b36b906a956b53cd4980549e85d803b6a4410a4841c7f2fe26d0c1c7b4287770758c1deb073bcbbc28b206ab49d48e41e6762c07fd41ba106dfc1aedc63d62b05bf18e828bb62a063e1b9c28330638018b007c911dc03c1f6b26b489dc5cc4273077dc1df506dd41b6706bfc1af1077a41f23078fc1e2d077941ef57ad3f1065fc18ad1be6b5069cd6c429f606bad3bc286c1b76fc5b4632910b041c2e171da732190418ef00c07da0f274170071e8b9028fc 0x42a0bb48c418f31e96640b1009643305afdcc818bc07756a5af07da96d001d0c8016380a2981a6156d0a4a18f400a52ea0710a1fcc32907ef975ff4ea073c0ce8293733b07ac91901ae00a4941eb822e2422d6a41af857c5625a500290ba48b4b8828a86f2101c0287e597f8887d632a041af487d642a041ea10c00a12e622a063b0788183c075f1bb9cc8006c0a1e925fa0a4c98e4ecc0190c981079e9bc80190c44162d56357700f06907d2e2226063a01ce83326bb06099a883a198990a4c2c1063dc1f2d002aa20a3bc1ecb8019c2875a85d94b04d079e60a98c6812222b70a1f5b9cb0a9632804bf003b6a0015f100eda66052ec1ce132b0a4a0cb01ea343506ac428f6063846dc25333bc629727075c58d01ae362f079c5ba589419796ae002a7c0a3a428ed5a6079d0184286f1d7bc1cfa7f0073801d4ca96e029272ba1fe06381695b986065c801d90d016e75abfea6439058b1d0a4c6c182a641a058a428675aa0a2dc1ba8071e8006f9db9828f207cf41a2b5ac001cba06f3246c2921325079f028692b41f8072d918c1e26074a8ca8fc8ac03073a8706bf01afe0a9d9ab4ed428e352c4b60eda82805bc42a720a7bd6b19f41e6d56e001b4ac86b91841e242ae06ee8293a1b4a96d94b0403259001326072d8c8170a3f4c841e78a96d92b0577ad072c428640739c1fe107dbc1f3b)) (cond (Nat.blt j 30) 0x176136f0219364ec106ffc1ee100a3a00618018fa074c0394de82c428bf06199da18a0182400eda86041ffd0a5d828ba063f41cd6cc186307afff72a46417b8064f99c81ff46a836a002b828bc0a5d03896995b000e13262220ad0a2ec1cc637c06189d918ed9f5be402990d41063f5dac9b0183b0a5c83b58ca0100d64350570bd0ae062b55ecca515eb7a806edcef895ab0a5801fc1aebb7ed64a042981fee7b2001d370bc0749cdc42a0296e37207ba51ec1af70a4f01eef09cfc1e7f068ad48c2ae30a4c0052006d0a70a2d4296d0bb3201fc00a8545058d01841d3f33e060d41ff359c901e3500a9636056c003658d8118e219d09283841b2d6f076347807d063b418f50a800a743704a07de979089cede10aa46c15a30a4b01dc1ae106ae690b646c107c061f01fe677f7aac84d93b0400650b32f823c063f87d01cfe3686f1060f01f266f867c67996432090400a4a41f428ab4f60b12f61f235bed6a01e2c06362b074d8182c0a58c766d00643270699358ec10b821b9dce91bd5b0be818ec07f06c9b72be5ac107dc56ec1cf29b646c13ad57a06e981c360a2b41b8292f07dd01a7406acb21f58ec10727a107307ef400ab2f0234063d8206d8828af6f96682d9a400aa2ef233063d48a4286b073d4cfc1d8293c36007ade99364ac16663ed3f3001d028a2698881d2d0608c293a (cond (Nat.blt j 31) 0x10a5b83dc29616a5068107fc1aec025040c1a64d31b05cc400ec0a3e82c8194eec18a17a367a009643704183e7028380a1c0187a0ff075a8ed029b13b507cb12f81b3a0a5fcd90aa0196a26007f898b01bbe10e1b30a3fc6d0d0c9f9fa16e9cddea9cb1b794c829a50a6841efa301af66b80a9a0186816a7765bcdc86439055003f41d683b20e90a6bcecc1f2a4bc06ce06c428fd062060f1a0a1b8297d862d91b0428f60ae3b7061f5dfd9d8d84a94196723d007643605789b81d8dac8297d06bc880a99018640eda64804e8723b69a815b63794ba0a0a82834770061e107ee53f72a42417a9432a90b05d921b290e81dcaf94b0400e00a3b82999b83d01d3f3a90a698ea81f214b306cbc297476f25aa800f3074f8ea02fc29a53a907c812c81b2e1a70a3cc28ed0a566d33827c064f9ad97816e800f23372335c18313c282b07ed41bb1070fc28f60be0a690eb4187327e5ff7519e0caa46c10a3ac28ddd19ac3c18cb646c10ec065943b698e0163611ab1aad23dc9c18be0a5941d22064b1ee402dcc90106be4186dfb58e810b67e207ff800ec074dce842e0297e3a207be52ac1b270a5b1d9ccc49d419376aca64d91b041ab807180296d002d828e407c3ce94186b76d6640ea074d4dfc297c3a007bdd2a41b250a5a8cbca97f64c824107b901b386a2fdca93905a81ef5aa01ff9 0x107eb44f1ea81f98b018a93e707ed42e190e010a1c1ea01834068c321b652c100d804f41da83f21290a7bcfcc1f6a4fc06de029bd3a227e07bc01fba063d90caa46c143c06784293c0eb7328041c2e062888c6da43a058819a000eb0a96438044e0df49e4b8419a37e97a500f964504ad828f85a000a643004407ba41fb3063bc183f0708c1c2517e066ec36990e01072881a2a22f77e0a6dc1caa5ff2342370b731080429340709c01333782bc065f8ac828f4064b0381f9147b60655fc0aa06fa8293777a6f06f3001dc187106f0a1acfb418ad1323772bb065f4a666244066b5594ac50dd8ca810a49dda4196606d74a632a040404bc76631aa764c681009310304dc8ad819780a7e89d2a72506812dcf01a81d773e10f80a6f8f881f394eb06d9c780292c0a4982f81c4f9c18ad7af6a6061ac1a4287d497cdbc5dd1bbd7d5ef5d903b4198196f6bb061d4ecde88eb0283ddc86319041820001f250fd141ff7737004a41d743be0f50a6ecefc1f364e806d906f429292829230bb06e3e4062a9eb1a8cb06290db8ac81974072c175f514f5f035dc5b80036505015f10a6a877b976006b8dce1addcaa4428107c883e8296b009431305afc1b71733181ff3004941d703ba0f10a6dceec1f324e406d806e4292506fe01bf236a2ae065c0998a91fb97816bdcf5cc82b3a0a6adad18c6442c1))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x45e4ef8ae8c881dfe07b735063e9ff0ff428b20819a80fd7b117263e7bf001dfd063e5fec2af90a9945e0ef725b652c1063f82868361077890b058c2a2942d07e914d81bb20a7dc297132006788c63c00da93305fa5ab42bc5a5cbc4941cb3076420804780296b072b0472d85a942a05cd1be0286122d0a7d81b6b06d8698b4c6c1062f0fe9fa828a4076061a000a7e029b80739c1d7b6ab005c4ed8be819bc2b20c1aa4141df672d063c8263d7f40e87bf070a02975005c0ed4ac43650ca010cce4a8c293072b2f8069f0296f3f10a8f0ad81a6607c881fec070f01c3e072f1ee09c7e5904241638061dda003fc4e4296716d3b22ae066f1b9c292e060d81f30070e9fc01f20004e0296416c3b1ca5d94b043f429653053760b30ac2b30a2d820b02d0981b418ec6e57ee003f05a8ebcaac1efd070dc27a2060cdc98292b066e40076c91f45a41efc0fb1350a7ec197e066998e07d0293f061c928019b8069a3e590c6415280e80738418360a7a81b790080f9167076c8ff04cc29f93fd07dd14981ba20a79ceb0aa002a58c8100a643104507be01dfc07f881dfe281a62069987c1df419a2643a91b05495dc5eed8a818a9072ec29e606cc41b7562a931a0719364ec107cf40077f018e2083cc4b4293b1613a62a206241f904c5aedfb1bf401603a52e9066aca85fc43b5c99eb4810184f629 (cond (Nat.blt j 34) 0x65cf58ac152a620060f58841b290a8b82be100f06890ce0297a301ae800864300429730a5d4c0ab8c1ae90a10c2a6606fd41f23dca742905aac183a663075e8182572f5a3001ae76730ab9c1e27281a210c2a74071b590a486c14fe72e56900a0ed94380403659041141e2d06b8d9bc1abf0a6c819fd4341a307e8c20608029b64f60a0940060d03b2a160107dcc193107df418e7073f765904241069b0ac5fe000ba94380418a0067e0287e52a064d019b807be9fed4b4187b0a8ec183052c071902a6b42f5f5dc964190418e1067ec01ab0803ef3330c32a50e0164013a1a83ed331067cc2a752ef08ed8c9ddb82969064c419af7428790069cb0a9c81e3e1020f57001a6078f41aa30a9c41def4ba0a08c1f391720a6802a383eb32f067c4b9cecd9ac1aa50a5f06f59d4186e566066ec18b5062bdebc19331b754da73a0484a566b0a6956e81c78006908078ec1aa10a0841f370a9bc4d81def4391700a8d90e81fb156306efc297c0a9c4fa4bace8432a59201067c802a590811385c29780a3fc9061a9a7ab108d829a2071d56dd9a3e58c42410da63280418a9004c45ac2977185fc1f323e42e017e17b062a0192e54da63a046bc012f1690a5d429770a8bc2a6a077a119c5067b1bdd10ad94297306080d8818fe0ba4328041f33078dd0ea5868167754a963a059cc19b1005942973 0x5f0a4cbb27f52c1b7ec96a040067f4807da42aac07fac2bec065c490adfd90aee8557d0ea1750ac144a9028600a3b9dac19be060b80065bc1ead0aa882a62075c41e25dc64109040a97c64b041a227ea016b81c7953c001ea807d998fc1cae0aad4006c456e829a8061e41fb907a9c4067d4207d958f81cad0aad000a69c1fb80c1f600aa8c1ea60a78090a398cf819818646a87a3feca94904e0a0ddaa17dc1b67064c41d6906eec2a76002bb30098433042bb80a6cc1a3b062f02e10c20122d0788818ba0a3f82ea5d2010aaba14e5cac1ca97219040065d01960079f819f807ce019be0a9ed5b01ca40aaac40638019ae0648861c18b37fddc964390429ec0a2dd8d41a6d00d4315040072842aa8065c428f727173e73f069f41a7f0a7a9fec18b0ca96419040062ec18fd7402a5910101c5aa242a50c20164da82af0062e01e62281e2a07ff01c7a0a6a070a6988841df67280a5dc186807ea01ff6636062b82bec0aa8c2a790a8e41bb0181924666141e60078f8196c0a3a803fb2901dc9621905984187a078c03b26160100ca9206de19cc0581fa35a46346270150a943280430064325044dd1068a16850068b03063c81c3607ae02a6b066f01860060ad48549c04900ab9c1ae90a6f01a275a033b0a5f4f078dc45e0dca962905b9418f006bf82a39070d0ff01fee061c02a69)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1076bc2a666a80638139c18240a98818aa0609c1d6f293b0007c06c513302932110b9ebc2c34062c1eb41ce00ab841d704e007ac02b6a0a4d01b7c061c818320ba9638041fa30738c1cf3075cc2afe0ab881822070dc18251c29710ac881935fec8649041eee0a5e800b407906945024292f7aa072f42abe0aba12f52d818ad7e90ac4b300dca47041eac0ad9829300ad802bbe06de01982afb0a985a8d3882a3d075a875c18233787ab062edffd39c18a5062e81ec5061b8182e10296e0abfc1938064c81abf658864100eca840419ba0a5d800b00a4ad10dc7e306af5a55b002bc19fa07ae9eb0296ab7ed96a04006dc9eac1ce8063a1384182807cc81b62065b000b0b02bb70afd81941ee907ac419260a0956cd7ed20abd037aa0639c19200aaf02a7c06dd402e19101076a81e3e6c197a01ea7f10c8641c6432190403719141da9fc4b05fd819770649c296101a06a0afbde0b0802bf50a7c01a78063e433ae26b3b4060079f819a00a4804063fc0641a42bee741ebf0668440afd029ef069dc18f80b8431804eb09a4ecb7190c6417418fc079ec28fd001f620aaac1ebc582bac06600ca943041a2907dd419fb0aae32a508641482ae70a8b6a1750ec12c1cb977dd64321907f50c864107ebea1710ec1985c43b05fa8cfc19b7ca9fd4b05ec428f40a3d9dc42ea58a01063ec3fb2a201 0x1c96da4b0614e886c1963a21b041b6f6fd003dc2b3f542822064d82b61426742a2d1c2ce00843108042b340ae8550a5e429ab46d0c50ac802afc07b8c1be507eb42ae20a2aceec1e2b643a21b058d95b800f40a6a42a650aca0026108416335a50aafdbbc1e780b18c28e2003c828b30ace9007ff419310acf10842b300adf510a6d41a210a5d580a8a002610c410ae88296e0f30a69850b1842a3c0ab2b707ab0ffc207ea019f206ac81c605be0a4f15c19dc18a4064d800f00ace8ffc2b380a5cc1ee30adecf743a62b0614e98ac1625673003b42b352c1ff8064b029704c3bc2c65009742704497da62a065d298ac10a0a42b22324003a41bb00a5b02b2d1c2b3107fd019280c2aaf3be4600ac9c2b742029ac3c297e0e107e8066350a1f8b0ac8650b686c157a0a4cc1e6d342ab43ad025ce98ac1973da2b04029884c10a1e400e30adb803b661010a69419f10aca81ff3638202b2006ffc29650adcc293f0e43be372078b41ced073a41dff72600a9213058f002a588c10a8ac287507ebc1f7706ec61d368ac1c96da2b041a3f62a0aba02af6073fd5c5f8429290c964380590e842c10020a4f96a82b30002e82c98a12e41fc1bc2be55d6e563c293507acc87ef062cdec01ce30ab9074310a0ddec840689430ac882afc5fa07395eb42aa6063e41e73079fe5cb506c10a4b80075b41b7d) (cond (Nat.blt j 38) 0x10a4c001600a78d58c1aa7a643219042bea07e0a889b9c2aaa6ab0a1fa14a986c1432a61b05ef617690e81004edc0af981e829fe069a829be0a113d0a78829f007081391d53807da0dc1a6e4281abc2c296e0a2b99dc20ad9c9072d8013a077842be50790a7f429bd07cb41e3b402b2a7ba07ba41eb785da73a0617698e8100a630505cca906c1631a40b04029840410aaf81ee90a5fdbd400790af9029b00a7a02b630acfc18313b70a1981ba610533b004c829b5078134501f3f2364c2bbd0710a7d42be30a6bc29e7065b45644c403b691410a2901e300668428640ad842abbc96d43b05be4ce18ca906c1004b82bb906d0a7c41a3d232061f85065a4f0740a78d2dd4acd6b70a6c429b506fccc1c036a45010a5e1b88807a981a6c0a2802afd00a94110614a906c12fb004a83b658a0107c5b90a79019b202593686c15ba078981ca20accc01260aec419429e9068d5aed0ca842c16bb87da43a042aae0018f5063d8fb01b7a002ab70aac1ca01e27004321104287e6e50758801200aeadf0a78c1a2f0a68c1982bb10a5f448829a706f942ce90ada02b640acf819200a0c59d9e0a0ac193f2802a5904107cb0cd01a20071e01c6e159701b6c0a2d1c9259368ac1074fc1a7d0a1c614e906c1972a41b042ae807ad400fb0ae99a0a6f81a2a0a5f82b2507ba01cee06fa82ae707fa828b0 0x10aad484640615a206b9857290a7c819f20aba9bac28be00a96130418a0ca586c1460c8da43a042ba8074e400e10a8c0b0abc018790aadc446075c902b340a7f82c2c0a7e0196e859320a041bbd06fee4ca986c13828b8005e01c3d1c80aad02f82a2d7210b08c2dc2a3b06a9c2cba00a965305bb42aec061d429fa0b0a029f41790a7f81e41fa43ac081f850750060abac29f90bc1780a8ac28e90c2362002ec5dc29f80a3a002a504c106acc1901c390c40aac02a296fd0aba418720a7ec188d9001730aff82c82a360a7d81af407a06e06c0a6f800adf03100070d81c845c2b7b00632130401d8c901001bc29f10b40affc29eb0a7d42a23342afc433082b7e0ade8186c3f2415c41bef0c1ab50a2b4d81206fb4016d0b30a8881b8c0abed0c82bf80ac0a7c02bfe0a7a837ed061ad038f0a2b01beec9da64a04016b0b10a880a0abe50c02aa107b0085436042bf50a90a8b429ed2018f0061a01da50094324052e82b3946556732f07ba09b81e6c0abcc2af10d78a990c42410ad07bf429b37290028a60a5c25ce986c107bed0c6982c132d0da4328041aab0055665bc06aa828a2207005884e95a12e42bed0a10a89429e507cd42a02bf30a6fc29f7529078e4293f6eb0768c197e52b0a6d428a7076a41e330acb9b9c1bb10a2841f230a6b41890b11c59e56ee9d0c864162d0aab01ee6)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1761141e6a0af8c1cf043b065941c360a8a32bb59281003ec51bd4150a9a828fe10193b062cc19355260af942ba506cb0dec1eb807d93590c424137dda96109041f680acf41e620120a3ecd1360689419360abec01b1071d8c0601a9456c03dc2a360b188ad4b34196e064b4e08197907fa019ec068841eb0102b390aef41930435074b028e4136070c0725ad8040ad0a30d065b4b0f61b2071d41ea3065fc2064881921439077a419b0065b001af2869cf5ae077ab690c86410f40b0fc2a2b0a1e41ef92b220a2c1c7374192a2f21b00b00a8cc2a63079a41ef10aef82bba0739d0c81d29a92d41b041c2c0a88b29bb52c1c96ed4b041bfe0fec97804197eecafd4b04ec44baa5b50ec10021c3b53bc1c6c0b28819620f206ae819220a6a018f6065d818f3063d40183b02bee10aa830a2876a590a41063d41ab80040ea1a64ec0aef81de5064e01fbb076bc18ff002bed4b20af842beb0c3a46942a384fa1ab082b6f07dc018ff067a01daa0aefc2c01937003a06a820a8dd3a819e3467063f82bac07dc4283f07afc18fd0068439c68c2a360b0b02a240e00a9901ab0442ce30ace82abd2c1eea859430a05bd820afa02bbe6e0067841cbd6fb0e00a1bc293506c841c71077842baa0a36330b40a7ac2aeb7264ae005fc3942c2e3d1c82a300a8d02af4061f42abb0b0a82f82a6206ab82a22 (cond (Nat.blt j 41) 0x1da9fc6b041a730aab400adc41bea0b0a5ffda961904293306290196b0a9ac1e250a4fc1ba50b7610805be01aec06b801a700aaa805cccc59c18a206e8c2a690160096432054d07d081a70659c29e9066ec1961065a01df1182b6c08cc5dd9a007ad439b981e200b09dad8197a07cd82a700b1f158819a0101974064fc197f181eb40afdc1d24075f12b019b606ec82a62ca6ed3b05092a631a05bb90f1bbc006e841b7f4a93330afd01c7107ac430079c1dec065d82b6b0b08c7bdcd4a53e0a6d9794186d3200acc8197b554981ba006080197c066a42934da931090419f3060d401e51ed0a9a886e067d0a28828360a4b82bef06584c065941aa61f6a5d0e410ad8840b0802bf6141e27068a4196500ca9420419b70ae9c1c2c070e01f7a33e6e50adac1d30065b41aa63ec0fec94805ba0007ad81a33060b82b65065f41ba0065e819a3009064d019b0065a429291c19600a0c42a650b1c42bfc0afc81e2342d0658419b43e90ae901c3507dddb99b89b941d2d06a8c01bf202a640b1c03b6592016b95750ac9cca401d0c9010acb1cdc19610afd4197c065c4197407b802bed0afa4fb81d6e6a8642d31b05afc1ba10a8cdb8b253b4ec16e000376d068b402a5d1c10ac8000fe613081eaf0a6d429210668001b70fd1c6fd21af5d6d82a3c0a9b13fc2b6547c0c193207c881df206698a13b 0x10688819f9065ac1ea347e0b1f019f30afa81ab20a79f658c42417fe000261514122506a882c7906abf7258c641073c419f5065a02be6069c42bb8069c81aa9069cc023b7a9069a028fc0b1941b380a2c029a80aec0d315e41aa00b1dc01d084c106ab029f5ca96319042dea067c91842c37069b81a69224061d81af82341f4071c018bf0af8c29c1a6f00193c064958d850aacea17252c1ca85429042c72c97421904d0aaf8000ca9650488c18e70b0ec1866dca62190405fc0a68018e50aab0053f4ee06a8c18fd0a5f41a3d002b7a0730a7f93b0007722e06277c0635f10b1982bae0aec82da40709c184ccc2bb8781a7b07af580aaa4187606384de01cef3790743208053493c10d42c393ad077b8a77100631030420a2c429b50a9f41bb5372068e400740aa98dd418710b2f82aa824186806ba86d45ec2ea50a010abbf7250864111cb32a7f5ac12c1aabb7ec94a042ae200bd321f592c10ab801aa4001b42cb70aa842a7f00ca963077250c641843961b041a7506dc01b76c43d61b044060f41b791aafd6431907b27f5ac1001eac3710a9b8da400650b0b02bec07bfc1fb1063a001fb06447242c0ed9428042c2a0afa81efd07ebf650c424100184d72117742907bec2baf001bf056e06eb0287a36200b7644043078ac2e590a01426065c01ae0069ac1ab401bf7f190864106bc01ae4)) (cond (Nat.blt j 43) 0x1009f439802a50cc17330abfc2cef2c1b270b4bc2af900a431304646f07df81c260b29dcf028be077981e2c0a8e25e98ca814b000d63250402780b48c6dc2b3b0abee5d298ec14390a2e829fa7e3642a31b0400be275282d201b40b3f8036a148100ed854050b82caf0abd82ce600eda90041afd5650ac8c2bae0af9d5f42d429c19065330689450b1f90b01a2b4b500a93130420a7d01c72001ae2060b81830963da1b042aba001a305347f6002a3c0b388286072b070b01c3073206dc029ac0028080b59c2d210a19429b70a4ac28bf06d9c2b710ab9c1f630b30b1d82bfa5aa1c1ab10b2a041fe070841ae60afa82dbc0af841abe06b814068951d01aa1069f2a5f18ec1a84c63b042bf20af981aa006adc7002928072772ca974390401d908010af9400afa82b7107aa41abf069d802650ae0797b36175855e10b0a42be90adc01ab90a0c01ffc0d55a307cf01ff007ce81e6a0afcf2a5842410b1d81aa3066fc183406a881ae10a9c428ab06c8c2bee0a1ad7cc19e607bcc1da7071ac192b57a0098c2c270a0b82b6e0af9c299cf9ec44070f818aa095e4196f065b81ea60a7c028ba073a81f6a0a0a82abe0718028ae0649c2aba27b002b6d0af9829af0a2dc1f3907a942bf0065b41a6a00985ebd44d20750a4281a6e0a6b829220a2d829360b1ac2db106ad470ba9648041abd0c1c2b (cond (Nat.blt j 44) 0x42d691fd0ae842b614ef068ac1a42921060a801260b8d548c1a3100a973104029cc4c143b067980358c8c100a6311040258c181075e53b82f5b00adc4801b02b3a0b4a81981b620b5a82b340b5887d82b7a5e20b0b02bf35aa4e8061802b68396cd7844342cf376e0c036a4d010a8e4198184fbc1f7f0b0d82ce256c060881e274aa7770a3e41e670a9cc1eb14ec7800fe2b506a0ace17802d601f40ade02bf1060f8b0b3c42d2806406d802d685a80ad98cc8da97a042b7900ec984056bc2d280a299dc42def7aa0adb02c284e40acc03d83a121c19be069b065694750619960a73fe0c74328051ec29f1071ef1f6992810b0ec187a4ec4bb27e9ac10abec18234b1fb652815721e80b2ec1e60002bf9071c418402ad0b4e07b02b70072c02ce90acc02d20701b380b5802b2a5b80f00064321041ee5281c77071d41a3f3f7751b82c2c001a3c06bc13e01a640d5d0407bb829ac072b802aa0af9818330b6cdf5b50acb4506ba44068ec1aef4f70698c02a5894157200a9321041eeb0a6a41ca900a9c3c02db000a9755041ae50afed2ddb0aca42cf9541b310b4e42b230b4c47942b695b10b38920b0982c2453c4ec00d9745041838282920c97da4b04d0783ef071b480a89f25b68ec1c94da3b052a850a7865f698e81632a10b042aebc96da1b046e15881e300b2ac01214b8561078bc2caa 0x100854370402f613f0ab0b6848d42bb9060302c76281cf90b1858842b7913912b0b4c8206aa429c1aaf06ae02a418a9061ec700bd44f82a8b0b1d5f2450b4c42b780b5a02901ba00b6a02b720740b5a803728cc17e35ff072b41cbf0a80749c18a70770720ae940150c88106ca02a324fb0b2854a01bf485ca63a041cb3073065e02b3d07400bc44e82d2d0add02d640a006df02da40adb828e40b5f08c02ce1065c52fa176a5281854da3b041826062881ab17b4742a10b041cb90a8b42b3906fbc1c01caf065d002ed0adc02d620a381eac2d7822c0a9c029ee102d29742a31b041823072ac196c5ad064d82cf800bac4d150a00b5d88a82bae0adb9684187e0c2d2707cc21528cac14ac0a7ac01322e907e0b5d08a02bac57f061f02e610adb02d3c07806dd02d7c0ad997d02ab83ee0b1cc80684ab0bd434072c819c50c1b02a28062c81a818b30acd14cc1ac1b725ac0ae902cf5079eadfb6528122100b9c4c02d722260aea82b6a0b3dc2cb707fa82866a9431090430a1ec2b310629c02e512e4ed07bf82cf50b2d41b2407fa02864061943a10b0650f686c10acb8012b2e20770b5b48842ba5578067068d82e3a0ad942d3507106db42d750acfd7b44958e42afb0a99403b68d4100a9303041981c01f690aad440c2cf00b2c01fbf07f8c1fa90a1cc1d7106bfd9068c2c10a489e9802be))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x46901bb006e8c2bb1064c8292f7e800cd45f900bbf82d7f66463806bb03e45a8c8c0250c9410b5c82d7c6ab0b6a429330628818230b7841e7127300a9421049202d6f00a4213042ae7943da2b041ca41610e58ac106dc41f370ed843804ba418b47e1060064ac1b210b686c10ade4032d0b68829320b7802baa1461702f57e0073e02b7806b8018b37e900cb05d458470b5d82ef563b62f06b8c210516f6ef06dc5efc30addc18b2005d0cac18790b681fe82a600b4d428fa62900ca829290b6dc9a42bed0b5fc292f0b6f42ba700eda97043aa592010aba658a886c12ef0aaf01cf226906bd02c7263500c985a42ec2db10aea42d49942d7906ec42be90b6e42ba335aa42cea0b2a82c756354b20b29840b4e02ca007fec282d6ef07db42a6b0aacc2a650adc41f690a0cc25f00a1f429c2cb41ef0028f00ab981d74b4da63a0490a50a2ac03230a2e82ba60b5d82c81bae0b6d82ba00b5e028f67e17f20b6b89882be606a901e3e079a8029c84c100a9217047117f41b60082a660a5b81c227e206a8c18e60028eb0ab8428b7079b41d6f1428a7972a31b0418e77ec0aa882a3e0ada81d221e807d8828000a3a4283707c8c02a440c17b00ada0053a06ce01a27076fc06ae0b2a42ca507fc82af80a9801b37075a802fa0af0b6948e42bbd6250adf45985421904021508c106e5b50688818a1 (cond (Nat.blt j 47) 0x10abf82bf20bbd01eb80a5a02d6132d00d88806ea42a270b5b029bb0aacc2bf906efc6941fa10b6b0332a08283707e942d74069b41ae3076ec03611c1ba80a8981fa00b6ac50afe06070801d3a0b38429ba0b7b82df61a40b5f42ce306bd01bb3064e0dc819848c2ceb064802ae800d80606e9c2a2507dfc2daa102bf7141bff074e42ce00a6e42ab10b7b42df51a3081ebb07af42d6c0b5c828610a0d42ce206bcc19373710651220b3a818ff0ab9c033f141ba60a8901f7e0b6a42bf606ef02966328101c2206ff829b80aac068826650a0d01fa20b4842d71069a828ea06b801df406dd81dae0b3a41b7d00cf840afd4306ff41d370b2f81ba50a6dc1bbb0b5e82ce006ec0dbc48c033d0c2bf4081bfc074d82cbd06ee82964326070801ba40a8882d670b9ec1b7c6b5074a0c941cfe1d98c2d7900cf01ba30a8842d660b7a42bef0abe4c9c1e350b4e82eed006905c1ac960b6959a98f870aef81b290c2d650a4a829fc0a7e001d9098106c9c1b67123073cc033917c081a30142bbc502da366863c0b5dc1ab52a8074c81a3d0fa3610abd82ca406d981bb6321071a818bc07490cd01b26065e428f4065dc2af4070801eae00684ce040aeed30b68999c3f02d760b6805b5abc1b7d06de41f3f0b5d02d240b1d01b77060c81a3c0baa02cb8d974219041a240aa801c320a3937190ca41 0x44dddec2b6c5bd06a801961c964219042ce70729c1cab072b5a9418ea06cc02bf70728440aef41b3e06b882dba07c9c18f00c19fa068cd90ea4ac1066bd0b0007adc1caf074d418eb0b0fc18ed063b003795850b6d41a7c0729018e706e983ad50a010ba94bac0259094106ca82cfb06d90010c8001067942f3d06d986c54cc1b3406b942b21011375738082b687c1bb400e45ce42a6f0bcdc2da66a01818bb06d8450abce5934cac1d9643290659368ec10b6ec1a7c0ad981fb40b1077e02bf4075b87b41b2c00dc02e690b98418e606ebcabc2af10a9bc2aab07e8c2c33071fc1ca10b6e81af106d8018be06c802beb077dc1dff071d41fb30679819a606d90186907794036f1b86ef0bcc8192067b0b6842f30004320604010c418167c62d62a00543110440b8f418e22ab0abec2c2f071ec1b3a082baf006d0dac18e10a9a81c7c0af982e3c2aa0b0b81c7a071d828bc7300a9983ad50e010b9dcaf41aba062dc29390b2982b2b069cc19e807bcc18bb071fc1d25062f82c2f062f418bc006c860a2e9cb82a6472c0a9d89b36590c2416710b2cc1f2f07fcc2b210abf41b230afac7900106c0fcc00dae0009ae40364282ea20b9bc2bfb0afe42bf706eac1ba30b7e41be1062c82df10aad4296b32d241c230709c1d3d0b2bc80c19e70b2c41b2606cc765d0c6411340a3f8193e065ac2da1)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x4efc1cb94a408183a068a41af10b4e82d30068841e39001a4ebc1a66477529070b81afe0b1a8c88006806b06fa42df877b0adbc28ad0add41ab9d964319041b680618c28b0070a8eb01cbe0b0a0206ea81e34078d81ff00b4b42de916706ac000660c1a0eb01a5de0287106598287507dbc28ad06fac2de80a8941e3307606fcc2be90b4b17bc286d3e500272900198ea819c7cdcbdca960b4b99ac1b3d0b6d850ba8c2e70d974209044942b70d964209042d28081cb706d8c183e063d880709428a707fa4e9ce902df0072e419391c2c230abfc286906da81bb506e9419f70018c7c019021230b9b42ea04d9a1d8c2d7d0b6cc19350c4b02c2a0acf02a22077074a01be20a29975670aca800603a60631ef4999dd882d7c0b6c82e6a06f94b9428610a1bc2c690c19346200adc48cc4d818fc1020b0a42af90aca42b3b0749d607606f840062459982db172a06d8850a29003a40611ed1c2d24419942db006f8c2b670b0b42e682e30b19c286d342eb1724729072cc61028a307f955e4e8c2dec2f7072dc1cb500d9645042bfed943219041b7f4ed078ac01ea0a8c01d760b64328041b6e00dfdc082cff2d9802dab06ef828680b98caf82dbb0adc01aa21c1873071d82be0062f4fac1b6106b94069b37e0b988af42c61298fc2daa06ef4286773f0b6882b3f73c0b5e01b310b6e801d909c1 0x41bf4c943219042e210b1881c2006a0a9c81be600285b68f901f8193a0af959a02931064c81cef06fc40372a5c1069841ce806bb01da20b7fc606ff830b1f8cd96e01b2607eb01be0076c81e6a068c81ae4501b3206fe16f14f41a7a1ee0b2a01a3c52e874c93b042d620029e60b8b434a9feca919041c3f330073a42ca500efc1f16064d4292c068f41fa40b7a41cb60a1801f60402ca4073a01c3e4a2079a81be0064a4192a4bc07698007b0792273be072d5d06c92610c864106ed01b2d42907980cc060b1e02cba42a070f12951cd0b01e3c008941e533bc7a90a2ec756d281baa075d49073b42c37075e41a3a843a92b047064c41cb215a06c842bbcb5ed94a041b2a4260eb532804cb02834078f02c744a1c8ed94a041c370b2d5094034880e0743b715e9028b600964150559c1ba4075bc30739c2c31068d02072ec1d75063b02d21064901ce106f8c1abf0b7c82eaf06fd42aef0b7f8192307fdc18aa007f81c9306451af82dfd0b4801ff607df01ab80b7b400713b30adf41c3106dbc03b32819210b7f460ba901cbe2ab064a41bfa06f802b7c0a1f82c3e073916a82c2e0b7bc306ec01d6c073981b675a800964210401c83b11fa06e0649c2b7a073882c2c072d81d700ba881bf80b7ec2c3c5a80b7b41ca806fb01e3806c941e3c068801d6a07680c9c1be6c8ed96a05bf42c75) (cond (Nat.blt j 51) 0x42e330b8bda482c7e082e6d06fc42c81bc1dbc065a81aa10a5d000bc26b0bf442eb50b1fc2801b2d0a1070f4f84a241bbd062e0032594810aa801c7c0b2f025f606dc02bc1ea80afd81dfe002e89a42f42eb30b1f41f81fc1c3b3bf07dec806cac2c7b181a6038306c8c2b82e3c0afd42863b76ed3b0400bb0725bf4340076424041fb80b5f42e2706ffe58b4c6c10b1cc196007a942a7d06ca41c29433009901c82e01e41e82eae0b1e02c763f6142f26117c81b3d0b8dc1afe002d02dc1c35fd96439041b480b1d02f3f0aab01efa0a1a82af606ec01c2e0b1882e351bb06bf17b81fb4074b01bfb141b3bdca6439043b7eca6a041cec0b2c81bf8071f02aa2001bf2068d81bf5002f373f000ca85405b981a340fec6580400ac23b0af0700aad42a690748c2dfc00c964504606bf01c01be30a0d01c2c0b8b42a783b00a9e81af40b1b81c6e06fc82ca806eb1fe01ce0073a819f007bc82e990a01fdc6219042c38a64ed3b07abf72681072a802350b8d82e34dc94329042af8071a01ba600184fa8f0b7d82dfa076ec1938073d41960064f81bf70c20b1941cfb142af90b8c803e90607c193f0a4d81937073d01bf60bb881c28073b860699c1da80b8cc2e3106bc818ff0a0a819390b8942d34062f407c8c41da1073f7f6a50e410bbe82cac064e8193900f99c22f0a3072f41cf71b01b1 0x10020c2ef50040b380041c0ffca964390403890b754d683f5046014ffd8dc2e7c068901918d42e6a3b30803d90fc1c534ce03bc2caa00da414042be100a4103057f41bf70030b3dc00d10aad80101ce30040b2f00142ea2005443d17c001100f3da9643904008e0f1065cc00cc27c343b50cc1c6e068981c2106799cd02cb60b9ec2e790afa02b64963da2b0419a8010c43b8b0eb27a2892070beb82ae00a9c02a6e3700b2b02cf406ca41db6076c82cb600d9433042aab0b2cf6a58ca4106fc02a667f70b9d4293806fe41baa06e902e3b26a0a5e81f680a3d81bfa07ec02ca606fe3293b4ec1c86ed4b041dbc0b3c80102ce30042741b00040e46a40030e60a8e800839419b60109c20bac81d363660b3a8026f102b210aad42a630a9841dfb0b9802ca11ab06fd01be7069b01bba06fa4292f7c282ffea9439042e31c7ea96a041fab0108c3801e89b01971068))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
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
        exists_eq_left, v1930, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
