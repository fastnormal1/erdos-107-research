import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,false)],[(583,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004cc29d08201004c421d08201003841d944201004d82e084201004d029c84201004c825c84201004c021c84201004b81d884201004b02d484201004a825484201004a021484201004981d484201004903ec1d084201004882cc842010048028c84201003f824c84201003f020c84201003e81cc84201003e018c84201003d814c84201003d010c8420100500fecb4040103cc03b72d010000001fc10f000edcb20400ee00edca40400ec00edc960400ea00edc940400a100ca98204007f00ca98004050032e1c41001d4036a1d41001d803261d41002f803b71981002f003b7190100e00ba7650404002e5d94100e00a976504034400b87650402c00002bc100b87630402018802a1d94100606000a8763040101840261d94100000003c1780261d8c101f00a98520405c02a1d5c101500a8753040580261d5c10140098753040000002f04031d940101200a98420402802a1d1c100800a8743040240261d1c100a00a9832040000009f0402a1cdc100000007c10098733040000003f0402a6088101a00a742404060029d0881016009742404050025d0801012008742404040021d088100e00874200403001d5098100a00754230402001d5084100600743270401001d0c9410000002fc10074320040200148408100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x1c964219040170dc5421904016ec95421904016cf65421904016ad65421904077fb69824101bfed9609040269cba96090401e11b86f2e1d8241015fed65090404ffb590241011fed54090403ffb58c24100dfed43090402ffb58424100bcb961090401ffb544241005fed41090400ffb4c42410058c8c83fb72e01005848c03b72e601004fc8b83b72e201008b03b72a201004e03b6ea201008a03b726201004d03b6e6201006f43f6a6201006ec3b6a6201006e43b2a6201006dc372a6201006d43aea6201002137004a87e43b72de01007dc3b729e01007d43b725e01004907cc3b72da01004887c43b72d601007bc3b729601007b43b725601003e43b6e16010068836a616010068032a61601005f82ea616010078c3b71d601003c87843b72d201006fc3b729201006f43b725201006ec3b715201003a86e43b72ce01006dc3b728e01006d43b720e01003843b6e0e01005a832a60e01005a02ea60e01006b43b71ce01006ac3b714e01005882a614e010069c3b710e01004ac1d950e01002c43b6e0a01004e82ea60a01004e02a614a01005c43b5d0a01005bc3b1d0a01005b43add0a01005ac329d0a01005a42e9d0a010059c365d0a0100594325d0a010058c2e5d0a01005842a5d0a01004fc3a1d0a01004f4361d0a01003b41d950a01003ac1d94ca01003a41d9506010039c1d950201 0x402f917ccb87549040176fed65490403a4cba6549040174cb965490402ee174cb8654904016efeda63904016cfed963904037acba96390402f22e916ccb87639040166fed9539040374cba7539040164cb975390402e1164cb8753904013efed653904013ecb9653904013afed9439040368cba7439040138cb974390402b5138cb87439040132fed6439040360cba6439040130cb964390402aa130cb86439040163cb75439040088a402b12a812bcb87629040335cba75290402a4127cb875290402e8c9875290400fffed642904027e121cb873290400fbfed53290400f9fed43290400f7feda6190400f5fed9619040323cba961904027b2720f5cb876190400effed95190400edfed65190400edcb965190400e9fed94190402f7cba74190400e7cb974190400e3fed64190400e3cb9641904023d0e3cb8641904023e0e1cb873190400bbfed63190400bbcb963190400b9cb953190400b9cb853190400eccb753190400b1fed43190400e8cb743190402bdcba72190400adcb9721904022a0adcb872190400a7fed62190402b5cba62190400a5cb962190400a1fed52190400a1cb952190400b6cb752190400bacb652190401a4079fed42190401a2fdc42190401a0dc9421904017eda9421904017cca8421904017afd64219040178ed64219040176dc64219040174ca64219040172)) (cond (Nat.blt j 4) 0x40323b3c642a0402acb8c542a0402aab8c732a04042587ba62a04042387b962a04046487a962a04046287a652a0404a146087a742a04047f85a742a04047d83a742a04043a87a642a04043b879652a040477859742a040475839742a040473539742a040433879642a04046f538742a0400e9537642a04013fc62d51b04013dc62d41b04036dc42d41b040139c62d31b040137a62d31b040367642d31b040273b74c61b040131a62c31b040361542a61b04033f842961b04033d542961b04033b429631a04013e543761b04013c532761b0403e1437651a0403bf327651a0400a7537641a0400a5527641a0400a3327641a0400b9547631a0400b7527631a040327542631b0401e4541760b0401e2431760b040126547610a040124537610a040122527610a040120327610a0403fc537210a0401ecfeda96904036f1eafeda76904036dfeba76904036f1e6fed976904036dfdc976904036bdca9769040369376ea5da4100d9cfbb2ea5da4100d986f3fb61da4100d907cbf721da4100d88ce7fae1da4100d80deb72a1da410021bc00cf4ddcf8f2ea1da4100cecde3f261da410021bb00ce0dd46c32e61da41006b3fb699641006abfb65964100ee32ea596410069bfb69924100693fb65924100ecb2ea5924100ca8c846932e1d9241005fbfb69524100eb32e9d5241005f32e5d5241 (cond (Nat.blt j 5) 0x1008cae5358ec1008c2e5f50ec1008a6eb65ce810089eeb594e81017a2e9f18ec100ee2e5f18ec1014d4ee2e1f18ec100edae1718ec100fa6dd718ec1016fae9318ec100ec2e1318ec100f8edd318ec100eaae5f14ec10149ceaae1f14ec1016d2e9314ec100eeedd314ec1016c2e9f10ec100e82e5f10ec1013f4e82e1f10ec1016aae9b10ec100deae5b10ec100deae1710ec100eb6dd710ec100eced7260e8100dd2e329ce8100dcae325ce8100eb6d725ce8100dbae3294e8100db2e3254e8100da2e71d4e8100da2e31d4e8100eced31d4e8100d92e3194e8100d8ae3290e8100df6d7290e8100cfae3250e8100de6d7250e8100ceae31d0e8100dd6d71d0e8100cdae3190e8100dc6d7190e81013ca1ea58e81013c21ea50e81013ba1e9d0e81013b21e990e81013b61e594e81013ae1e590e81005bee9f58ac1005cae5f58ac1011fee1f58ac1011f6e1f50ac1011ecbfae1f18ac100bf2e1718ac100beae0f18ac100cd6d4f18ac100bdae0f14ac1011c4bd2e1f10ac100bcae329ca8100cb6d729ca8100d8ecf29ca8100bb2e325ca8100c9ed725ca8100cf6cf25ca8100b9ae3294a8100b92e31d4a8100cdecf1d4a8100bf6d7250a8100ccecf210a81012f4af2e31d0a81012eea31d0a81012e4bd6d71d0a81012dccaecf1d0a81012d68f1d0a8100acae3190a8100bb6d7190a81 0x100d86ea771ac1019dccfee9f71ac1019e6a5f71ac1019e1ad661f71ac1019c4ce6e9f65ac1019d19ad3bae1f29ac1019c99a53b2e1f25ac1019c199e1eea5a8101393b5bf16c10138bb67d96c101383b5fd96c101bbee7b7168101bb61fb7168100c9eea7716c100c96e9b716c100c8eea7596c100c86e9f596c100c92e5f596c1013a321f596c1018bee1f596c1019c2a1f596c101aeaea7196c101ae2e9f196c1012a2e5f196c1018952a2e1f196c10199aa1f196c101292e32a56810128ae329d68101282e325d681017ee1ee99681017e61ee59681018ea1ea59681011d3b5bf52c1011cbb5bf12c1011c3b6bd92c1011bbb67d92c1011b3b5fd92c1011abb6bd52c1011a3b5bd52c100aceea7712c100ac6e9b712c100abeea7592c100ab6e9f592c100ac2e5f592c1016f6e1f592c100ab2e57592c100a96e9f552c100a8eeb65528100a86eb5952810198aea7192c101982e9f192c1010c2e5f192c1016b50c2e1f192c1010bae17192c101186dd7192c1010a2e5f152c1016950a2e1f152c1018cae9b152c10108ae5b152c10108ae3295281018b2eb25528100ffae3255281018a2eb1d52810189aeb19528100fe2e3195281015ce1ee99281015c61ee59281016ca1ea59281016c21ea55281016c61e595281008d6e9b70ec1008cee9f58ec1008dae5f58ec10158ee1f58ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x46880972d61b05ca58c681baed97a052800f643219050ca586c117ba7d943a0400064103050c9842c108741080421d0ca01974d31b069d358ec106b526749631a0404b7501dc2a5cca017e153731d543d62b055c13e99a4eed19dbd725f596c13744804b353400d642004b63c73536a839642a06a5f552c1ca9641904035508c13b46a06ee46036e182e9d4e0100a75250406772325f552c106a0002ea5d41a97d65b058c60e5d4a81002ea5ce010a975380418f725d5241025cb106c1c97d43b042ea5ca01780a7d654a043e1708754280403e46999b25f592c101a1600ecc74d63b071d7592c10a743280429d50e0165432090403fa00d641204b00ed645055cc00af42fdc963190725bb4ec1115c8042c4bbb96ed3b041d8c420156f00fc52c2e5bb52c10764108055a80769542610b04021d510166000edf6ebf26c101de6ebb7268101ddeebb71e8101dd6e7b71e8101dcdb8ee3b71e8101b86e3b69e8101afee3b65e8101af6e3b25e8101aeee36a5e8101ae54f2e32a5e81001b7b2bf5ac1001b7b27f5ac101acbadff5ac101ae9ac6e1ff5ac101acf29fb5ac101ac6e9fb5ac101acf25fb5ac101ac6e5fb5ac101ac1a9ee1fb5ac101cd6ebb71a8101ccee7b71a8101cc59fae3b71a8101cbda86a3b71a8101cb5a9a1fb71a8101a921fae9a81019f69fae5a8101a821fae5a81 (cond (Nat.blt j 8) 0x52cc8f41989c418720674e76f76bf064062810151d523d6c2a325ce812e048037194c106f481d07e5300654330545d6743f5869b71946e07f0f0015c46c5e8d398c4e36f37ee0654ef5a45f206937f77706226d00d962305ec1e990b8fa28f25ca810ba853805ca594681a85c62b041dd69dde81e47831f595281543d83e150e58ac1f654319071f6552811ae0069dfd5de52f01872004321704186d4b86b06e87e3695e4026184c163269cad6261061897465732961b041995fcac29725ce817c3b6a0e01328741a06a35952811bc741960b05950c864100431030421d50e010a5310804398014c8441142e8c82010a53208068f1d4a814330640b500ca184281328410a058c6a13586c1014c92985c929debc03718cc100dc643048b0182d0ba842806a1318ec100dc961041a92ad7e95803bc03725c416f200dba73051a47cc9fc03658cc15ab00dc62304cdc021cc801764087320804365cca010ba832804c1dd0e586c10ae749653a04210c420137600c6535053adcaea31952811800ab35e7c0371d1411b8a8c943a0403725041011c05bea3190e81731960b054a1cc6810ba852806a325d681a85c64b05d4a586c11cd9aa31d0e812dff02150ca01754963b0429d50a013e65b7a8d954a044d401b60b00780770a7431806a31d4a81431960b07d90c42410eda82806a3650e81 0x5facff5fd418ee009621505d4e586c13ea0f18ac147c83a962a05be372a596416f2a7592c107d42783a942a0588d0a584281261ca9d65b05b8dcaa5468157257586c11ac583ae10a010609cbc7fb2a5a414b800eca740459c3b1d4e0116b007fd6fd4d1fcd08c183c6600b77f93f17650b02bb7ff47d0723ed7e50b3062a42ea0c2010eba838041f03b69ce01a85d62b05fa43a1094598f77f0d4e41bd7d85808d45852c5a8a9f655281220016e4591fb4ff4183663a0b17f33eb73f088cc713f016e07e1fb0ff1bf018356390b07f23ea3e67be00ed655057c9ed41adae3f7259641a72d51b065cb546c13f217e1461c05b313e060c18d02adfb4f95f9cf85ee44e04dd9e9ac371fd96c1a72d61b043b0fbc5ef29f592c10feb83807aff72a8101bb56b5f84fc58b8182a0a53bb7b30073212071cf58ac100c973605dc8032e5c41062a0fdc9c402ea5d811c39438da943ae0e5842810a961080429d0420100c983005491d25946817275be147ec4f84a401e27b45a27b63e67ff62307a3b006284fc0fe0010c84817a70754ff45500dca80056ef235952811f712547566660794057e1bc4f37fb06f37600dca6104036990c15fd0743aa061ec1b83e88a11e02e14ca010b532080616990e810eda85806a3590e81062073013a86d818247a84eb7f306a0b35a94998c4e01adcf01b0036a5c41)) (cond (Nat.blt j 10) 0x1019a56f8aa48e418e613a365061944f4036590c16e91604760659c4e81859ef25b4c6c106106900d9653043d0ba92009631405ac84d431eb2210a9654804594181dc402a33b7fdc961905b1ea23233e1ed514f903b8188b25d358ec10621a70ba9758059d42a590e011a31390e6d97321904fe8027d5b20feb858043ae14a01061fcf00eca950437670ad0ef0eba8580405aa503b2a160185a963a0402755f5062c84a44b07a003b58d411eb739009ce5b1906812c5d4214c82010b732f2bd41d6590e8117453813f1e3160009bcfcc6b41c1000ec974047e3fb25864107f061c4062c060f89b018a90fd328060a1d8dab44904802f4193c061b018660619018600043200053a50f6a4f58ac14a04a87b0006421504e7f176d49adc96109058ef25b546c11f716a24a842f550d842c10eb0db71ccf72a58641015e42dc18ee0670680e3069008530205253708541080468369d50641975d64b045d04f4006963a7207fd01fc04bc0319514127d015c4300a983005e95f1a2012ca60f18ac11a172a017e15b418750e92f4060e12d82ac182c060c9cbd9e43c1099ff9f8092002a5d4810a97528045d0484a883b69d601063e9c882e14c2010b854280549ea17592c16ef0b10624a2430063017c5ca1ee6a5f592c11e0060910d1cd0186d6710e8060a9089dd81922060c10902d4c42010e02eb (cond (Nat.blt j 11) 0x116034032e0669e1658428100dc96504025d51411e828bb4b9c2c018af1c7edd658c68174a963a04150c42014f2a7b5ac1a74c63b04400c94192957fb258e411370ab183b29d60100c894d8500dc96305ef84c53f5ee9cba1658c2811fa419f018a42aadca7439042904c8022626806288a8006bd632062c5a9cce419c193a73e1b54eb066f06bc5f819421d50601262007543604025d4cc1541630b05054c42815e45ae005432105ec3718c42413a5d318ec10b8432805fe0f8b25758ec100bc989ff7258e4166d66f1ee0feba88043aea0a01ebfdc7a060aa58681238062b53d406ac062f8192917d3a872d1a44ba062c87c54a1d0681062d53fd49d3b428c79c7b9be1ea08d47987c49d47ac701aa97fc192772b1a24b8066a45f07cdbdea1358ec10c7bc6988cd4a10c6814fc062c80066c07ad1ede931d3586c1004bc6f8790cfc0509d02f1eec0372a5c1061bc8ac196b83a941a0546e15869c6ed1c84ac2d216a50e810c29d4ca011260b432c00186b57b1fd0ca753805d52586c10ee325410a060e9d068113d017bcbf8187616c0097544047fc4f9094c42810ac0875328054ca586c184a953a045d05c86ec6d44e002a50c813a8cad654a065f59528113343c0b01310b83108048e48ec193983a951a047d5aa60ca586c1060c729f656c10b83208060e9d4681432510b05d46582c1 0x5a94187e00b9856045d02e550a01a95d64b044064c002ea5d012eb2ea061d04ae617192c1067d406b56b6429068d0196337723223767f061e1aaf6a5c8641171062d03aea56010ba9538042ea54a01068d97ccce57dc025d48010ba94280419692650b85208047819909999c0d7a70619c18370698ea5358ec11710094320054a50c6810ca93280599aa4f586c1529310a040061cda9c1a3c3fb18cbc8a59c4bd44a031022b13bf62f1b90018726a632e2286702f4127063e8187600cba7104032a5c410e82702bb6bc3f85be064f81a390a7430806169d0e813641ff36a12f23b26b57643c752a05fe8192d062fc442b13c23900b8534049907ac18390a914010c40411ed019fc2b8ca1506811282251eb160a9d0681260003b03fae0a013b256e23300d959e8197c29a1f64250656c19eb5f91266b31af244d002150981064c88c60e9d4a810eb7528042e9d4a01064ec5e81c08c48c01a2a26126007d2eb23e0eb8328041c53c93b8196447b1fd92c10720ec752804aa4033b33d6721a7065d29d7592c14819e25f01ee00da8450501ec3f7067d8192117f1a0975a64b04ba83ec19b36aa00ba852042ea142010ba8518048846a82fc021d448100875200614a586c15b200975250418fd064cc02d4c901148e08cb690c864123006d4e14bddc9f64b04ae88b42d418b4064d058fb2bd92c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4d8cdf02a91a0bac6f4ba4bb04ac072f7307354a30e3669067a4fc4ab12e41abe06ab819bd069fcfdc5d0ac5be418f272507c1ec063065cc1965063e01ab46734a93b737d6fb0a13660feb98805090e3202e96b41818b75c2061066e98a9888d91b901827001abc6e76e1c54d61b042e504201060918dd3fc19b7829431a0406e7009540204025901810096100042ea44201a9d641a04bcc6bdae1ff4018c40c10770943108040735066fc19e706a981cd1ec196563b066ec01d9500100d6545041ab426607e29a9d5bd5b402e0c90113e066a916b826e0b9310804506299b854c9842c1009732006a7594e811c0a94d61b041c0ca50428110006aad1c0182b064e80254c8011710ba932806a75d0e81a9d643a04af4b890e8187bb9ed75a05d4b586c1754d61b0578e0a550681065e806ed6ee6e30648c9bdadc18b01aa631275461069b0197b681a727c18b633b3750a16270669cebc9a91dd500ba95605500a954104ffda6daf58c5c529741a0418e00628c2e94ca0167f27c7e22654eba54c63b04590a8cae01a7d061c6971d0e810ee01b9d0e81e988019a0068d8ea098c193e405f4bc10f00325d0c12f92f867b66d00b9756043ae5d601062ec3802e54ca0195c643a07aff72681fdc6319042dd384ac44ecaa8abf71fd92c1fdc61090418bf752c61b0406bb6e16bc37d23823d (cond (Nat.blt j 14) 0x101dcc193e77254196c4e650fe81b210b83e02f473c1f373e1e30658819e60ee0ef1b630ca0a9c1af106881aa84a8918186b56406b88ac5af019f86ae2a81730cbecd90cf85e8cee5d3586c1063e8d84bdc6c47816dc02a60043215044d0010c80811c006a9ddb802618cc106780ca18c6813602f316c010d8fc8193a4323a97b21e2720333972d31b0419ff63701da418fb0c19bc06bc4b985a45accf448c8067f85b05b40063e9d9c19334bb2893ef06bd82b419373b5066ec38c390ba5cc47a06ac03fb58c126a26b22006ad90b86ac1aa56a022185a964a042fc02e149013287ae062fc1afb336067c01ae0854963b04ce8bb20a58c681127fd6310904bd54be0a9cc68101d8091b31b167901cf90a9cfcb31080aed09868d2c8b81ca03c93a10066d82a071b911ff5ffccb46b07a5bc833721a937d4762fa1b51eb2f91e732732e67a13b1ba06891b986f03add4e0137413c01cf1cf4e0a624a3fe2b94b0064b0ea0b22c1d9e01a220109dcf0032584c11bf063941f8e983ae5920107a13601ce1ce4a4ac0ec672067c8fe8ad5388518813500eba840489c1a27673067f43916e4218bc019270e20cbc81aec3233225b55b10f40e513636e0e6011b81c4073507f00dba7506dd7592c13f52b03fb1ea0be1e0975c64b04bb8192212d01cc8307b4a50e566b067acfccab92ecfe403ae9d41 0x4193b01ed419a12b92ba4b34772ef4b51311320c1b6c3ac52906c94e9ccdddfce37943d423236068a419a51f900a974105c381b3d1b41dff8192f177062b56888801d4bacda0196d1e700197f7b352733577d30bf9bbcddc1b2f4753306c9890ed0848d01a2712f1300668c7ddcd4adcae0d00ca976051e87dcdf802550d811418784b120fa8037254c10ed954804bd17ec19286ab1ef068ec7c60a9d46811f101ce52c7d643a04cfc7e9ae8196526f068e20a59468100fe12a92a0f8cbe4794bb0dcda98186f068da0aa546810019747a87a946a325408dd0c0ca9dc8fd88a419fc124125065e07b1ca8325d52014fb06bdc1b303256bf36534332f008432004cadcc8186d2f34ae2f52f70018317a542d32776f3f3226062c8d4f906bd51b4aec736e08ddca18186c2f64ad007c25d354ec100d6327040354c8c100bbc51bb0619c07a9471f65321904ca2a3594e8136f061910c9946c101df108d0f4be0322a4ef06bac1b242f9067edfc4ba128dccc18ee1b1061d11b65d758ec136300196577977a4ed06ba41b222f706be01a276b12fb7634610f506ca1ed5c2330bf069f819ed065a43d9b4213e77651fa1ea1bd4ccbcae0ab84c4021d4c816e23cc061c45f03008543304bfc601ddc1ab02be06b981aff2f46ae2fb1b42e22bf5b8009753504aa0bb0b8f65d04241063b43b65d601)) (cond (Nat.blt j 16) 0x13a07c3b55dcbcdcfc6c1a9419ec7f9069ed5e41ae90ab0a97548047fcac41b72069f01aa84366080ed6548061fb596810ed652805edcdc0db8fc47df718c86411f50065321048c88cf25d4c64101fc41a7306dac1a7506de81aa906a848068ec918fb5a9428371944241fdc6519048ec4e8dfc3ae5ce01c973219040005420305fac1a6dd654209065f195281dc6520904037195c106e9891e90a4dc53209041a70dc6531907f7194e4122312f1e54ac0eb972804ed41865060dc2a594a0101fb12b4da070b553f2bb72717866d06ac419b47e10698c1b3b06bc84062c818614bb070069aff14c86413bc974c53b0407e953c10ae1c901aae066c5ef81a601e506ae01b690eba428052a4d901bc9d81b374e756742077f336fec631904ee06f807e57e653906cd41b6e36306d00875400402a151014a536027206d881a713657ad066991ad0c4990b3f60689c4b44c01b68135a9d754a0454e2a9d654a0402a1d4413f9778427064cccbc18b9065a52d0ec84d06bc1a286bc743d61b041a6b0b600186a06d8c4c01a22063ac18a5060d0035949c1769068f40354c9410e2a94d53b043a03a8180eb5d971d354ec10b16b60699800619518418e652d06ca52841a2d1ceac2060bc1a3936359f8ce88052c06ca063aa42646047a33506026706d841a3e2f2101a6400b842405acd5dcfb55098c2c1 (cond (Nat.blt j 17) 0x571f72594a41dc9654904187b06bb41aaf331066f81b355ff71187590c8641d54321904aef25b552c100186c53752ddc65329041836068cc186006b88ce81bbe06ce8fd02a594e016f7061ec192a1c1ae72f9dc6541907fb195241066c127af4634c3b25ce0106be01b2c729641a04ebb719042413ea27500186406c84182f33306edc183f06ccd4ac900d964705490015084c1066db7194864106a818a9e820e594a8143106bc41b251ecf54321907650c86416a36b73a6ec9f54b04f88827e37c06300183c5274fd5af3b806ef01bba06eac1ae106ba438cba819c1dc1a2423812532b075060c41b2b77706acc1b211e86bd641a2b6a1401ac1a01a7b5f906a0c1abb54866942d0e02c189ce594a8127c3e0014941a29dc96539041a8f93fb194e412a026c22e00ec9650418a00ec972804ff40520068901b240053215040194c94130ef198999372594641328fec9659041a7c7ba2af4b222f0a43108041a7900fd655041d7f54c424100182d2819fc0680f65a02fc7681b906bc82d019f506088b06eb41997a08a41afc06df01bb53aa06906a4ee3a92bb06ac93d09c54b0d994a96b01b5195a81f911cc197f37b0f2ec7f65b04ff5eb41a755a95e300dc95707727d96c1140194c8c1dc53219058e41a734a9226fd63219050f0023b0a9532804b907f88e47ec3918b92981a700018244e5 0x51a02fc54b3183b82887064b018f4065ae9ee596812f1201d50c60106dd97e0ac48241ec19240646f07fa06506db03b92880062e96941966062941aa2062bc1ba557b06ce51942f001d8c8014af06ea028828f19750ec10e90a006cbccac1f4037191c1070d5fc01b6406dc01dc2e594a010ea063fc5064941d4c42012ab47c0a0062474fd4310907710c424171ba1d0e600193e062c95f4187d069e81b3107a5733257eb06dac1c839818fb065c818e30629c01d94801367070bc1b3e06cd81c2006e801e81ed0f01b7c00c9657041b270750f000a975604aeccaf725d4e4106007947f4754360a92a406cac9cb71950e410039402e9d141070ac0062a81875069c8187f379152cc18a55b50c1b6f236d65321905bf00062a0ddc1a705697e336923162b062e5d6590a81067bc0567060b5fc41b6b067b9f858a400629418f0061c01a6d061e81afc37406fe15982d01a9b0076530052b52452bb725d4a414a5dc97409041b3d062382e594e0172e7e006206cc81b66dc97219041e42a5c820100742000490aa58031950c1005432004c9d5068100c5437051c0ffdabd29ff50c82410ac00fd64507ae7f5ac1001ab563f2519c0064801875560068f4186a06bb11df725d0e413630c5061fc1af106acccd419e206ce588c74650018fe061cd4f8183e068ec186806ba8d8b725886415330a1))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x16e90b64f50018ee06bad790193409406ed01ca9061a9aa81a6b0019ad5ed06488196d063b41aea341933758c41dd46e1069d94cd7a4036595c10b007862a0fd065b81bec336374070fcbf81c7c063d97883b65ca012803725dc106ee0800c76300771cc86414f309fa1206ea06ec0066a01b730a9526dc9731904ec41ad49d0c681062bd32f00a40873108044b1ea19f990019a35e3063e019a4063cc18e336b06b8018ed85a972a04da01bb000ba963041927458941ac86b5069a949c2941b4cac1b6d2f306f942ed6ddbedbdcdc44520dc9741904eac19418a4381fc4a19e9bc82c53acc9d04281002f9ef98a95c81b7e36ffd64319060a90c68100197b5bb063c018eb062ecefc1c6307f2c19c1bbb06ae019b032d27c064857fc19402ea11816ae0698d480c90d881c2d0b45b00704b673443711baa169cca8133f62536a4a900c6435041fd9d929c05b706eec3b8498b8a1658ca810b50ec6528041ba30ec975807f5948641364759632a052895a0aac9c47672001971063996c41972062c5b339070901aae062ec1bb50755a7070b81881bb106d942b91c42bc2c0d669661065841a2e07168a2f200a7544047063d8192e859642a041b7d0a450de93b8182b0af06dd42001900325d48133e4a9dc6431904adc1d0c42010216a58a810f206ddc1f80065a418a806a9418b206ea15f81b3c (cond (Nat.blt j 20) 0x1007643004029d0d010096424045d45a89fc3f5ce590a813bd0fd4e600a753004b852c4266f0b7375005c03dc1bbe36f001afa0054325052af7150c2410fe006542106631952816e7dc6f54b049e45b05851e03fc4fd2f8de80064dc19380729c9427205061fc1be906c80f0668419f83ab071d81d41bf13354b9064841afa28d841af0a8c642a041bfc064b01bae33306c983f17e01ac3a41dff7190e41527276066cc03ae5d0116827213a4fc4ed06ec8cacafcbe419be0a9566664001933064d051fd2e006fe41afc064a41bab3a73304b5063f41af618cf41aec06c8c3e57d41a7c069e1addae5ed53ac03f719410e51382734ed3e1270c975439040072917c8186c52c6b4069e40066ec1963081aec0f55f15b757b068f0196d066c59ec1b654b306dbc83e30f206fd40064bc19ba065897e83d0432b5b6068ed090196c069d419ff066c19e9f801bb206db8706ef01ab10f10073210043881bf306fb5ce5906810e85287fc52206d8819200019b7064b0193f5f70bb5ed0f1076063dc1af437f0a17819c763b6eb0a336106a801bf753d195a8197506f16006f9419418e15ad2b66b776b069d3710c86410a96428041d90ca01dc964390400649c19b25f20b606207e06fc98d8cf0032594c1063c4de43ad79c406913a0a96328041bbe7849d699ca01b702af72e062d372590641371 0x41c663b6077975c43b04006e9803259041069c3f71906410eb965804af00065e8197b06c3ee072e4de01cf646a37706d8d3f0196406cf41b4e901b3306cdc1b6a63c06b071801a1a0b80724418e2065070d019e4066981c2c41bd819f612648a1ae1a32b85621366c4dc36aa0f23b0975c63b04fd8dc02e82ec013107541080419b3132614c64164021d4d814fb000194c4810875318053f8fbcda42cc2d00065c41972066947067b418c1b3a4610627c1a4197d070ddbb43f418b90708cf941cb00af070acdbd3cc193b06cd0190dec1b2a70196736e6331a11370bc069e83d05568007320205df1e9868419c1a42c41e02c909f714c424167d0678429d4c6010e30b300196d065b83067a5f06cd90f5e6c1941979070cdba43e41a3a36b4ef064dc1b3006037706c9983419633e136a06cf58bc5dc18ff85a973a044a41e8fa03a03915d849419a60f300196b065b0197f750edc6418b306ff41b34063065dcefc1caa0a907094da53b4193506cb9e37506c9160b96428041c30065801be2181cb607398d9d8b05e84c02d41cba5070637fa061381baa085068e5e814ed58449c18fc001b262aa0f4fdc65490428a63194a810019b2065e819660659d8a05d9960d8c3aea1201072c41b2e064ec1bbd435581c2b4cd8d39c192f06ca0dbc1afe41d065c418ad06fdcf076430805d7f4201ba4)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5042513f0646be07485a806904a41cae066a803fae541fec9649052b10c0616c0ba0b6fdc9649051f43fc2d01ca1071d42c8b065acfc51cbfa5d4e417fa00ec97604d90da18ecee058f1d750ec11c0066dda8c19b80698c19eb0668d0ad29d9fc19e700c9643041ce300ba9710473fc1366dad41cf867717b120537065fc1b783bf06e94bd9806db9500fdc45042817e8186e4f54750adfdc4109041c65071b41c79fd43219056fc1962532641b042cd1a0f9e5d750ec10019b067b0678d9c41cba1bf0a206edc1b7f0a106de0eb11fc19a50709d64c1afc0764208043070b01bee06bf5cf9d81cf1d881d35070a20e990a81070fd9ac1c731b82ee57f0761700019ad068e01f81b754c19be066890819b82072e41abd067b81a7f0f00ef07199ae8193c4630019ac072d819eb07d06dd12066f4ea01f99b490642ec2e9185b03a994a011bf0638003aa5901067ac1c3beafdc9a059901aaf0fea7280400669d9c81a32066e81e01b6f3419b806bccfe81e41b6306dd99a05b03c41cb1071881c60068e616990a810e9068a41ab607e6630e875380418f0181c7007b0019a3066919bc1d4e841cff3f73a0525065b41b660763ad06cf01b6066507f7422e424b844001a2e071fdc6219042ed3881c3b0019a1068b019b46b007206da47066c91c0df41cc1b706621660eb06ac41a264620f8079 0x419f2071d0789cd12cd89819ac065a3f59042410a047733c1286291295f20019fb067981be3067c01c7246e074e419f6301b1be81d3d1e04daf06b481380f2065894072d11b01a64072b16dc6810c051a512a09cc92c419b01221a83f233b33c01b946fcb1a412900d6435041ce806a6ba5b45b33bd7a22b80e4fec6439056fcce078878d7c000686f61bc3d05b3064f81ca8071b9ae14c03092b4e85c9038c0170333069cddec3f44d806b606652e06cade801a7e7f84ab1353b97223eb2285bc0019f4066fc1bbc067a41c6b46714195bcc1d361b931ad41b3c06ce1deddddde45f99d41c7b5e52b5064b4cc41c3f7fd06be1df41cad1f60854318047d90a036240eb75480419a906bc8fa109806bc2bf77c5ac06f80ded8bc19a60019f06bb6b70614361b521ac41d477b30b96408042e590e010a4a7b964a041c7406db41b3506cc59d02ecfa52f1180cb59b81928064981c38072c81ca617f5be74b963a077258c241629235066811e4dd5dd806b5067a81a75067f41cf655ac5b43016a6e9074b06bc035951016aa13306cd419f800654230569093e466f5b006bd01ab8069a58881879076431804037104c100d4315041c72972d41b043072bc1cab0728c192f973d62b0418b25ea001973456e0fdd7b52062bc325d4a01071d819700019e0069adaac19f3073b0b073a802ea58416a6) (cond (Nat.blt j 24) 0x120299cd07e81b494316bc06ed4019500c10a75408041b2306de41b3f5b4067f01bf5073f81cf8073d81cf2065f8025cc9c106484025d4c016260689b6a5d524107194df98daa5758ac1066f81ce6001a2e06ae4242a6b506ce818bf072ec7cc1afe6686f51e906b068f57d8006ae01a2d781b3d07e72c067e01bf54fc068882073e01cf21a81a6636001a2c06adc1a3f067dc1bf4068851fdd07d72b075b87c4606ce01bac06bf01aad76d76b062f419bd124fc43219041e4029cc80162006184183d7ff0eba328056b84f01822532640b041ce143d066dc18674be3b24a40f40c006ac81a27068e819f206fbc19fc47a601b37078726075a5ba07b05c440c1a3806be41aacfeb9649045a419b70750fe072fd7f10ec3f019b5060ec18650f23b0001a25068e01d83b594e01225067bc1bec067e41c7b477075893cc19ff6e51e916e0f43b0283f11c418b31418a50fa06b90021cc981141b6b072d01cbc0c24b962c360066c8196e06bc418381bf47e1305f9001cdc8479da53c63a6e306da818b153b72f43147e23522a42e1bd0e21be5a7432001a340688419ec4f00f1474074fe16590e810085326041cb80706fe1e45d4e58ddb8019fa3ab062801b6706f9d1b01abf062b83dd01a91a806d090b91ed0ac1b840a342f33f5a45f70bf0619003c6a1afc1b66067e43ae14e01067a01be5 0x126243a1713354e27b706f892bc30ba7548050901e27068b94c9addec13bd8c53c80763060f41cff25d6a592810ad6a82e101d85bc41c65073d48f8c081aa70decc1d2f4ab068944001d324f8066f08c01d26001aff069d1cfc88d0fc1aa306a942e5ba46dd09d3901d635720b8069c53993a40581aa673e06b98ff8021d49010748c8b40325914106a885a9d6a58e8112cc96d43b077250c24106fd1d6a50e81ba9ed4b040736074a01a7e39ac13b81c3a6e600dca91041ce9435072f402a5c881a9c972a041933064d45a41cf3072a41cfd00ed965041b25069da0a590681067d41abb13d00a982004fc0295da81a2c628759641a051e43b69ca010075315052f90c41ae33f2002076b00081dad002072b80068f41ae9069c41a3e5bf7256ff0689c88c6a02bdcf5243a6e56ab06da81b2e06afd9e17841e310f506c1063d81870409067b978579026255bd5e3069b01928064a84c41ce8073c8bf419ec62007d2e04b90ac469001a3b069bc1ae7068f088504386e306cb08067b4f06da018ed073a41abd0766760786fd1a60776a90ad73b075f96f41a2506ff860ab07b471068c6a5f50ec1067a028c1c7e070ea165cca81073cc19e93aa064b4ea41ce5a95d43b060a54c681001a36068dca1fc2d0cdaf81b270c19e833c0a85b8068801bf997d653a04cf18b0d881a29001a3406b801a35))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x400b900985410400b9233002e0029d5041001b273f4001af300ba83204006bd802e60c8101ee803258dc101ee003258cc1001e26009763704006cd099800aa00a743504006cc468c07ae00ca6270407ac00ca6230400a10098423040077e1898006e8001d94401001b7e0076410040075dc01508541001d75277001d740054211040075c97ec0075c4010c8401001b3d77d072849847d59001b3c77c07207307281cb01a01d7c260471706b923819e484a962a047cc18750758519c0215084100754240401d485c10dd2a586814ad0758419790c006aaddd90f91d81b694f57204fb075e96a54a81aa84fd520001b3506aa9dd41b10f90f41dea239066f41d3b1a7061bd3dc1dff72a961a04197000dca71041a715bc09b991ad9e48e99c50bccd4077247266e0064311041aed087431804cc918c006cbc198606d901aed069ac706ec01b746276207f5064f4193f060ad0ed3d1bddbe40369d0c1259b00371d1c10a94328059c81afa67463106de41a24068d81978074d8076b06cac18c1881c6f2c5f5bed7073fc1d6b460073cc1d391eea7b5ac106cfc1ae80699bfaea5a4106ea81af306db98856dd7e819377ad060941d2f4b3081b76070899c99941a3366e590a5c6ae42e47146e01da1f071b10f57e41824c75d63b05085bbdbc69f590e8166e66466c001a7a75d958bc1d33071a41cf9 (cond (Nat.blt j 27) 0x16670018e5dca651904006394fa400638b729906410018e22f40018bfdca6319040062fc18320018bec9653190401b3ca74319040062e32990c6410018b8c964319040071d81cf7001c75fec6219040071cc99c0071c818b0dca6219040071c01cf3001c6f062bcdcc0071b81be7db96219040071b01cf1001c6bca96219040062a725948641005f41cfe0018a4074940062941d260018a2ca632190400628b7259424100187edca6309040061f87a40061ef7298424100187b634001878ca6510904016fda74109040061d3298c4241001874c96310904006e9d68c006ead1e001680feba7804006e8d7d801650eba758040163128001b7f66e005843ae9ce01001b7c6ba004f9de8006de95dc013c0eba72804006dddcb00139521001b756fc004dc2e9cca01001ba526a001ba41ab001ba322c004c82e9c8201001ba01bf001bb7076320804006df5ebc006ed1eac006db0036ea441001cfa00cba91040078d403b6e081001b6200eba8204012300fba7404012100eba740400749d8fc00fe73f003f402ea5c01001d2200dc8750400748003721c4101ff403b2994101fec0372994101fe4037298c101fdd8f407f82f701fdd3b007f64f601fd5aa4006ca52f000eb00ba7560407ef00ca6530407ef00c96550407ed1fd0038c0329d0410038402a5d1c101fa0032591c101f982ac07e5164 0x41fbbfeca21905cfc1eb87e9a75c64b045a4007ae06f8c074f06843d81f68346f01f3c0a1d47cdbf0e0075320044e4325cca0100975310401d50d01276063d801950c410769002a584c1064a5bdc02590d41075f80259500107a8c2ea55201da9531904007cf5bcd0a819ed4ef005c41f64078941a64001f3b0dbc50a019eb4ed001f3a0788cfbc5bdac426f0427067a93b00074b5de418eb6ee009eda80027a7ac009e418a4009e418af00197eca6ed5b040065fb25b716c100197aca6ed4b040065eb25bb52c1009be9fb59281001976c96dc4b040065d325b692c1009a5e8c0065c50e802667f10099818b40098cda80264a7c654a040262061cc0065ab25b54ec1008fe9d354ec1008f5984023ca74c53b0400658699314ec1008e18e4023774a953a04023574a653a040231849753a04023285ba72a04022e1be008ba9d3586c10019356ef001934c96d41b040064c29930c6c100192e06f800226743a61b0402241b7008841be000889d06982c1001927feca6590400649d0b0006499cc400648ffb29924100192327d001920dca654904006480f980063f7fb298e410018fd5fa0018fc62c0018f9dca6539040063e4fd80063db72990e410018f63240018f5c965439040063c72994ca410018f1c965329040063b72990ca410018edc964329040063a7fb2986410018e967d0018e8)) (cond (Nat.blt j 29) 0x50906f4007bf07944e82077b437a3225007941efb1e41390639dbc08841f7f769061d018b41b81b9481d3d073cdea11b01ab306ab418fd4be063ddacdcdc1860007984e01deb2bc7a11aa2a1fd97549056c3aebf66c107885de419b60137e50600a2d81ff307bdc1a3f4604677e107ca43073f5ef469cd0e0606fc0259050107ad41e4046507c9c1a3d07bfc7ac2e5d4a0106db01ef41bd1321fa1f807de01f247715e26e9a974319041ba3062c8407b9803b69941076fc1dfb973a61b041af342a0088f6a5cc641da943190549cc428142667006cd61650ca813f3001eeb1b41291dee41b6307f9c18641a9090ec1efd068cc6d41cf127f0738c9b1db0196f10006e81cea58681422006981a3007bc90c46c41ee807db01d2a27b077c41aea421061f8fb69cf586c1077a01ea0069be5f590e81061001ee51eb646b81fe10728c1df60075313047b81deb62c181a2c42d43407bb8182607bd8523753a961a0614e586c10a0c41ef207bb82833171073a09d41cba7aa0778c1deb069a81d14e1d06810638c59829c1820079e818e1061dc1824060e81b39001ee01e61e407d903d01fe0761065f81de173407ffdeb4f07acc1dad001fbb07afc7953077c07a589c0294c4c100a3211041c7b0f8186983ec79018a97add97531906a5d4c6417686b0076a83c019610659d0b1d941dea73b73c228 (cond (Nat.blt j 30) 0x52981f3d26326407f8427bb2fa36f52a07ecc1f6d06bd41bf107ba1ca018bb0a08ddbc0075f02fd7e81ea707bec1c243aa07ff801fb76107facb5018bb0043105041f3a13e0a0d86a098090758087a0065f1f9c3841d7c175461071f81baa07ff0708bd8188ea04007a48b5d6a58a816f3005c819a2067d469403aea5412f57c19aa073d9edc282085b962a04007cd08ec1d745304660b73b507bac0074e41a7306a84187d7f3075d41db95202f02e62fc1ec001fe20065436047c4a07cc44d4282d23707e9447770075324041a70069f01ffcc65dc4b0418eb520436736071fc1b7b5fe07fc41feb0649c1c2b001a2c07c9c1f741ee0a0a88d5eec9941d6e0b70b5169128dc9410905be50d20ca506c1201b74066e0196b33b26a5b10ec107fb41f29060e81923a75c43b047981cea07fd00214c90106dddea819e7066bc1e325e000282407ca08b8283d1f116607c071064085310805fd41b7906dfd1063cdbf002150d012c1eff06890907cc0815ecc2bc2b4584481bc90b41ce8975a43b041b6d1e3066c50fb72a5924107c881833a73c41b05e90dbc19e1065b80068801efb2284731654e56e57bf066b819ac073e83770063f86fc2ea50e016b97f5061981eea063a407b82a707ba418e8001eff22507e8c6fd1c05881ab76e20648419ab062e0581edc1efd001ab806db00371914146e 0x10a3a4ae44ac196013007dc8ecc1d6c060b01b2e064f5cf5fd88c019f8735001b0282307dcc9e41ff73d64e41b635106cadde81975064bdde41ab3066d4408e2dcd88bc19ff0bb0619c1f71001f722785538c306c901fb82c1ff606b381b2a065d1de0282231de4192e06ac819b40a4a428340a1b8f1f4065b8292b0659500a0f0283806a72b73d06e901bfe07df0037250c107006b9d2e98bc8065a01f2a001ff4069301f702764d3841b28065c9dd8282029ddc192c06ac019b27b60a49c28320a1b0d1f2065b170064303047b819623418ef0a291ee0cd08ac7fc70a0e4283506773a06e85eac1be106fec1bf77bd00dc94505cec1880372904122a009741305caa5068106afc1c63062c03d9c8c187a4b44bb7ecc9ed64a041f7c77b001f690623061eb101932001fec061101f6826e2d2e41b20065a9db81ff8006431305db8192306a9c19a97ad0a18c41e90658c6a81c650a0b4272a064c019a622306be4cb0007d989b094b706bf81ff2075b8286207fa9f9743109041967431610b047981960064df590c42410638c1aab06294507dcdf81cb1bc018300ed8528041f6007cd47881ab6432a61b0617690e81001af706bc5dec7e9dc44bc18bd07ba805c18be07cf89901fe2234101aa606b062802070f02824073f85e54adef0dc01af607ed01f6e77007ba418bc001aa5061fc1f67))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x53a81d781f023916e974a63b0436a5d601060b41876076a0980187836316207ae4074cb029760fa07ebc9c06d82a0283f1b32b52b338296c2ea0a480cbcb7f5067c41a2836f0fb0a5a02871203465d698ec107e841e24001a39375076942075d419a537644df01e3313b00dd01da47ae2b27b36ba06f82a5718ec122d0fb7548041d3c27c0fcba9fd6b059e5ecc4ec1b73068b418a300ab83f4ab089c6a41e2200a9633058881fa0077f42e59520107de48068c819e54818f607e9018b51362321019f7001fa54c9986b0b8028f63254fc32207e0a0d46a4aacaa4282906b941af1063bd4a819615e8576078ac1b7f7ac073d42d019a70a19c1f78da97439041a302018f4065f31974c6c1077f4f067d01f7c22f062c8040bfc29692632c1e340698032e706ec939c196e008732404f80293c06cec187b0608c1bb97b6001dec7e607e80a98a90e261241e320af07dcf6a5d4e41068ac1a3d0a3d06981e0b89e98907594a23b33f3370608428617751c1ef847b46610333c065df1934c6c1077e019ef07ddc8a818ad0019bc366330236001a2823729d4e41065cc3b29ca01363003841b3307ddcee050659400a3b41f78188e45fc1c49f89f018b906495cec1b3006890292f3600a0e852bb77fdc93109041d3d852931b048c8cb82f9cdc1d6e07dd0d9772a58e4133e065b402f106cb01976 (cond (Nat.blt j 33) 0x106aa4187c0c017f17c67a67900196817707b801da567e2a73a0001e7a06d90aa16ec006a94707f9cbb8c95ea01e3507ba030739c28b7076a519ca969f594e81001aa3068c0acc8b01cab0a29ce890cc1e25069ac0338a75d41b069d7586c107ae41a2d07dec5c01ee3068e9e8c1a24001fe12e70ba06f33e2a21e84029ab33b0a2b428ab0a29c70a5f81ea2073c45295b08e01f3a7a406de41b7b069b419e311ed0d7e806fec5e0283d07efff72a5a41081861069f81a6207ba41a26001a717ee6af06894006c33b07ef8b909fc794d0a2a8756907cdc1b7606780297b2357a1069a828a8338101b780a6a01e7f087510804406994183e08292e26c13600b0a2a02979141fbc06a27d1e356723377f069a0b881f350a298cd80215090133b0668c19c1fa400b841e32068a06ea5d74c6c10a2e41a3f060e801c287e072d81fb82be2bf521081e30068999d81d3c6a007288287a0149c1fe906bfc1fe152018287d072d41ce70652783340b00a0ec20a2dc1838069d47f81e69101c7d06cfdd902879066e41fb5066bc71f300aecfc01a661fe06db81ca0066e02878067f019ae6a6005c41bab36200183152407f98188cc4297b272061e8990cd4036a5c0106bec1fbd4fc07ecc9d06e820a1e41cb13700ac0a68c28371fa079941c7906cec287512e066a81f6c001802ac1fb20a0d8aa040bf 0x1066ec1be60a2e0a1c282c06f063981925067dc40a4982924062fdcea54a81073ef72548641064e81bf6060ec1dbe7e7069b81be8001ac282b066a81872061e42a550e017e7c95d64b041ca5005c29cf18ac1066a028ff06698026d066e81cf00a3a19981efd0639019760c18f9102824009b019b9073bc28e706d941b2d065bc1efc0638c197500dc5130418f7a72c51b0428210028223ea077e933280819af141bba3028ac002821327268066d41ceb0a38c1841f22069b29cb506c12b90990778928028702be6c1e6e001fff0a3d428ef073b41cff064b4ef07e43f0192e00f07ff8c9099419b2073a029b9063e05cc9b029337bf06980197f065c5606fa028f60a3d018afa73d62b041ceb2f700dca7704ac0192a0eb830804283b07f90192a00c98320418eb1f1622065d60e594281f654209046941fa7001ff72fd23e066ac1ce10a2e4efc1def2fe06cdc1aff065841fa60799418b50a2a428672c18ffa96c54b04ae4abc63829e20a3a818a717000732000724f58ac10a0f01e2e739650a040325cc01001ff12f7238066941cbb0a2cc1ef2296f428e1073c40401ff02f72be06ab81a72069d08dc0369d4c100dc75704814306c901e3c062b028a00a0fb153546c106eb419ef0c1eee1890a2f41ced00c069c01aaa2330c1fec2f3065b41a65067b8207bb452028bc073b00069bc1a6d)) (cond (Nat.blt j 35) 0x10709c1d21658c8023f065a029f2374069e99801fe707f8c1c280609c2938068dd8fc1bae070f83070a81ab0078801ff3070e0196506383a952a040760281afe065e800ab0a1acae5c3224330798c1f0192323c065956061841e790eca8380429ee0feca880772a58241064ec2a5a0ec0a6f5b47d36e067d47b4193c1f3070801c2200eca76043b83b29ce010a7f5ffc196300a97320429270a4bc19b50fb068b89ecf10293d0a4edce994a8163506e901c34776064ed8641c2e077d81aa6070801aab73883b752a041872065c400a188da019ef06fe82a270087434046d8010c81c10ed6438041fc28e3068ec19b8062b418a613f0ea94380419f47fb072e8fc41a3e073a1633213200975410428b97ef068f81de7fec61090445e50ec65380401950c01671062b0022a0a0e4cfc28bd0668ea7b59681061ec00770a2ec2935068e4187e067c47d1780192e0028363fe078b8807633c1ab27d1029342f66f907ba019e306fb81a3806d42500eda7404ff828ad41d3594e8163d7696672b61eb061ec28321f1064ac00a0ccce49e819e7073f428f53fb078ac1cca8442ea1524223fc0d6b81f34069f97fd1fc4c29cb106c10a0c000710a0c49fdd4e58ac12e73f8078a0184cd89dc19e4073e829eb064a8f3ff00ca97304fe0a065e41bff0a58819aa0a6cc19300a69214e58ac1463073e828f8 (cond (Nat.blt j 36) 0x108db9dadaec1cb8068f95e59fc28216791f006fa01c78068a41a270039c28a73ad0a4adef018e8069841d2b34044286f0710c18f4ca832190428eb33843800f0a28839028a43ab06f46f063ad06ab6ae23c07388bc81d4ced1b01e7c0b50a1b4be8197e0761283aa3614b3067b450a59819fd068e84070f01a671ec06a9999d0c9942c173807b2fe729541a04806f881c720688c1a210038428a13a806c46c063a0d6a86ab072fcc0a1a8cf819ea067e81a374b00a58ea3254e812ee071337468079e02c4183d0a1f88e01c8490e981ff910ae09f49dc1ebc0a4e8292e0a1e41fff066bc2accb10f559ee5bb56c1c64d51b04283b00287d3a307fd82f419ed14466a062f8306ef40319510106af939806646b20a3ac1c75063b41a7d0019ea0ba0a1e8e819993e89d01ebc62b073f828731019a906bb8c980067a42e4287937f0a3f5d062e7f7255241062e59959913e01eba629073f02871c65d41b0419a606bacc8c0061061b01a03e8287637d4610b62e40a7ac1a419ccb50f81e6e0a74ab37c07a90192e065a4f17334e4333090a5b01833062f41cec0ed95380419ee67c67f072cc3d41a2b0a4dc19e51cea998bfb19064107f8c18b50818b4002cd9c42873379081c6d06bb15981bb3002c818b30a1c8de028f6701a733ef127067cb72a506410ea94280585f9598e5a9c28e0063880 0x10fe6e8141ae027b07483faea56410a4e4ec400a2f0ae4296a23b0a0ec1c7c06ee83f0ca8d9c19ea3fb066b829b20c1abe279278ba9ed5b049b81fa400adc292a2f276f67e064e099800f90a2e4c9c2a8dc02a2e0ac4a13bf07ac43a93b8290190d0a6bc22f12b007bd429730a2c819e83650679c1da7281e376c28760022028a132e066c840679832b207be819e70a2c400a8ec28fd36a46a00287f32c0a2d0ef1aa01ae20a0bc1c701fe061bc29a06a706fd81ca606be01e680a0e41ca06be0ab0679428af36906fc01a800a1f8cac28b33bb3f63f40768da9cbfc23610679028ae07bdc1ae10a0b81c6f1fd061b8297f6a606fd41bef06bdc1a41e670aa071fc03ba076881e3432214fd41b2806b80282d071b87f0186d0a5f9a941bf4072901af6079982839071fae7b596810a883b952a0400a1e8c9c19ab0a2bcbfcedcccc9e8b981fa20a3dc28aa06780cf419bf075fc1da383b962a040371894100dc521041b2206ae82827071a07d818670a5e01ff141a819fc1bee071f81af006c9400ed0a2b4bec1f8d911d41ea50be6028763230669c28ab07f078131209d4b881f7e0a2981ae6066f0ce419bb0cca0b94aaaa5b716c10a5981e680a4e9ad828690a0ac1cea264381c6c0b7069893c01aae2800a2ac9d0cb43ac025945010919d4a81afe63b003a4014c84c10a2a0eb87f4b8c1aa7)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x1069e81afb069e00241ba40a3b428ef0a3e0ff89b4ff0297c2f307cc09d429a60a3afb550824106c9001c28ed36106e88293a0a3d8d90ff0fb029ee0a7b029e6973a62b041e27077d40325cc8172d0a4f01ab30829b60aaac1de8078d81cac079d81b680a1b41b2000406dfc28f33f93f7061c030a3981fe0004c828f23600c29200e506df828e93e8070e84066ec1eaa07ba01ee20a788dc81df2972a61b0401300a3c0fd8f992e0477a070e02e5d4e0163f0aab81e6b07a9c2921066e4d9c28680729c1e693a50fb85380548dee81ba206eb01ee60a18c197f004b428ed33b0be3a4546d829b930b0a9651805ad01965070e80194c4413292a70829e156b3264a6073841a6c06bb41a6a012201c380658dac828ea3382af12a0bb3a17750829ba56a069a4c941a6b4a50028e93374419bb428078b429ab1290ba3a04b13f0077a42067dc1ba70fa12507fa829f0289d01fb80778d1c800a3a0cd90066e8dec66b0078b029aa2ad06f984a02e4dfc2a3d0bb3ef0a7f429e807bd07c53f419e200fd96507f594ca410819f507bc0becb802926443b4007bcf29f596c107b076f8196746d2f80048c28e33310b437a2c6b029af0053217052a8fa4fc0ae41efcdc953190403b6a5410f11429e02b60658c30a6e029b673a962a0419b1373076067b81eed0028be2bb0a5b08f4283d071f81bbc (cond (Nat.blt j 39) 0x50d829b30a9f81bfd06fe41bf5068e4184ccca081d2f03fb194641fec650905ca994681829650a041e300eb82080401717ab010b8297d07aac2a2d0a6f5280fb90dd0e429ab0a9d828240a2f81f6f00a965304bd425d0ca017281f5072bc7a41dbb0669418680669c29f1751a60b05ee8476b071c80591f0fa829e307cd4292843107d842a620a4810ccaa10d50a829790a69d7501ab406db93076dc507a9c19a30619818f00a7bc1bf1829741a060a5d468116e06ed41ffe0a2e1d52986c1322065c40491e01f3d0a8f828fc4c1f310a4910b5006ac01b6a06147600965300432a54e013e442d42f4240a5cc1ce30a29840a88c1b6406ce5d6990a8136707da8ab41eec0a3fc28770a7d2a5750ac100d47307ce02a390a3dce07cb028ff4282c1aab06d95c073801b6e42a281dae4660a6e9084297e43d0a3142dcc8bfb29524100a9641054a9906814f3078a429e300907cd02a350a3cc03725d414270a8947068cc1bbf0a0981f7307b9f1f594e813e2079884fc29e006ea20a5cc68107d85ce990681004069adbac1f6f0c1bbb0030a3b42a77071801b296ea07db83fb2620106ee403f40a68828fe4243c28f506ea8d2471850065435065e994e810b97328041ebd334062f81a7c6b2070edb9000a5f8b06e98397a654a0442028f01390a3e4ffdb81c895e41c39372332169062f01b72 0x1065881bb80a2881bee0a9dd88428b41a9d750ec1002891fcf981b33079a42b3a064e02a694bb07eb42aae0a5b0282506ea01ed28429e50a7cc286c0a4981fbd07f95d4a986c106f00dca53041bb4068e0dbc5097532804029d4d414dd6990e812740a0b1306f841e01e7e0a8d8007c0a9bd7e54ca986c10a1e41df206ef018ab0670a8d0007a301fa50aa9829644c1ffd06e811dcef81b2b0732ec47946e0a69c29bd0a7ae1525cec106b84282832106ee81a390a9b01af50acf41890d0710a06fb9fc4fd8292f3f30a4acd90ca01bbc181ea20a5a42a320a3f41d0198fc75d61b042d0c4201181df6006da75439041fe800da975042964010881cb60acbc1a3a01d5298ec11825d50a01066c8006f07de82a7b0a4e41a11a01f7446c3b306c801e360ac9c3b610a011c1ff106dd01ab536d2e046d4620a6c429bf47e4a90a7e429bb0732f906af5eec1d3b4a607afc1e770a4f82a270a0e028f20696d814cb21369ce81753a61b05cc6982c1066b4000b843404196f066d819b8001a01f730a9d029320c1f634ac478603c5db130a7dc29f30a6d428e4074942afe0abf02a276f70abe8414709ed419b00a4e0f0019c1f720a9cc293100dc973041f610abe82a256f50abe03b650a0100dc94705d4380a69c19ff00d5415041b7307ad0a0a8d8293324006207d84293443d07db42a6e)) (cond (Nat.blt j 41) 0x4006cec1bfc14000fdc6305fec03f195417ef0a99dff8186c36f0a300cac1b35060c428bf718c24136c002dc2b3d4ab0a79139c1fe24b607ed82ae30a6a429a14b20701c1c722e3071b81c6a0a69c2d819029253e67ae525073d01aae076903063981bf8caed65a041f25075e41a3507d841cf906fd41974002d5394ea82ac1c604b04a90a78829f876c0a49d7f01bbe72006fd02aa8065bc1a344ee06fb41e26073e02ab69cc86417c0369d541078a81b66da5320905441662e5e906de81d690129429be60346546a0828af0a1cc1f6e07ca82a780aaa96981f70002c11a51912b4fd01b6107eec2abc0a5e92bc29bd0a7cc2a2133806fc41a70073cc1eff0aa8c187a064c01a2f07d942a6907dfc1aef07c0ab42d0a59863734f737b070c419a20a4d019800af07ee82abb0a5e41a0283206ed562d3a12b01af6073b0fcf25f58ac10a9ac1b3f0a73203f64ad4a20a6ec29f10a7fd2f82afc0e82539070a5f828780a4c81fe907fc6152986c10a338506cdc1bee069b41bf1075901efc061dc2a660790a837c11d4e98ac13c1aeb062859743a04197d3760019ed0789c19e8067dc00a7b029fa0a0e028a70a1acd4fc06ec819ec38000a9750051ec29f85018fd1e10a2941d01bef0a9806941e7a002981fb10aac829707c282906eb0d097543804fa51e429e827d5e11029754a9d758ac1 (cond (Nat.blt j 42) 0x106ad19b82ae6a96c41b0451c06c2af50a7841ce20a7953942b7707e305a97c64b04296606fe82b2c4340a3b81eb106fd41c380aab42a3da96d41b047b4283a073f81ac20ab902ae2368002b740a79029fb0a8c41a3907eb52a178c60aad400a6cc29e30a7e82a300a9c01f3e07cf02ae04a70aad034aa06eb45081af94760729888c2a3a0690a0e01cfc01b89ef02a390686b20749c00eb0a7842a3c0a1e81ca447406bddb9c1fe86e40a4f429b598c642a0400a0c9491d8429af5637a906ea42072891c81af567b6636af07e9999434a2067666068b000a0c548c28e60a5d81c320a0cc1fa507e9c28f806cbd2841b7b066a8c653a057b81a2a002aea0a6d81cb73380730a7e53d029ac0a6e829e10a7a52e829bc0a7cc2a294f606dc01ab0075ec2b760a9a41f3707cd42ab94a00aab51f81ba6201af246f071fc1c63060d81cf5060cc306690447a47f00ca953041f7a07ea019620a3ac192906db8dd0ea080ae0a5ec1a6e06f88006007506d80183c0ad0a5d8dcc00a9981c60071f01b6d0a8981f3447d06e8c29f007cc91ec2aaa0aad93f019a10709d1dd1f01f7807e9828e906db0dc86064a42b01a6c06f8018fb0a5e42e550e0100dc613041937952c61b04193d002fc1fbc0a6a44073f0dac3065f51cd1e01f7407e88192e373a85c63b0429c1a6706eec1bb6064bc192e064c029ed 0x403c50afc0025d0d011de954b828680a7f58876a5cca410a3d02b213aa7300a7faa5f10ec1014ad3f82a370ad9939c50aab440a2e4cd829fada9643904a8c1c28077981dbe0a5fdddddd02af073e333628381d50ca01071f829a4075942ab37aa0049c1bb1071a180a7c42b310138c2b213785271d3e82a770ad881e23141bb0061076eceb830aee829f60ab94cc828790a4b09f5ca98c681063c41ef80aaf8012415f1029f64ff0a0bc2b303ac078bd3e02a315340b10a5c95c81aee0aed01f730ab842072fc1cbb0e306a8c48c19330759c186c074cc19e207fa42d404f70a8c01aed07dc82aea0b0788942bb3101e205330a4a4187307f981d32061c12f018019e1003078b53d82a730acf828b1601cbbdca9739052a829f30abf93f0ff01cac061a58e09e02973063b41f340aae804f406a0ac9029f0073c5b082be44bd1235800690ac8c29ef073c029f34f30ae942b1a4d00a5d6a5f152c10a9842b3a2c60abdc2af107ddc4b72a5d4a41a97dc5b0480ab977150ca417e90a9a1fab2a5952410060fc0630abf429e9073a829ed4ed0adfc299434adc64329076a5d0641070842a240accdee01fb60a9901c227e162673206a801fac126ca9754906a5f196c17a97bb003d1e0a7a13a02b7a0abe029e40a107394f20576c0a7a82a370acc04072b51f41b2043bfdc974905a9429bd4b8))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x42a210a3b02b2e07c4a8001c01b8653f0759c2b290a4bd5fc2ba60a9c82bb8075bcc8c036a5941ca96439042a76079c58e81d3d074fc1e6f5294e0a64dc3b0519c1bab7eefdc310904057a0ae842a6d0631820a5841ee207ce82b727a114006a17c141d69072c82a72062793c15e42ba00a9b01d3d07584181876a973c42b0403fae101a96dc4b041ba50a78c006179a4ec074f42aff078d55ec2a7d075cc1cf15294003ae99010eba6580402a594812c29393d0442b6e07fb91f1bfc3ad94e010a4c82b3d4e51429be483a190a014c29750a3914e02b22c9541090771504241079981d78015cc2a3a0a2801ce7074d42af7078b42a7500dc545041d760799029ed0abe828e0b65dc4b043a194a01e8fdb6a040482b603f250c864107abc1eff76e0779403cb074b81de6082b3e35db41eae01138a077955ac1d63073853e53c01d2d0abbc1e25074ac292cca73219069cf10ac11a50fe8738042b3e0a6bd2cc03faa101e8fdc6a0419b1eafdc6a05bd51ac3a194e010ea65380428b1075a42aad066001d240ba6438041ef7073ec3a1cca010a8cd3b9ce990a81074a52c41ab7001d200ab891a11981e2e078a81d28073e02a3100713a00c9745040184e0032a5c0100452b003072f80082ab9002530074902b370a88c04d4cc90afd0630597a643a05fc7f590ca410ac9403f699411029fd (cond (Nat.blt j 45) 0x1481d2c4c2871007ac2e02cb8394fc1eba103077981d64074ac18a6d643209041ce9002dc7a42d82d5c314f41eb80b1f42ba80adc03ae992010a8f82cb30b2d4e074901b62061de5cb186c10678c2ab100dca95044981bf256f141aea067c41aeb0a9f01ce5062981978ca965190420add11c49a00067cc1c60063c81c62001e2c33b071841c3f0078950ae061c42aac072dea5b14ec1074bc346d339432a594e410639c2b6d002ac39828a4078a01cfe00f0ac0aa00643270450ba6328041bfa4be5600a5ac70adec300ba96504cf1c0aac41cb077f06f9c1d295640050ba642804296e067076d002a590814bc074c45075fc60fe87280400a224296b0640064325042c690a0a81e724b9581db0074baebf72681075edfe8fba6a056f1100dc6550428fb0a8b82ac2b3d060d001108c00d6c40096d005b1075cc2ab30acd41e6b495ac2963341da907a841d275230a5854d95c1c0c1b019fc31d8428f70a74b30ace7255082410a8a41ea2076d00075075c500b1c01c0b07cfc2b330a4e55a41e7f4ee7fb5325af0769c1d255625210c293d07fdc2b6b0a8a72c31b041ea4380075bc2b310a4dce567241e7d4ec7f90a4fd3fd85ad0a9d028ba076941d210748c1e670aec81d7d0ed9828066310ca81060f42aad483ae98a01483ad90a0147048900dc53506d9370ec1076ad9079e43fa1d601 0x10f707c07e701841ba5181d670ac842a63062e81965cb146c10b3882af406516a7403714441070d56c8d67500da623049dd5b01de306ffc1c33216142101d67001e829a8079911e018eb001e48981a22061d01af80608c00b385db01ca3381ca1003c81dc8901d03c1206df80325d54167e0aff02bf6061c418e7067fc1e600b2f41d620afb01dc2aa547226eca95219049b800ef0ed074221077f15c01d370aec12b42e995201678063b830afd42bf3973c52b0418f326d26f27e0a8fc00711fe0e70aea52a81b42a7a07aec2b6b064d4e07ce52cc1cb1073f41b6d066c15f800eb06e1fd0e9070074cc1df8101c3b065082bac4a9071901bb8076e01bf4070a050afc0193418d0b2fc19af07ce19072c0a80006d1fc0ea06f06c06dd830729819f8070e8193197592c1078e01d3a071e41d700aac41db606fc81c260c2bee101c77003a03981b57801df5101b740a6a41db506fc41c2583ba62a042bec062e420615394b006bac907389d80187b074e01e36003983907e03941ac1a019b85be077cf2a58c64106dc55ac2a6d07b9819f3073db25d0c64106bec193b072bb718c824184b963a04400654370402995141063e01e39465074c42aaa0759c00610640adf11f41b33060064c018f80adf800610be1f00630a1cc282d0aebc5074b0a972c31b040371854100dc311040747b0286f066)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x1076ed7dc183a062c17bc1c255f87280a6a8c632a042c380a6e02a2f074d81b65701b330714b5005432705e9c012c23f12d0768158c18ee0a7b818643e0002c44ac8f84b02bfd0b3d82ab407bcc60a5dc30b0dc2c330b0c428b50ae9c2075fc18ed0a7b4efc01260b00ad0ad882b27076d81ab55e55ed5ee5ea06bcc1aab0b2f92882c24064b09064ac2c41e740ccb82a7f004a84948f04a42bc2b040a6cc29750aac81ef1242b610ac981db55e45f25ed5e906aa9c883d92841d31202c03ae55201081e784e7079c81cb9072dc1d3a06d813d41b3f0a9941b7d004a02a84948e82b5abc1db35f07200729d7882be10728419722f72bd073b400ac0aabc1eee1c6076c825e3004942ac2a048c8e02aae07bb46142b3d5ad076c5795bc040ac5ee6be0aefc2c35fec9749042c3d06a941a2c0abbc1dac066d81bad00d9651042a2c065b819e8074d400af801d7406fc81e72008d04841d75063bc18f4074cc02335a8182c261425bb070f81d73077b829e2003fc8c82c250b09d69c357d075cc9c42aa45e3ebafd6b040076a41a7e5e0068941bff57c003e88bd9ac306ff818be57d076a01a245b7069f400f90a022e0fb0c1d01d568d6881f210670b3881da7075b82bed063a429bd0aa8018bd074b41de9265063b90d02c21070e60ee5ca81003e01e270ad082beb0b38028a107bed68000f922b 0x10058c3a89dc5941a82a28442c36482b6d079c81db306fc4f5e6064982c42a42b610b20aa0728c2ad8801de5075b050abb468018e5062e4025908010b1c5ca50c68106de41af4070a94c53b04290289eec1b81db3005844f09cc4fc3981982a24342c32381daf064882b3d076a41bed079b82bb607ca01a6f7dba0a5b1075c8cc050aee82aef98c543a042066a41a24073b81d250ae4fe2f5004f44fc9c439030aee01902a222c2d290b0c0c076b419200acec2b7e06ba41b270b0e02b670ac071f57e890769c2c66141cc1d2200dc523056d02ab0078acbbc1c7b065901b4193e4fc004ec4e04f49bc3881882a2024a06fa41a6b6c1f24196b41d6e06dc82d270b0b81dab063f82b390adf01ae706c942c360afd82b650aa071ed7e07076940314c9410c2c63973c62b041cfe2bc5b12bd078a02aad071e0bb01a819614f9064ec0065cc2ba3079c7150c8641073a4013613826a1370ba1330bd7429fb10506f901a6659a881eff076982c2900ba966041ec28c1f01f42b3f063e02901c755f2076dc1d3e0accdb8db91bcc1a2906db819ae07506db41e41bab077ca7531904196e4b9002e82cfb0a2c81efc0aaf400b96429f75b00b094900a6420043a990a01182b2e076f42c705ec6315f95fa066ac1ab2060f018b272a431a041fa00818687e80a7d9fa41e2e1200ad004c02d440acb02c6e) (cond (Nat.blt j 49) 0x57bc1f700a9c44885806e42c7c0abe42c2036d0a8902a20167121005ece504945078ad8fd98d9a18e818b616c07fdd2985a10bc1e790b1c41ff937e1ae11ce0367772a641a04182c07dc01aff067079f02bfe0ada42a2006af01976522060b801794963c48c2070ac3078a59845a85998e018620aac01afe079ec017d44b178393122515081e28660169062cc1ff442c0b1b81d6263c4a3071c9995dd42b790a7a029ee0a9f41cfc769065e41b3e52006fb41bec33207bb14ec1d2d073dc040a2ae17c0d9918fddd0d9c193ddc97329042c6c0b2890a818b107fc802ac175485e85dc29a95f71850799c1e3f42d0709d7902076c0296b0b1fc1c7b0a0360072dc29b7072e0044e18d2ab17914442c0709978c1e667714730097325041de50b1fdfd018262ee077ec03f651410e74af077841c27071b55a429660b1c00145d8b2a8077c81dab0aae01de300a9d7c819361fa0b1997ac28e87370030f8065c80103e129800c3dc1d2e0020f60abe4016b205c0a89ade5f190e81a7c643a041bfb076d98c5cc01da300563c00463c00363c0026e5005a05a49ec3ac3b855e21a9061d028620ad942c3a081df4076dc1bf50b5072069dc1aec067077c149c3a819b0102c320059c9e858c3a83b445e10a1842c391a80ad901873630627a72c61b04dd12f81aea065077b94943a019aefdc5109042c2f 0x400836bc003401c818710021680740629c009f2c1d2000267c00607107649a2f20744459453db101e637ac066f01ba1563070c325d506410819b70b0f81c60068942bab074f8dc00201d81f2d57c075b81d38001b41c46ed94cf062ccfdc1dfa0a50b0f07d8197d07ce0186c070c801c40e60070c0371044100613e0fe0061b61250050aecc01512e80bf00440b9c1e210033cb98480008e2e5065d00082ca3004151800103075d401092e1061c000c28250032bf1819f60020606818e201b2bd106a4713064812f1830b2c82cb0062ac1c458d2dc1de862400dc423041ce83f50ac919941ce7078b8ca801469d8a80186a01df00051a7070cc0106981df400307ac80082bac0080805849cad121a2078b58f1991994db430b5fc2cad0b2a42ca70a4b42a78062881a0192e0a7cd7ec1ca312106c898881e7f00eb9640418660b0e85bc183d6e0))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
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
