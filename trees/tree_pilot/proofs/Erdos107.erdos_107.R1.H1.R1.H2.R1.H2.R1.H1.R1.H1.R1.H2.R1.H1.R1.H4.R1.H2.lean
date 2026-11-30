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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,false)],[(583,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43b6d0e01003d82a610e0101007654380400f20ca98280400f00ba98280400ee0a98428040201d94ca01003a832a606010040765308040000002f041d9442010049c2e484201004942a4842010048c2e084201004842a084201003fc25c84201003f421c84201003ec1d884201003e42d484201003dc29484201003d425484201003cc21484201003c41d484201003bc2d084201003b429084201003ac25084201003a4210842010039c15084201003942cc842010038c28c842010038420c84201002fc14c84201002f410c84201002f803fb700100500fecb4040102e803b72d010000001fc10b700edcb20400b500edca60400b300edca20400b100edc9604006800ea98004006600ca98404006400ca98204006200ca98004048036e1c4101000cb8710407c032a1d4101500c987504007f00edc6604014032e184100e00b976504060400b87650405800002bc100b87630404d000a876504044e00a87630403c4009876504034000007c100987630401002a614810000000fc100a9842040000009f0402a1d1c100000003c100876450404001d9088100e00754270403001d5088100a00743240402001d0c84100600742170401001d084c10000002fc10074203040300108410100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 0x400adfeda6190400abfed961904026ecba961904022c1f80abcb876190400a7cb975190400a3fed6519040266cba65190400a1cb9651904007dfed931904007dcb97319040079fed6319040079cb96319040075fed9219040075cb97219040071fed6219040071cb962190401bb071cb8621904006bfed521904006bcb9521904006bcb842190401fbdc742190401f907ecb742190401f7da742190401f5ca742190401f3d9742190401f1c9742190401efa9742190405ffb4c8641015feda6090404ffb658241007db2ea58241006d06813cb8760904037fb59424100bfed630904027fb54c241007fed610904017fb544241003fed31090401311e70fedcb804012f1e50edcb9804012d1e30edcb880401e10edca880401260edba880401bd0edc9880401220edb9880401720fea9880401700eda98804016e0fca98804016c0eca98804016a0fba9880401680eba988040084a400f61ac0edcb780401aa0edca780401a80edc978040084a800ef1a50edcb680400ed1a30edcb580401a10edca5804017f0edc9580401360ca98580401340ba98580400e31790edcb480401770edca480401750edc8480400ba0edb84804012a0ca98480401280ba984804016d0edc7480400b20edb7480400b31690edcb380400ae0edb8380400fe0ca98380400fc0ba98380401610edc6380400a6) (cond (Nat.blt j 3) 0x4dc509d94281002e551d8c281002dcdb509d8c281004bd51d84281004b54dd84281004ad0dd84281004a549d842810049cd8d09d8428100494c9d8428100cfd09cc428100da951c8428100da10dc8428100d990d48428100687fb6a5a4100bd05fffb69da4100bcbfb29da4100bc3f729da4100bbbfae9da4100bc05dffb65da4100bbbfb25da4100bb3f725da4100babfaa5da4100ba3f2a5da4100b9bb2a5da4100b9372a5da4100b88cbb2ea5da4100bb059ffb61da4100ba85fffb21da4100ba05f7f721da4100b98acbfae1da4100b90b87faa1da4100b88afff2a1da4100b80af7b2a1da4100af8aef72a1da4100213f00aecae0bef2ea1da4100ae4abb7261da4100213e00ad8aac4cf2e61da41004bffb699641004b7fb65964100bc32ea59641004a7fb5952410049ffb698e4100497fb658e4100ba32ea58e4100a989c84972e1d8e41004872e5d4e41009b84872e1d4e41003effb594e4100afb2e994e41009bb26194e4100aeb2ea5ca410020a70021bb009d89883d72e1d8a41003c72e5d4a41009bf2a1d4a41003affb594a4100abb2ea50a41009f7b25d0a41009ef725d0a41009e43972e5d0a41009df6a5d0a41009d72a5d0a41002264002260009c48b02ff2e1d0a41002e7fb590a41003cb2dd50a41008982e72e1cca41002cffb58ca41002d72e10ca41003cf2d50ca41 (cond (Nat.blt j 4) 0x1ba5c62b0402f5b85c62b0404b4ba4c62b0402f1b84c62b0404a1326b74c62b04047fa74c62b04032bb54c62b0404aaba3c62b0402e7b83c62b04032fb43c62b0402e3b84c52b0402e1b8ca92a0402ffb5ca92a040327b4ca92a040335b3ca92a040323b4ca82a040331b3ca82a0402ffb4ca72a04032db3ca72a0402b1b8c972a0402f9b4c972a040327b3c972a0402f5b4ca52a040323b3ca52a0402a7b8c952a0402efb4c952a0402fdb3c952a0402ebb4c752a04027db9ca42a0402f7b3ca42a0402bbb5c942a040279b8c542a0402e1b4c932a0402bfb4c832a0402bdb4c732a0402bbb4c632a040421974a62b0403ff74a962a0403fd749652a0403bf879632a0403f9749632a04016f543862b04016f543762b0402f8437652a04013b547632a0403ef742d61b0403ed742c61b0402b3b32c61b0403e9742a61b0403e7742961b0401a9543761b0401a7542761b0401a5532761b0401a3432761b0402e23bd427651a0402e0327651a040123547631a040121527631a0400ff3b5427631a0403b3427531a0403be1ffb8c210a0403bc859210a0403ba849210a0403b8549210a0403b6839210a0403b4539210a0403b2439210a0403b0548210a0403ae538210a0403ac438210a0401b9543760b0401b7542760b0401b5432760b0401b3541760b0401b1531760b0401af431760b040276 0x142bed9f65b040429ed7f65b0405edbaedc5a0405eba9edc5a0405e9b8edc5a0402ebba9dc5b0402e9ba9d65b0402e7ba7d65b04056cb87d65b04057ba87d65b0402e1bada75a0402bfbad975a0405b8ba9c65b0403f3b97c65b0405603f3b87c65b04056fa87c65b0403efb8ca95a0405aebaca75a0403ebb8ca75a0405aabac975a0403e7b8c975a04056387a965a0402a9ba9d64b0402a7ba5d64b0405a0ba5c64b0403bbb95c64b0403bbb85c64b0403b9b8ca94a0403f7b5ca94a0403f5b5ca84a0403f3b5c984a040572baca74a0403afb8ca74a0403edb5ca74a04056cbac974a0403a9b8c974a0403e7b5c974a0403a5b8ca54a0403a3b8c954a0403a1b8c754a04037fb8c654a04053fa8edc3a0404e8b87d63b0404f7a87d63b040375b97c63b0404e2375b87c63b0404f1a87c63b040532ba5c63b04036fb85c63b0403a4b75c63b04036bb84c63b0403a0b74c63b0403a7b54c63b0403a5b5ca93a0403adb4ca83a0403abb4c983a0403a9b4ca73a04033db8c973a0403a5b4c973a0403a3b4c953a040337b8c753a04037fb4c753a040333b8c653a04037bb4c653a04032fb8ca43a04032db8c743a04032bb8c543a0404a454a983a0404a587a963a04047b879653a0404b5c74d62b0404b3a74d62b0404b1974d62b0404beba9c62b0404682fbb87c62b040477a87c62b0404b8))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4fd03cd1b50e14fc3eea0a010fba838043eea12010fba85804ef5d00dc96304037259414d1ad2cc037190c100dc62306a17192c1a83c62b048dea1318ac1621457e583202f84ba4a647ca8c743a04bd42150ca0112a325d2812212ebbaed97a051c00c97d65b0725f58ec10a9754804ba952a5ce81a8c542a042e950a01c54d63b043b004200bb527277258864106eba9ed6b043ee9d2012a600edf6ebf26c101ac72bb7268101abeebb7268101ab6ebb71e8101aaee7b71e8101aa6a7b71e8101a9d8cae3b71e8101a95986a3b71e81018bae3b69e81018b2e3b29e81018aae3b65e81018e6a3b65e810189ae3b25e81018912dee32a5e81001e7b2bf5ac1001e7b27f5ac1017f7adff5ac10189325ff5ac1018b97eae1ff5ac1001bf2bf71a81017eb29fb5ac1017e2e9fb5ac1017eb25fb5ac1017e2e5fb5ac1017daa5fb5ac1018817b2e1fb5ac1017f97eea1fb5ac1017b2e9fb1ac1017bae5fb1ac1017e1792e1fb1ac1018dd9caedc6a040635baedc6a040633b9edc6a040631a9edc6a04062f5b9b7edc6a04062d5ec87edc6a0405ea87eb96a04032dba9dc6b0405b632bba7dc6b0405b832eb97dc6b0405b6a97dc6b0405e05acb87dc6b0405be5aa43db87ca6b0405bc5a843bb87c96b0405ba46f87ca96a0405b85a487ba96a040431ed6fe5b04042fed6fd5b04042dedaf65b040 0x10ba4a74721d0992a54c62b057a5c974a05ad6125842813b952f0a053f54a963a04380150c8201690ac04fa17e47f4a10ba43280693260e816b90ba854804021d500100ba854041ed6a60ca586c10ba8328048d6a3b64e81c32d61b064cb586c1182e02e9502013e5854932b04ef02e9082017693260a81780a54c32b06972612816a0842961b0404e54b016b46c0b907f5310a14e91e30a04390a467c3a337b5294ff00dc63304037194c1a84c63b046c01942902a5d0e010600a74270a9732805500a8541041f07842ea14a010ba8538041a6a3b65281202a50ca01069c94d63b04fb15c250b586c1943d61b0697250a81528431a058fc04a013b06f5210710a243e369943d62b059d59c42a50c201853962b0694f18ac1a3c982a04ef03b6616010ba53080559260b586c137f011dc4c92b02812c198cd893985a90801c41cccf0ac95d64b04a3f13694ef0654f70670a8542804021509810854208058d4ee14f8506933c667665066a3c952a043faa0e01952d61b04700588fe01e01a41accd02a550a0100dc97304fa019a55358ec10fea82806a3b65681011a54e84901c8cd37259464133bdc963190403fb69410eda7480419d323c326dc96109052b52ac2a594e016c1f83b65d6010ba7438043faa1601743962b05154210c8201754963b054c9842c10ba75480421d4ca01a75d63b040) (cond (Nat.blt j 8) 0x42f828805725a922d4ed245816e42905857cc58c9ac80608dda8e8e90f18ac10a50b43108042e90c201085ac9f10c82980009754504a0075432052ec07b356b22652726413a0be5ec13c3687231395384e600dc9710540098633056c149d0c82a02950ca010a80660650ac732961b05200987500615258ec10a65dc9dd4a586c1a85d63b048a4c752a06931cca81c75d63b0449d4ca586c1f653219071f654e8122401c9029c1b10a14c6814a0753961b05896931d4e81c75d61b0405fe5b04727c28819804f2a8c975a049881d84d01f9520c8281548732a055218ca81dc6320904ac805655301eb0ff5b112132d6e85691204b916b065122a85c62b043980215008100854220402150c816ee75c901ac31ff204a02a5d4e014684643f03f25f65f26f1582f1437c0003b595415785201ea6b43f63f46aefe53219057d41f9bba5cb546c1c97e53b04db401e04f60f40781fe0ffa4c653a069325ce81d97321904e5ed46706d44500ed635055e81d8c4201972d31b057b8027b975d63b0470e40e2002a584201529610a053a4dadca58c681572276c95d63b0421cc82010a95328042ec0972d61b065d7586c1a4c972a050a1d46816b90149c021d0c813a43a24f60eb1e8d975219050e1d4a81013b069d2a148c3b92a8f34e1210e58ac137e682e950e01013a5295480690a2cc0b856a (cond (Nat.blt j 9) 0x46e46ec7a86f47b86fc6f07806f805f762c06c62a69b2b60686f627e06f06e7f326e0feb85805619f89385aa7719086414b6ca96519041983fb1920106647e1a05387b51a1ec65219041d4e018a09e0037195c1ca84209072a1086415aa1314ac1061e9eec037148c100dc52505f5c1d504201246b021d0c2010dd992dc6541904bb4026ed654309054d6a319528166cdc6521906a5bb56c146e009a5ee8f67d136411471017857e08e803faa1010fe8748057c82ea5d60100ba974049f0e6bc26487ed65a06a7b596810ba954804a7a87a63aa130cac11ad08754380403718941543962b040370c8417ad0084324059bc4a2a5bb4ec1dc632190518405b1ca962190598d1c5085ba74a072a584241493cc5d04f1d5258ac1015a17856b099dea03faea2010feca78043fb2a2011720feca58043fb292010feca38046beebfb2681dc964290469891fd1f51f31a71653c5ed0b612a58a8185a964a041b83fa9d20116176d16347446c46217713b13a13e0bd1650a965480539429508201165d654219069fb59681019b48dd5f14e16cc6945f85ac5a84dd7f45b4e94de5cd1ff83b402ea11010ba8408042ea10a010ba8438043b6a12010fea848042a06a4336d1381b176e5bd53b437749651a05d8d7902b8b015d08bc69c58d7d4594dc5cb05893f41953bd4e4b0ae0d8e578d2adca594681 0x132e2f66f0260263060ed4e9af87882ad589ba078478daa08fc0190c9010084320048c001950dc11b13c8f898a95318ec12dcd9490700dc7530771d50e41132063950a5d4681f654219053330a9ed74a040060f4c90bb06dea31d4e81194ad4a4b263a95c63b0402ea55010169889838c25d4ca01525121a8c754a04072f5fa5316b777b1f973f1b6859732a061650ca815a3a94d63b05c9871b81fc1b500be4b846b1eec5940254c901326a95c64b04025508010954328042ea50a014f8235a94c63b048ca0a50c6817e7018c9c8d7b87b5ccdcc4a9dacea5f58ac12f02b822200da973056ac285db5de42d82e02e42ec59818282441c8849753a04c4f6849532a0402a267c6242ee4fa7b212626a5f94ec1013d85ed9e81faa5f596c156d849752a040984c62b05c88021508010fa7f40f84f916467f3888438a125cca8116256c01891781a95d861525cac11641ba0f5954d62b05f901a53cea5758ec167a01bc56f18801d4afc1c46edc84776907807907a6330641818720a60a70a80a90aa0ab0ba7418046fd3e84d49e08c9fdda80fd88e803725d816655e367b4bf0aa00dc92305fad9b295324ac10b201bb18c17ec1c18b9e7cae81b1be8a886d9bf0036a58c1072071118cd9ec7a87acfc508c7b86d86e9f986f13b53952ed9cf2a58c641668199801b05ac5b1d2594e8123316c2fb)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x7b2590a416a70fca838043f2a160185a962a045b20ea58a8185a963a042a58ca01062b09e02e150a01062f7f98c864162d3f75afc97e63b05ec8a909edbd0214c820123c52a961a059808e97d1ccb586c10fca52804ae65535cec1caed95a0406e037b00edca005f89990d81d80ac1900dc961059d43f2a0a010fca84804b8d05a772b2b63c55656c3723279caed97a05881dc06428015ee0aa58681426061ac50168dc9deedde5457900a9742045ad0916342e10820100b8424053317e818677a082a751a07297586c11e1751960b050a944281cad974a043f290a010018fd12c1fe2806ad1d2a0186572e7b0061ec18791214b284a972a044a8967320b844e9285becb00a75400490fca54806129d4a81ca5d62b04594186601a9d288183f064a5ca1ea8d983ac80eadca96590772a586411315666f4061cc18710f94aa26b0feb8480729f596c12b80fca748051dc07726b66a163d23c7a27a00fb0fa0f80f90f67f67be3603280f20a20ba974804032a5c410702f42ae5fa6b872047226f27006e273061ad5c95a9be1bbaa5f58ec11f10753a10ba40b289c60e550a810ba8308048b01947d82ea54e011fd0ba9438072a508641839420a056f76a5842411bb061b47ee54f58ac11ef22d018c418691ba53e26a014e4015084c1542f371d486416543219060e5d4a8106190066f6a462b76e 0x40424769066c4026184c17e9061a5336a008421304adc2e90a1cc681276063847c06109e98bd7064d985a55f9a82d61b055060c10e184281002d50ca01200061b58b1ec18d1ee8032e9c410ca7328049a69f594e81a73d61b0418286a23220b5420804c8d884c90c88073b064cdef0f1f54f23380b4320805a841825a75d61b04b4625fe33801ce0187d00ca97705ee0ca14c818ef060e00372a5c1064901922063f15f55dc7908fa9cb586c17a47ae06080aa32a7596c142b4af675749610a042e10c2010b54308042c86a75d62b04329d520143a66c5e20b854080451fc4e5a73d62b0405730875208048fc8c8192300b43240612a54a814e44ee1b31e322e001c93f57a4cf418f40a552d00df8dd0df02911b8d996c0401fdcf85c9818252e10648818290a600eca970550cdcb2a7b5ac10a35ad00ef9c8dae96065c1306806098ca9aa0e90195e90bd13f818bb06400a975204bf83f29d6012018ef063b615258ac15b707517e73fdc97219041ef29f58ec142d84a732a042e150e015af063d05a46da12a5ce8101be8ed5ff59fcbd8829ac4c7cd3215ed06d5bf7732ad1c1d96ec9be16a5d2812a62a74418bb065fd8f90a3725c82417e32ac83a972a0725f586c1671063a94aa5c6815be4cbad52aa01ca5bd1f94ebdfdd9e402a5d5012ef5b82a62fa5e62ad1e900fed6507b2588641) (cond (Nat.blt j 13) 0x1627dc9753904077c00a87310493ba2796260ba732804ab0bacbfcedaa1758ac1a8d975a04197e27963127d0a75318054c6582c1f65310906a3654e8147f00196932d57230ed03d0ec5cc8ab59f8b88b818984b85d62b06e3b65681065dcd9807702c2e14ca012fca85d73b05adcbcc00873108042a4c4201c73d61b0724f586c163062c2672f5b8d973a04bc9c9c07ab466767063c018ac0763ad066e99f99d99b018247fa3200ae5264a212940194bec3f81993b88d446701a60705ac6f000ba8560418753a90665e9065e99cc1a55dce9cbb992ef428310a04c0019f07bf7642f80648cae19cdfdd9ec182106106890ba8e904d8ba43dce88994998af09b89bc014c40c10a75328046061c44328610a04da8baaa3594e8100197b0a73208041a48f14f4073d26aa85d61b054fd5842e0c4201066a83d61b04ca1442812e201ce18f4bc59bdfd489039c3a1b84192e0619c706b4002e10d016aa6640b8320804196a5b982a971a0550a4403b6a0e010a083a752a04822a373018dc1f0b84a753a04dc0c0eda828041f20a9cc681731960b043067b8db9094c4281238008918d51fc2a0076f061edcaccadfc0d815a81927412e12d82e9d020132e062cd766163962f7e77bd4e96d19461f60b96b3060e5a5b1064f98dc2e10ca01a84d63b0612a54e810eda858048b01c8cc4cc9c47562f0a2 (cond (Nat.blt j 14) 0x5de9dd0fd8ed8ed407ee0648ce9dbacebc4f493aa3ab3f3a8ed74a0403fb5d4111be7f9cc86413aac94e73b04eb1aa4eb819ea001a23067f54ea5ca8166b0ca5308042cdcc8037f85a942a044c419eb3ff1356f2676067e407e400ba8420402a151815770a5430804afa16950a811647656ed0679818ef067d0ed59dc04203b8422baed95a0407bd4bc0608418f23bc06288fc85f43e8ef403729dc1dca9639045e82c772a582415f9066d818ff0e94202740658c5ec1d01aa9067b019ea0b8410804b0b42a7854a62b041a6b171849631a0612594a810fc061cc18210fd4f11780fe1721430e9120843a62b04acc19f101c8dd9cfd0ad40060b88bc3008fc3ec9a94940007543305d8cfc0ac4006391fcdebc182a069f818743e4067857f82d504201066e18bc19be5ed066a8eb418f30bda84d62b049e09e89f0021d008132218d8c2f539c8062edcc42f83805c430f22f80e5061a43cd5ac22be6a173706e01eaccc0b89372c066c4facab007aa066d019bc63554a972a04f9cfa5ca8b80cd802a150c132f00183a7f22796a0a8d972a0419e22e101fa5e94186a3ba5f46260a56f20b900dc6130578c19a033b4bf08bf19ed9e4f90ca4a94c066a807e71654be0b46240a3065e41868066fc2f9a915e96b002e0c9810f2a758ec10e85601950003594d81060f14cb586c16b12ea3a93be 0x418b37ce72343607b76d765490d018e943316709fd4193906384cc44b1cec3c179c0060d4187953447b722065e05cc18fa2ef099c12c86fc7d97800065a41878533060d1d8d0c4be50d96a5dad0c818f1063e51e90cc3b65d20125cf08c51ccb8325fd96c1975d62b040365d4c13785e153d43b081a6c12824bf0bf8e90e88193f43937713b37362f00182f6a43a7654320905d0f58ac100b843604be43dc180695080006290182b062a1088bc51b8029509013f97b33b106d068b019391764233ff4646e1737068f8006288193e061b54a10a0196e13846f6f6063b818a62ea065b05a551c1a3b7604273a914612c4635b65ae2ec84a963a0448d0b421b23e60648595bb01f9818b2a8d974a05cac04293be66072a461062c00064e41868523060911a952a58a81068d5ce9084e8dbc06f418e8422007543705cbd0a01a3c068d94ea58a816a46c3b694e010fea53805e8a9765d281a5ed84a04192c3fe7bc843d62b0610b586c11a6a5ed94a04b9cb00192e060f53e1fe41872064f0fe0193e12843f137061db2a7592c1062f50b45ac4e0ac86e1c599841a2872f727fe6421905bf018b4062a8ec16a0eb50d84a0fbc94355e67b64377203eec95e64b0584f297592c118ecee3b65281caed94a04fe03fae0e0113e5fd42c43a972a040060d1c9c18ad42f3aa062d725f58ac13a80818fe))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41aab06aa41aa706a8c6f9b8aa5358ac16f53fd0ca943804025d0c811841a908fc0ac41ab22ae0018b9066a91d019ba064eaa5758ac1069e0ac06a483627a9064c4ae0aac3805901ab077f01fe1ee819a218007176977d06ab804f40639832a552015bb009754004699fc1ec0197ea92d61b0400668818b1061b4aa4193246c066c83843d4ce8cf01a733e72a34687a206aa5de0ac0192a2a42f82b1015a418e50668418b0061b018e756b0628419af00feca0051a819b000feda70403f728011784af1a7064b91f9ad019fa06af818386a80699418e61f01a9fca6219041861322060bc03f2a54107006f7347d206cd81a79069dc1a73069c4295042016b56af3286ad6e7067bc89cccccd0ef104e3196ed1a09dc963090518f25bb4ec1006530304ea1dd821d4c201065d5288398ea1bb4056000d96530772594a4137a738069ec006288183e062e54f42a58c601063e99c128c1a6d2ff32a3b33280699c1a6f00a9654056c50f82d8243d0b37e11a23320c1a7817763b37f36e3a337347c7bd014e8187f06481284e9479c196a068c5ea0eb05bccc5b990ea58a81479069d85d4020c84c10e700b8324040536065b0187b063f11b01a676a0067810d90dc1f06f8193a063881868061804b42a40062bc196b061e818365352f01bd065e50d4197b16547c174063ed1ada8419e706aac1825 0x5fedbf6a75d0e811b80ca932804ca504281015b4193f069a432a54a01063634532941b04c17a7e14f586c1061802d4c4201529310a05aeaa4f586c100193c0649d78818e35667f2065d8bf87c9fe938419a0066a01a9bf14d81938069881a7a065814a4195f66e66467e2a5da9421904bb0c067c4186b859420a04ab922aa19a009542305a62b0054202054e5082810b852080582e65117ea06bdc006194b0954208041af37e40975438059ccab801950d413be094320804af53840062dd8e0036a5141539529069b41aa17b3069a42d61b04ad0b06a9dfe01aab77027eca4d63b04911794d0c1aec7e12e34f87757bd2b2a9d754a0578001a027a29eed9ac0062c41a307ee0ba8508041a7b181aa6297edfd402e149012a1690ca81853a62b05ee81ae70018ac0698dfbc9d41a770098211041aa16e252e064801a2a6b8859743a041cc5e31d758ac16627b2271a95d64b0432a54e015f27ec0b85308040063a418aa065a802e611811b7108cc02e10881060b002e50981066c41a74540524063d96881a2c0699002610841434249b8a06094b01489eb819322ba7b6064f019fe068a81a3666e009843104fe0ad0aa01aba0ca941805881ea00250844117f3cdf019ab3018252e022b2b30018bf066c819b0061ed1e819e04fe2b0060e818f000da9750419f906894032ea441064f819bc) (cond (Nat.blt j 18) 0x10a000192f5b27fa06ab818b8062c81bc2a828029828c183c06da4006cd01c8025484c1062d03801a3c001918b41aab29eade9da06d801b2c062d54a50c6812f9068e9a6dc062018a4196e6271c03fb2901eca6219056adfcc2e81aa70648c1b7b0699d5b81b680b26ab6a900a9545042c8ba19c978820c8a88ec18340b506cede98006a941b3806cc09ade8c2d80624060f0182e5232a1425001a39621065f41968623064a41b6206d9148c2ec1a67069a498c2f02e82f56cc8cd5a898819a1067a54e5dbc1ab506de418f30b906a8d69c19790aa060ec18330678548819b74ba2eb4bb66b0620ca920805e89df9df01b3706c8c1af93c28030b507c060b01f59b8025d4c0127e060b50886d01e4182f30894cb1a940065941a38068d81926064841f94801a665a4060c019b433c060e019be3360638019760a806ab01ae40a906798026150413ab492942b4d920a54c6811c32a50a010a80095422042a0182a1f53330a9060a018742ac0095320050a4c4281062902ea4ca01068a57001828066b01830066d98a9d654a04c8860b943280418a02eb06898e907061b02e50420100196e06ae15e01824066a0cc20a5d4681060ac19b15675f5069cc1aab065c59d532fe009420204c94187c2e10688a14a586c147a7efa94d61b04ff83b614a016a97f71d8841a60a5506812fe06193153586c1 (cond (Nat.blt j 19) 0x428829028c006c9150f18ac1360241ba433f36100197006a8819af668065ad7b81a018c1901836349061e819fe3a66305220f33cfd818a2068a0ebc1a300f80f27a4065981bbe06aa81930643b65520100dc95704df9606bd01b2006ec81ba90feb988041c2a3775ac1059cdf81c28260008432205bc9ba1c893c0ca4dc42d4d941c42b19d2e7b5d281069d41863001a7c065a81ba1061f01a2206bc01b280ed46a061c0df01a81b020e22f42f506f063b81b3b36f069d019c1a028818bc06b001b276e56fd36e061ac186d376060941b3a0198998019a7069e83ac73ee0606dc5e6060b85068a03c01b6737762857806bb8193e06ed81aa25a9181b7306dc41b6d7e00ec7ac7ee0ed0ee0f12764bd06dfc237f379061e0186e06880de8e9c037dc97ed5b0419f4065f0187206cb8e841a6ea97d53b040717064e81bb20fec988041b7e5f95f32ff6ef0019a163c695064e01bb0069f168c1b7d0c1b6fda9542905a9d73ab5f7018e019b45be0e261300eca630403fa994106de458c1a2e0c2c803b590c15f35e92f96e3018d019b0065ed43d05ba060883a42f81a2c00a754504d075061b42841bf4009754704193006ea01a7436a00dc97704192b06e8418f900eda910403b6618106ac41ae906dc81a82b19f4025d4c813a05ec066b819f6067b8cec2d060ad10cea90f58ac1081a3f0e30a5 0x15f906ff0b6780ac06dd81b6a06cf81b326b4636061f81d41a785e87f206306ebc1af8065a81a3c0678819ba3402a584c12c02a58cc100a965304706f881be006ee8bd5fe61258ca811fa060e81b38068c819fa5ee5ed6ea3ef3eb114a4b883754a62b04d43b0658406dc06290bd8006fa0b9dcca986c17a601a9c19ee66f069bd6fdfd41b3b06ffc19797e906e981bf300dca63041a32972a61b04193f00dca730419b606aa019a206fe81ae6062f818b6062a94ec1a64068e8369d0e017337310ed842804cd048ccd54f01b2e00b5426041b7a6eb06e902cc2d61769d281401b9d4a986c107188e062bc9e8010c8081849653a061369ce811d6aa5d698ec1753a61b04325d52012705bb731a60b060a5cc681014ca986c1f6532090613694e8167f001bad06ea4da818225b300369d5201b8da75a04187b2ee019c01aa866e066d41b81a58d81a97d0183c4c1a365a606bf01b280f9065b01be406ac16dce99e54ff03f81b753c18a8062801a2e068914a0eb1ae074eb09cb0314ff8187a3390b706ea418fa061f8187c06a801d8186e0780a5001aa7065d41b330f80ed0ec06e7ef7e906e901b66061f42883ec1e0cec0066cc1aa66b65f2061f81a223aa062981a2c0f73fa068d03f01b737a606c981b326f072a0cff001d50c01061dddeccd82d04dc8e418f706d901a7d0a0061ac1f818e3))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x53066d08009632504d06ac510609443ab2e22332310608c1cb0069b5884182b06fa01cb23734a615fe56947a12e41ba1068ed2f1d06582c106ff41bfb069f8183a23f3ad72623e2e63a7854a61b048e08e406e8068b419e9070a439838419e4070f01b2862f0ac5d332706ab8e060881cad069a8f066c1ab8dc128c30087430047912d41bf84aa001a60068adb9819e70709c3902fc19e2070e81b2662d0aa551325214c41af61ae400190c841069a5aac1aab5fb060941be2070bc1a631ef3019ad4a05ec062fc18f31a8068c41bfe06ff01bfa1ab060e4cfc1837061a47d4ebcaccdc81bbc0819334b34a81e106fd8dd819a55373711f36243355a7626062f418ef1bc1f21fe2215a30019e54bb00a4302040210c00100ba8460612e8c281001a3906891afc1c200bd0b8066ec1c3306bfd89828ce28bf81aa515fe41c29068f47a460669da94d9ce801a6b5e11a70cda9fed5e419655a70ca4308056947b407670ca7438052cc196201aec1a20141ca00b90b46a106ff019b7070bc1afb62207f2862fa06a857c403fb2981066881c240eda738056e9cea58a812f637901adc19fc0b50b067d06fe019b3070ac1af75fe07b1803b2a4412f5069f17b1fd81bb300dca9104cf41bff065b4196b00eda9504f062881a6041caa5868106384183b06fa006b06b2067dc2c02ac19ae070981af2 0x1064a018fc5f706ad97d96bc27e81f23ba2603b9066b99b8bbcacc06f7068f01c380f50f0067cc1c6b06cdd8f82ec198188cd81abd6bd37f2f07a3081833063f4e881aa3001a70068edbd819f75fe2ef0f40ef071801941c37067c81c6a06cd98f42e8184cd4192606aa8ca01a742205b6064b81ab45b76bc62b7419be4b17a85ef636635066d96c58dc19a2064801b265ee2396317763634665b32245b95b85bb062d81bf701bd41a3a071f81a6f067d802a184c10f20ed6ba070d419f0071a01b3463b0b80637cccc1aba62a070f81a721fe6c19bc4af401cb9069e0a79a060b8cb5634ed08f0bac95fb063b819220698319758ac1070b81c2c070a0c94ed9cec1867061dc1ba9223141c24008432504af1e92e365d281224630066c48acd818c87fceecafc18e9063ec0210c0811e7065d9da87f41b205bd5b22f1360064f08b16b806ed069a41a346ef067c190ed0e8070e419eb6b5070c01c6306cbd8d82cde68cb96066dcb15106ad55060a483af2e62372356250e9060e4aa81c22060fc323c5684be08c9018e50639d5d58c09e13c41bf600bc0193c06bf8bbc06ed068c819ee0eb0e66b3070b819e9071841b2d6340b171832c06acd88c1837060b41bea5019b54bb3213a72623aa3342e923b33a23d001a66068c5bb019ed583a83941c36067a1ac81c2d071801b2c6330b06d732b) (cond (Nat.blt j 23) 0x4db01af366307180187d2a10054324055073bc1cc19f4071d801d950014e4064fc19271bb068e4df81ae9c63d62b055e8dc95e018e00c566c54a732a054a00728069b41a291261216ee071a41a24071f01b6866f0ec07707336706bb98f81bc19f04e37f2061b1da9dea1294ca81070a819e723a4f326b27f5fd06cdc0726069ac4903fc1c702828419be0eda54804db41a210629c1c66071e41b6566c0e907407036406bac1b019ed0ba5328056cb29758ec10669418b306cce94b586c1070a40214c98110bf616a5ce8185a732a053f80067fcbfca9c19685a401bf41a620fb0f66e3070f819f9071c41b3d6640e106c06833c06b8d8cc183d06fe819019e50690719c18a306b2643bd066cccecbd0006985bf03e83d5b881c3d067e01c7006cf198c3801ac19ccec1ae263214186606e988063067901a01c66064d0192c064816c57ed7e81ab07a47383205710cbcc19b4066c95f5d6a586810aa73b064958fc0067edbe81a3f0c3e03cdb801c3b067d81c6e06ce99842f81a4194ce41ae0630061901ba4064a81aae73656f196bde88bf81c6432c06ea0193206ae17e419203bc670072f418419e23a24b5075066c8ad40258410106bf41aff06ca4e915e95b07c18e81923001a3d067e5be040f60f16be070e419f4071b01b3863f0bc06706333706af98b9f067801901c62070a53941930 (cond (Nat.blt j 24) 0x4df09c96d31b04707298ff5c88f901b22672061f01c390a3068901a01cff06506298ff81ae86ba1fd52263f7b24ff00ca842043fb212017e063c06790d9029829d4a41be407a1f5062f0dd818323b40648323b64e8100d9631047f019624376792285a0060e25cf58ac1001a6c57b06bd01b6a57c001a36735069e81c7613312e6fb068c41ca906dd59f03e4290280dd01afb66b78187f3f76ab06efc1841c72073e01875070c81f019fd3bd071fd3c1a074941c68071809f8a062dcdc4182f060b56f990b0067b496761818fd1418e10d68212a586813e106d9148c1c2b5a62ec1fe3bf06ce01a66068f87e418681fa6372af06bc8ba8fdcdf0ae80733069e01aaf068d18070f9f071c04c41e828819fb1d9d03062fcdbc4063ed6e96e44b01c7d5c2b819eb068bc182b071d1be41ca706dcd9e83dc1f8dc81af966970187d3f56a906ef41873070c09e8fcd6814981af106b9dfccdeddbf1f594e815a110ded8f94e98f14854e41b622e05a473e3bd01cc41a7612f12a6f7071c81a2d072941b716780f50a007c37006bdd99c1871070b81e019f962a67056d001a75730071c44b84a41a2c072901b706770f407f07b36f065894bc1ae4060c19bc053500975350418e852d530401c3501cb41a7206aa12070e11641c6a12b126068a41ca13690609d6d81cfd6f3071b81b6d6740f107c078 0x4077076e2d116e169072e933c19fa7363f8072c4010c80c1090c436ed069e4076c06acddb85b059dcd01caf069a81ce206eb9ad44c82f42e4eb41cb844e658941b346a4062e0183e060801c7f065d01e10bc193c01dac1ab276d16b166072dc2f01cae069a41ce106eb5ad04c42e0eb103582ee0e600da633040298c58100a931205cc0fc803658cc106bcc806cbd9fc2c01a3142b6bf6e36e70628c1b6d06bd41b23360329610a0403724cc1322064ac1c72001ae076406aadd9870729c5904fc1a62072e81ba66ad12a0b50b13a5072c0919115cb01b2c67c062981c6306b902b41a2e0628a5d7592c12365ae5ff53f071b9fdc1bef0c1d39067c5685881e865f594e8167066e01d8c1aa876116113c072b46dca6109042a42c41a2a0728c1a3e072d81ba26a91260ad3a106ca0187e5fc067a1fd0dd9ca329b4c6c1317e018270ba06bad6c0b06184eb0db54c16dc006a95d81cf84f84e41caa0f29b546c1072801a3b072cc1b7f6a61230ae0aa37e67e12006bcc1b71070bc006a8dcf84f04ddc901c7f068e81cb206df9a944882b42a4df41b24674061f81c3b0a51f9068982a8f981ca806a0748419c18a842028ffc1aea0d9814842adaf019e87e452d1ff3687b4661524242071a4196843d67f22e5a62019ea060f8da80068f81aa273d071f84ec4d81a39072c41b7d6a41210ac0a8))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41a7c17a7660f9073d01be01646e70ef0eb069a0efc1b666b6063801c7d0637c1b2a060068a81ad8dc186620f91b8470688864300cf9dfd1fc8ee18b82072cc1cab063c16ccba89fc1922068b0ee4df1184d8cbd4df8197856e0b33b5001ae477f77d17d178073a4189e068a4542f0e60ee0699c76e0069ec1cf306efdb990dc19a906094ea4006e981ae377e77c069fc5f05dc1ce8061741a28110b81cbf069e81cf206ef9b945883b43a4ef43941a66182a5d42010076500041ba66bd43656806088bd0e9819a6001a7c06bd5de5dec1ae0072f05e45d01a77073bc1bbb6e213f0ea0e63ba06d841ce50f4781b250e20698c33bf0eda7580418b4656d419fe6bb760681958c41a246b006be10894d418e4061a81cab066902909dce91585a8419a87f4060b81cb56672ad2b401de41abe17717273f072e81a75073b41bb96e013d0e80e43b806cfdabda0818e3060acc072a82ec197f01dd81abd778074941af4069e45d85c5cf81cb9069d01cec06ee1afc4f039c38cedc1ce26d806362f060f895e74d9420417068883c41b2206cf9ab818b8071d72a758ac1071b02f81a3f070850e509dbb5bc5bd418b13b006dec1b2306a841b3933a37536eca7d92b0418ec331070d01ca907286d365ca8152e063ddca5842815670ba7208041b277ad7af0a75438042900261d0016785ec2e053f42e 0x17c3981d21073b41aa0064c9a06c00eb75405ecdef403ae1501dc6542907f718864100b85430588d6dcb00a9756042a55020100b95430403ae55011819bf0854308041a786a0081c3b33672d001ae6c975429055b01b36732ebfdc9a055f80073fd5d15d99ec006b9c1d3f069c41cbc070f41b3906c8c1c2fbaec65a07aff72a8166d1797770b97438041a703f3066d92e41cfb572001b397bb7bd781b22073c019b9076b421d042010075417041cec074bc1bf706fec0372994139c85057d341aa6611ed1d03b2a1601323181b2b4206730075211041cb5069a81a68072fc18f83ed0eb540804fbd3066bc99e16d4ca81b5ec63a041cf2569001b3006be5ec881280eca758055b17b819af008754504182606090c8802e151011801d50c41066a0981db01ced3a90ad06cd0fec2b8fe16bc3b2952010a701eb81af33deb01ce1066a84075881beadca6219044841d2106fb5bd01cb8072f81c2d06fddcc4fcc1a6715ff4f94fdc3ae15201068f019a476812612206cc019384ed6ec01eac1aac7a9301af0073fc1beb6f2072d81cbc5790eca848041a6417fb29864172f064bc5063a41ca60c1c3572d624123073983fc1935fd63219053a5ba007a506bb087a700eca6507fb188641063941ca200eca9507fb2a5a41fec9619043c00081a7301e801ae577e074b41aa1073845f85e439c1cea) (cond (Nat.blt j 28) 0x41d6b7fa00ba7540402e95081101cba060f17817b81bb0060c91f81b402a150010790761f13670084321041a2e7f84c1c41e5206ba00060d41b7a7a341df0cd000b4060d01d67078076b803b2a141064075ec1c79701c03767060a4182d0eba758056e9e80006eb0183106dd81d64681b81841d41da1127c965429041d611835e67770ba965805df4006dcc1ba906cd0d124075841881d3f07279706b101bdfc81da87c1b2c075f81a2a00632170455e1fdc6319041d69075941b81a241e633c6a87ee24cac81d6d0006cb01b70071e5798c06be5d913941801bef4720eb9758041a0006ca81b6e06cbdfb41b27075e41d3a7e90ba75380465f6008432605d817a9cba9ec6b041a16b8780cdb2a5c86417e783b972a040063cc50028c1b67060881b2306df8b066074d419fe074cd007e00c962305ce8196b5ef0eba848059dcc802003070fddb661318ec1072b0007e06bf81abf06bec1d2e074c01b2006b843b2612010ec985805d6764614bd074e1a85edc1a27a85c63b041b7e5323ad668b8ec95a04006cf41af97f807921c06bd81c74071f81d2b067d01d23074941c6d06691cfc025c84c15b06280ec975804186867c00ec965041d3fb248641fec6329054f418bb66f626067ac1d3000a4324057c58d4006db01b6d07206bc9fc41b36074915075af29d50a4106bb81d60067b01b70 (cond (Nat.blt j 29) 0x10ec7548054f9a8baff71e81001878061e81bbf06dec3ec1db7073bdeb8d62e06583298c8641076912d41979077d419737e06c7fc1a25076a8d00c974204293fb2596410f67ff0749c3cd9d9c803c019b76e6721075d19abfb194641062f819a0101cb20ec6394bf4be0de887e9fe94943d03b29d2010018740f50c467c065d86001bef06dd0187306ee03d01fc3bc3cbfb25824151be5be01d7d6a9075e59d01a2c67877e532960b059e6a3254e81ec9f65b040061b83bc1d79067e81d7f068e040ec9748041e45fec6319041a3e6b9075a4006ec03b0186b06db01ce07b2068fff7258e41fec963905fac307880ea01a802a5d0c152a7ec0aa0e506d982fc0061941b6d0e862a84a632a041b7afeca639041cb3072bceb01ca10a75f21ff527fec32190612e58a81b96ec3b0400c1d740748d7bc1d418a9001e23075f419325f400380183f06e901d723019af0bb06b081cb406a7a65f8002fc183c06e8c1d712c19ae0ba0b9072a01a3a075bc2076c81c7a0b40a6071f82942c81b2a4f83a806ec1295be01af007906f981932075ed7c800be060ec1b3e06e881d702819ad0b90b80729d1b01b81e81a39075b84072ade0eba85804b06cab2a150a41060c5107007a068cc1d81aed6f506ebc1dd2002ec183806dfc1b6006ce01d6d1c19aa0b60b5072911a41ac1dc1da207281ff81a36 0x1065edd0e586c10f763f06ddb725486414fe081d2f06fb4192506ac598c00709458418be077c41a2a13c13b074a81deffeba9690448612ea4a81dca94290772a486415a806c900070d41bbc0c7dc1e37079bc032610810bb130075881bb806eb83f00062e418b7074b9fb41de4077a81e7c077d99ad3d419b906c06166d065fc19a90605c183d58183b57b3c46b8728200194c8817e400c65350418ff001bfb062db7258ca417fc0779bf7258641083d81bb257512a3ae001bb4074842d01c61676001bf7062c81bb30778d9901def079d5fe5f984081cee0f40f10b30018af64f060d41de206ebc49d9d15c4fe57fc187594c86414ab4e20018af27f7259641797f03b254e016b5dc9f65b04006fc018a90709c18ab06eb01de807481efde63f06d73220182d120065dc03b25d013c1dbb63c065e95b12079b5120182e127076d539819aa7f1230065e1d4e58ac1254a41833fd6320905ab8efdc960905cca582c1201e3d0a74aebb25e8119ec00070801be90628818a412506e941de15cc0799cb974a63b041827073e1edd8dc1969064074d41dae4bf0668c1dff065f41db46357ea065229079cc3a02bcd122060ad9d17c5a89cb03f0e6f272d063ad07afb75d63b043add52010c2883dc1dfb3e9d718ec17f07ab00480196f061076c1989ce13a03f41cbb4e700eca7405febf72a5a41)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x7f54c8641663c97d53b040071941ce6c95d62b041e2463c63606cd41b2b072f58dddb40071e85f818fe0718c5fc381e943b215201078a01e2e075c81aa92a3060c418640bd0651991c3b25ce01067e84a02990b05e018b8068f01ce2077e5bbc29c1cb006590484c973a05dd01da36fdc85d62b041e21001bfa063dc5e81a39077d81a636e752d6bc060c81bad074d5bed6d96f01875171177273061f40070f45e418f8071d01801d6d060b02e0183f079d01e29065177066061e82b03f41d1ffddcd9d5ff5506b999380063dc1c71071cc1bf8070f1f07af01c790098730041e270e1232075ac182a0b6060f42e09f01e7277d77c48776d071f1dc41af07fd2365b807aa9d07690019485c1062c4186b16b00a8547041d7c06f881ca8072e81bf200dca810660f58ac1075e1b983b661201001bf1070d418f0063b85c41eb5075941837076c1af9acc6354903ee10e01062cc187106e8c187d16b0796f100ca62304182743a5ab973a62b041d29fd652190418705af16a061a00063ac1bf106fb01c30063a41c6716c6a62a507580183267b7ff068d41a63065f42a459dfc85983999a01d3567706dff2a548641fec52190612e54a81b96ec5b06e7b1968106ad99a00063941be6070a81c6107accd17707af41d3a7f90a5060b19d41df606eecb7606b30eb843804210c42016a6068b41975 0x1b65dc3b07f70c824103714c8641c95321904197c561001caa0738419651272890e8743805cf803a1d101062a81da307ad5be41d2b07b956066079d01e766f500543210725d4ca410e87538041b3a066db259486410e84308041bf200193d0728818a4074944f4192d064bc5c85ec0070f4193c07285bdc20628c1d7c062a81eae06581bc80070f01ca01bc064e5e06ff41ea7079b147296fe0818ff063dc18b90c6dc1d21069dcaac1ce9061d06cd8841d77076941c27001c602f4079ad7f090f80fa0649001ba071f81e6a6eb077e5c06fec1e64079a018fd063d46d41cff06a8d9e01aaf56d075e43fad0e01c94d62b06d3b24a810ec9438050e58428106df01d64c92d61b040070cc1c381b3071dc19300798cb6e46e27206f512c077c9bb4bb03d17d03fae0201461069ec1aa90ef06db402e60c811ac00c52170418f91aa12a063c41d796bb0b975480450739a0e594a8108191abc1981a00072a01e3506f832a5d4a416a85f1060c80071bc6ad6077e91dbfb144241063001c2e070a41c6d6e32e2078e435ea00b9842051981a710e5067dc1cad063c41e6413c6bb0e127a0069c1c6b078dc18ea1a2081d66061d19941db4001c6a1a6201be70e7063841ceb079c418a306984ee03b255201063a06801a64078841e350709d5ac4a610e5cac1079804061881cb7070fc192b06cd41ded) (cond (Nat.blt j 33) 0x42d45d01ca0072f819a600ba9630418f24fd1e6107bfae7f5ac1dc975290418ee07ae03900072bc1d2a4419a2170071f018ef07afc6072e93e8416e50576073e0730f01af0eb9548043ae5d201062cdca41c6072e075e819f05e90019f1073cdcb41eb4002403060940072a8c06e07cf41e371aa0eb001ca92c1b41eb91c1de807bf02072f03a8197c1a91e707cf0bec0227073b019a5181de707bec5d41eef077b41ca507b90a06c07ae01e35077d66130cac16e51e81bbfdc32190419a1065b6a5b70ec1078b8bde12e98e8112b0019a022307afc50670a5071901ead07acc1ca5073d01c661a7081df06681e4071b81dec070f07e84f819282f82f36e32f5063887ec0066848881ca21630a4073cd0d01c630729069818b5101981eb007ac81c6f072b41cef072d438c18e232300a954004bcc6843ae95201062f83c1ccc1a69279007fc197e071fc40630a1071801eaf00ca962042ea58a0173f1f917d1f3063a81c7a071806f80073801c7c073dc1cb1065ec1801c7100eba80041f6a13c6f607aac18e1fc96219041df7076e41eed07badcbc197d0639c18e317a07cb5c99d55c803a1d5201984c53b072610ca414706fc0738019ec07acf258c8641079fb25950641076320805584a652a04b078f01cb2fea6539041caf0e865480403ae9981e8fdb6a07a3ee9a810eb652806ebf72681 (cond (Nat.blt j 34) 0x17f8003a7261086410039c1e6f003981e74003941e77003901e78001df30e37ea0038b2950864100381dd400bf060f40069d0bd488c02f4fec6109040069c41973002cbf5944241002c371944241002bff58c4241002b7718c4241001d690608c0075b508400759c8ac00759899800a80feb7480400a70eba6480400a70eb9648040074fc18e4001d3e0eba838040074f018f9001d3b060a00074e83aea0a01001d38063d002b60ec8428040074d41821001d340ba8218040074c928c0074c5ff00074c1be40076a9eac0074b82ea08201001d3000dba91040079852c802a81f600aa003fb1941001a2300dca610400688c8bc0068881936001d225bd001a2000c9653040073fd4f4006100b97460407c02dd5141001cfa00ba832040067dc03258cc1001e6c00c8637040074a401d90c01001cf700b9826040067bc7bc0074d001d8c8010019ea00ca613040067a8032584c1001f755e60090096515040074a802588541005006510304010018c40c100906fbc0201bf6007076c40181d36066eb29908641004074d019bac964219040081fa1001cfc074cc1ee807c072b5d39da43d01b21185d41e25087e47b019af0669c19a1301d018be001cfb237066d01ee707b072b0d0f306c808c88c41e2015da01f7b0b900dca95041ca1dc97329042ea5ce01001cf707b8c1dc1ca8243bc1afc295 0x17fd5e94bd072d5cf8286a84ca73a041d6272d001b3707e841fe1078a4510dd437f9077fc1f7d0720750644a306efc1a0800b981be40751c19c00b806706ad5fc80077d01d01981941be214007df41ded078941fb107ef41fe907fd41fad07e901f6f00c9851042d028a20a2802c1fd028a8127078b0032a15c10eb8428042c4287436e068c41a2d07dc81b260b40a707500fdc65041fa617192c1983c62b066319528198c653a06a5f196c106fda6318ca810a0f81d3337e069801a2d060803068c05068c81fb5060ad5068bff718424101f1290699c02e9d5810028e298c754a042af71fd96c1005a11d801674fa00599adc01656f100591ec801637eb00589ff40161060c8013f064dc0376ec7f65b04013a062dc013b06590013b073c4013a073d0013843d004e10aa58681004d819a1004d41cf1004d1fa00133542861b040131064f001306e6004bc1cef004b81cfe00d90d840363075f003620768c0078e81e3e001abd360337001abe33f33d001abd22a00cf7fb1d4641003f01e6e003ecce899000fafdc65190400f8079b0006ad43dc19b3003d81e6c003d41825003d2ea594641003cc1e6e003c8cc099000f12a3001aad0f0066b000ef079b0032c2b8003cdbc400f2079b400f12a4001dec328323001deb2bb001dea06a9419ec001de9079b000eddc942190400eb079c400ea))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x107ee81fb677f060c419280f507fb01fac077e8c06381a801bf00698c2b03e420b8201ac1ae2263003a01b730bd744b01b3d12907ef41ffd06cbc1b31069d0988db2a5f716c1069ca975390428a60aa075ef7194c6410a0d93b88981a74a97c53b041df70b973280400ed0e9077cc0210808113c16b1620e20ba0b0072f01c38a8c632a041881c6f0a280183823a7e5069bc1aff00ed633041bc006da52d429c1faf063f468c1def060981fa1141bf70a54c4881b330ed07f9c1b2906aeee3b252810ac0e806eb2e3b1d28108751080429c1bfc07e068d59069e41fa21320e05a30018273c3f81b2f13d06d941fe307fbc182306c941afd0bb0b3173185e02912c43bc1ae30a307bac1deb07eac1fa77f10608aa5f18ec106a0e207f981fbc07df018a107e803841dec131127061d212548281066e81e25a95c62b0419e0b8ea95a0418e90615f000a7fe06c802901ba40b616e06ac83801af807d0ae0f906ca83901fbe07fa81ff60a0881c44a5fb1fb41de60a0cc3a81f6c982c61b041f7b1c032a5cc1078995a97c61b041e41f75567062e819f2a84c61b0419667316a1060fc1829060076ba0ca5c6c10608028720689c1a2033f0fd0b85418041a6d0037f706be41fe306a7e5076fc38c5a8199f98594282806bc41f650a0b04801f44d82981fb707fbc1ffb07dfc1d1847a07dec1aaf (cond (Nat.blt j 37) 0x41aeb062e41ae9174001cc4fc206cf4398c0ff38384186b065441fef079c41fe1587841c370e516206dcc4b428270a0fc1a2e07d073e4186e0a3801fe56b5069b81a7516b3ad06af0fd402c3f81c85841b7212c064070d8d975c64b042fc18693c1fed079bc1fff07efc2829506fc38c28251a724f9802e5d50100ba946041fc2e550a01062b8186b15d0f18ac1065d01dad061c019760a2e81cf3078941a68953c62b05ab84b0590e9a953186c106ad01a0006189c201fe6079a01ff80c3b8500ba976041e4187617f070b42ec1a44e01b6912307ff41ab65a607206fec18ad07eec18eb062b03e580030b606181a181fe4079981ff6070b1ea43fc3cc1a04dc1b6812213407fa01b3e06ce81b3c063a9aa81a7f07837706fe828b3069b41da806ad41875064b84c46b41e28472a5cc641018070a8407f89e9c3f4183e0f10a3801fbe246c81984d41b6613207f982826141b3c06ce01b3a6a8069f49acdd72a5d4641281c8b0a2c04a82d01da53028614f9231069fcd327510a04d002d02dc1c210a6014070b829350bc070c03fc2801bbc064896f43981c64070982d189c9c428e0177060e81884b8282e07980032a55c1501b81faf0fc26606cac1ae50e40f707bb9ec74a055f41a7a061a418a407b078e03aa50a0107e842a0197f010070881836784b41b3e0f816c12a06dd13802c81efa 0x1077c41afe072de55318ec10eb542807aff25681ebfdc5a041b6b06c910e00489067e433fc17f23312b2340a965280404036bc0a5f419f712806bec19a21680021e9005381a740043402a5d1010022c186600d13c0ec0a0ac1f641b513212a122166060c81c2c06ae4197c07980306aa5c9950d842c11a806af028f2065a43141abd06b841abf00b284e828291b313c0ea0f743106cd83e01f62070d0388192416f3fc3f607ac802890e90f643013906cd428280f712707d841ca3061d426ad42a001eb0069ac5b8fd001c81370e70f43280a0985841e3b06a903b4cd87c44941f3f174060b0214c420142d12c075f8cf03d01c7eca753190771d4c64132e06ae4cd01afe167004079ec00c68800868c006eb81e059c1b78132081efe1300e007a401fff0ed07ff44983f83d84e81b2c12f075f81d7a078d018fa061b01aaf070a84a81ab1063e01a7c069f428e70a2c4398193e064b01ab5071e8cac1bf206ac81ab606ad0007716606ddc4c458c1ff7061bc1a5507fcc1e7507f9520a09439500fb181b6106bec3e84b45061e83063e43fae0a01070a01d6a06b8c1aed0628c1bb806bb00061b419c1c390e70a3cd307fc41e730a08c1fe3075161101b3f06be4e0f90681aa16406dd44bd0144ac3061e0187e079b43e038c28290a1b6e3aa5281062e018b017006af4fd81ae106ee81dae)) (cond (Nat.blt j 39) 0x41c64071803060ac1ee007ae0287a0a0f01b6a0a0e07806e06dc197d06cd2a3194e810a6bc1ab406cc82934078a41b3606c8da06bcc4dc1b3c0fb5c28ab06c9c4ac1b250f80019429760e9361001901c01bc1801eef072fcd143a0eb41cab0a6b428e113c00eb844046d11bc4ccce84dd1c9cea58681075fc1cf30a4b03ad0ca0107890006906b701801b090a5a428351710a0c41eeb135311c90f4446c0618818640fc0a4b83a81e23073941b3006bf41ce91c3067b9106cd029b6686849941cb1284f43b18ca0101a0697819c713347043b06180a0eca8380418610a4ac1e2006cb41ce607ba0282e0a598283216e4690f90e7073881b33061944b81dfa06ba923304535003b2550106df43b150a011a506cd4055a0632428ab264072cc1aaa081b30061884ac1ae73c1c6d429004070d01e4684006451806107b8c28a907badc42f0a2b46d46c42f029c623d10183c0a4981dfb141af5089881c3307dfc1cb11a006aa01e0006042a23ddc97519041b2a46417c06cac1d81aa601516216123f42800181d3d00c183c06ca84941ae10719c1ee742b1b106cb022391a406c8028c1df706c901cbd2508cb23a06cb918804ce70f07b990a869c4cc03190d411a206bf86bc2841ebd5828a70b61ab0a28c02a59581241f20975c63b041b2612106af43a150a0106c9c03a1d5012a7060f428fc (cond (Nat.blt j 40) 0x165be5fe01aa906d987dc7c419fe001d073bd227171071c45b06d81cbb072e41cbd233060b41822187b04bd6bc413c72385a961a041ab81f5162062f10a144281001f41c01ec1b41c44072e8182a0c4b018e15ac072d81aaa0a58cb072e018e806f885b4ebc28b61bf06dd01ebc081f2406d8828ac1f3067d41a211316f5001c01e81bc1e41ec58cec41ebb283072dc18e706f84ee488c5fceb828b51681b20a1844a8006a07806f07a08ee059c8f5e22e07290187113c22406da01aa306a9428a016207c891b0006907a06a06b077206f01b7107c99d163428142078c41ae306cf81aa50728c197306efc5d01b6306b901abe0e007abdff06cc186e1381f0001a01e01e41d8218187506d8c4f81afa1c6ec1b7007c945890a11fc5f9c0a4f4293b06bac187c1e822a441b39732061fc1bbe42a16306bc8006707707806807514187406d884f41af9186e81b6f07c9058509d1f85e05f5b06da4ff05885ec1af1081e2f0a4f0293a06ba81870075d479d073106ce10a4187e001981dc1d01a051b906db81f2316042507eb84d47b41b6817106d80186b09a06b801b3b7f906b841ca00bd065c000730760c187206d804ec1af713f106e01b6d2297aebb2568106d881b60069fc1b3e06d985bc0074086d81b6b641b3c06216406d9400620720730630705828b807bc8407bc05dc59428a4 0x400830a68800c46c19fc00418f06384010e063880141c3d0052280061b80051bf0050ac2b60040b700eba95040087fc038a1500b12cf06ffc323c1b107c846d018b9067c4297643a062b1db4884032a0c8147e07ce800b20a5381ba91f40eba748051e01c301ad0080b0302b429061a8070b4aa41ba11f01ac1f21f406298407b9dfbc1b2c075bc5d41b7a0cab91dcaa81b787befd65319045d40282b860a20ab06dfc7c818a4070ac7b8207b941b2a17306de0699fb41d6d071f41f6f0ec1740050ad242a830a1070a81b7e1fa1ef1a906d06294296f067a89a41af1dc97319041ff14732aa00407f3e800406fdc00c29b000222f0031a200223b002941d41e4288c072f8f888b05c46a05d81d6c071d829231a4181e3c07690296700ba436043241f2b06da6a0f24ac10a2c828a81f31fe068841aab06a955a41a2477a071f81aa8002881c81fc1d890c1e390a5801db90a5902966401cbd063b41be71723b40a2ecefc5b81cbb1e406de469c4f44f81a7672c062941db3077a4283b16a13a0a5cc3b294e01))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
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
