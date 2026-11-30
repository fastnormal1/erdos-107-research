import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,true)],[(2750,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113d00edcb404013b00edca604013900edca40405c03b6e88100500edb920404403b6a5c101e4403aea54101c00dba91040684b0032ea54100700edb820402003b6a1c100e00eca850401211403aea1410023000fe00000af0403aea0c1003ec036ea041003e43f0032ea1410021800f60f900cba830400b700ea9840400b500ca9840400b30f000ba9840400ef00da8700400ed00ca8700400eb00ba8700400a000d987504007e0e700a98710403403e6194100b00d9865040240326184100700a98610400b300c87650400b100a87610400af07000987650400ad06e00987630400b400ba8530400b300a87520400680098757040066009875504007e00b765404007c00b765204007a00b765004007800a765404007600a76500400a300a87440400a100a8742040580261d1c10140098745040480261d0c1001bc021d91c1001b4021d9141001ac021d90c10019001d951010018801d95081001bc02a1cc810040098735040000001f040261ccc101e008763704070021d8d4101a008763304006100ba823040000003f0402a6098101d00a87240406c02a1c88100f008762704034021d894100b00876230401001d949810000000bc100765240403802a1c48100000003c100876130402402a1c0810040042102040000006f0400c8408100000027c1000008f040000005f04000013c1 (cond (Nat.blt j 2) 0x49dc3b72d201009d43b71d201009cc3b715201008c02a615201009b02a1d5201008ec2dd95201008e429d95201004b49a43b72ce010099c3b71ce01004a03b6dce010098c3b718e01009843b714e01004883b6d4e01007f02a614e01008e02a1d4e010089c2dd94e010089429d94e01003e03b6d0e01007c82a610e01005a02a5d0e01008b02a1d0e01007ec1d950e01003b83b6dca01007a02a614a01008902a1d4a01007cc2dd94a01007c429d94a01003903b6d0a01006f82a610a01004d02a5d0a01007e02a1d0a010079c1d950a01007d02a1cca010078c1d94ca01007841d950601007b82a1cc601006f41d94c601006ec2dd94201006e429d94201007982a1d0201006982a60c201007882a1cc201006c41d94c201006f82a1c8201006b41d948201006ac1d944201006d42e484201006cc2a484201006c42a084201006bc2dc84201006b429c84201006ac21c84201006a42d8842010069c2588420100694218842010068c1d884201006842d484201005fc29484201005f421484201005ec1d484201005e42d084201005dc29084201005d425084201005cc1d084201005c419084201005bc15084201005b42cc84201005ac28c84201005a424c842010059c20c84201005941cc842010058c18c842010058414c84201004fc10c8420100454010190010b0033000950000001fc1 0x100bc36619064100df0cf661d9064100cee61d5064100baa61950641003d7fb64c641003cffb60c64100ccfe61cc64100cc7661cc641003b7fb58c64100afbe618c64100af36618c64100da0ca661d8c64100c9e61d4c64100ada6194c64100387fb50c64100c8661d0c64100ac26190c641002effb648641009d0d9b2ea48641002dffb60864100d8b2e9c864100bd7e61c864100bcf661c8641002bffb58864100a83e6188641009fb6618864100ca8bae61d8864100ba661d48641009e2619486410028ffb50864100b8e61d08641009ca61908641001f7fb4c864100af661cc8641009b2618c8641001dffb65824100bd8adfe61d8241001cffb654241001c7fb65024100bc0ac661d90241001b7fb64c24100ab7661cc241001a7fb58c241008eb6618c24100b98a9e61d8c2410018ffb54c24100187fb4c824100a8661cc824101dfed91090401f62e8cba910904067fb584241008abe6184241008a36618424100ad09d661d84241011fed5109040222986510904037fb504241009b661d04241007f261904241007fed310904026798731090401f698631090401732af0fedcb80401712ad0edcb780402ab0edca7804016d2a90edcb680402a70edca680401692a50edcb580402a30edca580402a10edc7580401620edb75804026b0eb76580402690da76580402670ba765804013b)) (cond (Nat.blt j 4) 0x48c7fb615241011c7e61d5241011bf661d5241008affb59524100ff3e619524100feb6619524100897fb69ce410088ffb658e4100887fb618e41012a52b32ea18e41012ab2e9d8e41011f3721d8e41011e90efe61d8e41011e10e7661d8e41007d7fb654e41010d7e61d4e41010cf661d4e41007bffb594e4100f8366194e41007affb650e41010afe61d0e41010a7661d0e4100797fb590e4100edbe6190e4100ed366190e410118108661d90e4100ec261950e4100c9c6effb6a4a41006e7fb69ca41006dffb658a41006d7fb618a41010f51832ea18a41010c8fcfe61d8a41010c0fc7661d8a41006b7fb654a4100fb7e61d4a4100faf661d4a410069ffb594a4100de366194a410068ffb650a4100f8fe61d0a4100f87661d0a41005f7fb590a4100dbb66190a4100fe8eee61d90a4100ee661d50a4100da261950a41005cffb68ca41005c7fb64ca4100ec7e61cca4100ebf661cca41005affb58ca4100cf3e618ca4100fa0ea661d8ca4100e9e61d4ca4100cda6194ca4100587fb50ca4100e8661d0ca4100cc26190ca41004effb658641004e7fb61864100f84f932ea1864100f8b2e9d864100ed3721d864100ec8dcfe61d864100ec0dc7661d8641004b7fb654641004affb59464100bf3e619464100beb6619464100497fb6506410048ffb61064100487fb59064100bcbe6190641 (cond (Nat.blt j 5) 0x1875961b0405a5874961b0405a3873961b0405a1872961b040530864951b04057d872951b04052c862951b0405b8579876941b040528865941b040526864941b040573873941b040522863941b04056f872941b0404fe862941b0405aa56b876931b0404fa865931b0404f8864931b0404f6863931b040563872931b0404f2862931b0404f0865921b0404ee864921b04053b873921b0404ea863921b040537872921b04056f437651a04056d427651a04056b327651a04052f874960b04052d873960b04052b872960b0404ba861960b0404b8861940b0404b6865930b0404b4862930b0404b2861930b0404ff875910b0404ae865910b0404ac864910b0404f9873910b0404a8863910b0404f5872910b0404a4862910b0405374f1879210a040535739210a040533639210a040525327650a04052f547210a04052d537210a04052b437210a040529546210a040527536210a040525436210a040523435210a040521325210a0403e3277feda9690403e2275feda869040273feda769040466271fed97690404f026ffed87690404ee4afed987690404ec4addc987690403b6269feda859040267fed9659040265fed8659040263feda749040261fed964904023ffed86490404e74eacba86490404e8cba76490404badc876490404b8479f9876490404b6477d987649040233fed9549040 0x147fb75c92b0404a1b65c92b04047bb74c92b0404a1b54c92b040477b73c92b04047db53c92b0404a9b43c92b040471b75c62b0406fabac982a040475b5c982a0404a1b4c982a0404adb3c982a0404abb3ca72a04047bb4c972a0404a7b3c972a040469b5c872a040475b4c872a0404a1b3c872a04043bb7ca62a040461b5ca62a04046db4ca62a040479b3ca62a040433b7c962a040467b4c962a04042fb7c862a040435b5c862a040461b4c862a04046db3c862a04043db4c762a040469b3c762a040467b3ca52a040421b7c852a040435b4c852a040461b3c852a040431b4c752a04043db3c752a0403f7b7c652a04042bb4c652a040437b3c652a0403f9b5ca42a0403efb7c842a0403f5b5c842a0403f3b5c742a04042db3c742a0403e7b7c642a0403edb5c642a040427b3c642a0403e1b7c542a040423b3c542a0403bdb7c832a0403e3b5c732a0403efb4c732a0403b7b7c632a0403bdb5c632a04057643a972a04063a54a872a04063853a872a04063643a872a0405eb875962b0405e9874962b0405e7873962b0405e5874952b0405e3873952b0406205e1876942b0405bf875942b0405bd873942b0405fa5bb876932b0405b9874932b0405b7879632a0405b5879432a0405ed437652a0405f94bdba8d91b0405af987d41b0403a3b42c91b040373b52c61b04052c32a971a0405a7))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100183ebac874a0405b9b5c874a0405afb7ca64a0405b5b5ca64a040060daeb259281016a6df259281016bed725928101696df219281016aed7219281016a6d71d9281015fedf255281015f6df21528100182475a874a0407b9875964b0407b7879654a0407fd6e1ba8d93b0406bfba7d93b0406bdba6d93b0407ee876d93b0407f56b9ba8d63b0406b7ba7d63b0407a9987d63b0407a7987d53b0407ed6b1ba8d43b0407a3987d43b040732986d43b04053fb74c93b040561b64c93b0407e6ba7c63b0407e17e4ba8c43b0407e2ba7c43b04053db5c973a040569b4c973a040539b5c873a040565b4c873a0407b8bac963a04052bb7c963a040531b5c963a04053db4c963a040525b7c863a04052bb5c863a040537b4c863a040535b4c753a0404fdb7c943a040523b5c943a0404f9b7c843a0407a054a873a040735875963b040733874963b040770731876953b04072f874953b0406be864953b04076a72b876943b040729875943b0406b8865943b040725879653a040723879643a040721879543a0406b0869543a040737547653a040763627ba8d92b040625ba7d92b040623ba5d92b040621ba4d92b04066c5ffba9d62b0407395fdba8d62b0405fbba7d62b0406ed987d62b0405f7ba5d62b0405f5ba4d62b0406605f3ba9d42b0406e5987d42b0404a3b76c92b04072cba5c92b040 (cond (Nat.blt j 8) 0x1987f65b0400658c1867ba8ed5b040065941865baedc5a0400618eebb61681001861baed65a040064edffeea3656c101ff6e9f656c10018ef987d95b0407f9ba6d95b04006191fdeea7596c10019317f5ba8d65b0407f3ba7d65b0400639661f596c101fbeeb65d68101fb6eb61d68101faeeb65968101fa6eb6196810019230649aea3256c1001924ba7c95b0400648ae9b216c1001920ba7c65b040063faeb261681019c6df2616810018fabac975a040063e2eb21d681019aedf21d6810018f4bac965a040667b7c965a040063c2eb2196810198edf2196810018bb063b2eb1d96810018b97f8a9b765a040062dc18e5a8b765a0400638eea3f52c1018dfb5bf52c1018d7b63e52c1001875987f94b040631ed9f64b04062fed8f64b040061be61fd92c1018afb67d52c100186b987f54b040062c5ed6ea3b52c101ecee9fb52c1001865987ed4b040062adebeea3a52c101eb6ebb592810018a776bba8d94b040769ba7d94b040767ba6d94b040061e21db652c101ec1d8eea7592c100187d761ba8d64b04073fba7d64b040060c661f592c101ceee97592c100182d987d54b040737bad974a040735bad964a040733bad864a0405e5b76c94b0405e3b75c94b040061b2e971d2c1016fedd7192c1001868bac984a0405e3b5c984a0405e1b5ca74a0400618aeb25d281016f6d725d281 0x59de60b506c1982d51b0660b586c141da84803f0182a527610a042a148201985d62b043fa6160112e0fba5480695318ac1a5c984a0418b5984d62b045009874104182b0668909d842810a842080405e8061f1ba0193900d9743065d358ac12c18281720003b5954166876206190006b5e3061ddb9c1934062ac18a7d975429057c9d2a18a817af7ef0fba748055f83b365d0ca41069062dc19727e5d6532190429d4ca01014d9cf9ba01d90420100d7423059a1ff05e80063d7aff72a810023c0093e80067c418fe063c6ebb726810018ae761edaf98b040067a418edebaf98b0400679eebfb22810019e90679418e9baedc8a0400678c18e7baed98a0400678418e5baec98a0400678c18e3baedc7a04006386ebb65e810018bfbaed87a040062f6ebb21e8101cb7b67f5ac101cafb63e5ac10018e4062deea7b5ac10019b1062d6ea3b5ac10018b3ba7ed6b040063e325fb5ac10019a2c87ed6b0400668018a9b87ed6b040065f8193f987ed6b040066a418a9baedc6a0400669edfb71a810018a5baed86a0400628eebb21a81001974064d661f71ac100197b060feea365ac100183dba7d96b040065bb21f65ac1001975065e2ea325ac1001976ba7c96b040062f01869b97c96b040065981877b87c96b040065c2e9f21ac101b87b63e56c101affb6bd96c101af7b67d96c10018fd)) (cond (Nat.blt j 10) 0x17a007212e1281240fe9848042b01c83fa60e014819200a5181962064f952a18a816a90b90ab0629c2e85d46ec48c2dc025d5141068ac187e061a818660075432058d75950ca410ba065b82e400bf675064a5de43f4d1210679b66108641341bc9b8e2c1aa9065a81966065914ea18a8173a862a0660f50ac10fba53804294c42010fba73805de85a86c365d4c6410f71f7061bc1a20060fc29d082015ee4829d50a01002d019bb0f666a063f9db83c802a1890100a84200418c98b65d08641062a48ad8bc7dc19be40021908c1d96421904035908c100a8644042a190e0126876e07ad6432190403b551410a74328044d725bb56c11e82782c19e575a864a045a41d50ca01d6542090766150e410a854280400a20be0e0638063b1cf16c819af0a76428042a190a010a96428042fdb9d88c3ee9d60100fba74041e41d90ca0175a862a043edd4a017b2d5432190418ebc96ed4b04183e1785b6d965219042a194a0101ee41d940a162b062fd694197c72b4c3fa60a01a3c982a0693260a81a5c982a04da418f30639c3ee90a01062f83ee882011f9a2c980a0477dd061980350854198d410a04798788035508c1ed64109041864527641a0568c183512b016d99f94060f8182a066d509d8c681432761b05af82a10ca01984d63b0407a706400fed95041b97e018ac6f82f8061f82d0037188c1 (cond (Nat.blt j 11) 0x1066b1fb14a0025084c100a2c1a6bec8f96b04596dfb20a810feb748043fadd6014282e0066d82de5950864154a863a042e950a01019f05c82a18ca01f96321904013649141dadbac69c197f39fac3d4fac19711419b3066ac3f8fcc3903ee902010f60f700a540204494183f1f5547610a0418b6004c9b9c197b7e73e7065b59841a38102848064a43c8a9c2fddd5ac48fc19b3327641a042d7f50c8641064acccc012f76406491689da07c04062c83e0ae1509d86c10be00a542204012c06485b8419757e13e10659dd843d83dc3901a78066b43e42e43e03b81837001a310fa07a1250648803b5914127f004a5af819727e20feca28043fb28e010feca48043fb296017c03fb25810feca780458061620f90a50fba718041aa9f2612810f6a7c985a041ae1a7c983a0419784f6060003f9acc19677b713b06b064e458c029d8901064f1ec0a066a819a8065f90ea18a817c2a68ee1ca81a3c872a043ee90e017c2e727ee8e8113b2a1a4b872a047a83fb20e01065ac03260c015800f36230a7643804029d9101133727067e0342a761a042848d8a801981801a018e866e003bc3c5c9429d8420132a761a043ee8ca01067e58e829d8ca01d96321904c9372584241062941a3212712b67f064cde8c1ab20659c70b10a54108045e8781d52586c10e0061ac3858ec0060a83982943c99f01930 0x1a7d954a054d81d9082010b754280550a442c1985420907e5508641063ee9f615281862d91b049d6dfb61a81007e402e1d44106ca41b35064a97d8183400431030418251f10b73108043b698e010eda72805cea14681301a710b7320804010c8441325410a0418ac060c82dd50e019543219050c9442c1a6d954a0418f8dc85109042e990a0172a651a04abc0067c9ce994a8173a852a0402e994c1852910b042e990e0106386993646c1006dc1ae80a9632805fb1b985c4197a06ca4cc0cb36610ca4113d12b065ec4a82a590e010e36f27fc77e0a86538042914c9906c100965350419ad062aced4ebce0a37b57ab1302bd13a1f13ef2b10ba73080402d4c9010b75328069f258e81067e5d6a10e810ca75280458c006b8c6a90009763704b1b506ad81ab07bf0e000d97330458c0190c84107100d743404196a065a049ceb00365d1c12ff432d41b041d9ea3650c864107a122c86ed4b061b250e811a9ec9fd4b040068c06846a4037218c106700eda8504010c8541004321305af5800dc963053c86d94b043ba590c8641338432651b07721946410a8654805950c86410096545048ec02d50d010ba5438042be9765928100b5424043b694a010eda5380419b952a861a042c3721842410b53208050c9842c1005c803b651417a77eb632941b0721b50ec13c016edc862190721b64ac1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x428d8ca442c10a401cecbcc2e9d52010075422041c058c4a419b37274419a5a75d91b04027d06ed01bb276f00dc97305bc019644c19680629018b40097613054732961b04cd88cc025d0d414ab0ba4328050a02d0c820100b4324069365ce810b54328041ae60eda428053850aa14681165164542861b0419f3067c59be146582c1327510a04006e8d9a9d91b881bbba74d93b069f661281007432204d4390f63003b65941064d8187276c7a2062b0025d8441009861304c90ee14c9d86c1532861b042a150e01067ec19f9854961b050c01d504201841960b04caa1068100ac851b30e7008ff72594641ed9651904ad69f6592811af0e3001b7026351312a066cd55819250648d70076312041baf79d8002190d41dc8641904197263e668061f0021d0d41ed96419040190c4810064322051d8186a061c88d82e9d0e0106b4818f7681b819f71c3a14dd90a810ba7538069f6596815a594c8641327541a041e8187a00c9d90281327410a05ad69d3646c1064c0006d808c42e9cca0167c063c019a000a76350401d8c8810ba73180401cc844106df4025d90c1061adcc5cbdcb5ca48b48950ddc943b69ce011c18f4061818e18b82ed8c14981b81a6c07006f2e80b70ba532804c9d84281a5d963a059f42c02c8006ccc898026190c16ff273525633625060ec18330a3a76d94b069d7652c1 (cond (Nat.blt j 14) 0x492b45682b50a74a4001bfed97321905db019341641600074320042b418bb07f103069e418693b7007532204bb4006fe01c0407100bccbc84f01c2354a963a048bc2801b6f47d4a32aa33300bc4bc019260ba5408046dc6f878c1b635eb07c2b2523067eccc402f80e9764066e03b03b41a6806ee01bae06ea1fa9ef8bc9f81f902d898c1922064a819a000dca730403721cc1344e97d0369d0e0147906cfca981e94ed5321ce81069ab1769ce81202a14ca01007532005d714ca810087537040329d581069a032950a011b70018f607ef653219041a7936b001c2f18fe01e3d90c864100b801bf52e80a67b20657b60b90b81af068e02e82f029c018c8441065e5ccc2f002e9cd010bd381c2b07300a7435041cc1fc1f92ac1d019a9063945a018f5063fc026180c17326e06bc06337842cc87d64b056fc0365cd014ea07606c9080b0079541860b054aa106810ab16900a7541069d7592c1a5d973a050ac2942d54c9d02c1002e8c820116706500ae5c9419790ac068a402e9d10107e0ba74280401d90c0107848c90c8138918876a0132267135066f8b00641030458c19b30b541080458401508441065a43dc4d41f44d8dc42d50c201138437620a044e1cec4ec7ac02b02fe43c4be068801bab493541afa4f60eda54804775b874a054b802e9d58116b177066d69db646c1532610b0419a9 0x462f406bf4eb4196373b060f418375291e6377061ccfe429d50e0152606bc14c9d06c1432961b0418e806df819ec5ee06dd9cf0182673a5ba2ac07807e46a63c43006e884e07a5d943a047a0033633e6c18e606df0dc819ea5ec06dd01c69060f84c0ea018242b9062d12912a02a50ca012ab4c182706884193d061d42e9ce569c1b6506cf41b2b44506cbdcddeb472001d0c0416384e80ab06dfa95358ec152a731a0478c03a3064e418237ff0b50b84ab009743704032f33736b071884a4e84186f060842d018bf06dd419e35e506db4193773306cfc18372b2062b5284a956841b252c182b067edff5cc56bce0628cfb721f58ec16344e006e802dd0a9cc6810bb181aaf57d0a7531807d94c4241531960b04ec293654e8101509cc6c10087545047b0ff80067fc197b729630a04af18901b7600c88cfc8070d8182b2a60628418b306da419b75b906d856dc1b3d064c43f4cb4ccc19b547706be4bc871419774ff0a7310804197800ed635041a3d982d31b057e8ae01b7200bf81b2b06be457732019f9064dcefceec1ab506a842e4e58fc661758ec100bf1ac41b792b42b54a7065cc2a93e55ac02fb069d03e05ac3d43d838c3e401d8c0810f60678ddbdd0f31ea31c325070981c20064bc19b3066b48c04072b01b350ccdc1933064f419f53bb46f46b070d81a7d06af402e9d5012b3)) (cond (Nat.blt j 16) 0x10e006da91e1a912c92d891a006fa8e881a88cc8c40070bc1cb43a70087327040210c8c1221069941cac00dba7304fc0ee8186c069a019a4061f818783b2432960b044d0798bed5a7f59086410ba225062c83812b10e19fa1f650e8106006f8cead5948b12b41b6347122a0075321045e297610e8101707b3a00728418e24019ea065b01d4029cc90106ecc1a27086f4aa87a8aa4fd40373570064a01bbc068b0b801bae0628818e02f7063d82a1906010819e9066d41cd39c1aaf06da41d0cad9b41be5015b819e60628018be071f4ec09f829d8c60127ffd63109040358c4c1d96310904b901aaa063a8706bc0367452206f803ec19d529d8e8100dab21fb4ec187c963a04dc3b27f5ac1001b22072bc18ba42836033f00d94dc418fb06ebc19ff2b306e84edc18b3065ec1c72377073b41b6122f7bb07027cdc632190419a21ae1b20fc00c6535043b50d41c819ce94e8d5dd3cc9d83c03b81a7306ede9325ce8142a861a043b290a01070b0e902062d1088ce8ce4006b8d0e41c00065071ccdf0196e061a0b1e31e42f906c881b200cda92d08d419a200d4315048b95841b3900cf818c1c71065b092f706c80186637a3b0060b01830065981860060e838dcf94b018761e93fc154a81af418406ce08b439419a056e0097535052bc6b4ffc1ba713d52a741a042a07b40363060071b81969 (cond (Nat.blt j 17) 0x1071845ec70a763080424620bf1a306b980070fc1be157d4e30e41740ba4208045b259508241f654219052b91b81ab4064a03818e02fc2f403ef06ef41a63064bd5098c6c10bf168001c753ed075e81bb37c1b6b074b1506c8c1bf506ab41c41d680700a60ea06a38029d08013841721464ac0087631041ae1064ad8f41925392ec193b06232d875d94b0403e306384193b33700fa0906b0a10e516e0819286e4070a82bc8271001c3706f2f306bfc0190c8010076423041aa12eb33362f00963230419ae874d93b04fb4a894e693618e81163001be900874250401d08081070bc1d2806cf41ba5241ab5631063dd5098c2c1064b89f13f0994dc2610c4241526431a041938332069e190a4c6c1a5d864a041a202795a84403b906bbd4075981a79241d34701c82d8a541b734c1bb706dfcb2001d90d810097631041aad063e418f7629224006530104ec1acbb650ca41f943219052b02e94c20106fd53dc1e8ef48f12e5500ec82bc1ad5069c829cc820106b9d0c9cc6c106da8a073bc1b2e23306f074f41b760086525041b6122a1b9007631604add62ba06b9873fc6aa06fc01d462f92b306b8018b21f33a837e237086991f92997d87ec01a7a5d863a058ca502c126a069d43b61ca014ee008b08a03848b52dd19ce8c8bc8c88c003a8069a01caf137069b018a2067d867fc1eb56c073 0x4006c919f02d4c4201326410a041b7053a741a04006ef0bb02d81b6652a761a04006a990d87881866069c95f01836068f12a01c64077a4ea8507d6a606ae01e81f8190c42010a431080519019b62f93b0079140218c94106ab4d94043806a890c86f81832068e3721cc64107699784eb46e0199098c4281a4d963a041aa936106bdc6b0bd81d01b33465873d91b042ac0072ec1d32075810cc2d81af30b7641c6306acc18fd0ec074e84c02c01b6907b251fc18fb068cc196b064b4192746100d96270478c2a58c6013a90a96548042a594a010b800d652504035909410f84e357772b72937b071dc1c6f6770e30f406fec6ccad9d0a586c11c968007306d842b9f404729081c750f701c981c6c0f15b61af06fe01ba80ad0e31c2d8196c42410ace9761d281010a019684760f3546dc1afa001bf5063c5c8d6c56cc1c69586b03b82ccac17d69765d28106bd1d0a4c2c1001c702e200ba544043d5650afc6901b7d06ced28528cff46a41883cc3427531a059a8193a2e1181e40074e2614c42410eff9531090693614e8106b891e21f659681074001cfb06d801fc1abc0a000a9726041c2b069ec3e1084f06fa71d364ac106eb01d3906206cc0032e94415750c5072e41ca93f3063972b61d68112d06580fa003f706dd438cb881c61654d92b05bd11f819360e10c1ae800fd41b73074d01b2b))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4cb01b374a91684b51371fa06f9c9bc5073e45ec8d4336e0096435041e98883003b188c2e90c601008b8182f6e1c7d863a04da404a94a11a612c06da44b41cbf6418b706afd7a4fdc18a506aa53d4c9818e306bbc40f91624af1a04ced43073cc8b0182d6bfc73d91b047fc1ba60129c18a306a9d3ccecc18b506af579cfd41c25070e418a706ad54c41b2f4a1063841aeddc87219052b0a63063222722b132207e0d895931f659681109f401d4c8c11fa6e206eb0c43a761a04006d90187e06a889f03dc7e4d841ba00ed8748061cb646c100fcc021d51c156e33c001d2506cfc036e9d41b74d93b05b941b3506bdc2e4cf002dd08810b431080528d2a41c61b4d863a04006fd41aebc76d93b05518c428157117d54a732a041ce80c1b2e06bc0ed5a7c19f00c76428040077857f8fa08740075c11c41b310e10f50f412a16e00a9736041dff0eb00a762005d0a93108045941ab4061a18061e01ab8069b9db1da81aa44684ba072e01cb00eda628041beb15200a6420042842b57e07c4306b81707f0b5420804046a06ff14768072d0dc41b721e006fa01ab4464061901a6a3760f606cb06f0cd4c994a09889902fc784ca41b680e15c04694b506fed6a51bc01d0c8410e4070d8b3b336d06cd01aa8c76d94b054c9902c15aa47008b915888f8dc85001ab96b70a63108042c69b610e81569 (cond (Nat.blt j 20) 0x11af3763f506bb8dbc4ddad01af2071f81eaa2a2014ec1af5067a419e32a10e0071f4dc9acc6b804ee06e810a14e9d8a813a1565001c284ec066e07ddbe01e6a3ac073901e6c2ab00cba7104b8cde0cce9761ce81a5c873a041d2b372070bcdd01aeb362ca7d86b042b01bf0063b0dd8018c40c106bf48c8fb189c1ca106c9c29804e616917f1e34ec06e985a84d81cfc076063d018e606db818e206bf01af44e006b998995c94c81e27071e03b699601381f81cb3078b83310c0fa8d8c1bb107f5e1081b256290a006fed3bcaf4290284fc404bc075b07853a859c1ba4168073e81d018f206be818e006b914c04d0d07d2cfa41f97805f50bc1cb2078b6610c864133e071d4029cc88106da92f03b68ca0100dba3704037250c1063e46d902e906ef4182ccb646c14e806fc0c8cad843671a50748002d4c981060fdbff1f610e811295e2005f44f44a17840072a0ce41f71f659281073ec182b006d44ec1b7813c073b81a018b406ae14901c36063981aee5f806d812c818f206bf92f909b1d364ec13c1bed24706cac1896cc4068cd9cc8f020ea064074846fdfb4197106da4037433ea54d93b041cf733e17c001c32071e82190c6010f8546432a041dff073d01d2606db01824012a46b81b711350739c1844d018eb24024c40c106eb914ba062f81ae65f03fe06f9801d0c4c1062ac1aaf4fb 0x54b41cff067dcaa9ce5cd55ecab01b2d014b01cfe22f0087535041ca53232b92ed0748cc801ea93eb067d4ed02e94820126e005320204aa02a01b295776b50609c184ab81d7376f3f323d014a01cfa2b62ea07480bf41de8076e148819f0067d32b61d28106fb41b3106ebc1cb923243006094182323c6b3070ac1d71075a48dcbfcab06f41bbb79db4329082010728036950a01542760b040076ac1e22073ecbe01ba9129074cc1ba3073d41e2a1a008a4fd067ac1b2d0689d2d10a01cbd23b631013e86065b9ef81d660d6f81bb6232095b97801cb42ec00ac019fb067d41b316e50f25b73a41e000196c0c1ce223008abc19fa067d01b306e40f15b63a31bf015ac48c1cb12e9013d93f8037248c17b90758419e75b7875d92b05d4a586c15eb06bed5a404f2073c81e7a2b9234073b019e427707884a0ed87380472f10d5941af927872123d3613a2074ed4aa58681013dc1e753b7077f8442008ce8ff019f1067e58edc8c1be13a433f065b45b41d393a22f13a0013d834a7072c0ffd188dd48b88d21f6592815ff72106ee41af533d065a46d81d373a01b737e013d01bfc06bf018f872006ca8e858e0e88fe40078884077e8614df41ca5071c4ce0dd81b331b23793f843f372875d64b04de41ca006bc8a909c0000ba755041ce8079c0abc8a81df714337a081ca2071b8cd4dcc1b30)) (cond (Nat.blt j 22) 0x133a074b594e502c106a88ed00077dd5bd2077941de7077c41df3078bc1dff068d55a41b37068ef2b61ce81079bc1af800dba33049e00329cc01076b002e9cc01061ac1ced06fe41cef06fcd19d294187f07684f901aed0699d2dbe590ca41241d24081b240b2062f80561569068bc1e2956306bcc1da906fdc187d3e2068fcfac1a654e000ed865041b26068d09cc186806fc01d7c06ba01d7806fa01b01a2c077e01aec06da018fc076e031b6067f81cf606be17a01db01790714260628b297592c1001dee53d560068e01e2600dba53058bc18215e1076a45dbe61486414b8b7d852a041a6d00029d0cc1067e40369d1010da4308040078f54d88ec7dc1e651e1068a01e41d36074c0ccc1be4164075b81bbe06270980bb061c88855f87fa07688306cf81a32101902a594e0153726d272014f16a96a17e98b01cee32606fc09b00068941b3b2b72ba6ad224001de2532078e58074c8cbc1be0074b08f0029d094100a9746047f0b984f81d6806ee1c068886d51096901b382b42b76aa221014dcb074a4b94be41d2f07adcbd81a21073a44070fc1b3f0717656e30f72b92bc2ad77d32f2a927ba53d91b05cca442c1070cc053407398800ba536041d252e143d00ba322041d81d740f61c0150c8012e35202fb7f5072ff21f596c100ba54605cf4ac0aacac84cc1d79a4d873a050d4ad00525 (cond (Nat.blt j 23) 0x1079a369908641071fc02a5918152da7d864a05de42a50420147406fd93e819c1ef72f20b600c853004e9c1d6752f00b754404dd0610a4601afc86d95b041ab1072941a590e542c1001d7736f865d94b041800985421904db4193606ee3153646c1063072d590e442c1001e3d060f654309065950c241631b7d965a04ec41b36543962b040078e01de66c1e3006e90ab81e3407dc41f6f078881b725a2081c30060d080169c1eb6069e4cb01dbf067bc1a3f068f402a589014f91217b87b606cc8025884c1135074dd9b5d964a041a6a0b7430804be819f3543621b0419e842c016856a41cf9077d41df9077f41dbd0ada74d92b041830a76d92b04186b36d0779c1a3f065c4bd86543762b05288bfd0ea9d764ac1077b402dd4901070e99f80076e41e2706cb41de3070c539d1fc1f29076cc1c230609c3077cc1def56f060acda42e90c201068e805a107ab81e2306cac1de1070bd2ec1db94e507c9c1db10708721f64ac11c1db6060901db407a9c1df60789001d084c100b742404832d069e01a723e10098653045bbb590ca4100a8654043001d2866a068c07a0057907ac01b295f9077846a964ed062e7217592c1001dff57706c841db7070952ec1efd0769c1bf7077b418ab069ec1e7800dba77041df8077eadf65928133e59086414bf33bc86d54b04fc4cec01d4c081543d92b041c3b 0x41902a418ac00c8730043b21ce01075d82801e661c1f7907ddcff108c1b20070f01bbeb7d962a041a35fe96219054f819380abfec864904c067843fb1ce015a3079a81966c7e965a04c017dc1ea85f8620078d01e36062901d7007a00b7624041e3f07df41e7b6d8076941fe007a8448c18e71bf0788c1f57ec2a81e7d30d062841e310700a1701e75063cc1ea32e0a5906812a45f0537641a041af7076acf94f981f34079079941e87072cc196314192b068b419ff070cc025040c1070ab197652c1073e4fe81df1077ad084ffe615042414213ff674017e429f721952410a8076d005f75786f1652941b051d01c2c001e7d5ed5f507ed81e770f9062f46d41df90735f10a0079cedcf64ac10feb738041e29061dc1e2b0740789c1901d41d90079a41e772c1d2533f53e4dead1fd90f64ac153a861a06dfb59281077073c81f270e63b856006c4c1e38141d91c9c3a4079064c214a586c1852d61b041beeb7ed85a041e57f429005ec073f9e90026194413c1abf072cc1dd906542c1017a41f6707994500c8630041d6e077f8186c077b1906a141dfc078f81e6a0d4fcfa0ebc19623a90679819f03b0c64d91b041bf506ff418cf941ce53e606437d3e96e1076dc1c2b001e6e5e6077f0186a074d81801e26077f819c1e62c83d92b041df9077a5606706800a7424041eeb06f078e81e66))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1001eac0054213053c400086545041cfd0788c1b27001eee63e66612907af01ee0070c01f6d65407f901ee206cc0f8c1960241ce60a207f077b01801de80f843d0f107b901cc1ee807880029d0c01241965073b41a61069959841c65071cc1cc75b04e3181cff0748419b9c7d954a043076d0eb82f91841ea40b764380518d0a81df142b07de82fd0f81eab73d073e419ad069078cd19d1951981d614681e46bd16b001eb807b91ab9e881df456753a742a0491fb739065e4abc1cf306bf4007ac81eb0070882e5595099ab0063763f07aec1eb506ca4ef019390097213041cbe07a601de007989507ae01c2807d94c077e321f652c1064f41a39070f4707eec1ebf07b841c3b06bec2a03d01d3b1be16566dc7d864a05ec81f019b053b422073dae9fe5ac116e07abc1ea5077b539695364ac10086535071f6196816f8065e92f8406be05073b00077c41ead07ae436590e013f317e06bd0ff019aa1696a2073c13801db407a812f52e86c9bd019784bc0075433041af50087544041ce8018cc1afd00d9746041c6800d943704035d0cc1068f81dea064c19f8db81b2a00d6433051c800f107ab81c2200a7630042fd0e50901e3107fb8c901f801d0844100743170401d0c0810c1caa4e0078e803650901062fd2e41ce1001d6207ac01f37628078f01e3e079802cd6f41e7e07a901eaa (cond (Nat.blt j 26) 0x47184a01e271a3125950c641475450941b6c6f812b43a762a040078a14b1bd81d604720075212044940294b85f9de0067f07bf41b71424066841a81d271ab065ac192907cad50ea0ac154a762a0695324ac15b83f3077a8fd1906cb8197a07689a019eda8c1f2707be41b6d420065f41981d2307c8c1c773ee0b20a19069c196d22b34e069b41c7f07c94f074d491b652d1c400a543004207099bc019a2060b08904854a49e83b488c1da0001f2500543250401d50c0107c84f753962b049e5ce14f0067507eb19f41ef306d9cfe81977060073f55064074cd3fcb539081c7d3fb069e559c197d077dc5b8007bc81f201f873a067814881d300f7077d8067367b0a0f01eff07bc41b653f8065d5e073ec5fc196522307bec1c6f1461c1d2d071dc1fe8069948da74319041fa1077a8f8c30f943a962a055d41bfd52d2c183344fa01d2f0f44fb3f2535462019c01fa76780a0e41efc07bb81b623f5065c9b073e05f0196222007be01c6c0076437050dd906810064211041d273e00a4071c41fe2068fc01d0c94107dec1ef63e4353d803595141101bf7071cd4ea58a81743962b04fbc1a6d4fb065c49b05881fa4077acdc14ed4bc0077801ee607bd0252c43972e3e90eb53a4f63e55a4075b81afa019bdaf5fec196f1f1225a5c874a0401d080c1076cc1af5ca7d96b041d6a0658a9cb646c1 0x41d681ec066b83d81f6a066c0aa21cf64ac16e14be069f41c6b73106a841c7577106a9c1c7f07cf41f6b6f1201e3752e074f45841b6b4af07c9c1de51634b04e507cbc39654329041e625684ed12a4ec067e806e54794f7c85d94b043e01a24852d91b04006ef9bc98b45e40072dd2a03b61d601075f05b4481bc006b66b76bf1a207cd419b307cec1f6107d8c1ee31714b6341c6772f7296f307bf772588641072f81bb806ec81d6a065ab20f58ac107bbc2dc3820a594681078f81cf6073b01824770101e760b30a0941a7006288fe81f2c066f210a586c106add4ea10a8107bc01eee1610f707fc41a6c07c884dc3b049819fa46e16301ac5db4286a06e8d0d81f3d069060ac1861101ab506dc44e10a10ea14a81133543862b041e31078bc1a690e907bfc06b6065801ee6074d81ba007cb01f3807ce81a64066d958003721c411a65695358ac1079d81e2e1b712f53a01aadacc5d81f330729c29c5952fd2a81f2906df50c019ad07cbc1f370a1d01fba0a6076074cc6dc3bc197d0ad0799c8ec1e3506e069f4ff81afba65d92b0402a195813c1f2507bf41efb065d41939105460070d41cb10738552a58a8106ab019b0b4d872a046801e71078a46c84a94d40075804a01b6c078b0ff449406a56ad6fb07cc41a7707ca41f2306ddd0a819a7070074b43a429c1e2f0a1b86c41977235)) (cond (Nat.blt j 28) 0x4076edc96319040774dc86319040768fec92190407680b301dbf7210864101d97724c864101d8f7254c24101cfffb24424101d9d7cc0766dc84109040079f9be4007fa96f4007fb403b6dc81001fe81eb01cdd2f0073600dc9650407345b9001e7b00cb9610400a09c032a58c101cdc0372194101cd56b80079d0032e184100283f009865504072800dc94704072627001cb4037211c101cac037210c100283600986450400a0d148c06fe00dc9330400a08c02a5cc8100282f00986330406f822401bfc037208c100282a00986230406f300dc91304007ce5d8c1f7b07df5d948b01eab06f5a3073c45e0bc43729f965319041f5ed81bb857e001f6d07dec381edc1a3b57d17206edc1e71076ac06ee0a2dc1f7a1fa067809f8197876007de01eb0145c846fc060d9d8829d0c20107a9c2fc1ced51ed42076bc1f690b6066e41a01c55ec1bb52c1e73001f7607a981cec7b407da81f78069a02d02e4d881cf206ec17e41da62ae068b000798d2e52ed3c05b12c01f634c06ea07de85f4197473c00dc953041f6707dd428a40097522041f38068d028251c6112d82e9d4a014ac4ed39486df6196810a09c1da4730068e03d006f37b1c75d94b04eac007dbc2dc19864b40704646f1001eba07a981e68985432905cd52bc5893a13b81f394ed76301b81ba06ac1f66281cb46e40a2a4efc1b2a (cond (Nat.blt j 29) 0x109a841f79735736062dc01818200a3ecb8428a207ee1fb029635670cc066981832076a8283e07ab81e2a0a1d019e02794fd6a4a5c974a05cc55b1a941b370c283f07c8daa0011ff81da80a0f01e282bf0a1c81cc28a007aa01aa806ab0282e06eb1ed49ec1efe437610a0400a0a89b81aa426d07a98182c00af02879077b429ba4f00a1bc28770a1ec287d13b06ecc1baf077941bb907c070ec1da7075f5fd5fcc1db1079e418a30618d7c03e81a7b13306b8c1ae106afc282b3a13b9227132079f43ec4906981df506f8dd0f20ac15630668819a407db05ac4801f6863f071f01ef6102571273567072c06a85c93dd9f80273a7d865a04283e07ab000a0d4183f0a1dc28795fb073ac4d1cbd9dd9e59fd6f818b33ed56e67b27001fa929007e9060ac07f20618007e7ec9fd5b0407e573e01fb88c807e4062dc07e3062e007ebdc8f94b0407bf76801fa199807e727001f9b2365528101eec196401ee8196501ee325bb4ec101f8321b64ec101edb25764ec101ef321764ec101eeb21364ec101ee128c07b7c85d63b0407b5c84d63b0407b3c86d53b0407b166301ec323654e8101eb998c07adc85d62b0407a2069ec07a1069f807a9c84d91b0407a7c82d91b0407a5c86d31b0407a31ac01e8b72194e4101ddbfb250e4101dfb721cca4101df37218ca4101dcb7259064101dbbfb24c641 0x41fb95f5063b4bd96541905b801dac0a0e3f54c4241d953109041b21b254e810030a6cc00c4d800829af00be828bb0a2e5f060e4293a074f53076ac1df30669c28a748186b2880a4c21f259281061c0877e3dcede857f418a8079d01fe45fc060a018e487c965a076594ca41678075a0282ad95410907f5504241a7c954a0418400cb061918060c8c077b028a02f30a2981dbc0a1c01ee006d9028ae077f829330a2d08ac1b3007ae81ae80a1901ee82b36a506791def6590ca4100bc428b0581830076e8286e07af8906189da018600a7bd494a0768801d0c481065f419790a28c1b610a2c476701fffd64319041e2665de45062bb21bb56c106195ab41b2b07ad4ac82962076f418e30a1cdd8b661486415be06dab217b52c10028ea06099ba802ea0a1f41f8f060a41db30a19c1eb708183b76b0a0e5ef81d2d0ae7dfe41f3500e060a020778828760a5c41db20a198ba4287c07d07ac9bcc1ab27bd0a0e00341827076c42865078c4ba0287b07c0a28428a907efc407ac4a06ac660f58ac10610a0d828266667bd0084302041f252402e50a290a0609028ff07ef031a4d9753290430a295fbc1dad078b428773c1837066a418ef6a717d14287506cec6e0f94008b8c28a407ee81bea201822076b09ec1f7a062e01db4737060d81f7e00706084b8828a307ee41be9076d42964568101833))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x17f7077e80068078ac28bf07cbc1e6d0a3f41de306ebc1bb10a38428e9101ef1527631a04182e0a180286c076b01df2067b827fc0a0e9ac01db2065e000768dfe04077dc1a350019418c1e280a2f01f2c06eb828e6079a828fa069c01a7207ba0297f73c06ad077a96a707ce9af0a252dd90a0c6c1063f41a35068cd8802dd0ca0173774a863a041ded56a3fb5e307fcc1ce3064c41ead283219520100181e341e650a3d41a6b069b41a7107b8c297a0639c973700d632305e8c1f346b606ab01aa800ed4350403b54d416395f767f066a018f606a3e70a2fb660c424106095bd41a27068a40210c4c10b74318057d81de572e5623f307faf59508641064a00601e3d0a3b41dfb0a2bc1d75076cc2972062fc5b81ee1c86ed3b05aece07e89fa658b4c6c10779c1b797e40a2dd90b4c6c17fc066e0283a014078e428e9077dc28ab075c41daf0a5b818bb0a5d13e9de1ae1cadf981ebd07795f883064062941ef7078a4036588c1066d81b760a0e028b47fa013481dad062e41e370a39c296c4f877672907aec907cf429620a5c8029d8d01062e81a3e1e9f259281067f56c42e9d0201427630a04fec707efc01d50081063c90d96540905b941db10a0f47201cc900b062c81d680a5ac1e300a3813c5abdef41dbc4e87b907698296576f72207ad01d8c4201068ddea7659042410a2d151d8ca81 (cond (Nat.blt j 32) 0x490a4b10384881efa0a0b818e07a707fa869003f7290112606ea458e98b246c10fda62805bf02931652841b0428a40ba652806997652c1001efb079f41cf5072842925006dc1a22ca6d94b041b2321daa10a8106f901d8c82010a4858aa10681432910b044dc1fbd0028f207d981cec062e81ef46819fcb7ec86a05daa10e810b763280400a46018bc345075981f3a68297c064a84b5fd4293810c72706bb1c91b6e90eca7280428ed0739dcaa1868107bb85c83c5d9818230028419275418b9283b21c201075881f361297f10a4d0e1650ec87580540638429770a58c29290a4941e79079bc1c69071b418a106ddc1c7962e062c41e390798c3b69d2010eca74805db459c0364c941a75c93b059e8193b0e46f567b5e06fa0f6b7ec85a04008e07da43001dcc062c02f54f41de600b062bc18fd062e4d5f70943305428e10ee0739c1ef3005d818fc2818ae301c74077f03941823dc64219042190ca01067a0183c0fec878044a9cf028e70b007ca46a9fb428bb0a4b41a3d4ef642951b04feccd44c41eee07ad829a906a983a43bc2ec18a4074320805d9edfb212817285fd0feb72805d801fa30688c197b0ff7f673c761064a41c21c54d93b04006c06d063cc29a60779c1da9079c5c0a48418f5645343b21d2010ec8728041e3d07cac28f10a2d402dcc90132306ac81a346ed7e87fb 0x1065daddb64ec1b7d953a0418ad501c81ca81c59c1bf0068b0297a07fa01c78c65d93b0429259853209054ca442c1f953219071b614e810a0ac19a7733734003d81b01c3a075a01f7206bd8ea402dd498109a903b4297f7b307f9c1ae5003c41af2a75c92b05d698ca8175a832a042865832910b0729b64ec10a08c1c27a62d91b040070c4286f06ef440a58c19fd07ec5ef818ff00024c84c13750738c2961007bc1c2e707cc286c069e0187b06ee82960074f01fae074881f66063f01f2e1fb7ba7bb066a81b2006f881ab8069e82970061c41fbc079f81c761028f0c64d93b05c88193f06afdcd85904001c41f01920064a81f41d81a41f81a8286e0a99c1daa0a8d41f7e1ad06e8029300653d0381964687c4a1440a1a81bb8069d8293e061e41d3a07eb01d201a707d9018fa07cb01afe7b87b9066a01be0069e0296e061bc1fba079f1cd42d9082010a3b592a14e816ff16106af0035f7b40a3dc5d41d7b07fe402d6068e018ac28c0a4b81fa2074d018f607d801d8585e0a8d428760feb658041ebfb6ec84a04296c0b64328041fb3079cc2dd90a010020a5d44433600183b218e0107ed41ee50a5d42971063bc1eeb06ee428a33215c00bb064e03b21920107bbdcbc3b218a01301a2e1e30ec865804296f07ebddad0b41c03b210e014c1b2e1a00076326053354e90ca546c1)) (cond (Nat.blt j 34) 0x5bf937250bf6e30a0edbc02833060da9f658e8166907de1cea586810058130a4d019ec00b8726042af90f3065dc19e900b97260429a207fd100a0982dd882012c2aac06cf5b9c28e30a3bc29f70678c28730a1c41d3f1c1c040a6f4282f06cb5be0ca82827752a81b0428ec58ca73d91b042dd98c2833060bc182e004e81b3a00ba7660428bf26a0a7cdbc81c7506eac28310b50ba632804706a0a2b000eda648052a190aa46c1654a82b0429be004cc1b330a2e49902aa40e7065ac19b90a6ed6901d02bc1ee5079b69db24ec1a76d93b041c419630a294b06f0a9e9d690ca8106389007fe8d077c029a8072c8286444012f12c2660e30659c19b50a694297f0abe82af807bbc1d270c4070941c2306584193f0b40a3841b41b2d06cbc1dff0a2d453bf1872090a28ca2c18b53029b9341cb10a084180e0a18cf40012e12b0a7a03881966066d01c6e06307f909941be60622234029a40a5f82af90abdc1eee0749addb64ac100b6521041c2207080193e064f02c428be06a06ca81b2c077f028b20b7540804eee9db24ac176a432a05daa0ca810eda75804287b754a82b05d52a0ec1062af29364ec10a6b8150c8201072941ff55002d909010a0dadbb69281a42d91b0400fe4c7d029b907fd42d81b6d07fdc1cbb0718c1c48a01fe7075c41fe3074dccdc1f7b064bc1f6306ab6dfb69a81 (cond (Nat.blt j 35) 0x40250c0c1061d801508081061814990c281060f41f32642930b04380017c17e068901c42972068a81802b38132066d81a280610a78828340700a1981882a381880a2881e2e0739829fe07fe81de60b76108041e2f6690a6bc1e2b06aac29e7077b4025cc4c10a4b81fa60a1d1ddc02dd8d01a7b763a05dc1eec1b6a06da1cd44dc186d1385ad6fa005e0286f006320205ef4287006f98017717406ddc28fd06dd429710ab981a8296b0688d90acc44ac19af06885a0a6ec282d0690a78419fd4429f50a5bcafc2dd482010a1882ae300a86520480f107ffc1eed06ff4195498c4281066901efa7b74e606ba1caa0c681064ee0c6442c10a29829426429f2001aa50a48c296b0ab816e82a550a017a700985470418f55e90a1857a82c01f21005b81aa40a4d02abd0a8a048819a6067d0286676975a863a05d8dfb01b3b9653209041cdadfd94c8241128065ec19ff74a853a043b69f654e81768532960b0428620059c2ab606d9dbc5a0a4ec19f3242b210fb065fc19f12829ab07ff590a6c42a210f0067b43065dc1fa707afc1ea10a094282b07cb438c2a01c7b00864250428f60a0f829e606cd81866721060e81839005941b650a3ad80a4e419f11c2aff0f9065f419ef2029a907fed70a0b490a7fc3b819eb2634c1f3d00642070402dd9101120101e23077ec1cab063d41b330a78dd6f2 0x10a6b41834070fc0168067b1207c888068e818aa4429c29a8069801d82b6e068f81dc29f80a1a82982830078981e22073e82a2c16d0a6b04065940190c9010acf080065423041f384b8070f029bc060c41c3e06b8801b1165067a4f07bfc51a0068cc1a370629c282d077fc29029a5068f41cc2b6b068ec1d029f50a19c28c1e23073e42a31065ddcc429fb0788429ef6290a6d41cf70a8a45a8be42b720a2d402590c4107cd830aaf5fcd8f419e007c801f3807cfadf61928116c0028429a2068e81c02b68162067981a380710a7c828640a0078801cf60a8b81cf40a8981a3419e8429b440429f8c1c3407ca802828029a1068e41bc2b67161067941a370700a7c4286307f0a7dc1a3307c941c35070bc2c419bd07ccc1f290a2c42829b76d94b041dfe077f01cf2073d02b6d0a8902a2c7ef0c29b20a5801864542931b041eff077d5f801e2b72b0028345f30850a1f0437a061f81ab801ea1ef594a4c6c1064bc193f07cf00077bc1eff066dc287962306ddc186477a061996841868078e55cc1efb06681c9c00c86428041931077c41ef9065a4bb400770a5e01a300660acf84e019bc068b819c29e80a0e81d8286c0a8f81a2a0a6d8297e0a4d81a0c3828a80a0801e34078c81dec073a81cec06ac880a7f02a24078d818654b11c187a0c96328043fc1df107bc41efb070ad7b019b3)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x11b95def8183f0e9d324ec112d0a5bc00e306b81d2994e810a29d50630a59c006f981becb7d854a05e060c41aa7060d00071e81c7c1b306f9000adc032994a0106ee171b10a8c029fe071e0b803ec1aec0ab007c02b6e0a9e42a7374a652a05d2a0ca8107f841dbfa74c92b044841a22068801fb40a59029241a20f3ca6d95b044881d2b007b86881a260e10a7881ac1a74063901b01f3c06268197f6cbfc6f41a70069e82c02ba8069e02c42a320a2903810006532304a07fa4019509411e406bf0297c77b0eb754805190186a0a2d69d764ec117007da028760750a4f819fa0065203043b05b02b640c2a6f0a9a419eb74a632a041ea80fa0a3f01d240fb018c028b70a4d42dd08201425310a0401e4178067f01882dc29b8061069a818ba07cc98401975541f6a446cc1a660a9b850a2b85f42b2d0a4c8286a067d02f8306ed01bb25b01a17a67641b6427310a041e7f0a90a3dc00ad9428760a2c949d0c6817617a30001950dc10a8a4c9c30a2acebc1f7307c9c28730659819f1067bc77f31710e20a4b41822a65d93b04812e06f8000a6d41bbb06bb41a69f2196810eb752805fc8292f07bf5fbc2dc1961067adff9dd8286f864d93b054b01a0150c42017f6a64d93b0429260a0d81b7e72a631a0729b60ec1002b3e07d9ca53a0a0841f3b1274bb077dc1cfb0a6fc2a2d071845b81ae5 (cond (Nat.blt j 38) 0x10a1e9ce819291c1b620a7881cb077d062c402310abac80a4a41ca37ea0aac4cd29ee18e8106ad8182b060981bfe1ed1ee7b007ac0292007081fac19237e8071f86e47901a6818187173765b731a0429bf7be00b8656042b7b0e20add598d994014c40c17720a5bc32194e01060b1de0182b06b8029260e4731008ac6fc1a633290eb0f10a184293f0ea7b8008a48a889c29c3f429fe06ad83b02be41be069881ab40ed0a9b828e00fc3610a9d02ae40a4806cc1ab0064802a01f7807e1f91a006ab01dc1c28076066ec50aaa02aa20075326041d3b0a39c1a3b068e46ec4b01aa1161076dc3082aaf64189a13a0a5f4293d13b13c0758c00a3e8fd41bf801e9c6a9e7b61ff0aac418e50a3dc1be9008986e81a3e0f90a7e828c1aac063f02901f7407a072066dc1cc7d41aa817c06ac83a02be006ac03a42a6a0a2f03e0cf42a700ab806bcc9190aec42a2c062f98b5ed428f221e987068e01a361b81a97430be0a1a8025944c1078f41ea5075b42aa500890ca430aa9019ea6390a2c82a2e12b12d12c10293806ad218f646c1061800222069e81d6a076804a02a2c12912b12aa7d853a04293506ac4183d060f800a2f828a6074d019e60aa80032406ff429f30a9a42b7a351f828ef281f7b278088106f01a2f07e9c01b00eb7428041a2f06fac1fab002b771c9d428ec32147b32d0ff065205 0x4706aad2f400a29994ea0ac106e9d7a42dd4c20107da14d9082811a8842910b0429a8001beb0a8e490758c5d83a07902ae9062f869818a90a9e418ab0a69c02720610064325043b42c320aee88941aa906bdc2b250a5a402a18c81072fa9f218e81123062c489818b40a78c19c2ab90abb41eb307a9428bb0a2cc746d0a4ec2a790c32990e011428029b6062f018b54028e8001be5062e06f418b61be0a8fc026c0a9d82c2d07ac028b83750aee42bf706ff06f418aa0ba653805ca99068106f8800e506881e06de4019508410639c187f0638c28e00a6c018af003b69c2010b0e41f280a3f818a90b09c58150043217042be00a3dc29351f9069f41aeb4829377819e50c864380402a19001070c69f219281067a04b402dd0d014fa07c0a6d42aab0064203041e760a2901b200c2af40629418f60818f9430062a01b70002a31063dc18a90a684023d23e347c81a7606b9019af0a4d018af07bf82aea0a5c85c4ec8187a075f329b616c1062b4292906db72b619681062901dac543a92b0694b646c17e2008e41ae11ed069c41abf00a764504029d0d81060cdedd0dd90a81077d819680074323053b4019084c142d0a3e028ea069929cf64ac11b6008c88c4cd46ec1ab80abb090a4a8182d0c1ca4060a1fac1c22070802ab27ed1ef064947c1ec8292207ac821b507ce81a625ea0ada428b2)) (cond (Nat.blt j 40) 0x42c200a2c4723a0b0c828e926b06bbc1c82caa07de4296d3ee076bd58c1ae9076cd3ede0a8ac296f065a42cae00543210428e20753108042c2207a94287906dd419260acd402d0c8410a5f82c7d0aca820a58829a00a9e82af4064906dc19270e60a7a01df21e700ac899c1aeb07a8c287706dcc28b506b8c1b3927213f543620b058901d400aa8c18f90a2b41be100ac0abc28ba27f07f0780b0ac3541ae00a1c01fea0a2c81bf806fd02b260ad93d50c86417fd0a5cc2aa106c077d41ff70a4842b2706efc1a73063dc2aa707fc402ae07d0a2e09f41d81b3626206b9920ad8829a6073f81cfc2802dcc881063c989c2b2520029d90c10c5110ca542c1063d029a90638002aa2a90a6a81bea7367f8169074e81fba00aa42a7ba7d943a05495dfc8801bb80a2f829bc063c01877864d91b0418bb069acfbc02a60a5fa9f618e810a2bc9d00369d94106cb01cc8e01abc06ca8e8802a1908100a9642041fb2161065a58ca546c1632921b0428ec0a390293686d954a0418b24c182c063a219764ac10a6c81bae063cc18e60698818b23e6009f09f41e7306b065a42933009f09ec1ac28a626b0640afdc2bfb23006ad01b22176062fd70af942c6f07cf829323b3074d162c19ed73a642a042971079ae9cf24ac1075d87b02b320ac98283e0a7b82a3406fb828a61ee73a842a041db708287b (cond (Nat.blt j 41) 0x106c90d3f63c1d280a9c83075d001d90d0176d063f802ea0b9442ba0065c0598fe18f8b3f4341d260a9c019c1b70067809f81b222600c1f2c0a4d818ddb49881c260a7fa98f646c10e71b206d8c027c06c802dcf0adf88f8214600b98b9c29bd0b300a743404192ff5432090418fa070ac29e379b00b902ccb0ade819752ba06490980196a1603f263814fb87074802a6a27806bf0f88a0a5e95d02b3a26d0aaf01bec27d0acf01e2a2360a6a01f2a741af64ff767066d429f80708019210648002e22e3288e48fc2c82b79065a44fcfc58dc43ed181cff0a9a49dc1afb3e12429795730ace4fe829b9082b610acec2ec1db70a2a41e29075b41af576623b066d01bff0a7dc1920063fc02e12e20b0bc9d81afa075d0282017a0b124196813e0aad0021950412b72370addcfbd8d69f610e813ea0c1cfc13e0a0b81b66279428062fc2069dc1e04e43dc293c00afcfa7710c8641073e82a646c29aa081d6a76076122f53b06fe88b81b3800af42aed6f4531940b042f029bc07ff08b54e41c81b36002b211f056400ae82a49b81af206d8028e42c2b600ace8196c6a9077f02cb10a1d0ac030a81790a5c01fa007cd02a18c20100adc29c2b3e6a70a2e81ae80ad889b01af023b1b20730b0cc2c210b2ac28ea0a2c81f7a0a5b8fbc1db056420207eb802b62b70ad842982b3d6a60a2e41ae71b1 0x4ad41b393f406e9c3c01a02bb7067dc19a717d42f675542aa54c9dc90d0a02a210a5b41c6727306407d8c1cc1e67079941d3b2f70abcc2b790adae0c6502c12b91ae0abe01963076a81b300b80a1a002fe1c198acc1b373f20ee0aed419a517b42d6734c2aa3449d49ec2ca20a7d41ba5067d50a01d752b60ada420a58c283d07cd41db30b381b065881c6706cbc02fd0aed029f4427075d01c81d766780add8ad42b68241cac066905e82ca10c2a6606b882af6076a02d829ea081b2e0719828660700abc00065808802d02c402fc2fb067ca1b650e810aec429f1424075c46064e0ac82b65a7c943a042a6e072a01c6e066805d90a19b8906c8829680a5b01b2a064f47d07f42c63065edbb82c86076984b02b24065a019610bc0a5d002f82f90602ad06cc4fb03a02baf065fc5d509d9b4d0a9f4b0076324042b6e26e2740b1ec19a90a7b8d06df819ee77a77b263270071b01c360a4f02a2c06ca81b28064ec7c82c61065e43c02c02b760a7908150901d72a7c843a04ab83adcca010a9a82b601f96ea0aa0ca6328044fc2b049c2a630a8f419630610b70a68c296f0aa063840071a019a6070c210b646c1064c042a50a84108041e763a0001cd5b8193a0ab8c007190192d06da8a88193d079d0290f85ae899c0075dc9abfa50ca41070f802ed502ba30bc065cc5a4fed9840190c8c12a0))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x56981a2c00cec1be16cbbc1b73382bf50bb0a5fce9019b5067cc1bfb7ae0a4ed0ec1824075cc28a90a29d0e428429f13e42e4182be50af842bbb06a941b3d874d92b041e6e06388cac30618ddd19d4b32d654910b0419390aedc2a6d061f92b4ed01ead00cdcce0b0afc82a2e2e12ec06dc01bbe0b2842ae8070f8029d4d81061d428210dbb0033506ef162ea06db890afc02d8297a37f067b81bf67a90a4d8fc41caa06bf828a40a8b0afc60acb82ae6070f03538068a5ea81874060f551cc828112b00ba01b6c7a70a4d0ec472bd063bc8c81cf606385ea00361d1410a99c18610f646c107ae05c82baa01daddf80361d541068881ab7854d93b041ab900cb8e2e206d981bb442c2cdf41abb066d0fa41d840c2be273a962a043ec28e70a78c7b01ff300cb0908294c2e006d901bb2066bc18231eb0a588032b2c1bb10b0e040add42069f02bbf2e2066b81d7300a42c2be06d88ecc28e60a7803b61c20107fac032732806eb8814ddc1ab5066b8f8c02a18d012bb06cfc219ee01fa30a6f4ec01a780aeec196c066a81d6f00c941bac18337506a9c2a38067abd90c82416f43f50aca4a901c69065a01b3500c84c8c44262b806cf01baa067a829700a3c81c640a4d02ba807be81d323aa0e00aee019fa067a60ca506c1061c41d6b0a83208041db22b90794770adb02c2f7af07d9802fe (cond (Nat.blt j 44) 0x41d39074eccb0192a32d077bc1a620da742804bc5c901fee0a1d81b7e0a69bb61946417250a7b42a2b060e41a25068fc19ae7a0071dc036b36c7c2c260a988c801ba406fc91a11a854a11ea076e01db4a7b963a048a8192306490c8829a10a1ec28751610afac2bb542a961a041f7c074d01d360c96548041c73066a8c981924327068f018e977c01b0b0881a0bc4bf01ba006fb820a3b81a2d07d986e41e7a06be42be00b3c5f8cff01aff00d9c1bed682c21067469068f0bec1b7f0a2d428b34650ad0a7f4fc0a80bc0ed81af4181a3d42a3be3eb3300a78c296700d9327040354c8c10adbcfe819fd0c2bef0afac2be506abd9524cac107cf81e78071b9be81fb406289df8282e0abd0006306fa5efdeb01d2f067f5cbd4c01c6d764068dc2aad06880fd41a22068900362541cb606ca91ac1be80aff01891901a374622f606de8182b7b5068e41d7a0a5882c793bf06dd086f84b9101cf2065d8293c068cd2a82e9d42010afac2a2b07fd42a310aee42a75063841ee70648c1bcbfadfb6128100cfc1be57cbcc1b77482bf90bf0a68cea019b9067dc1bff068d82c7606dc5ec8293f43f060a01d773fa461068d028ad43643d0a50a7d41ae6063b81a325f1064f85d82bbd064fc1d4c82010628c19bd063acee42a72082bbe068c01ae8068c9006fe8047907d8c1eb10af8d2c6dd364ac1 0x429af0b0fc1db50a39c2cbe0b3a01a210688818e606cf3f58c864136b06c98293a3ed0a9f82bae06ca8ee4293406dcb213b4ec1d984319041f2e1e80b08005153a6202b370b3c1143b6633890a6ac2c3b076c42a290a48429e90085434042a1506010a85408041b2e75432190551d8c6810a1b151cc428106a8518818610a984183c061802aeb0b0841eb506cc0186400dfcd38a43463c1c2a14c2010a68c2c3306cd82cec0a38c1c6d0a3fc2967d985319042bfc0ea3abfd652190594b4c6c13bf0ab98eacfc7217b4ec1067c41eef06c882bfb06c90d881b250073790a5f82c2e0aa80442e067d18d801d4c0c10acf42ce60719f6614c24106df418bd0040c53760b2d01a2f77e42c0a284efc2bb306ebc2aa50768c0111bc00d1c00082caf001bf932706eacab01cc1982c2d142068ad0a0ef0dfc2baf0a6dc2aa10f33f7069a400651c1bf80b0b01c91d040699d1989b0c981baa0b1fdffc1f700a3e0f841af806be41aff4700b80a8a0fecbd41b740afe01b240afc1098019509c162d081c7d1ea0698c29ed06becfa018c1c2d069901a6500506fd818c2c2a070472081a6546426a32406ea02c7d7fd07db828f63bf06bd91b82d82a263f92f306dc82bf65e90669ccb5ee4cb90cc036e102c7c0620b0a42a6506f4712f832306e9c1bf54a41ed076ec1db7065a819283266f80afbc2bb9)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10a4b41a360a7950f829f527f1c18e600ef81a8ef4a06fd819a30b3ec292c068d429e443d0a5e02c818fa0860af881da07ad065e403ba3bc0693bd241bf50668828ed079b429694ed06cf402a1500142c0a4a82cf9063e029f20a5d82c02c70153c42d82ec2ab60adb01b630b4a42e01870624073f2617d92c107cb44d01beb0b09419fe72a961a0403b60643b93b8065141bf10a49c1e390b3d829730ad0b1b41a30062881df10a7be0ca586c14ed0b20b70a3a13a01b387be0a96108041b3d4ff107dc1fe9843961b04186506df800603b53b40b3c829770a3c429b90a8dc1dbf0b0ac2c690a9ec1b2f0aff560b3f82bad0ad9453ff101a2b068b01b66061f8c3760a5941ded0aaa41b3506d901b7d061e030b0b401d484c10a9d01ee80b0d018bc06aa018f0063bc196f0b4c41d7634293e1f401e3b30613b20a6dc2c670a5d42c290a9e41b2d0afed40aeac2068a428ef06d90296306ccc1b7b076f42cf0068a8dd02aa728fd8f88b0b3f0187c077ac1b62061d833fd0ad8c1f3907b942a730a1f418f106bf418ee0b0f42d3006c8800600a4b11cd09cea0dac2afc0b0a818e143e00ec1d7d20aea429730b09c2a770a862080429b40b190292a0c1af34714252393690ab802c2c985d32b0403ad3ae708d985429042c370098545041afb342cf507606cd402950d010ae8c296d0b0842a71 0x106ab02c7b46556d07ddd1cc1bb90ed062941d31b7d943a04007c07a3ef3ec07b3ee6c1c27066d02d2c0a4f41a660a7d51b82a250a6a438c2ca3614903a43b990ac9c037184c10aba01e12881a686aa07fd840b1d02c6e07ee01fa807c880321d08107ffc2b770b0dcbe50e18d41f6146d064c819392a6072871f654e8100facfa01dcfa970708c19b00b4a029390698829f146a0a88429a50bf0b1fd45202ab0ab941d428840b5a82beb43f43e0b0842bef008432104182f00742010489c19a40a1c41abc7fc281cef00f941d0fa140708029fe0b49429a20bc0b1f110a4d93f438839c28f84f806da01a3f0ab895901be22ca0ade02d35630241e681c2c320aef0f141bf8068ac2061f04fc58400740730addc2d344c1bff0a4d42ae107147b6a306db8e90506dc550a582c1060b6df655281071e400713e30703e40add02d310b485006ff0297e0b80b1e028f4079d0293206e4786a0074a01c7a064c8182b06dac1b6e854963b04006f3e13e23bf06e381bfa0a7e02cff0a5f02d82c762c29304f70bc0e10669c28f2079c8296e4f206d881a390a7a01b11d99f81f6607cd11910c81baa066b1950c8241001b4efc1b0f80c06fe0292e078f819a50b3f41a370a7990fc29f62a00aae81a91d19f02d3b0af91de1fd47f81827063941c74071d89e01bf036300efc1acef822c1bf7066902cfc) (cond (Nat.blt j 48) 0x172a841a040690b82ed0b1329b42f0a9941e01e3512e4ae0a4fc1ebf0a6ec1dad0a0fc2b290abe41f0cfc2bbf074d4286132907d8c2caf064dc1b2308506fdc4ac18e3075bc6a000ba250b52b42af8074d02a640a0f82bbe07b0a1801f620b2b8193606c881e34008742004021d09c10c1dee7f8002dd0a9618293b07aec29b7076a429790a9842c2b070941d8226b0b0bc1eab002d90a509d6142a600a0e82b240a4a9d0a582c1267060ea0c6582c106b9d4aa0c68100e342c8a4232514250b2902ca00b1f81fee07bb92c82bb60c1c3e0a8f02974101bc60b2c02aaa078b129552a0ca8107cdc19630a0dc28ef0108cf1c2c7c4b00b2881e2e0730aaa040093cb282bd0806422382b875f04770b1fd2b42ca107fac0321d4010ae802d6b2fc0b1e81fba4ae0abf02a380a5c0293206b57e829631a041eb107e9c2aa50a6b528c1e2700dc633041d7e06fa03fc1fbe062d05df1f650e810030b19800c2cb100307af800cfe81fe7004142abc0030a74e00050b6c00142c6b0060718001428f10040a59800c29b10020a8b0007d07c3ee3f13f00b4b9d070a419b60a6ac2aeb0a89c293f0a4854ac2c630e5526069a14841ea142e0aacc2ca50eb062e829f706dc42aa706ef5a0f0078a51c030b1bc2c6b0b1a428e932107bcc1ead069bc1f23066802b710a08c28bb0b0ec192f3a8064b41b3b 0x400830740a7ac00cb074d800c2c710030b0f800c712100406d7cff40101a80358c9c100206c0ab9400d0fc1e6a00243e079ac0081c76003a50f01a818580660680a4f429ab0a5b4296753507bb41eeb0a6fc1d27102ae10ad942a63528631a050c98c6c13f40a0dc2c310b0cc2c79078d4196506f882c3f062cc1e41e37062d01be5003981950e50e81a5e0a5901ee80a6f01d2207490296a0a6a02a70079812e41e62302c320b69c1eb8078d09432861b052ec1be007706f8c7182ca30a1ac1f6d0b2e550a586c110197d0a953280614e586c10a6c8186b069ac19b6010d10c838594350a9ac1e3b112dc307e1340a4fc1ee30acbc19a12ee073a4bb404337d0c4f0e0602a6a182c2c0b6859f01f41e3a1330a4f81ee20a6d81cfe0acb81fea07e992d0197906680bb41ce84bb010c177c1f0ed81a760b6b898c2df40b6c82cb90a1956bc2c7d07edc0750bd6342f90c50c9e0a9a040b0a82d7f67a0a5881e2c07b078e04c4293c07b8029b4073f01ee20a6f81db00acb02bfe0087436041bf9078b41c44b418e5067ec1d714a1067f06a81fa3067f41a740b1ec19fe))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2750 : CC8.value h 2750 = h 10 11 14 := CC8.value_turn h 10 11 14
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2750]
      cases h 10 11 14 <;> decide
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
