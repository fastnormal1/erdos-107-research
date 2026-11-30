import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,false),(1111,false)],[(3567,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x430c84201004ec2cc84201004e420c84201004dc1cc84201004d414c84201004cc10c84201004d04b803fb7101004b003fb6d81004b003f72c4100900fdba50401c03b6e941004a403b2e8410049c4900372e941004944880372e8c10048c032ea5410029c03f2e10100500dba800400c50022000a10fb00cba8504007f00cba8004010036a60810000000fc100ba9800400ed00fed7404007600cb87604007400cb8740404003aa588100e00ea96004030036a588100a00ba96404006a00cb86604006800cb8640403803a5d94100c000008f0402a5d94100a00b87630402002a1d8c100600a876104011e0098765040000000f05b009876304058032e15010170098757040540261d541013009875304007600c765404007400b765004007200876500400a200cba4304018032e118100400cb844040000009f04032e108100000007c1009874504007000c754304006e00c754104006c00b754104006a00a754304006800a7541040066009754304006400875450400620087543040240319504100700965450401402595041003008654504060c00765420402801d94d8101400754370404801d50cc10040076526040000002f0401d9488100b00754270402401d5094100700754230402401484001007004210004000000bf0400002bc10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x401fd0cb875804017b0ba87580401b70ba96580401f70cb86580401750ba865804023b0fe76580402390cb765804026a2640fedc480402620fedb480402600fed8480401310fec8480401e70fcb84804016c0ba98480401e30cb874804017f0ba96480401bf0cb864804013d0ba86480401390ca85480401390ba854804023222c0fedc3804022a0fedb380400fb0fec8380401b10fcb8380401af0cb873804012d0ba87380401690ba96380401a90cb86380401a70cb85380401250ba85380401610a965380401e90c7653804017f0cb84380400fb0ca84380401380a974380401370a964380401770cb87280400f50ba87280401730cb86280401710cb85280400ed0ca85280400ed0ba85280401280a975280401270a965280401af0c765280401650cb84280401210a964280401610cb83280400bf0ba83280400fb0a963280401a307653280400f70a964180401370cb87080400b50ba870804017b0c765080401310cb84080400ed0a964080400ad0ba830804017307651080401a10a9210804017f0c8210804017d0b8210804017b0c721080401790b7210804017708721080401750c6210804017307621080401710c5210804016f0b5210804016d0a5210804016b085210804016907521080401670c421080401650b421080401630942108040161084210804013f054210804013d 0x4e98e8f72e9924100bcf6e1d924100e88dff72e9524100debb6dd524100de3b69d524100ddbb65d524100dd02e7721d524100dcb6e1d524100dc0bffa61d524100cdfb699524100cd7fa59524100ccfb659524100cc7b619524100cbfae19524100da8d9f72ea4e4100adf6e1d8e4100ad4bbe61d90e4100cf8bb661d50e4100d88cff72ea4a4100abf6e1d8a4100cf8cef72e94a4100cf32ea50a4100cd0b8e61d50a4100b8661d4ca4100a8a6194ca4100cd0cc772ea464100a876e1d864100cc0cb772e9064100caf72e50641001af72190641009e4ace61d9064100c88ac661d50641009d4abe61d8c64100ab661d4c641009ba6194c64100bf772e48641009b4a9e61d8864100a9661d486410099a6194864100a8661d086410098a61908641001cb71508641009ee61cc8641008f2618c864100bb8baf72ea4241008ef6e1d824100b909ce61d50241009c661d48241008ca6190824100b90b8772e8424100b8caf43fb7220100aec3fb6e201009906b03fb2e2010021b4006fc6a43fb2a20100ad03fb66201006f03fae6201006e83f6e620100ad0ab83fb71e0100ab03fb6de0100aa83fb61e01005ec3fb21e01008c43f2e1e0100a903fb6da01007ac3faa5a01008ac3f2e1a0100a909f83fb71601009f03fb6d601009e83fb616010088c3f2e1601009d83fb5d6010059c3fb1d601)) (cond (Nat.blt j 4) 0x1c5da72a0402acc3da72a040238c5d872a040270c4d872a0402a6c3d872a040222c7da62a040230c5da62a04022ec5d962a040266c4d962a04027cc3d962a0401f8c7d862a040226c5d862a040276c3d862a040222c5d762a0401f0c7da52a040238c4da52a04026ec3da52a04026cc3d752a0401e8c7d652a0401f6c5db42a0401f4c5da42a0401f2c5d842a0401f0c5d642a04046a754b92b0403bd876a92b040466754a92b0403ae87a962a0403ac85a962a0403aa75a962a0403a884a962a0403a654a962a0403a483a962a0403a273a962a0403a053a962a04037e43a962a0403a73e1876942b0403bf875942b0403a0865942b0403bb873942b0403b9875932b0403b7879432a040426543762b040424547632a040428bac541a040375876a91b04036874a961a04036683a961a04036473a961a04036253a961a04036043a961a04033e82a961a04033c72a961a04033a52a961a04033842a961a04037b872941b04033c862941b040377872931b0403e6542761b0403eabac540a040371872940b04036f875910b040330865910b0403e036b879210a0403be849210a0403bc758210a0403ba548210a0403b8538210a0403b6438210a0403b0547610a0403b2437210a0403b0536210a0403b03addcba7690402fdedb87690402fbeda87690403aa3a7dcba9490403a80ebecba649040 (cond (Nat.blt j 5) 0x40331c8d975a04033ec7da65a04032dc8d965a04033ac7d965a04052e87a965a0405e832bcbae94b0405e0c75e94b0405e4327cbae64b0405e25bfcbad94b0402ffc86d94b04032cc76d94b0405b632ac75d94b0405b4b75d94b0405b2875d94b0405b65b3cbad64b040332c5da94a040330c5db84a0405aa75db84a04057165db84a04032ac5da84a040328c5db74a040326c5da74a040324c5db64a040322c5d964a040320c5d864a04057a875ba4b040561865ba4b04053f865b94b04057475ba94a04047e76ba84a04047c57075ba84a04056e75ba64a0404e1876a94b04056a875a94b040531865a94b0404b087a964a0404ae85a964a0404ac56275a964a0405604ef875984b04053e4ed875964b04053c4eb875954b04027fc86d93b0402acc76d93b0402aac75d93b0402b8c54d93b040432ca7d63b040275c85d43b0402b2c5db93a0402b0c5db83a04052dcbda83a0402acc5da83a0402e4c4da83a040269c8da73a0402a6c5da73a0402a4c5d873a040272c7da63a0402a0c5d763a04027ec5da43a04042476ba83a04042264ba83a040469876a93b0404f2754a93b04043954a973a04043887a963a04043685a963a04043484a963a04043274a963a04043054a963a040439473876943b040471875943b040432865943b040262c5db82a040260c5da82a0402b0c3da82a04023c 0x1da7e64b06e369ce81b8da75a05ccaa46c14f9087320805764bacafed769ca81528741a055c005e55bf4b547f46343b43500ba8320402ea108100ba8520402ea18813643380be3aa37c3740b03f062533206856700ed96504dafb658864132a4f727a27627257f57756d0fc852804bb7b59486410be0ba54280500ba7528042e9d4e01527641a0549d8c681532761b04ced96319052f859c7946fc2150ca01085320807990c8241432610b050c9d82c1ed96109052d9d4a586c1d97e64b042dc03384ab160ed9641907b6590e41d96e94b054c9906c1076432807a50c8641087532805d6a50e81019e59fb2ffb6a81015e36ebfa6c1019eb2ebfa6c1015d36ebf66c1019db2ebf66c1019d0edf2ebb66c1015ff6faa6281019c0ecf2eba5ec1019b99af2eb65ec1016bd9a72f6a5e81019972ffb5a810198f23fb5a8101998ea72eba5ac100e9f2dfa5ac100ea329fa5ac1016bf61fa5ac1016b721fa5ac1016aee1fa5ac1015fb63aa5a81015f323aa5a81015eae3aa5a81015e35faa5a81018c98bf2eb65ac1018b72df65ac1015f4db721f65ac1015eee1f65ac1015b8da7236a5a81015b2e36a5a81015a8dd31f6a5a81015a2df6a5a81015995c61f6a5a8100dbb1f6e1a81015895b61eea5a81017f0cff2eb996c1017e97df2eb596c1017d72f6a1681017cf2f69d68100ccf2369d681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x460b3b85d83b04c980214c8810085302057fc61c80e2b3da52a04dd406ba5690cb53280432d4c201532760b04eb54dd842810cb3208042eecf6a0a8136a000210c8010cb4328040310c90100c842305afc06630726a53ae0aa0a91d1f81fc3904c9968fd90b10a83813dd88c2b42e94ca01070157c15d82ac7cc2b42b96989c7f98c86410670a6da5e63b04e94dbc2c57d0d96d3694a81018f81b47b50941b135a06a03a90a400ba754051e0fe178c4b01fc1e42e8eb0fc10991a92dd3c4bc1494580b4002e148415e60cb5208056dc29149d842810a50ab26733333b061528310a06d36a0a81061431a90b057ad4a10c6813652610cb542806d76a1281001d8c8201548320a04150c8201ed9632905523e018b92a11a41a82add37db5da82a044c13d46f021d0ca0157e3e75b20fb06e2bd5ae0ad00ed9630403fa594166c3753bd3f33bb381ec01904041327610a04db421d042010ba732804c0cb540804af96fc7b5da74a048c5d2a4c68106ed96e93b07fa4c424107631080401369f98ec118b215881a40438641e91dcc80bf9733ceda7439042e95020100ba744042e9d0a012b20ba4328056c8bfd09d8c681b5da42a0418769398ec1539fe632090405f35335b300ba872046853e90b4eb55e038542a357463433d3bb381bd1b00210c8c1e643219050c9d86c10087436042e9d0e01 (cond (Nat.blt j 8) 0x59d1c856c95e12d5ab93dc32dd0a012aa7755a352e12f1744ba17053d7e5688c91b7d942a04031d490100c75340401d90981fe9420904ee59d003a59141ed932190495215b0758643a076a3a5ac1964321906df6a1281758432a0610aa46c1b84d93b05884052eb76d94b053f83fc5814d5d6190a81b86d94b05be97bc32d90a01862a91b06d9364ec1b7da86a044db6a3a52c19843219056fc02068d453e47b6746e742b4f50f613752429c37f37d66a0cb7528058fedf65968162a941a0594a506c1b7da62a042e994a0143b01accd00ba876055c14d91cd9b12d42e9cfd0ac9a56916f13b43b84dd08c4bd3f10f4f127128457a96c3b650864137637a661673526431a044a3b650c64106e0a9432804b85307532080769790ec1d96e43b057bcc990428130ecd4aa50681629b7da52a0406a73f84e20e31245730b642a3fe46217662d0e93386290c8e90903ec40fc6651ecf69ca8120901a942d13811818ac5d039ccd989db9cfc0ff03844a8fd84893fc3ac3b0c00d9645043e7b6590a410f9d96fe4b041d9042010e9537642a043e7b650424162966372a941a04c9d90681fe43219042d81df69f90ec1019e82a5af0f94385e4b50b60fb1690700714356200bc0f73e94a94634f452e5665a260cd4036a0c815edb4da83a0499ed76a0e8126240d9bf990ca410ba543807697992c1 0x112c081f82814b9dd8023b5e24ff6f85fe563e964209058841d004fd6f67206fe4ff4251c2b09f405a50b576862d5bf4fc6f509bfdbf53f909060ab27c002d16f95ac23446b0002cd98c94627665f75bd4fa6f353c0672f07bb5e95741751ba5201b65a30bbfe94109049e41d81b0280306a4236be06d07553d5fc06e06f070071072073074674002c5d917d56ed3e1bc54e8194bb9ee579d5c85cc6e13f86d1684327807507f0cb7538041a02d9084fedaf01841ac1801cd4ed7e81b01b41b81bc1c01c41c99c800af63f15189d8989d4f860a31fe5b94f66ef2ec4ec5284a64fc5701711b257f0a558025908c13f928907c0a607d3673653c4d4bb7da65a06594c864128b0a6302a400ab73e62353a0cb7328041f87e56d13c5ba939d48d5852853853dd5ac5b06b55e9ac1abadf658a816c015040016a45c1f8025908413f20ba642805af01d1c07548d0543108041f4cf8cf04b062360ba653807b6990641eda6319046802e98ca0107b07e00cdd58458868d5c3b6994641b7da63a058caa46c165a943a043c59a0c950428100010c40c1ed93109042a50c60100d9435040652931b0596a4c6810660040725ea521676159e1c956d95f12e5ac93ec62af77a5a85331341794bf175562237587209281e3fa5086413e267dfe9641904b4d3ed6e8c34e3d0452632001bd79d3f99cc031cc901)) (cond (Nat.blt j 10) 0x44b36e390ec1328410a05bd80514d9f80186657676f5b80e35301c3f42fd1e804d4d5efc186557576e5b70e266436b0608c186734ac5a98fedb854905b8c9060a03ec1f8f0fdb65804f976dfa5ac1edb7649041d76dfa52c1229e9642190489c3b7b6d90e41edb8649043b5f94024aa1bd5390190cb1d6ea4a8149cea14a506c10075ee00dba91049f08d8a91b858dd8ac3f6e1e0127d56722f2790fdb75805cfd8bcc991b3aa508641002773016f46f87fc408000eda9505789e9005ba1bb1fc5e95f10657b467563f62727c060e1eb1aa59c588d8bd5809d9ce7b6a552410ba953804189300ed945043b02ea50a01460eda940907b6a50641eda943905ca12ad8ca506c10e2532941b0518ce9c32dc82011640e2b7d652a05aebb50c8241eda653906d9750ec10cb6528048872ff69a81d65e43b076a7f92c1fe432090405b5449a1de18f57bd062952c72556e0795fb26262b5a61a71e82ac1c2cd64a0436202806060f425703828429028c298295a9c29c05b44099dddd8f17b8f2ab0b243507f5a51a61e75fa261191fc75736edf650e810a76b34a2eda921905daea4a816ed6235b90a60a40a71e17a01e00a80aa0098d7a949dc8168468878d6c1dcd7d88f4a9c32dd420147aeda9109050aea46810ab0a16215660717ec5bd0e3758410a0592ea468184ba91a05ef59f032d0820107a (cond (Nat.blt j 11) 0x11f01a51a61a736277573d1a81b353a1a97af4aa002b96edae168418fc7ea7665af2bd2763e31ad1a05ad7f27ec4f946f72406c3bb00182f0ae67300edb97041bc18a56b46b2061c0186e32b57b5795f55e75bf57f0fdb838043f6e12010fdb8580403f6e0814ff4b742b3b326726826900feb8605ebc3fa196012d68c1e0306726e83b752a04bd09edf9c000ba756044062f1cb4ee0ed822f03321832a65341dedd1c800a226b2664b74bb4bf7b27bc7e426d53326e26f2690c85428050b10c8ca89c09bc8d49c48dc8e00089dc9909a92d5ec002ec0fcb75804a87fa58864112a46a2677a7001f5f6a46a22fb5b74ab7a4664776edb9219055b8e996b9790183f5680fdb728043f6dd20107700ba7220402e9d08100ba7520528ceadec9d0aa46c14d2b1d6a4ca8175a942a048dc594b88af8cb8321d4e010fc875804321d0a0187ba64a05d6e90e81753a92b05d6e98e817e8642a91b05ec43ac9b90caa46c175b632a07fa4c8641263db6e93b06193a4ec1c8fdb6a0432190a01019a4b894d8021d4901087520804321d4a017642af16556d13f2376fa164526410a0407c1873060c4182f5a153f77a26d35ee169d4c4dac02ea1c016b362f68980d6ef6b92db3640fa6fbedb841907b6e10e41db8e94b0439803fa51414a04a4853942b05da9df121a55a70a3fe94319042e50ca013eb13d 0x53f44bc00f962a67c7a97b55a6370123036a5086410f636e33e7b372367a003dc19cd84d9418a31e03ff3fd0b76bc06b7ae5f7325065901832060a01a8fe508d8fcbdc2e9db06cc2b03fae1e017b31018390053210054fdce190a8117f702e9bfcdc19b9dd400f206580182e361061fc6f0fe4fd58ec6bdec02ccffdda1e81895a84cf4fed8ac19397fa060919f5811aeda6439045a5b7f11a31d2e8ec87d58aa4c681173003bcff1d959e803ae10c17a65ef2fd2b65ed00da87005aec03b611c162566167f062ec19337f47fe15fb05f8eb421f00c58517e416417416f003ac6dc6e12d06e97d0000ed943047b4413e1bd7e116117116c00fd5cf99cddd98858f418fd57348d28300ed9410463a86eb003986ec19270ae1311ed1037ae1bc167373160da6e43b046f858400e413516613d2354d7b45910f40445d85952031fa50e813781103dcf6614c8241006cc2a4e82e17a52c131cea614c8641002f51c45d029828c56e833963f7780019297f732a061a0694f885e1de4c98f901f17d18c1dcc18aa009865105ce8dadb985b1ee8746f1190ea46c10a3171b86e94b040566728431a044bae13a4ec12370031d4ca011662ad0c7320805906a42c1133002c42c19d857685b12bf278062f56acf95f8840608018655bd1af2a72a800fda9505da5cbdae46886c168868c690ab422a91b62ac)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15001661650b90646e676b3e436676d63847032f3a61f206094af819ae143a419296326ae40cb8aad6f1cac2e8187d5f648cb09d04062ac18a353a942a054d558c2e94c2015ea27b3360058c18419ab0065213042d5b89d9cf80d88e88395c9c2d9da4192562e6aa316e18d11b0cac7b8ae99d1390cb0b4724ea34a9c18795f23284f26d68018bb67c060edaf802e508010feb4280403b6d1c1327062b8ca872b132d005320204314c82012f0ed4321905288321482014af2f02f7fda74190401390ac5dae5cf8edcce4de4ac5d819ad2ecc8ffa58c6417fd2796a05ae063ed891d4aa46c12ff3226fc0ab6294613201e34674bf0a94208049ec186d5e62fc4e63dfd7f99086413ed7be6232affe9610904c9dcca586c15b900ba522043fad4a011cb93d90c82417b7e97f64b076fa5d681b5e973a0436d4ca0100be03150ca012b443c3f45aa7bfb84e63b049d401277ed7b1061aca90b88321cca012683752ab3af0c85438050e1eed4a1cc6815a12f72f5427610a049e8ab52c80123076061c9ba01dc1970065a418347ba060f8182a064cd88ccc4ba90dcd5f53a17763803b6e1c1285c15b0186525cb4da003ae18c100ed8670423761351805f1728060c018f37ba0c764280431d482011e966fea94109042f400fa5ed3797a67247720ff1241251205a51261e75694ad1277fa26b1317e2 (cond (Nat.blt j 14) 0x14343f66fe6f06a82d791380dd9898ae02c535018f116b00192c064d86d06d42cc19fd77a129735074007521305eedee5cc81977065d50c9a80036ea5416fb6ed6e56a507d872a91b058a14d12f04f0de8df019a80feb6580403b6d9c1583fae0a010feb838043fae12010feb8580402ea088136936a36b852a91b0449803b65841da7e96b04ef8fd90c00321c90106d06288bbd8a4025840c1edb9109044063b018ea5f52a70a0854a92b0616e99281062f84e004206ea73036d0c853280616e9ce8185ba63a04ce18c6a42c1078527310a061cee46c1005e85ec1e5bede89e80fe59b5294d91ab53f4d94193e6676e30653632e05f10ee37b37f6690678da6f93bb0fe22700fe96304bc818c18234aa00fd96704183e513364fd6321904ae4ae003590d412b943d181917d4da97f41995cc19c18aa62722233d52706d32af643219050ca586c17fc067b5e943a0419c36d4c601005c457794fa7773f06ba5e86626382f95220cd88b58320c82014bf5ad005bdddddd4fb9ae1798193363c2e62e20674fe2ea4642ec2f4005b803990d417754f67733ec6b65e4064c58e98f80314c80100c532204031509014b9832a91b040320c88108afcaed3dcb8d0f4b94bb4016776f76d3e66b05be064ad8d0becce0bf4c88bf96992e801662bf062b818ac062916dc9cd69c9d09d4456527e5ed 0x15aa066cdaf12063f5cb818ff7b516400ed96704d9c5c98856ed88c18f2060e07062b860bc6736715ad6af376629064abb59086410ba6764b43a40ba4208057ccdd8e8909d8c28137fed9630904dd418b037832c007a9fc424fa062f56063cc4f5fbd1a0fa9c917e018f116d5b66fc56c732660066b5ad818f77287af13e6b03716240649473633b614d94dd4da4dcc01e91e87f013c7ee4673e97235f7063c05b17ec18ec5418f25b56bb4f3066b1ad4b7ae13dfe96439049d3a5bf92c12e53e12e82ec2ed2ea3632eb2ee5a500ec803658d4136726901fad3d0186d1377e94623e46fe5f2063ac59ccf1018014c84c1063c1c8418a8072324005c80321d1010be0c842080401be2c18ec6fd063a018ee0bd13206490309f99f9019a26af43d6ab5797276f93bf5ed063985897d57fd7cce9c1f0183c6a16616352f60ac002065b819230bc131064adc81b813d9891c8818f9065a89cc6f08a89a5380f8001bd0648019222418ec1307a2131065e4cd0fccfa50ac19691868018327e40e8627066b5bfdbd5c8418f82292ae4e34e547d0c75308040150c0810dda5c8ceee10ea42c116f265060f439c6804890d9f94183b720012ec6c06dd0bcffc183a7e46ff0018fd0b609be97f939018f30e11b66f842e436060e438dbf8ff9f8c01b7064e1df04accb9094fb418fc063f9ef05940321d501)) (cond (Nat.blt j 16) 0x16ad7c1805b06d4bdc196a7a30f75f500da93307aa4c864100a932305498183343fa8c86412f8b84ea3b04023a23b1390a707d0796018818206a765a1661af6a177d065d8cb13d419644568dcf419e7061b0bc43c4021d4d411ad1f238021d8c415b7577b76e93b05dae90e81b86e93b076a3a4ec1064903fadd601060fd491bb02c052ef17fa84e93b0418f04fddbfea8a04bb90f3faa44241004b81f01c81b8d5d792a50c86411e553100ba91304022d51dbc196812b6732b806f6791e507906b29fc8684b8e1d764ec17f928b1375e0562564064d40314c90117e1cb90bcbe50c86412e1062b76e3e52c1d86e94b045c12915c97f0ceb83219040218c8410089448c1c419c18c01d4c9017e91782d9c0ae95901827eb93219061d6e4ec112d668764064f4bcc192b0b873a2bd37416d068813b0cf90b36e3a5ac1db8e93b076d3a4ec11fd061e01862060a818e06237ab7a552d00b64220431d8ca01c7ea86a052ebaa0c82413f557b00197b1fa066064a5c600214c901064885b1ef85b419f106081ff8182647776172b6eb3f957b52328dc10bd0e519c1b86a0190ee41ee16a4ca8185a943a049d86bd9a616d8ca8100e94350419301740ab1ae4a90734eb85ba43a046a46a8fba192a4ec1b64e93b046bb23fada81007c07bdfddfd51b9ca97f818f77225727386661633f07018f96e0 (cond (Nat.blt j 17) 0x4ff95bdb526310a043218ca01863b91b0400642ae5e77e7335ed9432904e84c94cc9cf06f819ad6767b60ce802990ca0137b7a100184aad28c6ed3d96d00060068b01af1066c9eb41a373747ed0679978dffffa50c241ed9430904cf95a52fcce87d96c419a82c8f91a96a4db030a21b6728641a047947dc05a1219f6192a46c147f0678c069706899f9c19e05bd06bb418256eb066b8dd98f5ab4e8d5954fd3bc95ad75ba42a048e7fa908641363d86ea4b059d8507f0e71118e196e4ac13640d8653805da80062a9f9419204fb0137e0066e5b90dbd4e1ba9f888c019e32342363391c04937bf066e1b8cdb94dcca1ff419a66e977f068a56d436dd4e012b900db75205efdce5cc4187c067801c7fae08641feb9109041823231d84e93b04ccccc48b8cbc1881c401d8c9815f166b065fb5fae1a81862b91b040249cc1a667744a25a023700db87405dd419ff5750db752804abdfc9cc1ca0197b2b062a82ba91a0401019bf005060bc03fae941003066e0026b26d006f819b81690b7065d02b42a41a01c9eb5dc568daddac57fc19a61210c19fb32034bd9198546d32653584ba93a04007076b067d4187a0b5065c9eac3fc59c2ac29c1997f5dbc6f019b63f6ffa5a81dbfe98a051a54f54c4700a94350592ea4e8176ba94a04bec31d90e0186ba94a052f8026113f0ad0a307f781a01826 0x12b253f56f06194bec2a80069f42c4fb56d97e92f418a25b807b1dbc14d9082813be581863062cc2ea50e01300060ec1a34006421105f89d61906810c86538056c80069d8bd029d2d01837068c0182d48bfc2c0d56f56b063881ae9065d94dd7bc187b301875761067f82e047bf13a060e41a3a0e70b93b0467d84ea3b064ca842c16fb062ac700bc42902a0a2fc56c062fd4d09061c819fb6e673873e5681f5060d01a2d061c031d882016e90064202054e250a842c1069e418a7063fa50ae86c1842ba1b04876eb94a05bd01b803fae541068c02f4a8ce981d0007c2e92f45601ed06080183cfea94390558c18b652b066901abd7bb063c81b2f067e87b419f03b5061aceecaa818f4a94310906506842c158187f060f618ae86c10ea6bc0064320041a220b7001a3b2e30762e407a079069841ab67e44f27e6069c01826067fd7f1ff17c16b0a9c19b1065c4193900da87204036ea5c100eda93041bddec18ae00edb9307b6e50e4100fea950498c1ac186c06099fc0de9a06c9019ef3a70679503bc57e52836f5e6066f49cddb3fae4c64115fcc89002990d411bf33353836013f864b93b05ca18c6812765f6005065d14d55dd6e41d90c60107643080436194a0127f302bcdb4006b5751b95ed3b34ff56f7b706984df819e6060dce9d4990c281062fca060b09a0998dac780ccd0ea44281))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1069edc80cda6fe4b050f4006ab43a8cd81ab36620740648dd536061f97f81d419ab5c706df01a3d0699dba81878069c418aaedb94190430658843f8007532005df82b8efc4b40633062d56bc19ee0039d9061e8193f3f50ad089a44ad7c82b09fc00e50e6069d18531061e509418272f837b26b43726e066c17854a90a109819f642900cc03883941a61060c81abc6e437c060b19a12063fc1872069ad9a818a406db18a940864328056855cc1c895ef2664202f6158ed6066901877779069c90d43432086410804ee94915916f98d89a000e232c639066e81b73068d01a3e06bfc182d53b06cfc186f069a018b14b606cec1827665009641304fdd095ed81a2b6f4726060d10891b149419ab3a4060d9588032a7fd334064d16a4fdc197e00db87005ce194a81063d81a6c00ed865048b8032663f24b57906db41a2e062e4ee08ac1a26005420004309fe0cbd691ec019b1002dc1827063d18f47255a41a01ab16b9371061e58c4c066c8197a062cc1f9dbcec49894ec9d18b400b63230609818f363c18856806757606ac1ae0dc01878009642707b6a50a412a562e254e019af065dc18b062a07b642a90b049c08b88f800b50b2060881aac6b436c6380096433041861068e818b3061fdd943f01b70068a0fc0284ff56fd6e578d7f55a459031d4420107b063ad8981f060cef97e032190e01 (cond (Nat.blt j 20) 0x11266aa2c1a65060c019f7061d81b2057efea921904306ae81ab8843a92b0418b66783be00494498dc448daa418b306ab1a9c8068b8026108c1061d84a8fed0945c01b2a066cc18f643206984026100c1579fea94090403b6e0c143e46b067c002610d41062910cc9e92f9ee0c905b41a2d832910b044ed09c8899bdbad59400fe36a062b01aa5061c018be06ce81b7e08ce4490cbccc019fb06794fd5ec0cc81a7b068c4d8d2d8ed0ccc56dc80d801975003f83f41b3b061a55dc1b7b062ac1aa4063b53c81b77061ac1af56a10628418bd063eca06dfc1b7106dbc0329504100c5422047f5eec3150420123d7f800c7424041b3f00c6426041a6d0698d9801a690639019ef066dc036e1c8142c7ed064c119a506e82c1460416b0196d66a07d0999018f0062a9588ac4eb02ec4ec38dce01a7f063b0be0ab8bd003600f3060ccda84065a96dd68c19e2737069f84ccec5bd4ab8006b84d80cfc3c93fc186206bb19e19e81b0189bd0eb0183c06106e981a710699d100a8641047060c419685bd58192c18da3faa5064100a9415056cd5fc1b31067e019be0fb2aa261652910b0418ae0be53500a9103041a78063cdcc41d800eb060b16e110649c19e50658df99f910981a39067d5cb16c0186836f4000ed0ea681b7f06980187b069d19950b418019e6066b94e4400942150508df89e881a37 0x49f01a726e357e2ac27f27756952d63b2a02ae060adb955bc1a660059819b76305b252a062f01a6bfe65219058c41a300638c19b806dd0187d0065431041bf47340054327061d2a4ec15751403ac3ad161066d019b262b062fdcbc18f50608d6b4187b061f41ba5066e15069a81a3000b8645059e855402190c8162d06fd81bed454f95d8a883523081ab806ad0985d95ff4f4ec004f8ea419b1066bd8a018e47b806ac56a8cb54893a818bc72c063c81820574273069bdce93ad5c13b08e4183a27706af418307a600ea4ea019ae627062ec19b0063c5ffd1068b123d4f0a81cb41a660087422041bf3061d8f066fc1ba806785ca8193606dac18745be2215e65e462e28031d484106ac01aa65711f676b06ae818370c54208053cca8d52e98e8154ba73a040298c54122653c00a61030509cc428127b064e61cee86c100dfc19a4061b46066d96ed6d419a65fd0639dfd4706888806f84556a062c5c848d45d5fc5bd4ffa1ee98e81004c419a4066897ec18b77ab06a915f7a58c86412ff72c22b52326906089ff81aab060f1ec019e300de84bcdec19a0061a4036e1081066c402e1d141067f0021d0c81065fd7d818b27a606381fb95e0186806afc1ab57e87340c5430804183b060fd0dd842817f81e526373c5b20018b7062b5aacc067e0263f66122b26c069f90f018f506ac9dd40374)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4a908ecae0187e23d53306c9dec13ee12e9ca8106097b6950a41eda721904db99cd89cb9819e826800da85004017d17e3e9075067c019ee6670648dfdc606cc0183907306bc01b6206b8819655e9064c41afa06bd81af20649c9fd3d801d508410608a1d2a4ac15aa36a6353b823234b89d0ee4ac1062ba176dd28123406789e9d8840179070601bea067ac19e9662063d9d98192c060e8d53b5fa5fc63200cb75604dc48b96b898c306bb09e40150c981060d03461100176067a019e663f064a41837294e18bcdbd6b08b0984e857dd5062cdbac18f37635aa1402150c410e12e98e81060c50f8006cfc5cc753562c0678d8f018f006794df818b06e85a7081c2244db9d816a17d1257d064981834065b01ba1062a81af9654ad1e9a6dc2615771fd75e2b8065d9f005c819e4067898ec1925060cc653462b36b5a806f941ba05f700ca746041bb65f2065a862b32a037256f1c321d0e012b536c874a91b04ca4c9d04281005b01b3916d315dc1be0066fc19bd636063c9f981abf062a9b881920060b96e01b7b0629018e253033b069c5fc01af1061a1326e06b84863857e07106ec8700c543404ab8db55aa1ee90e8156b00ca7430430ca752804dd16a588801671683b2066e819b8631063ec18290618c2063b5f841aba5b333652b06295af418e573506dd8187f57c7e957d43f57b 0x15ff3a2060c41b224fd4ab2395e852052452506ca14895ed48d499ef401b23fd1b01b3068941a2367c064e0182c06c957f8e841860060c01b2123006ce418f072806598187406f8418ea7ee216c57cd6cd7997a4acdde803b690c100fea45054893cc1ae1ed632190444f94a74fc5204fe57700c7320053f9cf80329c881006b46b0fdc1b330819fd6765f857006af54e419ff06580186e06eec18e4064c8182606bfcdedfa018ea7225ed5e05e3060a81afb06adc1aa17282e42aa5ae2e57b8061f003f61ab1ac067f819fc675064c4182506bf97dcde9f9c18e77b3064841a7656f063a5c84193f061b41bba0638c1b3c369fe65329041836060b19d8acd6f93e14b4fa8b8c1a7f061e0ac018b806c941a73060a801a91aa0a1067f019fa673064bc182306bf018e76ff064f4186b5f506ee018e106fec1a5206cf01b3a06cd81b3206194d1c031d498106bcc98dee8506cbe0f150a81069882063f55acdd81aac0637e36733655bc2bd47f5bb069f0ab403f2067e419f767006391bf0193a063818a18b98c019ef3a023d00db852053ccbb09bce9801a406dc4fbd6bc19f7067d59b8192a7fe06bdc1938061997c01bb3062f01820062814d41b294fd10182814637367862c2eb067b49b470068c1b703ee0635ae06fd419f6067d19b419297fd06bd81937061957bc1bb2062ec031d4881) (cond (Nat.blt j 24) 0x5888029904c13a70669028028ccc804361e9068f1ad4197f3ed064a41a3e7b37ab6d7c1c33153d87a943a0428403a50cc16e9007a10cc1a3b068e5ac8196e061881b3b63406598197c070b01a6126236337b3f0527431a052a999c1b3c7fd060f4d8f593a4ec15b3007950c07981b6c0bd068e01a366af065ac183f06ce0192373b0658decd8c41bf4063f498d6a4ed0186306cd0c2c1b780054320042950ca016295fc5a1624064a49a1d857d81aee73f06b90989695bd56e460097630049a57e8025cc4c172a931a057d82e9cc60106cd16b9fa401be4290b6068c41a2f6a862a26373a06590183806cc4eb568818fa59be81aef7b656b5b72b92f7062c818aa060c15d81b33010a06f42d41a30068b9a9d8a418fb733623262739063e556f9064edeacee49a56d03210ca012f17b4006f01b62068b81a2c6a5063e5cc4196f061f41bea063cca06d917f055ef5f2006e02c81a2d068ada901960060d01b2d06ee3fa9886414418f772f67366f6fd3e575ba62a04e9401b71b8422068a81be6063bc1a286a1065ac18795b65b8070c418fd004321704193c060c01b296223a5060d01b2557a063d1cb17dc406bac1ae106aadcc80190c441006432104bb0ba55856d8abdaa0bb4a8018a4061e1ea9ef81ab506ca56f001b31b43fe068981be2063ac1a2467d063c5ca57d17981939060b41b26 0x400c206fc800c1a740020708c01f54601f60ed069a01a660709019316bf064b419a9065ec1973661062dc186f7e306d7311c1ca5062c5f95e8c1ba85a64f70a9320804587a932a041b7806d8818ef6257ef7e50097323056e826ac5b52795b60ad4d7841b677fc007c90f03a41a64064b41a5cb41a626bb065bc1977061ac3062b41ba477f4f384a932a041b75072802bc19a406ffd43ec2b53e7730007bd0e87c10ec39c1a62064ac19dcac1a606b9065d4186906d881bb406cd019b763b0c1caa0678c0150c90107406dcc18725fd3bd6a842b0a072c075007b90e01943941a60068f9adc192b763065ac19a10679c1bfc06dd095b066f2b26a772d3f93e73e83e43e93ea0a00ac3ee53b06df866333ef0c8bcbf41b62)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v1111]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
