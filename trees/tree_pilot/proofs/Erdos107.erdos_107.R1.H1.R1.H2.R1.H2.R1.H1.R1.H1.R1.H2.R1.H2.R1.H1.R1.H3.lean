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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,false),(1111,false)],[(3567,false)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013c13900dcba30401003fb65410000002fc100fed9304013500cba9704013300cba9504013100cba930400b700fcb840400b500ecb840400b300ecb820400b100dcb8004018036ea0010032000c50022000aa12200cba850400a800cba800400a600cb9800400a700ba9800400f700dcb770400a000cb87404007e00cb8720400f100dcb630400f200cba670400b700fa9640400b500da9620400b300da9600400b100ba9640400af00ba9620400ad00ba96004006c00cb86604006a00cb86404006800cb862040440366194101100d97650403c28402a5d941001c002e1d941001b802e1d8c1001b002e1d841001a802a1d8c1001a002a1d841001981f00261d941001901e80261d8c101200cb856040076009875504006d00a965204007900c765404007700a76500400750097650040073008765004010032e118100000027c100cb844040000003f0402a61101001880261d1c1001800261d14101700a96460405402a591010040087647040000000f04021d90c101c00765460406801d9510101800765420403c0261cdc100d00987350401002a58d8100000023c100a96340403401d94d8100b0076534040000001f040261c94100600765260401001d949010000000bc100765220402000c8410100600321020401000c840010000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x10a965480402690d765480402670c765480402650b765480402630a7654804026d0edc8380401f20fcb8380401f00ecb8380401f10ba98380402650edc7380401ea0cb873804013f0ba87380402250ba96380401e40cb86380401e20cb85380401ff0a9653804022b0f765380402290c765380401ba0cb843804012f0ba84380401750a974380401f30a964380401ff07654380401b00cb87280401ed0ba96280401ac0cb86280401aa0cb85280401e70a965280401f30e765280401a40cb84280400f90ba842804013f0a974280401bd0a964280401e9076542804017a0cb83280401370a973280401b50a963280401e107653280401720cb87180401700cb861804016e0cb85180401b907654180401a90a963180401b507653180401660cb87080401a30ba96080401620cb860804017f0a965080401ab0c7650804017b0a964080401a707654080401a507653080401a307652080401a107651080401a80ba21080401a60a921080401a40c821080401a208721080401a0086210804017e076210804017c085210804017a075210804017806521080401760a4210804017408421080401720742108040170064210804016e054210804016c0a3210804016a083210804016807321080401660632108040164053210804016204321080401c03b6e9410058003b2e941004f84ec0372e941 0x100eaf72e48641009bf729c864100e9f72d88641009af7298864100287725886410099f7294864100dc261d4864100bce6194864100db261d0864100bbe61908641001d7724c864100d9a61cc864100ba6618c8641008e48fbfb6e8241008f3fb6a424100dc0db772ea4241008e3fb658241008dbfb654241008d3fb594241008cbfb690241008c3fb590241008bbfb68c241008b3fb64c241008abfb648241008a3fb4c82410089bfb68424100893fb64424100cd772e44241007e772a44241007fbfb58424100ddc961090401fafed51090401f8fed41090401f6fed31090402b20fecb880402250feca880402223270edc9880402220edb9880403230edc8780402a80fcb8780402a60ecb8780402e30fda9680402e10eda9680402f90edc86804027e0fcb86804027c0ecb8680402f30edc8580402780fcb8580402760ecb8580401ea0db98580402750ba98580402e90edc75804026e0cb87580401e30ba87580402e30edc6580402a70ba96580402660cb86580401bb0ba86580402af0fe76580402ad0ed76580402ab0ec76580402a90cb76580402b30edc8480402380fcb8480402360ecb8480402370ba98480402ab0edc7480402300cb87480401a50ba874804026b0ba964804022a0cb864804017f0ba864804027f0edc5480402240cb85480401790ba85480401bf0a9754804023d)) (cond (Nat.blt j 4) 0x100e8f729d4e41012ef72d94e4100dff72994e41006d772594e4100e8bfb690e41012d92cf72e90e4100dfbfb650e41012bf72e50e4100dcf729d0e41012af72d90e4100dbf72990e410069772590e41011811da61d90e41011d261d50e4100fde61950e4100d9cdb3fb6e8a41012811f772ea4a4100da3fb658a41011e772e58a4100d93fb5d8a41011d772dd8a4100d83fb694a4100cfbfb654a4100cd7729d4a41011c11b772e90a4100ce3fb650a4100cbf729d0a41010890e261d90a41010da61d50a4100ee661950a410119118772e8ca4100cb3fb64ca41010f772e4ca4100fd90b261d8ca41010aa61d4ca4100eb66194ca4100c8bfb50ca410109261d0ca4100be4bfbfb6e864100bf3fb6e464100bebfb6a4641010b90af72ea464100bdbfb698641010a909f72e9864100bcbfb6586410108f72e5864100bbbfb69464100bb3fb65464100b8f729d464100fef72d9464100aff72994641003d77259464100b8bfb69064100fd8fcf72e9064100afbfb65064100ad7729d0641003af7259064100e98ef261d9064100cfe6195064100ad3fb68c64100fa0f9772e8c64100ac3fb64c64100f8772e4c64100a97729cc64100a8f7298c64100dd8eb261d8c64100eaa61d4c64100a93fb50c64100e9a61d0c64100ca66190c641009fbfb68864100ec8ebf72e88641009ebfb648641 (cond (Nat.blt j 5) 0x61d64c6c10158e18a4c6c1016f21e50c681017850dd94681016fd09d94681016f4c9d94681016b5d6a58281016add2a58281016a506a582810169cc6a58281016b21d64c2c1016aa1d6442c1014b6196442c10169a1d2442c1016921ce442c10168a1e50c281016821e508281015fa1e4c8281015f21e504281015ea1e4c4281016a15e21e484281016993ee1a4842810169152084281016894e084281016810e084281015f90dc84281015f10d884281015e90d484281010fd193fb6ea641015e3fb2ea641015d95cff72ea641010e50fbfb6e9a41010f3fb6e1a41015c15b772e9da410138d0e3fb65da41010c50dbfb6e9641015abfb2e9641010cbfb6e5641010c3fb6a56410159158772ea5641010b3fb6e1641010abfb6d9641010a3fb699641014f14e772e9964101093fb659641014d772e5964100fed083fb6e9241014d3fb2e924100ff3fb6e524100febfb6a5241014b94af72ea5241014b14a772e9924100fd3fb659241014a149772e9524100fc3fb6552410148772e5524100f97729d5241013bbe61d5241013b3a61d5241013e772d9524100ef772995241007cf7259524100eecf83fb6e8e41013d3fb2e8e4100ef3fb6a4e41013c13b772ea4e4100ee3fb698e41013b13a772e98e4100ed3fb658e41012836e1d8e410139938f72e94e4100ebbfb654e41012ff72e54e41 0x162765ba84a0406be876a94b0406eb87a964a0406e985a964a0406e775a964a0406ec875964b0406fc6f9cbad93b0406f7cb6d93b0406f86f5cbad63b0405b9ca7d43b0406f1cbd943a0406aa876c93b04067876cb83a0406a6876b93b0405eb76ba83a0405e975ba83a0405e754ba83a04067e876a93b0406ab87a963a0406a975a963a0406a784a963a0406a574a963a0406a354a963a0406a8874963b0406a6874953b040629864953b04066c6a2876943b0406a0875943b040623865943b04067c879543a0406ac6a9cbad92b0406a7cb7d92b0406a5cb4d92b04062e75cb82a04062c74cb82a04062a73cb82a040638876b92b040636876a92b04066387a962a04066185a962a04063f84a962a04063d54a962a04063b83a962a04063943a962a04063e874962b04063c873962b0405bf864952b040638873952b0405bb863952b0405fe634876942b040632875942b040630873942b0405b3863942b0405f662c876932b04062a875932b0405ad865932b040626874932b0405a9864932b040622879542a040620879532a0405fe879432a0405a1869432a040621437652a04062a627cbad91b0404ebca6d91b0405be876b91b0405bc876a91b0405e974a961a0405e743a961a0405e572a961a0405e352a961a0405e142a961a0405bf32a961a040569862951b040567862941b0405e0))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101c9bb6be5ac100183acbaf96b040722ed8f96b0407ee87fcb6a0407ec87fd96a0407f96fcedfa96a0407f7ebfa96a0407f5b8fa96a0407e487edb6a0407e287eda6a0407e087eca6a0407be87ed96a0407bc87ec96a0407e9c8ea96a0407fdcb7da6b0407fe7fbcbad96b0407f9cb7d96b0407b2c87d96b0407b0b87d96b0407bd7f3cbda96a0407bbc8da96a0407b9b8da96a0407b7c7da96a0407b5b7da96a0407a487cb96a0407727a287cb86a0407af7a087ba96a0406e577e87ba86a0406aeedaf95b0407e2cbaf95b0406aaed9f95b0406a8ed8f95b0406a6ed6f95b0406a4edaf65b0406a2ed9f65b0406a0edfb85a0407b4cbaed5b0407b27afcbad95b0407adcb7d95b040671ca7d95b0407a9cb6d95b0407aa7a7cbad65b0407a5cb7d65b040669ca7d65b0407a1cbd975a04077fcbd965a0407a0bac965a04076587a965a040666edaf94b040664ed8f94b040662ed6f94b040660ed9f64b04063eed9f54b040772cbaed4b04077076dcbad94b04076bcb6d94b04062fca6d94b04076a767cbad64b040765cb7d64b040629ca7d64b040764761cbad54b040625ca7d54b040623ca6d54b04073bcbd974a040739cbda64a040737cbd964a040735cbd954a040733cbd654a0406bc76cb84a0406ba75cb84a0406b865cb84a0406e6876b94b04062b76ba84a04062975ba84a040 (cond (Nat.blt j 8) 0x172b631a0485e42f6a64d91b0698f646c1a65d91b041d81dc1ea1ee98e81077078087432805e07965432090405f712f4e9181cc2e990a01060642910b041a06ec02e908010fcb4280407f05f207612a3e41ec4e45192a4428151559832b640a047f1801fb57bc49d1bdd9d4fc9943f2dce0126200ba720041c01c49bddb4efc79cea4ff52fdef98aa5068162a951a0558d8aa4c681a62d91b053d539d48d6bc5e44dc7b4025840c162a910a05caa4428187a910a043f21c2014c3e1c82010ad5391751e930019080c100a642405ced90a81a64d93b041d90ca0187b643a0421cc820132b620a050ca442c10fcb3280479407b65b8703c0ea86c8e41408742080402dd08c174b632a048b4f0fcb43805343b620a05401ec160ea3a41ac3e21ec4a487ba42a061ee94a8187ba32a050aa4428152a910a04caa44281076420805bf41d8c8201a64d92b0699764ac1a63d92b05d6e9928187ba64a061f2996810ba654805d2e98e8108754380421d0c201543610b04077c00ba872042d4ff47fdbf40258854127e2206f800187aecbfdab040061e32ebf66c101d83b6fea6c1001874cbaed9b04073cedbf98b04073aedaf98b0407f9738edfa98a0407f7ecfa98a0407f5dbfa98a0407af732edfa97a0407adecfa97a0407ab061872f6a5e8101cb3b67f5ac101cabb6fe9ac101ca3b6fe5ac1 0x5906a42c1cbeda6a058f001e50edb87805fb90897f1ab9c9018b46ec063895999524cac1965421907e5950a416ed6eb567060d4036e18c1b86d92b046d6e1b64ec116e00da92306a4f64ac1748632a05d2ea4a8175ba92a05952a4ac1874a92b05d6ea4e810edb74804032dd0810cb74080432dd0e017fe0ba653806df6996813e0743862b044ec3c58f418330eda87806594c8641da8f96b0431d4ca01748532a043e216e98e810fec74805dbb1fb61681852d91b040832941b054ca506c1779b8d953a0400619d9a46853a5f843d56e4fed9cc02ea1881062e0fe10e91e018b467800ba85205adc02ea10816fc00ba83204187f5802e9d5810fcb7580459d7d54ed3951e50e50a4036589c12ee2ea2e800a96300402a5900176a6ea00d642505fcdfa5f8402e98d0100ba644047d4d950ae5868136252b961a04cfc2e8c82010680ba4208043f2d4a010ba5208047e5d0a582c11b2752960b042e9d0a010ba7528049d48cc2dd0ca010b7543805a018c05a02f18e8187c0c3f2dd2011331069cfd5795ddc062e1660ba638061e840fcb728044c72dfb5ac11e44225e6778018ac58d2ade8d5ec9fcf9cff50edff1f2a10ae7948dd00ba62005cee98a8174ba62a061ee98a810fcb62805e883f21ca0172a941a05caa5468172ba61a05caa4c68152d4ff53b1b317522772b641a05cad94681)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5df1e899d1db6e5281942ba1b04b3fc653942b04eb418e3061652941b04c9904281941ba0b0406272737b36a30658de9c01d90d813a600c764105daea5281fa943190650ee86c11e0c6db94a0407747b075c864a0432190e010c86428041d50820107f07106f9654319043426310a04767001ae7ea4c4241931ba0b047f46d49d5536e4e810ed54280400763108041d0c4201863ba1b05d3218e81008ec192d7217c19797395d4061951e40364854176277e07e06851773ba92a042821aea52814c28c18b6062b01ac2b01dc7075320805c0db643806590c824171e00fc957a059cf0190199cc8d5c8d019266fa60197206490c73e7606fe4aa22a065062067063852a91b0592ea46810edb52804817fecbf96b0429432d90a010eda8580403b6a5411b9069062952642a91b06d7699281008a818fa00cb75205c9e14a506c17321fea94d91b05d6ea52810a172e5980671b60a0852931b06a4f646c148021484c1b82d91b04036e19413bf852ba1b05db00219508100d94150418f06e4dc8521904193b076361061c5c0cb54280552ea468154ba93a041d50420107543280450002e194c163e063f032d94a0100036a44c152ba91a041b47c9af1be9cd818f06fc0086522052b86d94b07e5948641528641a045fad93646c10670fec73805cf2d4a81061a6590c86410ba64380432d90e010b4 0x1501972061e01c805612f306795ee559c19f535fd5a9c196b0659d9cc5194f53070060c4901580bc819e47b8566067d0c06b7fa342b032150e0125fec18317217f36376a50a32ab201969065959c6152e8ac107543080431d50e01c7fb85a054dc3f1d0e0106974c862a0400db9438041ec9a402a50d41536060b0ba019ba7ae53c067ab236e5a810c86548040259504100b95450418246f4063b9481f99fb048dcb8f0dc74280431d0ca01c7db95a043e031d50a0106589d76e528166b0ed753804006f07023d0657ed01ae19a836d94e0165ba94a07ea508241fa9410905180c95042811f6016b8ad819a877c064f092aa29ef0e7e066a064b9fd9c8019a67ea7be0698c1901e01e8b103228141938064d01806067c7da94a050060e418fd4d2001a615ac2b406699de8193a1caa1ef99a087ba062076078240258c8c12c192b7f36fd0668df9deec5fa93219041934064c1c6fea508641c7db94a0418418342ce063e0d0169cabc19a1775064d7b6a4c6412a27b866200c865205ecdb06f0710c86328049f8032d95810b00c865280432194e0100c865405bf019207e86f27b0068d4187c2282227b80ed865804e007642604031d9101063b49f618ae86c1060a1e91cf218a8175c863a0419200753108043d58ca506c10c853280614ee86c14e192e86c186db94a041d90420120062e6ee27a) (cond (Nat.blt j 12) 0x10619001950cc198543190401950c410054315041ae7062e818b006bd8015084410076424049b4ce858c19aa063994d027d54e24ca8400608c19ed301a6134cf418272836e5520173c852a06550c8641066f007ff067a5dbc8068f493390608c18216f1541839060066d419b3066c4010c85816be6ba4b8063e818b20764308066150ca415a6332062984ed7061e1d3214a81c8db95a0407f90678da00dba95041a3600dcb9104cc5fecca4cd418bb063d4193f69fe56c579d9edba4d3c3a1c5694ed46946d0ec064c41ec9063e418e10c19ad066adadd2c418f3543ba2b0568064406e77a70bc4b54bb065ec9c949d4943801f5952e86c10649818f0542ba1b050c9442c100b954606546e82c102196e92c11e1ae95281063a419a1a543219042cc19a84b0015dcca419fb7ef57d068ac18c182b064cc183166f6bd77d060cc284280025948c12402e591810ba394ed0f42f82ae192e8ac1065f0019508410ae4a90af065c45ec3bc2c254ae86c1652931b0418c2c018610af0043101041b41de1aea4e8100182a56e6020e90a50b207a27a0019ab7e156d0618cbfc19f17e557306885969b7018270b9060a4036ea5c100dca9104036e5901060f1cb1ff819ec6b00b30c864180590ee86c122590c4241138006421104707515d72a52810f27f70cb7538071f6d92816a150197712c003f5512b 0x447fd229863d92b0618ea4ac10640601f810cc4006bc81968062d86db1fb656811f632fda8f95b07f6a48241232873a92b040c7db86a04036e14c13b3065fd6b41aeb0658419670ec754804031d4d01c7eb86a0490063212054df6e5482417fe550ca41d9543090550e442c13bdb8ed95a0530618218b646c10018200730c73208042ea5520107fda951090400ba943804187f06ac5cb43ca196a52c10cb6538046cdcdc19f5068ace984321907e50c8641d943219042c0193e865d94b0418a5c7da86a076a3e52c100da84304bc0fc03fb1d601c7ed86a040068ac186106a0a206b0618c1dc1a532451687b15c31d90e01064f0dd9c813061f819ea75cb94a0401d5090100183d0689c507e066069ec19cddc186136f060fdcbdfbc18bf073063844ca1aea568118700a95450419b50cb9548041ac0060e41a230610af07a062069dc18cdcc183d36b060edcadfac18bb06f1292f11c6062f44b83b619201865ba1b0590e546c186db95a0419af0660167be001833067f5b0a91232eb327141d1c069c5d36d060dcd94183572506912941e8c3d819b927c0ed862806a50c86410ec067c476fd064b43b594e01100067e570a50702f1062841831721603f82c40067e1665db94a0428c182f063585d5ecc2c83b594a010fc3200019f5060b5bf41b0cec18af77b1a23590ae86c1063d0192c7bc)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x47802d03dccf1a2418a10aa0ab0628c2b001d8c981067a019e636f069e0cfc4067b85dc29c2942b08e818e2069f1675cb62a04192f0740ac00db843042b11f0df02bc2b800a3432951b043bc3f41ffea54424107f37db8da94a0499c006d8c1b3906be419b5068a41b2f50026194c106dc82a81aaa06aa01aa67b67b45a80a013316f2230679838d9d01976065d0186e061c01bbf069881a707c02188441181eb6a548641fa952190654a842c1063c8ff0dd818b0066a0986e0b686c1569019b81a30662066b9206e06f07000d96550418b1852b91b043066901941990a9c0670a1c7ed96a05c060dc006c9818ee06cb81aee3fc063c81b2400cb73205cf2d8a810be1e462ba91a07236a56812287018a8368503fb21e01001b32060a81b2806ba0192c1a93230be07b06dd018281a7063b019a4066f01b200098645040261954106d801e01aa906b06dec19b40075436042c1984196306584183b060f41bac068bc1a3d5e72419791df069cd5d4e73cb92a05f2c036e48c1edb9209041ec187a22fa95430905e1ae36a56810b248a33e2c0061842c8cb81e03836e5442410019b15bf639065e4f952db85219052402060f82bccadf0bd06000f8c1a7e062fc197706bcd5069a55ad60095203041cd65cfd06c73d92b05cf2a4a810aa061c0ac8ed95a04cd43fb21a0100ef419f3625062e41971 (cond (Nat.blt j 15) 0x1065821ee90e810e873280518118bb2bf66c1d96f54b0402a84b3b86d95b052e21bb656812b80edb83804ace1ee952810e87438050d0db6da54a044e83941af3064960ee94a81a52d91b04006ce818a610bd48f43ac18ec6f806fdc1a3286a954a044e550ea42c10bf1684a8001bab0628c1ec1ba106ddc1a7f069c41a35067f4196506d8419f72aa6b10669418418e9060adafcf95b84ab818a958a06bd41af306bc41aef7ff5f10ae06aa41a250e97e5081bf4068bc4dc5001baa07b72d97652c1705067f4a9214e442c16b25b4063f09b4006e9c1e01bb71286b9066e418b30b3070901ab5067148b6d954a041a22c7edb6a0610e442c127f063e16c09a400b50b7473063dc3a89a09f96bc006e88d06f901878061e81c818b8062e801d0c9810c3a8dc8788380506abc19fd63968182d4ae3655281068904a4006dfc1c01be85214610ea46c144a068a90caa46c1431a90b059610ca810084322041a7a068d94a0c4281852910b06e0f646c1063ac0060c1ed98c16f81aa4001b750664b322ddb652c1067a03b6dd6011dd6e90e81068d001d4c901181aa3261001b700086543041807906c0dd01a7d3d8a418294ad0b1b85d94b0419e29853219041a2f56b65ba43a042b0d848f128018e0069f82cc8c42c95d0006dac1b6106c841965066dc1925066f41b3706eb418610618db0b30a71e2 0x10f80638d1adda449478f23b65a81d96431904017c0a7071e01a601c1a3e4fa1701a106c901aa07380c025485c1159dc1b770033354eedb86519045ac1b330018aa4681a20ec06cc800ea1a2420001a3c69e801a3a062b8183c7787625d66f0072b41b6206cb81b3c5590ea46c137f150c9946c10ba432804f850ea54681434066e8cb51901d418b6001c2973d343b6d9201772062a01ba52f90708839c1c3806db01b6a06da018722d189df12e8cf4652407352a32b0754320790c87438050a721f656c1065e81a68b62d91b060f2d8a810165edf65928173a952a043b6dce0100ba73004006ea802e990810698c19a10ecb64804d98c4fe441922383b299201063001ba6068a01828865a92b041c7806c9c1af906cb41879865a91b05ae802195141069ed50ea46c172a76006dcc02a194c1767068842190c2010864328041a750e8643804bc1c125241b3606cd01b32060f0542c068e019a2065d8cf20ee98a814231818f787a954a07f654824179747501dcbb654864163183a952a041a3800ba83005285801bf9cd0186a067d81be4070b8010c84416afd54321907d50c864106b2a206a954d54c4fac1c3431dac1929061cd4851e50aa542810a1832951b0592a546810cb732806df650e81069f8219042010edb72806e3650e8141a950a04b85cae906813bb06b9c006ce4fd8196c)) (cond (Nat.blt j 17) 0x14f50648c1c3f2b1c8db65a042ea4420143ba91a04032d9481277067d41a6d501b2d11d6190e81271007532604cac1bb100def7190c6410cb432804032d9181001a22095801aa0065c01c320689819c1a6a329069a01aa426453653437d2f727b063d123772fa2674ea36927f26a26c06980053f070c41a25069841c2f066069a4ca01a6706a8c1be106ef418eb26a33a0d4d54ccdf0bd8adc9e818f3062951653ba2b04be13a09c09c5ea0a2bb06b88af0053d06b8c1bbb6bb7c6c02ea54e01070b01a3e06ef818e8267337073f0af018c1a6632531ce194a81069ec196b3aa06d95de41a63069fc1c3928197337f3a265ba92a04e88c881bae06e984f832dcc201f964219041abc76a06798d9994aa46c147d2f137626a738542a071f6d968185ba94a052f81afa0edb85804c80053206ae1ce190a81067ec1c23068e41a75070bc1a3b068f46cc03b6e54132436d204c04f96431904247d137509a8ba4984988e071cc006ce1db01ab414e8c5c4e84052d067df2fb65a8106cd9da81bfe2e33654592ea4a81133fda9219051e002fdd95431907f654c64106b948e48e803f6a541071a91d04b852bd33ec8eda6a04ada642190765950a4106dec0d96430905dac6123db86219049f8cd404ff06ca5cf4706fc419e5067a41aa5181a29070ccac01a631a723b63923a4f300da95307f6a54641 (cond (Nat.blt j 18) 0x400054313041ab836a06bd02f16c01a7a072881aec065a01c363ed3b0088a49cc8ac1b662235c5ac2d019764fe0b51b800ef41cad4f55af06bbc19bf069e41ca106bcd2e81d0c82010b41432d95201db65319041ba8082c46d13e82c10071140065c41a390ae101c0006588ee16a81a7407f3e5066b01970068e299764ec10ac06e941b94ca442c1001a01a43e569c1c7706b9c19b73f6071e41a6d069c41aa90ae06ac41cbb33806abc1aeb06d94bb8f99d3e40edb6580480ac3bd3af2e53a13220cb752804df432dd420116c758432a05ebc036dd141dc84319041ced0606ad0f646c1101a2e4ee1a2220001b3d2e657f06c95ae41a6906a841c6f071c41aa93681f506a9c1ae30e768cd87e8aa8600d954504de4ac443ac064d833f23684adfda9109041a2b4eb0a21a5015f01a66071e8fb07d053b7015ec1b21067ac1a7d06a94d9165c1be706afc7c438c7d8036591411f4071e0ec8b841a64071b1213824dac1bc6881a2836706d8019cc1c2e994a01a65d94b05952a46c13b2328541a057881b6cb8da43a04078914800da6430578c0281c703aa572068f01c6437e3ab70036d90c13605e13a406cddeb8da65a0432150a01da6f94b052f05d86a323b59681067ed94b646c1001b292b2315ac1c3b06bc4d066ec38c1aab065ecee81c3d068c41a6d072069d4cd01aaf1ed06fc5c 0x57e43fc187b5f716b16000db861056f01a81f42a50ca0100986470402610dc1009764704025d0dc10d7dc1b6706ca41a370759c1e8b8a0ca442c106dc81bfc6d294f801fd5b01c22071001ceb069066fc5a98ec2e950a010755ee12b06cb81d385f0061c81b30074f0187c4611d5c15a129dfa13d07849743a91b04a2c02e9d081732910b051b45e4cb7d953a04ee81e55981bfc06b017a44981b29074cd7ac18c186d069dc1cb406abc1aad7bd390f03b6e12017e0562843b91b05509d86c10087436053ac210c82010cb75480421cc4201743ba1b05fcd18edf659681b75d91b06dcf646c13ae16c53a327510a04f016f11f848a90f646c10f806bec1cb05e1b86d91b056f81b30743861b0550e186c11f606106ceae17646c1b8d965a04e994c8506e883210ca01b8da64a0723b69281061cc0301a600ef438651a040210c4c1651a90b046a4ca14428106ee805ad060c4fb02150ca0152585ba64a043b2dd60170ee1d0ae534060c16c09801b2006b8819f079fb0bfc1a6ec7ed84a0610f646c1003901ae7073c41b210ba9418048c8db4e940250c44107d07c0d500f9645042b08d0488006bf43956e41cab069fc1aa306b841cb706b8cdcca4ff2f400dc86504807000a9515041c194ea46c107b22906ecb654c8641f953219049dc6d12fc1cc1c59982a57801a62cbed64a0590f646c1))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1001c2df643219045fcb432610b04706f85ae5950c86415b67365240eca758047bcdd97f64b05d4a586c10ed9758040009654504a07098ce40074b46e42ac1a21073f85b81b73075fc18bf06dc4ba5d5976105bb0ed9648041ba006d801b3006c913a53a16c888dcb0182a72a06d0a55360b74419001d0c4c1061842e9d520100ba74405d4ea46c1172060a8506be3f65842411e31a9f259681068a01a66d965109041b4300b0ba7328041a630eca748046fbf659464106fada954c9842c10875328040073f81f019f213f06d88e2ba1c85631660629818bc06ac01b64075c018b0075b0196c6b0168060807dc5a419f8067f989188865a457c6287fc52800edb8405a541d52e964ec543761b047cc9007542205c06295753644c9d84281070b002419676ab1637fb067cd7f41dc18b7164067e419ed13a06cf4ad76e50c641094f458018a006ee01b7206cd01afc46f076ec1a62075c9bf018a20a543b0a30612ed06b801b7e3419c1c283ec4b15780ab07d070b80061fc1daf6eb06bed1b969518819650061a2074067a84dc1b3c075a018a806ce81d6453b13c13613e5fc5fa096901afa0d5d0f520380073067a44d44f44d81b390758d7ec484187d5f916d162116fc1b45d0cdc19f566530306af517ed061fc1af90ecb748055c984fe001d690759c1c44cc19e713b13406cdc1d61 (cond (Nat.blt j 21) 0x1577358074dd4a8c063cc2dc9d052756b30c91c3f1de5f94197550c4241065072c019819e26b600197d529066fdde41cafd543209040189c81cadf54320904072a651a05ce994681443d09b7f659524126d072a3d50c4241001d74076b84b01aa263c071a15b20caa46c106f855a42847b81bf3077fc193f075f8036ea4c14ba06e901d7b068b81d2606c801c20843b92b041baf631237568842a91b0418a8065066742a91b0418c5a8cfa16a50e810085326041d2bd9652190419b87e27a236200db967076590864187a943a0520087326041d20060901d2406aa81f8288eb48f81c7a68a0660eca7280418d681ca95068123b065e99f99ebfb25064106be41aa500a6520045803b294a01065ce97250e8172a641a042e94ca013cff80064ac1e6e56900ca765041aee069e81a7e0eba728042fc4e41d6ebb25a8106ad9e8a9f250e810b8fd4310907b27f52c1001b6a06dd97ad6e53db63219053062acc9d90681537642a043b2d8e01069c81aa0fd964190765904241488a10067065b01a7c327541a0421d04201d965419061ed95281001865432761b042e9d0e01070e48f41c3b69d95d8c6bb590c8641008543604021509810a25ae6fa6fe0739802e90d012d4a96a0214c8201061a9ccaa46c1532761b043b29ce010eda738042e9d4e011f7a75d64b05a501be66be542610b0421d50a01 0x10a954380459419f24bb5ac1b8074b196a50e8101be075655662aa53f07490a90ca19068106bcd59cba0fc01ceb093dcbec1cbb2fa1621b85a11b757d0049c806ee87001b7b0074321041cfa079f8e8c1ce06f406b90ba0197806e88bfce941af07a20ba430804aa41dfb070ac1bf3566079a4197952953ab8d964a04b8ccc14fcfad58078c1ce61e42ba075d05074a81cee072d94ecbd95893c909d8dd2a01bb6008531106e13646c12ea328410a041cfb00dfde801ce277c37e6ee2e22f185ba43a044e10cc31b01ed06ec432994e016315760a9006a54b46a86ad4f06b1db41cf71ad001de616406ae82e8af889c1c2c078e01978070a81e3467406fa99b046ec6e20ecb7380402e9cc810a627f27e062776379001de3076a48901c29078d41975161076d01ab70b7613c59c41bbb076c81a65074f41b37070dd906fdd5fc1be766926f5a06818e107e07f6c1f5efc19f57ff071f5685737f7c690180de1c061741d670722c1ce5072b5d9cfe42b06096cc2c4727f07701d6a50e81754a91b043891914c9906c10740019be06bb96b949d9068106bbc025904c10710ec965804c9d04281702e01980075fc1db91fa06ffc1e2b065ac4dc1daa06ab599c19eb06ef58fdfd5ed42b418b70740753939c1bb1076a01a3b074cc1b2d070b4f06fb55d49955d90441ccdd55585e8db925c1a01c73)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x12eb0848cc6b600014c84c106ca01be6074b0c8025be641d9ad81d5ac52e16a0006c9c1be52371f7695e52ddf9d69d8d8073616d177b7da53a04b1b85bf76f42e5bb729074a47d0000d9644041b3d7bd07462e5e72bd0e00da2e12e4068ac5a80078b81cf0064b03c51cc3d01cee7382ef5ec0a20ad076b03a56ddcc852e96752e07242e12e300ba722058b41b2d096ddab5206f0fa6af06e6aa4b15a1018081d242f81f04cef92c1f816818bc04284362fa1a127462f57e7a101cb83b0196406727fb75d94b045b82fc025944c15b606ca16cadf6552811eb424073fc0078981afa066b81ce67302e75e407a0a5076908b97881ce8064903856bc182272a067901bb80a95328041a6377518407e06507f0e600ba750057d01da83260682770096415041a15d01b315752b65772b512a06a63e0c1beb001e2206bd819aa07389cb0b8d7801d81ce4064802f56ac8a9c98be81bb43b77b451a32507c0e31b8324076999ac1989d41bea573b74d91b055cd5d50e81a0590acc5a000054323041d350065434041cbe07380bd8c8848001d4c8810768e1ee99681875a94b04ad8ab47fc71bf00a654505bc0eb8ebd4f0b986f55b9581bc9eb9e817f6df690e812ae01bf019a0066d81aec06ea81ebb06e889074881ea63ab073a0807600ba870041c3556e079c418671ed075f4406c95e954a8a941cf7 0x12781c1cb606bf17bc1ef277c111e41cfe1e7b85d92b065950ca41077e9bd89e801f306bdd1078b4fc81cf107c9419fd079901def06fa445ec064a41af9072cc1d6d0c2a05a018790759538538819f5366c7d965a041c3c074c96b418f400f078acad01cb71f1067ec1e6206bd41ded06f9e1cee4ac15e906f90193200d9425056f09ec1e7b078b4fb81caf06cdd2d97b01c75067ec1ced07c841e2b863b92b041e2e06d907078881dfe077f01b2ab84d92b052ed2f01d3f36000864300610f64ac100854320419ec070d09e0036151415a47355ff063a57f80064881af87ba0ba54380418fd06bb5db41bed578542a91b049adb954ec9b5cc801d509814b46751e1077b41c2f0768c1d675fc0085211057e95fd6d418e6001ebb1e3067b4a981cab07adc19f7072a4bc44e428019f93c1bf906cfc1a7d068f41a2d725009761304196c432961b04196d075dc1d39073bff590c641fd63219043f04b04b9fe4186b0fd7ed62a065fc19610c1ac1d235b807c90bde0ca586c1075c0007ad4025d80c1060f1f883d4ca1d02816bf065f41d6d060fcbcd8b448c9954c9d82c185ba42a041dbf52ba41a044a9591ee2d7650e810cb5328040078dc19bf067d41b2b06fa41ea573d73b060073e41cf7064d418337610f22f85e05f50ab0b6076d52532a91b043e43f11ec73492f167d2e836572c06cd85) (cond (Nat.blt j 25) 0x1001eea06aa03d41de26a8065e01b6e7ee36e079b01eb906db01e64070f81a7206ef8807db06f4025d51c10c5ed00e8753805ef807697eb079841c39064f41e3f30b0076530048489530653a92b04f9c0321d5017ec075e9c4c1cac6f245cc19b52001ee37656a1065c41b677e7367079941eabfe96219041eb106da01b64078f01c34064e01c36069a81aa006ed802a5940100b9652049d4715d4ee4ac123a3e1069a430854308049440528237079bd7b001a2521754a92b05ce01e6d5ea001eba061b20ee90a816770659c1b3d73183b642a045a9cb4186c0c87538041c7f7bf327075b4ca0007cb07a4192c078b8021d50414ff28c344071f5b8dd0e442c172063db74d92b0406ec2c3b699601078bc1a3306ffc021d0901639b74da2b04085b964a04c813dd8db23a59681068b90dd882810fec83805b9a0f2dca81071c6dcb646c1008941b29401d69064ac1d67068ec18c1e63079941a2f2e8073b41ef9068e5ec41ba106cac1a7f069bdd9c19a972c075f418a5075c41d33060ac19bf594ca4153ba72a04183d7fd0edb538042d8871c981930062981e3616a753962b06e365d681060801d6a0cb5438054e1d0a81b5d974a05d0a586c10150dd8ac1543962b07d950c241068801d247e416a36f438752a041d69007d81afa077c81bea501e30078d81e6706fb01a2006db0ae4fd4192c 0x145f884077b9bc81eea181d38066d81eb6067881cb00a0b81d68853b92b0537b96ef075e41fa506b960ee9ca81074a81ef0070981f2363a28330ec40074d41837060d4182d2ac13606a073001f306ee83a652a0419bd2c6a8fac18b30eca65805ec0021d49810729c1eab3b10728c1c2506c8c7edd52986c183a642a04192d00542100469c000ba6540418aa060b068c007c9c1ea96e5066d4fb02fc1ca50ac0eca548047f4f887fff6588641060a4182112a78007c903801ebe06fa01eba07b801ee207ff8a881ef306e981e7e071e01aac06b881bf8365075a81f7606ad81d6807dc81c76065e82b41de60779019a8064801ea607e3e532c6e2853ba2b0419b13ac83a942a04214c420106e941baf0b10609c1825061c4f98d0a63a0543b92b047dc988f883b6d5201287323752a91b05df848c21d482010c875280429ddc81824061f01ce4076cad4b646c183cb52a040065bc1e7f069fedd764ac177b67e743ba2b04007bd818663bb6b4066901b7a079a819ec15db0d90ee4186c072f9ff9fb0d981dac367001ef56b30668c1b797f9074e41f637fb06ddc1db7065e41db507b901e6f071a41a7d06a841be9074ec1f6706a9c1ded303ea1d6e4ac1279079e96983a194e012f783b652a041af83be7e8c8edb6a043fa1ce0100fec8407a3f71a81069e3197652c100ecb64043b194e01))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x41a83b21ce01381fe92ee26207720186f06194187127607a0a2077fdd0ee4ac107be8fd96a041d10a81eed874b92b04dabf654864107bce0f194a81062d3f65086414250770fc079c4007d88e8c1da807ed0b801f3106f901ebc072d9f7f00759819e407b903f81ef8077f0706ca0f981cbc1eb0a0f01efe075d90062070d8b9c1c01b200a2720067c01efa0f17e8074e81f3907ccde47c7ec3fe060f09841cc9e803fae101e8fcb6a0508faebf66c13e400eba6404dc43ad94e01078d41b63001f3c2ba07cac1bbe07ad81cb065fa81d60066f81ebe0f807bc81df66fa067a81cb806f88df41da207eb81aee2c1d34075c01ef807cb41da007ea8c60fe0f07db01cb6072d0f801b3248907b88719ef8522a072c830b0a7c964a041f87dc1abd001f3a2b85dfa01d3207cac1f2906ef01eb4072b81d3e066f01ebc0f607bc01df46f8067a0dec1d7e07ea01ef62963f6341cb43be06cc1007da81cb21c1ee01447bc0c8a1f801936076801fac06bb06dcde81ee80076432041bef1f5001f8193a07ba86d4007cdcad41f2606ee41eb1072ad47e5074ec19b907ae41d2f07ca03cc1eed077c5bd419e5378075ec1fa507bcc74cfcca07d9c1caf101ebd875b62b041ef4070a81d7c07ea01ae80bb06af08b4021d51017b806f949b48d0007cd0dd41d7807e88ac81f2306ed81eae072a03c01ef0 (cond (Nat.blt j 28) 0x4e901a2207cd024f03ed3e406ea81cbc76467307b90dc0184006e8418e7079b41d374b807cbc036a5141076c01ef0077b81e7006de81834fda941904706bfd9999c06fda410904182306662ba41a05601f06df018e207bb01b2007ed01da8076b01de4079a01ea244f481a7a069981a6807cb81f603819003f655410ba9528045062d03434067e81ba2fda954904f90182d4e7001b78062f81fb00769018b2481da8da9f54b041931060acf89394064a06dd81e66062f01e6207b981afa2cc069881f3a63d077901dbe069801f2866707eb01df0341f2406ac01ea0254f98cc03218901630067cc1efd86b943a041eb682ba91a041b6ffd53219043b6e0a01b86d53b0404a50ea46c1067a002a5054106db41e3d062cc1e3907af41af100a92150402a50941068dc1f2f6327f0076e41db3068d41efd63c07e841de576ba92a041ef806a901e744b6079c01a680a0a0ef81fa2075d94c8036e54c1255c81e6d0818a50628dbb18981b615a400282606da8cd81b68062b81d7800da943041b653b000fd945041f32371fd43209043b6d8a0172807a9ad9750ec1a65d43b05ad1b8c006d8418a707de41d6d86b954a06a765528163c061e4007da8eac1dae07ee0ba01f39070f81bec06ca01af607b901cbe1260a1901f2807c981f2207c8019dfe01f3f078901d7e075b9ca180f93f3069 0x40073e81ceeb85da4b06e36952814f45ff07b9800a0ac1d3d0a406f841927077c41ead0789428785a907eac1fa907e9c1fa506a955077d41d3bb95da2b049fd9431905adc1877762063ec1f2507ac41e6b078bcc074dc1cb373e07cf41eb9063f41ea9069ac48654319057ac28a7079c17a94d41b705340a60ed9548056b12dcc001ee000543020402195041943a10b053b01dab07ab53f41b63001ec1bb8063f81ea406a90282207aa168136b5097e418f407dd1ced9b81870001e81bb707a9d273657f063f41ea306a8ee5368ac10cb9438041f2506cbc1a7907794286c07bec1ea70789618f68ac1068c81f3207ab95c8407e66a0ed943807b2fea6c1061a81c6c7354ac4a907ad80078841d01bb1079e402610c4107ab018f607c801b2a57807db81f68071e2e1368ac107acc3b6e1a0106d806061993c159c007006eb418f307bf41b31079e41f71069e4025085c107f881df407dd01c7e5fd069c01e7c188da94109041b25181f6907d9daa1d52e8ac15eb6f8077e81cec07ab81b3c0095433053a9588006b06ea018ee07f801db4077c01e7407ab81e7807fd818e206206e9b6a50c64107dcc1aa5068841a23009643105ca4407da81a72da94219041c6507d876e190a413be001ba3063a41fbb076bc18bd06e841f6f72675e301e6f077c41e6b0a1841ba5074e50f7f50c8641)) (cond (Nat.blt j 30) 0x10758c1f3b07c95c6385ba5bb0038c1c20065997a0600fdb95043f6e1e0107fd01e2e079981eea07c902836079b01eee064e81e01fd0fc1afc069e81e418b256c4696fb07b20907ee81e81ae806ba81fb007f8b690c86414b607c8496ba6bb6ee7b7541cdcb41d356ef86ba43a05adc00be06fec196107dac1b7f0798c1f21079a41eeb0a000a9211041cda20777d064d82d01d003f6a4410b406bdc1a750740786f6b86d43b076e190641b86d54b05ac52bdaf41efa6a5db8654905b9dacdc95ebc00b706fd0193a078f01efa079881ee45bc073b81bec06ed81bf0062b1bb01af2069c01bc285bc5abd8c1af9aed8c5a8c1ef86e662f7246b27ae012ac2d81bf3064e41ef907d8d6ec1efd07b941e63076ac306600db8640418aa6ea6a806bc01a6c069c01b6e06ae8187707cd01fa006cb01b2a67d07cb01ef6358a56ad4b80079f41d69079841efb0b406fc41937079dc1d67078d4706bc59d818624dba6a50c42410a2e418b05d48c1efc136e10c641067a41f670799c1b63c7ed94a04dd81de2377013d13cc1f2907db41efd4f54f676ed94a053d81de0001ebd0768c1e3b07bd41beb064c41eb7076841e2f0a28978d6a81a65069a41ee7522061c01f2d07de4010c80c14fe06c901b2207af802a504c100a9511045077f36a508241759dc1d2907c841eeb0095423057f42a3f6544241 (cond (Nat.blt j 31) 0x41f3f06cdc1ea107c941ea707ca41f610a48828fd073f4bf41ff50b506c8c1b2106c941feb07f9c1ffd2e0962d41b045062f446f5c86ed4b041d2d078de59750ec16e607de000f80c28750af06abc1c3507c94197b07c841cf907fc42c41b2107fe7658c8641062e41afc07f881ea20a3f4be17f01fa6077d11adedc1801ab207cf81f7606db9b902a800f6070cc197907ae41da9079dd7ed9556501f3d07afc1ea3076ac906cccfb039d0ca010628c2b039402a50cc16b00a3e81e650798ff690c64107706e07cf04943da1b041e21364ca842c153706c881fae002823062e7fd94a041ea000c07adc1da3079ec1efd07dc428790ee070ac19715f344d381f7b06ebc1e732c1ff307fc41fef073fc1af907ea41f2507c8c38460769c1fc1e3f065a41da507bd41ab71250f68ac176fd94a041b98d41bbb071076d41dfb0a4995b41fb756900907be81fee06bb83ac1af60be00a95210428750709c196d07ddc1bab00a9213041da207a078e81cbe07b781d3c076802e81e7607fb81cfa07e901eb25ee308241e6a07bb81dc1ba00fd9438041d41f21942da1b0418c1df600a91030550e842c14fb07c981ef6069060002079c41ef307cac3901c210659d7a470c407bb41e650a2e12e41db7076e57e57801a7b069fc1efd538062981f6307ebd4d41b3b06ce41ef5642d5a781e3507d0776b1 0x41d70064ba4cae86c175db93a040db8321906e1768ac1141f23001ffe06d80024c84c107fec296e0086521042869075b81c22077b8bb81afc548320a041e7d7f007bfc1927223077ac012f071b01f74066c828a40a2881fbc079f01ee606fc1a0a2b025ba064812b52a45d048c1ffa004b81c6b066c58cc1fbd641e2b4a27ee0a2ac3941ae507ae4292b4c706ba41fad081f6f4af32f0770a0a41f7507cf4bd039c1b39670063c01ff96fb06e943840184b580a2a83901ae4071a819b007dc01b6807ee81be407ae0036594c10a2ac036995c10a4a12d01e7807cd01f3807dc03801bfada5430905880bb96a0296606cac1ff50a0ac55018ec67e621079941b7f0678721bb56c107dc1a89d8c01284c28a50bf06afc1c65066ac1f6b06d8c1fb506efc28a707cc41f3507db429230719c507da418f16e606fdf69948641065c0296347007fc82828962d51b0504fc063a2a7b5528167907980024490f0a2842ec1abb0718419a707d9c1b3f0a3fc28a300da645041e6e079c01ea807cb01eae07cc01f680718829204a43240096543041ffd2e80bb66406ca41b2b07fb41ff10a08c82e63018d0b5bf018e4065ac507e84a076cc3ec19fba65ed4b07aa7f52c1572cbfea6a05eb800fe24287b0b506ad41c3b07cac8063801ea95a13ed6eb466078eea57b52c1003f070a1e42cc1ab3070e4197f))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x1001ef06fa0028f3065e400a3c818ad0028f1062b400a590026195c10028ee062ac00a584ff80075004321504007300432100400710a791f94a068881f6206cc8282c070e829a70a3c90a8b61f7428a607dd03065841e7407eb819f806600a953504186c6a87eb5018750028e506f0a788825f8d675b0a2901a200a0a81c3800db984076e4c864100ba936042e8c420107e881f7207dd028320a6b01af47c021d4c410647c1a41ee907d9c1df9b85da3b0400680a6ec290c42017bb3954c287c07da81f700a0b81db2073c01c66342a4c42012c1f3707b84183406c941b27065ac0258c9c1009531707b6588641076e81d7a066f8193a14193308632080429a506bbc02194c4132cb85d93b05f07cf4007988707df002994d41574748653a0407028a2073942a4c8201075d01c3a0769829ae0843108041ae5064a98caa46c10c19b4066ea12e98e813ec00287d071e01c7606f064f212e58e8107c84006cf01d78064cc025884c107c9419e50a1e81c33077fcc841eff3e8064e419b50769404c29a67a70a0b020a1a01d7607c981f2406cb819e4074b000a5a01f370a0ac1d310ed7548041f3a074c8fa8297b0065213042827381b6b0a68c1f3707fdc014c8441006321104b078b5cfde841abd06ad41ab707a94a13076ba93a041cf6a4c864172c077cc1eab066c41df16f8865ba2b0440e9 (cond (Nat.blt j 34) 0x174cb93a0428b60ed6428041f401d0c90100531030428ff07bdd90a546c173577d7380140a99c1aa90a0bc1ef9399e828f1075ec1e3d07bf4292f0a5ec1f6f07fa41fed07ffc2ea4ca01070e01d7e0a3f01a7a069f01aa04fc07f985081c3a181fee06199a002a2a06d0a1ec19e5060fe192e8ec106ee0286a241c7e0a2881864653ba1b04c00292a075e81a764f8074b01ffa069f01fe2078e0c067d81e3a074903070d990a4c6c107fa418605400a8941a028760678036d90a01060e592e54e81864b93b040254c8c10a188287a071d994ee46c1060e84001d6e07bc02922069f0296e07d881f7e07fd028700a7fc2a2e0a8b02fc1ea8075c81a707b7865ba3b04283f07f844070941c2d0a38c19b9071cd094c4281060e018370db93280419eb001eec0c2a3607fb24cae82c17e60c19e9001fea07fb82a380640660650b30b10a3e81f82820069d828a007ff01cae07b99ba01d418b3078a82f03066d42e5db6e4e817e40679c0078a3e58c8641632ba1b0419fc0a59b1f6d8e8174cb63a041fae002f81830002f41c68002f14a10c681002e949d0c681002e032d0c601002d82e90c601002d02a50c601002c83210c601002c031d0c601002b821d0c601002b03190c601002a81d90c601002a03150c601002982150c601002901d50c60100289c002841a000a07f4001fc150c4201 0x15fbda9531907f6a54e41077e8af01a646fe5fb06af258b4c6c1a95ed3b041fb0002a7607e06bcc28333c810186e0a4ec29e507ee42ab10b907f841ae706ba5c90182e0a2dc2839073ac1c2500a931304607bc028ee0f900865330400aab83ac1ca006513400a9323041bff07eedc83f68c8241a953219043d019640080770aaa8283e0e30a18828e00a488287a0a0e1ae818ee854932b0661508641074b028e6db8653904293d0a7bd4f596ea4e8112c17507ed81ae007dd028266e6070b000a0e42f828fd068f41d6df985409042832001ae50a9a02ac28370a2e419220a5ad41440a4ec19418b7069bc1ab700f9655041d66f95421905cd800a9942a01ae2063fd164ba93a041b02a7f0bc0a0dc50a79c282772600cb644041f2c07ff8293400cb74005474ba93a0400680a9ec1abd0a18c1f2d0a98829ad4e53019285790a4a429bb0688c29630759c29af07e8c1ffd0a084a06ac41e75074fc1f335a7764748652a0429305a542ba91a0418b0069972369928106d9836d952010770cb42080596ea428184ba93a050a1942810a28400ded02a3707a0a0f87a5fb41e6807ca1f0a9c9fbc182976073b632951b0428ef73b5be7a677401d07c98a70293806ac829a407de01ff60a9c02b42a350780a0a01da8060841aa606aa81a68068b01a247ed07fc03b5952010a465db93a05936e4e81)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x107b9cf83fa4c86415b8c8da54a07697a4ec1065e400790ab8048cd07d064bc2a6300b64240402e188c10086420042926b8d654a042a37068b02c82ea4c60106ce02822069f838c2af60a2a8014c8541142ea546015fbd95310905689cd41b6162a5ac0a907aecf9993694e81068f81b38065bc00aad83e43073064942a370a8c41a2606ccc1ffd0a89402a54dc1076d07065b5ce8606a80006606d06cc41ffb0a1c42a230a1d42a2f0bc0abbc2ab40f70620a695f441e27380254c8410b3271071881c6000da955043ff694c8641442b01a21063983736069f01dacfda6439049065a018ff001ff407fd82dc2aaf0f206bc98a299354ec100d532307b54c8241fd53209041fb206cf3aa7f56c1a64ed3b0592e94e811a4063dc00a3982bd21050aa9c1b240a190181954187f0a5b0297807fb828e40a7d828680a3e02920072e881837776273c1e28069c9cb0270183f62906ba90467441a6207f802ac00a3dc2aa60a39c2869073ec1f6f181a610aa01e5c28f60ad06c8828624c29760aa94187d0a5a900a3936a4c82410096321044db853190428fb101fe90a7c428711461f6a4c424107c81bf81a6c0a5726068f188c1f6a060e4286458006bf428bd072cc28f900da933041fe60a7b84ac187e061c4576f542931b0765508641fda9319041efb7330699dc84006be01fe20a7a828ba 0x1141b7506de419750a3a41fef002dc1c980be7e81780bc06e8829ac07780286c0a3882a7212d0ad805f42b251680a3d028f80a7e029f60f7067e41cb20e5067d97bd7b819ee067bc6d41bac7a20a9c1c9c28e8864a93b05ff9f881aef067e818227a3864d92b041fb8002ec2e42b2216506f0bf6b20680b400db8550429b4db85409041b7d0a19c28bd0a9b42a6f0a9ec1ae30a3844a02b3b07f9d70e016d25607fa43d028e34829b50a6942979005310105fc198418230685e91d7c0036d9441db65109041ba62c29660e513800c85440437a106b9f69be56c15fc5af065b407b12428251000acd028ba0ed7ea63b5e307f8828bc7fd63f4b97c1b760a99828b607f8100b9166009310304283f0a99d9a97b019660a08c196a0bb42677d642d91b043b6d0a0118036994c1da65109041b7d428651a0723b592810a4ec4b42e80066a41bfa06dc849ad3694e810028b01438d2bdc06db02a3c0a2b01fb6182bc4f028616ea4e810e45029c28350a9a41ab10f60a2f4292594c42415be428531a058f9780293507bbc193e5e15a001806da02a380a2a01fb20cb7428042a84dc2aea12d0a70e0402a390a0b4282f0a0c429270a9941aad0f20ac9428b90a4ec0190c9c1064e0b0ba6328042a6b2cc0a4c42c048c90a5841cfb00a6531045905c1edc1afa550864176300e9655058dd6e72ffa5a81) (cond (Nat.blt j 38) 0x11750aea02b6f0a5901e625a70a4f029be1283c02594dc16360a7941ef7341eed501b3d0a4ac29290a48c28a7073ac1bb9db84219054aff6594e41d9653190549c021d09810ec964805d982a28fec953905c8c1eef66b07afc3d96310904196216907ba81af45a752001ca98c681427631a054941a74a7c954a0401680adec29b10fb098a829b90a4bc6d03d029296c1f777bd2bb77806e9d20a6a41b2307efd8a07b41d402028280a489a0798028340a4b83081cec1c6b1ef1d85ddc1841ba60a6a01b2206d5f8019078fc2a54c2010a4b002594cc10a4cc1e310a3e45ec1ba974a953a041e66069b41b2c076d828f257a07e89d84b653a046980501e3a0a4a02b2c7211aa0a2801b2a079901f7c12d112bc29a20028210a3ec19b51931600adcc29276f462906ca41e6306e9428f50acaca07edc70a6c45622073946941842863100365454112b842951b052b0297f0019b273734007ff428f7066c5894fdb6421905bbc1b240a4881e3e141fb2b65d93b0429b7077fc2a6e06df5edc1b7f0a3bc69829a30e60a3ed2543f2d920106bf803f654c106ee5cc881e0105f4006df028ec0ac884aa10a4c6c14a40a5dc007fd828f0066a80254c4c1531910b043f81faa0a0d8f559682974166b84d93b040101e2a1310ad902a54c601072d41a241750a5ec3ecca1946812c00ac985a42fc1cc38c2 0x106700fb953042a6e287e419ec84b953a04984283100a631305da02828491630119cc2a24532a90b059ce12e94e81070f000a307bf48bc1e7307efc297f079f429f90aea819a51ac875ba3b041b360e87548055841be56220a0941a6fb75d93b04006d9c1fc28791418c1dff1d8f4029944c100a6537045d40294c501006fc1ec1e6b73b73006d8c28750a7c43a1d0a01202a2407ca08b9cf18c6a42c1142d4406ef41c230ddd92eedd364ec112007ff0007707bc42973079c52cc1ae406b841ffb06b0739d9b400760aabc296a07a98e06db1de828b60029691340750aab8296f06f8c1bbfcb7f96b04c069d9de028b4001cc1e790a5bc1e6d06aa9e0a1b429670a5b43854c6a42c1070a9fd1d2e94e8106efc2b400a5907a429e61290a4f81c01fac0679c296a0a6c02ab17891c1bbc06ef81be206f8019c1b380a4c828bc0a2e8283c06d981e62cb6f95b042ac1bf907fcdfe402e194412200c29bc0b86277ab06a06ff19a002550d411ad1be0a7dc1dc1a01e4007ea0286607f0a662a63916474b653a046f400c1a81fa60678429f0062a82aa31770aea82b710a5981e645a90a4f829e0079e9fb14bd4b765be56c106cfc3c960a49428b50a2a50101eeb76d0d8dc772b0a79c2a2f07bdc1ef9199cc807b9c92ca065ac5c81ef306bf56c14a4006807e9019bf0a7b818a807b882aa1)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x41f710e86548041c240fe874804fa4fa8fac1f6d3ec0eb65480400bf07abc1ee507fec7b02bff0a8d41a36070069f99908d48e8d17f7ac108c212a54e816ad0a8f021de81207db000bd07cdc8cc1d61068848b81ff90a6dc2be4070a41c2b06e949dd99daa986c283f002f01ff807ab01b59848dd5ec1ee2069ec8c82a32285f1ea41e82aa22200a6c0707cd81d600af8c29b807ad97ec2a62063f109c1a330a2d87a42bfc0a6d880a9982e84a001d4c80162100a7431041f6e00ba64005db8306e841f6726d77b06107d060081c2706ff43d41f3f0634fb7b6002e02af10a6b01ee807406eb9ef028f80029ab1403e594410b607af01ea6067069d48b02a2c1767a31fa082a60201f660b407fc98ec8c55d41d02a7c07cc01d3a0abbc29b207ac01f34070881ee657b07207706eb01d428f60767ba078002d428af0a6a7d94c42411ac062078d19c97e01aa60708000b307fbc1ea306463822e57207cb41a72229074dc1a2a0a69c907cc41ee106ffe1e995281060d15ddd1f607000fd951042a771420a9ac2a3b0b87d7d41e310028f20a89829a4060c84e429ac07aa81f600096535041b81c3b27f56c1070002b41fe90aed029a907a9d7b029a10a88c7fa12994e81069066b86d41f3606d817cd5b000ab07f9c8995a81f25221074bc28a51b80afac2bb206dcc3ee9920106dc003eea541 (cond (Nat.blt j 41) 0x42af0554242a7a0780829be071b9a849dc1e5f072d1ba800a7bc9d08a02c3b202a79061ac2a2b0fb07bac2aed07fd49e00290c9010a3d01d802950dc100ba54005188036e14410aff829f307bc58d82ab1005320105d4aa42c10b0b82abf0a7bcd0718c2aeb1ec0acb01fbf0aadc28b10a7b4fe01da72aa0a584293f06ad1b8db91bc1ff01beb07b9c1c7d0728429250a8ec29418e706b9018f806bc00301c6006ef02aea0f40acac1fbe0aad828b007b9028302210b0d029e826d0a7b02aac06ba8aa0ab443f7078981aed06af0296006acc024c854106fa41ee50a1dc1ab82a50adec29e16e907ade152442c10e60a488182a069cc1aed076e001fe0b0c43c4282d241c3d06ee4a94aa82ae507b841f6b07eec29b50a6cc1dbd0718c2abb6761212e98a8106dc42070b81c340a1d01d600e46e6002ae30ef07da41ebf1c29b1071859d09a8a1fc0b0bc282b070ec1bb72a32a884b632a042bec0a6e0c3419ab0a6c81ee207ee02bf5381b91a4fc21d6a4ac1282abbc65d93b041d3c7380ec65280613194a816e04670a6882f81ebc070e91881874007d82c292660aaf40210c9010aaf83a02aff07ec82aaa0a2901eee07d882b210a6f01ef8061a8a8c1bbe0a9902b270a690293e0a4d0292800d9635049888f8faa12a4ca81261298ca81fd9321905ac81f6206ed9fa02a6206eb2196a4ec1 0x127807ea88072d04c830a9f8c16d0a4a82a240a8a818b23b0071f01c7e07416e16c0b85720ba060b400b0d140714854e80abd44bc1eff0b6071b49dc1fa91c1cb31310086422042a7c0f87428049c4916a0a49c2a210a89c2aa31b51b6062bc1c79071ec1c41c710718c5ac5a42d7f64c42410b60b5060a400c4ac2b620a7fc70f507ecc28670aa85052c87b954a0418341b30738800a7f450f30b0b89c4e06b1662a20a9fc78829f71290a1954a81ef90adf4297506ba02b3306ffc1efb07207ebc18b3071d41bf1082a7706198e906c47a41caf0a2b4aedc8cae9e9c1a20004a029221029740acc81c41c7406fc194ea42c106ff41ef706b98c0690a9eca8c2c2c06f9c29fb2a00a9f478029f50ff428530a0428aa2b800a06712507d8498c1f2b0b0a89b429f91c400954370592a54e817f006de09e41c6f0a5bc1f3306fe400a7d89ec2a781c6ec29f00b0a4443600b8751048b848428fb0a9fc1f429f10aaee14ea42c10aaa82c250620c283c52107bc02c602686ee0fa6ef072e018a2072e85f8182a071b04f01a740add0296c06afc1be806dd42ba80ae981cbe06fd81ef20609c2d428a4062a82a6e06eb1df8dec1ca6008b03fc28f90a9f41ec2aa90a7ec1ef90b09040610076422041b3507c902c3e2620087422043a02ac2a6b6eb26e07a072d400fc07bb01f220a3d88a42c3c279)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x1b64d93b041dbc06b800073b41f3b072f5eec1cb707f942965119f1d52a4ec12bd2b60f272c00a64370400aff01cb6072d0b9caf81cea0a2901eae0b0801f6207ce029626ef6f247c6f52ac06cd9ba43e01c3162857b0f006ff1ac89c5aa4058b981ce90a0c42b292bd0a28c1ead0affc1f6107cdc1f6d0a5842bfb365201834074cd26ee44aada981d2718f9c1d790a484a841e25081cb3072d5bc5bd01b356e80f7070c189d5e83bc1bfb6b12706a800b97b658c6410a29c1ded07ad5abc1bbc532961b045d2d3654e810112b80afe81f3c07390287e07aa01f680dba5a84d801d2e0e210d0aab0182f2e10adec5073d01c380a688236b3cb0619828a20729068028ec0100738c1f670a9542807d9508641073c41c350a7ecae8297f33d00d965404ad02bf607ce0287a07a91b959f48074882a30060aca881d2a07de81da22a60065437042b76077941de90779c21d4c60106dcda8cab54c5842c1060fd9f765fd96c15250ed97480401f59508641073ed5098c6c10a1c82b6f0aac80194c8410f6fd96319059f81838753a61b059e88f17cc1be7002c370aaa02a2e0a8989e81f2c13207eb170740aa99506fc81ff2009643504d0fb24a9c1db51c2e13a81c770abdc3081fb70709c1c750a5c43b81e83c48e81c730f207efc3cc1bf907ebc0082c35541c93193a42af613007c802dc1c6e 0x41cf62fe07f901dec2f00a0881e2c0abf02ac1e079030add1b2e00096313044c0292b00bf8bf01d2807f881dea2ee0a081585a932a05a0a2b400b0e01cf2073c0c8c1d2607ff81d282fa07f801de82ec1a607de028e0081c7a073a02be17671241461c1c69493bc1cf406bec2b700a7f04293fd29890e1001c81d250a2fc1f73073d5ca0bf9989fcc1cef07ff41d272f907efc1de72eb1a50a1b41e6f0adb4b842b6507ddc293d0a0e41e61301b647226b400a75470596622ee52e06af03a190a01211e81cbf4f906f884a03a1d4a010fe8758043b21d60106ffc92b64f9c87d94b0429210ada429f5c64d93b0617190a81001cfc0a5d01ff444bb4bc01fb6076f8b881ce607da81cec7ea2e673c00a64350448428b50a18c2b3b0a4cc1e375252b70a0bc2c2d0739c910615ddc2b3f5b93418760019c1cfa07ed0ad8282e075c8ad028620ace82932078d828b407da01cea6fd2f36377e80b0b01ce6073902baf481fbe2ee07fc81dfc00b965005dd0d13b0626a838b8d48c7874a93b043008752405dcc2b3b72224187200ba81cf607ec01db82bc07fb8ab1d6a4ca810acfc287b85b642a047001cf307eb4abc28270b0941cbf2e707fac1df507d844bc321d0a010acd81ce00a7a04061b6172dca815af0aceddb549d8c68100b8c1cef07ea41db12b50b0941f6707f9d6a41bba06edc28f1) (cond (Nat.blt j 45) 0x47d42b332ffb4d973a050a1cc681731960b0403370758c28fd07c9c2c7907eec572076806fe42bf807b0a09c1d7934196306b36007ff41e253290a0ec1e650a2ac1ead0afe8fa828610076320041cb67260a9f02a3c0a880733b0a1f19fc30aeb01ccbe1a1a10ad0a598ccc18e4854b93b05bd520a59c2879581bf600cd81b5b95a8c1e26001d3f0afd01dc2823075d49064fc19c2ca133307fe41e213250a0dc28a70afd81d79181d13b81e273300aded9643907f6590e4117c072c429fb0ecb6580418be0a1d9a893d61ed90a810a1dc2b7f070b85f028370029c1d7432e075c04064e81da40ac881c8cdc1d3a0afc5ba44e13b028d50a586c12fb0a3e41cad0a9cc29f708f805e0290280ca018bb073e428f73710a58400a5074e028f8072b029f60a9c82bed0a3e8cb01ff2077e8bf81e82bef078f81e6237207b6fd32707c062e9be000a4074dc2bec07fc4bcc286d0a0bc1d21112875b94b05884c89952a4ec1001d3407e881d24060882c66074801cfe3313280a0b01e360a1f02b740a3b81ef80b1a81fac0a6b02c7a5f706fa9bc402e99481774063ec032dd5017377ad072981b3772f0a5a81e6e241b2753c071d8bf002150901085420804bc81e3c54ba63a0552e9ce810ade1ad9f0629861340a4c04d47a109d8c281427310a058ea442817380a6e40074a81f78073e9fe02c3c 0x4287807a882c3737907bc01ea83ad562427073d0413a0a8f85f8287c064881d6012f0a78000ec202bef0a3dcce41d7f0b0d028e70aefc29b90afcd480d84dcc1ee90af9c2bf11cee82c2307fb42bf7654b92b05fe41be70a1d81ea00a4e01d68075b99a5e84ddc4dced8ed41cbd547632a044b8321d520117a075a81d3e0aac82922079a01e6a84ba32a06132d8a81072dc18b00a8a003681300b4e4dd000e536c075e02832078e8cf82e8307588188287a53700a65330400e3075d82b8d0a0e01cea0a8d02ab027d36a0a1b81e780b2b01fee0b0b47360066067d96543907f6550e410aef81dbe063d9c8c2a401d50cc100ba754041c2872676f0a30a2a81e7e1b10709cd8419e12e9ce810a5dc0075c02a070a0c81ce40a9a8d982a2e0a1a01d723640a0a81e323361f00b094cb028a6079c82c27078da152a4ec10bd6b24cd80cec1b41cbf063c46b9a1028356b5082801e41b82bb3074bc6c028ab0a1adebc00aee82bb875a642a041e828a90a29c1d2d4f406d00d801d6c0a0981e2e3320a1901e6e0b2881fe40b2c81c2252507d0a2a02bb685a642a04033e075a82824078b0cc0292407cb82ca007f881fb807681431c9ddbdd9c80adc02e01e76079b81e2e33b33432c078c01e7436006ffc2a64060e01cbe07f901cf00a790292afd63109041f715b2078e50ae8c681b8d974a041df1))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x42a3606ce81d660c76428041d630fec658042928c6ed84a04eac05194cf133481e7e0abb029660b0f82bb2842d91b041e7b0a8bc9fc28ad07a841ea507a8ceac1b600618019ad0b0b43e07b2df6a1281c62d91b04e8c1d3b06cfc40698c1d310caa81bb500c8623042ce600e0a5842c3907aac2a2d062a82b29070d8034e4c29600b0e02a2a27a1e73a007aa81822c7eda6a041ce9072c82a2b062a2df619281075b80282cfd00a0b4c802c2d6f00b36d00b07fdc02c2aec00b0a9f402c2a7e00a0a9fc0242ab60080abcc01c2b380060adc40142bae0040aee400c2c7e0020b1fc00f93a0076b02ce20b18429660a3d01ffa0a0901f700afb01ef60a7982bf4542c240b0802bfe0aff14b4292436e36650f9c2c3038d0ab99ebc1d200a09829e43b90a2a8296c654d92b041efd07abc1de900ba542055c86736767733754962b057b81ded0abd58e1521cca81b5d973a05cca586c1003c8e0afd428fd33f076942c3a0a3b42be50a6fc2bf952636737907bbc2bed0afdcd3e00b0a47182abf073e4296507dd428a30adfc03b65941ed63219041e73070c829fd07fc5e982bfb062841ded0a0f41e653690e507aa41fa576b328750a042f7d94c86410addc1c20076c400ed374242bf808187e077a82bf00a3e0ce81da00b0d428e80af8029ba0afd1484d881eea0afa02bf220eec2c24 (cond (Nat.blt j 48) 0x42bf1071e0032d90010cbac1bf600c6424041882d27001bc1b829a20b1e81eec765062068901d7006a88006f07406d06e068081d750a6842c790a9acaec29633f20b29c2a75063c8706fd41bbf3f43a907e948101aa506dc01b710ac84d901b6d3e1001bc1b819c1d41b41cc29a00b1e02a6a2ba0a588fc42a703fb0a4d01e782c1c3d0b2982a740a1b8a241bbe18187e07eb018bc0c1b6f071acd8cdac1bf83e0c7db84a042aff001ac1b019450a5f82c760a9a01d7e075c03b5d0a013f074db93a041aa03bc0abf01b6d001a01b8188293d3ec0a9bc1bb900b9435042868061d81bf506ccc1bb7075e81d6c0ed7528041b3b001941885942b201a42e107e881fa42fd0b1802c64077b01ff006bd82bbc06dbc1aed01e0640611640abfc292b079bc297d0a7e41fa107e8cdc02c3f0b18c28ed07fbc1af5077ac2bbb06db81aec01d06368292a00875430419e20aeec7089bc297b0a7dc1fa106fc42c6100185a6419c29740b1b029363bc3e50af801eaa1c826a00c7502043b1d4201061bc9f81eb00aa81cbce0a6b01bed06d881d6c075d317b612810fec50804070186d3a30b0ec013b51b5c1ff80a9d01ffa0a9f028b6075901eb80a2b01db80b1f0296e0b1982bba07a981ea400984210490abb7fa508641875e94b0467280a6941bf9077941de30778419b30abf42b3106f9803b21d81 0x10b5c403b6610106f80037219c1dc65439041bbaf965439049072dc2bed0adb42b6f061ac2ab343e071a81cae06d8c1c68072e41ca20b69c2cb7069941cba3b8072a43b1cca012f83a53ef0aeb81caf072b83d01cbbb7da85a041daf072d800ac0b51ad30f42c076d02b680ec0b5b003b65d0147e0a68c2b69b8ed96a043fae1e0100ed9640401950d41072bcda91fc1baa0a8ec1e310b4cc1df3241c780778c03ad94810a7b8192b00ed656051fd0b01bf84a054cb93a041bf8072b82ba2071dc1924c5db93a042cab0add5d314ca81002842884421081da90acf47841b3307f842ca1006842a02801da80acf038019290a5e01bab071801939654ba3b041a3b0a49c007f0a517f07c07e0a60790a5d108d3076982bf40ace861be0a0a0bec1fbc07ef832dd460100a9431042c780b1f01c2b0a588282806cb82bf406c941ba707893f6a50e41075f41a37064d01df533ba94ed3b042aea001e82881d85e828f73803b661810a6b02ca40a5b8ff58427301c6920cbe4c6842c1931a30b064c6902c106f982af70788c1dff0aad42aad0aaa41da70adbd4842a750afbdbb84da3b042bf407b801ebe842da1b042b27077fc2b397fb3f6de810a599f3ea060001cc1c41b01e01c81b81d790a6942c7d0a9bcafc1b3e3686f106ed81c203e53eb0628419ed06ff41ba13650628c1dff37006fe42d73)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x138ed8be8a981c390b1b061c2b2e0699000e50ec0f41ec0e90e438fe028ed072f02af706e46b16b0a0ac2ceb0098321042c744c29e20aea01904a89b81cf2072f01e6806fb01c3706498ce81b7c0aa801ce1182978c8da65a04192e06ffc2c63008543104a2f62a20b1a210a442c1428310a042b28068f800e90e61e60ee20fc828e7072d81a119429bd0ae8ce0a0942ce51651250798c192106ddc2a7b072f01cb7638061da95364ec1789a01be6334070c4183187a932a042df843d073a9ab43b694a01a8d932a041d7f00a8520041d67528631a041d67075802b21002e42fc39c6fc2f81ffe0b2f870a6981850f829b60adf02dfd0a5a8296e0ade81cb00c1caf071c81e680689029683770a9d01b70063e81c7eda65439041cac002dc2e86f5f06ec50f029680ade0e1429a407ba029b40ade82df14360b3d82a240a5881dfa07a0a599e3eb00db654041926064ec1e01e630db54280419200aeb01c23854ba3b0400b81b90e10b66d0e029b00add82ded432077802d6c0afd82b740f80b5d8196144f1d006f988241be260637b342a6c06ee81caa68f9c1c25071c7fad50e4100eb650052070a820729c2abe0a7f8193b070a41ba4070a01bbf070881c2e0709400b50bd078fcdc4db01db7069c4196e06ef81c21db86319041c23002d82c46d02d42e82cd6433076ec2b6f0f3064f029ab 0x44142df8072fc6b01fba0600ada0606cfc2d260a7f82be407ac01cfd0a9c82b300687f42e00b2c01841a7e003f848c4b88982a12941b870a8fd207bdc18b607f9429b707a8c02150881071c77210824100c8545042df4072ec6a1c0ad900215080106ce82d214b000432020429f80aef82d3a0ae881cf13b4073dc680189ba81da1004844808804a048c3f43dc3e01a02891fc29f70aef52b828630a0fc2d270b3fc1890b1d17f0a4841cf054807499ba450a19c0150c801071afb6550e4107b9c18ae07ef429af06ffc1e7bc8d965a0418e536c070c82c76541cac0aac81cf332a782c7c075f560acf801fc0f30f41ef3e607afc2bfda8d965a042a6e345d82c7ca8d954a0400f30fa0f91210f10f01f9382c746d09428fa073a428380b3e0283c0b48018429e007c911981ed1e029bc102aae322072a10aa4c6810b1dc2c7165da42a0418bf07ba029a807ed818a75a31ea07ae000f70fe0ee1f66108828f70739828390b3f5e078475654d93b041ee6202a640a68803b69941081e7123f0a99c1fb31818a40b1cc79d6801eb5003b03d03ac7cc28360b3e890b1f02e9842013610ace41bf3b8d963a041fb000d96130418a0842961b047882c6e07ac15ec00e70ee1ee0f60e50e640fe828ef072f81c11b429e50aeac1ce40abe45b4282d0b3b440b1dd647cb8da63a0419310b1982bec0b2) (cond (Nat.blt j 52) 0x403b61d015310a70aca900cf4ed074bc29600afe81d310b59919d2f82e01d660600aa994e02a36536071841ee6079903b2196014e4538079b51901d67075a81d6b004f85948f42fd2f02d84074b4293e0afe01d64381d2f0b5901d67782aa45360b0f0e981c3f079a81e620ed854806176e4e81004d44ec8e84c8b0a20ac9480c2c3906488036589410aab028640b5808b01ac6d01efc0b2e01aa7008e04bc30a0642a710ba4b70a8bc2bf5074b89854963b044478004f08d84d04b4407e1c2e018f14b50a8b42bf30a4fc1d250aa8d70a9bc1d2c0b5e53901e7700fd9630418f3063f41d340b0d0ffd5218ca810b4ed3f90f01e2e004b84c88cc4d04e41ec40b5063b92c82a2a0afc0293c0748829360aa8140a9b01d290749c2afe0ac4e1172074e82901d2507ac01e760b4e81d3d43b074b13d93f42c32078b5d6e98e81854d92b041d31074e81d3e074f4013823012f0b24af078442a69701f210a89c2bed4be071f018e0401fef06c0a78490b2bc7074801eb933d06ad8f8c02150cc100d8544046b42c2d00db8570418f5065c6d5364ec107d073901e6bcbeda5a04022a1270c2ca90ac0b8f928d2a4292b06e0af950a0ff41ed1ec1e67c8db64a0401251300aa071d129c51060b7e41ce0081cf80a4a41b01ce2003fc49089c20a94a606f202a604c1ef8062dc1fe60a6e01ea40c1c73 0x400c216a0aab800d3ac00c2d7e0020bae400660c2001c66101e71005ac98c5a474f150a074cc29640aff81d350b5a91ac3953882f01d6a0b6dc18fe439075846a01d63075b31f6a16810b0cc026113c16913e0e320036e1c81))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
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
