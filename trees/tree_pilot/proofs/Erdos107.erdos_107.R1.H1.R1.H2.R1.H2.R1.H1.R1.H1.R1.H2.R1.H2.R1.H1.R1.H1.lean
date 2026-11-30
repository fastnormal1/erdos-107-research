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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,true)],[(1111,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f019084201004e815084201004e030c84201004d82cc84201004d020c84201004c81cc84201004c018c84201004b814c84201004b010c84201004b4600fedc40401003fb6d810000002bc100fedb404012200fdcb10401c03f6e94100500edba50400ff00ecba10400fd0fa00dcba30400fb00cba9504007700fcb8404014036ea001003140086001c43cc032ea141001bc032ea0010000000fc100ba9800405c036a5c01001a0032e1d8100198032e1d01001ac03aa5801001a4036a59010019c036a588100194036a58010018c02ea59010018402ea580101800cb86604058032e190100d6c02a5d941001e402e1d841001dc02a1d941001d402a1d8c1001cc02a1d841001c58009876504006f580261d8c1002a0032e954100298032e94c100000027c100cb854040340261d5c100400a9656040000008f0402a5948100190031d95010040098747040000001f040261d14100b00c764404024021d900100180031d510101e00c754204070021d510101a4c01d9518100c00876330403c01d94d8101400754360404801d50d010100075432040000000f04021d89c10040076526040000002f0401d9490100600754260401001d509010000002fc10075422040300148410100a0052102040200108408100600421000401000c840810000001fc1000006f040000005f04000013c1 0x46982ea10e01007842a5d0e01007e42a590e01008a831d90e010098431d50e01008fc21d50e01008d81d950e01005f42ea60a01004f43fb1ca010079032e1ca01005c82ea1ca01004f03fb58a010079436a58a010078c2ea58a01006e832e18a01005a02ea18a01006d832e14a01005902ea14a01006e42a594a01007f035d94a01007e831d94a01007e02dd94a01006a832e10a01004e02ea10a01005cc2a5d0a01006ac2a590a01007d431d50a01007cc21d50a01007a81d950a01005f032e0ca01004a82ea0ca01005fc2a58ca01007881d94ca01006b81d90ca01007941d50ca01005dc36a58601005d42ea58601005b032e18601005c42a594601003e02ea10601005b42a58c601006c01d94c601005f01d90c601006cc1d50c601004f832e1c201003b02ea14201004e832e10201006ac31d50201006a421d50201006801d950201004c832e0c201005f01d94c201005a01d90c201005fc1d50c201005d81d948201005881d908201005e41d508201005c01d944201004f01d904201005cc1d504201005f832c84201005f02a484201005e832084201005e031c84201005d82dc84201005d021c84201005c821884201005c01d884201005b831484201005b021484201005a81d484201005a0194842010059831084201005902d08420100588290842010058021084201004f81d084201) (cond (Nat.blt j 3) 0x4033898752190402ff986521904033498742190402fb98642190400e4985421904032e98732190400e0985321904037e37bdcba909040328987420904037a377dcba10904032498731090400b6985310904037526e0fedc8804026c0fedb880402ee2650fecb88040089c002792620feca880402780feb9880402760fdb9880403682610fedc7804023f0fedb7804023d0fed97804023b0fed8780402340fec8780402bb0fcb87804033c2350fedc680402330fedb680402310fed9680402b30fcb86804033422d0fedc5804022b0fedb580402b40da96580402b20ba96580402a90cb86580402370ba86580403282210fedc480401ff0fedb480402a10fcb8480402340ba98480401f90fed74804027b0cb87480402270ca87480402270ba87480401f10fed64804027a0ba96480402710cb86480402a90cb76480402a70ba76480401e70fed5480402690cb85480401f70ba85480402b80ed75480402b60cb75480402b40ba75480400898402b122b0a975480402af0c875480402ad0b8754804023f0a965480402a20c765480402b71b00fedc380401ae0fedb380402300fcb8380401e30ba983804022c0cb87380401ba0ba87380401a40fed63804022d0ba96380402240cb86380402220cb85380401b00ba85380402250a965380402680c765380401fa0cb84380401a60ca8438040 0x51b21d258ac1007fa15258ac1011a21ce58ac1007ea14e58ac1011921d254ac10118a1ce54ac1011821ce50ac1010fa1d64cac1010f21d24cac1010ea1e550a81010e21e54ca81011d10dd94a81010b5d6a58681010adcea58681010a54ea586810109dcaa58681010954aa586810108d0aa58681010a21ce586c10109a1ca586c1006e214a586c10108a1ca546c100fa618a546c100ffa1ca506c100f9618a506c100fea1ca4c6c100f8618a4c6c1010d109d94681010c8c9d94681010dcc9d5068100fc21ca542c100fba1d2442c100ed6192442c100faa1ce442c100fa21ca442c100f9a1e4c4281010d8f921e484281010d1d2084281010c952084281010c1ce08428100fe8c9d94281010b151884281010a90d884281010a0c5884281010990d4842810109908f72e9da4100fa7b6e1da4100f9fb6a1da4101080ff772ea564100ff8fef72e9964100ff0fe772ea524100fe8fdf72e9924100fe0fd772ea4e4100fd8fcf72e98e4100ee76e1d8e4100fc8fbf72e94e4100fc0fb772ea4a4100ecf6e1d8a4100fb0fa772e90a41001df721d0a4100dd3a61d0a4100cee61950a4100f8772e4ca4100dbba61cca4100db261d4ca4100daa61d0ca4100cc66190ca41003ea6150ca4100ee0ed772ea464100cae6195064100d8261d4c64100c9e6194c64100eb772e4864100dcccea61d88641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405f85f5cbad93b0402b0c76d93b0402aec75d93b0402acc74d93b0402b6c64d93b0405ee5ebcbad53b0402e6c4da93a0405e7cbda83a0402a2c7da83a0402e0c4da73a04027ec7da63a0402bcc4da63a0402bac4d963a040278c7da53a0402b6c4da53a040274c7d953a040272c7d653a0404e475ba83a0404e265ba83a040577876a93b04053587a963a04053375a963a04053184a963a04052f74a963a04052d54a963a040532874963b040569530876953b04052e874953b04052c879543a04026cc5da92a040276c4da92a040274c4db82a0402e3c3db82a040270c4da72a0402bfc3da72a04022cc7db62a04026ac4db62a040228c7da62a040266c4da62a0402b5c3da62a040222c7d962a040260c4d962a0402afc3d962a04023cc4d862a0402abc3d862a04022cc5d762a0402a7c3db52a040537cbda52a0401f2c7da52a0401f0c7d952a04022ec4d852a04027dc3d852a04022ac4d752a0401e8c7d652a040226c4d652a040275c3d652a040525cbda42a0401e0c7da42a0401bec7d642a0401bcc7d542a0401bac7d832a0404e3876b92b04042a75ba82a04042874ba82a04042664ba82a0404bb876a92b04047987a962a04047785a962a04047575a962a04047384a962a04047174a962a04046f54a962a04046d83a962a04046b73a962a04046953a962a04046743a962a040 0x1ed9540905cea5468174a953a061ea54e8187a954a0421cc4201087431807950c4241431650b0765b952c14aa017d8ebfaffb6a81017d1beb2ffb6a81017f36ebfa6c101bdb2ebfa6c1017e36ebf66c101bcb2ebf66c101bc0e872ebb66c101bbb2ebf9ac10179b2ffb5a810179323fb5a8101ba0de72eba5ac101aaee1fa5ac1019a763aa5a810199ee3aa5a81019975faa5a8101aef2df69ac101a84da721f69ac101ae9adf2eb65ac101ad72df65ac1019ecd8f21f65ac1019e6e1f65ac1018dee36a5a81018d4dab1f6a5a81018cedf6a5a81018c59c61f6a5a8100d931f6e1a8100d8b1f6a1a81018ad9ae1eea5a81016c99a61eea1a8101a8b2ebf96c100f87a5fd96c1015e32ffb5681019f0cb72eba56c100eef65f996c1019e19d72eb656c100c8f21b656c1019d19c72eb596c100cb31f6a568100cab1f6e168100ca31f6a168100c9b1f6d968100c931f69968100bd72365968100c831f65968100bfb1f6196810179e1ea59681019832ebf92c1018f8bbf2eba52c1018f0bb72eb952c1018e98df2eb652c100b9721b652c100bf3197652c1018d18c72eb592c100bb31f6e128100af72369d28100aef236d928100b9b1f6d92810189f2f69928100ad72369928100b831f69928100afb1f65928100af31f61928100aeb1f69528100ae31f65528100adb1f595281014a196ea1281) (cond (Nat.blt j 7) 0x12ec32c0ba4308041f150d842c1019cc8328751a041dcc881e406b64370680af06c3a73bb6370f506d2cb846fd292d36a0e812b40087320058c42d4e9d3cc1e00259494107807a07b34dd98814e82d0c82010cb3208041e8bebf950ca41302e9d0e01b3da72a0769f952c101ab01890b4ec58b43ac18caad8a52f122ad631782a403b658c100fe96504f943e618aa46c13a80aa37c3a40a247766657e5c02190801358d4606d06e070d96fe5b057d0cc96881c01c7f94c864172a951a0769f94ec10c02a262024a918a1091507c4715624f61344933ed369ca812af2f372a931a0418c57003658d41076310807b64c424100788781c29d009ed2b002a1d5c127c62024021d0801301cddfe642190509d8c6814eb4b112900e6545052428751a0461bb1b92e1b8da73a0545ca89508732080404a3141b18914e965324ac124fe6521905be958d3df69f996c124bb8da74a04b306e4066f4b043f42d42500ba8320402ea108100ba8620402ea1c813700b80aa6b05ec33e06eed9621904cdc9d49bd1e989d7ecd4bd4a30fb6f253b4ef542631b0799508641654321907b658c6410bf0874328046b06aae365d2811ad08432080421d4ca01354c9842c1742961b07b658424103b6594241ed9651907b6594e41ed9654904036595415a62e42e257a5764e0ed95109042e9cca010ba742807b654c241 (cond (Nat.blt j 8) 0x432dc82013e400742020492a90f90bf28384076856b574007532404df6dd764ec1ed9321904052f76407652a931a043bcdac32dd0a01b7da54a04cfca85a843c42dd098c42810b8001d92d43984d50ac4b5389f998cc01d4c981432610b05ae56c41d9800d96450765bf92c11af67f3c7ed941090473b052a941a0581004ae0bf1264bb009621704e94cbccfd66b36bf0700bb3a737f1ab5e9b7da52a042e94ca01068da5e43b0769798ec10fda87804c6200096315042f82e950a01eda543907697f92c1622fe4321904072c56647206053a5745e00634f75ae4a20b30fa4af4d4532641b054c9886c1532a91b042fbb58c8641fe63219045efb65906410b2b7da53a042f15e4cb4dcc03590d4100e643505aac02dc84811b6da5e64b04dac2e950e01b7da42a042bb69398ec10ba432804052377b0098651052e94a558d6bd7dd26fb4fe006532107b594ca41fe6532907b658ca4116b2052ed0a366d3b10076424042e950201ed96429055a08d0ec18b8046907a0e1476539b7da85a04c83b6a18a4107d665014a9bc11981dc2f91cd9a968801948441da8e65b041e8be8bb832dcca01b7da83a0406e04f04610720bd0b94ae4ff0763e50ff0663b16615803b6594107658b80af99918f14008532004ba4a1e7255f54c53dc5bfb594864106c5ae56213c06d2e600ba54404500b432204e 0x14ed0b50b900eda5507b54c8641b64d53b0403b694c11ab4003fa954100ed9510769ba56c1b7d953a06df69928100953230590aa46c12032d90a01a64e93b072ffa9a8100dda4e93b043f40394c941fe932190403fa554100e9522040254c841002f55c97858a53f44b85f51bc5d54a88161ed965290458458858c3d5ba1c919d99bbb65486411633b73b53f773972d6f50f5fe54219050aa5468116e22f0a55f7da4e53b050c9946c10a5013d849c5c83ac3b02dc2d95ad889e812c05b948d8d17a16b870a70a80a50aa1f40dcc8b881d81e0407b7286620fd082d01f02804bc28400b66210a40087321055a58c82942a0b8001d0c9817255e572f07307863fed64219048c01d93c848c5a81d0c820107f13007007e1326e33e533b013c04845b03943982c11a8c060843075320804076d0af62c4fb0ae73045bd02c47b11a13b83fc5a838c390a07966c67e7ff0640fc5a41fe77816e4641662402d484c16bf00cb52404032dc9017b900ba8520429c18c212b617a01bd969ae01a1b06170c8804e90fa1614f63bb3b7781d4c42017c197f90c4241011802993983dc5882ec2f025aa7284b657c1f657e6240a753b5f25754686ba652127014e988d3c9c9c8007652105b903e8dd9bd8295ba829c789a57c5b666a4e40f513c006543107b6590e4162e09e69d0660f963a0fc01daca5ed2166bb)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x12f2061c005397ab0095217056d879c8c95c08b978c1881cbfa5442417bb009653305e8018f3066074654a92b042a9ae41e53f5dd40172668564062fd6fc183c63f0b606226a6276766be5b21e322e52452856c22a5a20685a4061063170007632605a85a9418dec4191b7e30fa7c1a2590c86410ba643805006b0b00a5242a550a010a95438042d369b952c1071632a91b041d8c8201432510b047c52958aa546817a22005a71b81ff5b4009543507b655064100d954505aa9dd3b69952410f44a362a941a05df2df698a81016b54e90caa46c1b7da43a055f86bc7d84804901b47e81c89d36ba552810739543219054ca506c16a1126654a91b07697a52c1769fe941090401a81f35311ef431748652a041f3fa548641b86d95b0586aa23e16b014b4014c84c107622a57f1327fc5ffb7d965a06594c86410ba65380594aa46c1734005432004015081c16e856c17d1e463053c12a0ee0f26dc66053e63c0053215057819dd4d42d2df6592813431d0ca015c58c300e953604a0159c5e078d2e46fd5d3fa550241fe9531906df65528164a953a04abc2e990a01eda65190590a546c172c1a8015b2dd354ec15773d2e13e14c94f85bc6d93da8e95b054b7da63a048995643a91b06192a4ec10b86428053074310806e1b54ec11bd631a90b07593a4ec1728631a04e89cb0056c5331641ab560 0x59a5aa44cc036990813a31a46b66314fd0cb4208044ead3594a81d65e93b0406641f7067061e45e8183d06385b904ec39dec402594d416362672b2fe9653904bb5aa9be5d856ad7bcab419c2e994a01067652931b0594a506c15fa0096545059e81987aa14aa46c176a701b1fe8021508017755402194c41085320804021d8c413c2e98ca0184ba63a040258c8c1129241ee590c82417a696543090552e98e810cb542804be5ca10c281d54e93b04592df550a810369ba52c1eda6419042a1fb401f69ba4ec11fefe9310904022c2732a16a50e8185ba63a044fc7efb698c641009432304589dcc2dbb6990e41001837060ac1827654932b05d214ca81139b85d93b0405fe1b1061ed9f83d4284aa5999a9dad56ad7c48889a568c180193d060d4182f12a5a54ad442e9b00e965504fb7da65a042e9952010a09654319056b5ec58db6a3a5ac11a5853a91b05ae457ff7fdeda642905d2e98a816fb698864152e01297b6508641965421906e17652c1738542a0400e627a5ef1a2061b19bc1c99e15d11064b83eda98182047e637060995d832dd0e010aa2c03b654c166f56257a5e01f12385f9653a92b042d1acc2d8295e8446e5577529668752a91b041c428818f6738652a04a9def41a86d1bcc053e7b047a0094217055d418897ab063e9fc44b1f842d2d97652c106d738642a0432d94a01) (cond (Nat.blt j 12) 0x10790feb628056114a4c42811f771d6ea4e8101af0bb4cd1ba4ea0196673d3a07e85a2061062060d818fe21cc5bd41805125b65d43b041f8884af55f418ed066060b41aad97b52c1061abb50c424100ba4cc003b6a4c100fea950403b6a5413a1064fdd8818675efeda921905d6ea4a81062e5efd5e580ba9528046e18060b01b819a772772f338cbfda6a053486b759790ec100e9645041821ea6543904183e1e8e943109076a7f92c10ba9438040376064d1cacdb9ed8aecc88036d9441b7d652a04035948810f00628403654981065816a9ca14c681b86d92b07b6a4c64100865200616ea4e817bb00ac4193acbfe96a044b02c04aba5508641062c0067d2ae2f56aa3690649dbf8d85ea558fb6a54e410ba95480418bd6f07a317b0a00098321042ea4ca0153b7ededa9309076a790ec1062a550a4c6c17e814183a060980250c0c11afb8e943a0403fa5141019c8a8daafb5950e41db6543904bd82e4010bc460036f10026fc0018eb00ba874056dc192d019a89ecb997817918918f8b899dc8a818f47766bf0feb87805bd81e418ab7e31ac06684186f061a53653a91b0402994d4165a943a07b6994e410f828616506f64a932a05f88182c654a93b05ed5094c428106756662a931a04183b0e1019809c59b59e403b64cc11a4b65d93b045dc29c4a418f82e4b86e93b04612a4a1060d40 (cond (Nat.blt j 13) 0x13fa7f21548041c80a42403f9066ddeb8fc5e89fc5ea8cf8e94907c0095325057a3b6a54641eda9549053e819684fc1f3643951b0418a5432951b07950c864107dda9e54b0403f1066bde98fa4cd8df418b763d0a30ad7bb6b7068c8c9818eb067e9ec98fc1c81cc192b0717e9da95209048a920aa45c63ba91a042066f46c059c1961223102944d003ee066b1ebde8cf98cccde818b463c06f070064a1dddf985ac32d8ca0128182715bc4a8c887a54c86411762be2a6dafe95a047d03f698e0100183f32e37506584193b6b1543a92b05ad3a550ca4113f13b2657a41bf1a8eda521904f91f9a18e94ac100f9019a27a5062a98c819419818fe0647bc17f13f65ba94a0401508401131eda9419056cc5ec1933001e82ea54e0107b3bf7a96a506881da1edc197d7bd532910b058998885a432dcc2010cb740805ceea4a8174ba93a04192c1fe1ee174e963219045c8025040c106e7f2062f04d76d9506410018b06f707c3b6065d1daceb8289fd9ba8becd89c8c18645b006f649eda9109057fc8a818841f6d94c641ed65319044c0db406f33b2065c1fc97f089df7673aa6e62f733e061e188131818e62c024c40c100eb865057a9fe803af065b5dc061fc0611c06e22f333a6ef0743ae065b1d8ce98e76f061d17f0f4018e87ee5a8067447a0183c062a1daea4a81063841e5c898aea4681 0x12a927023f0a80b10018f27f943c3a93f0068c8ff8897597a52c122240187d2e02601fc26e063cca9c8f42982bc03ee46206881fdd0e8380606288312f1bf0ae3fc6ac13f2b70ef01dd4e98fb5e8849d18419ff7f64390e10608819276af0e20e3065ec3909ec2fd2146069a82d419757b61c2b42d82dc4063bd96ea4e819653109046f03a8fe44f003a33ea43e067f1fcd0d82f003aa4cc10ba930804024c40410a7060cdcfccb41f403a54d412630ba7fb06481aa02ec2f019740bd27400ba954043cc18af0ad065b5f8818791af61cfc7ccbbcb060f41e4bcc8c438fb694424143600e943504029944c1862a51b047c4187f2f41f6487d1d2194e81728651a0418f50c7431804197806582d93a4ec14b123e548fc8c4fac06b8068e43d90c019ee7f17717e54287643753bc063d99f82c42c8196a0b07b9060a1df41ecf601ab073e76000531030432dcc601060c8c0ba9518041bc39c0254c4410095103054c6502c1e95310904588cfc1d7b6a5024116d2312202be0b20be2e200d9435046908a9d1a228ad03f699201061821d2a4ac1954310904196a063988c48a48c8006a8d08c19e17e47b83fb3af063a59c4290294193d005321705eac18627b3eda950904beda9529076a7b56c16615eded53109049cc19641f31f1b7d642a044062b44f08888acedc28759394ec1da9fe5b04ca40))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x177f060807b0dc04268853a92b0419fa067d018a476a1f01f6067a1d2ea4a8100f950b03804a84c84f1fe41a681204a006599bb84841829060c419f62fa184db6bfa5a8100cb65404cac1e819e41ee1aeb54d93b04192f222e943219048886c4047b068e4183c3e042712d0f32e1067c4183076ba93a044d9fcc1a6206581ba03ec3f019b40fa0608c18ba060ac18782ae1b11ae1a4220632910b04698394192b17e54ba93a04782152a4ec1063946dc79c021508811a6063c11fae13a4ec11a7728431a057e019a0004e51cc1a31060d1ed0182846b7a73b83ff064e5b843d03d419ad7fc061ac1a7c245d45d88e996ea4a811240b20be0ea0fc6ba6b60b60b70b8067906a65321904add0ca442c10648858adf5952810cb654804d950a002432d94e0136342601bcddfcec0fddeb04c51ac1a290608118c3a5fd018637fc7b870f1270c1d41b04918ec0254c80156e066f01a099c1c41d818fa004bd1a41a27060a9ea9ff9185df4eb8fd4192f6b70ea0eb0668c3a5fc818610ec1232a31019bd066ec2858ec78418a3eda9429076e1952410a5068d4790077a3ab3f25c4b02a0d26f7a746606891fed0f83981827064b1ad039c3a019a00e92a01200e42818bc06581fbc183e76a338182e05063d2df594e8176b1ff061a42948f43bd18cf0878828c187f1fe063d4981fe089889122e2262 0x4196f527065ad0ab6a3992c101dbc1aab062b81a72064dc1868008652105fa2196a4ac1edb8529041a24062941b3d6747aa066e818b873c4e8eda8219040064069b418614e806a9819ae0fdb8780418a8735543f6dce010fdb7480440c1b3d067fc1b381670054203045941b624ba4b8067a018b2060fded000617bf24183e0138819a8730060ac1873062e01aaa0699c1b30064e019f64b8163128062068d01a281dfa018e4db8e95b043d848c3ac3a1bce0ca546c12b5065c0192a065a0acc036e1941db8e53b047f7b6d90e413eb2eb0e31610019324b206ca819f006984196a0f6e3a5ac106aa419252386f507c16d0019304b04ba063e9ad05cc5d04f41aa21bb065a06a819b40608c1833061ac1a7a1ff00e9643044fd2965e43b045bc03a991c1129064f7a5950e41065e84fba90c424132313f4fb13e65ba43a044e08c404b3069c41868061d018f3060b018b1063ec1a7b7ee3c03b6e5c1068dc036dd541db7e95b04bdb7e96b07b6dd4e41edb752907b6dd8a414a400e96350419e5066fc9fe96219046ac4064e1a93b6d94e41e96531904584894bd44ac494b884cc0069bc6a129c1a65060f0036dd9417ef0a50ae0a407e0e801fe9f99ee4fa90c45ad2941a63065ac187d060b85c41866060e9bcd1f449849449c19bf4c1a6d7fe1eb1a61ec26b00ba6520469869fa5948641) (cond (Nat.blt j 17) 0x41bae069d018529818929d2a5e52c061a14c0984182e064a21d6a46c15e1ee9928106a88187b7f406999e7e87ec2302f9067c01a62641a90b0434ed06ba83f21ca014464caac1aae5a82f248006bb81d018296818760b70aa7e1066b41ba9069bdc4a1752881d5291952723c2f6068fdfa48b419ed066c41aea5397e5865a94b0432194a01529061d9fbc1a616470698c0321c90187a942a061ed94a81fe9421907b6d9524157c20928b2ea06a98006b98186e0af0a206c7b94819a506e841a67511e5547a06d47c4548c3f6e0a0100ba82204186e7e7068e517bb7ff82a941a060ad906813b42ec57bdb6e94b0723f6da810fc8738061ee90e81873b92b04b801a7c001a6d0c87428040321d1017630c8420805946a42c1427510a0401ec46d6e16bb069cc1a67479001ab51ea07e060fdb7b8068abb6e486417ef060f01c0b0fdb838043f6e120165195199a9c1a330c1a396b5875b92b051a018e64ee00794019485c1060dc1e01ac1aa12732e3101b3706680321d4a01064cd3ad1cd19418e76b96b3069ac1a3f46846746646a43e4695f75f55710c8432804006ab11894f61ee996810764b6006fdeb41a7c77943c0628129cbedb864907b6e18641edb862905a06898ff81adaa9ae81a2e068e90db6e3996c10658418ae7216a7528641a05aebfa584241fe964190419ee065c90a184281 (cond (Nat.blt j 18) 0x6d97a52c183b652a0400a60a506c84d94007a36b361141a343602a03696e66ea06a981aba06bebfa50c2417e17ed067bc321cca0187a943a040009542304f9003a550813bd0018750b12819f90688431051c3b41a3f067c467bd06aa4d9001220bf061d02941bf4067e01aba5d3ad4d9106bb0906883b6e10641db8e54b076e3a52c10c3a41a3b067b4021904417b806a90cfc0fe9654907a5bf96c106894ee8006080192706eb819f006c8e10a546c11438fb6e19641fe96519050a19468100f06f9c1aad067bc1b670678c192c2f64a4061e58955dc1a75067fc187b064d8dc7b6a146412f8428510a0400f21dfe01b34064dc2bd2ed49818ff07506f901aaa067b01a7006ac818b10e506bedd90cd4cd0cd802a19541068f43995cc021480410b0eda820905bfc000a8745045b4706adc006c8c1bc1bbe06a9019e206ab02a5fd9ff81826060f818ad062ac3b02fc1c41c83f6e1a010a94b54b64b806d53f3612d94a8184a932a0612a54a81842a91b07b6e4ca413a406ac15e0598321d0e010fc874805d901af506b800210c9014f784ba53a04c98ff36dba56c1067cd9865b93b04c001af607d4ac07c060c4187e0bf0b27e9062066d41bb1069dc1912a41952a81854cc192b154bc990186b06a9db4e7101a33067a538d50aa46c157087ba54a04006bcc1e8187b0bc0af0797e67c19b2 0x1069b418e90096547043542f4fb52a52e419f22e6642931b05838dc4ec81b6b016d8be41a6e5f4062b818e606480237a3b37c1afc0bc0018e542406bcc1c96941a7d068c42d8ad802550941642d83a190a01068d419ed2e13717c1b6700ed86704eb4806a90680fd0fb8685dd81b20001c30064b85bc5893f178c3b16c4bd01b9684b06c9c1b41a695ef063841b7406dd8a06bdceb81a79068b42c90b803a950814275f6da6fe5b04fe01a953a54a810b02af067a0af0984f36806d88ea41aa014ff41aec10ffc7836ffa9a810db64280404213264242e0069ecae8066c66a0c7420804edc3c86e05dcae0c90af800709c19251661394f35ba0e35a82eb0655780076426041afd063068fd7941873061dc18b7063c41b6e7003a5500100e9547057c473f00ab00a6547042a59982e95060106894ac4031d0901005410306e1ba56c106bb82f86c00068dd6f5c56f062bc019085411c0195094107e27e067e41fe1ae95281067f819b62aa0d864180463391c1ae906cbc873f376069b40190c5413bc004310204bd00063d44d84a538d6a8192106da41a305b8061901a60068f02857f028b21ba52c11419f92a5728641a0403b6e00106b8c03b6194172e174001b3e0618d5ccad8a9c1a670628cdc17f418f01311244be5a500dba9504186a06af02d15d03fae0e011480a87f3c8feb6a041b22))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x41a7e06bc1509842c10084320056e56c4186806ec1dd8007280cb01ec1b775e10be5f1063a4197e1bf1b206fa01ab52c03b659c10e8fe96509043886e003a594c13a53600e20e000ed657041b3f06b97fa550a4106bb1594ef91e827f05e206db84dd5b58b9dc16d01baa01a9c19781b91ac06f881a7f068dc186d0609c1b6906ebddedef51855accaa546815e54796f40ba3208041a6d4fd432650b040071d81c41b6d0649c6d42d179c2cc1be806abd8dd590bb01aa763506adc1c670658419741a85625f762933a132341b2306acc1a630feb84805ab002e15141842931b04cf01b0021500811c1d02f10e194a8113042000541010488031d042012ff748531a04c92e17a4ec1369001941aad070f41ca006da4fbcc843952b05cc8fe80071a8bd819681a917c5365fd1265eb32e0a85bb06506d8429c1bbc06a8d8ac1c7e06d9c18b3062ec18fb06ec9b38fb403a550c13b33b45b000ba870041a6d06894bddfeee3a59281210dcecc1b2618ea81b2a0d96a4c68118072a3fa06ae0ed0ecc31cc820163a952a05ba00060d4ec81b3173d00fd07acbdccf40071d01b3d3e33f63a93f82d90e54ac13a206c8a196a46c13f5580064ec5f05bd4a57c03e403ae54c112e3a5528187b954a04ba40070e4a00e9546045dc1ba05b92fc424625064d85a94917ac3d01d96a5306cbc1d41a715f7 0x418e10639418b9141bab06cbd0d14f1ba5bb5b95b8c2d002a151c13e016247f43285ba64a041b2508ff48e01bfd3f343006cf403b52363e73e35290019ab3f906992e3a596816e81b8072fc1902f8036f065073e01be1122635065d488c1c2c4673cd390069cd15e95ea781ce26eb06ba41aa1061c41bf90db9db95f941ce0072f81b2906af40321518106ec97cc6b418be07800db418c4818cc1cf606efd194b301973221070a8d38f5e75e8701ce06e9069fc186f06fdd1b0192b41149351adc1a7106aac193b00a95200419bf1f3241bb07f47f2210affa550e415ba57f92c1d95e64b041b3306e954cff9904241d95e43b054cc2a54ca010019b81f91ec070897a04f17ad4f15d41b2977d5ea5354e153f52953e5277fd5f0062957c8036407189a0f762a073b41bb643c009652104025948c1065a07d81bff00fe9530403e5950100fe967056e56e8e072c9aec1a71061841be906ae50f818fd00ea9500403a9950100eda67042a548201ed6520905a901a3e069e003a59501065b419ee066b078018a5061f4e9468402a190c10b90064103041b73fe954190402a550813f43f55b8256e96ec018c40c10a276476c6f24b94b0eda5319056f93d403330729c1a360a206df81cbb06e917a019a51e61b9067dc19f3008742404588021d088108742080402a1d0016aa06dd98d85a81aea) (cond (Nat.blt j 22) 0x176f07f52d57363c001d250a6074e41c22066d92bc1d231f006b801a2326423712006ff01c6d065b858d9d8197e06fc0588189bc81b283b4598c818b2070e80194854163f06acc1aed5f05f1124086981addb400748c1a2126223506043b06af83f81bfa071ac19b4065b05859d0197c06fb8580291bc01b263b2518c018b035ec81c38074dc1c2006f915d483019720c1b785767e4060d18d14a98c68100b070d819ff2602335ed0074323041d260c18317ab063a54a990681062918dc7cd4a01af4564004f01c6423d0719bb695064147c57106f911f55c91e95ad5a80072944e99b4196d071888ec1c64da6e43b04253a060b15b95bc1b70570001cfa239071881ca33fa3f5067e08b0fd0fd801d90d0153b52f06cf00073e019f623722a550c01ab30f306fbc1c60066a41961136669065c41be31350796e506bece9c962506294031cc9017a6074ac96f0070b178d7901ca000eda63041bf30658cfd42e98c2013e2ed96309055bded41b691003a990c13ea00e6437054ed1bc182353f5600019ef230223070e529d0e97bd5c8182277c062e818766293bc536001cf00fd074901bed47a67f3fa4791c1bbf7f100c7524043bd4e9bb9bc9ba1cd1c98a3b43b53b100eb853041baf060d4f9403b615c14a34361874220087431041c210076436050ccf941b603b83e03ba4e2019e4fd01c3c (cond (Nat.blt j 23) 0x5c981aaf068904f81c3a6700739168cfc8684782ba91a04db04dbfe98a05de018324f0071c2610c8641001aa706df869842ea72206aac1a20075cc1c3c06fa0197006be81b62069ec1ca7089801c00072d1c841cbf06aa819ff57e06a981b7d0ec00a931504d9c69002a5454106cb59981ca41a21a777386ba95a053a83ac0072981cb017816a0689419eb6ab4419fb064e41aaa06a98400db96305bb1ba01ae422587b965a046f46847cdaec6c43919880074dcf8cf88e066a019f806a9dfb98d819e8742a91b057f81aa2007642204019084c1075b0015084c1064c85c5a901a31272265071ed7fd9b99819918801b6806bf01ae273a638f654219058e1beddac3071b47f077ef7b506dc5ccaa46c163262b669063c803bb072991a90e1d4a81743962b041aff06beee3a5d2811f413e63600eddf9d9847d8310c82017e866106da998d8b018ec00ed419bb068a09a48f01c720ab067da7e95b0421e50a36bc525001d283b30656f5074f01c250a90679c1a68066e52c8526716667912306ffc59419a106fcc1971068988e81c70074987cc1b2b06b8cedd9072c57d198d8d41af106adc18b5070f4406fdc18ff0648c18f73ff66007c1341fc07d06bf41bef0c1be957a3cc54a631a058e1f89fa01b7c56c5300e4062b1ec803b1068909948e01c6e6341a80a563707e5a80ff7e17e9536636 0x107485780afd0bc4070a419b106c901b3b06af01af4074ac6f81ce8075e81d767393e43af066ace9cea5573f145c032e14654662f263a3f53b33a377d7ed3bb3aa3eddbfe96a052c94fc1c604aa141bf45352f34765a813c77e4b8060c00075f8af4195d850b403b6e1c1075cc1cfe06ba41a3e5bd076c41c7a06ce01ce57363ac066a0e91273c00eb863045b01c25066b4f80e941cb106dfc1af00749c6e81ce2070e5180b642910b0493a03f8542910b041be3181da406fbc2c0300a94140419704f63e5071a01bea5ee062d0f84073b0708419a93bc073e41b330668cdfce84dece90f941c3f2eced65419053944d00194c9c10609c042a3fcfda93190418af065bc1c6301cd81b761b1072e4ac81cbb3603ef33d33c06598193006f999901c6233b062e0065cd41bfb0668cac41cba075a1caced81cf306af81a335b2076981c6f06cb4197d3791dea612ea4a8137a072981aad06b946bc1c32070c08bd2914a44f192ea4a817ab06db5ef4cf4f94e8c03f6d9413b53743ec84ba93a04e8ff594c6414e96a106ef8dcc006aa09b49b8007385272e06adc1a2c06afc6a4aa81cb367506ea87101c2a164068bbe59086417a106b836e3e5ac1001aa406ac210a442c1376720074d81af806eb259508241001d65072ecc06ab41ba40f3e984219041be30084211041b3466d06984a889d41b6e))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x551b40728c19ab066bd3001db307a7764622c1bfc06bbd12f2074d01aff069d17cc1de7072c01b6e069e99a01a1dcbae19524106fdc6b41ca906ed4fa83062a5ebc1ca165ba91a04d880076c0bbc1cf807706bb0e76977306ecc8065acdf8ed4743f501d3106bf01a715f0077901cad06dac1a7766506576f546801bf57a933b6223f606fe41aae2e206eec6ac1ca76bd070e419e1074ec7b81cf6062483841c6d474714b81c250b3101c214603e50c1c7f063af597f92c13f76240019a94214aa16201dc01b68069d01bb062652a060e0ec02de16ea5281071edca15068101db41af6069ac1dbe0729c1ae62eb4b22b43a2001c01ae51dd89db01af5069a81dbd072981d2a5e92e8438341b6406bf41cf1101a7063e79da0e17909098dd9756100b9c1bddad0dcc06b906074a41af4069a57a01dbc072941b630c1a6f63d75d9cd178073c1d852ec1ba5141bfb074cd2c81bab1e642a4223fd4b05744273b264ba93a054d9f9087be7ea25a57756457e2f756a071d818ec001a6b06c91da41c2f066dc1cee06b88473f3ea06bc81a67076e81ca306d841d27072ec1cb5064e4ebf6a5486413ac422066f019b03ff3b42a8064061d8052036e421001d7206cd01be84b601d941c2b066cc1b3d0748cf98ec4e94fdc19ad3ef3ac3a953100c743404ea8bd44f8006776306bb01a61076d01c7d 0x1074814e01cfc069c81d72073e01a700ba4108041aa300a9410048bdd88cc01d39069f0f528072b01bea5207f05214e8068b94e805c1cfd069cc1b2e073e4d074f81a69072ec1aa9191fc197922e761073ec1aee32f322141e33074ac1a7b5b010cabfa590a41543621b041be3072a41a2b01ae44a5fc01b6b06f981a7c013073d41a6b075ac1b70241d3a069941cb706a961d2e4ac147a066908a5cf01a7c06ba4ca8bf4010c84c16275e100743240529018ac748632a05afcc854d5ddedfa5968174ba63a043fadd20100b073941ced323074b01b207a7071b41b30473067d4197d19dac542877d076cc1b7506ef65950ca41073f80310c901ea9321904183e0047a306cb01d611c1ce1073a4bfc1d28062b4c8cfbcfa019e70037a2071a019f0181dfe072981cea2fe0749c1d7006cd41afd069c81b707784233ee070067a032d9020101e801c66067b84073981b29065b93fc1a3e074f81b3506d841af9072f81ce81fb2fc00a921504285084fccbfc1cb9072ccf90fd019ef062d41ec18ab2bd07c0065427054f54f82848e81d6c331007e0be41d220a106bd9df41c6306dd41b26067ac1a7b077b81cb707061dccff921d4aea46812321c1bf6073b81ce806980196e4ee0639802a5094100b854104cdb5e94b04036e1501264075001ec1af049db5ddc1d3506c801a755f406edcbcc1cfc) (cond (Nat.blt j 27) 0x41bf8063e83e419ee72a631a04195cf9cdc18a9720066a404b0062069f81b01d3256a141b75065e01cfc069d818bc06dc498ddd81d26074b01b23364337075b41db25ae2f1072d81bb07b87b26f17326f2065f8197a84b962a07f9950241073d81bf07290f5063d818819ea6f906299ced3f419a612f6fd13000206db9f075c01a7b073b41abb06acc1b2036133406ec57f9ed5ec41bad52c2e85ac073fc0781d6f069e81cec06ae88fddc81a01d2a06bfcd80ccd7066c81bbc4b02c1bb0201d361c65fd09ec14ac023e75dc419c1d29066c41d6e069e41ceb06ae5606eed2bc7074d46141d3b06aaca06ff41ab133f075a16abb6994a41069801cb80c743080590ea4ac1061800073ed4dd5fc7f80141bf8081d3606aa81b7906eb01881d24066b08e5876c069d0ce9ee8bc8bf81cfa57e00406eac1841d235c1d68069cc1ce506acd04a906ed419b323876b06aac1cfb075801af833932c07589106b858dd7c5264186d0638418bd5613a46f1073c5ea549179818a15674d2d41dab0709dee4dc1ba36e3a4ec12fc7ba072b81bbefda8309041ae1062b41c6901e074801a76075d81b7b501d65069c01ce206ac0d4a6066c08d5da01aa8078d81cbe07490cd87f01a7a53c2e406cd4815e996804074c97b95fd2c93f101ab5647f075ba63a0431d4ca0101b078cc1cbb17659506417a2401a6c (cond (Nat.blt j 28) 0x538819fc0f0075b01a604e5065a81cac2710ef01561350d071edfec1e73074e41965009621305294197e071f128928c1c765243765a54bd072d9fc149402994cc100a5431040194c941072c5fc41cfb87a952a044060812e81ba900db87004fec1b6407594d91fee1aea4a81065889a53ec39d1b01ca44704bd53700d301df1065dc1c737f347b47c47d06bac1aab2a1ea4ca812e4676630062c98b93e40319088106ea9edc036990012b36272a9074f802484e07e54fa4e900da765041928065c9fa01be0071b9fb91d91dc1e61070e81c382e12bd00a8720041c637f7074841ae506a960aa4c6814e3875a93b06196a4ec16612bc52d7b04f1005075d8019df00141b2900feba50400c1d6b002075b00076801b2836933c268071074c41d2b067075e01abb06a8c1a7b069cddeca078881b7a06dd81ba0065f41d210c1d290659c27bd064b4a94a98d9019e97ad07594a9c6d9cd0a84a881aaf6216277fb2a86a3071ecaa93a8ad5ea404b5081c3e06606a88906de4197c0748099ddf81a72070074a81d3206c9cda0cec1d717647657677366f9073b01c7a065f819a6768073f1bc5bec19e8063f01d64068a9be9da5bf004b306506a84806de0197b073fc1bc1e67073bc1d29074bc9981d6c06c98d9cce81d702f01c4069ededde8dd8dcd7f995064106fc0182e06680197c06689cb41cfa 0x14274aa62f6a7062dc18e71332ae663092951b41a73638075bc19e5001c81c5381387fa54ca414a466a4ad063859b98ec19e33ee075b4006f07306e070073c8182c561072e0182e072d818364be4bf072c81817855813e4ec91075f84061813e8e941ca006fa4188183c06cf81ba51636bd0e86528049b04a01ce54fefea9319053e92959c98a94ec18e8001b41c01b01d7b060a54f9b06bc54ad4b4182d06e901c25072cc18334bb4bc07aac1d7106d941b2b06bacadd4a94bc1dec0054313041ce2060e8bec1a4c906da5e93b0721ba4ec1063807429075982071f0198824ccc0872a91b058e41be563706cd94ac9b80066067075d4bd81cad060b52d52d81ea5075ad9ac300c87420418b62f6663071d81d3252956f069b94a81d62065b80075cc1bfd00c74260508c1d60101c76060874a93b0509d4c68132b016069a41bbe56a06cbd49099c00607d3ddff14c54819073801ce20729818264ae4af079f81d64065a98301bbd00da870041b74181afd06af53f148548c1cb50d98d5a01a25522075d4031d0881074a98ec18ae00181c0669c1ca30608d2b41e7b0758548d4a818e3278181c7106ef1362d861a0419701802188441736066e4d8c182901969d066901ca0060801c7c5ab4e3072e81cbc4a84a94e4158fbfaa4ca415260e000edb65041bb700db642040501c7c7fc079d01d3a)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x418f1001bfb00dc651041abb081ce1662063dc1dab72c001ab663f63286a954a041821ed651090432190e01062cd1c40006543005afd8b4df400af06c9929c00ae061bcbd01df1061ad6801cf5061d41807077941dbd6e10fb092801b25061fc1c28069b40081821066881c29002b42b02c01d2b06e8c1c7f061cd3ed3f3654c86417018aa6a53bc065801878081b6a061f05fc1c2546901cc5894b86ba53a041c230f0002a42b02a01d2b077ada0749cd061a4bb8186557a073c41867073bc186f4f74f84f907b9c1dad381b6706cbc1aff2f333872f07684c0093217040250c8016f16ab363062fdce5aa003695001070bc4662081c2306ffdfe465818a0001b736f22ab065e5d2e94e81271061f800a20a30a60748c183f4f14f2063d418e70649dadc5d9532090418a032d87ba53a0592e94e81072c018ea3c1a59c0007e073fc1d215fe661063dd98818ef6776646635ef075bc007d074800150c9c1073f418396a46792787f063f06fe99801971639063bc18f5063b5989fa59841d6d001f01fc2801ec1dbe341cfa073f01ce4060e9cf8183856d0738818624ea4eb07ae81da0074881cb4071a8186c009621104f8802590c4106fcd3acef3faa50e4106d9d4eea4a8106a6e506eb4e9c186486ba94a04567be9fb53a0548803fad5c1da9e53b05dc800720618c1ca306fd01cf34e1 0x41d81d6d0638c1af16692687e7063857d95cd5d01da306fec1cf71018f55374bd1af4340626af074bded018f1070ebfaa506411770ae57e0d86428041accf9abc6e54fdab86900121122125073881da0076c81d68063a01e6407407316606388d9c18be5f357057157207d801e2606fe81be006e801b7c36c7a86a807a8418ee063c1ff41a5d070dcc00dc83104199f077f40329944107bc01dc1901cec181d76074a8ebcccc32ea0c832080419ad065001b59e81a436190e013e900d8653052e800fa0fb06bfc1d61063855a55a8029951416a53b1077b836194a016a63add86e94b04cc400f70f6074f418bd565566062dccf01a41e3967d781ae3073dc1ef51e513b062cd7a01f35077ec03610d01d8ea53a049d8e943a04ec03073fb63950e8167e3360779c00f20f1074e018b8078d018d78d5815841f30077d80150c94167a4ef009543104025508411c2076fdbf58fd994aed9a000ed0ee6b23ba1cadc8003b03b41d33062cc1e2f794ed4f01df94eaf94321907a97e52c100a6543041cf4673d8e954a059e5aa58e41db96adfea651904ac763a99281001e6500da87204036e1c8137e3aa3a0063f00078948076fc50d83208040360c9014003618801241cf4004076ec1e21140218c9c1065b003618c012a7072a4c180077f87cc1a32065aa0caa46c1001cec073a8c80e83fa50ca41) (cond (Nat.blt j 32) 0x41c3406fe90a08e4fb8c9d44281067ac8f8013a13913d2c1da2063e01da0064816a16a41f78078f81d7e06c999f84077801d72064a83812841d225ab47c070b81afc4aa570079d81e7000db732041aa51e13f500d7637041dae4e607490007ac04e44dc4d84e818f706c8cefc8063cd8a01d7d063f5695698900fdb93041f74078e81d7e06fd01bbc06ec01bac181e72069a01aa247d4780cda1ae1b841e70069881e2a3a06b9fb9410905b8819212d38cfb59f418e13fa004d01ead137133075e818fa181e2c4245a25a307dc81e38079801daa074f94f41bf00738433fb67c06bd0499b901c696fcd86e95b041921069a4182e001cfc073e818a63e22e5064b0006e9c1bef070941b61073edaf018a5074edae8007aa44bc4c04cc4d018ec621063c01d76063d95f95fd680036ea5c100edb91041f6c078c81df8079c0dcc2805c8a0fe1c8076905070981bec06ea0de10caa42c15ec07ab018f9074feb9439041d018fa067865b94b041c600bd44ca01e274b9069cc012d12912806bd81f3d0fa163075c018f007b074a81f281f816e063e90fc1d3a067063d81930070fc7f42f0c9c253a5a306cb9eb01e2657f069c80129128063e41d390f90054321041d7e077c8014c8081075b418ed5755765a11a906f4a80085436052d15881a6e5e307889698007cc84a04944901d6b063ac1e67077 (cond (Nat.blt j 33) 0x1005e8acc007bcc036e98c1001d2d060b0007e90ae80481867001fa237d010006542104038182700d46600c0065213040281d38074d8193e06fd01aee079c818f4070b0412706bc001d084c10629c1fae064a41e77008752405195c8c007b905b87074cc193b3a806fc41e6343b063c41c63079ac5774064ac19270748c321c820146343d00752020594aa42c1005997fc1d31074bc193706fb41ae7079ac18ed070941d23065ec1dbb075bc1cffd6542190418a23f5064981968061e418a0060b81a6806be8183006ce81831062ac01631655fe16407e8c1dab0769c1e69064ad6cd6d455b42418ad062bc6061fc1862078d41d6f075f5ad41bbb081b31060e4183a060f018be0759ddcc1ea707a841aff0699c1d2f061901ae7079940162164163076a8192a5b407e881e6820187e075f01bba0769855b25b3062b01e346b4062b41df4062bfb654c641079bddb41de10c1860060a01eab0778c186153806695fd5d902062d81d75073801b6306c841e3f079e41ab376f005885805857ec1da8064a16c81da41818aa06dc018af062ac1de000fda9504183e060fc186107dfc1e65061ec1d7906edf65ba56c15ae5af078c1ac02a1cca0100873240418a4078f81e6c060f41a3e004f44f17d01da30648d6ad6b01d7f063f418f9073d58b8e101ea5070c41b6b0749c1d253b3064b769fa5ac1 0x10b0075078c41bed06bcd09431cc4201065f41c34065fc007fb42b81cc1da2072fc5069b41db6073c41df507fbc2ec39bf5950a4100643210418f2068e418ef078e41ee50819710728c1ca1060901eff27700406fc01be207de018e5065cc00c1ea90087534044b58001dfd077ec1a23072e419b906ecc1f370e308197b065b41def0699d9078eccc81e2f065c01bbb07dbc1f670e6001a220aa072e01f2a075073c019f2067b81dea52b525781f3c008c0af400ec528003ac8c94a400ea23153c008b1cc4022b73301b8c1932008b019a8008b7ae3e5ac1008a94f4022956801af489019380088c18b200889cac0221061f80220062c801ff061ec06b706b9c00ba57d01ad5d4ea4ac101acc1ba101ac9d6a4ca8101ac1d694ca8101ab9cf400b17ac002c1b9c00af6e5002b994a442c1002b1498c4281007b5bf401ec061b406a41ebeda75290400a61e91f900297fa594a410028dfc001e572100793b6a4ca410078c38001e5edb93190401bf662006f9bb001e14ae006f7faa48641006e98b001b96f7006e17900074063a80073061f80072f9652190400700728001b2eda32190401b1fea91090401ae5eb006b97f401ab06d006ad7f001aa5f9001f2307c001f223e6001f2100dba930401a900edb8504007c9c18bd0069803b6d9c10068403fa9941005f403f69941005f003b69941))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x41c34069f118c02da0c1f21072a41e7b0689c1f31079bdf841a310e10b10be08a141f67071bc2a5f10007dd01cb80a2b41e74079c03ddef02941a76003901d7e1a60085c1de107480287b07b98187e2a1069d01d1c9c2e17a40079ac1a2d0bd0ba1c1a237bd581e77181f63071adb0a5071bc1e750b4076c81efd072942b41a2707fcc1de0073fdead50f6141e3d0da65380436194e010b00714a0741d230b5542bc1e335bd0a1b01abf06c8d0bf1fae16812e67b67a601ea418a5069bc1e69002bc1dad081a22077e81d2c0f3079981a280b80b5441ef8072802a019fe7b807fb81dbb073e9e9828750779d006dc0e856a41a72069d1d701c01bc8d01a680a0581d77069b91f41b82b01d200b2481abc2e46bc7b47a45e307e90de4187806c8178803c1ff707fd43942d82d41ec1e37076a81ce7072ecd069d41e732428a60a2903b41f6b07d942ac197b0698c1bfb07e8c20798c18ea062d018b507ccc18e5062d818e3062ec18b7071941881b7f07cf40201ff60e40a28c1f6a0aa0698818bf07de8010c85c107fcc2d01e41da807394b069cc1e710e50bf11c0d0c5842c10668c1c3a070d01f3a06df00141ff30e10a2801f670a7068fc18bc0e30bdfe6432905907fc02c428a10e807d801976076076941ce2201a70076e41cf40a1bca061e42062d81872070b818ae06684006fd41fef 0x107e9419e406f9c19280bd00906007ae03d41df51840678c2e419277b10bc072c018f407e901be6009077c82869077d0283d12e069841a3f00da654041ab2075078f81e370a2b41ef83e507ad81dff781fa2072b85064b0afc1d682be060803067848fa18ea46c100607ee81fb2071a8ba81bb8062a361ba4ec1005060f81b3c1fe2ee07ec00101f2100307c880081fe701e068f81a3a06d0a0a81e36077dc1e2f074d965080a2941ef007a90032dd4412ad63c074e41ce7073ac1e2a0759c511ed1ed419ba077981fb9075d41d214aa42c106f8363a596810a1a4199788011a068e81e3207a801a41df3074c828a12aa073a01d640c752080428720a5a6543290429c1e360ea068f8030d5c1981df0074bc1f2d072d42873068f42f4aa04082b9ef41ae71e72a7073940581a360a0881e27068c8307e81d6e98a81064077b81d2d06a9480a39418622deb01aa17ad0bc07cf41cbf0085018c1f2a072c8a0064325041aa30fe009642105ef00190c8c10096321047a4286c068d82d8a841a3007ff01de9074a1ed01a2c12109e9c1a7c7b00b707e99eb000a607b06afc1d2d7c00c4381a2a06085f8c1823077bc1824074b01e80341a290dc07c8c1cab0a1a41a330b327e0749c1df0069f438c38029419c1a733b36c1ee37af76107ebdf88008c6c1de507490287f079f01fb21652a57e1) (cond (Nat.blt j 37) 0x436150a0100ed8550423290bf1237ea064c0006116a062b42d59c9fa5fb1f89d801c3407ef0006006213513213412c078b05c01e7b078a01db7075f41d3d066e83a9916312906b8450875208042e9482010650ae125064a41aed078d819f7071cc1ff3081bad06eac187906ccc07018ff07cb019fa0678019f7067881faa064ac079d12813112e079dc1e24076cc1d7916c078a019b60e6545844ec4902dc4882b41d39130241ff107fa4c80c9c1c2106eec1b6b3b8205069dc2a81beb7f700db87405884036dd081d7e965a041e2f004b44a84b019f1067d765ba4ec1071b00258c9c10e6078c8aa9ef81fb5066e0007aa81b6a06e9019ee078c41c3606ba01fb40aa072a019f9016120129126079bc1dfc076ac1d711640788019ae0be344e44cc3f02bc1ea91280c4c028829019ed0a2f81f27067c819ee067c41b7906dfc1af95aa3b506df41b6307bfc1c63428731a042a01ca2067dc04d2504d43ec1ab31371310fe077f8036a1841077e41d2e075b81e6c07a9849848c494283e07b801e29075f818fd2428bf140190c8010063215041828064d818e106bc019600ae0819ec06df81b7c061a818e206c902b41928067c419f3072a81ca607ea81bfe010069a41abd2f50a2d01869004c03d81aae1220ff12107ca030a17a6069a019ea066c0298c4201066c402c1cb2063d80258c4c1 (cond (Nat.blt j 38) 0x418bc13200a653704296b42317e16417b7707ea077981ee6062881af60a50688c0182a41dfb0060759001c1eb60070bc006079f00141eea00407edc0141eb80040a2ac0103b400c1e3c00306ad800828b10031310020a3c8007a242822062ac293b12d06580fcc28a20fa078ac21a107ad01e61079941e63076d81d760ef0a2e83fc18fc0658818c1b7a06ad039c1ab607ed01e710b007aa41d60330067cc1872075001e480a4fc28210a4e9890296507fac4b028a1078a8fc818aa064fc296113106adc1ab30e60a28c1eaf060b81e700af07aa01cbb0769d952486c132e065801e63079841b7807ec831d442013c1d3d085ac59c5a019f0061bc1c8007fe81dbc070b01ffe16d06fb1d6ea468113700a9103041aa806a901dee07a85d7618a812000a39c6844f41db8078ec80a2881f7407c981e3706ae81ab606bd03699520127507890de831d8820107ea81ffc009620304706f9c02a4814113000a9101041a7d0779c1bff862ba1b04006b136078d028ab078d85e85804fc4f84f0b1230bc0f706aa41aa50b806a9c4a84a01ea106080187f07be41e620a1079e81db3061f86076dc1caf7fb07fdc18edd85e93b041c2a0c1fa4321654910b04bfdcbc4e43941dbf06788184006bc81aec12d85ba62a0400640657fb7fc061e81ffa064c4182407ec81f3606bc01aea0f7854b93b0418a6 0x400c2241bbe0035c6b400d33cc4911320031bf004062775005103ad952010046c1d710040bd0657fe004204f8010b1ac003245e8009317e00206bf4079f4531090a4c81ef43e107fc81fa8062a1952842c10a18c5e41e3106b9c1b01c69005077c80141e7e006684fc015913f004644f000c5f00086fc03910af1c2837073c4197e065dc1baf07fa420a0c41d75062841eeb06eb40342b901942481c29760a0d8197d073c0197606eb9807fa0296f081af207ba81dbc066079dd900c3c51d40ac0ad2480a0d4197c06fac1cef065d41ba975ba32a045e0036a0d41))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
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
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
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
