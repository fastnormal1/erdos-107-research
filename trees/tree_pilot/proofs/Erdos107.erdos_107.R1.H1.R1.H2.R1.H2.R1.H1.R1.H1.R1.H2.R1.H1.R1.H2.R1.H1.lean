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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,true)],[(2750,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004ec4f8032ea141004e44f0032ea0c1001fc03aa6101001f44d402ea6101001c803ae9d01002f003a61cc1002e803261d41002e003261cc1002d803261c41002d04a802a61c41004ac03b719810019003ae99810018803ae99010048402ea194101700e9865040540366194101300c9865040440326184100f00b98610403402a6184100d00e97610402c0365d94100900a97610400ab00c87650400a900c87610400a707400987650400a507200987630401003ae95010000002bc100eba520400e000ba8570400be00ba8550401002a615810000000fc100a98540400b800a87560400b600a87540400b400a8752040700261d54101a009875304007e00e765404007c00c765004007a00b765404007800a765404007600a765204007400a76500400a500edc460400a000a874604007e00a874404007c00a8742040100261d14100000007c1009874304048021d91c1010008764504038021d90c101f00765460407401d9510101b007654204006900a873204010021d8dc100000003c100876350404801d94d0101000765320407802a1c90101c00a87220402801d9498100800765240401801d9448101400a8702040000002f0401d9408100c00921020402801884081008006210004018014840810040042102040000006f0400c8408100000027c1000008f040000005f04000013c1 (cond (Nat.blt j 2) 0x401250edba280401230edb8280401af0eba72804026f0fa872804026d0ea87280401a90eba6280401a70eba5280401ae0a985280402650a875280402330e765280402310a7652804017d0eba4280401a40a984280401320a974280402390a8742804022707654280401730eba32804012a0a973280402310a873280401ff076532804016b0feba1804022b0ea87180402290a875180402270a874180401f507653180401610feba0804013f0eba7080401ff0a875080401ed0a765080401390eba3080401f90a873080401e707653080401f50a872080401e307652080401e107651080401ec0ea21080401ea0a921080401e80a821080401e60b721080401e40a721080401e208721080401e00a621080401be09621080401bc08621080401ba07621080401b80b521080401b60a521080401b408521080401b207521080401b006521080401ae0b421080401ac0a421080401aa09421080401a808421080401a607421080401a406421080401a205421080401a00b3210804017e0a3210804017c093210804017a083210804017807321080401760632108040174053210804017204321080402003fb2d010000001fc117300edcb40401403fb2901005b82a803b2e8c1005b02a003b2e841005ac03b72581005a403b725010059c03b7248100d16400cba9504016300edc86040140372a141 0x100ffed420904037fb4c8241009a32e584241009b32e184241007fed510904017fb4c424100ae2618c4241008c0e883fb72e0100e803b726201008ac3b6e6201008a8df03b72de0100de83b729e0100acc3fae9e010088c3b6e9e0100dd03b725e0100dc83b721e01007f43b6e1e0100dac3faa1e01007e8db03b72da0100a943fae9a0100da03b725a0100d983b721a01007c8d903b72d60100d883b729601009ec3fae9601007ac3b6e960100cf03b72560100ce83b721601007943b6e160100cd83b71d601009bc3ae9d60100cbc3ea1d60100cb43aa1d60100cb83b719601007803b299601009943ae9960100bd43f9d960100bcc3add9601006c8c903b72d201006d83fb29201008ec3fae9201006ac3b6e920100bf03b72520100be83b72120100be03b71d201008c43ae9d20100bc43ea1d20100bbc3aa1d20100bc03b719201008a43ae9920100bb03b715201008943ae95201008b02a615201006e82a5d520100b842a1d520100abc2dd9520100ab429d95201005b0af83b72ce0100af03b728e01007d43fae8e01005943b6e8e01007c43ae9ce0100ac43ea1ce0100abc3aa1ce0100ac03b718e01007a43ae98e010079c3ae94e01007b82a614e01005f02a5d4e0100a8c2a1d4e01009c429d94e01006f43ae90e01005d02a5d0e01009ec2a1d0e01009a41d950e01006d43fae8a01)) (cond (Nat.blt j 4) 0x661d8ca410138f2e94ca4100e932e14ca41005972dd4ca410119661d4ca4100fc26194ca41004e7fb50ca41012df2e90ca41010f661d0ca4100fa26190ca4100de92c72ea58641012bf2e9d864100f93b25d864100f8b725d864101193721d864101188dab2e1d8641011810b7261d86410128128f2ea14641010a7261d4641003fffb594641011f72e99464100ce32e59464100cf32e19464100eb326194641003d7fb65064100cf11cf2ea5064100fe7261d0641003bffb59064100cc32e19064100e832619064101090fc661d9064100df26195064100397fb64c64100c9b2e1cc64100fa7261cc641002fffb58c64100c832e18c64100dc32618c64100fd0f8661d8c641010df2e94c64100be32e14c64100da26194c641002c7fb50c64100ede61d0c6410038f2d90c64100d826190c641002a7fb64864100bc109f2ea4864100eb7261c86410028ffb588641010872e98864100af32e58864100b832e18864100cc3e618864100cbb2618864100ec8dfe61d88641001d7fb54864100adb2e14864100de661d4864100c9261948641001b7fb50864100faf2e90864100dc661d0864100bf26190864100197fb4c864100f8f2e8c864100da661cc864100bd2618c864100bcb2619424100d8f261d024100dd0d8661d9024100bb32618c241015fed530904033bc98720904047fb548241 (cond (Nat.blt j 5) 0x1cba75490404b6cb87549040579d987549040577c9875490405edcba65490404a8cb965490404accb865490404fcc9865490404ae5e5cba96390405e05e3cba86390405e1cba76390404f6dc97639040578dc8763904057647ecb87639040574561f98763904057253fd98763904057053dc98763904047c5b3cba95390405b1cba7539040537c9875390405adcba6539040468cb9653904046ccb865390404bcc98653904046e5a5cba94390405a05a3cba8439040529f987439040527c9874390401fdfed643904057bcba6439040436cb9643904043acb864390404aaf9864390404a8d9864390404a6c98643904052a4f7987643904056dcba543904042ecb854390404f1987543904047c986543904042e565cba9629040560563cba8629040561cba7629040476dc976290404f8dc876290404f63fecb876290404f44e1c987629040534537cba85290404bdf9875290404bbc9875290403f4cb865290401affed94290403f652dcba942904052852bcba8429040529cba74290403eacb874290404adc987429040523cba64290403e4cb86429040434c9864290404b84a598764290404fbcba54290403bccb8542904017dcb7542904047d98754290401a9cb6542904042698654290403b84efcba93290404ea4edcba83290404ebcba7329040471e98732904046fc9873290404a046d 0x16ae873942b0406bf6ac876932b0406aa875932b0406a8874932b040633864932b0406a4879652a0406a2879642a0406a0879532a04067e879432a0406e2437652a04067a987c31b0406f0bac641a040676875961b040674873961b040672872961b040670873951b0405fb863951b04066c872951b0405f7862951b040668873941b0405f3863941b040664872941b0405ef862941b040673660876931b04063e875931b04063c874931b04063a872931b0405e5862931b040669636876921b0405e1865921b040678427651a040676327651a0406a16a6bac210a04062c873960b0405b7863940b0405b5862910b040626879320a040624879310a040675622879210a040673759210a040671659210a04066f649210a04066d539210a04066b439210a04063c327650a040667537210a040665437210a040663546210a040661436210a04063f435210a040579fec9769040577fdc97690405f9fec87690405f7fdc87690405f5feb87690405f35e0ec987690405f15bedc9876904008ae005ee5bb4f0cb987690404fa631cba96590404f862fcba964904062a62dcba864904062bcba7649040560ec9764904053edc976490405e0fc876490405bedc876490405bc4e4cb876490405ba5a7e9876490405b85a5d9876490405b65a3c9876490404e25f9cba95490405f45f7cba85490405f5))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x404e2b7c843a040060eaeb190e81012fadf190e81001833a8b943a0407bc875963b0407ba874963b0407eb7b8876953b0407b6874953b040761864953b0407e57b2876943b0407b0875943b04073b865943b040739864943b0407aa879653a0407a8879643a0407a6879543a040731869543a0407fbc9edc2a0407f8ba6c92b04047cb76c92b0407f4ba5c92b040478b75c92b0407f0ba4c92b040474b74c92b0407ecba3c92b0407e77eaba8c62b0407e8ba7c62b0407e6ba5c62b0407e4ba4c62b0407e2ba3c62b04047eb53c62b0407beba4c52b0407bcba3c52b0407b77baba8c42b0407b8ba7c42b04073e987c42b0407b4ba5c42b0407b2ba3c42b04046eb53c42b0407ab7aeba8c32b040734987c32b0407aaba5c32b0407a8ba4c32b0407a6bac982a0404a2b4c982a0404e6b3c982a0404e4b3c972a0404e2b3c872a04077cbac862a040420b7c862a040436b5c862a040434b5c762a040472b4c762a0404b6b3c762a0404b4b3c942a04042cb5c742a04076cbac642a0403f0b7c642a0404acb3c642a0403ecb7c542a0403eab7c932a040762bac632a040760bac432a0403e4b7c432a04012aa4b982a040737a8b962a04073654a872a04073453a872a0406bc875962b0406ba874962b0406b8873962b0406b6874952b0406b4873952b0406e56b2876942b0406b0875942b040 (cond (Nat.blt j 8) 0x100cda96e61281001963a8b654a040063fc18ec876984b040063aa1d6592c10018fb063a21da552c10018e6879654a040064f61fb70e810018e2987d63b040064d41938ba8c93b040064dae9f24ec1001934ba6c93b0407f5b86c93b0405b6b76c93b040063a61db24ec101fbee1724ec1016c2dd724ec1016fad9724ec1001926ba4c93b0407e7b84c93b0405a8b74c93b0405b6b64c93b0405bcb54c93b040063f2e931cec10018f7063eaea318ec10018f8ba7c63b040061fa61f18ec10018f4ba5c63b0407afb95c63b0407b3b85c63b040574b75c63b040063b2e9318ec101eb6e1318ec101ec418e8ba9c53b0400638c18e6ba8c53b04006392e9f14ec101e96e1f14ec1001868987c53b040062fae9314ec101dfee1314ec10018b7062eaea310ec10018b8ba7c43b040779b87c43b040060f261f10ec101dbee5b10ec101dcee1b10ec10018aeba5c43b04076fb85c43b040062aaeb260e810159ad7260e810018a6bac973a040562b5c973a0400628aeb21ce81014fad721ce8100187ebac963a040522b7c963a040538b5c963a040061e2eb218e81013f2df218e81014cad7218e81013e2df254e81015bad3254e8100186ebac853a0404f2b7c853a040061aaeb194e810159ad3194e81001866bac943a0404eab7c943a0404f8b6c943a0404feb5c943a040060faeb210e81 0x1001a72ba7c95b040069c2e9b256c1001931b86c95b040064d41a6cba9c65b0400699c1a6aba8c65b040069a2e9f196c1001929b87c65b040067b261f196c1001a62bac985a0406e6b7c985a040068faeb25d681001a3cbac875a040068eaeb25968101afadf259681001a36bac865a0406bab7c865a040068801a32bac765a040068b6a2e5968100fef6e7f12c1001a2db9edc4a040068aea3b71281001a2987edc4a0400689e1bb71281001a2576edc4a0400688e97b7128100fb6e5f712c10019a6987dc4b0403e9b96dc4b0403e7b97d64b0400668261f592c10019f3067daea3252c10019f4ba7c94b040067cae9b252c10018b3b86c94b040674b76c94b0400669e1db252c10019eaba5c94b040062aee17252c1019b2dd7252c1019ead97252c10019e2ba5c74b040066f419e0ba8c64b040066fae9f192c100187fb87c64b0400658a61f192c10019b8ba5c64b040061e6e17192c10019b1066d2ea3152c10019b2ba7c54b040061cee1f152c1001936987c54b040061bee1b152c10019aabac984a040066a2eb25d28101992d725d2810019a4bac874a040660b5c874a04006682eb25928101892df259281018ead725928100197abac864a0405feb7c864a040634b5c864a040632b5c764a040065caeb255281017dadf25528100196ebac854a0405f2b7c854a040065aaeb195281)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5bd82a190e01014b03fb26201625065fdd9558c3fb25a01067a03fae62017e5067b1fbc2881f01e81d003fa61010fe8628043fa1ca010fe8738043fa1d2017322a3670632065b819ba066b0029d0901a7b964a07259086410a86428057884b41d90ca01280c97321907714c8641063f09bc05f5065bdcd418bd061ec183b7fd0fa8628049e59998a05fc5cd4f97e83a41ac19b00668803719141065d403719541dc6521907710c8641dc54219050b01d50ca01063bb25950e410019e9dcaf98b040068e725ff5ac1013b76e7f1ac1001a35d97fc6b04006ade1ff25a81001a31c97ed6b040068bee5fb5ac1001ab1c87ed6b04006abee1fb5ac1001aad069ea61fb5ac1001a27b97ec6b04006aa6e1fb1ac1001aa7c87e96b04006baf27b71a81001ae9b9edc6a04006b9ea7b71a81001ae5b8edc6a04006b8ea3b71a81001ae1067d663b71a81001abfb7edc6a04006af69fb71a81001abb069d61fb71a81001a7387ed96a04006aceea371ac10019ebc97dc6b040067a51fee5f71ac1001a6bb87dc6b040069a41a36987dc6b0400699f21f65ac1001aa706aaaea325ac1001aa8ba7c96b040069841969b87c96b040471db9fc5b040068aa61f996c1001aa1b9edc5a040069fea3b71681001a7d87edc5a040467b96dc5b040465b97d65b040067fa61f596c1001a71069d2ea3256c1 0x54b9c07673b73977907106e1601018f30720740730169018b867e067e01f02fded0a3f3068981abf5bc622732061b818780740a663a00dc641046f07f8197906f52c69ce5cddddc1b04f803718cc1063c01bc1c41c00060cc1d81dd6e43fb25e010fec9580403fb6541068f05077069f403b660810be086a06e01b58cc1fc0062c19d819f07ac00dc62304fa819fd5f9729065cc1931481b1dbd9274017e1ca01a38061b818ae102887ccf1f5066901972064c01dc1ad82ed2b727175c7f6772406452067f14425063a80370c8c11681307e75b714c42410669005af5f5068d419c1e58e42a19060107750ba4acd961fc9db81d8c42012771908641c64d31b0419ff067ec182100543240551d8ca8167fc64ed3b0418e006d0fec6580449b71950e410736019705fa017ac1a2b065ed3e81861062847983fb192011e7065d81964069417630a0509d8c6810a541080403108481067a951d8c68100dc42504fc418b600dc321044d03f1ecc1ab197b4ec1065980060b55ec1957ec02a191810a84328041a7c6ef060d4187506cac19610087430042a18ca010634eadc6321904025d0d41a4b973a05bc9be003190d41a5b974a040290c90100a9656042a19520100c6545042950ca01066dc49255318ec1062902a550a01542761b0405696bf710c9d86c12af0639819301a9327641a07190c8641) (cond (Nat.blt j 12) 0x15fa6f61e51addc65309042a594e01069c37150ca41c9652190419aa63ec65ed4b042a194a017402682620a4985c64b0419a40a8430804352c0b8ec652190419a45bb01b946e86d0193b0a854380550dd8ac1002f41aab062b82fc2f83b98801a81aa606355448f06781ea99f098481cc94c8419e80badc6410905eacc9d042811270a83208043fa60e01c98321904000dc643057e58fd20a44c1d8c820106780cfc3ac38b7190c64107067507431080418640ff061b01983fa60a0100dc3130518660b0c6c1068840063b818226386b4768062b801d9080100a742304182206506da4196e2330a90a4078443e46201ecc29ea819b8018d419e5564063ac010c84c106f069881a3e068e01c4195b901f91841c8f32b2fd060903dc1e42bc1982cc19261a516d0730bb066e00069e0187b0ac0ab0bb42a3fb1a810a9632762581a72062a018e80bc1bd22d22f066b0196a0a50740a0343d42b43fa612010b0984c53b0661318ec100dc635041cc01d8c881066bde843068ec1a357e6130cac1063f9617d1657fc06b0b3066c0062b064c98421907b18c42410a842080509cc428101a8819fc6267367b838fdc1a2a5317dcf1df0037194c1185d85b81d018f7075076016981ec1f1a8019fa624734201a6407e061c0187a062e81a6906b8460e17b630fd4fcc1a280fea5280421b81b6065ec1939 0x10649c193f702950c2012356377b72588641061e4ce868819f723e753962b04006c94197b06785181f9cc8019230fc96480591f1d964329041bee066e4781315e519875c64b040063d41b21066f41af34e40654aa47c067071bc197706bfdefc290c420106be9ec01af663d3eb0e53818fe143547b65950c641066d401a91c19c1aea0680065433044067d4cd056610018f006bf019b806bb92fc1812951dc1881af206be98e4824193222f3e70e12818fa3c1964427229227065481d47141aea06ba215258ac1dc9642905ca82a590e010018a00e7c96ed4b0418c0063a81af6064b01c6406bc9ea0a060e08d5a63300fc9820403fa61810b900edc900418f120780a3029d90e011afc8ed96a05da4c0fec878041abc33725086410019e8066a81ae04b1477469501c3c064901aea7a00a531080418eb2c3f2596011b906edc19be0a75438076594c641060b37194c641653942b0469489c037219410fe87580418ea766875c94b041ab3ec9421904016e00ec9650771950a414c1aaf061a40067ca0e594a811acdc9654904006af4197906b8818e50f60f56f967d637069cc4943d1806aec1ab906ad41ab306abddad2811c01a370a500dc62504182e00dc421044f9a0f606b0fe9858043e32610ca41377190ca4100764300419af72727e06a84183f0a6537642a060e590a810669401d4c081)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x562002990c41110754963b0500fc9758046ec187200600c963504684298c420173d20dd07005ecac50bcfd46ac01d8c80106b947dc96319045f5473a0a5420804dc1098c4281742931b07724c424100025d8c41854963b045bc2a150a0100899ae0d981b6306cfc6955a14b10903806805e61258ca81064ab25bb4ec1001a2a271101b3c1a256552f42f00dc525046f85d4c0649e1d7b4ec10029d502016a10075422041a23068947fb59508641542631b0725f596c1060ec9631904cf018e14b041d258ca81c63d62b0429d4ca01dc9610904fd14c9842c10a432080401f3066f9a94ccc19667419fe373067e9df0032595c11b206bf41856a01b251b306b9c9dc96539059ec96519041ae1064a4192506b9d8cb7254c24100dc52304193106a8d2a93eb25b546c1c97d53b041a7b06c95d0a586c132d00dd82a595201849653a0612594a81069d9bb01d01b2447d427531a040432651b05950c8641dc965190419ed36e7fd068bc5a80064a81e99cc18818c3ec1901b36065b09e41934066b019f2072901b3406cb81b287f44ef4e94bf5d2c40371484135500c7643051bcbc5000c964304a1c19e5081ae925d9c19e900c062915dd5cc6b45c01af02ff87ed65a0418b1743962b075950c641c96ed5b041a263650001d950010a6543621b0418a90019e606bf12f52cd2940371884106c957 (cond (Nat.blt j 15) 0x1001b217625f4069ecac0590198a26f258e82ac03190dc11f313622966f0a01ae06d981b3e0d9fd5e41d3906eb02a590a011a71f665ecc7cd59819f31a8001afe63700dc4330419ff068df72590e4112a264066a0196476a00dc423041b315e0526431a041bb800aa099c5fc032591c1068c8cfc031d91c106adc19ad06bddce17a819f91a87b1d0c8641dc94329049987a04ac1aef4e04b46647402a0c98106eb81bb206e803c964e732f2f72590241dc9641905cf0e1200a9620804e062c40190800106bbb25b50ec120d0a96328041cf61617723c29db53f326410a041affec9410905d4a506c101ce590a8156206cbc0277220829641a0549d9068106cb1cc325b552c10f306bdf550c8641066b94d41ae2ec96549042a594a01539c65d42b054c9906c12f107901cbc8fb25fb52c1063a0187e1f6c97d43b041b21001a7c065c819be067d93ecdf42b8b06ae87b802950d011ecd643219040294c9812ea06ddc3ccfc01aeb06ab435018a5c97d64b047bc1ab2025d4c8641752961b04294c820106e432610b040067b0dccdac19b436d069c93c41ab25bf06bf18ecbe428c985bccba41a2c07d0a74328046dc1b86a8b89b064fc0190844100a54260419310ad06db46072b93d97db725d0e413cb0a7420804ba018500a754280517bc752931b041abd0142391a32b90065435041ae71ec 0x41aad06dcc0290c84100a43230483b000fc965041e19f56bd0c45880190c8410b613a0e100a543607f18c86410065430041c2a00c653504df06952881b7d06cfc2d4e9819370b42a206d940069888cc5f01a6c06b901b2a1559518cced1074e41b6017d1107e432b12308aa401803fa1d015b906ae914002094505b6001b26fc96519041b44c5690006ef01b3806be868c1da9075ec1d70325ec965090402594d41009654507658c864100d964504cc09216b80068d8699dfc89c5c01c62069801a7816e16f12d783f258e0113e17632e2ba074b01b3300fe87606594c864106ab43d079643219045b4ebddbb652812aad9432190548d69d6a429429d8ca01176d96320904bdc0068b41c39068dc5f47f859ddd8594598491532606bbc1b6b074905b81a6f06cd59b8d1cc06a84bd05d050709c2a818652673e400c943704f16a054310805a902e01bf5652931b0402261d95324ec11400689c1c33068c45dc7e0585dc04fc5803f8f32006ba41cfe168069a4fa8fc01fc9841861d96543904dc4bbc5889c45b458e1d324ec1060f7724c86410a1654932b040068881c2e1721f313c76b13a13b0f92858c1a2c2fb06d819650ca8106ca59881a390698c9dc03710d41142990ca013aedc9431907253b4ec13019b906f8c7cd7d0006af8182e0a76428047db1934cac106fd019b61661f91fa)) (cond (Nat.blt j 17) 0x11ea07b06ae8199234ea41bee0b0241b720769c1b324b19654219044b03076ec1db90b54b6147acde003fb21012f9001aad12506fac9f879c1aef069944a419ff062b47985062fc2cc025908c1d96421907725082413734611f12e406388006b841aeb0ab0b8438071bc50ad6a0069949fc006f981ab206ba8029d9101434062e7f250c641c94dc3b042a42d01a61071ac9ed9f0006ab81b26068fc9653907f259524100c96550725b716c1132777070a01be806f985a4be97cd1bc3e00069fd52701b906b841b213e60fe9658044c01d290cbb82590ca013fa0a8001a7c06bf9206af8f8c4b81a323337e547326d1b606a981ab4062b818a2248070e0688606de12edba4bdc1c6608ed4bd09f45a92fcaa81d7d001a7b06af4bd818af06bf4f884b5f911c89b06d41d620f800a75440402a151810f12a713e169135e654219044d8ddd79cafc1bbe2e312d001ab93be101af912906a841867074f824b65e40f4120060cc4cc598006be04a01a2c06ab8187c00a6426041c31067ffb2590e4132b06ad9ef4ecc1bae06cc870fc06f80326f222759642a0418773b62fa001b7a6b100c9637041da506bcc1a2706acda990e8aac3ac3fc1c370fa527631a044b018320fa3b30fb0eefc931090403257b73adc963219040190c8012674352a60ee0fc3af0fd06580aa40069ac1b33068a48f06941a75 (cond (Nat.blt j 18) 0x1231854c93b04ec803724cc10689002c9074881cf306bc41b2906da41e3f073841cbd072dc193f6780a7410804037248c1110b0ef81dbc0719c1ba77f0d965429043881974068f0eb50bc881722132f22b065c08987c920074314041ced0bf0e0006101cee06d902073b05d00072e41965073b41b23072ec196706bac1b63066ac9e81e3b1ee081ca310192106e8c0073b01b62072c19f4400fec94059c199878c1cb5073e87941a3d72e36606f8d2e06f000728078018fe1e31f97f9001ce906b9c1aff06cfc1ba522d341e370739c1ce5073841cbb0669dab19f19c87a99908bc7846101c7f063f41b7f1bf081cb7072d41963065847887e1fe00073a08b0c073981ce4073801ba4072e9aad9c598c8b99ec78050c1c7806bf908cdcc1cbe060956cc1b3e06cf01a721f106800ca64104006ae81afc4212ab1f406b901b3c1e0068e1cacda4d84c852ccff4c906dc7841bbe06ed9ca53f46d81cb0224175069b8fcc4de1d7b52c1001ce406e808072d99f48a19b58fc6c028c1ae20cec7f2594a411b60718c1aa7001ab6181cbe07380284a9c1ce206be01dad06ed01b78065f3a594ca41d965329047e65950ca413fe074c8df07d47bcbe87c07e87ec193ffc94219041cac001ab107c2a22211eb072f41abb06ccc19d338ea81b73081cab072842bcb9c2b94b0006ac01cbc2202a1 0x1076c1f07580dd42a52884c00081a01981d3006d98546b3bb06e99e06ae81d3f06cb81bec070b019ee13473966b4ed1fe0be1731f717e0bf3350e1073a83890f499958c1c3e070805d919c19f8175363070980067065074bc1b65111a8ee81ba5741ab906fac186c5fa074f81b2d071d41d2d074ac1d27074941d210043210049c1bc5b84bd89cc0359484127306ad48d88ddec93a85e85ec89c1a7f0739ddc8ea0de58811910e8eb08a01d01bfd5601fc263001901881d3b481d2c06fa11081a82847fc38c1cec06ab01cfe1ea6e50106418c1841d3a074ac1b2906e841be75203f8077d81ca106f84182a07117c184948e81d0019084c10740ed26706aa01cfc4b9a3b762a05ac83fadd601b7ed96a057069cc0074981b243f306fe1479c06cf01e28101d22067808fd197fa508641262c86e94b052b48d400748c1b213f006fd41c35077b81bbf5fa21b641d3206ce43946e0566e6326700e900dc943050ed8ca506c10688418710ba00fec86040078841cff06dd4d06aa41b350e4c943219052a529c5b01b22072e321b652c106a8d0f00294481d2b00fec96041cfb06be41b71073e41b13c0fa0f981de8077981c71070b41bb100a865607fa5942410ed7c1985a85f859420f3077e418ff068fc1940190381d27073e01b2e061642931b041848d1288c9419234303a0783fb21601))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x4a141e645b6854961b04ae0c9d506814ae0738c1de0061c9bd83adcc2012dac49001e2a0097613041cac071b94c9d86c100b5324043ad4ca01074cc1e281e34b201e432961b0418ac6ae66aec9f64b05cca586c1f643219041cb86eb0190749c8062a03b4719ad81e340709c1bb772252c0748478418206b8072bc40758c8d9590025d51410eb5428052a81e2001ebdd5258ac106ff52a00503a3fb190e4152407487fb1886416f9073d818ab070f81e2f5a17f53bd1f2141d38074c1ec5cfc02d0c90107991606fb4967a47a222f653219054ca586c1399c00077cce0098653046071f402a1080142a751a045428651a041e3ffec6519041e3c47206f94020d981877062854bd4c48a210a586c1224fec653904bec1c7c56d46d6a51e70b743280550a582c1f65420905593b27d96c1001d3d06ecc1b7306da41b3b075073063075b0187a52806b06b9d24783e83ce3019370be0bb0bd070b41ced5702373ac77e073ec246a3a93321ff57433f078c80074f01bb206a06b981b72341d01c914772c2f41d6b062382e81c2c56f3ab065906a81c2a06588c00fe96504f981878526070ddca81df61f00a75318042d402a149810b51a507384cee0a5946811f11fc006531107f9950e41006532307fa58c641c97e65b04ce19d94816f01c6d1eb1f41ea1e900306a068074c81b681d1b403b258c1 (cond (Nat.blt j 21) 0x77258c241230009631704d91509906c162a861a07725882410063100048e00150c801101ebb074a81a81ac1c3e264065b81966076d81c4029d8981070c41da7a5b872a0418a5002f50f4196d065c4183a076dd1947f00250c4c1fd4310907710c4241061d5d8c03f65141ec6fd4b04182b0eb8728042dd4ca01ebfd98a06dfb196810feb728040065441e01d30078c4c341bf04d4541d8e7393d243b07691aa4ba0db0b1f8064d06226227073a0cc5d848a54c9902c111ce8182e2a2076adf4390604f84fa0a85328041bea6b5060141846c85d43b047001bec1ff7259241060078b07201c49290d9a90b301cc1d2b6a8411073dd7608c41da322d6b006fffaff262817725bf52c1c87d43b07f50c8641001e6f6c1e270ec9838060ca586c106f901a83b250e0100dc945050b59ec02a0c8810ec9738041a1ca401d8c981075ccadc1cff67c0603f0072d4037259410ec98580403b261010ec975805cb802590d812a00633211fb00c643104a87727d92c17295ed16827f4e172d32fc95d64b055d03b254e0106a141ce20ec8758043ae1d6011fac87d64b041d6b187d41be767801bc5fc49941d6e4bd852961b041bad0ec8528043ae14a01ebfdc8a07217592c1001e3506e062f7fb2582412e8fec962907fb258e41fec964907fb259641fec961904740c3b7071f16ec9b7fb1952414ae2fc 0x116dd653219044d7727d96c11c192a078ac029cc90172f073f81c7c6c1e6813c0ec8428041942d83cb27f59681c84d63b07f58c8641001fb01029c1d7bc87d65b058ec3b4b901cee7bb181db2078f0ce40078d43a43a93982f01dbb3323c1fae0ec8728041d783455a15a55a30ab0a432b7b72f30c02614cc1181ceb019fe92e1ca81323078dc04be4673346a90087436040066c81db432b0b500eb98407fae54e4100b965004232257a4b946232f67c46f01eb7721d4e410630e0001da62bb43f577001dad3240789c2ec2b81e740ed96180418f30639418e1077d12d0029d490157257407c0739c1c65853961b0402150c4107cf1d2a14a8167b078b848850ec95480550a586c12e72e6069b372150e410b50b6640068c8fe41a22dc954390725758ec146e2ee2ed425310a054f3718c4241fd6310905b9803f659410eb8428041a4007df0b009521104025484c10097211041dbb0ed910804036545010778402a4c90100a952404037255c16bd067c91dc18ad0018700628840093213040181c81eec076841d3b072fc1ec1c6f064a89d46bc025885c1077982f002950901077e4bb0fe81d655e45e25e807a27707185dbb721d0e41fdc9639041f8007ac41b4026184c12f523232e228065b5fc96d94b0725b712c1077c46b91a42190ca010a96108048c81f29065dc196b07dac1f69)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x16aa00a8324053a81e703ac829531a041a0ffc2a54ca015ef009c97dc5b040325d54106be41e793bd13a06889e0689cdf9098eb4caa58681078f81e26076f019af37f529078901e220607753a26a3fd53219058083e9307ef01924101eab2fa17f4e30a977a01e074d81cbe7776a300a4326041ea3066a81df9077dc1826c97d54b04ca8bdc013407c801cbf120644944903ed81231221670fc077fc3c02d82c5bc14b02bc1ff6079ec1e733b7067205cc4a9a5246ddb070ff0096327041dfa581aca081d32072e9dcd9fd398ca01ea00608cdf41df60019ff67c4bd77441da81964101d3b74a832a05d2a58e8107a8d0f85ddd0a10f212e41148076b76967b20c91ffc9283c44b4f2d1004b81cb907be83f920fd0fa161077e43a930ff0ab0b06ea0a906116d124513f949956784b977076a7640053215041ee10ec9718041e7307e0708c193e0fa00a9320041df23818ff725964137d1dd919d8029cc9810a7310804bf41e3d7f8064f01deb0ec8748043ae1d201065e81e73741d250e81241b21f54ec11c0843961b041d2c072a81fa374a932a05fc81e754301693c1cc39048325bf56c1c84d53b07f54c4241003f81ca907ba83b83b2612010ec0e9130077a02e43b25d2010ed07907e6b80773c4ec3c8037255414eb4f300c543505991295cf1cd81e610f55ae00c965305eb402594d81 0x616590e814a4168330331075327640a04cf01eb10799c1e6507afc19b07e436517412c161074ec4fc4f801e807ebcf07f8469c1df41a813907f8c1d66076d81e3206806ce81eba3fe17b0698c5a99069c81aba068e45a41f6b068ed5a0c94c078f872a91763a117700a8522041e2d0d4d371d086413a76b53a6530001eef07b953cd09d4ad499e99ea83ae15201075d84e45d55cf21758ec10a6001fa91a1241dee1a2076c01fbb06206cd01eb43f8175068f45901ab416307ae00294c9010c1eeb4ef42352200a854205df41da8001fa61bf07ad41eb77c1b31160172068e85841eb13f5181e2907ee81d3d069a54fcbf03078d52941ff04fd076b41d81ab1068c01f62068c85f86e54b13d13a81fc3c4de1ae21658ca81074c13fde943884cc5bd5b428028400699d4f41ff4064f0da01ee33656b04e847d859642a0549d0c68107acc007e845b41a3513413513c13b685e41fb90e82893a707ad05a12145f94a44d81dee077b04ddcb4ced58cefcce5ec50b04e01e340c1dc01d4c881078dc1e35061a8cd41a3b13133012f56162062212a7be073cc5a44b807ff0619f71950641078d45cc007ed4e5903a3185a41a3113013106d0ec9828044d9580300c9533048006cd307ec8cdc9753907725d52410bf164068b04cc1a003725d4107ccc1a2300c7530054cb71cc8641074078b00067778) (cond (Nat.blt j 25) 0x41e60078894541e2663b281eb6072a1fcd5e55981f621d688363f7190e4121cb95b01ead008d81da80feb85805cb93d488d580ced7e16d04d81b23528631a041f2aa5b962a045d81b6b067a8007cf01d6406cb801d50cc112906d8c1b3f07a9d5984cbf718c64152641494fa81da2523779001d6106e9c1da53e70074320055bc1bba0a0fd5b13f04754c63b0615318ec1577076a01da457807f06a855e4c07cb01dbe5727e1001e7d5385750543208041f34773327610a041d7b27f7184241069f610b186c1076fc007fb41feb06a901d3806af03ec4f07955d41e3a07199ca5bf4b577078f07281e2e0eb9858043b661601532861b05899ad96b0182007a855cff71906414baebfdc9a052e81d733a606090006ba802a1950107fe19981ae1081e7d077fc6ed7b81a407fb062bd69c66b367f001fe41bc56c078c5c83150c8641078c92c726150641105b06ec1e2706af59a06df194c8641079e1fdc18a95a3965dc4b04007efc1aae1b7567078b1bbd5a518c6f01b7007ba802588541985c43b04d57ffc43219041a770096415055ea617712c16a8d96fc4b0558979c3ae586010ea7328059d616e50e81a7b943a041d6c074a1d6a58a8113907b9c5f726148641001fb206b1aa17e069981a7516516d166481fe607f901e35077dc1d691ab13c106bd4e859c1dfd16836c57436a7e27e4 0x107e8438080a2d028b207cf41ef907ae41e7d2ee075fff19486410b146b0a852080402e195014794c1baa07ea01ef2a4b852a0725d48241078e03b65d6011f1638019e6e9f71ac100ea724041ebc07d8a8ae58681001afe06bf59fc5b9e0eb9758042bc2f325d50e410a1b01e6c06f881ba0141fa4070a828b1078f84b01ff567f6690c1e7047d673fdb9659043700078810b050a362d46d6c28a30fea748059c0007fcc02ea59c1077f41b2f701eef06eaddf1084c8d9b8307bc50e81b63fc65439041e98a599c407bf01a3701887195086416ad7e9001df907bb50d83a950a0106cfae9950e41c654319041d003a9950153266066c07acc1db5076b41d6feafdc6a07abf6d6810ea720807f70c4241a7b542a06d5370ec1001d7c06c817a81baa07a817d42150ca015765b306ccc1b2b06c8d3e80261514107dc8286307ac81dea00a8650054e81de507ef81def06df4e66663263642a961a0568d7941eb653bc96420907f1908641141ffb62d5f56310eb9748047b8666407ae7abf6e28106dd03fa9d6013e96362eb005663196f616e59281076ccf9c1db906dc59801eb50edc974219046aaeb65d2815f0001aba076b96ca96e59281624015f81d6c06ec81f2c06406cd93e8456536013b2fb07cc81f3007f06dc81a88681dac001ab7075ac1aef5b906de41b350a0d8282d00b9852041ea0))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x11a806bddfc7659442410748c407c8460eb9638058ed3803b018bf079f800a2c81b6927e0a0c8aa85ac286e121077f41c6307ef43d43982cc289244a257f19c8292f07ae41cfb159b19b81f671a54a306bd1fa18b3f7194641dc651090589cc9d442815b64bc1018bb0e8079e8006d941df95f80a4ac1eb5071941fe166f06fa41f6712f53b06fb4ed4b07d941d4c4201060e53941a7b1b11e707cf01bb20a4dc3ae612014e707ea43941fe5829631a041e76068e4006efdcc1ca81eef07ac5290a8d7c48d189030028a9203e01df42750a0a4a845882865070e81fb40ec0bd0aa079241bbe0d9b97cdd8dcbd28c1eee07ac17c0a8988c8ce61718ec10028390f000ba9630450f5077c41c3707ec43a44fc292307cdd2f81ead17a0096515041be066506b9c1f3a63f07cf94cbf7194e410bd079be92e58a8107ef12f99981f327bf0028a20f1077b49b8282227a13b0a0f81c3307eb43942d828c1cb26150e41075c81e301af078f9af5b6a3068c41f7e341ef6301c6606fb1ef4021d504107efc01d5098146007ec8907cc0182bc95421907f1508641660652961b0765bf16c16e5a7b954a041def077b5ab87fd5883ae18a01b86dc5b04063c6dcc51c400709c1fa10b9068981f7382b961a041eea6af6b1078c81d660a38428bf079b84f01e6a00a8540059f19ea9ee58a81079d296e18a81 (cond (Nat.blt j 28) 0x41c331ed2f000dc55d15f91ec1abd060cc84ff4fe4f74f3102062b4ba0ba49c4bbc0141d508201153dd3e409854319044a97ec1d5042014f6854931b0400075423066150864152107c8c3b2152014ed5819b1066cc1bc1d0c82015262a4076bf7214c64116f2e30019cb5230a0ec2837007432404206b8419af43d4e50037760a5886f06f41eeb2e07781029d4420101dd01d370728dde01fff07bed58c456f140074d01ca0dc87519041ffd07be558551d8428156c0a85408040781d282bb07cf949c78cee1abcf078e8aaca886fff72586414fe52d07efc1fb107e9c1fe506cc1481aa8407e9478418f2832951b041aef0608ca917807199906ac18fb081ee20a0b06a40078dced54ac1fe3dc951090610e546c14fa07eed3f01fad06caa10a546c107de078819a52265e32772b31b51b61b70174f3074851d929d1d559401ba593c81eb2078e818f3063b5ffc5f86b028200063103041b2696c631a041f743be066852ed29829d0c6010094311051c40259058146f010073e93e46d5a84293e07ba01f3007dc80372584106dd01bfb074a41c7707fcda84b07de530708d5b5d6610a2981bfd0ea65480403aa5901eafdc9a041e3a67aa8eb96a043d41ea7a8feb6a04207fd13d99f81f6a7f700bcc19fca4b652a07fb0c8641b65ec3b0400a2d81b6a073ec286e6766706720097637041f6a 0x172e0a1dc2823068b019a4066a96ec19a06af5620c1b2206e80287f078852931b05fb4cd01ebe2f9001fed32e4642f80a1e41ef517101a6370b8076881ec1eb462162d07c5743353243256d3b5c0a46e35b828025908014bb0ec94280539d3e4bc42067f4407bc8193d5255f04ec0c700c0ba4eb853941b04500297832707bece064d829d8420122807089bb01d90420107fe77250424106dac007aac2bd24d6bc1c8cb0bed14028a307356b2fc075e56f0019085c16a35bc613f830606ae0639dd6a59281061c0c841ef507ba48061a9b98f881fab061b0732232800187100543160474fa0753208041dee067c401d50d0107b94bf401d504c10db841fa60619f721d06412fc322001d7a075e0becc8409853219043b214e010eb853807721506412fc07a95ed16f418ba07ddccad6881d712ef019dd7998cdec565ff001be707f075a41881e7b5e85f453b2fc2eb5a956e67a4a67b02128c91c1f6107bec1ebb07a8dafc1e37072b5ec99fc6100258c5014b3006321105aa15f4192c53b1e553a0a19d4e019e407cd4ccdad0bac1d6d00d993fd3ed4c91cc286606bcc1a6f0a0e01d95f2e5bb0ec10aa014953f9490d4fd4f95214ff001e41e755357168d280025905010064103041d6147b6727a85665e0009651404019440c15ea64bc8b84b88f66a081fb51ec454813fd3e19d01c35)) (cond (Nat.blt j 30) 0x1b64ec3b040071b0b07291db81dfa73b0759828e0071a4296f0f63a10a4d46dc7a86d8780032588c100d96230658b4c6c10a1a7f7188641079e01e3a066947a86e41f3c0feb658046d5ccc18e27a66a96f4a5b874a053b81cfa07bd08bad93b4ec10a2f696d90a81001c63071801c7b077c5cd01ff90789418bc76b76e067887c028631e173567d1e467e1e556a07cdc19e8002f43e81de437707bd8d9cd9998d4ec1f01ec28ee242060ad500dd83e41ef53660778c2f19894e81ecd941e828ed2002a595010a95438059b16df197652c1729c65dc4b052b719750ec176600c9545052f9cb9d99bf8cd428b762b069918854a0ccc1b6406d99ab55d819bc0a2bc283b5f3066e1b002d96b81dbc7677261b32829b70a098d981f3a141ed3d81f1b9c18b5062bc1f2e42706d0611b4072b0283a1138801d0c441dc87319041e2836b365016ac2ec2f1bb91e4282f57606ed801d3d5899ce00250c801071841c3d0ec932804ce9b759432a041bae4e8572064310804006488032591415f54ef62047773206ced3f428ac2ed4f14e506db41a390a89429d8c20107fbc1c370029770a93633320680670a2e83981ee25a262f071072076c02a594201004321704d0e12e9567dc96329053dd5880194c0410064311051d4c8d0f590a814b70a85308042a5906012fe00dc647041b340097323040250c8c1 (cond (Nat.blt j 31) 0x10ed964805ec21ee5928117f07db01f7437e1a20eb864804054ec41f62076a0292207ba0f8c2977060cc8b43b66120107e9429390a4d429330a4bdbe10076ec0210c9017741c2a616fb7fd07fa860a081dd818231ac074e06d01fe20a2ba92e18a81c95321905ebff14c8641a4b953a045e818371e900e3aa07cec292f076d42a3c07f94ef02970060b08982933283aa152011206f17350a4a1db829300064324041fab073c725950a410065437043b65960122b375101ff2074997d69ee19681a7b965a05fbc69cac018230063a207ccced02968060907fb26150a41073f01e2c13672e0f74f9fd96109041f25a4b963a0616e58e8107ebc8e8da400f564297d078a01cf8071dc1f720c29266e5678729061a4186306184282807fa8ef1ca89ccdb5cf419bb13c066ddd9c3ae5520107f9428791ed0170f3130077e82061848001d710a7f1ca9d8bf719524168989c8d4c847a1067d428765b03b4739072e803194dc10a08c031d4cc1001d6d6bb0a1ac1d27071c01cab7a0775072dc1d356b5074b4287b0a0fc1f7707dd5dd13ec8ec4842a6e0a3ac7d71974c6c107d984841f203ce001f613f30a7950071b81ca9073bc1dff129077cc032d9441060fcab4283c07ff81fe03b273f3635b339dc851391326a36b21bc6fd4f852c2f3074a92cc3ae596010a3a428e71f1985c32b041f6220480b 0x1721c9654090428b50a1cc1fb70ea8328043a994a01728540a041a6d06bac88dfe49f018f3a7b652a07abf6da81b65dc4b0400713ed07df81de40a4f81f24074881e783ff0a6cc186f26978282207fc0282e1a275cfd40a3b0ef41d76277487dd8b50060ec84610a2f0a0a99c1fea1c29622ac37e1444ab7bd7ba2786b77be061847a88b01fe01e2a5b943a06e1b712c1063b48a403ea07dec1cff07e9c282b7e9076a5fa1f9c8988a80073942a630a7fff6e5864107db418340ec3f2060f018682272260040a9841fe40a2c01acf9c1f783f90a6b41869617739076f8293807bf898ca060d402a1890143a0a2d4d0a3941d6f6f407fa4b1f06261ac073ec1fa30619028271bc5b8c975219041eaa1e67b67e3060b5ed5f89eb889400683e407dd4b0a38c1d6d3f60a6a818662601c18326f2501fe7247b98906a8ed32614c64126d0a0905e01e62074901d6407781ad01d50c6017ec17c0a4ef190c42417ae26c2756ed6a47418f526f87b965a05e07e841f79b85dc4b04ea8fb8007efc3aa14a01076e89c4293601e8c02195081060a5300a78ee81f6b3ec0a680183c0ed983805bd01cee23507dd81fbc16e078e03ac8fc02a14d010ea85380428646e16f006094182b0a86538041f29079bc1cff071e01c3c0a1ac28b30a2c428ab0ea7428041a257b5064dca061ac8e5ed01d747b37b2))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x1067c0282707dfc1de51c3ad94a01081fa6522067d42b10511b4006d881de707ccc2b283418e20a094183a119e035ee7295e10a94208041e243ba0a4c80065f019a65429313b9002b25077801b3906cfc1cb9072dc89c297e06fbd04690c40669460a4c07002b24076fc1b3806cf818be0a08481c1cb8072d93f4297d060d81bee3d1a3f7250e41fdc953906197252c186c954a04292b542931b0404b10abf81db900eb8640428fc06cdc4b01f280065313041ff90a98bfb24c641fdc9319059a803b2590142febfdc6a050f03b194a01dc86539043b219201070ec3060a03d5dbb252815ba001de807cb01d9082015ab3a57b60a3f40181fee00632130429750076324041c2f0688d6bc007abc18be0086513045f4293e002910801fb1077dc297107cdc30ea8628043061e41fba0120a23fe07ebc1fbb061b018b027f07adc1da70729828fd0a3e5ff80442a6c0a13fd07eb82a75074f870609c1de00a9cc2aa3201d327fc076c81871074d81fba07fc828200a2f8283c07f801f7a06e842ab307dc81e28065fc8bc3a9d02010a6848887b1fe028f37f91e51e60ea6428069ed90a811e722a0629bf70c86412ed9370ec100b0a9b42a7d00ba765041e8186a077bc296d074bcfd81fa74280a6f0187879cc41ea10a0ac28377e44b47e60a2a4197827a0a2ac1d3f074e49d89dc1caa3b65a81 (cond (Nat.blt j 34) 0x439d8ca010668c1931061a82a240a6e02ba5074f418a9441d3f074ad8c41d297b90a7c01c612bf724c24114206ed81bae0740750760770a6841e00062a091a4301bb3dc9f54b0429bff54310904506ee440c0069d819e8fdc9549041be1b254e8106eb80254c0c10a6e800a9f028ad07e07488293f0add01d200a79c1c380a0ec40c1d90c6010ad881de8149bd2c40078e5e26e4b0002a790a2a81ec1cff0a4f02b71073f429e4070d429ac0ade41d330a0e02802868463072e61b250e8147a46406bf89b12bb72195241c86d54b042931670013e81f01921061e4286462706d06e6b706f060901ced073941f386d307ef01c4c07e8060df082b3c0a4c0187a3d03f41f7001f63067986818b1106e90297902dbb25281feb6419045f58a45f01ba10ace0297607d80e01d6d90e810eb6438042d90ca0122d06816e07dc0187946e0a5cb714c82411782403254d8133a1ed0a4986004f17d41b74078e40254c8c10a598296e3ee07db0006f0a0dc1f71102b2f0a48c186d9543219050c9442c13e51e8001f345c5c57f4c950428106dd02969001f3c065948dc86319051e004e6064fc2ae1071d429e0063b4283007cf81b6d16228182e7750658d5a17b5969a8d498c42810e75208042ae5181863081864623797dc0077f772190e410eb8658051c8070769cb8007ea59e9d6a192811a3002b2a 0x1fec95190405abfec94190405a9fec92190405a7fec82190405a557401693fb1086410168bfb25024101683fb104241001dfc063d00077ecde40077e83ae60e010028e000cb8610400abb4032a19c10028bc00cb7610400abe402a5d581002b370098657040077b4036e51c1002b330098643040077a802e60c81002afb0ec0ab9428e8065c42b43add520106789a0a2cc9aca13946d1428e15b1008542204e957a81aed062c10a14c681066a8014c40c12630039c196c0a68c286d242a2b581af80a1fc28af17aff65a8108c0669ce261004bc18ab06bb179403ad950152c0038c1968108062a578c1cac52b18701106bcc287a0a5f838819674f14acdc8610907f64c864172a861a042a231018a55bf072a149f15364ec1ebfdc5a040dc865090721b656c1006510007f65442410060b7064f002a190810a3e01ab1062cc2aaf0a3801ab50a1b828f00a0981ab374a632a0448c2a39253901a6606dc86d93b056e0183c0ab8ff64c424147d002aab0a2f02b42c8292c0add828200c1b650a2b82b2b0a3b02b630a5b82ba30a1a819370a1e98f41cbf073844142a361818700698c1ac207fe95d81a690a46ed060e81fa406a1204e1002c42aaa0a4ac2b7507ffc3adcca0106d8c287863b00963230428ab0a19c28b90a5ac2ba00aa0aca01cbc0eb75280428e80acfc1cbd0a8c83add0a01066)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x428001311300b1b42a61066ade8001ac068c42a680ae942a260b1c028fa0fd070fc3ecd4429b606eae19324ec1062bda0acbc28f31a60a58c29a71f5062e07dc86219077219064166775a862a05dfc2b200fb06eb41a7f2b323659486410aed82065941ba40f41650e857100698296e6e97707252ab071c401a5068a818b21ef283d029ff0b1a428f30a6842bfe0a4f4296d0a58d6d21f259681875c93b04585bfc01d4c98106dfc286406b84ab42afa06581db194a506c12a60029c2c71a6c932a061f24ca81075a43c02a600a4f02ae2064f01b7913672a631a0400841400ea0a8dc2c6c0093215041df7075942abe003a05e419fe0e40a6ec1b740adc829f30b0f428e70ea0a6cc1c3206cc028e90ed0e5005e02b710a5d019fd1390ae069bc02a191010659c39829f10b0ec28e50e8070a8292f0a6c4293f0e1064d42a18c60174a863a05bb18ca546c10e60eb74380401d0c9810ae841b230abd9bbc192e065ec1b7d0a7062c4182e064e040eb8638056814ef721946410b70b90aab000a0941a300aaacba805ecec8f96b0405eaec7f96b0405e8ec8f65b0405e6ec6f94b0405e4ec8f54b0405e2078c405e1078d005e0578016fd5d80078eff6e59241016f3fb219241016ebfb215241016e3fb218e41016dbfb250e41016d3fb214a41016cbfb250a41016c3fb210a41016b959c05ad 0x10b1907a429b15c18b5073c880ab9c3ad94e0118be45b81cab078f42b4a004d81bbe0a8842c780b1e8d6002a10c010a9d02bbf0a9802caa0a4d04dc1cb906b0f7763072f4192d0a7c01be54c1c7f0a4d819231e10a7882c3f0b184297e1e60a6b82bef1ba0a3d01be100a632005d698ca810aaf02b3c0a4907072bc1ced062c02ae22f507294300865430428ab0a817914ba01e380078829aa0aae02a76009542307d50c864117406df41eccec3b218a01078b001be0a69be50c864173c432951b041d46c49ec2a7016f17006de4cdc00aed02a350b1fc292912c201c740a4ac3801801844a82a770b2b029e50a5cc29f5077d0906bf019b90a2fc1f770c2be41aa1af06ed969449c2b3f12f0a48c1be8063e829671297f19364ec10abf81d7f006e429a17c2bb20a78c4a02a750b2a81df21c1afa066dc1cbc0095317046d81be70a6d02c310b0cc29f20eb64280428ff0acfc2b3b07fd4c983ad9520174a853a041bbc2e60aacc06448c2a700b2942bad0a6f8296c2892178c3077b419b200c9435041af4002a2c0b1d829200aeac29bc12106ec48062d81842b361ad1b20a5e8a8c20a9981ef806237f0a4881e27063bc59c00a7ac2c620b192610c86410eb84380402e190410a8a02c720a3f02ba70a6e03f41bad1018b2742b3227f1a943116106cc45e9e37b0a3f81e23077ec18eb160) (cond (Nat.blt j 38) 0x17b2865c93b042b2500c8653048982bff0aa802cea0a5d05dc1cb90a7b82cdb83f72546413e1f254e8187c954a047bbe54c86410aadb71be56c11b40aa84db481d001216f2200afe42a7a0b390296e171072cc29fc0b1e42a3a06a9429e84a026a067991202970f96321905ae42add6a18e81dc8f96b0470ab0ac0eb75380429f20a6e87063c81bad0ae801af37786fc327060ed8ca442c16e1281a24632c91b05ddde0a9e872001f90a784b00fdc95041a7d0aad02bf10a9c82cbc0a5985a41cab167241e44e4b0a7f81bf30649419be4780a8881bf70a7d02c710a8c819b6064d459151650adf05b02b7016b0a7b829b606ea41aef6f8078060dff72506416bd87c943a0418ec067fddcda432910b061f190e81dc6f94b07f72442410a7d194b246c1004fc7c01a750c29f606fac2be90a9a82cb40a4f858429ec072a41aeb0a58058cd004f82be80a9a42cb30a4f458029eb1ef069d1c072a0293f0c02a1948106ba429f416106fa4b002be60a7dc4f01bec0a99c2cb10a4ec4f9a07298293d064a829b706f902a270b1f82ca00a7a47b429b54c1934781ce023721086410a9e860eb632804306c901cb875a842a04f0ad88292a1ad06cd42a7e17d17e06e9cd94013806f802a230b1e82c7c6840a9dc2be20a98c2cad0a4dc4e81cbc064c0ae829f306fa01ca20a4e419261e40a7942c62 0x5d076902bb70ace43078801e24182b230aeffadfe5ac11c026b241af20a68c29d882010a8c8297e07ba41ef9069d48f01e42abe071a68cb246c17e90ad8429b9074800077fc021949410aee41b62f965219046e771fe5ac175c862a042a3e0098c2a2b0b0f02aff0a9b42d3423e0753827c1eb007ab81df80ae9c0343a82c3b0aaf02d260a6c06cc1cfb0a8b018c9882a2a0adb82d3b07bdc1d121b10a8f82cbb0b2f42a7c073fc92c28be0a5981ffc0aa069b42c6b0a7e01c3da74c93b069d324ac1a7c954a069d7252c1065f42be20699c29ea0a0990a98c6810accc2b2b3a7f954219041bfddc8f95b0406c1b06a48e82a220a80640758d4ca506c10acdc00c2a2206a0b0c42ab20b3f029a61a90a9c82ce90b3ac2a6206de41d23068d81f02a7723e52c1074a805c8d829fe0ad882d2f07bac1a060b0bc2a601a5070d42a700b39c1abb3d14029f40acd051c2bba3819f4065cca068cc2b031b210c066f819618f246c1008d029fc406bc1c230759c1a320750791ac1b6006888cc1ab806550e342b310a9b42ce43029f187c964a0429fa0acf82d2b07b9ff7248641874c92b042bb42019ee0b0a42a3a070bc196d101a2d0a60ace06b0e531940b07f725024106dbc7e41a2c0ab88784022d0a7d590a546c1206a0b532910b04b682a6b642c91b0401780a98c2cba29bfdc86590429e6)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x12a406206cac2d290acc01820063cc2af40a9b0183040182f0abc048800c2c2b0a38695324ac106dec2ae801e8429e9070da972192810adb802950881009f9c06c942d250aa901bbb0a590283e06f84ca990681060b42a3b0add43b81d66075b838419c027c681b230abb1fc82b287f10b48c2aa20a99003e5914107d0dfec2c230768042640bf060bc1bb80a0ec182b009e9806c842aea7f00ac99fbc2a62101f3e5950a417f90b0841d7ef96421904984182c06ee40206809dc2a3f541afe0ae9c1f300670ab9dfb42b237ec4c2a71142bef076d06b430affc2060889a47a5cedfdc182b075f01bb8260009d82a3e501afd0ae981f2f06617f482a701c40afb81db31ac754c92b042bfd0aab490790a8cc2ae57eb0ac85fa81c7415fd5cbc1fc1bb606ec0193e7f24ea061ec1edffc2902b69742c91b04017c3c2a6d1c1dc2a31273441afa0b3e02aff7ef063882ae37e97e80acfc2a3b0f37f807d26506ed01c720f1064f1fcc2b3b0aafdfc1d4b246c1754c93b053982801dc0109c0e06bdc2cf70a9d82a380ae801f290600769c2bba0ab81f981af57310acf01ae13250850740aa802a600a9981daf076ac2bee0af91dc03c1fd418af07a26273606ec41bb5064e41a387ed009bcd06bd82afb7e40aceca0710af8dfbc1db8feb7639042a3e005d89b4b06bd02cf40a9cc2a350adf41f26 (cond (Nat.blt j 41) 0x10aac82aecebfc87a0400b6a02a2e0a0e0a2e007e06d9c2b300aaa01a6b0a3f86061ac1cbf072e41cf1072f42aea54a732a043fad520127c0ac93aff71e816a706eeb1db64ec11fd00aec1e41b620acac1ee60619cf06ec02b210029b02ba07806d842b2a0aa882a78072ec186507b9420b1881866381baf0ac8000a9dc2aaf0cae41b3e07706d802d6077a0aca42d3e06d882aa10648c18f806392172592817bb77c0669018f3066b818f1060f1b8418f06e70a1e82aa800adc1d41b3e0a9fce06eb02cfe0abf4d061ac29d902010c18360a0b01ae10aa929725928107dc029540b0f5bf5e7790a7f41c6e0b92a70a9cc1cb600ad01c81b3b28197d7bc061a0b00c9652042ab506ea02af90b3e82a7b0a3f4abc2a23fdc632905529d8e810a7a402190d4100c9636043ad50e0154a762a041c68071801c660b0d402590d41060a55062c94841a02c02c82ae40a9a82ec1836642ba000aac206e802cf206906cc82b370a9cc2971071d8e062882d49d1bac1db007580182b76500aa81a01b310abe82b360a9c86ddffc025950c100985470422c2c89c5d881dad060a002a706506cb82d2e0aaaccdcaf96b042a74342a6e0aed81f3f0760abd9ff02b327fb0b4ac183a065bc02dd910106089bfc30b3982a41842a630aaf42a7f082c2d062c1da49dc1ca654182f060953e82b790ab482d00 0x106bf8ff01d780638418fa00bd81b7b0b406df42d7d7b70ad982ba20af882d7b0aaf818aa066fcf207064d41921081beb061ad0061b0186d2684418730628419e2070ec1abe0a2f1ef01be90abb01b7900bd41b7a0b306df02d7c7b6386064d07066f82a650667fd062a5f0b5e82abd0b4f02bb90ab95cf4029d48810729c1cad069061c41f5fe099818fa1a70b4bc187f0748440a8c8021d51c10b1942a3907ad099d72b1d364ec123301b2f106de9be9be5c801b740022ec0a8a0bc02b81b770ad81fc01901be50acd802eb0a89d92ef0ad06dd82b3f0adec2d7406de02ab70b7d42c770b1b42c6b068d81a7a5418c1ab307aa8187a0acd41aa3061d81cf806f9365950641f965419042aef0abf418690b4a06881aac064f01d2e08292706f81bd81b706fc0160ec754804887aff65e81388af1d764ec100ba02981b6f18187c0ace02bb406db42ab0061a01aa6060c029be3bc3c283a142d2f06ef41bbb00965250402590841082c6e0b19029240a488c7b106aa81bbf223061c48cc1cef2270abd888402e50a306db02b350b5a82aad064bc19b1063c01c2a0a2ac1aad00b902881b6b0619018780a764180429b93b7282835060ac1b6806a85fac2d680aaac40b1ac18ee72b0a8ac1c76071f01c707e67a77e72301aa0a8a419af6eb063b428a9063f01aab063f88c41c280738b23f65a81)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x41cb25a70b18c1b780074211054ee1ca810a99400af807069a55e81ae306e841bb753a01207aa08cc1a320aba5ce5ce019ed067e614e58ac10b380506b841cb10112680a6cc1a2006ef82967067e02ae700f0a5a0286a0a19028620b2f02ae600b8754042b2b0688402e14c8100c98520614e50ac10060a5c401829720070a5e40282cb80090b2e40202cba0070b2ec0182cbc0050b2f40102cbe0030b2fc0082e2e00c941bae06f4080abd4329cb8273472d0a0c4008c903881bab0aec0f0a7a818fb1c2d6b7640b7802d357251e71ed221076fc1e2907ec4fc803230e106ea82baf3829e9063e860b5a9d8c2af30af9c28e30a4d42a7906d0b6a82b29071901c60077c82b2d00a64240418b252a640a041942c6b062803ad482010a8e31db652c107ae00242db80a4c02ca40a990bf82f01ba50b68c2baa0a79018f5065b428be0b6e82da50ac902bea101e250c1c39070ec1c610718c029d0881062b42abb06494187c7bb0b1c41bf60a8f402fc0ba06e8c2da10aea070a78818f3065ac1e230a4b82ca20a2f02be80ab9019e8062b41f23062e42c740060a4b42ca10a2ec194bec2e41ba20af9c1ba40ab8c1bee72400b8752042826070f5ca419e67ad07bfc4061e81dff062ac78c18b7b7ec96a042c6da5b762a0402f70aafdbc82d41b7e0ae8c1bec061b020a6f418ee0a4a4183a7b1 0x1001e01dc1fa807ea82cf90b99450afec1c6a074801ba606e9ca069f02c35001ec1dc1d81e41ea700b7530041eee07bf940b6c029750a2cc28780a79c28bf071a8297b0b3bc2d660b98c2cb30aff42bfb00b87300402e1cc810b3d43b650e010b5c4abcaacd0b0b801d0c081073c029a5073f02cff27628192f06a84287b1d0c37194ca4106dfd48c1aa300b6532077150c641202c2c0a38028bcb65ec4b04f869fae5a815215f4001b029710b3b429bd0afcc2e390b6981be206fd01be8156cbf6d0c24123500b543104ecc2c27069f828bb06a80006db81afb5ad3bf06fc55e81ba15af065f43fa9ce010b7d81be4001a81fab0097431041b7500b9732041beb001a019c1981841ebc0943108042de50b78c2bf60aee02df52770ada02b725c1a710a5e019fa42a069fca0b6a41a3500a96460402590cc1300325910100965470428310aa80989000a7624054e9d8a810b5ac1a3f0b58c283f0b2b002e94c010b4a860a9bcf808a3b872a042cec06dfcf8c297a5ae2665bf5e206f94fe404dc0b8c01eb200a9430042bf006fa42930c965329042cb123b0b5981a3a0b498ef090b4f8283ac9753290430b3a02ce40b3802cbe3bf0a5d8296a0a5889896ec2bf20a94308041be00a090fd02a695bd6a75a906de805c283707ab48e02d63061885c9853290429ab23f5b806ef8fc81ae65bb) (cond (Nat.blt j 45) 0x10bb0bc0e12a52bc2e500ec945041f762e207cf01f3e07d902d290b4b42cf90a0e82cff07f81ca5042810b1a80294c0812e4072d9d4e502c10b1b8400c64130419b32a3260071a994e506c10b1b800b1d41ba8069e81ca806ac400b30b6fc1f7100c98460440ba8c3b21ce010b0e1efcab403b211412b10b4fc28302b80b48c1f34002cc2dbd0ade018750ade82dbb0a8881fe507eec1aa82a90a6f029a60b5902d627bd1029fa187209081a7d069c01a7e0a29400b507181406eac1abe002d02c480b6ec2db90ade01e690add82a2007f8c1fb907ef418730a6f01aa62a70a6e829a407c0b5882d607bb00ed986054071d0032551015c2c6c06bac29f6483b6196010ec8658041c3b3c037219c1dc86429041ab706e9000aa0b7c819c1eba5540ad8c032611010098433044182c317b006a9403258c81070e41c35009643105306dfc1fb807ec829b1181a7b0710b4dc2d352829e10790a6f46b42b6739ef82c6336d0a7b4007ad42e3d0b181be01abe00754300510a1e01c767800a70a6060341e330acf01eb33802dd4c810602c29adfdc9429041a7606c0b4c82d300b4b829e207e9c1fab0a6cb721d0a410a5ccd101c641a71c80ad842c3d06af1ee029e73670a6dc3070b80325918106de01aab002b3706f069a02870069a40dc952190772550a410a1bc1eb5001c601a1069cc02550cc1 0x41af81c2835004942cbf067b4292407a07b0b6cc2db10b6b42dab0a9a42a3d0a8bc2881b3b0850780f50a8e42be33e9060e800b6c02db20b2f81aeb060a41b24073bc1b3d081aea0a3cc1abe002daf0a8ec2dad0076432041aea0b2e829f20a0940072b02fc1bf70be003d84843dc3e43fc3e81fb30aed82eea0b280b902cba06d0b53108043902cb306bc42b697818257fd0f4454dc2ca9141f81fec06fb01d7c065073a81a2d0b2bc1b384fb0b5e5d4e50ac1075f418265370aaa028f3537610a041a73060bd30b1e418327f6060cc1c30fd642190400f20fa06bb43c02cb50bb9c02a18c010b288296228292006f9440a95308053d77254ca41072e400f60ee0bb842c7706ba470648150ec242ca17f84d48830b29c2824182d75fdc421904d014dd90681753941b0429217fb003b83c43a4206b9039c40b1f02cac0baf02c7206bcc1fff0c2d702f32400ed0af06bf5fd81ba0003bc39c3a81ffd0b5b839402a14c010b1e42eb90b1bc2ca90a3d418f834b4fa275852941b041ce906bf5fcc19b806b98019500c1072e01cba072f15a41ae31c8b85ec4b041821a3b852a042c67003903983a42ca40bad02c6a06bac1f6d00c6423042c6506bd428ef1c54f426f073901af87e1653c42b041cb5072dc1abe0eb873807721d52417fb013bd4d9042810a3b82c76002aaf066b8197d071c00))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x10b7a82aae0b3902f2a0a8f02db60f54b30a6981cad0add82cf066606bec016013713f13e142bf50a8ec2db50b0842e2c0b906da4292a1829e51ff190ca410adb83b65d2010bae81ce4073801c7406dd9af881c49c182d576004f44f04d04ec010c41010afc42a370b6c42bfd0b9882c6306dcc70b3cc1b650a49b25d0c641dc64309042b6906db82ce50cd85af429324f40b0d614f18ac1004c42cb333e07ea8cdc1c7c85b974a043e5a981c7d004d0296f074982ce506d802c3d076c02a6506f902dbf004d02a300b6a82b70543862b04306dac013312812f13212c0a4c419fa0a70ed0f70a80b398b0b70789c1df506b99dbc2ca406d881db306da029230add82d0283b0bbf02cb2287c654329075950ca41f6543190550d842c100c9656041cfa073f1dd9dbc1aa37a7067061882d790b2a428780f0004a44b0499da41b3c0a3f42b828350bbd82cac076bc292b0b2881df7072e41831070e0286d0b3901db10a0cc1e23066070b01ab673a0b5e02d6e5ad0a1f43bc2ca8061841825c87d54b05d8bf550c241004a43fc49819f10ee0b2f420ae077b0292807e07f76606ce41daa06cfc28fa0ab0a0c82ef30b2a41dba0700720b1fc1e20060c01cb62ee003f84a049419f00ed0b2f02ce2081db906f0aaa03c02d02a300b58828370029260b9b020b6b432fa060b40126123067b82925 (cond (Nat.blt j 48) 0x10054302041b331260854308042550c201ba743190429b50a6cc2f2a57307f06eb458654f18ac106df8df9bdc1e63073f42c6c5316fa005c85d05bc2c2b0620a78c2a710b7ac2bb10ab8c2cf7681c625c2d2d0aa942dff1c2cf107fe28ee18a813750bc9441210bd9d3902d246250a9dad97b52c10b7c68ed94a81071f80073b01ce2071bc03fae101005b05b85a42c25714070f110b49c2a7f0b7e4a0a6f42abd0b3cc2e6a0bce42cef0a9ac2de50aeac2c3d0baa02e3c202b7f07fb82dbb12fa7b862a046073d41b68073841cbd6700739c1cbf4be0b3b04902a04d3abf66281eafdc8a04b4edfd96219041d81b33a3b962a041da3005985a02bff0a99420ade42db512958e070d8b0b4842a790b7cc2ab70b3b42e640bccd3d83d81bf85f86ed0a2903fc3e8296f0a6cc1b780059459c5a45902bfe54d070d4a0b4802a780b7c82ab60b3b02e630bcc8286706cf024f506d801bf75f76ec0b3e83f8dc43e41b740a6c8296e06ddc01641660aff54301c34242cff0a9dc2df100c65430429b40aad02cea0b9842f300a6802c34073b41cb9072d52dbf194ca4112b081833073a8406cb41b340719c1cbe06dc03ec2cf56a84ab32c0058458c2bfa4429b20aac82f2e0b3902c260b8c7ae3f1ac1060cd3941c7a06ce598c29a912a0b3cc013f1621610b0c32590ca410064325041ce30afd82a70 0x10ca0b4e82cb40b1f0282707eb41e29076841b77061d01bb40a68c019508c10abecee42af5065d819b41eb0afec7b001bb641d3d0b3902f6300c97520430b7bc2d6b0a5e1d4f24ac12b0006e06e960bf8c2dfb0b8cc2e37062f81d640b3848b42b310aae59e01cea0b2b432af653921b042961528006d81ff8a53c92b042d600121b44040b5bc1e26062e81d60075902cbd4af2f40acbc0321948106eb82c78063a51e018e3077e41bb0072a81baa07543080429a23320afac0306bcf1b2062dc2cba2263e5074f428a6150ca410bddc2d270b4941c7d6a9074f81d280b3f42de30b4c42cf10b1bc02e9d5810bebc2f7a0bd9c296b0a2e42b30009521704d8cd9d2cc1e7873a852a04dfc2ea1102e2c0a5fc1ff1076430804a8c2b2f0ed8648054803f818e1006a08dc85219042bec0b1b9dae1cf24ac1062f89fc00c684286d0020779800c1d400829a4006846805f86902e710b1f82c720b0e82ebd0aa802af20b7e82f6e0b4a02be00b490a0bdb02d3e0b3e82cf6c954329042aa50ed9548042e201c1d2906df01cf5073eda913bc1c6e1380b48260f14ac15563bf6548641fdc5219068ee54a810b3a19cbf150ca416e0074b8017c0b0c820bd902cee0a9f82dfa075b42d360729c1ca806eb028bd0788c2d34005e05f05e85ec2c310aba42f650b3ec2db50a9dc2df10b1d42e680681c1a25)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x43b419ff0eef654329041de7077ac1df76780a7a41bb60a48550e58ac10a3f02fe51350b5ec1de843a752a042dae07b841ebd3b7060f058c192f0618c00740760750be881e60079a02db306fbc01d50c810663ac0c2e2a102ff70b9b82e6c0a79c29b30bfc428370076424042ae9073b462ed3f30acac2b3b063f85a12ec5a8192c001c42fa10768c1de306aec1ce3001c07c81c41c82daf079981e640b89c2d750bfd02fbf0a6c028fa0a0b01baf5bd076801db64c1c2e008621304600c982604ba4fc430acdc40075424042e70002c291624b536e06498006b1ef1ed079842b6a0b0d8cbca0bbfc2a38001ac1b01a87b87b02fb90a3d01ba9075e8d0779028320a0d819c2e6d0b9e42cb363f36c73a542a041def078e42b680b0d02f3d32d2003a995410bbe800670650691eb1e90b4c82cf4063c403259001075d9a0b6941e3c340259504134025509c128187410afd94f24ac10b5e94e0c9c1d750b0b82ef70b5a1ce994a81076b000631be1e50611e3142d2c542da0209078dc2d6c00c7632040371d941063a41d6f412f88b82fbd32343d0b8e82b3e078cc1de506ee81bbe0769c18f90b5912a1cea18a810afec0746f030b4a110b5f04141e330b4f82ca007107694019484c106edc2bff078c01979065e81d3801d1e11ba6c2d263c2d7a00c654104032551c1069a018e30b8f02e38 0x4ff82de4078cc00b5238064fc1e2c4300be982de30eb53080429370a88429a3008d88981bfd66f0bb94196d13c008d88dc2c82c48d42cc2a31064bc2de60e0a50e9d8a811f61f50b7a42dbf070a42ea1078a01e2e3f9079f81dbedc87219059a41c3f068d418fb062898f41e2f0bab82eb806ea9d4e586c1065941e2a065981d66065a44e0022f0ad0ab2310adf02baa0a9d01f250a9d82b72070b8029d4c0100eb8740588c2ebe0b3d02dba064801dbd078aff65086410b7842ba9f965329041e2d3e93380ec7538049df1d7652c1002988ac2fb4079e82d7d142f2aeb7f65b07fadd8a410b9fc239406ffc00b78870028c28889c2901e760b5e42fb0079b81dfc3c1dcb0b5f430b9f42e7b0e0882afb0a1982af90670b8e42d67073cc29f80e0982fbe0acac1ec29e20ae9c2ba92fd3bb07b915ef72194a41064ec00a10a00a2222688941e740b5dcd077e81d490beb81e6c102e370b6942d650e0902fef0bef029e00a4a8292e0ae941bbf0773b9076c01eee063073c42c3d5290783f600c8525041e8032188410a7d16f81dc2ba55205773a0064e001ff07f2225c2d780adb01daf06ef029230ba8030b6d8900a7430041dee0a5881d2d001ec7f5522007a07d07c0a4957cc0259500107ba81eaa07b881d2b843962b04293f070d02db60f307bd459cf8c1925001dc7e87f41e9bd42d69) (cond (Nat.blt j 52) 0x12a30b7d02bb6069d40149f81c3e00a0f707afc0283d81ee60090f6079b40249e42bf70090f30a19c0209c428e00072700a3a401d1f00182d320050b4fc0102d680030b69c0082dec0019440838370b7942de10ad8c1a02ee5009ac9983a43ac3a819030aee130b7d81eb12c20e1d02ee40baf82a3b0ad8828ab27306eed9dc1a250a7d42efc36446a0aeb9a8c1975065f0026d063082cab0c1ca70b6fc2fee0710bd009ac2f6b0b5b8ddc2feb0af9002640e60e80a026a0610b75438042ca80a4b470bf941ca307adc60b5e8dd41eb10e0f42be2071d440b7d03081c24077e41e65065e5d065fccb18942d6a2000e52680e6078f01c2423807981a882a3e065f800e30e52670e40af801e6142c078ec383b07ad41df1069a41e63070881c23237481e3f6a1075ec19610039038c9982ca500a85320489c1df3070808d0e235008f83881e8991b00ba753042fbf0b28829274c2df40e0dc60a8e57fdd4f18ac10b58cc97f71d86415420a8ec6078ec88c2dec009889802f828b61630bcd82d3d0b4d44aa94f18ac163c0b7a85901e37078ec1bb63800ba0bb23e0bc07ab020b4ec1974233419e08b81dee06fe400b90ba23d0bb07aac2c7c087fc90b7a0f677078c41ded22d06fe0023a2350ba0b923c2340b7b42ba700a7630042de400ba761042a65077a3adff5ac1071941bf4228088a4416c 0x400c578ab5ec64a040141b0ad68ed50a8100406b0feb5380400de241c7d00413220b64a9000c4c98071bc0084bc1b790024c62e1002712b8009a0a9d80116071a400c8073a00101801a670043cab41ce70042ab2c1cb70032aa0b0840102dfc0030b8e4008382500a98a5106448911c2bff0a00b20a75308043071f002550c0107bd01f780a9a01a3e6784a12b3011413549f8714a904841f45d01aa6b9ec65a041e7e126070f41ca20a90a69019210bc848940083f41ee9003489ec1a390032d2800082cbd0030842c2ef40bbb82b72))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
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
