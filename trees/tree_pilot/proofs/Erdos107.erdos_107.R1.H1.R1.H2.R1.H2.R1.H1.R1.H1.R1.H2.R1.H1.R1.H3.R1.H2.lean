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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,true)],[(1400,false)],[(2476,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013a0952108040138075210804013606521080401340b421080401320942108040130084210804012e074210804012c054210804012a0b32108040128093210804012608321080401240732108040122063210804012005321080400fe04321080401403fb2d010040fd00edcb4040000007f043e803b72c81001843dc032ea4c1003d803b7210100f00ec9840405003ee610101200eb98404040036e610100e00cb9840401803aa600100444032a61010000000fc138032a60810029003ae1d01001c428802ea1c410018028002e61cc101e07e00b987104010032a598100000033c100ca9640402403a6184100700d98610404402a5d941001d018002a1d941001c8f00987650400ac00edc5404007100d875504006f00b875104006d5802a1d4c1001ac50098755040089001a0000007c1009875304006c00b765404006a00b765004006800976540406402e1d18101700b87440405402e1d08100000027c100a874304058021d514101b00765460406401d9510101700765420402002e1cd8100600b87340401002e1c9010000002bc100b8722040000000f04021d89410000002fc100875250401801d949810040076524040000002f0401d9488100e00a21020403001c8410100a00521020402001484001006004210204010010840010000001bc10032102040000005f04000013c1 0x1005e09c43b72de01006cc3fae5e01009b43b721e01008b03fae1e0100217c008a45b03b6e1e0100217b008985b0372e1e01005a898c3b72da01005a09843b72d6010058c3b6dd601005843b6d9601005902ea596010089c3add9601004f88dc3b72d201005c44f82ea61201004dc3b6dd201004e82ea5d201007c03ae1d201004d82ea55201007e439d95201007dc2dd95201004b889c3b72ce01008943b720e01004fc4b02ea60e01004a82ea5ce01007803ae1ce01004982ea58e01004902ea54e010079c2dd94e01004802ea50e01004e42e5d0e01006d02e1d0e01006fc1d950e01003d87bc3b72ca01004a43d82ea60a01007ac3b71ca01003b43b6dca01003c02ea5ca01006983ee1ca01006903ae1ca01003943b6d8a01003a02ea58a01003843b6d4a01003902ea54a010069c2dd94a01002ec3b6d0a01002f82ea50a01005d02e1d0a01005fc1d950a01002e02ea4ca01003c42e5cca01005b02e1cca01005dc1d94ca01002c02ea54601002b82ea50601005902e1d0601005bc1d950601005b41d94c601004f82e1d0201005a41d950201004e82e1cc201005941d94c201004d82e1c8201005841d948201004c82e1c4201004f41d944201005a83ac84201005a02e884201005982e484201005902e084201005882dc842010058021c84201004f81d884201004f02d484201) (cond (Nat.blt j 3) 0x1da97519040123fed6519040125dc965190400fffeda4190400fdfed6419040129dca64190400fddc9641904033d329a87641904033b2f898764190400f3fed54190400f5dc954190403382f298754190400edfeda3190400ebfed93190400e9fed63190400f5dca63190400e9dc963190403292e698763190400e1fed53190403282e298753190400bdfed43190400e9dca43190402bc98743190400b7feda2190400e1feca2190400b3fed62190400bfdca62190400b3dc962190402f32b098762190400abfed52190402f22ac987521904027c98652190400a5fed42190400a7dc942190400becb942190400b1cb742190402a098742190402709864219040079fed321904027a987321904027498532190400bfcb43219040071feda60904006ffeda50904006dfeda4090402b426e9875409040069feda309040067fed6309040069dc96309040063fed5309040061fed43090402a826298752090402609874209040230986420904067fb6842410018ffb284241015fed6109040061dca6109040577258424100ffed5109040477254424100bfed41090405f7290424100bdc9410904017fb4c4241007e2618c4241006a8a8c3fb72e01006f03fb26201006e89fc3b726201006e43faa6201006dc3f6a6201006d43b6a6201006cc7803b2a6201006c46f8372a6201006bc5f03aea6201 (cond (Nat.blt j 4) 0x4042e862941b04043a872931b0402eb829651a0402e9829641a0402e7829541a04027d849631a0402e3829631a0402e1829531a0402bf829431a040477427651a040475327651a040435872a10b0403f4862a10b04047e43187a210a040420879610a040269849610a040478749210a040476739210a040465327650a040472437210a040470546210a04046e536210a04046c435210a0401ebfeda9690403e61e9feda7590404301e7fed875904042e3f7fea87590401e3feda6590401edfeca6590401bffed96590401bdfeda9490401bbfeda6490401b9fed96490401b7feda5490401b5fed95490403b5da975490401b1fed65490401bddca65490401b1dc965490401abfeda6390401b5feca6390401a7fed96390401a5feda5390403a5fa975390403a3da975390401a3dc9653904017dfeda43904017bfed64390401a7dca643904017bdc964390403bb3789876439040173fed54390403ba374987543904016ffeda62904016dfed962904036dda97529040169fed6529040167feda4290403ab36898764290403ac3669875429040336986542904013ffeda32904013dfed632904013fdc963290403a233c987532904032c986532904033898743290403329854329040131feda61904013bfeca61904012dfed961904032cda97619040129feda519040127fed9519040327 0x1015fe1e94ca81016d15ba1d658ac1015b21d258ac1015aa1ce58ac100ece10e58ac10159a1d254ac1015921ce54ac100eb610e54ac1016995821d650ac1014fa1ce50ac1016894f21d64cac1014ea1d24cac1014e21e594a8100e8612594a8100ec60e594a81014ca1e590a8100eb60e590a81014ba1e550a8100ea60e550a81014aa1e58ca8100dce1258ca810149a1e54ca8100dbe1254ca810148a1e50ca8101599d6190a8101591d618ca8101589d610ca810159d0dd94a8100be725b686c100bdf257686c1014ea1d7686c100bf7293686c100bc7253686c100be728b686c100bb724b686c100baf257586c100ba7253586c100b9f25b546c100beee574c6c100bf6e17286c100bf6d97286c100beed8b286c100beed4b286c100c8ed0b286c100da6cb194681013961caa46c1013e938e1d6986c1013861d2986c1012fe1ce986c1012f61ca986c1013bd2ee1da946c1012e61d2946c1012de1ca946c1013b12d61d6906c1012ce1ca906c1013952c61da8c6c1013992be1d68c6c1012b61ca8c6c1013892ae1d6886c1012a61e9946810129e1e950681012961e94c681012e91d21d6586c1011ca1d2586c1011c21ce586c1011ba1ca586c100ade10a586c100b9e0ca586c1011a21d2546c10119a1ce546c1011921ca546c100afe0ca546c1012991821d6506c1010fa1ca506c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x5ace1d2a4ec101ba1ac61d698ec101abe1d298ec101ab61d294ec101afdaae1da90ec101b81aa61d690ec101a9e1e994e8101a961e950e8101ae99d21d658ec1019ca1d258ec1019b215258ec1019ba1d254ec1018fa19254ec101ac19aa1d650ec1019a21e594e81012c612594e81019921e590e810198a1e550e8101afddbb70a81010ff25b68ac1010f725768ac101a821d768ac10118f28f68ac1010df24f68ac10118eddb28ac101186dd728ac1019da1d728ac1010f6dd328ac1010eedcf28ac1010e6dd324ac1010dedcf24ac1010d6dcf18ac1017b10fee32a4a81017a90c6df2a4a81017a11a6d32a4a81017991decf2a4a81016d11d6cf2a0a810118ed329ca8101186d325ca81011becf25ca81010f6d321ca81011aecf21ca8100ffedf298a8100ff6df258a81010d6d3258a810118ecf258a8100fdedf218a8101096d7218a81010b6d3218a81010eecf218a8100fbedf294a8100fb6df254a8101096d3254a81010cecf254a81010c6cf214a8100f96df194a8100ff6d3194a81010aecf194a8100efedf250a810109ecf250a8100faed7210a8100fa6d7190a8100ededf150a8100ffecf150a8100ecedf24ca81017890ee1ca81017996be1d698ac1016b61d298ac1017896ae1d690ac1017816a61d68cac10169e1e994a81016961e990a810168e1e950a81016861e98ca81 (cond (Nat.blt j 7) 0x15f7b6ca95a0405e7b7ca65a0407fc87ca65a0405e3b7c965a0407f887c965a0405bfb7c865a0405abed9fa4b0405addc9fa4b0405a7edaf64b0405a5edaf54b0405afca6ed4b0407ea875ed4b0405abca6ea4b0405a9ca6e54b0407fd75edc4a04057dc96da4b04057bc95da4b0407be875da4b040577c95d64b040575c96d54b0405a1b76ca4b04057fb75ca4b0407b4875ca4b0405a9b65ca4b0405a5b86c94b040577b76c94b040575b75c94b0407aa875c94b04057fb65c94b04072857bb8ca94a04072656db7ca94a04056bb7ca64a040569b7c964a040577b5c864a040565b7ca54a040563b7c954a040561b7c654a04077673f875a94b04077473d875a64b04073b87a654a04077072a875964b0406fa865964b040726879654a04052dca6ed3b04052fba6ed3b040521c96da3b040536b86da3b0404fdc95da3b040760875da3b040530b86d93b0404f7c95d63b0404f5c94d63b0404f3c96d53b0404f1c96d43b0404f9ca5d43b0404edc9da53a0404f9b76ca3b04072e875ca3b040521b86c93b0404feb95c63b0406aa4f1b7ca93a0406a8529b4ca93a040527b4c873a040525b4ca63a040523b4c963a0404e7b7ca53a0404ffb4ca53a0404fdb4c953a0404fbb4c853a0404f9b4c753a0404e9b8c653a0404f5b4c653a0404b9b7c943a0404b7b7c643a0406ec6b5875a93b040 0x42e19e006ab72b737009843104e6b46b0063e4db8d80720929ed1ff8021d0d813159c69c1d50c201543621b0406a629ac1ab0025cc8417fd7614a10610bb5a301a91cc086ae6aa063cd4e8da0ceb6a594a41725ea94219076a588641009743105fd1cc0717e739540a052bc067e00feda505a9da8cd8ccf76a508641da9521905fbd2bfaa550a4123c001837679edfa98a040060d773ea6281001833ebfa98a04006296a3b65e81019c7b6bf5ac1019efb2bf5ac1019b7b67e9ac1019bf727e9ac1019a7b63e9ac1001868c97ed6b0400619aa5fb5ac10018a9c87ed6b0400629c1873a87ed6b04006386e3b71a810018bfb7edc6a040062861fb65a8100183a63dc97da6b040060899a6df2a5a81001820061ee1f2a5a81018cfb6bf56c1018f7b2bf56c1018bfb67e96c1018c7727e96c1018afb6bd96c1018a7b67d96c1001829a97f65b0400609ea5fb56c1018bf29bb56c1001823c97e65b040061a01831a87e65b040061fedfb7168100186487ed95a0400618a1faa56810188f2bb5968100183e87ed65a0407f55f7c97da5b040060eb21f696c1017cf25b696c101fbd7c725f596c101fb6a5f596c1001832c87d65b040060c1fe6a1f596c100182e87da95a0405fdb9da65a040060aa1f699681017f6e1b256c101ea17eee32a568101e997b6df2a568101e90182287ca95a0407a2)) (cond (Nat.blt j 9) 0x10609dd254ca8101cd4182d2f1064e83fc18b10b973f73b305aedfb596817a615727600b743407aa4c86412e8749320a04183701cc018280b473a2ec062b14c9906c163307c2f11f6a5842416fa078a95d61b04cbccb4186b061a538c30fe872804072b0608c18a70af7352e74f7d653219054c9842c1704d5dedbd41cccb41875742951b05fe0af88982dd0ca016543209040425310a05498c42810b8420804fc0000b7534042dd4ca010b7320804c950428101e5e8743962b05d2594e81060801e9d254c28152b01be1bfaa7b54a8107b72100da95304036548c13b57ff7a1a94d52b0418622ae24a581d53f9c7de91d7aa4b546c16e50609cd3e31f100d652104196a7b58a8100d542005ca9ed42a05c6e55f37c06ee0726f86f40aa1245ec01bb5bcca9c01d4c881ea9532904d066009432205dd81b9bd0e6744e6005321304010c84c17f23faa59464106d63d06ca9ed54a0438b550c864176777735ce594a81732941b04e3ffea9410905548e536a5506411bb327541a0407650a9009653105da006bd060ccb8c193b09431080418367680606e66e248182406263237ca96ed5b042ddf943fa1ce013aa73c6d391ce548281769a92d41b06a4b586c13751b5060a5c739420a049739542a06a57592c1a95ed4b058bdaa4035908c1526410a05ce590a81ea96419040d65421905509842c1 (cond (Nat.blt j 10) 0x5c8baa4c42410e101f88599fb1fa36a54ca41077a95d32b04196076801efc19251637e97e500a965404debaa590e41636a5906410ae00953200418af112e418fb063a59729530a059536410a0418debd601ee04f1f89ef81b01b9de1bf14990c681054310805289ec818f606392a574c6c1729651a05ca544281516430a0400648c18fd47b3b5062dea4b4c6c1749520a05eac2ac00e54b00628818ee062f2a4f546c1729431a056431650b0407aa12e7b47b006536c0ea0f70f8075410807590c864177e36800d6413076a59024107800953220528c18790639418b3a93d41b05ca54c681354c5902c101e85ca402594d811247aa6543219044062ec19bf4794a100d632306a5358ec101df0481e99e895c95a02bc1838281d0c4201ea94319075950c64147ba9ed65a0418a6729310a05ca50c281a93d61b0550d842c176001dbd950c424100d5313055a6a5354ec101dbc3cdde5dd76a54c641a95d43b06a5758ec1a95ed3b041d4c42016f276600d4323040358c4c1a94d31b041d50ca01542631b07aa550e4143a066901872062814c14e14d01df6a58c2417ff541630b05ca50428101d801926060e0bf018bc0e476a157305d8024c84c1061e5ec402e5c98156600b742404186342700192200b97460419660b95328050e802e5514100b842404be8187400543230548d106a2ed7a9 0x1064bc19730fc62306998bf5ee45a8cd4fb401d08081063c821200b62160aa62e0e00e500186500feba50418685c1a391fe27a3f60abb95ed4b04cb41d40060c86d8183c060e03943a03a4182e0018315018791b5060ec18373e13af101bc4bc013213112813300182f4818771b3060e418350ec181ec48c50b63c182b0b53e53e10e2da96319044ad518c4281523729540a04193a00652d0a01c19390b3242d9fdc2e00729541a04c060bc025945815e8064d9ca5842810757f9162183250ca0107b00c9544042b550f586c1c9ed65a05fbc006088698182c060a02a6a53b4ec10a50dff42ac29c0254c5c13b601ffc20619c68c18290b80b95f30bf0bd0be01ff868818280609122cfda9650904c163ea965390418ae064c0c6aa064a018f6da9510905fb6a5b552c1ea9530905edc55f5fe532190418f0063baa5f94ec13b7062cc1869432651b041a429caf03c0eb018fc063997f83bc49019623fa01fd45e5ffc900a965505febaa594a41064f45e44e76a59464106499f9003fb5541ea965490418a2065c8196c065993ebf950ca414af3f5061f6a5f952c1063e03f018705f801fb45c5fddfcc6dc19f2061dc186714196f065b65950ca41653942b042dd50e016a82be064f85bc01b3061cc18b3067b818ad9653219043a8d982dd2c00258c841064bc2dd482010b763280594a4c6c1)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x41fc18e4062881a4197443814306aac19a270585a905cf994c864112427d645b04f05f85f0007d06280de10c03f05d0d801e802a50d410f9001a7a063e01ed0d04728063e87bc19241f91f03760fa1721af00b754404196b7c3dd0001876069e018f8064c8025d4cc1078062f47e4187f061ec01d50c0100954300419231c3065ac01d4c98142e4340e9066e8780db07e02d00061c418fd1f5061ec5f01d018b9061ddcca546c17fad973219046b46906b1ce50ca81162768065e07f06b469869cc1f41f31b51b61b91e11be1ba1e01ae3681af00186d063e41873070062d403aa58c1068e47c0187606ba819e80679819e20b71a91e2472066d07c94b14a81976066f86d07c538842803fa194126dfe6520904017d1b0172001868062e818ea1ec061c81ac186e069b48c8ab8406b9819ea0679019be16dd654329051b43b43c078479d48419716710074302046c03cc183200187506195953b4ec126600fea840418692a91200639418ff1e7061b41990069a08b54c9886c11390e40eb7b01cca03fadd2011221bc732961b076a4c8641ea9610904e884d82d0c8201001868060f0780186614183e0618aa5358ac16c0250c80153c064b8197a065a100af0e60e90e4001865060e46f4186300feca504183a6c183e27e00953240419b7064c54dc1f43f94d45b019a7064ac1a77065dc1965 0x5ecc2c0b9418692260018be0e130d0669853240649898818e877c3b83b2068c848c98d68802dd49010f8067ec8b5a8f6a5042410018bb0be24a0668c02594881320322064888f818e4141b221af4ea068883d41a26102dd50a013b33397210fe2bf229952d41b0418ae0018b7146064b42e818ff23b06384036a58c1542961b07655086417a82ba0018b3237062f42d818b926f2e91e676b67f57f067bc1af30018b2236062f02d418b8065b8306591d0f21661680f11802550d01068c4183922d1ff169066a43cc5b0eac0062c01922064c82cc18f8234062e818b6081b2e068c81a30068b01a261e64b61b5065804d8eb88a84e08c04e55a819ba6ba06b1fa13d061f00062bc1921065ac2c818f7233062e418b54002a54d411611631640ed00953270418350097521044bc606ae419b2065f1ad03f801d50801749632a041f46983eb6a4c4241742931b040062cc18a722b062c44e90c94c6c100954310439018ab1627350a8063b41b818a73a3563067dc4435078161141d50820157a065c81ae40679019b2067801f01d828ea57546c10018a20e1560067d0294e8089818ac137062a04fdcc818ea07113413b065c04f8025508810018a006a8818f20648828c18e8224062a818a63051fb1b50610621b80633e42260c1930007432204df44840743952b046901845d40062b01a7e2018ee) (cond (Nat.blt j 14) 0x196da53a041d8c8201532a10b0400659003728cc1162874ca3b053a9398196a601a2ea9653190500c8652805d2194a81c86da3b0419dd218c68122ca9631090404818bb432510b058d802dd0d8122e066ec18b587da54a043b61ce010019366a406081ab8183c6e8068f1ca194681951a10b0402e194c1865da3b0418ec067f8037284c1862da1b061cb686c1872ca1b043b61d201064d721b696c1560069d2a54c86414b31f7a5432190449e1b6952810b864380400c200606d9d791c127125068d81a2c6b80fe00193f2e1065c659508641654932b044a81a61069dc02d0c9010b6438009c43061adea56ed6a5c9c19652730b8430805c892c0fc0e724067e019681fa0651320b4069c800669cb0098721041b3b068e1412b068c81a2e2706ba6a6da972190478bfaa58641065804065f83fa1d2011f31f42f5069bc9cc20be1ef2690700af43100182e47c46a0bf0641e800fa568c9802dd0820100206a88009c9000639c9ac18ed0ea063c4192f556066bc196f064f4cbccb4e10308a9c294d2870fe6f726757d20b122069a41a256b167d0b70aa0b81e91bf061c42ad0b40063983a5454193c009654204196d00965320419ac2c19e0009651204ca4192b267063b4e063a5f84bf403b6a0810a02050b754080490f86f1261060bd5dd50e58ac1954d62b0430fa0698419fd6a96750af0a2 (cond (Nat.blt j 15) 0x107c1c8c8aa81f54c158819e607728ac818f21428432ac26c931a10b041afb065dd7bc2b80066b0a2ab065d839658a842c166501ca18c681100066d19d8b0ac06cb01b20061e0f0ed854804022a2a253a06f006532104aa418e9741e82f8a900077863da1b057949841af101ed018fc66c62e57806ba1ee01866066e802d5084174186f52353506c941a9aa5518c8281073932a10b0578419690a0003065895a81bf8063a82dd44201727003886e41abc6f407e061b819663be652a10b0400669019a647a061a29950ca4155ebc8a018f30bf06ae5cc5bc4196b961a10b07f69842413eb0658419af852da1b07236996815e30019761200b61ad06dc402dd508100b8546041f0197e482dd506010eb7548052067b0cdadfb61a8122a594864106f981ab87a406a918e001d5098126596886c1062e219768ac153753b0b86548041b92a93f9d218ca81060dd206bb40065a85dc806dc41bb906edc1a7a0ae06ab01aa86e60618818c90054103042dd04201141aea06b901abe6725ba067e02dd0c201c65da1b04192e2150e842c162571d00196406dac03fb614117006ec01aa506ec829c1aa172a59442416be060e8dd019a6a9654290419bb6e7061d6ddb68ec1720069c1423a2c1881d01811a81928262952a10b05cf61f654a81060e0c9044a81220073203047068d61f694e8102a58c8641 0x1063b82b429829c2069f8ba02a0af038c388bc41b646600a9066d82c02a9ab83943980068c5dcc19210ae76906395eb4edc7e81f5bdc1b6f0b80ef0ed4f7066d4bbdfac2bc2c018e7b7ed96a042c94d86c02c02d81ae40b1001a653b5087e8da47e01aff070e87c44bdeac1b29001a643b40b965480539c4941aef069e41a3f0e5add4a81368061f9ac01a3a2ef7fa2f022813b06da06a80069f448448c1a3d4e5069ddacc1a613b100da965043dd9f01b2e12a221da6521904dac1b230ea654804329952017ad0f5fe8721905ce3fa984241062cc3d81a3300fec8404b88b9c58c03b21cc11b0525679001a740ef006543504187d7ed2c407d08cf59cc4847e01afb7a77730ef0f22b0068bcafc3cc6b8ad41a6d3392e306cfc6845fd4840067a9fb0187c28307c00654250419e549c23d282f4ad5ef54ed5b419250a22d560af43fc7d818fd06be4c7a57614018ef3829cadc2a0d067c419a30ba580064b81bab06888e98e903903b6a5e010e4067bc406c9435f97b90b8066840066e01bb30640651ef0f81620760e006788406880e90e8819ee068cb236a5a810e2061ddf9c1b2314192b5f70b7620805ed82d4197e0019b506ed019e313f0f51ec06ec01841882f419bf073060009865105a803b619601503b61c2010b47b44b0063f1f88037288c1383d47b01aef006520305de9cd818e4))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x6d9368ec1c64da3b043ad90a01ebfdc6a04062e6f60feb738041ab93e1001a6200dca5304306ed41baf73dfa5432905bc81ae212912a00182dfa532190402dcc90157b001c333f84746dc06d881c7b741b707ee481b6c664005941a31381c323f74733ced4508186f69b401b61071e9c06dbdfb5106dad98c0614a8192000ed9650418bf062941c3a070e01abb7e16e1725069ec183906da41b73063bc4e866ed5e9671b7d952a041bac53842229ca00161068b4ec41bb62ca070b8fcd1bc18e90e947d47900dc86304b00ed8650418fb062ec18a17bd6bd72106d941b6f063afea54864166c00dc953054ccff5c8fd950864106dd9b881ab400754320419fd950ca41f653219041ba3004e01a24069905808dd100ed98604e9cf28037258c1062060b870699bea588641b7d962a058d98d01b3a06dc81b6806ba1ec89f8ae3ea584241fa96319056aad3658e812fb1bd2f10048c4908b41b6406de8497ea4c864153b001a703e00d965480488bea594641fa96529041b270718bea5442411367b206cc000639418a57a76a706cbc4d40641beb07c07d22707e13017a07f4c1a6a1819fa0836bc4ee0710f2001f81a6907f3b9226179070f819676b70a10700608de0f10a97f15a1062ec193906dc428d6f42d82914b429403b81fb07e3b206fd41c3906cd84c88a41b3007f06cb1da839c18e6 (cond (Nat.blt j 18) 0x11793a8001baf16c16506cfc6b45a06bdbfd5fc1c231661a11783a7003fadca01241c2f437062a5ca144281069d1fb1fb83ae1520100eb85205d00865420403a1954100eb86604006aa01be2061911b87bc1aae0a07b2065f81a6c0b9062883adc8201011b01cef66667213300dca21041cf7067ac1bb5134001aae06a9028dad81cc1ca546a1eb06aa939881471819ea066d019780f016c06e6725ba06fa04c44009651304207b6675a77ad065e5df41a670b46c1a81bfb0711665eb168169001aac6ec06eb9b905801a6617c7b61397e446206d80c56e678581bf0001aa106aadbad19c7a01aa70a06b3962a21b0419e60ec962a51b041973962a31b0419ae0096213041b2b06eb4029440c1069805d9ec1ef81b3a441a6c6be952da1b04806fa41be3671150ec49cb17606dc5acc47a1a954329041b26345981aacc86d95b04006fd86845e179000eb743804223201dec1bf33fd06b94306dad89c5d40061a8833456000fec1ae3b65da3b0719768ec10eb65480403ae1901552b4fd44ec1aa106ef61f255281a954219040069d81a6c6b61345a258025485416ad06356f765510ed0e41f03b6592010ed963805006f858ca546c112d101a7c224b8ed96a058f54c41bb51c6242e190a015fa001be53edec6fa5b041ab47fc6fe0eb7418041bb152d642951b06950c82410ec6428041d90ca01 0x56981ae87f07e8060d018fc063e83b610201164181ba5008742605ff80210c901071d613698e81632a51b0407ae87da64a041c61642a51b04006bee59768ac14b60ba4fe722073068806e1162606f98a7aa3b05b65ba1891c0072b41af9073c12d54c5800b76250402e9c9810709c1ba3070c41c2b07084186f061945e81bf9201c818e71ab06ff419e92f806bcc1a33067f419e11aa382dc1bf506f8e54e842c1199f845b25b6964da2b04407642080407a31fc3bf3b3542a10b046e46ecf9c6f1e90006dcc795fb41c651a962d2a71a71ad06eec6a001fc060f818a2061a0036595412c1bf52e7fea5109041ab406ba803b694c100c9655041a28067c81aa6954da2b0659768ec11bc962da1b041956ac1bb51bd6f50095325041c306703b41bf2e596da54a0432590e0102597686c12e5069f81ae0001ab9071ec1ae306cb41cba47f4fb0b822006afc2a1406fdd600b75250402dd89c137606fc41bfb06dd41bed060e41873060bc59019e7066ad0141be71ad701a7b1b11b37eb1b41b506ba46d8300eb724041be87fe0605a26ac06a0709004f31610e61ae1b0066ac1bab6f16f306ff41c270691b55a186d954a059986dcea8aec0301bbf4791fa06ae41bed060ac19a7060d419e3061bc1b6106ec41bb716e167111cc4fc39019a90c1a77171954a10b05be05c55f81c241b01671a2)) (cond (Nat.blt j 20) 0x1065ec1b25061061cc28c39ddcc19bf56f071a41941a35069ac1afb5ed66f060bc183709ccd8941caf0700108177fa06fb01866072f89a41b1a900071bc1db306bf41da6071f48785d95176a5482414ba070d1dc0676e401b2c581b3c06a9833fe55fe01bea4c1864072f099f694c86416a702a5b696c172d072a7695086412d890006facf071841c69076b41af7076801c77a96520905e881daa73626553200ca657041aa306aa41a6106bc41b2531ee5433a4613f706ed4193d5f9070f4f91fcdbcc1835072bccf8006fa01b3e26c734553f098d406cf0c4b0361070f81c7c071992e02ec0294854177500eca530403fa954121fb41ca13f3fe54219057d0352c5b206a901aec06c8002a5904138ef90ec1baf060bc1937070ddfb5bb41ca9338012a81d79071b92b1d88cec1c601677605f4a62d51b076990864106bf1ff0194633106cb3f55082414f9001bbe4a6075d41c6a4a873e337070f01c72da96539041c21162729238074d81c2d06edc02dd0981060c08cc1ca81b25bb56c152306c9d9b53d7698c8641fd5321905ff6a5b54ec1001a7706bcea5f54ac142e06dc81928001b2d063f402a5944106dd81c204e8064f01f4037298c1070fdcc40298854100a621304029840c106990f070a86f0e00eda550419f1065d4036949c1068981f8029944417ab00d532505cb01c2a628 (cond (Nat.blt j 21) 0x10c2d4ad92b019b506fe4ae40073b92f81a3c074a01bf84ab01d8da8c1c35072ac18670749d1f16ec3b59520106fd819ac091f0c9d1d1ba0d98047606dbc19394ed07385e940070e0af003fa9941061b4ac81d21062850d10d8bd0d8c1869073a549c6723060cdb427531a07f98c8641fd63209041cea5307e606e8325798ec100ad8cfbfa98c64167d06c8ea5f4cac106fb0fb019a24783ea2f22f3006d41ce1066b418612a8737da6532904b073e0c33a019d41c270769030618c1c29081cb5063f418ed27706aac1a6706cfd9eda856dc187154a99cd4a4d2440674076941be6070981da32b21a20c96548041c27075e94fd6ec71b25b500eda67041a26067a81a647f80609802a584c1063a41cbb068dc19a1952a61b04a85ee018347306a0073d01870064b14ca986c11710087326055988d40060ec1d7453938d27e72d00a653504a00a9637041ced101cb5060d6dd768ac1932a21b041ab503e9948641253f41a7d0ed9548059b19c83c818620753208041b2f632a10b040068b480778c1ce73fc0608594e886c172a06ab80065dc197106aec98c406cac79c006fe0182e2732b7072a1ea194a8c6c1069d59a4183f0c9c10dd48281065b87909801b280018216fd07386994c8641001b6b06fbc1c3f0758949d68c1802a41f41ccc076bc29c1c71076d41db306bfca076a01c7f0c1b67 0x1061dc1cc193b07406aa4197f0748c1d8182b87da93a05bca4ca986c10638418630731e36fb5b9001c781e30779d6b01df81b668a898c98a0bcc7f4862e1c1d62063811d51dccd4e9018aa074a95a06073a01cb24c2062f018743b56e23b647e06da81bbe074b81a5f981c34433067a8006fb4bec03b298c1060da9632904187f58c864176e5707c1be0074a818818260018a50749418a7074bd1e4ec018b776f1001bd077c86c14077856987df69950a416276210c9ed8ac8848d4fecb07385dc420748d3cc1a71061c41e39070f54ed18419eb53553d77d073940da9542904036a55412781fe0065213054f41b290063217041874074a14a82857b01c38114ac018c40c12eb43b67bda94319054e418b64ff072f9dd81874436074c005e9070d41d254a606e841969073c51dd9e5a8650a986c15bc060981a7641b8819bc062d01cbc774061c90d01d2e001de71b21a5248076d95ec9c58857dc01d50081067801b22061981cf8536101c60061b801d081810074204041e22523065912840066d57ccfb41db25777634b4331076f01c21074bd2906b579f6a7d96c1ebfda8a04dad1e094a332e47b6ef36d001c3806ff06a17807b8d912841d2c001c3f076b95cd7bcae81c3b06d061d4785a9c1db6072bc1c79070e41bfd2ab0b6074f1306ecee7b69a81407942e9952011e518f9c252d))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1001ceb10026188410ed862805a37b078e17f44075ec1d25181aa720b912ac1869241d71067e419b32c1c2d06cd5bb4c500071819064a0de99e002a55141078d97ec01d50901079ec1d72075e01d2206e888d06e258a906c167f06cc6a5950641a96543904025951412bd1dad929139db92a590424100a410304606fc81962101d68067c1ca190681064f5b8ca1bf865da4b056d0ae05f80070d4037290c16be0eb6528041873c65da4b057a04072a01c3c1ba1c7b99996b88070e81da087ca43a07e90c86410178d6b42e194a011ec865ca4b05fec183b075ec19e7141933779001c361b41e86605a8676738652a041c3387c943a041d78a943219040078c07ec1dff5e41ee0722ba66a641c2410207480906b075881a2a062c01b6c001c27062c4187f06ef5efc1aab079d41b630fd471654a21b05990006fec1c25077f1784add99c03725941075a07ce995086415eb6611e300dca61041ae4065a950a986c1074c5b852dc0005421705006fec7c81df65bb0789c7941a4ac48dd8dc1e20077f81cf7072841c652f30621ef235098c41ae13019670a0075cc19ff062ccc80006fd01c606601f3077d56ebe9950241654a10b059528c2c1a6541090403ea594157f06ecc1ba30b84108055d994b686c12e96ed066ecea52d81d2706c86dfb6568107a954d63b04006fc01a3c06ad803b69941 0x41ca1063fc19f72aa5b50ac10bf076f81db4073e294b506c14bf061dc18b906ee56f9eac1a7f064a41d7f060c4192f567077c403ae072801ec1941de807598196a3bc076f01e796ba63e06420b071f852af5b45e15fa06580ac13b1b80ee42d41a3a0f4076c818ba101922fe6421905bc95e64b058901c74001d27148071ec1e019673b96b70615b14e93b6068dc1daf061cc1d63079d98ef6a595241064f01841db82ab2ac6bcda95439057a01eba076c57bc1de33a06ed06dd41beb071941c2fa97d42b056dd4881cf0069e0196c075e0182a064a15801dea00e941c710740658ced5acdd781db526f5f506ae7ea5506412672684e4062cbea504241076a41a31001c6e071e01c5b07ad41dac3b26b0076c8f9c01d50881064fc1dbd615064d5ae49b01d0e06dadbc5bcc193bdc642190510769818e4062b94b03dc98e54a8c6c106cdc1b7b16b76b6b372f065843fd15fd5fb070bcd9718b686c11f0066b81d2c1c1cea071f81920060981de2298cb686c1520b54d63b0715358ec10eb542807aff7168100ea01e57b2e3b6568122b0b8542804183c7ba7f2076e93e6990c8641001c600633a46ac067064a1a88d076901932076c194a906c1952a41b0419ba6a6075e019c18a006a817a9ba018e8fd6421904007199f3b53a0063a019ee066b8196406ca01c2013c642a10b05a8c029951c1) (cond (Nat.blt j 25) 0x1078c1ec01ef6078981e240788019a000b5424059812070e650a8c2c1481ce466277a77877c071c81ca2073c026a432407591e9818f80728081c4581ba406bb0ca0ee4006ddc1e2d065f41c37779073bdeb58f81ce3942a21b041c2207bc9de9dd8f6607b23819bc7721850075324043add4e01a965329041d3f50d94da4006df0186e078d02e80064b419b763d073e58ec1977070c419bb38192b34c0ddbcd8c9e43fadd60127927a27b27c018e41cfb0b76428041e7006cf18f02d90ca010feb65806dbb61281001eab07ca1906da81e207a07a62f9073d2a5908641481cb5201df3077bc196f064d41933066bfea508641070a250a842c106dac1b63763631769767071c482f7072fc036191412610b686c10639418ff3a6c84da3b041ab8066b82dd4c20106db4183f078942ac007a8cb072b9177e073b01e819702f177806ff03b8a3e84bf077881a2a069a81a2407c06ee1a941a10b041c7d06e95cf58ac1c6b7630b8653804bc0e841cb8864da3b0721b692c14ea063881df65725a20053202041839060bea58c8241a943109043218ca0157a2f801cbdb9c1c7306100196607388706ce01dee76e2b55ff3bf064f81a60077881db82b63be6e6001d2f0729cecc1ef5181b37077b5dbc1eb33aa0798c1e6117d06badbedbdc1b2106dfc1aed06afc1925fea420907fa90424106fcc1c6d (cond (Nat.blt j 26) 0x1081c6d0bc4390689dea4007ca01bb2079a01c787e8078f81e3c078e019b8065f81ac1c7206ed9ed1ec9c074a9af81d7e00b7624041c670076421041b2406006e7c0073fc1f81ca7101e253ef068d41f2506ebc1e65071d5f941a7706adcfc8c068941d277af0c1e3b078e41e355819b5650a1aec02dd9101075e81bfc06eb14e01b1d067780073f41f01ab50688deb4fb4fc01d253ef3e7069bd206ae41ca50054100041e22239070802d50420107c9c1c65394a0437e076ddea4df4c883981c230ee7f9363083c57b407e07e606df0187c64acaa590c6415363be01ad0cd01db47b6071918e8ce2193686c1001d5ef01f2207d901c1d06cf0d071801f33078a8742c078981aae06642d073c81f81cb0670080073d41d01f6306f70c070fc1f2106cec1f32078a4642b078941aa7069b5489eec1b773e53e800da315048073f060628130b543280436af32f076bdec41c3f072acccc0190c80106452052e070881a1788007007cfc8070ec1efd06cdc1f2e078942427078841aa9072f447bd0b93740bb076b5dfcdccaa418c006f07b9de81dd9ab01cbc072e81aa80b40788018f8001b81f3d069586070e5eec1efb0eb7528050917881dfe06a801aa606982a57686c1072e403690541082d0dbc2d81da877836e0bf0b7001c3507ca01dff6a75ff3270769cf841c37078cccac18ff3bc001b7a 0x10096521041f3e6bf5740758cef41d21001cb0241c43941bf607ab0182e060c8fa475730e7520805fd5fade9def41cb500dca41041be0070f9680010c40c1071ec18bf062f4b071c41a2f326410a047b82074f81ba26ba076d99f01e3e063c019fa62607ac00075841b79070d48dc3e5dfc00c2fc1ac9481826060b01c64073a046a2070f81c3a577964a31b05e841d3b3b2073e50a460a9067dd8bd8c41980074f82f41a47401ce6063079901824071881f6a079801dfa067f0015080016f90e0965a31b06596906c1074dc1c61070bc1cf53f91287b900a31030429018667e07be42407631080419f106062b001f2c462075901be8079f9ff818240097543041f6332b6b106dd41b710a000db9530419ec079c0c8c2e548201101df10d9652805bc3ea59524100025948c1673075afea590641001d2f07c802b81cb7694141e353ff069941bbf079d41a6b7f57fb34db81d69067b4dbc1dc9079a41e650679419b7066ac1a25078071fc02e5084100b9625041be15defdef42e594e01074d15981b01e81ac00749c3b68420116500a51020403694541001d27071c42981bb7079b5fcc1bcfdc1caf31fbc1c2b06cfc7f4343d37b37a534078dc1a7d3f1669501c2544ae1ce190a817fe5f836e3407ab76300ca415042f000748c2881cab388078a4fcc1a392775c1a23073fc5078cc193b))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41dfa77c3fc079f01e3c074b194a442c100a9103041d7809ac97997a449c1f26738067c8ff92bc0079e41d650a10628c1c3f065a43f03ac187b075d44803b01c3b5eb5f9073b44cdab404e8ea9f65b0404e64bf01394fac04e300eda860404e03aa001db500dca730400769403fb58c1012f488c0076b878c0076bca94007690037259c1001da23a1001dab36b001da0378001da9176001f3c00ba74604007cf98f80077940261d041001f76009764304007dc0029d51c1001f6e00a754304007d9002618cc1001f6a00a753704007db53dc0075e0ee8007caca84007cb98ac007da0025d84c1003c8183906ea457ad075edeadebc1c2307ae41bf5072f41a2d068a419ef07aa42f01c270ab081dad72f3af0aa077bc1831073ac80e10638c2c8a0b33e5074b40075c81f630f1060e01c2207ae01a280bb6ec060f81ce40c19ee070981cbc07aa0183a06ea89a047ac075e9ea9eb82e95c41a683b10b90673b2081d2c0b207c0b15ac0e0003c0183d070841eb70689c1ce300b964504256f0650b8068a9ea0183606fc82e850be063802bcf887003b81bff07ad41835060ec1c7307a07560184707aa41a29068941ce16e6072fc02e551c1075a9ff81d280b811a882e54c2010b527a536420a05fe81de800183106fb52c09d8ef42e4150c82010a900c0e807449b072cc4077fdc9402a59581 (cond (Nat.blt j 29) 0x100732020419b8532640b059e99dda941eef67801570c43543600a9643058f9da4507dbc02a5914153d06ef06662265066c8577e4a90096546040255094153e6f8478071917f01e785a76e807bb819b200180b067ec1a2773e0618c1deb061cc07c6592941e7c060f0183a531068981f6a0c18ee063a36a590e4163863d6e52606f5066b404dd344060e81a2207cf81a2407da05079e94bc1836060e01e6877247e53a62947f542931b054f54c9498199b91bcf23aa56816e8075f16d0196201a44a078ddeedee43b21ca010688019fe07fcc1e78079a01f6407ce989989d3e723aa5a816ef5357c02c1f2400b07c940341f7b00d07df0035100762020402d000752020402c1f2000b079f40281e80241e80241f2200907c9c0241e7c008079f401c1eea00607bec0141ffa00407fec00c1ffd00207ffc0163071d018b0062a81f2a0767fc101de073b069e8025908c14f95f007bcc1b7b4fa09dfc1e7f126725072fc0081dbe161062a01d1fe81c7207ca1ce41a784f807bc81b7a4f95ef062b97857e41aa0724001cdfe45801c7107c9c18a7062a418ad073941d6906fdc1bf97ef4c1bc1efb4f70f45ee07bc42941b39084a57801a7f128723072fc2c8491ced18d2ac2ec1d7b0a812b6b1069e43a1acc00727f806e4f607bc01b2007ff41ef45ed07be84fc18a606fd9fe81de8071c01f26 0x57893edcf030658019f4874d31b04c002881c81d81b5f99a981f3447b47c062b02fd3c418b007d981f3072b6f36f52a05b7301d7c06580b95ac0ae9bf000710a10a90a3062701f37067fd5481eb107bec1b1f95a941f3347a47b062ac2f82f7f99486414ef062b802a5d1810c1f2fb8e654a04ad8193a07d881f2c7270dbbcb8400a50780a06fb6f5630601f33067f4a906070bc1d75081f2b1019ed6e82a76e66e12a8001f01b1f81d298ca817246ec6ee279001a81f41f9be2a53586c10788dca81be94f00649c86ac6bb10006800a9633041d71064d58a41e31001c42cc2c81c2806799aebf58c4241fe6310905f901e346302b6d653109041c2701ae36950c641060e418fd001ac1c01801ea007ba9b7b4674441bfc4bf0a2a0019040c1720742961b041efc064a850c0381925606f5de1b99a90007406c06e07206f0707b067007bf8707c8988819ec6e9d65410904a0618c9f89fcdfdbd81df50778dad5ab5acd9f9ae00681f2607bd818ee1f80095412040250c8417206e5066e1b9005c1bc19c1a81adead9ac1ef90075320041efc070e803b6918100ed646041df800ed641059f9db9aad7e419e36b06e0f654109059d41dba0736a400ea9440404190606c18cb43943a4af187319e598d9a1db958ca07dd05061a8187c077d01d62652d41b05ac4183306fcc1eb9079fdcec1ef5)) (cond (Nat.blt j 31) 0x54e1d77e7a9068a56f1cc58801ea307fcc19a706adc18f5001d26062f1ea1df400b70e75360698c40a2c81f350b8432805ead0c9d46c107bd41d7f002fc3903b439c2d02bc294197c533068f81f7a7e37e25ed123dc652190419f7071bc4ac197f2d9b02774070ec1c336620c1f231418b7079001d1fd5fb01b7807c882e0c8201da9741904c9d04281002b82f82dc3803902e439c3841fc1c6a0a92e552d0065205041cb10f268c005320705dc51e80194c041062cc18af2ee2ef07cd41efb3ef766075f41e337e6071a47065dc021d09c10087425061d358ec107f99984276e7eb07b7e20029c2ec2e9da01e61636a54d61b041f6c07906889dbddb8193a7f96f863b6e907da1c8dc81bf800a50a976a062a41ee507d8c1f2309d981e3f0687bd07efc1a77002902d02ddda418a807b901f2e07f7f852376a5f5729320a0419b5633002882e82d42c92ad2b018bc0ef0ee4c1cc1f54841b41f6807d981a30066068c8e073c018a6da97209076a5cc641a97d63b041d25fd652190594b4c6c17fd079b4186b069dc1fb70c287807cecbb1bf9b06dad09cc428176900284187f0f30659f6a5d0e416f07bc6ee0b954280432550a010798802e595014ae5bb4ec1002b82941d42b42a01801f3b0660688d906895cb51f91fc18af4f4062cc1c790ba0ed8728041efe07ad18dd5101f30064a01926 (cond (Nat.blt j 32) 0x10a2907081ebe073f01d343bf068f81baa281a7a0a0b01f2e33d063c83003b428e8341f6b06f95807eac407cb41d3b0ccf01cb56ea069e418f1fd653190400ef2c28290a0941ba706af41db93b57e707fb41eab003e81fa807ef8a0097425045076dcecc1feb072c4edc282306aec00f80a1f81fa607ef081320fd6528041867061cc1eb70fec84804186e0c1f7007c99d2594a81076ccebc1fe7072b4ecc1fff06adc00f70e40a2fc407d881bbc3e1325ce8107e841d3106306406af61325ca8107ff1ebccc41caa0676bf0a0069b800e10fa0f40f14ea4eb0bc060d460a0c4282506b8418fd12e12d072081f3f63307c8418e506106406af41861062bc1eb1003ac3903c03803e53a53a850a0901ae0063f04b44b01ab47f80bb060d01af80b10a0a01ba2071f019a82f753f066b1707ff88f0306e99fb9fec8f5c9bf590424107abc183f003dc3c56677541ffc37706080182187ca54a041e77062d400ec0f50bc0ad066914ec63d7c9b858d02066a1372c07fe9e91d981a3c67d003ac2ec538407bec2d8bc8182f07de41f3962d0c23715d8062cddf019f707e5b607fd400ea0e30ba0be0f310d0c1efa0ab066894d028a35355f00b5060b938d3914e5ea9bb81dea068e01a2a5bd67b62107fd1be01ab8066a018f6003a42e43883b03c8330207be41f630aa066854cc28a25345ef4e24e3 0x43d41eeffe6431905dd42590ca017a1772776004a04dc4cc4f04ed0067d01ce2061d81a1b07ef9ea9eac1eb07b56ee0618c1d7c101eec07ad8a7657640049c4d84e819c40ed652804c07ec11061d193819f253a2c1fe206f90286e3c292517e07ef1ed02e9eb8a981861077e003b5914173b73a7a7078dc573e07bbc012f13312412a137281fae061c819173019f0538241fe0072f82e594a0107ee472a37ac067ac3fdcdae5bb52c10c1ee67b07387aa7377a4078d003b50d4173a07bac012012f133134061b8181307edaa57506c1653d41b05ce9da9cede801eac003f44b04a1d20186b405067a54c40255080107ee01bba0a19050a3ec5d01fb2072e82c038800fb12a1341331266c60e607efc30679c1c82839061a4e07ec41d37063fc1f5e901d3927b072e42859534c6c1004c83e44c590a3d01fb707ddc1bf1064183e81af70a1d8283307385bd880c96528041bb4501aa40ca652804b7e407cdc0194c941401dba0759038509d8428136407eec1eb10b3070dc1e8012312c0ff0f4501f7206fb0286407ec98e14a018621c1faa32b4fd194803072b81cbc072f8ef028320a0b81fba07ef17be1f298e813a9068bcef81bbd06be493e007b8cefc18b1003c81fb00a3b524fb6efda65109041bad35ef81f31427510a041dba003bc3f828ea3c1f6d06f9da07eb4183d0096520041fa4)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x4391c942761061d90c828b006db01b740b0436064a81f3c005ac5c45d8690e10c2c193719da01cd5d01d270b9643805676387ca64a0428ad06da4017716816c070062d82a01ec1ffe2d0c02862da95309041aeb0a0e5d9028692e60a0ddce46fc1e63079d41f2773c0c186307fc41b3b0a2ac1d310a0b41af5760060bdea019fb7e6005985d45e41b818b40a607907ff097630a1a1ce81cf02e50a0d86f97b419fa101e6207c9aa5f552c1a94d51b041fee7f2005f05c858c5a462e20a5a41d90420177506a062c02881d41ff873f0a191cd81cec5e900a9653042e0287f56a064b6e5bb56c1067d82e590a01424004f85a45901981f959dc073e01a2a006542704a06b9cb0670ca64280769950641da65439069974c6c1a65d41b0699750ec109df419ff581e695ddc01f21004f05841efada64109054073c4007406fc8287c701a201ac0a5801ffa0a4060fc1fa4075c019380a50618c2983e8016216b13c13313813913e1660734418a106607fa5e0065327043f4a89d981ff807fd81ff4180190c8c106afdde9d92e5bf52c13ff50c82417b1a97d43b041cf207ee1dedd8de99d91de41ef2004b44f05844cc4e01b5817a179061ec1815067e5585207fa41ce72c1fe34c1fb72881c61b1073c5f89ff40194c441078c9df9dbc22dba01ce80f10ee004e84f84ac187906b79673f07fb41fe1 (cond (Nat.blt j 35) 0x10741f10781fe1f406ab5cf419f94c8d01a7d23f06ea41a790a78801d0c801061b55e028aa079812e88d819e0b7da54a0553694e810678802950cc106ab41b6b078cc8d41b80150c8012054c906d831b61ca8136862ca41a058b29468164006f1e87340a6e41830004310206dd368ec106cb0182007af01dfe690007941b0181e3c1e770079078c1ac62272c1d7a4403190d41101d7b061b2994c4241531a60b0419e107ccc01bf0671e01e6b7d964a048881d75301a7b72b0679c1ae113b954a63b07ea550e41077d40298c541fa631090441c193133e006e46b81846e81a76726069981d6a16806a801df207cd3b68c4241b7da64a06df699681641a30b04a7f001cdc63109040298c44106ad41ea912f954da3b0401b06097f907cecda93f18bdfacb0fc97280403f25941531a10b04994b075999528c6c10b951080419ae06ab81de4fc63109055298c6810101150e986c1066a81e3a006b8e7b77f411fbe9950c641943a61b0419a7078dc02c1f2e23b00da314065528c6c100eda35043f41f3f0728c01a71dcb428b4542da1b051f81f290031f70031b900317307aa00081d7500207d98017c1a617316d576062ec2b428028230750e40a2ad034bb10d429730a19c706bc46064e4e0948418351690688cf432005fc5ec5b069450740e30a2a818ba0ac07f0a088e8cf2eb0a0b10941fec 0x123822823a26123e0a3e01a7e06999a9e597692c13e92f1062c0197d066846d15ac19b962a3f20719c296b064d8fec28ed06287d943a04fcc1a6a002d08c42e0894306fa41f2507c85df53ec18c2c8029504c10a3901ef43e5069e81a62002d88b82d1f50c0a59c1bf90d682a541a053e01efe002c08b48b08e82d08a82c8a0a5941c210a5a41ce306ae4296d07ad41ae9779068d41dbd06f06f942961078e42b819ff0739c1c6d0a1b470619c407edcf99ac402908541070e003690801069ec193c002b48b48b82c48a88c01ce426d06f88293e3a5776068c8e9d90b686c1069e4447a5e657507aec1cbe99042413ab065f8022d2242310ae068bc1ef937e83c952a0419746aa53e07ec019ecc54da1b0400a722b0a922a22422e0ab5090a1e01ae0770068b01981bbc7b120183e07bd13b960a516552986c137a07ad4197106c06d53b3a9fa65419041ba4065e02a220a2f0ff6553686c107eacfd8eb43072dc59400a72200a1d1db029f1072e81ba40a88028ba164327540a04596dd3686c1074c81fa807ac0fcc1a000a21fc0a43550f68ac10a1c01aa41402a550410da5438041dac066abf5504241007e01fc1ab4764081b7a0a2c818fb3ef141881f6a007dc1f87d8891d8c19ff37df64321905f068c81ea807da10ca986c1541a60b041da6063dea57d92c10a2b4193d87da43a045cc0)) (cond (Nat.blt j 37) 0x5f941aa11c292d5f3b7d954a0428ec06ba82a7036b06097e9508241542a31b055d403ea5541068a41f6b07ffc19e35ad66c57d964da3b041c705fc0a6b1cec027326700db74304400d754105ef41ae306a8c8ec2a6936406be5442600da54105d001af70617c2933442009c89ac9889ec3d4b0c1f322b606af01ab806b987bc1c622a9066e029a6079e0cb0cbc70d96538045a81921065fc1879064c4f94506fa400f3279260270248d8f079e01dac964a41b0402a504c16ae184064b81be606ed80250c54107abc1ab71ea066ccc9fea590e41165061d0026a23b2743fb0718c297f063ed30c9653804bf0c901e24066c029201e76ed008e43b09909c88bc1e6d2aa06abc1a39079bc1fbb077cca8041e60699c02382642680eb26327122e1c1e70079b2dd7692c10ad2f307c9c1ea907ee470768c1baf20d077f4aa01a3707da41e6d077c41cf506ce49f9946902c1077e078c30a98828fc1a6327510a04006ef87209062e4023323f2630e623e26c448a4f0a48c02995041079a81e6606b982a367aa061e0cc42a0b2ee07c881ea407ed003b6914106ea402a50cc107fd01df600d43150452a0068bc1b31079941ced077c49d829771bc064f828f506ee61f698e81653a41b058c6902c1062c4023a22b2643eb069a41c332ed2f5965a43b04296e077d019a00a3c94ca906c10a3bc6d9af00 (cond (Nat.blt j 38) 0x4036550c10b60ed9538041f69068b44842d801392b62e30aa9d606d881a0b181aaa06dd8194198182206af81c6e0a7a88dc2a25068804062072a850a7b830f20d54328042f818ef0b642c00ad04dcb842aa50662350a88f21f552c10729c29eb201c6b0a79c18818dffc1abb067f5ffa542190520f42f50e806cf8036950c106a941b710043215041d50c60109643180439c38dad002950d410ea004bcab04ccaacae4c0ee6de71fe01ab40719029e006cd02a7d0b20be078f81eea06990607990222d2e707ac01b6c66b26f0ad0dac8394400aacaa84c9a75b7f706acc2f41ee9141e630698c1b330b10a9f080a79c9070bc407aac1b6506fe7d950c641f65310904388012f2a72a8201c2a06cd15c976987f406ac01ee600a9533041e3f07ea41b7b078f42a7806fbc1f6107fec3c01b990e946c1631a50b0418ed0049ca904a44ac1b2c0aa06cd81c2e0b6068f01f3e101c3c0a6e02a75074e81d3e57766307a901b3e00a88a8c4a8293d0aa8c2a740b507cf41dbf4954dfbc1aab00a9513041a3a06ca82a01e34081b2e078981e601e607d907a01b6226500a849f09d4ab84a104d10a9e41af33c28f5242cc1ff507cec1ebf962a50b06592946c1964a53b041c7a6260a6dbd50c8641432a51b04c9d90681a96f54b042934067907ec1ab80a900a803f09e44809fca8c9f01c310a6b482c9 0x419780068551654a00a1d019b6874da3b0403244cbd45fcbe0becbf0bf81822141b2a060c030aafc1a7e06af81b200a8e02a340a8c01fa0076a81d38074915a5ad5df01faa0a288588747566457247b069b8032348bd8bd05f8bdcbe8becbf41ea7060bc3add0a01060802abd069f01930dc64109041ea706d86df65968106ae81afc96da43a0430a8bc2a2b076941d33073fd591ac1ddc1fa50a1f44f71769928146f63e56c475069a002f02fe0da4328041ea2067cc29aa071c83fc3ec9c43f81a3a005d8bcc72ee079fc1fb307cd42cc1b2b0e04780ba4108042e90ca010a2941e7f064a41b3d073e42a25067c03e029a7071bc02e01730aacc3081ae04a10b907ec01f320b600afc42ef17236c2b506bf46f41b3537b001ba606e801f4010cc800cccc0082ab4005a4b982ab7071f81d429fa07807606612806dc8ca5b581aba06e9850043217057603f9bad90f1b550a810f912100598ba8b8c5a82ab406306dbc1d584c1ab706e8c1c81cc182f071ec18700a7dc54b312d07dd401652e92e8074342a7d00d8543042ab206106db56441ab506e841c79061b829f51390b85438044a6542090419f64afb8ea65a04bd801642bd06f202aae741b6948d06ac41b7d1350ed5438042a7500dc543041a81ac1fe50075436061f550e810a5cc19b0143ec182506b841cf90a7c438819bc77f0ba))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1076d42a7b06cfc2ac29e90a7e4015081c13a607fa14d01f6e742a61b05529842815a55a60a389d298c6810a9942a61074f41df500d6315041c2200cd06e01a090a68dbc4294a10607f8fb698864107da150e98ac1071cc2a73067cd68401b333b7344fc654a32b05dd42a3b072ec2a71073fd6c81c2b067c4033932036e06310297e6ec732141b3c06cb81d20073f80321c8812ac0a98c2a390a6941a75065bc19a907ac7da65a042d9bcc2962071f01838067b81c606f20679018b000cb4ca4cd8190bf427314fb060274142a3b36b0669d3dc5cc1b3906cac1922073f4aa82a61069cdd91bc8df401af3343250633281ad7c1f3406180015080810a6e52060c42aee06cbc1aad15c4be64a0c5c4406dcc80a98d0076f719368ac1006b01801fb70a1dc1e391327a000cc0c90cc5f1ab076f81f306c182e06cb002a551c1615181be11c183b0a6d44885dd3e81a7d07fe5df8a90b874da1b0401d0c501066c428ab13d0abfd3d81ca52650a6ec48c03206c69d2dc1b3206ca1717fa954109043f41ff577a07ec41be5079cc5a41c73077b44066ec19af0a2a52942afd6344ab072841db50a6e498c484032a64bf4bf8cad5060a01bbcb7d865a052d01ead060d480ab901aa306c9429af07abc193706da491c60688029b7071fc316700a6545043d43069d89f401a207eb41f3312713e (cond (Nat.blt j 41) 0x10a3edfbdfd5eddff41862077d41e2100632020418f60aad01b647f9071f001f637337537c3793632ba0a784021d08012954d40a78838829aa07de8406d89f841e3a0aac818347210fa06ae01abc2ef6a607980376506c88ed61f654e81071fc2a27063cc1f2b12d7ee00dbd9e59d01f28075982a7a007c8de0dbcdccad829bd092401f7706cedce56e41dfb068d01e395e507b941ae10a9e45074e4600d9ccf87c4db4dc862b344f07dd81b3a4785effa653290594e842c17365b60aab02aa00a3c81abe0a1f01a30074e03b65d201972da1b0403710a037233907f3621ec30a2c29f93b50a884c900150c8410a7f81a20142cc3bc3c0283a06ab8b941b01c300a7d969c68dfd16c82068941ebe077d01e327aa0a3b801ea742a10b04aec28ec873da1b0401e733b33433d1c507db02a720a9b81e22101d6a070a828ba962a30b0594a8c2c1074e01dee06cc8036a33a3631e436733136107da41d2f06cbc2aac2be0a7e4400a65420402a595c10a5ddbe12ddefc1aa90a0c428e56730709da9c1ae1067fd4d9ac41d6d7ae5b572906ac4033707433a32e1e136036433e0714d4b057bc4829ac6fa760281b6c0671761031a4528fa65429046b54b96dc2a6b0a99d4c41aaf0a0bc28e3077ec1aa70708d9c41d635346a500cd41c8cb0cec6fccf117ba201b6a0a1b01bd00a6a9be05d02e10c601 0x4332b06eb01fe23381213694e81072e56061e01f230aadc03b43b5063802af706bc81b7a075e82ab633f7670a6f01b6400e988bc8b8eac1f3d073e4ff41ba506ea428395a50a3e57e1cca986c15f80a2802a6007bf020aae02ab4079a01db0071d800bf07bfd7a01a661e52fe002fc8acc071901cf807be01cec0a489ffc1fe2068943695060100ebc2f02f4e84a229079c0ff81de600b8436044432761b050ca586c107bec29f10a7b4b8c1c3f07bcc6941a3c7fa07cc4698d881b3700e84e88e98eac62250a2c8f8c2aba0aad81e30075c95e01ba806de01b7400a9543042aec075b41e372fe6020699429ef2e8070f418360aabc1b3573c00e9088ce8029b05a5ca986c106bc4282d5f506df4008fb002203a10b307e941b690600a8b429ed7890aaac1a3a0e867800fa65504292209d997981c3806bb81e660a8a829ea32f3d2073e132b7075a0183f0aac000b11fe3a437d3a137b36b37a79c742a2b1c2aa90e612306b95abc1ae12f8068e19d829216f10a6cc29eb07e8c1b6b7ea0c183e0798c2aaf0a7a41d7387d954a059f81b2a76d00e88da4decdfc7f02c02bc1fa106da5c69b0a8a450aa9c3904841ae36ad06afc3b610a012f5068d59cc28fe0a7a03a1000a5323041ff70a6bc2ab7068bcac8183907b84d953a042a2406c987769007e0db82acdb0d94d6165c29e50e507df43)) (cond (Nat.blt j 43) 0x1066cc5ac1fa407091bc42aa016d1f506cc0d9c006d3f23ec1203b9965a54b042a3842a061f4bf0d941db806cb82afcfa9650905ecbea594e41a96f95b041f7f0a9f7e54c86413a7074e01a7c164432650b04599ba80142009903e0fa81901bef06fc45e18ac18e7066d82c01db1076bc2af50abac2a6b06885df01a3b069e41b750c0258c541481d300a9b802623e83af62b0a1b41bbd33c3f606c9428717a47a3074b5e941a7f065841a75003d4988984ee4f983d01ea8642afe069d8be41d3a5c2a6c0c036a550107fdc1b7113377b07dc4de01e7b1310a9cc1a7a33207cbc03b70f30f23e53e423f07a997069d150a9a8bdc1d380abf01f2a3fd0ada41f663818b60a7c0a07cc8dbc1a790a7b0af4733906c881b3216406dd01ff8fa6510905de57e8369952013750da532807e94c42410a1982a6c32d973a61b0400ec2393be07c901f2c069ccadc1fae7ca081d24317d58c07c4dc4cac2a6c07ca003a523833f071dc1fe90a4ac1bb3651a30b0400e90ea3b33bc3a32363ac079f4e069acc0a9845062b4fd4bb81d2f0abcc2ae10aaf41e3f07684187e5a906ea41cbf5ee0abf8cc0233d071d41fe70a4a41bb107200eeceb48d4ec96a01da006ea02afd32f079f0fcc1f642028a800da6550589d8ac03698d8106c881e6e071d989c1db66f80039533b823237f3f12ea0abbc029950c1 (cond (Nat.blt j 44) 0x10020a9d80090c0dbc04292a9502a84f50bcfd82ab4066bc610029505810a2ed6e836950a01062e4187b3a107dd10ec1b6a0a2d9fa1fbdfb81b370122a613a20300da51405907ce81bb6072e018793e10061ca9108502a21383cff02af30065415041faa07da1d9c2ab0581ffc6ae07ce00369850100da5200418756e300d542504ebc1c6b07ea40082801f660030abac020fa8fc4182c0070c029c40c100627900da714040109e4036a45010022760a5e400763e22753fb3ed12944a88b07fb82ab2110cc1be207af01ff26b80a5890a428be36f071801f7e0c2aa007d89b881869641a50b0403f03e02733f908f0a0c02aba06f81ad8296c0738028a60a2b8a801fec42e060fcce01fa80a8f82afe0abe81eb807aa818bb0acc1af81cf600fbcfc49c8fe0fd4efce060f82a77066e850a9f42a3d0a007adc2b2f09ee9280186c72f06cd41b390a384db1c8c1cb707af41b717e2061a028a7077f42af962e061ec2aa70749418b1065c41fc6ac2aa500fb8fdcfb4ef8fc09c4fd09f840a9f03430060f42a3c07ad82b2e0a9d819b907e981fa80abe02aa4076f01dfc077921f294e817af73206cdc28bf72106dbdf81cfc2aa573877c43006df4026f3e33bc0a4f028a21690c1de207e902af6001bcf884889b8eecfd040a8ec9ec30a4ec28a10a0945a0029944c1074b81de206a882afe16a 0x100308607da800d1c060689400ce0a7f00141e5cc0018bb5cc00181c01e3f0050c1e3200507606900406fb00101d01900102b6e0042e60a0fc0101c1ea4011c07fe400c1981fa80020acc4006d06a2e106446617464900a951605c00a951104287606fc06c81fa80c6c020adf1fe8fdc1efa0abc81af907ee0ec4006a2be062510fc60726836350a3dc1c2d07dc42e01aff0adbc2a6b0789c5010a81a4af45c1343e141c5900da654058cc28f5070ae596946c107db81db406bf4dcc2a680b5972a51b042b6b0788c042f3cae41910fd0b509828ec2418781c1efe6fb0add8612596842c10608139828f306dec29274e83b2073f41aaa063842aed0838819b7062e81d3d001881ffe062f02aea062dc00b742c305a4184e43c2b6061d41efb36e0a67fd07afc1daf0a3941af00e846a32f427530a04ebc1f72073e82924010a9f3059c029945416f5061c92a00259454132b07aec1aec00ac5c4273fe24590ab90c428e406fe9dd4af8036994010c19270746680a98428bb062b41f3b67932e06ba81fa30acdc1df5077dc1e3372a610a041a3807c9029b60194342ae3fb10616148aec1ad1b1dc828e10cea01c290a2e41f39677437510a041f018f707a900111801f828bb))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2476]
      cases h 9 10 12 <;> decide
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
