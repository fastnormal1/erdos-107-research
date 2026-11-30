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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,false),(2219,false)],[(1930,false)],[(1931,true)],[(1400,false)],[(2476,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100eba8404034036ea10101100eb9840400f500ea9840400f300ca98004012000ca9770400f400eb8740400e00f200ba8730400be0f000ba8710400a500c98710400a30ec00b98730400a10ea00b987104012600edc64040000007f040372d981003b4032a5941003ac032a58c101100da8610403c032a194100d00ba861040340366194101300da765040580325d94101400a97650400a200c87650400a007d00a876504007e06400987650400b500ca9550400b300ca95304007b07500a875504008b001e01c802a1d4c1001d990098755040088001cd600987530400a400b76540400a200a76540400a000976540400b500edc4404007f00ca94504006e00a984204007100b874404006f00b87420406c02a1d1c100000007c1009874304064021d91c1017008764504060021d5141001a401d951810019c01d951010019401d9508100198032a4d4101500a98320406002e1cd0101600b8732040000009f0402a1cd4100000003c1008763704000000bf04021d4dc101200765360404001d94d010000000fc100a98220401002e1c9010000002bc100b87220401801d949810040076524040000002f0401d9488100000033c100ca913040400248400100e0052102040300148400100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 0x1008cc3aa61201009d03b71d201004843b6dd201008c83ee1d201008c03ae1d201009b03b719201008cc2dd95201005989a03b72ce01009983b728e01008842ea60e01009883b71ce01008883ee1ce01008803ae1ce01008f03b718e01008e83b714e01008842dd94e01007e02e1d0e01007f41d950e01007bc2ea60a01002fc3b6dca01007c03ee1ca01007b83ae1ca01008a83b718a01007c431d94a01007bc2dd94a01007982e1d0a01007ac1d950a01003cc2e9cca01007802e1cca01007941d94ca01006f03ae1c601007e03b718601006fc2dd94601006d82e1d0601006ec1d950601006c82e1cc601006dc1d94c601006b82e1c8601006b03ae1c201006a82e1d0201006bc1d950201006982e1cc201006ac1d94c201006882e1c82010069c1d948201005f82e1c42010068c1d944201006d42e084201006cc2dc84201006c421c84201006bc25884201006b41d884201006ac1d484201006a4194842010069c2d08420100694210842010068c1d0842010068419084201005fc2cc84201005f428c84201005ec20c84201005e41cc84201005dc18c84201005d414c84201005cc10c8420100500fecb404007017200edcb404006e17000edcb204016e00edca404016c00edc9604016a00edc9404016800edc9204013200dca9304016400edc8404016200edc820404403eea10100f) (cond (Nat.blt j 3) 0x1003c7fb65064100dd772a50641003b7fb59064100aef26190641004932d95064100ade6195064100397fb64c64100da7b2a4c64100d9f72a4c641002fffb58c64100cb4c9ea1d4c64100cacbba61d4c641003d32d94c641002dffb50c641002d7fb64864100ce7b2a4864100cdf72a4864100be72a1c8641002b7fb58864100cc72a588641009df2a1886410029ffb54864100bd4ae261d48641002fb2d948641009c661948641001fffb50864100ac261d08641001effb4c864100bff2a4c864100aaa61cc864100996618c864100b8e1d4c8641001c7fb6a424100bd772a5824100ae8adf2a1d824100bc772a54241001a7fb65024100bb772a5024100abf2a1d024100acc9da61d5024100187fb64c24100b9772a4c24101dfed53090406ffb50c24100aff72a48241017fed620904057fb54824100a8c99a61d48241011fed42090403ffb64424100acf72a4424100b932ea44241009fed61090401ffb544241005fed41090400ffb4c4241006e4aec3fb72e0100ae43b72a20100adc3b726201009c83faa6201009c03b6a6201006bcac43b72de01006883fae9e0100ab43b725e01006903fae5e0100aa43b721e01009a43fae1e0100216a009984cc3b6e1e0100990680372e1e01005f8a803b72da01005f09f83b72d601005e89f03b72d201009e83b725201009e03b721201 (cond (Nat.blt j 4) 0x1011cd0db7261d64100887fb6996410129772a59641012db2ea59641007effb6a5241011fff72a5241007dffb699241011ef72a59241011810f72a1d9241011df72a55241010fd0e76a1d5241010f50df2a1d5241007affb5952410128b2e995241011b72a595241007fb2e19524100ec72a19524100ec726195241006fffb6a4e410118ff72a4e410118772a58e41010ff72a54e410109f721d4e4101094fff6a1d4e410108cff72a1d4e41006c7fb594e41010d72a594e410079b2e194e4100de72a194e41010bf72a50e4100fc72a1d0e4100697fb590e41006f32e190e4100dbf2a190e41005fffb550e4100dcf2a150e4100ddb26150e4100fa4eb261d50e41006cb2d950e41005d7fb6a4a41005cffb698a4100fdf72a58a4100ef0ee72a1d8a4100fcf72a54a4100d93b29d4a4100ee4ecf6a1d4a4100edcec72a1d4a4100cd726194a4100fa772a50a4100eaf2a1d0a41004fffb590a41004f7fb550a4100f8772a4ca4100e8f2a1cca4100dab261cca41004d7fb58ca4100e80d9a61d8ca41004c7fb54ca4100dfcd8a61d4ca4100d8261d0ca41004affb6a464100ebffb2a464100eb7f72a464100eaf72a5864100dc0db76a1d864100e9f72a5464100dbcda76a1d464100db4d9f2a1d4641003effb59464100dff2a594641004c32e19464100b8f6a19464100b872a194641 0x61ce54ac1016955a21d650ac10159a1ce50ac1016855921d64cac10158a1e594a81015821e58ca81014fa1e54ca81014f21e50ca81016a90dd94a81016af2a7586c1016a72a7546c10169f2a7506c1016972a74c6c100cceea74c6c1015a15961daa46c1015a558e1d6a46c101396196a46c1014fe1d2a46c101386192a46c10139e152a46c1014e61cea46c10138e14ea46c1014d61caa46c1012de18aa46c1012f614aa46c1014be1ca8c6c1014b61ea4c681014ae1e98c681014a61e94c681013c21d2586c1013ba1ce586c1012d214e586c1013aa1ca586c1012c214a586c10128e192546c10128618a546c1013fd38a1d6506c1011f6196506c1012fa1ca506c1011e618a506c1013d12ea1da4c6c1013d52e21d64c6c1011ce18a4c6c1012d21e594681012ca1e58c681012c21e50c681013f90dd94681013f109d94681013e8c9d94681012fe1e950281012f61ea44281013852921d6442c1011aa14a442c1014912821e48428101489d24842810148152484281013f9ce484281013f18e484281013e94e4842810139109d94281013d90dc84281013d10d484281008effb6a5a41012fff72a5a41008dffb6a5641012effb2a5641012e7f72a5641010abf729d641010b52d7b2a5d641010ad2cf72a5d641011eff721d641011e51cff2a1d641011dd1c7b2a1d641011d51bf72a1d641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x40663854a93b0406b5874a53b040637864a53b0406b187a963a0406af87a953a0406ad87a653a0406ab87a943a0406a987a643a0406a787a543a0406ab66e875963b04066c874963b040632854963b0406a2668876953b040666874953b040621864953b04067f662875943b0405fd865943b04063e879653a04063c879643a04063a879543a04066fa87d52b04042db73c92b040634987c52b040669a87c42b040667a87c32b04046eb3ca82a040438b4ca72a04046ab3ca72a040434b4c972a040432b4c872a04042ab8ca62a04042eb4ca62a040460b3ca62a04042ab4c962a040428b4c862a04043ab3c862a040424b4ca52a040436b3ca52a0403fab8c952a0403feb4c852a040430b3c852a04042eb3c752a0403e3b7c652a0403f6b4c652a040428b3c652a040426b3c942a0403bbb7c642a040422b3c642a0403e6b8c542a0403b5b7c542a0403e8b4c832a0403e6b4c532a0405f55ef875a92b040571865a92b0405eb874a92b0405e9873a92b04056b863a92b0405eb5e5875a62b0405e3874a62b0405e1873a62b0405bf873a52b0405bd873a42b0405bb87a952a0405b987a652a0405b787a942a0405b587a642a0405b387a542a0405b187a932a0405af87a632a04053c75a632a0405ab87a532a0405af572875962b040570874962b04056e873962b04056c874952b04056a (cond (Nat.blt j 7) 0x1ca9dc4b0400609f2a7592c101fa6a1f592c1001823ca9d54b0407e5a87d54b0405b0b8da54a0407e1a87c94b040060bae9b252c100182cba5c94b0405acb65c94b0407bf875c64b0400609aea7152c101ed6a1f152c101df261f152c1015c6df299281015bedf295281015b6df215281015aedf19528101eb1ea61daa52c101eb5e9e1d6a52c101ca6196a52c101ea5e8e1d6992c101e861ea5928101dfe1ea5528101df61e99528101e85d921d6592c101df1d8a1da552c101d821e59528101ec72a7b4ec101ebf2a764ec1014f6e9764ec101eaf2a758ec101ea72a754ec101e9f2a750ec101da6a1f50ec1014d2e3694e81014cae3594e810148edd328ec1014cad9324ec1014cad5324ec101cf6a1f18ec101eaae9718ec1014b2d5318ec101e9aea714ec101cd6a1f14ec101bf261f14ec101e82e9b14ec1013bedd314ec1013fad9314ec101deaea710ec101ca6a1f10ec101ddae9b10ec101dd2e9710ec1013d2d9710ec1013dad32a0e81013d2d329ce81013cad321ce81013aae3298e81012e6df298e81013b2d3298e81013aad3258e81012cedf218e810139ad3218e81012bedf294e810138ad3294e81012aedf194e81012e2e3290e810129edf290e8101296df250e81012cae3150e8101b91b861daa4ec101b95afe1d6a4ec101986196a4ec101aee1d2a4ec1018f6192a4ec1 0x6a5fb5ac10018f0c87ed6b040063b818eba87ed6b040063b018b2987ed6b040063a818e7a87ec6b040064d6ebb71a81001933b9edc6a040064c6a7b71a8100192fb8edc6a040064b41861a8edc6a040064ac186198edc6a040064a6dfb71a81001927062ea1fb71a810018b887eda6a040062da1fb65a810018edca9dc6b04067bba9dc6b040060ef29f71ac100183ea97dc6b040062b018a9a87dc6b040062a81870987dc6b040062a321f69ac1001831ca7d96b0400629321f65ac10018a2061fea1f65ac10018a0061f6a1f25ac10018b7ca9fd5b04062fedaf95b04062ded8f95b04062bed6f95b040629edfca5a040062b72a7b56c101ffb29fb56c101ff329f996c10018bba9edc5a040062e6e3b716810018b7b7edc5a040062d4186b87edc5a040062ce1bb7168100186787eda5a040061961fb59681001879ca9dc5b040627ba9dc5b040060fc1839a87dc5b040623ba6dc5b040060ef21f656c1001839060cea1f656c100186dca9d65b0407beca7d65b040060cf21f596c1001831060aea1f596c100182f7f2987d65b040060b61f69968100182b06096a1f256c1017cae1b256c100182706086a1f196c1016fedf299681016f6df2196810018217fb87a965a040060d72a7f52c1016b7b6be52c1016afb5be52c1016a7b57e52c100182dca9ed4b040060fea7b71281001829)) (cond (Nat.blt j 9) 0x5eedbc87b001d08001dc5432905c91eee197b52c1965ed4b05fb8fe96a0400fe5ea060f7259486417e4061d819aa0feb728043800371914117749ee94ec021cc94126e262061accdc53219041d90ca017e9c965309055fc014c400155c996c64ed3b0401702c3d14ea58f14ac1964c52b065cf14ac1974c52b041863060e5efdee49906e3710c8641dc54219041d50ca017b8dc6543904006191ca4c06b7a6721356dc182a1670a700dc65505a7f919892a5bb56c17fc6e76f500dc52304037144c12f9982c51b0419717fb0018f21c5856c4182454037194c1060f5c88506477f564009865104f9c2e194a01065b5e86e3fb1a817f66c95f906f28b7b02e930d39bc400feca88056adff82fc4dc4ed4fc3fb28e01060ddbf13b8f343fb2620100dc65104c00ec9650490a9652804ef819657ef49dd54c65d31b057c419c2ea5ce01739652a05e98aff7194c641c65ed3b041d4c42016e4004bd5fdfc82cc03725941dc6521905f804a403725541dc965190772594e41dc965490725bb56c177d7776aac53d52b0715354ac11f21727797614663b60608404bfba9ed6b057814aa0a5946812afa3c982a05dd5fcd18806b7edafd9b040064efb2bf66c100196dbaedc9a0406b1edafd6b040064d72a7f5ac101ab7b6be5ac101aafb63e5ac100192fca9ed6b040061ff29fb5ac10018a2 (cond (Nat.blt j 10) 0x43fadce01165dc64219060e990a812729bb56c11a687ed54a06dff29a81276543d92b043edd4a01d95432905bcedfb656810018e6063a9dc7b550ca41a63d52b0729b552c10fca6380400639deb02c18e98c96d07a85b818ad062ac2bc18f37e17ae7a40ee58290196a1f0495402dd40724c03258cc140187c2c29019718b506c1072341e4182b0610a56ac76a0ab0ac06ec6ed54a046060902063881a01a81822235005a96a97ab25cc8641d5432190418370712b0074070778060e42d72594c6410325950641066075410805dc80060a989c18a06ed7a91271251210feb74805b74b862a0428019a16c18a85b317b229074060b000a23743766e40a17b3062e5df83801d82ea5920100c9641044f82ea58a0100c9623058a0187b1be060064e02ea5d2010ba96380418bf00fec9405de57f418766e31b557f77f070400371894179af80370c84100dc421043a8f4092aa63027e0629dec96321905bb419c182643d865ed3b04282a57b4ec10670720ba95480419c1cae1bb4ec100c954105fedeb5d218ca81062061d8012e5fa061b52060adeec01cc844106290a7e45ff1f5061d0c6e17e634e06c3c0060fc4b17e0186b41fcd7c018696b61a86f20629419b9060e5fad10076200043bc188037188c1c62d31b05c942f403fa61010fe862804a7f600763200538b18f50ac1061f325d0ca41 0x402ea550196542090550a586c1542910b04182e2a800a96150400065427048ed652190594b646c10754208046a8a88bf17642910b047a41823019809a9ce550a81d6542190402579d3dc1924013e13b92a1ba9af1fd1df0bc09f0bd990a482c1654921b042d41aba001a6c0658070096541058e20ea54a8111ddc025084c10095213053c41932001a67839642a058bc9cc1dc193a47f4a74a5064c03fa18e01061f41cc6e0683a652a07729952410a0b8fca6a0698f50ac112b7a00ec0365948641da652190594a506c11b20fca65805ca729b652c1005c48cd8b40064ec2064bdc151a007f5061e924ef41aac7cc5bc1922fe652190403fb59410019376846f26a622c4bad6543290419262e5642951b057c8ae8006a8c19346e341fdc91e7064b972bb3c1a550e58ac100d9625049cad965a051b91b25950c6417019202b91a1da642190729b656c10fca64804006498192c1e31e10fca74804318036a48c17519db5805b600a97420418b6061a15e5d0ea4ac1730001926069d5ad4ab41d0c42016950e486c172d72b543a92b072bb656810fca548040663067d818fc6a9063e018fa064816d43f2a0e0100edca0077190ca410076430041d90c2010b764380401950cc1060e55e0031951012a72a172f0f15b5068c418b083a962a0418bd009621305bfd0cd0c419f80fe87380418e5)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x4893abf72681001a255ba0659419fd064f41b2706d8019eb065d418e2127ebfca8a05b842fc4b84c4ea44bedfaa5a8123faa486410f50be53d065d819f260ea5ef7aa7f56c10edfd54219044bc4e805b4064fc1937068dc193506c84196f00feba50418bf12b13ab7ed96a06dfb29a811003f2a0812803faa18112600da86d4196dfec654905bc48dc7803faa0e01b8fea6a042c6a0f10ac1a65ec4b07fb10864100036595415a6064c41961068c418ae0f3062c1ab82b03ecddb729946410acdc962190658b546c1d9642190419a906584192fb7ec96a0418a10fbd954219043f29b255281fd5432907b27f56c1015c93f9da0186a7f242e00932030594e486c11bb06cd802419ac2f2bb65a81652931b041adeedee4186f429ca6d93b058b194a442c107532080401d48001632910b0419735340001d4c9015664227fe001eb658c8641965d32b0419a05317f9ca6ed3b0401ac3fd7b1529310a05ca4c42814ff065a8026a1e82aaca7d53b05af41831065980061b19982cc03f2a10163d0b3066c019ae066b019aa066a01dc1d818f20750fca7380402a5cc81061781ae7065d8197475edd3ad3a419600ba0fc873804197d27287eda4a042e8be580a954380512720747bafe642190694f58ac1a43d62b043f294e010fca43807297992c1dca4219042e950e0173a542a05ce908281 (cond (Nat.blt j 13) 0x49f25d30c6c10fea848042bc2e108201fec31090612994a81a65ec3b0400669c1b6823f36c2ec06e1e7001821069e11ecc9cdfddb41a6e067c0fbcf8c30819f24c8ed82394f93b5008e5e338424001937065b819ee3ed7b1069b01bb70698818af32537d733765241aba40a1ff2cc2019f0066f88e1c7418df33d33f06022e4210fe87280498cd9b2590c64106c5eb483aea5a01175065a3aff72a81065063b64dc3b0490eb6428040064c0196706ec01a3b062a003fb68c106ac803b6a1810ed862804036e19c12fa76076a19d988e48b88248b0a06580eb65dc4b07aff69a810eb6528040066fcec9c901a75064c0bd9cf019bd31d9b25950e417610e86528048cc8a003aa5901b8ea96a043a994a0106681195fac1a62c9432190488bf10c86410ea943806997712c1da9fc4b04d0019b43b3777068c9be41a6a06494bacd8cd9dcac1abd066d819a43eb1fe542c31b0725508641fc54219047fea5b716c132d32b0ea954804aa8f8b6a7f16c1382e990a0125ef81a35c543219047b1dd72990c6410e86428044d3a3f69a81a64dc3b07a3f71a81fdc310904006cd4196b160ebfda8a040068c57981971068954e01a29067a7faa596413b5c9642190482272ae276063b8a0ed9838047d82e190a01983c52b05c9dff7f7148241066bc1d9042012e5c95410904ec001e81e4065f3f7195241 0x10b8654804ffb1950ca41da9fc6b042dd50e010be06eaccf4006afc19ae06ba418740689c1afb3783f07b82c70619828c2fc03772e67a506bd819b10618c1ab63ef3f306da48c65321907254c8641068a3f14c8641081a23067cd5915f15881866382c01b80068a0dccb884066a419b37a106bc819ad3653ef06c981b2233132d2f3182e594e012bb0ba953804183f2290ad069801ac1a818630019a63ec06298ad48d653219049dd2e41be6068f819fe72b06bf818af2ef0b865380419f732cc98321907719442410b8320804c9d4428101ddc1ae80668c182d06a98183506aa0da4f95ebdfa41b3b542dd4ca01121068dc1b7a4bc309b3299486412b700c652304fa0ce0cabf7148641333321063b43faa5e010eba97804d0630ea65480419a806690884031950c1b8ea65a04be9d2e58a81301aa6349c89cc2e150a017f4001a2e7e53b97bd27c2019b4065d440689819bc06c2fb7e12a8849652a0509d4c68106a800060986068a52b9ee83cced9e801b2c060b10881aa11c9b48068949bb29950e4126efdc5439041a3abf71a810018220075320041a244a93b127a06899edcb9ded43b8cd4eb5decb8c40609cff41a7c4003715141067ff710c82412672687cbbc9e8073e1e57ba271065c8eb9ec81b70068ac19fb066c419af06b84bc0acbf7194e41dc65309049ec7d828909d4c281)) (cond (Nat.blt j 15) 0x44d84c84b4043830be4206cccbcc18a806beccb1ba01a734a42bb069d4182406cb418b6069ac1b6b06cad0f863350699404372cbe0bc818a706be8caceec1821063c41b06070c81aaa069a8c9d5068177606da77195064132b063c41b82a59520106f33106e069860e594a81010c862ed0677e62f3062881af53267e4068f4ed818364fe4f62be06a9cca4c85ae90e02e594a01322071801a76dc63109041ae906d9c1b6332c069be0a58c68132db96ed3b04be819e201efc1b30067ac187d06bc0ec50a5fdc1ba332006891206c981f41aa0525341a72068c1ae418a306be032b50ab675fda9539052b83a01a7b0782e40e10e25a20e500b068b818a106bd81a705e35e5067d4187b401ec1a7e060bc5a01b247bd06cb819e93a1068c01aee42b7f506e85acd0c52d4c37d58d06d6793670affdc421907f70c864136a5b70ec15b66b2c64320907298c86412be54ba63a0695370ec10eb542807aff69681001871181c41a744f906095e06edc1a76060b4e94bd1d06be819bb06899ecc1b24066fc1ae44217eb3633b92e428aa7f19486414262c1f4187606baf19508641066060ecadf190c86412b45aca96dc4b0403a02ef066d819e03603667ae06bfc19ba3723743fc7e6281af706bc4187c068bc88c1b3306cbccf803faa1013392ff26527c068d81871467201827c96532907f194ca41 (cond (Nat.blt j 16) 0x106bc14ddbac1ba06ed06d89b6b706eb9d06c821f699281642a91b05aec500eda9504186e3b2067e01a3a52a071072c64d91b0419068c1b3006c801aee541a90b047001c4036a59c106b851c8eda6a04ad4e06942d001b81ce206db41af7060b8182c43c06ea41a3c2b4a62d51b04e001b81abd073801b6b06dbc6efa5508641f9542190581b3068c9de1dd9a899e0037214414310ed8738061f69528142d0c2f2e3b69a81548068b0006ad81cb906d901aeec86e95b0721b656c10ec873805c87ca54a04a9c9e6dfb69a810689a98b646c1001801cb206cf418342e42a2066881b7772c06addac81b6706dc5ad01b290074302041aac06ab81b6a67d73ba92a041b716b406dcc0194c94106cb01ce100532000402ea59010ba652804688025944c1fdc651907197646c1c65d41b0419284f40a628406b841aaf1a3543910b045f019fb067e5cc6e3b65a810a7013c65d94b044066981a20943d42b054e5042812c193403197b52c147a21398cb828403c1ab400eca84045a2e3b29a810ec8638049b8ca7aff72281dc865190404733650ba943807f650c2410047ea00306da800c19f8003067d40081b770018ab0628dfb5fadfa50ecefc1afe06bf0f32f2f62fc00dc961041aa5101b3506cbc1b2d6ea062e01a75070dc1a6d062c12981b6d06c94af41a77060984bc03b659410bd261081829 0x13614ea0ba002fd5dc1b68006542505952a4ec15770b7542804ec93f802194881d94321907e50c8641008532006997652c10a8d65f94b041f18a803f71941101cf2068ce0caa46c10eb732804197d074002c81b630620bb065f1952a46c1002c82d0f401d2406ebc18a63362f4067d01b3906fa41be506f8c1bbd77e7287260756f006ca41b2172406ee4a0a70a906f187b82a0bd8ec4306cf478f721952410a900256e1fd0654b8442a000b10af1e3061bd1c429c79f21f552c1002b42bc1cff06ea818a13312ef067bc1be477906c91bfc1bb406ef9c841b7606f06ee1bac1cc1d0cbcadca801b381fa56b068d590e542c11cbf419621e400ed9550729bf56c11e31bd002a41bb406f80187d06f07032b06ea856af2b327c2f006c8819f5063f4036548c12f9643952b042e990e01002941981b78074ac1bbc7712b806bf01bb06e3073dc1ba2061e4ca4b9c19e706ed81a1be43b594a0100dc65705456128b069a5eb5abc0372184100ed865058106cb71be56c106be7e550c641001f9f06dc41cf006dec18723222e0067801baf0613c5181a640ee06ed5da81af553c6f006e95bc81b6706006bac1ba96bc06ecc1881b6d0748818c4a62d41b041ac1b2806bd950aa46c13c007b07906e981ced06de1c06db8186f2ff2bd066f41bac78c0ba951804025440c1068fde8da941bb0765))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x59071ac0133064ec1bac1c19a74fb0fa101da5070c01c34065175bb6968107d0f2a52d91b041c68071881c3c7af7fd59cdc1bfa0f33e03a206ae42b0298012e130067e0182000eda6404036994c100ed655041a2506be41c20001cec12c06e9d506791aa01b7506eccc06ebc1b7d4b000ca62204c00a86270402a18dc100a832104777c070e41d124c1cf728c8641068ac19f906bb419f33b67c1801aa567100dc86504206dfd30616a862006d94e943f805bd65ba94a0508c7b928baff71a8106ca4012112200dca65041b7200ca632041ba500dc765041b6a06e9928c037259c1074f01d3706db40321cc8130d851ed2e4ff03d419e9063dc18bd396d4eb01c3406dd9fa4ccbe550ca410eb7438056a772be56c1003d83e41d81b7400983210419b0063b02f82fd0841b6106dfc1d819e0ca506c1832951b0419fa067a03c4598e942ea54201541b6e954321904a074d41d3206e8c0214c881008632204186e3c8e93f0206ae073819be198f800f10ef061b48e5fad8caa46c16d8d83b6a0e012c1a71166651a90b0400ed0eb06df01d2606acc19b5732910b041e88298c800e90eb66706dc81bba074981a67581ab1066dc19b3061bc02544041832910b05006ef01d8c82010b73208041d0c82010b4320804eb7654c864122c069898a17c99998c3698c864106c881cc2883b21d201 (cond (Nat.blt j 19) 0x44f033a02a823f13606ff81ba306294c071d14fdefcbc64d53b04017912a072881c7e060d437a506ee8fe84ac5cc2e94dc017a17c068801a6c075805841c2114df41ca1071f4183474ba92a041bb8092068ec75650f047b2ad2e93f82e5005e81dea071d41bff77c12a06d91590ad03b2992013f610aac5539005d819b07382732a1238dca64390699354ec1068dbf54c824153f535169ebfca6a041b78001b6316f171072804e01de3071b81ab706265b681b3500fed9504b065e14e01901a68066c81d7f06fa419e4063b01c3b070857981bff06c99d16b6606fe0ba9328041a61064affa4c8641432951b058ca546c17803b699814340ba6328044aa993a4ec1ca6d53b05db032990a01071a8da801661645c1860071d518d5c997a07a23f5601c3d06f8c1c69065e8193e06ba0186e6e41611c2a01cedf5952810b7432805b981bed062f87a81dd94ea46c10053103058e9ad02dcc42011b7061946e01bf0017d9106ee50d06a17e02ba590c86410a5b7d865a0459403e591415a54a506fb21f590e810ed872804013a138076b01c37064b8ef8df01a7c1201213bc3c1881aa000d9623053dc03b659012418620ba9108040218c80106be8243356225dd0f948071842841d7106f94192e0665ec06313d06ebc2900133070d83f06061841f0193d4fd06eb83063c4694f93e54c8641 0x13a318183a0709ccd418cccd7c81afa009310304bb5d95d8d3d119b6994c641321071dc1b24532910b043f88ee98f64ac1726001cea0b7420804fad9b801e10a8073c01e33072f819b546542306c8c69c6a018bb063ac2ac1848c51c1628cb9c5eb3283eb06bcc024c41c10eda84805d8db842a91b04476007b66ada643190699364ec13e53ef06db9a2e727e646a41be2001db9071909c01935427510a0769944241006d46e119c8a01fc1ce7078a81cb5066b10f0fe81afa17e17f0ba9728041c3e072f81cba060a5f7e17f306fd81bf4150d82071a03d0bf8f84bc9eec1b7b177006d9fc81e28072cc1c3d0729454e17ba2f2338176a62d31b041b7906e94bc13859f7f65886417344f24b34b4006cc1cec181c64dca65390498bf6994e411a92b7dc86539056e92bff6550a411a54ed001ec3af69be56c15b72b3001dfe072a418b6070cc5ac2072cc1caf7fe51ed9fa01beb42b13c0eb5641a423c12d070f41e401a91ab0eda6480590ea46c1075843b69d201137132742a91b0550a4c6c1070bc1ab872872a64ba93a04ee0ac099c4f81c2606eac18adebfd96a041c7bfd9310905f9719364ec1006806841ac1df3071f818ab065d459d09508d0a01a110fe0ff072c0f8c1ae32ea070a01b29069cc1a27066ec1961009510005573e009653305d842e16070c3714c82416ae1403729841)) (cond (Nat.blt j 21) 0x1341935075981af7008b03cc1d3b084e52952eda881afe2270e0008ac1aa5078e019ff1f11f24b2073e93d07069d42ea50a01145ac5b1b893ff69950e410095420041e3b06ce949c18623ab1e1073ff728c4241072a019350089489819fa4ad4ef0096431041a6f0ba9408047a92a12983ac2d06846881d33079d81d2146606d98db41cab072bc1901bea06bc018f4009410104cc460779c1af506aa41a3d1eb065942e019637e10a5073d82e84f01cb4dca5109041bee4ea5ee7320a90a61e10790a800eca640590a946c10ec642804ca8b842906e02b41c255e10ae007f939c1ca9781be40e5079c01cfb067c92891801b604a5072949b92b4ee41d908201286f0607806cbc31c187337827313800b863405df86d41c3b0018376ad0eb42080403add101001cff073ec2803007dc1b2945dd5dcd4904c14893072a001f61f806b8802dd08814740619c1d2e070d01abf1ed1ea5ad134007d019e81ba1bb06ee85ec5f01ce733c4a33af2640bb0748c1e66073c51e10d81b36476071eff699464144186507b070c8c073d802d0c901060b9ce04c034710602f800c8652041aef007c019e41b61b706ed85dc5e01ce33380ba9528048fc18e3071d81cbe32b11db5dac6144a0024c4041329293ef6594c641071f801ec06bf9ad0dbc1bbc01d9c2ea4c20112306df06c65d93b041c7a007a01b2a (cond (Nat.blt j 22) 0x1167076bc1ef2075f41a745244e22662670ea527522076844c07f5e36422b06da01ab4069e01a3c070881bbe0b773627b0772f052f0b243800d9425041c31dc9521904c1601ab432a91b0478c3b590e011f7073d50c5b8b697e52c100d6541047a1cc89a597690e816e32a04f657800d86500418b2074a403b6154107499906a42c186ba94a041d6c10e728641a044e80271069adca41b3b065b41bf5068bc1aa71f01f1077f01da25671b5341d24160532a91b058d802950d4100dca5105d99ba9bf9f80b982e10ca0112c07e84da53a05fc01d71073dc2067a15b4196a00036e18416a61ec0ed8428043b61d201428651a061f694e8117b073dcafc02677e3074d802994d4112407e3e806289be18c6a42c1075a048909d8c6817e6073b40263068dc8a539d3953a84a83cc7807841d7222a075918072f0035950c1009654304037151c1069881c870054322054cc1cf06f506bbc1aa9009432005a529431a0419270608c3bc2190ca01072f54edcbae1bb52c106ddc023723a06c2aa42d0a4074a4010c854152b301e3306cf41aa3529410a054ca506c1dca4109041ce700532020594e906c176e7fa3b62fe533107b48aa99750ec167fed4320904023106cd41cb2070dc19790e0074a19d4186bfd431090719750ec1008b90848a5b985cd4b45d87f479c18680ec6528041cae070cc1d24 0x4fccea99987981cee00b90b98b9c1d6a00dca67042ea5c201071e41bf706df5ebc1afb0095301040254c0c10097301040258c441068c40254c84100d9534047ac1da8076310805916400dc957041abfdc531090590a4c6c10629ddfc4076431805faa19314ec137b3e41b7637072fc02b807bac2cb550c424100a431305cb002a50d8100ad15074dc5ec1de307c981db106aa14e13d81bf627a27b0768c1d6513606bb958c398306e80206f981a244373c61af001833256c8df58c46c41cb900abcac83915841d6300a6533041d340fb07c8c1dae0768019bb16f310cc6b03060c47196c0deff7294e4162e1ae072d802af074d98cc1db006f841ae50c1db612a074e86ac1af96ff073061d7710c42415ad7e862c378072d06b00063fc4d41cec52c2a500ab01d2f07bf81da9066d871a7072c01d3363007c80ce07e01d3d060b196ea4e815aa375629073a81cb1063f49a46a41db223006a941d367612a61ed57f3c7c41821dcaf94b0402a72a82a9639074b86ac1cf400ca732041e2f225074bd8b01d2b07be81da523306dc01abc06a801a64066c85c9ccaa46c10be73d2a22f743f00c8622041c6a1f2070e0684037244c1072a44074d82e94ca010609329764ec15a26210738818f5261076a88a01d2e1e55771c7a4b6e900a801b6a532c91b045b90073d1995fbd2009f4a801c7227e27f))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41db26af58a076f06b41b65093074c56a9aa41f2b62a065f5fa48078c8032932a074cc1f7c0789c1db16ae241dbb22a075ad7639076fca2c1c6c401e6164c963a044941b736af076b01a330a4224079c8fbcfc07065edf9c1e302b318fd98a10b1a9c1b793e6074bcdfeba93907aebf66c1b64d93b0419b2fd932190403247bc062901daf070d85fc007c8c1d625a22fb00c84c888881d633d8c41db700c96120402588441071886078ddac19329ce81076884068a41e42b81e89ac186d062a47e8037295415e6060b822a807894197007bf81d3d57d2f6010a0efd9ec7ec1d2300becbf07f01d3d2590ea4ac162a00c9642041ce0feba919041cff57853d67707be41f32065ac1e200818a7062ec1beb4244fc00be00254c8c113306ebc8c8187900bd81f68077cc1d7d077941df706ba8af15e82ea586015772bc537070dc6f01e240761f5074d99e40329908106c061071d0014c85c10053207041f3630806bd0d882f06fc1bf67a6156ec187600c8642047b02281941df8075e89ec1873072dc8b04b402f006ef07dc1fd93294e8100bb81af033e0b806fc8ba52987ec8d01d674a31ea00fdca5041bb907307c0eda5380402e82eb181abf56f52d070b55c95b57d1ebc2ad5e81d64071cc1bbd06dc41aab068b5cca546c117f170075e488d3b435b3563432950b05cfc187b00186c164 0x16a06746b21d2c10ac78c0372375373077a81a3f07aa81f7307e07f941e70077e9326007891a99400fc96004672e06ebbf6594e4167e3f706b079d81e745f0065e419ad962d31b041d6067c00fec6205ab43b2a12014aa4251bd00db0db4dada801f27381fbf079a81a77077901a3907a901f6d077d01e3c2ac00c8744045079bc19a8065d8196a065b069003b219414ed067bffb194e41676074e86e41ea3932d31b04196d5e8067d46d41b7d32800d981a6206b88fb8b06e9818e61af06df002a4c5c10c84208046a210a8c6c100d8cd901dbb068c01e7b077a41b7afdc9659041c2f063841a3d1c1d7800c8740041b2a075ed100f9655043063bc8b81df23f1f96531904197c3e60798c0079d81dee061fc1abb27bf96510904ed4007af0cf41f3d00ba746041db3068a02e90ca01fdca439041afc070981f380ec079c4032a100184ca73a0613258e8184a953a042c01de5068e823e62b70779c88c033506dac18b1076e8197174c652a0613194a81078d81d6c3e80f0dc7f96b0509cc4281f96310904032e32f07e841e2c63e22f077901d701c32994a0139b12a3c1b78071c1f91407995888406d901aee062c89c192a54e81741db8228074c42065fc1d6c6ab62c062b41dbe787e8032c06bb01bf8078cc1db52b17ea2ea2e123300ca8cac1f7d078a18e81de02cc071b41d6c0c49c1b75) (cond (Nat.blt j 26) 0x1074cd18c18f72f3327610a047c81ca60a11f800ed41fb3078b01aa116707bb028270a0a41aaf1c1e6446167012f06cc4de4b981ab148577376f771063cc1dcbc5bf50b05b040eda638047d87f212994e8100ec01d346f82e57e800ec01ee806cb5b8d4c365944241063e109cbb003b10a0841eac06ae41eb006aec1e26069ec1ee6077b81fea06acc193d2fa75b2ee0fc8748054d8f079b41e3f064f80254c4c113c27a2eaca6f95b053cc507abc6ec19e0067a019f6066d819b0063cb23b65681c8da53a0721be56c12ba76d6a81b3362075b4da40077fc1a7407afc9d44dc1d2407fe801d9080133106c8401d084c106a881aae0c865280436194a01079c723b65a816eb0073202044e46f84ec1d66766a65d91b047e003a0541ff2079f41aaa07df8d900194c9c1201ea2181fe33f842513c23d9653109046c836994a017bb06d73b6e3dca63190571be84a632a04037a37806bd01a7406ee018f8074b81bae519464c2c11bb547810b803783762b707be41def069901eaf07de01fea079d41dff0799c19b4066881976065e06c1a8fb23e5ac1353e419fb07ac1a8c7997d81cef0759c197b00d9323047881a2233506ea80374377375077b01a6107ab01db207dd42801fe7079c81dfc07ccddf5cc41bb12b200fd963041e2506e6a71e51a85f36736a13fa079e41e77065f019b0141d64 (cond (Nat.blt j 27) 0x10075432041fff2401d8c0810640c1d6e072a81a6e06ed89881d624e12a58e8106eb40079d41ffc07bf50dd482815f45f541eec1ac8fc03fa3f93fc06ba81ce4073a01de200a971404282607b8001d500816a006e881d3c069a01a6e069a8ef41ef907b8c01d4c08114183b3bf654910b05c0ba6538041e3a0c86548057b8e9003f53f2078d01f64079b01ce3071dc025d844106aa01ef311cb5bf59e9cca586c1743962b041f2900fb81e6807fbd6c01dbb0608dce584281437610a048c42e10c20184a973a0403ea3ee3ec07fa81e6306ae05f81e73072d01e2b07cec1e7507fb01e2d0f73b40f4072f99ac2072d81fd4a1a53400fac1f240a0f41ee806efc90ec074b41e72068f41feb07fa41e6266a06adcea81f2217d1c2065ed9079e88b5a981cbf7a96c03ea076c0737207af54c8aec032991817390fec848042c213194e8184ca63a042c47c0c9003e33e73e500a9514041daa36c07adc1bb800a961404025840c10ed06ae01caa07f801e3906ab85d01ef90799c283600c874204c801d8031d91c13b5072a83fb19201241e6e065b420a0941e70065bc7ed49cbe0bec19252fd0194e442c1187fc2073d47e11bd1d01e003bc07ee03462064e81cee06caa10a4c6c122247000edcee81ea907afc1ebd84a972a0419f553b6e5076a4006fd9dd87b10f9b941ebb076a019f46e4001eee 0x419f5061cc046346846646506c078b1107cdd9071f81bba067f81ff406ce81ea507ed41eef0a19028664bf409078d8a801b76064d2ea7b4ec1064b7f58c42416ea7660f77a8ec9fd6b05d0a442c1749532a055d53d81c7b6e01edfb25681dc9520904043c43e211074b1907bb41b76073801af207cf41c76067d81b2c074981e7d07b9c283c76b12e06de13cc2e14ca0111e9d7f01e27061bc1869529610a049fa12a54a81010f10e83b4b84a532a077294c641010d10dca071bc19ef5b07e3072e41aeb07cd9d9c1d2506dd5207da1d077f4025c40c107c9c1baa06ee01b24079cc1e755b00b85208041f22b8fc65a041afa06b9bf18c8641064d42e948201dca521906e3b2968177a075901dfa063f8ca58428106aec042c42e077d01bb0073d8283907bcd5079b418705a65d6a01efb101f6307afd6a802594d4107cb01d7f5a3472074fc99cf9819ab066a45c1895698329952015a70b106ae8042942b077c4283607bc12061b545a3073cc1e6a073bc707cf001d4c981005321306594c8641075e8b46d3e1001f3c4b35a30108d0910981af4073b8c072a1206af81eef0108d0942825079901f74073a4a12d6a4073b41deb0a0c01eea30186757d38025948c10053203041e66072a428ab3e2730081eec069dc19b1075955d81bb307bb80420422077a0186457a0a1981cea0a0b41e79))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x10a3c81f7f06eb01aac07b841ff1184d41eb762737d07fec1a7c06a8030ee06d99ca59468107d8804a247e1330a28828fc070f0186c2e22f9077b01e6c069ba9cb546c107d80047c47e4a007af41fed0a29c1ef53c1f270a2941d6606dc81b6e581b6a07ed52063806a45c0e3fc10032a10811302bf00c8640041d660be0e507cb5d9019a2242c42c81f6f1c1e68011e11ed33c18bd1a60a1e41e6107cd0284025d04410094103042e10420106da01eb707f9c407dad0801e6484a951a06ea7b56c1011cd1d4d0d4b0d981efc074f4287507ad01fe42418b71a017d6f44340a1f81eec1859c287306d8489c1fac07d901b69078ec1efe43d5bd0759d6c42c4581b074fdf94aa82b802a4c5011620af27e3b2011cc1e391c2c42c8b0a1f01eea101eb207f8818b516507bf001d908810a1c01f775276b706fb0806ef81da40a7067c02d9490046f471470241ef8074e4287107ac01fe01418b317c1796f04300a1e81ee8007643204588286e06cf08881b64078d828e707be5db418a2061f0d8f275946812632b1651910b054942f148c2c82cd4801da4011ad1b51a85073078cd807cf81b3b074d41eac07ef01ef60a1ac1d3b071841e81b3106efdd2594a8107ce5bc9e941d64078d8187e427610a05ca5842812ac4ff0b2011a5c07fd41d37064dca6529041f7907bdc19f80d4ca586c14b9 (cond (Nat.blt j 30) 0x41be410c8c1fe307a0a8073e01a78639075881b7407efc1c7807bfc1be61340a90a4077c81aeeb8eda5a042993a52d61b0418280b007aa004bd073d41a75079841f660a2ec1fe25725631ad531960b0404bb4b8101efa0a0a81f3207d901dad075841cf50639d28c1db3063f4025949817f37600e9749653a041e41ff052b012d92e01ef50a0941ef70a09c28e107cbc1a41f610a2e01fab07dbc1c320a4d01fbd07eed706e901fef070d01f675828b453d072b078c1a64181daa073c81c74ba9fd5b07faea564136b069d21254ca81fd5321905cccfb44e91cccf4db404b54b04b24b307e982931079cc292307ec028b107cf01c2d0a4cdc441fb80a4bd20a2bd4e01ca784a961a046cc1fb506bb828bb07ca418c1ef10a084691ebe12a58a810f984a651a041b7c07f9d32bf067b0fec1c280b84318041f6607bb1917a0750fb16c437181ee41ad14e8c246e2fa07d80fb17d9ae57a81ab3079cd1bc04ab4ac0f6439073888f01dec84a932a040364c941012b52a12a92ad2a77254424106b99e9c3c81fe12b906798fd42928079a828fa07e9c2926077d81e7642300d951105acc03b6550106ab019ee4683b946784c632a041cbbc63d91b041a2284a931a047a01db32bd23307d90186df9531090404a54a307be81f760a3fc0194854106db81fb906ff81f2f07cac1bfc07e9450a4801e62 0x5e8c05230a63660a0981b6f0a48429a30ac67c57c400365944107d859e46a21298c68167c0c182e701eebb8ed65a0550e41fe7c00a207cf81c250e3063cee3b65681c53d91b041ee10190c007e9028f90a0816c16847ac5f804fa07d070981f3933d0e207ff49e01b2e06ca1d7180be1f86404f90649c607c06fc4292407dc03e428f70a0c0282472a96543290610ea4ac106bcc3b5952010da6548044a0183b072a449cdb8707afc04f24f14f4741dc1bec07ccc286307dac28f2064d81de2075d81cac00a9617041fee06e9c0298854107fc450a0a4282307ff41bbe743a62b0610e98ac10ff06ea0da448ddd81fb9072901829077a048018fea72d61b041aeb013b93ad3b53c01930075c01ba207fb41d2606a981dbc0a1f1400a9650041c01be707d9028eb389fc4846e03ec29c1f7c56606fc515a40b32701418377ef4e242c0c2badfb596810aa0c04eb4ed075b41b7f07fa81ca507ca828eb76a1e95ff063ec182ffd652190404e74e64e90a3941d213c28e706c06f8c1f60289ec6d01db70fd0f707de01bed361258ca810063215041a7f1dfd0018c40c1075a01b7a07f941bf232907fa41afa0a00ae53f071f81ca007c941da407ac019b4ca5d63b05906bce4cb586c11c6b7eda5a0429c78721764ec1012fd2f938419070a2fc1bbb07ce10c9d46c12721ab076b83d03b81f6f)) (cond (Nat.blt j 32) 0x41ebf016b01eee016af72988641016a0cb005a7dc942190405a5dc932190405a407ca005a307cac05a207cb805a1dca540904057edc9540904057d07cc4057c07cd8057b07d84057a365015e372504241015db724c4241015dc1877015d889c05750eca83804056e061e805720eca828040570563001f3f76d015b0a9c056b46b015a8037298c1001f7500cba6104056400da96504007db4036e18c101588994056100dca5304053e00dc94504053f00ca84404053d0bf0028fa00a86470400a3e002a190c100292500976430400a490025d50c1014c81edf4fa0780b5070b81f710a2841fa907eec293007fc41fe35a500953110418af081bfd17d0a1a0b8c1f661fc17f16b46e6794fb67816c4fe46207bd4cec00b3079070b168c3101e7e741f6f72725bc019d3f40369948107bcc18711326a70026c310052d681cc293807e904b4292b0a0b01ce306ded9f85801e6f07fe07e01cbd014b0193a0720af07dac287b0a4d41fa30bd07ed4292a06fe07f828632be178060a41f6106da07e87d4598282f2a61b307eed2070c0052b074613cc02548441079b02b41c3600d965304193d073f41c230a4a41f6407da01fa00a49d94aa46c167ef965219041e3906a94f0682b91751291201215a007ed828f9b7da65a041964070a8186cdcaf96b04b3680790a0a01b39283078cc885983aff66281 (cond (Nat.blt j 33) 0x46a07881d390a1f829ae0a9a028b61f00a3a02a3d33111ad1299bd026f60069c5ac2a670a2d47bc287d0a6b4cc036b3065998a069028e72fb1e12aa33c074e8193d0a3944b4287b0a8f02b93f1de840a088a8dde4193efd9651904197b006fc4ad8808d828eb075806885a42a650a2cc7b4287b0a6accb828e52a80a1c42a3a071e0ca8293f1622e3006845a02a640a2c87b0287a0a6a8cb428e42f81be2a73390a3886902adddc4a93e4eac28700a4a82a3952a910a0596a44281077adbb8190c9e13294a81101960ca5ed3b042827018d9ea806357b7018d1fdc06337fa018d1d98063112d018c019bc018bc19e9018b94d4062d068b4062cca6dc5b04062a060d00629068d4062837f0189c1a7701898182101897297652c10188c1a750188b297592c1017ff257592c1017f81a74017f4186e017f1dcc05fb379017e81aea017e729b50ec1017e41bef017cc8f805f50739405f40739805f1076ac05f2076b005ef076b405f0076c005ef0778c05ec0779805ed0779c05ec077a805eb077b405ea7bd0179c1dfd017a01e200179c1e21017990d405e5078bc05e44700178f72950e410178372550e41016f41e3d016f81e60016f41e63016f01e6c016eb72550a41016e77294ca41016db7254ca41016cc1e7d016d01ea0016cc1ea1016c81ea4016c5be405b007ad005afdca64190405ad 0x41b659654219045f8187d0f506ce979c1ae213b067a8187b069896d81a60ecaf96b043fb21e0121fe1fdc1fb00a70a6ec28a8075f03d81c240b406cf801d440810a5c81db307ed4927a27b0a4c01c35563065d41c27062a42e150201062cc7894fff98c4241a54d63b041db2ca5e63b04329502010029aa0a6987072c41eb23b69681072a95a80075cf23594e81070a002994c810a498eb1bb959c320c82015e183a542a0429a0074072940074c81ce2061843a400c2dc1b31073941fe90e80a5f01861077f429720a4e81840082a76002a780a3e828b00a7807d06dcc1370a2987d828b20c1ab30802bc0c0283f06e01f419b94b107d9c1aa10091320a9c060a29c4d47c41d680d3942c01cbc0a5b459c51c31d442010020a5ac1ef6073912b81eec005941862066c41a294ad00512e0a9b00329d0010a2886c82a690a2902ae72f12ba32c0a0a43b41a2706f9d2ac19af164c7da65a0436994e016e0071fc9802972006bc7a42a710a2f499828a50a9985cc4e84e44d48060f44fdef0182617d068904e02e8306f91db018e5087e4282a7a10a8e028a96bf061a08fc297d002a650a2905c84e47060f01a231381e813e13717c00fda6505da818e35818241332381ad62c13b0b9074f828bb0a4a42a62437510a042dd442012750a8d01aa016c77d0a5e4282623b35d2a442810eca74804016c)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x41898a01b230b5060ec4e41c670f706e8569c19b9071ac18ed123066063e003b295012b516e0ec54280429640a3a41be1075bdbf7aff71681ebfd95a05a3bd001c0af41b829e706d0a6fc18b913106dd81ba07588c1afe1770aac818361340718818b7069f8c135062807dc0369940100d65450428a207b7f9baed96a0418327e263800ba654041d300ba54280429ecd6432190419ae0718018e20f851b063b4aac5914e028e006ee32bf65a816f3ebfca5a0400670e906dccad019429be0640a6d818b012806db46c01b77501878061e59857e81af5062b82060b090a1ec187700198acc19029bd0630a6d418ad069c81de21b01af062bc49c1b6c06dd935f906bd05b42a66067f89285b019e6060b04a81c34652921b044a839c1b711611680ec8728059c41dbc074f81d60074a01c64071a029ab0a794ab55d81cfc12f060b419a8fec5439041c3906ec4c0f100ec6500536ecfd9320904a8803ad958152d0a2d807cab1d0a6d9c0a6b818a6069ac1dbb1a91a8062a04801b6506dbcc5f206bb45982a3f067dc3b614a0100dc857042fc1b69061b8186f637069ac19f35bf0eda8280418221202818210a794b07ee828700a2c990b646c1443076b4015041c12c61ab01ac02938070f55ac197d070bf15364ec1241cee1ea0a5f695364ec182a541a040544e4a8930a6b120a6901db117e (cond (Nat.blt j 36) 0x419829201440a9ac29bf0a5f4296b079e81da8075c1106df02a2d5be00eba54045d819ef0eb5408041bf801a287e000a80620a98c4a81bb42f50a60a7fc29429f7063c45a41bae1f106ee01d418b9062e818ef06ad87c98ec1b361af068f98a81905b41d8186d00fec84041ff90a2ec20a8a02a260a8881d6b0a3064e83cc1af30749d79c00a62f30a40a7f428c29f51ef063bc59c1bac06ed81cd8e41b341f00740a8bc28fc12806ec818b7062e018ed061ac28ba061b028240600a3e9a806b0193b06ad06b41a3c62816a6611022d6e019ea071f01c01dc8e000acb029a476b327540a0400a32f00a10a7e828029f2063a81ab11ed1ec063b05901ba906ecc1c18d81b311aa068e58958f81a01ded061a459c1c7512506ebc1e01d7d1b20f90acf81ac29e806ac54d91b060a94c6815b00649018f90729c1c6b0a681d9dda000a00a3d0bb41f829f707d0a7bc7a818e916106e981bb006d63306cb838018e70e2705945f03b29ce010eca7280470a8bc1ff0fec92090440a7f8297c87c643a04872a540a041d750a6e00074f818a0072e829390e66e2b7eca5a04192d001e0b941d829ef0750a79c78818e113906df81ba806562b06c982e02b380a7944f82aba504f418bf0608ccbaed95a05988d0c29f8074edcee98a810a4d4192a6be001d4b881cc29ec0720a7906fc18be13606dec1ba5 0x1735327410a0659504241002ecca02e42a320b80a8a8192206ba4894192417c06f841beb0a866e06da47881a710a0062845fc1cad13d06f9c1cbb072fd7b419ff5e8072c419330a406eec193e075c42c8eb82a200a56c1c41bf7002e8c9c2e02a310b70a8a41e362242230648c5ec1be006fa829d9b41b681e10aae81a7207d062805f81ca807617f064844f01be61bd0ec852804507d06b97721502410756e57ab078c01db2076d01d7c072e01cbc0a7fc6a02a393215ea075c003b294812f81a20628019fb0a000ea65004292c070901d9d8168c1dc00b53220b30a8b02c82a24063f03dd71b11ff1fe063f85d81bbb06f942899a01b630f507117a0a4a466fd082a36075e418bb0acf869419697400b43210b20a8ac2c42a23063ec3d97587f41be40a1063f45d41bba061e85e01ca60a1d04d81be047e0a6cd9072d179819f8072a8192c7a7064dc02e195812f43a61ad6f0a54c93b042830076b04a029fb72a531a0400b02fd0ae0a89c2b429ff063e45c41bb606f801f598c1b3e1b6068c07e83c01876174072881b05d418f713206ef029a10a5bc2926076b21f150a81075cd4fec5409042a2f5e006d179067c8192606ff01931738741bc1dd5ed5f000ad12f06ee4be82ac2a240aa0a7f018f616e06ecc7d81bbd07a062f818bf6a766006cec6cc19620094203045d41872170068171)) (cond (Nat.blt j 38) 0x42a3d064dc6bc1bf206fd0193506bf018b41b22380096525041e3b079a48d81bfd0ba6a006dec7d07cc2aed06a8c1aa566f0b0100259084183a942a041de10a9a8d0a6f01ced1440a1a41cef5ba2c293f0a80af4400ea3370e80a98439c2a39064c41af8234233064cc6ac1bf006fe82dd9f41b781f106a819b07c02b2c063ec1e3806fb82986bc18b02056a5301cec0c88c1de2073b818650ae9c29bbeb8f96b05c9819fe0a19c1b2f5b824f0a6005d44cc1a2167d002aa672407b061881834072ec4c81a2067c00025081410abac2a660a9901da9065ec2b6e0a6904c028bffd9420904186f231065e000e33300e10a8e83802a32064a81af122d22c064b06901be906fcc2c19d81b711ea069e59947a418f407f1a8062a45941bef065e1af418f55ca0b1062a02a6c0a18428f70a4e42a460a9f829377430a9902a620a8f818ba0769c2fff2950241065d41d6206cb988800e132e0bf0a8e02f82a30064a01aef22b22a064a86881be706fc42b99d01b6f1e8069dd98c2981e2f0629c6941cb316306fb59f03066073857cc1a25072dc19397b4065901b252733b40aa0ab075dc32950a010a8944d818000ad9829be7a57360c4002f8cac2f02a350bb0a8b41e3a2282270649c5fc1be406fb82ad9c41b6c1e50aaf81a760a1064941aec069d19801e2c0a206ba82b42d19e440ad9429bd7a4 (cond (Nat.blt j 39) 0x42aab0043217042bf50aa812b82a720a7f01d50c2015621b8382b7c2211f31b517c00954130419fe2281d94e502c156d4f076506ab4182e5ba5b3072c81cb862a931a054aa4c2810eba528043b698a01155a82934007b100a8e82a2c0c29ea738652a041d280aaad59001ac382beb0a9d92902ae8732ba9ed4b042966a65d41b05bec2a6a075f5bfc2aa20095315041ef2074902a25000299514122d0ae8490af982a7119b8802a44101067c13f8bec0250c54162a941a041d23075dc2a200a9f0c9d9068100447a1bb00a941404bd819eb0a1e05060e1c9c03ae99010a5cd1d400fc17e070a0da43e82a730f90a9ac2e018e20659428be1e11e01bd073a81cee070881c203c7c86e0bd018e45a6067a4187a28b065fc2a391c015080c1064b429f6077cc19731bd068fc1ba9da654190427bd7230a6e41dbe1c2a7b0194ea4ac165a943a0418e02000f6246c86ccd8c3d02a6d0f30a994193f1b706ff028b80a2d819275a50e306fe01c267ab0eb6548041a75064f5bf998c296b003d0d843c82a6b0f10a98c193d1b5073d82c06e41db81c7a818bc0075202042a30062e46dc1ce557d065d82dd4820106fd8ba8187006fe019bf1ae1af0738028b40a2c801950981077a419691b3068d41b7f432910b041938062e59e8ce5ecc1cb20eb653805be1d9d8f42965003b8cec3b02a650eb 0x1062899ac1d1de4cac29e6005bc2bec0744ea0ab8040a2ec282507fb41bf90a9c02aa60a9a82a38237229225079e41d7f071f42ae6602278581aa86fa38c005b82ab17661f0071e819e11ee0730b0c02abb4e923418500a9626041e31075bc2aee671005b02be90714e71ee071e190ab8c627322c1f71b31f307eb82aaf748653a042aa20a9982a34763501928066f81c790c2062075b42aec66f005a82a690a8a41f360aca42ae93650a0b81c321be6ec0688001691eb071d419bc06e4e406a8881f61c1e61067b02c240a8e97cc2aae0aca20aa4c68136312d0a0b01c300059c1b140aaf82be41e9071cc9c0a06aac1aa000743200402590cc10a9907c460a9804074ddbc02071cc1d631d2f82a66005901d360690b0982ab11e6071c088c7b87906a019b7643951b058d419e60a9c82a645ed4f8541ce3618f801620674bd1e4071b88981cb84f862d5b6071c0010c80811eb1a56346330a98806f25a80621e807cc1da42a73002ab606412c62a065a888d7a57b81d2d06af01c610a3a41aba061e528418c013e0632c2ab50aeed2e42a7d079e8c240150c94100542070450c1c6a06781de088419e90b74308052c41c3701f1f97720a9f4207c998f82a39074f001ed0aae82ab4079941daf0af8829f873a77f004e089c1c2e0095403041a7a071945ec01366c1e72007543605d2194a81))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x60a98c681071a859c01a14c2c6b2760798c2af82770aff82982c630abb93f0aa92072bcc73273f066c81a6e141ae50c2b60082afc281df722407a7aa0a6fddd401a0489d8aa42bfd442c6a275079882af7072b8b73e069b4406b9020acfc1bc2953edfdc2a7f075f850768898488c1e56e9ea429a80aa856f8007ff42913e82b6a0a8f829f5076075f42b2073b101d6707684ac49dffaea524106b816e02882a7f062e01d28002893e0286972f5e5062dc894285e9939829f3005f02c277372a90a11fe072a15c018bd732731071b9ac1cd018b606cd030a9b429f20eb8328041ef3074fc2ae21e407895ba5ee8006da1e8dee41c30078921f690e810ab81abc1ef1001ca00b0e82ae50abe42af306f078981dee0a8dc2a350787be06d989c1edc1e2800d9413042d029b506c95ee81ae7005d81ed3c42aad0aa842a710a8fc9a01ee8064cddad985dec1c20064b48e8021951810759c36f20054321042af50abbdea01ac1e22077a82bfd0aab42a337a67ba06d881abb765777005cc8dc1d6527c0abe81aac6a0071bc1c7176d63b2a31b6067d81ba726d072fd39c18a5077082a640c1e6f01dedebd89c28f0002a620a79c1ee94bb0aae12f41e23660005c09e42c3a265078c82ae70754eb1f2071f08f88bc7e87d87c06d198419e30768198968180a9c42aa70a9ac1aa865706aa5bec1cf0 (cond (Nat.blt j 42) 0x10eb8628043ae192010eb8638041fa907dcc1f6d07d941f2d2782772742a9079e41d7f0769c1cbb7ab73c06bb02a7c432510b0400b6341b200aed42c2e0b1cc2afe52c0aaa02b703035e10a4b41cb9237069f89c88f48d48d02a81f6b0779c29ef202ab2082b320acb01e75281e27078b5ebde9400609d7a82aaf076b801af0adb82d01afe0ab982aaa0a9e05072f41fa90791002550d4127327d1ac0ac959e53ec9c82aaf07680272b06b9d49daec1da22a4072a819297a8006b4025509411aa0ac8d9dc9c01d7e065a42c42c6e0abe42aa30accc2b2d0ac9c1a31079c01e220b0d42ae57be7e82a207c981e287b80a8813c5ee9fd0aec1a607af064e001ab0b00b1b42af85260aa882afc22d072dc9a88fc8d48b08ace99f8c1f3d07ad59f429670a1bc2aeea9b862a042b210aaac0354c9411fc0a79419fc220225064901d7d07be41ae20c2b2a0ac901e6d73b862a041e24077f9e99ea800a86ab0aa981da9006982ac2c680abcd4848a01cb21ed26c22d079c02aa10a9bc2afd0658c1cb42653a1067e4286a063cc7e801a50b0882a948089c1cb15c2c6f27a0799c2afc14ab09948c0032995411eb1e922b07f982aa523c0aaec2a7f0a9b41d7c06d065841cb2272263067ddb079a01da0076982b250bd06af018f1079f01da8074802c3f0a9d41882ae90ad8c1a2737f631950b042867 0x10779030b2b42b3706881e8c1df2077d8506cd81a6a1bc069d44cd3949a05c801f10f6301ee50ab882bb056c0ea073dc1828ba6ed4b042cab0acd41d20067f8029948814e3271073ec4d070ada818660abb81df30064325041b32f9654390765950e4106e881bfa1a01b10eda5280441b61b5641930b0429ec007a43b8407af42ca40acb92f4bb81cf9067dc98c1e7d82a641a0771904241007943ad58510b19cc8c1cec26d0a1809b0ad4a9c9ec9c88c0025d00c1077e4d06cd0a0778c1ef50ad997fc2ae6653941b041b61085072802f4182a0e80ab9c18fe07ea81d6e5a70001d040010043103042b2207e9c02c1ce62a12fd266141dbe27507bc02b615fa0ab84394806cbc28342631a50b1e09b02c610a0e899c2ca20acb429fe23d09fa42ab106207be805fd7b300d4315041e30829431a042b220038444a81c2830073888fdcf89809f4be49882c3d2630b1f82b295370aacc2afb0b1942a7b7ba0adec2d420acec2b37067e01e325f57b00a7e800aae82c620a0bc1ce123e73d0b1809f01f6f2aa73507e9c18a1651940b0418a1002f82c7b0ac984072fc9e81f7323c23d2652f623f0b0e898029b95340a0dc1f6f077bd0142afc0aae82b780054100042c429f6097c81fa4076d82ab7002c790ac902aae0ace02b32079ed0078b41e337b57ab002ec2c780ac8c2c33481b25182ae9)) (cond (Nat.blt j 44) 0x1102c280030b0a400c8a81d60002072ec012d06368509e1ed1c02272c4b01881efb0ad901d37068d4928d07bdd3d93ecaa41d3306ef428736c03e590c1078a81b6af64320904022420a39f074d01c32075a190a6c01d50c6010088867480788849c1ef60abcc2be10b2f42b67074c81a307b3060e4307899506d997069e86d8244b9829a0077d07b01aa51634f52781a200884499c060e01ef50abc82be0074c45068bc7081e25501b65586d42cbc0ad99a2a3074b41aee1ec607ac2a230088040b1f4495b074c01a2e00a65240402990801101eee0adfc1dfe2a0077e8807bc82cb90ad8c18355612e0073b0aac4dc197c2f65b5078c81e206c29aa2ed06dec9d8307d0180c1dfd27f077e470b1944881ef10b2e02b62060d13c428710749c1d230a1a4bb0af8aa4789a078c42cb506de81857818c6502c1076881ec0120593bc20a1bc1d250610a19c2b7a77d068f401fa103fd507bb82cb50acfd3b8bfc1d2a0c2b7527407aa20a994681061c4183406b982a37007e02af70fd4d3b01d28061bc3185068e81c2606eb9de801f70fc481eeb0aba02bb64eb2fc0749d5c83c01cfd1c1ae4144061bc1c2506eb41ea57790adc81a390c2007d84e05c81f6446f2ec007d43e901d3a41d2507ba42ae60aed15c03b81cfb141ae2f965419041baa2b65950641070846e19524c6c1060a469829702b6 (cond (Nat.blt j 45) 0x127d06006d0b4d4b944076ac3063eccb41eff0af88007327c7c1b02d3422f2e4076a8bb43529631a0418f907bf42be001c06c06127a06d0662e2076a03b4306bf50bc1aa4063dc223007dd01dec0b4d47e82bbf001a41941809e5b06606b0672e10769c1aa3543961b041afb063d41dec064881ea4065acc983ed63109049a90a42b680abb428232260aef8707cbc0069276601a1b06e0660642be076901aa006a9d50e582c10043200041ea00659c1c2e3e52210ad942aea22207eabaff59681222fd632090715358ec101d0672704950627f20b3d41bb43c32be2232b8075f81a7a301aa10afbc2beb1a626c429610a04701b4c199d401881bb2342b2d0b0b42b6d7f00b3cc206fdcdb840c50678c9ec07130a5c429e306ab45b82bec0116de06338190f06206ec0b0adac1924739642a053a4aa0296ffd64219042be9070901aa636633247847b00e2818165c1eef06eb480aca02cf2064847f0ae01ee90cfecfdc193c06bf7217592c1062c0030a06eac6063fcfebf69486410aa8019bb3eb00a5d8402b640b3b018bc832961b05506582c1064a469c0191501f2e079f02be31f9432961b04abc1e63003481fee0070aed801c2bad00748c8c02c1d6e00a37600a23a079900288e41f3f00907cf00202ba200823607ef00349d8030ac802cac8028adc024ae8020b8c01cbb4018bec014ce00 0x10030828c2924003074b400c2881c6400307626e0023a90020c006b2a607d07506807e06fa97065074a01d6a0b4bc2ba50ad9428fe0b1941c60070bce90e99c6dd06ce81c3a2e5001d419c1f01b01f41c42d3d1c1b340065435041eb0242962070f8806ae75950c641fd6543904197506c941c36d6531090418fe077d4192b08cbc8dc1f7b077cc2d3c2210af9804e12390abd8006906f00632170418fc07ed02be30b4e40))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
