import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,true)],[(3021,true)],[(293,true)],[(1452,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003ac03261c01003a402e61c010020690020740039438802a61c01002ec0372d881001fc032e98c101900c986004007b00ca7600405c0365d90101500c97640404c0325d80101100b97640400a600d87620400a400c87620400a200c87600400a000b876204007e00b876004007c00a876004007a0a700987640400780a5009876204006600eca5204006400cba5304006200ca9550406403ea154101700ea85504054036a154101368032a1541015600329d54101300a97570400a800c87550400a600c87530400a400c87510400a200b87550400a000b875304007e00b875104007c06200a87550400850023c00787802a1d4c100000033c100ca655040340321954100b00b86550402402e1944100800b765104018029d9441004009765104008500198000003c10087654040063008765104000000af040372d08100400a8745040000008f0402a1d0c100000007c1009874604058021d51c101900b65440405c02595101010008753704038021d4d4101100654360403c01950d0100d006543204018021d49c10040087525040000007f04021d48c10040065424040000005f040195048101600952120405001d485010120075212040400194848100e005421604030015084c100d00a32120402c014c850100900432120401c010c84010000002fc10052104040000009f0400c84081 0x10079837294601007e4372d0601007fc261d0601005dc26190601008dc25950601007e4261cc601005c42618c601008c41950c601007cc261c8601005ac261886010098836d486010071a900a8527040146ac029d49c10031a800a652704023a1aa0ca52180402380d852180402360b8521804023409852180402320d752180402300c7521804022e0b7521804022c097521804022a0c652180402280b6521804022609652180401ed06542180402250ba321804022309832180402210b732180401ff09732180401fd0b632180401fb09632180401f90b532180401f709532180401f508532180401f307532180401f106532180401ef0b432180401ed09432180401eb07432180401e9064321804016417109876080400e909864080400e709863080401a706543080401a5065420804016709871080400bf09861080401b609521080401b407521080401b206521080401b306321080401b105321080401af043210804012f00edcb404012d00edcb204012b00edcb004012900dcba604012700dcb9404012500dcb9204006500dca9004012100dcb860400ff00dcb840400fd00dcb820400ad00fca820400ab00eca840400a900dca840400a700cba830400f300dcb740400a500dca740400a300cba7304044036a5cc1003c003ea1d41003b803aa1d41003b003aa1cc1003b403661c01) (cond (Nat.blt j 3) 0x403f2e88424100ccea1c8424100cb03fb72e0100ca83f72e60100ca03b72e60100523200423700326c0022ab0143220dcba980403200fdcb880402fe0edcb880402fc0fdcb780402fa0edcb780402f80dcb8780402f60fdcb680402f40edcb680402f20dcb968040000006f043eea5a0100bb4372e1a0100bac372dda01009f43729da01009ac3fa5da01009a43f65da010099c3b65da01009943f25da010098c3b25da01009843725da01008fc3ee5da01008f43ae5da01008ec36e5da01008e432e5da0100ab83fa1da0100ab03b61da0100aa83b21da0100aa03721da0100a983ae1da0100a9036e1da0100a8832e1da0100a80ab43e61da01009f8aac3a61da01009f0aa43661da01009e8a9c3261da01009e0a942e61da01009983fb29601009903f729601009883b729601009d4372e5601009cc372e1601009c43b72d201009bc372e5201009b4372e1201009ac372d9201009909c4261d92010099c372d5201008c03729520100a9c36d9520100a943259520100a8c2e595201008f4372e0e01008ec372d8e01008d0984261d8e01008dc372d4e010088037294e01008ec261d0e01006cc26190e01009cc2d950e01009c425950e01008ac372d8a01008908c4261d8a010089c372d0a01008b4261d0a010099c31950a01009942d950a010098c25950a01007e0894261d8601 (cond (Nat.blt j 4) 0x528d1a7ea1d4e410128519faa1d4e41011fd1976a1d4e410118fea1d0e4101187aa1d0e41007cba9d90e41011dd0f6a1d50e41004d7fb2e8a41010e7faa1ca41009d3fb694a41006d36e614a4100fdbfa9d4a4100fd3f69d4a4100fcbb69d4a410119ffa1d4a4101197b61d4a410118fb21d4a4101187721d4a41010ff2e1d4a41010f508fea1d4a41010ed087aa1d4a41010e4fff6a1d4a41003dfb2e90a4100fefea1d0a4100fe7aa1d0a41006aba9d90a4100ed3ea150a4100ecbaa150a4100ec36a150a41010a4fbea1d50a410039ff2e8ca4100397b2e8ca41005a32e60ca4100f9fea1cca4100f97aa1cca4100f8f6a1cca4100693a9d8ca4100dfbea14ca4100df3aa14ca4100deb6a14ca4100fccee6a1d4ca41002c72e90ca4100ed6a1d0ca410059add90ca41005929d90ca4100dbaa150ca4100f9ceb6a1d4c64100eaea1d0c641004f29d90c64100287f2e88641001ffb2e88641001f7fb2e8241001efb2e9024100ee4dfea1d4c241001dff2e88241001d7b2e88241006dbfa948241006d3b694824100cd3ea14824100ccbaa14824100cc36a14824100ea4dbea1d482410019f2e90824100caaa15082410018f2e8c824100a9aa5cc824100d96a1cc824100c8aa14c824100decd86a1d4424100cfea1d04241003c29d90424100beaa150424100ce6a1cc424100bdaa14c4241 0x176b521a0405f173b521a0405b3579875a21b040577874a21b040328764a21b040532854a21b0404b0973a21b04056f873a21b040330763a21b04052a853a21b0405e256987a321a0405e086a321a0405be36476a321a0405bc52285a321a0405ba74a321a0405b854a321a0405b3639521a0405b1439521a0402ec643721b0402fa637541a0402e8647531a0405a92e6647521a0405a72f4637521a0405a5437521a0402f0637421a0405a42be647321a04057f436521a0403ba76ba20a0404e4852a40b04033c721a40b0404e0852a30b0405394ff875a20b0404fd874a20b0402ae764a20b040437954a20b0404b6854a20b0404f5873a20b0402b6763a20b0404b0853a20b0402ee761a20b0404ac851a20b04037e76a210a04027c643720b0402aa631720b0402a8637540a0402e2617430a0402e0617520a0402be617420a0402bc617320a04027e637410a04026c647310a04026a647210a04052b435210a040230fedc989040230fedb98904022afed985904022aedc985904022aecb98590404e3edc87590404e14a7fea87590404bf4a5fda8759040477edc865904017bfecba490401feedb98490404b747dfa875490404b547bea875490404b3479da875490401f4edc98390401f4db98539040436fea75390404abfe875390404a9ed875390404a7ec875390404a5dc87539040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1b98ca4b0406eb875ca4b040675b9ca54a040673b7ca54a04067197ca54a04066f87ca54a04066db6ca54a04066b96ca54a04066986ca54a04066743476ca54a0403fe985ba4b0406b7875ba4b04037296ba74a04037086ba74a04037096ba54a04036e86ba54a04036c42676ba54a0403f0b98ca3b0406a9875ca3b040662765ca3b0403fe764ca3b0405f6b6ca83a04062db9ca53a04062bb7ca53a04062997ca53a040627b6ca53a04062596ca53a04062342076ca53a040621b4ca53a0405ff94ca53a0405fd64ca53a04062a765ba3b0403e6764b53b04032a96ba53a04032886ba53a0403263f076ba53a04032494ba53a04032284ba53a04032064ba53a040625874a53b04063d623875a43b040624659873a040622649873a040637875ea2b0402f5cbae42b0405f9a87e42b040434da5e42b04062f875da2b0405f3a87d42b04036e985ca2b040629875ca2b04036a984ca2b0402e5ba3ca2b040366983ca2b040366985ba2b0405ff875ba2b0403a6763b42b0403b476ba42a0403b276b542a0405f75bd875a42b0405bb873a42b04037c763a42b040576853a42b0405ef5b5875a32b0405b3874a32b040570854a32b040362643752b040370637542a040621b6c521a0405ff93c521a040620b6c321a0403a476b541a0403a276ba21a0405f796b521a0405f586b521a0405f337c 0x122bedca329043f72160152c7741ef16f12dedc752907b7288241edca2190425d4c6010975438043f71da0117b13716d531a20b0550e886c10643108040530dc9fe8b04052ced9fa8b04052cdc9fa8b04052ceb9fa8b04052adb9fa8b040528b9fed8a040522d9fec8a040524b9fec8a040522b9fdc8a0404fae9fcb8a0404fad9fcb8a0404f8d9fea8a0404fab9fea8a040726edfca8a0404f4dc9ea8b0404f4db9ea8b0404f2cb9ea8b0404f0b9edc8a0404ead9ecb8a0404ecb9eda8a0406f8dbeca8a0406f64e4d9eca8a0406f44e6b9eca8a0407604e4b9dcb8a0406f04e2b9dca8a040722d9eca6a040735dbe876a040733cbe876a0406eab9ca76a04072fb9c876a0404b2d98fa5b0404ac98fea5a0404aed98ea5b0406f4da7ea5b040769d87ea5b040767c87ea5b04076587ecb5a0406efd8eca5a0406ed4a098eca5a0404a4b98da5b04073dc87da5b0406fc47c98dcb5a0406fa97dcb5a0406f896dcb5a0406f66f076dcb5a0406bfb8dca5a0406bd47298dca5a0406bbb7dca5a0406b997dca5a0406b772b87dca5a0406b596dca5a0406b346cb98ca5b0406b1b97ca5b0406af723b87ca5b0406adb96ca5b0406ab6b9b86ca5b0406a96b8b76ca5b0403bbcbafe4b0406bfa87ed4b04067ca85ea4b0406f5875ea4b0406f3875da4b0406b297dcb4a04043098dc54a040432) (cond (Nat.blt j 8) 0x5ab025d506015af2acc75ea2b05d9090a2701b0032e8cc170b98e495a130ecb64ca3b04f01291b94186d4203f60e657b6bd6bf72579d9dd95f7f100c975304032dd4c16a14803721d01009754204f2a4dcfea8a04372552015eb0793e400cb53504032e8c41297bc372592010fec96806596e8ec1c95ea3b054e8c342f9d383fb2da012b7b6c754a05925d46810b641080406b4060f0fbc02dd50815bf6712760c7541805ef9aa9bca5b1d52810675e50f00fecb98072d7a8ec100ea32507fa8c824145054c82812ab096410804ab992dd4681cbea76a056c405a25254ff4f11336626c1f4df4ddd27740e7069596f02a5c0d19fb71d4e416a7665749a818405234fd4ef131660641ed05029da0fdc93804288dd03916e4de9dc41995fda8ce061b9c753a04031d4c810fdc5380470b93108064f1d468126f27f7a59728ac16bbdc5ea2b07fa88424101394f07136b0bb4f94f312763618a07d40dc5da1d67a1584c84a55b032d316520a07b71c8241965c72b0404f54ef4e11236322c1b7b7214a41141e0b07436c76360d982d98d4afb71fa96c10b9631807fa94ca411ad00fa8e911e0ae99c50badb214e81b7c853a042d8c4201660317520a050897c404b75685260fb6303e523106f203f725a0114d88cf1ce42b0e0fb9638056808965ca3b065b1d4e8166a4290158d8ac893b7290a41 (cond (Nat.blt j 9) 0x15a10696e43711295d5eca31090619328ec100480484d99b842e48e1506882c1016c01b85f97a42c8aecb73290403b2e141061c402e1cd81674019ddac418a66ff5660054203052cc01d94c410096534042e594e0167f6b9062e57fc5e1eb41e98f42a87b11f818295e1ecb75290652dd4e8173b28019504410ac0965108040108400156b082b19b18f063450c4014f13e82590c601431520b04258c420163b751a04ce999c2cc5a8aa80061ddbc11cd9d040a6169ecb6419053d0cc0aa02d90c2010b03ef0002dd4c816666706f2062a99c98c802d9484164b753a041ff2d7a8ac1096430804c94fa42a805765fd07e4e4436765725062b518018581818a5061b9a958e5b9cba040bf7c8b88c09a17ac591a5ad066076c75ea3b05db75ca3b050a01dc29c1e0c881e4c981e81ed8ac02e54e176277e5ac5e82ab22b17b28c82413240760770124bf72006299d817e02d8a0ba00ca32505ded6a46a04d3b28842415e43210d96418050a0357e06e964ba3b052a405f100cb9850491a90fdb9680578f6ffb228101a9d5993892d9bdc187f00543130418e06e000a732104ca0af0ae0d8802e9d8016b457cecb7539041905fb2e594e410985418042e5906013291e3015810803c16952b9bbc187742a2c371d520100c97570418736e772d0667b17a95ff4930fec768043fb21a01ec975390523f5 0x41fc2c15fffb2882410ae17e22e1f65a66200ed941804250c820194d853a0406f56e578029d8d4136337506bfdca329045d8185cc6882c173473a874ca3b061f290e810974318041a006be5db88a8c5c45c9cc1c3b712a0018792601f277552401dc81f16eded82895e428406bb6217655018a30670ad7af12a28029509010ba543805af4ad0197116c16d637096421804029480c142a3b03b827852e7b90b9640804488183623d503f5ca002dd048127a725671cbea54a043ac4dcbc619294ec107a07807901b89ac960be28b78291e981b9a8048476001950c0157656e4e000543270419707e8060c025d086010a83a80fb0b60a923696b753a048b47fc3d4587b2d4ca412cba1bfd8ace3d9a500e40100b86037fe22b6680d96318053c0fa006aa776537060a8cfce0b6009764104029d9141503dc4ec4f0029080c14223a07af0974208042e58c2010d96308043c148c8ac7d59741a20b042dd506010e9ecb542905bccdabb21d0a415fe63ccb7ea5b042dbfa950a410090ec1c18836590e010096434047e9d9c4b84bccc0fd8df3f7290a4177e06186ca43a050c6882c101c84306976b00a5321059914cdeb81bcdbdba81c091f512601a9419d16630e4063ac18b46eb6bf6b14d2096531805cb15cc01d4c98138d2f24b807f2476e167700a53110420020bd36a06a7a942a52e062013)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x12f2309d89907fb72b90ac1065816dd9947b97ec187a060892947a8bb45c403726141649853a05bd018661578c1a7a950ca4132a32e0b97418046a105d4828100186c060902fbf908424100ca4240772bf92c1003b0b9c6bc19667207ee6f20db9638044f4036e59012e113d7f6097530805689be418affdc8529047bd2ad2e58e5d42811e00db6308040064fdbe48f018730b8531804212a060b07b57a4aec8c5ba8000feca5041b93f52948bdba0ae5fb8025d40811ea3ee0db9508057a7fb28ca410608ee5728ec100ae09902f50a8401ca85de52e14e81feca219050c4067467272d06384187166e6adfedca2904184192e6a357166b3e506a32b0ba0e2fec7529076fb1da810db6418044b1a9c03b2dd417fc00cb75704ee06e8284182f5a677b1370ae00cba430589419ac6fa2db9bb6e14a4100b985104607c170103a419992e14e810634a0775417530a0400e70aa0985438041851ddde04003ea5ae152817fc5bd47577a317540a04299dd5e0198de88029c80c14a277512b0648d593b6dd4a416761f92f3339864ba3b061ae90e810fed968046bc281dcc2f150e882c1b54ca3b065b6dd28196db54a06dd328ec1edb5329051f21ad4c6817fc03f72886410e7fca2109058989a8dd9a95ab47887c03fb6e60101bacda8e4418d7a818a10096412044d862692672657607266a2135 0x15dca9d9deb418ed222067a81979731066e5dcdea418611a51fa16f0629c5ac0214c841edb832904524486592e0ec15e10f625cc00190c4c12634b20a1302b418a909431080418767ac46d447f17cd7a5da879406f37a31650628419e4065cdcac2e94c6010750b75318058f3b214ca4112c066a88b5d98784077f347c058418e317b061f5c8019af7692ac06780196f727144123062c58a021700fc1c5a12b018b91a2007dd3957d459d7b65add52817630ed063e46f88ed7891f07d45bded4043d4371138c5b40771060bc3bc96fc7390639c18bf1f4066f0196b7236c1a6a6bc23d97b853a065ae14e817b7061ac37258e0165f00a5421058804a040d47fd0b7543804280489cf048c6dc06e50e7368165164017ad89c899fd80769062dc7b019a373d2a0066d019636fb060ac19ff4c1941a39104a523242785ea3f267862e062b418354b81763201a472f58aa0187b230681a355f807e3ccf82dd086015f1007432105ec58912e9fcc8d488c0060818ec18b406506d0b25610a027372c2fd2454ff649753a04010c40010db96480478c19c015ca0be4182e4270f0061f97d48b11ac25d442014f61c8bccd10e6146810db94380407242f54e122a319750a04de036e4c601008a002950d4122822600de8cd089489889c0738736518b41a28062986ec19a3064c9ba9fe802e614c10f71aa) (cond (Nat.blt j 13) 0x41903ecad5fed0a807e8062992b45d8192467b637166068cc19e277a0b2069e1f2018c1e821e32b41e24250fd07d57312312006401f9de4ac1750648d9e93c01a3206785de42c54c93f13db6fa9da810fb0fd0db643804ac87a8ee8f8018271e163b851a043fd5e436dd0e01437510a0400688418eb6aa069b434f84f427806b15e17e75501cdc1a20067e9ed0bdc18839c1e1dadea0a601a6c00a8533053d93c85069bd6063a52abb6e90a410653108045e8b96ba43a0407327347ff52a0ba64180419f47ae10f643a21b041aad062b421e80f0112a8072f061d9fb149c18a20629019f27ac2ef0b713600dba84041a22066c5da458c8dc4f429c183d4a653cedba329042e25d6e8ec10f8062f436dd020126b440061c41827066c4186f7f7522061f4c067b5e9cba82c84c419fe066b5d94025d8c4100986360418b1062b418a900a6321040194c8014764c2c499bfb290a412cab7ca43a045a8400764310510ef22c0db7418041ec0060e818bc1a367d0e101ea5ff41867127007652104259482014f8061c418eb06785decaf890a67dcc9ed418fd063d48a819f206685ce41c42614c6010ac6018b4646844c11e49c9c2623393e30db7318041c01db6dfa96c113b013d1cb9dad6f018ab666515061fc5f98f88fc182f0019ed065f1cd1eb3b2fea2c1fecb759057fc186a00183d7e30fd (cond (Nat.blt j 14) 0x100c06ca81a21069f01a2b6524d8063f53f9d901a6b0608c18377a67a200dca2307f728824130fa8dd869ffb6882410fdc86807aff7228153906ad818b6061f0cf43fadda010feb9480418b22aa2243fdda5410904282dfb696811ef1a1dca320905bc0a980061a819f6069c41a2038720d18f84db41ab0061d84060b021f61f722153b0c19725f36f722b01ca1bb89065bc3977288424152d0019f3069b819fd2c414a063bca98ba8ed0d88ec1fbc5b060edb94804cac77256eb18196c0e216852b0019f1069b019fb243b6dda0100db971046063ac1977060b5dd1dc85a003b6e5012e53af3ab7ea3270dc85b9c014c40010659c2f458d49807b01f01a3064a87dc3b658e016ec5303ae16306a94186b5e822000ec4ea5dbcb840068cdfb418230659ccc09f02c5e9041652e01ff274065fc18610a11e57e9068b59c8dbbb214c641569ea53109042a47c8076d062c01a61067c1ea02b8032e5d817a00608c1a2f7e932c7c1dc3d03f0029c84c14fd073553852e598df0f6067354f488c507b0f9075310804014c4081975ca3b042c40062a81aa44b517e064b1a8d2f4028c80c11295aa1068826b81681f20792818212bb190c004f7063e09b49b93ec9bc9060801828b65ca3b040060c018a61265a7068dc19e677e06112f1271f400db7640418436d8c601094855ed4dc3f49a807e90b3 0x450bd0a70a80adb75da3b04261442015b633bfeda32905f9c0061d418e95e63305e40ee0659c1f419e7210c0ac01ae0069bc1d8193f422195066e4e064dc4fd6b0588d8d21c18650618ccb84f4ca721750ac11a97e5ec8542907217b52c1066bbfb508241001a327f9105e40061bd78818b9064ec1dc19e100ecb92050941830181ab9069a01bc19383fb3819b21c4e119ccec68c52f113917713f0fedb6804d9adb614e81ed854290407bb37b6b53e90018690649c18bd06ad01a6307106a064ccfd89066b4028841410e1064e96dd6e419341e67fa064a81afe13200edca505fc1ef1ee1088ff8a88182b060a4e88df1a913d8196f72e0e200b8534044ccb0b8310804c8002d90d012fd47d12c1c5e486f51819a0064e0d847cbf5084241136ecafd4b040061841a41aac068edfcc192312b31fb093a048ca1fa9ec9420df0dd86b5b919f9dc8192d065a4fe0391ca018236fa0bc33e1819a55b2098310804becbe51e7217b4ac1a83d21b07fb48424101afc1a682f8063a1bec1936da53109051e00062143b6e5a013782df9019ab069cc182b7fd0feb96804fbc03fb2d013019231a36b2066ec1825001aa1068c1e5c1a2661d064893ed152306cbc62b92fd066f1fa8f9cdd4f8c1826060885fd9545f0cfd4fd58c029084c196b751a0419280ed961805b98bf43846b05f519bf28c8241))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1068b02a09981a3a061e819aa07b47f062a81c0e91f6cdac6cc7c46e41f0f845f1deceada3b41e5284f0a941978081aa2062a018b83f337c3a00019a567806377a066cd1f819b1474265066a470c25b862a06d0019b247d0f83aa4d3dc19be00da019af472062d4e081ac6628237016d4e3a80018f763200b764104ce05ec1946c819682365b1234018c12e12f0cdc6c06c4062f066b03c019e81cb3018ccd88d06c01966001837065f59c08f4ded60ba73180419a846b62d06dd002dd4d4100ba7310419b60679019b2008732105fd85cbb614ca4137e3e5061ea5f290e81276065a551818a9b7dc85a0615328ec1b7d854a06db61528160cac8a4694193b001972623232edc832904d9c3525f2152813281a11a200e7a46363d0974c83b0404ee4ec061bc19a93ba1660018ae065b08b0da85064e81af906aa018601787ff3bf6f94c19b60c4a4de93ae5f694e810669c186776837e00196a26b5c8a8014c80c13670b9731804197663bdc8532905db15d0debfb690a410618a5d7692c197da43a0498c19360054303045008754005ddd8a41d0c82010b97408046017c2db215281b7c854a04bd42dd0c20116e974da3b045b00064e9b9d7ac19661fa6b54fb14db48e47060d81b70065c15b42e1506015be97da54a051d45a4bc05a80061e418ed0a106b901a7307a0658d098a443c81969163 (cond (Nat.blt j 17) 0x4567a3764802e5918136b2af0b94318059f25321ce815776613fa6f700192d06bf47dc1a3f714a82066f58060807cc2b88a8294006bf1b5296352863f96633e226196c853a07217692c10019290679c196d1310ba0e90615ee2b706995ef17d9ea8a9c7cc8c90d0fb4fb0fc4f0bd063a58c8d06be418eb0b97548050844e0be01a302c92061423e33222e523d0706b307f260018c018e767263623c3f45244fe5221ba0b9743804c958e6146811646ba018ec2e43842e87b08e40167007531004afc1e41a80068cc19b131fd13f01b479c1a07f80065905d4d965d328ec11ee1ec6366b066c2323750018be33927d66b2d8bd4f5b9cfa80063f419bb55df90a04948989980372e4013e46250fedb48042d5db9780ef97a0efc2b02ecaa41a377ae12d279066f47952cae5f28ec133c3e46293819381018ea3ae07b0c508da4cd473ba66706891f8c01b536e7e236f3780019b26211256612f23e51c2d53d4ecc6ac40019b55bc2a5068cdea8f858809d54a8f8041b31bd4f44f21aa0b64318042cd8e5d46812293b00019ae12122e3630fb9648042e590e013eb63b76909ab4ef8ea14d400973108042d0c4201622b4d873a040b96ca4b06e769da812632b3b9dc86a04006cd01ae30f10ea066d419b34760818ad4a006984183e2321f20019a60f006ccc1ae20e9066c91d41e428019b4 0x152f097540805c89184ee5fd818e84686641a97fa06ec419692616a03474ac18587aff6a2817e70eda76805bf01aab0cbb5fc060658c9881f7fb214e410f500a16833a2e5005a44ed5952e4aa4ced9fcfc80068ac5f9fd1fc018e2462063994a18d8bfc1aad060910ec76ba67a3b3065f58f868def03f0d0783b60796434a2203ae592013374b706a99bdc0068a4aa4b9dfa819ad965da3b041a78060dd0dc272943a4245c007f07eb4c873a059fc0068a59d018bc06380ba41bfb066dc1a75060d10d08c55a95983b721a010eb6438041d0498b84d8d09003ae590107707447d16e7b32000659c19ab7e6062e10e01921065cd8b0bd41aa37fa6347ea231064ac1811f11e3fb6886417b10f10bf66f00dca3305200dca4304cd01a6c40920767b1433ff3fd121dc85429048ac9e0006cc81c59ac18fc6ad67127742f0e953d96da54a05c3601671a075bd80067f8af8ce8bf49d42edbac325cc60127700689d2fb0b50b9001a6f067b41a018305380be2230b523a0019f6066805a41b2c063d86c5a94e843808ac22296736ed6a926f3b20019f506c9c9d4325906012b90ed964805a9836f44253ef96da53a040069720b4c973a0599c0064d419ef065e5ed018a6426063bd7e8b8c1a717e839889ee018f946a0e0975da3b041a3c3241610ad0eb46506c907fb725d4a410edc968043b725201)) (cond (Nat.blt j 19) 0x52888f5dfc7200064b819304c037289410639c1c687f934e8da841837071b9606fc81b2006b881ae00043206046c0b3ea06594e987064903fb6a201479476edc21090418243f53b9113e039c19bf2fa6282e12ec06694182e06585391294db73a06dcf086c12eb06b941a377786fc47b00182f063fd2e49b02c52ec2d0006498f06facf90193f00cb75504032e144117c2b4066dc19205f25604f270ca93812f05f84d858b21768ec17c895af51d9dcc0066f4cd41c3d7ee0075424059d41c6206f99ad41a303e342826510192b0649c18fd063e559d5872e150a4153c2ff065e4f85efeb852904db56945f01885f85fc4c40672070fd0a0bd4197506c8d0e4032e14c10018fe670141b29066a419a7064dd4d13894b01973061d0196f065dc1aef06ac418202e9064cdab1ac01a2b2bf3e7060e818bc060e03fb2e2014b5edfcb8a04a8c193b2bf0fed948053e54bd4ccbbc9801c2a6b72ea1af001bea06de469c6804fc2dd990cb41abb060c82066dc19335304be52c065acba059c8b4cc88d12a0da0af8ffce91ab018702e706bac00b613e66332c06ae801d50841060c018201a506bbc1bb7065bc5b84b81d418f2063b97534cb9742904646672714b8c5e57071d41ae87694b11780974308041868085c0591388ac8186c3a000bc9fd4b4edb21d281235440065e18f4c981ab4060ac18ed (cond (Nat.blt j 20) 0x16774eb5654a72be4f5325061fc1b2c06b90df8b8a0ee90a815b0001a620703899c1aba73d06b802066894b55dd5f5685cac19b40678819a83fc5a55a7065e5484ff418a5001a31069841a2106aacd6e006bec1cbf26606afdcf01ab926206f0cde50a02d0fed1b4dcc1bbd5a806edd5c819fb0658819601f406366436b2bd069cdaf0187633f4ad36106bdc19bd438dc8ea5b0528c006aa41aa306590b6be072f41abf73a06adc1b4d0a7192c8bd12bcda4ea802a0c8416bb7ab06bc81af006b881b2a7f5725066a802ea1801065e568819bdedb853904cc45e5fd76e5d4e4112742172a001b34065bc1965064ec19375a357f06057b57d0edb8680419b706aa4ffcac819a9b85d32b04ab85ed3b041aebfed320905ffd1853dd0e05b56f5c940063071ec18646ae7c60c1f4ccd294193e064d0193257acb96439045ac19b24f56c6a4006ef4193a009864205088fb4be81969065b95cee1728ec12aa001a76686b41c700608556a9060ec183f7881018ad0cb952b4193b064c42932e14ca4157052223606c4f0060981d86b87a0f2f57240ed7764a74710a4001bb8069d1c06fe06062a4196c3ad071b9ffd300543210418a2062a802619181585060ec1c72064a4747f4a0060acbc8b1e57710ee721098430804c80b9cbc819ab060d019e70659d3a98c2e190ca415c1aec068f9e85c8c6 0x452f54ad2fb3333a8227741cba06cd178c1c029019fe2a533f33a2f03731bb06e885a9784006b9c43a706db5722677a701cb906ccc2ac1b77066c819a8065f8197a5e65e206f5be065067ec1aed2a4b85d42b0461ec00d4213041afb0a133c2ed6221321e44214e2005507ddddc1af206da99072d81b300a822d4ed06f8819ee067a819af066a419a5065dc19f85bb06c1f906ba8a8402614d0153acb8520906e17b4ac11e81e71e44be1e663c0101f306ec819bc00eda940424e81f4065c8006af819fe0a2316e419f400db8530419f1481caf06ca41941f01bb7067ac1b63347f0df4506b8c9e8cbee1790ac1fed852904d986b8196e00db973051fd2c0bb4ba01d819bc33113c2e2002066d54d1da81be5429241b3f7ee5b056a065b019a6065b91d8b99898bb0be8ec8007c18032e154176a06f8ce8dda109c706cf4c06cac1b69cb8ea5b07b2e14a4147a4be2e206aecba1fb8eac19a296b543a05884b90006acc19ad066bc1b390c7c9d981aa3201a6106c9c1b73066941974065c94a019e56224bc2e02e6070a4dcded81b3518183c4f056a1a32e332a86b543a055d4ea0006afc1b37181d41b79068ec1a2b0669d5f95f168819e306adc19e7066b419ab0709d6b14b01a330668d4993d90803063e8cfc44ee06ccfb21482417b3001ca106bec1ab527406c8de901b3186ba21a041837))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x172d3f606e901d2207b073e01b72064c41ab406de83a81bb63784eb06f901a3c068e018e572547906aa019f80a0675864a20b04cb8e9802950cc10064300051a8193006df41cef22192886c1863a21b04ca435d4c6012a652b074ecda9fd41ba2102bcdac2c915e95e55e30fed7680419f9d7ecb5a0558c1c0006aac19ef66c069fd7a97b819f9067dd5c95881bc03a5064ec19395ef5f1571068a8df02f8006bec19b8070073b41b670bf074841ba106ca5eb81ac2a88e9c5e060eedff81b7d55380ca0d982b4cb8bc5480db0d5f2060c81bb50689419e83a6317d81a3100db855076e3a96c137f4040cc8599832590e013f42f04350019b37aa06ba4ed419063f0150d01b354f51cbc01ae53ae4a4068a40066c81ce806d881b6a2e113727c96b531a053b81ae30dc961804bb0c9003a9514106b965ed50e81ea43109041b2f3a82ea0688d1f8006b801ce206cf01b6406788436f2763773ef3763ba06b890ad5943370374001aef7c906dd4c2fc4b43222e54f4063901f8284ce8ebdfc81b710b306bf505b40a722e7a2064073841b3b06d8c1af54e506884806ec419e11032753763653753b906b850a95932d50ca4136e372001a7b066fd8f01abd6a206ebc3fb6e201b53c21b053e4bcd0a1aedb542904f825b6d4e8153e369001ae8068a02b01af6256b4280206bb92f8bd819ea601b6e 0x10019fe06a881b24067f41a1da41d3e0b7074d01bae065b44990c81be0064dcf06ef908001d50c0106bb4c06fdc3c0700c9853058dd88dcf59067dc19f523b6e886413b12e45357ac069d41a7100764110418fd068c02e033a82ae09fade46906ee01867001a2f06cb41c4ef03bc6001831060d5ecc1bbe181b40067dc19f6183a81bf106176242b06ee419302035d50e015663f806bb01b2c06ed819af0af074b01ba6065943f81cba3b10f60609c606fe81abc068b019fb067e54060e7fb6e8a41781a6b0b353e2be06ecd93af3b86ee2a943a210a07f708424106b0ee6205fc068ad9068c52c1a57c0a901c73d42606ed0192b0d5883e81bfe623627069a0eb41a32068c018f10f2854ba2b055c96a818be003e0f0d89d7fc1a6200edb840403429c1d2406df81ba60f6265318b42e81a662cbbc54f7067944da5432904ce6e3b6968112d015063c024f40678958819e42880f3074ac962a0698c3b0889cd8ffc1bad0649018f4066902919b19905f11c08b89a11ac183e5a652c22a062f04844c000f20a3074801b7a2480b61cbac1cae072f4884032d954100cb751043912063b419a1074a3f71d4a413665603b4068f5dd8ccd9b99999a03b71da0106ad85dd1ac8a4dd5198aaced549c1821b9dc76a0459c5e8bf99a00381d245ff062dc19bf3b3373001be9067a1c372001a6806784c) (cond (Nat.blt j 24) 0x41db206ee01bb606dfbb2dd52417e006faccc01a765faecb975905dcc2e5c86013bb00fe84504ef16de5f290a8106a9c006e901d26070e118402a151c1076881c2b06ee6a1084241076b01b6200ea845076e3a92c10ae5f1d96ea5b041a6c2a5ae10a81001b7d0748d0e86075f01c2506ecc706cdc1da706dcc1c3d069bc1aaf10c280075ec1da606dc81c2406ec8cf7fb2e1641066f01a6d321ae90a8106cc8828006de41cff481da5075e81baf076bcc075ac1be543600a7547041d77070829d08424106cc41da106cdc1c3f6645f866c06aa41b7d069fc36588601073b1daca06e90182966f6674620698c1a72069c0da8b5eb225ae90a81ea4210907e9084241c87ea4b056bc19b3ecbfa4b05086e82c106ca00201c3706a85d901b7d660069a58f01b755f0069dd9a01a3c075ec1d7006e941da50064315041d6006ee81ce4853ca2b041b2d662060810e4d86e1728ac15b1069a17841d6b06fd018af66f5a93a0c85e42b0400c1a2700cba2304012c06e07591dbc50759c1be606df80215090112206fbc19beca4210906e17292c16ac068b000c1a82e44a01939081abe06aa98dd7958bc1a72069e81923763066b419ab5b912606980f918d58e55c01d304ab47f061cd5ccfb00081a41928074fc2e01bb712727656c06fcc1a24067e819f6718f83fc9e01a773ba5ba120509f13678 (cond (Nat.blt j 25) 0x5185e8ddcc1abd073d01abb6e9381af82e663f001bef075c41aac0a80a606e9402e9094135fd418a106ef81bfc43f00ca4270500754aa06b077b01c750708c1b001d8c841963a42b058e610a81281821963b42b05fc81ab8064d0193206ad81bb700fba43043f6a1a0121b8003f691c1068c41aee2e65e4064ad78ed8f50ac1b63c42b04ae81aaffedca4904006da1fa4187506ec8dcc1c244ff0708218e90ac17f87ea064a81baf0fea868056f81a2b001a7c076067077ac1de006fd41df5072076c41c2b076f81c67071c569074300688819a60648802e909c13f4061fdfadf94fc81bb206fb01bea7a962f62b06aac1ae00e94f90ac177477006ac41bff55fd00c97ea5b052cd5b41aaf06089ef32d790ac106ff19fd9f47c81ab406f801c17dc006ee41d3b07006fbc1ded4765c1db80718580084325041b762419580e6629cb6ea5b041aa406cec506f95ed81aefcb8ea4b065ae10e8163b842a041bf6001bb3074d51c1106fa41db2070ec40604d8901abd0e1181aad00b9753059dd2ab2d7a92c106a95ed80071895d4300fdc97041aad5c1be50778c1dae070dc67b67b2076dc1bbd06eec1aa306e8c77e606fc4cd81a7c62021de893e32cf94006eb81d3007181300fedc5055c9506f8c1de146a2c1dac070d57a803fb648141aada9c1ce806b881aa02403aa1041600290c9417b1 0x41bbe0b0072f81e34078a41c3e078f82ec1dfa071d1b00dba43041834060b81c35062e8706bc81abe06ae9bf9c801c2d06cb436220719d890183e065c99fbfb6902416c18e5060bd8901bf4001ae20bc06af81c3b078901cad141ae672006ce403aea10100eba4305158182a070c41aba6fc06c9d9b003fa914143606ca19d59fdbe41c284730b82f1661322323001abe06e9c2e0f454060a018b406fc41e2d078881c37078dc2d01df3071b4182e4720a9078801ca95e611f66e43706c8d0d4a072ed2b033b20718d4f81c3f863ba2b04182906bc81bee6fb5fe06cd818bf12807090006af02d82e12060981c2b34f0a7470741e2b078801c35078d42c81df1071ac182cedca409059ac1b20077f41ca65e34344321c1cb84a93bd06bac1c2c0603f27b1126532a40b041cbb06ccc1b2f6f806bbd9c81af947d6e296db73a06d4f28ac1133db5e42b041863060fc1be8071f21cf28ac10648007ff062ac1c266ef00cb97705bc01bfd6f806bfc1afb062d99998c8ce8bb761790ac12edb7d853a057c81c315f37fe06f8c043563d5b106be1bb4006fcc1d7906ac02a867fa077ec1be746407b4b007c077c81c7b070a41f41bad7be6f842700fed45050a01aa55b7002a03070c44401d357f806ffd3079077f41df20709c1e270a40778c1c3d097a90c98e96b81af56ea001aad0a70dfdc1bfe))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1072941ea5122079841cbb069e81ea352c0ed079b81cf70ee0b80f80f9066e019b67b66bc076a41ba70dc9538041b62381c7c06b8c18750618edd728ac10fa0fb06dfd777648032e10c175c842a0657210a81b6c843a041b750b60dc7538041e6c0b95208041d6be85fa4b041ca8dc7ea4b04cef6e7a16c152d0db9218041b30b9c742a040066a9ab81b63626683a41e60073a41c7740e06dad9981901fd1dc1a91d4006f983e43a16072801c7c061dce098d81b72060d41a0c070b80070fc1de1341c7f061d819a606f8d80a14fc0bd078f81ce7071d42f81e690ec85380437214e01edcfa8b045073d81b665f94e72c03fb2141071a419f206189b803a036d8860112db210a81001c38076e83c41c78061bc19a119a943813d42d81e37073801c6e0b7079881bf873524d10183f40395da7723a92c106e96c842a050ac0065f9a881b370718c18e8975ca4b058c57632063cc0070cc1db5071cc186a065e8197e313c02c41e32072ec1c690b206fcc1aea06b99cc19981b2f203060e81c6106398bbe5d6e92c162f06ce18c1aa418f1340070c41db30ea078c01e3b06fc41ae872e0b96218041867065dc1ae36634ed0ae072e01c660af23690842410bd76073a06606cf4ddfb63e92c196d842a04006ec81bee0e500b7631041c67071ac01d8c44106fe1888183306100ca42505ce800bf (cond (Nat.blt j 28) 0x106db1ad030739dec81bbf06ef5cd9cb0bc8ea02aceacee617290a813a93b96f7005c01eb6074fc1ced062f818ac0a906fa4bc0016f1700af0f813e07b881eb7073b01eec16907aa01d220054315041ee907ad01d3d3b10662818ec073dc90628877ae481ba243c4a9222a43ca2b044ac5c1316200ea42105ca01baf7780b9cb5fa4b0456f5749d1e06ea9f97ed85a0617710a81001ea7501bb107ab81d3706d801bb9129616014e54b8f1e6001cad078bc5983bc4d507825d50a0107a905981b4e0b90638c1cee67100fdca5041eb707ab01ce107b844f81e7d073dd5a04a41eaa074cc4a92fc03a108811250a94e0da5fe4b041bb50fe8538050ba9068100ea42205cfc02908441382ad9d5dfae5f696c106dc59851e003fb114113f00b85230617b10a816f638c52c521db5ea2b046e0012700edca30598c3801cb407ac81e7d074981a29061a5e952fd2c84ad8cd2d03d6db290e81001c7c078899854e44941e7b074901cb2126070d9ba5ab41d740619fa1ff92c14af00488263f079e41d22072c03d81f52c12b818650a3002dc19aa0f506dec0071e01dfa079dc1d20079c01b290f206df01ba0644c84814d43d81cae1251260f800fa84505b986fedca0907b73e92c16a8421ca0b041b7097dc42a0406ad368d85ea4b04da00077d81c70077c84a510618c02614c81129068079ec1e70 0x1070bc1c2d243881be80eb0b5b6c753a07b23e92c1c8eda4a04037210c167aeda2109043ae14f68ac1c7ed85a040079dc6b81e7b073d46b01f2107bd81d2b07cac6a01ee707585574b07a881e3106fa56c81ef4075f419221a222317e00ea745046a01e6a070981e7f078b10881afb07bb01ba51ae06bfc5c85cc1cb006e9dae41e42f88dc6ea5b05a801bf520a0a300dc76005b885b0a1f4435d7a8ac1101dabdb9ea7b042e4f9adb5d4e81001e741a51a7073b81e7006e841d2407bb41d7607be81eef07c906841ee0074e8e5818fb17b06be56ac5b05b46881e64070802e07f06a003b7214107d07b941b7e07206fbe5f210a81166853ba2b041e780789c1bbfb7c842a0436dc86011c1fc2882941c3507e53b842a041c70b5c842a041cbf009721205216f17007bc01ca40a45710a5db6ea5b04706ec82b08c82b41d27071a58ed50a81001cf1073bee5f616c14a156d005e82e848c1eed07b881cf707bdc5d01eb3074b4d07bd41ebd0739c19747b87a477e060981cb1075ec1bae67e0e7154881d23468061d08bbfa90ca416b97710d5ad5836d7a92c11f7001cbe57b073d01ebd075981ef207391ed41bab0b707ae81971072b81823638542a041cff46413416b00fa545041b7307b901cb0072f859019fb63e96c106706806fa61f710a81001eb8075841cef074dc5cc1e8406e901b70)) (cond (Nat.blt j 30) 0x7fb60ca4106dc4ebc7076c81da4659721a06d9720ec1965d83b041be20b6510804db0eb01be5007e81c6733c334b97ca2b043ad90601649721a0400611f6077dd7ddef018340758c7c81a70077c4cf721768ac1491c4306c8419317b3071b119ffb214a41467007cc1831075a019eb060cdadc1c607b107aa01ab9076907b95a41dae43922a061dc01f2077cc1830074fdee81c6b0edc84806db72128107ab4192c00c87450438419e7073fa14b282c16ed5670145c1cea1ed078e1ecc1dee060ac1d3a1e90619507b500c842504032148413481c60719019274ed0758019e307598182b060bc1c386af7a5fedca3907fb714a41062941d7a1e453f076910bd50f28ac1b6dc54a040350071b4798800c854405eac1de60608c1d321e10b8543804183c1c1a3e076fc9dc85209057910fc32403b26141070e41c29063f81aa27ea074dc19ba075cc18226a61bd3ab5381f9075f401e17ff43443377f079d81aed06a9c1d36066e41d7206085a946f01c2c537767075f323a952811f700624a1bf0778018370984218041a38076e41af8854ca2b041e7a070d81c347afc84da2b07fb210a4143742e77942d0031ba0f900406bd400c1cff4f500207cb00073f41e7f1b607ca41efc5ba074cc1efe076945ec1f3307cc45f06c05981eef075a41b28741946c41b22064a81ea8079cc3bc6ad0ac1e35 (cond (Nat.blt j 31) 0x1462068f9e9dee402610798819e5067840328c9c172e081db5062801cad0c023f065ed8072e0023e0a60a90609018a407b841e3f061f01dab23a063881df91def12f5ee01ca13e0101b780a206ee9ff25f72168157b512e45a53b7edc5a040073882948ec1821078f01879076a08dc18bf077d847b5071f818230784650740665b0072d1fd41ca4065dc4b41cc1ba5f7152816693be57d068da5cf28ac17b043977e0028c1ee906dbbe950ca41074008d8281ff0187c07ae41c71078dc18740768c1f7507a8520789c1c2e06a06506107ca01ef377807ad503c1dab0769c1a2e061d81ca3291811851f1cd55e01a280043102041c27435081ba115ebc1c78001d31234536076b41e7f0779c1de54f1b65da3b041af96e87f1066affb68c241075841a3c5ab001c7e06e841bf97ef4ad974da2b065cf68ac15a7417320a040075078071e81e7843306d9c19a706d8dfade9c4e52a51841c7026b00dc7550715368ac1b6c543a041ba6077941de3b64da3b050d9ca16841bf5008a01c1307b96db21ce8107be41ea67ed061b41eaa071881e2806cbc197d1221336bc66356526509bd50c41de206e8c006e226065f1aec18e00769c1b2e132072ede801c6906cc989c1ced061901d7307d96d8f28ac1077d81bfd46b00b643604b7e24a0064eb20f68ac1c75da2b065d768ac1071dad31d4e813a2 0x100754360400fb0075432040077e003a94941001dac5b1001df100a74240400f700854210400f200754260402a806900a9dcf000768c8880077b1bb400ef375003ac01d50481001de86a8003a801084081001d6b075ec9f81d331bb078841d690789418bc077ad6801df3069e01df9062f9f8818e2073adef41838963ca2b04fd470c0261cc0106f801be47f6060e81cbf4f806e003981ce83ef3e6078c1f8019f7070c42e41c357f5060e41cbe4f712db25d2814a406b070e8c5d08281001d350e246042c5ba069d01a4ff0027707f988e01ce47f25f68ac14764f27bb060d01c30001d622751b2077e01aef060f41e76060a459c1cbe2dd1c1dea077981a6f069b418b537fb71d6417b800b6412051cc19ef731ca0b043b6d06010789ad371ce81009bc1b77066ac5ec1ce8001f2106ba190edb648043b6d8601301c7e060801cb508026b081de006dcc19a717707390026a060c82841ae4060c018b007bb53d01e6b062a01db7266523141dfb076f4262526506ed90f05d80269101e6a062a4183113b06b8c182f062bc1eec4f30629c1db62650c032148c11428002670b2975ca2b041db9060b81f53fc1df70799c18a606b80182c062b01ee94f0062901db343817206ff01bb206df25f214e8143d4653e97aa06985ef000af0ae264077fc2a01dc2841f6df7152815a55a6974ca2b04a3e6)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x403bdb95ca2b0403bb3b700ee8ad403b917400ee01af400eded9728ac100ed418ea00ed01af200ecedd328ac100ec45c003b0874ca2b0403aeb64ca2b0403ac1f7b54ca2b0403aa1f5954ca2b0403a81f31ec00e9c1ae700e9ae4f28ac100e901ae600e8edcf28ac100e845a403a02ef00dfc5ec037e2eb00df654f28ac100decdd8037ab43ca2b040378943ca2b040376843ca2b0403741ad00dc41ab900dc21d2e8ac100dba192e8ac100db06e4e84036b873ba2b0403692b300da210ee8ac100d9950ee8ac1006c41ae000d965f28868100d8e1f28868100d86db28868100cfe5b28868100cee5ae8868100ce4fd4033806b88033763ba21a0401a186b421a04017f06ccc017f542ca0b040332b6ca20a04033084ca20a04032c06cc80178542a30b04017676b005d7b6950a41005cd59c0172070fc0171fa5420904016fea5420904016d0738801690db75480401674a1001cff0ba7438040073fdc84016363900588186d001cfa0ba741804013f733004f9f8402f50dca21804013d0b9421804013b633004e9bfc01390b642180401376f3004d02dd5020100ba837288201004c81d084201004c019084201001ce45b7001d6a638001d6b77c001ce33a2001d69633001d7c4a7001d7b6f4001d7a6f2001fa92ac0048deb80072f9e9c0076987d8007e8568c007691cc000768d6d000fd 0x41e2500cb966048f4a52cfedc859041e7e0e307fb0806ae65ae1d281964ca3b041c3107ef801d04001061d041ec0afedcfa5b0437150601001f74068fc1e3307dc83c81e3a4fd07417f06fe51d52cc1fa40628c280196407cd0006fd8588192712f77706f07cb40101f72068f41dfb078c45bc1f7606fd5c90ca41e76b6dc85a041d65ee152817bb12c064901b1dd01f2a00293d074981d220a81ac065d01e7907fcc1ea9078b01e26077e01e3d06006112f181c2c14252c066e18f1107f95e006ac1df7074841973078f0511c07fc01e2b0e80edb608041e247c3f81841e717f90a1d50d81ea707ab41db40a4e54c58e94f0297a07fa44cc7dc1ead9368ac1064ec40029390a4079d5c078a01ea50f85391f60069c1e21703ec3fc1fec077cde079b9fd999828724330789c1eaa073f4196f074841db10a4d86dc4f41f7c07de0f0f713b60b066cd9c47d13081939064d02977061e09077b56a5599ce81b211ff0759c1dbb063d018fd004981ebb18182d009653505a880194c081964da2b0659768ac1075f16a019291f106fc96ac0639721a0658f68ac1077954f81fe20718d90e5cac1061d000eb9548054b03ae58e01343ad8c60106ed80073bc1961078a85e41de5073cc1a271e7078d198c19a5008b48c50dc02305a8008b96ac022b06380022a6f9008a1efc022bd54ea2b0403be1e6) (cond (Nat.blt j 35) 0x15c1eb40f979d0a0881aef6018f3071a41ff6688943a018ad6dc001846e81ca40a09d9f01faf0c1ef5079b01cb207a8c7c01ea9069e81e6e0fe0d961080428ac76036507ac87f5c0b27f901f0a0959e86e01ca20a0843f81e7112b079cc1c32441ea907a941a7607e941f8615ef84065f026a6067d80781c310a0919e5007aa01a751441b70728428200fd079c01fa407d7bd0c197b07a901ea612a0f745bd803fb6941072e87898c8067b7a6065ddfcc2b8008296d07f9cb6c28216761b4071f81ffd0fa079b4d07a941a7207e841e81ea11270f439bcc1bf4101da0721067c8d818c0029a0a0819d46cc1c7d07ff03e41e6c301ea4069c41fa0079070ac28ac063dc1ea01260f335bc86941fac06cfdea41bef06fcc4079f01cab0c19f162f007310205bfc1ff96ef06fd06b00073dc1da107f880070a028a9063d01b3c071981ea1069b9e98296d07ff59c86c01c7a07fe43d81e6907df41d848c3c0a6ef0ec0b971080401cc400108aa41a8007fe99bc6b41c7707fd83cc1e66079f81a6b07de81cc28a60b96108043b81e790ff0ec19bac1fa15a4628dc975390419e907ef01d7b003079d41e77079e511aa071d01ff766c0ea105841c2207cec1f7f16807a8c8e419e4066c81e730fb1e01e2643840b0419803c6a01c7207fd59a83a036d8420107fc03b41e60069a44f81f7c0699c1e3b (cond (Nat.blt j 36) 0x107eac1fe907aa01e724c1eed50607ab46d01b2a12512a1a807ff450c1f33094fc282f408f82925067b81eb76eb06ab01bfe3662401ed2aa0a7a85fc0079071a81fa307f9c39c4ac1a7e0a0b41eb5fa864390419eb00182e524069e83940079b4e3c1ee807a8c1ee0076071a41ab10b552007bb01fbc0e406a841ceb361101bf96e60cb1741bd4e552307d881ff4063cc3803c01fa41f716a13c06f0dc54380400b307ee81ce907a853f81e6b30d06abc1eea069fccfed4b282c106fd9b8c1cc1fe10a1ac1eb52a372507ff41ee5071906f81fe3fedc659043719060107c8428250a08c282153506cf8186794b873a04197207de03a87908f01ff2fa53209054cb282c106796dc53a04006c06f8421a90639c5d81c610b607ce000f1079881e7806be25b71528122d063002869795a00078fc1e750f406807ae81901af50c29b81bb52c07ff0222b0ee0a3c818419bb07a908a05c82c9e901f340e2070f41f76066e019a6001e7407ac41c3a7fe069a82d52d93d01fe50639038419a507dd40079cc1981eb806206bcc1ca9078f41eb0070e41fb216b126123276079e8752a53d96dc84a041ff90b30e9092d13c81fe3063882fc19a307dcc0066cc89c3a82610c601701ab2001881fb00a0a06ec5c99f41ca50a0904841e74069f4407bd81e6d072cc9c81ea41a21f107aa81a7b079bc2561 0x41ef6065bc1a73069841a2d068efb728c2416396e7201e3c76367f96d854a04283a066a18f4187007095fff65fa96c10a0f41e70b4d973a049e849c0188079887e0282107de41ca2071f81ffb07fc41e3e072c01fb50a5a41f231e30a5e8292907b8428a707cf41ef707ae818780a37a600edb8507b6e8c241064ec19ad07083b614824177826f0a0e828346c1832079d44a41e6b96dc85a049d41976120078d1e9cc9c00819ad002079e800a607fd0b0a5881fea101eb3079f42067e4eac307b881ef826307c06adc288dc4ac800ca07fa42941e347a5002079ec1eee242901ff2067dcea41ee007bd89843b83d86b828c0206f418828c7b81ff7071d01ff106af01ae007bac1ee90658057f21e506c068e819c1d20081cf4288a01ee573522f0a0b419bc002881ff006aec1ee8071cc7b41ff606afc193f1c6f047f106b068e41981eea073d4296f0a3f81eb607f981841ff407ab430a0b802d94d4173722d1f317006ff81af806bf88bc6a81979267002801fee06ae41ee6071c47ac1ff406af4193d146e827ef069068dc1907881ee807f91f7a5066e43d88b07f0007f07fb41ab807b8c1ee507b9c40a5b028fb07acc1fe31ed7829b10a0cc282b0084321043d0207aa41a311fa22a2a206d8419b7066e01a27001f41feb073b88b81ebf0021b406acc2ec1fe20049c1ec1c6c07e941c6e))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x429ba0a5a41f210a0c42a250a2e4287707af81975061b8307ea4fcc1ab2076800072f4183e067b800a1d429fb0a1dc1c3a12b23e1e47a107dfc307aa819eb0a19f6dfa8ec1007882873075e828b5067a9df819eb067e592dc8681db7ea2b0407c1801841a3b07ca152200a7b802615081066cdbb4bec28290a7f4e077a01c3412712623807cdc1ab01e0339067ec1fa566e121076f828630c28b10a1c4286b07ad81be80689c186a07a9019b60db95480419e52e7069cc19bc6fa44075e12507cd4cdc1dbc07c944906f83fc1c3223666c06ab81fa3181de6078b85801a2e144060841823066d01a7212866b0a2ac1cbe0819f507ac019fb63b01b71d0a6fc4901f34336076ec29365240779419af5f8676067cad35d4e8133101b67114b8c1a6f07ac5bd81d2f34196101a1ba0fbb9c874a041aa9065ee5b21d2817fb7f2081a6c6f32819b566a6fc237064e41eae067e83a401e30a1c00250c84112f0db953805ff818210f70728cc6548281068a40453068b41efa1c1fa407ec81fe00a78029a50a4d07c828260a0901ca9072b4182a06bc419b0066e81f2007bf01a31068cc3f6dda010828611418260a1ac1a277f3067d44c1ac0047b6dd4e41075a9baedb61d28100e077e99f01a626a16e900c341f7e07ee829ba07fd87b01e67072d41e631fd0a0801ca30729c2826181aeb06bbc1efa (cond (Nat.blt j 39) 0x4df01a3d269072dc1a30001f674ae263060f41e6e060fc28af06cf0197507ebc0077088e489c1e2916807dc019eb0a2a029eb0a5e81f3213e0c1cef262062b01bfd37a068dc00760780a29c9c85c09c029b907dcc1c829ea0a5e41f31144f4286b089841bfa062c418e20778018f36e606ab01f6f07d9419ea06cd81a3607ca8dec19ae7f54800a7a4297807cc04f0286a0a6e01f720710a2c01e6b0c207ca41b3507d901aab1ef3326790a6a01b75061b000740760a7a0297707cbd7c85a44ec1cee0a5b418b4079c07b56a04bd5a819783790a1e41a397f9172001cd7c45a04e81ced2376ab065d41936224677065dc58419767ba12e7f9001cc1c8283d0a8c428651f8065f81dfc13b26913a0a2b41aa807dac588025d4d010799c1e6d068b819e5620009743005be81d66060ec1ee8b9c854a041f23062bc6001c01b829e20a5c41f290a0e42a2d0a6c41a6a07cdc29fd07ff41fe132b6fd0644028ef07e941f7f07c8818e00eb222284dc4d41f67241df8067881e600779818fe065ac28771c207ea45065e81ee6065f01d640028a416013716f0a2f037b13702300799c8f5fb41a24743a21b0407b0073b5eadfec1a240018fa1ea07ed41fa5065d9fa81978065b41d60065b86c98edc868106880a001a44c41f3f07eac02e5944106acc193007794fd0006712f07cf429a907d8c1aa6 0x107ca01eb40b9541806e7fb56810d0d65f210e81069e5cd41a7a02a10c4241843a21b041a76069a6db550e81172002c00325d1411b82a417c0a1a03d1aa81eab1ba727b9dc84a0418b0009e019fb6b8068b018a507be400ad0a9ac61760a29c1b700a3ec1f240a8c01f751752a317407e945e88b81a7e701a6916f0db909dc1cfe07a881c828e107c82d3214e81008c4186f0a3941ea007a986c42dd0c60196c854a05cc8c9419ab061901a6c13b009c41f700a8e029ff0a2801ffe00b653404287916f16e06be08a01fed169172067f81862061adae819ae066a41d7c069a81efe13900a10200b0a7f02877078b85b1d06ae8025d4c810710028829070a2cc9f85f029e507dfc1f829f60a6941f3d0a1b41ebe07ae82802877073e81ab807dc41b6207cd8217317007dec19f607ad0e9dfa4182107a881eee060881a2b066e800a10a20a307af4287606d841f350a7d429a407cf028745ff176073ec286c0085203041eb8231126974ba3b045e07f828b80a6f01e7b07de16cd5d419f3edc82090419a20a28c1eb0b73c82b04a94e8818220029f00a5fc1f37077801ab207dac2066b49d86dc1c7412222d001dbf06ac41f6a079b428a80a1b88952c41c71589849d44e9f0629c1f2f001e82a23148f01fb522a16416b078b028e90a1d41f7306ac019eefea74290431ff09ab5ef9cfc197c7bd)) (cond (Nat.blt j 41) 0x10699c00f40a2a4292b2a950c824133b063a01b6506da41b675e007ec8193807fb81be506ecc7e01faa2270a3ea5b6d0e811001d0c48186b431a0428a30a4dc8881dbc02950c424106b88018c408106a882934db4ea2b048d000eb2e61fc0a2d802615101064986b90b818bf1f52210a0841fa106cb828271ff1fe1eb12d0a3c41abe081a7f067d50881b240039c29fa06bd773fa968107e9ccb400e50e70e606b8429680feda98041fad2a50a2bc2aa32b90770a9ac180293f064d9e8460a5941b2c0a6bd0b830a3d452e00ab8c1f2007bf01ef82be2b60a2e428b3074f81d3c4280a2f52e01faf601ef606b9828ff06d801eba0a6fdba16b41be41b45403b5d541273246f09881ebf16840c4623c1aa77632eb001fab0a9e41eb42ae0a4d428f507ce82a7b089cc6cc1cba06cd0af028297fb068c01aab26426d068e9bc869428e736c07ca01a61069a806ec06f84aec1d2d1fc0689000e10e207ea5c064c81b2842a77d0a6ac29610fedb7805bb8293a0a9982a330a7881f7a0a2a8ad02a7e0a3c0aecae59b6dc95a046a06d4292d4c28b3074e01d3606df81fa972706b8120a3e41eb46e21ae26e3c41b723807ae858d2c829210b95438046148004310104906a810ec00a298de1cbc18b206ac7617a8ac10a7b41a714ae002e82ec1fa4074cc28ae0a690ab81a76edc8429041a797304ac (cond (Nat.blt j 42) 0x41fe406fb828fd064981f660a5ac1b27063cc1af507bd028e50052c6454281c6107fa01bf12b2076acadc1a7306ae01a3106fcc1d2b0a1982966167072bc1ef354e8800cca0021207be401cca001c28bc0080a4940204ac03fb6881006078b401c2937007075f401828f90052f500512200fdca7040141e6200407a9c00c29a90020a6e000fe0fc602a63101c3407edc78c1d740a2b41c3207ed41bbe1e207fe428e906ee8297d0a0cc1fb0065b81c305eb63e06a94292b0c28ab0a1bc2e01d7807cb819fe073e02933134071f3a94c824136e1fc07b841ff4069bc00fc0960a9841c3207ed47841d720a2ac1c3007ecc1bbc07fdc78028e706ee0297b065b18f029295e907eb81c2e1caac506ae81f2c07280b942a000f90fb18aa9506bd4297c58af89c0506eec6fc1ff60aaf028e6075c41bb707eb4206dfd7a0196b009b830a29c5d4bd81aa1ea541090400f61e707aa01fef069a8008a982aa144282e07fd01fae223224075b428a40a1a028a6074fc1d712262ef13a2a966022c0a4c000f40f50f6401af00a5dd107ef41bf41e426b0946ff06ea01b7a2ee0eb065982aeb2f02680a48c1de06360a4f41ff123a06ed81fad003d43cc8fc28aa2ac0a4b0b06ec41b7d06de41fe407e9c7a019650828ac6276295e9067dc1fac0a3e01bb507fc17889a57a09c17a8bec28a81b307ae41fec 0x100308283c0033c1ba2003068070ac00c5b0182700407ff4010a4edb69d281003441c7600329de4008906998006865f06531a74d165243405cc1aa70ff0709ee76a1a8113d066d18c4008283e00407088015706ee40102a7100407fd8011e076e0018c005401c6c0042bc0032e00020ab8006d26840a5c4296f079f830a3941abffa7410904020767f064a8bd402d85fe9d0ca410a2941ee22e32e208decaa41800071a41c2f07fb0011254c8cacc1dac081c60))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1452 : CC8.value h 1452 = h 5 10 12 := CC8.value_turn h 5 10 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1452]
      cases h 1 2 5 <;> cases h 5 10 12 <;> decide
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
