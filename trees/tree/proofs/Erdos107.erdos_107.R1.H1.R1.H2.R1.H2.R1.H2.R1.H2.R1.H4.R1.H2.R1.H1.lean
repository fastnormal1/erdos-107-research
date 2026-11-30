import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,true)],[(293,true)],[(3038,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4012e095210804012c075210804012a06521080401380632108040136053210804013404321080401403fb710100800fedb404012d1803b72d41004ac0372e9c100000033c100edb8604012600dcb8704012400dcb850400bb00da8750400b900da8730400aa0b700a98720400819800a70b400a9870040440326180100f00a98600403c0325d901001d00361d881001c802e1d901001c002e1d881001b802e1d801001b002a1d801001a81d40261d901001a01cc0261d88101900da8550405c036a14c101500da851040580369d54101400da7510404802e9d54101000ba7510403802a5d5c1001e40361d4c1001dc02e1d541001d402e1d4c1001cc02e1d441001c419802a1d54100220006e06300a87530401c02e1954100600b765104010029d9441002140065000000f04021d950100188021d944101500a87470404c02a1d14101100a8743040000001f040261d101001c402995001001bc02595101013008753704006b00654360400690065434040000008f0402a1c94100a008752704020021d4941006008752304078019509010000001fc10087515040640195058100a00a52100402001d48481006007521004010019484010000002fc100542130403c028c848100d00a32100402c018c848100900432140401c010c848100000017c1006540404000000af04000027c1 0x43ee5da01006ac3ae5da01006a432e5da01007b83fa1da01007b03f61da01007a83b61da01007a03b21da01007983721da01007903ae1da010078836e1da010078032e1da01006f87a43e61da01006f079c3a61da01006e87943261da01006e078c2e61da01004b83fb6d601004b03b6e1601004943b725201004a03b6e5201004983b6e1201004903b6d9201006a86d4261d9201004803b6d52010088c32d95201003dc3b720e01003e83b6d8e01006806ac261d8e01003d83b6d0e010069c261d0e01004c426190e01007d42d950e01007cc25950e01005d05fc261d8a01005f4261d0a01005c05ec261d8601005e4261d06010048c261906010079c25950601005cc261cc601003f42618c601007841950c601005b4261c8601003dc26188601006b82e948601006b02e148601006a826148601006a02dd486010069825d48601006902d9486010068825948601006b419508601006b82e0c8601006b02dcc8601006a825cc8601006a02d8c860100698258c8601006902d4c860100688294c860100680254c8601005f81d4c8601005f0194c8601005e8250c8601005e0210c8601005d81d0c8601005d0190c8601005c8150c8601003c03ec261d8201003e4261d02010028c26190201002842618c201005941950c2010058c19508201003bc261c4201001e426184201004f419504201) (cond (Nat.blt j 3) 0x136f364a8754290400f8fdba3290403a7dcba3290403a5dcb83290400f1dca732904033ada8732904037fdcb632904037ddcb53290400e9dca53290400e8dba53290402ebfa853290402e9da8532904033732ca8753290400e0dba4329040328a874329040165d764329040163b764329040161a76432904026ca9543290402b9a8543290403272fcda875190400b0dba74190400aedba54190403212f6a87541904033bdcba3190402fd87543190400a6fdba219040335dcba219040333dcb82190400a0dba421904032ffdcba0904032ddcba50904032bdcba409040078dba54090402eb2e0a875409040325dcba309040072fdba209040321dcba2090402b8da8720904006cdba520904026fda852090402bd2b2a875209040066dba42090402aea874209040267a8542090407f728c824101edba32090402a6a87320904023fa853209040636e94424100aaca82a1d44241009faa1d04241012dba310904027aa873109040233a853109040336e884241009d2a1c84241006b43fb72601006c03fb6e6010150feba98040086a40486ac3b6ea6010100fcba98040383b2ea601006943fb6e2010068c3fb6de01006843fb6da01005e83b725a01005f43b6e5a010000001bc10cba9680401730edc8680401760edb8680401740edb7680401b30fe97680401b10fc97680401af0ec97680401ad 0x4042f854a20b04042d853a20b0402e9761a20b040429851a20b04036576a430a04036376a410a04036176a310a0402af631750b0402ad631720b0402ab637540a0402b9617540a0402b7617430a04027b647520a0402b3617520a0402b1617420a0402af617320a04027d637410a040271647310a04026f647210a040466435210a04023d473dcb98590403e8feda7590403e646fdcba75904046ddcb975904042f46bdcb875904042d422fda875904042b420eda87590404293fe1b3dca87590404273fc1b2dba87590403b7461dcba65904043fdcb96590403bc43ddcb865904043bfdcba49040439dcba5490403ae1a6dba75490403f9dc875490403f73ecda875490401a0fdba53904042fdcba53904042ddcb75390403a217adba75390403eddc875390403ebdb875390403e93beda875390401eddb98439040170dba74390403b8da874390401f5db7643904016adba54390403bd3b2a8754390403f7fdcba29040164fdba5290403f3dcba5290403f1dcb7529040366fda7529040364eda752904036213adba75290403aded875290403abdc875290403a9db875290403a737cfa875290403a537aea875290403a3378da8752904012cfdba4290403bbdcba4290403b9dcb8429040126dba742904036eda874290403b3dcb54290400ffdca54290400fedba5429040321da85429040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1016a21e950e8100fbdda950e81015dd9261ce81017a72df68ac10179f2d768ac1016a61d768ac10178f2cf68ac1015eaa1f54ac1016ff2d354ac1016f72eb50ac1015d2a1f50ac1016e72d750ac100c9ae9750ac1014a6a1750ac100c8ae974cac100bff28f4cac1015ce1d6e8ac100ebdd8ee8ac1015be1d6ccac10158a1d294ac1015821ce94ac1015a54fa1d690ac1014f21ce90ac1013d614e90ac10158d4e21d68cac1014da1d28cac1013be1528cac1014ca1e950a8100dbd90dd4ac100ddd8dd50a8100b8ae93486c100b82e8f486c1015c2e74c868100dfddae88681014f21ad48681014e8deddad48681015a0de5dacc8681014a53fa1d6886c10138a196886c1013ea1d2886c100cddd92886c1012c6152886c1013d21ce886c100cedd8e886c1012ae14e886c100d9dda95068100d95da94c681013aa1e90c68100d85da90c681013f939a1e948681013f21a948681013e8cedda948681013e212948681013d9d2948681013d20e948681013c9ce948681013c10e948681013fa1a8c8681013f0cb5da8c8681013e9d28c8681013a10e14868100bb590dd46c100bd58dd5068100ba591d4c68101380b9d91d48681012f8bbd8dd48681012f10dd4868100bad8dd08681013a0afd91cc8681012d90d948681011f21ca942c1010d614a902c1010ce14a8c2c1012851da1d6882c1 0x100afd3b6e7b2a28100afd3a727aea281013a5bff2e76a2c101bf72f6a1a8101bef2f69da81019e9be72f61da81019e32761da81019dae761da81012de63fb5681012d663fb1681012ce63f2d681012d7263b56c10198b69fb56c101ab721fb56c101aaee1fb56c101aa59faa1fb56c1016dd2a663b71681016eb23b6d681016e129663b6d681016da5fb6d681016d19fe1fb6d681011fe63b2d681011f663b69681019e59baa1f6d6c101acf2e3696c1011e7263696c101abf2df696c1019c721f696c1019bee1f696c101aa72db696c10189ae1b696c101896ddb696c1011ae632e9681019961f2e9681017fddb2e9681018daa1ff52c1019ef72fe92c1010fe63b55281019df2e3692c1010fee63692c1019cf2df692c1018aaa1f692c1019bf2d7692c1018c61d7692c1019af2eb552c1019a72e3552c1010c6e63552c1019972df552c100ecae9f552c1017eaa1f552c1018ff2db552c1007e65b2a1281017fe1d6e92c1007de5aea12810108662e95281010b5dae95281017dd7b21d6a12c1018c72df68ec1018bf2d768ec1017c61d768ec10108dd9368ec1018a72e354ec101782a1f54ec100dd2e9754ec10179e1d72cec1017961d6e8ec1015fdd96e8ec100fd5d92e8ec1006e592ea0e8100feddae94e8100fe5dad50e81016ba1d294ec100fadd9294ec1013d262950e81) (cond (Nat.blt j 7) 0x10e90fea868043f2dda010fcb738058836a190e416e91a300b8737040214c981663da54329041c50a18981cb69084241cbaed4b060ee90a81011b9df17c07d8da83fb6a6010feda6804fc0b899d0ea93fcdb8185b0fcb9680402ea58010fcb948054f5480c0670695fded54209047701942f001d50c013f75af96b543a065ed50e813f30963108057f8c5d082814255bf00f98ad91898c98c36a590e413a5256dfb550424100754100404f13603e22b20ba6418056d4ded88ee1b552c1a96d54b044f43f2e1a010964108056bd684cc5c2b14a109643180590e14ac1a64d53b05883b54c824194b873a0505cc82813f501688c881d81b01a96f1ac8ed8dc02c3b6148241257dcbc4b3ff33530d621144cd68d5e401d0c8412a83f20643108056acc5d4828100ec58d56dc6eca2cc34f8d784057c63e0fecb68043fb2e6012fa06e5b43ae3683264721b80076521058c56dd7bc03fb69012e8096520804bf4fd4cad3dc2e5902016192614e810a35f51bb550ca4100ed5450426150e01ed4210904edd6d403a42741241220b64108055d505d482810149fb27ea2c10149727fb628101496e7fb2281013ffa7f72281013ff27fae281013efa7f6e281013e7a7f2e281013eee7faa281013d7a7f6a28100bafb3eea281013d72e7b62c1013cf2e7aa2c1018813bf27b6e281013b727b6a281 0x5309754280459d59c0150c8410ed4ecec9732905925d4e810cb643806db5d5281b6d874a075d7a8ac14ea0b74308042dd0c6013e26ffa884241097310804bc0be98e5d4681b6d873a0432d8c6010038c2f55e15e96941802916e84f01cc1916254e0ab11b01849b1191d881ac1e13a1181f91ad92fa5add4e81101bc2d8309754380533ba0700a92f60128c7859fc502e5b692c196b754a07b690864147f67b015c82ec2d41f8edb9432905a07b06a39b5785b967333b2b13dfdb9754905989aa8f16e5b552c10e086a543a04fb0696ba53a04abd9fc063e0096436042a19f41f0ab618e94ac1eda5429050b7b69482410ba5438050c5482c1015942b82a01bdeb9da86a04e5ac6a815998cb36e5d4e41458bd9f7b694ca41864a53b04064a6e45600a90a30fcb91804a9c1ad9f6e5368ec100da32705556a6a13f76c19f6e590e416a23fa00fcb94055ed4e49cf725d4a414204243025d5060130a47d2b1341d40443fb6a2015370a007a0610f973906357f56400ed7550403b695411210fed76806e5f696c1b96da5b06e7695281163b9da76a058c9dd97f97c8e2ec3f6222151f86f1ad19bbb68c82411e52dd4e812a647206a415320a0400964308041a0db550e886c1eda210904052f0716fa47c4203ba3787aa6a46282f06620750feda48057f57cd1a488ce0f9cb7ed5b072ebb56c1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x439003c2b41a07ed8732905bd45b85a19b5895d7270e373f1c18ab0f30f1475634365176549d57ed8742905b80fc02d90c6011690984318047169843a52b042e804740a7062385a458d9a188187220be73a00543270418a5203b42f83acf9d1bd8b9cb6e5f54ec197ba53a044f53850dddccea46dc1c6db6a12813ac085b4584c38073d73bed87439052b9b902610420113b011b05844ed9817e106fa0b67320e60b7b97d85b0418776ed3bf3e177346762462600db871059886d19b803f6a10100fd855041e81a0032ea1010780712b57351ccc4aec1879fd5432906e5f552c174025d0d01097421804bf42a0036949410a90716cda8046b0a5da5fe4b05b99bd3f9084241da5e42b04007013212c5e95f45f85a74bf2fb4bb6612d04b77ad1ab0b638a4f54a726d06181cedbc41835767eda420907fa908241a84210905c888a35d7a92c1639842a054a0014c80c1b6d753a042d8c820101d996f819d7ad2c98e32ffb62814ad17f0fec9680449c4856f868032e592010cb963805e802a45e90b32ff6a2814b1cbfea8a0588b6e5d4a412f15775e65e80622103c70fe393b74da2b076dd0ca4109743080425d0c6013f7070fda210905732633061968007b0097544045c1991cd9bd8d4f66eeb65da3b0768fa8ac10a248290c8825d04201649751a04c9032d906012c00c975480401d50981 0x440074312061a90c6817647ea5aa4ae00743d7efd5431090550f486c1006310207fb4842417e5ca5ed2b04fe804e17f36ef0f440a13738186356506176f43743573f739da86329045b0877e7b000964340462c3f86f36d50ca41272ffb56811e396cb54a05aa02af25fb56c1012e891300ed1da53e42e7321667aaa86d54b05d9c3fb69601060ea5f2e96812771ab00ed85505a886f004b566c104ad6d418e37370e8cbfedaa041b9ae095387bc7e8662568ba5ed4b05d9c6cc04b20e51a71a16a663e66d4ae076062f9ee9d810a1cd04b03bdcc019cc19be856b606c0a00a40726f61f952c137b3253230f70f072d521cbafe5b047dbf95082410e116d2073ef012b868c5f5a898e81c9cf03ac8007543205bd449c49508dcac18b972f7b54a9664668b87d42b047db87429046a46adcfc1a43bc5925ee952812fe2fc0e9726287c05a13e82f0260c4201b6da83a04fa0063317c17667b06b7351210ff3fb6ff4a363e66231aac33731a416cb87d54b04a8846f86ee0a61773fe5ca17845c885e520eb01295aa5a17a1746796310697330ef76b0ff0f00fd3f96fd4a163c660775db86439043c0032e190100da8620432ea1a010ea0a10fed868041c1164ba53a06d9354ec12f64ee16adb8732904ee4f01117116b67062806072a0e67620f60e73f06f44780af06a2440ddb0bd03a02e590601) (cond (Nat.blt j 11) 0x65d728ec100a741105299be5ab8fb86f003b4c94122307996cba4a050a806ea063c81e49f5cb4036e94c152c56c299b96a1fe97f8029d48c14ab7af1a3864b53b043b6a1a0127b6fb1ad13506037d64ba73a051d9ec2e1f54ec13ef7377ed36d0e27e96f2832a50b0472201fa014c54bc036ea0016305b456e064f9291fd9ec9ea0192a5cc00cba55055fd7d4a7b94ff1dffdff5fe46ec2b15cd37a5186dc8983b2e5201343b2e1a0142592d4ec15241f41f95ee3681fafd5320904006a62a064e1eb0eb15a1fc16b91f950cd988b4e887c80069629064ddeac1923415e447b34f93ab5ad3f50d6dc7e9dc575eb4a155e947c87ecccc7f08fed5209046c00067525627064d5ea41921395dc02a148417b04f600cba53053e549cfbd6a51ede8c021d0901326fed5429046ac7e83b2e5a011b9105865a950e81375146f9df441bffd542090404fd4395a347577d0ba3fb2bf56c10eca868043b29da01750d1ee9ffa5ae9ce814e15bb01aad3e9a57e46e7724707785387e000dba55042cc32ea12010786fc137a86d53b0468dffed532905f989cb6a10ca410b06035a311b8db848dc887aebf56c10018e073b07e46b013c93c15d9199da81c9a46877013117e7e2d543209042b03b2ea2015f0063f9dc8ee819220074325042b65f2e928197cb54a065f2952815beecbfd5b043fb2a201 0x5dc85f447f609ea81ad8b04c9498182a2a02a1018a7721cca41524060a09f89fc05ab1657afdb87419061f2e92810667a5016a02c432ea0e0100a84310440cba73805d00a743104fe94d1fb15c9299ca805fb6a50b100a87410405a157f1210b217f0074102055a029d042010b40b2061fc18796714b11bedb54319042cbfb2d4a41cb5ed2b042cc2517d0df02d800bb52b52d56946b0b901cadfb95e82e81a818c18aa061a07007641105fbdfc419643e75bb4d98d6b56ad8443b2e9e01060f84c8ad9381299df1d9802e8c8c16ebdb87439047d88f94a05d0a974cb3b0519470b301c94192d5740b40619018a406400a754305c007541205a12c0f27761c7a8ac0306081399fa86f98f169018385ae5aa2a04d473c5d2c25d7b4ec14216b75c9d02bc8e51845015c019290b012a7740a10618018a0697a10d17b90910a16f9121bd954743e07e8298e9b90b1f0238111802bb2cfb4ac1964cb3b04eb84f5da8b00951cc44f169ca76901bf55b019250ac060f14126770061f01d018f600db7510495578d0bd7a4035d48c13fe5b82c32e9da012a500ed52505bb8d46c3b80a67e000ba535058c50ddaec01d4c90186cba4a04795ca48b55fcc761134ecfdb8a0406f45630a3060ccb0e3061ccc7f14b77bb1af62d3a1feda53904182800ed535049fd5e5cbc32e9c6010cba74807725d4e41)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x17e7017e04e139019ee06381b881a24061e81920061d99a05e04a5290e2b52376ac063d818acfed4209076d084241fd421090458c02d0c941ba5fd4b04cd431e21cca61f2d0a817ee025b294e8196cb43a07297b52c1ecbfd4b043fb29e01008718ed6e5dc422a85614f56630a3017a9dec4a8010c4081005431504015040c17635350b05c9d82dcc940150c8c16b000543250419f70043100056c83b049dbb98d05f9fa18c9672a126290c8263c6621e707c57814192e1b37a80a111f8005e3066b85f5f9c58d4e41861222126146846ec6804e59bc8a87c8290a80029cc4410c192c1b17a607fdc8742905ef405e01200f11250c1952c83f805bf5bd0ff13f535060f47f968418e17ad0f00f40f20f36b10630640f80f61ae0fd2260f927c3bf96cba3a041d92c15c805bd065d819a813d0a74f74f5477533075062fc183b00ba74504ef03e56807ec3b03ddca16883d11f01838016ec1935065d0189df08245d5efc3902ac1a418b1060c4182d0608c01d500812ab005410105ccc19e30cba2180516aa07407f77c0828859039807680f70a01dbf5894bd4ae8b1a66357b307401d9c19305b60f6136066f819e6060ea1a950a810679dc776a964329040261908116d7b70a30bb07c00641020418b44eafeda5290402e949416f600ba523057f4bb5df4f0074214049fc76a006a075 0x56e818e206512d2f31343a82bc2ec0eda848044bc5883b2dda011ee57a2a51700087433041963063fc396b743a045f50f85ec07f0067e15e598402e9d80106099dd04a01a6a06381f1272ed12e3a2060c81e829d0c60126a17506890036dd141062e07a13e079c2e10c60108acd09449c5ad5cd884193d005e818f4069b04e04cd0d10cad0f54ac1060f65ee90e810cb431806e1f54ac1432a50b052e5fed7ee1ad08681064d80067b05cc3f41a3f062d5da56cd89cddc182751c9dd0e94ac11601c6f84c5fc6e76a12812b90cb9418044a5065c82811c07bf0679c5b83e01a3a062c1590192e3d3e96883dcaf43f8dc8182206a06980a2f607d0af622764064c02855b16b9598bfc2e9d0e0196ba74a043e13a1691fad7f8a9018a82fe56e2ffb9da73a0449032e4c601b97d52b04c65c828101ee080f02b66771030064316055e9c819f82f800702ed00591ed58919d06f81828143b4acc3d01d0d89fc9da9f6ee12c689ac367c0bc6fe5345382ed25bd81aa1d2d4ec11361fb00589ecdda03609a5e068d0010840810ea2b00f107133f66f0736711293244ed061dcba9bd5f0018f20a7668017fdec04fc036e91417645e006480187c66e17e12f4aa1264ea6f0067d04dc18e66e886a531a0462642f0db53109048ec18786b000ba5430418f9767152ec5a72d7b52c1062d0cf25f2d4e81) (cond (Nat.blt j 15) 0x59cc187711ab45d5ee45ccb893dd5b5ccc02ea188116e063f81ab4061a0be89806807f48f818a6061851f0cf42e10860133e70cfc06a0096e8b069e0196877033a063a02848803904e16e1ee9ab019a263c001a3867f060c06fd9f4a069dc196776f3390639c1a6a769202805a0029d49c10ee6ee52a0eda438046b87f4700dba47044066917c818fa2bb7307a0065e819300668029829c2a01fb29fb52c1a7cb42a046c42b80101a7106585d8c02950c010cba43805bbd4d44bdea53b4192b72b0018271b6676063a81dc4fcc9459820e66e60e76e40730703b42300725ec061e83f9bb9bd03bc4b9da1681dc1ff018e06641322f8060e84f5bc89941872133001826068b99d41d84f8c904fc217e2211a3542e40060941a2a068b59d06d019d6a8197413e5ea201d44f4c8c590ee018680b006a999a0771a520a058d506148281375065d02ea106010639d6a61ae9c6811fc52a13c060d88b8ba05b87ac8b01874060bd1aa5ae10e8154cb0ad807ff068901a2706106f13853a00a8523044d8bf04f425b93363db01ff41a251ac66c062f01b42a0916a4647a21365e2063a84d4bec4f0ec01860069f82ea10e011792d494d0076421048a16b82d9086012254a1ae90e8146c0609c1922060b89ea5ae90e815231e206494c9018e3061acc9518610a942c163b842a0407f5067f55f9998712e 0x6d8f68ac1316520a04cc8007600a72030486b633000183f060ada8c462994b853a04250c42016b114cb400b85318059ada8cf8505d4c28100187b4192e14e81b6da53a04192d0018e82e4062ccbecba0006d068e81c48cc183d00a954305bb90d832e5520106394584cdc4b1f84f8cee8e062c0b94db425d4c6010cb9428040250c8411bfb688241b95da2b06e4f68ac1319520a0438400632296e542d139531a20b059bae7694e81319750a042f40063065cd6c58f4cfceb818a496ba54a04075e2231c19353b4064ac1a3b0eda768046b83b695201da7432905d91ae9e88036948c15ab6371ed064ecec4ea07acec82d139418271b8065a5abd0d46f8abbb2ff6ac101aedb1fd5c7840295090106bb93a0261086014e932106a91ebe1ee9528100874270418bd10695cf4795d9d2ec19e12642770b74218046d87d08bd0d87d818ac1f73f2b7ca54a041d80069b14063e901f600764310538c187d2fb00a854305ac0490fe0fe9192df6952810629caee5ee152810cb743804af4afadb69528100974320518d9f418f10cb943804193a060d8ca9fe0186d2f506f36b63b751a058edc86815aa526feda219040101a633400c1a6100a652704014192d004068b800c1a3d00ba655040060d01a3c068e5a8c78c5b0e069ec196b77333d063ac1a6c145b5753d06abd7e4192d064941921)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x12ab579064cc6ec2e4b3b11a6060ec2c01b7d5770b100843210460d9a018780e05e84b4066a026e80660690668800e70e32a91b9577064c42dc55e74b306da1d952b5037100388398aa0eb86e15d819300b61018b23af29d912b1ad819b286ba54a04192d4ff065ac18254f708d0bd064999cc42909000e40e02a606dd019e86b41b6574064b82d027624aa5e4352c0db80067c5af53e42d400be2a41b473666e863a21b052ac02e18c0136a066902cc07610bb2a10bf3a717c060c43802ea192010649829019a807e73c1b04a44a64f8064d0197e065913c019e806cf41f018aa680150c4c13a658d9c2c019a1182d41cd8f59ac5063f81f25ae14e813e03fb437510a058ee146816ea00192f32f3b71c2b800b80ab065f018a43a03a156806488192e00db971056de5d768ac1b75da2b0419310cb7538056c030aa439751a04fc82a0da4ec418f4002c81a7b2740630640ba5408041b38062bc5ec400872110418bafed8219046002b8192400b97230592dc8681439721a04fd42801a8ea418ec002a8dc81a326fab95d82b04eb418ea068009a99e1aa190e086c1627060e41fd90ee0ac11c196001c9c28429499c1ac196f06517772346b063ec18c18710a6063b52fc192b4b746d06594197d36d1627f7540190c8c14cdbc18c193a2990ee8ac1975ba2b0650ee8ac1064ed42455ed9768ac1 0x13ac0600fec868065b2952815354a394c873a052a0cf801371330610f90790fe06fad794d90772d6a5068c52ad28802a191410f52e44fc4f6066b0032e58812b632e3a64cdd43ebfb2e8a41066e929ff6948241873ba2b0529c1a30004c5b0f30733f91ee0628d78418374f70819fd47c06d0f0065e4ac818313c19b70019f62f2060d93d81b38fed75290401d94c41062a818a6642ac3bc182420032dd901061cf2fb5da810608002d94c014a40ecb538041b60ecfda8a04032e1501066981ae90609800628c3a0182d098f429419ad0c5003fc498182c4ec4e67fc241a206fa06a8018ea0ab182b8385d80ca81a260ecb648061ae94e81cbeda8a0432e19201003e848418b135dbe52e94e811b694c424176b00032e50812720fec9480438400f82bd3fc94ba73a05fba9cf486c113a2b9cbaed2b0400f30f02b90f7641ae53bf1b4061a569c19615a577576b1e94bd0e7065b4f3243a6061b42d419ef0638c29c1873a864329041cc294795380fd41a70067c019ac6ea34029c84c1763242ac03b689412b41c1e81b2a5267e8065e94b819ac4b284ba53a042b81edcfedcf486c10ec964806532dce81c9da76a0419a3018901b81974076520072001920066b4036e88c164ba21a041ac19a507306c06d06e37f00ab1cf818664b4066a819c187a0e206806a066901c81ac1b01b4df800e50e9) (cond (Nat.blt j 19) 0x7aebf52c100680d8818a606e81106bc81a26385a52c5891ff05942062e14855d043205783f100d84d5f3068941921070bc1aa36a9062941b2906bfc1ab522b4b14b287ba42a0407ff17d0628c1b7d381aef0688cb1664ae069fd7c4bc0dd4029508c1062c369508241062944da43109052ea1ee90e81069dc0068f8ce8183806b061f9dc01b2206de0194c42014b696c543a048a7153b4ac1a53d21b04cd007f5170061e41b73101ae57f1060ccb981b36068f4c8d2bc4db6e10ca414a32b60ecb84804a005b0cc9fc01a367f2060c01ab806381fb0182200dca8004b88985d941a6913d47d24db818353710699ca80ba042e5204d369504241552e15a93b25b21d2815653be001a3e068c85b04e8183206990b95ae81ab8060b01ab4062f13981aa07627e608dd12d8b7f21bf06d4bb4018b04bc0019f97e596b874a053a002e614c17bb14ba80068e85905a1cf81a620a4066c01b2712f06ff04a93881a7a4b9066f8d84ea0a060a1f90187806ac04b41a60068c818b8762481aba06ad11d8b8772190e41567cb6ed5b04d3e85620f336acb8ed5b0418af2419eb0938cd53d3b600325906014ad00964120727aa1a814b10ec941804d989004fcc85cd41a3907b0669c484ab53fdd06794032e18811277fc068d81a2806a99ce0806ac01aaa42c062a3694c8241fda53290403694cc11202e8 0x450639dee418a106f852a53f53fd3f819c1aab06bf548018f1064954841abf0078031018f806399ee01ae006f801c41b32069981b81846a4cd93c61ad50e81560063c57ac006180fe9c00dfc1af30638c1b6706ef41ba2064fc1c6d06b854553bc1b81b2f061bc806a9db9c9ad8941b3d26953d72d06bf419a3061f41b25064b41aed4c1837068fc552eecbfa8b041e13bc1a3212197ba42a0429c325c820142b3a2006e4186b72906be4193b071a41abd6e3062fc1b6306bbc99c187906c84192906ba4b0d557b068b4183133a0fe47bb8eca5a0419220018bd06edc1a01b29061a50dd50a8106a801938071981aba6e006d801aec2645fe214f01a265e606decd00db547049883b2d0a01313980290c94172306bcc197906b8c032e904197ca42a047b42e5c8201331060a00371062d41b39064c41c3f06acdae41ae500d421304db818606fe06bb0186e06bd818fe06af949d49818200609adb214e8106ae419ffc85ed2b054d80068e46ac1ae1062c41b3506eac1b70064b41c3b06abe1f550a8100da547052edacc8dde841aa9061a41af106ae4032e6141068b892cbf9484032e90c1cbafd4b0428fb2bf52c1537063be5fb29681067c001a3062a41ba3501af5068a5116c4b45f7627064941c3306a9dab41ab306cb4dbd79419f3067c53e549159d68418bb53106ae52d48c432e90a01)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x548c70c96318041a67069d97916b3b3f6e681065cff6e14a4116900192573906806aa40062908881af243e159981aa8069841aa063c5e0069c91cf25f696c136006cc52e1d85aac192900f887f08818071e81b6a06bc0bc978040cba538065b2e96816620e346f069f03d801fd3bf547e4bbc3ec1aa3070bd3950071dc1b67101b33201937295f81927db8542906152e8ac10698c19bf066ac490182528183723606ddc01f648ef111fa2ec0f806a816e8da01cae071fc1b7a06e994b1ce81ca87f206bf81afa07d863a42b07fb2e924152b06ce11a4a9039294f50ac14b9007d8ee0e1f22e80f4069f16d92f89071c01b60065a14c81ae006cb01930fda542904029508411b9063f91957a063ec874ba2b041a3b0668c3f1ddc222e06dbc1af3060f5f9429803b406bd01b70a43d21b050e8842813b00061ef3b10bb4b706c941d40369514106bc01c687ea074210804207752c4af07807a0793ad001cd4b01d01aea002069840096c003ab06fa418ef0619c1e81b3b30d06484a102893e8036950c10b8543804d9c28c01c186e06ef892818fe071e818ec06f981dc1ab206ce01af6227081838060f959c1a3a4f75a81280b03b07e03a206ac06c818f61b10079482418eb06bcc6061b41bbd22600cb7550418f6071e01be407506ac01b36068e8d9444f51a31260964218076a190a41007844 0x106ef419e55af06cf54ec1981cf6068fdecc197d4d4a801d509011f1fc975290402150841068d01a2013d17900fec9605fcc1abb67797eda5a04190706bd1aa01ab60c1bea06db818b806181506882c1009a90b802ea180106db41be9073946ac2b4a99b841f0742b0f55aab53d21b065b2d4e81009a01ca05306c1be6843a20b042dd50e0167c06da018ee678065c81c3e0a027a06ac018707ee060e16950c6882c1317540a06df690e810cb7318040423067fc197b6eb074881ce606ddc1c3706b9c806fb55cc906aac32d882014a96ae15ae13d81abc06e80b27eb6d842a041b23008f81c760760744200757dd072e01ba8066c15e81b28526441b60069f59c81b6a5bf072f584af5fc5fe67c678070d81ae406aa06a10068a9df8196851ab0e4f50c975380419fb0679419774f5b75da4b0725f692c1073f01be1073801bbb06dc41ab71a80065200041a3a06f981a2afa4210905aac325882010097414041a614a0ed8fa4b065add0a810097210041a750cb921806e7610a810019cfcc5f14b65d6e92c1228069c487b826406088b008bc1c670653f1661069b93dc02a151c1072a01b7806cc01cbc06ee01b3e06cf0182652a38036dd541201a6e0c97218055a45c5dc3fb690a4167997b842a048f91ce10e886c106cfc886d5368ac101d201a6663b06ccc6072841b710f4141b377ff) (cond (Nat.blt j 23) 0x10e15eb1b5863b42b054ca902c106336206fd81b2296cb73a05af6d4f50ac106c7e0060c0182e06bf81c38b73d42b0418fb001c6a0ea081801d6006ed81be206e882cc1d5d782c46c01941b3806bf84d5f0bb001c694730e97c1be1070ec1ba10b207471d072842c020a75e31af0646bf06f9c406bf58c82dde17e001c680e8781be0070e81d3e06e802c41cdb701ca00af186b818dafb2fb6928197cb85a041afa0e97218058ba5f2d0a81645e4e0b23c1be200aac1ce30e20e146d641bbb0ac0aa066d41f01bb96e106eb47a418a3070d41b85dd5cc1f81bff181ca306bcc1af56e507f06cc5af5be41bb50e511c069f422a32610640038148428d7a179c1be65e9b73da2b057a41a0006ef9fe13c41be8008432504aec046850187e06e981bb6070c01a429c2941d2006fc01ce30e86fc2c1a3627e3614ee8ac106f965b214e8172d4f68ac16ad6ab6a96a706bec1aef06ebd89003fb210100853210721768ac10a6fecba09041b6162b06ed5086e82c183cb42a04195b9c0071c01cb907d07b06698a061d01b7c7c1cf606f9819ee5b806d98029084c106ec45863ba2b061ae8868107f0a706ee41bfd5fa124062fd9ef71508241001c2f14186f06ddc1ba706d9c1e1ac96da5b0403b72481074068e45885f803fb2501241ae067c009cc1cab0aa0a9435584fc1c6307407206d85abc1ced 0x10b75318041a72071a98895f99a81bba64b751a0404e0135071c01b6807491f067a832dd52011f11020618c9a562f52b360ab1d3418ab004c81b2f070b018f25f81ba06cf5128036e8cc1004c52f01c6a071b0799a401983076ccbc81aa4feda319049941c4e4d4063bd98d5071859a41af3004b92e81c68071a898818a6201abc2ae96ba21a0498c1bc1c27063b7fb65d6410ed96180433d0964da3b050070f18f99901aee012d44a418e906ff41da7feda30904b063e0183c14b8d8f14c99dc183a06fa802ed4b32ea12707694029480c110b24029cc841060e41835063b65ae152812bf63852e673060d81be600ba52bc1c3d070fc1c35541a2b1a592e8ec1189d4800b952b41c3b070f402590d41070a80298c841feda32906dd368ec1b75da3b0432dd060100875300422bc27a061c89b4006ea4025d8c4106ff88b9a062e82858841ae60128c1c2d070cc9a09b81b775635e06b1062dc18677e12b900df81bf6075fc00f60f54a1074e41c290e00a21ab06d075b41bed062ddbd432dc8601381822345072d01b6406ca1bc2df690a8106f9c88a5ee14e81feda4090418bf5fa06fdd8c1ff41bb9001c722b62ba47c2839c1bf0068071901d34070900294c8410ba0b8067dc1c2d12700ba430041ba0365070e018b006ee01be66ee075981bbc06fa01ba807b0630646f213b06c801a72))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x106efd280017836006fe02881ae076e009854404c843b694e016fe495ae10ee8ac108bc0be01b2106bfc581e856b81bbb47c005d0cf1bf01bac5280ef22906ea03a4033933833b4fd07d0709c806f85dd41ba327725be41bab86ba74a043c01db2072901aac3322f063d63f864a21b0550e882c16ac2f32eb13806ddc3072f0197842906ab9d06882c1070bc03366f406e981aa82e952206df81e02fa1ad4c681222069f43893f01ba14fa73d0019b616c4f616a07606ad01dac071f81aa657076623223e32c2ea63700a5435058e0199a9c1b742ee62f2e6001ab2065074e01c6009bf9bf0183206ab98d404f33ee06a8d206ac41901da3070ec1db0074dc33292e7634643a21b04ad01aac2b862f63106f980070f41afb3ec06a857949f01c01de316d006432104182a060b9bf81be462f118c99e56e0197ea54310906d9368ac106cd99ac1bf0323001b3e26006facaa41be52ad2ac5bf064acab8acc0066b05885805853b1cf01c34076a419b2074888a15981d3006c067d81cbc071f01c7606cd0d76000b9753041c3718025d5081061b8ae8185f89ef01c62181be80978c1a04075f81824060a01b206f806ef98a41a7a071c98a96999c81be227d004f81b682b6b95da3b041a78071b000b75418056fc301395bbc7e01d331f5013901c30061a0ae0028c80c12f906285a06f8418418af 0x106fb81a6afda543905ab803f6e941074b81cee181c76864ba3b041ab97e17bf56706fe59c52e88b875ec0fec76805b914ea5b1d5281c75ed2b0403731af3753745394694e506dfc18f900654100418fca54d21b04ee92bd4d4ed89f8037053637436d466381824081c2606fe01bbc076a8ac01c6e071801972065a829818aa069a01ab206c909a01838063d018fa06590cd49bc00819691c1c6d00db94d06a4dc86a9190a06fe09c13cccc5bac1d310ba541804b5b206cf418b7069bc1bef2690699ccc8223b06bb58e99d54d419e16b05ec063f4036c5b1074881ce25eb0618818f623500da53505ae7f68c824167000690da54bcdb468c694743f4bb0ae07884506fcc9ad3b8cb06ae1928cac106aa9385b941d2b5655ac071f01962975ba3b05ad41cb3081cbd072dd8e5ae88bc8c098c1be942d4620718daec01a052c1a136a3661a2065890f0206fc09a13acca5b8c1d290ab077f958d6a84234062e0196452e070d1aa50b18cc1be823826200da430678c1a69064fc8881c634bf2a5014a8d90680da01c340aa0d0e99e499832e952012a322006fb41baf0699c00a80a7077e81c324cc06fb0ca1e801bae0c6919a9ac6192e8ac1066d59a81b6d005f1c901bb477e326cbeda5a042941dbb072b41ab5076dc46b76680d50ee8ac1061e14a41c7206e84588036106bc41aef1647a55b2) (cond (Nat.blt j 27) 0x111cb97341c350c1e2d0749c1cff6e61bf1f706b9c1d35451865d7b52c100ec5952006bc41afb065f41cfb3f8069acfd003ae1ea3b23ab574141bfa4419a8072b1291dc81c22073895f94803d03cdb8e9534cac10748d706bbf2ebb4ec10e2065e3fb4c8241067dc1d3300eb87995c0794ea8d072f8c76406fea5fae96810668c1ca747f76d06ff55e47981d6c143bcaacdc81a796befed5439041c325fd073f81cfc069a9ea92e49e16ac1cf40feb868041ca30f3feba329052ec2fc8f5bd001e01e11bf1dcfc1bf5201e37072b419a1072e41d331bc52a7222ca841c27069941a39c87d42b041cf0108b81aba09ae5b91b99b941c7207391b9d1a91fdba01ca6006f8e8d5a46fce9d1e5d9c1bf7181cb757315c809fc1c250698c1cef0ef06b941a37528065f41cf9073dc2f3721d0e416f0071f88e52dc03a5072ec18f56b7433073961f290a8166622006bb8884037f5651bb1ba3a308197b0728c6d91d53c471af077f46901d23073b549032681ab6650738c037e5641b91ba1b5474063883075841aa206a801c2807080a81bec9e86bbf690824107484037c5623a01b8063811c9d801c32070901db6062d81a740c1dfa071c06841cea06006edcf844981aaa061b0186e072d8182a26506ac98ddcda5fb2d68106fac037a1b606ec4df95801c30076d01a720708818b406f9818e447073e 0x100cb956042b84c81abc079cc1e7106ef07078983a0ba59d039c1b700bf070c4dfc0372e4010a8c97da2b0725768ac1063b41d75071a41bf7fed852906e761528137f3e03a03613a373f4643a400fa945ac3c2a0032e950112b078a1ffc02dd48c10609018e64ef4ee3e037e6ed143080181c31062bc1d390a0016a0b071d07f101fd3c4a0ef9bacdf002e611c1071ec1c7d6e17ff37837f071adce42f0dd01b616e4009072a871260b2074c0db01f4dfcec802590cc1066dc1b3972d072ec2b401cf801ca815690c1246e70b06b30708dbec307b3623b04b106ce01d3a072e9d28842810ab3675a172b7f3066d41c6737c7fb070a5dfc19cb981d3b2f2068b4bc0015688a0c4882b81d72074c81d300b75a05370fa071983f1fe82a81c2877e72a0662e5066d01d3a2f137b2ef068b00101df71b2003077e4029d51c10063bc3b557e076061b0df81c262e6075b81d2a074a020b3071881df07f67f2071d01c2477a2ea2f8074d81cb6066e819b20ee328063c81afa3722e92a9062815f0b8419b02ed3772eb068a003bb1f2155f41d4df4b941d27061ac02e9508152f0ecb54804fe9fbc1ce76ba063fc1b2b0f2073ec186f002076f803b7099fc19003b21ee07190ed87b55e12a1dd81c261e9541e64075801ce60739019ae066b01cba5a2072d81cb051db01c2224036e614106ff41bf62b2)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1066a41b6176d5ef4bd3b6070940294c4c100ff41ad0843076cc1c290f80729c183b7bf071c41c69078d41d7307af85a41b731f50819a7073eddad00a74bb06cfd2a17b4ed003fc072b81a8ff41a578820f7072981e341f4060e81b01c61071a01836075b01d72076c85a01b7253a3e106cf81be42ed3291390a60615e0073e86dc19f400fec1ce52363fc0680645e106916706dc45841aeb18fb4196d06de4eb81b7bb964329041b74071a14e0efdbf5fa01d76073d99d81b3c137072d139d4bc02dd5001072ec33f53b332a72254a210a046c195bc7666fd37c067c018322e91b3580060079f0d9c3b40070b4190406db04f04ec1eae073982cccbc2e42071f81c627b8064c02d81c6a074a88e07e97841c39008c418de5bb22f2300b213b06ddceac1b7913a07ab41837060cc1df1071fc1c63060acbdc1d233ea079e18e59c0206f94d9418f93660e8071d418f5070e8e36d3b03c1da13ad3ee0708ceb8dbcec5db51c8ec8006222e074a0cd9bd1d8c1c3912b00fccfdd6e48b4185c13f06da44e4f0b506cfc1b351301c1d270749419ef067b5bcc182d073dc1cf1070e0606ddc1965a54320907e950ca410aeecbfa5b0418f208182e071e818261275b873f7330e8001c26065bc1c3d328070edec45e8196d664074cc1d7713f068ec5ac0701d640e953f071e01c3a060b002276d65b3228 0x16f613a12a00f3900a407f06fa8197a1e0075c01b7406ff819e0067981d3a201d3208192216f47b7a4061c07b84dc0389bc28cf06fa419791bf075bc1b7306c9c1dab06ebc5131061bd1e803b2dc81078b8500eb875042e403b2e181072881cb47e206cd0007a6ec6b273a6af009434079064801e2c07ab01d7e06fe01be406df01b661202763ef7397a80080760781c1f4906f8c19731b9075a41b6d06c841bf7564066dc3f419bb073f5df58a5d0e886c107a9859c594ba4481e9a596e8ec10618c18f53ec075ed69c03b2e1013e30fc072b81b7806cb82c9ef01c7c0052665a40042657a70032645ae0020718c0070f97b50a10ac1d45b41af716c1dac81dbb075cc4881cb10619418ef7e9131071ec4070cc306da41b67070845915941871061bd7dc19b1072a5c855a9cb42c99f1dd71fb696810b2001cd09d099094216b16a15ac04801caf0618c1c711bf067cc196f067c558c1dad06fb41a6d13a001c90981ac1b45a85a446af0ff072b81862071c06f81d70063b002e8c94107af819ef067cd3c81dab073fc1be7065bd50a8c2c1069b0042106f072cc59c5981eb906ddc5b47075dc3f01cab060fc1c41c6d7e3071981c750898c3064ec38419fb073fc04246ad1395f006d8800683ff06d421423141db5070ac3e81ca9060f5f841c73075d41ee016b06dd45943c43071b51a018eb) (cond (Nat.blt j 31) 0x1005067d40101e6c003079b400c1a9d0020694b40020bc062a000670bb0642a90650b607a9c1d7f141e32062a41cef369246101ced065c4322c72c081bed7757bc06b85dd9bb000660ba0632a806406244272b16d075f850c1cec065c0807a984078c418a8073b8da01e22076f1baddc419f606f8819287ba123772001942e4188a9c400eda84041cea07a903b2e1601078b818a5073acd941d7b066b41ba7063941ded0ed001858b82b81801d7a066b01b76070e07422065b01838081b3822c07b981bbe076d80318b42d5f0b0061075e46421065ac18373671a407a84898413a0b3076f4192164b753a041dac06ef000b262b29f42a1a20c1bbb076cc1dab07b8c18ff06cd42c402dd508101c0b0642a42c5b0ac060c50a01d750669c1b71070cc1e7d768227076cc8884d801d8a1c0b0682ad817f075d019a6079f01a6e00a42030402dd4081077903b2d420106df418f91fe076944c81bb5076bdd9005c2070987101de6002581b7f010f960aa068a819a64a5075b92841876010f42a150a90699c1a6d4a4060a52803b2d8601061d186dd4281001c6f4520a65fe065901b2a371081de6075b01d6a068d01872074f11f45078c81924187072e818747e8072a02f87bc9369075c97f0abc0071b9043944290294f0a006facdc0197b1e1075c41b7509280ff0182547c061c41e711f6138 0x1003081d220032ed061ac00ce0fe26700345972e002619d12a806da38b4120701870a60a53c29c19b3066be5bb2ce810f8062f04c83a58860116e073ec1830060ee15368ac1071901b38077925ae90a81275230063dcbe80103d818e40041c3b614e010040749c02019cb224009076dc0281f01c40241e61009077900201e3100707cf40201deb008077c8029e066d40281ebb00a2019c029b066d0025a067cc021a0658001d90658401819f4)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> cases h 11 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 5 <;> cases h 11 13 14 <;> decide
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
