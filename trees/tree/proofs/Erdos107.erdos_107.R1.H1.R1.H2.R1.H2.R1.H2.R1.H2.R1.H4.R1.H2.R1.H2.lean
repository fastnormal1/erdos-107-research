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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,true)],[(293,false),(3038,false)],[(293,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100c97620403c02e5d801001d80361d881001d00361d801001c80321d801001c002e1d881001b802e1d801001b02ac0261d901001a82a40261d881004bc0372d4c101900ea8550405c032a144101500ba8550404c02ea144101400ba7550404802e9d44101000a97570400af00c87550400ad00c87530400ab00b87550400a900b87530400a700b87510400a50a000a8755040088002881f402a1d4c100700c86550401802dd944100400a7651040085001e4000003c1008765404007600876510400e400dcb4304006d00a874504006b00a8743040580261d181014009874404006a0087547040068008754304006f009654404006d00965400400b200dcb330406c02a1cd4101900a8733040100261cd8100000007c100987340405c021d4d4101500875330407001950d8101a00654340406001950c81001e803b6c941001ec0372c8c100400a8725040000008f0402a1c8c10040087525040000007f04021d48c1008006542604018019509010040065414040000005f040195048100190029484810018801d485010018001d4848101e0075210040700194848101a006521004060015084c101600542110405c028c848101500a32100404c01cc850101100732120403c01cc840100d00432140402c010c848100900432100401c00c8408100000033c100000bf04000000af04000027c1 0x4027909852180402770d752180402750c752180402730b75218040271097521804026f0c6521804026d0b6521804026b0965218040224065421804026a0ba32180402680c9321804026609832180402640c732180402620b73218040260097321804023e087321804023c0c6321804023a09632180402380b532180402360a5321804023409532180402320853218040230075321804022e065321804022c094321804022a07432180402280643218040226054321804017b09874080400ef098640804017709873080400eb09863080401b4065430804017109872080401b0065420804016d09871080400e109861080401ef07521080401ed06521080401ee07321080401ec05321080401ea04321080401e400fedb50401e200fedb10401403fb2d4100300fecb10401bf1bc00edcb10401ba00edba70401b800edba50401b600edba30401b700dcba70401b500dcba50401b300dcba30401b100dcb9304018036ea48100400dba90040000006f04032ea4010069403b6e1c10068c03b6e141006900372e14101100da98504017d00edb7704017e00dcb7304012700da87304012500da87104012300ca87304012100ba8750400ec00d98700400ea0fd00a9872040081c000e70fa00a987004016d00dcb63040640366180101700c98600405402e6180101500d97640404c0325d901011) (cond (Nat.blt j 3) 0x100ceaea1cc241002fe9d90c24100ea3fb6c8241007affb2c824100e9ff72c824100e97b72c824100e83b6e8824100dfbb6d4824100aafea14824100aa7aa14824100a9eea14824100ca4c92a1d4824100a8ea150824100c82a1cc8241009fea14c824100dbbfb6c424100db3b6e8424100bf4be2a1d44241009dea150424100bd2a1cc424100d9f72c8424100bc2a1c84241006e83faea601006e03f2ea601006d836ea5a01006d032ea5a01008ac3fa5da01008a43f65da010089c3b65da01008943f25da010088c3b25da01008843725da01007fc36e5da01007f432e5da01009903f61da01009883b61da01009803f21da01008f83b21da01008f03721da01008e836e1da01008e032e1da01008d89d43e61da01008d09cc3a61da01008c89c43661da01008c09bc3261da01008b89b42e61da01005a836ea5201005a032ea5201008a099c261d920100a9832d9520100a903259520100888984261d8e01008fc261d0e01006cc26190e01009f025950e01007e88e4261d8a01008dc261d0a01007d88d4261d8601008cc261d06010069c26190601009c025950601008b4261cc601006842618c601009a81950c6010089c261c8601005ec2618860100aa43ad4860100a9c36d4860100a9432d4860100a8c3694860100a8432948601009fc2e948601009f432148601009ec2e148601 (cond (Nat.blt j 4) 0x101383b6e94a410138772e94a41012f3b6e14a41012f772e14a410079772614a41012dbb6dd4a4100f9bfa9d4a4100f93b69d4a4100f8bb29d4a4100f83729d4a4100efbee9d4a4100ef3ae9d4a41010efb61d4a41010e7b21d4a41010df721d4a41010d7ae1d4a41010cd0bbea1d4a41010c50b3aa1d4a41010bd0ab6a1d4a41010b50a2ea1d4a4100ecb6e194a41011dbfb6d0a41011dfb72d0a41011cbb6e90a41011c3b6e10a4100ff3ea1d0a4100feaea1d0a41011abb6d50a4100ddfea150a4100dd7aa150a4100dceea150a4100fd4fc2a1d50a4101183fb6cca4101187b72cca41010f3b6e8ca41010f772e0ca4100f9bea1cca4100f93aa1cca4100f8aea1cca41010cbb6d4ca4100cffea14ca4100cf7aa14ca4100ceeea14ca4100ef4ee2a1d4ca41010a3b6d0ca4100ed2a1d0ca41004e69d90ca4100cc6a150ca4101083b6e9464100cc3729d464100ebceabea1d464100eb4ea2ea1d464100e9aea1d064100ea4e92a1d5064100fd3b6e8c64100fcbb6d4c64100dfaa1d0c64100fbbfb6c8641008c7fb2c864100fb7f72c864100fafb72c864100f9bb6e8864100dcaa1d0864100f8bfb6e824100f8fb72e824100efbfb6d424100effb72d424100eebb6e9424100dacd9aea1d424100edbfb6d0241007e7fb2d024100ed772e9024100ec3fb6cc24100ec7b72cc241 0x1017cbfb6e9641017cfb72e9641017bbfb6e1641017bfb72e164100bd7fb66164100bd7b72616410179bfb6dd641010a7fb2dd64101797f72dd641013cbfb69d641013c3b729d641013bbfae9d641013b16ebb6e9d641016e3b6e5d641015a7fb61d6410159ffb21d64101597b721d6410158ffae1d641015856bbb6e1d641014fd6bf72e1d641014f54e3faa1d641014ed4dbb6a1d641014e54d3b2a1d641014dd4cbeea1d641014d54c3aea1d641014cd4bb6ea1d641015fbfb6d964100f87fb2d9641015f7f72d9641015efb72d96410129fb7299641012955d3b6e99641012b15cbb6e19641012a95cf72e19641015bbfb6e9241015bfb72e9241015abfb6e1241015a3fb6d5241015a7b72d524101593b6e952410159772e95241009b772615241011c3b29d5241011bbae9d5241013b7b61d5241013ad39aea1d5241014dbfb6e8e41014dfb72e8e41014d7b72d8e41014c3fb6d4e41014c7b72d4e41014b3b6e94e41014b772e94e41008d772614e410149bb6dd4e41010dbb29d4e41010d3ee9d4e41010cbae9d4e41012c7b61d4e41012bf721d4e41012b52a3ea1d4e41012ad29baa1d4e41012a5292ea1d4e410128baa1d0e4101282ea1d0e4100896e9d90e41012851f2a1d50e41013b3fb6e8a41013b7b72e8a41011dbaea1ca410139bb6e18a4101393fb6d4a4101397b72d4a41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1010fd8dd50a8101ac2a1ec86c101ace1d6c86c101bfd0ed4868101c81d2cc868101ab5aa21d6886c101a9a1d2886c1010add92886c10188e152886c10169e5ce886c1019fa1ce886c1010a5d8e886c1017ee14e886c1010c5da950681010bdda94c68101b9d5e26294868101b955e65e94868101b8d9c21e94868101b865a94868101afe1a94868101af508dda94868101aee5294868101ae61294868101ade0e94868101ad5ce94868101acd0e94868101ad18fa1e8c868101aca5a8c868101ac21a8c868101ab8fc5da8c868101ab2528c868101aa9528c868100ee590dd46c100edd90dc86c100eed8dd5068100ecd91d4c681019f4ec591d48681019eced58dd48681019e50dd48681019dcee589d48681019e0ea591cc8681018961d6c82c1015fe14a902c1015f614a8c2c1017fd7ea1d6882c100dfdd92882c1015de152882c100e85d8e882c1015ce14e882c1015c614a882c1017ba1c6882c1015b6146882c100dc590dd42c100dbd905d42c100dcd8c5d42c100dad90dc82c100dbd8c5c82c100db58dd5028100ddd85d5028100d8d91d4c28100dcd85d4c28100dc585d0c28100dbd85d4828100db585d0828100dad85cc828100cf58dd4428100ced8dd0428100ccd91cc428100cc591c84281017ed0d48428100c9d7e3fb6e624100c950effb2e624100c8d7dfb72e6241 (cond (Nat.blt j 7) 0x1060ff2eb552c10159f263552c10158e636d528101fa61d72d2c1015a5db2e9281014fe6329528101595db29528101ef2a1ee92c101efe1d6e92c101ee2a1ed52c1014f5dae9528101ee5ed21d6a12c1001824db7e53b0407b5875db3b0400608f2eb54ec1014af26354ec1014a66172cec101eb61d72cec101cca1972cec1014add9328ec1014bddb294e81014b5db2d0e81014addb290e81014a5db150e8101dfe1d6e8ec101c92196e8ec1013f5d92e8ec101dd2a1ed4ec101dcaa1ed0ec1013f5dae94e81019d65d294ec101db21d294ec1013c5d9294ec101ba615294ec1019b65e950e8101d921e950e81013bdda950e8101cb5d261ce8101cad9261ce8101ec772fa8ac101ebf72f94ac101eb772f90ac101ea36eb90ac101cd2a1f90ac101ccaa1f6cac101e972d76cac101cce1d76cac101e872df68ac101dff2eb50ac101cb61d72cac101aca1972cac1012c5d8f2cac101c9e1d728ac1012d5db290a81011fe616e8ac101c861d6e8ac10129dd8ee8ac101be2a1ed4ac1019ea9d6d4ac101be61d6d4ac101bcaa1ed0ac101bd61d6d0ac1019ea196d0ac101bb2a1eccac101bbe1d6ccac1017be5d294ac101b9a1d294ac101b921ce94ac101b9db8a1d690ac101b821ce90ac1018fe14e90ac101b85af21d68cac101aea1d28cac1018e61528cac101ada1e950a81010ed90dd4ac1 0x1e9fdc8a040675c9feb8a040673c9fdb8a040671c9fea8a04066be9fba8a04066f065836e7b62c1019af727ae2c100193fdcbea8b040667dc9ea8b040667064e36e7aa2c10198f27b6a281018ff67b2a281018f767aea281018f727aea281018f41931cb9da8b040639c9dca8a040064b72f6ea281018d7276ea281001926dbea76a040061801927cbd876a040060fb2b61da8100183cc9d876a0400648772ff96c1018a7263f56c10018faedbfa5b0405ff98fed5a0405fd98fec5a0405fb98fdc5a040063cb6ebb56c101cd72ebb56c10018a1d87ed5b0405f7d98eb5b0407fcda7eb5b0407faca7eb5b040061e761fad6c1001877c87eb5b0400639772fa96c10018e0db8ea5b0405e9d98ea5b0405e9c98ea5b040062eb6dfa96c100186bd87ea5b040061a6e1fa96c10018b4db6ea5b0407ecb86ea5b0405b998edc5a0405b798eda5a0405b9c98db5b0407bcca7db5b040060ef21f6d6c1001839060d2a1f6d6c10018a7cb8da5b0405afc98da5b0400628f2df696c1001831c87da5b040060be1f6e968100182d060a2a1f2d6c100182b87cba5a0407b176cba5a040061df72ff92c1001872edbfa4b040061c3b6fd52c1001871dcbea4b040061b36e3a92c101fe2a1fa92c1001868db5ea4b040061a772f952c1015c72636d2c101fd61d76d2c1001863cb8da4b04056bc98da4b040)) (cond (Nat.blt j 9) 0x107e2395c02e94c810fdb53804029d4cc15c03258d0137d7b35792e35610cb753804032e1d81cbfea8a0485605b296b754a04032591010c96438043250c20166664ba53a043a43f6d920101fe64ed50a811a4fea42090400b243256c77a0018fa0bb6bf42f4755e95294bd4a50f700a751305032c7b6066adde0db8db002e9d8010cba76805ce90b9cd9cc03f6dda01cbafe5b04af03f6e5a01066b0f323241f50d460c96318043258420196b873a04aa9e88ef06f3f94c82410018ef18d89ca0d91cb87219864a52b05ee5a096421805b017105500063ad0e02c919818204320ac67c38f1854fc4b00ea00a752304be4cfccf55729723c9da86a051864a53b0404340ae4627fc42e0a82c02ea580125a8dcdd56b100fcb84040372e041463060c018a10fcb768045102c8e6ea324576965ba3b05e9d69d21311e5add4e810149d2c5cfde8c74007304260a000fcb94059ec3f2e5a016a23d00fc963805dbc2afb61cca415226f873a330c97da5b04e2cf01e913a9198ba218e94ac186a543a043f25860176fed543290402590d01c96d54b0404a5775123eda5329053f0c98fe01c99dbb69482414bf96ba53a065ee94e81096310805d80c5d48281dc8732905ba00065ef72ffaac101fc3b7eea68101fbb73aea681019f7b67ee2c1001970edbfa8b04067bc9fed8a040677d9fec8a040673 (cond (Nat.blt j 10) 0x133b5fd3616330b75af5ed3212631276ef6a973d3439c1c546196da700062d16f13b0598192e16e067c9da76a042fc02594d0109653180418e876d2fd6eb6a558df43c00062c13884f1d802842c53a0588289fb02a03a8195b33c62e08183e0c3ac063f27d060fc19350b90a57a106d16901380281933a62c13a24316806106c00db87005e9c28cbe49fc8fda841a93017a0032e59810c96408041d03f25920177943527b0ff07ffea5309056b06b992dd4e81074012e01e1133262432c5e213273607707e7419ad0621581019f6965ba2b04025949415fc6be678316a01e8192c5e60f872c0b61c824a2c0065d8cbd886592e8ec13285ea067b4021949c15bd06880186f0c962180485a4076064a019265742ec22e0f46badba210905c9c2c425d4c6010975438054c6882c1543a21b04190c420100193d0a400b753204181cd80258c981657bde06501dc92a0489c9819c1b801d948417bf7bd3b53b37e51c1b8325906014041ac0a67b66fc0e84bc572063f25ae14e8106952717306087fa94ca415fe0e8002b3b6950e410608019ac0325b696c1dc96539042a1ff4047e0f86fc741903f6e52010fdb93805e9898818252e94e810a67fb7ed2418e312306c1deccea4bf7725d524107a7720a72fe0a4eda5429041f10c5482c196ba54a042590c601015d559c187a064a43f6e160100192c 0x196b842a0418bf3d8e610a810019a80689819e50688c02a14cc106a958f192614e81009864205ec95c07a84e98c8cc01b01975064e15a879002a54cc141f9c5d59cddec02950d410f186ba54a043c425cc4201246219b1fc83ed53f43fe639751a071b61ce81780007532104ed99b1b81ea819305621bc7e0062066b819a60cb96380432e592010feb968041843fae1a01eb9732904d065a01960663009753005925d4e8163b7e70cb9538043bc2dc93e800a421304187967f0ab545439751a042b032e50e01b9ea54a040062e43190c60109743180526b501ec3ae5d4a41763181ab661ab95ea2b05a319520a0418730cb931806e4fa8ac100325d4e01069882806771452c97da2b053639721a071b5d4e810c63108040063881a6466c0780097544052cc3190c2010974308071b61d2816ba01f8dda59fdb063bc4a9c7e1068e80214c8415f062a732068dd4805e9df94986819065d1eb03fadda015ed0b466d064a81f2e5ba96c10feb93804c975ba2b041981b418b876223f6884241fea210906dd7a8ac1d75ea2b042ac3c7275d4e813210be93b721a0443407b57e4ee886813b00700bb0a6316520a04a0019a800a853705be5acc5064831a20b042614c60196b831a050c82d91a8037b075310804ea01a03258c20107d4710c93108050d24ee146810019a17aa73000765310424ed167)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x186ba53a042a419e9060b819b45e6260061907c81932063c13c818fe12a1ad0cb6418047c05fc29ee5fa96c1eb975490500054327041ec1b3397ba54a0425d08601182e830ad2b1b695281100063d93b859c325d0e01fda5209046f000649c19752879403694941eda21090434e9162061f41d3b61d0a41470075004b028c7946d818ad013984fc187a071d87e54b051b41c80062f9388196e0ba5438046c6da53a0769790ac1139da5fe4b0418f0fe42109040063f83f18c60143100fc96407fa950a411331ef2b16ed240061b01a637280e40fedc9805fc56bc8a43fb722010e700fdba5045d819755a7221060943fb71a0106afc5d8fe99d99b9af01905301d82af725d4a41975ba4b04199d9819ec1af12e16b752b026150e01437001a3b7ea5a822217266a3686ac06ae419705a21fc0631ad19a888a86804e44e879801950c0136d675b9ea76a043fae52011250c94318044dd2914b1f900066886dc18270e3068bf276dda8166e001a34067cdf8d6847ecfbdac45ad98d2099ec19a0065f8182578bdd50ed500068cc1a303c1ab366a41f896807e85a99882e94c6010c0150c40106472a074001a2d061947fcc06ac199cd7bf57d1f73eb6ad06ab819655771f10727bd007621104394a00854300402950c010e60ba843805ae4bbc1927062cdfffb6908241a84210904aecae71b690e81 (cond (Nat.blt j 13) 0x45813dadcfa8ac1164006e694f90ac114727f0b977d065ec90ad28b007e71b6e4e81076b97e42b046d403a9514127b7b10edc6d853a0419baea54329042cfb6150a41065d3a90842410a593ba42a076ebf92c1001878067f98c0aa818ae10187232206d1f90f2014ec1967061dc19fd62f2a9062b41bc6e41c41cc3c41954fc1b0010c4081ea5310904053a061d18c8ab029819fa62c06400dba5505bcd9bcb876ebf96c14f04ee06780600731020448c025cc541c6da83a041b264f90983108040533061b419f362506db819214a506dd87c07b1ded4c49fc18a362b2a55f344182f181971477063ecff53e65ae9ce810e6111c94317420a07f95082410019a506bb81891c418e55312c3b8a600061a019ee62027a061fa5ced4ac13ef181aec48fa401d0c8c1063b819a2964b53b042fee5f94ec11e6417320a050453ad2018809e97a13986f419e85fa274061e25eea12813e1065ee10e94ac11fd3663640984318065ee90e814ec012ec19ab060f419e35f526f061cd5d5c69482812221bc063aa5ae9c6814653e50b5064fc5eb9743906e5f952c1065cff950ca41013ec1abc009743404ee018be417520a04261042010c64108052ef1b6a12810018b34f70638458c1927060c419b75e92630619c18f31f51019350ac067b0300cb962049c05a47cc79c7c87d418be1f6013d418bf 0x1063bc1a756ad6a7327321064949d930699c1a250688c1a21067fc19fd06ec5cddc9dc8c01d50c417600054323041c2606794d4ff7f14634613a5d2e8ec1167064c0325d520100975420425d5060106a908d89ec32e55201328065809e058458ae57a8ec1fea32090403a8c941415320a0468c25d0420152952b649751a045e42c000658c18e10699d9e4bcc18f767f2f91f3066c569419b7975ba3b07ae5d4e411f97e31391f24f52210985418055e00064fc3b418bd67b2f50ee1b40ef0698d9d43c03b07bd68d68419b3065b41967087c09987d499c2b49edcf419e727700193e0eb1ee066c968819aa066b01a2e0ed0ec062f06cc1a626742ee063c99e8bd03bc1a5327d1f437a27423b0669018ea2ae4031f168ae1fb86984a87066067e1e0600f27b6066d018839a16e90a810630018ba069819c8bb018f000b973504ac419a11723def5fbc1aef3673630ae2b506b9c18fd13317373f7bf1be00eb755065ae1528197b853a045f419f27f40629939802e90941973ba2b0658ee8ac197b543a057b81d419ba232fea4329065ae886813a816fc6db53a06d4fa8ac10018bb2a506eb8325c860100a532305ebc18ab068c49b36e94ca41570065e0197a067f01ba96622bc0638088419ae0c9731804025cc9810075310051404e47184846b019e3101abd33533132d2a306ad48a31b6dce81)) (cond (Nat.blt j 15) 0x111fc01b3e378502649ac4986d87200066bd5f540680761b02a72fa5f52b6587f598c8e4029c80c1063d8006e98197f2bd7fb36d7b57f733d205c4927700db962040066b479c8f5a061a48f0784895fddb1637f936b2c194598bd089852661211b112d069bc1871c6d854a04206323e2e423f06bbc8f419744149000637f564585fdcda494c1c2206acc5914523065d5a7e9d85ea2b046d07bc78c0066a4197913f7f35dfd4d9c75818652212f02221bd06bc062e100ed985041aeb3200fed96804196f22b00da962053fa592886c106294006dec19a413a7ee49fc0d8803b6e84140183f1fb2ea1fc066848c8025d4d0133a063c8029d494106fe1913a0fedc48041b2c0fed76804656b00a7213055e018c5f49d1788322ffeba209053d489419671e97a92a2237005d48572c4d873a040065e06b803fae941069f5f94cdc4c5f8ccc7fae88641081c3b069c88805d85dc6ac5f00065d5f84cbc18e706fb018fb1bb1bc1ac1be1f135d4e811ad17526c068907f96e81a8310c420127a1e101ef8cb01930301a7812a7e033212c52c7fe0feda88041be8069ec4b01a71068bc1a2d0689c18f706eec1bb906ed51b5a76b064f4f1ad472ffb62812aa338065c0aa05c465435d925c868153d1a61b5003907c64da3b046cc0368c94103b68c82410638325f68ec1067d40382f94e069c00ff120122 (cond (Nat.blt j 16) 0x10a2062c582381af1b0064ec18f506dec19a90075424041941dcdb018323d7986c092bb6a62f9183c8cf8a949918f3b614ca41675c7d854a0419c31d0c6011650ac417530a04d016ec3bd795cc6882c100743120579c4a14847b07dc7840067b16e01b72066a0500c76310488ca5bf07062f27d2e11692b3205b47a56e58e614681227672225437510a040062908ed7881b6e1e35be0e66b033226b32f1bc27b00c6434049e459c062c0075412042b8325d06010ef66207f06a9018a8067f050e212d431a20b048d831cc42015bcc7d853a0405b6317540a046e87dc006b061e81d8182806c174060a8df1c066570060c8dd81c357ec06b985dc5070f81c3c067c01f029c19ee071ac186247e478070e81ab0068f019a806ae0ae86ac7906b01b5193617a92c1d86ea4b0519088725b616c106da49a1d1ab2221b91f21ac069a4006ec4ba05c018263787e0062a8909fe01afd066894c819201d1e0c0018a92019818750608c19c5bc18253775cdc4192907117206d94dfdb066dc31b8272665416520a058c8981c001bae0629c25d502010054101041931064cc7bc99418213734dd2e37bb06ae45b5ffcdb419251b91bf27c0c6cc9f42946b09c5506882c13f660197e52c0121ac1ad1e61eb5a91ae001ba91ec2627c186e44b805a1ff8dc1ee1ff0181036a06489206a16b4c64b64be1a9 0x1001bab3f6067e819fc6aa06ad01b360739419a457c0c9d88e58d08dc5d01b32674662063a018641253a806be0ac4e958e1288df059c1cc7e85a7617f92c106aec7b4006689da1a99088bd41ba924ea001cc40c163106e51b848d95c432e9ce0106a881ae87be5a463a542a050b61c6811765e4174ed5420904029080c14e00ba4218040572065e81ba1067c8c3fa06aa81b2c069a122cdcb25fad6c12f8c97ea5b041aec00feb5504de07dc974390725f552c1c97e54b041aee00fe54504dc06f54f46e01aabdba542904006a84da7725d4e4106b90dc4bbd9d0fb06901b77067a003f6a1013ef0e00c1ab35b9060bc029480c13202321b32ef03725cca41c97d53b045dbb54c824152c168068c80068dc196972f0a106dc0eec19bf66d066dc48457e14673ed06aecda8db418297a562d5b35313241680600ba167fd5320904028c80c14e700ba32404006db0edc19bb072981a39071bd9a41a75069b402a148416a206090da0abc9b8617c11fd8b9402950c4113fae90e410e5158f01ab60629838c00718c1a3306add95b1164061bc02e1062f81cbb06ae81a780b55b6062900663582c05ac0072e41a7667a06d94ec019b4062d00294c8411418a1497a4606c1c5ac2c8850006fb46b03fb71e011ae076071b0c8c1d4196506184183f5ad5a70608cecceb428c187f061a5c85fec19b1))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x18543109042d0e001ca0581afa6a20cba218041ae35822b106ca46d856521a9001cf206d981b6e00a4325058fd8f4be41b333f31f2531a40b0419bc00b854ba2b0418fc300074b01abf073d41af30a8062ac1bf243d069845b898402615101074d4dac7b0568888c5ffa950e416e34a9064b71f6e128113d843ba2b041b6101ba91887e81af60a82aa0773be37806ce8f9c031bddbd4dfeba30904d17917c165388e45c41b382a406c901afc0be00854210614ee8ac1067cb1b6e1681063c65ee10e810c3be5ee152811ed0b61bd001c6c2402a15141665a843109042cc1aae131064e81b3600e06f890b41a316bf43b32e068cc1b41aeb073f01aa92705ab3e106c8c906b8fb61482416eac97d85b07fae9024116d97ba42a048b09dd8cc300875400419e263e1ac0ad180073d81aa9072fc1abd07222b07e0e40c74218049e441ef00ee50ad0941a296b906a8dfcd2c58e150a813b4073ec1ab41aa065e06ca5d2e8ac11a75610a942c14f609842180406b242e32106ed41cef06a89ad01b605e41c2069f0ed019b6066c01ab64a2001a6f060dc1b210648418f95695670076321041aec063e81af40a64a006ad08e819b406ca02801924feb4329046e939f617ad2c1ba84329047fc6acca80060c81afc063f09e8ad48f45ac197c562007310004193506cd51ed8941aaffeb210907617acac1 (cond (Nat.blt j 19) 0x418f6061c9881f073ec9857e01afe2342632646fe26500182b47d0fa075d81b2973973b2a52a806c8d0ec4c7fa948241fea540905bfdaac1d7c3f63f23a622862316022b167679d97e54b048a08a40075c81b256675ebfeb5209041afe4360068418b106e8d3a7fad4ca410f306f801d6f06c8b61facac10a873327d2a02ff101c214a50feda98057981824074947f87fea0ec86c101cc0bf13902d018ac06df93c81be806fd01bf227c16c06088dfc7f04063a9ba1b91bd01bb81fd00831020428c1d20739810a0407ff479069f5cb4be49b90b13bc186d06ca50ad0a90a41b6b2382e03fe26c5f706e8cdd08c09a800eb72c06cc01b361780fedca8049d43ac9e05801c6b070b81c2c4a54a31610feda78051d83fb25a010ca63180403b5d541069dc1d11e41fa5ee886810cbc8ad5ac0acc7c01bae0c9710805af42c0fdc18bf06dcd08108c006aa01c51b91d81c25470069d01a760b047e722064073c5ab8b00d9853041875060f53ed38403f6154106db81ce73fd0c8cc5075945b4623523966406bf99981ae4067887e82d60ca942c157d06ce405e423ffeba5490405b806dc8aa4fd48c029018b81b01f7001bfe069bc2a51ddbec5a02e488c29c1abf00a5200056e3fae942412bb23a376001ab66a413606746c06fed1981a6a074d41ae8073f8d981b266f806c901afc0b1062d10283 0x10fed868046b81c7006ba0036e18811ae06e12a471c97db5b04187006fb003b6954147806794036a18812a9864b53b06a1ad4ec146d4ec060e8193442f738001b3513877d06da4f941ba5076d01b6777777906df41ba3070947941c312e31392e6701de2077801db000a2103049070f01c3a061c8b9019fe06a98d1b4061a8ac8d90dc53906fcac761ba8ac1441ae73d5bd1a41cb906f9c194c420106de08946b06841c08ce14ee86c16bf0af5568e5ee10a8108aa9dd8eec8e46e4026d0af1e22f506f9c1ba5067af553a8ac1c6d543a04006cb01da73bc06df01dab06cf81bfcc6dba5a0538402e949410bb00ba21305b0e2001b280768c1db3076d44acee01b7806df01da706ce9da9db01b7606fe06e01c242b612c2b9070c01c2e06198ae01a20dba31090469c183d2a5eda310904d8d2d8a8f19768ec100ea5250761fa8ac106add4fcee90e41bb706da5080ed05c861f9467069eddc4bda5b61ce816300a906ea05d0ad5af365fa96c1076a02ac1d28069ac021d0d412340d97438042b4006bf8eb81b6e76006fb87a41b7c13607b6ac069b01f003a9094156f07c089983763008e81f06bc1fc1bb406cb019b800bf44c06908dc00fd73c1aa2a82ab4c1c67062e8187e5204f24ea06eb0388b2884b0070881c207fe17a060c0eb52a81aae1361f94ec142e6e7fe5310904fe01b7a2b6)) (cond (Nat.blt j 21) 0x50bc8fdb0650798c1c62096410804c889062de5321ce81ea53209050f102292e53a206ebc19733d4ac1b6b001ba806e80187206cf01bf6063e8cec1932267065f10e01bfa063b9fb01bb606fc910097631041c2f4ea0d96318041c28863ba2b05cfdbdc032dd8014f71fa96c1281baf4e70ae4e322337c081b65061d54941be706b9c0077fc9e8ab0437196da54a061ee9528146106de9f9800da54380401d50c01ea54209041b762b0eb87429040873ba2b041a2106ced3ec0070c8192206fc018ea065b018622e706f881c684b496ba43a050dc0290c9c12a5b150e8196b543a0418ec140371d54153d0fdc768041cfa0758c032e14011c0edc542907717a92c106f909c8026f215a65b2d528100193f069a5eb41b737b306dfc1c3b06ec7b7214a4100b8523043f721a01065921b2d5281543ba2b04be82e41bbc26a421ba0b056d61b2d0a81001b6306cb41de206dd41dab3f306edde941bb1070cc1c6b060b41af700dc9850418384e63b7edc975907b725964106e981cf4064999e08ccfc44ec1bf2064f819f032c3a806fe8226a3eb7a606ce8ae96d0ad8988bd019b806ed8ba09909983a0006fe41ba506a8c1dbe232073cc1c2f060a41af30cba5380528018b02340e64a23e97a406ce0ae16c8ad09889801bb42f2066d8006c94bac5801bab7a177f06dac1b65246b81c784bb4ad (cond (Nat.blt j 22) 0x1edc7539041cb3dc7eb5b041864070b81b7e56a13106e96cb53a061b2d4e815610b712c0600018e7074cc1b5b065941a6176d77f5b30dba868041a7c06a6434f500ca760041a2f0aa75e06ee41dbf001a3e063901d3006a17b728864176306eddb062073c41ceb06acc1e6b965ca2b0659328ac106fd5f062ec0063801d2c0667a0edca429041a3906cf4fcdf95ef41c6b0708c1bfd301caf1d706ecc2b9ce61b29528186cba4a061b290e8106cbae950ca41a43b20b041cb6001e2d0728cbeba5429065b294e810ca5438065b29528152e4ac4aa01dd0fa01c6006999ec81bf2062d01d2069de9c066e1ac93ca5932cec107800ba53505e2f73ae9e813431d50601eba532904a800068a15e924ddd018ae073e9400dcba1041d7f0dba548058a18aa5b2e96810dba768041b7e06f077ac1bea06efb73aea281edc7529045069e01cb6071d0794c753a06532e8e817a4069c3ae8c8241449d800964308051e8187d463eba2109040062ec3066d44067ddd9d4ed4e41a3906d9c506de5c9daa41aaf06bd419ab201e92c25b2e8e8143d7a64f943f001bf57b70628d2b8006ed01bac061f81c83f725a013220fdc948041b627f44620709018f832406ee81bfc070801cba073a03f72a60106d9419af97cba5a0419a4064e81c2826fedca329041c612001d90c41676864ca3b05d951f6192e8ec1 0x10728c19adedca7290729f952c10dca84804372a1a0100a874104e3af079d418b63b00372bf96c12360dca7680598c0072a81c7a066a003ae9d41068a419ed070073f4186b5a300a5325041d38073c95c818f80063102065b2dce815a40748bb2950241eb73109065b2dd281eb74329055f41c7086a743a05fac7063f48001e31078b81978064b01d780b2065882b0036ea181070850567201c7f0ad07b8018a50628c1ca72ca071cc1c6f071a419377f70af07ba07065f4198186157956356957a074bc1ce9564073ee5b29ce8196ca74a07ae9cca41ba7e54b0418f7e543209040078a81e2700a8523041ca0064c02a01924075c02a819a2060f01803a5580187c07188187e071a01eb9071b01c78dcaeb5b07b7295241edca53904193706ed561ff068cdeadc07956f53f5700f0072fc1cf137e86ca74a05d0e94ac1dc7e54b065b1d0e810018fc075a02881c0d581c7c0d9eb1f6e96810e0001c7e0748018fa07598280b06e065e0a0bf076e01db059be9ae9af81e210619028a5d728ec16f7073841ce9a53b42b041a9e069e01bac073d01c3e6fe6fafeb430907717ad2c1dcaeb4b057d5dddbe4efee9084241a43b21b041c7f06e8e1532cac1001869070bc186b071c418f1074f41dc197b7294a4100cba56045edc7549041cb60c1960eba520905f5b9201c54ad7541cab7bd001c6c))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41d6026c5f40ae0ee96ca43a0439c89c1ce71630ae0af074b49c01b31c54eb2b051a99f800778c197f077ac3fb2a601442bc2c01cee070d81f330739818f80748819ec00ca86205b0fec868041aa8069e97f01d6407188ad01b641241c46ac278071c07b8e073d25b214e8197c853a041bf65f3074c97d01b3a072f00069dc1d6107cb81ce106a941c2d060a41d7f1e000eb525046f099d4e402d084c1063cc1d230729d2761001ca4069d01d3e06cf81f2b072f81aa25f6070f01c2a079901cfa0ff061901a78075881cb21659328ec1964a53b0479802e94cc126f1ba0018ea0fe009641204fc451b694c853a05a83723ad6c10718c0079c01c26071c81db2063981cac1c18c1cf00668018e806b0738818a0062a018a20f0073a81d70065e8372506010dc9618057070804060e81d380c19a206c06a94ca73a041d2d5a91b2062ac93af1af0018a2066e10516a01a3a5c1d320003b729c1741cbc062801bfc4018e2072b019b607af01d38074c81b3210f944881c7808e48187e5b7067f81d6c60192c0018e1072ac1efc072bc19819418335b6feb5429044730001eb9074bc1d3506fe4187d072e41efa072b418bf1cf063dcae54b046ac30cba86805fb469c1a755bc07b001bf6062e81ca0062f01ca6163061e02e81d660dc861804192d0a50a61a6a43b52b04007bd01ca707afc18b9 0x41db2077b25972cec1064bc1b7d00ba3210401bf067941e31068078078a4193d0748c1d690671aea190e416226b0072a85ac1c84071e04f01cb80c5b0bf0192c076b81de80a47e0066c01c2aa52b30b040064e81d20075983a85b01daa0672296f2001d650f5133066b41da9077943a41929169006e81881e24067801e2c0630730f10f2074c01e41a2c0b6072d81d64077982d41f34076a930686ac0729859c7b4f079b88c8195a93fae94a41ba5e42b044f43c84c25f294e81075d4807de849a5f295281469101cb0dcfeb8a07ae1cca41176073f01cea634064d95ec0ec87329061f295281073e41ce7631064cd5e0007dac1cfe076f01d62062893a91d2e97f92c1dcafe4b0773eea281381ca7006fc1d22681f26075f0192c073d81db80c4c43984903e83f01d3e075c139a18e90ac1001d20064a81c641281f71f5072903a21f2d4e81628073c58a40073901f22075e01d7e1a84019ae077e910610bf067067e82901ca407aa81df2064981cec064a01cf2574074e01f63073d81d32076d028c03ae1541663071cc4d0aa403ae95411fe07180866e124334072825b7216816bb421b294e810ed0ee0b30f006ca81da6073c21b150e8186cb43a07fad0c6410b30ec87ca42a043b42d02cc1bf6275074c870b56a4470001d75063f41ce3063fc1ce9076aeea18ca41a86b43b06a1ae92c1) (cond (Nat.blt j 26) 0x1852ba0b041dec6ae1f1075d80079ac03b2d4c17620b786cb73a048845d9cc6e82c1221434075c81d767b687cb43a050c6e82c1001dfd068b52c81df52e06a65ae5ee67f1651ed0b362353ba21a07fa90c641dc8ea5b047d15f5ec01cfe1ec507f01db6c54ea2b04ac9c9d3cc0066801d66066881d6c07ef41d70076b01e2e222068a01e740ab0e10fd069d81e6c073802ec191bc0d073b81cfc1af87cba2a0402e948c106ce1a07de81df0281cba25cc9cd83c1ab82ac1ce413f1f675eca5e42b07297acac17419f02f3064c01e2886cb21a041c75531b20b059ed78d50ec86c1493ca5eb4b041dac00feb45052f4007dc81de806cc02981bdb889c0007dc41de7077b41da1069adb941ce31a400dca84041cf00e207ec41d64078881c5f13016e067a037294e01077fe1a94c6811c1fc6156ec1976074aa1f2d5281c87eb4b04824a076912d8b77887cb42a040670141d38068001d23065bc6959b81dad66f781d3700196c074c8196e074e01972074f81dfa13812d1e400eba4507ad4c4241eb54329059aa5a950e81eca5429041d7b4adeb4210905db87840067b41e39070068edad41cb30b3065941d2b075c58ac312113f066e41db5077c65d72cec1064d01ba21c00748419eb078dc1b81a390b10658c1d29629216c41d75075bdabdab48f41cab97dca5a07b2948241eca53290419b4 (cond (Nat.blt j 27) 0x1074fc6f41865078cc006dd01f3c1f17e62630cba548059e01d3d1e10affeba32907fae90a413fe3f9061bc182f065958918950cd89989cf898a07cd5e40260069981eb20e90ff13b074c01ffb079b01dea076b9f07a981ea406a808e87a01d2c06de87b41b2606bb9b881df443b06ac07b81e2e6fe074fa1ee90a811a73090c9e18b8a996e21ee94e81578076981df06be5266251fb067801d74007078cc1de70698c1eaf0e60fc1381ea6bf06ab5becf074ec1d2d06c8d0e01e2b06bac1b6d071dc19bb0768419bd0769c1ff8076ac1e697753607a12b55c55725691f586ba43a041e204666b417a7e822c46996cb43a041da75b443ba21a040076bca98a925f2d4e816b8077d81da01fb001d73068f41ea90e00f613207784791ae41aa76f5074d41d2706bf50c81e25066d588c1de506add3941d7b064ad98c7a01e2962676f33a77b0fec948055ae532d4e812a2001d68068e81d24076f81d201e106be90bc1e2206d901ea60bd0f312f6b606a91bc862ed074c819b2075e01dbc43707698cd803ae95c100b532104aa81bee0c78419260619078869a1d2e8ec10788d6942f03981d73001e6e076e8cc8aa05068d81d201bd06bd90ac1dfe06d801ea20b90ef12b6b206a81bba5f2e16812e806af41c69066b41d73066bc1d79076dc1a6707fa81d7d078ec1e25243074a439c1dad0bc 0x1078e81eb656c001eab076fc9f4f06aac1d776b807bdcbd81ee10b700b4203041eac1677b6303b29da01181a6b077bc7904902a90c6c82c10b1077c1a841eae543b20b065b69d281069ca9d32cec10199dd0ec86c10a5076d419a10e18e886c16f36fd678140079f41de7069dc19f7541b20b040076cc9c419ad068bc19a7079ec6e8281be998a5b694e810a06740b1001fa4279069fc1eeb12213817469aec1bf906fd41965064fc1be3739737075941d7706fc4193106494192d06ffc1bb158b07fcc1db1079a420e11f10e5075cc1bed063e4183d124073c41ca93ba26f1c007e8ca07fc81e68071a01db0069f81eea12113717306fe01964064f81bf473807591cd81d7606fc0192454192c06ec0193006ff81be26ba1f6760075c81d3e06fb018f8060f048c1cf0072a0ee49b861ed4a94ec86c10b60975308041a642a10b307a828c6c82c122386ca31a040076ac31aa0ab163062e419a500b5435041e01dd8e401ba0eea54b20b041e70068e0007de81da3069d41ee10f812e16a06fbc193b064d41beb72f074edcb41d6d06f9c18fb30192d070ac1b7f07fe002e1c8c106ee1ac07f65d32cec107eb091eb0759c1be1063b4186d0fec848043dc1ce4864cb3b0402dc80c100ba203041e65068b41a35067e42610c201a53b20b044de13294e8117d001f706a706ed42b59e82c418a3))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x100ba421045b01c7a078f018b846a0a57692b06ef6f1001ec1ac1b3b06bf46dc1f2d13b7bb4a17c807fa41b21077c41b3d7af241db900fed94043cc1c2a07fc8286c07b881ce206bd81de272307d88d84197207bf81e7c069c85a48bc53e706097da53a041e01eaf07ad5dc0b167078e7693acac1975da4b0419e50a2c8b5fa28abd4fc1e2534007888196e069b81d81b34683b21860106506cd437218e0107c981fe206be81dea06cd9ea0037258810ec0708cbf8286507aec1cbb06bbc1dbb6fc07cecce8bfe5b2c868187cb21a043fa5860107bc0727e07ab1d9c1ea613e873cb2b058841e2f079e5d9dd8c35f2ba5420904a994d81dfc100065965f6952812a05776e1874cb2b041a65077e400ef53cb21a041eb706906b941db16f207cc4cc192317391ff06896dc73a065bb14e811f696dca4a05ce9cf2c868100fec550690f2cac152532086a431a054c6d02c16b4073fdcb803950c0107eda5eb4b0403ad0cc101d06ae41da56e607c94c901eef101937064d41ee3068d41dff863cb2b041e786dcc3697acac106a94ea01ebd0b7001fbd07ef1a07eb01ae8077aa1b2dd28100ba651041b2e00cb8600470a0a41e7f3ed2e20f0071ac2c01be700a75270402e9c84106adc1d6d0749418fd072ec190194b843061c4777fb294a4101300fedc60403fb7101070bc182f00b5421041962 (cond (Nat.blt j 30) 0x5fc41b3f077d41b3907895d981fa53a42f5079ac1ce3101ac22392211b81b97aa07be50942f01fc01a487ca53a04a8c1e7b07bddec968c1a2906e002e81b3607889d8c1fa23a106e90036ea0c16300dba438042a01d300a3b41e7e067801c68062c019e6072c01ab007cf01f6a4be2e77f6060f859d883fb295241073944ec1f3507b87fad082412612601af0028380b50a506dd428a707bf41e6507c8c1f670a08c1b3b078ac1b777e9077e41b37077b4282706d8c1b31077f5cf81f7d37c1f14ddbc1ea5069ac1a672b5069a41aad1e806dac1f370cb8618047c81e761ea7f407c1227a00a84ba07bc0a1c68cc889ac183c96da73a069cf2cac106c82d50c8241532b40b05df41d6eeda54090418eb06bc400a0c5da01aa61fa079c02b81f41f81d6406ee81822731b50b047079b56a019e9062e41afb1a4432b50b0400a0b9d941aa31f706bd41e6d0ab07b07cf41d7b065c4b731b20b0403ad4881079ddd0ed4ac1079a10901bb406bc019e486b543a07f950c24107af01af4062ca5f2d0e81432b20b0400a307306c946fc1b6106d8c1f3507fc41b29077e41b657b706bfc1deb72c07dacda8cb83f058c1c337e34a94419d03c3b218201127201d72065a81d2800b520304cb41f21a88428110276d6f206207aa84816f0009af9dd83f5dbcba000fb6f10a56f32e7001f01eb977416b0fa 0x4f89be9fc83f44e65b550e8133a078a119d188a8e14f2cac1dcaeb2b04a8a5b714e8196d853a047bd4f2886812a062707bfe15368ac1d54eb2b058ec186d003c83881fa406ea06c8bc800f10e12c1e6307fbb73b2a28107e88283e06dd81e6606ec81824078d01b6c078e1de41fb83b706ee98075a01ce82210a4941ef207bb81ae81690bd07ad87d86c819fe2a522007c981ee6074b81dea07ac00321cc817e772e7e606ba42a01e7d4f50a2881d69d97eb5b04365d06010d97218065f215281073e41f69ba8420905597c842a07723ad2c1001f350e70b707de4283506db41e3d06ea5fec1b63078bddc01faf3ae06ec533c1d3f072fc28fc07ab419ef071dc7b418bf2caac24ed06094186d1f807b842d01de11af341e7507a9c1ae17bf726001cbe074f828fb07ab019ee1ec0e60b6074089886b8ac01e7473b06b80007ccc0150c9410a3fc3901b60078b1db41fac3ab072f01d3c0a3e41eaa067b07a8186c0b4071d018bc067c81abc07a981f6807f8c1e7407dd88a06feea190a41a86b54b041efe7794838500b9ba74329041e6f0739c306cb41f63069d6a1ac86c10a642d002fc1b3b0789dda01fa73a60054203042c5ec81daa069d01a7222607d80d06cb000bd0ad241d350a3c81ea3067941c6d062d41cb51e306ad41e7f06fdc28af07c941d2507cac1f6f0a0ac1b63078cc1b7f)) (cond (Nat.blt j 32) 0x1065e87e4be836150e010758c1f3f2e0fb42109065f290a81ecafb4b0400a48c1f79241843184c4484ae01d2f074a48dc1da90a5981ef706eb41e797ba07fe4fe0182406ca41f3307ed41d77075e41f7f07f8c287f06edc1ea706fcc18650a1842fc798506cac1ebf065d42730060a04cc182123516f47e3652614792f507a8caed822a2bc07cec1d3f7d9e418ab008074a04c01bac079e1ee41ff83f70a4881f780600608c406ca81ebe065d0286007cca94ed4ac1107908d41d750ff40f0c85318041ea023e001f7b07bc5e88bc4d84012c0fc072f0192407493fb294e41103b2a1a01077e81db00aa06b06dd01fac0028fb07dc41f77604a41ba5079c5ec81ff13f00f92ff061a41e7b0799d4bc18cac1ff01d27106a53cb2b06972d0e81077dc1dad1293aa0fc07baddf0baccec00a3e01f6e2ad074901962075b81f7407b801eb44ee33e0a58cba82e8ce81df632213800543030401240f44cbe81e7678186452a0a3d81f6c075b01f7206e9a1f2e92811eb2e707b9c1eb596dca5a0427212049019fa076b001210f10a3cc1f696caa01cff075a41f6fba5310906e90c42410c01d4c48107af800fd0ed07ebe1f290e8116c2a646400292e07b841af307dfc3ec3ac28ed07d8ca2f1079b552a2073e41fad0a1a41ba1079c41bbd060bc183b5210a90a1c41d6307da41b770798de901fe3 (cond (Nat.blt j 33) 0x540fa24297f06ae01f320a6dc1f760cce0af0ed41e300768150acc2c122406b841a7f07c94a9c1ab106cc41bb707fb4007bd81ef054706ad829b537107916a13a0a2e01bf007b80025d90416740c1ce9874b32b04cf81d7c07ae8a00406cf4dc5206acc29b27fe07c8c297a07cb41f691459c4dc9cc1cab07cd41d81ff90a2d41bed07af41c29061ec1eab06fa4292207c8599439c1e33081e2b075ec88c1a7b7fd2a30019bc1f907d801fac079801b8cf037215201001ef016413407fd828b206fa81eba070981878303c8f36b073074f01a7a33a075e01eb6330066f06068f01efe078d01dea17616652106ce0db8007bbc28e616313307fd428b106fa41eb90709418772c3c4029d4dc134da41c4293207e9ae94c8241a53b32b041d7432c14cd81eb2874cb3b041ef9081a37078bc1de51711614fc06cccda4006cd01aaa36800432040434fa62d785bc1801e2907bf43bc007ba0d8c283b077d81d34072f01b7206cc81ef63660043100058aee9cc4241075e01efa004e44a49941c7d064c4406853f061e41877074c41cb500feca5041b2e07df9dfc36590601075f418eb6b7004d84981fe80a2901bbc07ab01bf8061a81e7a0a4a01fa407df8e076b81d2e075f0198296b07ee81f3820af41ce623c064b8b18286053c3af061d01a418bc06b07cc1cc84e174a37754a406cc01ee43ec 0x106abc048032e94010668402190d410a5f81d2c0a3d06a05e0283a447b07ea864390418bd07bf6532e0e8100b8631041ce508ea8197f1bb37e5ef07bdc1b7137b1bc001f301a40a0d81c66071a028fe3ab173174078d81d2c07388187e06aa0eb41a2a1ec06de85b8ffb73ae1a8107fa41f3d10ff11a054b47ea18acc192f07bd41c6121c8c7064dd6a4007cb8ea4a0a3b86881bfe07ba8182b0a1a91a41c6c1711720a0d0a90ffcaf8fec1e34074a81ce0061f01c6a062e373aa1a8107bdc28fb06a941a271e906ddc1fe707cec37190601465532ba0b052c1f9993214e812ae064a81ef0070f036fe96d874a0419315a3005f05b0198e9b67b21a8166b18eda5361ce81001f251791690a0ac28e706fec1bff07ac41eef070ec18ad0643a034a901a2d07ccc3077c41d710a6b81b6f06b941f3f07cd4e8ca9c1fe306a8418356772ab94ca53a041d2843b2f4065c0af000a3e85dc59c1bf90622c1a2d06091fc829828290a3941bfd07bb41c39062ac28e906fcc1ebf06080283f43e2b336d062dc183307ba43fb6520107fa81f320dc8648040372508106da81b68074d002dd48c100b7525041a6a074881e62077e06841ae406d8041ef141be694da73a069cec86c100c986cc1f310943108041bac01816d13d07ffc28bb06fcc1ee3070bc18a10a2fc1bfb06fbc9e41cb107cec02e949c1)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x11429654f21ba681f2f07307fb4fc018e5079f41be30a1bc2967071e428390719c1f33061d17a85e4183f33b96c854a05ca90c8623f065e832d50e0173107ddc1df11819631c46b106ab418e07ba96db53a048ec007db41aeb07f060f1bc81be1141f750151741e61b642107e981c6207cb999429af07ca81b81aea07fa0fac1e7806ef8286a0a5881c743028340a1e0cd90bd0b9d0ee8ac1542ba0b041f72874ba2b05aac18ba6a896dc83a043a60f2c86810ef52e007806c0fec1fa0070f01f2863f1af3c1f2406807f88f9418ba079c860a0b81fb4061a402590c8100974300650ee8ac196db94a041bb65e27fb062d089d1ec1fb6065c000a4f8a07bfc18c1faf1a60a49c6ec6a86ac286d2c2a2607f9440c1f7706ee41bb100a7321041dae063c01f30071f01abe1ef00293906107eb490a8901fe300a54210428221c6e069c6a0900cba54041d67073ec19670a1dc18b107fd5ff91d8d981c7f736061cd93294e81063b032e14e015437190201420648520a0401b21a20a19018ea062c01c7a5e60190a4846c46841afd077fc1da5060f818e7074e41f2706ad4007cb81ef46028fc1b01a00a188700c984705c2e100c8645059063b97881c76063901f2400cb866041c6f0c1d35073ac1ab13b606e8cb6b338183164cb53a049006ac283d071b530a3dc5e85ec1f2f3b006dd41fad1e0 (cond (Nat.blt j 36) 0x10a48019770a3f81d37072cc19310a3a41ceb0a09c1ea5078841da7feda52904197c00dc873041f230a988282f070941c230a1cdccc1e6f64b853a05aa42862079981fec06490186b0648c1c2696c873a041fb90edc9680429bd078b818f40c9742805ac14f52b81e33fa842090428a6003203b72a6010030a3bc00c1f6a0020a39c0141c7c0040a2bc00c2a74000003f0401fe0801ed1ec0a50a5a4307dcc032ea101064c818f607390006a07cfc28c7ec7ac206ce42a2e07ff41fe14202350748401fa0a2b01cbc0a207fb818029ec0a1896c0286806907cf829661e91ea22f67806bf81a600a8b4287e07ff01fe03ff07ab018f4872ba0b0450a1dc282306d8c1b67062851a5ab42835067f402d0c94197cb42a048d4365c82011a44aa5fc001fa91f51e406407ce41f4794296107fa5b0a79c283d5ab0a29c1cb722a06be41ff73fa063bc2a2807eec28790a5bd4999cc28634fc194f0021cc9010a0a801d0c8416e00a0bc8ba1ee90e816ef2f700874240418386732661419a1067d41f635f7189851801fb57390f8230065ad1e1f88006bd07c028a2072c8296a58283e4465f61029a907df81bea6e40d94318053ef67ae12810029674f40a8a07b46f1c07cc41d41af107fbcfc818e74c283b1bd4222dcb5be0197d066865f2d528173443b001aef0a7f07ac6ed0981fab677442a26 0x42c41a67068e42901c81c01b01d01c2106e8c1aed0acc029a1073cc29630a3dde90196262e368569775061f41cc296b0c2b38624061955b31f6d528163b06212a060a818c1cf67a6064ec19f4002925098542807e9084241569b85fa4b052125f6d0a810a0d400f9067c800f8067d400f7edfba8a0400f5edafb5b0400f3069a000f006ac400ef97edc5a0400e606ad000eeedafb4b0400e3dcafb4b0400ea06b9c00e906ba000bfca5db4b0400bdca7db2b0400bbca5db2b0400b9ca4db2b0400b7ca5d42b0400b85fd002ddce400bc074e400bb074f000ba074fc00b90758800b80759c00b4075a800b60769c00b5076d800b4076ec00b3feda5490400b1077a800b0077bc00af078c800ae078e400ad07d0028c1e6d002ac1ea4002abfb690a41001ff72950a41002981eb500297fb68ca41001eb7294ca41001e01ef2002801f21001fffb688641001f41f2a001f01f2d001ec1f34001e81f39001e41f60001e3fb688241001d81f77001d7fb484241001c419c00700edc86804006e0edc76804006c0edc94804006a00edc9404006100dca730400637680018402e5d5c101c00dca4304078032e50810029a000986460400a5f9ef4007f843cc00a6f4029d51c101200dca3304007f88183a001fe143c0029b43af0029b6063b4007f995e4007fa401d8c44101240c0a08c297b07e941fa3)) (cond (Nat.blt j 38) 0x478be94c824197db53a041bc00aae42a02a34072a45e45dd2b4012e7c293e5610a7f838c2c42bc29300a7d82cc1a260ed0a5a02ec495a0a4d81b82b770f40a1e81d340a6a028ea57117a0619c56e10e84c457c97c543a041a320a5c55dc28fb0608fe950824117706b5005a855306a01b0a4e94f429fa0ad12a0a3985d95b429a40bf0ab0a4b029f20af068883a429640b712158293206a0f40f00a1d81d3027b2040608028f85741270a5d020b10aba500a3f169d406dc81a4032800b54230429225770674800adc028e31730618029a11210aac42802a2c065d01a2c4a210dcc2ae60ae73b420a061ed0868167f0a6cc007298dc42a02dcc256855c802740adb140a4cd4d829f30a61230a2fc5bc183c0a5f402e1d14163c5650a49029ea0a7067e83983c45d02dc28c384293c0af0f938292a0620e80a1b82b630a3d802e1c9410749c1df50098436059c8182233f00b8421042982abe195f0506891fca5b2e0e8156c83ba21a0715368ac10af001f82c0c0fb37a7f12a50a3a4293f565025f6d528107d610ed48281fa5432904d8e1ed50e81067ec28e47ec002a7d62a0a9fc382552e8ac10acf4db55b81c2407800985460418690a99c20ed0a5b44ed5c15a80073d81de6368073e828ba7f47fe52a42a96cb84a04296d62b002a6a0f007788036ea0010a9dc28f10a8c42a2f0a184283f (cond (Nat.blt j 39) 0x48cc1d763e6864a21b04ff829f5077d406c2beb068dc29ee0afa4293c5aa864a32b041a3b864a73b04183b4372650fc0a4f81bee0a791cec8f8ec0186e1291006150a79c29eb572075941c334360fb0ad801bed0a78c8f440a4e569ceadce8186d12f3afc8dba7a0449d69e1cf6cac1001d70073d81c6c6260fe0140a7a41efd0af9029a30a794582952ccac1fba5439043d440a7a429311801d5008173e0a9d4dfee95042410a212057f0a3841d6b0719c007bd21d36cec10a00a2fc00a790292ca74b20b06e9d042410fb57a075981f68071881f428bc0050a38c0142a650050a28c0102a2e0040b40040b50040b10030aad80082ab9002ab60aac84e05072a81c6a0bb0a8a01ab006cf14ec1b620fc0f70a2c83e94e81cd3a82b250a490307ed029f20a6c0453f53e0738bee8c824107eb55bded001360c1c680b90a8982ab006ab83d54e028f60ac8c1b3a0a2c01c54dc19b9560066881dbcfba21090400651340a4d82b750a79829640a4a159c2a240a7f03a42d42c42e41be806ea0df01a2c0a6a03cc30a5b00150c801072bc1a56c4297d07b16a0abc8dfc00a58818c29345650a88829fa0b7068a83c43f03e0287e0b30a5b02fc4a43d84c81be60a6982d439c2abc0ab9c2b82a68074d818660a3f02b7b14ea028fa1029ae0a6a819e4065dd5a15a83c81b3456b57c0a5d81830 0x1381ec1f86a5334282b5fb0a5c42bb906acc29ff2036ea0e011a50ae8c02550c810b40a7c42973659742a0418eb0a9982bfb83a542a041d2d00ba54504025d50c15680a6fc1cfb001ef607f881d2a0639c2bf700606d0762c55621340aec41aab0a7dc28235f30a5a4297f1a61a106fac1d290afd818e6874db2b045944f81dba3ec3bc0075300058f02a2f3ae87db43a0400a7fdff42bab001c41b998436e886010af90006806f06c0670affc29be0a8892fd3816844a02afa0c29fa07cc01afe56d1655a05245fd0addc4f84c89a802e8c8c1074a41d790a5b42a35073e41dff001981b41a92f52f84989cc4c02b7557e16306bf01b7807fe01932001a41b01982a2107cd429fb0a7f429ff0a8f42bfc177062f19181e7f06f06bed5a859d6a837790850719c1a6d068f8296d07ddc1da7001a029f607c816941d78074b01b16e9ffc006a0670a5a5ffc2b640718c1cf5fba743907ee94ca410695a27fc074d40782bf7172062dc29f80b7082e480a3e02966265684a800660a7d429f90a08c1fa307c9c2be00a6b41da10a7c429710a59d2e419f0072cd1983b6506010aaf0482536d4e8162406dd42f84fc3b6a1a014bc26d268fb532090653694e810b501d6029ef0a8c41aef53e0b213b0a3c6532dce81205076881d7a00b7323043ec1cad071d44852dc3e44b849c1bf30aba6886c82c1))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x15829b50775e0442bff1b21ab00db724041e266b200b72130470a6d41a7a06bd41dff3ff431750b05d0e886c186db74a041af90cba74804ff01fe70ed8638044b400b70b10b40ba075c41dff06da46d56e01a42867075ac286da864329041dec1ec176074a81aab0a9c829ba17407f901e62079d01df212b4301ad0ed86480460a6fe1b694e8186db53a045c91e03b69da012ad079ba9cf486c152d007a01e322a92ab52c001882b019c20758c2865073a41aa40a58c1fbd124001842b81b601ae0ed964804194a3320b0c01aac00643210658f6cac10829a1069a17bc1ded079ac28ef073941a660a4fc1aea1200b107ee41d775e801d0ad0aa1b80621ccbc2c2d063f42ba70a0f81ff8074b06f819aa066e81ae2079a8364293e0ff0b01bee9482415e6069901d7506ba000a26c2946d8180532d0b0ac18fb245982b360a0f019b8079a019a80054313046ec1a7107fd42ba417a17336f3e506e37187db54a041d720a4e81a7b0fbfba74290405c2901f8285c5828341b20af898901abc0a5e82a280ae8515a528287a0749850a7d85881ffc0db543804306ae16d01ca912b069e05d85be9d2c86c13e6001ed40a46530a0c588429771c28770a7cc1ff9874b52b044f86b82bbe06ae02a2437ee950a411630f40a4ccd383294c60117116a3efa54b21b041db706af1189ece1f6d4e810a6900 (cond (Nat.blt j 42) 0x16af1f10769019f80a9c028761be5bc07d4624613a60a6a829620a8a819fe62a43c3e852907ab879c2ae84eb003f5e0f81206c7c11242cb20a8a4706ebd7f87d96d453e548ef81df90ab9c2060941da10a8940689c81eb007ac90dfd50c82410db4218045f400f6683f145d50a8958958ac78a5b2e928107aa82ae23ff4e557f3e31b60ae9800f60fa5588cb687a91b82abb1e307cb41d6716a1b53bf0a5f41c2b07aa41b370ab8429ff3a00a1f42e02a75064b0193c3f413916efb543290400f42581e846c0aae50c82075941ceb3bd0a7f41b35003c43d029c3dd1b018260cba438050c01e330a7f42abf5f4082a7706c9d4a483e05e606ab81b331b40a9941b280a7ec1d42905a029a7003c83b43d43b0d1a706de8297806e907ad7cd0bd69d1e0ec42beb0a7e86cc5d42c215e1873b42b07d50c4241a7b543a042a6d1a70fa4b4532b20b052ec1ea40aae00183b43c09078b429f70b0b42ab91e41b91e0068d01a7406cb16850dc1e2f0aadc29e3101b7f5ee1e6077a57f52ba94ac82c11781aa00d4213042b790a8f4ed46bc1b20003a43983b4d1bd4610aab86d81c7a373075806892c14e81bfe4e10a8f02ac6b90ec28601a35fa0985408047881c210030a1e000c2c2100407800318386a590ca410040780031ef0020afa000730785c29b6082820075d01e22069f400bf0b90720be0bc 0x1a53db2b040304a81a44cc1a84b450a8f1becdec2a3817500ba54704de42cbe0a8f41d655b30f007d941d250a2d468bed0c42410aab029b41ac97da43a040065204bc4a41a8ddc2cbb0a8e81d620a8d18e025b00ed07d881d7c0a2c85fc7a82aaa0658429b2065c50a45b868d7001904b81a87181981a42958dcdd82a3300a86450440aef07cc6c8de93dc1965076b81a6e0abd0021d0c411bb07afc1a290a6bcf84f16b1ac1f90db431804f940068127065639072bc880196306ee5ee40082c68002e04944a018c1841981807e07c5be460adb19881bb70788c1df11fe4e66878c2bb3082a316313ef637077dc7b800b706512475e1277c50adac1bb61fd661078893947882bb26b51f06f8077c02a2e6251f74ea06ce4236f077d9bbc2a2c5f30e04611e51790b50a6e000b61231260fd102b6a06ed47f07bdbdd9801def46d081b625d8cc1d7b1a71e4002d4488494363f0788138c7802bb00ada41bb40a6b836e9ce011ed6f51f44794e6060a12a82a290a9fc2981da90a6d419fb1760a9cc28c00b30fa1200611231ec6f41f3102860076987801d78075d0282e06ec988419fa1e11be1751f90a9c82bae0a6d16f828786b107f4644630d3981b351e4471091a98c01b3f43d060d82c42a2801864da9ba82a2743c0b0003e1f0b10fe12171a6420a0f97fc7a9bc81bb01f7075c86f02bac)) (cond (Nat.blt j 44) 0x47d9ce908681077cc2a73005a82a81945b41982941bfc263142b3866b0f10aaf03d18f402e950c1077bc1df12210aacc1ea90a9c47982a7357f0abb58981e6f1f167963812564df81be11e70a7ae5fb696810059059c2a018829c1d49b8a074c47ec98c9a4806fe429f3260625965cb2b056b0029d0cc10accc2ae90a8ec30aadc1dfb638975ca4b041dea0aab801630a41667c2ae706fd48f199028bb96c754a071d76cac107a842a6b06e801b751e967343c0e31b60a7d43c04bc19710a9a4013d1630da4318043b690e0126506c0a1f81fe00a3901e7e07a802a660a8d01cee0a2b02920108dd6902ae206df41df4b54310904196d438fb5420905aec6cc013e0790a3ec2cb80a9a41dab1f90a1ec2aa50ac9dbf81c69061b0192a0a9f65f690a8126f62d1f90aab10dc28b0666067a80072544f01d0e902a610828bf076f449c78429ed0bc1ae0f5004c81c41c84ec1ccd0a991c8ce8c2a6017d28e882ab6143d021ab3029be004c41c01c44e84dd30721076260aad4c0a98dc88e882a3f17c24e841d3b0b3b8606fa429e397ca43a047801de000a5423041a790aa9cda81c611b3004b81b41bc537f0a8f091791ec0db5318041d370b65201b70abf48901ee93ec001b04b01ace06d37d0a8e871771ea074d82a3e0b3842a606fd0a3801da8074a01a761f3141c601b61b00a6f94f01c3e (cond (Nat.blt j 45) 0x40243a019bf0080e72ff0070ac980182b270050add8010af000c2d2f0020b4c000840020a89c01a02a01f3070c81fb6001ec381217f346081c3127863d6b11089c1e2307a942aa7002f110bf07a305a43db2b04293d0a48c2cfa0aa942aab077b48ec30aafc1cab27663b6af00a7437048901ea2001dc2f02dc293b0b3e02aa9077ac8e41db10a2ec2ae52b00a6f488c1bbb6ad06c889d01ebd73e0a9c42a250749c293d06ffc18400b817d06207617a1828f249a9802950dc123106bf4f8a5d76cac107ae01bb70f1536cac16ff270070a41ca50a3b41a27002d05e428ee6a206be83e07c07c41a260a7e028ec06fb800b31787e10b3942ae743a542a042b626670ff005c02b01bc2ba5cf6cac10b28c2aea0a03020b3882ae40678c90ad81bc829320a2c81ff40a3e02a680b3bc2abc078a01d220aa802af622a076a01de8078908cce9c7d87c01bf60a7f1cd49ad6e0ac1a887c81ca406206f88b0a7d00101b42cf41429310a2c42cee0aaec2a7f0b2d41da7077841de722f2320c9a9cd01ce70a7edff41bf500a8421048c8006b082c05c830a4bc2cec0a9f41dbf0769c1da50a2bc1eaf0a9e428f50a9dc2cf262d11c80b0abcc1bae0a99418775b20a2f53130065fd1a946ee1e6001a88e47d02ceb0b2d02a7c005b42b81a02cf006ffc9998ac90a98c20abc4b076c49a400686295b2 0x10030850b62000c1a0b42200406506c4bc0045c9a400d62ac00228aa006552870611eb0e41230b0065706063071b02a720b35f26352725324310b853a421a0402c840c1067c323b6968107e3fa2bb0aeb42a7d0a99c99721f6c6c1070d000d9078e40083f4297000784e6885831e40bd0fc70d541c730a9b4ae82b09ac2b42b336f16b017d0b13f6070e48fc2a6307a0020abe800bb1991b90c29c99c98c1eb72b00ae9e1ced02c14e6061c80096747a00089d00086f81cc030d1ba1bd643e1a4c1dbc0c1d6a1fc6bb2aa27857b07ad82ba407dc03811dc8f65f6d0e81004383d97245442d01e6a0b4ec03695101076e51bc3881f6d22e0ae841c3b1780a9861a9086810a12600023950a9003353503c851c2c1bba43209058e81db54b007da49c42b7d1f50be22a070dc5d02a3d07abd6f88ec0146c9297dba4a040182b01de60070aab401c5067cc01839819200080acc00242ab9))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
        exists_eq_left, v293, v3038]
      cases h 1 2 5 <;> cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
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
