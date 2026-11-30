import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,false)],[(1690,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4032ea04100180032a614101e07f00ba9850401403ee9d4101700eb975040781e402ea5d4101100dba650403c032e984101000cb96104006600da96504006400da96304006200ca96504006000ca96304078032a584101c06700ba96504008801906400ba9630402d700a98640402c0365d90100900b97640401d100a97640401802e1d8010040730098764040000000f041c00261d88101300ba9570404402ea5541001a80261d5810000002fc100a9657040065009874604006e00b654504006c008654504006a0076541040000005f0402ea4d4101a009873604007100e743504006f00d743504006d00b743504006b00b743304006900b743104006700a74350400650097435040063008743504006100754370404401950dc100f0065435040000001f040261c98101b00b74250406402dd08c10170075427040100195094100000013c1006542304007200d732304007000b732304006e00b732104006f00b432004006d00a432404006b0094324040069066007432204009c0019818c01d0c801001900190c881001880190c801001800150c90101e005432204054035cc4c101300d731104044031cc4c100f00c73110403402dcc54100b00b73130402402dcc44100900872150401c01d085c100600832130401050073215040000007f0400002bc10073213040000008f04010c8081 0x4026c0aec76321904026a0acb7632190402680a376532190400eefed76090400ecedc760904007dfe7650904007bdb7650904007ee7642090401ea077765420904023bfe73209040239fd73209040237ed73209040235fc73209040233ec73209040231dc732090400f8ba8710904006ed76310904006cc763109040227b87210904006176521090401e3e7421090400627642109040220eb321090401feba321090401fc1fdf7321090401fa1fbe7321090401f81f9d7321090401f61f7c7321090401f41f5b7321090401f251d8c84241004903721da010048832a1da01004805bc3a61da01003f85b43661da01003f05ac3261da01003e85a4261d960100316000216c002127003d4590261d9201003cc588261d8e01003c4580261d8a01003b026194a01003a826190a01003a02618ca01006e43650ca01006dc3250ca01006d42a50ca01006cc2610ca01006c43590ca01006bc3190ca01006b42590ca01006ac3150ca01006a42d50ca010069c2950ca01006942550ca01002cc488261d8601002b826194601002b02618c601002b43f0261d8201003e8261d42010029826194201003d8261d0201003d0261cc201005cc190c8201005c4150c8201003b8261c4201002c4036ea4c1002bc032ea4c1002b4032ea44100d00eba850402c036ea14100900cba850401c032ea0c1005) (cond (Nat.blt j 3) 0x75d950a4100c946cb1d950a4100c8c6c2dd950a4100cc7fb5d064100cbfb6dd0641008e6ea15064100aa8ad6ea58c641008d6ea18c641003948ceea10c641009a6e990c641006975d90c6410068f1d90c64100686dd90c64100bb45e9d950c64100cf3f71c864100cebb71c864100ce3b6dc864100cdb72dc86410022b700ccc9849f2ea5c864100cc72e1c864100cbc7eaea1c8641007e2ea188641005c371d88641005a3f1d486410058edd948641009baea508641007baea10864100b87f9d0864100affb1d0864100af771d08641007fae9908641004ebdd908641004e39d908641004db5d908641004d31d908641004cadd908641009f84add950864100bbbfacc864100bb3f6cc864100babb6cc864100ba3f2cc864100b9bb2cc864100b9372cc864100b8b6e0c864100b806aaea0c864100af8afff9cc864100af0af7f5cc864100ae8aefb5cc864100ae0ae7f1cc864100ad8adfb1cc864100ad0ad771cc864100ac8acfedcc864100ac0ac7adcc864100ab8abf6dcc864100ab0ab72dcc86410040ec00a7635040087f802a72a8177ba732190400c3dc0106f80147880147b00102f8025d4d410021f7009f89fc6aea5cc8641009f09f6e1cc8641009ebad8c8641009e32d8c8641009d85e2e98c8641009d2e18c8641009c82d3dd8c8641009c02cb9d8c8641009b82c35d8c8641 (cond (Nat.blt j 4) 0x40426549872a04042f654872b0404a342d546432a04043c742dc1b04047b47c732dc1b040438742db1b040477478732db1b040475476732cb1b040473632cb1b040471632c71b0402b3762c31b04046d832b71b04046b632b71b04046946a732b41b0403ea529871a0403e8429871a0403e6463329871a040461632871b04043f321c70b04043e732c10b04043b321b70b04043a732b10b0403ba529870a0403b8329870a0403b6219870a040431321870b0403bd26a654710b040268652710b04026b642710b04026b632710b0403b5546210a040362feda969040360edca96904033e369edba96904033c367dcba96904033a365dba9649040363fba9549040361eba954904033fdba954904033dcba95490403a133033bba9654904037f2bbba8654904037d22afe7654904037b228fd76549040379226ed76549040377224ec76549040375222dc7654904032232dcba96390402adba8653904013dfed843904013bfeb8439040139edb84390402bddba64390402bbcba64390402f42ffba9643904027fba864390401f3fc764390401f1ec76439040279ba8543904033b2afba654390403391e6f7654390403371e4e7654390403351e2d7654390403331e0c7654390403311beb7654390402be2e9ba9642904032d2a1ba6542904032b1b8f7654290403291b6e7654290403271b4 0x100fe5db6dd28100cc32769d28100cbb1b69d28100cb25b69d28100caa5769d281013b2a5b2d2c1014ecfa1d972d2c1014e5972a128100c8a5b29d28100c825729d28100bf94cd9729d281013813aea5add2c1013a6a56dd2c1014b5286996dd2c1014ae196dd2c10138ea6e19281012da5aa1d281012feea7dcec100ed5d93b4ec101485953b4ec100bb7613acec1014af5d3acec1012d6ea79cec100b9f6139cec100b972139cec100b8ee139cec100e81d9770ec101282a5b6cec100df1d976cec100aeea136cec1013ad9536cec10128eea75cec1011daa5b5cec100acf2135cec100ac6e135cec100abea135cec1012fd9535cec100aa65b69ce8100a9e5769ce8100a965369ce8100a8d9369ce8100a855369ce8100d81d972cec1009fea132cec1012bd9532cec1009eee131cec1012ad9531cec1009d65b29ce81009ce5729ce81009c65329ce81009bd9329ce81009b55329ce81010b90e6a5adcec100ee6a1adcec1010d6a56dcec100ed6a16dcec100fae996dcec1010bea52dcec100984ebea12dcec100f96992dcec1011bd952dcec100ff25aa1ce81011815261ce81011a59521cec1012e9cf550a8100fd2a5b1cac100fc8ff6a5adcac100feea56dcac100fe6a52dcac1010f5952dcac100fd6a6e10a8100fcea6d90a8100fc6a6e0ca8100fbea6d8ca81012a4fb6a6d0ca81))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x40525c9edb8a0405f1a9edb8a0404ffd9ecb8a0404ffc9eda8a0404fbd9eca8a0405e962aba9dc8b0405e7ca9db8b0405e5a9dcb8a0400eedb8fe7b0400eccb8fe7b0400eaeb8fd7b0400e8cb8fd7b0400e6eb8fc7b0400e4db8fc7b0400e2b8fed7a0400e0cb8ed7b0405b95f4ba9ec7b0400bcdb8ec7b0405b5da9eb7b0405b3a9edc7a0400b6b8edc7a0405afca9dc7b0405ad5e8ba9dc7b0405abca9db7b0400aeb8dcb7a0405b7ca9f76b0405b55e0ba9f76b0405b3a9fe76a0405b1ca9eb6b040577db9e76b040575cb9e76b0405abda9e76b0405a9ca9e76b0405a75b2ba9e76b0405a5a9edc6a0405a3a9edb6a0405a1a9ed86a04057fa9ec86a04057da9eb86a04057ba9ed76a040579a9ec76a040577a9eb76a04053dcb9d86b04053bcb9d76b040571ca9d76b04056f57aba9d76b04056da9dcb6a04056ba9dc86a040569a9db86a040567a9dc76a040565a9db76a04037dc9da76a040538c9d876a04053653fa9d876a04053d568ba9c86b04053b566ba9c76b040539a9cb86a040537a9cb76a04052c535a9c876a0401128001528c0152900110c0021d4d4100256b0023750148d4b14dea6e1da81010a1dbf2568101099dbaa568101091db6a5681014bea6e196810148aa5bad2c100cf25ba9d281013faa5b6d2c1015b61976d2c1015acfe1d976d2c1015a61975d2c1 0x137d0ca52080444bb642871b0419e96e1928100ebc3f6e960107ba5b642a072bf6da81edb64390404fd2e643a0fdb848043f6e1a01248b032a10a010ca86580610adc6c12b7edb7109057b8df001b54fa3b16f100db87505c772bf6de810a8cafdb8a056b53c50b00329d901356c81a8e4ae5f75e706c3eba64d73b07276a1a810feda68076a3adec101d79c1e26ec005983f0ebdc013c8e986a53d43f29ce010fca9280419803f2a5010fca94804bc03f259601552e9b8725b5d2c15eac64d73b04a4e44394212e11f15f13e92b72b10fdb65804709421080528026150a01854b73b0469c3f6e1601db8e76b0405795712e4db6e73b0401780fdb738043f6dda015734b74fd3f23e45b04579b21b5cec147495a874a043f190a0100ca8710403f21901c8feb7a04000edb75043fb5da010fdb72804681bc0036d0d41472015f03fb6de010fedba8052accf049d6c0035d8d413bf3b136d3f337d5600542108042550c6010a80a646033f57d0ca642806192dcec1138cafb86a043f2a56010159fb67ee2c10159fb27ee2c101597727ee2c10158f27fb6281018bea7fb6281014f767fb2281014e7a7f72281018a6a7f72281014df67fae281014df27fae281014c7a7f6e281014cf27f6e281014b7a7f2e281014bf727ae2c1017ef6a7ae2c1017e72a7ae2c1014a7727aa2c1017d6a7b72281) (cond (Nat.blt j 8) 0x11350605610b40f60e066567a0ff5792aa6aa47e0b50b60b70b8010fc9842e44842f42fc67e35a47e74bb6d086414ae53fc96db4b05abd9dda9c3b11ef2a36dec10fca868040208f5df0d80ab106ac4a43720e02664438801c2203d81903ed8e0aaddec023b19fbd4ec936e1d5f53c82d42d82dcda83f2552013793c2ec3800116941a400d0d42594ca0101fb16f9e9401c30ef398c7176dd281773008cd0c1f9d2b8d983fadda01c9db76a05757100c965404ccc3015ec8c1f5714e64ae33448d1df8d290df0dc153320c9532807276e1681c9db65a042bf6ff9da81714f48b85e73b0403280e30c54218058997fb176e12816600c9632804abcc9f276e1a81cafeb8a049dc1b80224784dd4d5090f0a80c2f4f88f80da832a4860100dc0db88a87008841ddaacfbc03f6e90107707553573c06c5614b647e00b8723049bc9ac3f69960166406f40c5cea832e4ca010d1c4dacda428432a55201224007ed50b4095421804015084815ee3b72670a95218076e79cec1db8e73b043f6e560195b832a04053e23f63973f57a098532804bd81d590612640ca854805a854b72b04bc02a58a17b4053a46d5304ee070081c94071671007b87b4190737a3780ca93280432a50a012f41002550c414312ff00a9534041b87c801e9edb871907b6e1c24123362d3b521d635633235ca5d74b0432a54a01 (cond (Nat.blt j 9) 0x56dc4e41ec2f4fa9ce9fd9c8029003b6dcc100feb75052d88cdb5d79cf0600ca5428043c4c85bec03fb6c41179338c9fed6a075939cec12839cee846e8326c5d864a056999f81a110aa6e94770fc303ed0e717610a811405fa2af5ae1300720eb7ed2fb6f516b0aa4e10e90e8643870b050d83b317590a810c52108050861c2c1219430a04fb02a002a72a9c5d874a05f98bd1bb95c50cb176a5281ed8710907fae1c64122646bc9eb86a043fb696016bb13fa5d864a0761b9cec101ef8bb0df8307a6bc4663a80eb0b51805ea27e0f507f06412006375a7bd37d0622eb0a43b17216e706b20600c96440432590a010776b95744633a51fa0e80b2c5db94a0650adc6c1017949e49e85adf0fb741fceb1b89bf1ee0b99b802d847b27fada81202cc2c86b10cd0c508d6a91e42b42d82b8bec60fd2ed142ec2dc05e3277474278743e5b07d3aa6e06fa7b62e46be3a40b400ca95404032a5481683c89e0b072142c02bc6a4d43042e4205a70aa0b30ab2f82ea0feba58042cc2dc4c2d939cec1cafeb6a0405be7b02be6b806b06deb8421904be44b403ae1941098420805891a97ad9086415ff063c5db64a04073c7aa60ae1ac8de0dd82d0400ba86104daf6e3ddac16a20634300b40b5009a42c832a1920100ca86404ae44881882942800266396ad189f996955ac03ae1d414f2bfade812f2 0x468001cc40410a81192a1ce814c79c5a01cd2d3593acec10a007f01d815903ac5f83905f47945ec05253280c26ae5f012307e4393b507a117d05f4701490c9832594a012ee0feda98076badda81c5da64a057dc2a14f0de85e3176a12815a95ee526431a041cc1dc03204fd56d4330f00c95428043c004fb0e92fe1b80642108052062c55e15b10c90c03b448c3f2592010ed1e20c95408043bb63adda814e395a873a0713618a810ba5ba16201c8cbdd98c3882fd65d865a6d3a1c1ad07a06516e0fedc480402dd4d413fa4d073e53e53c53a42a4284240fb0b93f82fe0985408044940254c8810095326043942a92cf2a35dac1c9db75a043903944f002e14d410e547262117600b863105c9c0218c9816eb16e0c42108042548420194a862a0614adc6c1165c4d852a04fd85e73b0402e706094ccdcb4f9540b3445e15f525fc0e95f837fc54d73b0438c03215001061e02a05f868db89bf42fcf94380cdc6844b952c194062f2e32e406088cc1ca8fc03fb716010fedc68043fb722010fedc98043fb72a010fedcb8052b83fb2ea011727ca1335bc13e0a007b0e20680670f93ef0fec95804873e7240a81875ed4bc2390617452be071cafed8a0530f03e30c2d8cbc3d0d0f9285db2bfb5a8100adccf5fdc29523256ff1750706ef242c9a9996f147f1245048d184a3802b66232b7)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x17ad7a57777e81aa1d2c1e074101f04ecff9ff86dd3906bc7e6e1b9cec1dcaeb8b0406f93ad7bd7a27a600c763504df50dcbe73b05000e7635041a52a1e9c691806409842180418e73f57ef00b763504df4defb72dc24126353b84cb32a06532cca810600a94218077239dac1a9c864a0403a03a107006047f23a2210a421080419335f85f65f4064a019264b44b24ae3710fec768043f71da0133b4a60fdcba805ad98c48d3b72e1e41dcbe76b051b432e1960170e0fdca4804196932dce81a4cb63a0693258e814aea9cb65a07b72dc6414f8dc9e76b04258842010fa954805ea4b862b71b048f7b7218e4194c862a04013400a954004b476538edca42904032a508116f00ca84004032950010fdc948044a83f7212010fdc548048f839c32e15201feb853904073d096f051fb01a81a90cdb73adda81303f71960124ea4033933e33c67d0fa2370fdc9580538da803f72de01edcb4190402dcc0c1edcb309056958d9e9ddbce865721d281dcaeb7b07723adec10fdca98043f721a01374864cb3b05de400fa67d52e701c01c41c81cc1d01d54881d879c6a02d1b062c8187472d6736716376331e63e01e43b2518c46cc3c030fed868047d81dcd946b45e84803c58b9dddd9d5ac032e0f80fa32b32f3be1e23b062f41dfb2575d2c11217770a86643ad1c3f83bd8b1dd5d956f55a4150c4201 0x153200ecb8304eda972e12812e2060f2972192816fadc8f76b04a10d0b10f85ea335096310804183b21a9c70da864804076c0fec85805bfca841b09aa172d92810da8428042936bfb228132e0fda9580404a1c86e73b0437210a01060c498d6ffb2dc4241017ccfdc1935061951941879463060f548d78c187f1a2500372e90113b541ecc37b6373faea812b008bb8500fd1ba7ae3ddac116f0cb8648048c005ed060841a837259601c9eb76a053e4192d06216c7f02374612384ef0609d6d7fadc42417af238578c9eb84a0437250a0101cc1de1b8b72bf9ec12a523a01fe46c4fa4fa17942e02a019270624e74ef435060bd3d5a4d6d418730fdcb980403b72d4106c20a8c1b8032e18814fa0b3061a01834060c90d3b72952411700ca950804032994010a700965020429028c276f76112d1bc1e21bd2f500f84ae8306f27c1bb1ff5a72001a872b3bf3e05ac6bf26107f063f90b018264ec4e64be7f66b7dcae76b040329950185ca64a044a43f7216016844ee95c864a04183d07f2b40691b513e5a17f7eb87109053895907bc00609c7a54b73b0418be01f9dad81d818f54237fd403f729a010a206290eac52727ec6b16ad3a7064681e9c063642b71b0418e495cb64a041802a550a0100ec81c418f03fe7f83a55c03f72d01547e0e89cf17bcc80bd89a003b07e03af07f06f4ae063b90) (cond (Nat.blt j 13) 0x47db72e1c241dcb871904fc50bc88c1c9f95cb068e1935cec132db64d73b041c90e6a7190a8107a0cb642805aeb2db5cec11c32e54a010edb958058c4294842011fe664b9d842a0432e48601012901a200f35b7b95d74b041ac3b6e4a012ac92b631a048550c2810a92108040062bd1f91fc032e1d417e1066f13a818e45aa33900cb8730419f80eb5af0639c18e90f416c102fc1d81c5080047c7772ba46decb8719046fc07bf47a0b26019b84e606380cd9699d00da76404507e062dafec7a07b2e1c241183fb2d2010018a50ec0ad1643f64381f3a5dcb4a04300edc7304ee0f88ca80062883a419ac7ab678864c73b05189f1b5fdc871907f721c24124fbb2d39cec140784372d46013146d0c28195b431a042a5442010018794697b30e20669c18b74b7073750f818b3062d52d418af5757803fb2d81786cdde59a1cd4facf9f2d79d2c106000cba50059676feb8709047841832e39dac1fdcb87904a88372e56010dcb5280402190dc127e643871b0436990a01131631870b0463fcfcb6439072db9cec195b642a054ad8c68126201d00da9540436a54a01217b870da52080697190a8100037219013f30dc6428056c64e73b076bfb1a8100183e429065b0187c47c60372a56010a642200fecb40403b2dcc117662b3ae00feca4043faa56010feca5805ce41874062a91d0186e526 (cond (Nat.blt j 14) 0x1061cc2cc1aa306ac81a7006a943b72de0196dcb4a07f2d0864100cb4350508eccb042c10fe965807fb70424196ed74a059e8072352152706a8819af0fb5cac84c803259401503b71960118196b065a5bdd5c54fc1a7a0698c02dd00c1063fc186506184ef4dc7b6bedec1070531fedb40907f6d086414245c99806fc5204ff2ab066a03d04ace3ccf0025948812a93c1a2914c0ca521804ceda99b836e1c4241062f900ca87380404fb73573327f36d4e60692f63b7fb86439041abb060dfb6bee2c1fedb31907b63edec1321936cec1372bb61a813b0013cdcb89fc197c0e80ff000003f043b72560172a2763640eca9580403b2e9013ae069ac4f988819fa20197e0edb86804fcb2bb6e281daedb8a04ea48c8a9c3b699601069b3b3f6ea813a67eea64db3b0404e9065accdb6e190e41060a57d0e8f2bb6da81caeb86a045676d90c641069f0187c1b8fed310904feed93b4ec127100c91724032e190147e422061a80063c13801a711370630608c19fe5be52c2ba064997b0a37b062248065a83b72a60126a2692fb0edcb98043fb2e601cadb86a04884c3fd299d018657f1c9edb6a04be11e0e0edba5804bf000608d2e12e403fb71416dfec19f6524063fb2e190e410964218041a311245e807743900edca6042b02b83b6a56010ac47743b3fdfedb87905aed0f12903b72ea01 0x41a3e0638cfbc18e51256f2065f50ec1af706cc57475479602881d8528d0e96328043658ca0106dd96eb4b041c92342b4036657e57c77a067917d17a81abc062edbb8197943706bcc18bd068e93516a15581af106c8018bf3eb471062841b99067b019e243fc95eb4b0725bad2c10770fec658071baa128162a4a31ab4792690760785b401dd57941ab7062d9b00fec94056fbb2bedec1015d95d1dc819bc5ec5e206ad018b36e6065c50bc1aeb062d41a322cc5a034e062e43e51b41a96d96e01ae906be0187d061dc19819b80d0d419c1a42903b71da010b720186654077000fed940765bacec147d00d9652058f43fb59601d6ea84a040336062d95b1da95b819b45ba06b8daf81aac065a509c18af3bb46106e062c43c51941896b803b2a5013ccb545e3062a818ac068a403fae501feb4219055d403faa501ea8fb7b0403b2a1810eca7380419e76fd00654310419b400fedc40429c1d3fb6c424132526572a12816bb42e060b97ec3b210a010018ab56153f73d0669d6dd6b41a7f06288c88eb9ac4193c3fa061f81ab600864320518c3b2596015a596c874a072bb6de81dcafb7b0723b6de810feca98043b2a1a017370ec86580433d08d0af21b6d2c15c06a6065f16881a74064c4fbc187706aae5bb1d28196edb4a07b3f6de814c053272e57e069c0186f00fb87504fc03b659601))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x173c0679d2941b610ad4bb4b50a2c86eb4b0405ea064d17a1795f981a3063606ca01929660332a3adec10ab96ca84a04186e064310804aec1b3a06da4192862d0ab063b19dd520cb01982f819240b7737067892801a6777d4a61300a40b800edca205cf1888e0bf0e4fed7109065bb692810eda8680690b5c6c17e095ca42a0419f52f62e001781ef02068998b01afe063f42c12841a828989805bd06dad6fdeec1929782d81a2562b06bf4192216272f066e91e0192000b7415041ba106ccd8d081c3b72e201dcb4219057f97f01a028c3f818ad07837d07c0eca8380439002a10c41ca4db3b0403a05b67b40648970af067fa5bb2928172762306bd419b2470068dddb418f6063e81b2a06ce41b2c62d7a907206895446e3765e52b242b303fb656010fed968057ce576a128138f00a8433041839edcb4290418bdedcb109057c59f690b2c6c107707800fecb505eb418b00678f693acec12ad95da42a04b8805ac7a8063d16a819f26220664392c28d7e01aea063bc4bdbf019a7465068b1d8818e906bfc1b2e06c852cd2dc8062d59e17b06bc1cfb23edec1fecb109065bb21281842cb1b0406f7067b57cc1ae50668918018ea06bf178c1eb6bb2de81ecb42190405a47a0067a97c01ae2063841d1bd0197f43d0639c1af90689118c2c81d41cc1dfb7f2de810770168819e85ee06b8018e1 0x127d00b8713072e1c424113953b2a723d358a40060bcff55632633441a6d38606bec48c197073173b735142d141def5d97ee1c424106ad1fe004d8c460c1a2c065c0196e4ea3ed121062ad3c898cc803725920152900182b3f962e283654ca0106bd9cb1cc02bc36a55201068a9cfd3981be0001828068cce62c62b00ec98504906994606bcc192a1dcf41aad069cf176592813681019677287320ab2dfc1ed019ebec87109049c04b98809f0372a52010096260608d89c036595010649436550a0173706a9c36590a010648403659101068f43f65920106ba83c938c8e93948cc8d0196100feb7305bfdca53c028836a50a017e67aa267002060dc05fe7fa06991db99a81b7306cf019f9064f52dcee81f43d5f28400ed96204d00fed95053acbac2c93d42848b407f75fb5f90698599c1b39064f11a074fe064e99c5d4c1e83c9dac19f64b4069edec4193863796d874a0440b70f812477252396ed84a05ad610b6c6c146001fcdd9c1a3d66306cd419f24b00760ee6236440639890d8064d81b6c2e622f00edc9704a0780ac017cc193f7f159d941a3b66106ccc19f04ae0740ec6215c03b29dc10638c193366a301b6706dd82d98e82dcd0622cb8c8b0af8afc372a1a017f10dc86580470fd9658065b72928196dc74a07293acec1dcfeb7a0418ee0019365ec341a3263806ca8192b3a8) (cond (Nat.blt j 18) 0x1001881c32d9fb76a0729b6cec11803f72541dcfb76a045ac689df86d0037250810fed9480406a3061fc3b299601070a85c83b6dda0132433b7edda8113d095844a8589de11bcce80067a81c27156a03b6a16011b31c18fe94ca62a04ea698b6c6c106190046517900eda670403729c4173b77146b0fec9480727a996810003fb71812ad00c0c1a6f066cd4b767adda81063b4007506a88a06c995e5df1dc8372a120142a4ba52d7bfd9eb86a054a41a650698dbc803dd8d41ed9f76b0420e027a2a6019b41a60eb8f73b048a032e0ca01060a40081b61001ac186543366806cc5306806429c5d4a195056c1a64066b019a8066994881bfc0638c18b977d77b743b25520136f73e28cc836a196010dca65804b315c400618419d991980f4d49154049c1b2d06418188365906017c19630658419370607763419a70668c19a12c61039418e6738006431104cb4cd837299201336201a2356d4a01c9840060f598018ca065f81b2906000fda94047da8fb7b04197e06689a064f9b77106b85c064f09353f8f00edc9105c069e019b70609019ff7e847c27323d94ca63a06a32dda81caeb76a055980718e98e43065e4fd97064dc197d62f1084f9285601a7413f94a873a04ab1201a060d18e18dd3064dd476a06ae95064d43b659201153d8700edc96054069c01afe73473e0b75dff1f8019f7 (cond (Nat.blt j 19) 0x41aa606a901aa206a801a7e069e818af5ba5a106f6a61c02194d410cb86380432a18e01072c4186a072981c148cc1c1cbd071f81a61068f41ac1b41b82b01a277ec0c1c48b0efc5b81ec187a94dc63a0404e40b4068ec2a81a3f06c0729002994d41447dc037299c122894da63a041d804bf4e206eb80372a40106ea418217fb7ff7f90a75273ae00da942043a4c855e0ec03b725201321223323072d9eb85a0400ab4ba4bd063bc1ba94f8071edac00372a50100dc9670477fb7f57f97f329484ea138d5cd2d1387276196814e35a7ed8f76b052988941e327b61681c9ed76a061535cec10688400a3072a81a2c068a81a2861ccadb76a041e01955068003b01bfe06ba81b7d06c841d935a24f006b901ae006af81abc06ae9fcdf9dfa5df5dadd841e43b2a12011a64e24a15a423a3fb73eeac11f66b25394e2feda879043b68ca011d0ab27b61a81ed8f73b07fb61c24100da83104187f0ca83280406bf06acbb3faea811f4072db8f73b07f6e1c2410eb83280418790003fb648112406400dc952052001a22071a81931064bc19270608c18250ed9548053fded802a18cc1071d01c3506ac019f8067d819f4067c802dc40c15340042102043b2dda010dcb768051678a8db76a0425504201066e019b477d183b72a2010690dca858046ec3f4192d28ea0ee4ea4187594da62a0698b2c6c1 0x55a01aa0621074a418a9074d018af0629418b3062d419f9072541aba061cc07a056a56732306b8c18a2173324067e1dc41d334040770eb8548042b01e43f2a77216814090159c5c01981b3c06ce81b38762d9ec75a0403f21d41183e3b6bf22c10158018a7061f5094182a72e16813fe3755fa6a9443721520106b0eda948041cf6bb2e281074ecbf76b041aa50fec848072179cec1014e01875061ec3b6a120123b7f2ea81cb85219043ac1ec00689d4dc2608420106781bc419e473d066f81cff74de93f41aa56c3fae920106b81ba4b532a04640fd913d1e0fc036a14a010da8548051f7ae1486410610dcb8580533237d2a8052f0fd066dc19b9066f42a54ca0113895cb63a05b91ca0fa7f71c424167306382e0b1c6c10c3d0d0ac95dc63a040066d5bf019b35f60feda480578a936e0a810149948c19b06e1066b8da8b3019b4341a75066c9be5cb41cefa95c73b04f9ea7219681a9ec65a04254c820112b3beec63209045dcfe76a07b73ddac1069997b1ef54ad6e5334bc8f479a9ec85a04d013e819a76b806694d8403fae9010fea9480419a9b8ec76a041a697210738ea7719681b5dc63a043f6a520100eda9006a7b6d6815af1cba2e171cec146e0db854807b23ddac1854c73b0767b21681036bf2e2810dcb848072ff9da817aa068cc04e90b9062b41ce606edc1bb5535641afe))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x16a36a6067c81be572f6a73fd7e106b9cba007ed33400dba5204ce95a8006fecce1eb9181ef00372e1c110372e960101f9c18367f0070d818fc01f987a8cd10d5ea018f9377070cd89807e606fd85f96c01bb92c5e05e41be1063901bad06efc1be3074fd5258ca81064cc1bae1307ed5ee0a22e5771ce81065d0801f885ec1a37075d818f5063ddfad1cdcf01af4068ec6ddea1d9036e19601070d01a3877f068d01d68a4b862a0692e18e81065ba92d8ca81200194844146d5e706ec45675171fedc70907b73dcec1127065b25770ca8101ee97957d292e0ca81065dc07b7068b9dd41d6b063b2d8b1c6c1862c71b04797fb721e4166c07863ba4db62a04006ac824340c006ebc1bab06fa8401ec1ec45a4cd01af4062bccd41d64063941a2906ac18c41d39062e4406fa4258c8201b86c73b0418af06db81b6c06da85a5dd0e542e9a12c5807ad7ae57833106bc41d61063803065b819740a95408041d818af01eac1a667ac573074fccbc1aef062e90c4372d960106c881a2377c3b606aa98ac1d33062cc69018019ff00cb863050a0d9d3b819fccb8f76b0418bb071b50dc3725520142c175064064d018aa4b64bd2020b376d2c1ae30a207f2807a757113e06ed1e804fcca81aea062a45e8cac19ff77800d974704035d514154600dc75307fb1d4241069a1da367b1da8120d0ff2407a0 0x4183e076e52b01d3b06688ecd16a03bf00cb76404df5148ed8032e1c414819e44277fd063d0708ea879c0060ecfe7723f9ec106dac1a3a6e07b73b90db952804372e4a01b95c84b040239060d8eac197a071b01d727f36ed00fed75045d02841b665a83a43767ee3abfecb879043b2e56013af008d41832071a0e91ef41d2f7e706dc4193e3f57e1069c01a6e066c9db4a1461c877725ba40072841c61234060c5fb81d2e068ec1822060801a6700c7615052941bb306aa01a7a069b81a6c06af01ded070a41c68071f1dcd48dba7218c424166e06ca943f238e84b7be7ba76a1c36d90a0100db76404036e190100db87105dc3b63f1ec16e1001b6e22c3b137c7b276e7ec42e3b2dafeb6a07fb0c4241b64ec3b0402283fd483d1476037edaeb86a05998dc4dddf9fabf6da81760001c32225068e1fcc1a7a47706fedaec1afd1c1a2c06e941cc1bbb06ee5ecfabf5da813f9001cf0071c01c305e8223074f99064b018fe5b600d761505adc1ba0069d41a67068841aa9062a41db806fd80258c901071a93c4cedadd2b58f41be100edc3504187706bd83a990a012f600ea86405fc9fb8d8dcd3b23f5ec110da5fadfa41abd065e86763fdc310907abf722813f0007e80372e141dc8643905e88fb43aa54a01eafcb6a054a58c681dcb643904da98cc007080cf5ecc3b2e96010c03b6e9417ab) (cond (Nat.blt j 23) 0x10638402a0061f41cae061f8a85cd8183b077e53b019b0741e6f072d050710733ec18f94fac3060fc2d32190c641070f15c0186207189000187b072b0187c27f734060e4306f0713ea3e306c075e41c01c8fc419e0072c8dd8186f3ee076e01873077dd3a819ae078b41cb40e83eb3ec060d4fc8fb57bd0f95bd180fe01a9ef72fb61a81066009f4187a072c01da43ed1dcc403b6e9013ab0608803b6d8813723e53ad061f11c0186b6e93e007d06507600ecb6605ed03b190a0106eb5bd16eafdc6a041834433009d8187406ee49dd3079941caa075c463e200fedb504db41836feb643904186706194efdfb41bb5edfecaa04197d790d0b3f947b6bf1ec1070ac0271061b81c7f272077a92f419a1101d6c1834e406ab41aab06ec81c687b27b4065b4197b4fe060c81d10c95a81afb06c5627aa070d1e5fb06b00186d071f89c09c41d6b00cb762041bb0065e50c01c8025909014e1071953ec196a06aa9ebc1aa80779d2e8197e0064313054f9a067009b01a6622226d061a8ed41ca00759c756500da952051b836a542012b34a71f60e706e9c1ba1065d0872342bdaecb6a076bf2da81090e818394ddece9c1b77007c034a747b0099899c18641ef00fedc20425908201078cceb41c78074a01825063e018276b306df6d931cec10608003f72d413fe773060cc1a6016a00dca92051fc0 (cond (Nat.blt j 24) 0x100dba42052f01b7a722721062fc18bb0688190a1c2c1075adc941a750ae4a51a606fe01ae70629956f20619027a028906a94b06199bd129806b01a312212400a95440436e552015650a9420806e571cec106a80372e520194b832a0407780054202041a7a069f02a54820130d6ea0ab001cec062ec18ba2bf062f14c50a418a1062b41e6d078dc1cf2073d14a91b019ee061f41d283499c1e98eb73fb6281dcfedaa0403f71d41dcfed7a040372948100dcba0052a81be906ae29721d28100cba5205dad1951981ecd47662706f941ab406fc569f7239cec1060c1dbd1dda062981d8fd01a6f069c50cc28036e48601b9c832a05ae81fd1e0007380ac8acc1bc1ea1073991801e2b52506284ea85075e818a7078b81c6723fb4c82410b4064a42076b018a20e006290fdc1bf20b60b0060f02bd29c02b02b1073901ae80b40c1a2606d079fc1c653f976a3e7078b81a64078c8dadecd29babf6e2810ad3ad062fc006fc4abc1ce23a60628c1d763fe3dda3ae190e4106fa0036dcc417a7190ea9931cec10ae46c4313a73f6061d8186a3b3dc8fb7b0418334a047f50bfb1936cec100ec86405100a9c18a406fa8aa01de1072ec876106f98036dd181079941dff4f2066dae190c6415763ed074ccdf41d6d062079d01c62070f843f0504d50aff2cc4241465a64cb3b0407b1061940372d0c1 0x1064801e41afb063b01c76328071c13ac1cc1ae706ba52b4da92a4ddc0258c9810ed8658046943b6d96012774a70edca480418ee2c32e55201b95d73b043b6e520107594b632a041af14a95e25b4b62d71b06932d8a81003080074fc95a6070981d247e800192d074f8cc4192e57c069801d7a492c867e77360749c1d2507485cdd68df9928018ff063adf942d85905e91f418e5cb8d73b051f41ae906badce84f92a1264b832a043e9292e760ca8142ea5cb64a049a02c00064a52b41c22070912b867670639818fa47a282c51e003b720c1475063a400649cafc18ac5754ab008642305b2403b2e9814351c1c204aac86421905d8b2e108641063d3f2e1c641edc871905cebfb21c641063853511b4dac6c80063f81d2f322063fc03b72d8106bb15b01a30075a92841c61067f32e190a417b6725073d81cf2073c15c5c995c92b41e37063b99844bcb1696e0ca814c36948601469da5e74b052001d29063e4ac41cf256e063a91f41ee206adf2e084241fcb870905cc7b721c241fec870906576e0a8112a20698cfc00748caad5a018e40678d584032e0cc16fdcb8f73b07723dcec1ec8f73b06576e1281124d9ec86a045fcce00063b0186b47247672a7a56f4073841aaa6f5cb8e73b05be036e0ca014a94384a8275001c33073e4bb018e947953e7a04aa2740a74361ac4018ae062b018aa))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1071ec1c7d5ec06ac01dea00dca8304e1d2c0bf53912841cbe7bc06c9d4e8036e18c17337b12ae4b206a91b841db86ffc9ed84a04abc1cb03b7068d610b5c6c10cb8428040076b91c80065d81c6c071a81c74edbf76b04606c81eac44e32b1edaf76b04cf727699281076c00071c0193aa9db64a05ef56f80065c4cf4d81ef11e419384be00197049eb8a7a933f064cd1e12f4007cf0196f446065881ead069b46a1be958c5060a001c840c1075ac1d35171768009632005e84a9424bb47b76847c001d7c0758578c18f12f712a5785bf32000196a065acc8c193e07aa46914fdbd81a695f2069fc1ded0dcb868041c617a8063bde8c192d4b712208bd4ed55d8bed5dc0065a4196847747876476306cbcce01d2a4710da873804006598196730b5b5069e41de9241e64064e83b2e1a014782e66f14767fb181ca70699057ff070ff619086417a3064891a7f6e1c641fed8719041b2947973d6a82a0001962365075c8036e1cc14716ec074f81d38074d81d3473b7f94b35b8063f818e60e92a34ae6a627e2a027f06bf41affa9d832a05cf80362b86421905fe9fdc1d3900193c36007bc01bb7069c4af57901c7e7f901c981ca633f064f13f47e53812fc1bf9060071fc1a3a341eef073bc1c3b06ed01bb206ec1cec1aa806aa81a6a064b418f9063dccc01e06c03aa5520117a064a018bc 0x11d5841b0032e15010690cb5428049f6d535cec154cb63a07b3f6d681780070c0ae3b71c424154dc63a041b68001d34067a41d2a631735061a81e37061ac1c2d071e402550881636536073fedb70907b6ff1ec1cadb85a04b301cfc3e635006bb4250c4201089b49fd4993c80067898c41e3106bdc19eb0709c8ec8d7b7f2d681078d83b550a01631b70b05536d8e810019bd074a41e2c0708189836950a0100da65404183d060f892f162a06bc019e4070901979070801c2207098187306182a76e168100db85605ad436d50a01daeb85a076bb1da815e5073c10a6d531cec1daecb5a040073fc19b3622078881ae8066f02550820107e901bfb06ffc183407cc41d6c075a81b2b06ba41865ecfd76a044901a2e00ec656043b150a010ccc1536dce8146c06d94006fe0197f06fd81cef060fc183054cb73a043b6e1601ecbfd7b06e371da810ecb8580403b71d41cb8d76b053d80079eccf81c7b339063f41c7900a985705cc15e4afd2d08076981d6606cbc3b650a017b908c9d0441de006ab01a68073852880181da4075901b2d7b8078ddf856c9cf1cb81c78063e95dcaf52c92cc1c7c065801ca034036a18c12f32b40738c1aac06aa9fa81dbe11b9d2e1ce7f6dc42410edb84805fa803a172214acc63bb00197d065f8e81ca41c73063d55c8ae12b41c79065bd2b92bc1c77064ec1c75) (cond (Nat.blt j 28) 0x195ca64a04193a5604f3060800068bd0cc1c6a07998206d881eb207db81b30069f81e68078b41bf6063a42ac0075e81a2e062c01e7d071ec1c7106d8c1c6f181faf075c81d70075b01a2437f3af074d01ae108ec14f5857106f36606bdd9c94b5decec853a07f0061e00075e41a2d079f0507eb81c7a075bceb81d3306b801d7137d074dc1afc067d41d6b075b418af071b81b623b97293a972a00dc6540403699581301c01b2854a873a053c0187f37f3e53f0001d75068a59e01e7806cf81a32071c819e7071d019fb07807fec1c6e071c018ab672062b1dd81b8b3b5062f018e106d074fc18ae76e33f0700715e77250722b32e50734f163800eca55045076fae3f9da81dcbfe7b0773ee168107a180b54e73b071539cec1dcfeb5a0437150a010019ff075ac1e6e071899a1db198c18a1062899b81b34068a01c6a067c41c64071981c6815d915a56f4aa558939f2b619681caed76a04cc01d33caed85a04cc80067ec1d670789d991da0187d079a8187e72766a06cc01a24071801c660691c035d4d4106ae4036dd58106ccadb75a04185900ed65407b7f1da81074b8189626f2a02b25395250019f507584fe41e64061dc18ccad9901b2a067f81c600679c1901fe7070e81c3e074dc1b24061e018b2078b01bba64e0bf06b00db861041b1eb2e1b5cec1326078b003b61501db63209052 (cond (Nat.blt j 29) 0x43aa5460176b66f6b70096512049c403b2cd411795bd081f73069a41a6b2a1076e57949dc9d40865b31b072e194241dcb31090419a3001a70076e41839069bc1ffd069c51d01c7d4af481fa206306e8c1ef3071a41abf063f12d01fe607ec41faf00da871042833079ac1db3076c41dad070981929a8dcb7a0418bc43157957d4b41ea572d2c15b0060bc1828536064a41cf67610d4c8197106da01ab67b31f95a417f6cc42415a4011b8183446f071e018260649dfc3fb6d0e41574069ec1afb5a23a806abd4a5ec159fb3f69a811e41f5004ac18a757ba87db1b0549400699d6d03c04a44841a2a5b50372a55241062ec0372a4c1066c43f81c2e075fc6a4007af42068e019b4077c80076a81a62079c91941a605e56e90c4075f5409aec1e3d063ec1d3f079e069c1c7c063b418ab280076a41a61069801a3f068f1791ba03b69ce0100dca77041d7a441b7107b84d062a0706dbc18ea5ac1a456f068985063e02e9ccc1c250cb7108058f01e76fedb719076e18c64156f001a3b078e01e32078b81e7306856e0751c02e1c0c106fb81bf61c1838010f0b7fadca87090772a1c641075e01ebb07dd418f306a941e6d5a45670b2ca8ed7b0418ef075ac1e33078a41bf2079b81834063569070edbf73b041be9a9db32a040436070bc03b72941101c6c079a03078b41d73063acda4e8c1d25 0x1242a41be907c8c1f39141ff573006ed41973a5cb74a041aab07bb03b7296010a613007346f7a9071ed6f5acc1eedfb8631904006ac8187b077ed1ac1be507cd42833077d01df0076f81f6d06df54fc1dee116c403b7290100da732041b7106888e226069e84b018ab071dc05fd1f5069dc1dad001aad102841afd064e8282407fb41eaa077c819680c1b425bd4f45f1062012c4ff81801dab46807b901ce8001aab4644b00c1d7606bec1feb077a8612a077c02822064e01ca10729ccfcfa16ad68519c1b710600739c1ee907b8c1ae5076a8a3fd5ef5bb00187406aa81aa64634af07e072e102c1ca60728002a5514106be4193633d07ff81feb07fa7f2dd02413e50a0b01ea50779c036a1901076c01962ed9fb7b056995f41d7112506db9b06db01ee406b8054b65eaca8fb7b056d4fdc1da466a0ed64280489bb7f29a8100ef803729cc15b206bac006a841c7e181c6c07ca08a81fb307406ed01f2423b6e10c5865b10b0458d4f87d81bf9001aa06231650778c7d4036dcc81078e01930001a7d069f90d82071a01f242265ec07ebc1c01bb007c801a71135060a449c4c01e79076ec193757c062f01b3e136001a7c07eb81bc1baf3576003b72801084f85841a6f00186347e071dc1a725e807bf47807c02836078e81c2d06fbc03721d41067a41a3f572065ec1b64074999c83aa54201)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x4006d841c74001b60071d405637220158818b2001b3e6ac001b3d7e2001923dcb853904053d065f8053c2af014ed9c4053a6a1014e41d70001b35065b8006cd1a94006ccc1df0001b32065b0006cc5a84006cc1ddc006cbd3f0006cb81ef50018f70da5328040063d43294ca010018f34fc0018f2063e80063c4f900079c426148601014999bc0079b8182f001e6e062d00079b8260c82010018e93e8001db83b3001afd065a8006bf19fc006becb800078fda880073d418e9001f2876f001f27066bc007c99dac007c95db80076b802614801001cee5f4001af14bd001af00b7001aea7b6001ae9007320104006b9df8000a2e05f804ed06699dc43ae196011ae068d178c1e240a422e6004ea401e2b698cc21a21ad17a001ae607bdd3a41ae764f63206681c078a81ee407bfc1be70ea86580454a0064bc1ebd065f81aa307afc3b71ce0100dcb71041eb70b606fd81f306e0401a7f2c9b17b18c8d0db864804007bc81ebb73706acd8c41ebf07be81eb507ae4196c00c86330419e26b92eadc6f73b07f72dc241dcbf73b043b719201071c5932cca8101d8818fa1a0001ab907ba8c62707acdcbc1aab0ac06fb01f260745ea0a0063e4bac006ae01ab9382ac1beb07c958f1d803065c81eb607ad01eac07bc41ff7b86f73b041bb80d1c845e0076001ab606adc1ee74ba06ac8c63a73e5a9 0x106ec01eb4783bc182b075a4372d920123b46b0d0d91c1cac1ba326d07ff01ef994db63a050bc1d6107fd4006bb52e9ca41a264687bf004b44c06b41e8282712307bf81ce5072e43d03c81ff107ac01eb607ad01bac66772a0f858186238317f2660eb0609c0372d8c10a0f8ac48d44981ae9006ac1e04ac4841efc0738c1cb70f212e0f007fbc282507ac81eb406ea9ca1406180c6650f607ab8283b06af88b88e9ec4f98398b06ba01b2e12500feca605ed12c430ea864804f072dc1a2107fbc8075f4007aac28220a0e0ca803f6dd4107ba032ac060846fdcb719041d7a3bd07fb01a3e01ca772fddac185b632a04ee81d77071a772dc424166f067e801a106e1210f707bc81cb9072b43a04903981fe507fec1ea807aa81ba06fe28183609afc681b8819f8001ea707fe8283000db865076d908641083e01b672270e1075c9ea81fe417101e98a8b6e108641071903aa10a0107af81ebc06ceb2ff5da817a0eafcb8a04006d8c8800372e0c1067901a1bb0053bd9ecb7a04053a535014e767b29a81014dcacc0536d9ea86a0405343fb014cd4a4006de01a25015f3193acec1015ea993acec1015e2193acec1015d81920001939c85d73b040064dee175cec1015c5b8405706bf00193385dc73a04056d2ea015b0183700192f43f015a9bdc0569071800064b01c690159c1a20001b6252b) (cond (Nat.blt j 33) 0x4be6a72d9281061cf7179d2c100dca5005880197d06be80356a4ef07c02f4286a06adc1ffb07fe41ff30a0d84a81cfe2890a4bc4f019b77fd46d061c018717f206fcc5061e0187412f076c81dbaa9cb32a0436a486010fa9218041af606b881979065ec197a001ff70a0c81fed07fbd606cad8a5d9dffc18214a67fefecb70907b2fdcec1076b0372cca0100506abc1fed12006ecc1aad07fc43ccaa0aec006ab81ff207fc01cf30096322041fe90fd0c1feb0fe06ec41aab06dc436e4ca0107fb03f81be40a4c4282b0e60f057e3b11e50b20a0fc19f9220067c01be60b72b842b068c8016461c8090b506d9440f843e06bfcde9cfc24610c1aab0080b45dbfc1b640f743d06bf8de5ce058c59878c2c0283d0a1cc4dd09cd981da307595ba406fe06d8c3d80372e0810b80a0941ee407ba81b92ec1bb407cabfb71c64146000c87130590b1c6c10a0901d76a9dc64a041d692680a0a53bc041ccdbe04f04fc6f02a4286c0fd0a1e10a4506a8c437206bbc8fdcdcfdc1afb0f70b4b85c72b041fffedc7209041ee306eb40426141ffd33c0a4074fc1d7d6a4000372e1815f442407f881fe007ee10d01ffd06bd81ce5c86f73b05cc55f91ac00a1c40372e9817b642107afc1eb707af41bb726d06ecc1f25073b04fecb719046941ba872e473439fcb7109051b01da657a07fe01ce0001eba (cond (Nat.blt j 34) 0x41de806efe10b1c6c163ea9ec84a04006a0fedb880429645e53f822c0f90a2f0d1250f700b864304bec48429fa0a6e4283407de01f76077bc48028e527f72cc641fdcb109043bc1db137c06df8183c06088fbc599a882f42e82e41efe7b0081f380618c95f213e0ee7fa0029600e208182a141c2d6ac0372ba1ac10629c1aef0a0d42f9bb03fa9960100293c060997b41b2f0e9060adfd5ffc18240ba0028e10a4ec183c06d06d880372d9815eb0a0bc18353e8060819ec1b3707ce43a039c2c9fcda984dc1822dafeb7a042dc1f30011756e4fb08803b428b00a1901f2b155f81b3f07dc418333e6074b19e41b350c1b818377e6163077d0182c0a1981eb2eb8631904182c0c007ca55f01f6f074d94a81f2307c85b5b73ea1fe0eb061e01a7606f060bd2e54a1f936bfae28100d0a1801eff07c9d95b53e81fc0e90a2b01e480a1881df01028f606fff727ddac1062d84e41875076b41db324183e0a19e532d8e8100a07bf81bac07bf01f24596c8f947e439828a97fb066c9cdc183356e060d42b41b20061e81f66060e81837074c44dc03b2a5c1069b81db00ea9428041a6f074b767ae12810a0f8018283907be81ba807be01f200a4d125ae3e109fdc19ae060bd5a818310a9061d81f62069b01d23001ef7456b41c41eff3e01f40e10a1a8286e06fdc18af1fc132061b81f3307bbc1dac 0x43c5cb01f7d12b0f46ac6a206280193e07dd44bc3f81864dcfea6a0400828a813d264143e41ce00a6c01fb10a10a6c81e6a06ca429e50a7d01f7706c983065b41ae607ed57f50c16e5af41cba072c1afc193c6ed6a007dec1d3e002804263072fc29b1079a41b280a79029f307dd81b25a95db4b04196b0a6b8286b06ca41faf07db41f630f6065b1aee57699281001f49172181e72070ac1b2510203b6e18e4106bc028a407fac0181e85bc3079bc1c2806c881bb0079c41c3c13706e5f642923d12a0a2dc206aa41aaa061e928c4bc0141e45b82079b81c2706c841baf079c01c3b07e8c4d84e41f7f06d5f542823c1290a2d829fb0a28028a20c3f83f4193a7bf7aa12e12c12b064f4ebc490182e4a242d06ab028357ea371370017d0ec81afa06ee01b2000292800db767050e81af93ee07df000750a3d03070a50ec1c6c06be01f7b08fb50e40082962074070a0ff5ac03ac1fa41a330bdcca800670732361230a2c0a12e0a1e81f3907cfc3061c8206cfc1c29067881f7f141d34001984b4287907cf85a01fa60722351220a394fedab83a01f7c4b5074cc287b060078a4287d135075ac1ded66400194812c0a1e01f374b907cf41c3307ce5ffc19a653b06f9c1c48d048428ae0a3914c4183a06fd41f7b4b40fb074c8287a0feb85806976e12810db8428041e25130066f7fb1c4241))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41ae117c5e607df5a8028376786a36325f607cf81e7e1bc01a741a81841a419419de070f8c0fed92804036a48816385e66664796af0738d4a41b72070e0fe029bf077a419241780778c372952010a9881b3a0a2dc28af0a2b428a30a3c81e22076e8192c062e47d559818a0530065981930194daeb65a072bad96811ac3be77fa5cb73a06972cca810be079a807271ddf03721920100eca870418ba0124df65a71e63d4706a6072e94804e01bb907fc41de0076d06a88347181dba0a8e81b3200942120428ae0a298287a0b60a3a41df913f1ac0648c03ad8d41061d96f773fae2810a1f83c81b3153906496172cca8100d419441dbb1696a16a65a1064e54d83f01b2f5660a35a90194cc61034f6a0072d04c81feb076b86907076eb67ad96811ad1be1676364694f906ec818b9067dbfadc82415b707eec1b2c56309a8d5f81936532537074c018ae01044812f07fa01db10779c28e306ca429828a60a1f212d8ca81eb6f73b04034225212c07f945898c519018b2062d16cc18f906ca01ab6009070a80241c61009071d002c6840345800305800301eef00b07bc00281ef100907bc80201ef300707bd00181f780050a0ac01029f00030a7c40082a280099828d7fd0c87079b01e6a073883ec1b2b0a79c29b40a6c829f607edc1fb307ec41f7906ca05065bc1ae81028aa13f1ec060dc30f7 0x418246660a0e41e2456c5a31b20709d7d16c41b785af5a25a1077f82a7e06dd828f30a3bc28e90a2fc1bd4ec7c72dbdcec1edfcb8a043b61520185dc32a0469c1ea253600207163c00207316f019e82001b81c81bc1d81e81d41ad2b01ba53019e95b12bd072d4037290814af0a0b81fa3073881dfb0789c4065b8197c0a9cc3065d01bfe065cc197a2e7065e41977065f8197d079c693618a8106ecc2924069b01ffd001c41dc1c81a01cc1b01e02065b01ba22419e6072c81fa107894282c077e59d92a4ae92b41ce25ae424072c14e46bd4a95846dd4a4296f321001b81bc1c01d81c419c1ac1c81cc1dc1ba12019e5072c41fa007890282b077e19d52a0ae52b01ce1072bc28255ad42306df01fff076801c672200a39c28bf06cd56a47e85081bfb5605385291b906bd5094007006c0690730a2c8406bc828be6744a71cae01b3c00dca620429b60e05610678d2a81cbd06588193e079f2572cca810018c1b41c819c28e30a3f828bb1019e1072b42827077d01b7d073baa76d968100b8633041b6a0019c18df06606406b66e4a107191adc1ceb4998373fb668163e5ed0c18ee063c0193506cac2077a81de20a9a828fa06d8828bf001a428bc0a0801b61066ac2a69076e4006406006206106706807184f0fed93804036a4c8163b5e90828b90a0841ffd07fec1b3e62c066e82a66630) (cond (Nat.blt j 38) 0x107bb08d800bd7910bb0b75c2f02d41bb50aaf47061dda8da9c28ae0a2c04078f652a18e810a1d59a99ac1ef407be81a3923695ca63a0400b50646c1882d16f419e93be63e95da63a0727699681229002d15601ceaa94c73b049f56e400b50ad0b20b4594066b82ab306eb42ab5073d0286e078d45081b325a1073a01d2207bb4fdc5f819b707ac400b30ad0af782a42c42e09073cc286d078eaa7619681067078b419b763d3b622d2241019e207bc48cc206185ad18f98fc1c2e0a1806f198019e8002b460b23aa06b848e8183d62a002d42c02c5b0ac142982b81ba90aac41cf00a1a81e311e6078dc1e27066a8296106c8d4b01e29066e01ae20c19419b53b40eca9480419bf060ec1abf335060f8283d6b163c0029c2b82b1038306cb15ecfb41ce2073f01ee7072e01c283f11780a0f019b806ec693218a810020a6066b000b1142942bc290d0a95872c2b07c87a47c47d0df868002e194010a69c1b22074ac9a47981cbe1fd00a9546055d8fa0facfb256e18e81065f81cb207abc283673d3ed3f53ee4623ef07afc1877066881ee93f13f00030a89000c87fb00307e3e90030a9077bc00c2841cb50030a0d800c1e0186900207f7a5001fc1d81e42941e02801f8a060999a0372e92011fd563726095941cff5326eb56b065e01ebf072f14dc4a9588007d0790a207e0a007520183f (cond (Nat.blt j 39) 0x4ff41f6b0df8401297028531303028b90a2dc1d35cbed76a047f19ccfec7f41c250c030489112e282a5812a3d55049c1ca73f7423468070901ebe2a00ea8548041f611f2101c21068881ab607afc1ab8671a4c852a053d16a76ff5da8122e0a2c800fd58294297b0a5d43dc18f400615c800183e43b6e92010050fd0ac6ac0082350080aa0fb4240090a90fa42200a07800dc861040281ec282c0092790080a2d40201cc037298410070761b60060750f11bd00506a00cb8660400c3c94bc0082a2c003cc3d41943c01c03a41ec1e500a59829640a580293c0a4c829a1079dcdd84074f819f500dcb73050b81b71071b4cd0e8a576cca8107bec00f00f30770ee0e70620670f206f0e9078342961066bc29630a5f829392af07999c80186e0eda548049ec8e1abc293c372079cc292e0629c4061e0fc0cc4a23b061a2976cca81a5db73a041ef737d0018c3b81ac3bc1cc3a9e24293d1ff0a4fc297a0a4e49e08d5ab018a400dca85041beb0ec864804db419a9079b832d8ca010a4c818260eca54807b3f6e281cadb65a076dbdcec1003882e82f418c2f01a81b01bba0ab88e72e30187c1829720979419f13e66662c8cc1e3c077f02877060e000e10b96c1ac2e83802fc2ec1a5a9daac1bb90ab841e611f70a1e8287626b6b967006be9ad3fb6cc24106e86a1b6cec100a863505ad02865 0x4008306b07bf000c5941c3d0036400829b2001c8384f7c8241a0c067162381904f41c44fc3b02dc1847064c17f029b70a607e801c3a06bbdb93721c42410ad841ef7c94d73b05ae02c418ebecaf76b04ee89a1d81fcc32e14a016e9852d71b04010ab400cad400df07bb80081801eb300413006ed4019300dca87040104c81d680041340ca421804009d068c800a52020a69829a00a784ed80130542902944b41802e872ab070a01a2907b982b2ea4cb82a06932e0e81b82d71b0428b22a508ec88d829bd))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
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
