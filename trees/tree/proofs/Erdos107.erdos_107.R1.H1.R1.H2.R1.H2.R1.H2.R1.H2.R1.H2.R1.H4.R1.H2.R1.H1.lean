import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,true)],[(3567,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100dba9404013c00dba9204013a00dba9004013800cba9404013600cba9004000000bf0403fb6101004b80372e141004b00372e0c10018803661c01004ac02ea588101b00d98600406402e6180101700a98600405c0325d90101500b97640404c02e5d881001b80361d881001b00361d801001a802e1d901001a002e1d8010019802a1d9010019002a1d8810018802a1d801001804009876404078000007c100987620406c021d9581002f003a1d141002e80361d141002e00321d141002d802e1d141002d002e1d0c1002c802e1d041002c002a1d141002b802a1d0c1002b002a1d04100600a76410400c900318009500294000003c100876440400a200876410400a000875410400ab00c65430400a900c65410400a700a65430400a500a65410400a300965430400a1009654104007f0076541040070008743704006e008743504006c0087433040077006543504007500654330400660087425040071006542504006c00c432404006a00b432204006800943240400660084322040064007432204006200743200400600064320040780150c90101c0054322040680150c80100e00874130404c028c854101100732150403c01cc84c100d005321304010021d014100000023c1008740304024010c80810040032105040000007f0400c840c10000002bc1000009f040000005f04000013c1 0x401e30ea87680401e10da87680401bf0ca87680401bd0ba87680401bb17f0f987680401b917d0e987680401b717b0d987680401b51790c987680401b31770b987680401b11750a9876804012c0fedc5804012a0fedb580401280fed9580402380dba9580402360cba9580401220fed8580402320ba96580401a116509876580400fc0fedc480400fa0fedb480400f80fed9480402280cba9480402260ba9648040175139098763804013709875380402200dba9280401fe0cba9280401fc0ba962804016b12f09876280401f80ba952804012b0987528040126098652804012709873280401ee0cb43280401ec0ca43280401ea0ba43280401e80d943280401e60c943280401e40b943280401e20c843280401e00b843280401be0a843280401bc09843280401ba0d743280401b80c743280401b60b743280401b40a743280401b209743280401b00c643280401ae0b643280401ac0a643280401aa09643280401a80c543280401a60b543280401a40a543280401a209543280400f30b709876180400b509875180400b009865180400b109872180400ac09862180400e90ad09876080400a809865080400a60986208040170074320804016e05432080407003fb710101a00fedb404016700fdcb104016500edcb504016300edcb304016100dcba704013f00dcba504013d00dcba304013e) (cond (Nat.blt j 3) 0x100e9fb72e024100e9772ea024100e8fb72d024100e8772e90241004ff72610241004ff6e61024100dcaea1d024100de7b72cc24100ddf72e8c24100dd772e0c24100daba1d0c24100da361d0c24100d9ae1d0c24100d92a1d0c24100dbc4fdd950c241004f69d94824100cfba1d0824100cf2e1d0824100ceaa1d0824100d87b72c424100cff72e0424100cf772d04241004bdd94c424100cc21d0c4241004add948424100cb21d08424100a99d908424100cbff8c8424100cb7b4c8424100cafacc8424100ca7e8c8424100c9fa8c8424100c9768c8424100c8ee8c8424100c87e0c8424100bffa0c8424100bf6e0c8424100beea0c8424100be61cc8424100bdc3e5d8c84241007a03fb72a01007983fb72601007903fb6e601007883fb6a60100bc83faea60100bc03f6ea60100bb83b6ea60100bb03f2ea60100ba83b2ea601006d83fb72201006d03fb6e201006c83fb6a201006c03fb71e01006b83fb6de01006b03fb71a01006a83fb6da01006a03fb65a0100ae03aea5a0100ad836ea5a0100ad032ea5a01006803fb61a01005f83fb5da01007883f25da01007803725da01006f83ee5da01006f032e5da01006e8a982ea5da01007d43fa1da01007cc3f61da01007c43b61da01007bc3f21da01007b43b21da01007ac3721da01007a43ae1da010079c36e1da010079432e1da01 (cond (Nat.blt j 4) 0x7b6610e41009ef72610e41012e772dd0e41012bbfa1d0e41012b3b61d0e41012abf21d0e41012a3b21d0e410129b721d0e4101293ae1d0e410128b6e1d0e4101283aa1d0e41011fb6a1d0e41011f2ea1d0e4100fd6e1d50e4100fcea1d50e410128f71950e41012876d950e41011fea5950e41011f761950e41011eee1950e41011e6a1950e41011dc99f9d950e41011d4996dd950e41011cc98e9d950e41011b772ea0a4100ef6a1d50a41011b6a5950a41011ac8ef5d950a4101197b72e86410118fb72e06410118772ea0641008850ff72e60641010f7b72d0641010ef72e90641010f76d950641010dfb72cc641010d772e8c641010cf72e0c641007c77260c6410109ba1d0c6410109361d0c6410108ae1d0c64101082a1d0c641010ac7edd950c64101097b72c8641007dedd94864100fe3e1d0864100fdba1d0864100fd361d0864100fcae1d0864100fc2a1d0864100fec7add950864100fcffacc864100fc7b6cc864100fbcfc772cc864100fb7fa8c864100fafb68c864100fa7fa0c864100f9fb60c864100f97aa0c864100f8f2a0c864100f86ea0c864100effb5cc864100ef771cc864100eef6dcc864100ee6e9cc864100edfe1cc864100ed7a1cc864100ecf61cc864100ec6e1cc864100ebea1cc864100eb7614c864100eae1d4c864100ea45fdd94c864100ea7b72e8241 0x403e5657210a0405f3546210a0405ededcba890403ad5ebedcb9890405e9edcba790405e7edcba490405e5edcb8490405e3dcba8490403a1edc98490403a1edb984904037f5bddcb98490405bbedcb7490405b9dcba7490405b7dcb9749040333eda97490405aafeb87490405a8edb87490405a65afdcb87490405a4fea87490405a2eda87490405a0dca874904057eeba874904057cdba87490404f4edb86490404f25a1dcb86490404f0dca86490404eeeba86490404ecdba8649040579edcb549040577dcb95490404e5eda85490404e3dca85490404e1dba85490404bf32fdc985490404bfedb75490404bd56bdcb75490404bbeda75490404b9eba75490404b7dba75490404b5dc975490404b3db975490404b12bdda975490404affe875490404aded875490404abdc875490404a9eb875490404a7db875490404a5ea875490404a3da875490404a1ba87549040531edc654904052fedb654904052d529dcb654904052beda6549040529eba6549040527dc96549040525db96549040523da96549040521ed865490404ffdc865490404fddb865490404fbea865490404f9da865490404f7ba865490404f52e5db765490404efedcba390404ededcb8390404ebdcba8390404e9edcb7390404e7dcb9739040263eda97390404e3edcb4390404e1dcba4390404bfdcb843904027b))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x10139e632d8a81013e5d96ccac101bea1d2ccac101c8a1ed0ca8101c825ad0ca8101bfa1ad0ca8101bf256d0ca8101be9d6d0ca8101bed952a0ac1013a5d968cac101baa1d28cac1011be5ea0ca8101bc21e90ca8101bba5a90ca8101bb21a90ca8101ba93cdda90ca8101ba25690ca8101b9a1690ca8101b91d690ca8101b9595260ac1017dd9661ca8101af99650ca81018b5d520cac101ae9d610ca8101ae19610ca8101ad9ce10ca8101add29d951ccac101ac929595d0ca8101ac12bd8dd0ca8101ab94dd0ca8101ab1abd5190ca8101a9dccae06c101a958cae06c1019f21d2cc6c1012b5d8acc6c100ffe5cea06c100ff65caa06c1019edccaa06c1019e58caa06c1011b5d968c6c1019ba1d28c6c1011fdd8a8c6c1019c5cca8c6c1019bdcca106c101999d0a0c6c1016f990a0c6c1019a5cca0c6c10199dcca086c1010ed94dd06c1010e5949cc6c1016d9909cc6c1010d5949c86c1011a589d4c681010c595d0c6810119589d0c681010b595d08681018d4c86e82c1018ccc86e02c1018aa1d2cc2c100ebe5cea02c100eb65caa02c1018acc86a02c1010d5885d02c100ff5949cc2c100fed945cc2c1010bd885cc2c10189cfdd951c42c100fd5949c42c1010a589d4c2810109d89d0c281011f585d0c28100fb595cc82810108589d0428100fa595cc428100ff589cc4281 (cond (Nat.blt j 7) 0x40060fe597692c100183d865da4b040060df2eb612c1001839c65d84b040060ded97612c1001835c65d74b040060ced975d2c1001831965d74b040060af2f699281001820a87cb4b040779a75cb4b040777975cb4b040775875cb4b040060969972d2c1001823965cb4b040060861972d2c101ffd7bdd972d2c101dae5d7292c101fee597292c101fe6197292c101fde997212c1016c6632e928101f9a1f2e928101fc5972e928101fbd9729d28101cee5d6e92c101ce61d6e92c101fa6596e92c101f9e196e92c101f956d5d96e92c101cc69d6e12c101cbe5d6e12c101efe996e12c101ef6596e12c101eba1eea128101ee596ea128101edd96e9d28101ed596e5d28101c854b65d6a12c101ec6596a12c101ebd5fdd96a12c101eb65969d2c101e9f72ff8ec101df21d3acec101e8f72fa8ec101e8772fa0ec101dff2e368ec1014f726368ec101dca1d368ec101de72eb60ec101ddf2e360ec101dd72e35cec101dcf2eb50ec1014c726350ec101d9a1d32cec101dc59532cec101dbd9531cec101d821d2e8ec101dad952e8ec101cf21d2e0ec101d9d952e0ec101ce21d2dcec101cda1d2d0ec1012ee5d6a0ec1012e65d2a0ec101cf5952a0ec101ced9529cec101cb21d290ec101cdd95260ec101cc72e34cac1012b6a5f4cac101cbae750ca8101cb31b50ca8101caadb50ca81 0x1062952dd0b77210c2412b4772527430a042d948201001961dcbfeab040060c32ffb6a8100182ecbfed9a040064fb73aea68100193ccadba9a040064df72ffa2c101bdf2e7fa2c1001824cbfed8a04006089bc727fb62810018206f1b9fed8a0406efdb9ed8b0406edcb9ed8b040064a772fb22c1001927dcbeb8b0406e5dc9eb8b0400648f72faa2c101b87727aa2c101b876e7aa2c101aef67b2a28101ae767aea2810018f9cbadc8b0406b9063df2e76a2c10018f5cbdba8a0406b3c9dba8a040063c772fa1ec1019b76a7a1ec10018edcbad87b040063af2e761ec10199f2a761ec100183bebf876a040060e773a1da81001837dbe876a040060d76ba1da81001833bae876a040060c767a1da8100182fb9e876a040062e72f6a5a810018b7cbda86a040060a418b5cbd876a0400609f2b61da81001825bad876a0400608f2761da81001821b9d876a0407ffa9d876a0407fdbac876a0407fbb9c876a0400629772ff92c100187ad87fe4b04077263b98fed4a0407700628d97fb5281018de63fad281018e7663ad2c1001870a87eb4b040061df72fa92c1018cf663a92c100186ab87ea4b040061a2a1fa92c100186fdcbe84b04006192a1fa12c10189e63ae9281018a72636d2c100186b965db4b040061972e3692c10188f263692c10188ee63692c1001863c65da4b04006186d97692c1)) (cond (Nat.blt j 9) 0x12bd06a0e14350a60b972180485d0c28101c801836430338060e1bd9cc0b815b06b1cb13e03f2dda0147d066b41a100619c6d403610dc1432b6da95a04c77d0634fb5fd0a0ed8431904bd256a0ca81074310807b60c42410ce0b95218053811a9f0019960972108042e9d4a0172a831a051d2db69ca8100ca8192243000a84330438c1a41a1837f4b910606106000197e6f006591ff9ff0ca0ff04e0fd9fa177704b809653280402594901096520804259486010dbd2e76a1a8134194181a6c0065c1f9128877e02092800648519dba52a4c008543304193c7f67f4065d8196e3203f41701303ee45f881bd400b6524043f2e4a0176600b962104a8466ed47dda8731905ee949cc4281527431a07b50c424101280be0c0677b8065b8a3fe0f2865a43b05950e3c0063d83c91f90f1af802150dc10617c032e1d817746f607acbaed8b053957d43f2e5a0173a00ba846042dd4ca010b653280418e97b708bbc8953e5afca5b32caac00639818e87ae742d94860196b652a0549059219768ec12c8550c28109621080465714f3054310805ae3b68c4241eda743904c8ae769da810127a2da8753904ce5acfb690c641036a10c241eda430905abc00fecb68043fb2e6014640b83b07b2063d16e080e619e6e60fb96580403ee59014a4659732a043ed94a010018a54b342ded8430904ad9dd04140 (cond (Nat.blt j 10) 0x15fe5a062a5b400a982305632f545ed9fda8403a10d41d74e83b049060e52962a81b044a85f32e7a12c10628c82c5b54d83b0432d502010cb5428051d0ec1da000689418bd1462090b97328049766008cccb4dfce8dea418bbd94e83b06d765d281b5da94a06d7650a81d97e83b0650aa06c10f1054210805cf800648de9c32e596012aa01fe402a60cc196a832a059660ca810609002a30975218055f16d002e994811fd00b96520418e200d843504a87b60c824177c0ee16056227a65a832a05d6a0ca810b50c65218071b69d68101dad4ddcd5d95dbdcfc1852f41dc3f2d8a010fcb65804bf56a47cc7a418003690dc1067a82941b4f57a064bc02e1888100b8652044095b85d82844b04e15f09c9ee8ba14e007397730f707f0a07b952157b06e761158d61968cac101d8d4bd95677675e75a37373857a37710f507d6af5f362307e7b70a60a896b742a055e0299cf8036a1881862a31b0429807631e957f72956761df45bedb61d6810a3fd83109041e1d4a0c6c112212e5722dec09ab6ea10e4101c91cf8bb95e86e9ce949904ac066f01ddf1e45be73406188d9b2dfb52c10609403b50d414fc0fcb868054d4c7337234b52001508401082b4307900d85ca439c1bc1c1ea53c4181d00186037b61086413b50660770b97528065ae10a8143706c00cf0183c06521080586bd4eb 0x10018b57ff26523d060bd99c18a1060e76d948641292c2a59486414310cb65080402a604c1db9721904183c659720a05aac1a40236066d9ab07d06d86b88819918d08b818a26206aa3b033a07e07607f0cb65380401948441652981b05ec5cf418b94c28ad7658e81060b4d962a0658ea06c10cb5208042d084201526310a05badea42814990c681b5d964a06592a0ec1001969064fc18a11ab629067901831231229069941aaf7c32d882010cb621804ed401d8804100652120401d8844165cb62a04032d95810cb53280432d48601b5d872a0510bd07d17506a5e972f6735fd0a03794a51f31e5b5d972a06d7698e81b5da62a050d9886a02c10063202047008732107b5cc8241fe8320904035d0d4106c061f01d658aa02c116d0c7b40061b01d47f0fd819c1c41b41c0316c1be1ec069b5d962a041b81cdaf400710cb942804fa41d2e5360ec16bc00032ea101060e9bc86872a30b04a3ef1ab72b06a7fd06c974ba3b05aa11005b57ac19a67f31f31eb0689edb61ca814018366ee00da873057d4faedb5cca811a6cbfea8a0403b5cd417f606553adb97439041a89069d1daea1c84241b97d32b05965c86810cb65180499c1f35d3a8ec1875a32b07fa8c824101a0a7679659742a040060cc02e588815ba065d5f886f86e819f607878032d95010cb65280402d94981544b72ebfa2c1)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x11b2206d46d0af06ff61f90ec1ed87319046f06fbf90c4241b65d43b072dbf92c10f8001ab4061c018a00629818aa065064066c92c819e2141a65062f82e594a01068b49ac8dd7ac88d6dfb6a10e415ac063e0ec8ed19d85ccaa03d4cb85f04d07edde07f85f82e548201012b819ae5fe69c6c4ed51e21741ab0f65218044b8183763d2bf16a060bd11f8175067952063b47062fc590a0eb060b418f5d84e32b04598499d6a10a811fd26fb6da75a042e9c8601da7e32b040875d32b0761f8cac106097613f8ec11018ec96a875a072ebf62c1062880463a87d32b07693f8ec1cbfda8a040065f47f47ec18a3062f45b87d32b076e10c241066cc58c0065e861441fa1f80628018ba97cb84a057d76e10c641064d85fc01645ed17e064d40069e01976b97d84b0403610cc1b97da4b044803dd78c50629c9bc036e1c412761bd13f062c94986a45845e419c588025d49010a41640828018b91e3386ac0069c89b149019401d50cc11290e91e12336351610018e206a98182c060f018660639818f6674062b87b19a81a2526a272061c81895061e83a432e58a010a5341ab10b2005421205a80bb8ba8b80035d0cc1ed7430907b5d0c641ed74219043b03d45fc684025d090113713a0c4843846e48ad8b4d943904f06898a60c68113c140074062b46dc5fd1fe1ca8c6c1629741a041d82d884201 (cond (Nat.blt j 13) 0x10fdb96804fc0006c9401d5094106de819e000edb85076ebb62c12a0064f8196806498fa99b9bc0194700bec032e198167427c001afd063a418f3063d418eb062ec69c1b01b691fe06ce419f306dcd3f57c4db419bd064a5ad59b43fae1a010616819640ba8328053149b4417c066e42ac18a1d690ec12f623c2395ae2310ef1ed12d728431a040067b8182c06df8ca0da17b01b344f00c04f7066ddabc1b65066e4498193741148006d9019b84f6062c98e018ec2685fc287f5485d02c1234066f4182576bcbafe4b061ce906c1107e47edf831a40b051e10c9c0c62108042b0bd429400985208048fa14a906c11005f306cec19af4ed0985218048806c868edb6a1681d87ed3b052d8186c22c1b2068881bc198192a061a81a80064c53a419a96a106cdc19ab063ac99c19290cb862805992e1fb4ec10669422395ed17b4ad2292261ee1ad061a46bc1b019ff0198819a44e606698e9832ea1a016a14ab062d489f6e90c6411eb1aa061986b01a419fc001aff06cc419a5066e4bcd38c19b700dba81057e17b96c01aa50638832e9da0162d148fc03b6a1410648018a0b87d43b058ef6e1cc641670065f06ec6e8794790798006af46f81b33066cd6c418e962d0975328044065ea5a9d4a81ed87539041b8af8006ae41aba06bd41b27065ec19af2e94b900864330419bc1b906cb92c16 0x106b00dba750402e9cc81edba53904029d4c41015f41bbd065a5e7c18019e50a56fb3a73a5301a23066946d032e996016baedba829041e5506d9a596a0ac14fa652a81b043840325950106b93b6e9ce41dbae87b0432548601e87320906569cca81001b7c064f944d507a6f037a066e95e8657206ec8cf840fdb65804d9dbb61d7a8ec11bf067801cc6d86b8183a001b79577edb74390401d50dc1061e40194c90165b742a047d596e9ce810c19ba061c8182a5307b8147af6dfa8ec1063e40066edba819046d939c7d568c1ab317565b732a076dfa0ec101590193006ec06c41be46f2007532404036e99410ba6528041b7750a0fdb7580402e1d4c100db8740419bb6e10e416bb36765f43d066b4189b706fc6b3fa1d4a41751912e81a60db7e84b046b3fa10c641fe8430904182726852122722822900192400ba75007b6dd4a4152c4da42e001b3f067dc1921063e41929007542704e067e801d90841067edacdbc5d1a06e100fdb64043f590a0128036e99c100da642041b67edba5490432e94a0100a752007b6e9ca4107300cba74053e832dd4a01359d508460019ea06cc8f06ea019ee00765210418f333735a94196133100fdb840432594a0163b06ba83f6dda0167023d181974edba83907b6ea124117147e42e67e1ed00ba960076e7a1ec1140063afaa1d4e4134ae3b6e90e41)) (cond (Nat.blt j 15) 0x1067842bc9918c5fdc2c0fac2940067801c88183801aae0710b5066f8f066e019f2071801abc071d1c1214116fc068f05071a81abe00b732205d0fdb328041a6200edb35043c09801aed580068e019bc070c9fd0180fd0fe81a6023d0ec0ee23f755b9fc83d53e03c400e60690cb7328041a360719159800b906b06a9c1a850ae066e419b17c1ab5081a019d78c1a350f16f54e3240069e02e01a81aa606900b76550402e9d981066b82ac02e9d5816c2a41ab10639401d4c84106acb6dfb4ec16828c19b100edba70419b206790e0f30fdb8680403b6e1c16ec068b0e068d038838c8cd5901ae02401d0c4c17e77e53242b6fa1d681fe8310906eb194a812700fdb5280402e9480152a831a04006b8028829028ccc8bacb80319482012a943f435c6d875a04aa8196406be84f004af86ba75a05ec16b80069bdb94de419eb069fdb84cf470076431041abe06b9bb6e5d2410ba96b875a04ad82c0ae3276a1a81c96da4b04ca0b90bf00008743105f81ed1ea8da8ee82d42b12c00067edb7319041a8197a5b662206106eb01baa0fdb8480419f50b57b1c9d875a058184067f1ef0d987a83f6e5601061d656dd0a81570016c419750a71f87ab061dcdfc8dd900ba6500401be0cba75805bb802a1d40100197006f0c1b441461c006eb41bc196f0659c197706dd5d842b41816ad71c1b802dd4d41 (cond (Nat.blt j 16) 0x41a26068801a30068e81a281680776101f60a706d919901cba06da9d801b2430b1dcf95373069a84f1ec85c97da4b046a1fc4cf4d80cf8cfc206a9c2a4db4e94e80de8dec0070c01cb006c93b6a1ce411a206aa47ac4e01b35011068a100fc962804182f623001c60072b01b2000d8735041be4070ac1b3d7391ef06db58f41bf200db972041a6832672e3e033cedb954904fd41b311e50648cb9c6b0b8ccb14dc6131329001c3c06ba819fe181f41b60edba649047ac1b69072bd8e419f5068bc1a6d069ad0d50ec4b003f2d90112c7660fc6528041bf44b3c6da95a041d44adde8d9c4c01a7e12c12d5aa06ca94e8ae8c8c4b818fe3653243fc7703272f933d0019f9067f48067c41a21060dc1a6b00fcb84040372e04176313306fc0182f12842f4350be2bf00ba7460423ec3f8060f14c81a7a5a81280003f2e50133f0fc9658053ec010fc81c2806cb0182a069d84bc0067bc18019f1067a428c8edba709042bbb6e9d2410ae0709c1c2506ca41bf70609403aa1081069c802a1c1810718c03b6a1c126f06488182406a981a2842a4280750ae1a60a52c3f194aa02c1001f019ea06789240b62607180400a7435042e9cca01522063f82b0fc80623070f402e9cc4156a06988e81ff81bc6069a81bfc060a819223b42380b5070fea7439042a656dcca81dbea76a04325482010659805fd 0x7b65d0e4133a269629751a0425d042013eeeda410904ea479a1ca906c1c6d872a0402ef217f596e8ca8157e00c652404ce4994fa09bc784006da81cea073b06b018a0eba431906e93a0ec106ca81aac46c7e2eba8439041c705b11ed1a10c96518044b41fbae9d0e4100fca94046144b82b41a2427b73a27deba71090432590a01652a71b045b44911e419a1064e5a94c80028dd0196c068d81ab60668019386a42ff01ebc1aeb065cfaea0c64100a8731072a3f8ec1008732304021cc4c1eba7309059f5badca448c3254420195a742a05afcbda56908681067f2e938cac1019e803f6e941068d41a6f281ae177f136ebf92c106d802320193a87e807ed06cd41c6537e2213b606db539407ec06cd01ce406ce07807859d81a327b8069b003f90d41141b6b4e30cdf0ed07841b3d37bedba419046982c869c3001a2f0c1b694e16737b5069a46a0ce4bec19f3c6da85a047b98f81baa3b433a019c41c3f3bc1fb337339067c41ba91ed01f981b2e072f81b321a706db81999c01bba00dba85076ebfa2c116500ba87704036e1dc106d801aac0a9001c6d46d1c3dc1ca70729418670087531045a81aea1ab06aa2176a0e81070f402a10c41fdb74390458f276dda81536001c6706fd9ecd19dfcc7dc1b65665072ec306c94d88d80d84cfc6a8406aa42acdbce9ce88df0df40071981af4))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x12402e9d1415f64e007689b901d6058e850865ae8ca813b896ba42a05b81dc099118018e6068f81ae206de81ae01af0bf0f60790c965080528ddec18ff421a30b04314842017e1c5d872a04af40073e4192906bbd0e81d7b6bd67b064ac18ef283b2ea20132d23a06cf8192406bb07e92f01aba063b05692d0606be01b3800dc962065b69ca8163e5ae96cb42a041a33065d4fd9adceb08ec1c39070c567737bb440676141926063a8ca41b3a064801ae81f64b806ad818e8068f81cf4196b0323a0704b0dceba8a041b730c0075d0193a7346b44303f542f001bb167300ba43304192206398c941b36063f01ae41f24b406ac818e40dc96280569c025d8841074b802a1ccc100ba435043c48b81cec063f01ae242d075b9ac21ce8c6c1068d41b2b633068a4196b00b730304307098192c3a15a43ed0dc862805098e9109c0726766865a31b048b41bad0dc865805ce04778421b30b041c2586cb42a040095210804eee5769ca81a72b31b040063c52841b25063a528d9841cbf07585b2436e9da0100fecb505bed9fc1bf93be5775750fec868043f725a010638773fae28106be800639d1c418e947963b063ac1c6c00db962049c81c6906ae01ae0474062e831bafeba439051e47881afd063840063991d81ae806ab1bd81a20074e1691680187e06ac818ee52e0fbc6d975a04be61d68c6c1 (cond (Nat.blt j 19) 0x12696736756ed67966153b4ae070b5291194cc139d2c034ac2a5468c6da72a051a403fb3f43fc3fa001be6068e8fbcfc5ef8fb81bf40702803258901577060b5ff51841c432484201c5da92a064aa0c681001c7f0769c1d67065dc1ab1065d41f5e9c1bc1b3d52700764110419d29ca3e70660752ac0a94a806ca8906f881b28c9da76a043259060113c23e0c96218053a5ed4d88196532606a0697f5216430a061ce8c2c1964ba3b07b6e8c241013c8192606e91ab00065b53f41941aa7076fd8bcbdc306d8d89e58a8c6c1065e040b23ea272479001d2606362d009865204196a4fa06db01d3a06cc11ec1dbc6fe075f063a16fc965a32b04fc0dc00369d90100da96004036a1801063f81b3606cf81b32064c01938400065953d4bbd1a8032e590100cb96205b06d958841b29773065841a7d076d4df856a136a97ba32a05a8996e8c68106ddc284bd42953941b2d5a90a2092d41933005d4dd0edd1b49990a428c2880072a4193f4ef2e94640ecb96805606d817f1db81a78075b81881d2c075c018f6069b81b2a06bc0029cc0c12a2064a41d45c428ceec206fc41e8196307c46a2630149d04281521730b061068c2c123f629841a04006f9c19374e706ce41da96eb074947fcdb996610a8136a33d842a31b041c3f16a06995e8c31944201842a30b0545d08281001d21064c41af7462 0x5ef46f01dc182b62ba31a07176d8a810bd061a7b69cc241142e9d0a01c5da74a05ff031508601001b01c20061f01cfe5704fb4e6066d16d1e078d121274643ff066c81d2c06eb81df43275a600db654041b735b900cb652040325958123995ba32a04036e5401070b569cdd92075a81bb7065e5ca41c2906afc1db11af45fc5ec4442c0b3061cd3c5d962a07175d0a8158fec7a40070910b43069d90bd0b192a0ca81070c419c4a01a0e88007089eb10ac6070c04076e831508201072bd90aa02c137f125001c2d131765928142137d3fb0635700624250a601c9d3c41cb3420c5d974a0406c1bef061ac1ced53f4ea4b50668d5ac1b635a95a306ee4196d6fd061d5aa41de310197906df4fb09eda95a9d9fd5b52d93e5388346d42f541b35623d84f83b040641bed061a41ceb53d4e84b3066855a5684fa9a8c196b6fb6a556b07784032ea141065d81b605a627867c4b34f64bf3eb1a03418726a8070f0a078801b41ab0743a80b05bb41de70ba3108041d3906e981b783374b9742a31b051d0325d0a01151c06e325f60ec13e9629731a04abb1b5d0a81001bf03f93374712ac24006fbc1ced3c1be3060fc1ce15334be4a9065dd5e54fc1b3757d57706585bc4fe0186967d06dc41bf16b306ad402e9cd01069881a0029d0c4100a731305ce001d0c0c100a431304196614eec32994a01)) (cond (Nat.blt j 21) 0x16270d963280464ab06f925b2e0e8106cee9cee02c1062b018bc96cb32a0436588601001e6700e8735041c3c076b003b60cc173b76d0719403720cc15ea0be077ad936a06fd018780d96428065b2dd281181c68cb8e83b041b79a74b83b05d0ae06c10da7428040481ca10b7071a41de40689c1ab9dcaeb8b046983729da01a74c83b040074ec1c7d079cc1ab906095ee6552a0ac1764449ec03719501a64b83b057a0037298410ca6408041ca006ed801d90041c4da62a0727699681079ec325502010629018b800871010698ae06c1edb8109040071982981c3a079b81e2c078b81d66062d96a81a36069881d38071e01c6806fa01bae53543a520067b97b97d16d81e01c41b6a06c16147e750d8ee95910e4d85e06da019ec0c95318056fd6cdb4d0e901ed1ee95ba73a041ba6781c6a5e4141aaa7e054ba32a0431084201071c10f313658a81438062bc043b46554ba73a041cf5c5da94a07176d9281060942a31b0592e9ce8196ba74a04edc39b17650a81438072cdee76e7a12c10db9658040101d81c2a062981d2857a5254f0066f96f81a01e3e704c51b94d16981c3806b0608369fa0ec1060b5efca1c800c54240480e006cf00074cc1cc1c270628c1d2557752206ed41dfb4ed066ed6ec1941e3b644b91accb909819b95ad5317968c1b7b5e1070d419a5077e41aa51f713f43b160 (cond (Nat.blt j 22) 0x4186806a807062c8f95cba3a0564d18c187b4403ae9141952a31b07ad084241574001df9065cd40618c1a7b95cb42a07b6d08641062ac025948816f407291cc98f81ea206d90f1cc481cb2736060071b1983fad0864106d95aff293acec1075fa57290a81ba8431906e90842415ac56b001bac06bc1086e82c1952ba1b055a000698fae8c424195cba4a056e07c40072f81b3495c742a048841b37009542406572e128106584032e5481060c01a68730077e3b7254a4100dca90041c387e006bfbb71d0e410fdc76804606a884a802e8c4c106bbdede5532cec1072b96b773eea281fba310904007ab41e32072dc1cb5edca83904f841c05a74cb3b0610acc6c106ba0007aa44841cb13be07c073ae56a10a8176e0097522041ee70748402a4c8410095326041c6976d072ac1cb107a8ca1c1a2d072a41e3b069b41b6700eba85041866070a93841bfa536da8eb3b041b237f5261d6ccac1062f81b7e075e825944201842b30b044f400f7078901c8e8c32e8c601073801e7c7402ea0c411bc01525dc18814ba572cca8195cb73a0424b7060f01b3c061981c7e06ab0006fbc18b995cb83a041b66001cf50ef077f01a8deee9fa0ec15b0070e81e743c1c6a076e81a3666006fe81e838c1838007632105da41c7b00ea8330402a0c581072d437254a0100dc9520437254201522072ba56a04281 0x1481df21c19fa3c1e74072e932a107ac41cfe00ed74504aadfcc02a150413e307d981dba87ba53a041df52ed074fc1ced1b344b00a5303040294c4c1062f44435060cc04c1e3a073818dc03fb6c412b00018b4078a818f223f150f61c28187a310a057e01966420217530a04fd81dad32e5f65770018b023b0789818ee5b63fe06580fd41dac32d63c32c001d3f3071a91418ed076b419ed00db985041e66072b0507388fa00290c0c11767b57b9064fc1dff2ff517430a049c4784ca40067a49ec1d31060c45f43007072919b01e62072a10a41d2c0c1af417c060c1a9bb6e8c641001d34073a0566a079801ca642757a00ed985041cbf00da96204f90036e1881663071fc18e30768dec41aa16a127f3bf2a50629c0078a01cae625078a81ca83e6001e660789c1cad6243e163f0729d5ac006de819419a606728407be99b81aa406cb81ae895b832a041ea00749c1ba90668cffc2e88e898c2d02ed9fe572dd28100707be419a3064061cc1aab4802d084c106da01b7607cd0b073f02841b7226006006b81f00a843505d32a0e815a87e00b900b8323042e4032cc94106a001e23065f5e061b41aa530d7c1cbf76306d078d41801c770628418b739c841cb1501cb715eec1c7966d3dbb76a3ad2c1076b01cfa46ea10c241256f2a1eccac157a077b15f0007ad41b6d07cac0254c901065e19))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x5007e841f7f06da41b61dca84390403aea1c107be9d94ec01d250759d0dcae09847dca83090772a0c641ca8eb3b04021cc0c12e006fec19e7067ec18ed362feb31090419b60f30f1001f77070ec193b0c95428041be2062a2552a0ec1674b873109042066994b4ef8acd8a019a8073b16cc007dcc1c37064dc1bbf071ec18a5526430a054a4ced8982801cea06fd16c48e35d3acec106fb469c0077981d41cf2379064d8193a078f81df642a632630c9db86a0725b6d2c16a2865b43b07b6d0c241001da3077bc1ced19bbc1d2f075c41c01a3106607aac1cf106a0749c1b3d068dc1931077c41aef0fda86804dd82066998dc7a16e018f47a236f4b22be001b3b07df41df1a87b43b041f2606d073a82a7b6d0c6410788ddd40075f81f2e075b01ac1a2c06107a981cec06507bf8032e6141601ce707484af418cb84accac81d73060941f794bd078a41e23064acffc1ee2077b41fa1074be1eea0e81491281de836936827a5b20c65328059dd8c2596e8ec14bc181df0fda431905dd41dfd843ba1b0610e842c1edba109040062072fcac0743100a7403058a10b90c58a90c818624bd001d7307c8c8072f41a63060652cc1f770985328041a202b2075a0d541e7a0738192a7073d9faa1d6e8ec187ba85a04fe8aafb6e90241853a40b0418be853a41b041e33268065b4d42b001efa075b19 (cond (Nat.blt j 25) 0x106ca01d6e076a0306090dc0fc0325d4a016ff001fb207bc9589bbf693a8ec100da435059f41a245ed6e85ec53e62f6e56a14be56b2fb0002a1d541079d12cc19700b0742c41a3e001fad0759cf0eb06c85eb419ab47f062bc1aed53d0a0842b01f62076bc1ea30b37b1075ac1ef107595dcc19c1ab306ba5406bca8d43b0419d100ca845040214c4c1066805dca43090659690ec1065a8194c420123d6ad067ec0079e81a78076c019a4201d60068e01a3a54f30196896a871a054a10c2816e1718430a0425d48201281aee6660c9710804b074865ee08681063f80077bc2f01d3906afc1d3707b8c1cc1dbd07bed90b6069f42c81ef7074f41c81d7b73b601af306eac1aff77f07fcc1de307e06aed247106285aca8db4b0772a10641ca8da4b041fe607ed81ff4257e25aa14a81064f72a3b4ec16b76ba528431a041a2d63d0c96108048610c281073de5aa08681ca8d32b04000b87550432588201228068901a2a7fb6d04241875b43b0614ed06c1066fc0078981d28076b0294706b89db81aae06de81fe206d0087537041c691330c9632805f72806b9048c1d2c07c841d6e06bb01db0075a01de60a9074901de043c065a8fdc49402594c410709f2576cec1ca8db3b04b001db86c1d64077881da60a5069981fc1eac701ee40feca98041f37073fc1d21076ec1e23077dd5076ac1da74e3 0x106fd51f8fe14edcc6a02c122900a8312044cdccd0c40369cd4195da32a041e717eb0c1f2123f074f41a652680ca6428040069e53a419f5065ac9ac8f09cc00a1fc1e01e6a079c0cc42e91e9b881efecb83209041da31ee23323a001eac07613206da1fe01db2076b9fd01fbc0ff07cf04c41dac079a1e0a0b8282c341b2406be81cbe0b10b20ac0af07ed41e3a067a0dcc1cb0063d93a002ea0cc14e53664722ef079b4cbb2e3f8ec14e2068f19460c2c1658310a053472371edb3109046886721830b041d6c421830b06569c8681563069888c88c69d2ccac101984ba01aa8068a8c8cdb31769ca81722001fe807a80282237f06a06ee0282047212606cf01f7d077a81da27e80f307cc04941dbc078f13078b1e881bf0070b01bf606d901d2a071b89e81ce67a007bc1de17f1bfc4801df2c5db94a06a1cc42416fefea3109057d25d6e8ec15418f45ffd75ea3b0418332725f68ec10d2c99871b5d4a814b36f64ef062dc9895cc007092a1d48641008752505991c918dc26352bc071d08b0007bb41d6f5f496b832a056cc9c8023a00c9744041d26071c03250820163094b832a041d6a001fb7643d41b2b7bb075d41d717b70f406bdc1dab56707ad419b50a0ac2d8b00cba81041dfa77006ae9db81de0212c0187c0dbd818263723f212a1d48241002fc1efc581b305e8066c81eb20f2)) (cond (Nat.blt j 27) 0x14e7364280372e84107b84e882065fc1da10738c49cf98bd0007bf81a6212907312a07db81a64536078803a06901bba061988b03ec186a078901dfe07ae88fcaac765a732a053a4329cca014bf37b465e875219041af1060c7729c42413099658e9c6c163062f076dc0189f81aaa3b94e2001ef7068f5e068edad81df9060fc8943d01df706d941ea506dbc28200618c1dfd07fd01e6116a17c07acc18d3bcfc18a81c370065311052fc182c43957c26b0640d1d018da989f01aa833c27d2ac2a3742a81b04006bdbb69cc64118190c420162b3b1426310a0590aa06c12aac5da64a040005431305d0ea06c107cf09e4007bac1deb06dbc1ded0b517106e9c18331f90e896a853a041a2e0a2a1f441b38079e01b6207fcc1836077c01f767f80ec13d07de85bc1e26064d2596a0ec117500ba843051482d1494498286a0689b2e3f92c100cb8450419f00a2981ee03690bd2e42bc06b981aa22bd07680afc1caa201b740a7532804329d4a01753841b04295cc6102c157492a731a0729f90ec100369cca016ada73b41b069d6e0ec106b801a74531840b040076e81b28060981de0076f01822076e02de5aa1ce81076d440648c02a10dc1dca84090419e10a28cad41aa30019fa0a2a41db606c901e6406cb81fbf7fa076e1ff84a44ec1e724f047d067f01d760e1065c92809edba80904eb81a7f (cond (Nat.blt j 28) 0x46c478c03b6e9414393a106d8c032594811261e257606a881c7e061f99f418a85230c96538041da71428bd3f6078ec1ef707c9c1ba90c1ee957753343406506ad41ab3071ec1d7942147d061bd2e14901d672b26ea2ef07bec18752473a15b16ec2b52b4074edbc0adc1fab2b82b92f82bb2bc6722bf20af81f6f0028ba07d8828ee0028a11231bf06fd42b82801e3906e9c1ee706ec42862079ac0372a041062901e3e0a0d41ea2078e818a0061e86f41e7407bd01f246428fe0a3b01d78075d81abe069e81d6e3fe52a07ab8186c35a941d640768819a2063f9b9d5c93fd9e43254ca01679db5e83b04a52e4ff06ac01aae4782ad2ea07bd81870100319498137b5ab6e62af2ae074d5ba8ac41fa52b22b32f22b52b666c2b9943a81b04adc1f68006986e01eef00c532404b9f17658e816e296ba73a041b382b46e4db9f87b04ac952e5ca8107d89bb4ad5b9caacac1bb0006acfb6a10641065d93cd5981d6c07a88fc81d380f606ae01cf006aebb6a08641061841e630758c28bf07fd86c01e2b07b9c1fe7341eed3ae2af2730759dba84da5529cec107ed01f7a732810b07176e92816bb6a04241076fd8069d690ae06c10a2f8f96592dcec11226380e54aa06c163b46d077898e804ed369068cf17690a81da4e83b0400ea1a606ef01d419c1e2006de0282907888186807af1653a3bb 0x4b987d957f1078bc0290c481129064b01eb0079c819ea068d0292a72f07ab0192807f807c028f207db84e878c282007cb16b589c1efe061c01cbe0f3075b81ee26ec6e70f432f6f711098ce579800a1e961f44c4e47d41bb71e207ffc1eab07cacc376073f41ceb066e41c6907efd6b0286e07bf41eb906eece061bc3901ee14fa6691dcb81d6d101cb1074f41cbd36996d875a05fb5ba87b81eae0f10f26e56f132d338d97ea3b0578ccd804c41f1409066d96a41efa06ee0186c13606ed0b0e14f7666069d81f7007af81db21f21bf079b81ea807ec81ab24397784f17b94f07f106080192047007ea0325cca01186b5edc6ba5cee86c10101ee346066cd6981ef706ed4186913306ec480be4f4663069cc1f6d07f8c1ce51ef1bc07a94293ca96210904406ab90d4019485814ec3a47351e47b47efa8431090418f807df80304078fc293812f1eb0799c1ea10729c1def33f4ea7e27e5733066fdca80079986dc7a4846012e1ea57e06aa81ca614207bc81ef05a00ab00a07d8c293657d06aa41cb3077b4cf402a1cd4106189f881e3c723066e83bc3b8d8028ea36156e964b83b0508001c1f6012a1e6079886cc794443c57a06a981ca20a0f41eaa07fc01efc0c1eec00cba86041caf074b41cad339076941d21060fdaec1aa37206fe074f55acff8d819d81b8e9438cbd5b880141e60))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x5b5297f106bec00a3b0c7b907a981c2c67c0a5807ac7dc8a41a05b88a91c41ee006fc02064f14a51e4182907ec97c51dcb1f00028eb07db48a019c1bef0628c1ef516d20260c4201075981bea00ba8730402ea0d810a2f887b56780a4f01ae607f98293407a8835241049420609419344a407ef04d967ec060d171e21e30028aa07da428e70661d9dc293b00c76510431d4ca0106b8d0cd485c7a91672233c1f653a4071dc287c07b9c1fbb1eb07f841f7b07ead7a87841fa10028a70a3901f3606311ec41e7e070919d029381e306b89ea0598888e07d90e8c1c760a1ec1ee607ee87a87bc8841811a41fe007de81eb873f075896e04ec0210c4c107ca41d4c420107ed8192e7ff07ea01aa25e742d07df93fc6f93f800a290b07d84e801ebf1631ff1fe079ec1cbb2ee062ec7e43081a29068f5a881d3f0f2005887f81cba062e87f4a07af92c41f60701f3407fa1fdc1d66075801f26062815c0bd42b419419bc06ac9c8c007cc45847f41cb9062e4907af4bb07f12c01f3f07dadb1ea079e41eb307ccdfdc1e35067c48068ec4c029330a4c41fe7064bc19337361b507adc70a2d7176a128107c90036a0d410e156d46e068c438d9fc1cb54f3642981b04187c0cb642804bc1cc420e05682f36fe6aa06ab4ee5cb0bd4007ce81a3607f88cc5cbc1f700a4d8ceccc17a10a0060307ce41eb7 (cond (Nat.blt j 31) 0x4da43faa5a013a0fea4309042821060a325fa92c117000323e5f6068841ff35f52429ac06b07bfd3c81f48b068c286949307bd5e9c197b065c4de99f3f610c24117107ab01e7e060e0eb0cb59ddf999d8007e07dc41a41f7f23c5f377a069ed7d019ff07fc48a92c01efd4f01c1eb34fa07b07bcce941fe506bf76eba12c17655bce84fe3b041eab060c9f8c1e7b3a96736740040a69c1981efa239081f625f112007fb88001e88988e01dc5f48e430a6981e714a006be41eb5070ec1eaf06bdc29711fa07bbc28f106e07fbc1e2b0659c297f060e01fe11fd081fb75386257a1001aba0a0c05b57fc7f48a800a2f01e05ec8dc18c1f793b8072ac28b007bec1faf23607522407acc1eed641fef06bdd1f87fc18f373c20307cfc19f3070081b1ffc1fed069f41a370659589c18366b207efd8987ec0235074081f3e06ff018b007c89806bd9ef088c5e88d91f41eec06db1ff58981fb446346606ae019685f2060e019be1650065c1af57bb07fd48d01841ef54e807eb41cc5e48d41eb107bad7ad7b03ec1fe9067dc306dadff1895a95fa45941a7b7e8070f725f612c17bf3797e4010c6a02c1d843109041fb9065ac0481af007fc0293e0a0d81eac1fd22f06e4a60fec968045cc283900fcb830403f6e1c107b8def0407cd57915fd2801fe1067bd6b3f610c641c97e84b04196713b 0x10a2e0036ea18107eb81fa807ab01b7e0e04b32fa06cc01db0eda8319047a07d8cb07dc283b3780f40ef5b75ae53406f87b69c42410f272007aa3a1cc4241720063fccd03ec00af1b2070c01eea0818ec06807cb01ee80ea0aa0b06ac07fb08ec287806106226e06cb9888182b060a81930060d59e59e0193c060d19e800ae1b126d23a26c07ba41c6f07c8c2ac1e41faf07cb570a6e81ee306cac29a522e50707dd42981ee11854b4081ff5231581feb56c060d1ed400ad0a4b81ee8082822065e88e49ac2a86c09b044b36be07807eb81f2c5829b9181f740a507b805070c818e607ce01f22628061b819f417b0618d5aded000ac0a4b48e09a82a46bc9ac34b26bd07b9c1dc1fad07cad50a6e0507dcc2901ebf101c31063941f370a48c1f21073f539019ff08186b17a061895a9ecc00ab08282a07b989a42a01d81fac07ca940a6dc407dc828c1ebe0d107c80197c4e87b217a060c400aa0750a2e09a029c307dc41c2f0648c1ee507eac1f294c29b60a207af4276e07b8c1c3133816426307f069cc006ca1e9ccdc1a3c0618800a807dece441ebd26607307c9d3e81fa90a1b41ee32340a54bd641f7d5fd5fe12d4ba7a407fec1a2906a94b08906c9c186f7a6069f41cf307adc990dfc1f210029c1f7a00a9803041ebb06c8c1fb30a4e4183c521980b05ae57901fe007a82a57a12c1)) (cond (Nat.blt j 33) 0x10818ad1ed07a94ee8ffd098007de8988bf82c41dba067802c81fbc0a4d81f7e0a58c2b41ce0065f03e0297f0c606ef02b029fa72f06b898fd9881f78064d96c14d429326fe4bc13a0a0e8bf42834fca8319049dc2a47d81c791f1002c02838260072f81f78065e83d82a81fba0a5842ac293407df02bc29f872d06b80bf01db8066f98f598256a1ca8137007dd419335ad5320a4bc297c6fb5300a4849dc4dc28310671e006ee7f2a0c24127b5390a71ef1f007cf81f3a071901c324221f253d4211f1733004e859c0139533004e2e1fa8ec1004dae1f90ec1004d21f2e8e81004caa1ee8ec1004c0a88012f87a753a04012d873cb1b04012b873ba1b040129873b41b04012706fb00126873ba0b040124edc8739040122eba8739040120eb873190400feba873190400fc079cc00fb079d000fa079dc00f9079e000f8069003dc8f400f607cac007f9003726141001fe600a985304007fd0029d9541001ff200a765104007fc0025d9441001f7800a97430400a5a802dd5041001fba7e300398ce800e500b87350400e300b87330400e10b9003812f4007fb801d94c41001fec57f00293b060f000a4f1bb0007fcd8ac007fc97f800b84b7001ff02fe002d92d800b51f6001fed0b41b7070d41eef1c18f106d07cc41eed0ef0af0b56b1273181d2f064d589d68028f46730a2ac1ef3 (cond (Nat.blt j 34) 0x403ad0dc1dc5e84b042a6f061f03d0287b073dc28791c2863067fc1a236f200dc65604196b00da652059a41aef62a831a0432e98a01201b2542efeb843904006906d0a1cc29ee0789c1eaf00fec85041b819652e80a1a10acbbc2a2042c070e01c3a27b29d0e4162a741a072badda810dca6280400670e80a1bc1ceb0a99c3b81e67edc5439041b7e078882a3047a6a342a067cb73adda8107dbc1dff0ee0c1fe7067feb74390428600a7e007cef3ae990e41078988b4286206880197c0fdca98040060edc9549042a310a4bda801e3ddc9e76b04065d441ffd0a2cc032a55813e75ff00c95260403729501065c0015080814aaedca849041d6206bf24a9d468100c96500401d484413f9eba72190419e007cf8029d08010cba4280430b706fc828fa6e6edc964904040e301966077b01e72067ca4a90c68156000e2bb71486410a0d41cb10a1ac28331a400c952307b72a0641140372a501009061882a610aa0a6a82831072b5ca428674e9522062bc5c8ca81be9dc5e83b040372550140193d53d00307fc80082963004072a800c292f0020a4c000a49c283707eb41f7d07decc809942d42d02bc19240a5981ce300ecb8304c8029380a4d0283c07ef8197e064e02bc29fc076f01fa00fa7310678829a106b919852f9c819901baa1484e006ef81c7866642117353107e8803fae141 0x10828b20697610a1901cf806b002f43841df5261067ec029d48810a00fca52807b7295241002f42e429a70670c297113e0a38c28e5077dccc11f10d81e6b07d0a0fc1b2b2828b70a2d41cf3fdc84390419400bb13c0a38cf849b82ab70759c1cf10a2ec1df532e43420283d002e84ec28e2074f8287a06df9fe09f42070f969800b60b956106cac1b7107bb41e67075941c2b0a2e65b2e1681066c0caccb01cea002dc29a10610651380aa0a2f44b01971009652605eec19ae582974071e01c76073b02936065c8a0a0e003fad141feb431904293836207ba070a2c11cf6bae1a813260ec00dca56043698ca010a4bc197700a653105ef369790ec1002b82c01d6c72d0a2b82960074e800ad0a90a8b828b5074c5eb428b3426eba7419041cb624254c42011828ab074dc293d0dcabb729d241067901a80076ce5729ce8123feba731904196d003a3ae1d4e41065ac292300293a10c42410a4dc2935ca8fe4b041d2e7ae0a2882b8007d0a11220a29c03f2a1410a5a8e0a5c02a210a2a01d247a00a291e842a7c078f01e3e0a1e82878edc84390480a0872bfae2815b40798a5729d2810a1f44078dc1ebf066dc19767439c1a3bedca739041ca84e862a731a041de734007a0780628c3ec29fb0a2881cfe77a0a1a9af41a2c6f90dba628041972299c400780a58b717ad2c1dc5e74b04039d0cc1)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x176e24a2b60718d38c29fb06afc2bc296500dc95004012712912806ebc329d0a0107de81ab40fdc6580437194a011a70a4b81daa076c8ae4196006af02aa706099da428f607dd828e606fa81f3400ba813041ab7ebaf87b0436e992010dba6580588373fae6812ac0659c3fb196010dc96580437190a0107e925b29d281c64e83b0429e4003ec0372954117b0a9ec2922075f9fe81e7e4b5069902938dcae87b041f85d41f6b07acc4886883ec1a335f20a1ec3f714a0100ca522054a9cc681160067bc9fc1c2e0b4733003c43d45d828f9077c45902b2d3b60a9d828fd075e5fd5fd828fb0ed0e90e80b90b60af0a6fc28dc16a066bc181f7fa067b43f29da014c2972dce875a04031d48c100dc7540403729c411c28724691428f00c1d26067a41eac07aa84e81a2a0b006ab81d43f298a01075003b83a81d7a0a6801f30065eddb429acca7d84b041a270ad003b03a03e01eb00a6a81cac0748818c19a80ac067dc5fe4b05fdc00ea1311750a6d01d01e028ee7eb0a3c16102ae60a5f8297c0a6a01caa074802cc1d76eda74190429690669567180a3a55e4ddffad04241584858066b997f46800a6dc03a10cc1073110b002e10cc1481cfb07a841e403721c410a2f000e3068b41a2b581dc1cf90038829ac06c0700a6c058c2a630a3a81d667e22029761828e20a8941a2a075b81901b74 (cond (Nat.blt j 37) 0x106aec2b7f1f60a8c42a2f074c42a39974b81b041824068b129f25b612c1075e53e820e20ed7ee0a3c4394293f0e70a2005b81b70da7e84b0429f132a0da7528050c6e02c1701a31005a87ac2972077b8292a077d8bf41c2e081d2a076801a250698801651691ea0a5c41ded0a4a41df52fc070b41f770650a0cc1eed0750dc54280419a10aba418680a5b0186907c9148c1b24502a7812813f06a881a81f2206ba01af81019819c3c0bcc1ca00a8e01a61094914851ad481f06bf029a20059c7a0296f077ac29270adde5a9d0a81523731068f900f70ec73e566005845941af106b94197e1e60a5b41de90a6c41f73061065f44f130adf42925077c4be01c29067fc1ee90a68e996e0ec106bd8372996010da65280428e41036990a01526a6cb74a0418f14fc6396a4004fc1f6d0a0a478029670778c297d1e8ca64219041d6c381fae06e90032d900106b9c63e354cb63a05532dce810954208041d24102a8b9298ee06c1002a28068c4c731b80b04297194cb73a04b0a78001351b60aad8293d076e4183507ae53c029a107d8d1065b428f507784ba01bf906bcdb380329d10107e981fa406b80c0a2d81a6a06af837250a015570a7ec94f800ca64004bf41d60642b81b069cee06c154ca73a065329ce810a7f829b895dc64a0767ad92810a598012b1291ac0aab02933076bc182b101f7d 0x45a47ed0cc4db69facec100e075f04fc716706d06ff801ad22e0a6c41ea91fc0af951b8b3019e66029ad0acfc282328706a941de30ad8429b507dc5498292f16a0acb829b356c56d22c22a078c429eb0c282d07f9d2d402dcc4c1068e81db86a5008d13f5bbd969d0a816a3068064ec1ff8a64cb3b076badda810680069c29af078ac29670a6b42b280698a5aa10a810610759bae1086414f856407efd5953dc01a42250a6b01e280a5912a8d9c2ba0074a01dba069f001a317f2240a6ac1e270a58c29a90719c3a85b05e801a23429a207fa01d620a9807a87fc2b340aee888c29a60a6a029aa0ac8c7f47dc1a3c068f41a3e0629c1a7a209ec3f402e0c4c15604fa07eed5842923a75cb3b0450a8903b769fad2c14aa33c502a33069941aada73cb1b0610ec42c10a2b4017c07ec01f2a1b53ef0698829fa005dc5ec1fe1074ec29fb1f80acb47f029a3077fc297f0a686e10c42410a8b858d2944ebad0c42410a7f509c286706d960c6d02c1062904a46904a839a996d0ec15801731760a2066bc2bae1f70a5f81dfa0a4d829e2078881fa4329072070e819ae068c01962341fe0943b81b042a650a88429ff141cab743b81b041fb637d06bd3727a1ec147607506a52c0a6b40365910106c98017116c077f42a230a5d41872067f82979077d42931324070d42af2061c41c2307dfc283b)) (cond (Nat.blt j 39) 0x51bc1cf006b9401eb0adf41db7875b31b046842a6853c67a0a38a106cc2c100ba040a9f10913cc18f4134009b81ae0077f41aae46a06afc2a6542f437852b31b0402682e50a9e4036a11414ef06b8c4c44c0ffc2a68063c01aa00690078cc0a7acecc1f670a78c1ea1142a630799c2a210a79d4f42b642c1da10afec02a594410a65328044069f02801ab966406dc44bd1bc1f6f070d76bb21a811740a9f81df606212d006fc80a79cebc1f630a6fc2b711c1d7d067e029e326f077849ac1e630a7f41d7f077adae1c8d4bc01be1c29e452f07c181d7c067dc29e226e0778098029e600ba83505df01f650cb742804eb01f600a6f01de02680798029fa0aef098c1fbc179541f01ec369942014c1de7078ec1ff56b4872b31b0478002221f40a6f49a401b82390a7801e3c0a7d880afb0283207f881d760aed81cf043e0942108056a8297b1fe1fd1ff2610a19c287d7f40af842bbd0a69c1b3706da429b7072cc283d0a4e41aed07f941ce5dc4e83b041b600dc9548041d7d5380a00d953280403725001d9eb65a0429fc006c48c829b507ab488029b70a6e42b320afa419ea4727029b10ad942b6322e0a09cf40e0a9943b41f3f2c1aa90779c1f7557052a5710a4cc5b85101feb072cd48c29a956e081c01b61281c7d07ec459401b02310a6e01de607dd14a429320a6d95bc1ce8070801aa9 (cond (Nat.blt j 40) 0x400a6c42aaf2a406ba41aeb064d06a818f400ba862041cbc06be1d80022d22a0a6bc1ef70aba41ee30abb42aad101f37081eb7072dc1cb90aaac2a7f6b528c0aac4022c064a0192c07e981db406df1cf829f497cba4a04022a0a6b002a594c107dd41ef30aaa42be327a00a8753048ec02e9d8010aa943fadda01eb75219051102aa9081921064941f7f6e006dd5cddbc41da9008902bb607e98283007ab0182400ba430052f818e80aae41c2107acc772306ccc02220aed0283607ec01bfc0a723b843b41b04019480810973108042ab547007abc1da30a79dbfc02e90c41fea4319065f2e8e8106cb001fb0a5f42882ab107aac1bef0a30a9fc28e906fd54c6d02c1ea43109042aa1076841ea30a6e432ea1601063d018f8075f01ae207c89b902594c60100a8751065b2dd6810a9cc1d6d007c07d1d701db2068b42c2c2760add429fc0a7e829f8079e183e45652a41429b4063d1ecc1f781b4077d81f7c0a7d1900ba747055069e420a5d55b01efd52407cb41fb73a90a9c4193106ae81aaf16e063fc1ec1bbf0a9dc01f2501a786c29fa3e207dd829f20ae91a076c01a2b0a7d8a881df407bb802a14d0142a0adc829f75625b127355ec01e750a6c55af6a390ec1381f3a00dca66043a88242beb00b74310418ff07df01cb2068070e01c3e06aa81ae61a762a751a058aa10681082826 0x126e07b06bd19602dc2d81e2c0b298bd42b3a07d981a2a0aca81f240acb82aee07cd020abc891bb07198026d0b09c293b0a2841ffb0719c9fc4feba7490403fae94106006f07bd42af3009a82bfc06a0ac80a8c2a26071c1cc83aea1a01a43b41b041dec077b81b600ada1ce81ee686cb75a041b81dbf079e42ae54ba009909981f2406ec82a2e0afe02b200ac982ae60aff82c200aba81cbc072b81cba1b34fadc7eb4b056c0e0ab8c80a8fdcdc66d5d8307f8caa5680372a1a010abe8b070e82aea0a7f83071b81b2a06c800263064fc1de9ba43109041bb80a7f01c6c06bf81b2806dc09de90ec42c10a5c4023e2604f40afc829280a1b10c6e82c12764fa06c942af506bec1c35071a429f9008f80372a181dcfea8a07723ad2c1dcaeb4b042aea0ab815d53d5e7220a19ae9fa92c138023807de81ce2072995a42a32720008dc1e6d06bf81b2f0aad41f7507de41ba50a8dc1ce107b8429f7076edc89cec1fe56ff072942a31008d81abc06307f07e077d02c6e081e6c06bf42b3006cb82ab406bc41f7406e981ba40a8d81f70063ec1daa07f901ca807291cd82a30737008d42bed0c2a3506e8c1ee1ea84319042ae6008bc8b88cc29b507bf4ae82aff07cac19ef0abbc1ee90abcc2ab30af9591470adf029f300ca962043fae5a010a0f41ebbb97ea4b053ac2ab8502ae606d801ee0730))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x42b3c078e81f3e066c0069d2b3079cc2b330b19ccb01fab069bc1f690b19480b907ba42bad082b3b078e41f3d066bc02b12b275ec02aac079c82b3214b801d3400eba35042d3ae90c2410a7d0283e06ce01d240aea047af2b21f8cac1075e429ef00ab81e6e0acb82be00a0c01f38141d3c074a819730fdc868041cab06ef4800ab172f90a9d02aa6079b02b2c0adb02c3e07da8184188a7b0074d81d3a0a20acab73ae1a810aef429730a0b7b7290e412e607b91cec1b6707490037258010a98c4072942b3f843ba0b041b300ae821f2cca81101d750a7bc047a93e8ec13650a7ac1b2d87ba32a042b7c00a8c2b2b078ac1f2d0668c038a88d1cca42b720b0d82a2400edba1041bf776906edd900eba82042aba0a8e82a7a95dba4a05d8c30a5b4282d00b740305da41ee4078902b78009081e3d07d8d8073ac1cef0abec1b3a06d900189f028686f0076928c6cc2c15bc0a5cdd8c1d7d0a9d40082cb2002078dc00cb900082ce40020c02730a7d4ecc2bad009d02f42f01e3206ab42842c2e0a3b05078d028600a0f1ba01be406f89bc42a3c0a9d01d7c5e00a2b81d76974cb3b042a6d097420805ce82cbb7a8eba3209041971077b4027007d0abc020a0f028b80a0e1b901bbe6ed0a9c0196c075e0286c5bc06da428aa5b1075c9ce02a6a009bc1af507c699082a6f0a9ac1bbd1e2071cc0 (cond (Nat.blt j 43) 0x42a63182aef00ba87104fa02c31070f01f7a0a1c81abd06c0b20a2d81cee0a0b01fb20ae825ee0ca810640aeb41ead0f50adac1bfd501bb406dd41baa0c97218041d66edc974905fac02ea0750b2881bc1eaa20282c32a0a780bf02b680a9b019b60a1e01ba706cc81d3c0a0b81882aa40c1b725f6feb4309042b7f072fc00732e806d07aa060a0a82b660a6f819b406cc0282c2fa0a1d81ba5074e81802aa20ada02866074c0294ca01bfe0aac0be02a340aea02be05f50a8b372bacec100eb435065f28ca81d97eb4b047001b8b8c1a01ea30ad8c2b7b0ae8c2c753640a8dc2c7d0624403b721410a0d82c3b0aa996a8807e801dc1e01c2e0600aaa9f981d6c0b80ad8029aa0a190bf9d77300eda4107723a92c106df41cf60adc02a7a6765fa92c106d9c2bb70d9721805b97c832a042a25dc8ea3b0400620650662bb0b1d4181a24be41e7b0acec2c6f33407ecc1a7707dc42c6d0b1cc3841ef10aed480c283d07d941d65075a42b39066801ba22e5072e41b780a88d615806fac2bb37bb06d8c1f6b070afaa10c2410adc000630600652b906407dfc2c737981c1f41e790ace42c6d07dbccc81fb1069d42c6b0bf07bbc2bb31902f70ade4d8019b50a0cc1c290aa841d310af2ae93a8ec106d801baf0a8802bb006be41b7506ada5b21d6817b77b8625b87e32b06e93f8ec10a7d402b4 0x41bf90b0b028e079bdc2a26701fa00cba328068c6e02c152a06e806c42aaa0a9d9ce9b81aba5769d2811c00613380e36828f4073d02a2207dd028bc00cba60054381e270aa9c00bf0610e20e13360a8801f720a2e92d52d01973081ce623e507d0d4c2aa607898033578380cc570a3c428b93b10a3bc2aa5071bcc2f5381cf301d6da71f3340bd3300630bf0acd01fe04e7077e13070ac1bf10b09160a3c01cf00a7f82b306e5065e92c9afc36548601065c051028bb072ce9adcca8164b732a0428eb333071ac2ab32f12ef073bdea8a0166d90b933032c7c2ec2b304828ec073b2572d9281065b029f96e04ae0b1c8ef3b720c241007430704c0a2c418f86307fe0a89473a900eb8700428e60a9f3fadd0241071969ae0ca8164b832a042aab2e92e70739de8832988601002ccc9c2c860a7c41f63072dc8be576992811e4a64c83b069b2cca8177d0da62180404480ab28c8840a7b002ea00c10a89ddadd0ee02c10a7f82bf007d81ac41ca04300659988c6b9aac014e18be82a82acbfcbec1fab4b20778c1db10aec429e93a60aefc2bbd07afe5d2e02c106eec1bf5067a86cd2d46c89d4197e2be070e001c2902a14ca010063019fb0050aae80102b370050a4067e401028c1ff30052f607de801c2af70060abe00142af90040abe800c2c700020b1c4007b2ea07907a2ef0b29cdc01fb5)) (cond (Nat.blt j 45) 0x10aad81f3807b902a7a07aa8293c0a4997d9cdc2afa236335287c41d88e01fbe7f11f007ed82a70001f8e0a40a30a50a85848cddd74c488ff8ff429770a5b429652c293b06aa02c6b0afd429255f57360abe5cdccd07c066e90a7dc2a6f07b94186807f8c1828075070d040a842180596a10a811c8cc00ff4ae10842416f007eac182c6ef001e490a037207e443f81fd20fd0a5c8fe429365f00abd0cbc7adcc460a48029600afc029683e915bb3b6a0c2410aad4ff81ebf07ef425d0860106e08182122e070b479c036f0fa06c102a67061940141f01e8d0760f6383e8db83e4296e3f50a4c97b02af032b1e772d00b54310428fb0b5b41ea55f322b234382a790aaadca88b5dc87941fb90a9941ac1863a6cb42a040103d82ab700706e00b8531040141dc02ea0dc10030f10aae0014f90010f8400c2cf50020b3d8036107006a06906c0e90ec0ed33d0ad8428e55310630a3f430b5841e795e7065f8255086017250a9f88814ac1cf0073f828fa320071e8006e0ea33f0e80670650acfde0a38c185be94bc1c36081c753200668cda019a56e600cf81b41943a41a42b3e07fa93c41e22741c3506fec2c2e2602c1faa243065ec228006c0e70630680e90e833d0e6065e828e17dbe02a27741fa10c4073b5b187ed42650aab4b85b8c00670e606206b0630e70e50e833c07fa13bc1e206c1c33 (cond (Nat.blt j 46) 0x10aaecf07de400ea0bf16410808ee0607a801e7c06bd88e8c2fe0a5981830078a80084f95b400858828be00613e5720050bc13d067e80102e84f25a9cca81002433004ec4f02f42dda082db80abd160eb19aec1e74003842d84ec2f02f41bc3802ecebc4e9364d141e7306bb5ae8de1ca828e976f62d0acc430a4f439c1df90729829d48601001b4eb44e02c57f42c3107bf58802a7b0b2959fe14ed02c1004c84dc2e04d81ac2dc84200719c1c6806ac0014840410728430b0f9ad7b6a102410b7bc1a750b09c28e35fc6270e10acac01320660b40b63a80b90681340b1988bfae10c2412e3071b9895d9829350b0942b29767b875109042f81df00da75180489c00640b113012f0ab0b6802aa606ad41c7b079a01c61002cd90aa782d42c418c4b82c04bc2d0e8c1ef100a8652050a81f62060907e41be865a872a041f3b6fc071f1bcae1c8424106ac42c740da721805cfcb329f2cca810a9d8012975c0a9141f3d0a5857ec2aff10ce8307bac1ee907ed47d83699460101b0a937b0ac1260a81275828c1f3b0a4fdce9cec2ab5142c6b0a7ec2abf6ed6f51ed063070a41a40682a0de82ac494498207ce8293e73973a0aad830a7e82abe1ec7376ec002844802a849049590a53ec52f1b80c1c36238071c1ff02a7b77e0b0dc182a1fb0afdc28b35ec5f70b10abec00a40a65c49048d8378 0x400831400d4065fc00828829a600a46807e857003b8f81116c77f0b1f820b181d0a6e81efa32e27f001e8f3059c5ac5a82c7d0abe41c250ad27d082a3f0ac8c407aac2db30a0075bc2ca70abf48dc9fc0381e41f81c2407cb019c29d08601005a0ef01dc41670a8f02b2007af81ea80aed81d6cdc8eb3b042da9b20ca812320b8060cc0079082abf))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3021]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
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
