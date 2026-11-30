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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,true)],[(3567,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101b00e9764040640325d90101700b97640405402e5d801001e00361d901001d80321d881001d00321d801001c802e1d881001c002e1d801001b802a1d901001b002a1d881001a802a1d801001a060098764040066100261d88100000007c100987560400f800fed450400f800dcb430400f900ba9440400e800f87450400e600d87450400e400d87430400e200c87450400e000b87450400be00b87430400bc00b87410400ba00a87450400b800a87430400b600a87410401002a190410032400c60026c00af000000f04021d9101002b0021d9041002a8021d5041002e002d95141002d802d950c1002d002d95041002c802995141002c0029950c1002b802995041002b002595141002a8025950c1002a0025950410029801d95041002800372ccc1001c8021d0dc1001c0021d0d41001b8021d0cc1001f001950d41001a8021d09c1001a0021d094100198021d08c1001d001950941001bc0250c901001b40210c881001ac01d0c901001a401d0c8810019c01d0c801001940150c9010018c0150c881001840150c80101200874130405c02cc84c101500a32150404c01cc854101100732130403c014c84c100d00532110402c010c844100000023c1008740304030010c80810040032105040000007f0400c840c10000002fc10c00000fc10000002bc1000009f040000005f04000013c1 0x12740cba95804026c0edc85804026a0edc65804026e0ba96580401b016e09876580402640edc9480402680dba9480401aa168098763804016609875380402620cba9280402600ba96280401a2160098762804023c0ba952804013c098752804013509865280402360ba942804013609873280402300ed432804022e0db432804022c0cb432804022a0da43280402280ca43280402260ba43280402240c943280402220b943280402200d843280401fe0b843280401fc0a843280401fa09843280401f80c743280401f60b743280401f40a743280401f209743280401f00c643280401ee0b643280401ec0a643280401ea09643280401e80b543280401e6095432804012a0e809876180400e609875180400bf09865180401e00ba92180400e009872180400b909862180400fe0bc09876080400b509865080400b309862080401b205432080400af09861080401aa00fedc00401a900fedb50401a700feda50401a700dcba70401a500dcba50401a300dcba304017e00edc9404017f00dcb930401a000eba9404017e00dba9204017c00dba9004017a00cba9404017800cba9204017600cba9004016f00fed8504016d00fed8304016a00edc8404016b00dcb8704016900dcb8504016700dcb8304016500dcb7504016300dcb7304016400ba96604016200ba96404016000ba9620406c02e61801) (cond (Nat.blt j 3) 0x13a5feda4090403a5dcba4090403a1fed8409040375fd8740904037dfedb30904037bfeda30904037bdcba309040377fed8309040377dcb8309040375dcb7309040371fed4309040365f874309040363d874309040361b87430904033fa87430904036d121765430904033bd874209040363fed3209040361fedb10904033ffeda10904033dfed810904033ddcb8109040339fed4109040337fed310904032b87431090400fba7621090400eb765210904032587421090402757642109040328fd32109040326fb32109040324db32109040322fa32109040320da321090402feba321090402fcf8321090402fad8321090402f8b8321090402f6a8321090402f487321090402f20b576321090402f20edca980402f60feba980402f40fdba980402f20edba980402f00fcba980402ee0ecba980402e60edc9680402ea0eba9680402e80dba9680402e60cba9680402be0edc8680402bc0edc7680401bf0fe97680401bd0ed97680401bb0ec97680401b90db97680401b70cb97680401b52b60ba97680401f80ed87680401f60ec87680401f40eb87680401f20db87680401f00cb87680401ee0ea87680401ec0da87680401ea0ca87680401e80ba87680401e61a40e987680401e41a20d987680401e21a00c987680401e017e0b987680401be17c0a987680402720edc9580402760dba958040 (cond (Nat.blt j 4) 0x122bca974390404affe874390404adfd874390404abdc874390404a9fb874390404a7db874390404a5fa874390404a3da874390404a1ba874390404abdcb54390403eed8754390403ecb8754390403eaa8754390404a7b9654390404a5b8654390404a3a8654390404a1235d76543904047f233b76543904047d231a765439040475fedb829040475dcba829040467fd87429040465dc87429040473227b76542904046bfedba19040469fedb819040467feda819040467dcba819040463fedb419040461feda419040461dcba41904043dfed841904043bfedb319040439feda319040439dcba319040435fed8319040435dcb83190401a1da9731904042ffed4319040423f874319040421d8743190403ffb8743190403fda8743190401afdb982190401bdf7652190401bba7652190403fffed42190403f3f8742190403f1d8742190403efb8742190403eda8742190403fb1af76542190403f03f3fed32190403eeedb32190403ec3f1dcb32190403eafda32190403e8eda32190403e6dba32190403e4cba32190403e2fe832190403e0fd832190403beed832190403bccb832190403baba832190403b8ba732190403b6f8732190403b4e8732190403b2d8732190403b0b8732190403aea8732190403ac16976532190403adfedba090403abfedb8090403abdcba8090403a7fedb409040 0x405edfedba890403755ebfedb9890405e9fedba790403375e7feda9790405e5fedba490405e3fedb8490405e3dcba8490403695e1dcb98490405bdfedb7490405bbfeda7490405bbdcba7490405b9dcb9749040325dca97490405a95b3fed87490405a75b3dcb87490405a5fda87490405a3dca87490405a1dba87490405a9feda6490405a9dcba6490405a5fed96490404e95a5dcb86490404e7dba864904057ffedb54904057fdcba5490404e057bfed85490404be57bdcb85490404bcdca85490404badba85490404ba575dcb75490404b8fda75490404b6dca75490404b4fba75490404b2dba75490404b0db975490404ae2b7da975490404acfd875490404aadc875490404a8db875490404a6fa875490404a4da875490404a2ba8754904053f53bdcb654904053ddca654904053bfba6549040539dba6549040537cba6549040535dc86549040533da86549040531ba8654904052f2e3dc7654904052d2e1da7654904052b2bfba76549040523fedba39040521fedb8390404fffeda8390404ffdcba8390402a54fddcb98390404f9fedb7390404f7feda7390404f7dcba7390404f5dcb9739040261dca97390404effedb5390404edfedb4390404ebfeda4390404ebdcba4390404e9dcb94390404e5fed84390404e5dcb84390404e1fed74390404e1dcb743904022dda97439040))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101c9a9ed0ca8101c921ed0ca8101c8939ddad0ca8101c81d6d0ca8101c85952a0ac101bfd9529cac1012c5d968cac101bae1d28cac10118e5ea0ca8101bd11865e90ca8101bca1e90ca8101bc25a90ca8101bba1a90ca8101bb12c5da90ca8101baa1690ca8101ba1d690ca8101b999690ca8101b9d95260ac1017999661ca8101b819650ca8101af9d610ca8101af19610ca8101ae9ab5d210ca8101aed1bd951ccac101ad91b595d0ca8101abaccb606c101ab28cb606c101aa9ccb606c101a861d34c6c1011c5d8b4c6c101a91ccae06c1019ee1d2cc6c101aa5952cc6c1011a5d8acc6c100fbe5cea06c1019e9ccaa06c1019e18caa06c1019be1d28c6c1010fdd8a8c6c1019c9cca8c6c1012cdda948681012c5da908681019b18ca606c10198dd0a0c6c101095949d06c1019bd08d951cc6c101085949cc6c1016b5909cc6c1010ad89d4c681010a589d0c68100fe595d086810109589d08681018e0c86e82c1018d8c86e02c1018b61d2cc2c100e965cea02c100e8e5c6a02c1018b8c86a02c100fa5d968c2c10188e1d28c2c1011ddda884281017fdd0a0c2c1017f5d060c2c1017edd0e042c1017e5d0a042c100fa5885d02c100f9d885cc2c100ef58c9c42c1010ed85d0c28100ecd95d0828100ec595cc828100ebd95d0428100eb595cc428100ee589cc428100ea595c84281 (cond (Nat.blt j 7) 0x40060f5972e528100183b65cb74a04077a975ba4b040778875ba4b040060d6596e92c1001833865ba4b040060c5795d96e92c101dc29d6e12c100182da65b84b040060ae596e12c10018295bd765b84b0400609e996dd2c10018240609596ea528100182365ba84a0400608596e9d28101ffd96e5d28101ff596e5928101cf15965d6a12c101fe6596a12c101fdd6add96a12c101fd65969d2c101fb7b63f4ec101fafb53f4ec101fa7b6becec101f9fb63ecec101f97b6fe8ec101f8fb63e8ec101f87b6fe0ec101effb6be0ec101ece1d3e0ec101ec61d3b4ec101eef2e36cec101eb61d36cec101edf2e368ec1014f6e6368ec101ecf2df68ec101e961d368ec101ecd95368ec101eb72eb60ec101eaf2df60ec1013dea5f60ec101dee1d360ec101ea595360ec101e8f2e350ec101e872df50ec101dff2d750ec101dc61d350ec101dbe1d2e8ec101af2152e8ec101ded952e8ec101da61d2e0ec101ddd952e0ec101dd5952dcec101d8e1d2d0ec101495d96a0ec1012e65d2a0ec101db5952a0ec101dad9529cec1012ce5d290ec101cde1d290ec101d9595290ec101d8d95260ec101cc61d36cac1013cdd9750ac101ce72e34cac1013bdd974cac101ca61d34cac101cd1ccf2f50ca8101ccadf50ca81013d5db2cca8101395d96e8ac10138dd96ccac101bf61d2ccac101cad952ccac1 0x40062ab6fe1da810018a8daf876a0400629aebe1da810018a4dbe876a0400628b6ba1da810018a0cae876a040061fb27a1da81001935cbda96a040064cf2f6a1a81001931cbdb76a040064bf2f69da81001874064b72f61da81001872cad876a040061c2eb61da8100186ec9d876a040061b2e761da8100186aa9d876a040061a2eb21da81001866b9c876a04006192a721da810018fbcbd875a040063e72f6996810018f5edafb4b040063cfb63ed2c10018f1edbfa4b040063bfb63e92c10018ededbf84b040673c98ed4b040639a97ed4b0400639818ed65edc4a040063ad97b6d281019af2636d2c10018b7a87db4b0400609b1d76d2c1001824a75db4b0400608a5d76d2c1001820875db4b040062f69976d2c10018bb865db4b040062d72e3692c1018e7263692c10018b1cb7da4b0400628ee1f692c10018a1a87da4b040062af2d7692c101fbb1d7692c101fb2dd7692c101faa5d7692c101fa21d7692c10018a5b65da4b0400628d8ddd97692c100187dcbad84b040061ef2e7612c1001879cb7d84b040061aea1f612c1001875cb5d84b0407b8c75d84b0407b6b75d84b0407b4a75d84b040061c6d97612c100186bcb8d74b040060f61f6e928100183b87db84a040061972f69d28101ea21d72d2c1001865965cb4b0400618e1972d2c1001861965ca4b040060fd972e9281)) (cond (Nat.blt j 9) 0x42e58ca01064f1a064f818a373f0629dced26bf57f56b7adeba8439054b88e1f0b96508050cca0b952080456e6a74ed3b06a5bb4ec119472d729d28106184000d832304bbdfa9ed76a043faa560101fa001508081526430a05aea592a0ec10076421042e590a0100da073c8a002ea10c1da8430905de844bc7e400192c5634b5dc8430904d91f8949d0c2810b652080404357fd065e18fccfc192400d843504032a1c4100ca876043d1dcb72a10e4100b9656053c87f02e550a010b9652806552a0ec13395e1dca743904150c4201d87310904e882e54860195a742a0656a0ca815eb6e905421080400fecb68042e03fb2e6014237eb065998b43fb2e201061e83fb29a010feca98052a13b90a9fc14a83803902e994a01775659732a040066efb6feeac10019be066e7b7eea68101cffb27f62c101cffae7f62c10019b3edafb8b040737066c7b67ee2c10019afedbfa8b040733066b7b67ea2c101ccfb27ea2c101cb7a7f6e2810019a7edfba8a04072fcb9ed8b04072fca9ed8b04072bcb9ea8b040727c9edb8a040725c9eda8a040065f72eb722c101c8c197bcb9da8b040065e72f6ea28101bf7276ea281001973edbf87b040065c7b6be1ec100196fed9f87b040065bf2eb61ec100196dcb9d87b040065a7b6fddac1001967edfcb6a040062b81965edf876a040062b3afe1da81 (cond (Nat.blt j 10) 0x56f72fb6a28100186d063f5ee419217b50fecb28043fb2d6010e20fecb780438c388dc95a85e01960064f13904a819b34f057a062b02c43fb1da01068996fdbb4fb41a640b65328042f83f82a86902cc18580a77345f406089ff01dd69003faa1412ad5e70b41690a00781001950c415f60a20b542080428dce428805e46727306e83e8062e02d2d72992810b44352d92a0ca8165a832a042d65aa0ca8107e00ca65404032a54010b96218041e43fb25601216430a044fc4b5c962a0407756ad0ae0b52108071d3a0ec1675b5c742a0404af061dc19f26b93b9065f81f0025d0d8157a5a665ca19c82e5082010a894a832a05db804ab061cc19ee6b50f14b72c197a07856f00ca9620418202c3fb25a0132b062e418a310ed42b175ab065b5c974a05c9325fb4ec1003b12c861d3f95a9ff0ca0182a4a6061b819e96b03b0065d41c4a2c199c80e061d92b82e5cca012d8ccc527310a07610c424101288186a06795ab0eb03a12b803b6a141065c01b9595106095fdc3b6a5a010fea96804c853dc1879b5ca94a04b0690b652180402d9490171bd84061b12905c82e5d4a0162b527431a0404790618419bc6eb62d57b06f070215430a042d8842010b97428058a5cc68156100dd99660ca81a94ed3b04e63e01fdc2dc036a1dc15280fea768051bc1837066c99e4de44c418018401d8c841 0x15f00fcb638041ae2063e51d4183d096532804a06e00b6531048573661064b559418a700da871072fb69e816396e3875a43b061ce906c1063b48a43803a9cfe431090418f2df90ec1001a6546c096520804906af96ac2dd4ca01064a8926e06adc18ee060c8186e074061f856ee00da43304dfcdf418f959de54adcc281873a40b040068fd1981807112e038480639038e1d750ec17a7001a3d4640649001d50cc1063ecbcc1949ff2dfb52c163000d843305e8db945bd2cc188bbc0259490168258842010bc001826060901a790651aa75e00cba65041a6200ba6420402e99481069995c59066fc183f1a100ed8600403b6e10100edb8604197c6262f000eb86304036e10c163027600a74350419e1603f2d4a015802e9448124036a1cc106199cf1a817a11a1d0ea06c137b37d2eb0fbcb9e87b05cc6a02c140af4433976b6ad51a830a0596a0c6814c01481805ff0699003b6a101060e8591cb1ad8b2b81c036e8cc132b36765b732a043c825948601a873109054adcc68101cf19f92a90f8824a00a0fcb648041a270fcb65805fa5484c944bcb0fcb9680418346263725ea2a82a40fcb768057cc19ec2cc5e77376792294a54390fcb5180546dd028165b741a04259442010018667e25741a200b76510419be4f90fcb758057ab2ebb62c15ebcbed76a04182a0678c8b17f0da03f2e1201)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x11cfe49f4a9495021e45dec550019e6065b801d88441133a87210906d9368ec106cc832d90a011a7001ae06f506ae818fb063dc1a3b6ed063d4529bcc18f91f306ca002a1ccc17b4212b12a89d0b3032d8860130182534029cc0c1396800cbfda8a07aff6a281ecfda8a05f01bac1ab2063c47ad0e41ab8fda743905eb12912882dd08601b9da76a043b69da010edb95805aa9fea56dd0a81b6da42a0425484201421a30b040065f530a306bd81aaa065d5aacc9403b6d9010edb6280402e988812818ee2f87bc0b1082d02cc43bc4787a200197906bc9eed2dc1823005421205dd196dd0a8196b742a043b594a010c1dd8add06814ee72e3b63ba1c5f82bc01303f76e37f3064c5485cc2c100707d7bb6ff667743a80b05398ff05e828843ba0a996b732a058adcc6810a807012b00fe418f777f72b0e70e862a831a042981b84a4073707b062fdbe4006a8c18fc063d819b4066c818720b806d068007643104196b065a52a41afc065d419735a3064a56d4198f34025d9441543e594a010975328065bf2d28100cb84104796fdc4a04037210410a40613432d94a012295a1732fb61a81724865d43b0400cc991a19a0006194c8456675119d6f402e9d80107e0019f507c0fcb868055b99a819360002ea580133896ba75a04bed5a598418ab2119418f5001a6f064d95068c5406ba56d8d27a (cond (Nat.blt j 13) 0x177c2b0065d93a018e006bc01e81ec3b6e1a0107077706684689cf46001bad00a873504192d7792ad065cd39418bd00ba435052b01b8fd8197e07607717f73a0c1922064811d85065d874622ee760ca81014b825d086011418a7b94da3b06e768ca81219430a045017c42b8865d0281b9da42a0432e486010031bf006521205b801e80066fc1b7e0619c7b1650195dac9fc19650780076521041be5d6d8ac100b7525041afa098521804181cd402dd09410ecb76804f0cb720806172dca810630710668dced42c3b6dd601b74da3b0434750659c5a1bdc18730608c1c16fd7bc1e01f41ea56e8ca81001b2a063ff6e9d0e4106dc41adcf8a4f40cba768041871fecba39041ade5ea07895c872a045d09a49adcddbc656e1ca810710730019ad00b762305172600cb764041941b6a060cc6e002d8c80173473806c848d0193a46a00ba32305afd3ac9b436e9da01065bbee9d0e4195cb62a048e01b819305e0428873b30b04186101cc0990192a73200cb96204c00b96260418f4659742a053ec9976e5d0e41974ba3b04d0edb92807b6e8c24100197c35ca08f0192200b76210402e5c8c172406ce4182206bac192c064a8890a00cb9640432e596010ecb968043b6e5a010cb6508053bc7c84a1965c8281872a30b06e5f68ec1060c0000b652505be81ae1064807e83b6d960106cb9fdd3cc183f 0x4000cb96004532e6f82ed0b9721804c8fb2bf4ec1067da5f28ca810019f80fc97ba32a07b2fea2c10c972180498725fb52c100cb419f30f7b97da4b047fdee8006b9d7c61968cac17f67f43722f40cb651804365ba32a0400699c2a9fccc9c19ed06ef0032e8d41064981868062e018b05aa06f06b8210a8c2c11c25d08201517420a058f43907bc3ba596ccac1001c73071c4ad826108201842a31b04000ba32107ee8c8241edb320904bb52f419e501fd1198aa9ea83b2ea2010a9fecb439072d3b4ec1665229064e65b2e8a81ba2d31b0405204f4241a3a0619819247e206eac3b6ea2012f70dba86805df819a47ee06dd4ed8a888d50b05e45e852e4066f03b618a014b3862a31b0418eca31b30b0400a8fba3109042997bc0068c9ee0bb1ed9ee86b0194842010a6521804319486010e65218050a8de832b2066e13a13d1cf9dd0bb00372d041065e5084006e941c380075437041be4062b401d4c8c14fc7b006dec1be5065c0de1707372a00ba431076e8c82414d0d84b04c10b1de01c8036e9041fdba4390419b25e676e7a82bc2b006688197e17725d0e41974ed3b041970061925b2e968120006dec1b7306b06c5e2560009754505306ce425d48601db4210905f875a32b04677c06790197286cba5a06e974cac185cb42a041923cb4fd3b040065fe5b21d681ecfdb8a0478c0)) (cond (Nat.blt j 15) 0x152713a0609c4ec0071a5306da941b91ac065122072fc1bbe073d52258d040b8431805cfd1bc7d45d089da07d6ea1f4cac1067d8007199dbc1cbc0ff0621a94111b63c610ea5f06d9d8c41c3c6e106d8c1cf906bc41bbb060f5c0ce9c1ec5bc5c8190dc419fba87fa3b04076d00ba87304e99c070e41cf6061c2a1f68ec1669067e4b84181f8c077806fd01a7c141b22528068e81a38065c9ff9cb9ba8f16d0dd90ae01b98a019fe067f0ca55d1290af5253cb7da32a040069985aae5f612c126f060cc0069e01bf406ec8bf9cd9cd0183406e881a3612e068a832e5860196a875a05eaa5a94868163900a7522040070e001d0848106ce001d508c11a6072c9276d06fa5cfc1bab06ed53ad3865ae1d6814fc00a965305cac182b633068843b6dda010a75218042dd486017b87a07781bc0cb7218072e3f52c15ba00fd4350419bdba4d32b059d83f9ff9c997e01a68001a6f0b84218041c7106fec1a3c068f81aea00b9843041cac07090bacc00a7437041a6400cba8404dac029cc4c166c5ec872a31b059dd8ac2fc1d0842016a00054210041941b216ca8de9422254b9001b3a73014400cba3305ee44b977af209065e419b1cbaed3b04f2f900c067cc02a10cc10cd801a2612a408cd27eec97da4b040070eea1f50ec17a9a84d32b043b2a1a01065c419a9a87ed3b0403b50d410ea13f4ec1 (cond (Nat.blt j 16) 0x69cee02c106cc1e93276dda810c96218040075e41c3b068f44067d403b6cd4176600db322040069c81d350748c1aa600d732205b95fe41c750b000db737041a7418029cc801125069ddda402e9c9415ea06ba91d96b0894f06a8002a10d4162d95ba84a046b819ee001bb5074b81d6f068cd6ec1a6b073f01a7f070bc1927479074919fda840368c88100eda35047fc3069dcb201ae51efd87210904006a941cf800d8735069d360ec146946d1fc7108ee9f60ec175969cca81001aee00ba833041aeb00d832204bc803b60d4100fd8350452e0ecbfd8b0563aaa6b832a050c032988601001ab8069f0e91198aecafd8b042e988601a6c832a043b299601001bf95018f146306acc1cee06fec183f5ab06684032e0cc1067a867366aa37b1f5074e1c860c2c1068eca9599d9a41abf1019fb068cf2e3b4ec1ec8fd3b04dec0073a4021cc8416a50a542080425508201069ada858941aa9435061cc792e97612c110183a3ea74a832a0656e9d281010b45ac32e996010cba51806e9f4cac165a721a0472a342b51a420a041abc06995cba4a040071cc1be606fa1e0a74218044ac1b86d431d086016ec1e1074981b6e7fc070801a6e249c8325946010b96518059d99c01bf406fd8186e061ab1d368ec15bf974b83b041864974ca3b041a3300cb766041a2206093728c42410a362d068ddf 0x10702403b6e9410dbd1906dc8036e9c81069bde001d7b6ec06cf31f6cca810640ed0ee1287c3b1c8601731fb692812a1a4db32a05e90073f2aa43006f94180182906cfc1d766e706cdd73c7cc3a84903a31d36cec1070e81b6c76000b873505bc4ce41af700db43504032d0d415b153106ca431d4860152cc97db4b065d6ccac106fd8599bea5f6cca81063b43b65d60106da31f6a128143da87b32b06a13e8ec147306b8c18e587ba32a04049fec1c69071d41af300db324041d7d6be15aa81b3e06cf15f12f18b10d8280193606d98fb1fe01b225f232c0d1d018ee62807806b9836e9960107e001d7b3daf01b3a434064d01ce006d91fd888e9d2ccac106cedd36cca815783e806bf97b98a01d81a36072e01d636b406c90036e9c4171a3683c1ae13ae9fe0ec1426001bfd7293fa2397a106aadefc1d6c6b723a101b3506cfd1b41a337f1687f9c001bfc25fd01afa06db018b8728273268a7db32a0430b11c1d6a2373fe1c8424147601fbc1c3d071a41ae700a7425043a42b41c200ca7218041b31ca7db4b05ad818ea003b6cca017ea070f803b6a501070dc1c6306b841be35e55fd2fb0ed9658052aa5b6cca8106d4a9b6cca814ac0eda658041b3d0633729f6cec101dd5be499025508601006421205eb5936cca812657b5928195a732a043a5486010003729c410da7328065729d281))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1cbafd8b04fd3fb2ea24106bf41ab906cfc3fb1960152e6f4a94d83b05fa5fad2f81c6900a732305806b80a942d81b054a4bdb1bb6528164ba73a041ca900036e5901077b9f8418ad5611c22bb72b7311ef065d4006ff81a7c069d81bf4522068b802a604c1742a81b0590a606c1b6da74a04bb40060bc34aa658210a05eb01a6801ee41df2081bed26777706dcc1b6943b6b9001bf60096525041ae1065b402a600c1060e002a60cc1621980b050d8ba01b68b6da32a05a9c0072901df3077f41bfc56a09b81cc83cc1b680e62e03ed3f0001bfb5395615633b12b4cbfda9a04006fad4077f81dfc00b732105673a0779c02e1c98100b873104036dcd0106d9c1aad06a941aa900b9823051e419084201541bbd4e9531077e9dedcdc1df000ba823043c01b6e07795bd01bf20ecb65804032d950153206aaa592a0ac15371260cb53280419f24ea7ba54ba73a0652e9ce810edb548043b6e5201b5da73a054bd38432e59201cbeda9a040076c41ec36cc8201072953077a81de800732030402dcc8c1076e9c941db20087203041ba206cd01a7a069d01a72732810b041a7f4660042102042508420106ea53b52d5396a06e02c1a82b80b05c85532cca8194cb32a0418370eb653805ca03150420106ef41bb1069cdfc9db65a06552a06c14e30c953280519a576dce810ed9548040068767438 (cond (Nat.blt j 19) 0x1072a41cb74f45c6f819f3301906533060f4f8850c1c6146706b941a392ff0ecb958054b86b01a301af37c5cdf9800183b079d0193b5a1145fc1ab906cb4021cc4c152806298df00072941cb34f04c1800369d90152e060e01e71079cc6e46462064e01a2657e0ba7428045ec1b730087303050860c2c1063a69b610a811a5014a418331b456b068c41c3900cba83041e6d3f80ac5245ba241df506de01a2e3c688694d411c868c0071f41c6f071ac1cab071ed49c1831079a81e6c50fdd50eba658046c57075b00372a5c100da9850578003726141068cc1df0064b41b7306ad41a2906cac1a2b071841c3f43700fda8507aebf62c1060a41c315e3067850e7fb210e4117a0eca768045f03b2a56014e84f132c1c1ae04bf4f50ba64280772990e41526431a04d9f61084241464a6c842a045d00070f8182200db985041a23070b418754f0128175070001c6c070881c3e3e632c4f6060802e9942010ba6538042e99460117e00a76510402a5d4c1076cc029d94c106f800261940100b9653046f802594d4100a8651061ae996812a1067dc1c2150ccc3e51a83b6a160100da9710419e9067e4bb5965d0281070981a60068c819a85002a608c17596604281060d1f891c82e98ca0100da63504036e8dc1095d5bec1aa506e8d2f00070a819a2611b81a3a39f881df97ec07894032d94813eb065 0x13ad3bd0793bf063fd2f43acec40eda3209041af506eccd889b8ec018e73bd3be064bcef0ebc0570061e85a81a7e095f81a2a07291ed00073941cf356f061e41a7f5b37eb07ac81ed0fc1f4280ff81e8980e94df0d3b75ff3b606984ee0b06cd54c0ea881b906bcc1bb1062ce1ce8c6c10638019383323aa06fd0ee41a6cb62d31b04ee8193b43926bb72d31b065ae1ca8196cb72a041a760ec96580569c006cb8187206bf81e6107ab5dd8ce0e881c763b206e06980ed0cb2a1084241b6d842a04007aa01b71061b4bf418e353e3b8060b41c2932906ffc1bfdb6d832a05dc9cf81c720158c186d07a981b6f061ac1e3e071065969d368ec11700818e053b060a81bfc001c6d072dc1ce5072501b10c4ddd584186b06d1ec3f00700710788c1c31075e4707ae9488c4f2065071fc1f4197500da645041e3b069c1ef01f4e956901a3436d1018b6064a8df01a3e32c477071d81a6c7a41498c1be632a85ba42a0690b4c6c1001a6d06bcc1ea037a46223a53106b8de8de843b6e1601071c81c6e076c0df01a64071b0006c8c1afd06bec1be9da74219041c685ec5aa5b80bf0b40cb542804e887881d331bf00954240438018f23a406ee018aea73d81b040072b01cba5360618078419f67aa578068f8f401caa4260674f74bf68196a0eda9580435f55a74ff0e30eb9658041a3a594f06b91b00)) (cond (Nat.blt j 21) 0x42f82b41d275b3062f57d41abb069cc1cef0e006f8528c384390193112f07bf87062ed9956b019bd06ae4183d1fe071cc1c654e73eb4f822c4fb673001d28073d16c818bc23d063073c17d01aba1ac066882f41d26674077a82b01a7200cba85041ceb07bd02f81bbf4a10bf0e200ba83704d064b84662066e81ab606ee0183a070a003b661410ae062dc8d46e96a04a07b4036e588100f8c1a6d06c941be1062dc1ef007bc92dc4c44c83b93844d01af906a957f5bbc2e9086010cfd04e8ee59984dcfd42062d06f47e08d41ba8234001c71063ac5844d01efc002071c01bae063a968d7d84d81f25134132001cfd062c56886e8193508fc998ced97ed48c19310659d3c4f9d3b84841c677a700193423195ba64a048bc029909c107191886a02c17a33e30fd001cfa5a4062b88bd5073881a647f847417e065d0ee82d50cc9d42bc1afc06ee01cbe07ba42c01b6c06466a1b200da652041ad48419ad069ed8d57cdb941d3d069d4f06d8c3c17ed7bc3c9bf403b595013bd074d83b550a01063e418bf157cceb98ecfa88a81d7b22754da63a044a0193a063891f01c2025098c4281b63d81b04054b973a053d81daa732a80b06db69ce81b4da73a0432d8ca010edb42804193742b971a041920001cf95e5627061fc1eee5364fe069064ec2e9cca013af5e63f43efeda743904e80ee8ef02363 (cond (Nat.blt j 22) 0x1079b84d41b41a8036e9d416b907bc8036dd1c1068b0036e994107a84bc44c01be906f8c1fa007de970a75328041dae553a12881dec064a81df4077cb6e9d0241076a548d2fd3a9d13400ca7640432ea160158d4e9065e4b5fcfecb6490529ad9750ec11425760768cd381d3127103f61cc641db87319049b81d2e036d0c4241fd43109041da9ecbfd4b040caed86a05147e06e800578521740b041d78db8753907f61d4e414b4074901c3a264ca7ed4b057b00075881d7006ed01f6b0a653280546a106eb56b01e23401cbf074e41e3507ae01eba079acaec3f1107cc0ef81c3b06df4182d06bc41ae707ba25a9d0a815e10cba84804036ea14106bd01cfe06b888f979c8dba643905498190c42010c3b10c83b54c29ae10a8123d204061a41ba300d07990ad13a032994a0156a1b29bb52c14ae2ee063d81c680032990a0100a6424072bb5da8166406c81f816c81ba8071901866063c938829884201564001d320ed1402e9d901679067c419bf07ab01eba0769c032a108106b880372a141006c898d6e12a018e207bf41efb069073d81cf2066a01a780e33ee060b077ea181e07994d819e206ac01b6006ff99a9be82a4192842a831a042b01d71064b55801aa96294223e40cb620804fd19c18aa0c281065ccffa56e98a81420001d29076bc8f822f206e85f946b41deb064073c419a3 0x56d8b902a29b6d0a81f842109049e01f356b6001dbf06107a941eb3074ccf901973074dc1d7d00fdb85041b6e6fc00ca652041db907784f485e02c02b402ea1d81074d81bba00ba8130650aa06c106c829d2e0ec12b5071d41daf12c63a6350708dd0ae06c1079c1ab1b8b1b6dd28107af59941e3195cb74a043b650a01a64b83b041da807fc9db74a0419b5077e69cee06c194db73a049c1ccae02c1001daf3b40658c1f7c07f911074a41da516a0a207f07ed01961073fc1c63070f41c3b4a5075b5a8dae65529cec10095324041bab63b1f8065b47dc03b1065801f7b381e7207a801d20074981da207f07ad8c981eb462f26707fb01cfe241d646e86ea06cb82fcd0d842180402e98dc1066c81f7d073c018fc075c81d6e101d6a075a0ac81c662a6066e078c1830073c8aad8b0ab03254860126595ca64a055d40078b41b3b061ec18e7b872109058e81cf2073911a08f818262a8a6d832a040064e06079a81e78073e01cfe07bf41a38060d01b2a00edb8504ddc03b6dd410758018e0cadb76a0418e10ca65180419a8001d35075fc1c81ea92f907a9c4e81bc4e04e41e616bf06e079cc610307ed8e902994c601064c81f6b3fb070c01f252ba064c018018b262123906106cd01d3e2a6266001fb647a5ac064bc1f6a070bc007ca401d509413b0478001d7a07c9c1da0078f01a41cf8))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x59b03b01b86c41c3b743b81b05bd19001e2d0a107b941ef3075cc18af73d0e707fb0206ecc1cb3070f5acc19b11af2b74fc3c1c6d0ea66a001dfe0a0075e01df41b90f10ee423066c81c01cd606ec81c6c2d3d19fd2983070a818aea74db3b041db54ef6bd6b106ee41de1001dfc078a8907e07b881ef0075c01d76421066c14063d81b76077c81b81c41c6a6674f295a642a0729b6d2c10ca6508041a7167a6761b40ec0e9872b31b069cacc6c195a872a065729ca8106ec41de96e7001d81d6e301f73069f8fe419a807ae81ee8075a0283409cc81d018a4064c8fa00078841941a0b071858f8fe019a7073bc1ba707f801d41d6d0e60be101a3b5e747dfba6439041cbc0628a9936cec1076a4aa5ac5a941bad076d40201f6d062065b842109041c41d693f40668c18e906da41e7f2f1181da7061fc1cb9421b30b061b6d0a81343b6196012a41ab5f40dba858041daf06e9c0077a8fbc197e081b7e07ee46942f42e81b6c16b2a267e076b81f6f06e991c9aa806de3ee065f41ac1eaf07af41d3d075841d630bc0769cc06cbc1b797272d2fc1d23074842d161036dd0a01a6b742a05aecba41cbf5bb001de6068075801da406cb02e41eac07ae81d3a3eb065e81d3e241b7672461b212f01d200b14c6842d8e073f8369d0a0107285086e02c107ecc1da406da002dd0cc1743b80b041b3c (cond (Nat.blt j 25) 0x17fb00d8753041bf207bc01be600d9750043a81882a40079c03b01f3007cf81dbe077915d81ebe067f81ee806bd04c81c43a81be4066c80079a41b03ac1f2f07cf41dbd0778cd071d5d4acc6c100b76550427a50e707f803981bed003a01e3c06928036e8d01076fc1c7100ba3130654a8c6c1074b41cb90a0c04ac1a630729d51be873b31b0402dcc4c173f00b83130402e0c441077f49a402e0c181782f1cc8b073b01ca82e8001e3d0a0a81802fc1f2307cc41db11f813012d063b41df577b125068f4307f8aea1cc6414e46fc001e3b0bd076d41f2107cbc1daf063adde49073cd8aca26c06ecc1df307ccc1be97677848c1d71341a3b0a0a01e311f612e12b0788c1dff741dfb077e418e9073dc1c390a30a1382a8b952a81b04b687768081ce80729019ec6bd007073c5c121075bc4b1cedd8dcbc589b9cd95da74a065769ce8107aeca815369ce81c9da65a044fc1e370729ca275002d81dae0ca6538041ceb07be588c032e958126306ea950fa652b81b04036d940100652130448a98ae06c1075901a2e07bf0b98b883b654a010dac09b419bf94ca62a041cba067b01e2e720276273275001c7d071d41d1cb5bfc4d2576dd281a6db74a044cc1ead3390f454db63a041d2854db73a04010c8001069a98cae02c1731b80b041d2e0ca6328044be98f606c1001e2f0e91028c1d7b0f4 0x5709cdc1dfc06b88193a2ed001941fb90fc642a81b0418e40fd07ab81ea60fcc9dba6a041f2b0c9642806592e0ec1001c62065f1d881bf2079c81c6a0d4d41c7e067f81f6600ba325051f8074180197a06fc01c60760079c01c6877e07a812a428310a0ac1a30070a0037290c153300ba74705da81e62064e81962074801d74074981cb8067a91bd94a8c6c107cf42f93dc1af7a42b30b0657290a8186da42a055f01f36621b30b0400a0c180a1cc02190dc107f8c1fe1071f41c7100b8635041c36065c01f3a1819e0066f81cf8064c81e3a0dcd81e66070f9d891cfee994a41067c56e80454064c01e3862b070e81fe4079995cb2a36cec10a366d65a742a041dea073b1c840079f51381f3b067941bf7062e41aff10286a07eec1c6b072edbec5060b41fb307ea41c31071dd70a1b11e01fe10798c1e616f5731063c55bc75f262b57ab752109055073a97c81ca820280cd4329d0a0100d381ea82c1fb8070b9cc01e28060982867071a01cb86f8b873109041829ca5db4b041fae07e901d740a19d3a52b41eaa4736a9060981fbc078f81e3c078c1bc1cb01bfa063b15a83b698a015ec061c57b4329d4a013eb068f18a9cc6810eca52807facc4241ca7eb3b04008506e84007cd01de407d9000c282a0020a0ac0079b41e232262270ef07ccc1de707d841de110815eac1e7f07f981c2d)) (cond (Nat.blt j 27) 0x1072bd3d81b2b06607b841ebf7737af065be5aa10a810a46a86b4005410205562a841a059b9ca46cc1cba07ca800ab0a8141c3b079ec28fa1c1d230b713007785d0ecc2c1073060b9462a0a3941eb607ad01c7a7e6174070f01936764067b002ea0c410dba62804196a065a17f15ed9a5a884f1c941e99a8c0a0002bc19e106db41eb107aedeac1cab001f780a60a30a3d436dcca01073f42c5969cc681007651104d00652160449c4b01c6806b060998881f220a2f41c320ab079c81abe965a31b061968c6c15736364e9072a01eb276465a841a04610286807aa41c3165b831a044c81cfc070ca7d83b040073d01db206db0407a981aaa875b31b04407be40073c81db0164079f81ea4063a0187406aa2106cc2c107bdd49d04281001ef107707406cfc1fb30a2c028b253400a652504e0a0fc19b6066c01d76066f15070981a74070f1bac18c1d38076b01cee5680688a1d6ccac100ba303041f41a30965a32b041881f675d6c5599cf00369d1411d96a10a8173500da841041ea2070f81c76071e03b6a1a017ad4a007abc1f6f07d943c01ae3096c41b330e70e5018868c2c10ec07da43b40842b30b0610acc6c14a206af99c0006906cc428a4079d41e73070e5db41d71072cc1ca706fec18f5071b41ff9079f41b2f7230fb2e23b1078e54f0192906885a8c19b50fd0db9658041f38 (cond (Nat.blt j 28) 0x10cba528076e90c64152a430a040141ea80a3ec1e607ad0083105058a90c68107b90186e060981dfc07c82e9360ec1465002f828f7181bb4071e1ff828ab0a2a41970333076e01e22075901ee87e2073881ef206e91de10981eae00dba74056065f41a2900ba73305e9908a5a9cca81f87310905ad02c9cdd9f0007f8c18c28fe1c28fc1019f3075cc1a65071a5ea1888293207aa5481acffac8424107b981978a84eb2b0400b608407f060e81818d828fb06df828f107b881ee00729819b07ba074801962067e01cba07e981eea06df1dc05a01ea6065d81bdac01c17fc00b50c28f807e060e5f6350a3e81b7d0a3c01d773ea3c1a61075d41c6507b841ebf068c41ea57f1072941cff0719ea12e0ac11660658019f6065d01fa406d6ae06e5fd01d0a3e0282507c00cb762041ea813713c071e018a6081d74308101c625fb07a893e5ab0ddd1c5e002c42b84d84ec1c77062b42920341e818356d8c428ec081ebd07aec1ca1066aded41db9073ec193d067cc1cb513c0fe77b0a1841ee50fa06ddddac1ea12969019711656726ab0a372e3b66730a9002c02b428e90a3ac1cb0067a81df8074e81c6007a813dc286007b881ee077407e7b0065c019fc0a65ee6716aa77a72d1200a46720a20a83b5002bc2b04d04e41c75062ac1e01833658bc28ea077941d27181abf241c3f281e7f142878 0x106ee81b36ba4d31b041f3152a410a041cfa0684a90028fa07cfc1ce130f073fc012a0a3e41f3e067b01b41ef0072a829655f4075e01ce0799fc1cfe6715ec5fa6707346aa065c81cf80049428f807cf419eb0a5b9c8d9c81f350a1d41d277f0062fc1f7300ca965041ac28b24ef0a58d1c0cdb7431906dd360ec1073e802dd0d41db7421905fb97997d36dcc42416a30d7b5cb41cf107684196b62b831a059a0012106407b9c1ca11b500cba75043c856750f84bf60c4241079ed1af29fb4ec17f3003f43e41fed0a3b01f2f07cc41801ee3071f440cba628043b298a01075a4f061841bfb073ddc951adfb400f70fa0f907fa828e907cb0f41ac032594a010a4f8296e6a6701ebf0a4d19b876e50f1511e01ba7078fd8281efd0629c183f653a81b041ce6079b81f380953108051d2572e8e814ae8f606c152a310a0400f007f8c28e207c9482429386ed63c581eb93001d0c4c17bc00831030772a04241101cae435541eba075b80360c4c107bcc1e6b0769f2dfb4ec11400ea0a2f01eff07c8419af00965220432e54a010a4c1b958d0e46a5b57b432e2e30cb742804207bb9bd01ce67bc43a003a5ec01eaf071a41be962d061c59a4007ee028b707bf019aa2c1eaedba7319051996c58f41df17b16b9003941fb6241eac0a485ac82f919457b0075b81eea061d0182c072d01f2646346c))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x10a5d019b10cb5218042cdce01d7207df1cec29f107cd819fe6fd76a7654b6115881ca20a4898e98e76e9cc2414b413e0074303041dec6e206ed12d938800b07350a6a01d3b73865b842a041d6e0a3d94cc1f78074a81a24101fa065ba83a041d7157f76257e078cd8c41a69069b428996e0ca81078981f24060e40169282b1cc429a4074ddcd019f7075ac28f3530066c5abc1e73076dc1cff6b96bd064069c42815f0eb01beb060e000a5845a02ac1f2e073a029a35be652a81b043299b1bbc007da9dc01d62060dd2d80071941d33062b6e57612c107a529831a054a5cc68107782e5f60ec1001eaa6b107dd01e6a004fc29b00a207c941cbf6e25267207397216a807b8def0ca41ea50c1f63076077004ec4f429a36f47f207da828aa074f01825063d1ce1bfc19828428e852507c9029790a4b41f7014282e35c8029ec7bb07af01bec07a936dd0c24106e07d8418eb071074ac1f7d0628d2e938c1e76e90c24152a431a0400a4c44e84e4292907db819fc00a8545041f01eff06a976e950e41dba8309076ea0c641073b11f81c81be007c8188002a148814ac5fe528310a041eb0154a9d0681141bbf1c8004c84c429776e87e607cf8287e074c1fe418e80a2f01d41ef8072c8296d0a088a079c01db206ef00210c4c17fb217e8029d0881181efa5432e90a014a662a741a041eaa (cond (Nat.blt j 31) 0x1067e029ed07bc01e3237f081d9dd81de47230a0c80061b41fe762b841a042c58add468106abc1e2b07ba41beb875a31b061068c2c10a0b44e001ae0f16b3776076c01fba07dd0d5a0073802960678093d03a1b06fe801ad0f0775076bc29375746b2301f7307ee55fc1cbf0a4fd9dd2841b7d0a7a01d7b778068ec03b6e5014ad072b028f20a6b429e50a8ac1f680087323041ea507a8f6e9c8641079eb6ebe1ec1063ac1af706d8c3ac28ad0a1e4187865ba42a041a2252e43207fa01f2007bf81936642b81b0690b606c106eb0cd058e5935cec1ecfdb9a04286a3bdc6eda4a0400728829bb063a01a3a76e081ea406ee01fb6077c001a107fec1ca10639c1a3976d0e407d9c1d210a6f01d6f067a5b9dba0182806dfdde80194c9815000e2767076841fab0a6e81d6d0679c29b80c42819b70a0bc207ecc1ea1076957b818b95ad776679061d81f7f06cf5aa01e67001fbc0e1766076801faa0a6e41d6c06798036e594100b9652047071f018e2068d1d7680a3881f62072b81ea6077a81d320a4b81bb23e806b981a360639065ee5ec067e01bfe0d382e5360ec16b963063462f62b069bc1f2f001fb83e607ad81e6c219830a053dd8c98aee7610a8136400186e7f95c1e67002e41f3c0a6c41f68568068db6ea10e41005cc5c45d029f106dc829af0758b297612c10ca521804029949c1 0x106ee81fe6073981e680a0a1e9806028b3073cc197b77306a9c29310739c192d0a2bdf881de10a09c1a2f068dc1a2d0798432dd4a010a298186d943a81b040073c019a05428b40a8d42a65074e819385ac5ff76b0cb9628041dbd00ed8450428a811e9ae5f50ec106ecc2b01fbf123072fee761d6810a080f0028a50a2bc1ceb0748c1e6f07cb41866528431a042868b9d852a05d610c681758430a05a8025d442010097504054610c281b9d851a0432e44201009710005c610c2810c1ff492a871a041cb10a0d4007fe8ef8036e1cc107fa4196d7ac76e5eb001cbc06591cf02a210a7dc29f50ff1c1daa7a4065b1e068901dbe069e0185c95c841fe80a7b419dca01e41922067d01a740a1b04078e8e8c3075c81ff00778818f65ea7b307ef03c81e14a5d068106aec1bf5078d4007fe01cba14196a069d829eb7029f542606c901d81a74001ff172f7a50a7d01da7067c42869072e418ff0fc7a1076ec1f7f00d9833041ae806288207fb01901ee2078981d6e7aa3fb07106c881837003e9dfc1db907f8c1cb70659c29f00a7c81dbd079cdec97941836073003e5df81db80a5815f429f10769019fe6fc07f89e85aec1a642429fb0797b00a6a418706ff07fa96a01e72082c43b83b400a7c01da30f877d076dc1e0036a10c17ab07f81dfc186e5a607fa01f7a0a69d9f5da9dd5eb8293e57b)) (cond (Nat.blt j 33) 0x49801d7b06779c0a1d41d7f0a38c1deb0a7d42a0292106084c0aaa02ab8341d630a6ac03721cc10a7a0283806c8988418fc0649b2a3612c17b72a10641063074c81c3807372a2040a0981801d3007ac01e2607098286a06089700b8755041caf853b41b04023d076f41da516296a752a057f4ccdff85e1d4e106c1072b58a94c68107af8a0028710ab80036614c109853280418b4073a5486102c107de048a5aa14a8100db433045c0365886011c1ff9075eeeb614a81ba5d43b04ca032e88601753840b048694c281001cfd07ce4283796db85a0614ed02c106ef61d6d0ec10a49085d4c2810028a8076c029ba0d852180418216770c00a5f81ff672b073b002220a0dc1ae55e4063a772a102411c1cf606ff0021d49c1721840b05bb17a81d6a075981fe84fe077a01bb2007f81ce707fc71f6e928106b8002e90cc1ca8db4b041de40028390620a2f428e10a9a81cfd06695df41ab13fd066b41842882829299b42aab1428315ba5b60a2dc1abd201deb07fbc1a3507c9d6e028ad943a80b041a36431a80b042e50c601002835073e4fe5d0a09419a90a998287d0a2f5fa019336277f007fe428a506ef403b6914107c9828f2b9d872a05ec485d0c2816af07ce0865cc281240072f01cf40669029765bb642a610a1e028b80a8e42a69081ff4181d3e5b062315dbc1de21c28ae29eb028a4 (cond (Nat.blt j 34) 0x41c0296d07a84190aa81b3d06be7ee10c2417f0066c800aaa8ac4186f064b829710a1dc1e31060d99e03064b0206bb41af50e0001e7e0e30a5a839c1ff2076885f02807b002af0a1d41e2f060d19d8d079f41fe10e20a5a41e81f33076845ec1fc7ac00a988aacab802994cc10098626041de80abe42930098210804186ddca8219041cfc342870078a8182f671201e7807c801fbc0bd0abcc296407cb802a0c801075ec1e432e8ca017721ad1e4ba7d43b045cc9fd4a104281731840b041fff1b2ba3d41b0400a58c29650abc2e9f612c106af81ae676c0cb7328042c01fab07bbc1ab9064fc293143a810a042981ff6063c6dcf606c1009f89ec1cf00abac29220a5801d640a6c1dc4e0a3f0a00edb45041fa907bb41e6307c86996d0ec1ca8d43b04681fc020a4cc1e6930d500075a802e10cc10a79c28a30ab8832e0ca01873b41b060c6d02c10639c00a9b89c81933060cc29650a4dc2ae20a3f55c81e070a4bcb843b10b06e10c42411c1fe5063901973a73db1b05ec000a9a89b81d37764060bc29610a4cc2abe38292b078ff29f612c10ca73280480a3dc5db8431907ee10c6410a1dc196db87521905ea898c1a6202576e128106bd01f7207ad09850c6e02c1324062e80068b8036e104107adfe10c424106bc29ced06c1062d88f00261063f819c1d34078a8286e6c00a1ec2a3c 0x17fd03ee90c64107af81b7a06be1fec29b207cfbea10c641843ba1b0419f844009752080460087520041b71c7dba5a041cb422d0029270789c2e026148201077b82a360ad0a9d028e4065a449431d4820107aec1b2f0001948081062841deb3428ff062e818e2069cc186b06e843bc4c02b380a5bc29a90a6bc2a330aa0a9c428e173b2401d484810f57f9008752505dc828b50c96208041a260818b07ed12c474001db507fb4297707abc1ae90a68e10ee82c1fa84309071f6e1281067a002e00a3dddc4287d0a38429bd0729c1eab2a506cec28af06885afc036e90c16ee06d9a5ee0ca817e6079cc1e7107f9c28eb6eb074e4286fb87fa3b041bae067896a028ba004902b2c0a58c29a3076fc2a2707e282aae76d1beea1ce41078d8607ed028a4066e0293c07a9028b81018747670a2a81aae5a40a5eaea10c64118193872d0e80a6ddba56a25f60ca810a1981ba8004802b280a4fc6dba87390428a0a87b43b041e7f0a9d81e310a4dcba82aa8064a81977ba843090429740a5b81aa8069e028a4fb43109041b2b064c818b1002aaf0a4a0acc29222b60ba0b10a4d81e3e0a9a028b40fb060b829a20a5e0297a061d02afb0acac1dee0a3a028e6077c82bc1d0182f0d96528041876061ac7a81862060c01de32f5248064c85075edea03064c0ef01865d2d02c107f8002b0075e5e982931)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x10a1881970065e088829ea56a073c030ac065ac19394ba065bc19240a8f0192d068bc19a0831a40b04af000e50659214e902c1853a41b046c81e2a065f003b9064b403b5069e003b41ba00ecc4f003b513a00ed01d2000ecc1d2100ec81d2600ec596a1ce8100eb32a74cac100eb41d6500eb0dec03ab0679403aa6f000ea41d7900ea098803a536200e98da803a565a810a0403a365a310a04037e079fc037d07a98037e07ad4037bdca954904037907ae0037807afc037a07be0037907be4037807be8037407ce40373dca9439040371068e00370068f0036f13300dbb729cc64100db05b0036a06988036a00dcba10400a68d2cc00a6995a800a694032e61410029a553a00296800da97304036000cba6604033e23b00cf40329d80100297712800296056400cf402a5940100cec02a19481002aed00986560400abac026194810029a100a76550400a5fc18ac002b2900985430400ac9c02615041002b2700b75410400ac94025d504100ca81f800a5ec01d94c41002979061fc032500a54330400abf5de800abf018e100c88ab400a5edef800a5e819b7002937077fc1842933063b818f60a99c1e3700dc853042f4032a1cc100ca856041a2806a90187c06ec848028fa1610a6e82aa20a3c8394f062c83294820143ee948641308a87521905e8828e5068dc30a6a41ce50779e5aea1681 (cond (Nat.blt j 37) 0x1072b419e6067b83e43067c4186713522212ea87520904187f0a7881b34130066f818fb23a7bb001ef51370a8a419e4067b01b2107c0acf46d01ab71f923a0aad42ab90f307cb42dc2c3a0b1a86fc2b7b0a7ac90799c1a700a9ccfb01f6907cec1afb0a7bc507ef41c2106fe41c252240c97528041c227f00a7825b1d4a81066d41a70fba4309041c7a071d1ee429fc06bd800a8942aa10a9f41dbb076d40290c5010668428fe062e818e30aba83a01ebe72a431a04197c063d25ae9ca814c007bb44bc2a21065f01af92320aaac2c320b1882a6d0acd46b02b730a78c50abfc29bd1ee06cac18360f80ac8619690ec1076d81db2065e418b60ed9628065b69d68107cc000eb07ba44ac29fd066e019e00abd41af506dc41969071fc8b82c360a9b42aa92c3d01fb1181c7106fb418ab142831102bb2071ae1cee86c10f50a9981a390a9fbe90c424106eac00a7c829f0101aea0a9f83c8012706bc43c01c6d22a0aa941ee50a7e419b4066f01fad06fa418a70b0c85942af1fea4319043981b6c065901c7a066b1eac8a01bf20a7c07cf2e3a92c106a842a7b843a10b06a10c42410a4d41a32b73da1b04007afc48429f3065b8036e9cc10e0066b419b506ba819488c2c2b0a988186c1e207bd82802c230b0cc6a01b66064f82a6e0a9a81da8076881eac1e70a0c028ec062a02ab80669818e3 0x418ec7a86f60a989d901b6406ec1ab16c02978dba8109049f89f01ed8e89fc19320ab9c800a07880226b363064958a41f2006ea018320acf080a8d02bb00b28419e80b0ec1fee067ac1cb07e70a0882a2c0a7982a02c390ad981e7477456a768063a81b41d9bd02c710abc028f076206bbc29bc009077fcd8829e50b0e870a8ccaac2bad0e50679c28210a8ac2c3807bfc1ba70ad941baf2a1064ac18310649431022aa072fc283f07ed59941cc1d41a7406bb828ef074ac29bb06bd80182a3207bf81bae201dfe2a00830aeb82c7f3610a7902981ba60a9a0192106ec02b3c568002a310aeb47077f4d8029e30b0e01feb07bf41c85f018e707ecc1d67069f018f706d941920001efc06e919d86077f0cfc1928082a66063fc1bae0ace9a80286a63d07606ad000798428790a2c41efb06e8d9d41921631141dfb33e0649c29e10b0d8a9c19e307ff42a270b0a0a981cbb077c58f02869633069c01d41dd8d02d98d4192c0a5c41b3f0a9f6d9360ec16360ab818dc00c1df933c07be41ba107ffc1b330a7e4206ea49ec18f4063f01925060ac18f35ab0a2d40081df807ff819ef062c82be733b067802c3307f9819e3072a1efc1ef806e8098c193706490182a5a95aa060d16a028b40a1c8193a062f81938001ef70acfc6d82b7d0a7b41b7f065dc8f02c640aaec2ab50a9ec7ec4e42a2b)) (cond (Nat.blt j 39) 0x42a3d065b40301e36074e8de42b82bb60b0943f69da01065cc19720a3ec1ffd0a2bc296d065d01df30b0063d418ef081d6f064c418fc0a98418e7065dc75e500a078d01d380a2b82bc18ee079b8296c0ac07ff02f419b73777fb07ff81868182a600affc28360a0a17bc18e006da018f65ec072e818ff0acd02b2a069cc1eee07bc81ea800a42050402904041065d429a6065d01ef6b72da1b06572dca81001e2f372070bded8b9256e10a81064e81970065bc19710030afc000c2a260030a8bc008380007ca41bb14c1e290b188db019f10a0ac2a35141e750a6ad7c028a70a2a430a8f418b70a4ac28b506890036a0c41078998901af206bdc1d6a0a3901934129064e019390110789c2c600c1e735ee0a29428028b936a067bc28290a8cc29ed00dba830460a1d0bc428720ad90ac41cc1964064a42b2a0abd9da1ac003c1e25368067b42c6007fcc19f0072d5fb029eb12407d07c941bad342bb50a8e47270064a81931064ad8b86082c7407a1a4063bc292f07eecb981c81d6f06d0abd5d9c1d2d0658d69c1fed0050a388e07890d9c60658cc0a8e01f240a6a019665e3081b6a0a1c9e8d99c02c2a37341e233660a7a44079a4bb81c02b270a69c196514196207b0a284d9656e90a810a3817849b4192e0a2e01b740649d8ac1f2206ea98e02bb2067a82c3d07fc019ed072c9fa42c3b (cond (Nat.blt j 40) 0x10a9e02bbc16a0acf02cb5069a819b90a4b02cbf0abd03a594a010afac1a25068c019e906bd05078e4896fda4a0419a40a9d3721cc64107ef42aeb06ba01abeda431090400630610aee54d42cb00699419b40a49c2cba0abbc18f91390b38019e6067e01a21068b02c3a0b0f01bf1066a419eb0c28332740a2f42979067f01a260a3bc19fd00a7403042ae8075f15981abb571066c02b81a2c36901f741c7b071a42ae70ac841ae406c9c60a80a6f4079c0acb05984d01e32181a2a07aebf690c641071e65fb69281071982ae40abf9d4a842c1843da1b0429b8019078b44bc1ae0a75210907f690c2410aafc1c73002a740b0c41f3a0b2941a3a066a428fc0b2bd78cdd419f6068842ae00e90678c2c2f0b1ece8c2866076c8182706de8282a3760739818ec0a1882a6c0a0c0a065ec400ba8360428bb0a5e428bf065d020a1ec1e7b32101406f90197c066f82826071c81c70071b019a40aaf0ab019ad0688004c1d610a394e82552e8ec12fe06c9bf68c4241079dd8ae8c68106f8019780668019ba0a0881c6e00f0ed078e41d3d0a0fc2102875077d42b3d0a3fc18b20c1d730a99400b00a0881e380a0f8dec38419bb0ec0b0a419733e75f207a9018f8082a640b08c283a075c8282c5f30639029220a2d018fa5f0072f81df6060c42b380acb82d81eac0a6d17c400ae8c1f390a0d42a3f 0x1068f82b2b079eee769d6813e20818fc06c9cdac29302e0002aab721a40b04ad6e769ca810a7ac19622bd2b5002a740aaf0a202cf50acb01ea80ad982b6c13c0b1dc28721c2ab4074a82b26101b23063e0313f062dee1f68ec10a1bc2a3706ef41af3065c857740670ae84ac800b3cc2b2a0ad902b6a0aae82c75066adcfc780790ac400a9c44e42062d019aa1af73e00286c781bbaecbfdab041aef001e82bf0062c15b019a7001dc2c7207dec4a85f8f901da50a29c1df3068a419a606eec19a51380aa8428a3065f02aad06b06ab829670a1a428fb078fee57692c107ae8197a3b6063bcb9800aacc206d9819a2079fc1bb90a294016616c1320aac82bfe0660b38c2afe069e01a340b3cc19e7068ac19f90a4e82ced0ac89f0ad881f7a202aaa102868074901d200abf01af9081aef0b757d0a398192a0120b70728c19290a68c1c3f431ba0b042b24002aa712f0aabc2b2b068b02c028ef07da42af900ba862041a2c06bd41926068841aebb87d43b072ebf52c157a002cbc069c419e00a4cc2ce60abec2cec068901a2d0abdc2c6807dc43e0807dbd098406bc860ac9c2b250ac0a3ac1877429068a4187506ba028fb579cbaed4b07b2bf52c106d9c007dd82a7c0af802af20ba7528041fe907f8c1fb5066a42a79001f740a9e82bbe06bb4c1c1ae3da873190450669c2a77001981f72))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1064881d35074cc1b2d0ab9c196b002d82af40b2bc2cb11690698c40b3bc6d46c46bc2bb00ae902b7c0a3f04bc4b44b82cf94230779028e60a6f818a706fe81ebe0678d9fc2a0025949810acfc1ab9069d428f50a3cd1c4196b6630a4e429f70a38402a0c4c1067cc2aea0a2b828400b30b50abc42cae07edc4f82cac7c69dd0b4a82d280ae841ebd0ad84182018b17507ec41bf706fac1fb9061902b790a18c036a1d410739018b7341b77062f01a41b3706cd0192c0a0d8b9f6908424106eb02bb506387fb290e41061b65f290a810a9842ab5060901bb5004e82aec6981b60b4ac2e94ca010b4902b3b0b2a01fb116016b0b0bc1a3f074ec2b2b0a284292b0a79c1fa5079ec1e7d069a42bb10fc0b85328041ff00ab8828280658802ea1801079f42bb70aec41f7707c954c6902c1002ab30ab9d54c2d200acdc1eb30b28819b7066ac5062c41fb70a0a510acc41aff0c1b2e0648c20a7d41d7b2be0a8ec2bad0619800b3fc2b36061a81eb20a0a02b300b28418b0081b2d064882a620add818bf071e82b6e06db4af42bac062f81865062f02972062ac00a4d76a10c641071e02b6c004e01a32066c4032dd8010aa901aaf00fcba30419a5066c4afc2aad0ab84f346ac2d200b3e82b3107ab45842c7e167182b3d079c41e730a48429bd07ded80ae9c1b22068fc1a67066c81fa507fdc1a28 (cond (Nat.blt j 43) 0x107c801841da4390a000603dc07bfc2b7f0a2942b330b5b02ba3068c87f42d72063c42b2b0b3a97e42ae90abc42cf00ab9469cc06a9019e906399fcc286727907fdc7886070d42cb70adf4507b941eeb1340ec96280419be06aaf6dd4864106de25b2dd6810a6801abb01c5f50a18c02a1d4410ade06f42cb20acb970b59c2b7e068b6e9f68ec1ba7db3b042ce900ba74504707bdc2b770a1f42ae14343bc06dc81faf06bc41967066dc2bfd0aa8cc8802a148c10afc21a9c86812c18780a9f4a3c1a2e382afb002aba447b82be007bd07c9507af8306bb8ff01ab596cba4a050c0ee01f6506dc01ab5001ebc0aae130cba86804e07bc42b710a1dc18e30abf42abb075d48c10b8ed8bcc196cba4da3b06e936cec10a2dc1fa7070942bf52c193f86a521a042a7a2f90afa041ae1f4cac10a9d403f68d41181a25142af2005f81b370758c1969ca4ed3b04196f0a6a80181ee90ada4a0aacc1973064b02aef074fe1f2cca810aaf3b2ff4ec1c87d32b042a6e00207cdc1eaf0a1cc2aab07b942b651e31818b70abc41b6006d882b6306a9c2837065c41926074e41d3706cc42aeb065bc00ba1418b60abc02af80b2d509c2a2a0a5b01e360a3981dfe078a82aaa065c01bf80a6b819ad066b832e9d6010a3fc1e7f06eb42b63064cb6e8c4241075a01b3f752a31b041efd064f02b3f06a8c1aa2 0x4d1320a0b02bf406fec2af006d901c2b0a1882b6c6690b29029383f50ad8041ac202ae2062c80131304bc2b2706d8c28610adad9a02ca300875370428a60a2a0187b0acf9cb81b66062a03b2a5a011b71ba0afec2bb30a9f429bf0097520054a50c681875d32b0419a40aaf02aea067a418ac0b0b2a720ca81002c700ac90d901ef80040a0e42b630a18c2ce30a3ecfd82c6f0ac8c19fb0cb9608041df0063bc28781bd36a96a750a04012412306f0b1b02b200abe07ac1920782b2e0ace81ac2d7b0afc81f2e0aec82bae06ab80361ccc10a2cc0365cdc1182ca63b133e068901ef20abe01c6a141a31066e0193bfdb974904036e4dc10a40a3c81c600ac981b76425f2e9281067cccad198fb819419790aad4cd02c23742ab17818c1a620620acbc00690b1982068802af4071987942caa07b0abf82afa33a07bb81941f2806aa0eb42be6063e82b340acf02cf707fc01ff67e10708028c1daa232065e02ba606e8c00642250b5e82d740aeac1a018f90accc2cf21fa5c2b3b24283b07ff436d4ca010b1e0707fd01c640abc83075e8b0b38c2a320a5d828ec2b032807af01eee0ae902c280b0881ab707fa01f76531b40b0400fa14606107c902ba42220b5dc2d710aea0195406ac41afe06ae84e4c9828ea073f82ba206dfc1be2ba431090690ec42c106dcc2a74873db1b040747e82bec)) (cond (Nat.blt j 45) 0x52a54a9cc68101e1610a1f42cfd0b094283d068d428b30acd428730adf47f42df21fa0b08c22392690b6f81ae60b0b42bb522a67a0afa558828bd6710addccbc301d1600a1c82b7c0a1f02cfc6790c2ce2077e0297c229078b81e2a064a42dbd1f71fc1f90a0f028bc0b6941f620b7c42b34068d02b76cb8ed4b0428b132d660560064c59bc01606c4f82d770a1c02b7a1c5102c20078981e280b5fc2b3a0a6d81b72069b031e106edc28e2070e420b0b0b0a1901be201a13f13d0ace429b51e006ed81dfb0a38428fd1b40a7bc1eb1422070c41bad441c321ea4260af8c013e644f0500ba845041e250acdc1b6f069a402ea11c10aff02d7b0a9882b320b4b42b700a1b02b76082aaa0a581ce81b72062d0e1ee070ec1bb3066d028be077e0b1ef0b0f019f901613b1391370acd41b6d0699c2d7a0a9842b750b09c2c2307d8c78c1bb2066ccd0a2f418fc070d0db818b310013a544e04d82d710a1a82b740a2802d21488f46e81f24202db50a853280500a0cc1b6b0afec1e21069941bb00a2ec9070c82bbf0c60aa9ff610c2410b09018b01e0280135484dc1b69070c028310afe420a79cfe8b242bbb1e2004c82c2206ee46fbf610c6411c18ad004d0f13230b0a0b82bf60b5cc2a3a6a206d981a601b4077f01bab0a2d82cfb00a9433042863066ac19f00b0cc20affc2bfb366063d0012e (cond (Nat.blt j 46) 0x40082b6e005d41c05cdab028af0a2942ce70b4bc2baf502be7261090881c6406a81d801f7d0b2ec1cab0b2d429790a5eddcc7981bab775063b4006f1724c2be623b0a291aac2cfc102dff06dd82594c60107dec7ac297d0a9e42ba707de42069907c02a3307bec18ef071a818a2062bc017017206d6a90b39110b3e8206dd01f7a0a5e01d300a5d828a20aeb028ac0b4b01a640a4c01ba41e773f071b02c6a063e418ea228772005bc1b1017406ff9aa030b6d02db20a5ed0942a7743c2791f01f207f9769d486410a7992c82d8006a16d38287f0aea428a90b4a42de40b0ec2c3907ddc287306cb470c2b61071a428716fa081bf20afd449428e51fd0639ddbc006916a0a1f82ba80a2a02d2806fa1a06399db87f08984901be7005a4506cd4c07dd41b2b47d26f0b1842c370b78820a7e43005b019c5a828a60b4981b7e068f828bc0b0d99b0b2622720b79c1aef07dd01b350aef88cda8c1fe606fbc1b3656b67a005ac19859c28a50b4941b7d068f428bb6a232606f95796cb84a0418be22567c3245694ac06f8c0165064167201f7106c9c2dbe0afd428790ae8da80036e11c10b0a828620ace8606fac30afdb2a3b52c122266c66f06f800061164141f6e06c9028760ae802c281fd0b79444f706fa428a00b4802860068e09b02de106bec9942dbb0afc829f20aba0cf8ba21cf506c1 0x1002101916980102076c40102c7e004201de300414a33a003241c03b400c1c029b400320e070f800c2fc18ccd00081882f97f000aff02bfa0802c1b4448806106b281801943706601a4dd4db42af50a8e429af0a9b402dd00c136f2342336ef56106ea81b3d0024019c1c620020b19001bb783067076fcef029ab0041bb624006641b3e006601b6f0056d3d8011a06dd800d906e80008ab0060a0b05930607c1e7d0c20afbc197c2623bd22737a37f07d07e8c2a2d06dfce80282d01f4de7050af079f029343240b0e829a2070dc2d79320078c02c780aea01dac0040ae483ba8730904293206ca42c380140ac18f706c1b441e790afac197823e3b922307907dfc297f1ef3ad0120ab6c706ec81a280c2bea3b423d0a852180406501cd606582a46b01a260ada01bb0079d8bf8297c0b5cc1da8078a95a02ba2076982c722ff3e10b2c018a187da32a042b3f079fc0082baa0022730050a58001829029390075069a1f6e8e810070a100ba877040182c2c0080b7f80202c2e00817f077dc01c2bb200707e9c0182c640050b194010a8800c2df000417a66c0034e4004176077b000c2b65))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2]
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
