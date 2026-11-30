import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,false)],[(1930,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40780372d94100d00a9860040340325d901002d40321d801002cc02e1d901002c402e1d801002bc02a1d801002b439c0261d901002ac3940261d88100c00dcb530400ba00a87570400b800a87550400b600a87530400bb009875404000000bf040372d0c10019c03ea11410019403aa11410018c036a114100184036a10c101f00da8410407402ea114101b00ba8410407803e9d14101c00ea745040680369d14101800ca7450405802e9d14101400ba7410404802a5d1c10028c03a1d0c1002840361d0c1001fc02e1d141001f402e1d0c1001ec02e1d041001e41a402a1d1410043000d100a754104007406400a87430403002e190c100a00b864104028039d904100800a764104018025d90410032400c6002340065000000f04021d910100188021d904100180021d504100284025950c1001fc02595041001f401d9504100800a87350401802a1ccc100b009873404000000cf0402a1c8c10060098726040100261c90100000007c1009872204006700b432304006500a432304010021d054100000023c100874130404402d0c54100f00a43150403401d0c44100d00a42150402c0210854101500732110404c014c84c101100532110403ce004321504034c004321304028010c814100800432030401401884101003005210204000000af0400001fc1000002f040000005f04000013c1 0x47c03ae1da01007b836e1da01007b032e1da01007a88903e61da01007a08883a61da01007988803661da01007907f83261da01007887f02e61da01009943aea56010098c36ea56010098432ea5601008fc2ea59601006e07c8261d9601006d87c0261d8e01008e42ea54e01007b0261d4e010049026194e01006b87a0261d8a01008c42ea54a0100790261d4a01003f026194a0100780261cca01003e02618ca01006886f0261d8601006e8261d4601006e0261cc601005f06d8261d8201006d0261d4201003b026194201006c0261cc201006b8261c82010039826188201006a8261c4201007bc32884201007b426084201007ac25c84201007a4318842010079c2d88420100794258842010078c218842010078431484201006fc2d484201006f425484201006ec21484201006e419484201002e403f72c41002dc03b72d41002d403b72cc1002cc0372e9c1002c40372e941002bc0372e8c1002b40372e5c1002ac0372e541006ac036ea401006a4032ea4810069c032ea4010028c0372e1c1002840372e141001fc0372e0c101900da9850405c032a6141001e40372dcc10049c03ea1d410049403aa1d410048c036a1d4100484036a1cc1003fc036a1c41003f4032a1c41003ec02ea1d41003e402ea1cc1003dc02ea1c41003f03d402a61c8100207f003e43c802a61c01001800372d9c1) (cond (Nat.blt j 3) 0x1feb321904037ffea321904037deda321904037beba3219040379dba3219040377db93219040375eb83219040373da83219040371ed7321904036feb7321904036ddb7321904036bda73219040369ba732190403672f7a873219040365a86321904036312ba763219040361db5321904033fa95321904033da85321904033ba7532190403390ff7653219040337336fe43219040335334fd43219040333332ed43219040331330dc4321904032f32efb4321904032d32ceb4321904032b32adb43219040329328cb43219040327326fa43219040325324ea43219040323322da43219040321320ba432190402ff2fe1bda9432190402fd2fc265a8432190402fb2fa2bb87432190402f92f827576432190402f72f62fa65432190401f5edcba090401f3edcb4090401f1dcba40904023ceda74090402f0a86540904027ba8752090402e8ea432090401e7edcb1090401e5dcba10904007ddc981090401e1dcb4109040227fa84109040225ea84109040223da84109040221ba84109040277267a8741090402a7fe431090402b50feba980402b30edba980402b10fcba980402af0ecba980402ad0dba9680402ab0cba96804017a0fe97680401780ed97680401760fc97680401740ec97680401720dc97680401700cb97680401f80fd87680401f60ed87680401f40ec87680401f20dc8768040 (cond (Nat.blt j 4) 0x1010abae1d5241010a36e1d5241010990efea1d5241010910e7aa1d5241010890df6a1d5241010810d6ea1d52410129bb719524101293f6d952410128bb6d9524101280df772d95241011fb72595241011f36e595241011ebb6195241011e372195241011dbae195241011d3ea195241011cbaa195241011c36a195241011baea195241011b08bfb5d95241011a88b76dd95241011a08afe9d95241011988a7a9d952410119089f69d9524100cffb72e8a4100cf772e58a4100cef72e54a41010e3fb50ca4100cdfb72e864100cd7b72d064100ccf72e9064100cc772e10641007a77261064100debfa9d064100de3f69d064100ddbb69d064100dd3729d064100dcbee9d064100dc3ae9d064100dbb6e9d064100effb61d064100ef7b21d064100eef721d064100ee7ae1d064100edf6e1d064100ed4e97ea1d064100ecce8faa1d064100ec4e876a1d064100ebcdfeea1d064100da0df6a1d5064100fbb7195064100fb2a195064100fa86b69d95064100dd7aa1cc64100dceea1cc64100dc6a1d4c641006969d94c64100db7ea1c864100dafaa1c864100da76a1c864100d9eea1c864100d96a1d48641005e69d94864100e97fa90864100e8fb690864100e876e90864100dffb610864100df4bc7aa1086410031770076421040379365335a8742190403773a616976542190403a1 0x100ebd89d4c281008e4e8d95d08281008dd4dd0828100dfd95cc828100df595d04281014c151d0428100e8d89d0428100ddd95cc428100dfd89cc4281016acdcd95c8428100d9d2afb72e6241012a7f72e92410129fb72e924101297b72e124100cf7b726124100cf7b6e6124100ced1ff72e61241011f7b72dd241013a3fb69d2410139bb729d24101393fae9d2410138bf6e9d24101383b6e9d241012f91c772e9d241011bf72e5d241014b7fb61d241014affb21d241014a7b721d2410149ffae1d24101497b6e1d2410148d18f72e1d241014853c7faa1d241013fd3bff6a1d241013f53b7b6a1d241013ed3af72a1d241013e53a7eea1d241013dd39faea1d241013d53976ea1d241013cd38f2ea1d241010c7b72d9241011e7fb699241011dfb6e99241011d50af72e992410128fb721924101287b6e1924101097b72d5241011bbfb695241011b3fae95241011abf6e95241011a3b6e9524101198fef72e9524100fe772e55241011c3b7215241011bbb6e15241011b0fcf72e15241011a8a9ffa615241011a0aa7b261524101198a9f726152410119bb71d524101193b6dd524101188f9f72dd524101183f69d5241010fbb69d5241010f3ee9d5241010ebae9d5241010e36e9d5241010db725d5241010d3ae5d5241010cb6e5d5241010c3b61d5241010bbb21d5241010b3721d5241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101395dad4ca81012e5d9690ac1012ddd968cac1012fdda94ca8101a919661ca8101a898e61ca8100d95965d0a8100d8d8e5d0a8100d854e5d0a8100cfd2a594dd0ac101a861d36c6c101afdaf90cb6c6c1016f72eb686c1011ce613686c1019e61d3686c10199ea1f506c101295d8b506c101a950f6d0681019c61d32c6c1019be1d2e86c10189e192e86c101ab9952e86c101aa60cae86c101a9dccae86c101a958cae86c101a8da890cae86c1017ba9d2dc6c1017b29d2d06c1018f61d2d06c1019edccad06c1019e54cad06c1019dccae10681018961d6906c10188e1ce906c1014c25ca906c1017fe1ca906c1010f5d8a906c1019ae4ca906c1019a60ca906c10199dcca906c1019954ca906c10198e0ca886c101991952606c1018fd4ca506c1017d18a61c681017c94a61c681018e4ca5d4681018dcca610681018d4ca5d0681018cd8ca106c1018c54ca106c100fd5949d06c1018b4fd58c9d06c1018ad4c9d06c100fbd949cc6c100fdd89d4c681018910cae82c1018890cac42c1016c61d6902c100f95d96902c1016b61c6902c1016ae1d6842c100efdd96842c1016dd69e1d2842c1016961ca842c1014ee10a842c1017c10ca842c100fc5da8c828100fbdda904281017a4fb5da8842810179e56884281017959608428100eb58c9d02c100ead8c9c42c100e9d95d4c281 (cond (Nat.blt j 7) 0x101caf2df692c101fa721f692c101f9ee1f692c101c972db692c101df721b692c101deee1b692c101bff2d7692c101de2dd7692c101dda1d7692c101ff3197692c101fead97692c101fe2197692c101fd96e5d97692c101ec61f6e928101fc9976e928101eb5df6a1f2d2c101d9a1d72d2c101fb25972d2c101faa1972d2c101fa16add972d2c101f9a597292c101f92197292c101f89695d97292c1015de632e928101dee1f2e928101ef1972e928101cc15ce616e92c101cc25d6e92c101cba1d6e92c101ed2596e92c101eca196e92c101ec15cdd96e92c101eba596e12c1015bdd9790ec101a9f2eb50ec101a972e350ec1014f726350ec1014f6e6350ec1019ff2df50ec101cb6a1f50ec1019ef2db50ec1019e72d750ec1014f5d9750ec1019d72f690e81011dee7610e81011d71b610e81011ce5b610e81011c657610e81011bd97610e81011b657210e81014b5d96e8ec101bd6a1ed0ec1014a5d96d0ec1014a5dae94e81013ee62e90e81011865ee10e81010fe5ae10e81010f656e10e81010ed96e10e81010ee1add0e81010e656dd0e81010dd96dd0e8101afe1d690ec1013cdd9690ec101b899661ce81010b596610e8100e8ee75d0a8100e87175d0a8100dfe571d0a810139dd96e8ac100dee56dd0a8100de596dd0a8100ddd8edd0a8100dce56d90a810139ddae8ca81 0x101bbf276ea2810018b0dbe876a040060c72e75dac100182fcbda86a040060b72f69da810018a8060af2f61da810018a6c9d876a04006292e761da8101aee63b2d68101af6632e9681001821dcbfe4b040061b369ff92c100186aba7fe4b040062ef61ff92c1001866ea7fd4b0400619329ff52c1001862ba7fd4b040062cc18a3a87fd4b040060fba9fed2c100183cda7fb4b040062b4187da87fb4b040062afa1fe92c10018a9d87fa4b0400629ee1fe92c10018a5061d6a1fe92c1019de63fb52810018e465fed4a0400638997fad281019df263b52c1001828ca7ed4b0400609ae9fb52c1001877c87ed4b040061d6e1fb52c10018730618ea1fb52c100182a667985ed4b040060aa5d7b52c101997663ad2c101997263ad2c101fdb69fad2c101fd329fad2c1001865d87eb4b0400618c1833a87eb4b0407fca75eb4b04077fdcbea4b040635d98ea4b040635c98ea4b040060e761fa92c1001837c87ea4b040060d6e1fa92c1001876865ea4b04062798eda4a040061c997b6928100187065eba4a04076bcbadc4b040061b2597712c101d9f2eb6d2c1017ff2636d2c101ec329f6d2c1001821c87db4b0407ff7efa87db4b0407b6c85db4b0407b6c75db4b0407b4875db4b040060eb1976d2c1001838965db4b040060da1976d2c101cc72e3692c1017a7263692c1017a6e63692c1)) (cond (Nat.blt j 9) 0x15fa0003b5d14100eda45043fb5da0122c018b55dd385fa5c0feda6804fc82594ca0111ba45a72dfb52c10fea86804bed6b4183b7ef3eb02e5750ec1a65d43b040254c9010ba65280418363e6011d42ec2ac28418fb0628d88d5b52dc58403b61d413e67be59b816a8fa09d83882614ca017f17e962a1750ec1066f1a816b9ca85a07b61c86417b20b9532804c84b96a575cec1060c8194c82017bd327410a054a610681ed841090400feca88043fb2da010fecb98055a02e91982b0036a1dc15f353d4a75a33b77af00feda40463b80b6532804ae5e94912e729da810fb9658046069144b5ab400a64a20feda98057b4ec448f2bfb5e816aa574a96d43b042ac2e58ca01017a4eb5ecc3f2a1a010fca76806a1b50ec10fc6a40018b5dcbfeab040062cf72fb6ac10019b3edfba9a040066c7b3eea6810019afdceba9a040765ec9fd8b040761ed9fa8b040761ec9fa8b040761eb9fa8b04073dc9fed8a04073db9fec8a040735e9fdc8a040737c9feb8a040735c9fdb8a040733c9fea8a040733b9fea8a04072be9fda8a04072fcb9ed8b04072ddb9eb8b040061bf72faa2c101c9f727aa2c101c9f6e7aa2c101c972e7aa2c101c8727b7228101bff27b6e28101bf727b6a28101be767b2a28101beee7b2a28101bd767aea28101bd727aea28101bd41839cb9da8b040060df2f6ea281 (cond (Nat.blt j 10) 0x440ee062bfb61cc641b87d43b041f01ec06be6b607a07b02db61ce81b6d875a05dacf659732a0406e33a10a90975328040064c6db6a4e81b6da83a04cac182fb97d43b043fb716010620cb96580432e58a0100cb96404f5ba43e43c659832a04025cc981063a832d94a01062dedb6a1681b65d43b06db6a56814322254a906c10cb9528042a10062d818b4b6d852a04031949010edb61ca813000679e14a906c1303fb726015ac0fedc6804186b0618dd4a906c146cc6da75a04296e1750ec13032e14a0106531080594b61790ec11737bd017916f018225c0066f0029d04c15b8629751a058a5d0681629531a04fdf6e5d0241853a41b0418350791c0617c05899066066a018620687366ae1b50ec1009632205a6c32e4ca01061fca76324191ddd8f568e1a9d4e81532740b041a41801869060e432e196014ac434272ff6a28168187f163862a41b0717618a81729d86e43b0403f1540262488d9dd032e1d6011e3cbfed8a0400fedb78057c83fb6e6017a90fcb768054b13983f2e4a010fcb938043f2e56010fcb96804cb1af16e84b160feda8806e76a1a8141bf9ab96d43b040254c981009632604186f0619cb09632080472d9e8f801822108e2e7690e810fed86805d886c80663727eda410904bf0c9504281340064e97f9591c90fe02e9d4e017fb3fb865a43b04a01b84fdee769da81 0x106f22c5ee00edb85059ad8e57ec02e19401068ac02e18881063bc3f6dda0100cba84059cc02e5d4c1181b2806680197c16643e95ba83a05bdb7ed4b0418340609a56e90e813b395b832a053b9c900114a5d46814363ca00965220549407ae66a0fdb62804180025d498106593b6dc864100b7420043f6d0a0100edb4505fe8806598d1c3edb741905cb50bc88d5017b93f93f11241aa1513c96d43b0725b692c11230fd0ecc9da76a04037639bd12c800096526065add4a812ddbc0413b98e97998add068162b751a076dfa92c17fb103803e05c9da43a046983f24ca010051241bfa9042410d29c06726ac96b875a07276a1a810c96528040062c8187a315d86b3b6e5d241edb9729056c1c8825d042010649c18377391c3f6d960100db9650596e1ca810cb9648041935069d049fb6e552410710018a91a36fb665062e538c1871db9ea7b05aa95b0036e61415af66d2c3f2d960112a0b81bc1be3e2edb952904390192b016c83fb72a015ad0705fb0f50fedb68043fb6e2010af0ad1419736f55a96a54b9cbfedaa0418be0cba8680432e9da0112d22a7b0001a9907a71a0cbacacc32d94e013b80170786818630cb96380440cb63280560ad0bf7ab505097320805dd8b3b206d243c818a84b2012bcfd76e5d0641001aaf060f42a42ede9d07b7441c925188cd0b200431010425cc4201245)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x166c7600f200b765304036e590100db7640402e594c13083465402e615c113c0feb858042996a9f99f81eb0036e1d01dbfea8a040061f520668c3d85f002e194c1140061c418214a7066b44c47cc02d94d0100b863304032e1901345dc027d062ac18a906b84b976fa9da81dbfe86a05feccec19a3001972060984d49e18e819300b70fdb958043f6e5a014803b6d94172b27730506b9db06bf003b591c1061d8a06a664064e9090914306290d3300cb6428049f401e600b9651059a4347307b577065ec48c6889dc0061b03949e9bc1e98197057a0199c78c3254ca0147600c9654041ec2a85f0006db819e24a81ac06b141a14e0187c401a8006595c8402dd9441408248901aef06b9002e19441736dba92c1072066881972065a818785f056e470067801da16e9ca81eda721904026562767d0a86803f6e1010fdb848043f6e16010fdb868047ec18fb06aec18f306ad5aec5d41863182d032e9d6010cba538042066e4c4a37fb01f8019683e4061cbb6e906410fc52d0659439118c0063b9ad8fa89143f6dd6015002e9d4013e242e47873c52a7f20f90e1875da3b04196101a901881b802e1d44153f53d0619c193f06594196186ba43a061ae9d6817370f4019f01b3806cd819ae0985318040194c90165ba32a0616e9ce81965ba3b04ff5f9c3f2596011c0369cd410636c183d435010 (cond (Nat.blt j 13) 0x4182c52606c1eb70187c001ba876f26b066a5c94c9c03f6e9416e872e07d066f802e9d8011780feb768041b81a2e06d7be0601c9b81a118079019360819461eb06688183a0e8612906a8076b26706695c84c8c280aec03ae1d8185ba43a0419b30608c977b1e0063fc6a01a29875e43b040066841d8180a0019a06fc2fe066d94894a94a003add14136f4230649418ff064be596d0ec1c65d43b0596e90e811a8606cdff36ebf92c10698d6ec18f7629731a06e5f90ec101bb8981a0f65328050c5a1b536900eda4304192600a85350418f5193e5de45e819b976f4734a3441937853a40b060ca902c166796b832a0432588201010a819f6c6d875a07add48641ea75219046ab1b6dd681dbfea7a07f690424100fea45048c818e5067cf61f90ec100196771af41a7d06cb5fc5cdcbee5ae9d6810b0063885c83fae5a010feb8680769f90ec100edb87042e9cca0165ba73a046888a03194ca01228c6da85a071b6a56811e81711a7177172c6d852a06e5790ec10688c68c06b00f60f50e61e7002993bd6f52d7f6dd064106ea4bc9db76a05eec19794e17f10a826d0019b8064d8b0db65280436d94e01c9db65a0401d948415b6060c818c183006e8dfc9ef1ed82f92f028c4f49b09a1ee1fb2e7a9da810db8758043fae5601edb8419052a0006694197b064b5aa403b6e9c14c1a261672aa 0x10717380b74320669b17690e81063ec8661225222141f419730b006a8598e5ae9ce816c0258c9011b006b849a2e1b90ec116a018ae9068196ba42a041abd004c829d96e90a816eb0db6508040067b5da43883d01ae722836b7a32290e171a0aa0ac1d8ec4bc27eb062841a6b6750019a606fe41a224ea06598dd901c1c234ee1e10a810c672674069a8025d4c81009753405fd1fb8c068b91346889d931e15019360019ff0718419e517ae5cc6415b65b4285274446fd2064d00066841961067f46141c380678c18a1061ec1a2b371061a4b0c96538053b81bfd1bb0a2eb97419056cd6c47eb95419049c0d1bb381930001bf0065f419f997ba53a0401d504c1667669068fc025d4c017ea7e4062f9ef832e54e010688cda72ffaa2810c96438043258ca0106fce5ae94e811e70777b5b95ea4b04025d4901069fc41712650c63208046bf1b61ce810648c05f45fa1fcc6d872a041a7d001bb3064b81a3476a4b80f61f962263a86ba53a041a3f001a2a066c9cb8cc0036e99c17670679c2e94ca0107b200369d9410c206c2e50f0066fde9c00689819ae72a32c062b81a3610029d95417ed06cb08094a54cc193d064ed0bcfac19f1001addc89b819ac72832a142849909d01b9f91198c5c491d067c1ec0006ea81c2f06ff07c019a70ed0043103052a12b86bc19c1a41864060f819ee)) (cond (Nat.blt j 15) 0x1072e41b2a06c88021cc981073d4029cc8416e0fdb721904a066bd15e100a410305113e0c5320804791f6ce8ddbc19270168819be7402e1ccc120260c8201101b36776009732405bc97d43b041be701ac61cae86c11ae221ee90e8172d0003b6e8c100feba505ae19c802a0c8c1feba21907b6e84241065e57de0ca842c1db7ea3b05cf44b4f0019f800653260432e10e010718c1aa40b900edba5057a579d8950bd38c18e3071ea1ed8ca81066f81caf495b8f26c6a8001abf2297b52780608cbf499c1a3d7b93bb2281327b3164071072f41b3506ccc1b3106cb46a8bec0314c9015ea0652ee066f15b325750ec16903e5c5d872a071761ce810669401d8c84107d141a7ceb872190402e1cd4173c065d032594201263001a6a562185d84067925ee90e8196ba43a048d48f404b54b35bb5a923c001934061019e59ce5ee0ca8106bd00248066a40064e03ac29519818e0066e9ac96c9624406bd82066a083e01383b20018bf6b106adde8460e42a02210b63208041ab427e3ae2f327d2b500193500b63240402d90901db6e43b076dbf92c10668400e3062e3176d8a812c0069c01a2277e3a07627b80f700eb985043fae12010fb0bd3360f20bc06fe04e03f25420100ba95005ba3b6e88641865ba2b056ba596e8ac106acc5b1c843944d36dfe92c11a606699680067f06a95dbf176a0e81 (cond (Nat.blt j 16) 0x65ae1ce81091d0ba5db81bba0af0bf001aa312d12e964ba1b05db81ae42e7326410a042bc1d4006da06d41841f81fc18266c1b2a072f01834681b7806dc01d64007521704e101ea1d6e86c16f06e86aa06d89da9da1db1f80bbc1b7006ed02a7176dce8127727b72f103b9412801ee01b7c060c01cb80a40685f2060e01822061a01901f8195df1e884f076a82ed106b1326e26aeda730905d9e1ae9ce8106db0006da43e88c01a393ef0debdcca842c11230e9001b81ac398295c9c197106a7b9001b6e074e81b7607e060c81cfd72077a1f51fe00732010499e1ee90a81066f94f996610a810f4068cc19c184388006ce81b6a074d9306bf018261a77f8070341b70063d8032e19810cb65080418e865ba72a04029c84c106f875ba2b042e01b3100db8600432e18e01c9db86a04ce41f18e19d81bc2d8194dd5cc0a941b05881934639842a043194c20176e7a6001b2f06bc4806f4d6f4182306500fedb6041ce90739c19f80777321f50ec1ca7d43b041cc1a81a5799906133f00c872205a00ca726041b6a06363a08190976a06d801d0cdc98c05c19f300fedb405ada1cee86c172f06dd7175cca8106bd7eb43a0403fad141067f84ef6df90ec13b116b1f201f8002e9c5016c029c40c176073806cf9426f1e05aa6be87ba31a05dfc028c40c1001a3300d74320419fa32c0002e1c8c1 0x48220001bbf06aa44981c3506dcd7dd6fcdd07fc03194d016b20709061a50ee2c1be2004ac7801aeb001bbc4e236a4e42f606a9848c5fc1d75070c81da206fd869801cc808107084f365629831a04706ef87a801d4c8410c65208047e04981ae61bbedba409049de0c6902c1774527310a040063c81b68072f419f8068c0025d480136609ad41a2306b84de56cdaac07bc109c98b8325d4a013343bb06cacb9cddb25fa92c101db4ddc6d25ee14e8100187b063ac18a92e562d96ba85a065ae14e8106aec9acdcdab5ed4006ea828c3a82b838038418a607d00fecb104187f063b4f9c1889fc0372e04100ecb8304187537e00fdb850403fae141241d3e069bc3b0732e1034ad0ea16806fcd9ede9ffae10641075cc01ba4b9069f4006e881b7a0e90e00ed0097631045902c52a41be5fd8721904006dfc3982f5b8d9658ca810e9001b7d1ea0bd061c4a0b7141bb30c39da8c9a01d7bdc652190419f806d06de1fc887ba0128cad14ce19690ac1067e8006eac18370790b307a0b907d627061b401d940417ec7ae7b07b606dd0432161280ac4a8a196842c13a206dd41d7706f96eb14c6810e9019edb260065dddec1d64001ba4075c073b7fe87219051ed1c436791be23e652ba1b041d70001b692fa12a1801d94c41069a0021d4d4114006db86ec2b81c97f1ac8021d49412ae2f61e93bd))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x4dd01c67c97da4b05a3e51e706de90a8006fac18ed0739cbd41c7f3a73b9072bcee018f5151a53e45841d81c7506ef47204d8928193d190f41ce9072c41c2d0708c4071a4ea4ca8259482013382635267e237b5b6527410a04ccc006fa01bf8070c003fb71013b53b4063a41ce32f1071ec18f1064e402e614c146443806ee003aea1013624f313b130ebfedaa043f1a98e801ca806febfed8a041ca90ea0726a35c03fb2d8106ea802594901066adbeccb4536862d78ea88d580075201041c3a7fa7e80c6edcf9cea5d2e86c1060bc4b407f806db0ff087e2241b60001d6e32b6f7070841ded06fe41c670ea127128063852dc4c418e5063b419351fa181d2f6cac41b8ed1ecdfd46d0298decd7f17f70ba8538041bec065b1eb06e06e86dc1c36327510a058a614681851a40b040074981a721f56f206ff01de80718818e006e80193066866c37633f2053a13c1c327e0101be87f2076ec1b66067b82f06ccfd94c9c42c17bb0087103041b38001a2d0699419651b20cfc86c0fcc006fe01de4068b830699019641b1639752a046bcfc06b8fc4006f887d9fb0d8c01fb06afc1bed42542b225008753704e908971b6e56811f395b873a04cfd0a4be0ea8de8ea08941c28001be112106dd41d7a06aadf1284e94e70fec9680468cbe8db851302a063c66036a10206bb8fa44b0cd4d881be41f0 (cond (Nat.blt j 19) 0x41baa069a29cad02c1060865729ca81071ca569cca81edca73905cd03f72a601300070c81aa4061a81c705f406da93070a01ce0064c8eb01cee4ba064e81dba063e9600dc95204a0fed95804193e730a86b43b041be1071ac36a19601064b3fad04241865b43b05fdb67ae1a8196cb73a043658ca01001cf8068a8eac1a7a061801c665ea06d80ea819fea86e43b041b3556f56bdcfba8a061b2d0e810dc8658040063852cccc4700cb952040069cc1839070fc1cf10688c1d6906d841caf4b9064bd4c418f33a4062fcbf06884907e00073901922073f0ca91062e818e04f6063f12c81be8073c01abc069c819bc064901928068888060e01c62070c12c01c78060e81aaa1cef8cfdca91a87ddcb86060d81ca695b872a065721ca814300fdc958050877279dac133a6b856206ca80070d4ef419f1531001b6006ae018b406f881ab697b842a041c7106a8c1a6b066d41c29060cdc8432e50e0100b9841040259090196c872a065ae10a81076f43f725a013b0edc954905da9cb8ad41c7c46c6fe3b946e529731a041b79069c51b01c2d001bf006ff018f2073b0be81ca4063e81be2313f819622c1cb4072d8a3ac3be3bd46e46216636d06ee0f0f7381ec4ecd07f071e84a1ac9ac01901c2c181a680b606a8019a00b50075322054ac7ac6f1300dba43058e99f9a88edc325d4e013ab 0x1071fc1d37066a508c1d6553100eba83041afe070e818e0062f81d2e074a93e003150901641ead07a901be306efc1bbd06dadbff717ad2c16624434e70dca86804d10f07d0757c1d80072902941c7a074c819a43fe075814b198018bc073881cee064f0193200b4103041c210c1d169c8241ec796ca43a04a000372540195da72a049a72cb1b0460dca7680405745a03329facec163f5ef0dca7580772bad2c186ca43a0657290e8107407b20006bb018ae072d25769ce8106657963396ca73a065729ce8186ca73a041a81d8cd9ea76a041a6b5e506edcfea8a040071bc1b7b4bf06b9418a7072b41c01c65073f4196f3e9074ad3dc1977077dc193776f061072cc1cabdcea86a041e7e06bf01e660739094018fc101838a82b41b04192576a0a81064746001cf9069efb6d0424196cb43a06576d0e810606767aa1a81009281a76060c0006eb41c65066070ec1cf306594efc1d214ed065b46e01dfa065e41ded064b41dad00eda80058981ba406df09072b85841a32068e89ec036a198106484369942013e4a65b43b04196f761dceba6a041c7c0dc650805972d0e8165cb73a041a6d0609c0070f01b6806ab81872073892b17f81b74074b01a3e076901b7c06581d070c81cea064f01de406490032e6141073ec18f3063a41ae5072a5eccfe1b0dc965805807180ef4995cb73a06572d0e81)) (cond (Nat.blt j 21) 0x4182c4f500db9520418af0b85320e20e80ab0e9001d2e0f1073981e78070c01c2e6e06b60ec0b90f40e00e16b8060b02dc2a03a367b21a8125af48119001bac0aa5e6072d01bfa0ef073901e76241eed070c81c2e070b01e6a078f9e99e825f2e92817776bd470061a43721d60106df82cde075ca5b2e928106ed54ec36590a0195cba3a043b42e530baeb7fa4b0767adda81001ce6073c81ca2073b02896f81bf21ab0e7072f01d74067991801da256e079b819ae0ac07699ff9ff032e90e01965a43b0519c1e250ab7119832ea1601524074b5398197b4d13c026148813418fa074821698ca81281af1a72b41b0420a80ab062a819ac0ac0ae62406fb843305e80620b10038138838c2bd88c2c01bed5e7ba6e43b06e9f90ec127c066ac03ae9d410cba65805969cca81101bb00b786cb73a0400a10b40bc0b5282cc19a6620dcfeb8a041be5276001af8061f16f81ae60a707f0a6001d3b0dc95280418ea07d061e81ae40148c8074e418e906bd41879061dc506b8c1ca30b00619c2bc1c31073c402dc40c1064d00072c41bf9079b82c81ca7074fc19b142b075b54e41be900eba45059b16e373aea2810a0071fc37210e0100c85410480d3f4254c8201074c818ee063881c2a06180006f8c19635c1ba70739c1937063b41c29873cb1b04a063981d30001ca906dadf841956841bb50aa (cond (Nat.blt j 22) 0x1074cc91d4a54bc00fdc768045a41ab596c875a0431d4ca01875b43b0400a10e8b85e43b04e801c64001f6b073ec1c791c897ca43a05ed8cf45893881f81ba0eb87319056b81d6f001d3207bc44cc1d287c1d6c741de0068c92b01dee5ba068e93324065b01d62079c41e6f06bc81aee06ba1f901c3a62a071d819f024806a800372a1810a300c8534041ab64b313b7290641eba410905656c07856713c0ad00192d064a419253ff076ac1a7196c832a041d84e80071cc1ee806bac4b01d217bd067a432ea0e014ac5c1d64541d6827d00b8541041a69076e41cf906aede8e1f2e968106ce018f400ba413061b2d4e8187cb53a04192100dc8620437218a01341d3f0087321054f549cb06ac81da00699a5b61ca8162920007ac44841cf6341d3a2c1db04f7072b81b7606dc81b6c063a018b65f806cc01b2e77e074992881c2606df037254e0153d0954108054de572e9281009653405de04a8037258810fed9680588bfae9064100fecb5041883fb21a010739c1b3f001bf8064b81b6c062f818ac06c981b2477447947806ce01bf60680dc8638040070f03d499c1ea9068a0307498fcd1e49981f26064b2a19486411b606da41b21475001cf207498dcc3cc1ce80768019f246c079e819ba06ff82b97a8506c801af8066c018b4062a018361f2064a81928074c01d785620c8e8fb50801d2e 0x41ea8073c81d7e1d5d25a9042810fa081ca9077a418ad1c1ce5135021729ce81139387d9eb85a045852b41b045f4006ad99801d3a06ff81cec0a207a87ca43a041de3622074cc5ef657ad2c173e0d95328058844bc3c80076901ccfe018303e05fe5ee0b1076f81e2e1a5075e81e3206a913f81e6062c06ab01f2c069b01e3416a079914983881b7a061075d0d0ad074d9ca81cbc241ee5076f17e040608a1f2d0e8185cb43a042b01dbe141bea5fd56e075001bb1441ee1b2dd68156c0fdc868042a437214a016e2c85e43b041cab001ebb06cb9fd81d41b220a606eb3ae9486414fe075063c41973701dfb072a61b294a816beedca5390459c0073801f35075e05e41d6e078981a784f2078d18801aa00a50788819d7897c8fb01824076c93e81b6e541d6806ce8bac1c01ab80cb5328041eff068fd300edba1059f81f4037258017a577196dba5a065b2dd6817ef00edb43041ca6073901ba2752b41b0694ad06c1076a21d710ec10075320041daa873b41b04327e86a532a041c7a100077ac1dbb066a41a21531b40b040a53b41b0769790ec1066965b694a8107790006d06aa41a33790d81d7d534018f01d2a0a2072a01d3a06ac81aa00698140b600ca851043214ca01079bc60b30ca5328041c79183c8eac1c6fba5e43b065f2e96814f6061d41d770819c1a2d52e4300003ae90c1635))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x157012b06bf08941da00053202041aeb1091b10c1d3f074a5ccad02c1063b01e280018630c59c017d15eb06fc1d220197290e811ab17007480007884187d3fe0749deddeb773ae1a810dc6528046a018710669c1bf3001d2c077903c41e6e1e5076e81e7206b914f8cdc6a82cd8b98f81fab301bf206a881d34065e8187800cb96204036e58810e9081aa46ba1f107ca92941d2232a4f0077f96a58f58f85001d29181db706fbc19770668c1d31069fccd01da71ef67115e9dea7657a92c197cb43a05b1a812c1ef63b2ed841ba0b041dfa639001cfd527325638077e40076f01a7a061a98c01db21a207f921ee906813eb067956b568969d3a5747ed9ea85a047a41abe1e866a001db90a842d6230e60798c6e81daf0799c1ab9533079d59841ae107d841aa1076fc1865581b7906b9c1efa075ad9c58b41ab7101cf506fa418b9202cc1df50da8528065b6a168157d06684f0be12417f39301306b919b81d7c1b7076b01d6806ad038c1df006ec01c2c0a542a061881cfa075c81dbc62007df58c01e60060b818321320dc9608042ec2f080c2bc29c288276d184887958c41c37075841df1630001ae2075981c2a073b06a018b462f077c00060ac1b7307bd189c1ae166b075955e47120101ceb1a7a85b43b045ec32a14a013492002f723ad2c12c18ab001a7a06db81eef62206af19981d60 (cond (Nat.blt j 25) 0x4313810f5e95eac6da43a04186746f320068d41aa507ff019b123e075ecfd81a6d2ff001dfa08d57806c908d19e0dc0c9d79d7a07ec1df007e887801d3e074f01d3a07dd818b2062b01866060c15811d81e2a46e2ff2713e7068d01d2406a9018ae07fec19b04eb5a123d075e8fd41a6c2fe00c57706c8c8cd9dcdbcc9979885e75b51fa077bc1fa1081d3d074ec1d3907da418b1060bd4fdca51d419352a4567001df82d5d81b2223267636e3251f9077b81af66ec07ad1a8179475e65b41be064c0207c858e44d41e62078c81ab02e5728071b81ca6068c01a2e078d81e7a1ea371074c1ed1ee14d9ae93ec0295d41b2123167536d3241f8077b41af56eb07acd9fccbc1aff5e45b300da8620558d8c4400ba43004036d0cc1074b018b27f47b4576064c01c6a562372068a81aac079d81ca236d001df3197815c41afd22d6713693201f4077a41af16e707abd9ec1afb5601e6073fc3fb722015e05ae1b810afc1dac72212f071a0dc01a28069c01aa0079d0da7176a0a81c5db43a0469069c0077bc1dfb096f15b41af922966d3652fc1f0077941aed6e307aad9dc1af753c7252b4064941e275bd327425062c46d56c49b16e14f50981e6942412c064a56b41dab07ef09a81c210758c9b819e126f001d361ef36107e8c1de407dd81ab606c883ec1e285b02c1cfa201d3206ab18bc1daa 0x106cc5c9c1eef6bb06cec1bab62100cba830454a66a64a70a1001917f820719c283426b06feca99fad95af06cedabce9ccf84ad4941c63761101f9aac007f8418d7f41bfa5ae06ce89a9ab8e98cf4d0989c1ca65247600170625ad06ce49a5ab4e94cf08c01e2506cb5c8c1eeb6b706cdd7f01ba75fd0699ce850981eb90c24a36a3060f52902f81d6936007e074f5cfc1b215232c00615ac06ce09a1ab0e90ced7ec1a68078f81bee73e06dd94894801a2e001e2d07ee5506994dfc1eb7501816ac1b372676ab3a333a22e0788c1b2b72107ba5ad4d949b17ec7cc1b7706c8418eb070fc182bcbafe4b05800a8413041d390984108047846069901a2a078ea1ee94e8142100b8753041e645e606e9019f2629841a04b07a840318c90100d6168c1b2f23f6a337b332226077ec1b236f907b85ab41b2d06c957c81b7d5f347967947a197c58854991d57d57d01e3d0ee5bc0698c1baf079fc1de747c6e75f9001e242cc078d975a206cb88f9a88de8cc48941dfa06c89be01ee06ac06c917c41b7c5f21ea062d8580db018ba062e01e3407980036e18815aa75ba43a058f4707dc01cb8072f1cee90a813250c1a3b475675c6db85a050c0007ec07495f41b2923967d37532c5ed220077d41fa700a74150419b4538075f91971b6dce813324713f8267001dfc1fd1e2062c168c1df2062b81e2c)) (cond (Nat.blt j 27) 0x100282907a90188025d944106ac41eb7076f402e95041076901ab20065321045f01ea72b76b007ed81fb4070dc1c3562d07bd56069dc1a67069bc25d4420148b06fe945f9fedba49041bbf077a51d4af43b6e1a0107cd81c2c070a01e6a079881be662b851a043b6d8a010c1bb406cf2db694e817a95f901df03b69da01cbeda8a041bee6efecfda8a040501a64403eea1a010fba768059bc1bf20ed862804cfedb54907fb6d064186db53a041a3200d070941fa400dba450418700dba768041e2f06f9c700a0708b6e904241fba410906906d02c10edba8807b7eea281fedb409041e28061a000c1f7f000003f04023a078bc1b16dc9cd8981b636b73af36606cdc1b3972d07bd5b841b61061079ac26a342633c5a6438070cdda407c1801ad6d81b622726b63ae625239078b81c222ad241c6e060e018227f20a0ec1d72369069c01d663aa07b88407ed018ea0fba438041e6700feba7041a706b0481e80078d5d068622181c6b0a0e01a6d3a707afc1bff42c5b306cfc9bdacceacaa9fbcd981d63060d41d6f362236078ac1b3372907bc5af41b3506eb588c7ec50dd941b7d06c9cacd1069bc1a69068d50d01e6567527a350b53068941bb7079e41e715f36700a1941a3306f941a2bc6da73a050c90bc1eae27a27b27c001998801833075b41c690a0d9b5b106cf49b5ac4ea4d808d01e29 (cond (Nat.blt j 28) 0x15660edb65805ad01ff7cbed86a0549ddc83b194a01ecfda6a04000cba43041dff077f72ebb52c1ecafd4b05db0007bd01f2a0b20076211041abf07bc658a906c10a3d01e2c07006f67f067f81f20732068801bb206e06080c07f882999acbec1d01e3c72e181dfa141ebe2ea066a01f6e06bf8bfdaa9ab196e1ce8165ba83a041d41ab862b831a04d94d9000ac078a01adcb819fc0a22f772a077d81a81c03b6e56010a0077f41bad7fb081f6906be41efd6a52b853607006b859cc1eff00280bd5ca01df406ae01f3073295ba72a0656e9ce8172a410a041abd07bee56dcca8166e06691b0028c295406e9d006fcc19f506bd513ca07be41db965ca73a059769ce810edc6580429c406bc01f6095c632a0537e95f706f952c1db65b69ce8150007f07bc436994a0119bdc4638060b81be2077b3b7ee9a81275001e81f0b06df8720507ce81aea07bb9bd58d819b4077a8182c27b7ea1a8165da43a043b594a01001e01d81b7a00dba7304600dca7304032e9cc1067941ae56fd0fb6bed2c10778819ac62e7bc6ed181ef62772751ed078c01b3a001c41cc1b7500edca404037290c195ca42a043b7256017b75e506ecd1f9cee5b690e810ed962804006c06262700ba76204ad8f0ecb76805ba03b6dda017a1fecba4907fb5042410fec95806dcb506c195cb72a04006306e8c1b657a76be638 0x10ec865804385cf3b3f6e281004884902d81ef0061b3fb6dd2410719c30be060f41961079d43d41a3d06c956de5b6dce8153101fbdc5b5068ec5981e6f064fc193d062bc1f270ed003f81fbe07f801c2c07fd83b72a60106cb41fa506cd6e9f50ec143f07dc81eea067f8183810c861729ca810af0b80edc85804186443c068d01f22079a83a018aa003ee9cac42c1a72db1b07fb6c4241001f6f0f7079cc2d9de41a670660e106706c941b670ed6b20ad07f85706d941fb507ecddfc02d4c901241b2c07da84067d90dc18306ddbc1f7806ef030630af0b00b1a72d41b04be0007da019f4060e02ad2067c81bc00e907ef41c356ae7c7078f41e3b060204074d41adedca7219043b29da0100e5ac060b818b279eb4a7aeb5c872a05fac18b5001e6a068f83901fb8070c1aa5a0eba768041984078dc1e356baebf52c15a8060a818ae6ad729ce811400ea079981a3a0e00ae06306007ee81f603f5067b91e827b1763060b9c9480b5003a419ef079941a390bf0ad7c1fb907ecc1c2b6a40b307fdc1bf907ca432a1960134e0709857f2060d03fb2d6017aa63b7a90ec965807b3f6a68101ae43b2e56014b807c4f207ec9ed86a0400e1078f41a310b707eac1c230a567c00ba764042a81fee06fc01f320b9652805da1ce2e72a1a810eca868043b6a1a0106fe87066f1d8e19750ec107cbc1af1))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x4672807b069bc1a7100cb96004032e540196b872a065ae9ca8153e0e006dfc4cc1d81d42d848c01680a0c81caa071d0607ce25b2e8a8196ca72a05b1207e9064a0dd5ff41e761cda81eae069001fbd0a2c858c1ee11247e706ad41fa506ed41fbb0b50b606dcc0261898107fa81ff20b312e06e0a1e81c700a0e81f3406607298c07ab81eac064a0192c063b0607cc01cac139dba721905bf418a507ad5ef01fb506ec4282109fe83f8192536603b3eea281ecbfd4b05b374004fc1afd07aa5ac01a36fae0681065f0036d0c81065dc02e08441061d81bb6fedb219041d8fb5eb29cf6cac12ff004e418c1c6507ad43e1eec1aa90a81230a19c1c690a3bc406e9c1fab7b207f6f307e00ed864041ca0065d81a380e007c901fac584a9976dce8106ce4007eb81f6a13413607ac83d5ee01aa60a512006007188282c6003729dc1071dc1f2507dcc1f750a60a18c1c6500ed985043a02901ba40a3a81ff27bc95a632a0729b50ec14c29393360a4ecb0a188196c07a90895cba2a0657298a8195ca83a04cc0029884c106d892a5f841eea06cc0cb80372dc417b02c39c1ef9ba2d41b04007d844a41ea7069ec3d41fa10a384032615c13f21b50ec1181c716e37f07a20618c40e4070ec01260a0f81c62070d01ea4069e03c81f7e0a2f8bbcbb83b721a01101c6f070bdb85fb9e801861762 (cond (Nat.blt j 31) 0x11a807df803fb6d41072dda0a7d570639c18f358a1300c207bec182f722063ac19ef006c06b829f4244bf1b690a81073cc187b0ed9658046901f7a07fa81fee181be01e172206aa15908071f8283c085e02bc2acec801ad073b44eb1b6a0a8107be8de31b6d0e8117d001ea01a81aa07fa81bfa0660a18168002a58d4106eec5a1084283d602d123ec0a6a8283b1bc72207c94182b06be41cf13f444f063ace00c965004b6fc061a81aac06a894f80260c981071dc1c6d0a0d41bb51c5843072a45944c436e596010fb74007c841af507fec5bc18bf061b01aa5a82d41b05cf8282095ba82a041cafa73d41b042e807ffc6ed43a0418ba0fec658041cbd0bb001ee80658b25bb52c1533071b41bab0ab005e803b72481c95ed4b054a81ee4005e45b81eeb0a18c1cbb13d073841be954282f56f0096536044ddfe81ef40b396ca83a041bab141ff90096502042e5942017ee3a20ec9508041db45ed72e0b81393ab072802fc3b41a6c06ea81fa207fa1cf0017317106f8cf0a0a55a45a01ee53630a0f41cb5104dc4c9fd41aad12b0a09d4d8fac02d948416eb07bb81ae20a4a01c62070e01b7e06e8029a00a080408491b981ebc0a0064d8b07eb001710a0ec1cb396ca82a041b7c0a5f81ffe00a8213041b7d16407b84cfc4cdfc41aa912707ebf72a58a410796e707ba81abe0a490032a5481 0x1112865b2d4e810adcb5ed4b0439c6b00fecb549043b0c901ff6001aa106a8c1ff547c0eb0029e50a4ec7b87b078c1f60439074d8d0098652041c3d0a18d7dc1f692ff078dc797f6e90641401fe072e7a636107fe81dfc064984070f818620a0d01825060f41dbc076b1e9c1c7a07bc21b2e8e8196cba3a043911dc1db60e607fc000a8dc1fe5072cc287162a7f4074c5cac1ff7072c4015040017a207ee0187a2b5061ef6e94c6410a0ee5b2e96812e04731a9fecb4190401d4c44127adb87319041fe90bf001f3e1a10619072f4078b02074a86e9df01ca8060ec2864006fc78428b70e30618c1c310a0dc1fad1b3067fc40eda4380418fa125060e428620a0c81ca6070bb729042416600a1f4e8018670ba3a11ab17a006f06f828b40e006cb81c2e074b01ce0feda419045905b44fc8b81c2b13c0a1ec7ec4f45bc1925733074857b018a917040007ac86e86f01f3817b060f81b2c070b029720a8801e028720a1b8ffd6c9cd50d029bd070a930a2a81ff807ea06c828b20ba0be0a380b00edc96043d8e3ea96da42a04606fc0282e141cbc16796da72a041f2706bc65b6d0e810dba868046a418303300a0e41ca7001b261a01030b70fb07298182f0a0e001b53b937a06edc19ef1a7006d019f206ad0698282806ed801b307bf41b717240bc067c41b7d0f8369060b01c790a0d401b21b0)) (cond (Nat.blt j 33) 0x127e1a2009f43b725a01009ec5dc027a0edc76804027822c009dc5f802761f7001ff54b8001ff60ed843804007fd036e10e01001ff40cb743804007fd032d90e01001ff267c009b42f400a2804e400a28d1a400a28058400a285cb400a6d41f000a2a5a9400a1e8036610c100287c00b98430400a8a002e99141002a2700ba5450400a8947fc007ef402610d01001fbd00b743204007ef403190d01001fbb009643404007eec02550d01001f2d00b542404007cac0255090100287b5e200296800a94130400a7c08e800a7d0183a002a216340028a74fe0028a600762010400a9d199c00a7b02972225607e81f771e9470075b4191907e847981ff57677bf37b078d41829060bd02028212850818b10a5f81db1065fc1ffb380222075b1d98de81828060b8cccb060b4e86cba5a04bf43f5fcb21750ec106dc040a1c83f81829074a9cac007dac1f69067b403f691410e1062b07b0adc3b214a01007f81dac064d81938062a81827edafd4b041f650028e6074f818b307590cac03fb25014a807fc561029740a1ac18a70608802a14c4196ca75a043066ec1f63001d6073a0a098296f2f9076e1f9decc19e606e981f62ba5d43b0401f6074f9ce028247b007f981c660a1b01c68070b8283e060bdc801de6076d81d7400dba5504192d7b00cba738041f30072981c24072901c2a0a2a828685ea (cond (Nat.blt j 34) 0x4bd01d3997edb5a0402ea18010c29e30768c196a531a40b0429b4077e8096b532a065ae8ca81070b4ca90428196cb52a0429ed4b506c101c0c2a78064b1dec1929066c819390a5d4192f069a41c7300b8755041bfc0a49018f3075e9b801eea0a6e86ec30019bb7a80edb968046dd6bc7069982922063d42068f01bc00a486e769d681063fc1d62076815a01d2a0a5d01d36066cee769ce8107f064dee5f506c1329710a0400a8a019a906ff01a82ea14a010a5bc1a25074c419ae07b852d41b041ce0c9ed85a041d3b7f4063e09c80077b01e24079e83b42c42af70a1d0ac4800b8657043b2e16010a8fc1e302ad07ab02dd4ca010718c18790ecb9680429e6077c81a38079e019a8078c819a40a589a92a5750ec10ec9528048b801c1e7b00ba8500402e14cc10ecb8680403b2e101063c41bf1060843bc18f40ec0a4f419eb070ec28e3062f25fb2d6810019770b85328042a6306989ff01bee07a801c722a100ba419b500ba3b6fea2c100b9819ba00b94b8402e4edfb86a0402e226800b87b7edda8100affb7e9da8100af49a802bcedbfa4b0402baed8fa4b0402b8ed7fa4b0402b627a00ad46cc02b4076d802b30778c02b22a300ac41e2b00ac01ef400abffb6e864100ab49fc02ac0f000aaffb61064100aa7fb6e824100a9ca9002a6feda4090402a41ad00a8ffb68424100a848ec0 0x1065dc20a2f828ba06ea82c0ac400728d4f029e70e5731b40b04000b753506576dce81c9db75a041861001bf996ca85a0428b83eb004984e470ae9c29371a2965a42b042a2413e0a4b82c436d4ca010abdc2b42a650a8dc38828bd06aa46ac38c5f01bf54270aaf002dd4dc1062c42d02e828aa4284290758829b00a6d01cae075a90b90b4197dca5d43b0429f596ca52a0400a2e42a2b0a8a41ebf07a9c1fa70a3a41b6f0a8079fc4cc28a90a8fc5f053659710ec1072c12c41cae0be078e83b2a5a010ad80032e59812a5075b81c34064c9ad429fc064d0b004bc1da90a6bc4b04b82ba3076ac1d71076941d770a685dc41c755b60a5fc1f2f07584bf8bc4193d064dc1a7d07ca42939064e02967060c41ee307ce65ee14a81063e029e80759863230a8b7da53a04bfcbf83581efdb9da53a041d7a065b800a58c1ebf5f71ec0669829eb2fb062c96d41eeb5b30cb73280400ecb62804ba5f07ba07a418af0a7a0007685aec29f312d27d078f459029fb079cd5f05c03a828ad0678c19ed07cc420a1ec287927e132067a49fc9d41f61069d41a397829277b606bfc19380648029a1071fc007cc04b01eb276b0a2f01e3c07a8858c1ec1e7816f0acbc28ac070999067a09f4c0e807ae81eb40a4f8207af81a68066f01939004d56f029253a57b4064d8297f3fa071f41eff0a68c18fe)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x15945e9068d4283b0a59429f5068d000640a9d8484f4b218296c0f406ee82afb1c2b3600b74170428fb0a0b4193906b9c4984841c33068841cef067e0193a0a8841ff70bb0a68c3b619601074e83ed494252b0798959028b2001e37077dc29f386db43a04008a7c2a710fc07af430a6a428f75e60a1ac6b8dcc6c03c028270a0841ff717606ad41936074941ceb074a429ed067f419a61b51791b60ff62807ff49dc29a10094ac782a700fb07af0032ea1810a69c29690a2f429e30819330c282d07ea429655e41ac3711ae0ee07ffc1ff5067bc1ab3064d018a20a2cc1e270a2ec19ea0a1f429e14b61b01ab6261b500282607dc01dea0a7800192a43ac28bb0a7842af2070b43ec1bb706f8402e905410e8681abe1e00dba858043dc28290a2d41c2996c853a04ccc293a067a819e50a2b828ac064bc3b618e0107fac2bc05829661350aed85a01de21b10a7a110a8d05b8293e0e10ab8c20779029ba0aba41f6a06ae83d01c260abb43981d761a07680a8a01da233f064b41f2e002b27167542bb50a5946c100a8cc5b4293d0bd0adc02a670f207accf07da42aea0a78419fd343cc3061b32576d2c12c3910e000ac9459530aecc29631ae382a3116b0a4ec2ecd07d9c29b70a6b4196d07acc29c3b654a010a9903bc1eb00ab9c19fa283c0612707e8028ea4e3953a41b0657690e81 (cond (Nat.blt j 37) 0x41c37072ec3594ca011cad44a44e81b3e721074c8183b00db8450429610a7dc1ba1001a41942a6c072e036e90e01071dc1b2f0a4fc40a7dc1b7f1260018819c6b8293607788500fb74504dfc49c4e43b594201071d000607c5b01b2d0c6ac1dbf00db745044d8df0006278a16a06fec1b2b062f82b3e071ec5a01c254e3070841b270a9941cb15b276d0e815b317613413a4d01c28f8069d460b0a01a76078a02c3a0aa903b24ca0100b51000418f76b800b650204cc5dd41ef5c9eb86a0404380a5ec5a83d805cf06c904b8a1340acdc1c74161101bf406fe81b200a6f02a30441b30772074c018f30a9f81a70529741a047201cfb190d841b601516106fc81b22062d41bf806bf829ba0acd41c7213f078d0dc7db43a056a84acb12706cb5dbc1d2d063c02a7b281a6d206d019e41c31cc4201539741a041a6a973ba1b0725f6d2c10c973280400a0ec1da10ec0a6fc056800b841304296f13e0ea00f066bc18c18f60eb0a4981b68001e290edb438042c221630a6c84e418370610ed9508061f6d0e8100db8400429b52360a7fe10ac42c1075e1af01a3d0a9b2106c42c1068f401c1c6e006071dc0142b2e0040ace400c58c00859000a3f81982976452d0920296e0f60abf41be00c7842ba113b4f7070d818b9068d04902a6406ba9306ee81ee607ed0187d0ba2e70a5e83de5f690e81 0x1062e01cf00658c2aee0aab81cfa0a6981972241b700a8b04e41a2b00cb95605f8d6899cc3063a81b650eda85804fd4fbdadc1a2e0a8e09a19062ac28b00a9f81abd002a01e6b17e1a452ba41a065ee9068107a9c32d48201529710a0400a31c18ff0a5f8196a06b80282406a981cf02b9062c01ce8064ec2ae66c2aee07d982aa60acc028b007d8828341723680d306cb9ac42a240688ce7bc06a06f9325fb52c106adc1c029e506ad8007d8028ae06ae84bc1f2008cf81af806eb0296a130074882a700a9d81ab606ad429e4001eff0a2b429fd13006ad419c7d829e307cbffb29064106acc2e5cca01524001dc1f41aba07ff81aa0073a8acc68018aa0738819350ab802bfd06aa950aba01f600aa80c0a5e018661029fa6ab07f8019ed075b02a6ec9d875a04516b081f3b0a0b4c36112a07e841aad5bf7ad36b0a594006d804a483e70a8a8007407a07607706adc1ffb069f41ce72b017d06a9c2bfa2429750618c8064c82abdfec954904a841ab20a590406cd05bc5d421f00f60a9a84cc1fec005985bb2769d681067fc00700720730a5841aa30a28c1cf70fc0a9ac036904c106aa45d80074177c9db85a07257692c10a5b41f2d0a1e5dcc19fd0a99c1aa60fb2ff6ac167f2790fa1720f9001f2f061cb276a1681067d000ada8b20365db43a041a700afb41ca207f170001b02a6f)) (cond (Nat.blt j 39) 0x429829e90a7941efb0afc42bed06ecc2a6f1f9074dc97a4073d470a9cc03b6a1011b51ec00dba13041e3f06b8c2a3307afc2ab50a4d41d370097522042a781a5424433073b032dd4e01072f402e5d041067981eb20ac801aa2067881d74169002bf9073ac2ab107aec29ab078b43b69d6011e6002bf706ee41bb7073a48842aaf0a6a400aba02cb80783840a78029bc073b8b1ab43d650a0428003b6d90132d069806c9de41bb6003881e82b2d07e942ae5062c81abc77818206bf01f613a6076dcbbc00790acb01fa40ab901abb3a60c29aa06fb0ec3b3ea1a814b21c00bd0bf0ab881ab9062bddd41bae07df8183d0adf42e99420106b9818ad3a914006ec06b0e9b2faa1a813a30709c6b800bb075b82abe074a82bbe07390f8c1ba00a6c868468d0842a60072c81bf00a9a81ca807688e8ddc42b793a4073801af50ec650807b3f61a81002e01ac1abb065c0e06bd42c38074942afb0a0e4bb86edc064d0d0aeec1c6706df430aa068e03bae57692c10a6b84dc5f400aee41b7b1e10a8dc1ca506baca244dae5f692c107c0a7f08c41a610095313045069b4ca5d0281329410a041eb9b94da1b046c0006a8ee4f686c107af06b801a316807f1bc002b41c7c06b882bb006dc82a2e0aeb028b60a7b029a407406b85f999ec1ec00ac0a640192806ba4282d06abc1cf92e20e65328041c3c (cond (Nat.blt j 40) 0x41c26062bc00fc3e706da02ea19601003f82bab1ed241f6f0a58c1fbd0a7e41eef0abd419b21c1ef15f30aab46c81aba0ae082b610acf419b6078bc1b27069d019e5060e1ad818ae43a0e23be0719cf947c000f70fd07ef029f85f207bb82af4066c46c42b4196b181ef006ca818e6201eec0065206041a770b3cc18ec06bfc1d690c1a7372a4af0a7070f400f50fb0a7d81b28063902a6207bb02af2066bd7c01be006ed81ccf84346706a981ab706bd4182606bf82b3e96cb85a041a7f728063f02a800f91a73b80759819e006bf01b2206bcc2b380abb01ee8003d43e029f30c9c42ae106bc41f350a1bc1d6307bd4014c804106ef02aa61f30a8a82a780add01d600a1901a660a9f86003cc3d43c83d82ceb482ce10053203040194814114426c07b941ee706bac2abd06bb4286b0a19c293d074fc1bb90aa8c2aa10adc46b828610a9ec31e51e21ea1f0eda4209041eac13c069a5bb0186c0aca90ec1ab443c06f901a34003b41bb743e43c42a1a006cb02829067b50fc2b29063d01ea3002342af42680a8e028fe1e706ba0edc2926003c035e530b7a6082ab907b8c1aab0a8dc1ef706b9c2a290798c00ef0ea0afc81bb40a9c01d382ca7a5073d87e820b2e828620a4e01d3a076f81a3e142a7c0a8d86a50a10dc1cf0181ce21c19ec07ae02b2606aa019e806b885bc00ee0e9282cb9 0x41bfd0a8cd2ed8b429f3a863209041f707bc4a207cf8292a0a9c003f6e9c107a9c19bf7f10aec5288293906dc02abd4a3004d429623fb06fe8f065d42b2c0618019e9078981b2f47b4a006bc42bb00a4a1284293806dbc2abc4a2004d02a2f7c1fa50b4a42a7b07c94407fd48888a88c01881bf907b8d96e9028107cc81c2406ab81f22079902b7206aa656e90a81061b1ba818e223a068a40131682a7807c901f22302b7c07fd1c07e8970aef82bbc07fc029760a9d088028ee282ba426806ef01fec0aaf08067a41f20079882b700adb828f43bd0c28f206ff81b6f0ada01e7a076e02c642320a7e8f8c1c38ebfca8a04006dcc3ae596010829f90a7dc3002aee06dc01db206888fa0fa4fa8012c1c2b7707fbc2a27070dc1ba53beb5ca43a0598cf98f9c1ba2002bb71f906ed41fa90abf4f0a2ec2d213ee4bd3ed00b9622041dfe17906d9828aa004a110a9bc1efb382a6b4c1f790a5b41fe70a88c3ae90e010659c1ef800dba42042b7107fa49141ef50abe4b0a2dc2cfd3eb0c1b29075cc1a7d1b407b9d2e41e6d264227cb8ed4b04012212406cb82af7063d0fb01a7f0af881a01b3e0829ed06cb018f33ef3ee001c2e3f20644f53ed004881fbd0aeb428bf0aebc7c41fe10abe57dc2b650ad8419ba078cdaf41a786ba3e106bb4183c0b2062c90f8f8b27a9da810829ec0a7a81c6c))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x48c11ec1da112626507bb401710b1d01c360afa89cd2881b74127076f81dac076801ae827426a075815b5490016c17007b141fb70750b59d50b1cc1c350afa49c92842af10b0f01aab33b070fc1aeb075dde00a4101042aa807ba83081f6206dc81dbc076a81ae627206c841d3e0bb5221ef268134005b85a42b370a3841db90abec8a129d2d81d6f069ac2941d61005b42b60076f0193d078d02a64074e82c7a0abf08c01d644764b3121233005a05b110b1bc2d280aacc297530706a9ccdc1c3b22c06b9d1d43081b6f064f01dff07de498c9ac2af107ac4006d88297c07af82b340aa901b2607dc8016a0aac4f0b1b41c2f2750abac1d41db718426907dc596e84281659740a048ec1aac1e8001ea80b71361e7005982aad18b882d220ace4b0b1a41c2b2710710a5edef41b3d26507aac1ea90abac8f4306da41973076cd96504281076a82d42a7e1e5134002b37a865319041e380953108041a2d077cc4d00182c64070982bba2634720acd01d7e266074d82ae80b1c81cf0073bb23b692814ab06fed098297706cdd7f02da57b69281a865309041e330e95308041a28077c87b4013c0670a8dd8c5624507e8c8c82969065f01c21422102b332019f00acbd2882a6d06cd829717b30a58cbd81b330a9d42aeb0065104041b3e4a7965ba1b047a00139182e90420122e06307dfc29653fe (cond (Nat.blt j 43) 0x10ae8460b3d81da7079cc1a3e0768c1d7d07edcc08ac85071cc193a4660718c9c0a8cdd01fa3006a4691607de93b01f780afa01bb22fa06e0b407fe939d2a99982ae207c91cace832fb6928126e2a74e1b72da1b0401a12be2ae2af066ec1da1273063e10881c3f4234e2002ca8071a8afc1afb076c01b610db8658041d7123e079a41e6747b73c463064d01c7b3c2ce14e026ec9ed76a0401a223e0673c1f710aefcbc41da114ab01f734e50af841bab062b42b41df1076adfe41b7c182a790c9c49a8af8037210c1079d81e363752a9078c01c76064c401a0065341f6f0aefcc0ecb658042bbc2ee075f8032d94012a800dc866041d7223907db93801ba6062a02b22076a83067d81e62371075a82b2c075d138c9d898c1f76872ba0b04d99ce0192c2a4060e001770ac801cb02370b1f81c607332a3075a81e7006bc4dbee7b61a81066dc44b6070f50ebfae842412ad064a41ef4b96da4b04d891bc8f80ecbfa8b041be90ac950c81d6d060c800b1e01c3a071a01d6e264079e90f90d00642c77070e42ca507f0ad9c1e41d7d0b5ac907eec50a484206bbc2c340719c1c650af075e498c1bb143e43d079941bae0a9ac2f01ca9005cc2b66077882c76070e02af4075e8607d9824b9075a82b22075801e3a06dd81de006ba87cc1b250bf005c82b65077848b02aff2a00819620a9a48e01ca9 0x41fac063982cbe481de40677432d8820106adc1dad48b881da907abceb83066d51da58b686c1071d0ae0007d06507e9c2bf5327076dc36cb8838c1fff0a0a480aefc1f67062c02bf70a7e4f07784191a076ad02e03290b2ec6072b41daf872da1b042b662b6523006d86c418c1fa74f907e942bf506efcc9c18e10e107ff41ec2cb9071ec2c2f2b84e7077d4af0282707adc29019a6079f41da90680aab41da34ee0ad941dad1442be4f407ac59cc1e6b737380371d1410abb80372104107cacaf81f2f27c0aea5cc02b391aa349e8acd3b4e006cc588186f381e22006c86b81ddf062f41e79075fc2b61076a419a20aaa42cb126e2b5065881c7b076841ea73a646e071ac9e0aacdf01fab006b5e07e893d01fa00afc01bba062f01d82cb4071d82c2a2b30a1d0500ca8620402ea18815732b4082aa607ef02cae26b409dcbacf07a901e643a32b7078f81ab5064fc01ae0b2c41c730b09cac12fdbc4ad81ab4075f4193e07a8c18e806c9001ad681f7e4f007df02bec06ed818b80720b2c01c720b098abd2f82cbe0c2cac0b0d3ea194e410aa8c29652e66ef06c88ad018e606a8c193c006ad807df13b81f7a0afa81bb4062d81c02cae071c02c242ad4bc0b2f0a2e506c8420aa8818e56ee079f0193b2b306a8801aa1a62662e437e06f5c1f790af9cbe41da934ad01f7b4ed0afa41bb3)) (cond (Nat.blt j 45) 0x1281ce14b806cc4900c3930acd8dac29f80a7e81f02d02cf2072d03e8f102a2607fd02a2e6ab0ae082b2807cf82cb70adf81ac1dbc077e01eb47a74ae06ee81d4bdc197d0618801ee1eb1ea6ab00cba74041ab02f52fd0adf1b0779001e91e71ec4029f52a80b10b3bc1cb10b194bb93f4c0789cf8178c92c2b333680790b3f41b28563537072f4f06cb4258c420115490307bb019bbb74da1b041ff72e900d0ae112c41ff6b6da43a0401b62ba002aff2e51b5b63da1b052b401e10c80acac2a42cf53370a9fc1ffd061a42a7b06c814bc1cb507fac2afd2e32f607ccc6ced93686c14b64ab006fc60aca41bc29c18ed069e82a7d0fd06bf81b200780078450b5ec1b82982ce4072982b62078a8b901db00c1eb607bd81a79dc9741905ef1eb401bc2f30c29e827b0ac982902ce2072901b353b347b071e82065bc2a7a07fe0186406bec1fe60618c2af8006f82063e01e6d07faca98af42b6307c8c01bd06a0a20b3803a0282e07eb8282407eb148018e80aff02bfa06f98cb01dbc20180d2e70af90186e07db029fe0af8818b5082ab4503078b01de60afc01a55c5f079a8a942b620631c1a3607af0af06071e11e401bc0b2fc1ca10b0d4af93b42ced6ff07ab418bd2e406acc2b6b065b018f700398282c18b0af8829fc2770a0881f6a062cccd42801a01faa0afe0ca81dba78b942bfa (cond (Nat.blt j 46) 0x10a8bdc2f80739c1cbd4be33c079bc1e712b056856e0a8a42bb10122212201fd07fc81bf3064ec20ae881b772af064e81b630aae01ef4070d01ff40afa829780a5d01e6c0aec02bae56d2bb2f72fd26a01122007fc4196207afc18fc073942cad0a5dc2aab2ef0afa6db2a0e81072a81ff20a1070c819ef00f1fe07af418fa0b1ac28e1081fef06fc019384295f50aaa41ce300e1fd0c2d240b1a82db93740a8a829f42f42f3073881cb84e30adf97d01936064dc1b3f06fbc2ab80aad95a08b029f00aac0272b0ab882be8079b16d018b80b1e15a42a20070dc2ba456a007f1d8c1ae35384bb1ac007ecc0b1a02c6a0b4b14b040b4e81e66077c82be409ccc1bed0aad81fec06bc9532356173e079a9ca42be607cd802cbf45077a41afa2f350324c820107fb01fe0070b17d44e0286000907a8432cc82010b1982ba60ae901de407df8408bc0ac511bc0a5a8283e0af804d81fea070a801c7d82cf9072ec2b77064bc1b380aab4ee020aaec1ee707ba5c914d41abd4ed0061f53290b5dc2cf8072e82b76070a0197b079889d44fc58419a207cb801ef142cf7072e4ed82c615250b4942c635eb078bdcb01be60aabc1fe506fbc1ce5393ad4b41eb9077d5c882ab90965308041b31077e83b6d8e0107dac1ef563b842a042b2a077901ffc1280a0d001f00b50b48543cd082ae71a9067801ee1 0x10020c433400545d005301fb400623e431b6e9281005508f1cac0146371b6e0e810043a20043a3005201e2e005067067a80101981c27004065064c00182be20060abb4018dd80182b2b00633900622a06bc40148a81b6900422c079b400c8adc800088a81e6f008a5a0b1e080ac802d282e50ae8832ef2fc2e306307e902bb607fea5f6d0e81079cc1bfa06da82bf13f20aafc1ffb3fc07bec1c3b008898227182b22560078a05079d024fe0dcd50c42aec16206fe42bf2541b65079d81e2e56d581dfe07e801f2a0aed82b60077e81df413e5c286a0a0c805c2d370af07088dc42ae106fe0022022558dc82b20094f82afc07bc01eea077e01df20aed01dfc56b073079d0cb42c287a60a1a82ab6008915081e7133840193b4e00ad0aba42869072f53edcc82abb077ec1830002d26073a17e8a8c1b793c1df407be002220b1bc28e50b1c48142379))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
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
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
