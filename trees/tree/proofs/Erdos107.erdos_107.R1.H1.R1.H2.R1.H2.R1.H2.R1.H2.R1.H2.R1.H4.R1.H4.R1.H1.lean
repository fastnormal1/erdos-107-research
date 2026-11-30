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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,false)],[(1930,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4007f00dcba704007d00dcba504013700dba9204013500cba9404013300cba9204013100cba9004007300dcb8504007100dcb8304006f00dcb770400e200ba87004006400d987004006200b987004012300ba96404012100ba9620405c0369d90101500ba7640404c02e9d801001fc0361d881001f40361d801001ec0321d881001e40321d801001dc02e1d901001d402e1d881001cc02e1d801001c429002a1d901001bc28802a1d881001b44009876404006b000001f040261d8810038802ea55010038002ea54810000002fc100dcb430400b500f87450400b300f87430400b100e87450400af00e87430400ad00d87450400ab00d87430400a900d87410400a700b87450400a500b87430400a300b87410400a100a87410402002e1904100600a864104018029d90410032400c60024c0076000000f04021d9101001cc021d9041001c4021d5041001d802d95041001d002995041001c802595141001c0025950c1001b802595041001b001d9504100000033c100a8716040060008741504078021d04c10018c019504c101500b43150404c02d0c44101100843150403c01d0c44100f00b4215040340210854100b007421504024019084c100e006321304030014c84c100a24010c85410081c010c84c100000023c1008740304000000af0400001fc1000002f040000005f04000013c1 0x1009bc3f2ea601009b43b2ea601009ac3eea5a01009a43aea5a010099c36ea5a010099432ea5a01005ec3b69da01005e43b29da01005dc3729da01005d43ae9da01005cc36e9da01005c432e9da01005cc3725da01005c432e5da01005bc8cc2ea5da01006dc3b61da01006d43b21da01006cc3721da01006c436e1da01006bc32e1da01006b47803ea1da01006ac6f836a1da01006a46f032a1da010069c6e82ea1da01006944f03661da010068c4e82e61da01006844e02a61da01007e43eea5601007dc3aea5601007d436ea5601007cc32ea5601007c42ea59601005d44b0261d9601007b42ea59201007ac3eea4e01007a432ea4e010079c2ea58e01005ac488261d8e010078c2ea54e01005e82a1d4e01003f0261d4e01003dc26194e01006ec2ea50e01006e43aea4a01006dc36ea4a01006d432ea4a01006cc2ea58a01004dc3b8261d8a01006bc2ea54a01005982a1d4a01003a0261d4a01002fc2a194a010038426194a01006942ea4ca0100380261cca01002ec2618ca01004942f0261d8601005f42ea54201005dc32484201005d42e484201005cc2a084201005c429c84201005bc25c84201005b431884201005ac2d884201005a4298842010059c2588420100594314842010058c2d4842010058429484201004fc25484201004f4194842010028c03b72d410028403b72cc1) (cond (Nat.blt j 3) 0x100dd76e1d064100bf761d5064100beee1d5064100dd869f5d95064100dd0696dd950641005bf72a0c641006875d94c641005fedd94c64100d8bfb50864100d83fad0864100cfb6e90864100cf3fa10864100cebb610864100ce2e9d0864100cd8ce761d0864100cd0cdee1d0864100cc8cf05b5d950864100cdffb4c864100cd7f9cc864100ccee9cc864100cc761cc864100cbee1cc864100cb76d8c864100cac5a75d8c864100ca459edd8c864100c9f654c864100c97614c864100c8ee14c864100c86dd4c864100bfc4cdd94c864100bf4bf3f90c864100becbebf50c864100be4be3b50c864100bdcbdbb10c864100bd4bd3ed0c864100bccbcbad0c864100bc4bc36d0c864100bbcbbae90c864100bb4bb3650c864100bacbaaa50c864100ba4ba3e10c864100b9cb9ba10c864100b94b93610c864100b8cb8ae10c864100b84b80af61d0c864100afcaf8999d90c864100af4af0b81950c864100887b72e0241002eff6ea0241002e47f772ea0241007efb72d0241002c7b6a10241002c772a10241002c7aea1024100aa7b61d024100aabf90c8241007bfb72c4241007b772e042410028fb6a042410028f72a042410028f6ea042410079772d04241009e7e1d04241009dfa1d04241009d761d04241009cee1d04241009b3ad0c4241009d43faea601009cc3f6ea601009c43b6ea601 0x1012a7fb61d2410129ffae1d24101297b6e1d2410128cfb772e1d24100fafb72d9241010a3b72192410109bb6e1924101090f9772e1924100f8fb72d524100f8772e9524100eff72e5524100feffb61524100fe4eef72e1524100fdc9c7b6a1524100fd49c772a1524100fd7fb5d524100fcffadd524100fc7f6dd524100fbcebf72dd524100fb7b69d524100fafb29d524100fa7729d524100f9fae9d524100f976e9d524100f8f725d524100f87fa1d524100efff61d524100ef7b61d524100eefb21d524100ee7721d524100edfee1d524100ed7ae1d524100ecf6e1d5241010bbb6d95241010b0dbf72d95241010abb6995241010a3b29952410109b7299524101093ae9952410108b6e995241010837259524100ffb6e59524100ff36a59524100febfa19524100fe3b619524100fdbb219524100fd37219524100fcbae19524100fc0887b5d9524100fb87ff71d9524100fb07f7add9524100cb772e94a4100cafb72e064100787fb6a064100787fb2a0641006ffb72a0641006fff6ea0641006f7b6ea0641006ecbff72ea064100bf7b72d064100bef72e9064100be772e10641006bfb6a10641006bfb2a10641006b772a10641006b7aea10641006af6ea1064100e8ffa1d064100e87f61d064100dffb61d064100df7b21d064100def721d064100de7ee1d064100ddfae1d0641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ec65ea10a8100eff2a36c6c1016e61d36c6c1016ed6e90cb6c6c1013ff2e7606c1010a5d8b506c1016e1952e06c1016b290ae06c1016c5ccae06c1016bd6b90cae06c1016a61d2d06c100ff5d8ad06c10168a90ad06c10168210ad06c1016964cad06c10168e0cad06c1016854cad06c1015fccae9068100db65d2a06c1015f9952a06c100da65cea06c100d9e5caa06c1015b9d0aa06c1015ce4caa06c1015c5ccaa06c1015bd8caa06c1015b54caa06c1015ad5a90caa06c1015a54ca906c1014898aa1c68101594ca9d068101599952606c1015858ca606c1014fd4ca606c1014f54f10ca606c1014ecca610681014e4ca5d0681014ddcca106c1014d54ca106c100d9d94dd06c100d95949d06c1014a12d9909d06c1014b4dad8c9d06c1014ad4c9d06c100ded89d4c6810148e1d2c42c1014910cac42c1013fdd0a042c1014810ca042c100ccd949d02c100ced8c9d02c100ce58c5d02c100cdd8c9c42c100da589d4c28100ca595cc828100c9d95d0428100d8d89d0428100d8589cc4281013acc8595c8428100bb7fb6ea24100bad0bfb72ea24100bb50b7b72e6241010afb72e124100b87fb6a124100b87fb2a124100affb72a124100afff6ea124100af7b6ea124100aecfff72ea124100ff7b72dd24100fef72e9d24100fe772e5d24100a87b6a5d241009ff72a5d241 0x1019fe1d7b52c101bea197b52c1013cf6a3b12c1013c76a3ad2c101bb761fad2c1019d61d7ad2c101bc3197ad2c101bba197ad2c1018bf72fa12c10139f2a36d2c1019ae9d76d2c1019a61d76d2c101b929976d2c101b8a1976d2c10188f2eb612c1018872e7612c1017ff2e3612c1017f72df612c101296a5f612c101abf21f612c1017df2db612c1017d72d7612c1018cedd7612c1018c69d7612c101ab3197612c101aaad97612c101aa2997612c1019fe1f6e12810189e9d72d2c1018965d72d2c101a829972d2c1019fa5972d2c1019f21972d2c1019ea597212c1019e1972a5281017e69d6e12c1019d2996e12c1019ca596e12c1019bd9c196ea5281017c50ee5d6a12c1019b2596a12c1019aa5969d2c10118f6a390ec10118f2a390ec1011d5d9790ec1016972e750ec1010f72a350ec1016872db50ec1015ff2d750ec1011add9750ec1015ef2f610e8100dcedb5d0e81010c6a32d0e8100dbe5b1d0e8100db61b1d0e81010fdd96d0ec100da69add0e8100d9e5add0e8100d9656dd0e8100d8d96dd0e8100d969ad50e8100fbe5d6a0ec1016e25aa1ce81016da56a1ce81016d196a1ce8100f9e5ea10e8100cd65a9d0e8100cce569d0e8100cc5969d0e8100cbd965d0e81014cf2db50ac100ffdd96d0ac1016925aa1ca810168a56a1ca810168196a1ca81013ee56a18a81) (cond (Nat.blt j 7) 0x10e75356ed4af12f2fd0fec86805aa10f00060b7b7eea68100182bdceba9a040060a72b6ea68101daf72ffa2c10188fb2bfa2c10188772bfa2c1018876ebfa2c1017ff2ebfa2c1017efb2bf62c1017efaebf62c1017e76ebf62c1017df2ebf62c1017c7b6bee2c1017c7b2bee2c1017bf72bee2c1017b72bfb6281017b6ebfb6281017bee7fb6281017a6ebfb22810179f6ebb62c1017972ebb62c1017a72a7b62c1016ff72bae2c1016f72bb6e28101c8772fa1ec1016a76a7a1ec101bf72e769ec101bef2eb61ec101be72e761ec1016872a761ec101cdfb7e1da8101bcf72fa1ac101ccf73a1da8101cc76fa1da8101cbf2fa1da8101cb76ba1da8101caf2ba1da8101ca767a1da8101c9f27a1da8101c96e7a1da8101b872eb5dac101aff2e75dac101bfdaf72f61da8101bf72b61da8101beeeb61da8101be72761da8101bdee761da8101bd6a761da8101bceeb21da8101bc6e721da8101bbea721da8101aaf2eb5d6c101aa72f69968101d8d5d5daea568101bea5aa1d68101a8f72ff92c1014ef2a3f92c101cd7a1ff92c101ccf61ff92c101cc6e1ff92c101ae3a1bf92c101cb7a1ff52c101caf21ff52c101ca6e1ff52c101c9fa1fed2c101c9761fed2c10148ea3fb52810148f6a3b52c10148f2a3b52c101bf761fb52c101bef21fb52c101be6e1fb52c101a8321bb52c1 0x10a85371b91a35f55796fd4ed3ad5e15bd2f93af13f0a9d75e43b0761f90ec17670a8da6e43b045c9cdbb61c86410ba53280769790ec11c32e58a010cb9658041e9c06377306b069629841a054aa10681763b6da52a0403a15e94b3b96d43b065ae1ca8130258c820176230190d1680623ac0cb5208058aa10681b5da62a0400fedb98043fb6da0106f6383ec7c38880fcb958043f2e5a017e54a81347f246c0715201a25be5626e64b63765aa95a842a04ddc49c1c5d842594ca0107137065a843a0432994a0101a956f58c4f948cc189394a12f1270eb0fcb658042e5d0e010b97528042e5d4e011f3b6d875a0402e594812fb36d5b3537060659842a04a8087383dd4a106c13cd019f1be197e4610f93c85d16c11b1ae001d9044136757b27d00cb96504da02e590601b65d43b0418260653208040194c9813f67300b953280656a10e816e0529741a054a6106813b8ed84109042e5cca01327410a0406663ae0fecb68043fb2e60143c0ee3803b2a1411c28c1ec207700ea92a83f2a4e010fca96804bb87e03ee4ca010fb9658048803d959858006657ad57900a984305098b4ba6a04703303320e40b96328042d94ca0196a843a0596610e8166a003fb72a010fedc88043fb2a6010feca6804506900ed875052c04c9198c994e82e02e98ca01ca6d43b0406676395e7ca9d43b0772a54a41))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1dbae43b055a9ad1322801cfdcec036ea1411270b90b80b700fecb20596f92003b6a1410fed868072ffb62814dcc95817814b08f10b1df1981ee90bae1b50ec10b80cb86580619750ec101e9818226fe6f239d91e893f9aa16c88d1de07d90a18f10a82902d42a50883940258c901009762105f881f8db1fc832e54a01421b95d43b05eb140953108054ec032e9901cbfed6a050cf2ff61a81ba6d43b047d64a98c68162e7b4d65e43b06e7594a81006e46ec1d950770feda9804ca8af88895f98b8fc2e9f50ec196a732a0406630a03d5ad1af2ffb6a8112e1261602b8332ffb66810ae060ac6ac5bc5b4e0a70a93a54713f506044bbedb6a4e8144eb98a0b882c402e4c9010cb65080432d94a017a743142b3ed3a77b9b5d972a06d76a4a81d97e84b064aa10681fe841090406ff63743f0bc53f00a9813041c81cc3fb6d6016e371ffc69c5fc5843fb5da010630cb96380418c2e9d0e013b23b00cb632804afc03b5d1415f8b97d43b04c0cb6538049a18a833cd47b69d064101bd16b0cb1df0a882c425d4ca010ba753805292db69ce81379097320804c950428107f61caa1068177ab6da72a0400ad2f6620b97d84b0403b80a907407523c06b7a45fe00ed84305d6a10e8100fe84506db69d6810ba7528057841a769f90ec10740ba7328041d406bc6e242207f00cba85050cc18294a362d 0x46fc3f2d8e0101f85bedda41a48fc2e990e01065a3b6e952414fd17c5fd1f34ab1a71a825ae44e46804e9fa529c02a58dc117e061d91905f04b40254c90123d16a0cb93280402ea54010fdb958044c36e7a1ac1db9e43b046d09f9c9800e2108e4032e598117201ebdbbd785cf5d23307252d0638d94f35f31e9306107150fd824580186f0c18f96e708d06e0658c5d50455ddb7f14928d716116206084f1634fd016c08f04b55d9289fb807ad73b4f107052b0638570fdb658056f9a23000ba6520455ef0fdb6380402e98c814394803b61c41108d801273a36bfdb7e84b0406e573300edba5047a832590e01064dd39ccdc32594e0133810e14f128476284d0be31b6a56816bb13401cb9390cd018ea6b816612000ba960044c0b060ffb6e5524113a1d486410097522044841a87a007bdc6d875a051b83194ca0101de1ad9c9866d3d818ac0fdb768056ec6c57ccfe7b6dd06412240fa54788db83cc3f6e5a01177db9e87b057b005b71ad7ab73b72f3ff40df40258c981060a0656600dba650432e98a010cba638058a9d06813fe5ea347f006ab77b73528de429d0c2015b04200cba43807b6e90641dbae87b0468c56ed5e50043101047c07d180790cba6580594e906c1016a5df4fc5dcdcb7b6e9d24137000953260418216ff36d6f517d4353fd4310c96328042dc32e8ca017bb0631ef) (cond (Nat.blt j 11) 0x11ddc1db8de019a0db6e84b0769fa12c10630700db6508041a81c159548403b6e5c14ba063ab1765ca811361b50672790018361f31f71f6061800060d54847f47c8197d2f77696ed7311af1f61780ba6508048060f94e93f25aa10a811e30639418e31a4200060b1fe93f819f906b597243a9d06010a74108050e10e803b69dc1060e58ed0ce5a9d0a810e7062f8ad82ec19761be108c02d8bc0ab1ca87d82e994a011704f5c5da62a0418be0018257f34f700a9743050d0183442e0e32b2179432065f819f1063061b818300dba658044a6569d0a8100eba630418a7062fc03b699c14ee061e868727594a8162fcadb86a043d003f6e1417712e501ff1ea1b146066e59e19c0aa84060a1f89edbae9d06413b142707a00c965405be9501fe5ffdcdde9419b666d3ad6003fb6c0100edb87059cca9419be00edba705cf18e07d8290a883fd2a91e11f19b89805e825d0c20126b12226147f127741a80b04029d04c10ac63d241a596e90e81476071065310804e9c182b4af104a44a0318c820147ec6da73a040122076753a81b071b69d6810036d94a010db653807276d9681659742a05b9c3254ca0113495ba43a0499c3fae560101f8ddbc03aea1410fedc98043fb71a011a976e0a30a21fa53e063d03fadda0100edb77057c01b105b2234064a8192800ed74705bd5b8c36390666352656af 0x4025d4981064f822060018b52721ff1fe1e8064ff1b69ca81c6da52a059947e47887e1684057e23d42225118193c007bd5f5f949848f898c254c82010bb57e0bc1bf662001a2d0fc12843f063dd0f41a3b57b23a0075413054d8b064e18a5d068111f852bc6629731a07b69cc64100fe8612c0c97538055dc04364aa2351b90c97328058a54c681c97d84b042c88d46dc052c064fa54aa06c143100c6524071b654a813f1d95e84b05ed08c06e82a10c2014a122c13277b1b01691bc1b10ac000372e8410628c183d060c402a594416344a042c33647867496a753a06e9fb52c17e46e81fe12577a753841b04329d4a0196a752a0428729f50ec106499cc6102c162a731a040061b54fdfe42b01d81dc1e01895061e418330609c997ae9d024100ba74506e9fa12c100ba74305de5e8659690ec12daf071270c96528043f25960146853400fca94054b4192332995a732a05d9ae9f90ec1001828199e0186e062b14b94d0bc07c9dba6a0480617630621a9ba6e43b044d91925698ca8112f063f558d4b44d018418e5001a330609003ae9d416737f7061a418a752973d52f1bd2231f06c3f029c4b5d2ebc9db76a0418fa004310305c066a76dff92c15281f073c16013006381c001839779777066e54ac1a267e507806206306467b57b2610e7edba649053b0a2e02e60cb6438043d802594c41)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10688878c4066f8ac819700c5c41b82e01a52d0036a58010018f81e10ee52c3aa0b60018f7060e49fdd856bd7b41ae81e02ac1350ed064acea4d9c6e89a4b865ae90e81060d10f001761f20678c0063d01ae51bd201aeb066e019b6066c00194c901161181921062bc9d43d8aa92b41ae27b5060cc182f069941a6b0e43a5063bf1769ca810c965080589d8869cae06c1008410304186b0150e70018ed060c46d96fca068c0453fae952410e500a9543045881aa316d0018ea1b3064d818a64a40a8096520804dec5801a3b3fb6b50609c03fad141065889b1fb949d042810da652804a8003b699411ef1bf065bc3ac05b62403b6e841061fc3ae94a01c9dba5a051ec029948810fec958041f402e99541c9eba6a040062f018ae1a5ebaf87b07fae9d241ebafe7b041a250ba0b22803f9d1c112f13b0cba52805ef51c4c9419296a32235418fd064e4196b5af7a53c89890018ba0638018a80fa0fb0fedc5804a8818650f80f70e20e40e30be5ab06d063f44b04e09a9b8c5e01a6b065e419e30626fb5fb2b91671e246d46f12933d13b0649dab51ac036e580100a9541043fb65a010fe2c7d07d9ee05198805bb6ebf9ec12ff0b252a741a059e07f0e063d81932065916a1df881ffda5e73b0405a4263065c81924063c09995c98804e84c80465124130467063fc61ef1f17b35a3262065c55 0x43ecad83e42fa9d6d0ec1067e58fc000c96240727694a8196a532a04ac40065801b21636061c88a58c03f473f2124c96d43b04aae996d0ec10096322055947fc3254c601230067fb2769968166362d0772a823423506794584006bed8c07f43e01a95818b19c19a989819fc067dbf6d042410faa72b41b049fc19c0064dc2897063220485ec5f028d07b73e910e941969063dd3c46e819c588183b1765672ee26da74b81b04187606ab81932062c98e0d664c5da73a04182500187606bfc1a3c0648099418a077e33a26a1651665ec5ba5be7b0068e9e88af079455680db965805e1f60c96318057985c5da63a040064e81b290fa23d4e80ba6538046c858c5996dd3a49ac196d26a5f15e11641650018721b0065886c658ea06c1964a81b0418301ef326410a04314c8201006060bc7001cc85003fb6d8100fecb6045a85ac1c8bcd3063c818ee77033432c00feba5056f4400ea43204182a00fea45040064881866063b9db16e97e01a2a2f400fedb404d1ea26e1c52b65f30f7066f4eb4ecc3bc8cc7936db90ec10f5060f8183c060e919badbe12c1132283ad9420106b63406d5aa2270f20018fd063a5d9d6d41a251e60fb083cca84ea4183b2234631300018fc06498183e06a9018e822d0da91d988a47945cc1bc1c02e81ad2d840018fb060f41aa30639c8b0029d50416a2764) (cond (Nat.blt j 15) 0x10fdc96804536b339009652405ab41a6f067ede85ea518c19b10ca653805bc95995909a4329d4e0126a440066d1bb81aa62ce73206b90f6f608a5a61a75018ee0018f306e89bac19670678c1a770ca7438046cd78b72ba1ec1dcaeb7b041a7006bf81afc6a000eb7470418e9068accc818bd7bb865b43b050eb72b9dac11b256d725062c419a74776e92a265b843a04ac00066ac19e96e306795b941a7d0fdca9805fb18e0025d8c410097326041a3867c276069800372a14172506adc3f71da013e86e8065c01b28edca74907b72992411819326fa065f9f81b802cc8069919d0c9d4d0c9b73ae9a81062f43f718a01dc7e84b058b1d068103ae9c864113795ca72a0418b7068f4bfd9b4c800065e81a2067032a6b4064e9af94d098c196606980dd08b0192c14423dedc9649050ac2590420106ba818ee33213b1781340019370658d6945b04c818b3007b47e40065d419793620e11ba1b97270e007506f0a123e7c02ea114106399fa9af91c12c1af129018a806dc41b350699019e4066981960064d0187e0ad66a065914e8187a547ac7dcca48dd0e01a3896a853a055e4c859858fc7fcc9f1b6e96812421a66849052aa0f6738001b326a3328410a04696a832a040a53b41b065ced06c131a8032588201001b63061f04d14c6102c10ff4694ad06c11419f292a731a064a94c681 (cond (Nat.blt j 16) 0x5295206884032e198106df8ca9dc043a76fc069a832dd4e017f17f7537067ec181ee7fad04241759e804a106dbdffc4f003b29941069f9bc0bd09132bae1a81074066b54dd4d773fa1a81180069ec180183100eb8470419ac064b081819224ea4e2dcfb86a05972d0e810dc65280404f04e20649818fe06db65e43b076bae1a8100eba6505db419a5001b62064c01a727323f27bc060801a3a46a6ec2fa37706b0019f7064d5cb419b3068941bb4061cc186747f5ad4419b93188d884b3761419ef064ec18317313f100ba81304186e47243a6832dd0e01741b80b040067c419b520ebc18710679c1b69062dc1877065ed4e9d0a812c37294e01272badd681063b81a32061e8ca0d9418e663a742a0460dca638040067ac1be2066bfb29d06413a8061a819e05fa0dca6580519c196f0618c6c4f94aec19e3061fc1b61061bf2badda81feb74190773fae2810019256fd066bd09cf94186b060fc19bf541821502b800678819e406498192406eecaadbf019a2066b819f46fe06ad9b78182672642657c2c1ba306188186aedc8419051b51bc19bd00cb8430432990e017fd0aa417bd7b510659c183b1a900feb8504258c4201065b45063857bc4e09efae990641eba6319042c43298ca0100cf0bb8662756b2f526f33266d0019b86f2065e1bd01aac45bf15c8ff0a8419a46ae7c3f725601 0x58bd0fcfdc9b41b3706cbdd9cdec2883b13d41c02f4fc0e800069d01ab406998cf42cc289da9eb81a6006e22e06fe002e990417f13a5068e729fa12c1066bb29fad2c1066848b5ef419a506a8c182f00a975105eb01b6400dca94041a2f069ae9f2e12817801d94c4173d22a0623bf0dc9658041ae600b963704c7e31a4065c58af29f90ec100a973304809b9c30e46a306bec400197873e7a2069e818b40673053e1001abb33806be41b21872b41b05a881b2873806b902ec1c41a06841859c07f61ced06c1003d45fa56a0ca8117b06c95cd40070ec18b600b841304fe0180cd48ac0069901c39730065f1cd819f02a30ccc01afa1418b4eb8410904fd88a4ccc066496cb43a04b5230658c0069801ae26342a200eb8710419eb27e007621107ae1c864167506bedcaccfc3144663068c4787cb43a04193e4fe001ab506c8524c18356c5c81800068e0029949013b063f00ca84306e1f90ec1dc8fe4b041938001a3306ee41961067ddfbdc9c6b8fc45729069dc785ffcc84ea81a2906bacdb42060941b80067d9fb8662a751a04e875b41b0403b03654f1875b43b04006ecc59019317211a806b8c6060a729b90ec10a6532804298c82017203641877be6a0063001a290689c1af12f0066541bf83e77610679c1a392226375e322a22406ba41ae16f92be06a9437298a010dba628041835))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1001ab9067dd8341b7b1e13060ec0b07ef00cba66041a7466e06a80e067f018f27f24b20e3664768111a50dc02594d010ff0fb06db50b8ef81c214fb0e30e47ab36a0da753804a8c006ad54241b771bd2003b728410e70bf7647240ea00dca6405fac1ba3dceca9a05fa01a6e668063069c81a7a066c9b810c89a85e419ea06ff09fd7a0cb42d41ca9f2d0e810b52c369cca0177e52e6fe06db8b95db73a04be4006aa8d00fedc4041b6f1b53727e3069a41a7506dc403fb2d4100fedc60418e97e900feca50529910b473e66017e413a84b5df0d81b77e7fe069d10a41aa20f666806391f903f1bd83b47067881bf42773d3fa5f290a812e5b290e8106cd82b03658ca011b477552506d943fb6560195da72a040424a6b843a04cf40069f84a81b647ba7b81aa06dc81a3e36746d0bd0ac77425f893892c92804958e1321dd90843b81c220fd0e5081a7a06fd9fd95b019be068b819a442226333c01edc18e1735337068f5f858dd1fc1aaf062edbb4206fac2a8193d76f3ff06cfc07b6068f1f818d867743ff06381cd13d14806f8306cf9db908429108197290e81066dc401ef9ed01aac3fc95ca42a041939dcae84b0404bb7b10698c1abd061ac183f069cc3a5ed439589c0069d81a7a33f0b50a47b0068d81a6206aa01a3c07006fe88c051019b27f40c18b47b44740a500ba841041935 0x41af61ce07906e060c163c1ab66b006ef0888efc1b2806ef81bc1c15d01c64068c92b5380f986e81bb03b806ee1fa01b74123064901af2071c0187006188036e19813301403fb2141daec86a059f61b2dd681064f818a876a38056f062e43e81b374747e9001ce9210073068060a81ab06aa06c881bb61fc06ee01a4406bb01c6a071a01a7c76612c068c0ae8193c4a74ba1343e44690853019a2066a10b11cc01698f2c6c17ec069a00068bc5341c01941bb31f9067064ad3add84196956b5350da6328043f29b2d0e8100b7413041936001a2d068ac1b0184182324032e988106ad01afa06eb87d0189ef83071819e81ae4068c019264e61b306591be15994c05183e2992e06c1067ac3e06f49880068a9ef01ca706780606978182006be01bac1f206eb9f071881a26064d82984891f41ae2064cb6badda81069c59ac36990e010da65380419e723e1b97e9a64cb1b05ef81a3c0019197fb06a859ed806a941ba71ed481aad0f80fb341abd070e419a9068851942594c2011ded83d98ea10a81a74b41b069d32c6c13f3064a41a3763f842b10b04b537420a0407527f4069e99d01ba01e644b0f4181ab6070c819fa43e43d4a40b53aa43306dd1dd90d41e8406998fd8196876206c801a38532710b04021c40c1001c3f381a7b68f0648d8e41b7d1e306dfd02347af36e3f3182db69fad2c1) (cond (Nat.blt j 20) 0x45c41aa560187506ccc18b1061c41af72c25cc42010f206ee1d8035fa404a45327510a04006ce01b6a0b70ac066801aa2695061c81b3006fe898019a6073d4a4b7060b1ed81b7a00b85360449a146d02c1097510804006e901b3406d982cc2a01bf623c0a70a116a065f1644186e06cb0c42106f883addb84ac1bf80a9660269068d9bb81bea62a831a04186b0708c2891069f41a3f0668418bf061a41aef1bd73596cb83a05ff03aa0c6d02c1061843658820110025d9441263463527310a043fc1ba2001b2d0ac0a1061941bfd0a007c14b06fbcf28186706c9418a3235637068d659710ec196db85a04cee14ed06c1001b290a807d06fac8c41bed07e2d8d48f81a2b6e3065dc1ce67fb18186306c84183f06b94fd46ddcade9402e1cd41001b270a607b06fa48bc9065d41ce47f9601e81d0037299810c186006bf98c81a3206b98183c06b89807608fc9085ca019f6001b250a407906f9c8b41e01c83f01ae56a31c197307389fdc02ea10c1060f81afc06fa01e58c019bc068c0183c06fd01cc1bba0dc9628043c5a9c38c1f51e367b29a8107d00dc95206572d0a8106ef9fb849048d1fdfd01981b620ef001a3f07e0736d33066100c1a3b068de9b2e1281634064e1076e00e060cd26fb061fe9b2d4e8106ae1ac81b2a4af4e24711bc3ba06ee9fa88cd9f91f01a6647b532b40b040 0x4196bfedb549050ec1b28001b7b1c1b777e9061a54a018ef00cb985041c660edca98052ec1b311be16996a652a041868070a81bb67e800b8753041965cadb76a050d4192606c8000c1cb5000003f0400ee080073c01b6e0e2070c81c300629038c9d81b7c063e81c06073b01ac7dc19bc67a1c3e018a80085413041d2a069e4a8818ef0639c1b65060fc1a6f47b063841bed26a10036e9801065912d45ccbdccb85841c2a060e81be63a31bd0781600754a407616786cb53a05fa4006da81bba0e90be070b09c81c2e0bf06c67627f069b1c9019b80749c183c067062901b621f3063d802a1518100ba5410418ea069d0187e06dd802a6144106c8c1e01841ab1066bdf43406ff41bf50fe77f070947060d41f01b09fa98ad06c12257e4a6cb85a04369882010985328044ce14ed02c1762061a8006ec41b610e00b56c19a906378187b06ce5942e06fbc3e01bf706aac1c232690b40ae7019af073f8183306ab418ed1381771ddec594e4b619a65cb83a041bbe112fc1834532840b041ba10cb8538044b4918006cf42f02c5f68187706cd42581bbb06ffc99419ab073e8182f292c82dc18e90b00aa13406695506fcc306a9c18b3061cc1af95fd4c4b0814006cf01b780bb0b006ff8991e066a81cf9060b894b10b61b20af0a9133070802c59a09c41a3e6f606691406fc8a063a18aa14681)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1066065a01d01b76072d81d7b0785391aa67a71d782c5f062c01c70001bbd06906ee419314ff06f9c1cb1074bc02e9d1c100ba4130654a906c1060a018a406107298188911106da81b72075dc206dd860c19725858c1aba327367071905b5fb01c6c1a43691a516e06fe19d9ef018aa535001bb5064b53ec1b71074a41af1063cd78dda54d419a31a506fdc18a9001bb406ee01901ba2064b1f07290180700dca63053e41b6f060941d74075f01b7300eca64043b298a0100ca97104196ca7cb42a04672f070ec6c85fc59818a37e506fc41c6517e17d001bb2781801bae064999071f9a4f406d881820062801d24075bcf7a22d1a0977fb6dd24106cf51c10f45071ac187b0709c7f8032e19014ae53b06ac81ab06ae67e1aa57733b3ee1a811ae0ec652804006ea41bad65b064854071e554ef06cf41bb77e136bb87d32b055dc2e81a7006ab08ca6ed3b055c8006e9818fe4ec06ed1fe149c32994201061cc18b70718c4f1ef4006ea01ba406e8818fc4ea06ce0f071d01cf806b8299750ec15237a906aa41aa716c67f56eec8fd4b07b2ff52c106dcc598006e91006e8018f84e606eb8b071c0c064b9a06cf1fc81872071f01d6153107180a065f078c6793fc5c19825d6d0ec100b87550614ad06c107496a852a041872070c80073fcd06dec1cf100b754105fb0186e7f806ef29b6d4e81 0x1077ac1cb04e67fc060900255090106be518d40778917af5ac076f81b3306cbc02e10441a95d84b0488818ab1c1bbfba7d84b06e9fe12c106e957a7b6fe12c10ed9658065b6d0a810028c1de00728c02d9090173e0778402d8c901072952ecde5cc419233fe2f60ecb658043b6d960153bb6da43a072fb6a681edaf84b04006fa41ec1bbf06f843981a3b064bffb6e1241062c01bb006df01b783a5cb8ed4b053841aed001bea06f981d81c68076bc1d3c074e81cbe064f818383c183e07152c062e0183c072d81bf406e881b7a072654061141ca6072915de59690ac165a842a05ff9fa85ec2f469c18f6061801c7a2f017e96cb42a05e941ae906b9dafc18d6b8006f881be6072074064e81b41cb206e550754a01b7e074d8183a17e06bf8183409be8ed95881c78254e418b6181c245ee066c0006f841c41be506ff41cc193906c072c495ac060cc18af06d50f7149c1b7d072e41d37281af1074d41afd076883205c4de9584a81f9c6c88a4bd5af51c82e85e41c37071dc1ae70b47a3b87d43b042b98882c03001d6306efc1be306f07148193706a072bc1ac196d52506dec1831062c41d3317b074d419818b3062a4183d070842889a419b1066b46b92ad4d18857ac1c75068fedb409041b7c0eda6280428e9f6d4e811aa0a7065e0290329cca01001bbe06a06ee8193252006fa01941caa) (cond (Nat.blt j 24) 0x58eccfc006eb1c917fc18660eca95804032a5481219b9c803fb2d6013a70b96438058b0ce725bb52c1339b5c963a042d4c8201001936064c98a01d22074812b81a7c5f74b0071b83b2e56016696f94a0763b9ec86a0400f3072ed7890ec1a6f00cba67041d646f46e4068d819aa06b8018a8060a03ad94a01436fed4109041b6273e72ebaec86a07aff21a8106fa000ed06cec1d81c33074a41c6906fbc1bed397b96ecec92953d41cf92c1beb6e74eb066b46064a41cb50d4f4ab97ab2e3f52c106cf806b1cbed86a054881b3e06cf1d81c9b2ffa1a81003a01e2b06dd81da606cd8eb41c41c2e06ac01bbc169fed741907b2ff62c13fa060a97fd4901ae6caed76a049c49da992d06c132401306dc41b6f0e306c0709c1a803b6e1411ae2a306689ae1ae8fe94c89cc02d904c1063f4c845881bb134a001b6c0be0e006fd81c3c069070901d60077bc1df706da01b64075d0606ef9b2091c1d712836d082012c1ceb12e23a742b80b043b725601063f50a8fc174ea5ff96db43a058001d7706fc546b5060dd38c00ba06d981d6e67806306ff81de957fb6e0241edbf87b0436d0420165db43a0436dd0e012300ed65280418f0003072dc400965260400af0739c2ac1ced001ded072d002590901077b93a4400a9655041c2a069881962062c17881b3606ccaa5b612c12c006b801bfa0ac (cond (Nat.blt j 25) 0x15b20e30819a2065f96f81d6e0e54fa0e74ec0e6297f9d80006fbc1ea406fb4585cdd1e42841c7f0658d2f078819314756336fb5fd73f3b624bbc18a9426066b4e87fb6042415bcb63d81b0400ae06fb04f81bea73447607e0726f65b9071f003fb6141435737066fc1af106fcc1bab0e60728c1d7d47c62b06b5210bf0be181e684b8064b41b23fed8419049998bb2e7a1ec1b6d843a057d96d9ce0de83b6e56013fe300136065e0197456507591cd13c01f18e4032a5401001ce00a613607280183a06a06ba90b82901ba42340bf071f01d76077c819f606ef95a5b811d58903b69960100dba6704188b061aa1d750ec1725098c080b40619400a206f8139f2a75dac1077b41bb90ba071dc1d71078f01af9070941aff23b143735b9c875a05763036f63137051a6a2061916001fdb63895b843a05a80fcce36e40007d63f66972166a636359fc0065b0196863e074e1c8256d8ca815c007a12a067a9ad01de606ec82cc1daa422066b03b6dda01075b41aab071bc1d690769c1b7d06dec7181969065954073dd8ec1d3577bdc86219041868062ca56e18a81071fc1c7d67b6ad4b2ec7fd4b06e7b1da81004901e6706ec81d01de006dd803f6114106ddc19e36ad06eac1ab70609c2b01c690758c1bf71a406bc50ddc94ac52e066233e800b965405c998ad9d03b299601dca63190772990641 0x59e9d800060f43f5a9c1d65001cf81a406ce17ec1d2c066c1a8c1db2074981ea6070b01c28084a51060f03f1a981d640068c3cc6841cf7070c41c2f7794bb079f4186106cdd7e81d2b066bda881db173f00ca962043b725a014790688c1def0edb9680419a2b9da43a06df690e81099c019b2738537003b45f41cf106cc57d019ad074c41a31061fc197f475067fc1c3346d6274690cb97580419be060b99e832d4ca01b5da43a043b6d4a0152b731a054ae50681065ae506a02c167b67c005d43073f41cf3071fc1c7d063cc1b29068a419f70659419774b4066d41bfd06fe41e3106094182d76b4f20eda968057c03d83e43dc0073f41ce10e31732710fc072dc1cb907a8901be36a070bc1b330689c3e81bf1079f81daf073bc1ca9071d41c7147a066ccde7fb2e12410fa0e06ab06f996e85068c8357a5b43234a2caed86a041d7d5a9066b41d37003801cfa17006f909b9e074d018a0073b01e7b37d063915bc1bac4711e1cf506c12760a0002f85b81ca406dcae9f50ac106f856d4187d079e019ad073a5d95d9cbf95b15d402994c4146d06382e9750ec146b06684ffc29cc820165a732a04029cc80100a7522049b8fa55d41e14a8c4281ba3d41b0400b4061a02c81e0f76473c0d8c8700ca6540400b206fb8589be96f5ce01af6065910e819e406fe01bb006fa81be67f24bf0e4)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x418796230719c1c3d3aa33c060ac6bc6c0007a061e18881c66070f8ea4183a336001d3d139071c4193f6fa6b66e76fc07ba418ed06cb41e37073cddcdbc43b2e5a0106af1ba1ba41da86ea6eb06a981aa20eca96805bb1ce5bb7f6104241001d391e513507bf802a10901076f01c6c063999999c5bd4606a93fb6086417bb0c19ff6e66b20768dac5ac018e7073b41c1deea761d6816726ba004c41a21077bc1deb6e0ca5d82b053fc2a40074a41c6d1bf12f0719c19ff5f2069a41a7f06faffb6102410a37b636a07ae8400dca5304207bf81deb0a66bc4fc001d30074984b01c6a1bc5ef069f1ed0da01eb8feda5490419fb36c7b163706995bb1cd419f76be6aa075edaa5af07062fd3f5bbc999aa01dbf67e53a840a0419fc1ea67fb6da53a041d6906bd41cff06ac69ae14e812fe00ba622041a390edb628040073fc1d29071846d41a3f6e60679c18b75e806aac1a750788c1d37072fc1cbd07adddb41a376305bfb69d241115b4fb9d853a06e769d681067a98fd8d00073ec6c41a3b062cd7901a7176b06a95a95ac419f3004801aac003fc1cfb375001c3c0fe074886b8b06d898941d36066e9ab41dbc074c01eb04a6068c01dfc3de913981ea80698818b00719002a600c106394186bb95d84b04a219feda419054ae90681065e120cb320806d7610e81394ca602c1067a432e54e01 0x106fdc1a77cb6ed4b0418a000eca9405db83b259601fecb41904196f3613a466d6f666e33a078bc02d040c1db872190419b7078f41a6d6a10671f607aa5f06172e008c01d7e086e41b70359841d2e001d6d075d41d731b716e0728c1d2d0fd06cf48001d7c17e22e341ae2074e01d64062d01bee279069b81aee00ed845041ca1070c4036d08c1201a6819be4183a7240c6d41d701b3074a8182606ce98ac552a0e6528078c13818a94c6810e1008a81f6d1c036d04c10749c4e81b3753d0a75328056994900177076c489c1c7b064dc18ad0728c1abb074c41d3d06f9c1ce33250b3965a83b050b033bc074901e2a0b9008945d41ab90768418ab078cc1e317240669d6f42c41977fedb419046a83f0036e1c410088820e7780075d5cc81ca9069846078bc1e2d7205b90ad73672200b7412041df2075f0182c009650205ea41a790ecb768041cec00cb745040075c01b81f3f16c074e9cb5e072901a3c068e01de4502a01a3653b6ea73107cb58d83a1baccc802594881077fc037299c100a6320041db91276fa078d41cfb073e58dc4bd4b402cc40c166807398ee4032e1141074f4e7300eca32804c079b86c65d43b05bc86ebb3f61a81ecfdb6a041837425071af2b6d0e81001d3b1f100da847041eb00718819a200fd74507fb6c4241ecfd76a041ceb1b200dba4704cf41c68001db3) (cond (Nat.blt j 29) 0x1001dbd0778478c9cc1db7076e40194c8c10a3073981c7600d842304688036104c100da413041aa7069ccb2ba074ac1b23547d81eab076941d710cba53805aa1cc41d6c06df03f6e97506c1079c5e985076ac186706d8d9b2eb614e813a867a751840b04ca944281009a41e39067fc1d7f06ddcb875d41b041b66007651104e8c68c3299460166506ed000b7076e46d49941b7f776069dc1e2f7a41818677a10c1e210f207f722a9d853a041e6406ce819e407689fb9db01b787b6002d46cc98c1b7d061951fc1bad0659d6942e594e010799818667271f4220a6d853a041b37075fdfac1b7576a7b3006c09801b38075a81d625a207991c9419f663f0a93f1060e01b7400d8753045e81b3d77817b001f3023e141aa0073981a7e5256e4097410805c803064fc2a10420177073012107aa81d6606bd9f981d401ab0ac06fec1aef069cc1d65433001d761aa07df48e81da864a941bfa06bb818e0076d81d70075901d3c341d782c1dfe061a1c9c3981a745c1d380c1da00641e2074a01cae070f95b8196a6a267836133c066b1afe1cf50ac1006a01da623807ded7062f81aec07588a8c1d6e074e8b2418667250e4541d36669401a72076d02072b05a479d5b019aa676001da51a7237077d56062f41aeb07584a881d6d074e4a2018657240e3501d3506b9d9a01dfb072cc1db3079cc1f21 0x41d3f060be9b610e817a21a00088c1dfd2b12b313f347e41db10b007d9002dd0401fedb719047076ec19b50779c1e2d06bc41f6d062a51881fec07bcc1b7f06597fb6e064107cc8dec1a6e074d07ed0841f640edc65804186dc6db43a047ec1aea07ae97ee5718ca812271f17ef5e02296ba1f2001df61fc18036a10c1076d419af077841f670628c1aeb07fb1a281aed462461065cc1eaf0c1df1064fc19a50669d18daab29f612c16ab00aa47e4307dac406f94036e1041060881db423a065a9aa56945001df50f81f72a706b9c3a41db306e07fa01ae9078dc1a8506db48c2e1d4864127706f99ce802d04141073bdad81daf0768d1f48d9afc192d064bc1ea95a20778c187dca7db4b041b7a4356a5064236001dbf0f41f306606a06b941e3306b8c0194c84107f8c3901dae00da971041f6106afc1f210779c1de500db84704e6fd07400edb450418f30ed7538041dbc075f00365d5c100d87570761d4864106ebc1ce10738c1e2720197d76f18182507e06dfc56b51ed96b752a051c81f7c0b3dca9549041b330b35617eb079e5e8402d9490106ef000e91e706adc606ae41e2706ec418794b306f841e7b078cc197b58187b7a07e9076948d41ba16786fa06cbc006db81ab607ac81dac076801d7806e906c55d15cdebc1e7aca7ed4b04183f6764266740be001de22bf06ca07f01d76)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41af80ad7bd25e801df81402f96c19e16f90c19f5061cc19ad073a41e3f00be01ca2103b698e0100bd81da2601dec077981e3a23f23e262471001da10798c994bd554b007fed1b81dbfdca7109041955c01e38074991d1eddde8e981cec07a8800668ee97612c1073e82951bc1af253a420a041b3b076f40260075f81d7c063a11f002e991410c1e256f35f300a7432040348f4bb41d793c1e2b1b2074ec18e376c066cc18e54a45e50768c1ca1062941b6f06afdda03b6d8e016676b277206ba9ebc014ba43b71da010052390739c0181e2800507d840188d81ca600610021cc441005135072c40101feb00307fb00081ff5001e2913122f2bf06bfd907ded5065e418b5256dc18e1065bc1b6107ccc6dc197f0c1b9e06c85cf84c909c19a50678c197512a47562b741a041ee2001e2722d2bd12f5c19771c18bf07cc56d41b3f1b5065b5307de427aa130067840078b08b01e2a075a01df82bc581f7818187473700a9747041c6f06af5dbc196f5b306cf4196b075c418b1077e4036610c116663700b841205ca5ca01af506ccc1ee553516467117a00b9410059881a6c1a0077c818b6761774001e210759489d107dcc18af46307ecf297612c1301de0066e82079981af87a3101dfc07de01d607ea7a417f7a5008941dff2b53cb076fc19b906bd41f71062b5198a7a20c1dfb07ddc1bf1 0x1073981bb47a906c886cc1b60060902079c018ec1f71ad1a7001ea52a106c331073101a350a0c41e3b07395ea01b3f07af42e45ac1eb906cf41d7f07df55b41b2306fc41cf90789418bb0628dedc18390b63208041c7400b653404006c32e079f01c01d7c07ab03b4f981934064c8e07fb01d3e06fb81cf6268241e2c73f074881e741444e51c37f106cb12b81ce2dba7419041e63001e7a32c06e06a27c06b075e81eaa064c8c073d01fea2661c1e2a73d074801e720c24e307881ec81d2206bf81ebc077d8ef8efc027b071d43567001b0a077f81d783e2075b01d247ed7b00099418fb061881e2b264009e01c72071d83b298e01727061e418b1060c00079c01a0c981ea6276061181be673907f909801ab6073b81d36075d0ec4efbb6ff62c113800edb75041e68067b81b6a06b9048419ae07ad01d70532740b04ecc02dd95417e53b12ff3ae4b93019ae001841daf079bdc321271075bceb0ee41e3f063e47992b52e01ffd067a52066c41e3724847a072ac1aaf078b419e311f90eb43077fca072134078074be9f6e12814b83af3b00019af078d49e0d001dac75e2fe589b81e3c1e3141ca8078a819e0077a0ec55e81d6c063d92d4f066b864aa07fe9e914ca042c13af00a8530052d02bc1cf6e9506411c1df9001da826a68be81e381bf075a018f24b12c19aa092981ff606be81aec) (cond (Nat.blt j 33) 0x1064bc1830065cc8f656e98e8163906fa16d109ed93606c123400b882b82c87902b4dc01ee6061077f82d028b537207ac08dc037210c1fed831904192c74e4b2766060f41a680a1c01a74069981df207ef81e7a079e07c01e2607490192806fcb257612c17e606cfc1b617ea1f06f806185baae5760ec1064a1a88015040810b951080432e50e016e9009531104422b06ed8ca604281b9d843a05c840b94d81b06e4f606c1329410a05bf400a32b30790a53634019397bf064ed3d01ea1228341ea9301de706ebc8901e2d078a71d3606c106d90406af95dc900ca741041e77079d41e6d00cba43041be22e56bd2e22e3001fccfcabc28428a2301e7d224064dd3c019357bb201bab078a41b61241ea5078948807ac3e8307aec1e752a5295d01e3d0065311041ab806977c672001f41ebd2ad07b077a41fccf4029d9441079e88858d0193e063d019ec06ef9c81edc02e904812bda74d81b04af43b69d6011af001e01ccaa0ce02079f81cf24234f91ff6302ba06ee8007933707207fe41d270778418b10a40609488c0078079b15ae98ee06c106ac5cf400740c1bc1d8cd01e721f95f9060c9fdd9cc1dbe07fd81e78081eb0079a89e81aae078c95a42940073333075076fc1e711f80739c19e306cd41b235a8060941ab17ef063b4006d07a981d01dbe332072142832068d81fa0078f01e3a (cond (Nat.blt j 34) 0x107807e9406c3e01e68502a43d4ca8e6819bc76f06590af04062a018a7063b428b806af81cfe00964130418e1dca941904192a1f20110f25c30f556e2b76f6064a418e90638019bb002942403c418b4061e5bd4007dcdb0a43c3c03cd655e060077c5bd01f3d066ec367a2bf062dad721ce8107cc0ae0193e06498ae800ee07c843d43cc3c8c8cb0f107984289335150507ac5f901da707be41d6d79bc81f3b062841c275f3466079f57c82e590a01066d827ba7672a4064f000a00ec2c3bc1eff0f344e078fc307abdf881da507bddc6f007ce419b7077cc2a76e99064153c00f3af3890ea0ee07e070c42ac7881f2907bcc18b0871b10b059cc1c2200207d8401c1e2c0090a3b9afc02c1ef47bd00b07d9c01d9084100b078bc02c900d974704024398e90af80243941e770080e406cc801c38c1d690063a0071800141daf00407f9800c28390020a0e802eb078a41a82e82f4dec1eb9065cd49ca18506ff42981ef50c1af506bdd981b9c1bef5bb42e3ff23c07986993606c107b809981d6a063d0007cdc1a02ecde42e0306fec1ead07bcc80076321041eb65ad0e907af01d68076d818f206ba81ea463d7c1bec23942b002dc1e250788c2e41982d8ddc600653220428b5065b1ab81eb423b079d0af01970078b01d2a064b81a2606406de01b6606dd1fc5bcc1efe061a1bc4be258aa06c1 0x400834c00c64000d8002440081f260024c00970022000930020c1f694c28e738710c00180288cf400a1065cc0139ecfdb8a040541ecce804cdb4fe803e9b6d0e81001941c6200e3f91f6004ebf6dd0641004e01dea00d1f6e98c641001c8fcc89804c192b0052f101c5a100345fdc008194ae80184a019c18bb005278005101ded0040c1dea0047d5dc0102dc18b5004741825005121060063e80104801ae90040ff7818e500507b940101eec00307cf40081ffc003f4180b643e9532f067841969063ec26fe062b55b492e001f07cb03f940f9782b5232e25c1428eb0954108041871075dc1967062a818f073b06b841abb074847d818e5072c4192f062f47dc0254c4c11772a4c641))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
