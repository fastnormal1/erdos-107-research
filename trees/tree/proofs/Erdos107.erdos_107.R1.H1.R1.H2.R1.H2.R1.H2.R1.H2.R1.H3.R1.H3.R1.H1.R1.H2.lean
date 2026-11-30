import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,true)],[(3021,true)],[(1691,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x113009876080400e112e098750804012c09874080400b309864080400ba098540804012909654080400f9124098730804012506543080400b209852080400f009832080400fc09871080400fd06541080400b400fdcb40400b200edcb40400b000edcb20400ae00edcb00400ac00dcba60400aa00dcb920407c036ea48101d00dba900400a400dcb860400a200dcb840400a000dcb820400b000dba840400ae00dba820400ac00cba8004034036a614100b00ca9850400a600ba87604007200dcb6204007500db96104007300cb96104008f001c000001bc100ba96204007a00ba86604007800ba86404007600ba8620403c0366180100d06500b98640402c02a6190100b00d9764040240325d9010077402e5d90100600b8760040101e00261d90100000003c1075009876204006100ba8560407c02ea15010000001fc106e00987540403402e595c100b00b96550402402e594c100000033c100dcb42040063009874404000000df0402e591c1001840259510101f0096542040740219500101b00765400401002ea0d010000002fc100ba832040180321cc810043c0261cd010000002bc100874350403401950d8100b00654340402401950c810040098726040000001f040261c90100000017c100654240402801cc8441008005321304018014c84410040043213040000009f04010c8441 0x401fe0dcb9480401fc0dcb84804022c0dba8480401f80dcb7480401f60dcb6480402260ba86480401f20dcb5480401a70ba95480402200ba8548040087e401e222f09875480402300ed654804022e0ec654804022c0dc654804022a0eb65480402280db65480402260ca65480402240ba65480402220d965480402200c965480401fe1a409865480401fc1a508765480401b30dcb8380401e30dba8380401af0dcb7380401e60ed87380401e40dc87380401e20db87380401e01b90ba87380401be1e90e987380401bc1e70d987380401ba1e50c9873804017f0dcb6380401af0ba863804016b1bf09876380401300ba95380401a90ba853804016c1b909875380401a50ba84380401b5098743804013c098643804016309854380401b20b654380401b009654380401790dba8280401650dcb6280401331a709876280401610dcb5280401710ba85280401341a1098752804013b0dcb42804017d0987428040124098642804012b098542804017a0b6542804017809654280400e60ba932804013f0ba832804016416f09873280400f609863280400fd098532804016c06543280401350dba8180400f116509876180401310ba85180400f416109875180400f10985418040160096541804008580012f13a09873180400ea098531804013906543180400bd09862180400e409852180400bc) (cond (Nat.blt j 3) 0x100e932d0c864100e8be90c864100e83290c864100dfaa10c864100df3dd0c864100deb9d0c864100de31d0c864100ddadd0c864100dd29d0c864100dc84d5d90c864100dc04d1d50c864100387f2e9c241002ffb2e9c241005cbfaa1c241005c3f2a1c241005bbb2a1c241005b372a1c2410089ffb1d424100897b71d42410088ffa9d424100483f9d50241003fbb1d50241003f3a9d5024100897fb5cc2410088ffb1cc24100887b71cc241007ff729cc241007f42872e9cc241006c3f9cc8241006bbf5cc8241006b329cc8241001e7f2e84241001dfb2e84241001d72e9c4241004a3ea1c42410049baa1c4241004932a1c4241001b72e904241006c7f9cc4241006bbb5c84241006b03f2a1c84241005931d484241002d1d508424100bbb2cc8424100bb05c3dcc8424100ba85bb9cc8424100ba05b35cc8424100b985ab1cc8424100b905a2dcc8424100b8859a9cc8424100b803e9d4c84241009b03fb72e01009a83f72e601009a03b72e601009983f72e201009903b72e201009d03faea201009c83f6ea201009c03b6ea201009b88f0372ea201008e83f72da01008e03b72da01008d8372e1a01009983eea1a01009903aea1a010098836ea1a01008b8372dda01008b0372e56010078436ea5601008a0372e1601008e03aea1601008d836ea160100888372dd601008803b72d201 (cond (Nat.blt j 4) 0x100aebb2a1c64100ae372a1c64100a9b72194641007fff2e90641007f7b2e90641007ef2e9d0641007e72e950641009a3f1d50641007d7b2e8c641009ea9d94c64100cdbfb1c864100cd3b71c864100ccbb2dc864100cc3fa9c864100cbb729c864100cb079f2e9c864100cabb21c864100ca32e1c864100c989dbea1c864100c909d32a1c864100adbf9d88641006ef2e94864100ae3f1d4864100adb2dd4864100ad3e9d4864100acba9d4864100ac329d48641008d2a1948641008d29d948641007f3dd508641007eb9d508641007e31d508641007da9d508641010c3fb0c8641010bbf70c8641010b3b70c8641010abfa8c8641010a3f68c86410109bf28c864101093b28c86410108b728c8641010805cf2e8c864100ffb2e0c864100ff32a0c864100fe89fbf9cc864100fe09f3b5cc864100fd89ebf1cc864100fd09e3b1cc864100fc89db71cc864100fc09d32dcc864100fb89cbe9cc864100fb09c3a9cc864100fa89bb69cc864100fa09b329cc864100f9b618c864100f92a18c864100f887db1d8c864100f807d29d8c864100efb2d4c864100ef3294c864100eeaa54c864100ee3614c864100edaa14c864100ed07bbdd4c864100ec87b39d4c864100ec07ab5d4c864100eb87a31d4c864100eb079add4c864100ea87929d4c864100ea0689d94c864100e9bf10c8641 0x1017a14cb1c6c1017990cb1c6c1010d9d4b106c101789199ccb106c1011e21cae86c1010c1d4ae86c1016f1181ccae86c1016e98cae86c1016e18cadc6c100eba1969c6c100ef21d29c6c1011a8eea1ca9c6c1016c20ca9c6c1016b98ca9c6c1016b14ca9c6c1016a90ca9c6c100ec21d2906c1016990a9cca906c100da1d528c6c101688ca9d0681015c90a61c681015c15f8ca61c681015f0ca59468100dc994e1c6c100dc194a1c6c1015d98ca1c6c1015d14ca1c6c1015c90ca1c6c1015c0ea94c9d06c10158d5b8c995068100fc1ccb282c100af6e87282c1015a0c871c2c100ca9d530c2c100adee93042c100c99d53042c100f91ccb042c10108dd729c28101085d708428100ef9ccac42c1014e0c869c2c100ee9cca902c100be1d52882c100bd9d52842c100ed1cca842c1011ca5a9c4281014b0c861c2c100d914c9c42c100eb0c9d0428100cd3fb726241009dffb2e9e4100cabfb6a1e4100ca3fb2a1e4100c9bf72a1e4100c93b72a1e41009b7f2e99641012afb6e59641009a7f2e9d2410099fb2e9d24100bab2e194e4100ba32a194e4100ba3a9d94e4100abff9d90e41008f72e950e4100ab3f9d50e4100aabf1d50e4100aa371d50e4100a9b2dd50e41010932a590a4100a87e9d90a41008bff2e9c641008b7b2e9c64100b83faa1c64100afbb6a1c64100af3f2a1c641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101bcdac65ad95281011bf2ebdcec1011b72eb9cec1012edd9370ec1012e9d5370ec1013b219768ec101a821772ce8101491db6e8e8101ad65761ce810139219728ec1012b9d5328ec1019eee5b1cec1010e6e971cec1012f21971cec1010d6e931cec1010cee9710ec1013e1d729ce8101a8e5721ce8101a859721ce81019fed321ce81019f59321ce81012b2196e8ec1011d9d52e8ec1012a2196dcec1019b99865aea0e81019b256ea0e81019aa52ea0e81018ee5ae9ce81019b656e1ce81019ad96e1ce81019a652e1ce810199d92e1ce810199552e1ce81018be5ae94e81018b65ae14e81018ae5ae90e81018a65ae10e81011b21969cec1018e59919661ce81018dd9899261ce81018d59815261ce810119219768ac10118a1971cac1010b1d530cac1013a9cf29ca81010f2196dcac1018897d65aea0a810188256ea0a81017fa52ea0a81017f192ea0a81017b65ae9ca81017ae5ae94a81017a65ae14a810179e5ae90a81017965ad50a810178e5ae8ca81017865ae0ca81015c25969cac10108a1969cac1010c21d29cac1017e19661ca81017d99261ca81017d15261ca81017c94e61ca810109aa1f706c1011b9d4b706c100ef5d93286c1012c25cb286c1012ba1cb286c101199d4b286c1017c91d9ccb286c1017c14cb286c100fdaa1f1c6c100cfee8b1c6c1017aa8cb1c6c1 (cond (Nat.blt j 7) 0x767b2e28101e8ee7b6a281018fb67b2a28101fc18f367aea28101df6e772a281015ff2ebf9ec1018cb2a3f9ec1018c32a3f5ec1018bbaa3f1ec1018b36a3f1ec1018ab2a3b5ec1018a36a3b1ec101dd72e7a9ec101dcee7b71e8101dc6e7b69e8101dbee7729e8101ea76e7ddac101e9f6e79dac101e972e79dac101e8ee7b69a8101e86e7b29a8101dfee7b61a8101df6e7aa1a8101deee7b5da8101de6e7729a8101ddee7721a8101dd6e76a1a8101dcee771da8101dc6e72a1a8101dbee729da8101ce1db6e721da81014af2ebdd6c101da6e5bdd6c1016b3a1bdd6c1016aaa1bdd6c1016a321ba96c1014872eb9d6c10169361b9d6c10168b21b9d6c101682a1b9d6c101ce6e5b716c101ba2a5b716c1015eae1b716c1015e2a1b716c101cc6e5b5d6c101b82a5b5d6c1015cb21b5d6c1015c2e1b5d6c1015baa1b5d6c101c8a5b72d681015aa1b6e9681015a21b71d6810159a1b6dd68101bfee5b296c10158ae1b296c1012eee9b1d6c101be6e5b1d6c101aa2a5b1d6c1014eae1b1d6c1014e2a1b1d6c1014da1b29d68101b86e721d68101afedb21d68101af65b21d68101bd9ba65aea168101b9e5ae9d681014aa1ae9d68101ad5b8e5ae1d681012872ebdd2c1011ff2eb9d2c101ae21772d28101aeee5b1d2c1011e6e971d2c101b91ade5aea128101ad65ae9528101ace5ae15281 0x53c614ae86c185dca3a043f614a0101ca98cdfad8d58fc1951256c41ed3f43f71da0152e1c6905aa5bf7168100dca550490f96328043f729e01dbaec7b0548c98c072300c7535053d588d4ed8c5f8d8add99b06a4b50054321043f6e52010fedb9804fd0250842010fdb868040250c901db8ec7b0498006ba635060858958a41805fc5ed3b418277266b257144f9448cd2c1894dd4bc029d954100e76550448f7279dac1edca719043f72520133000a54350653294e81b9ca54a042e50ca01017ec3f47cc98dc4ebdc8ea7b040edca5390772b9d6c100a6533054813017e45bdfdda88a08d00a2ce17066a01bd1cb1ded4847955d499d00af4a30ed00dca3504ef8901bf9cc17bc03b729410feda68043fb6a2010feda98043f7296010fdca68043f72a20145fb99819dc032994410d14f73d41214791a99770ec10179c3a43fb1d60113c4ae060d9b9e9971cec15310965328042590ca014ed864c73b0771b9d6c10fdc868043f719201edc8719077239d6c132564c853a0406e86b06fa0c418546b01b9dabdbe44d83d8031d494100c75330403714d4100c732105198067ced9fc8b04067aed9fb8b040678ed9fa8b040676d9fec8a040672e9fdc8a040672d9feb8a04066ee9fdb8a04066ed9fcb8a04066cd9fea8a040668e9fca8a0407fcedfba8a0407a9db9ea8b0407a7b9edc8a040662)) (cond (Nat.blt j 9) 0x1d8fea7a0773fa9e810af85dc73a0407617757b728cb17d01ed1b99e8f89df4182526e5b22dde402e14c417233f74f331bd402194dc16ba3403a90d41c85ea3b072d7a8ec14c4bc8961add0e81068a74320904dcc182006a29595fc007e773977d7af00a753504c8d7ac1c91959c4ee5dd13edff09956a72e3a9ec16fa853ba1b04191ac41b81bced4fb53a616e90e816ea00ea87504029d514100a752305b18182b854ba3b05f9d4f0184daa192dcac1743721920112c122fea5219046ec0ea43109069d0c4241cb7ea4b0436dd0e0101fa08bc8d4bcda9c3fb1ca010690e3b8fec7a043c99f4dc56d43b54ddfa8181e1bda85dc3b05e07d0a1066dbfec7a0422a36d0c41b406b206567a2ee0bf5b26dc0648403b21d410f57e60fec7480403fb1c8122700cba770403b29d415734fd56b00fcb75053d83fb2a2010feca9804892176dce8100fecb6065b6dd681ca8531906a1710ec1ca85219059f83f659201065310805f47000fda840419084201dafec7a053e5e9a1529cec17e8ec43109071d0c4241ba7ec4b04369d0e0101de0c6612b50a6579006532404194842010653208043729ca010dca73804c00a752104fc7b29486411b40fecb98057ec03b2dd413626fd01e801f15bde903fb1ce0132a66a00fdb86043f6e16014216e9ce8100a7323057c0fa03fb29e01edba10907b7284241 (cond (Nat.blt j 10) 0x10701691018b467bda8e75b072a39d6c12a12c41c6009a85c73b041c090dca868050994c681862a71b04187d0dc8628049ef21b9d2c15ee6aa061f418ad0f9001a2269d8dce418ac062a83e3b6a14e4107600dca86041cc00658c1827060e5fdc19ff7620bc00edc770589c035d4d412a013962a1362b812000a965304ad4b9c19a712d063fc1d003729cc16ecedca709056944ffb729d241dcafe7b04036e9dc100a872304fac02a1c4c100a8743057ec18eb060c81836eb9cec100e743507b6dc4241dbae75b076db9d6c1736eb9d2c1060e1e9c02e988816002e1954100db860043fb61a012c00000bc172a4b2621a70b041872061c192e8ca813b80d96218042f214e9c2c1d85e73b065b615281060f50854c2c109642180400bd852a71b04ea802e14881096210804182b472d79d2c162b531a058ad50681853a71b061529c6c164b853a05fe4ae19a04e807f006584039d4d41cb6e75b05f90ff4183adb8e75b072e39d6c1062f5cae1ae90e8186ba53a0509d094183a060e019002e14cc1060a437215201cb5e73b072179cec176923916354ba32a0550adc6c107b47307e3a701bf1fedf8c182d0e22640ac27a33800cba73040329cd8127400cba3304029d4941497f0029cc8416e35b9060b02882836e3a9ec1451d028018ae72a0b06a07a70b13ae0dc852804e00db871045578 0x10628dfb803b2e94160581aac29818c18f80659c1a2f5271fc3eb427067841d0186c0731fb060ecad550a1c6c10b919520842811b5eca8219050f10e90d81830060a06c82efb2d94e412a5061918b76ff29a8126c01cbdead5a72a39cec1063d40062b01a72064a818f67b533d12f07567f67b1ab07632d32f2f52f717513c1ae1eb0740627c18fa18eb450aa007210305ec1eb9ea1df801d0c881170179061c01fcddc191c97b2dc42413640ba0018a80649cce469cca45c4cac4e1b063d802a14cc13a8b85c73b0419793fb16816a33d16914029cc4415b25ea33817462c00ca731054ec5e5d9d2ac5e03e43d83a45e84f03a83b83affa8c42410019213f754590595f85fec1975063c0ccd14b70aa0b0171064ec39c4e9bf55d6169d0e8130192413d064c818e111cb18c88f04ec2108420122546384ba52a044d861c0066a1edc3729c6011295ea4b232e067b81a110b00dca64805feca1f9144d90fd92e94a81132eca5209065b7296810190a9c6c12018b51c0431a70b079d0c42410ea32f0018f200a731504abc3b83b61ae9528112b542a71b0418b012cc85e74b0418bf6bc00197865aada8cc8729b9d6c12a60a257a0dca63805ead29d29428c18b800186b16a2ec7e22fc3223e07b85e2ecb87190403b2e1410bdecb8749050a41925663061b04bbb29c4241304a81bcfe252e14a81)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x106aa019397a42762240bc1c1a75069cd0b852632757623666cec820ea2e60ed22f06a16106c00192c063a81865060d4032e94c1069cc032a144107f00a8651050a88fc9c5cf89e08a0ea01aa4064d5e809c8a1b830ec036e99201062a43fc9c88a8cac00649c18f50f922606a88193377e27006a0fecb580541efb54c73b04ea802e95181068c42e90ca01062ece0feca48043fb296010feca68046be9531cec1266a64c73b04e9436e952012650ba642804187ddbfecaa04182272e56e642871b0499293214e811fcdc8f75b047f4beee531cec11f80019750a509ff41a48f82d91a400638c18f500edca0047cd70fecb8804de01a20062ac6f03fb2da0152706aa43901936069bc260842012c184a064fc8e42c14fad971cec1eda6539048d818760628c037299812ef70187e0db9548047c2e571cec14750953108047b36ffb1a81731979cec12a67b801bf54ec29418e60019650659819f4061fc1d8029c85410698418f273d22f27f0a600dca84050e128a1929cec122c09652180419210db8648044f9bdd3f4bfc1d837294e01dbfec8a041946a07841aa52e94a811e2001a28062b1fdc187c0b0527063a9cd41a3b0098546042610ca010668c03b2e8c12003b6e9c11802194cc10649c18b7009653405efdbb53cc0258c98107307484ba53a043801f41d8182f07806e0792f3001934 0x12d8c61c2c10cb6318040065d418e007d1795f0062b9ee97897e993294e8184ca53a0592e94e8194ba53a0419a10fec848041921009432604ef86d0a9070648b2faa1a810a7ea8f75b0429037190a01a64e73b0773fa9a81016b02e0ee90ad94681066e07d819b4124dcfea8a072fa99281ea6f75b04006689fb43fb2d20123e37e5a64e82bd061f16c2d3294e812a100b432404a882d0842012a2429651a049fc37250a0100196f065a418a8064f4031d8d4126d0e306ba4197a7e52b7061dc188c0bb0feca18041b41b88f87f01881f08d80329c44106e06f00ca87104fcad931cec106e069e418eb070064881bcad03f6d92012b02b106ca01870ca65219045060cfb71c424106e36eb6dc75a049a499e52d94a81001a216212b254d9c1b89940064c4300ca875059dc3f019ff001aab066ac187a06af0196d7b82aa06af829429818fb06694be84841f4192b3c02190dc12aa07dea8643905d883fb21a0100dc864042e80329ccc122c06185cddac418ec17d96dca3a04a864ba3b04a7776ef061e4a888f48fc606922306b064063b88ec036e1901dbfea8a041bffa8c8241c65ea3b0402fe1a9062b252e1ca8100193306f0f32ec232064fdea86bd0d89ec1f1dc1da03729d60136f0ec5ef096320804250c820173308ed4f95e63d001ba52e18e8106f22f00192d066b018eb22c0a2) (cond (Nat.blt j 14) 0x1061a4cec1a367a77a32fa47b4a72fb3fd064c419690dfb4f506065c438c2073065cc5062b52066881d550f933a062edabc07ec06db019fd061a0ce95904b90c0ce49b5ab81e47032fa9d681263065c94e000649c19ae065bc1a327a32f63f906595706690822d06da419fa06194cdcb4252e9ce8170196c0becbea76a041b440c1c5beffa9c424106aa00065e81b44883c4cc818b36a700197f06d9019f506180cc81b550ca642804cc03bda9418b1001920069941a66068fc1a3b066d419a722606d8819f3060f8cc01a2b12217600a751504029d85411b764ca73a04646d3ef0658c193bb6ca75a0652e9ca810cb95dc5dcc4c01a0bac19690658c18c1903a439c19773f9da810667ae0650018f91ff06cec19ec060dcca592e9ce81064f818e6062f018ba3275322d9729ce817c196e06338183b068999e4006c9c19ab063d9aa01b38067a4183432606ce8484488197926900dca750418731a92e71ab7b300a8703046b5ea1ae9ad81a78dcae73b04bbcb9372b9dac10731fa00cba6304196e00cb71304188eb0192e441a252ff4ee52a653a71b069979cec1063d32e39cec11c6e852b7062bd98d9bd9328ca811b3067ec3fb19201064c43a930658baa3dcec15802b594b832a053b17980065b0192f1fa067c81b291eb0fc0b5064c4193509642080479ea179cec1425310a0402d94c41 (cond (Nat.blt j 15) 0x1067bc03fb2941277065841af34c254c82012fb5b00095436056ad4e7fa994e41568067c419efdc9ea6b0419730dc954805ff25729ce8153d060b4182b364ec8fa7b050d09333165295c8b275001969067c1030031d954126e064e01bb70639018e262400ca73204add0d403b29c012ccbdb936fb1da8106b9c19e006de470628c3f42061a5b84bc01abf5a100196426a4be4b4b9ca75a052fc19e4d9ec86a0419a0065a03fb6520156d7f126c94db83a04006edc1a322ea4b90618c0068941aba324060f9ab94b97e8029cc041feca10907fb28c2416b94ff2e606ecc0069ac5d81a2d1dfd0d9d3f822f25a27e4264001a6a175068b0187718192106991fccd99eccc8cc94192900c732305ee93c03fb5d6017ed060dcd98aadff55c41b2d0658c193f066d8492ebfb1e81a65d73b0503392fd3e34210019f5064d019bb1700689cbc819240ae0ad7c8e88ec0329d98123b066c06064e423224252e324b1dfd40064c819f90679c8e08e48e85064e01a25061c01a3d069d41aac06dd89b01836062a1ab18f1eb818fe361270edca20904bec29d3ecbf429830a41272e1527129423b94ca2b04ca419ab73e3fa0bb0bf12b2f80669c4b03804b83884b45d403bf26a065b54ec05284aa33d060c80064b419ee23306880186b00a76350543fe2f6065a8be0700192b066c9b066a0c23106db419fe 0x41edd885d8006af01aa4068b81aee066f41d42902800329d58106c2e206bc41ad95f853a5364fe3650d6532804b90bd4be8192b06db4b9419a7061edb8dce4e90183f365feca419041fcb94032e90c1281b716ab6a90699bb2fe9ec1201a61067b10c0ba8dccbd41e0edb5ea3b04b8cbad3c4cc76dfa92c1b52ca1b0616dd0e8194db52a0418ed37d06ba8182f854c73b041ab9001a22066c41a780782eb061c41b69069881a01be700cba130654ae86c1065ecbb94b47c6e1f292c196db85a0436e14a01069dc3fb65a01852ca1b0418e4d9ec85a075bb2168106afc3fb592015e764d952a0436550a0132606084006691306ae5c2ab2ac06b50aa8197406abc1a2706894ecc1dcdac1ba6066a879870094322043a83061942b56f419fa13faa14e417780639819f01b736c06591c902e41ab1001a36068a019712bf195d419f8dcea86a0773a9da815b936e065adfecda40065f81a2506f88196e06884194e0615c1b019fb3ad4524c1ab358a94a98a901c419a41e0069c55e819b806e8019ff06aa4d103570142e54ca01014566065b0537536546600197b2a1060f5cec1d91b419b900032e1c414eb5a5066dc041589f065a0dc448c19ef0a20659018386f63dd5f6fb21a8162d5c19f206fcd6845b8a8ae1f286c1b82ca1b0436e1520194db82a046a0cf40067e41972289e49e9954b060))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1001b67064f81aff061a9ac8ee96a1314706ec8c99cb9dc18c079c006b91ab436e8ca012ff3f21461cc90ba018e276e06be4bab1d39cec106d80bb4b32a34e3cad8006b841b63064e96901afb401b76072e018666ae3b63fb6e952413efedba71907b6e9d24100fec7504ca9c42812fd2e1733062effb1c424176606bc7fb1d06412e16e9a42c71b041b37a85c74b04b8c03294d4167c3200eca868076fb2a2812f10db862804aa0057606bb402a150c106cd01a293c36e90e0106091690186206e89cf0193200a53200419af06cba1a9d0e8173800a741304006ab419f806ca41abf067a05f8bf8f00edca3051cc3b29ce010eca758052ac2d43fb6560106a3ab00a75310419bf3bc062876fb29e8100ba53504400b7535057b1b881ae30b296dba5a05db4ea00063c81a28368062b01af995db73a06536dce81061a00254c8811323b50019ea069c41a7f2f00b107a3819b8063b818e43b956453a4bc070b01abd06df01a28064a0eccfe89062b018200f30e50f0068c0688ed03bddb81a650e70742a342ba71a0403fb2141ec8f75b05c841ae84e106ab2d3214e8112f0db4328076faa1a81dbe864a0479c0069a419e22e8063994f01c2406ad419203f23b14b406dd0ead4f819e8b8ca75a0419f10638c19fb0a8dbea76a041a3b0e5068997b83a4adc1a018a06fa0085323041db2e1c4241 (cond (Nat.blt j 18) 0x509dadc1c314a3164069ec1c2706ca0206ec92b01b02bcd0638c006c842941962581ab423b06aa0197c5e223c1024ac2a006fc81ba12ed068a01820234248064a80069e41c25072f65b6e92812d99819f6001b2e06bf81ab1238065e56fc8e41bb20a2064fd3062cccc41cf727000a8211041c2c47e13f06a90fe518a1929cac146394dba2a041bec94dba3a05cdc192364a320a040294c8417f72c1bb6bb1d681001ba263913a067b418ef96dc75a047063a8843a001ba0078064d49062a5bc4fe428418b5136069ec1ab106be8aa84c53b056f04dc0314c9c1065b418e7063affb14864106e850db65bb16c1684af697b0ec194da52a04006bf41b79071064b836e9ce0106284bfc4b81a7306aa42f539538ea131cec15b412f063f819660638018e4ebafc7b041b7a3e6b85ec3b05bb92b0f88006ca81af806c064a4df56f4187d2fb073848e96ec4a81b7a06cc88182e53852fc1872a150641065e01be806cb402a1d04164f9c1b36fec410906a0b106c1001b2506cb41a2e0687f406fd11916dbb6a152412eb06dd019819233775b7061dc02a15141843a72b0437210e0100c854105d06edc4825b69d6812a700ca54704196520900ba434041ca000a8323041bb7141a61067060f56f41bbb775065ac19e906da01b2071cef69fb12c1772fec4309041b6862100a85310403f52ec2819b3 0x10672b95e42003b71cc10cd53f2aebf1d68106406690084db73a061371ce81edbfc7b0419a0001ae700cba55041a600e179abad4b1c6c1edfcb8a061a94ca8100b5325043b610a0184db53a04006d901b7406fc01abf00a7325041af606c8019ee06fd51841be5691a8dd81abc071a0f00fedc50403fb6d4127b00ecba1050bc50689cc9c40ed964805d910ec193032aebaf75b040074a41b3d06ae1406bc09dffb29964132306d89a06be419e70098435041ae26f071398ae81bbb32709842180422bc3247b74e403b2bdd6c1feca5390419ac84a532a04006ac01b6506af01ae806cec1ba5071b85dc2e508c197606a063a8183a368734074b90e8a9cf4240c406380da8637f141ced0ac1252c706dfc19ee2bc4c252817012650006abc1b641760b83bfb29d241368073ac1c6c06ae81974068063a1cc90e01ae6feca71904df048908108418bd00cb723041ba1364074a8a8e0a9d06810a71a152dcac106de419e82b6067d81a2406bb2e131cec15f50db842804aba10a9c6c1450a0006a985b42bc196c060060c01abe00dcba1041bb006eb02a6e171d2c1feca549053ecbc83e400ab065a1c062f01aa006ae83854a72b050901bac7c0072c41aac0a906599ae81c344a606cac1c3e0098544041ba606db84b019bd2ab00a8431057084f93e97b10065f92b4006aa429819635c18b7721)) (cond (Nat.blt j 20) 0x50881b750779c1a7b070b07076f939c1c30076d42b81cfb06fc01b3b446070a002e1d0c170bfedb7490418790074102041c6f06bb92ca14a906c118007794ff41b70077881a760709ea1508641076e13844ec2a01b35069c41a6d069a4a6bfedbf74b041ae20dba5380509018370ed8528041c696b885db43a041a3d001dbf3f70a306dd01a62076f01cf006f972e1d0641060ac2001bbf06cb81cba06d881b6406cd9cb93070de152dcec1071981c3a0c1abb0e90dba748047c01836062991981bf9381ae2061e018b440f001ca9071b01bbc06d95b072c52b05007541104021d0501061a41cb12c1c6006afe14e906c1001bf013a06c9c1ce706ef01cad00b87130576680ed8638041bb606ccc1b3f141a2b067fc3b614e0185db74a0402dd0d4167e12b064a8006c841cad06cec1c384ae432710b041bed36987dba4a061d3706c10649bfb7042410b9061a41877001d2fa95421906e150864132706facca01a3a001c2c06bec1d23071dc1dd29d1b819b90dba72805d06dedcd81af806c981b3206cf01cb8068a81c3147d070ec1c211a70054211041ab7065cc1a999d5d43b658a017c3b658201009862205cd0190c82011c18e706a8402e9c4c10073101041877fedb719051c41c27cb85319051a4e0ed854804006bb41aad06006597b6fdd6c1065a01c7806be81b30072b01a0d98186e (cond (Nat.blt j 21) 0x5cf5da7fb6dc24106d8036e94a0100ba70306176cca81521a70b041cea001c20072b01b7b06de41d250bf070981879073f41ba7066d5ffdc068e4b3b9077b81db83a70fe06eccce94942f490b4068cc19e36e10dba63804ce8187a072b430a03eb120071fd6aa192dcec1001ca920ed81deb076d41b76074881ba406ee83913e448876b46b6760fedc7090439d4cb1c2c1069c21b714e81edcf75b040072901b730c1caa50193f068c419ad3b1077981db037f06dfc1bb50aa6b30b30ed8648043b03f13cc0077f81c264360e2448082b81963064a4187542b176070f1bc41aa3001dfd1d0d41ba8077e81aae070fda077c53e81de8074b8306a983b479436e14e0143e0699c1afb4fa06e001dfb072b4506bb90cc2fce5e006e981df806ab01c3d601def4f8074b01c2106ec01c3900a7430044b5d172ba7fc4b0418418aa069d01cf207286e1710ec106bfc7813001df706ffc806fdca42f0bb06aa01d2806ff449036e9da0170036e9d0122a06bb81870068d9280bb81c7b070cd2c7b7f2a2810d71ba063b7f2904241001b6b0a2cb7fa4b041966069c11840077c01b630d0a02d01aa1074841bf606884183500cb87504307f0fc22406ba818e0001dee06d850982c81a7f06cfc1bf01419ff00cba75041ba40fa222069e01868062d01c2bfedb10905f874db1b041af2063900077a81bec 0x41bb0074f01dac2280f90bc0ed8628043d5fbc183b0bd081cf9073981e3906dfc193553206cf438c006ec01c690600739c1be806cc14cc30e100ed985041d6d23c070069b41bad5270be0e80bc0699ce3f106ed4006eb81d6c781ce506f981b2e53123b067a12d04a81d6e43c070fc1bac074e090ff0f21840c1ce33f006ca01a6652200fc8750475eb001cbd06eb02101baa074d870fd0f006ee019e6060c14d9c0738c1be406cb14bc1cb306d069a92c8fa81dff077a4ee01d6a06ab01aa66f86a83b21ae5ee1360b6194b44802f80072f01bab0c60fc075a5b073881be306cad4b88e01bb77e506c065dc1c363e9077f81de83b712e06ea4206aadbdc4c4ec56ecebc0072fd6e4fb14901a620e3001c2e072e81ba906e9c1d33103e83b41933641ce006f841b2952c073a81bb57e30678c1a81c343e7077f01de63b512c36806fac1baf0e6621065ec193d4fe0eb3690698419b30c4bd6e4eb41cae3fa0f5099fddc41aa30f9001d06e818aa5b7001cb8070f01ba5074c43e03ad0fd73e5077e81de43b30ad0ee528060c40075916072f41bbe06c994a48cc1bb27e0070c41b7406db81b68072ed6d4fa2e17dcec117476d1b7080089ac7e8192e5fc001b650e05e306b8dcd42b018f906084006e892072e41bba06c8949418c1a6006e801c2d0b3201b7006da81b64072dfb6fdcec11704f9))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41948bde901e2c070b01c3406e06b912533edbfa7b07b63e9ec10edb86806e3729e81dca5219041aad763b85ca3b041bf4061e3b73e9ec1edcfa8b05887fb728241fedca4907fb684241064f49ba14b686c1b8dc73a041ce400ed85404187806cc8f832ca0b041d2e54dc83a0401c18710edb73807b6e90641edbfcab04186c069ebf2908641264072f01b2b074a1536dce813072c0074801c60072901dad072881fc1d26060bdc1a9342a16981bbb06ad41aaf00a7543041af2069f04fcd066c9536e8e817e962f00dba54041c26301aaa220255984cd9254ca8156c0699c1cf20ed54280436d50a010bbedfb85a041bfcb8fca7a04f069bfb7f2d681b54ca3b040072941c79073d41bf0445f81bb00dba758041ae7073073e95e81a717bf06ff41aa107c0608c4d01aa300fa875058903b6552011f500953240425484201068c4029d8c41a6dba3a04036e9981070ddde81aa2075e81c6f5eb2af65db73a041be10ed6528072e3e9ec100ed76407b7f2da81edfca7a06d9728ec1068f4006f801c3f06cd1fb83081ce95e31a314798495df01b7c001ce406ecc1c6c0861418c1cea074065fc1b33070f8fc41e26077c0efc4d81bb106efc1d7106e841ab31241395e33b73b906249bcc38038800738c1bb20719c1c6b144062073a41bea06cc94d41cb9067b11a81cc1a703f0078941def3be 0x40074941de0075a41d31073dc1dec076841d6f2793f6072b01c7407191176476200a760504029d894136363d06b88cc95e17f01c3a06cc81b2e06dc81afa06e7b0075e41d6167d06ba818320ba060c18e0f903b71d601073983b721a013efb4c652a0403721c4100eb76407723e9ec1065101822c65da3b05ca7aff71a81140feda309041aea6f8ebfda7a043fae5201001d60074a01d72073d8a7bd5a156a57b06d955ac1c2d06c9c1aef3e7334060ed7a97ac3070e43b72a2017a4060001cb0073d01ce4074f81d70074995e41c2b06d8d5a15a41aed060e57a17a57a819bd066dc1d7457206c949a0f94196706bfc1c95fd4841847c189419b1063e419adfedc219057e05812b418f000ca54507f29486414029dab01d7396ed75a055f03fa592010758659370ac106ad56e80074dc1cff072a41d69073b41e60072f41c3806a078c81cb9061d1ec95e15855c95dc1b3c562070901afe06be01960075b40194c8815e25e006b949801d95a819af066d57859e45805f802619081061d00190c9815b606ac41d3c40036e18c14f6575075ad5b01cff2a1301c2c58827c531fa432090440738bb7f6e2810eefdba109041cbe0648c087dca4a053065cc1971d87fa4b057a54f97ac07c1b3b00ca405054a403284041ba4dc1b044b00072b93aee1b292c1cb85419041b35076b54901bbb001cbb) (cond (Nat.blt j 25) 0x50fdb8c1d2b6402bc3d3065bc7dc3b29da0137506c801afe3340b4074a498d76e1001d3807107adc189a1cae81e9a801bb50c20af102c00075dc1d37075c4e941b70070072d99fc1bb4083e01eb6072f81b6e2e10790ac158a83e9afc1d230f600182d062e5af80074d41d6f2b73a306db82c19f41bb21f22b838dc4196a23f4306bd00edb64054074800075cc1da5076f41d6d074cc2f99ec1bb03a106db1f5b606c07ac81cba06da8af41d42a02ed8981b346bb0f801c2b407b8c1d26060ec036dd90148962b674004210204259042010c1afc069e10ac2a82903b6e520177573d064ec7001d7706f919c81ebe11ad4cb0abdde03729da013270738c5073f10a194b286c1001d2a06ea41ba7119c81ce1775001d29060c81d7306f81ac81dab074ccaac1afe06be19c50e1fc84bddd029bfb72864142c5e4072fc193d073e064652d94e81064f90e193714e810688e1c7282c146c3e80ed642804e84306cf402a53a606cf01fbb7e9da8165dc73a041ced001c67071941c616a80618ce8d0901cf0001d2d074e4184a841a2000dc962057079f41ca5fedc879041e4bf9fb1da82d41ab607ae01da1075a41cb406cd81bb437142a6a642e061b818a4072f1fa83660071901c386a500f763504dfc4073b00073ec1aea00f765505dbfb73ddac1072e81ce93bc460061981c200b653280419f5 (cond (Nat.blt j 26) 0x102e729928142356e6e7001bfa06beb2a35d6c1068d41de0001de1075fcd501b32073a81cee07a981be0634061d01e250ba07bb81d7952907080193465ba73a0513aa7e9075c80372a0c1071881af606aa372a14e4106a8c1d6552c24700eca64041d6b0c2d4ff1b801cbc069e32a35cec10789000afebfca6a071975cec1778071d80069fd4ac03fb2d016ba0af3f601ebdeb5deceec1c67001db5201bb4628061a01de154ba73a041e770edb548041cbc073801f30063c82b01ee0075ac02594c0195ba73a041924dca653904036e550121ee1ed1ea1dd01a7407181e98ed00078881de0076a01e2c077e01d7c0a707bb41cf506e942c01ee72f03c1f6d30fa81e8ef0029c84415f0072c81baa06e984a19c0036a1d41ed9fa7b044959b41f3c0649002550c411232f70628c2fc380384706dbc5072dee5728ec10eb954805cede8ffb6886410648800e17e5771ce81065e807730bc5c18e9001da3101f622e57ae601cb073b73faac1065dc25f5070ac1ca733d665074c999018002e37ac072b96681976063081f60060a818344656e9074c5f001eaa072e4b881e41ead074e002a595c1072f81ebe069061388502f18329141bbc06eb018322f83bd0096536041ef9076a81d74073f41bf5066adb9d1b818e55aeb87ca0b054ca1c2c100af41d01eba065110501970741f4206090182e 0x40077fc1e31071a83f81c260a4070c1a9018e407eb01e3d072a1de9112b062e01db277b0ff078a470eda73804036a1c41074e09065b93944073ebfb61c641fdc8719041aea2d3f44941c2e060a00077b01e2c3003b729010edca98041c630f706ffc1f41c2967d062f41e3607285ceaa531cec1781fa4772123062c01daa7730f707180035d9541070ec1d310eba738041a70069e81e6da9c853a06a7614e8152eed8f75b07aff72a810fb06089ff81cb4864d73b040078841de1074a81d2e075d81d01c20674062d01f7c078b41c7876a0fa07cb81db91235ed06dc819ae061769074a01c38070d18acd0e8ed9f76b05e060a54f41871078f857b37affeda719053061b01a30068e9785b69cbd2ba53694e814ae0ed9428040077f01dea07a9c3d41bc1bfb66f062bc1f77078a01c73765074a5c7646818255391c1d71064ec65ee27f729c6410075101041ab7253ac2d0c82014e942d06ff03c6d3218e81441b31001df706a06fd99a818aa5dcfc1c2e07491506080186807bd03c01f720788c1c6e7605340eb8648041e3407c8c1daeca6d75b041b66066881cfc5ff070a01cfe075a81eb2068fb729c42410eb9328041a24068b96d425944201b9ca53a04037294c1dca51090772bdd6c1edaf75b043b6a5201203ae50a010e300eb9440650a946c1ebfdc8a043ad08601060d2d3218a81))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41ce77b839291585dd419e307af9707ad0031cc0c1075c01c6006bdbfb70c2417712a907085183b7f1da81077e59769ce81edafc7b0536f1068d01df25b9001e6a078a82f41c696bd063f41e7607385ec8847e76f07f9c02e551010aa077f5007ab43075a81cfe070f1db01bfc43bb9dc75a050f5da800799c2e81c666ba063e9ebc19ba385801f74077fdeb8276907cc81868061c01b32001e34079982e41c656b9063e5eb8196913f07dcc1dfe7ad079c81cbd111e9dac29c1dfa066e41eb434607aa93f10a453bcfec871907fb21c24142d3fc077ad6c9d9c1d3f06bfd2d01eac002d81c620a4077dc19b628313c07dc01dfb076e84061b1ea81b2e06ca81864dbeca6a043d402be461001eaa0b3070fc2841df2077d019b31da13907db41df8462070cc1c3106fede905138060f4183706084182700feda504186443f76006fdb6ffa9a81a65ec3b04000feba50477fc7fe3b1061803b80078e81ea40ad070e5ab418ed079f84cc1f67077c81f79684d10201bb51de8819ad07b7a10eda868041deb43b074e81c2e070a84a803ae19010608c495feee3b71e8106fa9ce94904bfaff71e81ebfda6a041bee779001e22078d140edca68044b41d600a6070c9a9818e607eb81e3f072a9df13a44b01f60074e81c6c120062e81c28076d14d9df54e0484353d73852473606bc14eb721c4241 (cond (Nat.blt j 29) 0x1072b1c8019600a0a01eb907491fd9ec95f9ec01b6a075e16d05a85a19371ce8127026f001eab0fe072511072f81db2072a9bf8193e0a0981eb707489fd06901fb80798c61c806dc0d4bf7b057c7ae06da05078b19ac2075d81d2a5b26c45ae001eaa0fd0714c466a078ad0072a5bf4193d07ad81d211a307edc1e62072f4518706dbcc4be57b06d9c1db17af7ad0a095fcc4bc021c414107a9d6c0e0da64280585ab001e6507a9cd0fa07299be8193a07acc1cfe1a007ed01e3f072ebb5bdd6c100da6530403b6990106da464b857506d841dab7a97a700d86530403b619010692c1cbb07ff5fad6fc192907b809d729bdd6c1fca7109058958a80079fc3c81988141cb2072e01c7e6f2064c81ffa07aac1cf67e81780d6f01926062d16f81838edbfa8b044c401e8072c18f418a21301e506ec32a3dd6c106bbc1e7a001e7b0620ee071e9bb8192e07a9c1cf207afc5d01fa8078cc1ee97e3067b994af7a048463b31f898e81e22257a5df81d760c1e272c1cfaca8f73b041b3507b8800799c1e79401803b01c786ec064b01ea5073c1f8574ad77e067b3fb729e4163807b989637077fc1ebc17107e941e307bf19799dec1d73edcf73b041ead52d13723a00c8703041af5521870b059770ca815b2001a6c06e9bfb71c641edfca6a044c41dfd001e7007c941e301c38c1c6f6e30648c1e7c 0x15e262ba71a04183943d063b5389fb138d2b436d90a0194db62a057bdfac00a0c41ee707ad41b41cfa0ae0a713a07399ce8197a0a1881ef3074f8183052907998286462b62c1e007fd01e7f116a1891a9c18f04207f27fa07ec92c1ae41b227e906ce81b38b6ca53a041ee40db63280559d0ec007a901ee407ad81a81cf91bd07fc41e7c0ab1370738dcdc197707a81fb5fb81fe300dca90041822da6e75b041cf5077a428a10a207c801e63621071b41921009652405bacc6ae7ec4247f406bc9a8d2a95ac806bf1fbc1b2c4f500dc942055c41e3700d9847055bc3bc3fb6120156d0db93280418f8b4d862a0418690fedb4804007ae81801de112d072e5cb4196d07b981d317ea7bf5ab7bd532a70b0598d0aae769928107bc9ee95976fa9928142c01c073a41f41d84a4186f7b83f033d3635f606bc4007a8c1eb56c1ce8076f01f04a01cb4728065a0283007b841d2c7fe56b1ae07f881e6d785e4767500dca8004372a12015f0541ef14e77b85a47b606dc022a64d463863d001eb207ff1806dbc1ce5079278073ac4941cb172506594282f5f607af81d295f727a064a49d69c71c2c127536484dc53a04ca4007abc1e7d1fa076122565173615073a01cae72206588282a07aec1d267f8064d81e307f9062c834e34c5881b7400edba504007ab53073981934078b83073801d09cc1db4120)) (cond (Nat.blt j 31) 0x14f32c1db6073c959819280c82691b4535060997c8182409b841bcbd18f81c0026b07b801f200a6173073fddcc19b307cb01d77074e53c839ca076d41927073c403f29d411899c6c94cd7c01bbc078981824060882cc1eabd6fc75a0428790619c19a5077a41e7f06dc58941efc0fd642806a371d68164da73a0438c2c4007be81eba1fc0a0074cd3b04073b4c0e1076bc192116d073e5db419ad07c9859c1e7d0748c1e210a1d41d710618d4f147fc4f3066853bf6fb1d681079e9194db53a05ff57a5fec1bb55ff0778c007b941ef707adc1f41d2a1be074c13a42f82dc03fb7041169073d5da419a90a1c41f22075b4183f5ac06240197d079dc18603060c1fe1063f418e7fdc7109056c8007b881ef4167073cdd9c19a70a1bc1f20075ac183d07a074b4180e065ec1e75060f82ec2d16a87d81fe37f6060cc3076fc2c01c2506ec53b01faf5e54ed072fe536a0e81001eb207bc8594800ca71305d073c1d9019a40a1b01efd075a0183a077074a13d01ce0074a8b065e01e720f06ee4e3077e028b00b80b15331f307eb81b6406d810941eef09652080767b1da814e4d8ec75a072a1482414e61653614a815f37ef001eeb07da41eb913e073a9cf8197e0a1981ef7075881834071074917141972079b018350b206ed81cfe074801df20ab52d1ed6266bd06c981a7806cf98adbd41ee9 (cond (Nat.blt j 32) 0x100da856041d6316b678336079eccd0cc4ccccc802b806d0600a2881ac1f73077897ec1eee06cd01f690a4b0406ea01da0076901da6079d1300b9847041ee31ff07b9419ed065b419f1303d45dddd81ee172e5f91a717f066e418fb1a526400ad9e07ce41f2906b06907dc41de0079c81e30597e97e4186e061c01ba60a3a81f73061e01da473d06ef81f69663067a81b3207d9c292a952a71b041d7d07685000ba6420590edb64804d6ed0eca6480403299101483bc0329500107af01eba0edc5480419e5b4ca62a057c0037294410096526072bb5d68117476afed7109043b699201a62d71b0402a7701d75066ec1d6f075cffb6e9e41167235063d0c841ca60ea1ee06cea52e98e81b6dc53a0698f1cac194b632a04007bd1607c901d6907adc196b062c41bad071d5ca428ac07cf01dab67b075b419a707dd1ca01ba907cd18b81b7106df5b804e86103085888c0290bf0394fa41b353af0a70136ba1720be079880061905a84dc18e7168001ef1441f3162b13032694d853a042c818626b716f0bb078fc03c1d64075a95d819a86b62f90b13240030a39c00c1f2f47900907bf1bfc0281d2400b0ddc802884ec00a27500dba75040209cc036e9cc1006071e40141dbe004078f4bf800c1e3c7620020a08c007c841ee126c17407481dd019b40a1f01f2d075e0186a0e80a7078a01d3a 0x41fa20b2079e5e981bfd0779cc067a4192f0ed932804181bc15070981bee070a81cf27a607edc1dec079076a0d30f1b03a600edb84041ebf00db853044e81afe6f176600d9634041be907ff030a08018f9008543505ecc0078941df937297dd2c1001fb00a48bfb610e41ed8f74b05bbc1df50029dda419b213207ad800a807dd829028c2981bff0739ddec1fac075f4031d0d41254079b01be2077801eae6e446a00a86450418604393ff081eb312f6e631cec1bbd06efc286107fc83001a26069901fb1063b81dfc002901f722ef0a58ddd81bf707e89eb0283d06fec1ce377707ea028fa076dc1eab36a367a52c70b04d9c3d0da1ba0cb01dfa077b9d961a950e81edcf74b05eaee97712c106cbc007f07db41f3d07a301e6477106fc81f7d67706fd81cbe7720a3d41db2076d81ea600ca866046a8032a19010fd86ca84a049d8372a0e0143e36e36106ec818350a0d90b8fd0733e33f0ec6e0077c8207e8c1fe77aa06fd002e5badc53a0402a18cc100ca635068cb1c2c133b06cb4bfde81ce0007d8cb81d9c1bbe06ec01dae079f019ec1cbf81ae07376bf77f00afc1d01f6207cc81e3976606f9c1f7266c06ebc1dab079eda07de81ef5077a5f061dd88c18792802990d4100a8637041bab06ea41fbe0a0b4222518192b17e00af01da807bc819e2076901daa5ef00dba5306eb71d681)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1b8dc75a04a946e9eb489818f564da53a05be0ab8033b0f00e107eb81fb04ce07bdc1e290789c1e2322e069dc28eb069d4f07fb8032a14c10a6b818a507ae87a01f702c60b142300d8651045a41f310a3f5bf82d01de300dc71304193706fb2a0b1c6c1081b75063bdbcdbc4aa5bbca9c6e8ec8027e2e3067b87a5bd000e307cb41f6b0a3e403b69d411b10ee076f803b71d41064c86d8ad9badbc5bb4799bbc3fae1a012bf063aae3b5d6817a10019e4067801db41e400287f6b4076bc1afd001fb10e3070e81d227b607f9c5077f01a6a07c981fbb0a2801ca07b50a1f9ad04076b81b2006bf0aedacc19be07790007e801fb00e2070e41d217b507f984077ec1a6907c954f41df1070d41dad00d865505ecc1eac066f3fae9c641071f4ae1ac41afd001e36078b81feb07f9c1a704f6002f81f7c07eb02d02cc2dc1c35073f5ec41fe2077d41df7581a2f1c02a195410a1e81c7a077b9ebc41b01bf3f1065c03078d01e32078b01fe5661771d28107ba45ac00b10b00b70ba1ae00c871304ffdaadbdce881a31076bc5a41eeb07b9c1a3f6e41e52b2feb87190400b807e982d02cc2d8c8c2b41deb4019ed064cc1c2f073ddeac1fbc07fd01df107afc1e7d7aa06fcc1c2106569bd51ec18721855fd06a0646f876d06c8ceafb63f1ec106fc08fc7421904282296dc74a048063f802ff0b00b4 0x41abb0a20a1b81972067778065c4473a064b5ae7fb6086411829a12bc07ea01a2e068a9ce81cee073d01cf207eec9d01f7e2a2321b95d82b049b8e8cbdc1c7700dc849c1fe50fc301df6402875061cc3b41d8d0a4d01fbf071077e01ab8065bc196e06b07f0a0f7fb61c24107c841ce11b21c286e7641ad65d832a046d41fb100dbc3e44901fe20f5181a01f01e791f70a3841ee906e077d43a81cc03b6e1810a3a8192806eb19d1cb6e3b1ce8100db8330418ea535ed8f73b05507bedcc0007ef41fff0f436a0ff0fa0fb0fd203941b8286dfed8539041b829640ba5328047c028ba07b8819c1dee063f003b61d41077ac1868b86d73b05ee818290733ee06db81bb87380658c283900b8642041a7b7bb0b307dc41f270a3fc68de8b297dcec107bd018bc063f0bddcec036307f983b43e02f829b707bfc1e31078ac1c6f074ddfac296e07ff1b0a3cc8d81a7f069f4292707de4cbda73d107d41887ac1a01de90a2d41c6b4ec07af41ff606aec1c33060805f4036a144100da85304193f185e9ec418f96fd6fb2b36f91a6003d41fe3071b01d347e80a5ac1ff961773a0a1941e2e069f01f36501ff30c1e20064882064f81ab806ae93a518c1de6001fb433f0f407ec97481ebf0789d34281c5bc1ff200ca855041dfe0a6c818a90b9078b028ee069e0ca81a7a07dd17941efa1019fa0f8) (cond (Nat.blt j 36) 0x52aee9770ec1ba7dc1b05fdc03b80a8cc5b41d829fc066d41afe064bc19316c4cc28bd061ac193018e903b6e160109290607cc51c818740028290a8c459c584ed85ac1d0192d061a4192e066cc1afc064bd90a2e418b70a1bd0e1fac9062841daaba7dc4b041d292c1f3743946b07ded1c13edc41090418b2071b800a8b859c1c429f7064a828b806198192b064b0dac19b05828b60a4f5208286c14743724007fc4286f0a2dc1c028b507ad81eb200c7545043882ac1f731f50e60719e17710e8100ebc2a2a0a0884e859058c183f06d0649818620649c19ac06bd4cb419280a2c84a828687e400c874306e1f712c13c02e9d141dc43209041cff063d41f2d0b846106fc43ae14a01061a6e1fb52c1862a41b07fb50424100b862204037104c10edb628041c3c6f406aebfb71d24107d94013713313606ba10f65bb61681060f90dc3a58ca0107be91b42839422db87419041ba3073cc1f2100df84cc1ff11280a0cc4c44b1c0a284187f0f907dfed87490572250a10a7541e230a0d81e210728c036e10c10a1064c02ac80a7802b4197907cf81ae21ba7f0a85d73b045f82a108c03b6a101feda7090440a394287e843a70b042801b7e7b50d9632804012707a8818e7065d01af200dd44a83fc1fe80fb3c1df94c2878061d83c01e500a4dc1fe21fd071ec1d01dfb0a6f41ba3301b81fb1 (cond (Nat.blt j 37) 0x404630aa007ac1c2e007a92dc01e9520007c01c67007bc1830007b819ae0079a1d35cac1007a81caa007a41cab007a01cac006fc1cb1007aae1f706c10079c9c804331e81ae0079c1daa006f0ea804301e55f60078819ef0078d0b97cc01b8068c001bf062b8042b1e0edba7090401be07e8c01ae7ed0028ae467006e46f401b86ff006bc03721d410028750fb0028766a80028a3062a000a7d40261918100283c00c75430400a2a8039d8d410028ae0638000a2b418770028ac066ac00a1a418f70069d4e000a38419fc0028f2067f800a3c401d0c8010068c6d400a1c8187600292200c731104017722c00286e6e60029342310028fc7f4002a63061ec01780a4c429428ea0a8ac19e437f06cb4e850064e01c828bc102971b85d73b06e1770ec17f507de48b01e6f064d08b4d9c1e2d00f905e45d419c2882a28067841b2a3419354e30a39c02150c41064e84f8ebc3b6e12010c28fe064e81f7807dc94a018e007ea10e88841cf685dc32a04017107e0a89019bd06c989064c428b537837a081fa606be81f6a078a0192f005c05c81881f42a23066f01b252019304be0a2d01eeb066f428e215fb8ddcde4406dd418bd06ce488d0dc029509411a300ca703050c1fec192c005b429263bc17107a0a88019b906c885064b428b10a2fe16990e817ea373375064d08881f71073dc88c192a 0x46fc192600f16f068a03ac2af906ab81bf70750a7dc29a61345b007f0a6d02ac1cbd5e60a196dc85a0403214cc1fedc539041ba43f6247062f41ec18eb0a6854ac1bba07ce0bc949818be0bfa53c71b0614f1c2c10648840a0f08594c281076fcba829e586dc32a040068841a610659818f90059829ab0b2077881dbe07bc0283e5782f0069801a20852dc1b0438c18f7003802aee16406a8c1bec06a0a5ec29ec0a6a418b5067f44072c82a02c41d11c83941be0201e3c077801dbc07bb8283c4905762ee5e0067f81abe064062f50ee94b706c196eda5a0400bd072bc2aeb1611109522029c1e390a1ec286b3c1941abb06a810e1a96edc5a04c8bf7150e410028620a1c828aa0ba0aba01cae13e0a68c2ac1f2a078e2e1b1cec1070cc1bb50a9842978069f028ec061069ec18651ac3220a39818f337607edc1e6b0a2ec1df90769418a237f06090eb42077bc28330a5f0de40077f01e6a077dca8219041a357e1072ec1cb942a4ad3780768508400b6072a02ae413a0a5fc1e41e03b71c60128c42a0ae0a1fc28730a18c19e4ca8543905c0679c3ae15201069d82d7f70c42412f806ab0f42d00894b88022b620011d48ab6ebf1ec1008a11cc1a250089eebb71e8100890bbc046fdbae76b04046dbadc76a04046b063dc01f196eb75a0404681af0119c18f50119aeb71d2810119018ed))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x1ecaf73b0428fab6ca32a040102cc014300fedc60400ddd8008287e005f429e21620f90ac9c60a9bc28e10a2947b028029d6f820a7ec1a370a1d4286f066f4bf94dc3fc1df3003e01cea0e0117e05f050a2c81f41a3706aec5842b260a3801fd6f429e10a4d42af867b0a29028ec0a9b82066f03d41f64077e8c982e41a16b81f01afc063d51cda6c00f7073a42fc35f71600b75f21028a30aa17b0a2c41f01aba063e829e00a4d02af767a0a3ac1f67321071ce94b1c6c1063cc013e0b50f50739d7c020a2842a05e428af07a06ae018f807b0a6b82b230a2f41f029b00a6f829320abd59e01f23064c58e8f2ff003d02b22073a04f45e029bd0a8609073901e41f029b34a60a3c079c40f10a1c01f60322064070f8cdc6ac19f53e80a3d82069c818bd0a55aa077d82a2a73907ce81caa00807b0a2c4307cfc19028ef0f313c5c3c0c841c3d1aa4660633360a1bc2c87981fe3069cc1cf7072aea0b706c107ce16a02a28077d00181d82a790a4901e479028ed0738429b05429c3c44e85d429ba0a5064ac1ab606acc29e20a68828f306dbc037218812f9062e4ff8ba828f742b2fa52e0eb0c18a9082866077a8bd4be000ae069b45fc1cf300bd402148441069ac5f41cf10100a21350ac0ec072f979c2afa1700a6d42801aaf068a41bf80c1d840a7e029a75b1141ba83fa34b098c41d41f3c (cond (Nat.blt j 40) 0x42079fc1ea33c1bb97b1401aba06f0f66ec1350a9d400620640630adc43b0025509816236e807e8c49c3a0297206b81e9029e20a0b41f2112d074e428f50a5c03a41bbf065d9bbe572a0a810aa80292c0f277efea8219041ab61310609767aa1a810a9c36e39cec16f8061b2576e0a81b82c71b04069b5fc6e107df01fa40a2d828aa14d0e2069c42abe0a59c1af60c196f6e80ef7f6778130078f81e6a65ca32a0429f60a4f9ff9da00619681e74079e01bae06abc3b82d4db01e3c65ba32a0429600165d80a2c829f912e061957e1af41f7807e8050ac9829ef0a5941af30a2882d419b10aae0296306bc84079c81e76065ab67b29a8106eac2a200a781e8c036e508106aac1843a84a80513542d428a306ec419686e10a9cc3a1fbddc41aaa1295660798c192e0a7c029277f852d6fe0a4f004d051212b1211828780b70abf428ae0a7d429f70a2897d1ae41f740fa07dd83ec1f7c0abe01cfc070e01bf00b60659aa148424106aa029e60e70ae065f8287d066a01e3556462b06784ba32a044cc80a3f81c6a0648019ab76b64b852a05af8292328b00c3d03828aa0a7c449c29f30a1f97c1ad41f700f6dcfed7a041f710f607ddc2a29063802d9486010065212041c3106fa42bc193f06a882a310e10a8065e01e2f852a70b0436d8860185ba32a04015080417620718dfc1ad8197c 0x429fd3000a8f01b350fb072c42a2c065f4007607707f801cec75006ab98e1bf41fb813c341bbe129168078984b05b03a029a30aaa018a53049c4dc29ef067800194c8010a8e04f42afb0a5ac2929065941bf3066a82961dcae74b04306cc52c81c7a067846067dc19f10ac32506a85ddc1d7a063c076019f33212029f906282db290e811be078942a38001cc1c81d01bc1fbc073a19301aaa6346f907ed04e0906ee84945901e221281680e40a5fc2aa406284806fc0293e12b0abe02926602b78074f0283e0a684306ba818a31c18f87e0d9ecb6a04007107007ee81ce65ca074e8c9419ef0a8a42b74074f18c9bdc1fb21361c388297d123060c01e200a8cc2af60a49019600a5985884981933063b0296c7ab060e402a14d41060e53060e9cea0c69c2c10a5dd8ae0c681063cc29f2003fc18327a840006b06d0a8b81ea7065fc2a360a7d82967071c42a240a5e81b28064b81b270785d87b9001a01b01ade07eb84cc1fb40fedb88041ae0070b42aa90709c2aeb0a5d820a9ec4841df906c983ac1b2506f9c1bbf07aa4006a066069701fac131070982b380a7a4283406c98286407ec84e83f03e81be006dd81b2707190293e001a01a41f270ef074e42aeb0a5d03078ad94a9c6c10fa0f906ef81abd0019819c1941f250ed0aba42972a65c72b043ac29730adcc3f58994d0015084c1)) (cond (Nat.blt j 42) 0x10ae0af0ad3d9bdcd01fef17516013e16312317f16e226074075b41e6b0aabc2a260af842835079d4196cedc74090419f60a7fc1a2b068a450a1e01e760a8b42a2b0a8a5be02a23067e41a306a80ab801e7a841a70b042a6c33c068dccec293f0a8c1ad98ae106817addb8e74b0400a90a866a72f07fa85c03f8a16e06fc04ec5e870799036e50a01061e81b81e650759c1966068988801e6f0a7e8282f1381680adc83e429b413d0a28c1ff1065851063b41967061e429750a5ec1ca1141ca3078b419be12a7370a8e81a3073606699a8df94cdc18a6366771062a42a360628d0ae14681067ce1469c2c1336326510a0400a31361750a5e418ff063f4cc018fb76e3b7061e9f8400a30a40a266472907f905a01bea13517407980cec416a0f81fb079a8282a0690a1f81fec0aee81ab106be80190c90106bec18740a5b41b81c77b9c853a05095fb829af76867c7ed06ea81b3f071f02976001fc2801f0285985c981fe11670a1ec1fe9073d4199906add6132130135171078bc5802ab10a988b0a7e018ae16a067a43e4a13e12100a8635041a21067ec1b3b4bc06aac1c74067ad10a5a8cbc5101af60b694b532a04196ddb5e73b041ba27a07ea07191de199800fd13a066c450a8b83f8007c07a16512b13b0a7cc4b42866078b0283a6e6068941a65ecaf74b04292d075fc7b8ca43a0419f7 (cond (Nat.blt j 43) 0x10e3486841c3d06ce04bc5d06cc2af376a7680a08c5dc6dc1e7107dfc28291350a7b9c801b7e16306df419f607bf41dc2b4197477c0aa95dc72a056c00103842fd017f070ec1b3612d1701a00ab87fb1d02411391711320a7ac02994dc1079ac28a9079bc2a3e07685bf089c02cd0bc0be065c480a1a85f01c3806ccc293816f1ae0a191ae020a2a02a3d72800a0bd30b0bb0aa801b3d1c2869134073d41b790a4dc2bef17b070dc1b32129075ec19700abb41e7907a8c37214e017a2065e5d8c2068e42fc3065c41b3200a0bb179070d41b301270a08429a50a6072bc18270a7a0182606f8c1b78072d429af0090ba101ea00a8ac2aea170079d828661a71610ae8c1972131065e029a6072c82a7d0769829b200a9533045dc4ac400b953404f901b2d060124062a01ffe501cb2067b5d95d9800a9e08b819a40adc8014db43ee4ca01070bc1c391730a9b01fbb00316e00216e002b82c02c82c41ffa0a2b02919c81ff473717907fc85e12101a01b27071d01c6e0690acc82ba00a8c429bd0a1f01b3b06db81b6d079e02a230818fc06ce01b7406ef81c28072b01b6f0a69800af0b00b10ad0a307fcc5e0306c981c6d4419c1c730acc429bc06ce81b6c0a4ac2a3006cc4287b67173607fc45d43fb6da010ac982b2a06cb419c2aee3690add81b32062c01b33062c41b31062c818b4079a80 0x1003091070d400c3e81baa003241c710040ca06ebc00c5dc00c2a21003301bb00030add000c80729c00c7072a80103c41b660030f00a60030ee07ff40104e80146e40143ac1bb00040e90a38c00c28760021b40170e62c3a038c6981c6206cf44d05e45f0282e76d079d828280aaa480aaac60a7d5fa81db0073b01cbc06fb01a3d16a0a6c819b6060841d220aa0d964280403659101062a90994c2810d942080401900e1))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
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
