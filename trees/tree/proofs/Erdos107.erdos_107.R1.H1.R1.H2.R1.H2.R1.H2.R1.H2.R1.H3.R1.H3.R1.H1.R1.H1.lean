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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,true)],[(3021,true)],[(1691,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1098531804013c06543180400a20ba62180400f60b962180400b5098521804013406542180400b412009875080400fe09874080400ec0b964080400ef0fa098730804012a06543080400e109832080400f4098710804012406541080400bb09831080405803f72d0101400edcb40404803b72c8101000edcb00400ad00fba840400ab00eba820400a900eba800400a700dba840400a500cba840400bc00a987004000000cf040372d88101100dba600400a500fb9640400a300eb9640400a100db96404007f00db96204007d00db9600401c036e190100500db8600400c1b802ea198100707500b98600401402a6180100507100b9760040101fc0261d90100000003c107c009876204006100ba8560407c02ea150100700a98500401c02e5d50100600c8750040101c00261d5010000001fc106d00987520404802ea1181001a40261d1810019c0261d10101500b96440404c02e59081001cc02d95101001c402595001001bc01d950010000002fc100ba8360403403a1cc8100b580261cd01009500261cc8100000037c100b963204010021d0d410000002bc10087430040280261c90101a006542604060019509010160065422040000001f040261c50101100654120403001cc844100a005321504020014c84c1006004321504010010c84c100000027c10043211040000005f0401950081 0x10dba8580401a60fdcb480401a40edcb480401a20dcb6480402280fb96480402260eb96480402240db96480400f00ba96480401f70ba86480401760dcb5480400ea0ba95480401f10ba8548040087b001bb22709875480402370fb65480402350db654804023317b0ba65480402311ef0b9654804022f17f09865480401630edcb380401e00fba8380401e40eb97380401e20db97380401e80dc87380401e60eb87380401e40db8738040084c801e11b30ba87380401bf1ea0d987380401bd1e80c987380401bb1e60b987380401b91e40a9873804012a0dcb6380401b00fb96380401ae0eb96380401ac0db96380401360fb863804017f0ba863804013b1b609876380400720ba95380401790ba85380401641b009875380401750ba84380401ac09874380401240ba64380401780b96438040128098643804013509854380401b40b654380401700fb962804016e0eb962804016c0db9628040602ea58a01003d03ee18a010140ba952804013b0ba85280401261720987528040382ea50a01004d42ea10a01005b0261d0a01004e82e590a01003e426150a01005e02d950a010000001bc10ba93280401280ba832804013413f098732804012d0b963280400bd09863280400ea098532804016906543280400e9135098751804013309874180401210b96418040084cc012312e09873180400bd) (cond (Nat.blt j 3) 0x403a0d85321904037ec85321904037ca85321904037a1bcf7532190403781bae7532190403761b8d7532190403741b6c7532190403721b4a753219040370fc4321904036eec4321904036cdc4321904036aea43219040368ca43219040366a843219040364f743219040362e743219040360d74321904033ec74321904033ca74321904033a1247643219040338123754321904013cfea870904013afca8709040138eca8709040136dca8709040220fec75090401fefea7509040130ca87409040220fed73090401fefec73090401fcedc73090401fafea73090401f8eda73090401f6dca73090401afea732090401adca73209040079cba71090400fcfa871090400faea871090400f8da871090400f6ca8710904006fcba41090400f2a8741090401aefd731090401aced73109040128f753109040126a7531090400ad75421090402e0173f7321090402be171e7321090402bc16fd7321090402ba16dc7321090402b816ba7321090402b60f875321090401ed0fedcb80401eb0fdcb680401e90edcb6804026f0feb96804026d0fdb96804026b0edb9680402691e10dcb9680401f30feb8680401f10fdb8680401ef0edb868040086d001ec1b80dcb8680402350fba8680402330eba8680402310dba8680401e81b00dcb7680401ae0fdcb580401ac0edcb580402290eba858040227 (cond (Nat.blt j 4) 0x402b6dca8749040230cb85439040277fe754390402b6223ecb98190402aefea87190402acfda87190402aaeda87190402a8fca87190402a6eca87190402a4dca87190401f5cb974190401fccb8741904027efa8741904027cea8741904027aca874190401f4cb8541904023bc754319040239a75431904032fedc721904032deca721904032bdca72190403291bfcb97219040327ec87219040325dc87219040323266fa87219040321264ea872190402ff262da872190402fd260ca872190401b1cb952190401b8cb852190402b4fd752190402b2fc752190402b0ec752190402aedc752190402acfa752190402aada7521904022ea8742190401f1f7542190401efe7542190401edd7542190401ebc7542190401e9a7542190403fcfec32190403fafdc32190403f8edc32190403f6fea32190403f4fda32190403f2eca32190403f0172cb832190403eeda832190403ecca832190403ea27dfe732190403e827bfd732190403e6279ed732190403e4277fc732190403e2275ec732190403e0273dc732190400c88002dd4d4100ef09bc59b2dcc864100ee89b7e9cc864100ee09afa9cc864100ed89a769cc864100ed099f29cc864100ecb2d8c864100ec3258c864100ebaa58c864100eb2a18c864100ea879a9d8c864100ea3b14c864100e9ba94c864100e93294c864100e8aa54c8641 0x100d9ae1f286c100ceee53286c10128e1cb286c1010f9d4b286c1016f2ccb286c1016e91b5ccb286c1016e14cb286c100ef2a1f1c6c1016d28cb1c6c1016c98cb1c6c1016c14cb1c6c1016b90cb1c6c100c96e5f106c100ec2a1f106c1010a1d4b106c1016990e5ccb106c1016910cb106c1016894cae86c100e9a1d29c6c101184e921ca9c6c1015f20ca9c6c1015e98ca9c6c1015e14ca9c6c1015d90ca9c6c1010dcdea1ca906c100fc9d4a906c1015c108dcca906c100fb9d4a8c6c1015b0ffdcca886c1015a98ca606c1015a14ca606c1015990ca606c1014d5d261c681014cd4e61c681014c58a61c681014bd4a61c681014b50a61c681014ad4e8ca61c681014e18ca1c6c1014d94ca1c6c1014d10ca1c6c1014c8dd14c9d06c1014cd4c0c995068100cd2a1f1c2c1014b0c871c2c100ef5ccb042c1014a0c869c2c100ee5cca902c100caa1c6902c100ca21d2842c100c9a1ca842c100ec5cca842c1013b48661c281013e8c861c2c1013e0eacc85d02c100ce14c9c42c100e9cc9d0428100bf3fb72624100bf3fb6e624100bcffb6a5e4100bc7b72a5e4100bc3fb6a1e4100bbbfb2a1e4100bb3f72a1e4100babb72a1e4100acff729964100ac7b729964100ac772a5964100ba3b6e6124100b988cfb2e6124100afbfaa1d24100af3b6a1d24100aebf2a1d24100ae3b2a1d241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4067db6d875a0404e9a96c85b0404e7a96c75b0404e7a86c75b040469b9ca85a0404e196ca85a040465b9ca75a04046cb8ca75a0404bb96ca75a0404bb86ca75a040668b6c975a04066743bb9c875a040665b6c875a0406634afa6c875a0406614af96c875a0404e6b98ed4b0404bea87ed4b0404bed98ec4b0404baa87ec4b0404beb98dc4b0404b6a87dc4b0404ba427b98ca4b040425b97ca4b04042cb87ca4b0404aea87c74b0403ffb95c74b040426b85c74b0403fbb9ca84a0403f9b9ca74a040420b8ca74a0403f5b9c874a0403f3b9ca54a0403f1b9c854a0406794a298b654a04043f754ec3b0402b785db73a0402b584db73a0402b354db73a040632b4d873a0403e3b95ca3b040433754ca3b0403bfb95c73b0403e6b85c73b0403bbb94c73b0403e2b84c73b0403e0b85c43b0403b5b9ca83a0403b3b9ca73a0405fe3b1b9c873a0405fcb6c873a0405fa95c873a0405f8b4c873a0403a9b9ca53a04026d3194e8100e96e7290e8100e8ee71d0e810178152ea0e81017b17dcfe59661ce81017a97d59261ce81017a17cd5261ce81012cdcfb1ca81012c5cfa54a8100fbe5971cac100dcee728ca81016c192ea0a8100fae1969cac101794f9d9661ca810178d9261ca81017858e61ca81016fd4e61ca81016f50e61ca8100fc2a1f706c100fbaa1f506c100fc8cfee63286c1 (cond (Nat.blt j 7) 0x126da42c71b044b003b71d4100a432105bb59d56f50e1ae0af88b1b9ce5685606b6a6c532a077179cec1a85d73b043f7152015e1854c73b043f721601edc8709077239cec12fc54c832a0400fdc738043f71d6015383f206421080406ac37c160007541107b71042416ed01be17955c1999891086a1b0cac1a86dc3b05b9bb70c8241015872fb6a681017c3727fa2c1017c36e7fa2c1017bbae7f62c1017a3b67f22c1017abae7f22c101793b67ea2c10179bae7ea2c101792e7fb62810178ae7fb228101782e7f72281016fae7faa281016f2e7f6a281016eae7f2a28101d93b7eea281016db6e7b22c1016db6a7b22c1016c3727aa2c1016c36e7aa2c1016b93ef2e7aa2c1016b2e7b72281016aae7b6a2810169367b2a2810169327b2a28101692e7b2a28101cb95fb67aea28101682e772a281015e36a3f9ec1015db2a3f9ec1015d32a3f5ec1015cbaa3f1ec1015c36a3f1ec1015bb2a3f1ec1015b32a3b5ec1015ab6a3b1ec1015a32a371ec1014c729bdd6c1014cea1bdd6c1014bf25ba96c1012cf2e7a16c1014af25b9d6c1014a6a5b9d6c1014a761b9d6c10149f21b9d6c101496a1b9d6c1014865bb1d681013fea5b716c1013f6a5b616c1013ef25b5d6c1013e6a5b5d6c1013e6a1b5d6c1013d65b729681013ce5b6a1681013c65b71d681013be5b69d681019fee761d681 0x4df02d94ca0101dcd8ec032e1441060982b155c2e0720a00dca8604b30d542a99d41e176007707692a76385f900edca5043fb696010feda88043f7296010fdca68043f72a2010fdca98043f728a010fdca38043f7292014671e5063782802842886bcda5989cc09fcac5ba9300ca851069b2152810aaa9c853a05fe42abb721d2413696e40ba53280694f1c6c10653108047763b54c73b069531cec100ba5460418c2e908601542871b040431870b079d0c4241a5c843a077239d2c101cd01c41cd2ac1b90d49f4a7fb764edc7409048066a85c74b05c9daf16e53dd4dc1ff7239d6c10984328043f721201a84d73b0610b1c6c16ed01cb018680666e66300c1c4772318072b06553e3f437033619c8214b1c6c175b9006f8061950a89c9f742c97fc9d0a007432205aa800000bc13f0075065210804cc4af614b106c16fa6bf6007231a342500ca42105c00c721104031085c106f6a35d50aa097dc9b006ef47f0716e4239243f71ca010fdc74806ebf71e8106700c7321053ec02e9d5810ba5428050fdbc695370ec1008bd7531411bc035d0d4115bb9a850c9c42c1a85d74b04194c82016704b301c9c01cc40410643108053db2150c6410643208057cccdaa171cec16e300400dc87505c98401e9d15fb721c641edc710905c8c06e86e11673e900c731504031d454100c8713043f71c601)) (cond (Nat.blt j 9) 0x41c00078073062b41d4032a18810fda86804036a55410ec0f700cd5ff418383c1d069dbd0da41b44adfcc206f229386cc1c40063d4cd01cc699dac1b41b83f69c2010760fda748041b4029c404167f63d3e71670fdca7807b7290641537edca1090587bd37a853ca1b044ec5842e1feba90c4241a7431090771fa92c186c743a040063a418a07f03280087215041985e5b98cec182a009864205cf5f0600e167a62c06a86ca73a051467dcaec7b07b729d241edca709041801d8032a108156500a874105786ca54a0614e9c6c1062b82a467eb12c7ad542a71b04261086011326643fadcae73b061328ca81010c69c2c10ab86ca43a0772b9d2c100bd403b69d4100ed753057e418356e56b272a073074225a96c74b06a5b10ec100dc7530403b1d4c11221b177eb6da85a05cca8531905ee9eb41e3b10c42415b4da7ec4b06169d0e810018aa13b7200098630043f721a0157b5795750fda758046e8a1643740fda968061b294e811f6dcae75b041900edc8539041e9dfd5bc02e0634671603bc2fc183d0e0dc8ea7b0419df894b5ca83f69ce01eda710904a006543005df1cc42e950e0172857f3adda5e74b0769b9d2c106eb6fda5a043f698e01b6c843a04d883ed8ca01018a1688b3f6205854a73b044a6db2152816710b6432804acc0eda8539076a39d6c176c53c00ab5bcadb2a1681 (cond (Nat.blt j 10) 0x10eadc9ea7b041e46a07ec6d83841942c614f1c6c1765131964ca2b046ed6b418341b3061c81e81ec1f01f407af3a406285be03e8ba8186217a786a419468e1729ce814ab0763ef0771b712e1a417b01eb5391bd9ced8d98c03fa9d6010bf5ef11b0622bf1ad329ce8179fd48819b9ac82d0c82014af018c06cd8b18c9bb9bc9cbc18a10f217f34032d9441b6ca75a0771b9d6c100ca713043f718a010fdc63805098fb2db294e81060c402d8c90196ca53a042d88420100c9622050e4076a065b90d9881b88197072b064a002e594417e60fb9538058f87887903802bc99baa148641371736b4c852a05fec518036d6e172618d84adcaccb0648df883ed94e010e21ec63a062b9af17e82f002d0c9011e126136d0b42108053b1cc5fdd90a1c6c101dcddec2a429c2886e818aa73a2802a1c4c14e900da985041e428825fa5f82a62781c39c006499dd018623650a41b772436777c00dc985043f725a015b90064326041ec1f04e0182008294f66e46a13a4d50ed580060f8d8599c295d139edca719043ac3801d0006480182733f7a672f0a007e1b17760786fe0796b36418623713730771357fd3199428db2c039d4d4100e754505a944845cd0954fdef9fb05103fb2a6010bd00eca75051f5957f0af0721695ff7fb00ce9980187c72c77126c06a5301fc06d742a039418270ed06f071 0x113c2740e000ca81204d84183807100dca710438772ba9ec100a871104e63a0e113c0f70aa062f12b007f51818bb06189aadaa7aa3dd6c127c0fdc958042e40325944136496c853a041fc7e018b30a246d00183f060e4fe089d4f8029d8d4100ca760043f71da015af06c5377692c9d43f724e010b233e32c3323fe1f313600a8535059f41e83c80194c80100fea75043d11ec18ab62d17c00c96310771b9cec1220831a70b041da5b20ca8162c831a0418bd015a7faa14e4113e0018b2062acfa5ee54adcf5e881a1c0065324044f83194ca010629418a113c064654483a81b05c83983943f911029499cf72f1ab852a71b041e6db214a8107c0724ab07306d06b0a95e76a9061d018a5133007ce14e9c2c1edc9639043f725201144bc02a15141062fc18ad843a70b045ca5b210e8117300ef4dae5b215281061a5ded0994c28122f0b9420806a179cec194c852a05c801a85f00061fc18a0061e4eddf99ff9cad3e5612d12c061d4900a751505b0b40ed0b50b9161b6da75a04029cc541442b802a14cc1edca539045061b93b03c41bc3b08901c02e9dc4032a588196ca54a04187d3e40a90fe073060fdbe02d07980061ddfd9dfdee8ebce3018b27231252f12f5006532204186a061b0690029c844106e00a710307b7288641401f8029d4d4100a754504fd5bddacd0fc6f403aa1d41)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x40068e019ef47763f060e92acab52a48ec5c818b21b07f12c372a16010dca8680449cdaea1b9d2c1a86e43b05c859d419310648baa14c6414342a01fd0db852804193edbfca8a0488ff90c42411a6ca7fe4b040068b818a81a67e763547fa86c73b05fe76ffb2a8100eca8704f2661419286f80018b063147b2fb2e55c03b215416ac60d067a499019267b86f66e6db9e75b072a39d6c112b378060ad1e89f0653a0b954380403150c015f6a95c74b0418ae00c74330407e8062a113730609918c032e15c172e1ec00b9546042e50ca01a94c53b0418e423476f5270018bf06287b2148641c85e73b047f9e8804390619018a07ab06589eb5ecc6cd00fdb628043f6d8e01060ac3f6d92010fedb6805aa509419e92b72b10065326050d82b403b21d410f26a1677b6ca73a04031d4d41265086c493651720fb5a11e7061f088c0060ede915c83c44b869402a1d0c1061e840ae063b41f41dc1f9ddedb2952811f226406913206a062f48f32179d2c1063b5bc40060dc2959ebabf722813c5a800be00fdca4042010a018f07f8060cc18e006018029cc8c177572f72b4bd6370a00f92a70e537136516907f6bb2362791fd06394291f994be17290e8112043a0f900ea435048ed1c43e58b48e46c018b40fc23385c743a0418f10fa001864060c8186a6d5a54f55941e8d38f1c5883803f720601 0x7b29c42417702be2bc00a7430041932b6ca43a059cbb29042415f700da003fb2d010618dabc8253d53dc1e76ffb2281061e4186f063a81dcfd81a8182e7262a62f8b8fec7a04f6e70fb852804196f638b85ec4b04197f7770018f1065d81a7f4be00ea98504182f36f33f6a900eca830403b2a0410a74ed1a000feca404ca940fea858043faa1a010fea9680419f9064b818ee061d8b0608cfaf2a590a411e51e6ca962090418a71ee6e32797672eb0fb620804480bc32a148641065c5ae6db614a8122f1e60658615370ec123c065f879b1d0c42411e61e70018ba0638019674af493060859dd000db98504d801981e8800c732305fe5bc54b5aec1ec3fb1d20144bf1cf8186b222065a9382e1770ec12e1068a1ac4193a27b086f8db4b8889c18f627c773065ac0a85c43b047dea17b12c1065a1d800063b92e47981dc67f773557b72f639063b01a37063c8188031d0d4116b23e3b8063e4186b7744a84ba2601f627d2bca84c73b06db721281b6dc74a04a90192c2600018e94a20722781f806582db71d68127d061b86d08fcabca881961066909d53f418ec2b80027f07ec7e8064f940e82c0062a81a60067dd1fd99c18624b317a062e86e1fe43729ce0100ca87104acc76e106b1630fec7580403b2a00145cb5a841832060a09c4192aa86ec4b06a1b10ec11e7ec43209041938) (cond (Nat.blt j 14) 0x4ff03725520100cb95704bc060649c18be57800fdba504de4fdcbcdedbfca5a04036a15010da542804bb403a1b9dc85a044a5164b952a04bb4dcc006ca52098210807b2a086416e0626067b403b72801da9e73b054ca5e73b040372a5815340dca5480403729501a54e73b0442e3369567561063d8372592010fd3fcdbfec9a040065dc7cd4d037150a01282e550a01c54e73b0439f6ffb16810629807ff061cd8dc7067840064ed4a818a853c0ad069d81f41932442e8188036e15010659018ec53f53d3490b46af7fd5f92ff1819e952d0db954804032e55412b30db542804ad8cf0186e632ca8e73b0419bb019e0196f7f8432870b05f9c196cca8e74b04052106c989bdeac19e12f72e42e51b313c60e95a40bd5b065b1c6ad758cc00659c1ae1069e01aa70a3177061c88fc1c8e91e061e018c1a66064ec18e3061e88e47ed489d3ae0dca848042a82adaec7954bdde61929cac17620db632804a7eb52132b2f8009854604ad938850db84280430db85480419b84bc00186962932f4850065c91287340bfc84e73b0419b50dc842804186662632c3e10a9c6c1001af91ba00eca7304ddc3fb2da01066c819652b52b6182202880436ffaa2810e4ec85419043fc19f472bfe74109042d578819ac01cc52bd1bda8419ab067c9787b1d04241013ac18f36bb126852a41b0436e14e01 (cond (Nat.blt j 15) 0x431387f700187c1c19fd0f1066e9cf94b9b903b80066f1fe48a90d43fb2d60133c0ab00db754042936ffa9e81c54ea3b05ef40061d819f76f21fa92c16bd0619c39c3980066d41931172063f04b44b82ac1b2f060784bc1b2776c7ee483fb296010feca68043fb2a20126c32c4b7067b01974064f81a24065b04f56a56ec1921185cc2641a94dc70169bf721c641fdc870905e32c3a167466a7e0067bccb41a733b532ea6c832a04cb9abccd0ee41a703333303730019e97644b20659d6d9691bb0213c06526571ef807e57630c18f16755b96713b7733067907068b1ac7b1d0864137b13e061b84f0057f06e91d856c4dd42e54ca01a95c73b0419fe065a16841a3d360361665529841a07b21c424136f06d9419e606791cb72a1042416ac001973066915e41b7e0fc0fd07a35ced6ac03219541210a80372a10112212306af437214a010dc853804372152010dc863804b85ff5fb41dc1a333693363372251ae0aa3f70ac0a23670ad066f82bbb21d06410ae6a400197c063e15c41c8706bb83d03d44e466f7066d9984b9cbe84b6dca5a06db7216816497ab001978063d55b81979063b1bd03c43c81bc3fb2160172f57f06333163500ca8530419b163c362069068b15c0032e14c106ba0bd0193806bc03c1ebc1881aa200ec87304032a5c4113113539e9403fa1d41dc8fe7b07727f9ec1 0x177243c6f8241b290a74870a906a940623060fdfac1aae069bbf9d0864106392a179d2c106998377f064cc63f5a95e74b04fd81a6363801bbdb9dbc42881aa0069a2a579cec1ea8f74b0773faa681001a6227253595ca73a065729d281ec95419041ec1afd6ecea741090405f60dc95280437254e010796bc6b206498fa8fa01bbe068fc1a3d7a4ea8410905c940067f49ac03b29c41391d51c42b44817d49d81a660019fb067817c019625c03b728c11b7064f418f7060f5aa5a949a09951cc3f8706abc1a64535274b65ca2b0499818a23b2062e0984f901a396f600c874304b818d61d3286c16fe085b03c1b1b8065991b8018b8bfa904241001aa106b9819f45e9060dc9891b43e0193b46940029cc0c1edca3090418ef064d47846bd7ad69428c5b0182b251a46cc710187b7ef23a33d06a94ff54b459ca98ca773fa9e815e80787f606697217a8ec14350148b27a9d6810fec9680405e5069c81a700b4527854ca3b0428cc880067a978c18ad2384630ee06c941a3a0668819390b85e14f957f006432405dd8fd0eddf981920398a54c681b6c542a0436d88601016e819e5068841a72446d0029d4c410649c182b0609d9bc032a1d410feca78043729d6010dca768043729d20122d46679fa01868060c10e01afa065dc192e066e003294d413a90e20b75b50a02723e97bb0a5081a73571))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x43c01bc1e72579cec1001a7606ab01ab2071c019bd0b223307c2e27af2752761c1e952418a736923d06ad8039d0d413751cc91eb13b93a85e4ef8506ca81abd42d6fa854a71b04691cfcbd01b232f696ca43a05cb837258a01001aa706ab41a7166622e0ad066e01dcaf5ea89c09c43fb1da010743ff729c6412fe7a64e81733b84e4dcafe7b04187f3263a1369fdca7090419303b0201bf406ca01a25068844c48953912c94c08b83fb2520194ca53a06532a0e816ed3b506bf4d889f4898fa90594c2810f02710b94108051ba5320c681001aea6e363d66f3ab22e3aa33f00a5425051c14869c2c173706cb21728ca81001a62069f932ae5754801d50c4106490029d0d410d2e52d4590492db29d2816363a40019e2069e819212aa56d637207da5329ce8100cba710552e9ce81067e6d729ce8156d7f70c3f83ac37250a01630662550a42c5cf8197e06581191be007f5063ed59d8c402e551011ef0ff067dd1b039418687a610197c0d14fca94e73b0419f006ac98b58fd099185cedbd4193d0018b67a822f6fa069bc062956337f06b9c2b0ab89c4c0679819f63992d4ca81063e1e98ee10f8196e734ea8f73b041abd001a6d070ad8981a3106ba09f559019558003aa1c4106bc81ae5069e81a781e1070a4fa0aa81a3a13406fa9e85dc52a5b847c8fa4b411942f818610c02a1d1417b4 (cond (Nat.blt j 18) 0x1b4d863a04dbc006b8deb1cf81b23071a0dc9ea01afd76606590196a7a406eedd80195ae9bb13b9e89400feda4042b90a0777b2bdd6c16ac00b93220436e4ca015362a006fc4cf802d8c98136077906d32433f00a5435041b6c06c95ea01a805e5068f87281b2424197f06fec9f51add533dbae75b05594ba53a043650ca0100d95440767aa1281588a0006bc002150d4146206da81972000261500106bec19764623f8b6da84a06db655281222400064c419374819f700feca5043b294e01428ec8f75b04f8485b6068b47ac03fae9410a1a8ec75a0419f806bcffb1c4241065b5bd50e4fbea1314ec106c9d0eee7b212811fa0db9428049a13e00067b42b54b54941be31c0064a83fb5d601064ac03b71c410d6804004067a41979065dd5ff67b1d6810fed96804006ad41a7f06aec19e623c0bb7b67b80a52eb27e27f4028de4524c183237232e6fc062c002a1c0c12653360708c1abe3b128df8956906ac9d841b2d1c196167742da84e73b057d88d452ba00ea855041b2f063c419e10682fd4830761bb064160964a72b05ce9298006ad8cc94fc1941a3406bd9a8dce52940068e41ab3068ed698f89691cf82b41a2b1610f107088ff830716a24a412a073066d1de81a01b24001ab4069e01c7232733056306ab1cec1b2711bd59fc1b2d06b810c1bf4192f06d431181ab25a37350ac73d 0x12ffb21c241fec8749041c2406ddbfb1d024114032a5541d9eca5a041a036550a012da9c07260b3069e12c12ce9531c6c14b006fc81be5152d92dc37210e0100557f0d953280466e20019e90678fb23dd2c1d9ec85a055ec365506010db9528059f4006c9dbf01a6e060f8032a1cc106ee51c5e8dcb4ed41bfe0a800fedc60403fb6d012e5069e46a8d071d92882067e41ed3d49e128c1ae61ab4a44a94a11764e906d912992a81be6001be106ee81ae806c8cd8cd90ec81bfb3650a5069a803b71cc100ec736049d803b70cc100c754505dc818fa06e8d390406ed019bc06cfcb9819f052b0074100051c3fb104241428010fd3890911b56cc006bedbc01b2107d060b81a62060c81bae4667787224b43aa06df41ab506acc1ab106abc0195080100eb985054f2e179cec1d85e73b041c695e84752f6979cec110e8835672ffb214e415fa001d902b517a0c03a0063b81aaf5fc001af23a106fa89b4da52a04c8694b1c6c13f80675a7001aef06cace9cdf9db1bd92a1eb03c01cb11aa06f9c1c41976065d019707b87727b4ec9f75b05da41b2806cb8bf81e8c071d41b7006cc81aa806a981aa21b2066bd7d578d4c4a983fb6a6015b44331c1a36fb2a6815f5201aa8379378b4da82a06d3614a81a82c71b0763b1d6817c0065a01a591c2cc1f4da14f83b250a0106dd43fb6d2017a47a8371)) (cond (Nat.blt j 20) 0x1490f81a7873a073d54842b8988c36a06f8ffb29c2413ea070c50e818633e4061845a896ad3b247a522381c247791c1c264e507191283dd0c4241ecaf74b07b27dd2c176e12d0e10fb9328043b258a0132c5e0060e0cf829cffcb84006df10ac183b0054321051d1381bf090f533c32a001b7a76f0fc0f527b2bf9ec1feca74904cfc1bf816c06afc03b729c1070a90c81a6c72e073a53d42881bed4261ef070953a71b057f50994c68147506fde57290e8176b7f9070a52e5db48f11b53e6db69528106cd4cd0ec17a80070c01c293b23b46a116e1ea001c2f06eb5d981b71070912f10a5081fb9de14a8182e3b30f306c07777a57c06bdb6e75b041cb3072bc1ca50fed868043c03fb69a010785f35ccc41b98956fc036a158106af01983694ca01ba5e73b04a3a837b2b800ec43504306fb918c19650dba548043a4974b001c2606ffdcf41bfb4714e82b55ed3a83aa4f54ab070a8abbf10c4241473ba7ec4b0616e9ce811cba9926bd9ea75a07a9ff12c1001c2006d881b273f17ff74c956cdb06ac418979c1c3a3a406c901aee4e7dbaec7b054994ae9c68195ba73a0530bfd9ea85a04181ec419275ed0b30feb52804206fc819fa06df41a2e6a406006102953b0ec1b54e73b076ffa9681229001b380ba061ad306fac1bae7b573f3e7070c01a2d0af6ef529072a81afa4eb4b64bd4fd (cond (Nat.blt j 21) 0x41cf84ee3f9529216530a046801cab2a996ca32a040076f55ec1c787bc06ca01c7606c905956d01ba55e6141d223a41640d8d02d8ac40254c901777001afc0ab1818e200ca833041c6b01ed01db906c815dc1c7406c901c725b006e857881b26063d9dd81d3153d52a16126526622200edc83042001af80a7ec8f73b0418bd00ca831041c66001c7806ee91a4ff04f17067ad344efd4135081a61061fdb8c1bf42f81300019f806ee41c77071981c337ae06c8018367e057213b067a907b400c752107b714864157a066d8f060b0fe50444c919818747b400eb7320403fadd4106c8803ae55c106ca41d6826200fec8504ee01cab4fe0719ae17b0ec107490d7bb5bd061c4837362306c844b02aee7b1d281b9ec75a0419ab101bf0069b41c65b54ec3b05cd89ff6ff9d681001a7e0b00b16f4b87ec4b04ac81ba9001c62071a41c3806dc01bab06bc84b419bc00fec7505e955b419ad00ec73205ff8fac03a9cc8100eca77044882990d81c7f3e73e82fc0a9066881c2b56c0ac070f01a6406f9cdb81a785b30aa4f90ab4b201dec1c394f1074bc1b6006cf81b3a6755bd5ef0ba366a85ec3b058f12b4006085ead4f44982d81c37503fc3d825af4307ad074b41b3c06ce09a01b365e76b13af0ae3b45fb0bb0e0001c6106efc1ba377806ba82d530fe341c3612543206081ea94f018601a4 0x47d03d8bf80071a41c2d069a81bf206fbd4074941b305f1067b818345e6063a81ca306dd09ad2a588c1a7447946e3a253556612f639161071b4906ba81be736c07388183600ea955043c98dd7c56c40070ac1820072941c6706fc01cb8473072e81cbe5761ad489a529c1d231a200ec8770419eb060c578c18e7072801b71620063ac1a7147616c0ad67b66d3eb00ed877051a8df81a3efda710905584031d49413ec12900dc731059c42e44e97a589d8caa5b70ec1a95d73b041a2306f981c64071d81bbe27c06b8418bf060b6e7fb5681072e01ce762ed54ec3b0569e9b550a81001875061cee7b1ce813741613e0670001c22070e81bfe146801b65192c19cd1b01a6146a0c5c19fc3b29d6010f84795ef001bfc46a065bffa9c4241073cc006fe81c3606db45f03d81b614a9061dc18bb060841ca23803b724c166e62e00ea87304a981a294b0dc9e73b077279d6c100ca93304032e4cc100cb953040372a50100eca940419281631bd064d01ca442e3fc06ecc1ba364b932a0435a95fb5750c9542805fa07881ca4001ab306ca418ef1bd071e40072ac1de7070a41bed7e247c062b90bc5bc1b340dc93280535a406cc41b2906c9c1ca1537071fc03dd4d41ec9f73b05f8c3b2552010783621c5901cc4efb2bdcec112806716b062ec18e90639dfa41c730db9218076a39cec11b563d3a7))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106ff9dcea0b106c1009832004187100c7523045a41aee0ea6720b1073e81a62736570073ac5ed79d6a98d01d2906da9680eb448ee769ce81072983ae14a0106ed02e40071901bab13f06b2a24e06361e6075b06e41bb1541b6b062d7fb21c641241b3806cc1db01bff1c1968074e41a7219ad05fd090506c998cd2e8183a864c73b06d36a0e8106feea7721a81066dc5d00064a019e6071fc1ca90729cb986a81abc001927067941c7e067fc186b06fd89060d4362a06aec1ca61a9001c3d074bc183262a5bd06e904e01909ed2e58bc6fd8a16a01cf0195981c7d06ffd8981cf2060d9982e7b216812e332a3fd6ad001d2d060c18a16ec1d631b006ea019fc1bd158996981cee56406ff44071ed8901cf0060d03067998a41832074ac1bf506fcc1bef078ddab0ff158d9fbb61502416f172b16e001ba01380aa3ae3273fa6aa0019bf77f064fc4f0006af818641b3064f1c902a01c6f0db953806a7b1d6816a600fea9404fd43fa58e01b6d953a04183d0b63208040070c1726e4ac1b2074a069c206adc18f51a6071a80069b01c2f060901cbc06fd09b41a760fea738047fc6c154aa07498694506cc57c81b75624067bc18355e7063ac18ef074d868c1b7b074e11d95e41ce1072f4f110377068c41a2d0aa06fc023ef67f06f981b7d127060dc2881fd8e41c6e1305b306bad7cc1ce30f4 0x1068ec1a25064e418b3539742a0418ba069e15b41ce5743a10b04197f7ff439720a0436e50e010029088c2a3fb29c64106ca5eccd9018777af1f20a506f9c4a81d356705e5061e419a5078acdb96e5bdd38518400a61fa0698018a6638506f8290f18e282066901d75341aae001c7e110fc6e82947e530a3068fc18a563714d24af01ae50659c1a25072f88fc1b257a7070e86f53e88801ba91f55b7064ec7eadb69d281b4d952a057854a01873529073f80071ec2887d900a0068f018a263400eca8604914ae01ae10658c1a21072e88ec1b217a306ff36faa1a816ea281db8070c47e81870062899a5a90197e06e901fc1938d9ea74a047c878252e9ce81001c761f1064fc19fd072d81a370628c1bbd17107d2b44f266806ce41b33072f986234370c1db50d95438047d84e00072b109dfa46a5f0198d3a8186a4c1c2b1af6e4001c720759018670790771b100eda8304abc1ab81f363c5bc07490563e075a57c55e81bfd57976c4321f26e2edba719044cc59018e113208cf98e41869074940078b81caf072b419f6065d8bad4e6106811727b3001c6d072a418625b81ac2ab06ad12e41d01b7807306dc1698192a76c4ae1ee42e12a6be16116612f001c6c071d01ce6070c41861074f81a2d061cd8941e2e3272aa06acc1cc7b81bb324e943faa0e013a86b43a90fea82804ea41a793ad) (cond (Nat.blt j 25) 0x41853d19fc9a08e12d40294c801fea521905abc19e13c1ae906c9c5075e41d7762f0eb209070ac1dff077db6dba96c12f87fe1ff06b817e818fe6ee56f36a063b214b286c1071d87e5c97617a8ec10018b5073f01ca50626d3b99e58adaac1c2716a0e72622320e50700611bc341d280c1df25e853a7fb4f652c52d06ebc196906dd419bd06dfd7dc6c8b074800321d041063f0ba50d019e62ea001d7c062cc1cfa0728c18194ec6776a90e52602300e300a731107fb28c641741dfb47d23d73315fac1a7f061b54a14a419650095320046bc19b806de931fd1818ac062a818f8fa43209048ebb1fe92c10018ad078d01caf6934e66716a323a0bf6419eb1b1009852204333643742f2f9072c0f8c19b406dd8ffeca109041cf606094b80f0018aa5d04e366e1ae065c80150c8c1465072ad9fc8d82ed506feca0638d31419bb34182300dca4507b72902416e0066a419a7064841873329710a047cc0062948c82dd1060ac1b6f073c01ca72d9ec1bf700a7411041a2e06ef87076a4025504c10639d5d90ca842c106698187c329740a047b80062801d7d07288d199d801cc80414b866322c06fc4193106697fb2906415717f80639018be529741a04186b064f47a870609c18e106edcca504281002b48a07e02ac706fb41b2f065bcb99ed46079f41b69075e81cf0520076e119dbf41c7d071 (cond (Nat.blt j 26) 0x1071f0fca5d73b046073a01c7f064a59dc367567bca8d73b041bfc076f01a32001c79071d41de3071c418e7071bd9d03ae152011baff72281001f27075a41801922071a058c1c72071b818e2221ed9f75b041dbf6e4077841c6b071bee7b296817a63f6c85d73b04183566d72b66e7a766fedaf73b07fb69c241063fc19fb53b0ed96480458e5b68ca81077b0007bfd8060981c66071a81db86bd076e802150c41062fc1ea5062ec1e76070fc1c63b9dca5a05ea99f1a95bd1ba03ae95201073901c3b4a1535cec17246a5071bae7b61681724ed8f73b07fb61c24100dc8330419fea4c832a040076e01d37381c3e567060a81c3a00d7535041c3b4bf381bfddca7109055d7f29c42410eba7380436e9ce01edbfcab041c66b9dc75a07f71c424100dc71307aff72a81fed7109041c3db9ed75a040076ac1d2a0f51001c840c1070c14e4206099ff04acfec9a0007b983bc26a40768418e537d070bc1c310f326e1e83643ba2e8062cc9f84a9dcc00749c3b83c89b41b41b0198c0768018e437c094dcb9dfe8d8c0062fcb075fc18e306c0656350f126c23c0ef06b06cbc27f952b3b84ab7610018be06b0644f76a20ec281d7e06388de89adad019e65254b286c1064a41b295300ef23a0ed0c1e274a926973f07280ed818bf060855f3b23e9ec16f21ba06b91ba81d6b001da4075cc18bb068 0x41f3c076f49bce9e107282c106a8c0075ec2b81aa442c37706ef003ea1d41edcfa7b05ee0c2c007dc81e35065b42adcc02b01cbd072ec1cb9072dc1cb3078b41e2b064bc197107ba81d386f650fc11983ae55201141d3976859de1ff9ed9fd0198906f95da73a0403728cc16ae06e069a254e9c2c11b0078e81bc1b8cbc1cbf069f5642537000196807db4299cac1e28065b0f46143b072e0fadaf81cb66b600854250427f96bc072f41a7b5108cdb8007dac2901cb272907898196a074c41cb634fa4fa81cac072c0cedfca9a043b65520195dc73a046069bd4861c2c1077e02e548601706edcf73b04495dc32a041a39001f01a36070d3fb71c2410edca98040072843070b41df10699c007cfc1e1bf41dfa072801ca8181cb60daa01cf1061c01c72a3dcec1070ac1def069940076072a01df60729018fa071f81d2543fa85f73b07b6fea2c1001d7c0730660728d6b0186f071ec5d81ca5077cc1ca134c201d227317e7fedca790772bdcec12f2072a43dcaf75b051001f36072841def071f41cfe72d063cce07ab9ae81c776f4073c81ca9ebfca8a07297dcec12f5001f3306c1403fb71c1061c5bc01ded071cc1c79071ed9edcec18633f01783aadc8f73b041a380ec832804007cbc1d35075c41a01c785a1b9da75a05a5e3071e41de7071d418eb07a99ac9bb01de9071cc03fb70c1))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x1060ed6c01d2d1270b3dc7fa4b040077e81d310670f1481ae70a0fedca0907fb728641fedca490419fc064a168193bd46d5dd076d019f606789dd0d079c01e232434333818eab5ca74a041ba9071e41881dfa0e7064ac1d2b076dc1e80074d01a7a076c8032e84c1071841aa1068c41a7d0639cf8802e54d81438077dc2e4c820185ca74a069d0c8241001def0e6541dac06af0ed419f4578067a977ad076c3fb71c6410720748c2fd0a958c1a7b954ca1b0401d040c107aa800748838980c1ab82d1076a019ea066d9da1fb8ec518419f0071c9cc02070e0706389347306ad019a677f001dea0e15c03fb714106ad897ec5720798109418bc06df15062a82ea1771ce810a6073f59254ca8106b7b600db856041ba747a002f12066881c6c06ac81c32070a819ec062e018bcedcf75b04dc91b158019b194dc53a05ec83b650a01069940076941de138e9cc06d801be65f1062d018b83fd469070981a6e065f019ae2b806ca1ec01e25fa7421904e8418ff5350719ddd14f01aa9368072a4afc1a63001978302d819b8067901aac068d96c5db9cf09065f01e38101be437f3a406980ff43141ca876c07d881de3077841b26fa84109041aa9001d7a15da81f60077849cceac606aa00065d49076802cc19b5068cd6b9ce5dac19e11c87bfedcfa8b052075e03b654a01068ecfe21c7282c1766 (cond (Nat.blt j 29) 0x41e720a09c196906407fc9f9c96bd069940329c541078a1a9d9e81cb606ad81cec6757f8066079b41ebc065e80321d14143543606c06ccf721c4241067dc8410905fdf690c8241639841a042d8c4201537002bc4e41e6e069075c41e7077000a854304196007ae81df6069901efd06b985072b81aee67f42f12d079941aa83b2073801cbc06bc1fbf2975d2c1141eb36a3067bc18633672da9818a106afffb695241225b694e810019f61340aa07be5cec1e65068d81ee307fe9707f95ee81901d6c079addac1e6907ad81a626697ec07ad01eb0066e1667b1296f963106a99e846f4b72d072f0a85faea17dd2c1060fc6061ec187dc85d74b07b6bdd2c162f96da43a059fc3b658a0106adc00a406af1e075981e69075a03ae4ca0106ad438019e967ccafd74a0772bdd2c1629070ac3ac3bc012a0a000dca73059075841e6076007aac1eb8fdca74907fb69d241141e62075841aaf0ba676ca7fd4b05893f50c8241c85d43b043900123061cc186dca7ed4b06a1750ec1fed4319040075067841e28076c41dec0ff7b7726078c01a2107ab81fe5642981b041faf7a4074d81e35064981ea0068b03b71ce0163663706eec1a7306afc1ca900da8750403290541078a0021d05413f0064e01aee0eb8718046c87da4b07fb690241fda410907aff6a281074bc183f0019b6079d1eb03b721601 0x41cbe17f0a27ba76f6a707bec5a44729063c81941fb0078b41de46e816a062883ad90a01fdca53905db98f40069a43f5fd01ef81803b2a1010eca8680418f50ec8528041e27076f85a01a7a07688187c00fda75041c690af0659c0069903e1fbc1ef3076e81dff0c1a66069e1ed0187a7b3768071a05998dc1da2caed75a040069883d81f2b1a07ed07bbc1e212f96f96f516400d7313041d7dfed310907b2bf5ec1c85ed3b0418ae001f34079a05ec3c41f6007f076cc19a300dc871041820077bdfa01df700a7505041c3706bcc1c3572b07e0eded8fa7b052dc8fa7b0490638418a5feda319055c85da3b04507fac1ee40feb64804da2dbb61681070f614b686c16eb6e70039c1a37074841a350699de8c18697a2070ee15368ec152513e001eb607ba43941c7900a752504029cc84107aa01df00769c1af50698daf01865070dc3ad50a0147300eb75407aff71681ebfda7a0715368ec1070f00078e02f5b981d418af0edc968041836077a5a901eb7060f81c30001a27078c81f24075f5df4196d069cc1a5b841a69060b06078b5ab01bbf09ffc8160062b44941d7f001e6d0ba078c41a2616463f7ea77c075f1b8056ab070881a5ff19f41b2e065b01ee47b17ff6fa068a01c81de7c87da1b0418adfeda1090400b7078b81df30688c1f20071069bc1941a63075e5da01ef007b8c1e78)) (cond (Nat.blt j 31) 0x4186d0640759c1d63074fc1b2106dc43b714e0179506581106ad0976900b432606d32a0a8106a92d3254e8106bd4037254410a1ec6b95d06cc19b8073f9cbc0329c5c10ac062c81b3b07ec2d3294e81341a8e1e8064d2a0b5c6c1007a0283c66d07cdc1d3a0799590b286c10edc6480450a70c1cf8feda71905ca0192f729066a41bb7079b81dbb73f007901f33074c81d3ac6da75a0419af069f46a9c9c18ef06ed4196d076d41e6c73d001eaf1e2074c01d3473e06cc81b6e73c079ac19a6065b0192c063b8612a94da53a0400a0a44d87803c02801d7006a9969c183c4ce1419300054327041d2d074c41d35077dd391fc418b70a0dc87260a07a567400dca5305eedaf75b041d7d0649c183b004c81abe06cf01d2a074b81d3206ba81a64077d01fab07f881eb7078fc1df60eb9538041b39069fd6ec19b7066cc3ad8ca014bf7ec07b0749adb214e81062c6db2a128106ca0fe569a10e9c6c1723243b210a01061c45a72135cec1cafd75a041db2001ffc129181d21074a41ae10730758c1a7957a060bc1a3b0e3079e43b7212010edc8680418f906ae5dcc19b3078d01deb07206a9c1b21062a613294e8157e1610eb8428045bc0069c01e7f12406e074f81abc0be077981e236a97e607cb81834066d9f941a326beb52ca1b041ab507fb002e949810ba2108040328854106607dbd06f1 (cond (Nat.blt j 32) 0x4abc3ac02aefed87190402acfedc4190402aafedc3190402a8fed74090402a6fedc3090402a40799002a3fedc1090402a116000a809f8027ffed410904006cfc18b5001b3e064d0006cf418e8007c188801ef7e8007b818fe007b5fc001ec09421080401ea065b00273229009c88b4027100fedb504026f00feda304007cf003b66141001f3e460001f3d67f001f3e00ca98504026700fed7304007cc4036a5c41001f301b7001f2f167001f2e00da87104007cb15a8007cad0980079f56f00079f17e0007a916cc007bc803699541001f254f7001f246eb0028707f300287e5fc001ee676e0028b6009853004007ce9b8c007ce5da4007ce12f0006bc01835001efa00a872304007e95984007e91b98006badae0006ba9cf4007e8418ab001fa0007432004007bc5e80007e9c18fd001fad00c731304007eadcbc007ef8031cc0c1001fbc062dc017207ba47f04b01e7f065901e7907cb41daa77406ac81ca206bc018a2b4ca83a04e065ac1fa30a2d4b078cdddc1b6700ca714072b69c68107ef8182fb4c832a05bd51c9db450658bb6bf5ec17e6073dc7d46ef20f5c6c107e8c1f7607efc1df806d99ac8da53a04007b845a87d01e7106aa81c7a06ba0187a6f177007ee428a357c307c8307dd36a14c641072001d6406d881c8900283a1671f1121079b81eaf06bcc1afd0b1076841ab75b8 0x40063e41c7e070a02f418311350a2d86cc19640098c1f6b0a69c28a20a1901fb607b85ee070bd073084c05c819690a2cc18f80098828ff183b6d0a010bb07ec81a6b0a1881ebf07ed028a0161181fae1c3081d23061d44dc1bad2c00a7941df60619c2c01a7a06bd01f2607ee418aa00287e0a79030b9077e41fb2069fc8fc28fc0a6943b6d920113e0c1f661270b30b20a2b828aa065941afe061d46729001fae0699c8f41fb0069d41a7d0a0f81ebb13d00dca13041f6407ea418a406f884c819ec1b3076c81c200b513100da7110451240b00af0a2ac28a706588306188c84d8c2ac1872068f723b69e81077a0007eb04b428ee0af07c1370bd069ccbc01ec2a65b69ce81073c800a6841fb407ea81e7d079e41e6d13b0828ec073e41e828ea0bb07884bb81a7106bcc1e402fc0a706c9b27b5d6810ec964804027957700c8bb7fb2e8100c80be402ff27d00bf81a2600bf4aa802fcedfca8a0402fa068d802f9edbfc7b0402f7edafc7b0402f5ed9fc7b0402f3ed8fc7b0402f1edbfa7b0402efed9fc5b0402ed23300bb04c002eb2ad00babb63dd6c100ba3b5ff12c100b9bb73dd2c100b906d002e3ed8f74b04006e8d0e802e0072e002bf072e402befedc8790402bc072e802bbfedc7490402b9fedb7490402b71b100adbfb61d24100ad3fb710e4100ac87b802b1fedb719040)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x43cc286907ea01eba07198cb90ac8f46d8027d07e941b7513713729d0641dc874190418b206acc4f01ee107e943c0cac1d351c013427a07e881b721680748029310a3a85062c4cfc0329d14116ddca4109043ba14e906c1001cfc0eb1640a4b5b137078901cbc074c0497f72842410e506abc1f7f32527126e270005d09d01f7c161072b85ac1cf2065e81c381c3b4186128287f07df88e01cec0ec06188407bd01cb60a1e41c205be0a4ac30a3a82871dc74109041eeb07b9c1ba72322393ec32300207bc84fc1cf0208d81bee072b8292527207de81978072b01c360eb060fc5c85a45079a84b01caa073e028e206f988e4fac03c1cab070dc3b84f81ced1c3ae50a0106e99cb89c01f780a1ec1ce80e8b6c842a045bc59803729d41079981be40708829640eb6438041f77065cc4f84e028bf749432a04196c0a6b028ad066e01e22077f8192206f91fc46b8bb4bbcbf06a46a01e3c009ac1f73138065c4906ffc5ad0101aab06a8c307ab41ea9073c41cab072fc1ca30a6ac28680828bd065b419b756c1a47f017e1bb0700b806a9419b9001eea07b881ebe0a1bc19f15b406a9029210ba077146009a41aa106aa43bc1f71136065bc1ca3070b4388183616916038032a05810bd0a2e018fd0be1429fa07ba0010c40c10a1b08b8193007afc1ebb067b81aa10b707400a41030723690681 (cond (Nat.blt j 35) 0x10fb078841d690a4cc1c2906fc403b6e0c1060903b614a01070ec2d81f2900fca4504016740b06c8c28ac07ba469c4e01fed13f0a0d05e819f113d7736fb7fd7fc28d0a4c41f31182cf6fb2a28116c06ce2a1bdd2c1fa85219041eba07be81f306f90a4b25a9d0e81521063ac00a1d036e10e01feb874907ae3dd2c10a2d01f2b00706be8282b071a84f8372a5a010a2881ebf064984c81fe31357f30a3d81e6706cbfae3dd6c10a876d00406bdc1fe11337f0fa854390419b20a607ac0286ceb8fa7b0402b007fd41fb81b007506e07191d345c81f300a8a9a941a3d066c84b429f8b6c874a0419b6184da854390419aea854319045d01eb107abc1d67068e080639190fd1a125a801ae72ab0788c9808bc00a7d0ab01fb40a3b419ad0799818e32743715fb0ee1a0075b848828fc1aadc85319041ae533b07ed402aa0a59c1fe00c28eb339079881e6406de2e371d68136e07a841d6b06ff428f900aa01fed076c819a81803ae150116e22cdca320906d5328ec10111a42a40a5841fba07eb029230a3d828ab0a2a42a3a066aea15086410a8983f060a0ec30a282e1f712c1077801bb007bb85c01d280a4e428f22c1bfc76b3fb00187407bcc3ae10e0107bf01efa06ee81bb43650eb8538041a2507aec3d0027e07e9820a1ec1efa07bd84ec1a25062d41dee2663635ed1620e0068901ab8 0x106aaff2950e4106dc81ef8a54d73b041cbd7ac5b3078f5df0036e55c1b9da85a044e03b729601b54d73b044e0282b077d4aa2e7b696810a4b4282c075e8aa45eb1535cec16f800c0a584287f07acb2a3dd6c10041770041740041bd004072fc00c2a7900307bf40101e760031a90021a9005f41981b390617a90a388286a07bfc1ca9065985c97381f75072ac1aa21b17a0069849077fc293607abc1be10c03f29d4107ba01c6c071a08d829647b2076d8ee8006406cdc28680729c5edf0a3801efd065905c0c1c1dfd0a4d01ead07dcc1ca91af068fd50a085e9c39050c4cc3ac02e9c4c107b99ec01c6a23400a141dfb0e60ed8548041841b340a1941ca41787028bd07be8196116d0a4c41eaa07ff838436e9d60107dbc1ca51ab068ec1a7c7a3070dc1c350ed842804293e7ac076c01fae01e06cc460728dde06882862072841f6d069e81ffb3cc1756428ba07bdc193e16a060a8df019c036e148106a067b09c46cc1eea0680ecfca3209041c350e00ed54280403b6150100a17065406cb028b507bc86c05841ff677c06094293a0a3b41f3a0690828e507d901f62070881bfc07bb11841a818b507c904f41a6e07ea0eb8ec02e4024287f16f61306cac28b407bc46bc5801ff5060901e2506fd46d41f370a5f847b0fca4109041fb00b70dba438040541b2807fc860a1f002e1d0c1)) (cond (Nat.blt j 37) 0x429f62f00eb5328046cc1aa8b53d71b072a35d2c10a79c6f8296306ab00141b61ebfca9a0403f21dc1a96c73b041f380019c1b01981b81bd6079e41bad06eac1bb33c1ee707cc41ee94c29b5547806f81d290748c0250c9010a2e428b70a2d44c01c261730a88c494607e806d829b210297735e985d4ee41e340cafc1832241e3206fc803b2a58112e001a41b01901ac18c407df86d0c4029b2486f41d200749828b51711234c29b0fca853904297429e8c5c828ac1b906ea41f2f1e6b85d73b042a6d069e41bae07b9028b507088ed4fa8c0688c5cc1ee2079d029f31871af34006606106806906024d0a6bcf1ba073f41d230a2c85b848028b01b706e9c1ee107cb41e73076dc29f241f06ed42a6e0a5c82934201dbf1b1069e01a227a11721700a2a8ab4c952a041e2e3e8286771c95d73b07aff726812b7b6ed75a06dbb696811a91c00606c18c189a2990a5b3f2148641fca82190450a69c71b2073d41cfb0a2a85983e01e6b0a4b01db71a97791680a2886bc1b7f07c942a66069c01bad0edca6804f82d3294a81067e05a028a607adc29e84224869294b5c6c101d078d4292e0799c1db507e94292cca8f74b0406c1e65401a7106dfc1f2306ddc1efd00fca85041ce4ca8543907f2150e410a8f41aae854e73b05ec041e00c1ba9069a428397b80fadbeca5a041dfa014542a3a (cond (Nat.blt j 38) 0x133706bc02a24078d8282a0a6b41ac00b406f0bd07ae429ae078adf9980789c1b089ccb8182722e0699c18360759c2a3006bd75d0c42410a6ac1a400b40b206d0bb0a1dc1e290a7881a2c40fbd12662d438c220341def077b488c29fb0782828b932ca9feb6a041be80ad0609003f2a5817e222a0fc9528041e220698888818310758829fe078c029a7141a4ff11e01db695dc43a04242207acc19029a80a08c01b51e007ffa571d0e81002d01d3e0a89c1fa0076e9095dc74a041b70062a829a4002ac2bc2c82a48f43b698e010eda758040369c4c10778429ef0a7c43b694e010778829f223222c00fd871047b81dfb0a6d019fe00eda9404f803b6a5a0106dbea7b69681077f03b694a010eda54804186c079b1c0ec9528048bd50a3b8cfc3ae54a01075807dc1df6068c04ac29bb38907dc81f6e076b14c803b71d011770c18a306b8c1b41879068b829f80a7ac2e47bd7c01ff385d743a0468405428c28e00eda8580459c1be406cfc28a4ebfda5a042972070b9dc74a04be41feeb54dc3b0429e501007507607e062e41b200a2c428af0a69c58da9028a01d0f81ae46607e7ebfc85a050b320b5c6c12f5079e3abf20a8106ab429acd74ea2b0429e01c1df20a5a400780702c1e429bd241f61062d0a06bec28ac0a6884f980a1edf881a2e771ce8117f3e14383e363a079d3aff29681 0x136a0ec0accc1822076841b78102a3f06dcc2b690a7a829e807cc41eb1da84109048f94f01cea003dc2aa007bf41f25077e4afd2e040a7a01b710a8f41da1ca5431904296706dd41a67075fbaff6a6810a4f000f407cb01cf007ab3f7104241003c8906ab01ffa0a8d800ea0e80ee0f106a101901889d428ad078fc29f80698819d700ed87504f07ef01fb8352cc29af0a4dc28ee076a898421c607fe02a34003983b43b03bc3a02840369d40150b4b10a2a82935076a08fc1e3e1730a3b029ed341fba175077d01fb62a8078f029f5068fc18d08819029610a4ac292906d06c906cd2bc1c300a3c01fa006e0bd06f06c367439070a96c42b042a33fdc421904283a073a029bd003883ac18e900ca8550418be2c1aa4ca54219043f48cc29fe85dc74a041d220b01b40a8ec28f2062fd8cf710c4241121b85dc4b0769ff12c15323b5002ec38c390307eb003f21d4107ebc1b67077a4287f078c429ea068d183f7781bf106fbc1bb1101ba00a6b829360a6d01e3922b7ec0a0078b4cd08b4182d23406be4183c075b510a8d818ba002e43881d0287e078c029e9648070a01d9c26a068cd73f661b276071f01c7a0a3d43b6a1a011a600da8550428e20a6ac1e3622807d090911f9fa400bd0710bc0bf07094287b42806db50a81ebb47800fdca104b9429af0919429250a2f01d78788bc1a68))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x65b714e8147e22b004c82a6107ff8186d3c28ee07a881b750a8fd0f86065eee7721281dc8f75b053c4292e16e7b61281274842d71b040190e11e0894012c07fe0906ee83477105065d4012b12807fdc80a39c1ce50a4f13ac8f93a89c11d93b2a3b5d681073882928b9ea84a042974065c81de3a94c73b049e42a35079e001240b91270a0fc1ce10a4e87b0292907a841f3f0a7e019c1de50a0f42aae07f8c2b690ba32080460a3881e78079f108829f172200b9534072a35d6c1a8dc75a0429fcb9dca3a042876077e81ba34e2076a899c29694e5003e83f84842833181dbf0a7a8036a54411fa079e828380712a40aaa50881df607cb88dc2aab08287406e841da80a5ad2ac1cb8072b91ac8cc00fc0ff0fe07cb41df5079e41f370a7c02837072e42930076f429e80a99429f80a1b5bef2a1506410a0a8282c0ac8c1aeaa5dc74a048c11a0fbc19617ff064fd2f92bc28fb003d42b83e43f01b4a801bcc2e40aa949981df207ca88cc9d0b0a4e478428fe0c1e76076e81eb20a0901f340ed9538052a83b01ca50a7b08b92981da306df0286f0a1a4193d069003cc2b03e81b4a2e22642429371bf0a3f02aa3079076f01ac9f88c49c81f28077f01df0263092a43ac182322d23c06edc1e7c0a7ad0f81b7443d0a9801da4003e49842d898890aa881b0b8498c8078076f429340720c28f7 (cond (Nat.blt j 41) 0x106e88af41e260788029b33bd070d8016916b1680fd5c2aaf2772a14e410a6f41cb40a0d81bfe2b206f0adbc1b79106b6ec85a050f429a206dec1f770abc948828e5102b56fc29b00a59c1e230f32ba3e2da542190400f94e71350fca5480401651642a60a0a41cabec8fd7b041aaf0058858c580f0aa9cb06f9c412b06f942a783290c186a1770ec107fb8a84acc1c6e077f029a9005844f82841c6f073ec29a807fb41dfb2b2004e43c84fc4f4806f901dea30aa0aa41942c4b80b902b650a6cc297d0a5ec2fc1b6f225a5dc73a0429613253220a09c1ee107d22f231141f7b101de7077e41bbe2b0081feb06ed81bb5009f7f70c4241071a53f8293b002b760a68c1c68070a89dceb419323ae004e03b71d6014f8073a09f018b34e5077f01df406dc0aac01321301390eb13613878037294810778829a9102a7c2a00a92bc0a0901fb606ee81b6b0acf429ab0a5d4297306eb81bec1fd0c9ad28d0a81cf00618829a3061841df22a906dbb6150864126e060e53a53e02935004b84d84cc4d41be16ff06db0a9c1df0077a829a11ed073b8186e4a123d0039c4d44c9a0a1b4286b0a19c1eaf077cc1cef07db429fe0a7e829680a5981d42b6b0a89961fa22f0a4dcf07bac28f107aac1ea90a881cc42a7549300da851042a2d0a0808bc28a806dd01936281e300ca941dee0a5fd2fc1cec 0x112d6f3072f019a2077a029ac27a47e0a6e17ec3a401a4382a7e07bec2ab4782af3741e41bb4082bb60a8cc18b6072ec8076a428ed006ac2b3b0a6d0bfcd0a9f5d0abc8400c74300428eb0a1df21f712c11fd0c2a360a6a14b801a92fc0c2b32682aef641d4d982aeb0abb419b70669c29ba555aae7b71e810a69801a01a71a617e0acc080a9e0292973b0f832b2b607bd42aae602aed5c1cc2bb2063882ab00a7884981da30a39c7074fea5710ec10fc062bea7721681fdc87490559429a25fa536c87ed4b0614b506c12e8006841b4cac2ba406ec018bc1200769520ab9d12ea0a606ea13b02b8aac1ea7063005dc68110ab981ef80a9bc2942a7900a8541040369514100da84104032a10c1301941eea0aa8c032a544107c0ac90cc82a720670a3a428e70a38ea1b1d2c106ee01f89f3697dd2c10a6b029aa0aa882865062f429791420628818a306e813914e03901e770e3005bc18e1187c8ed74a054e0af02975852d71b054a0016f16c0a9f81bb9dc8521904a9d4cc1ca05350a5c80062f17a7723dd2c10a5c14cc017107dfc1f6d07ba42a620a98028bd0fe005c05b5c0aad01dfa0a784e07df870add429e3081f3e6ee0a6ec5078a81be62e106e98016716f16816c0e02f307435b0aacc60add01b7e24283300fd8750429e1072e0283a0708b72a0864107decad49143dca5439041be2)) (cond (Nat.blt j 43) 0x1c87fc4b061769ce812b952652e063ed5c029f42b70a8bc7e019e6ba7fc4b04894af0009432100799e1ef1e81eb1a12c1f3d0abd820ab80df428272fd07da42b33067b42a2c2b40a7c55b418f806a52b2b55230141ee1a048a07d81ad08009432604cf0031d0c41068c4e801da60a7fcac429ee1440ac842ae50a1c8296000c543304b8c1a34b9dc54a0401e959f941c2707cfc6e418f2006fce17a30407ce9ab803250c4107cd42aee07cc402550c410613300ace4ab1bdd3e8b944c001e45091e31e51e2485dce9829a107b9e1f10c6812fa2fd0b1b83710ca010a4dc29350aaf02aba182b620abd02ab400741010729d08641070ec292f0adb0ca81a01bff079fc29f40aaa8a9829e31b10688e5769d281ca9541904394a940086f85c0b0a5e8e98ca01ee02f736b07fd8e801f380ada42b22063ac19bc0a7eca8c29e0076e06b988818e70083003b7290100718192c0071ba00dca81040185a803f729810041680f90042bb0032bd002329006c81f8bec2af60630abe018830a5b81eb437a070b0bf02c220aa8c1b6c0aa841fea0a7b44c41f6a0bf079d82ed5ccbe029b0076981da4b9ea85a057d418ba006c069c1f0db42af20abd0be510aa84a102066f819ae0f00aae42f41bfb006bc6983402aa00600aaa02af507c9c2a7e441ec2af32f80b4141eb70a3ac28ef0a1dc2f3697f12c1 (cond (Nat.blt j 44) 0x400c7bcc8800da4c1cb60030a9e000ce8c00c8e5306fcc00c8d41ef60023e9002aff102008b92288ccb13b082b660ac981d41841d82a37069dd6cc02340a1b01841fae7240031e51c82fa3292f9599c2a57212c10050c03f1514100406100c543204011f0a5a400c29a00020b2cc01c88c8146f0fa02b70581eb40a8b16a02064cc1fe0072ac1eb20a9d56d4bc029620778800c62251bb0a9eb2a54c6415642ee56b0033710031ff076d800cfb400c1ccce800c88c29bf0023e3007e01b82c7c07dbce0abc8d0a88c507d94da420ad9c707aac2a7406ee87c4ae0197a065ac1c37372007dd2067069101f6e342af10aea4297407de0296e07bf8293c009543405e896f803f2114116c2e5532007d01f6b282aee2429ff0829710a5ac2af65401f307da890abb480a7f850a39019fd0940a9bc00681f21fb06a1f81ad102875076d42ae007dbc2b3b07da480abb070a7f42c31070ec28e3067f6e76a12810698c1c7c0adac2b3e1290a4b0bcd2a8ff8207da8dac1eb40a9956941db22e0006ac2b265250f22bf007bc7dc19c7c47d47d01f66142ae91029fa061a84d8b98afc1da8b9da74a056881a6007ac65369ce8136752207d9801a71f21f52fa2ba0a8f82a320a8a0e901eaf076bc1f0d9828a10a58c2b2a0acec6f40063187cc7c06987b47d07ac2c623a20a0b0ec8c881f6e0a4c02b38 0x400831c99c197400423d0c1971004301ffd005075078f80141c0010988287a0040acc00102a620040acc000c2cae))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
