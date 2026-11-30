import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,true)],[(1963,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43b4261442010048c19504201004ec03b72d41004e403b72cc1004dc0372e941004d40372e8c1004cc0372e5c1004c40372e4c100400cba94040000006f04032ea481004a80372e1c1004a4036ea1010049c036ea08100494036ea0010048c032ea10100484032ea081003fc032ea001003f00372dd41003e80372dcc10038c03ee9d410038403ae9d41002fc03ae9cc1002f403ae9c41002ec036e9d41002e4036e9cc1002dc036e9c41002d4032e9d41002cc032e9cc100e00eb97504038032a5c4100b00db8750402c03aa1c4100900da8710401c032a1c4100324008a00314008a002842dc02ea1d01001fc02ea1c41001d402e61c81001cc02e61c01001c402a61c01002b00372d9c1002ac02ea1981002a402ea19010029c02ea188100500c98600400c02e6180100000003c1062009876404007d00dcb5304007c00ba85604007a00ba85404007800ba85204006000ba757040000007f05500987540404c0261d10101400b654404048025951010100096542040380219500100c0076540040107009873404000000af04021d0d4100000007c10098724040000005f040195098101900dcb1304000000df0402e9c4c101200a32150404001cc844100e006321304030018c844100a005321304020010c84c100600432110401000c841c100000027c1003210304000000cf0400002fc1 0x10cba8580402720eba8480402700cba8480401620ba964804026c0ba864804013e0ba95480402680ba85480400888001f322709875480402280ec65480402260cb65480402240ba65480402220c965480402200b965480401fe1b909865480401fc1b808765480401290cba9380402330eba8380402310cba8380401ee0ed87380401ec0ec87380401ea0dc87380401e81eb0e987380401e61e90d987380401e41e70c987380402230ba86380401a21e309876380401ff0ba85380401ab1bf09875380401fb0ba84380401bb098743804017709864380401a209854380401b80c654380401b60b654380401b409654380401ed0eba8280401eb0cba8280401e90ba86280401681a909876280400b90ba95280401e30ba852804016f1a309875280400b30ba94280401bd0ba842804017d09874280401390986428040164098542804017a0b6542804017809654280400a50ba93280401af0ba832804016c16f098732804012b0986328040136098532804016c06543280401a50cba81804016509874180401210986418040085b4013d160098731804016106543180400fa098621804013d0654218040124138098750804013609874080400ff098540804012f13209873080400ee0986308040131065430804012c09872080400f50985208040122098320804012609871080400e20986108040) (cond (Nat.blt j 3) 0x13a11f8db7321904014688029d8d410031a400a753504037b1f2368ba73219040379a963219040377a863219040375178d763219040373fb53219040371eb5321904036fdb5321904036da95321904036ba853219040369170f75321904036716ee75321904036516cd75321904036316ab753219040361fd4321904033fdb4321904033df74321904033be743219040339d7432190403370f67543219040337edcb709040320feba7090402fefdba7090402fcedba7090402fa32fdcba7090401b9fed75090401b7feb75090402f4dba74090400e3fe764090400e2fe754090400e0fd754090401b3fed73090401b12ffdcb7309040172fe73209040170fb732090400fee7532090400fcb7532090400b176432090400b075432090402f1fdcb1090402efedcb1090402eddcb71090402b6fba71090402b4eba71090402b2dba7109040169fe73109040167eb731090400e6e7531090400e4d753109040160fd7210904013e2a6ba7210904013c224a87210904007475421090402b312af7321090402b1128e7321090402af126d7321090402ad124b7321090402ab0ae76321090402a90b075321090402aa0feba880402a80edba880402a60fcba880402a40ecba880401760cba9680402a00fba86804027e0eba86804027c0dba86804027a0cba86804016c0eba9580402760eba858040274 (cond (Nat.blt j 4) 0x402b4632710b0402b6532710b040324327410a040478fedba79040476fecba790404744a9fdcba790404724a7edcba790403ed4a5edcb9790403ec4a3edcb8790403ecfeda87904047fdcb9659040266edb865904026447bdcb8659040262fea8659040260eda865904023edca8659040473edcb74904043cfeba74904043afdba749040438edba74904043646bdcba749040469dcba539040467dcb8539040222fe75439040220fd75439040461dcb942904043fdcb742904043dfdcb71904043bedcb719040424feba719040422fdba719040420edba7190403fe433dcba7190403fceba74190403fadba7419040376eb87419040374db87419040429dcb82190402aafed72190402a8425dcb72190402a6eda72190402a4eca72190402a2dca72190402a03e8fba721904027e3e6eba721904027c3e4dba721904027a3e2cba721904027833edb8721904022efe76219040232fe75219040230fd7521904022eeb752190401b4b8652190401b2a8652190401a4f7542190401a2e7542190401a0d75421904017eb7542190403bdfed32190403bbfba32190403b9eba32190403b7dba32190403b5fe832190403b3dc832190403b1ea832190403afca832190403ad224fe732190403ab222fd732190403a9220ed732190403a71fedc732190403a51fcfb732190403a31faeb73219040 0x100ec2196dcec10179a5aea0e810179256ea0e810178a52ea0e810178192ea0e81016f952ea0e81008fce921969cec1008f61929cec1008ee1529cec1015d55e19661ce81015cd5d99261ce81015c55d15261ce81014f592614e81016ba56ea0a81016b252ea0a81016a992ea0a8100dc21969cac1013c21d29cac1015999661ca81015919261ca81015895261ca81015814e61ca81014f90e61ca81014d90e60ca81015d4fb1ccbac6c101582e9f6c6c100fda1cb6c6c1015bcf99ccb6c6c1015b50cb6c6c1015ae8cb5c6c1015a60cb5c6c10159cef9ccb506c1015964cb2c6c10158d8cb1c6c1015868cadc6c1014fe0cadc6c1014f54cadc6c1014ed0cadc6c100df1d4ad06c1014dceb9ccad06c100c821969c6c1012821d29c6c100ed91fa1ca9c6c1014be4ca9c6c1014b60ca9c6c1014ad8ca9c6c1014a54ca9c6c10149d0ca9c6c1013a99661c681013a14e61c681013998a61c681013914a61c681013890a61c681013813ecca61c681013e58ca1c6c1013dd4ca1c6c1013d50ca1c6c1013ccbe94c9d06c1012e53c4c9950681012f29c6dc2c1013b4c86dc2c100d89ccac42c1012da9c6c42c1010d21ca9c2c101394c869c2c1012a19261c281012994e61c281012910e61c281012898a61c28101280ca61c281011f88661c281012dcc861c2c100ae18c9d02c100ae94c9d02c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101bf93e367aea28101bf13e327aea28101981be72e76a2c101be13d3276ea28101bd772ff9ec101afbaebf9ec101af36ebf9ec101aeb2ebf9ec101ae3aebf5ec101adb6ebf5ec101ad32ebf5ec101acaebfb5e81018bae3fb5e8101abb6ebb5ec101ab32ebb5ec1018a32e3b5ec1018a32a3b5ec101a9aebb71e8101a91ae72eb71ec101a89adf2eb69ec101a81ad72eb61ec101acf2eb5dac101ac72e75dac101abf2f6a1a81011db61bdd6c1011d2a1bdd6c1011ca1bee9681011c21bf5d681011baa1bb56c101a8f72f9d6c1011ab61b9d6c1011a321b9d6c10119ae1b9d6c101192a1b9d6c1019e72eb5d6c1019df2e75d6c1019d72e35d6c1019cf2db5d6c1010eb21b5d6c1010e2e1b5d6c1010daa1b5d6c1010d21b6e9681010ca1b6dd68100ba65b69d681010baa1b1d6c1010b21b2e9681010aa1b2dd68100b865b29d68100afd09a1b29d681018f25aea168101892e9ff92c10188ae9ff52c101882e9fdd2c1017fae9fb52c1018c772f9d2c1018bf2eb5d2c1018b72e75d2c1018af2e35d2c1018a72db5d2c10189f2f6a128100f89d76a12810188f2f699281018872f659281017ff2f695281017fa5aea1281017ef72f9cec1017e72d768ec1017df2eb5cec1017d72e75cec1017cf2e35cec1017c72db5cec1017bf2d75cec1017b72d35cec1017af2f690e81009b65329ce81 0x106c56037a557b4ec942e84b600a8703043ac7bc5b44cc2e4c82015a922e3cbaaa175cec10600b95328055e85b8af03f2d920106531080592e4ca812019084201542871b042e550a0122a660e743109050c61c2c1da8e74b056f805242feda8e73b058a0062d5b74bc3006fe5b85b40fedca804e8002a1c4c12b562274d9c02a1d0c15b96e90fedc98042e5b883fb2da010fecb88043fb2e6010b414cd803b69d415aa4212b14d41bb0b63208044e03e95c47d894b22b2da8e75b056b005ad5a932e6ff56b2ac5f90feda68043fb6a6011f2bfb5e813fb34e00d7435069975cec11310f317b5b40b65328055a51a8aa8d0b64328047cd4d400a81cfd83fb5d2010fed758043882e91910e03f2a16015f85f6da8543904cd83ee15201015fd5ec035d4d4100d76350470e80fca968054faa5b5d6c1003fb2a2010feca9804bff2a75cec14f43e80ac0199b73aea681015b3727fa2c101ad32e7fa2c1015a3b27f62c101593b67ea2c10159327fb628101ab2e7fb2281014f3a7f72281014fb27fae281014f327f6e281014dba7f2e28101a8ae7faa281014cba7f6a28101ce3b7eea28101cdbb3eea28101cd373eea28101cc94aba7eea28101cc14b327eea281019d32e7b62c1014a3727ae2c10149b727aa2c10149327b6e2810148b27b6a281019aae7b2a28101c8b73aea28101c836faea281) (cond (Nat.blt j 8) 0x436252b50a25e5402588420101ee02f41bd8c9af0ad61935cec1c9da86a043fb61a010b50a50b60b7095210804dadaf0dc594a9c6c13fb60c824107ab4d652a06d9760ec1d65e73b0432d94a01cbfed6a0407605e910aa407ab4f85b60b03686630b806f2a8862a71b0432e19201cbfed8a046f6d3618a81b9d864a042d0842010cb942804cec0697ec2d9306b0cba648053bf2ffb6a8106c01e818e98d83fb6e6010fedb88042944f50ec02a1c8c15ae4200a20a01724a80ba0bb1e41a00fcb868057d06f540ab0feda88042ac2b87918bd798cd80194c9811c18266b92b15e7a95d73b0450b96528041805f568ccd5306994b853a040250c9010110b53d6f86d0aa81ac1bd680062e77462a0609d6942c85dcefc1e98c82982c4fdc1e590a1c6c132a0ba6428059aa9935cec1a94d73b04730a1af1f90b94328053b000000bc10b954380419484201a95d74b04c818f407b46322d39c06237695ff57a0a716c5e13b406f62707b0a67af3ec06e3224f071b0fcb938043f2e5a010fcb94806e5b5d6c1b96d74b06e535cec166762b0094326052fc2610ca01096432804250c82013ee76a1281b9da86a0610e9c6c12372bb2390943108042594c6010965328042594420163652d531a70b0558b69b9d6c1b9da53a046b9da64a07b6944241642a51b04045309421080452d5fc072f5e95e506d (cond (Nat.blt j 9) 0x1061b5ae43fb5ce010fedc68057993892a88982fc9f04c859059559818a56fd07300e7435075d39cec11280706fd0c9643804dc50b5000a8655051e802a191411f700cb96605e4303ec7c77696fb0ecb85d74b043b431884201060c6d852a0432e14a01d85e74b042b405b03320f3b84d73b044304b18f5d810b85d73b042a832e1520100b0cb842804b0a700182d6e70611326e100da86004f9c1e0a6373b73e91266e41392331e90cb632804b42db694e81b6da84a050836979d2c1842a71b04d0ba543806db610a815a2d84e73b0439006bd062d8581cc44df6179cec12650cb640806db615281082cc481cc0a2ff01ae5ffc490ee1c976a79cec1132b6da95a044e89802c83dd80f8303cc8f032e58a013f30cb620806db614a81b6d542a0614a9c6c1b6da85a043d9acced9c9ed535cec1d54e73b0432d50a01cbfed5a0403a3c95d73b0530e90c954280432e54a012f41ac72a0ee0ed6ab01fb9aa06d53d4039d4d414700f25740e006d2ee006543004bbcbc42e590a010cb9648058dc69c4cf2ffb66812282320e90f60ead96e75b058cc1f5a81bc09f590a1c2c1952a71b04e8d39432d082010bbd95e83b06d3654a81019e1f89fb98e8480182e63e0791e7b96d73b0432e55201b95d73b05d0ee515991886982c8391398de032e4ca010096326040254c981b9da63a04d90258c8201 0x13bc7200085435051e4f847e51d4ef4cdc7c03194ca0148bf8c1730b11bb2a25e252cdb9e73b076db9cec1db9e75b043f6d92011b31b01b21b10018b6770065a5ca09d4aa57847cd3fc6f1dd18ec6a54dc6ec03b6e94157213906081f95df5dedde5ddd2a85a11d11898b8fa01d7b6e1524177000e7545076eb9d2c11b1167db6e75b049bb1b6a16810b90fdb6380432e50e0163b852a076e79d2c10c96328043f6e5a0196ba43a040062a1d886bc99c186e5bb00b7535055904ac186f061fc3fb6d2010fedb58043fb6da0112712612500fecb204e6a85ae00ed875046b46e46e83fb5da01278276cbfed7a047bc4997bd6fdb8daf5eb9eb0decebea1b50ec1da85319045984cc5da5b2dd681da85219043f2592010673b017556e77bdb8543905ed7b50c4241d74310904bee169d0e810018767305af17d2355330fa7e31b35caf42d4ddcea55060a9bf1af5ae5acc3ac3ba1929cac13d99001c84041129317c5cd890600cb85380614a906c15bb0653208050c9c42c100a743005cb432e90e014f9eba4109051d00736e1506417797e442c0074103040779064320804d9d1b597766007713ee7b80c01d0c801776377365062b17126595774671160641800063e03e18a03e9c9c1ba1529c6c141ef5435dcbb5d042414240018626fc6e0063d45fc5a4aa42843fb25b5d6c12204fe0e5374362)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x11ff6a44e24a1ae94e81001935065ac19653286606ba5b65f21b9066b03f258e010fc9628042e402618801009864205198b86a532a07b6e94e41121ae952813ed161ae8ca812274fc01ac56b432e95201542a71b04891cb53e76eb9cec10cba3280400735a8674336eb9d6c10019257bf2e42f863026256e22b065ac1c56997886a4553e0706a242a1e5edb843905f061a4182477300b85400554360e30818b77a976a76017b0bd0af01ef108ddc403b6e14123e33e210900190c8810c64328041d71b6152810c182c0ee28b0fd96b854a04ae87d5bb86dcb9006694a722996ba53a04ae01c84f019007690c9642804032591014020609999528c89512b5644bc800fe1d9839c02a14d41eda85390614e9c6c10e547b2b1426531a04ed84a832508601edb96590652e0ca81440063bcab99d0789b7691a616409be87bc6dc4e8fa80063b9ea0ab4b857e48accad5bc7cd29dda0b13276a684d883c467f63b5bf2b51bf0fcb5480652d4ca813b300689d94aa9756c1f83201363e63e81b3c9d864a051d43250ca0194ba53a04017f28ab96a8077c06399d90a954bc7b0192c6631a62b95f122466b1b95671eb4968c5a8193d064d0f9402190dc10ab7284a024192f7e976173f2eac96d73b044bc4ac7906d026084201eda821904fb432e5020117c0fdb94804025900812a6db9e76b059b40777 0x41846942a7276152810a70b44a894ba32a046ec3fae5201b96e75b06e7aa1a8126947c0019a07fe33f7252730ec63d224611fc598187410a814861c2c10f01ea0c6521805fe12c40060dc18337fb065f4cf17f8a8950e253a47c1634a264d89a90039d8d41dbae76b05fccdb9a98ae4ae1c809b839d8e07fc19f20b91c19e5061fdfddfd498d50a1c2c127537f1e5096420804c1ba0b84a64a20feb6480479403b6d9c11e51e9c4d652a040060bc197527a0ba53247a7e24741a94764a83f02a90bb22a0feb968043903946bc03b6e5c100db960049cd1ac3fad520100edb57045f0413a523175c4d962a04eb83108420126a269031b654a81c6d542a076579cec12652602643a947f1a1001823065a419fc3285b226f0609c532e67012c0b833c6742a65ea26e0b56261ed061e41831060b47f14a13d91f04a47f818252683260ba12617252c061d42fe1ae90e810e00feb868045b003b6e1c14f9133130131001965067e0c90192b5e626a062e3b6dc42415ad26a060893f42c18847a019bb06024aec3f6e0a010fc9328046061c818241f54ef6bb854b71b041ff27690e810af062e60ae90681eda4109040064f5fddeecbf190fdb85804197b00a865107b6e99641064819b43f6e1a014280fdb84804abccad98c9d56848f8197e5b96b543d0731f8060e212e98e814e00618c30f7) (cond (Nat.blt j 13) 0x14e7216530a0401a422f2ac4bf0019e3061f4ba8e884bc7dc18322f03a062c2e9068a418a57602a30be6642e857c3b66ee383060f44808b889d2f88acaac8e95b98183fb612013f70f8608fc1d55e40061dc19e1061ecba0e804b47d418302ee37e62a2e70689c18a373e2a1066067060e4ab02f0ed1bb0bf99899f899468cc4e24f41a12761ea195b0f58440aec1d13d80310c9011f7c4da63a043955a04d4000db842046e82f40061f9ce4182b062f05f818ea0ba5328043a050c3a42c838c44be0bd0019ba061d0b84de59dc8f85f057e713363b1263ad6e52f707637f6e11ee6c18ba061f018297372e744e4bb4ed17a26f1e31d5976979cec10639c39830e70b00e1c6da54a042e92ec0066dcaf8dd99d08ec3fb712012b00694ebc4d852a044ec6d0c900066d0186e3733a76bf2f11743715fd2ba067e9cc49d01c0de5aec7a02bd8d59c48e002950d4120e06e1b008ab4a913a08f87a83b12440066c8dbcadd5a48bc3ac3a82ef276a128196ba54a049d46a86d58a50c681c6d842a045e00066b4db03e4ae8da97d8acc19f326d0a862e2b25663a06b80609c3a87e07c52a07d49d48914e212e94e811c19cf8438b13618a81228795880066a818643690f606636f6b11be7f92b7367061b1c9c18aa0a25f32b0067c1cbded55e5ea418b8098421806a179cec184ba32a043fae1201 (cond (Nat.blt j 14) 0x41930321721001967062b58f81872061b0029c854153d2e32375ad5290f4066a771b9d6c100c8651040325944117194c652a04319442010dc852804afd6ccbe4ef549432e94e01ba6e75b041924121eba51090436e992012f3018c81860065f8f88ec02fd0f8fa1ba000688818bc062e01b4790ca4f85afca981a7906900fedb40403fb6d816a17a500edba3045ad9a0fc8f90c90bc803fae941324729725062f0ceccf028c784cc02905b41876581a6c4c4f0a1bec96d74b041a690648418e5061e4ad0290be1de85890893e82949e42c16e88f89a002d0c9012e400eda83044e8bf36d39cec100fea8505489498192100db64005bdc9943fb59201265d65e83b042840067d418af2292fa061bd3d94a0aa96a873222f62f4062b51c018b15b25b4329064945953e82903fb65a010d0ccbc0ba8bbc2ac29f13654a81008908a47dd39549d6943654ca012eb1bb00ed95504bac2987f00067bc18694f02f43ac1b7061944fc34ee1ac1f8063fd6c95f018fb1650a816700db860047cc8e96846ec6e06e40062944f96a84cc0069fc9fc1a7e7f72ec063f018fa253ad4c61c2c1061944f13b03194c6010019e90628cbc0ea03847f4ef1bd0c998c8bbc1a2f13576e1ab063a418ab060e1d98bd8aa4e9877f45b87e8063dc18614e9c2c10622c71e70eb0ea4eb1ff96ba32a0440618432588601 0x1260066d419b336ddcae73b06a1b9cec15b45a206b43006ba419a306a062893e81b03efb729c241ba5e73b059c10da1328ca810fdc84804070675885ab418bb5790638419f94019ac0661ab376141ab006500c9642040321908143b4295b16e516ea86e74b045c0894de0197b066d95e80069e818f87af066c9aa418b7575062f593019a81a73726ad068c9e06206436206d5a932f2a3067a4580d38f37f067b506115eb066983f719201453c018819019488dea9d887f5fe294adc2c196ca52a040329488164ca52a04af43f714a01065c8bacf86ca54a06952dcec1066b61b150e8136edc5e74b040069bc18ed7a40669d9f818b23818ac06257e3242781356a20689d3edca659040329d8010fdc76804dc419bfedc71090490fdc638056ec19760fdc62805ed97d372b9d6c14a386ca53a04fd0800c862204ddc8e75b04af25b214a812ac002146019d419fa199c4187f53d066f7b729c6416e24ba4200fdc8680451cfd54b52dc182d064a0ca1ef5994c880063e59b8187c53a061a818621a52734c0065d818b066d0639179419af061ed156d671067d83f72a20153806280bc89988a5b0fdc948043f7256010fdc96804c1a87a76ff065a0c8802a14cc116696cba5a052bfb7294e4132fedca7490772badec1060a06fc03fadd41e7432090418600658fae948641854b73b0653294a81))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x100b743504a8c18670618c19acb85e74b06172dd2817037214e0101bd419237a15f537b06a99fdc1897841929060bc9d850e172dce817d298187e01ff419700649d70bd5e32ed273067d018b1275276066889dfb21d06412776ea001ae2064d1bc418ff5bd06494182b27277d36606a901ab8791948061ec03fa1d4100fea750509f73faa281413eaa1790ec1ea85319057c88aced4eddeb819bd5bc067e3f90c42413b9539266001abb064e5743e6ea063e16d818fe060909ac02194dc17755e936f33e6119cb5ef3b41d6e419ea10e060edbfd0ca9c2c126326c060c3aebdd2c101fc1b9818f45b2063e818202676ea068c862a32e0266738062889a09a419750dba43805cffee9042416bc0106e7066d0a946ac373120006d982c8f6e2063c018f66e6068b8d9818be062f018b6062d018b00678c19e1066fd15b207b460066cca92e179cec1241ae40fec96804372592010fec868051a979093c69037215201dcfeb8a04182eebaf73b059ec36e8ca0100196406cf419b406294cf49956ec1af00a96b9063b419ba5a9066a818a9122062d419b8072062b559418b12240639d694dc81cc8b8a060a518d0fd9c42de5b72168184cb32a072179cec10fec8480400648dee819bd06a941b38066bdad018e25a0063a05adae01a3d069619681901e0ea819f86c18dc5f6066c48338062c018a8 0x1ca5e73b07facc4241063b59cc02dcc44100feb7707afedc681001a7757f00edca705cf8196c62aeda7109043b801cc404196dca5a05093b294c641012292fc193773d06b891b1ce4196d063a4187372f0640c1ba9eca71090475a2181ec04084bd737065ac1871062061d54edcb5ba418e7064d419656a906db8357d53f0629c28d4cadc2c158a3e7068cc18a46ea067a4b9000780dc863804ac8eb75a04186137bfeb710904dad9e80258c9010c0065fc1f5cc0193e5fc0659079c19a37341cc201a2f061b8186c726061914d03f0d063ba5b2d4e810cba63805a91aa0d8c1a2b36786cb53a04dd432e18a010dc8628054d41c00064e17d83d4390f8da99c8018e80019b406ae8182b2740618c388f881e89f818b34bb001af9075728064d97d0193c065801a7406cac1a41ad2d01abb06ae5ed0182a37d3c30689caa438541eb07900a8541052dc18b1067e01a594b962d50fc81adfa5a533001af706da403ae95417b137a072725064cc193d7290618c18616b7060e54a54c7aebdd6c177a4a23fb0660dc9638041b3a066c97dd8a402618c013ed18ab0ecdbe2132d4e81062fcbb0b9437210a01474065bafe75a06e139cec17f600186b0619e1a950e81ba5e74b04006bac1aab7fc0676fa064a1bf83947846067e49e418386ac67652677006da818b87684783f17646f07019a95ee) (cond (Nat.blt j 18) 0x15d90f9067901881b3b064e019207fc7e456213700b87430418a706f981a3e3b463b3635b36251c18c03218d010a400dc862059ec18bb3f53ea0d0ccf98e9c1f65b614a8107e37c6f406aac0070bd0bc19a706ab10f41aaa67b96d854a04de80067f1bfc19b7675066f419e12c1aa81622a7853b70b06172d0e811e04706f1431b70b041aa712696da54a042590c601672069cca8c373c1b186cb32a041ab1010a119294adc6c194da52a040065ec1a8b07342f069f1185cccdaa1531c6c107f068c41f818ec42f001bb140c77d066ad9a419b1066d5dfc1ae906ee81a36067a10950d8026151813ae063a99a8f881978062f818ba062e018b62b642d5a65a04f8281b5dc94994883fb64e010fed94804294e00db9320403725081ec8f75b056f418e772d062932b70b06532d4e810754250ec8428050d8cfc01803fb7101772066818f90ac18b400965340419e806afc03fb2d4100fedc6041ab13a76e7061f41bbf7bd7b94f55b570013e76e06794197c63a0bb0ad0670cbbc1ab0062c018ac6e606ef9ee0b8d6d0fd98f0ed0372192015774f30b27bb001b3d13c0ab0650b976c065e98e1dc01af547f06681d065a93d93c85a94069ad0944956d02d5fc8f841bb427b389a90d47484a772bf9ec1061b418630780b60b9062ec3fb20a0182ca31a068c6dc2c112200ba535040069c3297acec1 (cond (Nat.blt j 19) 0x16e80f306190186c37e0643108061a9d0e8106580193edb74319041aa40fb3ab0ec853807b3f6e281003071d000000fc1001fc2001e81f41b397eb07c0698819f96b706f08db01b2d064b418bf763569070ec1839060d55d4d807a5c001bbb07d0797ea067e01b3807b201b7b061d818381be57e060810fd381fe018e24e106cb95a01a790b937e6601c4b037258a016ef152d020e47651b401fa019fc067d818746e846e3e2067b81ae796a532a044e0ab83ccabc3b214a0106adc181ad9cc01ae7001e01d01b33076064ddf9419b77a512b2af0020680770737e4067c9ac019f807617e0b50bc067801ae3001afb069b819c1d81c9f8c19f16af06cbc1d46d95b53e55a41b641e112c43a5188c3070cc29c182d0a87b93384ac06b88cba14f2c6c177c065e8006ec81af306aa01a6c068901abc0740707e1067bc1b2d1b406d890e01955ac6fd88418656e14f7498a559c4a81a019f506cbc1c81cd2dc1b2538cd802dd414100b752504ca802dd5141064e8192000b71010402dcc841066d1ca85e41abb065cbfacc8241461fecb419042805cd4da5eb3b0403ad0d41a52cb1b0769fad2c15ccc51e2dd0c8241061ec1ab606a99a94006e941ba3068fc19c18d4e9ed01a2b72c0dc8328052a41af7067841aff1a606cd10a9753d1b15f3060ddacd4ee5b6e168196dba5a0539c03725881 0x17e90c93208054851d1bf81aa90edb96805cb41baf3bc065ec19777657e93ec00b953406e7614e81669ed8f75b043b2e5a01060cd7f45e3fb5c4241c9ed83a05dc4006afc19c1a41c2535880193200c7535041b756ff6753b434197366d5e119398500dcba10418a6060b14a1ea9ef1be11983b6e5201b9da83a04006409388ee5becec0196f201b7106bb01aa6068cd1d517a7667063ec187d503804556bc0069f41bff0631dbe8ebdf8018a452506af4f94196806dc0197c065e0197a06b9c1ae100a8543044cc306284187b1403fb6d41001a7a3e27a33b900a863505ef81b2700206dac1bae06a801a2d1e33a87a13e3061dd6a42e85a806dd06da81a7d068f81a32063f9e81bd03b72a201071dc187b3a8065a5ee4e10197506b801aba66f1e137c121dca7109041bb33ae181b700689b6e9506410176450edc948041a2d6ef3a4065941b65069e1dec1877071cc1abe14eb52d9bc48063b418f15730688c3b619201fedb719058fc006a8c7068a9bb0e84196006d881a75778061d01abb00a8321056ac037261415ae3af634061b818ec06add298196c6ec4644b10ec8648058d6532e8e81383fb2520100d070f56981a2a06891b98dec19320ec9538041b3b069b9dc4186d06df81a2b064ccde1eac193b067f41c69071e83b725a011390ec9648043b258e015a6c9db75a07fb2dc641))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4c881af3295fd5f948117b92a977b06bb4cb43ec8fd7b041a8506c67c02e7b21a81b6ec85a041afc5b47a1017883fb29a01dca96590772994e41564001cb87a00ba5428055db72950e41b9ca85a06e7b296816700019c1c760690ba06bd819fd569061bcb06fdc187f76b0752418ab061ac1be177b0618dec41ca406bb81873063e55ed0281ba43a106b9466b567b57256c06bc95c418697775700b65308040190c9017a96b776b06af43b2d92015b3cbeda9a040062071c42d418f4576067e0183e00cb942053b5e0609c187b66556a0a506895e9529dbac1aea538c9eda6a05688062b06e4b101e072fc1aed071b41802c419f4832a70b041beb53f532870b041b23ca8d75b06532a0e810eca8680419b300d7655041be8061c1cf01981bea00984300402a10d41060c9e801af9632870b041aaf0618418e7569070c8036a14c1da8f75b05a3d7ad99c1abe0b9632805fc10847ecafd7b0419690ddd54e9fdc1b380ec9428053c04001aa7077a96d73b07b3f6a6810158c3fb2d20167db6ca84a06d32a0e810b65108055b08f36a1442417394b2642851b04cf40141c3407806ed4183d4c18b7539066ec18214b10ecb94805fa8183e62852d06806389da21935cac1469c9ed86a053b41aab00306ddc01cc8041001c2e07206dfd6063a52c8a06b881a6b069a418b1060dd4cded41ba17e7 0x15a75b9065ad7b41b33576075895f41801b7c0a5071a418f1072d01c3b06ac4183d06306fa81be800543200402150801729a85d74b0402a151414a14a04ba077070f5dbedb6a0e810b8841a70b043b6d8a0196b842a058ae10681527001cbe0b1122069941cd6c418bb062dd857d5af0658578c1b2956c074e15cd66fb061cc1b62064a57901b7c06ee81c31070fc18e706fb00214c8013e806cb16e01be106efc191ce1c802c8032e580106f063c4e06797f5d086412818e61c1beb2c1a3206ddc036a10c16af22aed8f74b042cd98a14b5c6c14eac9ed85a05ea83254ca0101eba9535cec14e1cbeda5a040072c83d82941c33062ec29c1c3506ed1bd41ba4063f56e01b70068e56942ad6e9bc5ced6b95908568432870b041a28181b6d076da8f74b040072bc3cc2881c30062e01bb372a0a4070c81bb16f2063e96d41b6d6b0070b803f61d4100fed73059e99d9a8959cce96d5bb135f85a906ef43b254a01c95d74b075d0c8241001ca906bec3b41b2d063d16bc1b67070a0035d5141068c419f7065ec196f0688d9f41bb606eb19c41bb83b37233350a138007807a0729c3ac1c28062c01c73064a96b01bfa069c1ff03b6e0e01070c819a706ce803218d41072cc1afd068b1a06ca55e018a2061c81c73071fc1c24061e9f81de81bf0401a2e067d018f867a06ecd9b81ccec003214d41) (cond (Nat.blt j 23) 0x1072c8193a065f18dc1d775f176e066d0182c43f43e070fc18bc3a60edb84805ddd6a1dc41cfc6350728c1af9642b71b043b6d9201777067f418ad06ad43b6a12017bcedaf75b04a523b4da53a04c42b651a04c76d1d4804005b41d2906e9c3f01cf5066b18b81c7c06bc81ab05fc064881caa064c819e8064982f8187e0a4313bc18a812e12f43406fac1c72070d41c3706a98018c8041326510a040190c801069d54862a70b061469c2c14b076d76b0e07b30b757c0cb432804489d92d36a0e8194b862a043b6d0a015f142b851a040073f83c41aa50b35f1063ec196962406ef018f70668588dbf41c7d073b01b690785bd5ef5ac075e16cc1d81841a690b406ed82d4a141a7b0043203041d01bbfa854209058483b6a1a01626002cc1d285a9216b02dae72a12816230f20ba7b2068896e9fc16a5932a0e81303b190a016feecfda6a042d40073d43a04e41c74069f02a97a018f2063b81bd6d179819785fa06d8168c1d6f5aa06d602ac1bad0ac06981cc81c68071d818fe066d019206ea06aa83bc18602e1529cac13eb06ed81a710084322056950ac2bc03610d41156ccd8e5b2a12810e6261b9d854a0727b612810e7004c81cfc57d7e557e0cb642805bd32fb69a81064840073ac4bc2f819365f1070bbfb5d0241069fc1a715bd342801ba200532030614a9c2c107d0639418e1062 (cond (Nat.blt j 24) 0x45b95a51f40735641873067ec1a3706bfdca480eda53804192263f6ab96eda5a05ee445226700064212041b7a065903a588601060cceb82e45b4b90197f001d73066f99e41db91442c197e00fec94040075c5c89eb9cb819bc677076dd23e9631067d0e304fc206df018fc6624aa5fc001bee075c06d01ca6066ed9d81db6009864004186a535065f019f2071f58dda8d1f1ec83f403b2d88100b86420592d4c68100eb8650403b2e18117d7af6bd0fe9648065bb5d68196ecb5a041afc060b80075986a9e8c19e966b072e41ce7065bdced506bec5816f818257ad5ceecf8003694d41062b800759019af66a076a853bc071d01a230738c18614f00086427058918f41b6e06da10d32975cec10af96ca54a04ec8ac44e8196c001d6006ef86901c70526060fc1c600619419e3665073841969063dc1a2f437068cc025509817a877c6fc5715bc101c3d060f17d988002e594413af7a11330a3137b9da54a04196848ab5bb80074f01bba1a0071b1488183b070f01a2f7a56f9779066fd0cc1a2b060dc02a194c1066999841da15fb072f01964067e91a539c019084c1642a71b051996c01c6706390eb8a07395e81df96c402e1890116b214c802e108016047ee7ea3369bdd6c117b3f6a28163f005e120ecb428049cbeda8a047001d3106ebc5d44901c614f7060c01c310689019f04bd 0x1073a5ed81ae61b606d8019a6068f01a780769d5fc18b4060a818e8062e01cfe07a2418226f600d7543041b6106c9c1b6b06ef7fb550e417ac073959fd9b1ac5aa18cdfa178018ec1419ee0eb9648043ee5920107695da1cc01d791762f617c72606af2d3214a8132e002ac1cbb00a85310419ff77f074c41da01a06bc2851730688461dcac1a801a2070bc1db1071ac7d419fc6b7077dc1c90a41ce1577062c01cf6069c018e0062b01b38065f9ec01d30075fddb876ee06ce81b20061881b6406ed9e999e61294ca8100fda7505991aa5a805f5ae419fc72c0639252e94a8116f066dca5219065bb29681001dab17e1ef06cc99f819a47685ee06c067d9ac41df1074b019b4068b9fa1439d5e2081bb6064d99f18d93901af61aa0a0677001c2817d1ee072a1ea4e06acc1869069a418b9062955c01d2b066cc1a2d06cc41cb86726be6d2dcf8d999fb419b56a21a9258fd9ed6ce52e14a814264be579078afb68c824106195cdc028c40c1546f3fb68424196edb5a06532d4a81b52da1b0401e67a1181aab061841d23066ac1b2906e8c19713be1d92e8ca810cb621806db68ca81072001bfc075f8789df7b6bf5ec106a98183c067a1a8c1de378fd41cad563061f01b24670073f819a6068f0187a5296d8f99dc1ba806df81978065b01cabedaf73b0432e4860146fb9da32a043b6e1a01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1009652605295be01aec06ff150adc6c1664071ac6cc6d5106c95ab087260c19a764ba53a044bc1822130068c0023e071a41cfe075ec1a23078a82883c81d22069f41ba1074a1b89bbd49d7a81821425310a057a81c6f831a70b0418bbb65d73b058ae0c68113601ab1d0788da91a941d742c6b06b83b41ce3541e2506883b2bdd6c10ecb868043b2d5201060cc18b90c1d206ba6e700b653105fe179c00e8069cc0214c8c1065e992e14e8164ca53a044843ddfd03e06b00230076e85806b5f85bd801bc072948bd3073ec38c1cf306dc819b8079881d6a076e5ca01b7406ce81a3e06fc1f801cf9529146e5bd47906b069372a086412f72a0c641063d01c3806191ae950a0c6c1073b0022b3c1c20073dc1a3a7b006dc01d66081aba073ac1ce7067f818e647416d008a81ca006ffdebdc8c1beb06dbc1df4070f81d656b7068ed19040639c5ac1c62b9ca86a06e7b29a817bd0089c1c7d1b406ff1eb01b6a066c1c801be86bd063e1ad01a3800b9640051ac1b6b7b7170460070ad8f81b31073c01d63067ac1df206a075b82e81cb00086321041def070e41daf076ec1d606686a96f5676067e0d106884fddd058b72a14e41dc85219041cb3001cb4073a0888035d494100d7321041ab306cac1cea06d95ec41a3f074ec68c4f9cb5ed7217b4ec1b6ca85a0475e3006a81c37071cc1c2b1fd 0x4576022fecaf73b05bc47a65d72b059728ca8113e0729c0068f72fb61a813a10729d7c596e8ca810965218040078b89c8190186b0760719c1d3e064cc1ab1733076bc1a37067943c0e223101c7d7291b51a072a06cdc186d00db95506e76a1681179225637069845e98e401fe078ac9bc1841aae730073071d9ae4b661064b9d801e73061b81dac068d08801dae067881d23074ec48c1d33069d9cc41ce906ec9bf81a24076a8788192a1e4074ac1afa52221cf47074e419b6187a47a888c3062d1ed1af5ccdaf32535cec11ef1ec007f01e2926d069d1cbc1e6f6e97c1aac72e071071d1adc963f064b1cf81e71061b01da81e01e2181bb06fc068881daa068c87f81d39064a01d2906be04841d31067814805074dc19b412a135cec1074887988801ca4076ad7a01d7b2216a5068cdff5b98de08895804ea10b5c6c1009a84b1f8c3ed9a5bc800746fa0c0268077c81bb906cb5fe4795cb002671297e0feda539059fc3980265072841e2106a91c981a41c6c6af5c183e1bb076881a2a078c42a41d31064983e41d2906ea01da006099988406488390187c061906e019201351ba0748564f8070801b2a4726e20096424046b64d73b0599c19aa13f074b54b17bdbdd7c0806388a001dfe262066078b01aa1723071a5ab1ab41d2e0648c19b50e050183b077a81d7106f9c1d7d079a01d226b5) (cond (Nat.blt j 28) 0x4023c2af077b01a74089a81df0782cc1bf2068e01ee2077a81c7006dd16a5cf028019762240a2008ec1e6a073a8ab9d0a022406bb5dbc1bf1068dc1e38078f01ded28186f07398197d62a141c6f06ffc1b737646e66ff060fc197f067fca8f27b5d681ec9fd7b06d3254a8122e008dc1e662aa073988e41f01de922018186b07389898196713e0ae074d02988981823069ed9075d8196b075b81bed739068fc1a330649c47606e2065edcfd1ac1caf064bde987d48b47d08a418a9fda830905de54ca0c2c106ebc1cfc223001ce32a71fd061a01cbf0659018203018a2072c01c6e07191ce5ddcd399cdbac18a67ec0ec954805da889c007984a941dc2a41be87340778031f81fa07606da82071b01c62068f01a30075bc39c3a1cd839859c02312a40a8076fc1d821f71f907506da41de34c1cab06f9c1a2d73a731065d5bad9ddbf9772422d1fe735238075b81bab008c0a8c1d6f06591a8120a7079b41cb713706f981a2c07ad81dbe074cd4141a74081c6406da15f5cc07bc1d0196a1f807600a881d6e0658d9fd3069cc4d81d321110a6079b01cb609cbc7b9ba5bf00078f41cbb2a10a5076f04d41d65ca8d73b047d41c41d300085321041d6b065819f19f46981caa854d73b0403619541063e0e00da833041dbb06e079981cb006efdcac1c390689c1c314bada8f73b07b63dcec11a0 (cond (Nat.blt j 29) 0x5cf01b28068c81bfc17d2dce01a7e078981aae07ad41d7312d0e567b2861ab0618906e8b6da43a06e3690e81b9da43a0478832e0ca01276064b018fc1e263e6e9077e878c780027307ccc1ea02e406c8de941df3061d49e81aab31ccc1c6173706bade981ee6178187735068d41dff074f87dc1c277731f0074f32a35d2c106ff01d6106fd81da7078801aa8a8d843a046e87981d72063e65b2a16810609818c7989c8fb5abdafc79c7a0026d073b89bc1f2f079f0b801eac06bfde84872f070f5ccc1ae77a207b885d00210c841659842a05cbc1a2f074e07c47cc1bf7074f0021508c1070801a6607bc16dc1a2606fc019b60a706c9802e0c8010ecb328041962edaf74b045f06c879418f100ae45b41d7d077d81a7e06ff02f41ea3073b41a0c077e8b064d07072801c7606990307afdcf4519ea1dfc3d45a088c1e7f061f31975cec1781ce817f00adc9077d01a7c0bb07a8c3ec5071f81da1663289a01982a41da306fe8197400b96530418ed062d419717674ab5761780c3c402b5079fc1ce907aedce4259086017a30f016307a0739818771a506a940260079bcaccac45077c01a78189b899018829418ac0b7079fc3dc1d7f16706bc9dd01de206fd81a3c07b996b5d81be9680197a5a8064c819fa07d075f4186463f269660b82d71b06a0b5c6c1065b2532e0a810639c9e41ce66b7 0x76e904241679081933065070e41c65077e0ca05065b4196b1c18a566e42643a334061ac007088cb544c1c66076ac1bf200fd7460403fb50c1204e41c7c7f2061e07071881da596b743a04021d04c1cb7ed4b0403edd04106a9199c03f2d0c1077c10c8dac6b8cb0032506fe8c32300da732041c757eb061c41be9132cbed74a061b2d0e8196cb43a043b721a0142cc85d74b0469cc9401c19b5007074dd5fc038be8b840381ce800d073a40301cea00b073c40281cf6009073e40201d37007075f00181de1005078d40101e36003079800081e61001eaa27d073f01e29070c41af577d7b0075a160709c7e88841d700759888c18ed3022631829c0073ec1ea927c07cf01d272ed55cf01c6a76006bd1ebc1eef1a13d073e0759c8808881c26075bc18ec064c01c3077c1f9075941d6b075a41b2c068d81c20078a81ab266f11999ac81866078881a6c1e8076d55884c59c99d419340d41780ecb62804a847a87a5bc00073e4bac1d2507ce81ea727a06bc9eb41d654c7f9ce81c6873e07bb45fcd39cf01b2a66d6b0070901d69078a01ab0068d0192e664069a81db356012f670673064c88801d6d063a99f41c2e77a1f70758c1e201e606a801d67a86d74b0418636e90c51e627b1e81e76ee001f3807a949e01cf72e906bc1eac1d63447f07f81c22075ac18e8070b1de07d41d610759c1c66)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x4dd12ac1a70ecbfd7b04183484cb73a041c2c7333f5bafd75a0418b9001e6137b0ae00d7323041c2d070fc1d3b62c53062d06b841830079901a6bb85ed3b04db9aec18f0062a818fe00de01c6d079ecc9c1ec2902882acdd81d41c3d1a6073a4183f42806ce4182c07989ff068dadf6e94c6410639019a64fc0784a3dc85319047f83b215201001c693236e206af5b841cff00dcc1c6807f32207e07007390183a198502073c01cac15f981df106bc90e11001f71078f9fb802150cc1009854404036f071901de507cac1ec1f41e02881d41f002a10c41078d802190c417e0008643605135aec1d2d06f95eb01f7f66607bb81c3b6a2069072f41833072941dea43c281ea17c02a10441863a41b05a67c0e9632804258c42014ed6a81bd073eee975d2c1cb7f74b060a94c681071f296dd0e81001b41db6a150641329062bd39c3b258a01001cc1a0bbc1a5abe58a9c6c196a432a0658a906c1073a1006bf1aa81b2007894cdc1ba0001bc1ef80690670660652eb073f41bb577c07dbd8da0a90c68107e95aab6e90864100a8421041a2407df41f7b086210805cf0021884010086314040219098186a432a04fbc02594901071b01db10c02a104c1141e6706bd5aac1b75072f4cb19fc03310769db698071a81daf00dba45041c61073c41ba9067ede841eb206ffd9981bf51460085413041e64 0x1072c802e9cc0100cb73304036dcc4100db733041da8074f01b6a00dba35041f3e00fb746041dae064f81924063fbb6fed2c1343b724e013aa3b5078941ffa06b801aec0fe9328048720067ccfb81ced00dca73041ea906abb29f6d2c1edafb7b04182e0d3807a0edc8908e0fd294b6c6c156907aa01869069dc1c6d079e00077a41fe90e436a0e53e900e9634048b92901aab061c01c6b3b4079d8fc41a7507a9800bc0e2060b0183d069c81ce63a30678803b8367071f41ab917b6ff5ec1fedb10904036dcc8106ce8007788ed01f70072a42f83942dc2e02ec2f439c1c79074941d7500f7545041d7e07cd41c2c064e81ca27f3069f8185c841fe307ed41801e7f060bc1a6e079bdd81c074f92181826060dc2841a6c7e4072f81afa7b7079b419b6ba6d75b072fb5d6815677e4063f11bdfb0036e954106bd48d01cb1079e0183d46f94c862a04df8e80eb00079d0eb81e240b70e10b50be075bc1c27069e5ffc1f30071f5b90035d4c41501c6000ed535041c71073f54c5bb325bb56c1c96f75b076e950a41dba521904b00fec960418a63780c7f32bb5d6811fa222001e6b3a50b1301c38075981cb0070d01e6f060c86c14cb297b4ec1001e693a30af281c36073d03106b81cae079b40079a0e882b89070d41cf3204063e6e97b4ec1baed75a046ac1cab079a800a60aa071901d60) (cond (Nat.blt j 33) 0x107eb43c1455280036dc5c147106da5ac01f2406ecc035d054107bef2975d2c10ec578077f41836edbf74b04186486db43a043b618a01010b04e10b81ae907be81b3107ff10884bc19a906cac900dba17042e9fc890eda43804197900da417054dc1968431c85d43b044b01ef400d7413041ba6001e7e1310a09d0990a04cc1963079b01b27065ac1921068b42e41ea60758418a4181ff63fc76a1290668c1af9c84d73b041b2400fdba10403fb68c1065c94c419620b147dc85d73b05ee81eee062e81deb001e790a0884d04d90844b84a108c4b04981ea1074f1ec02d01e6706c881af20a0d8283c739063f1d8ddfc1a365a807dec032dc5413ebca7db1b055b10635181de8076f81eeb22eba5d73b049ec1deb27cfedb70907b6fdcec1061ec1ba146206add7d8fa01ef786db32a04012a12f1273fc1216f6061b402a08441466ca2db1b04032e89810cb210804036c854106290183e5a494cba2a04f989c4036e894106c908881de094ca32a041b271b2b6d4e81001e6807fc43f83f4fc83d84943ec28c1e70074ac186e0a5063adea03b610a01181ebb06c92136d4e81edbf75b041dba7ae935cec1060a49c81ea896cba4a04186a06a9800f80f60f10ef0f51f76b52676b626807a98186906a940079843bc1cbc07380fa41df93eb078943dc3d03c0de83d418e4ca6d75b054e83b71da01 (cond (Nat.blt j 34) 0x470a0fd195be9ecc5c819ec075a1bf41cea06c062d1ee41b419be57d066b83077f0206e07cec1e3806fb8192706eb8182707bad3a4193f06b17312007bbc1daa005e828bf0fc47606cac183507cf018e1062fc007dc85c85e4ff86881eb54ff070c0192307ce43ea14e906c10fa06ca41f3a7bb0fb07ba1ef7721d06411600f7410804007b845f85c11acfe85dc2d0285e85eac1a7e5f007f8c1cb8965b72b0420a2950c10d41c2b078d41f3406b275001e7746717307afc5bc28231750a0945d05dc5f11a41fddfdea4491298286b501a7c5ee07b8c19374418e50fc07cd56d01b24072d802e1c8c10a1ec19617e443107f8019a3066a42d8192907ddc1ded07767c0c1e3306907b27507c078bcaf1d8818f52bd06e0733feba2d71b040079d01e730a088fd45ac5bc5c05a5198192707dd41ba100f7645042cfb6fddac10760af00edb7504036d850100db5140402d840c13f600b5103041f7007dc8bd402a144c107c9b2975c6c12b9062e81af642786db53a041b6f07c99c9418f000b3103061b6cc681741df7062ac18e74a55e700fa04f859058d0e41d727a607adcffd3f9ec83cc1f6e07890290900b410304036d0501001e6407ab058058428a516916713c07fc04ed0d84fc1971079e81b1db0192f068ec290286f06cd41b253c1af14fb07c8818a50629c9776069a56ee5b2e1681 0x107ddcad81b66fba531904183706ae58bc18361ab47e0a7068944d81c6f0739419f54a75b6001eff1ad07adc28654a94a71bc1b20f73818e4567073f81b740bf7bf065a81bee07ee01f71201e74068902ed1c91f4287e7e962e078b90579077886063e93d0507dcc1bbc52056600b54350418ef0d96328065b6d5281064cc192332a06cfc1f60006c46a8ac02e8c801932632006c01e6b079841f6eba5f73b04ab801ab4a21ae4a00a3c46b06cc6d41cf706db41c6718ab428c1ab16271a307f4c3063c41e3f07db81b3d060bc182e067b56b91fc1de1dbaf73b041c2c736012806b11f86a46c46a06cc6a81b6b2ab0a106abc6841f517320719418f1061941828060b019eb4755ac964a72b051f01935dbaf74b05cc5fb41f3a12b06ce41f6a001ef30a0e46b86841eab1ab1a61a81a71a947d1b00ebba6f75b054e81be107d901bbf1b8064f41fab06ae4193e0a1f81cf1062f028af0b27b2065d41aa107d9802e14d01079881be27756310a1ba5f74b04036e94c10eadbaf75b055a14f4036a1441328075e01db042b0679018f312a0aa0968d1a0b89edc2ac1dfc2eb0a62ec064910b42891001eec17d1a91a1065bd3cbb2fdd6c1eb8f75b054cd4fc3471069ddffc18a50eb842804ef01829064a4017b17d4614ea7ba060a01928001ee746f1790a18c5d05e91c45f02e8196a069d819b4))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41b7e07f91528842811710098435041af0101ba006de988850edc648041de706591f899971b6e96814b4072901a2a007a07c52f12f91b41faa06de41f7a06bb46fddc01931427663065d12c9dc41a39079a41cf90728c1c7f068a41fa85ea0bb4bb16a007887987807c12f41aa406799dbc02950cc120ca803e190810ed9648041aa328193e63f4f54af071fc1a25001ee707cbc6f07891a07946f828b81e74b91ec127122066c8f0a3841f3d07bbc192c064f54a41df206dc818ea0a3fc1ea0071e81935075801abc16c0096522044009852605ec42f47067c83fd284266d06af81bfe0798801e01e41e21bb07b912d04901def064c85a72935cec1079f1ebc2ec507dbc1b700eb620091f9ea4a001ee21e51e24b4067bc1e7b7ae0ba061841930122081e7f47f0a3bc38c1bdba02e4007ca51886dc78c7992cc1c74079e828f9066b01d2c12200fdba3041e3d12312b570063b41bf7076cccd81f7a74193f066c58fc2f44b41b11a0007c9d1806d52bc7906e12c41f6b071c81e78077a819aa581e38063b01bf83356676bb064f803ee954100ca5400418f6076b03b7152010d1dc2e54940372d4410fd0bf463079e019c007c881efa4ac066951e81a2723f06ab41c71551ec19f74a947d00286707eb90e86b86dc6d46f06f92a52ac3d1b06ba0196d07c943078c94ec1c6c7f8064fc1f75 0x132706fb4ddcdc1aa4d8c584007dc47fc1dec0a5a92a88b08908993e48813ec19f413266b13318196a079e073bb078b81f77065b88341f750a4c4928196c141ee6069dbfb6dd2414ee00dcb71041b2c060e44f01c30fedb4190402234a60f807980c881cb407f8400a5947fc1deb2292214f44f64a52271f907fe48801b251f7281965079cea10c82413b5078a01f71065a032e10e0118186207db99e4292a0618c02a1d04100b8741053981963069b42876078ec1d35073d7fb69d241072b81cb407eec790183c0a4061e419a55a1079f02066883b8187d068f82897f53b804ee47f4f01f71f94e4069ac1e39072ac1fb8072b41fba074cc1cb30a1c81dbf0a1d01e6d07db0ec2a19082410a4941db406fe0bf7fb50424106cb479c1a655e65fa07f068acdd81b29060b01dfd001efa22007ecc7dc1de247c4ed6a300f76410401d0c88107edc5e8029d0d4100f7435041baa06e9003e9d00107a9441e5078e41dad06fa419af2f60c2836068d498c2072a41c2f079cc1c6f07acc4cc01ea1fa4e51ee0a3901fb1065ad9b12ed7cd2f8dbc5a81db61735bf007dc7e47a4187307e899f028760a0c01d63076d45bc1e71165070b59ac196a001f3b1f81f61ef07ec41ba0061c9ddca67b066f830a0bc1ae8061c43e018f607ebc03ee9081060e01c2b079ac00a3c47b47b13847987d938ddd41faf) (cond (Nat.blt j 38) 0x403f5d081502920781e34078c01ca6073a81af4075b01eb406f067ac1be207e8c197c43c1b83ff1a817c001f7e23107fb81dfd2345284c1a2106cb4e79f06006107b9421290b018ccc1a7507fc8ee41e2f001f7d22b077e01fed23322c52522a0a4d48c149c8d4d1b61ba07375f07b901ff3068804f99dc4fc287106a8864f04fb0a2b403729c4106ebc1b390094322041978066a45b40260c98106ef41e2b068fdff81d04a8007de48a089c28bf22f4b223122c2361b21b606f07fbc19fc0a3e81d7c1721241741360658d784cb8180293607fb5ff41e2a073901e241290ac07ab81c6807fac2b98bc4dc19a006ef0193407306c98007fa08b889c8948ac2921230522206c46d41b98681ebf0a4c8307fb8286c07bb42065d419a606eec2968078a41dab13406b06c7fc128072068f53b05a81ae74ed181c35133001fe722b22d4ff2260a2f48bc1f2f22a521069f13d53a81eec0a1ac71b01b406d07fb41bbc07ef57641ebe0a4c403e1d001061dcb06ccc1d73065801beb0a4cc19717fa126154b803edd081060fc1dea0a1dd9a93a8293a56a07b07fa41e26070c84c41e028f413096cb54a0403f61081065e81ae206ed939c1b41a380028b84fa2254ab4fc228221069dd3c01b2f075bc1be7065b4193c4e507b9c1d2f5ef060f01e73072841e29076b4287616016707f9819b2066a41a3d (cond (Nat.blt j 39) 0x12a758ab818f10150648404540649c04d00649402a3070d000622a096a743a0402a0064ec02a0064ac04c1db701207bf802a3063fc02a2063e402a1063fc03c19e000f0689000c1a3b0029bb066ec02c9d93e8a27527c109d104c1f2c066f0307a901dc1fe9078081ef6064c018f3063c01ea207f955941e81f0027d0a1b53e49b49d032581f7062e57e81d2b062dc19fe0a0d01fe40fd076c48f43fc027327a0c44480a0d47e01c240a09418f61f21e807bd001143ac0040a48c19a7004078d40115941d2a003076f400828e500506af401499019a4007100190c98100653c532007265078d00209b432e18e0100626d065ac0189a0032e58810042660cb963804008292500207c014cd388c07a901c34081efe0f117e17f072e000a3b88ec1fa823e2350a0d48f08e4989d2c6c01aa9077dc1ef30a4a428b4076ac1e21065c81bfd061a019a31ab241ffc066d8cf46f019e65e207af4307ff8784806fb403f5d48107fb46c018711b4068c14886b4007e981f6a23c2330a0cd2fc8e48d9b1c1ffa33b1ba067917801ebbba5d43b058c819b30a2c41dfe0619480a4981e62fd43209054a216dd0e81cb7fd4b05d061b000a39c8dc8b8282e23558207fd4cd86d419bf5bb07ad819af07690196b0a2b41dfa10292207fdc6e81be607f9c6a85f8007cdc28e62334b90768c196a0a2b01df90c1def 0x10020c1f730037800c28740031550033801180045401130042c010b0041800c8c0008286c01407ae16441ffd34a08f0a1a44073f1330801d0666d406c0ff013064))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1963 : CC8.value h 1963 = h 7 10 11 := CC8.value_turn h 7 10 11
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
        exists_eq_left, v2219, v3021]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1963]
      cases h 7 10 11 <;> decide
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
