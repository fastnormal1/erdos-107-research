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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,true)],[(1963,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004881950c60100480195086010048c261d0201003f025950201004883fc261cc201003e01950c201003d8195082010039c260c8201003dc261c4201003c019504201004a403f72d410049c03b72d410049403b72c410048c0372e9c1004840372e8c1003fc0372e5c1003f40372e5410000001bc100cba900400f800dcb870400f600dcb850400f500dba840400f300cba840400f000dcb770400ee00dcb7304007e00eba7404007c00dba7204007a00dba7004007800cba740400ae00a98700400e200dcb65040240326180100700b986004006e00ba76604006c00ba764040102880261d90100000003c107f00987620403402a614010018c02e9d5810018402e9d50100900e9750040200361d48100600b8754040101c40261d5010000001fc106e00987520405002e9d101001a80261d1010018c031951010018402d9510101f00b6542040740259510101b00965420406401d95001001c80372ccc100000037c100ba736040680361cc8101800b87320405930098734040511009873204048021d0d4101000874300401801950d810040065434040000005f0401950c810040098726040000001f040261c9010000002bc10087326040480372c4c101100ba8160403001cc844100a005321504020014c84c1006005321104010010c84c100000027c1004321104000000cf0400002fc1 0x10088832e9d6010088036e9d201007f832e9d201005c42ea59201009a42ea19201005b42ea55201009942ea152010021ef006f88ac261d5201008903b595201008883b1952010088037195201007f83ad95201007f036d95201007e832d95201007e02e995201007d836595201007d032595201007c82e595201007c05d026195201007b85d421d95201008a032ea0e01006dc3ae9ce01006d436e9ce01006cc32e9ce01006e43b65ce01006dc3f25ce01006d43b25ce01006cc3725ce01006c432e5ce01007883b21ce01007803721ce01006f836e1ce01006f032e1ce0100212a006e47b42ea1ce01006dc6d03a61ce01006d46c83661ce01006cc6c03261ce01006c46b82e61ce01006bc6b02a61ce01007842ea18e01004a86a0261d8e010038c2ea54e01006ec2ea14e01004d4688261d4e01006dc2ea10e01005982e9d0e01005f0261d0e01003e426190e01004a026150e01005c435950e01005bc31950e01005b42d950e01005ac25950e01004d836e9ca01004d032e9ca010029c2ea54a01005fc2ea14a01003e4598261d4a01002842ea50a01005e42ea10a0100580261d0a01002f426190a01003b026150a01004d42d950a01004cc25950a01005b42ea0ca01004dc4d0261cca01003882614ca01004ac1950ca01003844b8261d4601002135004b84ac261cc601002e42614c601) (cond (Nat.blt j 3) 0x100df36a0c864100de88cff9cc864100de08c7f5cc864100dd88bfb5cc864100dd08b771cc864100dc88afedcc864100dc08a7adcc864100db889f6dcc864100db0897e9cc864100da888fa9cc864100da088769cc864100d9b618c864100d92a18c864100d8869f5d8c864100d806969d8c864100cfbf94c864100cf36d4c864100ceba94c864100ce3694c864100cdaa54c864100cd3614c864100ccaa14c864100cc05efdd4c864100cb85e79d4c864100cb05df5d4c864100ca85d69d4c864100ca0489d94c864100c9bf90c864100c93e90c864100c8ba90c864100c83690c864100bfaa50c864100bf2a10c864100bebdd0c864100be39d0c864100bdb5d0c864100bd29d0c864100bc82d1d50c864100bcbf72e824100bc3b72e82410048ffaa1c24100487f6a1c241003ffb6a1c241006d3fb5cc241006cbfa9cc241002939d508241005e7f9cc824100281d50c824100afbb72c424100af372e84241003bfea1c4241003b7aa1c4241003af6a1c4241003a6a1d04241005cbf9cc4241005c3e9cc4241004cfdd484241004c69d48424100aa0587dcc8424100a984ff9cc8424100a904f75cc8424100a884ee9cc8424100a803add4c84241008c83b6e9e01008c03f2e9e01008b83b2e9e01008b036e9da010078c3725da01007883721da010078036e1da010089036e9d601 (cond (Nat.blt j 4) 0x1009d1d52842c100b9e1ca842c100d9dcca842c1011e14e61c281011d88661c281012a0c861c2c100bc54c9c42c100cf4c9d0428100b87fb2e624100afd28bb72e624100ad7fb6a1e41011fb72e59641011f3b72e9241011ebf72e124100ac7fb66124100ac7f726124100abfb726124100abd1cb72e61241011c3f72dd241011bbb72dd241011b372e1d241009fffaa1d241009f7f6a1d241009efb6a1d241009e772a1d2410118b72e14e41008db6a194e41007f7f9d90e41009e50f372e60a41010eb72e58a41010e372d90a41007d7f9d90a41010d3b72e8641010cbb72e0641009afb72606410098ffaa1c64100987f6a1c641008ffb6a1c641008f772a1c6410109b72e90641008e7ea1d0641008dfaa1d0641008d76a1d0641006fa9d50c64100aeffb5c864100ae4feb72dc864100adffa9c864100ad7f69c864100acfb69c864100ac76e5c864100abf721c864100ab488fea1c864100aac887aa1c864100aa47ff6a1c864100a9c7f72a1c8641009af71d48641009a7e9d486410099fa9d48641006daa1948641006da9d948641007c6a1d08641005ebdd508641005e39d508641005db5d508641005d29d50864100ec3fb4c864100ebbfa8c864100eb3f68c864100eabb68c864100ea3728c864100e9bee8c864100e93ae8c864100e8b6e8c864100e836e4c864100dfb6e0c8641 0x1015e996e9ce81015e252e9ce81015da12e9ce81015d192e9ce81015c952e9ce81016ae56e1ce81016a596e1ce810169e52e1ce810169592e1ce810168d52e1ce8100eaa1969cec1015fd5f19661ce81015f55e99261ce81015ed5e15261ce81010c5d769ca81016ae52ea0a81014ea5ae9ca81014e256e9ca81014da52e9ca81014d192e9ca81014c952e9ca81014c18ee9ca81015999661ca81015919261ca81015895261ca81015818e61ca81014f94e61ca81014f10e61ca81015b909dccb6c6c100ea7263686c1015a908dccb686c100dfea1f506c101598ffdccb506c100fadd4b2c6c101588fedccb2c6c100dfe612e86c100ffe1cae86c100f8dd4ae86c1014ea0cae86c1014e0fc5ccae86c1014d94cae86c1013a18ae9c681013990ae9c68100ca21969c6c1014ba4ca9c6c1014b18ca9c6c1014a94ca9c6c1014a10ca9c6c100cf61d2906c100eadd4a906c101488eedcca906c100e9dd4a8c6c1013f8eddcca886c1013f14ca606c1013e90ca606c1013914e61c681013890e61c681013818a61c681012f94a61c681012f10a61c681012e93b8ca61c681012998a60c681012914a60c68100b8194a1c6c1013998ca1c6c1013914ca1c6c1013890ca1c6c101380cad4c9d06c100dddccac42c1011c14ee9c281012e8c869c2c100dc5cca902c100bb61c6902c100bae1d2842c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101c832f6a1a8101bfb2f69da81019a32761da81013c2a1bdd6c101be372f9d6c1013b361b9d6c1013aaa1b9d6c1013a2e1b696c101bc32e75d6c101bbb2db5d6c10138b21b5d6c101382e1b5d6c1012faa1b5d6c101b9b2f6a1681012ea1b6a168101b8b2f69d681018f72761d681018eee761d681018e71b61d681018de9b61d681018d65b61d681012b21b2dd681012aa1b29d681018bee721d681018b6db21d681018ae5b21d681018fa5ae9d681018f12821ae9d681018965ae1d68101387263b52c1012e6a1fb52c1012ef663a92c1012ef263692c1019fb2df692c1019f32eb5d2c1019eb2e75d2c1019e32df5d2c1019db2db5d2c1010d1d7725281010c9d76a1281010c1d769d281019bb2f699281019b32f619281017f129e62e9d281017ea5ae9d281017e256e9d281017da16e9d28101089d53a8ec1010da1976cec100ff9d536cec1018f32d768ec1010c219768ec100fe1d5368ec1018db2db5cec1018d32d75cec1010a21975cec1018c32d35cec1011ddd76e8e81011d5d771ce81011cdd76dce81011c5d769ce81017ce5361ce8100fea1972cec100f89d532cec100fda19728ec100ef5d9328ec100ef1d5328ec100fc21971cec1017965721ce810178e5321ce8100faa196e8ec100fa9d96e8ec100ec1d52e8ec1016825ae9ce81015fa56e9ce81015f216e9ce81 0x6a1750ec13e20653108042594c6013a20fb9648076a590a417d1a1ab21529cec16e0d74310907b50c4241667ca7ed4b04066163b44035d8d41a65d73b06a5b5d6c10f20b9653804063663c5b300b763505cdd78002dd4d417617a20feca38043fb296010feca68043fb2a2010feca980518f29b5d6c1dca653904f8ce9c2e8c820100d753504035d51414ba0965328058d75d0c824156067edca9659059fea171cec157adca5439055fc9a42e950a01542871b041908420101efb72ffaac1017e72e7fa2c1017d7b27f62c1017d7ae7f62c1017cf2e7f62c1017b7b67ee2c101ecb72fea2c1017a7b67ea2c1017a7b27ea2c10179f727ea2c10179727fb628101796e7fb62810178ee7fb2281016efa7f72281016e7a7f6e281016e767faa281016e727faa281016cfa7f6a28101ded6c7a7eea281016d72e7b62c101ddb72faa2c1016bf727aa2c1016bf6e7aa2c1016b72e7aa2c1016a727b6e2810169f27b6a2810169ee7b2a28101da773aea28101d9d5ff67aea28101d955ff27aea281015fdd8b2e76a2c101d855ef276ea281015cf6a3f9ec1015c7aa3f5ec1015bf2a3f5ec101ce372fe9ec101ba3b7ee9e81015a72a3b5ec101ccb72fa9ec101b8b73ae9e8101b8363ae9e8101cb32e369ec101af3276e9e8101aeb236e9e8101c9b72f9dac101c932e75dac101c8b2f6e1a81) (cond (Nat.blt j 8) 0x5c7285ba0627a9935cec14250ba6428057d990a1c6c101bc81f83fb6a2014bf3356ed0fed73804f992a1ccbb5d08641a95d74b041ec7b03fb68e0100da731042f06d01b88a82e550e010645af2e10b9432804190c8201a94d73b04fe1c997a8eb806e76e10ad7e366c0a90b700da751042b5fb41878763326638a95d73b0445fb563642f80250c90132294ba53a058c460a30190b41aa1ee1006e10b1583f2e4e010fcb968043f2e52010fcb958053cee5b5d6c1b94d73b05fedc95bb59900250c98157e0943208045b64d73b0511a22f276a1a8108b5ed5eb34aec07f66e857a096432805bfd2e52d6e769d681da6e75b05486e76992812b6864a73b0428dbd4f8590a9c6c1eda710904043c38c6fe09421080450a562101ab1a999e01b41f04885d0581a43a57a3fe6374706b22b231bf02d94ca010b9532806a175cec11733675fd0fcb64804180af860a10a00b9542804ac5c8b9d0c4241431870b076a39d2c16a6015c56ccec76a39cec16ee010bd4a4dcf6a39d6c167e019fcc2ca0d2fc1bdf1695ed7bb6af2a75630b6432804066967d0f32d3ac029d4d4134fcafed7a042ad496d729ce81b9ca75a043ed4ca0100fb9540406620feda98043fb69a010ea00da875053843f29ce010fca9680515a34b100ed875043fb5d2010fed758043c81f93e03f2a16010fca86805af36a14c641 (cond (Nat.blt j 9) 0x50f5185e85bbc2d8842010ed171b6d542a0437eb432870b04f77a0f500a543871b069535cec124190c4201cbfed5a072ff69681d54e73b047ad9dc031ce4032e150134c2847e1b54d73b044a832d50a011c3813ec3ad0cc598073806484036a1c4106f07011dc79d0c82410710bced8710904c43d0ddac3980612e9947ab6da85a0592c0063eee175cec10cb85280432e1520172c0fed8580403b6a141854d73b04036a14817b1063064852a71b0614a906c10af06400a743005d8a17690e812cd46d01ce8484186712a5e457a0ebcbfed7a072ffb628100cb75405c8032d4ca0124cf1815bb6d769ce81cbfedaa0403b69d4101aa5e8048cd5a03e6394f8ac9e917c9ce36e1d0641b87da4b0518bb690424101cb9ca1df03d0032dd9016b00fd56d0fed768056816d9cf9ad43f8ab25b2dce812fb0963208045578eda320904501ca1dd83bc182f20187363a5680b90bb1685b206906a06b0ba5328054f4600a7323055d03fb69e0153100da53504a92e5b696c173501c8829cbd08b81a5db01d949006fb721062d839dff5a983c41843fb696010ad402b1b0e24ee6890653208043c40194c901748a9a060736670464328770000002f04194842013e0529841a057f50c9c42c1061bdc81bf12cb6a10424142b01be03a081e86680a5259f55c8fb83f2d4e014af73924665a72e5b5d2c1 0x407fc7e866a7b30e90ea63c4f21418202d4b05b92a1a17c2726a473234e5e01a132a10032e190100cb96404cf0ac838d0a85f4f2bc39336641551381601f95fcd99dec03993bfb69d0641366098432804fad49c5a4800a76350418f477b67e16417626c512f832e4ca01b9da63a051f9282e7694e810e16337f700d743505ca16d986826cf3fa4306e8787ac191149f4c07f17bd3c99c3fb6e6010fedb48058f5e982f02f58bd6cc5d0bf43e8ffee76a1a8113a09621080619294ec1135862a71b0432e1920100cb644042c8aaee7619281b4d862a0432e50a010cb4218052ac07b000a8713048e4c34fad085294f1bc06ab6da84a0610a9c6c10cb842806db610a810a8d84e73b0400bf0807a8065c4182c7730a95a000a8723045b97ec4c46b42f80194c8812a40ff0cb63280432e592010cb962804efcfd430680a0082edb9c4d418291c1c45cc500183907f00b643405db02882e86b9acbfda8a041b891707fab6d854a056cfb614c641d85e73b045a5adc01cc4041dafe75a04486db695281542a71b04077806276d572064a9ff8c2402614801b6d852a0432e54a010cb621806e575cec1469629531a05e853a41b042b01a9eac3101dd2dc07706819c1a03d82ac1a5eaadb690e81ed87419041d12d007f300854340761790ec1d85e74b058b98f369ff92c17a1014a99a93bbb6a14e41)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x5adc0d9ea84a042e42e8aef2ffaa2814003fa9541c6d842a05bbb61394ec10018602ea0ba4b80cb953804f941877737731061f432550e010d9543804f943d06563853a72b07276a1681d9ea85a043f725a015f726700186a3b1b614e81a85e74b04ab03fb71a0101df8318c820100c6324055d8318842010fd52700186453a17406d061a1bb1ac87a4dc8f0fe00fedb404195b9c3fae1a0117ab6d853a05c95bfc186bb85e74b0438c32e14e0112800182a060e0183e6ac7f512b12c67e1ff22e6220a40f400ed8710418ad30acc8e72ffb66813242f05ea72a5ae1ba0e200fe875046c9f9818617af677565d95e73b051811d8039d4d4100e7435042d94c20113cdb6e75b046cd3e81a01838b4d952a054a42d084201062988b10f836550a0100182c6a07e90ff1206725f67419307b73818a443c0cb95480518cb4374211f330187b009652605ecd6f86b868f2ffb5a81cbfda6a04254842010096420053c8a993e8310842016675add65e73b04af313594a810fedc480400609d9d5ef83d03d599c7dc6b0cd44064c05f47e4733306b2003f642a7a92be0018256737bc0f20f36651f51aa33300db86404192d0054321040150c8c1061b0186a065eccb8036d954106500db9640407ff7eb419b5ed83b069019284f517f52f209d45c41823752ad39cb3446f70b60ba5438076979d2c1 0x1501a306e653c77e7a2060b818af23a405842987954814d91a8bc4b7bc2301226287fa5e05ea5be124063d84cee7614e81da8f75b053a3b63dd6c17c1d5e00c95440727b61281c9ed75a05f8bfb5c4241a84d73b0610b5c6c1064bc0062e9791a9818f473c062946901960063e01f5ebaa175d2c1063ad6fddbd9e7fb61c6415b27b61681500062d9dd0ed0181dc0d803b2e5a011324f170a7ad063cc7feda7490555818ec43c1265747a45b05ba0f40639836e14e010f5a85f74b043b6e5a01edbfa8b0405b9731061e8cbca0eda85804b76630293f69d0641435001a77067c400000fc10edc96804cd1fd1cb018750054322047d40190c9014e65ec2b50098546043952bc7327cbeda8a043b6a12010fec968043e7b2ff6ac10f7fda7109040062d418a14dcedc8c8e819befeda71907b6bdd6c10f153f127c9da54a055e120ed1f001cdc03b6a0817b000feda5056851062b40062b8187a7383783240f74b60cb6438043dc32e58e011ee00cb96005685cc5ccdf85be48c0ee419b4061885846ed9bc2d03c5384fe53bd3b4a9190f306800db86004036e58010fedb68043fb61a010fed968076e79d6c10fdb96805d440150c8010ad1bb4bb4775b31f513b52f0f757556556906285f0be1e10d94328043250ca01d9ea54a047ea8f75b049e53c9db54a07276a1281dbfe75a06a139cec1) (cond (Nat.blt j 13) 0x436e18a013aa0af194e95f03a0af0ae57b3276992810fedc980428c2d03b6d0a01b4da53a04062b16f7e97eb061e45f98a44e43425c4d862a044ec1fc2c041700003b6e1412290edb948042b45b40064f8b8d1b06ac3f6a1a011742ad0018eb7e64267aa301a7c065b818202a85320cb64280512b400d76550418e53ee0638df801870063c50a8ae818aa227158b09a019382ae481949dc1982914b0032e50812327b5da8119bd21935cac10019227a4063b5f810806069d819687fa2a252c2af2b6223426064b8c7e400965340418be0688c19ea1eb060ddb95b841a99941fc19be22c27d76f7a594ca83a0727b61a810fec948040064c5eecfed89ddfcad819ff067990f429c1a1bfcac5ba55d403b72941064d8192c0735cfe0406688193a2667f0064263c95d74b04192d543b254e016200ce6ba0018f9064b5edddecac90e428d43f53fd6fb7b30618c1ab9067ec19e21e37f15374899110fecb68043b2d920100b9640054815a0988c8d8e8182c5fc5f05ea064a019681b700da85304036a1541ca8d75b052da53109043b2a1a01ecaf75b0653294e810ec942807b3f6a6812ffa94d53b0403f61541fd532090407e17a73e552700b9544048cc9f1ba8183233ccbeda9a04ab0af9cec1869234523539064e48ccbd17858adff407685f06b206480029d0d410679c9e403b6e941 (cond (Nat.blt j 14) 0x123906bb819e2061d8cd4c8819f6060e11c060618114643374e04681b81f063e1e80d69252d94a8113132506b32200bcc1b80066a4193e066bc197b06395306cf4183d3919de9c02d94901235060e1ff0ccd2f06d01a7047a06ba819be061c8cc4bf8e067c8183446c424060d8039d954143f4630db65380403dd95411b606aa41930edbf76b0481e86366301e00cbfa52e18a812cbb03c019c0066e0186c42b651a04be018c30eefeda659043d13c018d400fec60ecb4280474ee4400668c182d7f13284b1060c470cb6538046a01a6446e06af819b206198c950e8bc83b2192013f70ee0e80fecb98043b2e5201ecfda8a055c03a4b99ab80065f41969060941827060adfacc892ad19c1b41abd066bcc064981a418612e95732f607306206073f246ec3a1ab49d0310c82012e45b694cb63a0430e80e20eda868046c4ba80065e4bf929c19300d0f4ba5fac6c0eec9885c90ef13618e8100b84a00dc94204dc0b72030006490196f06cb1fedf8c6801a73063e81941ab50669c18392e17ff43f56b2ee698da6f75b05cd86b032d0ca01641a5a063f909c18217c18fc0d965380418a8064a419fd63a664009632604196f1a50bc5f32018e12bb1a427f2e55a594cb62a04036e50810fdc948043b7252013670af0ef0fed9480767aa1a8100196a5f67f07f206280bbd1e10b90a068032e18a01 0x106ad4186e2b632acbed75a052060f403f61d4123b3f5da813fb065e018f71948641c6fd75a0418019a64af33e5ed06b36336f72b063f7729c424132864ca73a043f190a010019a60628539c1967065942f8192d06e941e1b4ab06688ca96521905b00c9642043f2592010fec6480727f5d681c6ed75a06d3254e81b4c652a0511bc6ff2fd063c40065f418784be064f97d82d41924c64d73b04406e452855d42e590a0100b432404d1b86fb2f9063b40067901979061d12e8193a5f2064e02c419201f506ba0196f1503c197547e32d5bc08cc8c9dbe8cf818ec2f800bd83b190a012f4ecfda6a04000ecb9404394200e90036a594101db84b41a6d0019ad065c08061acc4b1064c41941afd067c418a53645e9064bc186f0600a8060bc9dc18210f1864d73b041a6b6f076c0f50b4320804c9f2fb61a815665b00fecb4805f471065a0e8325b5d6c10bc0ec9648040066d01969781af806aa0533a0e30edb548041a6e0618c19e95e3064af2a75d6c106180c06199746a3418261e306ad8193d3a5065bc1aa806080daca941cc03fb71011e87f73a12b7001965681af206798187a3395be060f8a0619154682c1860060910b11b87fc032e598100db961055f863672e406f7f40cc981a3f6e42ab64bf169b2535cec12f66c0066c81961066b0197e1bd06ac01937060e8c8018e806d81ea85))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x419287e87b64344ee0a6774cbeda6a043b2d52010bc5be94b532a04eb41967767da8f73b041aa4001a31067981a23062949881b35066f01b2506bb0196d0639418e1062f43f82ec1b730699c2d86063ec1b2d3ba63f0669428949c1a2f0669c1f902756e3729727068d44bc4c458858c4cc506b07807a101c81bc4d01f4d965b294e813aa0b9632804d4e90b7002d5106bbc19c00678819ff062f41f948c1b2106ba0c271725068c44b44bc1a2b7236bf07a0668c2dc1a6363d0669418b306dbc18f73b663b0638402d94d010b10f9065a018a02e8064881870372bb5d6815193294e81082c5a06bac0067ec9b5342decafd7b043b18ca0106607363ca71a065b29ce813390b9631804df92fa52d8ca810ab001a22066dc1bc1af60733a8131062c93e019780ac06d901a38063b0eac18b60a70ef064f8187623306c981abd2019c206b8c1ae10ea5fa37036573837c064a8f1383364030610a9301801866001a21066d81c81987062c53dc19770ab06d8c1a37063acea98bc1975062d42983b8193d06ed4187523206c9419ac0671b2fb5da81cbfd76a047e003fb2c8106188cc36994864178cc01a41a019ae4b70a55f507336b377733331064940067b819b100da713041841b018018ab4f1065c42941a3162b065cc18a106cf418e53a4629062bc2801af700b65320439c193606eb81aee 0x59d007f5060c41aad77b0658c1aa9ea8f74b04006a941c3c063cc1a3c42a5b11bd4c1bdabc9d59c4718547e066cc3461237407a079c8808e3aa3dcec1065b81af07b20018f106d06bcd9c419f7361a85f73b045001aa106b0c95328043654ca01063b41a36347a4e3c18bb06bbd9b50901ba8379241ae5067cccf4187d221ecbfa8b04797b27dd6c14bf00fa85507ea14c641da5e73b046f7e9508641429531a0479c5dc0070b99bd0cc8a55a65b6a16811b932a1b846e1f1060808a40069d418e3068b0fe9f541bec4675a12bc00643260481acecbfeab046f403f69cc100fea770418ad23937306b841b7a3e97fd4019e546a469468101ae3669fda543904c914c32fb696810b97a701ef81a74064e8bdc192a069c0c001a6d07088dc0dbd0f41abd06ca1ecd38d4d4f94f9019e1c95d73b04714367606af8237037101cbcdc4196d37206f801a71069b4182337377d0019bc0ec954804e945a4006a803b254a013a31670019327f27b6724069b0ff8543f43e0c95428059bc1ae03e1f743109041a66da8f74b040064b819707702c1aae001a61068ed0890c4b062bd8dc24f5775067b04dd99d4acedc0069801a3a062b81bbb638668281ab026b06cf819e506cc01b2806288031d8d413e42a856b06aa50c58bd0848e819e23b706cd419b3c65d73b0419b900ec764041dc03fb1d41) (cond (Nat.blt j 18) 0x53366014e76ffaa28126f001af1482ecce0193f4764e35fd33a6f907e43306d85afc1bfa3eb513064b41e1106d8c44ad06cdcebd4cc8d08088f93a900019c18b406d89be8b81c88193e0ba06d81af92b036e1520106cd4ce1bdc3190ca01067f01b4700a54250402a548011c8a5fa24869c2c122720900a88ecf1b615281339001ab4067d81936237c6da54a0499c9fdae5eedaf73b0488c6a002a1c0c17e17f1b9da32a0432e48601001aae3203367a82312fd2626b4001ae1071d81aad00eda730403fa9d41063ec2a41b2ffea85390403fb6841064ad1892bd7a4ffcc9cf801be63b706f8802a54dc16aa3e02ba24f841b222272fa76476a37f77e2e83790db8528049dd3f441f406afc1977edaf74b047d6e7690e811f61f5009c0e871b614a81327001ab6071ad29819240a006c99a901a6d43b076070b50b12a0ee4bf568178818c8b01a87b8880193fb2e9241061441b2706afcee4ee8f142220378372607f13dc7c03fc19711ee06ae4006cdc1f8ed81b243253bb46c06ae0cc00369d1411f3fda410905f900071981a7d06cd0b07b3b43b53b64a33b3063fcd9d6947c168dc37c15367d3297752ef1fe42322b3223b846906add4ee9068132fd87ea4b05f87fa904241001c6407757f37800da854047ac18fa00da950048f88987b47e3fb69c2411ed952a71b05e8c8ecc843254c201 (cond (Nat.blt j 19) 0x418e44a96b82f9060984b91e4006cd41ae24230ff06e9402194dc1066892e419700c266006df9499c90cbc1ab706ad418e24a76b62f7060904b11dc006ccc1aff066841aea074065bc1d54b508403fb5d410698818f6378301aa60fc4b7070ec1c2006af4032e588137a37b47373776d2e573976f2f44334d0d94a8aa872e9c6da85a056a818be0628803f6e9417f17f37f552706cd4ab0bace9cda949b1b550a8100db955076e79d2c13b6067a81b7e001b2b06a88506c06d0fea858043d019784af070cc186e09bd82acaf065a4061f07064a81b30521067a01b7c7223b63be3b900e84be5fb50bdccc1a2906ded0c01c7e06cbc1b2b062ffaa104241060e8006c9c1a7e0724f7065d43c41b776f506af92b11fca57d32247d4f942a36e5f163327d37046927072f5730b45c9e5484aec62bf56b32a1790ec1301a364be42b4ff34e7f23e337e3736f20a7dc9e75b04039d5141064901b6a4e006dfff90c424147e3a706c9c006c881ba5070cc19704a763006ad403fae9412e05770eb2fc4f362d4632732e427a00edb8704d9cda5ca02b4da83194ca0142242106dbc02a14d416ecc6db85a04ba85e73b07aa14c641068ac19f14b34204f436cea8310907aa14864146b7e57e33b63712b53666e500c6424041881e71b6a1281377dc9543907aa108641066e52c48ec2610820106ce819e8 0x1074981ad42b00bc56113b066fc1b284f64734e756347463b67d2e74b32ba43e3c1be347547609cf4fa418351277bf072a5a8c19293818a3001b3c06dc01d2513a473381be2474475066f81b274d3d55899f12c90f42ed5813998e8b98ae41c3e2792ac47206a06ea81b234260f100953220727aa168127d37a0e806e0feb9680452a3fed874904a841b72068a01860ed8f74b06e7610e810214b5c6c1852d41b049dd1b8035d0c0106db2e7b50e81063effb504241061d8006cbc1b63066c41afa193a04b54d59bd2950c1d2a2064c4eb1e842b94cd2e58b4ae4ab01ab7071b10f4fe5db5090ccdcbc3909e727b69681277fed870904fb50f94e14e54e81a6f061bfb63dcec106eb0036a0c41001b3e073d5852e128066b138ca252d14c18a19a8ad022a0061d89dcac0a841c740ae2f006ec02fdda1ca8cb8006cf41b2906484e8c19ab4e212752f6693a677b47f3a77d1810fcc941ab106bd0c80ad4ae0338bd4206ebdd9ccb5ca42fc2f8bc0bbcbc54dc39c1a27536061ac1a6b06ea42e80073c419aa06bcc187812643f43e4600ac4615364cbc18062802f54728001b3b323066a418e900eda830418ac4b87fc071c81bb906d810fd4ccbd92eda740904c894c5aad2d83a550a0106ce803b655c1060ac1ba972f3e73eb297dcbbc006b8c4801ba60c19a473c72633106e801ab906adc186e))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x55cbaff2a281620066001b7d681ae317b4b44b65274b3467067c55897c589c18f7064b41c6c067bc6d01c7f0719909f72548641061d05989065801c2221ee8a945a16b8006ff41b7b06c981c7d0719018f56251794b24b17772a54e41067f1de9706b812cd49119019ee53f5ee00d7323041bfd0fb9528042e548201456ec19b1419d5acd5f085771ef5bd62fc85ed3b06db2a1681da85219054fed3214a8100ed43504dcf21fb52c10669c1bab06fac1a6556106fdc006dc01ba406bed9b95d419f2529b6ca75a05aad0e4c0678469968dac41c730678c03b6dd410edb868041c6106acc5ac1bf1071a419e3071bc1c36ec8fd7b045cd7b818f457506e981bba069837214824106fc6dbb216817a80feb648053dc18fd065fd5d8006da019ea7680eb9528050c44066ed4b16ec1c36066e45f81aad16506fac1c6b0718c19bd071a41c3027027157964b952a044d15ce5729ce8116c5e7064a418ed56e06dfc1aed5714f30a426b06fac1a39001b7806dc81b641625685390e307206bb07070cc18be062b97b99818b019664ef06c8c4b5df9ed11e93b99889b578003aa1cc1152cc9f53b018af064953d55cf2ff6a68133b36f060d11eccf04c50994c681060e419b136b33cc4d952a040074a01bab06b95df41be5477129478001b6c0bd06780df41c7006bdc7cd509d894d01af5138001b71 0x5fec1c6306ac41bf7066a419230ae723c95ed4b046985c51a1ef0006fbc1be9070f41b7e2c1e01a2f4bd068b41b210631b9068f4fe81ced06dd01ba65746fb074c5784efdefdfcdeec1b720a114ad93b89c54cb2faa1a814bb66a067d32ffa9a81a65ed3b0400c1a397ef2e77bb06db87074068a41a2b1e626c1be1ef65ca73a041b65001be9141c81a2906bec6cc1c39072e41cb1068ac1a3706e815b81cb7071f819b9065e59b56f81d6900ecba5041b3c0982108049a4bff72a086417f46f253a070c16f8006efc1b7406e0688c1a2506bdc1a333f00738c1b6a072cc1c7a1dfad6cded5fa41b7006d919e6e72a1a8106588aac1a3866866200963200538ae7b29a81ebfca6a043fae5201001bbf06eac1b36635066b51d41a019fd1e25e1068b5591bb41caf067fde7c1c7f06bc46a41ce80729c1a21072b41c740689d6c5389bad390f453f94d96c1b94706fe6e72a1681dc8521904193166163b06f8d6881a7d781c2fb9ec85a05ed01c077fa5b5066f96cc3ad50a015b1ebfca5a0400709c1ba506cc01bb90689d4f868c92d4c15851bc18819f71bc5bb4f85aa06bad2f12f96adb958bc19a7067e55a97e4d070a5e9c1ca7071bb72a14e4156e455bd5c03ae14a010c1c3257306ff419b95b03a47f55710eb96480579989019bc1a91fa5e840d015cff50c424157106ee329ff52c1) (cond (Nat.blt j 23) 0x1070f01b32066e819383ee63e301bef37200d974306e75d0e81329740a050fc049006af8192806de9cf81b36072fc63e0539842a054e5d0a81842a10b065d2e86c106ca80441b7306dd55ea552e86c1368066c3fb6e86413e3001dbf341bf6070a8e67667e3b9071f14b81c38070f01da300ea8750419f51a3069d4186512937b5ae06f814bb1b69d6817346223e00bc0fdc9580419af065ac47f3eb9541905de069c1cb3063f3a9d042410043b20fc062f949800c1be4002072fc0119dc0101beb00da975040081bea5ac001a6b06ed079c2981b2f068f41a3b4eb3593c1ba80ed3350608cd9d3fd480d994899a4332c17e7e94753ed063841827301aff071bc3b5d0e01523001bfb071a41b720a406cb4794d06e9818214625d19018231a85f40eb068e4b069a41bb233336536406f068ed3a54f53a01a215a0074917b019fd071857c8a1b711fcd6de953b4ec14ae0adcbfea5a059d4006dbc1bf850a0e80a1068d88069981baf33036236157d06ca87881ba37fe43f461060806957c419fa5e91c6d327a9d6810719df9727ae1681068d939198819e44f85384e3061981c71071a01ab606ff01bfa066b819280b372ab87ed4b042a032e1ca015aa5ab37d5ac061ea7fd4b04007b068c9380e103881a3000fda75041a3f06ea0ca4cecce98f41b231bb06df1fdd3d13d93cd4cd2f81861 (cond (Nat.blt j 24) 0x1303396e96d418f7091adbd41a37071f0192b001a7c0a83ef064a81bf6002bc2d42c41e2c0738d20c9643804182000cb9560432d50e01b5da74a041cff074c81d3e0fedb5804fa01801a72b9da74a041941967063c50e5c8281063d019b0074001e3e073ed6b41e22078dd6b96b00078f41cfe073e96b01cba008721504196b0638d6b0006e90343e3e3fedba09041c6c0c06e606db01c6d871ba0b040078dc1c74071b41c72071b81e5bd803b26141430072cc03259541073c96901cfb078d01cac072b81df900a87470402a5d1c106d801b3806cd81ca40a300d8743041a795403b61d017780d7420805975d0a814d5fc1a55f07ee575d0e8140186595b843a04187206b8819a000db8430403ea1d4100edb840486b9070d10a437254a012846419a6ec87419059070e373fae28100183d06495b941b75eba41090656e90e8106c8d13400edc95805095b959d418c3b654a01952ba1b04006d070e81a81c7000d874104036610c10cb943805acdaec02e595414be56c00a841304806da7ea104241529741a040365d0410ed9438043f650e016686783f81b36a4c97ea4b041b7f001c3e074e01c64073ac197000954130419f11085e2065941b39feba109041d223fb07097ae1d0641018681c60067ba1d2e86c1301c22070819ecfc4dd8dd46b94da1b05193fb68424114193901606df01b7e 0x10a94390ed96380429a5ae10e81001d6c30306ef03fc500edb76041de5003f03b69d201067001e670f60fa0632b006e072cc80769c2a8c0b4074a01dc3b258a013e84a4075c01ea90748c1e6e0097430041cfa0f90ae07806bc01aaa06fe003b69d0100edb7405fb838c036dd0c15f396b742a042cc00ef0f370aa41a01d210703cf8803b25901437072ad1f41981d600799d5064d01932064c02a03b250e015ef2e11c284cddd972769d281c97d74b07b6ffaac100edba304fc82fc1bab0a7069cc1fc1cefc6d743a041bec0a30ab001e7e0798143ba38192b5e9073e41a10c01d7a3c3077c8a841801cf5074e50a4415189ce479c1a71081ceb070cd7b819000e60e9079f41cb2072d81cf80674d0bc1d7938a81f428073d003b25481077c371b9d6c100dc960050f9cd478c1a6d725072b3fae1c6415f2078eced49064997901d34064a01f03b258e01071f91c1906306e8c1b7b0739c3ae10e010780795e607cfeba41904206f8c29c28829018a90679c00d74108041ee106e82c197cba4a041ba3001e71073b1b1d08c1d6d00fecb504eb01c76074ac1e32078f01aa323c072881931fecba19041c69070901c2006de81b640605ba832a10b07b6e8424107b7647283f90fed95804fdc00b7070ac2e02d118c1ce2074981e2d7200ab4c029d5141072dc1bff06ff418250ac52b461))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x10eb0ff0ec0619c183f061841a41dfa381e6123700cb860052a53e92a1385ee02101eee06ba81aec073f41cae074bc1bb206fc84f99a1b069b8016507bf01d77075ac3a4186506c060f4c2354a84a74e04f9342f41db7077800290c541067e019f4073ec1930068e818a073e2e6076d092be4f77a66286210058c1efa067841d75075a439c186306a060eca2334a64a54be4f70759c1db5101cab73d2bd7a5074b0d12b0628c29c1a3948ad8b9403a9d141d9ea75a04016007bdc1d2c342e019ba066f81d72075983901860067060e072304a34a24bb4f4076c81eb906fb01b36076c19884e1f99e8832dd0e0134e074a0b8449d04428c207491264ac9ce4054ac560edd9eb85a05185ba43a07e90c8241004e81d76074e81d2607bc41eaf075803c84fc2f82fc1d6c060e8184032e5481060cdb077b018310b1076ac1eb206194186900a752305af41be406cb819ea00b8743041da763957e12f061dc1a3f0d963280544784b17a8eba5219050078b53a4a066cc19af00ba41506172dce8195cb73a065ae90e812b306f941be3d9ec85a0767add681c87ea4b046eb7fa4b041cf20bc001c280f10740fec868044073c373faa2810b90f0b87ea4b041b49f000b687cba4a041ac2e0007e074e25b2dd68196cba5a04197e06aa0012846600edc74065b1d0e8100dc74304000edb920403b6e581 0x167e2ff672c6da43a0763fa9e810fc6328071bf6168101fadfa54ec1d700a307106bc40075d8c06ce85b9895eb81d6f062894f9fa001a41a90fdca980403729cc1070bc1a7917c96ca75a041b365367aa7e653a002069dc1b351697a7075a80075b01d701a0184883e01ef96a211f89e981abe00edc9404806ccc02e6104123306ac0187613b2ff6a41275f6001d6d075cc1d6917d07bd99fc1ded078b003aa614100ed985043cc19f5067e43f41dad077b41d640cb843807f6e1d24106316112506b841aab075067152f003fb70817f0dcfea9a05e8c1ab9fedba490461211332f806f819f019625ee0019f3077941d3e7c1abd06307bb99dc4f41aa70ed067bc1de77b9074d03074b01a2906206f0bb074e84cc1b0488595cba4a0549007b7067c41de3074f1d06aec1841eec67513b06a943ac19ed077941aaf76d070e42e032f50621200ec67987ba41a0418a82e5001d3a6d49018c1882441a232e4501901cb3001c623c193e2e362d634001ce617316f07c985c839c1dea07c8c1eea075dc1d79075f41da1077841ee80765c9070c42f41cbb86da74a0418e0063881864c9da75a065b69d681165061e13f02fc8f13852bd4812b81af07664e74e6542ba1b04b953f8b639542a05eb01b2a0dc6328058993d98b19affa9c424166f0059c1efe074cc1b8f075e41ee007af01d6d16c) (cond (Nat.blt j 28) 0x11ab6be13333c537007a87b01a7e06a880368c54100da41506e5768ec13d98469c007ce41e2407dfc7b01db41e61e8069981e6307df01dee06f90a079bc3d46881f3d160077d81dfa07d841d2e062f81f47843b69d601063cd588add4a54a81ed5d88070c41a7b172feda4190418fe1b56e836706bb86c06073a8352232e57692c11a363d001db016f160521edbfa7b04b95db73a0449c5ddba0007cc87843b85ec1de7079b81af31b51a51a91aa076a084fe001dfc1be1e41e056f078ec1f7406ef001d50841079981df107ce030087413041ce206dc86c46981a34079ac1da51ad1a24fb6e04fa2869d7a86a06b01ae0001f74078c46f46ed3fcab54804d41f360075411041ab2079a5af9a9ccf419a863413517a15ab818f4b97da4b05b843b6e56011771364f70ff0db843804007dbc1e3b1bc1b61b84fa2a84fb1746be063c3fb69024100eda45041ab627362776e3270614f2b9da73a06e5f506c15e0329710a0401b5075f86d84a81de40789148c6a8cb01ba852406752d001d7d1b11b51290778c1e230608c31a932b06ff41ba72b1075a018bd2657ab2a100ecb900559069c1900075fc1d7b1af5449c1a29131076f41de1078841f283cb077fdac57d8a06b8494425677b706bbc9904e85b1ad418a706fe589ccc0197b006bc1d7e1b25003b6a501062a4698bfc1ba3068ffa90c8241 (cond (Nat.blt j 29) 0x1077dc1e2b079f41e3b063d42f41ceb606b41fa0078c44e07941ec191ec01fa4072ddcb41b291a306af43e19c81e7b06ffc1aa506aa41ea607efc1c27078f40369d58144193a1f206cf090f496db75a0419c46fa0736a5bb696810f80e9632804017e06a801aa4078e01e7896db85a0614ae86c10e9072e81cb6064f84803c870ec852804007ee419325640ed9628044984c83c41cb7072cdbc8193b0648c3f43b721a01563c87da4b041877064dc1de209d70a3a0003b6dd6010619f6dfe92c1565ecfdb8a04007dac7f81de6077e87e87f41e6c078a818e40ac072e8717c07dbc1e201271b406a4ddfc1f7307299bf01b2217206fb8694ba94c8307a9c1b2c1e2fed7419041de207781580df14d878d5894d54a07896a06f4007da47f01de41f807ebd4e8ba14ec1870170079a81e28063882a81cb8145e81f6d077f84946c81a1106aa81bec072901a72069d84edbfdab055366c9db75a04192e3774c007d987e41de1077d41fac1f55372e553852d07bbc1e670789418bf0a7072d40369d08117607da41dfa1211ae06435de41f6d07281bd81af206bf05b01aa60e106fa05fd4c09d072650095320057fc375b90cec1dbc07294ddbb5fe92c153b521007c47d14a4b84183d53853a076e9b8b690c824133f0cba438054e401f1073c81aa0071e8dbc31b8060e94d41dab0fec95804e9c1db6 0x177206c884e46ec18e8305b4197a13c00ba5450418ffba4320904706b8055b0203b72a60106eca4db1b061b290e810018bc5255e5063ca5b71d681001fee0758bfb6c42410fedc8804007ff01df24c6c018bd075841d7f073c5d9c1af707cf56a17e4037258815a6216fc02e19541062d48a003fb2dc11380c7cc1eef06dd3ae1506411ef1f007898007213a073d01e251381ef008fc1e331b7079b41eb107ee01f3932f15007898afcf081ceb0dd840262076981da423706f888d17d8007fd01aef2c6a018b55a057f5b8062bc8897f088c4d41b6f073c47b836e90e01001eaf1b307ab41fb407bfc607891cadcb36e1d0241381fc1b3007b9dcf0306bb36e90424172b069008e08f0ca01ee957b574079a01da0b6da75a041c43ac1d335b00c023923a23623456e32607ef81eb107fa81c32079901faf07bf15f41bbc074c95e41b38108bc3a97b88b15c9e8d790273806cb089c3008e48cc8d41fae0c192b06cf41e42876e5d0641660222001e337b8072fc1b3b735008d81dfe07e8c8d48c81e2607a901e62063f03901cf213f1ec078e01fa77c6d06a81e6407eac906ab02882841ac1cbe06b901ea27340ff21f95d896b41c72064c8a15dd0036e58815a900db98505bb02077e56e5be4e89abce8c1b62001b7b6e86ec01cb0193e63f0f8edb8749076dfa92c1201ce00f1001f7c22b22f)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x163c16d6f4001d39076cd8d41ba507ac402b6079f8ac81abc075d818f61662aa076c96fc1cfe06de18c81aa46ed00ad4ad0ac41d757e906f841d373e407facaa81df906aed7d19a4597b6fdd6c16205bd22b63006e881b7606dc2536d4e816ea73c0ed9428041aa094b853a041db5062c6e3e9d68100aac1e772af67b069dc1cf5236097b998c4fc3a48f83a802aa079d99e81a76073d8a8818ee064c03725520117800ab0283f2ab07be04f41df042942a13c5eb63c5ea0628988c5a01d7a3ea069d90c81ce4766077f0eb418ea00aaca9c1aad3c1ab1677075ac2075066cdfd1bc178c1aaf06a3ba07f8402aa07bd0aa4036e84c107c3cd06abc1da11f0401f7707aec1e3c077b4032e95011a100a7321041db7074bc1cb7069ad532e8e810a6073a84063b97ad0e93a05c42181ca6061ec07350ec5428045009fc1aa5074ade84706aa59bc9a5ddc18321f46b0072fed5368ec17e36f87326e7649532a041ca1061d8013b3f5d681ecfdb5a041cb872d009f41e6507007fc81eeb07aac1ea907a8c36950e01065887c04a82941d381fa07fb41e7e0676819a4066a01d2406ca8199de9afc1d74248076c0036e94c1fdba109045cc3258ca0109d95d981ba7074add165001dac076c018be5bd07afecb109041e36874cb1b045b01ba468007ab41dfe0a0a09c01cfd07b84cf9f00ba103041d6c 0x41969064ddfd41d25b85da3b041a720659b27f9d681139074ddbd0192976bc4d852a04007cd41f672f92fc2fd63c076951e819f106bfdfed20770a1072cc3c03081cfd063c81f5d894fdfdc1a290659419a531fc5eddca86218bc007b90bf0be0bed8ef276e1681067bcbbc1fc1b2107cf4025508817311c19a2068981af806bd1d80183862e7aa629431a05d89ac41cff854da3b072fb61681ed8fa7b05aa9e80f97553a8ec167a073e40079f42b81e01eb90ecb86805e876e3a9ec1db8fa7b05e84363606decbfa7b04600bb81937c9edb5a05f881b4007c941f3707ad4b84029d4941066075d01af27c196e064a8192c54cb73a05ec478c1eb00dc9648059e81a818bf073a81f2c77a0dc542806152dcec100dc7540773ae1681dcfea7a07ae3e9ec1073a373fad681b54ea3b0402bd2e10a1d01b3b07dc84ec1ae76ad076841e25172067a4182a13c7265f906b95888fc01ff72b64c4062d81df3077c41de707cb50f90fc1aab1716206715ff062dd8e030769d8fd4861c2c107bd80063f59b9de4187700af828712ba075f819e672306b88fb41ff42b37f206b91aa818275f607dbc4e04e45bc19b007889306ce81bea297f18d4966e062d08063f08d41ba06f50dc942804494cb53a041d2463717800d954404007ad81fe7075e81ae05fc6e00075431056f41aa96f606a9d8d367a9d281) (cond (Nat.blt j 33) 0x13350719c507fa2e0f68ac100d81ce01da706eec1bb965db73a041fe517a071903b6e1601325b82da1b04033907ce4cf428f007fb86dc3841b6372906cfc20a3a428e707ec8183c060f81e6d0799c18be07bc01b2506c9c7b86e12e92ec7b59f1bb59ec19336b407f0788d2d81c6707e94007cc8ce01f7407e98cf01fbb0e006d89ca002e59441068842c41bb5063f4032dd8010a1f81b3c07fac4b41bb007a06f077881d2c074a81e620b407e981838075901af206e0edc7680516ab23157a069940372dc41066d17bd7a019e006eb05ca5b2e168100b8533056853ba1b044b81f77063a41d357a2064a818a506dbe53214a811f21768ec106aac196394cb52a04696ed75a065bb6d68163cb52d71b04032d060881d34123065983fa5920100cb019f6343f2e1a01074c72ff69e8100c941f6107dcc1b2b076c509c182707dd5e0a30ad072fc1e31073e41cfb06e8c1b2f6f5201aff081d2907dad384e062001ef032832432706df019b02af2fc0ac0fb063f5be81b6276d56a531530060881970064b8193e0edc648054c5fec1d2b067fd4cc1d630defd67e1734412c6ed85a04006def1b6dd681065a90904f83f5be4192e1f617a8ec1001f3a07db01eea321661073d0bd81b24076a8182007db9707c078a81cf206de01b7c0a1982991fc4a46854ba3b043e81f630748418f66f30a156352a (cond (Nat.blt j 34) 0x1541d4fc9db76a05c069901df0101a3406e901ba206e981f2b0095324059bd8a418ea77b5a252a730076841de7676076bc1b2d6750b67a077977fd65ea3b04007fccea4ea19077ef276e1a8177f077b81df0061fc1f6d00cb866041f42d42d82dc1f2615068187907bf8187a00ec86404218187a076b019ee625671006ecfdb6a059bc007fb4e88e8dde81de9061e82d01e81da9c94da3b06d9768ec166cc9edb6a04037e07fa4decdfc1f280a0c1dd81876076a41b331c5f01daf06cfc1de507abd8d98bd98e532e8e8106cf01b78079d803721c41075841a2506fdc2a028f90ab5463b3cbeda7a05600d8653041ef000ed86404007d84de01fe30a0a9dc018700768c1b2d076a41b3906cec1de136d076fc2826066e419fb066dcb80186907cf81bf307be2532dce812d89c1ef100dc8640773ae1a812690b3075eb73fada81b65ea3b04037207bf8dcdda81dbb07a8c1b79078cc029d954107ad86a01a28c9da76a041ef00e506da419f9060ad52084281101cf0067cb73a9da8106fa5972dce8107b9c036c36d0688c1eec06d9419f50609dd901db3079f58917f7b7e9da8107b84665db83a06572e0e8194cb83a04254c8201062841c6c062e0cb8193c14036736673e06feffb688641067b81820076b01e76101be006ef861c1feb94cb82a045fc1c69062d4732b064e6e1f686c1001e3b 0x41c2407a981ea80e3082e03a4292606b884d5bdd2f09e8007a8c1cb923f266076fd0c5bd802c2b41e6e06ff85b029690a3bc1e6806fc81c2007a91ee857293a216f17b101e7e072e3b3edda813a207ed1972e8e81002cc3b9bac1fb40e60028eb1c2a41e6406fb81e6a06fe81bfc07a8b27adda81c9eb86a041e7ab8ea75a042bc1d3700edc92042f804346bb010cc182b010b81928010c5ac40430069a4042f773010b81a77010bbb3f69e81010b02c4042bc8eda7a04042906ac4042806af804270b7010981af801094ad40424c8da75a040422b8da75a0404203f500ffc79403fd06d8003fd06d8403fc06ea003fb0708c03fa94da72a0403f467500fc869c03f50648803f5063b403f072800fbd9c403ee060a4007efc0372614100fbc9a4007ed8f8803e94b900fb00369d98100fa86f403e900da75204007dc9aa8007dc41d403e16a90028f1726001f36066c0007cd4035d50c1001f3300a754104007ee819aa001fb906680007ee0029d4c41001f634a3001fb5121001ff000d752504007fb8029d4841001ffe00d732104007ff018a9001ffb12b00282232600282e7fc0029616ec001f3807dd4eb01ff73ad3a9071065ec283e7a4062901db706d844c41e6d0a3a418f506d8c1dbd06db41b6f077cccd01df53a107af41f3207fcc282a06ecdde59c1b072b41dad063f5dfc18e6))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41fec06ce80781f270ba07807ff858c282407907a07f8c1f2307ec42a2922307cfc29bb0679c28220a4c02c42d81dff5c1cfb0096524050062b9b281f480a4941d6c0a1e0183c07606af01b3e62b871a0479c03aa15410a1c01fe800cb622041a7107bcc1d67066943f718a01729c6da53a065318ca81067a0007bfc1fbb077dc1cf30a4903a81c81efbedb871904283b06ad01b3607dc81881da21bb066e8007bf42c01c01fb9077d41cf11d200cb532041f380e706df81fa60a0dcb1767a9da81dcea75a05c8e53714e81066a819b5067841d7d065ecfac007be01b7a1c28330ab06b07ed01df0073b1932d4e81301f330e206dbc1fa107adc19bb143f719201069901e2a081f419be070f01978066c8fa01d7a001ef507ec65329ca8107361bf428f36fe1b6001ef306dd436e192010a0b429418c1fe90a7d01fae077a994ae86c106307dec3cc1ab73aa1a810c28ef065c86c819b8068fa53194a816f6001eee07ea81f2a0b93e0edc8719051075c41c23066a4075c9837190a01070d43d41eab004981fe70a2a028bf1e6071a01f220a2b81a303c2c41f7207aa81e72070981c220b6076d0576b0c197b066c81e6207d07e98184c7844be09be41ae40ed0f507eec0381ea727b0f612207ed801e4071981f201240a2f41fe5068b82d028ac076c837690a3c4d0af079a81bf4079c01c20 0x4306cac1eed07c9c3c83e43d0036e99810a0ec1f240a5f828a10a5c4292406ab01ebe0a3071f81a2e0a0dc1e05a5db47ecec45a81ee216b0120a1b81fed06cc41fff7fc76d18a12e0c1b6906f8e5321ca810a4881a2c07af00101cbf23f4028eb12b0e507b941c73241ef906cbddc81ffd07d8c296e07dec1ce10f8063843b7212012b784cba3a041c7307b941aa706bcc1b371ad1a9008f0d0a3a04a03881ee2071c0607bd81b2c7f70a1a41fe807fe84802a2707de01a207f996c874a041aac06d8c1eb70edc8580428f8854c73b0402382428e41240be07af81c6c0edc758041ef106c9dda81f803b7258176207fd01f3a0a5941cb60ed9648042134071bc1ebd06cf41aeb06cbcab86946841c6b069fc0141fea07c888d01ff207998286107f801f7000964310419e8094310804a9019fe12007ab828f406ea85f80361c4c17b9008c01f6c0a4f42f85c029e80a0c419f406b07cd039c1bac0a50a60a0ac2b8e2a973c7630a90e81c60ab10d301ca800853230428f6e1c424107af81db6162067b80fedb87905f841ca207e8819ec076d0007cbc2881bb10a1a948d1e4ffc1d234211ec076cc19eb001f2e0e107f06ec01f2807ee01d7494c853a0419be067d44521711dc7c819af07485936d4e817660ed6428041c7513807ba400bd07b0a08429028592e14e817630edb6480419aa7b9) (cond (Nat.blt j 38) 0x12ed001a56072a89901f342abecfda5a040061797062441d2e2f6093c81a2a07fa0292e338067e01e3a0018193cb481981d2d181a2a068b04d9f89dc41b3500edca607b6948641c96da5b044c428bf061b41b6ec9edb7a051e01934061f01f6b0f5067a8061b4c1841a24081cac2f05a146d072c01da000d3c507cd68cac42c10a0e01b782ba7bb0022c1f2d00212c00539c2444c5d029ae00edc75044ac187657b072a01f2886db73a041c79075bc1d792e907fd4ab001c594029706aa803c1dac00e16000e16500d16900d0a59003c1d3b00e074f80341f2f00c07cc002c282100b13f00c0f400b0f400a1270090f30080f300707dc80184a40144a40104b000c4c400829f0009a81fa66c29790a3d828770a0a04d81ff607db8a1390f107bb850a8a0408292c06ad01ee6071d81c3a068d85c0183c067fc283f0ab07bd01b3406db1ddc1c74009a5a0a3d44d491380f007bb440a89c1c77073ac1b392390a09c1f6d0a0ac498287607cac1f2d07fd4297827807bcc5072a6572e8e81147e1988183b07c98ec802676028f31331c4d83b81eeb00dba36042a24071d01ce806cd88d8282407da828281230a1cc1f2807ca81ff206db81b2e071f81ef0eba5439058fc1ca50e5b6e96811f4060dc1f223ae01407fe4287007fbc282107d9c98c1ce506ccc8cc1b6b071ec4d418af07ad428ef12f (cond (Nat.blt j 39) 0x123b0a6d6592dcac10b206cec29a807d98007d07a06b06a06806507707006d0a00730759c18050a7e8187d071c44f4cbdb52b1a9062910f44e89cc1a6306100ba535050f41ef2285b41efe00b8723041a6206990d0a89c1f314403690d410a6901f6807d804c84d41b370c1d7c236001cc1b01e41d81e01a01f01bc1d63069801a622c2a2507cbc694cad7527171105d5a439071b4e304d84e44c45a8f1340a68e5bb1d68107cf88d01b35dc9642904007307906907606a06c0700740630612003f6dd41074fcc9d352312f601a3b641ce30668018a277f07585b981b3207cf4297f116e47fccfc9d828fc0a6ac1ff90a4ff721d064133a079a81fee32086ba43a04006f06806c065061074f0c91052012c061fc1a39068eca144a430a3fc1c6600ecb8504598007306f7c1c018c1b41981a81b9d074e8197b322393f84a9de81d3c6e106cb41f38068dc1a3900db7320429fb07c94187c1ff694864112900ec75404ac8036951c10a5d8af01a32401cba12c084a49a829a207fc01fe60a4d81a200798864202f801870286b0ecb858041ee026b3f30a6801fe4001bf3084f88fc1c3d129001adb065781881995074c819732fa193d8489dc81d346b906c941f30061d4ae01a2e301cb61211250a3d430a5f81fec0a4c819fc0819fd078f81fe22f43fc0019547c297d07fac293107f9443f8 0x10030874c8c800d417d0030e20739c00c72b40023c34c66191fd010385f05d41d7e1b200207f9c01050fdb7680401130758000d20758400c966c0020a507eb400828b00032803b6cd410020a807dec010690010906ac00181f81f7c00507d07df40142881ae40060710749c01c2b41ce80060ac073b40182ac1f6e0050a4065a401428c1b3c0040a3c800c297a0020a6c4007f07c0700a506f0a0075b01a683340661c1cf00650c2ab307eb81de4078f8da8036e1d410a184bc01d2d4620a6dcbc828250a5ac007d06e0730a007406807f07107907607a075a8cc9e52e0630699819050699c1a691ac482a2c301fa62029fd0629c18a0071b91811841c7413e07c884f428601602765cd84d884541c7e33d070aa16dd0e8106de42825))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1]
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
