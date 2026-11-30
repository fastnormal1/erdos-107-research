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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,true)],[(293,false),(3038,false)],[(293,false)],[(2748,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401c0325d90100500c976004007b0b900987640400790b7009876204013a00dcb5504013800dcb5304010032e958100000037c100cba540407c03ea154101d00ea8550406c032a144101900ba855040680369d54101800da751040580329d54101400ca753040480329d44101000ba7550403802a5d5c101b00c8753040640321d44101700b87550405402e1d4c101306b00a875504008a01006800a8753040380261d44100700c86510401802dd944100400a7651040085005000000f04021d95010000001fc100876510400bf00dcb43040600261d1810160098744040500261d0810040096544040000005f0402595001002c80372ccc100800a8733040240261cd01002b00372c8c100000023c100a8723040000001f040261c901001dc0394c941001d40354c941001cc0354c8c1001c40354c841001bc02d4c941001b40294c941001ac0294c841001a40254c9410019c0214c9410019401d4c9410018c0150c9c1001840150c801001840354c54101f00b53150407402d4c4c101b00a531504006000d5213040780354844101c00b52130406802d4844101800a521304058029484410140054217040480150848101000542100404c024c848101100632120403ca005321204034800532100402c010c8481004005210504000000cf04014840c1004003210204000000af04000027c1 0x1005a032e94a010059832e90a01007c4261d0a01004dc26190a01006fc25950a01004f832ea0601006ac7a4261d8601004e832e9460100794261d0601004ac2619060100784261cc6010049c2618c601004c032e88601006ec261c86010048426188601008f432cc8601008ec328c8601008e4364c8601008dc324c8601008d4320c8601008cc260c8601008c431cc8601008bc29cc8601008b425cc8601008ac21cc8601008a4318c86010089c258c860100894218c86010088c350c860100884310c8601007fc250c8601007f4210c8601007ec1d0c8601007e4190c8601004cc5c4261d82010038832e94201002d426190201005ac261cc201002c42618c201004e41950c20100594261c8201002ac26184201004cc195042010079430c842010078c24c842010078420c84201006fc1cc84201006f418c84201006ec10c84201006e003b72d4100b00dcb900402c0372a50100900dca920401c0372a40100600dba90040101e8032ea5010000001bc107700cba920401a700dcb8504007300cba8604007100cba820401a100dcb7304006d00cba760400f500fa8750400f300ea8750400f100da8750400ef00da8710400ed00ca8730400eb00ca8710400e900ba8750400e700ba8730400e800c98700400e60e300a9872040081b400e30e000a987004016600dcb630401c03261801) (cond (Nat.blt j 3) 0x7f72d024100eabb72d024100adaea15024100b98bfaa1d50241001effb2c424100e8bb72c424100e8372d4424100af8bdaa1d4424100df372c84241003fe9d88424100dd3f948424100dcbf548424100dc3b548424100dbbb148424100db37148424100dabed48424100da3ad48424100d9b6d48424100d932d48424100d8be948424100d83a948424100cfb6948424100cf2e948424100ce87daa548424100ce09aaa148424100285d9084241006bc3fb2a601006b43f72a601006ac3b72a601006a83faea601006a03f6ea601006983b6ea601006907e83f2ea601006887e03b2ea601006807d832ea5a01007d032ea1a01007c832e9da010079c3fa5da01007943f65da010078c3b65da01007843f25da01006fc3b25da01006f43725da01006ec5ac32e5da01008c43b61da01008bc3f21da01008b43b21da01008ac3721da01008a432e1da010089c9943e61da010089498c3a61da010088c9843661da01008848fc3261da01007fc8f42e61da01004e06b832ea5201006b032ea1201006a832e9d201007dc8d4261d92010069832e952010088c36595201004b068832ea4e010068032ea0e01005f832e9ce01005f032e98e01007a489c261d8e01005e032e94e01005d832e90e0100884261d0e010059c26190e01007bc25950e01005b832ea0a01005b032e9ca01006e47dc261d8a01 (cond (Nat.blt j 4) 0x403ff437dba87590403edfeca6590403ebedca6590401b0fecb5490404b7edcb5490403e6eca75490403e4fba75490403e2eba75490403e0dba75490403edec875490403ebdc875490403e9eb875490403e7db875490403e53fdba875490401e0edc98390401e8da764390401e6ba764390403f5da874290403f3ba874290403f1ba873290401ecfa763290401eaea763290401e8da763290401e6ba76329040462dca532904046dedcb51904037cdba75190403a93e1ba8751904013efecb419040465fdcb4190403a33bba875419040436edc5319040434feb531904043243ddcb5319040430eda531904042eeba531904042cdb853190403ada87431904012afecb219040431fdcb21904042fedcb2190403a5ba87219040427fed5219040425edc5219040423feb5219040421edb52190403ff423dcb52190403fdfea52190403fbeda52190403f9eca52190403f7dca52190403f5fba52190403f3eba52190403f1dba52190403efed852190403eddb852190403eb2fdba852190401458801d94c41004170007652104008de003e4328360a8752190400bdfecb5090403e4edcb5090402f3fea75090402f1dca75090402effba75090402edeba75090402ebdba75090402f8ec875090402f6eb875090402f4db875090402f232aea875090402f0328ba875090400a5fecb4090403ac 0x100ce9d9294ac1013fe15294ac10159e1ce94ac100b9a58e94ac100d81d8e94ac100caa50e94ac100cf1d8e90ac100cca4e9d0a8100da1da950a8100cba4e950a81014e99261ca81014e18e61ca81014d90e61ca81007c98e5d4a81007c10e5d4a81007b8bf190dd4ac100ca18dd50a81016b694b6c6c1016c3274c8681016a694b2c6c10169e14ae86c10169694ad06c100bb9d92946c1013f61ca946c100ca1d8a946c1013e61ca906c1009e25a90868100cc1da908681015f0cb9da8c868100b8190dd46c100bb18dd5068100ba98dd08681015d0ae991cc8681012c61d6e82c1015ad486e82c1012b61d6d42c1012ae1d6d02c101595486d02c10129e1d6c42c101585486902c100ae1d8e842c100db1da88428100a99905d42c100ac98c5d42c100b81885d42c1005c8ab98dd48281005c10dd4828100aa98dd08281009e991cc828100b9185cc828100a918dd4428100a898dc84281011e08595028100883fb2dd6410149fb72dd641010dbfb69d641010d3fb29d641010cbb729d641010c3fae9d641010bbf6e9d641010b3b6e9d641010e7fb61d641010dffb21d641010d7f721d641010cfb721d641010c7fae1d641010bfb6e1d641010b5197faa1d641010ad18ff6a1d641010a5187b6a1d6410109d0ffb2a1d641010950f772a1d6410108d0efeea1d641010850e7aea1d641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1017dd19a632e9681017d65f2e9681017cd9961f2e9681017c65b2e9681017bd8f5db2e9681018fd9dea1edd6c101bf772f952c1010db663952c1010db2636d2c1018de1d76d2c1010cb263552c1010cae63552c1010e29db552c10199ea1f2d2c1017fa9d72d2c1018ae1d72d2c1016dd09a632e9281016d65f2e9281016ce1f2e9281016c65b2e928100ffa632d5281017fe1d6e92c1018d6a1ed52c10108a9dad52c100fdb263b4ec101adf72f94ec100fc366394ec100fc326354ec100fc2e6354ec101091db724e8100fa263690e8100fc9d932cec1015dcf9a632e8e81015d65f2e8e81015ce5b2e8e81015c6532e8e81015bd932e8e8100ef2632d4e8100ad6531d4e8100ee2632d0e8100f81d92e8ec1017bea1ed4ec100ed2612d4ec100ee9d92d4ec100ec262d50e810149661294ec1017961d294ec100d9259294ec100ec1d9294ec100d825a950e8100ee9da950e81016f99261ce810198772f94ac100ed1d8f6cac1018f72f6a0a81018b94f6d4a81009ca4f5d4a8100eb1d8f2cac100ea9d8f28ac101486532e8a81013fd932e8a81013f64f2e8a810099a4f1d4a81009920f1d4a81009898f1d4a8100db9d92e8ac100de9d8ee8ac1015eea1ed4ac100cb25d2d4ac100d99d92d4ac100dc9d8ed4ac1017ba94ed4ac1012be61294ac1015be1d294ac100bba59294ac1 (cond (Nat.blt j 7) 0x197c852a056c43e5c86013b997fed5a04025d510109754280425d08601d5421090400cbd52f17caa1b54ac1019d19c89e49ed6ab6a190a41a86d54b0419084201ed542190400b20ac0aa525009853404ed57d99b20f2d4a814bd013f3b3fb6e81019efb7eea681019e7b3eea681019df73aea681014e3b67ea2c1014e327fb6281014d367fb2281014c3a7f72281014cb27fae281014c327f6e281014bb27faa281014a3a7eea281014ab27eea281014ab6e7ae2c10149b727aa2c10148b67b6e2810148b27b6e2810148327b6a281013f367b2a281013eb67aea281013eb27aea281013e3276ea28101bdb73a1da8101bd367a1da8101ed772ff96c101b92e9ff96c1012a3b2ff56c1012932dff56c101afae9ff56c101af3a9fed6c101aeb69fed6c101b9fa1fed6c101b95bf6a1fed6c101b8fa1fe96c101b86e1fe96c1011d32ffb5681012d263fb5681011cb2dfb56c101aab29fb56c101aa2e9fb56c101ad721fb56c101acee1fb56c101ab2a1bb56c1012ab663ad6c1012ab263ad6c1019f369fad6c1019eb29fad6c101a9f61fad6c101a9721fad6c101a8daeea1fad6c101a8761fa96c1019fee1fa96c1011eb2636d6c1019b329f6d6c1019aae9f6d6c1019df21f6d6c1019d5ab6a1f6d6c1011c3263696c1019c721f696c1019bee1f696c1019b61f6e9681019ada8ea1f2d6c1 0x4d94f2376ae6243f162e06199998bd49dc7dbafe5b05addb9d5ad59f1b6e0e814ae0f94ac1dbae52b058d839c55e02803fa1203e05b736028fb18a5f983a16fd921b8ce6351436612e4dbaed5b048566003061f55e4e1b2874ba2b04a00ef17ec029d50411f71bb6e9024163b370009ac8ec183a655c1a00ee16bcce3b6e8ca412296a0106afb6e9524106906b2725f552c107f001f01f41f8700ecd7c9d0e94ac1061c55a76e88424149d0ee8ac10fdb748040a54210907950842415efdbae54b07b6e9424162d421a50b0403b40b05a70fdb86804f8439ce9d5f803b6e9c17ac6e76e53602ec2b62baedba219057f12852a7b6e90a4127a864ba2b0725f696c15e51be0fdb768041c81ab6dfa96c1ea542190403b85613b26f4683fb6e6010c03fb69015c05aa3ef1675704771c66bc6ba2e12e3863a52b057c432e18e01864a52b06e1b552c10680690169458803b695414354713e94bc56a5b25be3354fc6327eeb87d52b06e1b54ac11bd62e0cb8648058ec85d50281864a53b07b695024167283a542a0610e94ac100d54250432e10e01b87d54b045cae1354ac15ee098421805085d42c1014a4de9af15d5da83fb6e20142946f3b94ac0fedb5804df94e43fb69e010feda8804e0fed548043ac39540fec838041a96f55fd4dc3994fcfa0ee95a59fd98f23fb5681da721090769d0ca41)) (cond (Nat.blt j 9) 0x17673b224dc84b54210904fc4b36fc6d874a0405b42a7c6eb54a05bb48122016c94effad5064134cf8a93136a0e8106295ba9d803fceac3f832590e01a84b52b04dff1b6a12810c642180404722101f0a86b52b054cc0491a05b9ead347077d779775c3da82a05017d7e75694e7206243fb60e0113c00da832041aaa0ed4ac1c9da76a054b47a407654eea18ca411c0364414c87f804231948ea0ad46c1062a02608420101cfcd0b9c9da86a0404e27673fe3fc4fefeb51090481e301dbcdd1d95db403fb6d0143713d77a0feda98041830060c803b6e84142b00feba505884f90ce8cfbfae8864152552d5230a62ff1f166c0aa265060371493304a478f0f61ca81198e614a810c9630804ef8fd3fae84241872ba1b04052b373c6d854a07b6e842410c643080550e842c1017f4d1f2360003fb726010fedc68056f90bddc58a9ffc18215e443513b07e0763fb5f237b06526d70d063cdcf1ce8ed4d84caccbff6e886410643108053d53f41d8bbc7858f08d4d86152e8ac1098543807e950ca41ea54319076dfe96c11b02c3e83fae1a010fc96380618ee8ac100986300405b842912f3ef5e636f65fd4b062b8e95699f586ac1c08843d43fae120100b9840057b098506bc662873ba2b0446ef2a426e0fc964807276dda810250ee8ac1643f250e01c9db74a0405ae3ff1252863e55bc (cond (Nat.blt j 10) 0x44942ac4901c90d07b91d9fa4aa048c28c01a66ac065d13e5e0ad7f1b6e1281c6db74a05fba10ee8ac1743b52b042610c60173da543109044aa1d2d4ac16e546c1e60c6310807613a8ac106f0019a80cb542807e9084241eb5fa4b0400b34bf6b643f4e91ef060b02d02d42d84919f81966066c818e500eba550403b6d4c1db7eb5b05f8ddadcf4ab802948041065f11c7fae88241fea210907fae9024100ea32505ca803a90d4128517f098542804ff4aa5ea1ad31b614e811b4d85ea4b040671064e4494021509410bb0964218041c192614e8155ec950ee8ac10192614a813a00e30690e240fc86b10d1e9c980384184066e4bf06085ae990b10b00af06e07f4b51bb7f80a04bd68187b666064b183b977ec6da53a071b6a0e8113563006488bc725b54ec1771a83b42b041b802a0c8c1065858dd8d4036d4841feb2109048d0036d0941da3eb2b0403ad09412a3da5eb4b044cc4d4500c64340403190d8132e0b40c96418045f50948c53fd2001826c6db54a05ac64da3b071b69d2813ddf2e9d0ca41131ba8432905bb31b610e814f6d84eb2b044fc5d43859d006e3060c58dd2a1fa9a8c3fb70e01079078077596f90cdcc0186362e4e97fd06747d1a37e00684a50fedc4804025d8c41009863605d95cfdce53e8ee13c81933441fc03258c810c96318045b83fb18e011c8871361ce81 0x16b16a540601ca94fdfa8329d0a0183c742a04e841843f720e01dceba8a04053a94ca73a0653294e8160189bb407ac66f72257d066f94060c91b56603b4182c469061a3b71cc24100c7530043f714e0162c060f5ec432990e012c2aa19314ac11e10fdc86805cb14fc46e62ef6f73aa1a8163ca52a046015ba992d4ac142bdceba6a058f21ca810fdc63804000a5425050f9c954a25b2952812910b66bc7a200b5425069d2d4ac13694b17207e21b201bbd4915a8c96ca73a04c34ef5ae019b4066a0a72000ca760069ced4ac10fdc76805fddfc52b8eab71f94ec17b86fa065f06d9aa0182829733d96ca74a05bb4aba7e54b04ae543209045dca4ec86a421a041834025b294e81edca54904ec819a9dcaeb5b05ab0ebc1820009643404cd290ed4ac196ca43a07b7290a41dcae54b051d85b40060e95bc8a47cdf8018e3061dd4c44e1d808dea0f94ac14f66ed57c060d5ab59e5ddc4cc06b8529061adc9028c2903ec3e83e43a403fb6d814fe224061843a42dc1a9cf5cc48d03a93d04e43adccdbad1d3f6e8ca413657bc5403b6d5c1119e59d44c9eada0d7d96d04f5088e90695f95fd4597553a8ac11a51602f707c7661aa38fd47c44e9bc000e44fa220060f439439839d200feb55059c84bdea175e36ae0679018f5062d9df9dc1cc8b87fa9442414a416f5ddc4c80c161783e020633e2)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x16d29418f877c5ed064bdfa1925a8c87b00dca7680419b40627a10e4f294a810bb6ab79bb9995f060063a16952bc18e47ac23e01dfc18ef4a27795ea064b1f9566b4714a1aa99b047e3076dc8eb5b05b864f214a810018f44f9060a818f23e33694fb24a2ca90c0018f17755e6064a1f852063ad1f802e884c167b4750fec7680418f14f60609c2e9ecd8e9381390193a6ae5802e9084100cb4250480feba78071fae968106c6a07b93623bc0fec868053ce1932cac186ca54a06e950864127901ae818e04736ab17f37d37b7b493c872a04025d4901dcfeb8a07ae1c864109721080400ab7665e157b0fdc93804e062fc18b993ca72a04307a078465539edca219040062d91ad1a418bcdc7eb5b04819d959c002e9484193cb52a05ac58a29cad42c1a72b51b0418a956647006295db47fc0065cc18b65b1eba7219059e9dad5907f418a30018b4062e1db074a552f6791f1c7dba5a0406a107d0fdc968043f7252011c1a3072c728065b5ed0dacda4cb41b019b57fa00965340773ae9e81dc7ea5b047881863eba2109050fcfac2f9e061ab73ae1a814b21ea7e301ee819287305ab067b01883ec3f01860060e8183447b7620640663018684b10d2cd7856d7b71d5241290e890019267e072e5a9067a8180183e4790620647600fa060c958cd0ff1bedc7e54b044ba74219048861b29d281 0x14a10fec73804bd40371d9810dc6438053243426095d018400909c183e065c019a706181e429062a8401cd002e948c17f872300196f57406294196d068d3ad50ca4106236b731061c3a950ca412373e80a9720eb7fa5b054a4901cf41969065ac182d00eb7550403ae15413e0c97eb5b04ef425d48201568060cc029480c150e0a200ec96504ac9eb76a05bf4187c4f9c6ea54a045a6e950ca4107600193f065841976060bc2804a94c94c14b837250e010683b27a9da813253294a8109421080463b4c96eb5b0727ad52813b00628c1827fb542190773faa2813680019365277ee064e14f4186e065b4427e0df818c59854fc3a8b06f33f5373eea2810019345257ec5f1127333259ad4f40065a8182315fa58b9ef57f9ba061c0065a418220fd064c948437258e01064ac1c83d43db72bf96c152b1432a18e017e562a7b95fa6e4c9eb86a0618ed4ac100192c4fd7e4064b94cc18642742762752be30fa86b54b0721b952c1b86e54b04ca075e606700192a52f061801924064a17f4193f7f8069067bd6f419bf065c403729d4162e37a6e600dc87504372a0e010dca868054b49b09b837218e012b586cb74a07ad50864186cb54a059bcc9dd0ad46c1fe54219060e9d0a81ca7e54b040063d418fb784069ec029c84c15751421c842015a87b10c2f818e70642617a37af6ae4b20018f2) (cond (Nat.blt j 14) 0x418b90648c7950e8186106ca418a506743007c3e00a84387ed6f82418af219750a04da8da47cc2a8372486010668f27ad4a8120182c0a13ef0a6c9ea74a048d0bb4da018f35a20018606b1067cc18ac06a841d81aa307530183c06c903f469c18a006cf01b20060e18cc1a6d063811cd1bd1c418aa0e90fa13d1311e6feba329052e0d9425d50e012ef1419704f10dc9648043fb25a011eb065f10e614a811eb07a07f006060d81afe060e9aac19ed062986849c55b429b73adda810744ae0fec9480479a53214e8164c852a0419700625b901e91e9418356a6067a018a10f217c061d41a78066c419af066adaedc7329040325ccc11360097530043fb14e010dc953804d0654253ff0f2dcfeb7a041a6e069b00325d44106994031d488100c7524054dc03b2150100dc874056a4032949810c7210805106606e0740ca210804029d4801fea7219041801954e1bb08e83d00069b090668969c18b8065e819a0060919d419b7061c03841a6763514d52f0a60e5fdc7549046067a18e8029d49c15a766707b2e62e807c33007d0a107e0f807f93c742a05bb01fc0061d19c419b3061b059c1860065f0406c0bd00ec985041a4c741a346a2dc7fe5b0568c1bc056857c2d0b8076c061c0197a57f065e1ff19b419af061a02e458c183c068f41a3f0dc7528041c01f40325cdc100c9837043fb24e01 (cond (Nat.blt j 15) 0x6532dce81060a10dc187406da14d419b000b732705c86d42c1066a81b60c87e52b0729f94ac11631361a81ae066819d4007b061ec1b6b062bdc801a62063ec5b00372a1016f1dc8fe5b04186d06d8772b94ec1066a8407594c873a055815b2e8f94ac11a70018bd0659c4061d41a3cc96e53b043a019ba0f236c20db40062ec196500eba51041b6462906780187206299bdc1a3997ca53a0479213294a811a4066c019b60fec848041b06e838c3b61929cec136636e1020050609d9f8197b2a0a86e52b043a018604250018e90f97ff86ca52a059ec19780038c03fa95417f2060f19e4197627bb86e52b04fd84d5ad00069d078c198187606cf8187a6eb068b418e61371e146f4696c19381fa2579d7944809a03986ec19a083ca52a0468a5b294a8137626946b063884842f85d4182072b6755fd0096212056f9596c854a04422464ca52a0425f8066bdf782d54422060fc0064a0ce85f02800061c49989a0006281ef46ed3064c07c8187806cc0187246100ecb5305d061b41b3506e8db881a24062f44b86e01b790668c196b13f35696c853a046be5b2d4e810f81b0eca5109041b3c06ca818b80f40dca748043997f81b6763c46062a53c064f489dfe4480eb019adca3eb2b061b2d0a810e80628cbde5b728e81227063f03fb65a01d97eb4b07297ad2c15a886a542a04db48e40 0x429192ab06eed7a81a3d66c13c06ffc8b419bb0e9063a48bc6e8193d63c5019b5065dd13ee3f0098430804f301af01680e11af5ed2018bcfe543290721394ac1b84e52b0725f952c11cffc6c89c3fae94241730066a5d0e942c1065c80065bcf981bf722747897cb54a06132d4a813fa0dc8438049a84e819a447737e065b8096cb54a055951cee9394ac1062bc02370ba075062e8a27c06eb16ec1a2e063b9cfc1aa1064e88d58f44b450669802a1084106fbc18f346846623c0b20a5062b558b29394ac122f96dca4a048bc7e819fd0018ea73b069f419367612e5063c032a10e0196ca84a05cbe10ed4ac10acc9eb84a040063cc19a10b100ecb570418aa062c018e4735069dc1930257ec1b3f3ba1c19781ea00ca866047a07b846283a9063dc18f573a5f81ef066ec3bc4f2e9c842416f964ca72a040065d2192d4ac1062cc6892e17986c43ac00aa062a97dc1b7a062e818be72f069c4192a17b22506c8598419f80818b6062c818b006b893c53b52dca064a09c05e029c2883c43e40065e41931660067dc01d908410a8062a01b78062f1cb41a6f064a05e488c18fc06de98857fc18f00a01ef581ae73819261c032611c10a464183b6b8066d43061ec4a10f84d21b2d4a813a010006db721b94ac14437219201067a4e944840063a828818b6727069a4192217306be5b9e532d4e81))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x122106e9c1b66062e3b729424114fe10e81a23068956fae1f952c123f1fcebaf54b04057b12c06581ec41af3066b01ba31418b400b750305086d42c173b435068e01a200f4c87e54b047c00064e81a201b987cb54a047b819fd062ed0c80062a8193a7ab06bb419a62a1065e87dc4995067e01c68064981b7d76b005432504f0cb74280480668826bd101a6a064f98a467b9407425068c0012300b75410418e87e17b77631e9068c01f407ac0659dae81a6986a543a0402e950c111ed10821f2d4a81068a80278065c47b8c067bc6064dc7adea018b37e00658c5e5cb81a2b0eceba540906e97f92c13fcfe42109041a26b87e42b040061f001d50801067b418f727a063ac1bbfdc8e53b041a2e0c89def58fd6941a22feb540904fd8077ffeba5490419ad3f70018fe6f9063e819a653953700eba54053f8ed8196f42b1bf57e2ab009b43c02ac18f006f80192006491dd41ab7065c07849ac196406d9c1c262360603212b206e944063f018f8063d81b285375335394fd45932d4e81065b43a10a81a631bd27b0e9136066d458b27add281277009a82a1d2af0ed063b41c2323306485dc81ab4065b46f89a0196106efd7b81a6114fdc2a10860106df41b7b56f57700a8741055e998098928819316e2062fc19f300e542504f88717f068c038c98899131a46b90018fd76e06ac01969266264 (cond (Nat.blt j 18) 0x10c8421804032610c12f9067c81b7706dac3066a9bbcd3019260747af2c1af27211f1081a2c2af4a37eb072328068b988c1952e41a6432a0019bf064841af106965fd01b7606da832dd4a010727ad06aa9b06dccc35fed38c1b63067f1fe5a7f76e53ab3af06aa10f21ca8194c872a0439b73aa12812b50fc0dc430805b843b50b046ddb64cb72a04588ce25b6e12810019b606a8818107eb06dac3ed17f5481b3b067d1fbd32ef72b67567706b885b019bc7e12a56bd3ac3a72ca20d309380066d5f441cb93b600ba5130419726e3065f912f5065981c3a07d06aa8187f39fa41b690f906ce419f268bb419e6dceca8a0403fb29417ef35fc5fac2c65f2d4e814aa06abcbee1ced4ac1068d01a744c9fc192a6b73a637d77f069f0e8432a192012a921c92192d4ec166d06ae8592536a0e8196c872a043fb652010d962180767ae1a810019a84803fb71817bc06cf02c43b003f729417e500fecb5041b2a0678def803fb71012bd06ad8689b942c1932d4a811b432394cb52a065b6a12810d94218044ab67ae1281001e9ea419f8067b019a4731a50b05d0e946c163d3b30023ff184003ad50a016c0107067a8b98fec0065a5ee81afc066d4ac8ac019a92261350f00660640689d01e53fbf542109049066c82003068a69d08424143d0678818ee0638898c02225e0109887fc1bc53fa068940 0x403ed5081066e81a3c0a4337068c01b01b4183b07a77306c9b53aa0e813f32ec1b1060a1a81a981a2306becfb1cd01b819e1d4e873a0568c0067ec2941e01d4183006ec05801ba0068e428419e7334281a2d6403fb2141067a01cb065a3c5f09d43e4a4f32019b657d56b11dbcdec1b261b01b696c852a040372508106e56b069b01bd7fdf9cda819722e7002853f0da81b291f51af1b422837794c852a065b6d528107617fd9eb54a040067cc19350698c19bf07d07006d060a01ba806de01a3132c0dc9528049b4032614414f606ea01b7c50d945cc7e0cec1a750c1b232cce01aa100b764504d886a8afc1a4ef40064c419ef079069060901ba406dd01a2d06c3280688419bd072949aa5f214e8106bb1f071f045b117006e941b79447d5d8da95ad41afa1a4165b2d4a81063181a610645f47bc33f0659caf00067b0192e064ac1d81a4198182106e844c41b71068a81c8c9419fe69b06e8c1b773c03b72141073bd3c019c19a9062d8806f841aa9069ed7b03a9b32d066bd3901ae947b5b41f0335701a6f15d81a89ac81af71a194d873a057c418036594a01d9eb76a040071064320066d41af90fa17f32e3671f896db74a041945c019f67add281001926068a819e406e061060325065d81c6a0ad06ae81ce83e5062bc19a279fe41b7912906da41a2206a00edc8307b23d52c1)) (cond (Nat.blt j 20) 0x106606ac82d5994182d3b0066e0cb40068f510e70ba0b7061c81bf206f881a7b376069bc6881a2b073cc2e41b6f290883dc3fcae0dc14c41c0d0ca5438041b3a73c852a043533118f8365c86014f9066f0498ca40068e438c2cc186e06fb81bbe069dc2d42d818be6a43283ab3b106ba5ff800e20b57af5300c75428041b3bd97eb5b04baa5b71ce811bf001a3406d988068802f82c42b8186906fa41bb9069c8db418c1a660726c1a81a220b0074a81d283fe00b541504ec8cdcab97d81cff067bc18e5f2152810c8543804ef56d07a54a8ecd68898803ae894122e6cbfc7b42c418bf3b0d9e874a065b61d2811b8001a2d065bc2dc2a829c186206f881bb2069acd981a3f06f901bb80701725320a90b34d0067a470819f7067cc19f10708d8b92f48c84b019d4981ab1377002d82a4298186106f845c41bb1069a82c81d2006a4c19fa1c84892819be121141b0606ac8021909c106cf4e0679c1e41e8186836476c23c08fe0ff01b4c94196f0a4001a2a069c01aba0b40a70a4060fc1bbf16f073f83fcd8832908601dc8e54b041a41bad06998d841a3a0a4069d0bdd3ac183312c1240ff069d99ac4954841aac372001a270b10a40a1060f01bbc16c0653819f506eb032e14a0100b854304b00f85420403fa15c1066d41ca916a06bcc3b01af900fdc850403e1500100fd8470403fb5081 (cond (Nat.blt j 21) 0x1073f9bddcc5ef48b002d0c9c1060e1413606d8d5841bb33b5432b50b05b9c18793b506f89bf4ebf69394ac1001af67c1aba6a31280fb074e84e02063c44f9cdd5801b76001a7d1270f90c1968068ec1aa1781ab96a20fa728201b7506e856845a25b720e815e7226001ae1069ec1a7f701ab76a0069941d2b3c1bf547f069a4c072e44956803dc3e07f4fb8fb4d5e606a9c3c4894e1cb074dc4d4606e841b7f13a96da53a065b6d4e814290749ffad0ca41060e65b2d0e81067cc006ac99ec1a607ed52c067e9ad4b881875067d81b62060dc6bc0069d41abb58907e06fbd1e58d03fd5e8fa07dc1ab167a068fc1d25062a03c8036d50810a0563068a8036d4981073c5106be4e9cb881b770ec8638054a00069c41ab7481aad676068ecdcc3ec3b81a3f0dc8528041caedc6eb5b040372580100dc985041d81be747162c073f43a4dc50c81d37067ecfe4b06dfc1af35253ed37096da74a04dfd3a85d01af0a43cb2b05df8182056406cc44a948550f2cac1b543209041b6d97dc54a065b69ce8196da43a041967da4eb2b05fc8dd0af41ba7a73c52b04183d01ee1c9148c1b6f06c94cd65369ce817f9375a73cb2b04ae4006980197d068b81cf6068b03a82f02e82f41f8187506706fd41be5069f8de41bd41001950c017b4073e7fad50e4106da8d88ae47e819fa06e0675e13bf0b41f45b1 0x52f84a819a8069ec1ae106a9c1d6d071801afb073c818be063c01c4398306885da21f2d4e811fa17406ed01ba006fa01b605e013f060c508d89c1b6232926606b06157206f80006c841abb1651370613fc069b419a6069e41abf06c9c1b3307c06bddb801aa5075ac1c3e06be41cf0062f01bc1c354bf16f55420706fb41be906f9ddf15eddc253720e8106b801bf206df20f2dca81062c018a41fa3e20984108041de129c8681da7e52b04006bec1ab506cb41d81af16ba3ce832a50b044f84c44c1a3f5069981c3706bc81ce91680628c1ba006cf8f4114971a96e1074e9c9c1ba2069c81ab806c8018b5069f81a01c2e4b8060a55dc656a06ee0fa03097fc8f819c90018be1651b706ae44f81860001af806ac81cc1aee6b713c12e076d984b30ff069f01d620666f36f76f93fa06dc81b3600dc9620401d0c44123a1335fb001b35070c81aed0739058c187e06dec1aeb6b4069e41beb06dd4bec0190c0812362fb743b50b045881b3106189f800060841bb206ec163e031bce5b2dd2811603e03f206686a743a04cda7e54b0418363b806306abc1beb3b206288006bb81aa813212512438fa41a3a069070ac1ae6072f44f0187706dd01b3206b91ab402e940c1821a50b043720860100c86210771b94ac1185e1ac01d296f606dc41a6106a9c1a6d074cd706ff529c0218c84106de81ba6))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x57840077b1984032a108116626e06aa47b1c996fd3909981ab35c006cf02dc1b326fb06b80a077a8fe0186b606801c7906cd01d2b063dc2a81c704fa064dc5cca80198900da86204037219812f209bcc32723f7474001a39067e819667fa76006ef41b7723443a13c069473001af206ce050b30a627c062077d86077a0015041c1061993072a85ec1b2d064905b45b803b2a0013ea33b2ee063e508c1aae4f11ba7f773d06ee81bb0221a74b51b04884fed1bc006bb89e01afa081de2077902bc1b2a6f306ae0182f1c186306dd1017816a3324b807e001b333c1a67062f01bb9065c82b81b296f206adc1d7d0a10719d3c45dc5a96d81ba173a065812c9bb069c186406fc5ec05277741d0ff91f49eb42109043b2a1a01a86b42b04006ba4196e6ee06acc5958c85181bb35a8069ac6cd191a90006ba01b2e0a907c2f928196d069881b246ed06ac81c3c17216400db946044f403650d01074c41bb81059d6bc1b7a72173362f4ab060bffb29524187ca52a041bae5a3069986b90fd9fc0145b42901c6606c841cf8063901aff6e806ab4582532dca812f50c1aa4069f9b87b2bed6c162a01f9c4fc1baa06898884006afc2801afb6e406aa41d6f16913b065420069c4188213562a063a8d06cb41ae57247a006d8c1bf153d001b2406af85a04e8190187fad50a4107e06be5b881de1 0x146a071ccec8ebc19340aa3a3a72b41b069cb2c6c13a43a2067e01abd772743b10b0418ab06ee150ac42c1061981928001b32201c7a1bc1af46b00dc93204182c072ad4d4197293da82a041ca400db932041d64064c01c7f062901bb5071e41c7d1ab1a93e53e4067b019a26a4061ba4ed50a8106cd019390c1ba606cc8ff57997918b81c6a37a37f064acdecf98dfa4f69ca8137f0a5001833528076bd4a4006dc46d46a03b02fc1b6707295cc14bc1af5065b01dbb06d3c1c3d070dc90c6844d05fcff42076e5485ef81c230769c0077d01ae806ae1ba50f43a0dd4006dbc6cc3a81b65064f07682f5cb81af3076e4d070edfa0afdfa81ac1aa3063e01d381a6672065d819304313a1101ae706b950f3b1fed6c12a3d9ec76a045f8006a8018f506fc81cbf060b53dc1bf0d9ea86a048d85f25b29ca81001b690e40b706cfdca01aed076cc7070d5f88ae41c2f065069f418f206fbc6b41ca606d841d38064901c7d52706590193617d1a0722073cc1a69068a819f0678067b0182a4f47b606ad41bed0da8648041d7e7eb263864c53b041bf9a83cb2b065b2dca81173176175d9ec86a04006bf41b637c2f82c41c77521064f81b3972206b9c69c5e41ca006cec1936064c05e8183e591077c4ffc817fd9ec84a0767a9528111be81ceb06888196e067f089dda036a10e01075a6a1314ac1) (cond (Nat.blt j 25) 0x106ae000720739018e51c1cec063c460d9643804267b062c0dec1aae7366e64ff06ad80148907dc1cff06ee12cc1c01ce80c8c89f41c3a3b800742110418b6063981aac069d9b90006de01b81ce0063841e6a0db848887d41cfd06ed92c41ce61f45623af7334ea0b86e347b06acced96840221066a81da606d07394186a0739c18ec06ff41e81c4ff4f981c19dceb8006dd88807cc1cfb06ed12bc1cf057a076ac197706c072f87c86320066065079801a7d069e41a6d73506a141d75074bc1ab1067ecfc8fc41bb24c206a84fbdf4a93e1001ac1ce5063a81bfb072f64f694a8186da54a04b209736001b7206acc1a01ce01fc0fed938041801e3b069a018641ee072e52a8184186e1ed069d10940371d8810fed768041ce957372e063069d8186a06180be41da4065c01cbf06dcd8078f41a7a576d7eba5a050f418ef06ea81a317ad06395400dc862043fb61a0172f93d872a04337a3f3007543004906fb8a01f072e418be1f32cd141aef872cb1b0418e5437210a061f29528106fa80346001cb2062ec1cb400a754004fad3ec1d08420106f9a1d32cac1025b6952810da5438042590c201543b10b04192f1f406f800441cab062c01be1072a4794f8618f2cac163a071d8f88192b3e1a52b10b0418b606afc0075bce072a018ad06ef81ca0072987886d402a148c1061d8ec17b4ecc1b3d (cond (Nat.blt j 26) 0x100d0709893c03b7250100ed98505b9c19f10689c036e1cc172e722fedba590400c1dfd003077bc0081df000206fe00081d3e002067f40081bad00307afc00000fc1008f82001bb32300a90748c1d21064a01c390c1d68074e819f87b2075c019e6075b9ef81d2b074a4cd41aba069c01a26066d16dcea42882a0fdc1820067d0fc418c18a00da8638041c360794f90b512860006ec429c1d21064981c37073fc8ec8b48b81d3606fbc1de64ea066c81be371be888019ee08f101da5333069b81a2406af8e9c18f03ef06edc19bc6fc3f57fe0ad071957421127001bb006bbdb23a22d074d41bee4e906f881de50a6073f81d2022c076bc1c6e07089ecdbec1ea00648c19215b73e13ee062d418a77b73e4071a07a3e95086411e83b4008e08ac264c14400032d490106a9c1e76001bab0a1073e48d489d0cc9dc19226f6068c00215234227074bc1be84e306ef02801cfa063fc1cf2073e018f33c1be41b11104caa4ab4fa018e7063dd8e5d0a8106af001d084c16f306a94006e9c523149bc07d819e4223074b01be5067808913801f41cf7063f01c2d0f76fa1ff0a372ab86421904ef4aa4fa8025909016f009621080419af1c192b06ea8006e8c8b4e6ec1f2067801e41cf3063e01c291ff6a30042102046202590420107d864a51b06ea190a41feba51905ba40062c8df41ab07386e8521 0x41b38063c9bc41c37073cd4e819e8001e81e2406cfc1aeb06cdc18ed0658c1d60729d5432090418725645652019bc53e070d41d71538068a0007807b00dba80041e2377c070772070c41cb7078841b3c06ba01b34601f27075ec1d31073e4a071ec1c33063b81d3f5616ab072c4707bcc1be1fed210905e941bfe3e3c96d43b05b061cbfb50ca4153fca5ed4b054fcedb293b4ac1722066d40071b41c6f074071077ec1b36064e81dfd06a76c070dc5186ec1eaf5af3be0ec9628041b6a069dcb1a06ea6a139bfc1c606ad2b1501cb8dbaf54b04006e071a81c6c071077e819c036e61410edb968043b6e12017661b5077d41abc068b81b7177e00fba7505cdc1bb407aa2e9f54ac15a700a872104ed598c3f258a010739c1a6e2c18bc96b542a07edc84241070d41d2d6bf843b72b0721f552c1060b83b210e01072b321354ac16e06bf001bf6060070f018df077b1973b070986a81dea06c94de0fb019356ac5f40ec9638041bfb067981a22069c01b6506ad1dc8196c067c01b7f38c9469003218c81ecfdb8a056d8eb8fba53218e81073f81967071e13a5aa8606e99adb25b552c1ba6d54b06e9f552c156f071ad8e9d0a816b701a074d5bb724f54ac193c642a047fed5209071bb55281005074e019e5064f52801c6e864a72b0721b552c16e6fd5421904006de019b3c86d52b041caf))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x172e72f061f9cc01cfd731732002c81cae0b5072c02b81e3e7b70ab1fc072d01e3c06ddc1b230667ad0676de94d10ffdab41d01bac06ae460649c19a596b543a04bec1ca1075e41db572afd54329041bfa06f061ec1b81c01cfa72e72f002bc1cab078c42b82c8a619078eded02a1ea87e41c69072f41e3906dd05625075a598c1d3d06691bec1c6b074ac1ae006ed41b24067e019bc069801bef181f803b2a101ecfba8a04ff90f870727f4075bc1b62fed54190419b7077072074073a01daa4b46fa72b5e200197e5e9076bc1ee906fd40075903065fc1c66002a41e3306db8197c5e7076b41ee9300072907c81d6263c6f4066d47b41dc0070f429c2a81e337ac0a07a2071b51078c41b6c3bf070bcfe04438066e06076ac1da5433065f13b98ec1c63141a3a001c3c0a60a9078c9eac1fde841c6c401e3006dacef803fb54c17b4070b4fd8fc83fb246014357eb066d43076a01da2430065e53ad8e01c60dba7219041a36001c380a2073981e247a7070f01cb0078b01b6706cfcee81f3c06f9050076321050b419766ed5f7070f41cfd074bc1ab206e9d5801a24066b94a0250c42010679c1cbc6ee09bfdcc12a01a00067a96d54e9584007e0a1078a01b6307cb81d3a074e01d205bc294ec1ef200d4327041efb2003b5094128efcbc42075915994f8189ac01cb672c0c007b078941aec (cond (Nat.blt j 29) 0x41de07720a2065b41d74076b96e41a7d00b73250729f54ac11f93f11fa001e7b0f5078b43e43f01ea100edb55041fa406d00cb96207fb6d5241066fedb759041e34fedb50905b07a803a41bb1067fd6f818f12205bf5f15e0221ca4d52b0729f552c1068d56dc1a335af072b81dea0ed9618056c01aa0228f543209065b6d0e81edbf54b04007caee8f54ac100a8321041a30075e41ca707bf6e9f54ec107be800e90ec064901e7306eb819bc07de41d6b077b41ba6079c403f6d5410647f7071e01c70060bd6941b81db05b2063956cd6d07180108414177742a075074fed420906e9f50ec1ba3d42b041ca0068a400bf0e30e67f2071adf060a96801a41dab06e816b418e05ae5afcaed54a05fcc7b96fc1cfc079b01ba7066d41de607dbb7295064100d541504193907cf819c1ac00e2071e41e6938c6dfb81c67060982072950b17001e600bb0e10be071e01e6806e8c19b107db81d6000dca5304c2bb6bf56c17eb201efe077801f3806700ed325041c635c18280098632041ce807999ef5edc18e10608faebf56c107882a1b50ec1075981cbc071d1e8c1af700ed4350418a6071ec1d7f065c97ed4b05ba9cb81cf076606be5d94007bcdd9d7cdec908800b40b20b106bb41be006de419a707d901d36076e01c6e072d81b2506ff9c99c9c1d3472872972adca5409041d7b064b1cb04 0x10edc938055e96841a670edc7680403721c4112a06bfc19d756086db74a054f40075a84dc4e44c84d966ab077a81bf307b801bfb077c01a2b073c97d41cf07a2076c819f907af8e21a060ec189f063341e75cadb76a041bea37f06ae81db7141df70fa94ca63a056ee1b2dca81690a98e9c8681004c44b81bee073ac1ebb06fd91077addf41dad069f18c41d6b07af44983b658e01068ed8b41d6c32177e666004b04bc4ac1d6f07adcf077a41ce907ae41bf477b068901ceb1c1ead07ad41c7f076ac1a7a974c52b041f317ac3ea06fad8b81d680c1df0068e58ac1d6a77c664064ac8eae9354ac1061c81c79001d6012c07ad81bf1301de6068841ce8070c81ab1076b9a841de006fa57ac2071e01c76061d4183b060bc1cb447d061cd6cc012b12912c073941eb506fc0b07795dddde01d6b7ddf8196807a0edc9480400738c2072ec1b3a070bc1a3606ab9ea1ee41dab103c4012412b0738954cdc8dcc02dd50c106ab1e981a34076a61a9d0a8136766e9fd52c186db42a07b7eea2810ed8638040121122124072ec1d6107aac1be607aa41ead067d01fb1078941da3063073a44064f19071ad514e30ddc346424d88db1400b4325041f21260003ec4884803fc1843b725a01074f8193907aa01be3067c41e22072e01ce6581c68483b6ea201241e3c96cb73a041ea424d981cfe06db41de4)) (cond (Nat.blt j 31) 0x1181943b6592010699819e8079dc1e3b7f246a069a99c03b650e0177294db72a0432508601005ac5c81ef7181b70074841f01ec1c2c068b01def071fc4079d41af44660c96218065b6dca81005a05bc307bd01b6d073f81dc196f076981e01c29069dd9a5bb8cf4016e07bcc206db01cfd076071ec1c285656f20769c1ded069d81af0079c4016a16d07bd84fc1ef4070bc1d2406a07891b068fc1d260c9c04b0186f061b4036e9cc106de81c6f062c81b247fa06198007ba85a05985a41d2207bc81c2d06807889ed1ed41e3a068f41d24070941a2b6be077d81d7607bc13079b81e6606bec1a7307691ed9ff89073e81b790e6069d42062c47061ad6bcf4f90b7061ddedc4e8016507ba459c5a85a01db7481da707bc41c2c067078841a3c0748c1d217b3078e41afa07bbc1d756bd077d41c24068a81e65079b41a720768ded5ff48073e43944801fa06fa00a8211041bbb06bdc1b77069cdecffb550a41fed510905ecee8b546c10b2067d0a001ee416213e16107abc1cfc07bb01c27062077f1eb81e34068dc1cfe07ba81d706b8077c01bff06894d079801af5079a01a6d075f9ec1fe03073d01bb706bcc1ca206dcc1a6f0629c18a9062b43fb2a2012a6061c15904cd59c4a41a3c004e84f44f058458c583fb6d964106bfedb519041a7b6ff56c107addce61cad46c15aa58032dd801 (cond (Nat.blt j 32) 0x13aa06b99ad99cc1df3066f001b51bb07af01f7907db41de0065bc1d74062f5dddbc81ab10708457fa061b81efb066e4187b06b942a550ae86c11bf379edbfa5b0401b6072b46c86e02e1257506cf01eab775777071a01aa8062e81ca0fedba1904196d062bc1d7a0161b31b61c1fbc07ade5b2d42813419af065bc800b520704698e06ce03b65820107a981ea206bbc1c63a41b20b041d6907aa5fec1c2c071e81c7406af02cd9a0f5ed964db2b041864001db3072941eb306ae01eb107ee0025d904172e2261c02d4814156b14025d50c10974208041ab60054203040071f01b30077845065903071b81a700091a707a901eaa5f2069a41b5e880071e86a001d480010965208041b2c079e41960076f41c36069b02841c6e075bc29e1d36cac1fedb2190400c5f0032dd541005e86845fc5f41f26070ec1c21541b7f0679c1d3007ec02a81841e2c72a2c4078e01a6177a0650c1e7c22993ca82a04017d17b17817f4c1b7d074b82a01f28171070e41bff067941fae078a9ca0996ca83a041b01f230a6065f81db5078d41a3e77707294ca83a041e3c67736b40032a190106a918981de30a6068d81df906dd81ca97f84706af64db72a06992dcac10ed643807b7ee9a81005d05c05dc5d4b07bf01b75074981fc1977076b81dbe0a10a0070c41a31077d01ca407c805a41efe070e41be5077 0x122122307c901881db20a006a8419ab07df81f2606cac1e3c5b00e70edc8380725b6d6c11c19237b30669c1e3c071b57e01deefb5432905eabb5fed6c1064cf27b5da81ecfda8a056ac01fa076ac1f7707bf41fb00c381e9b276e9e810719c01f71fa1f813b07bed90770a0ac1aa00bf07bf41b22078cc1ef506aa98981b2e10506c903637066983b721a01633632634062b001f51f61f807be570750a0a41a7e0bd07bcc1aa813962406cb3fb6d0641c75db4b041b20072e81ef906bf81ca60f1076fe1cb6c6c1fedb109049bc36aa87da54a049a81e2a06de40441ef55b462d07b8c9901a401ef0a2ac1ef406be5eec1eec07e8c1e62077d819ad066a419ab0a1d02d81dbe07fdc1e2c268da5431905ed150e882c10c18f163e0b3069fc01ec07ba41eef06a981a7c7e70b2007b7fb6e8a41ba2da1b07f6e882410638bfb6842411aa5fc577c7eda5a041a780078479479c6fc907ba81aef07ba039dd98207de41e387ac063a4286a062c5ec01a7f2cd441af9007903981ee70c18e8072b8036e9d4106adc1d7e007906d81ee706bb1d8c1ee506ff01be2071d01aee075cc1ae406b883b868c2c81877065b018be3a35ff5ae239edafb5b0400620a0fc32c842011e9006e86f86e0780036e1d4107b801ee240a0bf2214ad42c1441a7e0edb7680431afa52b50b046c81aac062f82a81bf4)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x100286100a7543040079ec032a4c41001e695fd001e6800c983504007ab802dd8941001d605e5001d3f6a8001d3b340074f401d50941001fe5009861204007acc700283000a75030400a3c8014c41c1001eae074c48f48fc1bef07cb81f6007e0076211049b802594901067dc4077b02e8286e2b70650678c19e522f340258c0810ed9308041f3607ce81b2927b062901f28077c8e4c1c730792a806d941e72068ec1c7d6252ad001c38074881df10628c023307b07807ce81e81cc1b01a42074841d41b2b077c8023623523822a07707cec1b6007ccc1f390779c5882d4286906af880fd126741fee581ae80c1fa4077c41def06cb81b2a66c073e81cfc06d93fb6d0a411320640620788122b206d84ae0198d6ed2ae008cc8d88d02d819b807cc59e81ae607cdc1d42cc286706af03ec1f3906cf81e6f07288ad01801841b60a54db2b0440eda76807fb69464107106dad9c019b96d8d59b17f418e6008c08bc8c819b407cb59d88901f330710af0a18e58f2cac10ff06adc3d819b907cd01b3907cc01f7706fa69cf6cac1a72db1b041bf30eda86804329cc2016882ae0ca9066ec00a743504022400b754704aa8a881e6147c0a607be41bb20028e307cb01b317f32a00074302065b21d281072bc006507ca41b2e078fc1f2107c9cf971f6d528186db54a049ed6a44801ec186d27f001dfc 0x5ed25f29528100dc4197c00dc0197d00dd41a3500dd09bc03731fc00dcbb7ee1a8100dc3b7ea1a8100db8ac0036d1ab00da772bed6c100da86c80369ed8fa5b040360064d8036006a88033f06abc036106b98033d06bc4033fca5db4b04033a066e401bd468006f81b3a006f57bc01bc5a7006ed7c401ba73c00ccc1b37006e01b76006dd9b801b662700ccb2936cac100cb419a200cbc8f4032bb87d42b0401af5a3006b97e801ad53f006b16fc01ab53c006a9dcc01a963cb52a040321064b40320063f402ff0608802fc070d802fd071bc02fa854ba0b0402fa071c002f9071c402f8071d002fd2f300bd4bf089402fb072cc02fafedba490402f822000bdffb69524100bbbf6dd524100bb41d2900bcbfb6e8e4100bc3fb550e4100bb848c02ed0b700bb069402ebfedb3290402e913300ba03c802e723900b9bfb6cc64100b9058402e3feda2190402bbdb872190402bf075c402bb0768002b5076a402bcfedba090402ba1e400ae7fb69424100ad01db400ac01dbf00ad7fb6d024100acc38002b223a00abc6c402ae0b800aacde002ac17300aac68402a7063f402a916f00aa02a402a70edc6380402a2063c402a1063f801250cb54380401237a400a8803fb6cc1009f803b72481009e87b80079d8f9002760be009dc480027600ca8620402751b9009c0036dd541001e6e560) (cond (Nat.blt j 36) 0x106a941f6e06d845881caf7ec00c9634043a86e80182b81f380769c1f601330a2b01cb107f8828a40a2a81e71170071ec19f40a1e01f62068f01d39324076dc1cb3101c13ac4b030a07ed00db523041aec0ea0028a8102b01f3616e0a2a81caf07f801da507cf81e6f067c81a3a131071e41f60076d41cb1db54219041b53a01fff073b01d661200819f23750e006ad81aec2f706a99cd00069f4d99ccc00a2944a4616c0a51be1b71b4081f33079b07801c7607cf40128145ac2906f46d86cc3b42981eb01610a1f828a40a70f106a943e5f9c5d42071d5ebc5c04b03ac00c28a3105a82903b8287d07abc49c28c6f06d46c82981aa40f8070c87842fc29b3070a03d46b41cac0a50f00a2941caa07eec1e66072b8f27e3e3864db2b05ef01a3400216807ab44942846e86cc6c02901aa20f61bf0bd0a6c428c3b81f370a1ec28a1067a4fe81e64072b03c4d06cb01f697bd1ac0049028a07e06fd074bc4d84d4286e0c28fc0ef064f03c8206ccc1b357ee064ec1f6207c069dc2dc0071b8595cc41f2d06a8018a4079b01afe064e8013a3ad135074b4286c0a1f87d41b3716407cb02078d44fc00a1f46ec1d2c0a1ac4e4eb04d01b3616307cac2e429ad070883bc28f76fa1327bd0a1fc1ca4072c02fc1e600b51a70729833a8068be5932cac13f23e807ec81dbd1f7201f6400fb0025d0901 (cond (Nat.blt j 37) 0x41f3b17d163101b7207ee41b74201f690a8bc1ae677a0ec9438047bc1cbf06bfc28b01b8070fc0702160183b81aec07bdc1d6c078883bcef02a2b072901c300a19ce068f028af07bfc1cec109d8901b13f143b41aeb07bd81d6b0ee07d982a2c3bb07a843c84c01ca306fa428660a0c1af41a6500b7425045f019e5067849d89e09d49e49d09cc1cbc070e828ad01907bd01b67063d4187e06f9f276d52810a0b49d01a620155c4ec286c0a68c29770a0d8282806de41fe607df81ae70a9a01f6007cf01f28067dc28c297107107e90b06af43a84a81f01c01d3397db52a04025cc8010be1c28a872e26f94db52a0450bc06c0c9742804325c860197db54a041a31061d82f818ed0100a0941ff55fe067c49b019bb0029fe070dc1c27268066da5b6d4a8126c00d16a0a0f84c4296d06af4282c0a8f819ed00ba325041ffd07cd41e01b7207e9c1f31074c81fbf07df5da01b7037b074fdba409042841baf0699019ef069942cc1ff0103f81c02dc1d27c9db52a05be83b248601007e83b6dd20106fe419e80a1e800c29fb00417300407cc400c1f320020a99c00a2c828b01c1fb406d8c306d0bd0f3da54329041cb8065e818e0002141b6507de81fb2282c828b006a94907dc02e419c1b636f5065e800a2b440a5a81f65077d828f007ff42a2f06d9090b107cec28a7070e9fa4036e88c10e9 0x41b250e706ae4007c2c199107ee4f07df41e280a0d46f028b5204987181a7ffdba549076e950241069e828a50fa07fd42903e03dbf5084241169ba5fd4b0463777b4001dc184c07ed0a07de018bc243a400aaac1ab0062ec3a00075179dc9750904907ec41e200a085e07dfc1a7817d1c1f750a89028690a0e41a7e068cc1a7d0a08c3dc1de23be07e069f05901f69c97ed5b041b317af372001c8707ebc1dfe07ffdc07df41a7617b141f730a7bc1aab0097542041aa900985460420a1942835068bc1fff076f81f21069e81a790f33ba07a069e05801f6506d901b2e06bf8dbdeb0006f64407eb0036e954107dbc18b30f80e106aa01fe963a06aa42f41e3f6e942413aa068d42860001b1607ddc6ac5c45c028a10fe06bf01e32481ba206e801fe7441f69075b8598a1475440ae06bd01fbd7a82725f6d2c11fd06a901b2d065c43b69d20106a901a29072f8282f001a440a1f870094320045b0e06dd920fa06be01e2e3e807ed41f7313276952817b773d06784407ca960699c006610b07d8c5a8c06dd100f806bd81e2c07c84f981fb307dc4a889069c02a0283b97da52a041bf3065ac1a7e0648725f6d6c107c9d3069900063170202a6efdb2109041f3f166303d01af207bf41d7207db42a333e2c94db2b0440f50a394da52a049e81ce20a2cc1c60071889e4197896da52a049f40783))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x41b6507e9828e2146941af206cf4306cec4844c46ac28e0721a50b0400b33059469828a4076bc1fb80aa883e3276d4e8100a0b11e00a6ac1b610c2a7a07e9820f20fd06cdc690d941dad0738402470b0c9ed53a042aae0aae06b02a7807e903e41ff607e8028bc0a6a41b3d0a0f81a7a06cdf27b69681c9edb5a04297fa86d42b041fb507eb41e7607098ef0287d0a3fee97b52c137e069a81d3306c84287006b981ffa1355800c29403254d01002a01c81fb3741fe5078d1b07ea482461028fb074a81b01a3206cd8b063b46c820a0dc1a670a1b43dce9059cdec3c81afe0029dc07f901e331c807107ec830a3e81d2906b06cd451a01ba07fb0036e9c4106de84e81ae206cb800a508317e076d428b2681fe2078c41fea06f07ec02a760729c1aa607fb06a01aa317507de81b7906d8c1b333a47e1002901b9907f85707e94217d076d028b11251051be078c01fe90a0c41faf0a9d433ee06a941aa80a3dc00a30c1b5807f81607e901e2f07fa01fae0a9d01b2907fd080a3d81ca506a901fea077c41f340ad076cc3b2192010a2bc48c0581fbe06b1e01a61bc13d0798470ab07ff000a00a2d41a9507ef5307e844899078b0507fc41fef00c9744041b2d06c942a310ee081aa416207dd03a4dc81af501306c905dc1fbb078a81b2c07f8c283706800dba53046f428b606a81aa44d41af3 (cond (Nat.blt j 40) 0x41e210ab8828fe0688d5a6a1accac10abec1fed1b21b40af084c889da1f21ee0648c40a4f419330769819340a2dc1ae9061d419b1067d800ef07ea81dff0a3f01a2107fc04e82a2f07fe82ae007ad511f11ed0c4076941cf1ba8643904293b2690a3c4192026d07798007695eec293213a064fc00ec0a2cc18710a8b01ff706b94293f07e9c1dfc0a3e419fe07fb44dc1fe9064bc19f2066b41939064c01aab12f0a2c41ebc06c981de20a3cc1ae36ec0a4c550f6cac15e4064cc60a1981bff1ea06cfc283497eda4a065fb55281a43db2b046e21b290e81164076d419372620a5a89981e21003981fa1077d828f3067e01fe706ff03b6a1201066fe5b210e8107f8c1beac8ed54a0723b6928196c873a046c690f54ac107ac81937077e84f42963064c00602fc1f7a077bc28ec067c41fe006fd41fbc0a7fc1fea07a9429b92028301f107c075c97db3b041bf206bdc28fd0a0e41d3a0a38c527006e832769ce81238074ba73109041c6c07aa01a340678ae9d0c64106bd428a0074bc00ba07a801f75077a828e7067b01fbb0c282b07706bcc7b01bee7b67b20a3763c96db4b0419bf0a498197a075bd1f028a00110b81e7102a2407f8c2aa9c9da53a04206d9c1f720779c28e4067a41fb807ed01bed0f906cfc0081e6207d9cbe41e7206d905a81baa06cf81af2002d479029af0a2881ffc 0x448c28600a0f9306ecc89488441c1db90ad90297017c073c42b260ac902af2edb5309047ac2b2f07ffc5b42abb0e1064d01ce2964cb3b0488819e2063f8282c0abc81afa075e419340a4908e01df91632a027c00481006ec07f8283d0a3e48b01c681b70a0ac3076e01af7081da013b0a19c1eb8003fc1fe4078fc292c0a1d81c733a91f9078849003f8e06eb87f028f70719828290abbc2af90a0ec29650a58dbf85d8197016b0abb47e01e20003f428e40a5c0d06eb47ec40a0e0283a2028be0a0a01af61819601428740c19be171065886d02b2807fe85a02f003ee9541065a41b7806aec28650a384c981b36077c930a48d506bcdbf029615f5065901973176077a8196c2770a5fc9ec1e36003ecb00dba820428e114300eda840428ba0a0901ba91f7067fc5b4196e0a4f81d7906bc0286037c3a32a4003e028b90a08c1af1201ba81f61ac188bc4e87b81ff52640ab9c193d078a05c05b029250a4f419b9075e01aef6e406c88283f37b37e86db52a04df8e844c800f60f40a2f41ba61f40abec2ae70ac9c282107fec28a9070d01c3e13f06ae8286d0aaa84c44f019b7fba21090593614a8106b88ca84c400f30a2d01ffe064d81aec0c1ba31f10659419370a4e019b4075cc1aea6bf067e4283a37627e37d12e07e80de81afd0da742804006a0f10a0b0282e0a8c41fac07adc1ffc)) (cond (Nat.blt j 42) 0x14c1b722e7082ec2f12907c46c41b350a580013313425207d0a29429330a4941c78fda5109041e3906db05fc6a52884a40132401ebe4311028790a08c293f1c2b2d074e02b670a09c036d48813f54a017d0a0e803f695410a484b882e42942e0012f10d07aec1e02a7b071841fe007bac2830078fc1de70abf8293c0a5d1ff469c2d83b258601060981b2e2770a4e61a9c86811ad4700a2a0282242c06fac012c281eb8075182afd0a3f42fc282d0abec2077881d2e06cb429790a1cc8bc6941e7a07ef41828078f029391ad0ab42b47b06fa81b2a0a084012b2450a3f02f8282c065c05f01eb70a2e01d0287c0a5f828f206cbc1b24234101823082d81b34075fc6b828f047506ba90a828ba06fa41e790a0811e81b33004a828fb0bd0a0ac2af91a10a58c196f06d95bd820a2e41ae90a3bc5e45f428a54790be46706bc828fd004a41eb50a3881fba47c06ccc18bc004a060828f90bb0a0a4196d0abdc1eb41a017c0a5b419e9076a01aff0a1bceac012714326e0700a1e02b360abe828320a0c0282c06b9c28ba071b41c6b1730fc06bac28a206cfc3b6e1a0106d806b828eb0ff23e16e0a09d1d42af5065ac18227fe17f17a0a5cc19e7076f1dec28ed004946dc7987e06e87881cc1ae80a3d81e212272230a0a81ced072b45b85a82972067981dbb64db52a0428eb33a06bc858400ff (cond (Nat.blt j 43) 0x123401b0f518478188191f17c1dc072c03ac9f89e818250bc0a7a429e1078c81e34066d019e1074a87c0297106e981a3d079066e8ec86e000c29bc0030a69400c1841d6d003060077800082b660157d03c3bd8153785d828770a1d42873072b01caa070f0bdc6d46e0ab65f694e810bf0a6d09dc9cc1f677fe0b50a78829ba078ac1e2d066c4eac19b827b069e593694a81c6da54a04183406a8c0485c915db38b0eb68f06ef028e31428730a1bc1ca8072981c385f32f3ecfa86a0418201b30ec62180429af0bac6da52a041f6126d2750af066ac29b40039cd41459116e381bb80acf47cc1d620ae9c5982165072889c09b02b9fdc29b30a6ec1e261f40789019b3274066981cfc1e2069902963101b78141a2f066b000e621515016d4cd06edc7c82ba6165076d429780acf08909881cfb7ef0a58b276dca8113306dd89b89a86f01a2d1e51f00a6e41e22066903b190e01066a7b3ee9a810041fc0050ace401428b40070a28c0205941e750081640a1bc01d38c0249840241ee900807bb001c1f2500607fe40142a7d00523c00426f00326f0020a1f801380a158d0accca0a1fc1d3e082a3f060c08dc30a2cc1c7e07be01c6c0bf06ce028390a58c6e0013724287e302930541c7f0a1883a81db70a0e0297c0ac986bc0136502142837071b03a4ba03004d470a1f028260a588a0acc01d3b 0x400c20711ed00319b067b800c43e50030740679800ce0653e10030798800c9069b000c29f7003347f400d22210032a50022a80040fe77276dce810031a306606eb400c84330030a5d800c71a00608800c19c1d2d003649cc0098))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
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
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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
