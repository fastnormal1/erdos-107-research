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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,false)],[(1930,false)],[(291,false),(3021,false)],[(291,true)],[(293,false),(3038,false)],[(293,false)],[(2748,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100da8730400ec00da8710400ed0ea00a9872040081cc00ea0e700a98700405402e6180101300a98600404c0325d90101100b97640403c02e5d801001fc0361d881001f40361d801001ec0321d881001e402e1d901001dc02e1d801001d42d00261d901001cc2c80261d881004840372d4c100400cba5504000000df04032e94c101d00fa8550406c03aa154101900da8550406803e9d54101800ea755040580369d54101400ca7550404802e9d44101000a975704006900d875504006700d875304006500b875504006300b875304006100b87510407c1a802a1d5410021807019c02a1d4c100800b765104018029d94410040097651040085013000000f04021d950101000876510400ad00dcb470405c02a1d1c101500a87450404c02a1d0c10140098746040480261d1010000001fc10087543040000005f04025951010000001bc100ba9320401c0261cd8100000023c100a8725040000001f040261c9010018c0394c941001840354c94101f00c53250407402d4c94101b00a5325040640294c84101700853250405401d4c9410130054327040440150c80101800d521304058029484c10140054217040480150848101000542100404c01cc848101100632120403ca005321204034800532100402c010c8481009004321004000000cf04014840c1004003210204000000af04000027c1 0x401e82270c987680401e62250b987680401fb0ba96480401e222109876480401f40c965480401f50ba96380401bc1fb09876380401f10ba94380401f7098743804016209864380401e809654380401b21f109876280401ef098742804013a09864280401e00b654280401be09654280401a81e709876180401e5098741804013009864180401e1098731804012c09863180401bd0987218040128098621804022b0cb32180402290ba32180402270c932180402250b8321804022309832180402210c732180401ff0b732180401fd09732180401fb0c632180401f90b632180401f709632180401f508632180401f30c432180401f10b432180401ef09432180401ed07432180401eb0643218040138177098760804017509874080400e00986308040166065430804016f09872080400ba098610804016006541080401bb0c321080401b90b321080401b709321080401b508321080401b307321080401b106321080401af04321080401ac00fdcb10401aa00edcb50401a800edcb10402c03b7294100900edca30402403b6e94100700edba30400a300ecba50400a117c00dcba504007f17a00dcba304017800dcb9704017600dcb9504017400dcb9304017200dcb8704017000dcb8504016e00dcb830403c036a614100d00ca9850400f400fa8750400f200ea8750400f000da8750400ee) (cond (Nat.blt j 3) 0x100e8c8b37294864100e84aab2e94864100dffb614864100df4b93ea14864100decb8baa14864100de4b836a1486410051300076531040104e001d9484100233600dc8bdcc8aa1d4864100dd372d0864100bfaa1d0864100acea1508641007d7fb6e8241009c7fb2e8241009bcdabf72e8241009b4da3b72e8241009acd9b72e9424100d9372dd424100aa3f69d424100a9bb69d424100a9078f729d424100af7b61d424100aef721d424100ae76e1d424100adcb8bea1d424100ad4b83aa1d424100accafb6a1d4241008d4cc372e90241006cf729d0241009bfea150241009b7aa150241009af6a15024100a9cacaa1d50241006a7729c82410089cc8b72e8424100a84ab2a1d4424100aaaa1c8424100be3f948424100bdbf548424100bd3b548424100bcb7148424100bc3ad48424100bbb6d48424100bb3e948424100baba948424100ba36948424100b9ae948424100b906b6a548424100b888a6a1484241001cdd9084241007803fa5da01006f83b65da01006f03f25da01006e83b25da01006e03725da01006d83ee5da01006d03ae5da01006c836e5da01006c032e5da01008803fa1da01007f83f61da01007f03b61da01007e83f21da01007e03b21da01007d83721da01007d03ee1da01007c83ae1da01007c036e1da01007b832e1da01007b08ac3a61da01007a88a43661da01 (cond (Nat.blt j 4) 0x100ef3fb2e924100ee92d7b72e9241008f92cf72e61241012c772e5d241012bf72e5924100ccbb729524100ec12af72e95241012a772e15241008c372615241008c36e6152410128f72dd524100f9ff69d524100f97b69d524100ffbb61d524100ff3721d524100feb6e1d524100fe108fea1d524100fd9087aa1d524100fd0fff6a1d524100dd91c7b72e8e41007e91bf72e60e41011b7b72d8e41011af72e50e41007e369d90e4100db119fb72e8a4100da919772e90a41007b372610a4100fb7ea1d0a4100fafaa1d0a4100fa76a1d0a41010ef72d50a4100df36a150a41010dfb72cca4100ce90d772e8ca41010cf72e4ca4100adb729cca4100eefaa1cca410078bb5d8ca41007836dd8ca41006fbe9d8ca41006f3a9d8ca41006eb69d8ca4100aa37290ca4100eb6a1d0ca4100d8aa150ca4100a93fb6e864100c83fb2e864100bf8fe7b72e864100bf0fdf72e94641005fb7261464100ce7b69d464100dcbb61d464100dc3721d464100dbb6e1d464100bc0faf72e9064100da8dd6a1d5064100ef3fb54c64100ee8f9772d4c64100ee0ba32e94c6410099bb728864100b90eff72e8864100ef772dc864100983729c864100d97ea1c864100d8faa1c864100d876a1c8641005cb69d8864100eb7fb54864100eacebf72d4864100ea7fa94864100e9ff694864100e97b6948641 0x100dedd8e90ac1012aa5e950a81015ba1e950a81015bd9261ca81015b58e61ca81015ad0e61ca8100995925d4a810098d8e5d4a81009850e5d4a81008fcd8d90dd4ac100d9d8dd50a81016b214ae86c100ddddad0868100d85d8e946c1014da1ca946c1014d21ca906c1016893a614a906c1016814a90868100cc590dd46c100cbd909c86c100ccd8dd5068100cc58dd08681015ecca591cc8681013e61d6e82c1015c9486e82c1014821d2942c100c9dd8e942c1013f21ca942c1013ea1c6942c1013b53e21d6902c101599486902c101591486882c1012a614e842c10129e14a842c100dedda88428100bfd885d42c1007a4bcd8dd482810079d0dd4828100bbd8dd0828100c8585cc828100bad8dd4428100ba58dc84281012d88595028100aed4c3b72e624100ed7fb6e9641010c7fb2e9641010bd4abf72e9641010b54a3b72e96410149bb72e164100ab7b726164100ab7b6e6164100aad48372e61641013fbb72dd6410118bfb69d64101183fb29d641010f8ff53e372e9d641013db72e5d641011d7fb61d641011cfb721d641011c7b6e1d641011bd3bb72e1d641011b51e3faa1d641011ad1dbf6a1d641011a51d3b6a1d64100237d011991c4dab72a1d641011911bcfa32ea1d64101387b72d964101090f912ff72e99641012f772e59641010a52ef72e1964100d83fb6e9241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1008f25aea1281008965ae9d2810088e1ae9d2810128e62e9528101295dae95281019e25ad9528101285d9368ec1017d5bc32eb54ec101bbb2e354ec1011d726354ec1011d6e6354ec101ba32df54ec1019caa1f54ec101b932db54ec101b8b2d354ec1011bdd9354ec101afb2f61ce8100d9b1b5d4e8100d92db5d4e8101ae32f550e81007ca5b2a0e810118dd92e8ec101185d92d4ec1007ba52ea0e81007b192ea0e81006d65ae9ce81006ce52e9ce81010ce62e94e8100cc25add4e8100cba52dd4e81018ba1d294ec1010bdd9294ec1018b59261ce8100c99925d4e810189aa1f94ac1019e32d368ac1010add8f68ac1015e59d32eb54ac1019cb2e354ac100fe726354ac1019bb2df54ac1017e2a1f54ac1019ab2d354ac100fddd9354ac10199b2cf54ac100fe5d8f54ac1017baa1f50ac100ffddb694a8100ba6d35d4a8100b9f0f5d4a81018b54f550a8100fb5d8f28ac100b864f1d4a8100fa5d8ee8ac100f9dd8ed4ac100f95d8ed0ac1005b192ea0a81004d65ae9ca81004ce1ae9ca81004c652e9ca81004be12e9ca81004b592e9ca81004ae4ee9ca81004a60ee9ca8100ef5dae94a8100a9e52dd4a8100a964edd4a8100a8d8edd4a8100a850edd4a81009f24ed94a8100ec5dad50a81015f21d294ac1012d25ce94ac1015e21ce94ac100dfdd8e94ac1015d21ce90ac1 (cond (Nat.blt j 7) 0x1016f41832cb9da8b040060c372fa9ec100182ecb9da7b040060b32e769ac100182acb9d76b040060a32f6a1a81001826cbda76a040774060932f61da8101dcb2761da8101dc2e761da8100ceae72a1a8101db2e721da8101bff2ebf96c101cfb69ff96c101cf329ff96c101dd761ff96c101bdf2ebf56c101cdba9ff56c101cd329ff56c101db5de2a1ff56c101fab72fe96c1015b7a63e96c1015bf263e96c101d9761fe96c101d8f21fe96c101d86e1fe96c101b8f2ebb56c101597263b56c101c8329fb56c101ce721fb56c101cdee1fb56c101cd5d82a1fb56c101ecb72fa96c1014df663a96c101cbf61fa96c101cb721fa96c101caee1fa96c101bdb61ba96c101c9e1fb6d68101aa5e932eb716c101e8b2e3696c1014a7263696c101dfb2df696c101bf721f696c101beee1f696c101de32db696c101c8aa1fd52c1019e72ebb52c1013ef263a92c101bf2a1f952c1013f75db952c101db32d7692c101bae1d7692c1019b5da32eb552c101d9b2e7552c101d932e3552c1013af263552c1013aee63552c101cfb2df552c101ba2a1f552c101ceb2db552c10139eddb552c1013969db552c101cd32f6a128101ccb2f69d28101cc32f69528101abe1d72d2c101ab61d7292c10099adb2a1281009925b2a1281012be632d5281012cddb29528101a8e1d6e92c1008fa5eea1281 0x43981830495ed0c003fb690149d40f147843fb552011bcb9ca76a0423615d96fd6986a701d99c917f08c818a60018b30e17fd10035509417647226265fa062a87b4ca53a0400be5737fa3f0439852a076950ca416803b61541cafed5a041bae72952810fb94380400b74763e95063f34b06313370797396f11355f1225061ec00b60e400da87704d3ff0feda98051ccf984b03e03c32bfb5e811034426150e014ab3327346ec5ea220061d8022b1a90c07346f25e8220061d000af5643e132dfe543290402d90d011716e70b5639852a042e590e0166fa96d54b0403f60a946846c6b90fca838043f2a1a01071a83d52b0588109cf8825d50a0109754380440fc5be728322ed54329059bea1b552c1003f29d2010fca768052b11a05edc85b9f55084241da743290425d0860166647101ccfb6ffaac101ebc18aadcbfeab0407adecbfdab0407abcbfedaa04062bed9fa8b04062bec9fa8b040629c9fed8a040629b9fed8a040627b9fec8a0405ffe9fdc8a0405fde9fdb8a0405ffc9fdb8a0405f9e9fcb8a0405fbc9fea8a0405fbb9fea8a0405f3e9fda8a0405f5c9fda8a0403a6ebfca8a0403a45f3b9fca8a0403a45efc9fba8a0405efdb9ed8b0405edcb9ed8b0400618372faa2c10179f727aa2c10179f6e7aa2c1017972e7aa2c10178727b6e281016ff27b6a28100dc16fee7b2a281)) (cond (Nat.blt j 9) 0x1064b96da5b05888eec66b3064f42eae5b54ac1b96d53b04029508010fc962805ec4f84fd41e54a007f67f0155eceb065548cfd0062e4e6007543005cf14c52f159c2fc70e14a47002ea580111aadfcc1d0842013f0ed54219040064c82bea5b54ec13ed7a9014ad9d9594fb1fb9a9885d5028133176f01fb9ec9eb9ad9a901938064b8af2e5354ec1491ec5a45c592614e816684b272643a0b50b9621806a5b54ac1012e03fb6d20100db541043f2d52015e50fedb78048ec3f2dda010fedb98043fb6e2010fedb6804eedca42e990e01b86d54b043f2e1a0147e22806c0fcb9280510fcb948043f2e5a01b9d542a045a2e5b552c10096434042590c20176f783fb6a201b9da86a048b9da84a043f2d0e0100b843204da90ed48281843a52b04783b6948241003f2e4e0100cb946040325910122519e8e4ee10a8133e1ba5af93ba52a04d5f109642080610a942c1010f18f2d8f54ac10fcb6380474695084241e5421090488169cd9b2769da815efda7e54b04f0ba7428040864a52b0619354ac163ccbed86a045ec05f64601ec0feda6805b9dafc4771437210a064ee1ca81570018b05a64d52b042590860100db5aed0843bc6ed7bd6910e47941b9371b8448dadc194199acc191dc58a5085d42c1a94d52b042e508601010e03fb2a2010fecb38043fb2d2010fecb68043fb2e6010f43f8 (cond (Nat.blt j 10) 0x51e2db6a1281b6da94a0618e94ac15ae0f600da862058e150a810fed86807b61c86410972108065ee94a81636142b021084201ed87429057a1f8c2610c201125002a650a946c1b97d54b04025d0981019f14f47cddcc894884d141875061cd1b519d0e76e5d46414032d8c2014ef4ed479eda51090401fd729066cee5f54ac1b97d53b0418234333612dfd432d8c601b3d872a058e5c86816fe01a91d1755331e97692a161df4025d4d0179ff9b068507e87d832e58e010cb9648051810f8df019e8061a018200cb642804182d0cb621805bf8cf2db61ce81b6d874a06db695281b6da52a04036948415e24295f0066dc03690941cbfea8a06db5d0e81b97da4b06db690e81fea432907fa884241d75ea4b075d3a8ac113213b0b801cd4423956a1320c18397f76f9b4da53a04197e01ccee5f696c142eea543290432e50e01b9da54a040062cc18b13a023815bc96cc1830019a44e4a00eda5504a2642dd80ccbfed8a0418ae00ed8750400693c89c6842842060ac18255b03e106a28063f2261a00721fc06a06811f9002594d0196ba53a04e065c1bb006610fed52804035d488100ed755043fb5da011ff17906b06a0be5a833d062cb7ed5b04ee8cb8285f932dbb56c1cbea86a04ff1dd0af1da84842bf6a190a410a506c065d7b6884241018d9d6d25c3e4a769765245ec1a803f2e501072 0x1062c818b8b83d52b0539c3fae0e015c18bc062e84aadb6a0e810ba4330639c7cc1f45d2db610e811c18418320f4072d87e42b0597b32b52b74d20619d2fc50671a0fe42109042e950a01da5fe4b040069d47f86e829402247215e207616d0ec7b2068f0f8018a8061f06060b032e10e01771630b84d52b044b3b6950241146d8d9ee1f552c11418661a7001877068dceec18a31ff6fc5bd0e9067628129fda5409060e950a811b23630c26108601173640d84e52b04021d09c17a3060dca9dd0e94ac1b6da74a0401f65b426a7ea0be7a407d4b216a39d814f018703cc78b065941aa58e94ac10a35403b69cc12a277ea86e52b0761b94ac1d87e52b042a713618e81061a003fa9d410628d7e3f9c842414e04e2d54e72b04182d1c4b45a45c8026013026a07a0754b4077774008fdfcd1b87d52b05e4b212e078002c5ddc1802cc57f13dcdee1b54ac152e0618807a913e060bee1b952c10dd0b0863d52b04b01cbb61f952c116a060a401e20aa0646bf5a0236062e818b8062c12d11f818223c49ae769da81db9632905413c6735e700964300418a10642108052c828d4b83936e5086410620f70fd00964260432e18e010962108042932ff6a281862a51b0499acf618a81fe542190761b952c100197c064d418ac4a6062a802a148c12277a7063b4032e59010600cb64380402618c81179)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41afd1aa778061a4e06bcca007542504898a84025d510158aa0980183d0cccf25b552c13a623312522b00f00c964604f4ac3b0068062d31b6dd281874ba2b05d0ee8ac10639c0061c043ae063d08278250b0a062c0b6a5001e018613ad0619c8fd6c9da54a04186ec97da5b05785fec19a906bc45f83fb71a0106106b9803fb6c410fdb9680461f8063b826150a01271c96da5b050903f258e010629e5ae14e8167b015bc18373a306ba5d901835060f41aed57f0085425044cc8fd50ee8ac1543da2b043fad520122a060ac18270c18611f25f692c1271009f4a9cdbf6e3a96c12fa96b854a0432590e01003f250e01c94d52b04025084810fc9218046874d52b061d2d4ac12f1061d40325890137096b852a040062a32761d281743b52b04d803f6dd20100edb85076dfa96c1061ac1a29001874065a1888ae018220cb9528041823060dc036e61412acedb975907b6e5d241db9ea5b076e7b56c15f47b066f22e219750a05fd418650cb9218076e794ac17e5288d13c4187910ba428c3f6a1a01178165edb9649054ac6f818791b500193c5f62ac060b3b6e5ce41063853c56ec3edb9639041d818e64f20038c3907f90f418e1063c403190d01771b69d28101e906a46e4da01878003fb726010fedc48043fb6ce0113f1661651640fa22e5ec2a2060883d82e9cac2c01b5ef01a663ea0b6 (cond (Nat.blt j 13) 0x1634639742a041b240c63108065ee95281317420a041866278017dc2ca58ee8ac1252b8806190029d01c112c00a75010419606685b8358b25ae90a81421a50b0403a306c917cc18f9062fc18bb062e418b74252e84592614a810c96318065ae952810a82724200c64218058941923401c80065a0193e062e81b3c009853404197d06aa4db418ed0087327056062810b001d884410c96218042b0fe818fe873ba2b0401d0c8410076321041979064e4197fc7d853a0402e1d1411e10ee8ac10702c998a0f500f9c1a7f3630638c18af06cc45f45f8ae07f0197b066af1b614e810bb6f1b695281c6d874a05dc5a1ab2b617a92c13ff06b2ae2610710e72e40f0d7eb54a043b6e5a0197b854a07613a8ac1061e41cb1b610e81c6db84a0610ed4ac1005fd297ba43a05680196c002c8187b3e7062849e41b21067941b2d1ba201879781f819e7062a41c1d25c065adb066ed1068d81a2e0db963804036e590100db76004036e18012a6065a529c31b113400feba504ed05e41d0976157a285ccb17b06517a2b52ac232012941afb066fc1b271b400da3250725f68ec10658c1873515061c41a670feb768043fae1a0100edb770403b6e1c13b13ad062f41b71b61ce8116c739572171c6d743a045a803a909411716c5c0aaca888a007e10a2061acedc18712690603018793568c18f15ed0609c19b5 0x100dcb8104036e1dc100db8570458c03b6d541063c5ec019356ed06efd5841a2b2c1c231e400ed54704bf7b50842410b75428059e00350c941068cc1a2fc96d43b071b6a0e81c6da53a042ac690681decaaa5ae94a81067dc3f86bf6dff96c1064a0006ed5cd41bed00a542504cc53812f8684cc64d53b0719354ac1201a362ff2e397b843a041a23b73d52b04562e00d874504dc02dd0860117d0704be064803f2dce01421031b6a12812bc72b066c65ae1d28117b2b02201601ba420063f06885e58e82b419fe0019a506ea54ac19f500c7641041d831d08601122066fc40689d98419af0fc643804ba933ec0fb1be00fcb64058cd53f917d063dc006eaa52e94e8194b873a0558018aa624659d9a5c00e6126064ec4e80372e441069b1c98196e123065c04e9ab819e20db94180432e50a0122b2a30fdb948071b6e528100b974504025d04810097422048a403f6e1412e7063b81981b785765744fa0679064383f2063e018ea06dd85bc5c361f94ec16256291ee067ce5ae1ca8196b873a045b81a019ed1b1c9da86a040220063ecefc1982063d51850fde0f11ea00b64ba52a056c402e59001061e2086942c164b821a050e6086810c64108043190c60153b52b5ed832a50b0505cc828100ec868032d9060162163b0678d7a71361ce8100187d06197b6fea2c163a064c80066dc29d08601)) (cond (Nat.blt j 15) 0x13734b54b326f87ba54a041a2e001afb060b9be418ba06bf5bdc1a6506bc70f694a816e006bd1f891e0025d0cc122c070916bc63a4437510a049e8a9c1ae86ea2b05ac1af0e737a27637eeda72090499c990025909016a426736c269268c3d862a052b49ac9a806f00c64308049e82acd980068a019c1b207ba4701ed1ee1791b9065070d16d81aa00637b214036e5081743fb6520100ed98504017506306bf01847a41c305b2069f1f066071a0eb54f07f5eb8484ba52a0652e94a8159700798181c7ab17206be5e070b56bc1a7906307194ea94e47e947ad5ab069cd89c02e94801070c9ec8181c064d17069b321f54ac1067bc03f2e10147e065f368f94ac1221da7e52b043fb612013f500da8420419b6360c97d53b0725f552c10974208041a751626a5068a4717a0fec9480650ed4ac15e506a969cf94ac15f05eec9ea76a043f2592010325368ec1c9da74a041a7b1ec01989983276e12810c942180402a42fc0c18ff46b065a47bc1a376a9721a50b041a726641004a1ee94a81c4db83a05a941a6f004dc517706af86ac3fb722010678419bf3c5d01c4192300196600da52204a80000fedc404cfc03fb6d011a4001ab7769771183fb60e0100db83204036a0c811418f07ab0b11b483ba42a04d913b407b71eb3256a2068e8ec6db83a046c60ee94a817a701da4197d06406fa41b69 (cond (Nat.blt j 16) 0x5c881a6009d803c45985c4590be80070ccae4021d5041067a818697be4331752f80ec001a63072841ca7068f46d8691c8c1cbd06bcc1f65ee94e81068c0325c86010669c18623627294f33fc067c56956ac9ba5ee90a8126b167004d92e41ab506a8c5e8906af401d08441071d05a84b019a412e081af00e41b11336fe770134131001c2e06a9c4d04ac19a300a7503059d01bc5c318f54ac16fb13406bd5ccc7b84be592d4ac1431750b04bb44e18e608681001cb106795bdc6a84c01ae906bc5c95cbc998bac7a979c007090aa829c1b607fa4b022d2c6e41b3406cc81b2e06ca1cb9be19141c3f069e9f2653bd08ba89f925e6607a53800723424008721505cd818eb2bf00875110580028c1b3c1c1b2454c841b2e7f64ac068b08a41c356ee33d14ac5ea8ac81afa0639c18332ac842a51b05be43f0cf43258c20157a639842a04006ff01bb56ea06ca8a881fc1b387f24a8068a089422a512c6fc3fd730060cc18e32aa12e0b9001b296ef06bfc1b2306c941f81b377f14a72240fedc3804b808241b784b6c3d872a052dcb1b372d0648018e04653a10b3fea721904036e4c81c3d962a0767a9da810fed93804007606cbc7f07981e90c41ec6b5ac4e8c301fa11f8ae1b80cbc1b206e606c89bf018332686fe2750af0fb69c86413a11b61ab12e3244b5001af406be11f1ab30f69ca81 0x5389e8818bf0019b0070ed6953841f5eac406ad56c48e478fb6150641fea4109041b7501ea0196562e872ba1b05df41a2d22e543a10b051ac02780f206ead5066916b41ce7063e01cf3065b819a80f30fedc780488c1a66068f9f88dfc1ce8067f07b4a06cd81b32146e4f241a34115f8db41a7e1f337ad8fea5a04d886dc8a16a41aad1b17b10c964180461a906d806ac006abc9d110738c3b81ba7073bcdf07a8706ccf25b68ec11ff23f063cc2a92a03fb65a011e10bc00db962041b3c964ba3b0401fb068f81ce0081b2a1b1668301cbe0e906e881cea3771e54383714a43721be63206ce802c1a35068f49b83a01ba1065e968c1ce906591bbd19831ff1528c1a2b00d8522050d804ffc9db76a055c88d88d41c3e06a80006af43901b7d1c1ce53726a936d060dd3b49a8197657f068e5188c9c69ded419ef068c41c271f6236065803949ac3fb25a0100c9634047e41af747d4ab56f334105e4891da41b2b16ac4db93a0468a4ee14a81069f55e40068d07e5da019f45f87e8069f05fc187122a001aad070f82f81b77060c539c1a672642651f0072c580bc078072ada95aa53dd8b41af73c1c72071c19ddca41b2d3bc2c031d8c4106bf81af872c06b986066c8186d44029d50417b776517c4265af5b50dda8421090459802fd685ac5bdeec02908141001aa7072ad9c401d90c411f9))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1061ac1c2f53f067a018ad062ce4f21ca814f40fdc938040075e41bee7e83c1b3606f981bec06fd818b4061b01874061e14f81ca4070d819fd0649c19754bf7ea3a427b4b9407ee1ae952812a2edc9629046e51b0cefaa18ca41ea8642906a1b952c1ea8621904cd8ccccee4ee18a8157d43b337001afa2bf13906fc81f01d3a067ac19b506806f981be47e076006cb860f62a93655304f406e00db862061b69528106d863ba2b047a01bad26d6c9b01c7a950c24106cb00063075b01be17bb0643108041d81d34066bc1bbe73a2b913306fb019e55ee071f82dcebcef031e558ca91809a41b8196706ca819e1070a3a950c6414fb262276004c41bea062914e81aba074074c819ad06006ee8b06ec81bbc06ef8adc19e35ec0679c2d498cdd12bded019ed067a5f98ea725f616c1066801983f25ce01975ba4b0418d3ddedc19bcd97ea5b070f65ca8110206994182314182b1bb300972ba1b05ed5180a307e0f9019f501ec01ba20e20659470019ec06ec65cee8ac10c973080401d4c08106ec9eb1fe9ff0406df82f802150d41c6d854a0400608500c974380436150e01974ba2b0419ea3b9001bab7a526006dfdbf41ba9073fc197a066d06c2592e8ac11b707d2342f57fa060900190c0810c1c3f5a9153942870f614a817ae7f2068d1e988f019e67a4065b4db81b7a180066a3a9508641 (cond (Nat.blt j 19) 0x41cf45ae06c98352f158f039800780638c19a4067c81c3b069068a81c01b311a58f28ac1060b018320fdc968040372588153e0e2063f16a01b6a97cb85a046981837068e94a98dc0069bc1cc1ac1c36065fc1901a257ae070c01c38062d8fb9c154f03f71da010697afedc75490771fa96c1060c50842c11811881b7b06690ad168c1b65001bc18b23ea6019c37258e01070cc182d06dec197a7c1a20070c5eb41c2b064b019e8063d56841b63073fdafc182ffea5429058b98d8b5cf070864ba2b041bfb37c13a062acdfa5421904dfc2c21b2d5281862ba1b0580dc8638064f218a81dcfeb8a04aeb7fa5b0449f67adda810259328ac196cb54a04dc550ae86c1001b607c1c2806388180e8d8918a019b9073b818225c196b4019f107091ff81bfc009764104846d2848003724c81224f214a810a1dc8ea5b04e852a41b280097424041b65874ca2b04006ff5fdc1b656019642419ea06fd41bfb0628c19b2070848a910d9643805198c24756a06cb018ba0ff601b6237b4a507c194804067f57f18824f61ca81d9eb86a043dc050c070bc1bf106fdc187f4713750f3d9ea86a043d40281bef2452018b300193d0ba21080419e206fcc1bf57ef06cf4187b245863ca2b04706fa8196b06fb01a23062d93e060fdc86804032e4c01062b82983061e819e906c891ec3d41b3800406fa41bbb33f 0x197cb52a041a84ac3a9a84365c860156d4b40c006ee42f019273a307294193f368065e9cb44070e41941ae70779c7b91e01c2112a4b3129854ba0b07fa95024167d327001882e419770c25ec06eb9ca9d061e80066d8dd0187900180b06cf02dc18fa06d88d881b64072901962064881df4229181bac06490456d4322a952964b852a042070ec187506f8cfcd3fd884006f99e0b506ea97a01af4063a01920241b3a063e01b6206d80d80192200b9851055a90bc88cab01bfb064ed5f41cb7064d4abc183b060f41ca1064fe5321ce81237412f49953e0fa0eb98b81b2a001be36c606cdc1def2242ad0b2063f5cee94a81063d01b72066f438c1dac070887cc1abc071e81d62064d81934062b078c1d6b0649818e406198196306fe10b102202a33e42a92948cfcb276e1a812653ed061bc1c3594cb73a06536e0e812c6895dc1f01935001bbe06aa82b419b97ec2a806ae16062a81db6063e0196b074b81d2866e5f05e25e00cb7528041ba12a50629dbf59d418bf061b41bf300b5425061b2d4a813dd96cb52a041a436588601313e9932d4a81201866070b2532d4e8100dc942043f725201178d9ec86a041bc1819aa1ae94a810dc8738041b2471d0019ac06eb55dceb86a0437190e01001f41aa8061e06063a13813c45941bb0001f01c6b00eca53041aa610187863c00cb5220403294981)) (cond (Nat.blt j 21) 0x5b9473394fc5e80be072acd9969c1c2d24d9ca38c001e68121418d8e0ad16e0ac5ea0dc96480437258a0106ee1306fd01db006ca82a018fc581e3c075067071f01e28079b0014c41c106eac1969068801a2a4ba26d16dfea5309041ba007299af9b99b8168a5f2d528176997cb53a0437250e015e03ec071c6532d4a8133d84cb52a04bc4365086010708b67b2128133b6bdd9eb74a041d42c42c000f4701c6f067e81c7106bfc1f418f1077f4193f00cb9600554af6b4077f81b78003c81cbb181be7065d419b0242e908601641c6e07a06df81934064f01d6c073f8197806dd96e81dfc22300a5427061ee94e814ab070d1da8946bea7210904f801e5f8c193d1fa071dd2815cc007606de84078a8cfd5071a83b4193006de0de01dfc06eb81cba065e01938620064e81d68065d1a2f30b8543804cf01b715b55b24f7191a0186f4210774e606fdc1c753e257147e1e41fadc9e54b047d95fd9980481c6707306ddc1df90ea064b41bab197f41937067a019713a697b852a042e150a013385b15a506cc4032e58814be07216eedc9759040078b81b81b720e5064c019a306ee832e14a017350680054325042064c97e15cc1d3e06cb01b684ba1f5070a000e2064b4ea419a806681ccd5fca070fc1ac306d9c1ded1e5b294e815aa06c001b79201c3d0e006bac1a418bd077a5a865b2d4e81 (cond (Nat.blt j 22) 0x1d543209041ae986ba43a041aa673a421a061a908681072dc1d2b063f419b1009c0187a66e0ecb768041c25064e65fb2d281061f0006d06f066dc1b7f075bd50ac00edc9205c9819b806fb18c003fb554100fec9405de9e91df81be6070825ae90e8196cb73a041c6200a4325050ca942c14393390edb868058c25fb6d281b43d52b065b2d0e81cb4e52b04192b86b421a043b6dda01073e4ae8197f01e067c01dfb18032a5881079dc2804068a8029d50c196a543a041921072f4069c079d01f41e6a074f03b725a01078060a53e82e950e01072b81cba27f063989063f81baa068f41a3954197e070c81c3007580bfc1a350edb638041c27132fb6a281066cbfb6952416a74bc4b8001a395b518f6a6068ac05fc3c0079893cc9e41cb40ecb8380418bf63ba52a041d380ecb6380721f552c16a006ffb69fd52c1200077a4c06f801c66079e96969d0842411bc06d961b29d28106cf03b721a0143ba52a041b660ecb438041bf776decfda8a041b3c001b6b76157e070f40181a2377a0edb8380419e2001e6457907d0e7003079e000000fc10049019e2065bc19676d4601bf94d8e51142c05c43078bc8d9559dfdfe4fd81cad1fb062ecfbd2d94e87f367aa1281340081d3c122458dcf0ae16f0ad5eb0c1bbb581bf7076cc1b2d0ab063fd9078fc1e01baf078c41a2e06ba01ba56e36eb 0x10a4073a89b98ee086810963108040069a42dc2e41e3006da81a2106fa41ee7076e41fc3d81ec1d39061e418a3401f25075941d63061f4c062b41e58b81cf92ddc41b68070dc1b4183f062ec1c330749c029cc9c12eb0748018b42019b4073e82590420116f623007410304dd81c03faa1a01066f4dd3fa8c82414bb0cb8718041d25cb8ea3b0400af076c41dc3b8193b32a365068532df94ac1002b41a3f181efb07507107af41d3b964a53b0588c18a4078941b3f061c81dae0eb074b8187806ef81e2762d784064e0029cc94106bc8d84b803b29da01073d143c1c28062d00068f01d230669c1839073b41eb35f70709c74c00a8068ec1daa0700e706b078841ae5074aa5ad50e81061cc1d2b07888196b5ba7f70608d78928a5ae10e81072da5add0e81064b59626141a2f7b9071ecceff550ca4166d4419303819e40eca86806e3b29281074f01af749a06ad40078f81a3a064a41bb3232066e41ced067bc1dfc201c7b141c711c18ef2b6073ac6099b04491d01bff39c9cb6a5070dcd06bd8f06ad10441ce7074ec192d067840078f48c419b8073b19a4dcdec21ae90a81001d7c068dc1e3b071e01bb022f066d81cea0ecb8680418eb2b20739c02e1c8c100ba8600403b2e101071a819e800dba55041df4664281bf906fdc03f6d541ecafd5b059dc1c2d97ed54a065fb29281))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41928076c01c7c0a807506d941c68063b0187c076a01d300678800fd074cc1eba0ff0699c1e7606f9819c19630bf070bcab81a35075a40218c8413fc7f0071f81f280bf07cf01dfe0e413b51ed81c7c5c2c81920377071e0a0e59314ec1061dc1da94f6074ac19a34ee0b722307c0758c19f7001eb72ab068c81d6606a9040c2d93b548d3801d3207592532e0e8167232e0768d9c019bd065b54ec007ad41ab12a9068c01d6407e065981e4cb59bc1d6266607d074a81ac19bc16f07688000cb864072db94ac100b86230400f3074a43d42d81f337ad381823071cdd3f3065fc19a1068f41c25077d4b301ced37c075f419b707494a074f58ee1ca8143b872a042ec3b6d0e0107aec30999d8fd65323b3660069d0007ab03c4a801a270bd0ba069acd761572003b81eab323073a1ff89fc1a26077c02d84b461c02e59041061a4db8182b00a742504182856f0074212042d89001a7c07a9c3a81d200ec50fa81976077b03b72520100cb94204dc41d72066b1e881f81c640738b2e394ac10aa07c9ffb5506417fa7f6071981d2c065d02b9ee81c68963c52b041bf7276067f41a2f1240a907b9c18f13a10b006985cdd49d5a080c2e10860163b060d0d958a0196c3b106780d00397d50842413b5edaf54b058ee90a81b6da42a042a40073d001d90841964a52b06d9354ac10658c2590c601 0x4b901cad061a41aa10749d6fbfb615241b6d852a04013813a078e84805dc1c01c41cfe07da03ecebd15f93e0424150bc1dba0778819e6129067f01d6a2362c9077126115faa1bd52c156f0db863804484ff41ab21200687a8155e16f0013712307400ba54405e903b6a1a0157506abc3075ac1835320074b41d2b3fa0fd0655b9feda5090401336aa1273f752d0fb001ae913263b07589beda9d9f8fa95c9e897e41aac071d1fd32fb69a816a4004b81ae706b841e3006606707cf873b6076e019f2639075803d85b57bc1db00ff063f81da43750f13a5425066a1abc3803f84801ab818f6a50ac77e06af042d93294a81feca509047009ecfa86a05a81ed81ca8001aa907ce418f9075fdbc81a03dc3f81d616750f8004a01ee5074f81aa80eb078a83c059c1801841ea307a841c3a7fc06fc4ae41caa072428065b819019b6066d0c6a90ba281d223b1078c01db2067b036f10676a10f6061881d6067463b742a043e83e41cf77791220fb001ee306afc1ab9631074e0adc70a406a902c01ca46ad064c018603a3066b81d363a767d06d67c2ba06f141d7054cec3e19329ca817750ec6438041ab2ecfda6a040071f0192e63b721a05dc43cc056666e075a19dc19fc3a1066a00074d41ebc065942c4ac01a37075ac4066b4ffc1aa90ef0a3065de18ed4ac107f333075981d68067e828c19a6) (cond (Nat.blt j 26) 0x1076c83b590e01239edfb86a04017d17f066074945941dff0c1ca7edbfa5b041a7e07bcc1faa1e3001c7817b0640749c1e7d1631ba074b41faf077f53c01871075d41879065b4187513463b07eb41bbe0748c1aab071b84dc2076b48279005f04d8193e2ee864ba3b044ec1dbddb7fa5b041a767783c3fa59201feda209065bb69681005d01df631d073f04a44f00190c9810c1d2912a071ffb2fe96c1069d05c4017107ed41c20681cfd079cc4e46c01d2307e953981867075ac1faf070a81dff0658c186b6a496cb74a052e81da04b973b4b4061b84b04a41fb297eda5a065fb6d68112b639b54da2b06d0f68ac10e612ba54320904196b068d44b04b41e25b73da2b041aaa005a45ad2069dc1cb1070e81e6b1311a8073ec1f7d07eec1ce107ee41fb7068fc7077ae5b214e8112067b12296ca54a07690842416ae1a90e0061c86b41f74073b01a68071c01c72060e323b6d681074b403fb2101005941cef07b941ceb069c41ced07e841cf51c1d3dcb8ea5b044b58ee14a8162cfeda40904506589ed32fb5da8107bc7b5fe96c1004fc1cf1075dc1a6b072941ce9070c018b3060ec1a236a523b32a0f9075d508dad8013e07eb81cb407eb01a3257e073901eba069a81ca4073a01ee4070bcc075d02126423074d018b232906889a90013d07eb41cb307eac1a3157d073b5785a8c1a21 (cond (Nat.blt j 27) 0x10758c1d67072b068c7e81d6d07fbc1d019ad1736ee2018b5175070c01d41dab16d076723062dc192706985df418e797ecb5a043b2d4a01075bc1abb7b70739c01b807ae8973907aa02841fea06fec1ff6071c41d60075901cab1a01f7075a81fec07fe94bc3078e81c419aa1418b2076a05a818b4064e8197c079981a01d6e061a1ed9db418665300ecb5480401b607fe81c6507ae0773707f075881f3807fd01c6f074f85f87d43b83bc1d68067e85a018b007dba5add5281066a41a351f772c078fc69c1ebd069e41829062c41de7061a41da5ec8fa5b046bd93214a81fda2109042bccecfd86a040072c81e41fee071a41a14067d101721002dd4881074d4036dd541006b41de307607fac1c664419f1065345bd2b41d3907abc5d47b03943981d3f272fb69681677063081a70078d819a0223062980067bc5b41dbd0c1f630628418a50769418a91670ae265077cdc881aa772dd368ac1001dbb07fad4801a549c5cdc82d9368ac1864da2b057a42006a1bd9fe81b2a0069469dd07f9c8801fb314906e074c41f2707f8c1c3e074b41d2f16d0bd074dc690894032d5101078b832d086010699c1db523d13f062841d7d06216e43b852a047c99b42cd79019a4066f019019401a11a306a074a41eff07efc1c3a1690b9072ad1a0606a8c1d7907be01faf060e4680885936d4a81078a81a64 0x1064e01dfa1a11a31ae001982875075ec287306be550a1ac1ea573609dadfb07c41933568061a548018d3e93d41d354f601407a902870265084067d11c41881c27061a00078841bb6076cc4141901801df1063f41bfe076b5f8c2831481841b790619c1ba37b60778c1de1181d7106195ff4e6fd87ca52a041e6a001bb4221076c4021508010ba842804286b2603c1e7d079fc28311a406ee81f6e1af063dc1bf2076a5efc282d39d06dd4186306dfdec802a15041075b1be01e660b97218041a27068c41d79fed42190418a613217b52c1779b6c853a04006ea803b2a101fec854907fb295241b7c853a041e6d97ca52a041a7c0ec973805f9c006ea5b99ac46d81bbd001def48e34506ad41bec06f901f3c076fc03b2dd011a000ecb8606e3b1da8107cf40077ac1b6b241d7f078941ebb38a7b412ab542109046e321b552c10edb54804182e075b9da403b2e5011c1a2d963b52b045e03b258e01062fc1cf947c075c5cf98ac1a737310ec863805cb86e06fc00778c600dc985042834074e81f6e181a621c6d04075b81a700c1aa81b0060a1d8c3b2e5a010b9001be506ef41826076c06b400649c18bf727077ec00a0c01d360a707ff01d6a071dcf1c4079801a22170062e10add4681068f43b2d0a011ae0649018bc724077e001bb0a0b41d3310282b06ac4282907af4c73c0a406ba41d23))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x652e14e812380aa7b407b9c2b02ac1b2113a079bc2b42dc007ebc1bf507f076241e018b207fb802618d8107ac41ebd19ef190a1f41f2b06ba471fd00db757041de0081be422a4a107ed41d6c13c001e6506fc81bec181ebb06b9c51eb0c1eb506b9570a1ed2c01cc1d41e447ba07c4e207b8c1afd079add904e86dd3c01be7094c1ec04bc4d84b44b84d0006fc41e6414025d8c4107acc1ae30ecb948052fc1ee006be81eb806b9002e9d8011e70757b64c287707ec01d67130001e3407cc81be707400ecb9205ed110a1d41d81c81de50a19d6a019ff14036e95c1076f81db80a1892a428600636f3141fad30b0a0f01db0062e06f06c0907991fdca077a003fae501060d7ae3f56c106ee81e2600192b064941dff1b6001be706e06881c907d02066c1bbc780283e064a01dba001f2b06d067e5eb81c01fa807e98036e94c1073fc1ce1072fc61538c2836076a86d803f69541060d41de109cf83570001be306a7207ab205fc1a22067c1e846846f06881c71001f7c7aa07e901b03c96d53b042832076986c81cfb068067d19ac60a1a81eb673b1b50669188c1e3806ac06a1fcc1bb21b44be071f41ab41e006da01c3b07b886e0006f801f7a072f01cfa07e8819c19f366a6fd0617a81428690ec9648043b25860117a065fc19a196a421a041eb273f5ff070dc5fc1e341bc1a4071e41bae (cond (Nat.blt j 30) 0x428b60a006506fe818e80a0901de8078b81bba0a2c81eee51ffc60fec86804187dc86d52b041e60078801c67064f8186b06ca01eb00c1a7877f060903ee59201001f2c07ac19e49d40070c09fcf7fc7fd7fa0600638c1fff078a41e2f07b0a2fd7d01bf5060c81c626740a2c4c07cacb5720b642180419ba067abfb550a4106089ed8193b0a2dc2610c601b6c874a07fb484241d543109041affc84ed2b041b72b6c843a042d8c4201001e7507a95306ff4182f7a6063b45d01ef50028a206fa81b36069a9dc41efa7f7064c019327f6b4c873a042e59060106bf01b6e012062d41ff1077ec287f076d41ba706ff41be706d0b20788428a339fa887f907bf41a6776e079cdf994a83b2d92010c1dec0a1e01a7e069e81a22062f01eee76e06ca325b54ac176e0a9280079b8c06fd81e62063e018620670c7d818b01e30feb9480418f5061e4007fd25b294a817ed769001fea077d01bf60ab0eb94380418ab0c1de5063cc7c4183d94ca52a044001e737bf5e7ecfda9a043b250e01001e6406fd418028a41418a807f901dee4b900cb985041beb078dc1973071b9fbdfa01eeb076fc1b251eb079cc6fc18a57af0788dee01c28070a8182c0feb968041ae8061b81e70063a98eee729d281001e3e702841f41df00a1c9efc1e092c1e818b40c287c077a81de607f80193a5b14018f2078b82838 0x403260dc1001dec76a001deb7bf001deb00d7520040077a4029d4801001de700975240400778802594901001ef7225001de2623001de1007542004007bf56e400a1e51b40076f401d480810028e9601b7d06ac41f6314197d065cc18f7561079fc7c9fa11901f3506d941ab373a52d101dff0719c1bf1062a41f255b64e233dc9ea86a053912da86439041e3510193f76100ae028e6542065c0197a063d01e7c46107cc81b6206ac01b7a07d814f87bc1aae0f9192fc2c418a6060815b41c32077b092a106fb8307c88ce802b706de41f3f0a3941aad503e01d662c34be0708418a5101c63182c1ffd5b01c31077ac82a006fb432e1920107c80ce002b5075901b7707cf428e306aac753b64ba53a043081df82c1bea00acc3d018f7063cdcc81c2d5257fb6e35ae241be95770028230a3800261908106aa619294ec106ce81a60063f81bac57200abc1d3e068d41e3f0a3841bf709085eb01aa75b7070941b39079cc1f29727001eb80a1a4ab81dbe43d06f901bf6063b03bc1d3d068e01f2206dc01f36c94d53b041e2b0a2ed0c81aa107bb41aa300c9640043063c018ec72b07099fd1af169c3b6e520106bd54c12f9ac81ef300aa81c3d07bd01e28074e4707ef81fbca86d52b041ab3070ac2ea1920107bc018bc864d53b0769c84241725c9ed86a041aef5a0001ea2070d43943841e34)) (cond (Nat.blt j 32) 0x4d8ded81a6e061c00077a8eccf8429fd0669c306a8725fb56c1065e55c01f34063800077a019c1ac1bef062fc282d001de70a3d84a85843c818f50a1901e35072a0accec003e36a700f8819ac00f85a9803e0066c803bfedbfa7b0403bdedafe5b0403bb23e00eebb6be96c100ee3b63e96c100ed89dc03b5edbfa4b0403b32f100ec81cfa00ec41d2b00ec01d3200ebc1d6c00eb8de003adfeda5290403ab12f00eabfb68ca4100ea01e2100e9ffb69464100e97fb69064100e8caf003a2078c403a1feda21904037f07990037e07a98037d26a00df08ec037bfed540904037922200de3fb68424100ddbfb54424100dd3fb50424100dc83e4036f33700db8d98007480192d001cff2ea00dac3b71da01001ce90fba7680403670edc9380403650edc838040073d832a18e01001e3e0c96538040073d02ea10e01001e3c0c96528040073d02e98c201001e3b097520804033900feda504033700feda304033300edc960403312e600cc003b72181001ce1139001ce200fba8404007380036ea001001f2900fc98504007c9c03b26141001f25164001f266b5001f250e3001cb42e6001cba7f7001cb92a6001cb80eb00c80ad002ff00fed5304007fdc037294c1001ff70e8001ff60ed001ef900b98530400a2c403699541001ef900a764504007bdcee400a2b4ad4007284032a4c81001eed (cond (Nat.blt j 33) 0x16ed5ee07fe418dcac18b90a763607496e769ca81219740a05ed800a8b818bf6720a281bec1cac065a0007294ccd00c1a3f0e9260077f81aff063e4cf01f697e91400a8b080a1b0f081a3e07506e23f0a0d0282c065d58a98bc0381a610a8ac1beb0a1c598858c28a917a23e07eb4d062f10e95d81f27067ac60a1941cb71b9c9da84a0419350c1ff443c7ea3f7073e97d818f6465081b7a5e77f10a0c81973019c1fb9dac1af10058028a60c1cb41b60a188b068f82a282818b943757310286817723b3e31c806a0710a4a01df9122628626fa721090418f30a09ccb01f6306be4cb5da4cd80241a3c0a8988062dd0d55c41fbc0618802e94d010a1944f428a317423807e9c1f6f62c0097212041fee0ec921804efbb2fea2c1fecb8590727694a810620690650fa7bc6bc065e86b97f82820071e01af2066eccbc00829ff06efc286563616e2320a1c48ac1c7d064e5a9818418350a394ee8fb41fe90609c1f2f4730749c283b0029fe16d0a4901df3075f018419be06890d095a50b5b9418af6650a1c01cb400c16c0a48c1801a2307ecc18391350a1ec1f7f242a2f66406db5b91f9018fd141c41bf9a84d52b041ca80ae0628e10f54ac15e8c9ed84a057f4007ebc2a2b6606b5066d01c7107fe5f901b697e05e53b206ab41aa5065cc18a05e65fcc9ea84a0727b55281c9ea74a041921 0x42cc1a76199cc1afa0e473f0b107191ea83b6dd2016ba078b05c028f1007540204398680a842fc1bea0a2d05841fba076a8287007500d8645056e0ae1e88187f066d0d9192e1ca81006e8806bd42fc1da707db468c28e927e7bd664069f41c670a2941cf7670063c81cab0068828e80a1a818351681c1f6c17f0a1c819b31b906bd02f82ac9f41dea0ac06a819a819a466d7b90094321041bb5763062cae769d281b93d52b0418ee0cb9318041cf207ec01d3e14c65c8281560005f028e20a9909dc1810b428a4067069e81ffa06281a069d82982b481028760a19178c182f66206de999c32d0c601630439721a0418e90050a1ed9a028292740645c1a730a3175501a7707fdc187d5bd072e4373b073078c81b3309aa029819f377f01ff1bf0dbc19fb001881a7507fd4187b0dc7e6541a7166a31ff42902d5fedc88dbae7690a8107e001801a731750a2ec1fa7073a418e462a0922007d2069b81fbc069c9ef01ff20a8f09bc5c41d3806c0b20b3c9da53a04287d065b43b6e4e010638b6e5d42411ae57692c167f7bf067a88655028107de40299069b05b828b407e801ce2062f4c069a01e01fec0a8d81bf60a1f19b49a41d3e246101ed08c1ffe068730db9754906e7694a817ba7bb019e96241a650ef069a41fe926607ed418ff7f82c19e5062e1cb42a01951b836e14a01001cc1fe7)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x1067f42ab87e83340a3e03068e1f90192b0a0c8406ae019720fd0854e106ad83ec0281ffd0a7cc28270aaa41d1fa82dddfc0241da207ef028200a7d87cc28260aaa01fe606fa8286e43f06ff81e630fb1dfa402b6201fff06dadf942ab507fec29f10b60a0ac29f506ae42839076841fbb0a094282f5ff06ad52c18803eae17692c1fa42109041ab10bf0f697db42a05086e82c1001ffe0c1ffa0a7c01ab47fe07fd829ec0a0811ac1b7c0a198283a0b00b9778b9d852a041981824067007ad9078e41b2617d0f0083d019f3065a01d220a2d801c1ab10a0c48073cc6ac6cc28f90a8e819a61ea601b250ef0bc2ae06e8420759c1862060e41a3606789dd59c9ec0282776106aacf98183c0040bc06de8606ac028305c1f7c1c1d6e0a8e4ab47a41b240eb06fd828e01af076882ed7b5cf5ab91a0183d0a1901b7e0dd9e5ae10a81773062ec1ac1820065e9c3a80b90098419b20a3a81cfa003101cef501f791ac075fc28b30b8078d0798aa90c81aa93350a184282386a542a04183966d422068c4f9c008791206bfc28c1ba1002077d0b06aa8282a00789006bf439c2a3807dd46a0287b066f0183a0b41ab0a1d428f10a1cc183e06f84ffc18341712a610297b0b6069e49676081e4197e0c1a81c6f00490183207742d00e07dcc6982879066e87806a428ef0a1c4183c16f0eda768042978 (cond (Nat.blt j 36) 0x419b362d0ed964805ec25b6d4a810020f10a2a41981fa4068a819f90a3a59f80065076f81ff80a2a01c260a99882f31ac0a0f01bac0a2802ae207bcc2aee07da4283807e8c8bc2b2206bc11b0286c6b77fe1e6069c8292c7ae0a3d8707ef0e076c8ce43b6d4a010edb738041c11c3f6d44241731ba0b041c2e071c16dc19f4743b51b041a760a2edfd0008bb4699f0a0d81ba60aba01f636b36254fd7f77ef0a4d019f2068841d6e5640a2f002ec1a578283506e942879076dc1ff10ab9c1f62076e48a0283b00da54205344d1c1bfe06e981a6a069ac1ae84647ff067c04075b018210a2e84c8bdd58b23b69681069dc19fe96c854a05884040e682831101ba306b942ae307cf8a1bb0a485e8c2a3b0a08cba06841ba10a1d42ab707ba029330a4bc1c694f84676aedb7fd5b07b3f6e28100d1c6e028fe2c2abe1330a0d00361480100ed82504286c1b800ed7250540a0ac2a2106b9428270a7f4b885ec1b7b06ddc1dad0aac42abd1fe0aacc287946a0ae0f8126065a81bad873da2b041a617f70a4b02928065f41c244f1727063fda9c7db27b5da81065ac4f40141ffa4428280a7f81ae20a188afc282e0aac1fa819310a0e02836065a41cc1abc06de82876cb8fd5b065ee14e815f800c97340428eb00d0a0803f43801d7a00db5220402c28220a7e01abc0a0f0ae41b6e076907d42aa0 0x400c95fd0020a48c0181db40070a6bc01829b00050a6c401029b40030a6d40082b3f00287b32c26807e0a1d42a6b06f841b2f0613ce342977069cc19a00668423a7068c4296b060ec1aab0749c1d800a1e81f428743c1be60a3881bbe0a9a81b2e32b06f80c0a5d81a72065fe52e14a813028770a1bc2a6512a0ed952805e00d954304b00975460428aa0abe01ac29600ac8898d2bc19af0f31261e006f802b280ac981aaf07dcc183bb9d754a06e76152816f512f12d0a2b81961d368ac10a3c5d0f68ac1c9ed74a058e93fa5b21ce813360a5800081c82aef23c0a1a42a3f101bbb0a2dd2a04d828650a8ec3b01b2332006ed4286f0abc41da1066f01c630a59c193e6ec06cd419ab6e60a9bc6844a818400710abe88ec28680a8f8306ee828b64a70669c1bb20a1902a3a0fe0a1b82af00687e62340a4f8a80de8cd029660768000700a19c2a3d06c8428a10a1b42aef081bb90a2d41bb10620a18c2a390fd2fe060a419700630b20a4b58e4006f0a1882a380fd0a1c81de80a088bf4286606ec8286c0a2c82e41c302c4fc4881dbc97db52a042060ac1a7b5240609c19b5665001b42860244804f41dba0a8d83ec286a2fb0a1901bb0142966069883b650e0194db52a054c46c9db54a05ba000f4077b04e41db60690a0f02a380f80fc0a8c83dcbdc286006eb02ae607bdc28660aba01c78)) (cond (Nat.blt j 38) 0x54b400a9848f48f81b8310007006e981bba068a80067d84001d95db87429041ab00a5b400741a50690aae829360a4c252e1ca8122f0647380ade420a5ac1aae441ffe300dc87429041f740a4a54914d01aba001b42a382342350a5d83e950a01077f41ef2062a86b01f3c07cd01f360640a49c293153252206ae0006b0650690a8db725086417c1bad0ab9c6882ab30a9e8036e5d4107e848c4283c189802ab6070b019e9070c818a106e801ae91fc0a4b950e886c17aa00a5203043b93da2b041daf1bb070ad3f138c00653114fb13f1b2481d320b40018019df0640aacc19620658c2a740a8bc8ac8b003f694416c5ddc232588f81965066841967065e4b2680a0841fff07fad8b21b2952811029270c206ddc1ab107e8001cd07fc53dc2a6001e07dc0401d07ad01becdb87219052b4c06be4aa4b06fa589006c2922069f01febdc87219053c828f706aa1488006fa8032e4c81181a6306bd4721cc41be72428ff066bc06545c1be80aaa01db21bcb9fa76a04c06ac98841a652003f294c193ca52a041aaf0ecb938041a3e06bc03fb24e01c9eb86a05ca81be000fea730428f70669c0441daa1b006b90196206ee83ae18e0106cfc1b290feb93804038ecdfc01fea00fba53041da61b000f30192a0a3fc186b068dc19e5c9fa54a076e590a4100fda5304192906c836950864107be01db9 (cond (Nat.blt j 39) 0x166e0a8d889819f4061ba5f2952815c2874070ec19e706c888d94ac00b307cb8dd95ad65320a1072ea4edd0a81002bc2cc2c4297800742130428a30a6b5ff81ab107ae44078ac4f8307caff69c8641567077c81f400b00ab0a5d41c41dc1f15981b6b07d2f9107fc7ec19a906d808e401c036948c106f1fd07507ac96ed5b041e81b68002a02bc2a829710a9dc9cc19ac069b9256e5354ac107799c06aa87e81a3b1029a607ac81ae900a72130428340a0e01e6306607fd81ab706bfda5209040681dfb0a18000a10a70aa242ab77c1fbf0a9c89b89bfe950c6411e62a80a69429a107cb03078dd8b3f6950a410699d45c296a002881f7407db8296953a52107007d901ded001fc29828c506684032e58c13a90638418ec068e81e41a7f066882078cc9f81f721e206ebc0627fd5421904186206fc4007f07b0a0065f4197e0abb84063ac1b7c06ff01cc307706dd82a7e07dbc1fbd078c327e9da8107ea018e806bf8186006bd0007907707d065ec197c0818e926006ff81be4067fcc981be00abe86d42aea068d81a2006ea88b0297c583b07a81d6a001f01fc1dc1e01d81bbf0abe46d02aac501fb4065e8197b0a99c98c9901c502a848197c068f825084201db864290772190a41dc964290418e5c94da2b041a761e60c19f9076f820ab9019f70718018af070f01b250a4f104f41e4 0x1068c000eb082b3806ff0297c068d81a6b079d800eb0e60ea067a019e906c0cb841aa30708429e9069b3e950ca41069b000e60e30e80eb0abe0188b901e790832b106fe41c21070b41bfd07fe01d01f700779c1b780a09819e823706906cdc2b3d070f428a40b80039c89028a1067901e60003a03883a439838440a6ac2b200679019e5069a13e8180b881eab079dc1901c292240ad8c2ab12ad6cf0add0bbcbb419ea067f030a70ad0b257c06e842cccbc2235231066fc1b7626f003943802b02c41ba00b257b06bb81c740a5068e81fff7bc2f9070e01b75066003903881f3d0a1f15e81e3d0b01700789540038c3982f82fc19e1067881a650610aab8aa8aac1f380a0e450678c1aa50690042102041a41a81ac1c584f95314b806b8429bd231067bddf81c01c6764ba51a07f6944241001f3465d2a71829ec0a78829ba7390a20a988bc050c25d20a122e002fc2e82f02f81f3306784032e188152c070807eca942aa80668c19ee07490183f06af01f3606b06de08b324f54ac1066d42a4c9400b60bc6a40749028790668400b80ba0bd07cbcad81e6b065e1dc87f5b0ac802878070fc1e3306c982994a54bc1dfbdb86329053ec2a380a1841ee8002e82d02ec2e019b6066dc1a3a4ec48ad01e7d079a560ab982ae807007fc01bfb1f60acd42aa327f0a5f4d1842419ee07b9f25f54ac1))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x106d901dfb0a8849d41fc1aac0031233c4844a10c03c41e6e5a200cb7550428b806891e881b2306b9890abdca0e90b706d8829ff0048c498bc01e3207c9028a700c1201220a6f43b81e6b081eb3074dc1fe20a3c55fc1e3500af429b808bd029bc1c4142890d828b5182af45bf0e60a8b9dec0283f848060ec079a41ce587da52a055f02c28078b828a30081211c3f8406da8bc43df6d5086414320a2c420abc03881a3307cb01b1ad02a7c062d01a028bb572068b89f400fc0ff078b55e420a7855ad5b13a828a20a9ec1f2b0050f90fe0fb0f60e7079901e3c06d9c2a7e06ce9ca8842810a4e41f6f0a1f95a55b01e2967f6ed577067e82a79422072fc1fba07aac3cdb8c1802e428f70a7d41eeb00b8743054ec1cfe56e07a0030a69c0082ae6003c83d83e42ae1341b7d30807ce41c270abdc28bc07f988d01b7c062d81ea706fdc3ae58e010fb9638043067d01c2307c8c3b428a208fec192447907556906cf41bbb1000ef0f30f6141c24281f360a2e41b790b96308041f210a2801b79062c819f20a79c2af323006fcc1fe207a8c1f6b2b7081b3b37a06ecc1b7a071a41cc00eeb3c872a041ded071ec8fc00ef1463fa5f9068e81e741020a2d41f68077981b7506ea88f81c76735003b82ae50eda968041bfa066d9ccc28a506ea000ec0ef0c1a37079c4297d088cc1a7207a948ec1a22 (cond (Nat.blt j 42) 0x113d0aeb070a79960acc01d28074982a240addd7d4bd0407bc028b90a0ac2ae623912c0fec76805c901e6bc75ea4b041ef87700019da13813a0a78d30aea41d250a8857c81cfd10292f6e26610ae948d89a44a419311fe5e9066941ea506cec1d2177293cb72a04ac6dcb686c1004f018c4e4188bc829bc0a780da01a6f07da01efc0a8068f4d81bc02ab87f71a5f694a81065c65f6952810b180ad028bb66172a096f81d200a7f01cf863f066801ef40a4a828af07ba1cc807c4d89d49f1cc41ee76e76bc97db54a049a0013713479eb82a6107d8c1a6a0a6ecb29de8484bf83ec50a7e4408c801c6f4ed069d428ee2745f007b2705bb004d9c13307d882ab20a2069a5ba8ce81a64863a42b0428f00a0c018e972d12b07b8c06c4c4bc8282107807b884a8039a13012e7aa0a8f42b250cb9c2b57981ee10a3d81d37779273cb8ed5b04013112e1305c1f41a646e5075c41f3d2bf07e9c28e65e4067dc9b89d41ab456263a541a05ed09e25ee10a81074ac0501f6206f981a620a38c050812a12d12806dd83d81e734169c1cef07fa8707aec28be3c32448cba02069801e5b841dc1d41d2f57f0ab0130a2dc1ee25ef270066006126483d01e715a51428bc341ced381b741029e30828b607b857b89bc19401449448c4a914320f3079c169040a2ec1a277a506c981ae9302afa073b02dc84201 0x4bd01b37074c0194fc01f3616417e002bc69069869c2c741c2b270fb0a4a02b65065e4193e5b807cee0ae946811c8bc1d282fba72d51b0400ab07f1a417f17c1a01682c1ff693cb82a041ee137d0a4e8ac4b80b9c1b2606eb64e950a8107ce0aec1aa70b1bc2b2262c098210805ca9442812f5b72d51b06e0b546c1061622664cb7e54b041de383b742a05d0a946c1005d42a3c06ed8292507cc18b4af801710a017217478da8d9c90eda54805cf84d01db42f32f6074f31f69528118bc4be53e44edcea4f1d0a8106dc81ebc0a5901d380a9b9907de820a3f43001d3b7a75f92b8005bc1bc2a360a8d01d3227e7ba5fe07dc182e70028b826a7a50a8d401700a7d819a80669c1efc3f8005b81b160a7d500a8c42bef074cce07bfdbd0236d2f313b2f50669c1d3507be42a294751b77b24e2005b45a05ad53c2a300afb81d32341efe6f30a7d019020a2d539de89bf9bd1cccbac1d34005a05a81d81a859c5b0e0a8bc2bed074c52079e54301efd542a21b0428ef77b6f10afd41d36069e0032dd8813237b0359d31fb696810648c3b658e011d50a842c10d7d17b9bb1ce81b750ab9938c1f70db742190402ab278642ba1b05bd65b6d528106dc4016006013d0a68cae1dddbcc97285ef073e49d4eb42ba46e901f13f0a7a180a2ec1da20aba0a801fed074c17b84b8aec7b72d41b04013f)) (cond (Nat.blt j 44) 0x106bbc2bdffdb8c1bf706ee01af37e5077d210e886c10a4f001ba09106de42a3e0ae0a2f41f2a0b380be0293b66d067ac2a7c006d03806c86e42d0b17d07bfc1f2507b8d006de01ab60b08cea81da1075ecf0c2cbf0a4e857fc0796e006e7e232306ed4206fd02ab11028b8067a93e02a796632e3006c06cc2fc6e06c42ccf06ad4ea42c22382cbe0a4e447fb6bf7e106ed0a07b885f01f2407680032dd80107706c32173910cc81d7b77a07bf41d7907a06dd8293e0630640a9dc1fbb2e10cb7438059813d401ad1b50bc1b01c5e41f21075f4c06ac8e982bff2c2cbb0a4d9cdc032e180132f075e1ddc2a380a80c200184293a006c86ac906abce8c2bfc202cb80a4cc30aaa82a360a60add3fb28864106b901bec3b506eb419e773d32b006c0706dbc2a340a40a2bc19e12a70a9c801ac1ad1af182cbb0a4984c81aac0a8cc28ceaccc43b24c20117833207f881c660a09040a58c19e4741d7207ce01f36070e50d00258c0810e294c872a042bf2681fb80068c690192d06f841ab50738c01a50b21a70a8b81f81bd208cb05d01fbe07188293f07c801bb42690ada0b90bb81bbc07d812b81f2c002c0684699106e0a8b41f45b50182b67081f6107cfc5a428fe0a3c98b41de776f07cdc5fc00af1a31a51a00a8b01f01b50145b0f07fe8607bb81ee676b0828f106ec829610a4f43e01c60 (cond (Nat.blt j 45) 0x43ec29aa33033707da41b27070941b26068e81fa9066c81f75067b8018cb0018be8014ccc010ca000cca80082bab00d1e41ec1e90f3073d021c2c231700a2cc1ae907de87884c04bc2ae4003983cc7987a0790c1eb2aa07cc59d4036dd4c107cd819bc073c82c343bb076c81db0073d01bf406bd02aac0b3c01da80a5accd0183007ad01fa4330b75da4b041f770c1a30c9edb6a048d14a41b362fd06b95dac01e77f0068b41ae40a6dc00ee1e11e3147986066e0eb8a94406fc01aac075a0cc8206d3f207fc81ae7061ad1880107803b478878c61be2a40b2a81bef0a1e81901d67325331066dc1ced0a0dc036e1cc1069fc1ae42ff0aaf01aba06a9d0a81e28068ac00eb0be0ea1e01be0878441bc2a2066d41ceb0a5f84ccc84cbc1ced13d0759c29a607dc41829068882c81c600aa941c36075b419a21ae068a800c3a5390008de400e71be1b91bb0a9902d121a420ec070aae0efc1c331231419c2832121101a27081d62063d01bea6640a5d45fc01bf0e61bd1b81ba182ab70c1bbb1cef81c321220a98c2cd11a310198283112033a09e882930061e02cac7dd32b33412f06206fa598cbe001bc0e50a9882c86406883065142ab63bd070c4485fc05f8c8598801bd1b80e43c6841efb084c4293e501aba0a9842c41f3d7e62db9018200038c6f06d46cc30aad02c7911306ae42a600b0 0x1003087f41f760033c29b200378d070c00083e1d48183d0021f50698c00840021f707ea0030e0a3881e373230aae401051f808a24d0c19b7066d41af57a677b0b0f8ca0c8c2cc2b80083f81b3f0021f30c1c790062829b407e94bfc2c710aad40094076d001c3e424c7cc7b051f0))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
