import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,false)],[(2748,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004c425950201004844a8261cc201003e0260c820100498261c4201004a41950420100d00eca940402c0372a50100900dca900402003aea50100600dba92040101d0032ea5010000001bc107100cba920400a500eba850400a300eba830400a100dba8504007f00dba8304007d00dba8104007b00cba8104007900ba87704007700ba87504007500ba87304074032e998101b00cba6404064032e9881001b402ea19c1001ac02ea194100b00d9860040240326180100900c97640402002e1d80100600a8760040102b40261d90100000003c10aa009876204010032e958100000037c100cba540405402ea15c101300ba8550404402ea14c100b00c97540402802e1d50100800b87500401802a1d5010040750098754040000007f041c80261d48100000033c100ba84504006d009874604006b009874404006e00c654404006c00c654204006a00a654204006800a654004006600965440400640096542040062008654004006000765400404003a1cc8100e00e87300403002e1cc8100a00b8730040211009873404018f009873204010021d0d410000002bc100874300403401950d8100b0065434040100261c98100000007c10098724040100195090100000017c1006542204038020c84c100c007321104028014c84c1008005321104018010c85410040043213040000009f04010c8441 (cond (Nat.blt j 2) 0x432e9da01005a06e032ea5601006d832e9d601005906d032ea5201006c832e9d201006c032e99201004ec32e59201006b032e95201004dc32e552010021f2006e88ac261d5201008b83f995201008b03b595201008a83b195201008a0371952010089836d952010089032d9520100888369952010088032995201007f836595201007f032595201007e82e595201007e059c26195201007d85a021d95201003ec5ac32ea4e01006fc3d832e5ce01007883fa1ce01007803b21ce01006f83ae1ce01006f036e1ce01006e832e1ce01006e036a1ce01006d832a1ce01006d06f43a61ce01006c86ec3661ce01006c06e43261ce01004cc32e98e01002f832e58e01004a86cc261d8e01004b432e94e01002e032e54e01004f06b4261d4e010049c32e90e01006a4261d0e01003ec26190e01004c426150e01006a031950e010069829950e010069025950e01002a43e432ea4a01003dc32e98a010028832e58a01004985dc261d4a01003c432e90a01001f032e50a01005c4261d0a010038c26190a01003e426150a01005c031950a01005b825950a010038c32e8ca01004f0594261cca01002dc2618ca01003b42614ca01005901950ca01003b04f4261d4601002164004c44e8261cc601003902614c601004ec1950c601002c032e88601004dc19508601002fc4c0261d4201004b8261d0201 0x1228eb7321904037e226db7321904037c224ba7321904037adb53219040378ba53219040376127a953219040374d853219040372b853219040370a85321904036e1aef75321904036c1ace75321904036a1aad7532190403681a8c7532190403661a6b7532190403641a4a75321904036213e7653219040360fb4321904033eeb4321904033cba4321904033ab843219040338f743219040336e743219040334d743219040332b7432190403300f1764321904032e0f075432190400b5fecb7090400b5edcb7090400b3dcb87090402a4fba87090402a2eba87090402a0dba87090401bdfed75090401bbfeb75090401b9edb7509040278ba874090401bbfed73090401b9feb73090401b7edb73090401b507ddcb73090400b2b754209040176fe73209040174db7320904012ad753209040071fecb109040071edcb10904006fdcb7109040260ba8710904023eba8410904023cba8310904016ffe73109040130b75210904007a75421090402b6b8321090402b413cf7321090402b213ae7321090402b0138d7321090402ae136c7321090402ac134b7321090402aa0e476321090402a80e8753210904017d0feca9804017b0fdca980401790edca980401780feba980401760fdba980401740edba980401721e20fcba980401701e00ecba9804016e1be0dcba9804016c1bc0cba9680401ba)) (cond (Nat.blt j 4) 0x4023ffdcb74904023dedcb74904042efba874904042ceba874904042adba8749040235dcb8539040426eba8539040424dba853904027efe8653904027ced8653904027adb865390402783fcba8653904023dfe7643904023bfb764390403f6ba85439040238fd75439040236fb75439040234eb75439040232db75439040230ba754390402663eaba865290403e8ba864290403e6ba85429040228ba754290403e2edba8190401ebfecb7190401ebfdcb7190401e9edcb7190401e7dcb87190403b8fba87190403b6eba87190403b4dba87190401bdfecb4190403b0ba874190401b9fecb3190403acba85319040226d865319040224b8653190401e9e7643190401e8b7543190403a2eba82190403a0dba82190402b2fed72190402b0edc72190402aefeb72190402ac1a5dcb72190402aaeda72190402a8eca72190402a6eba72190402a4fe872190402a2ed872190402a0db8721904027e36aba87219040368ba8521904023eeb752190401e0b8652190401a5f7642190401a4f7542190401a2e7542190401a0d75421904017ec75421904017cb7542190403b8fed32190403b6feb32190403b4edb32190403b21b0da932190403b0fe832190403aefb832190403ac32aba832190403aa232fe732190403a8230fd732190403a622eed732190403a422cec732190403a222afb732190403a0 (cond (Nat.blt j 5) 0x1016d19661ca81016c99261ca81016c15261ca81017891a9ccb6c6c100eea1975c6c1016f9199ccb2c6c1014eaa1edc6c1014e2a16dc6c100eca196dc6c1014d2a0adc6c10119a9cadc6c101190eca5cadc6c1016c28cadc6c1016ba0cadc6c1016b14cadc6c1016a90cadc6c10149aa1ed06c100ff1d4ad06c1016910b1ccad06c101482a1ecc6c101680dfa4caa06c100cbe54a9c6c100cc650a9c6c1015e8de24ca9c6c1015e18ca9c6c1015d94ca9c6c1015d10ca9c6c100c8e54a906c100f824aa1c681015b8caa1c68100ef24a99468100eea4a98c68100ee24a94c68100eda4a90c681014c19661c681014b99261c681014b18e61c681014a94e61c681014a10e61c681014998a61c681014914a61c681014890a61c681014814d0ca61c681013b94a60c68100ca994e1c6c100ca194a1c6c1014b18ca1c6c1014a94ca1c6c1014a10ca1c6c1014998ca146c101490d914c9d06c1013cd488c995068100f8dcfadc28100e99ccb6c2c1013f0c86dc2c100e89ccac42c1013e0c86a02c1013890e61c28100bb994e1c2c100bb19461c2c1013c0c861c2c1013b8dd8c85d02c100ab9509c42c100ca94c9c42c100dc0c9d04281009bffb2e1e41009bfb72e1e4101183faea1e41010fbf6ea1e41010f3b6ea1e410099fb72d964100ad3b2a1964100ac90dbeea1964100ac10d3aea19641 0x1019f2a1edd2c1019eaa16dd2c1019e2a1ed52c1012965aa1d2810128e5aa15281019caea3dcec1013b2197b4ec1012c5d93acec1011e772f9cec1019aaea39cec101ab51cf2fa1ce8101aaf57a1ce81012a1d536cec10198aea35cec1011bea5b5cec1012ea1975cec1011cea535cec1019fd19f2f61ce81019f52e2a761ce81019ee5761ce81019e55361ce81012ba1972cec1011d1d532cec1017e1972e8e81019c69b21ce81019be9721ce81019b59721ce81019ad9321ce8101892a1adcec10188aa16dcec1011f2196dcec1017faa12dcec1017f2a1ad0ec1017eaa16d0ec1018f656e1ce81018ed96e1ce81018e592e1ce81018dd09656a1ce81018d596a1ce81018cd09652a1ce81018c592a1ce81018bd52a1ce8100ffe52a18e8100fd65aa14e8100fee52a14e8100fe652994e8100fbe5aa10e8100fc656a10e8100fae5a9d0e8100fb6569d0e8100f9e5a950e8100fa656950e81017e58899661ce81017dd8819261ce81017d57f95261ce8100fc9d53acac1012d9cfadca81011f2a7590a81010f26354ca81015c2532e8a8101692a12dcac100ffa196ccac100ebe5969cac100eb65929cac100ece52a1ca8100ec652a18a8100e9e5aa14a8100eb652a14a8100eae52994a8100e865a950a8100dfe5aa0ca8100e9652a0ca8100e8e5298ca8100de65a94ca8100dfe5294ca81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x767fb228101993a7f722810199b27faa2810199327b6a2810198367b2a281016df72ff9ec101ea2ea3f9ec1016c7b2ff5ec1016b72e3f5ec101e8aea3f5ec1016af2e3b5ec101dfaea3b5ec101df2ea3adec10169f72fa1ec1016972e36dec101687b2fddac1015f72ffb5a81015ef2ffa1a81015e72ff61a81015df2ff9da81015e772fa1ac1015df72f9dac1015cf2fb61a81015c72fb5da8101ca773a1da8101c9d5b72fa1da8101c976ba1da8101c8f2ba1da8101c855a72f61da8101bff2b61da8101bf72761da8101beee761da8101cd2ea3dd6c1016bba1bdd6c1016b361bdd6c1016aae1bdd6c1014e772f9d6c101caaea39d6c10169361b9d6c10168b21b9d6c101682e1b9d6c101681dbae1681014af2fb5d68101bef2ba1d68101be767a1d68101bdf5ba1d681015d321b6d6c10148f2e35d6c101bd2ea35d6c101486a5b5d6c1015b2e1b5d6c101baf1b61d68101ba65b61d6810159aa1b1d6c101aca5b2e96810158a1b2dd68101b865b21d681014f9b8aa1add6c101af69ae1d68101aee5ae1d68101ae53ae5aa1d68101aeaea3dd2c1015b3663ad2c1015b3263ad2c1015a3663a92c1012ff72f9d2c101ac2ea39d2c1015932636d2c101ab2ea35d2c101386a7619281012fea761528101be72b59528101bdeeb59528101bd72759528101bcee759528101bc52d6a7595281 (cond (Nat.blt j 8) 0x445a506b095320805acdfcd2061b5a8ae975cec12fb73e6478c07237bf7e10fedb680520feda980403b6a1c10fedb9805adc4a13c1cb56c90a9ff59b803ae9cc100eda77054e01a45a01983009432404afc9dd294ecc06fb06457063409653080418667285ad06971ac848c189cf8199cd01b06e6e535cec1b9d864a05160fbde4d47ee761528151b54014c40417e40e152ded6510906e9b5d6c120da6e7590a810b921080406f15201f81b26d252c747d04f8b060f5cd5bfd690a0604d944698600ed8730596293e72018bfa1c424100fe8750555252a34b5939cec10b801aa1167a0b7d65e73b057e96f9d0bc4ec00e76550406e91f0294915136445f818356f757c607b0250c820172c4f70094326058814f0ef993550a1c6c1643871b04c17c0943108048d8fe75a057a02c21939cec100900ed875053ec182c6ee5733ed935cec10fd8648042b59b032d90a01b65d73b0455f53b33bb61c4241642871b0403f80f00965328054b406b70fed86805d6a04a918035d4d411241220cb86480418206e2864d73b055982590ca01017893b03fb5d6010711332736f40942108052c805f7ecfedba0405f7dcfedba040762edfba9a040760ecfba9a04073edceba9a0405efdcbfe8b040676dc9fe8b0405e9ecbfd8b040670ed9fb8b040670ec9fb8b0405e1cbfed8a04066cc9fed8a040668 0x16ae4700c65328043298ca0127236cc6dba5a04e0c962180506f40064212059294ca810128c18766e700eba7505300edb77056c418304ce6b906389e91cb18a725b5cec138390f4d0062fdbc9464183f6324fe42200963260470da8c1811949a48c4d9432508601011f4182c09621080438c1d8cd8ba3ae18864142540d8d1ba6e73b0569806b1060a0a2c67241c82418ba77c6210bd3018b86eb3524f7060e1ec99dcfe55bc6a6e9b9d6c134e5a4ba5e73b04344032509012e854ff0f900062d9de17f42e403b6e8016ffc9dba6a0403ae98c100eda6705aa4182000edba20403b6e1c1eba64390418ad6e000eba55046060b1e9958c5f7276e1a81db8fe7b055dc1d19a53a42a3276e928116e939cec107a0a53b924801bcc5914b818a976b5f00ac0a57a12ae3200760c94328047e7276192811c2b54f3ad508641c9db54a076ff9d68156f06e06c0a142f07e3a907f0c921080727590a81019b99901f81ac014201ccd2c10d8dd0a906d81b5dddd84aa1ac36eb9d6c100e7535054c998028c07307ee43b060b99fd3f530fedb5804e45f3d356a07b22c17a24ae86cae5b5d6c14635eb4b77627266a97322fd2a71f92ef00d743504ff8f90190842011bf065320804c80198aa90ca1c2c11dde01831b54d73b0432d50a0101c9d0c8182567629f9465c72d5881cc9061d5dada9ae575cec1)) (cond (Nat.blt j 10) 0x400b33fc3f6353d81fc31084201a52b71b0713694a8100186d0c64328049c6da54a0491d1e0fd8fd02d42943a4b00186c061a802590c41009643604384b9f27695281543871b041b76979cec1064310804fb54c61c2c100c9624041f11bc8590c2810bf0034ab13aeda8719053a8d909d84b018216a601fc92bfb61d06417f500e7435044c58ac4f032a14e013683002150d41d85e74b0401950c017fac9d853a049b95eda87090772a1c6410680c96438051d529d19c324c8201541870b04c990428101f90cf5ef0cfdbf42d07edfb25ae152816761320fc0e80a864a853a052e44d02902a327699281127128a4b853a043f003b6994143a0f30a90aa03fae14e41eb8f75b04182862f01eedcb03fb726010fedc680418734e4062ddca018d6982981d5bf01917d049418802a5944136323b377c96d75b0729b5d6c1062813a59cd4fdfc9ee93640194c88169464e081a419d6d97b1fd41d8b440512fc18b2723060ed2061b9f99cb590a9c6c10c96428049f43b48381cd7a7f9d08641066ba5e74b04e94cdc32588201543870b058a90c28100a5422041bdf900eb8543906e179d2c17f76340086eb061881965283e8194842010ac37023ae1486415bdc6db85a041980112bc18a26f3060afae9c42415f843a5cbf1de43258ca013eb012e86d9fb57d807a00701b52fb4370cddc55406b86b6 (cond (Nat.blt j 11) 0x1003aa14e013ff3fd1a52bb11cdc2dc5a4dbc5a87cc03259101864b53b045880062bc18a90eb854b71b043fd4fc0064902e52cb276e0e8101be176f200b871307b6dc4241572081b0fd82a46d0bf9cb818a90018ff6afda8e75b04cfb136a0e8106280310c820172a001876063e4180590192917635ac419478818e216c1bf2f90e010c0a47750670073101058a0194c42010018bb7f5298f003b69cc17a16a900fea750403fadd4100edb710508922402dcc8417cafeb320904ec88a85eb3b0491fb28c6fb42d062e85856d59cc18ac00186b7ed544e418fe16b00eda7505a946d991b30b47418b66330ef30e9cebc036dccc100eb73105df71b6dd68100eb4350438002dd5141da7eb4b058ee169d0e816f2062c56b018a366a138060424c4d852a043f259201d85eb3b047a40063982ac2f86a0b892062ad0da8eb7b0403b6a1413d10747284b6179cec10618214edc6c106c44ee93d018a9854b73b04c97276152810a85520018380a007e77900fedb4044942f0aa018ea13707e0fedc480403fae141ebfed8a045d45959bc03ae1dc116617fc65d73b05bf59a41d402ea1441c6da85a076a39cec170187b1780065324041e8ac41e3b6a1d2410646c2b01831062d12b9efeb7109076a39d2c13aa4e4061e6952dcec1372535cec14f44ae24ed81e054b4426531a043250820145098c4281 0x1ed65319040062d98f529418b00710be3216eb0668402e1c48107f0ee00db87507276dda810ba7802dd95414b9060adbf49a00065a018af060068e418ff7a80f64a2061c0193713b060d82fc78c19a81f506113c0e07d3066dc18803f6e141dbfed8a042fc4d8e008653704a17547d062a0be46ac03f61cc100fd87506996dcec100fe8770418a0061f9c944c0890eac6cd0fc3f049568d5fc3727ca6d73b0404bf17a0e61a27f5425310a046d58c61c2c15610019f7066ac6ddda16800214c8c1edb871905be0da01a3d061f43d0bb800639818a0067d0506999de402194cc1064c43e1181ce86ab2761d2810ac0f12226fb001936061f418e3063b401d50c4106989dd4032194c106894032191810c8432804942000a874004183500ba713054902f91a818a57c18841607b47324f25741420180db85380404653f9061c05e80064b019294e80698802dd454133500b731504c7cfd0d3819231267f01fe202d1388f0018e6062d8182b0fc7f70a01a4065a46d803fb6d810fc0fd0a007e00edb8304187a130065e9be4029d4d41c6da75a059ec1a402a5c8416ec068e87f5c7ea72c72656e720098210804cb41abb69d0641fdb741905dec02a5d041067b51064d134e24b8272a35d6c150dc52cc32a19201c9da86a07136a0a81062c4299cf190a146c10984328043d8fa10d31b6a12810a7)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1002f4af9ca450018b606594192700edcb5048e082a16af43b061e5dad3ec2ecaf04062ac7cdc9c3f72520194ca82a040066bc3e1dcbaff70a81dceb72a043e00064f819204b3527063d9600e7635049e818727642b50019e5061fc1aa818d1e506a98196c7f5163092cd2c418f436750aa1bec3b89fc0063ec19e400c8651043f721601edc871904187b06a903f71520120781a801a3b062b1e8818e751b98183c00ca87104032a19012b6dceba6a0439818ec0fdc95806e994c64195ca73a05c01ec4ecf73add681776184067fdaf8b061d9e93fae1c641dceb85a040063b9e9c9a44063901a76064f1f944cc19204a34a5189ac18ab6293b1eb87109040063b019a27a5267dcae76b0418e17aa3ac061a01a73064e5f884c0021c85415e51018fc4a14f1dcaeb8b0418a60ca6428049f8d9ceac9cd8a49e40069bc19357be12c062d419f5edca8790589c4f028032e14e011a9864b73b041869dceb86a045a800649818e20f116d16c0619c3c07d019b9226071069a81968064c0195ee41aa61274b348a1a906af4183f7a144e8c7066b56e42b03ec031949013c31884201062e85cd6ace9e5b6dd6810e6c4d962a0436a192010fe268002063b11c43903004b5ff97d819a40a97340a80078c8ddb5f52640019a06604a8062cc1d0c90384412b26346e46a46c0a91e2062b4254c42013b913e (cond (Nat.blt j 14) 0x12bd063ddae52f41f00064c9bc81ae5064d9ed099c1f8ad419240680c6421804193b7194a41edc65390569418390a6532804193e32cedca6590519518c2e5dac187f7c8ec006a063f8b066bd4c9193b72a0241edca819041b2b6202f919f331063e018ee6a8328dcae73b071979cec164ca32a043fb1920100443d06c9819e8061b4ca54b418fb063dc19a80ae1a67b97bb3e76372ba1ac168032990810019ed068a4cc90063e001d5084100742170418f20ac76406bdc19b935ef0015084c17b543148032a1881503f721a01dc8e75b0487a800c85220430fdc52804187a07b0002dd0d414ea47264c853a0419b496c854a04be8183e01d1cb941af6066e01b4183d4e32f90019a9069cda9818e60a03240610fdc9680418e906d9c2610c6013018e0062f018b6067cd3a13909dc032a108196ca84a065b2a1681dc6e75b043f721201096421804ba83f719201dc8e73b05972e0e8164c832a0418a8001b3977106c9c1a647e10730ed2ee2a1565329ce815a6dcaeb7b05bf5cfe532dca81001934064c819ea062d41abe06af0031d94416019b90668419216c3f71d6010fec858057060a1ce003b721c11757c7ddadd3fc192a069b80325c8c106bf12066401a99064949dc9e76b04a1018b36429018a7060f5edc8eb7b05de25321ca812e2007bc182c0ca854804aa43061f58fd18c32a0ca01 0x1c95e74b0432e10e012380d9542807ae3dd2c1852b71b0767ae1681001bfe06a897a41bec5c37254e010dc95480418a75eb33206aa90c9c42c144193a2b56e4001aaa0ca8528041afd0688c1a2700a87450418ff7e7feb874905ca842b106b8019380d06e0529841a059bd2fc8001aa57e40075411041abdc9ea85a0727ae1681a87eb4b0614ad06c1feb4109040068b81bee069b81a7206ef01af6061cc5f0182306ee403fb700177600a8545053c41a7a000002f0418ba2a5068bc182200a874105ee40261480131b9837254a01281a740fec968055b21729ce81c9ea75a0418a80629837214a01a85eb4b07a9fed2c1dcfea8a040065ac1a20064f43ec2dcbb91069901a604a306ba03dc186516e18196137b07996ca75a041f3b729d2410a54e300a874307fadd0241069ec0068fd1f81ae5068ec1a76064f81ab527b72e00ca854041dc1a36067f832950a0107226f13276e9681c9db85a049a0ae099c0276228068e91e5dfdab5ca419fa062cd6843254ca010c95428059dd68c6841a6be743109050c61c2c14a10ca8438040066b01e4192d409c037f132706e0e20716420e77790a332b011c95881b3b067f4cf818a2001a61064ac1bad0074312041b6d1c50e44b606d096431807b7190a4153e00dca650530019f96f406b9c19387b613906dc819b7772062981ec032590015a9)) (cond (Nat.blt j 16) 0x13ae06799eabae3dcec10cb8328040067ac19a13abc9eb75a0418bc001ab406a881b7c063e48884c42d97c44ec197f001aa1062a146b006decccc183c7b206280b94599da8fb80150c9810ea0f80ed673068b4507743133bdcfeb9a07fa150e41b96e85b04006ab81a7c06dd8187b060dccb8584fa43983a59bc2d4b81d943294ca017b8173068fd1c018ee063c87ec1bbd0c1a2a36206393727f9ec14118d80ae3f51be306068d80069e41b73061e0183432b13e3e60e30e666c06dbded83e4032e1981068e0af1d85ea418ef06fd3ae950a41eba6429042c541253f10c18bf310fc8dcfba6a041a31003aad979cec1068bf73fada810373f9da81181a2c65ca73a040069b81ae42cc81ecc18290ab0a70fd06a901ba50a807a3794c206bb8192b73952f0b001df81b6706393ae950e411418b5dcafe7b050d15329ce81dcfba5a05402d539cec1c54e73b0773fad681400070d81aba62106bc41c24069901a819b73f10692a8781f43cc1f81c03725920100edc9005885b069e17062c9eba5a0436fe0dc94280442ec0680669c1ae0269001af406cd41a3b068fc4f819700601fd063809e8d9ee950c641581abe001ae200ec955041aae068f01b32241abc27526527700b73130418acfeb310907aa3edec1c54eb3b06953acec10dc54280773fa9681001aed063d418f1063bdbff27add281 (cond (Nat.blt j 17) 0x1065c9ea86a0727ae9a8100ec965048e160659419310bca65eb3b07197acec1dcfea6a041aad0019b54710a306f981aec06bc03d82107bc1a90f469c1a2f7f306b06c02e15086412e71a5068d4006ae42801aed06f9c19640f32d4f07e41f41aa9064d98c01fd972a0e81c6eb85a04583b729c2411a3064c458802a1c0c1064f01ba064cb73a0550a1c2c1066c025908201a32b70b044f0006ac01ae406ef8193b06ee81ae006595eb402e195411e2067d120dfb10450b85ec0071801b220669d18c1aaa06b881bbc064e41c2207080cdc3065bc6571409a818327ae1a81064d07b0006ce81b3e43b62f060d402dcc8c1066f018fc1782a6071dcea86a041a7a001aab06af41a28065a81964064e05d07e95b061e53294e812644277e5067b50d4816cdceb76a046f8192e001aec06ae818e16e90b106ed0193123a00c9651052068901966065815a372b9d6c1168260401bf806fd8186332d064cc1af2065f4843907664ca53a043af25b9d6c10dc642807b729c6410fec9480402a1c4c116942b001bfb06ac418b86e00098546048f0193d067ec29d9bdaf4edee950864196ca54a042e8190c82012ca7b6620066f8ad032a10a01769842b71b041b327ae1281001b7f06a94bb44e1dc8192a0b51a80aa001aa8062bdadc1fc1b7e06a901b262470b40666b5157dc5b4a842a469ffae1c2413f4 0x403b729c100eca83051f964b457206cad399b98187a06f841ce906fa4ab018a4071ec1aec067881a3b2a1c6416fb2a1c241070881830066f3b29c42416b93894b5542a71b0432e152010dca548042066b94b03d9206c840b85e73b072979cec11c02994cc106c9401f24e406a841a7f0618c3b8a0bc64a832a041aea0dca6480403ae9941caeb86a041aaf0b7015881afb6b6061a9d80406bdc037299010ebca6e73b0419a2007b45063b53fddf419a173bca8e73b04006da01bb4438069dc197f4fd141bac4b14b000543210419684b946c6b8187066a0965cb73a040372198106bbc006b981b64434065ed3e41a7300e754504186a071841ab2066a0e064b81bf05e6722064e32a3adec100ca87307b2a1d2413ba06687723f9ec106d8c193885cb73a0419e996cb75a040372150106ea83a1532dce817360f4430064f00ca8e75b06a171cec1066b41ba4001b6d06cdc1ab906dfc1a7206c941bff064b0197c383729ce010dca85804372a1a0100dca8404ecc18a8061d96c01a7400b75250402dd4d412ed066b0b901a6606df51e8193c3ab00a8533059d7297acec12ea0649a5b729681ca7eb4b044a8baf217acec1066ed2dc1b7a0fd964804187472606dad0801932001ae406dc81af8063fc3f82adc9c1e01a6b4a50ef7c1c7606ce01ae0066f5700a865504cec6f07bc1abb511c88))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4b89d95d8d0a4187f0dca5380548c37258e014750f96328054e42ad1dde065a90dd148da01bef6b2069e94d8006cdc1b21063b41ce406cd41a2b0b12c1a230ad071cc6e81a41a939c1fc18d0bd9a465c1cb00a51c1dc18e30689c9141da5070f4217226663d0aa46e3bd57b070067f41cc0076901c3c6680a4068981ac19ba7e06b04ba46c3ac06bd018b60dc621805a07c00c962205ec8006ccc1da206bf46d9f6650a306f982841a23236063a41ce006cc41a270ad067071a41a5db50b819419938c1ed0af69b9d6c100dca66043718ca0100eb75304186b072a018bb3c1bd00da6328041c2900eca750419f90a3071a4186742a31a9d3dc5fc8070a86c81a67061d72a39d2c173a00c96320519c3658ca013e5b2dd2814680ab064ef2979d2c133862a541a0401a9638071fc18b2071881af037c2c6bc37258a011677a1eca5439040372950116b07813b567067a4006c881d71634071ec18ae3faca6e75b0437298a01070f04ec36590a010096426043e590a0196cb85a041bc1fa5bf9d681064b419e13705d8a94c68142a531a050e037290a0117dca4e73b053d402990c41001b601c84a5752ed5e41b3206fc01cf006fa01bb24ed79bb418a119bd5bcdbe52a41b3638306ae419e54f6caeb75a0419aa0003b299416ea6e0502066e0d0fc289b83a52f10014d43fdb06ca8006ce41b3b (cond (Nat.blt j 20) 0x53d03c042fd2fa268dcafe8b05dd9aa08dc186653f070cc1ab853e095b9dd0196206edc9b4006f801b7d06cf41a79063ed5d94ed8fcbd81bb62f96a306484bd15c55ac006efc1b3e064a81d2106dc87dde06cf01a78069d94e97e17075bc1c3106ad95c866641419205a000ba87105db419f162f7737e556653b574063e54d15a50aa1c681cae864a041e804c1c2d081ab206ce01926073f41b6e069903a81901a3c0e6143069b95c5de94900064941cfc06db41a630e9063068ec39560a855dcc18b50a3001bb906f9d1075a41c2b06ac15b01a725345f206eac03b2a141635069bc1a770648c1cfa06dac1a610e7061068e438c1e81a3d1848c2069ac477743b068cd4d42b45eceb418f306d13606cf45072d95a4bb158c006f94bcf2bae1681062c4ba81fc18f176b533001bb5068e81be3069b94c17b81ba7069b01a682ddd10e14c82a818f006a095982b1580ba40633072c81b393ed2040608491c1c8006ecc1be1069b14b97b01ba562a069a8197a5ac060b0df01a2e64cb53a0418ad2ee4350a7067214f590adc6c15620dc8648058bdff773fae28142a651a07adbdd6c106bcaeb64a040070b54cc4a4ba2d939cec12e816b431001b3e069881a6806c9818f4073ac1b3c068c82e12068a82d01c7a436670781cb70720ae7c37298e0107d063a418790628c1c2800a86320402a14c81 0x43594ca016e16b37466b11c1808b6572dce8106e88193456206d996a2a1f2c6c1001c391371380698019fe7a8066d019ae6e80d65318041b7f072a81a716af53f0fed648059361ca81001bb206ec000000fc1061459841bf0703070d01d2e065941aab5e11e622b5af3306b96156a9001bae07894181c41b070cc19645e0072c46c9351fc14ec1a3a060f81d2d06aa81cb31b423b4bf0daa372ba1ec158cb889c8f41de6071a018ed274067cc187d064f48d81b656eb22f001bac0788d9070c41a38060f01cb12394bd79a3819625be072bc6c1149fb94e41d2b06aa1b00feca5055d4a149988ac19f1229fea874904990193a1c1b624ccac3b254a0122b062bdbaffa904241001cb5077f46b41cac070b01c7a071892b81ae7224221dcae74b041b3c063d89b41d7aea8f74b041ae1d9ea85a0657290e813000729c1cb000854340419eb77d6fd3e5301ae7341c3c001ba006fc41bb948e00fecb504c0709019355b1073f81a7b068ac1ca236512e066ac1979064fdacc02a18d41770778164067a16b8fc41af806da8688f88af12bc3b25920100dc962041b3622e068a8182e0fed9680418e10ec8528054988a803fb2141068dcbe81c700d953280419786720729add0c4241fb43109041c31e87fb4b0401803fb710100edca307fb2a1e41ecafe8b05aa95c1dd8196406ee49bc02271fa57b)) (cond (Nat.blt j 22) 0x10096424054e18e04f01c6696fd75a044fd5e06b0f981b2106bfd7941c2d202f94cf2a35cec14ffb6a1e41fedb70904eea5b6e0e81a64d73b0450eda628045001c32070b1d901dab52a070805ac1f019be06de1ed2972e0e815e0831b70b043fd2c58aa0c6810da6428044be9932cec1001c2607090186a0749dfe1cf81da52e236e3384a2141d82d82981e819ba6362a00a90aa082b49e81bd7d81a3e4600028367ae9681fea8719052bd7ccb80007684ec83b725a01fedb87904afcb84b897c10e81a3cfedb719058ae576dce810ed9548040071b41bfa7a87e000c7655041c72541bef6ad070f81e2406d8c18217332e2060956d57a41cf45f9070a5ffdfe41c6200eb87104b99ac003b2dcc100eb736041be80eca54804d070d003b1d90100ec87105efc0294c8810eca3280465ed00dba65041bec00edb73072b6dd681cadb73a041aab06ee57d80070fc1bb406af17d7b3f5da8106a94035d9541031976cec113a00edb33041b7306f8c036e9d41001be77737ab060ac1ce85cccd9dd98403fb6101569070956b01d2e7a657b0fed548059e5dcc1c2a060c4354c82014c1d2623e3dbb826fc7e85e201dbc1ce4201cc9da8e87b049181822132072ec1c2b06eb0193ed9ea86a04f9c1b6f0fed94806a0b2c6c126536a0a815ae5e501da41cbea85cb3b0403aa1cc10ea8548041a6406a5b8 (cond (Nat.blt j 23) 0x10da85280419293bf077841d66841b70b057941f17c7fb5d024106fa41c41a18aa10681a6db43a041f4007bf41d3d072a01cbf075adf801e2506e892accfc1dab33306cc819365b70f8071f018072213ba4f906ee0197806fb01da9fedb419053eb29f6d2c1001ca507be81cbc7bd06cbc1933076a0cc16d01d62078902983d41c79074e0d074f81be906f9c1be34f67ff00d75450403dd51410605a218d91d102972a36dec1655a43b654e01067b5ab41abd012ea552dc6c1067ac19f3062b56cc007684037254c133c63b67dd6c107e065a12c4bca5b6d0e81063dc3b658a01001d2e07bb81d22075f8037261417b006c8819263235a7077d41b7247b077dccc402e1d0c106aedfcffb6dd2412f8067a3fb6d5241076cc1d76336c96db5b072769d6813bfb69d2410658bb6d04241a87db4b0721f6d2c1c9da85a05ad03b21ca010619cbf01ba3ecfda8a0769fed2c1001c6a072840372dcc1074b12ea576dd2811e10c954380419f276dd681019c7b6fdd2c10ed952806576d0e81001e720098530041832009653705ddc187f37176bdca8749054af72a1c241073d8197547f113a41d69321d743109041870ca8d74b040072b41d2f00a953105dc41db8061dcbd92d72975cec116306c99aa00073b01c3d76f076d94d41d38060a46f01aef06bb41bf57396277b70da85480402a1508113f 0x7fb6d4e4107c7ef063bc3d018f506df41c3b1630739c1c8032a1981074e490819a0621072f01cb40f50f66fe071881874069e10ec0063cc1ef2074f002594c81009652205bcd9912b81ae7065841aeb4fb06ec76a3edec15e9976cec1c9fda6a043f255201001cea074e418ec13a072f81a41b7407ca8ddcd064b80255090106fa41cfd0689e54ac86c106dd37254864106c8ffb6c864142e0ec954805bc61536cac10e800d86550418a10e6952db1b07fb61c641fedb1090727b61a81068ec1d2a66a063fc0072f81f3312e07be81de107684da5fd81e3d06da0196c5ed302f9a06ef99a4a2002e1d1c1070841bf9075d818f306c841a6b071cc2067eccf419ab0608d7001cbc077d01d7f7f4076fc4b0a0bc608181c20075d41aa26e807e063d01e3906ed81ea5769ce810be06a00b73030419acfedb309053c95db3b041a44b9bf80072dc1f2c07bcc1bb7662076e8d881d7a7ef06d8419655e61270db7438041b41bf4331071a81a24067d018ec0747f06e2001f2a072d41d781250c2d51076e0d81fb41b3f0658d7901e32078d02dc1812b93bc19a100ba7430419ac0688818ee063a81bf27ee070001cb307ca01db633e075d9fac1b3d065857881e320b400dcb83041d6f075cc4881ca61bd00b85450402e150c17329b6d6c12003b6dd410b007f64197a4e4324060a01826077b01a22))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x7b7ee9a81001d3f074941d29065846bc1d3300dca83044b44b8a8c1d6c0eda648069b6cca81081b41930523201da3001d61639065ec2b48594c2810ca6218040076ac1f690f9064a81c381200819780fa46a0f857a5e6122001d3707da03e019290a607ce01e30068009652605c98192a67b47e738cadb86a04491cc41d7c2f34fc520077f04b04b4007d941da7074d01e6c064d81eb1070b81dc19781a4444e01e924b30edc948044ccf06ef41f730fb0f40749c2c84d9307a073f41c2706ff41ed4e425484201dcafb7b052079af2976cec106ab01c729f6c6c13210ea176cec1411d91811f01e277356fe001f3e06784192f06edc1c2d0ee0eda85804f06ca81bb806c90183e07885ca81be87336b694c852a0653294a81066eb2175cec1a52db1b05daa5bb696810fe9648040074941a01969074e419211260740649c1baf07d941ea206ffc5d41cf92c03b725010edc9580449e572e0e8106818284496572a0e81181ceb06fd41beb527edafb7b041e3a069f0186a0b6c6c1783b6a1a0162d06ca00073f41801961105b41cf10700ff0ee06fb419e50668c3b2572a0a81066f14881cbe069d861c078193f0095426041d2e063d83ec1bfa181c7c0fc0eb4f6952b71b0402e1c0c15a0627072e81a72069fbb6fdcec195db32a04197c0fa061e1c880073d41d7e601939074a402e54cc1 (cond (Nat.blt j 26) 0x1483b819ef076fc19a71ac066b41cab1fb075fc58c4a81e0c993cd69d5a83b7152016266e21a9c5db73a05ae9ccd9314ca811c00769c1fb8168065e428ce0760ea067ac1dbb0668c6a01cef1f7075ec3e86a41c775e120362300b853504ff0192606891eb41c01bc19e66aa634001da50e8067a41db90668469d6fc3e01c75302846983d01ca51f52e3146a4fe4289dd56872575cec172e6bc64c952a05ad03b719201001da10e4067941db5065f46883c0afc19a3070ac1fe12169c68c1a61953b71b056e83cc1c7007c072801ce81f0075d2576e0e81fed9539041a660819c5f40065fc1c27075c5e91c9c1a23068b45b03b6592014ea96db85a041a42b15dc007eac1d7a07613b0bd1ea075901d3c065b02908187067e0560325486010d95218043845ec1985a6532cca8106bc400b9066e81daa065c81978073981fde8859c5e85e40074fc1977071d419b9075a41d33079b81e6a1355f1174001fa50778c1d74074d81f80372ccc1134537074f41963065941d390b6066dc1da70a00a1065bc5d002550d811e207a88365086010e9421805ace536dce8100d943506536e0e81e94f73b057e40325510113c00d9531041d2a16a073953b70b041ae3ed5f73b065b2cca8154db32a043fa58a0196ed54a051e460643e14764bf063994861c2c10740965218041da965db32a054a01d7c 0x106dec3b250a01076881b2e001f25075bc4d04d4807ee01c7707ff0c0db8548041fab07b841ff9073818060904bc197c07d9c1bf4076d97068c01d34141a2e069f0f8ddd81ca80728018fe1a74ad06de03bc2881cea07683b6bdd6c176506cae53694e810ed942804006d081cf84a91760e9060b83ac9a81be06e77e6001e385a757a5a6078c800b9a8db75a041ee6073d4007bb01efc077901ff1072e107fc127074b01dae76e0064324041a25068075948cc1db77ea77d067a45881ef312a12b07fcbfb6e0e415e13403fb6d4107f99aa41bbf854db3b041bec53b0789c7073d01a200f4771078ac1b3c121069d050ae00dc967057ad5e198c3cb27b69a81077ecebfb3f69a81001dbc0769819e2071981ffc5e207fa41f37072d81cb022c076c13dd4a803729cc10bd0bc0b0001dba078ac8a81dae067804e434ec7b8073a96a15e81ca457994ca83a0429c07f0741e2323a00c964205d062fdfc52c81cbb18a6ef001db607f9c1eee078943e419fa077a88981daa177072d819b8066c81f33071801cb007fd82c9d5bc0a5283f41d38072a83f84d428c03ee1d410fe7ed22b0c95208051d86e1fb8014c8081065c43e41b2fed8fb7b042cc3cdfe0296a1f6c6c10b342e4f97a1852db1b05ce83b9932a0a810f14aa077eb1bb61681067b9b980085f87001e3b07ef41dac16d065f802dd8d41)) (cond (Nat.blt j 28) 0x17f1060f8182506f8cc078ad79c1d610649ca0ca6538049ac1d3e2eb06e88183207c8c1838064d1cb03290ca010668f2b619281ed6f75b0418f7061a41e23caed76a072bb59281fed71090590b5c6c101fc01962078a08bd6cc36e19201060a40068c8196407bbc1d747fa7e64f307abc25b52be001e7c078ac1e2927b2bb2ab074cc1d357f7062d41e6e2f00658c1e7656f07dbdf8018f3068c41eee075cdfe41bb7077e5f9418324f2078e41d3b074fcdc466b506bd4bb36bad92810da432806932d4e813372bd66200eb87404193b6a815fb818bb001e77078917988b870c1e6b001e76074d57941d39076a41cfba6cb75a0450da6538040079cc1e22074c97881cf8113a56b07ef2b6dda81daeb76a041df47b5270001e700768c1d2f077a41cf5073cc282c07de81cf921180de01ef83bd06ea54d01ee20759c1823064c56fd6f41db37ef501fbe073f45077cd6bc5fbb7edda815660ed642805864da73a043fc3f40079b01dfb064b56ec1cf1075fc9acf91ec0fa99cf6badd6813e71e500dca5304437b001df8074a01cf84713f9064a81b6a07fe41a3a064c0dc56ac1ca2070f07e1498b981aa807ac49a1e889f367add6811039cde6a32dd681068901b62076a81ba23ed074f81d3a1a572dd281001b66070e01ead00a7435065729d2810d954380403655101074e03650ca013e652a (cond (Nat.blt j 29) 0x106ed88079c03b6dd60107fa01975075b76dd0864100db71304197773a06a8419032e18e01ca8ed7b041bbb07985e94fa8dbc1f6a07cd01db9061d5d950b41e7f0ec6428049fca8c1867001ee0079bc1f7700b731104af81be0072c81f27075f819a062e075d9fc46c49c3fb6cc64107ed41db573500a5435041b3236dd6811ea5f55b3064ac29c187716e0a30a10a27e572606a26b57372164da53a06992dcec106d12a001e68077f01bb407f9c1dfa00cb875057d0282607594adc1cf1075dc1979075bc1d73078d41af70618c28b9061b81821069dddf019670649c1c81e3d0798418730eca86805bc09a03acde42810b84d00075d41977075c59c018671e4065a499c1fb8078fc007afc1fb3075d0197667e10bd17d01c78061d1900edca504bc12901df77262b73bc06fbc9841f2607ab01f7d076aca8c1d2d060c4a92536a0e81001eb267b075c5884606fb41df5db8710907ee1c424107b814981fb2edafb8b041e381222607a9b6dd68107a900078f0ab01f76074982729071f01c78078d8186823e17f0e1076076904a8182a0a4001a61065cc182907bf81da3001eab3c1e2e5ea06980197207bf41da2060a01be6078a1fd01861521079a01d6626f075901d6e064a8d1418f4116fff61c424100d8713041eb7061b89078a07001ea8075ac1d634fe079941e25068f4196f07be81d7f 0x72bb5d68107a841d73063880074981d241a60659803b6e14107bf01eb3db6531904b9c007adc1fef072bcc9c1eab079ac1cf7073cc1b717a46f807ac58c8488ae41efe061a19c58d45e01ef265db73a0594f6c6c1070c47d8007fb01af4067b01e687a16f55e66f6073f0007b855e81cef363ecfba6a041eef073c81ffa0619ddd428316ec0739803fb718133d4a3073bc283a0a1901eb5076ac1efa062bf67ae9a814204e52b4fdca719050c4be41e3f070ac1fe9061801d7995da83a04007eb81fb006bc401950c41062c128dda818aa7e46ee073f01cf4068b2e150c6411313b67bc0cceccbdea01cbf062e548879ccca54f2c6c12f3078e81c26001ea92f90f42ab2a956a264001e76060c81be806ea01f3906fd01bea07f901bfa073b01f610a09c1db407fec1dfc066a01ab67ea7ed241df0077a81baa07da41f65ba5d74b041f3e061a6e175d2c107db41f316333a606e9018fa7760963208041dae935c6c1854d71b04ca904281bad853a041f7c001dac06681d9c1da80054322040150c801766067f818a277207ab0029908812ac07daaeb615281ed8f75b042077e43065bcc33b001f6d061f41871064981873001df72ac241e69001ee9079e0ba01e2c06f901bea072f01f6907fdc1da627e076901da8079981e2a00cb7660419a5443b721a016230a0d41d7448f06080186f))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x4de81922061f42862062bcc0a3f428fb07fcc1fbd07d8c18f8068469073c828ad07bf8707dec1b2006bf0bfc3801afe773062d001cc804107cf84007210105ce41ca2063fdac92d81daa075901976daeb86a041f3a67906bd40062f418f137c06ac36bb21a8106adc00a0b01cec0a29c1ef8077b81d3207aa13981be87b706491cd41d3a00da864055b41f38a65cb3b05ae59c01de86ac67162efeca719051cf67b29a8133a2f407a8018c1c6c076e8282a001eed0a09c937f063dc18720a0dc18a436f07fc01b2f0689dfc0cdc187a0a1b81ea306f8c1bbd074ac1ba97b2074a59c5af9cc01d35063f5cc41d3796da85a04ae4facdc8656907fc418a1532cec106cbcdbc03659081067f0ce7fb21c641d6ec85a04007fa81d310a4801fa206bf41d2d071dc1e7f570068955b94e61068136336f00207ea88a819ff07b841d27001ee607ff8cd81eba07f9c1e2e0c1b26067f937e70a1941d24079e81d2606ee81d2206e81ecdfe81d2007af1c9c1ee007a6687286b52e8781d2e6828af073a18b81b2877ffb85319044984b0007b901fec07ff01e2c33407ae01fbd063881cbc0a1dc1ee8381f6706ba81ae65ab2e906bb81ae800dca8504187d07bc41f2a065f488c2b0035cc441259f1c8ffb4c4241dc871090418a70b1069901f39cafe86a0403fa19013640fca548041ef607ab597b5ce81 (cond (Nat.blt j 32) 0x107decdfd9d1f8c1c244a100fac1963062f828a3063c0f9c1d330a3b81f3f078d5ecd49367adda8107de4ded5bcdf59daa0b1c6c14bb001f360a1c0fa0f9003b2ddc100edc710767b1da8177c3761e794dc73a0402dcc14106fac407b8c007cc0f88ec8ef81dfe19de003b1cc810729c1be900b7101041ee0001f2d301f743bf58192d501cbf064c4ebc28283c1ce3064dc18b20a1dc18e43bb0749c28e207ccc1e29071d429300a0c10e09077a41eed064ac18ff061d13b51b5be818271aa6be07db8700ea732041dfa77300fec75043faa1a01da8ec7b06a3b1d6812f5001d210a2f01f2d0788d4f8ee41931062b02871062f8ed41ab1081dff7a16652f44ab36e00ee01930062ac2870062f4ed01afa6ef4782f307fbc1e747af2ff32000292863c064b81ef107bac1af96ee06abc1f356a364a852a041f65476079c88bc1ca01e465cb32a04790007dcc1f222c1ffd0648843b4241cb4064b018a70a1b018b93a4073f028256e8071b9239fc1ff3ae3f9ec1461077bc18f3da6e73b041baa064a41ee4072a148148400a0a01eff3b1181cb1064a418a40a1a418b63a16a906c941b7907da01f66081af52dfe53f90fc18f1064a01ee30729d3fd480007ba81df60649c3ec1dbc001f6e00cb864041cb800b86530403ac06c3a80cb8718041af9064b41f3e073b419a300283207be143aa3a6 0x10028a47250028b400d730504007de8fa800a7b989000a1fc1f780a280f3e807db0283b07f065d81cbe00543130428706ff101b7d06dec1bef065a41fbe6633ae7fb00d7313041f3c079902d8197d0679003b6cd41078c53944841e6d001f7407dc81972fec65390403b2d94107ed41b7007489aa81d6a0a4941f76079b169c1b3824f881f660a6b0286b0a5cc1e428ae0a1cc706d913881f24067801c38070e81e607f61f163e64ca63a0402994c413390ccfcff952a0ca813790028756f60a6b84a5ad8193e6a36681e0ecaf73b041c2d07cbddcc0079901e602ebecafb7b0449800a1c41f680a28819680758828fd07db81e6407ecc28630716f20a6a828a60a1acfe8fd82e8fa81972063b428b2063fc1bc1a81cfe641af2181b2c06cf9807cd01e60078f9b7707e207be81e01fafa65e73b04407ea01b3557eec8fb7b05a9367b21a814e93a83ac3a93323aa064dc184052c4f95b100286c3f53f106c0a285406bb4283e0658c194196d06a073d419c1fa8edb65390418e70a2b018f94b307eb429656ec0a69028650a3d4036dd80100cb760043fb5da01781fa64c18fb0096422049fec71090440a69dd941be507ca41f2106b85f981b317260ae0da8518041f7b0085211052b47f01ea9641cb7001f3a2cfb0ef01cf00659018bf0a29018f13e8081e327e672306ff01f6a0ad6b837d)) (cond (Nat.blt j 34) 0x1077cc29ae07ffc2c8290d06fbc28380620a207fbc297a076ad89c283e081fe107ef419f51c1db107fd4ff0b9c286211f892a45a81f6b06df41da1764002979076a819f81210a7f428f30a19429a9077c829ad07ff82c428cc06fb828fb06fb028370a107fb81f82a3a06080442d0688419ea538762b85d73b0529cb9403b2990100281e0a5d81da76230a0e82834067d43f829fa0a3c028620a6981def0a6a81ffb0ae241bebecfb86a04907d07fa959428f706f0758019b0071f842e4065acfdc1ff0076b3b3f6da81067bc1ee30699c616406ef76e994e410a0ec00a4bc1ddce6532e0e8194cb73a07b23f5ec107ae01fa207af81c76072c0efdcf8058282c00ec864041d41fe207207ee01ee607b8909fb27edec10a6ecfb76a041fe632895c872a05b2ba07a9c1d33228067ca53194a8107188ae0da47f9cc8007f9d1a4007fa1cd0007f9ccd8007f90fb8007f8c1d000a4b8032e5881001fe400ca96104007f800372d4c100292800cb95204007f8818ba00282a2f90028297af00282857a00282756500282600a86510400a09803dd9541002824065fc00a08cf9c00a089dc4007f9ccb4007f98182000283d00f76350400a1841931002860066b000a0fd4bc00a0f9eb0007fdddb000a290035cc8c10028a200743220400a2a1e8400a2a9e8400a2a44d000a2a19a400a29802dc8541 (cond (Nat.blt j 35) 0x1070e41a35387067d450a0d727b6da81067b01bec62b0a1b0a881ca854a210a047a6e8b5c6c1229003b82f828a213e2a243800953240419ab325324075f81b400a4d81a330ec3880a6d82878070cc287c578070e429e60bc0a0a44f01d7b078b4292e0a8d94f8197a068f01a25141c277fc42077d4210a3f028634254243b40a19c02a190810eda548050ac19e5068bc282d5f14344247fea5db83a050a400b80a0941e290a790283507cac1f2907c94ec08d1de4286ca85d73b059769ce813323300029af0a1c41c2c0a1d69975cec1570070c429260a8b81ff707fbc1feb06ffdfd1d88283b12814282710286800eda6404bb4ff01f7c06eb81db20da832804007fb0cd01ff41753fb33307690ba0ba8ba4007df419bb06eec1daf0a0ec2ec0068981bbe07e301ff80bf0af07ff04bc1d6e0a4855dc29290a1075c829ad064a01ae22f47f1caed86a042a24301caffed853907fb61c2410a0dc28660769c5068b01fe7076ac1e3b63dcec1181ffe066daeb60ca8121a530a042930002a01ff507ad419f106dcad854a07b6fddac11eb07fe419b1ba4d73b054b028eb002d02901ff1067ec1df50a6c028210a1a029ac0a3d82a201240a10a60a0e8f06fc436e4070841c750a0ac28644302e9082860069ec1c01a41fbf07ac41a24001bfa067d8ff50ac1ff60019f91220a7f828f40a19829aa 0x146b46a005e43d82ab20a6b829730a9cc296b0a2f41a705e1079a84a43e41d828622c2b828af00edc6605885db085a60a2d028ac6620a2a828b800ca860041c6e071d07ec80631b5368061d898460a1a8ac0aed1c5b65db83a04cf826c1a760718c1f2b068fc2fdf003d42862068a04bcd901efa0c2820063e0036dc4415bd5e12b2001d2c074d0af81cf243b005c829a7122069a41bc400fec640428a3086bc8ec296b0a0e95fdd0aa91d943e83ec28b55fa63b0a68029bd067f01e600a1f16481cb84c00699c1b42839095f828b0071b5d904805c01daf0a5883b42aa90a694296a0ee0e30a0bc1f39073f4407c9c186f1f91480a18c1e3907af5ec4aec1a39067cc006c0a0e03fc3bc5bc1a66076b828b30a5843b02aa80a690296900edc6204a0ec0e10a0b41f3707cd41cfb00d7101041f24061b0036c41c110283f0a6e01e3507ae41e3b0c1cbd0a7907d41abb7b30a0ed8dbae3f5ec1627001f330a0a41a6a07bec1a330b27ab2321eb0a2a81c6700ab4e8c03b6cdc1dbeb30a05fe802cc4041003d43942832068f029371650a4fc1bf40638840a7941c3200db861051b0282707cd428372a820cb01da5081a6407be41a2d0ad23d3428a407184007cd038c28300e0075f01cb40732793bb32a7a427001f0a0ac3c829345aa068e428a60a5c458829770a4f140a6f028a20a1f81c3f57e)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1064e56e81d38426530a04365082010029b20a6ec3c9e073bc6d829eb4f80779c2861079c418f1075ee56dd0e8177195cb43a041bef0029bc6c1be40e4079814e01abc06ad07f01cec068dc29ad53753952b6ae52052f530153f54c83fdca74904581b91d901c7d52301906f882a2707e9029ab73a060a767b2168153000297d5c1be0073b01ea64a36fc07df148dbcc00a7e828a106ab9606efc2a2407e843fc4b8fa8bc8287b76818297c07a943c0507dec4f00329d50173d6e07634a60ec542804e438ecfda5a04edc00739c28770a7d8287d0bd481bbb063fd6b928800f84439c4a4287606689e8029f50a1f0bb5d8cf941fea06aa46a429be0a68c1f3e07cd81a72ec9f75b04ad875230a980bf16a81aa55fa6760679b1935cec10a0c83b718a01063e845ac2d1a12a400a7c428780b806a94d1a50a5fc286e52e183fb18a015b23e02e800ca62205de9cf43069b0ac422f72000a1bc1bfb0a8f01c6d6212af67046447b671014a803fb71410a1a41bb10a5b81e77111e5ca15b10b01cfb469a54d73b0727b69681001e7406eb9685ea018f25ea07db000a1a429e80a1bcee02bc1a7c0eb101bad0a7c81f6f0ed17c0a6c4afd5f9cb019745a0066eb729c4241371065dcbe58c8207fb81ffa3f30a5a5e981e7200ed82072cc5e829af0a5d17b0182607fdc282546446e063b918818b5 (cond (Nat.blt j 38) 0x41bfe07fd0bdd9b83f2a1a010609403fb29c11baa3dd6c152a529002b3c1690abf42abf2829f40ace85bc4841a6b0a8c01a7d57812016a166074e01bfa0638028f4063841daa2028b607fc81ff0076c81de8069c81aef06ec02979441d3e2bd06a8baebdd6c1078cc2a66073ce532d4e8106bd819ae073d81e78078c0037250817266230648949a5b2d4e81066f018795e1864b72b0767ae1a81005802b350a7b41d251680fa069902a29069d95c43e429e21e8070072cc29fd06fe46c02a60079d41e7306bc5cec2069adfd828a307184193d5ec56456531ce1af9afc1e676e00059c3e41a630a8a01a7506f1251e70a7f06bc4d56d55c03e01bf8079d01af00a8fc1e72071a01d2013f0a7841cb20acd05842af50aadc26108601161074bc18b70a3ac1da113d074d5c818e17a9fc4282b14cea14edc2c1061a92a41da6065941d6462306b958901e383a5a6cb32a0436988601005895ac8ac2ae007b9c2a6e0a2fc2b2007cdc1ef100ba72306152dcac1062c81d2f0a3a5be8206ad430a29c1a01bef5e4079ac01bf075c8ab400acac2b2906af829e3069c4197f072f42a366a9079a41e235e2066001cfa0f90a6dc1ca8070f81941bee0a8d41cf61bd0a7c84e94f5ca8b9d3fced428680a0881d7e3bf36e141aa600854250419315e009bd81a3f075940078b8dca572cca8133c011f41c32 0x15a65b213a0b1070e81eb606cc86981db01c1a3107981ec02a7f07ff0c13b06a942a6a06adf67b1d68107fcc407fdc1ff5065e4cac036a158107ef01d436950a0167f206d47006956b84d82b41c3607ac96893ec1b2e0a9f41eb0074f88942a3a0a7fc8175073c019aa328066a02629065e81979071f819ac626017fdcf81d7f071f41aed0068d6b04d02ac1c3407ac01b2c0a9ec1eae0a7f461a40a39828e40a2e85e029ff0a7c5dd01d60008543104197707076f073c5898372a12015fc57d5a8075f15fb67b29681a54c73b04017e5a712f1300adac2a23074ed007caca1fe0a60a8cc1c2f06684193207aac1b277710828e116e560062a95f95ecc8403c91fd0a8c802dc40c10a2941dad17c5a512d0a4070b41ea906c942a25062c82a7007c944b81a780a8f41aaa065fc196d074d54f47905e41da30a7d82b690a8845d41f3b072e41f29069fc1afc068901da507685cd819b266e7ac070941ef7060c46ac6b8667306cf55e54da5b71d68167c94da52a07b71c4241a52c71b040075b888e14b2c6c122422653c005d55f8707c882b60127069c42a3606a8c49828bc07ff81a7806bd4cb0b8c1aa8074c02a6d07a881afe72f6670a4dc3075b01cfe0085321041ff1078e41fb7135066c0186f2ac314b8017357c141f2007ff02b3e0a2e81a7632a074b8490b841ea006bf1cb59942935)) (cond (Nat.blt j 40) 0x152b52d069e4bb14b029fb003881c6b0aac81ee51ba5e316b07b9c1b63196d98f88e86dc1de1601a62079c5f842a341ac079f45b01ab60a9ec1ae81780a9bc8886a18a18b02ba30a1eda8829f00a86bb0c29ec0a1dc28731a5072b41c7506398196e077fc19ae7a9a6cb43a04b076b98e58fc1a77003801c690aab8282b1a9125b69d6810a8c46dc5a41ab30a9e01ae55e01687e9066e419a2263feb4319041d29006d56f85982f41c6607b881b3e2351b2076f13068f41e6c7bc0a9a87f468c1bf60aaac28280aab42a2f1a7079e1816706ac42a7606b8c9f98ad6c8c0a8c5cc81e7c0a307589ab818a8246941d200a000cb750056d0d337221066dc4068c829fe4b7066dbfb21d24107bc07bc292172dc6810080a8b48c42a661b15ba1625ae0b9071882a2b1a3079d189c1e78074f82aa70a0901ebe06ce86b81db83c1a39079a1ee1cb81fdaa851a127a07c5b1334066d01df6073f1aad6e120759858c1aad0a9c81abf071b36979d2c1a5cb43a043694ca010028aa07fe81df81bc07da01b6ea87cb4b06a32dd2810a6f42868006a96cc4ec2c81c3b07adc1b3322a1a7076c48068c81e617b10aa801ffd0aa881eb50a8fc7c81cab0a890d13c06a982a6b06ae01d67096a9ddc1b818a206bcc1fbf07fe4183f070d4197b6a54ee568006a48a42a3e1f1072a81ce60a88c2aad06c88197c (cond (Nat.blt j 41) 0x45fc1ae90aab81afb2b60a3a81f7c0a2c818f42fe078c01e240a8e41971063ed89c18f20668ccf5ab01d7633ea6cb53a041b3333e67442a851a058a2146dc2c1638326510a058ec030286b070a4287106b1e85f12b10ad8a5b2d52816b9542b71b041f75007957b85d840aaf41ef0063ac1a36063b41b600a9841a2624286e071c01a05dc1ae10aa981af306d88306ce8bec197806885b801f720da853804da001c20aaec1eee063a42afb0a0e8286607090286c17506afc2aa41e35ec2ac72b3625fc6f8078981f720060a1946a41be51e217406af82aa306bc17ac5cc1c7306088cc02b3c0a7f82a2e06cd14d018e50a28ccdc1b3f063a592e14e81264068c801028631a706f8c7805c81abc0aa841aee5e91710a0fc283d07a9468430ace829fc0a2841b3d08182032e06cc94c81d39263062ec01bf17106aec2aa006bb430a0f81ea40829fb0a28019260a088283c1a05e81700aadc28ec067ec18ba07b901dc1b265792f7001c6f26a067e800601bd5e616e0a8dc3941c6e07ba81b66256e440a8e42074a01f340a2e82a2b6af07fc800c2a380a8d83901c6d0aad01ee71bc5e516d07ba41b65216e1980ec08f06e41de3681a6416e06ae02a7d06ba85e82a712241aa62a075d5f268066b419bc066b8282b07ce419bf066bc19b16ae066c1eae5b6152810a2806f81976067881db07fe 0x4e8c01fd6260610a1f828761ae1c29bf072b81f2a06e99fbc3d97e828a80a5f828700a2981ca80a018207ea8c6ef69edce841db86f876d07c881a203a0062c8e8c0142a78068f41801ee71829be072b41fb90adb019a41fc6251ad0abd01f27064881a6d07ca41ba55f90a1fc1c3d0a29c297d07f1ae06be02abd06ca87d0196e078fc1d6b079bdee42c0e9c03659101d9eb84a041cf376c066c036a10a010020a6e81ca90abc01f23063f9c07b8c1fb50a8a828b90a2d42a2e073ac1d7f559b8707b9419a701b0a1e81c3807b8828a00a4f87dc6a41af30aae01b256201a86160abbc1f2407ed01f2206e802a29063f57cc20a2e028b40a2c02a330a8c42a2d073a8a8da6e9062899953801d7e1819fb07ac828bc063f019a6078e81ab20aab81ee406ad53959a539cc677007d97fc69d7541f2306dfd7c9a0a1ec1b750a0fc287f07284293d0aeec1e46a01af20aadcbc8f06dcd207ffca6e80096524041ab31440648c18fcb86421904286536c00db7310401f21a406bb82ab306c817ec68c1a2e0678c2aa7067d400abc550a1c87c57e868828741b806fd029ad62f0a1e81c7c0741a306bb42ab206bfc7a41e28862b71b0418f73210ca8628042a3b063d18a5ab8cfcd94d818b2932dce81676002aed302ae507be018f344286e1ed5f617e0a1c06d01bf00a6a58ac1c2e0a1d81c78070))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x5c1f900b8533053854950b82aa8073ac1df3063955f94c968968d6d56901a2e060a419f5078c56a81bba5ab069841d569c193da6db54a040648ac28a10a1bd223d075840073a02b2307e806e018e20a280d8005d813e2b607b8401948401072e87ac1ce60acb47cc89c1ef80aba8d0aac47a01f7a3680a3f01bfe070896bc1aa10a580287c07eb8dfc29a806ec81a6106d801aae06dc1206b9c2a750a6f02aa96bf6bb06baee8f5c6c11b0069b1dac2a7a42a310a0404c4e81cb70738c2b2a1f02b20ab9c4d81a671e50709c28f906fec1bff5ac0a28c1ab30a1e41fab0a084df029a5068dc1b3d854d73b041b6cba5d71b06e975cac1078c9ec4d0a9bc29b606b94306cc81aed06de18a90c68106ac46a82a7400e0a5a01f2c1a31a40aad08690c28100a52100469d1882a710f000a5420040287ec8a828ea0a9942a630a8fd3941cba0a5f02b210a0b02af507f881f6c078c02abe07b901eee07bc01eec0a8ec1ab10a3907cc1cea2fd06d901db60a9a41ae406ad83a58ca0106b981cad6ac96ed75a053dcbeb6e94864107cbcdc032950e0167e00a532004296d2fb0a9e32bb61681bad843a07fb6106410020c19290020a5b001fe6271af0620a1dc1ee92029e05fb072bc2af607cac1fbb07ca41ba70a8c1fc020a1ec1ee36a2066c4292b063e5ee01fab07c8dfb81db976e0a2fc28bb3a7 (cond (Nat.blt j 44) 0x107d8c1b2b52c14af00074882b6907de9bd42b670690abb42b3d6231f207fc028b8763070e00071178073d41d2122e0680abb029b97c2abe4420a78c1fb9063ec1d693790a2e4293f06dec1bab079cc29f706cb81b260a69c18fe001c05dc1e2806dccbbc2b240c28b8079f01f6006ca14a76fadc2812b8001b81c05d41942ae90a6d9c073f82b655e73fb513d15ccf410c42abb0d3859254ca8116b075941b6f076dc29af001b81b41b0c1732290630ab9c29b4681cfc0ad8d794fe524f25364ac5714e143f42f1af0aae450818e64b30a6b829a60a6908ec1db64ee065dc18f65af075916d56cd6d018f907cf9ca52a52a0006d06c06b0620ab985c81cfb0ad801feb061e803729d412e90abf88e018cecc0371c4c10a6c570ad81788fd8f4ef56e4be00ed9620482255324a8426073b08e41f2a181b250096324041e695a896ca52a04a069c52e0032dc4c14be96cb73a0428b00018c1cf30ace96f0fc02ab00a694297d0a5e42977b852109041dac4e4065b56941d3a5ab5aa063bc1f342b547f47e0018c18580aaf029a93c5a01df92e007bac2af507bd4c2db9072829b34e756600edc92052d403fb250153e4731c8b583a8091f829730fa065a96a000607de542ab91844e45634a40aaac1cee0accc1fbe061b4ff03076a1cf0293a0a2a95fdcbd2dc28724b006ef694b5c6c14ac01d 0x106b841aa13429ff0ade82979ba6d73b057d02aeb0a8c820b1a418e606ca06b81e661ad06b882a3607a981ae306ed81b3f731002ac6c81d3b0ade17cc1e6306cecca8a9c1bf30c1bb51fb0a8d41bad1ac07acf1bb6968146c063f4007aac1b3e06cf01b3d002a98806bc1d380adfc1e6006ce0c9ca901e6423807ec01fb400cb856042b652c1a7b201eaf1c29f900edb96041fb462200dc957071535cec1081bec06e981b381f406cdc1ea6001ba917706ea3b3f6d681002846a01d310ade17e919018b8062e800a20a00addc2a2867a462b96d73b07b3f6e68147507eb01b270a7c17dc0064f41d756a36770acd4007c07d1a3074b02b7323926d2fb07cf82b300730abdc1d20308b01fa46ff46f0622c29ee52256606cb4a1828ea07fe01a7e077981aa0069c1db41ebc064981d740a4f9a8978c1bf81370eca648057f5c91ce16f32935cec17b042a530a043b290a01001e0317e1c60a7a45073fc1b82af20749c2b6c07fdc18a62f627322a068d9da15b89981ff10648429b92a52a84bf07fb5dd42ae4116e028ab4e796eca5a041b78070c01e7e4e9001d85f051029e70c98c1cfd06c0abc01d250ada81ff506290998bd01f3727106cb55801b88a15b01b5d9818ff481fef07fac29b72a64bd0ab883b2152010a2a13901b76070b81e7c4e7001cc5e81e2b06dd8bc82b270a2ec1e7f)) (cond (Nat.blt j 46) 0x10ace80082b62003802fc2d8acc2c6c1c1fa3144070c03063f81db50a6432804fd81e36002f82f4507e842d02bb40a7a4fd41fe1079dc182c002f040a4d89e81fa0073b01ce057400307dfc2c91c41e750800ba0bb3ef3f23f90aec400b00acd0ce0780ad41e71075a41ebf06da42bb00aeb9e1c29f70a48428ff06706d801ca70728c2a2b0a89c2ba466a0a08429a51ee0a4a4307b85acc1a6447b070fcc064b01eaf7eadb85219040079cc1b3306ee41daf06aac1bff063c418b3062f83b258a01071f01eb07a9dba5439046a7b3ee9681002d42d02cd80aee0ed98ac2a82b2e1ba0758c2ba80a0cc2baa079ac1b6333252310aa829f50a48c28ff664067a56a82a2500ca856051d4e8818eb5b852b081b2e06ed01e6c07da828e606b8018e71a41ad1b32400b30b20b15822a81b8075842ba60a4859882a233a14740aea028fd475071856a09fd8a42a02b2c0a0c4cc0ab42c6e07ae428e54624661fa065c400b20b10b0542bb53b35202a132f07dc81b3c076f06dc1d600ae9c2b640a70acac1dfa2429f81019705f45f3076a169d7b17dcee02a3a5f8068ec1b2c3f900eda9404ed52b0207acc1ead06ee41eef0a8857e58a0032d27f07dc1306ce81f3c1b5079981b6906ad41ab406ad81ae5002bc2b520a40aca09f8cb01f6f06ce42bb23b04fd077dc6062d09901b3e6251b4074f41e69 (cond (Nat.blt j 47) 0x132a510a049fc2ba042b425001b84b01981b7a077d11c11c91d006c1ac4b41944b01984ac18540690729ce0aac50b01f6d0b089a9152e47635224850758c1aad07cfc1caf0ca8638041ff252700c632404f068cc1bb5a62b71b0490100665c19c1841a44a019449d9450a01f690ae892cadb54a051aa936d4e810aff19f81a78063ccadc1ca1201ead06d905841efb071ad7f19b41ca466e5610eda428041c78a6db53a044e01c7d42a631a044e01f38863b71b044e02b7801b12159e1222f72e206a881f3406de01aa306a981a26071fc1bed94ca62a055940583fce794060643f981d070480ffc1f60069bcbd42bf500a6435049881b6942d07dcc1a23075d41d355360a9bc1ca16761d3e8ad9936d4e8196db53a05ccd1dc1ba74f2071bc1be8c6db53a041c7956094c632a0402465880f941829a483e83e01f20077b81bfa3f907ec01a6907ce8fa42a6a5b3edbf75b0429b706cdc02d50d412af077b84bc1d2e66e071e81beb4a606fa2536d4e810064c1fb400530021d05410030ae94008bb003c3bc20b1a01ea9075fc29fb0a29c1ff30a984183e5aa0a6bc0383bd00ee0c2a76550982c2d0af941d7c064b50b02b29067c01ff20a6b81d20071a90bc4b50dc1c3f073d001cac401cacc01c1d750062b20060a9a40201fb20070a59c018296a0050a5b4010296e0030a8a400c2ca8003 0x401420aa0a6f801820c5a41ec80a943a00607816926d00a0793c1cbb00a1cb96edb5a040202ab60080c2801972007077c801c1a81ba70060690e96438040102b7100413d5f80030addc01029f90030a7e80082d23001a41d81e01a81cc1c84e04e41bc1d0a0acc4197707ca01cb7111dc1cac0c1db4075d82c234730aaa95d026b24b04740abdc006906807507207113707713824347607c9c1cb6072ac3ae19201076c82c210aaa0181d8c2b2f075d11c5343107de05c12451e80781981d819c1b04d81dc1d44d41bc1c01a8707ed42ba80aec00150c5c154a871a042abd065c82ab907c8c1caf42e0adf81a354ab0a68c1a395770c2aa56ba00dba55050a829a64304310a5e81d7e47976a0a9e90edaf401310656aa2ab07aa436d90a010187c19c1bc1844c04bc1cab0b0990c0c981aa007dc52082b7a420068c41a350aa855cdaa0012f06606e5db06c060069784b81a01c01caa442ab442f069fc1fa60acdc2c25102aa00afe41da60a7e81c68076a81eb60abb41f26071d01cad072881ca8076902836073e82a764770fe4780c2b7376a0a0a81f3c))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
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
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
