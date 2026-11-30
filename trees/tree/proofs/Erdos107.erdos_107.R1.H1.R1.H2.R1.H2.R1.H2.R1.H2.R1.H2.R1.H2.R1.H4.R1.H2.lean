import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,false)],[(1144,false)],[(3567,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e40372d9c1004e802ea588101100d97640403c0325d90100d00b976404007b00c876004007900b876004007700a876204007500a87600400730b800987640400710b6009876204012600ba9520400b200987560400b000987540400fd00dcb430400fe00ba9460400ef00ba8470400ed00ba8450400eb00ba8430400ec00f87450400ea00e87450400e800d87450400e600d87430400e400c87430400e200b87450400e000b87430400be00b87410400bc00a87450400ba00a874304028035d904100800a764104018025d90410032400c60025400af000000f04021d9101002b0021d9041002a8021d5041002cc02d950c1002c402d95041002bc029950c1002b402995041002ac025950c1002a4025950410029c01d950410029002ea4c81001d402ea0cc100e0098736040074008743704007200874350400700087433040079006543504006900ba823040000001f040261c9010019c021d09c100194021d09410018c021d08c101e00ba8130407c021d04c1001a0019505c100198019504c10018401cc848101f007321004074018c850101b006321204064018c8401017005321404054014c8481013005321004044010c848100f0043210040000009f0402ea00c10000002bc100874030401c00c840810000002fc10c00000fc10000001fc1000006f040000005f04000013c1 0x402730cba93804026b0edc63804026f0ba96380401b61fb09876380402650edc5380402690ba95380401f5098753804013c09865380402630ba94380401aa1ef09876280401ed09875280401a61eb09876180401e9098751804013009865180402370ba93180401e309873180401e10987218040128098621804022d0cb321804022b0ba32180402290b932180402270c832180402250a8321804022309832180402210b732180401ff0a732180401fd09732180401fb08732180401f90c632180401f70b632180401f50a632180401f309632180401f10c532180401ef0b532180401ed09532180401eb06532180401e909432180401e708432180401e507432180401e306432180401e1054321804012a16f098760804016d098730804016b09872080401b90b321080401b709321080401b507321080401b306321080401b105321080401af04321080401aa00fedb50401aa00edcb10401a800dcba70401a600dcba50401a400dcba304017f00edc940401a000dcb9504017e00dcb9304017f00dba9404017d00cba9404017b00cba9204017900cba9004017200fed8504016f00edc8404016600eba8304016400dba8504016200dba8304016000cba8504013e00cba83040084004ec5a002ea6101004e402ea6041005840372ddc1004fc0372dcc1004cc02ea1dc1004c402ea1d41) (cond (Nat.blt j 3) 0x7fb6d024100e93fb61024100e8bfb5d0241002f76a5d024100de7f61d024100ddf721d024100dd7ee1d024100dcf6e1d024100dc4dbaea1d024100dd3fb6cc24100dcbfb60c24100dc3fb6c824100dbbfb60824100dbb72e0824100d8b6ea0824100da3fb50824100da372d0824100cf2ea10824100cf7e1d0824100cef61d0824100ce6e1d0824100cf3fb4c824100cd61d0c824100ce3fb6c424100cdbfb60424100cdb72e0424100ccbfb50424100cafe1d0424100ca761d0424100c9ee1d0424100c961d0c424100ca3fb484241003afdd8842410028dd948424100bf61d08424100bfc3b72a60100c8c3faea60100c843b6ea60100bfc3f2ea60100bf43b2ea60100bd43b729a0100bcc3b725a0100bdc3eea5a0100bd436ea5a0100bcc32ea5a0100bac3b721a0100ba43b71da01007983b25da010079032e5da0100788ba42ea5da01008c03b61da01008b83b21da01008b036e1da01008a832e1da01008a036a1da010089832a1da01008909a43661da010088899c3261da0100ac43b72560100ad43eea560100acc3aea560100ac436ea560100abc32ea560100a9c3b72160100a943b71960100aa42ea59601007c08d4261d9601009fc3b72520100a8c3eea520100a8432ea5201009fc2ea59201009dc3b715201009d43b724e01009e43eea4e01009dc3aea4e01009d436ea4e01 (cond (Nat.blt j 4) 0x1fedb4390404bafed84390404b0dba84390404b1fd874390404af4acba874390404b4dcb54390403fcd8754390403fab8754390404b2a9654390404b0d8654390404ae227d7654390404a6fedb82904047c4a6dcba8290404a4dcba7290404a2dcb97290401bbdca972904047cfedb42904047afeda429040478fed8429040478dcb842904046cdba8429040472fed74290401adda97429040469fe87429040467fd87429040465dc87429040463fb87429040461db8742904043f43cba874290403aed8754290403acb875429040464a965429040462d86542904043afedb329040438fed8329040438dcb832904042cdba8329040432fed732904016dda97329040426ba8732904042edcb6329040422ba86329040420ba853290401a5d7653290401a3b765329040422fed43290403f8ba843290403f9f8743290403f7d8743290403f5b8743290403fe17776543290403f6fedb8190403ec3f6dcba8190403f2fedb4190403f0fed84190403e93e6ba87419040338b8754190403ecdcb63190403e8fed43190403e1d8743190403e4fedb2190403e2fed82190403e2dcb82190403b6dba82190400f9da972190403b2ba872190403b8fed42190403b8dcb42190403acba842190403adf8742190403abd8742190403a9b8742190402f7d8642190403aafedb8090403a03aadcba8090403a6 0x405e5874b20b040325974a80b040323972a80b0405bf742830b0405bd743820b0405bb741820b0405b9743810b0405b7742810b04037f621740b040371631720b040335657430a04036d637520a040331657210a040369637210a0405a65aefedba890405a4fecba890404675aafedb9890405a8fedb84904057e5a8dcba8490405a4fedb7490405a2feda7490405a2dcba7490405a0dcb97490402b9dca974904057557afed8749040573fec8749040571578dcb874904056fdca874904056d56afba874904056b568eba8749040569566dba8749040567564cba874904056cdcba64904056adcb96490404b1566fed86490404af566dcb86490404ad53aeba86490404ab538dba86490404a9536cba864904053cfedb54904053cdcb95490404a2538fed85490404a0dca854904047e52cdba854904047e532fed754904047cdca754904047adba7549040478fd87549040476dc87549040474fb87549040472db875490404704fcba87549040528524dcb6549040526dca6549040524dba6549040522cba6549040520dc965490404feda965490404fcfd865490404fadc865490404f8db865490404f64e8ba865490404f426dfd765490404f226bdc765490404f0269ba765490404e8fedb8390404be4e8dcba839040221dca97390404e4dcb96390404e2dcb95390404b6ba865390404bc))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x72eb60ec101c8b2e760ec101c832df60ec101bfb2eb50ec101bf32e750ec101beb2db50ec101be32d750ec1011cdd9750ec101be1952e0ec101ba2a1ed0ec1011b5d96d0ec1011add96a0ec10109e5d2a0ec101bb9952a0ec101bb19529cec10118dd9690ec100ffe5ea14e8101b9995260ec1019c59661ce8101ade1d3b4ac101ad61d36cac101aeb2e360ac101ae32df60ac100fc6a5f60ac1010c5d9750ac1011a5d8f50ac101aa61d34cac101ac9952e0ac101a8aa1ed0ac101a82a1ad0ac101095d96d0ac1019fe1d2d0ac1019eaa0ed0ac1010e5d8ed0ac1019e61d2ccac100ee65d2a0ac101a81952a0ac100ed65cea0ac1019f19529cac100ec65ce90ac100ebe5ea10a81019d995260ac1018859661ca81017fd8e61ca81017f54e61ca8100f9d94dd0ac1019b0f95951ccac1018fe1d3486c100fedd8f486c101999952e06c1018e61d2d06c1018d2a0ad06c100ee5d96c86c1018ce1d2c86c1018baa2d0868100dc65d2a06c100dbe5cea06c100db65caa06c1018c5968c8681018c9952606c101895d0e086c1015cd90e086c1018a5d60c86810189d7fdd20c868100e8594dd06c101898dfd951c86c100df594dc86c1015a590dc86c100de595d0c68100ec58dd0c68100ebd8dd4868100dcd95d0868100ead8dd08681017ccdbd95cc8681017c549cc8681017bd7c9518c8681 0x101e92eb61da8101e8b2761da8101e82e761da8101dfaa761da8101df2eb21da8101deae721da8101de2a721da8100182acbad85b040060a32e7616c1001826cbda75a0407fde87fd4b0407fbc87fd4b0407f9b87fd4b0407fcedafb4b0407faed8fb4b0407f8ed7fb4b0407f1d87fb4b0407efa87fb4b0407f2edbf84b0407f0edaf84b0407eeedfb84a040529a97ed4b0407e5c87ed4b0407e3b87ed4b040732875ed4b0407ea865ed4b04052fc98db4b0407bbc87db4b0407b9a87db4b040728c75db4b040726a75db4b040724875db4b0407bcc65db4b0407baa65db4b0407b8965db4b0407b6865db4b0407b452d765db4b0404f9c98da4b0407accbad84b0407aacb9d84b0407a8cb7d84b0404e1a97d84b0407a4cb5d84b0406ecb75d84b0406eaa75d84b0407a2c65d84b0407a0b65d84b04077ea65d84b04077187dba4a04076f87db94a04076d87db84a04077665db74a040770cbda74a0406b8975cb4b040770965cb4b04076e865cb4b04076c965ca4b04076a65cba4a04076865cb74a04073b738a87ba4b0406aaa75b84b040762a65b84b040760965b84b04073e4b7765b84b04073172ea87b74b04073973a65ba94a04073865ba74a04073665b974a04067a46b975a84b040732965a84b0407304a9765a84b04072e965a74b040721874db3b04072a654db3b040724) (cond (Nat.blt j 8) 0x16e30076421042e590a016b300b9634047c2a5bb52c16f5243faa4e012b21ddb3610842410025d08601063ad40bd060a96bd4bc036108c12201fe1fc72a7226f02ae639742a064ea10a810b9653805aa43b6a4e013fa01f890bc3942d4dcdc8529c49c984e5a901eb51b002a608c17655f37690feca38043fb29a010feca9804fb11b90a0dc1bc8c6880be0e20ba6528042e994e010ba6518059949ed965c8681653982b0761c8424173801ced7a5cfd79db47b0fb09742080401d0c80157b4e1ca3d42b04799ae807375e573b5e35d9b598d8c57bf2a750ec1dca94390772a54e410b4ca9d76b05bddbcd2dd2ed9f43ccfa43fb21a010018bf062ebb7eea6810018bdecfba9a040062bbaebf62c10018b4edafb8b040062aaebfb22810018a8cbaed8b04076bcb9ed8b04076aca9ed8b040062a418a2baedc8a0405f5c9eda8a040763062a32e7722c100187c0629b2eb6e2c100187a062932eb6a2c10018a0edafb7b040061fbb6fe1ec100187cedaf87b040061ebb67e1ec100187acbad87b040061e32e761ec1001874edaf76b040061cbb7ee9a81001870edfb86a040061bbb7ea1a8101ee8186cedf876a0407b8baf876a0407b6dbe876a0407b4cae876a0407b2d9e876a040061932eb61ac1001862cb9d86b040061832eb5dac100183ecb9d76b0407a8060f32f61da8101e9b2b61da81 (cond (Nat.blt j 9) 0x1d8731090545cc82810b9731804cb8006685fd42855e4016a062dd2882b1485d02c1659842a042d94860100196a07e44fe93f09d01a4280199fc0eb02a00060f059418b23f9271212e53ed7dcd4212b53233b70b9753805ef06065a0f07c089c819c1f8191fb8ea82980163062c11edbe491b157b00d843304a9196610e81077074531740b040060d93d4bf52ccabcfcc02a610c15a4064f8e98e805963a81b058e610a810fea968042806a56f4072a0762685ac0a227e32c7a801cad0c4186c0fea768044e11c0fb13b97a83a10881bd7894a160b96308042e58c60172626407e0df90190842015732472007367260076311058b419230a8007621104db0db81aa58aa02c1006320104b0076431042e590e01964a82b04c59082810b5310806d721ce81b5c743a061cf486c1c74ed2b058e40564007431704b6314ad0b54108040061c93ad6b57f418f300b965604186f3b64764b845ae02e59460196a873a065aa10e81963a82b04da361cc82417a736b0b9541804653a0543208052b6552a0ec1a9ed76a043faa56010025d0c60196a743a0610f486c1a74ed2b0589407e946600a98330529dd2bb26b054210805db01954b82e5d0e01292a42d94c6011d8e5c8681315420a042d8c4201003a818374223818f853e3464018ec7747300b9621804b00b6534065aa10a81659743a059f00 0x42594c201096531804183a1f663ba42a058ee9ca817b2258edd0a812a10cb7538054dd0828107a42a810a05086a02c16ed061bc1b24f2dca81b72d81b040742a81b05d0aa02c10f50f9721a80b04258c420163a821a058edc8681638b74d82b04d8c32dd0e01019cd5fd4f4caa1028163a842a042f4258c8201011e49bd5ed4e610a81753842b05eb6a761d6810018ac7b70619418a74ab063903b6dda01062bd4883fb1da015277eb0e36f10628dbbc58c187f0fecb38043fb2d6010fecb68043fb2e6011af46f00eda85043e403b2a1c113b0f706900fea85046065bd7a8021cc9c1060e41827060944814ccc94f942a1d85ade592a0ec10076411042e59060100187e7791a7063d018634bf43b2b306a53d63907907a4019a75f700b963605ee8a4e62b40fec96805dd43b6a5a01069372099f98b8d882cc00668c3a4fad0fffa1086410e47f25fa12c1060b41825b3c972a04dc97f82d94c201537210a040063a9ccc2e594a010e4070006542104336d0609dfa6d72a4e813e20bc0e100197907c0636235690aa06600186f7f0178063954b83910b018ce1028c372e07a07b4c295ef9aaadb1d0e81071005d92b8d802c42a42bdef02b02f02ad9c00061b0b175063892b50a4a85852b6274313333e70b97518042e5d4a0140e729294dd086813b80a50b6510804bb51005310207610c8241)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x117d1c62039df254d908681001987a72d81b042ae4ee9ca817bf064b40061e05e02e9d0e010cb643804386d9360ac11780018f2474069c9db9be85001cc18f91838ddb5be58ea0828195ba63a042069bc00087203041ad2e514ff011b93881928063b02d0c07a014eca8c3b6e560137a27a67c00ba630041bc32d942010cb65180432d94e010edb6580402994c41b6d873a06db610e810e80c19018c18ea4644b8063f818e20aa95ba43a041bc04ba53027050eb0873c6e8794ea086814a910e4af95b743a04184254c4201002e9d02010ba7418056010062cd2de5ae9ce8196b743a05ccaa02c1a73d82b04452db69d281506416320a04006785a062f818bc954b73b06d9360ec14032d90601641a80b0400cb7418041fc32dd02011c19ed8f60ac1062912a25b2dce8100c96540432550601954b83b045062c8e01c85ab5d2a082814ae00872130656e9d28146c0954108040b74d83b041c52cd1bdbeda9d0c6082c143a820a041b41b25ae90e8100dcc02e9940133206298fa9d0ea0ac15996e10e81653a82b0596dd0e8165ba43a040210c941062c018742b800a4325050caa02c16833e006412d67a43a821a0407fe2ba0cb7518044f119425908601009651204259442010c965180725b612c10dc95180545d082810ac95cb73a04021080c1b73d82b05b8402ae4b400965340432594e01 0x10ecb768051c819724f85f6336241ae35ea060460071066a13d13f9be0fa8fb94edd0a810ecb538040068a819eb5bf15ba49fd79c408af57cdbd534fb06e0003fb2d0117d0019320689c19e85bc0edb968041a325796e54f127b5e37e15691fe069f0fbcfb418a732f2f17c2e03b2d960122d7c19f60cb62180432d8c601061796d08c42e8f308f802e5d1010b97418046fc19552e5ce8100742110419a41207640640770b94318041cdcc6082c1943a82b06db69ce817f000a954504b852a43b6a56010018792e5065274659821a06e5f60ac177702db610a816b37af212ececc32e5ce015627c4d3e1084241b6da42a04d90000b96520596e5ce81232b97d84b040067b018f700743270401d084c11e106bcd4b56ccbcc8fc0372d8013b23b000cb654041e83fb196010cb5418055dc373a821a0567660b5002e9c86015ac00a74350552e9ce810659860064312058643982b055a832e5920153b2ab0b972180407215a52e54f552373dfe821090418428418adb65d281da7e82b04319086012a1c6ed94a0650f60ac1062ec4cbeda9a044ec32e596013eb00b9aa5360ac1061c5965086810019375792b90cb63080401d8c0414f173a820a05cc6a02c17a10710dd0ea06c14f2071440054310804010c408154cb63a043150420100193c064883b252e9ce8100a7325040061f418fb47d) (cond (Nat.blt j 13) 0x12a2068b01d84b81c0781c6cd800069e18d52b5984d948f88b8e84032e59410616f42b07362ec060c81960064d93e819fc0b90fd06cbd20bb00752110559dd850c50ddf352952a41ed4f50d596e50e810e1067c001d4c8c153f232188b02e50860106531080650aa02c1317420a040068c1891ef8182a942a81b054ee50a8163b942a053067fc6b41eed7690a813be001a6a51885ee402a604c1068a97f98c8dc83f03f83ec18196604281b63d81b041874001a667252bb064bdb8c9fc19254e9067ac2a18bcccc1a2d417f588c8c81a275fb7b506084dbc1b6d57957763b972a041b70067e019b20621ac00c64340490f70cb6528043e0032d948106c659841a054dadb65ce81b6da72a041e5f81ecbe1c8424132506a3270aa0b974280429c187e0a80ab065880068f17e51c5894ca47cc029d49412211489c19fc5f03267f646c06e46e066d96d86b091fc0a70edb538057eed769ca813780cb5218040068ddad0197876263c069cd8d0ce0a5f446c2236203226f67a63602d30ecb638051ed19c197b521143b2e5a0106732246c0684681fb1c19b05681a6753a82b054ee5ca811b9257d0dc806af065cdcf51cc38c196d067cd79d8dc1a6e62f333146a01a2d73f5fb2fd63d36d2f15ef6f17a17ed00ba960045f8036e10c13e90bf01bb9ab0197073a634069ad8b0cc002e9d801 (cond (Nat.blt j 14) 0x41a682600ba753805d6a10a8109752080425d4860152a840a046069ec1a77639752a064ee94a810cb9638043b6e4e013f5001bff6ac3ec6ee66c521840b042fedb614a81019f53d41aa16756a93e93ad2a60630be54600b6535052a2db61d6810065312041830753841b04006aec19b6064e82959c9a90f91e00cb632043fb18e013419fe069e99b8e0b7068a04ace999d8a95af81af577832e060a01c4187400a9803045ac5b0b5eb383b69da0112300da97104fa419af065fc1975639840a058e604281639820a056a98c6602c15e932f061c418bf0629c4a41a67471643981b041d01d44dcde818f264b972a043f83e419b50fa943d81b040066a419b976d4402dd8c41067c95e01a6e6620edb638059d4ed42a83f8de56069cc1d998cddd9a5fec1867069f4a903c18fc2a55f5ddc2e0384b9c03b40e413f069b1981da9fe96f84069881a607f65a60790cb5438055c41c4b946adfbed769d28137001fdd6ecec4384199d9d5cc1a6963d0618c18e71ef0711262429418e5631621a80b04dd988ad7698a812e106a0edb548043901b7e063982981a01a2a36c43b972a051e43b6d0e010cb421806d3698a8102db61ca8106106236601bec19bf7a94e1066edaa4eed99ce9c8068635068fd8cd8ed9d5cf5fb4183900b9632040258c9c114ebd2cc9a4aa258aa06c196a872a0439802e59401 0x116673a842a05ffc006ccc1af46e873806dbdcc10d0498aa41d019b000db971043f1ba5ebcdadfc4e9c18a10ea6fb3fd063b50ec1947943c07983c47905b018ca12d17517f13b1665b53af0eb665376659742a041ab606b98193e643972b041875065c49dc6d8fe468192e9ca8143ba72a0652e9ca8117600cb9440432e50e011750cb4318041f00068d1c69389bc90c86f19f06f5e981a6a060d15a81a6406ba9af9cb81b6572642a0fc27f3f47344647e8061e018e443a0f81b917b12700ba950046c4bfc595ba73a0478e54ea0ac100a7327045d81aba26c001a2f6ed42d0f31222fb06b95ae50d46d03b6e5201586d99d86dcfb9f881872062f81a7c1ab5fe653d82b046850081a7f17e17f17301ba90a9413a0eb6b83ec6fe4227e0062f0186c643a82b04186507795ba64a04fd832550e010954308042550c601c9ed65a05a819883fb24e010649c506aa50d88428193cb62a06d8b606c100193723d09542180552e9ca810018ae06189af0ff0ef83883c461a717b172069b17b85941ab46a842441ec81a761790064302044cc7cd9dc192b96ba74a0418fe1ae172636001af06b93f91a21a445db41a317fb531068adab4af01ab16a56ed3f1062bdeed9661028106fa819ae13c5ea23c420069a05fc5e803ddac1a2f7f96ab52306abda8dadcee5be50a52ded9760ec14018ac7b8))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4d8ee90842412257690a811939d8e7ed08424100196b7674a700cb9600419ec481b680b92c5e019f25344fe061981864963a42b058d41b2f95d872a04cf03254860100bac5530fda4219040071c81af21260c953180449cba254e90ac152cfda42090402019e806cf9cf1df81b3c4a47767680af1e006ebd6aa5aa1d681060a432e9da0106efc186006bdae9f616c1dba4329065a9d4e81965a43b04b801ae801cd41b6706cb4182b7e943772106ab418790ad067a5a2210e15bd57d13b06bc459c6bc9b41c2c581ae740680b3a0440254c8c1143e890cb931806e4f60ac1b9d843a04193d264001b6773043206ca1bf151fc5780bc1361620a806790b17b441ae21aa0709c630700a742504192106095dc52849998bc18b52ab3a02ad3bb539821a054e5c8681063945bc006d8dcb10b81b246f8447e15d018fe0b813213e0a4067807177341abe1a60708ee57612c11d4e5d0a812a7570060801b3c7be06a88186e5b206b9859973b6319820a04c6508281064d2e5360ac1001b3d1c1ab806bf9bc8b0b212c1387ba069f8186857e1ee07e6fa572329726428768063f018282ac2af06bc032e54e01219840a06e761d6810cb921804ab2e7614a8106d07706e07001ed01a78061881e019b406be1bb050ac126132b97d83b041a7f7f56ff4211eb56706cc418635a706aec8ddbcd96e9ce81 (cond (Nat.blt j 17) 0x54e90828195cba4a076e90864100df41ba00a606ef81a3406b99ee91864ee10a81dca8419072a3612c1065073b403b61141537410a0419fd00db413061cad06c1069bde941a31bad875a06e8b506c10cba538054e884281001b6006006ba0183806ee1eb8e1418e458d2fd2fe2ff18df41ab2081b7437120196e003066c41ae7060dce94198853352d4b965d842a04a01eac036a1cc106b9018342f9c9da86a041aad7b1066b41d41bad0688d3ac32994e0106ec8867893c872a041b6d37f0965218059761ca81a65b42b043b594e014ab00a06cd059818ee06bb1ea9189eb81a2006af0182c06fd5e8965c48d6f018b80669942c1b81a7206eb003721cc196c875a065b61d681068943b658e0145f36d7540c9530804bcc366d963b42b05906d99a37403b6d0824153237f06d90dc914d8493e0006cac4f418e506b8c18af070c819af064fc584da04fc006ca81901a2406de87f1798306ae01ab07801d4c8412018ad0638c19ad064f41ae113f36613d01b1a8062068881b781fa5e406ff5da01a320e906de819f07b87ec00b8755041a37ca8d85b072a36d2c196a853a041870853b42b04007289c067f01b721f45be06fd5dc12c0b067d838c1aaa7fa06f8c1b220698001d4c9412f9133c9d875a05400da871041971775062e43b83f69da0142c06ad8d33b2c3b654e0114dc01b35 0x1a74db2b046001c01d63060cce895e41afb074e8e900150c4813a00fe06db018bc072943e55c8bf41c3606ab15d02ac1aee3c19b6064981a2279db01d3b720a74b82b04015084011730ab95ca74a04710eb8ebd8e9c86810679b29f60ac1012841a7c06991d0ae02c15270db7438040223721b80b054d9491976dca810a50140f206ac81e43b0dd01bb0377060981c2a06a815a01fe9b61d68106edc2dc1b3f062bc1c780ec3f41c1ae1a6b875a05fd819f4401cab421b80b058e9d0a813a8a74b80b0499cfe41caa5a907c52f65db42a041f8006ea41abf072c8510036a10c13a41c3b698e010784e33f5067f40072bee108424106af439c1bff069d419819f157bed42109041d6d0b3ca8d42b04fe8fc4de01d196a10a8165a872a041d029402e1c9410cba6380419e9375821b40b0400bf06fd5fcc1a7f0660b936253906bdc032e4c8106ae8d881ab206ad01b2c061f01c650b906fd81a6c53406b06bf81bfc06098037218c1070f81aa106edced24f2e8a8193a872a04bf772a086416ee43f5418f0341a6c2e4e9d0a8136393c742a0729f612c193ca72a069cae06c1065b41aa5c7db84a07ee1c8641842b10b052b01a28167a72db1b040066c019ac06a813c938019680625ee742b81b0404330ae06bf0186c070d42a41b747e246e9f612c1494e9d0a814ae8b606c10688ddf425508201)) (cond (Nat.blt j 19) 0x1103981e402dd09414f90ca7438042801ec1e804750a50bc081c6c4690bd0be021d4842412ea0a20ff62c0a5005bc1bbd064b41cf616a070d499cab875329041b6006cbae9d4ca4100a8753041b62072901afa42a0636ee3f0753820b041aada73b82b05d4e042c106b84187d3ec5e306d941ba13ee3eb5bd368065fd9f4021d4cc15be0f5075b41afa228ba5d84b042ec3b02f0d071843b42b02f40073bc1c2c23e16606ed01924073b4584187a5ba365071f81af406c987d03b41b3c1603e93e83ea3eb5e00098636041c2306d841bf3dca832904299a06bd803b6e1012235bbdba732904394036e1cc163b872a042803941b3200a85300454620720b30be069a41e9c86102c1ba7d42b054e9c8681001d76780150c08113a06ea018f8073844d4186e071c81ae85b00e706bc36e9d0a4106b954e9d068153a421a0483ea1c0208414106088182463b821a04853a410a072e3b4ac11ee93486c106ae00131069d41a71765186a02a8013006ad14c6082c100a7430041a6e0cba43806e9360ac1001b4183f12b06bac2c8494eb96941b273b03af3ad06bfc1b210718c1ab95a10b86c1b79063a41cb2681d71075bf72a10a41301a7a065c2e1c842415231be06110ef12c94c5c82c173c320dca82090407b4073b58ea106813040a563a741a06106c82c1101a61001aa4778366067b329f6cac1 (cond (Nat.blt j 20) 0x4589ba6e148424106af08078e45062980064ec1ba5064dd6ac5c46c41bb5073a41b3f064bc02a5d441063918981926dca740904d0628c1ab70678432988601348c18e9d4a81852b40b043929b614a81006a81ce206ce01b6a07595bf032e98a010e900a6321042ed1803c80062ed7ece99006fccb1a7072fc1b35063f4193106df45a01bf5065941d2e1a206f9c1ca152c93a852a043dc3b8206dd818ac07585bd9584e066f03c00071fc1bf1064bc1b791a0072f41b3306f94192b16557f23a14d93a752a0729f6d2c1875b42b0419b4019d41a3d066ce14ad06c1a75b42b041d48420101dfc19eb066941b6d0018b017c06cf0506fa0192606dc81cb406ca81de20736fe3ff5f606de0ff97c84a419b26b2077801b7006fa8193a0748c206db01a3e067a81aec067881d14955d90bc8c42d028dab01ec40790e6001d7417b06cec406f9c192506dc41cb306ca41de10726fd007542704b1293fc076f81db507d06fa01938074845d418ae5ee3795f01270628019a2069f9bb1ba81db777c0a30a60ba0ca7538050b02810b42841a65005e01be6064d81cff173076cc1c68062b01cb006c997b84941c3e06ce04f8c4cd2d0dbe1d4ca4106db41b6906d9c19ad06e066bd6e5be5ba44a4fe8fe4fecff02dd7c41c3534f8753109041bae07006ad81ab806bc10a5ea885a6069e9ad1d0ee0ac1 0x41bb1065e47fc32e99201078a42f032e9460100a75120418a80bd7e6073c01b74069dae9f60ec1072c4e801bbf0758c4d9e8470065315051dd48d468c8281751820b041ba006cf00290c481ba3d82b04f007e43b4192d6710cba65804193806fb84074c01ba665a431a04187b13e06b8d1943b01cf765a421a041ba20019291f5074b41ba366b06ed4196b0718c68819b3077e81d7c1f007e07184197f06fad506e9d9b47c44d47cc029d4c810a75318041cb117800a63230419b6e950a410ab17006bec1aaf0689d2a5d4a102c1752841b041e3500ca845049bad853a0432e8c6010d1fc18a81772908641015ccc694828106cbc8018e908681141abd180531840b054e10868147706ae98e948681ba5d42b04006ee41a85f81ca7073fc1929125075881ba5064dc036614c11519431d4c601098531805cc9ac018e4067c31f6e16811a10161bc073d01b6a064c81941c28065981bb217d06ec01c2a065e81d631b7063c18c81b7c06124191cb018e206eb0196217c5b62716ec6b006b981ae4069e019ee0798e14ed06c17418af17ea7d853a04d071e0329cc601118ea14a811cd061c0c5d4828146a0018ea1b6073b81b6462c064b03298c2010ed062bcb28039d07080193e06ea018e81b4073b01b6262a16106dd0192a064c86c81c722c18ba06e90193a1745ae1039d969d0a817390eb))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x16be06f20494182e074d81af65946783e7070981c86066995075981d2a09706e60ed44c50a418ea0099419796bd06e066cc1dec2601c490182d0095434041d3406ee01c069119419a44c021cc8c106ae6e9760ec10620708a5969cec14bb4ba6bb065070f46e9523e06851a430a041ba0064b00072948fc19736b7781e66066b41de623a0680768c1ac01d94c4106ff8cd81cf0063f01ebaba7d43b05f00ed835041b7806ac818e6185cc3d86c097be70029d0481072cd2d07a832e906015620a806eb01924ba4d32b0546908281006d81a2b06b8c1d2100021cc941072d41ea50019aa234066881dbb22f23000dba7305f065cc19676ab7196a1ce81441e39070a01d76075a81be006fc85a43b0699ed12413062e81aa80ef51fe01ce407488ecc1ae2664dbaf87b04e29969cc68108dfcfcc18b41770fb47e074c0022f22c7792419636a760e065bc1c256c8a01d6706ef41bef12906dbd1f49ee90f60ac1541d2e073c81bba95cba3a041c296a70ec96580432590e01ecfdb9a055c8ebcefb1bb69281008a0193c6a044196806ff81d6006ed8197e065d81daf2232241c1e2f0e2209062c0395fb81cf8140290c8c100a432705217a101a7c201cb83a706f981d6a13d7a8252811fc1ea46a0005210204a070841bb10f500890193867c350065c81dab1ff17865a743a04196306fe41d3b 0x41abc1bc26c06eba56a10e81071e40210c9c1079bc78802a7072ac1de5066ec8ee56a1ce810c9b81bbe067881ca233b065e99e9c8115041418aa738273002c418eb075a41da5064fc1de3066e48e45074061d65721ce81077e49b01bbc06781fc81ca0069a0ce4197867826f6fe3d296d872a065b690a8106299cd09bc00ad0639c1efd00652140402994941063fc02994d41064e01b74064f19a81b2a27e07288ffc1d6295a743a041d7d3c1c2f076d41c2b070f41afd078881c73071c49e32a350ec11b800ba74306596a0ec165a821a0419a3246c078c6d86ccfcc1e607ef739ba7f84b05cd01c68fb82109059ac1b7b12e0ed9658041efa1a895ca73a04cea5b6d0a81071c032588601c9db76a0400c1c23271070c5c954a48f81e2c873b42b04197607180007b26f0668c19e9066f419af6e7077d81e09a8879a1c1b478c4dc7b81b7906a9418b5075bc4c84658421a05969c868106d8c4c4007826c066e81df326706681b901d4406a134062c81d303819ac6c7801b76732840b047a819e12671ab46c241ae1281ac1b01c2b12a2d395391b941bd3a01c6706ec5fba3d42b040269075065f5b846a51a819a907260b1c1abf201a419b7077c09904a01831074e41c292419e300a86500434b606eb01b38064d194e086c1063acad90a8ed984e00c823d2641e00099819b4077b4984197a) (cond (Nat.blt j 24) 0x4509cb41c7b42b561066ac02b176dce8154cb73a041d300002dcc941732b80b0489019a553553b95ca63a054a298ee0ac1001ea90a607298bd01e2c072881e32068f08e01e75072e01a2806ea81ba806e902c41ce472406bf01bf800dcb710650ee0ac1a43b82b045f6572dd281060f32b6dd281073ac1cf70ca431805da3276dd281c6db74a043250860147f964b82b0438190ee0ac1065ec02e991811f572c94db72a05aec3b650e01001cbd0668c1dc1c770f12e5073a41cf74666b1064ac197f07d841de5076a4406914e26400edb45045181d7209b072e81e39060c81b6406aa0abc18b4780072ecb8c1cf5a942109040250c94100d98430402610d81075b41e72071071c43ac1df7071b41c7f0738c19f300b43250418ea95db43a06572d0e81063061f836548601072dcad9cd402e9d1412a5501b3a06b072c01caa23806efa56a10a811ed433066b418819dab41981900074a81ce4065d9a9039018fe076e01972004210504010c81c12b6072e90dc1d7a6819ea077b81c6472c6670ca64280419c1c67077cc19fd1f9078d81c7926906eaf1cf50ac100c8736041d3d3c029d944100a7653042e802a594410cba7580402e99141279201b2e0729057e9ced0ac1071f419b306ec41e681e11419a1ed843090451f642662e9be12c17670729d9fdc95665801c070f0aa81de2070e01cae (cond (Nat.blt j 25) 0x10738402594c41077d01e74067d01c81f7a5c1bac00dc83304cd41e6d0738c1b7f074ac7c839c1ce7079c41b7577b069a5eac1d39078941e23077f418fb6b013e181d2707494032e0cc106cf01c38063c018253298e8107587276d9681570324067811808fdd89dda576dca817252fb001da606de81d2407dd01b7622872a066f8e5743c1cb2517f00067b41ac1f7340cbc1e67072f41b79074947b01e65073dc1d33101dff077f4b6aa00b97470432e5520107bd8d073f40181a01cb832c079881cec138067a81f70341e64072e81b76074887a42cd3901eb13270be072f81d3e069801be2641be006ef03a402e9d1c1061d4a901cfb73b074cc1d2706f8c1b33070bf1b6e92817a4781f7207d9d2f81811e81843250c6010ff643a81b0419ba12723576c0626fc06300c9c1d2b078fc1cb506307db41b3d06dc41cfd2a507f07ab0c881cfb0b9072e419bb0ab22b06cbc1cf707bb81b6d843b21b05c801bf03bb227001d7b0678c1841f6918c941e3d072cc1b6f073ec7881b7b073e41a3977b074a41df5077cc18eb6a000b9544044073d01b6a1fc6fe066c83b699601567a64d83b041ca4197b80075dcc8419bf741f650087321041e38072b81b6a073d86f418e6129074919ec2c81cb2068d1dd81e3e069a09901ea1073901ae606ca01c24a64b83b0654ee0ac10ca6418041dbd5e9 0x610acc2c1066a57d80076f84a81d2a1a406ab0de01eb007499fb81eb40b406f881bb8075b9ef8c0a0881e7a079e01e72070b94ec5063198adaf819fe56b070b01c282bf075a81d685e6065b81c301a1482c1ef1db0d8a576d92813e53e60663ea076be98ae06c193ca62a040201ffe079d81c2a537079d02c01bbe075a8dd01eac074881d7806e3ba067e0aec006a9cdcc1eab07485fa581c1e6d079cc1ffd074cc5fc1a310af07edc1d01bbd075a48c03e84941d25795ed89959b2a360ac15e017b0e5141d64075881968070a9653d071b8b9290ae06c17a17b50a376593ca42a043ec1da896db74a05fa4594006ee01d62071b81bb46ae768181b00076ccdb41ea5073ec2a41fb306e8c1bb70758cbac1d6107ec45e41aa17e37d6181d3d07cd01c21072f41bb32656b306885d9c19fd495d6e10c424165a843a041a69b610e81194f5ace99360ac1005d1307898da01e7e378078b01cf40fa073e81ea406ea1eb81a7c07a801cf67be7bc06dc01c6c07e9594ee0ac15b500db652045bc1c83298c60122552e0ac10c5421804207b213bc752e56b0739dab01caf26d77326e02572d9281c5db64a0403254c810769c0076901bf40f0073c01a7233e079d81cec7b407da4eb8ed56d6992e0ac10ca643805a8819ee06fb09a5df9db1536dca8100ed654043b550e0100590a077f00194c941))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x46941e6e95ca83a06576a0e81070d8e881dbee10ca41b84320905ee11ce9d760ec14d45d0c2816e4843b20b069cf6cac1073e001a4341da916b075acee41ef10759c36d0860187b421a045a08d819bb00db846041cbe0ca8718041e2d17f13a6bd079848001de007bc81ae8368758b8182e076c04c45fc800dcb8106572e0e8162a07b80f1be1b562b6b70a0c0025d9441434076841f781630758cec41ee9074fc283306695d843a04186417a37dfb43109045808b819b30f30789c1da5072ddadc4d20cad02c1078e80077ccd079eceb46e560789c1b7d07cd0ea01ae1060856ac4fc1d3f17007b941d3b075b41db106dcc1ab306ed41cb107efa9d6e0ec15f906613306e801e70218998941f27060981da8184c0bd8329d4601137262078fdacfe10c8241432b80b04186597db43a04007b8c7079d41abb7fb416946cc4e41d3906ab57d3fa10ca4107d94e981d6606db01fb712d0d9651805fbd7f43b65460106eb1e079a01db607f853d002550d8195dba4a046957eda9c1eb853a07a881d260af0a090006ad5fd4a07fb56dd5fc4cc1d33081d7106d9c1ba9064f42e41e71001de607de093a0075801eb8074b802190cc106dcdb941b79075d4bf419215f81ab0065317040190c4c107ffc3610860106ac1fc83299460112d074b41f62070bc1e6b065841b7bca8db3b041df2072d01bee (cond (Nat.blt j 28) 0x107cd8182e07da01dbe065b0036dc90100db824041d6c073e0036d090100b72030402e080c100b4213041aa000b72130402e084c1069f01efe06b8b2b6dda81071c41c63077f4036a1c0100eda7504f9c406ad57f02ed8b438448dcc6c82c1a6db73a0403af6a665a841a04e84bfc040d1c1df007ad21f6d0e811c1d3d073a50c6c82c1873b21b0425cc420100b2003b6e141064d81dea0a0be1cf6cac1873b32b041d36073881c6c783cc19a006ab1d67100307fa000c1fb700207ee00101de0003077ac03b66141001e3706c94fc41f29075fc18671fd1b41a30768c1e81e6b0771f406f84286f07de0fb01c41ebf065077841fb8072947bc866a1ed2c1eb5068dd94e10ac12a4b865329058f41c39070d7729d0a4107090190182c0779130ed6518072a36cac165d843a041d294403ea1f6073079901bba07dc4f95e076e81fb30e006a07ae05f01d7c07c881d78076a8196c3e9071e002e90cc1dca432905bf01bba064c018b4076880077cc7cc19c01950c411a307c91a501eb406f1e90a1905e01d783e607bf81d7406be8de9666063e63f469061801ef40778818c58d54ce06fe002d0c841129070e4406c076ee572a128106db81c64071c81e3c55bb01878fb43209040078a0f881efa075c01af6060e01ac1a07b81881eb0581db2071d87809805b81fa9078f01bb207da45d01d74 0x107af81ee607907988283b06df01f78061c01faa07880707cc0183b0075213050804774072ec1a65072b41e6706c076bc1841b50cc1b35753b20b05e9402dd954172206936a0f53a7065a4007907b07e07af0196c070b01f74061b01fa6077f01b6e06698182443943b181926064817064f81e644307283ab3a63fb1c8065981831356001e01e81f4196307ae41d01e3d0a0d81b7707dcc186b07e941dfb06db419a50096536041f2a07cc1b95c069801ab206c981eba6ef6f0070a8196a6f63b27b61a813fd0ec95380551c506080d435437421f690a810648418fb481939078fd0adc8ce98e84fd8037299c1caed86a04193f060a863c0076073064f01eb207db0186407df81df406d066881b6607a901f6073d074ea1cb6c6c1078ec1dbb4273b406080007fdc1eb2066a81e26064c81c226e706d901ea263c872a041ea5064ec3b194e01081f3c3f03a8079e819323ee001c41b81b41ee1068078c4282a00b7427041eae064f803b619013f106ff4193f07ec81f65060f41f77005210106e9c8424142afb72109042594820165da72a0418f2063c01868ecfd86a043b6a1a017fb064a32bb5da813753e40018c192c07a881fe9753b42b04dab276dd6811b5079b0014840c193cb42a041f2c001841e3d75e0a10097536041ee4064981ea858286906b91107ab81e7c5c1e2007fe41b3a)) (cond (Nat.blt j 30) 0x173173223c07b947070dc1be706ac41f2107be428ec07cb41e61b6dd68106e43e101fa60982108064f2a0a8106bf007b5721b40b050dced800b70b407d941ab50a1079dc2870181e7d079ec1bff76e141ef387db85a04c954a14a4becbbcc84ef81fa0521b40b041b79a6db52a04bdc00b30b0079ddda81e79079cc1aad06ba41f6106ac41f50c0286c00b7403041b9089cb1ede9b6dd681077f41de773438ee61cb506c13bc87db82a05dd9cccf80007aa82b82ac2941e6e0a19c1ba807e90187c07ed81e2c0ee06f07cc81f62065d01ef60a4081ae4074a01ce8069c81e01e7406e460124134002b42a8197307ba41ef10a0c02901e6d0a1981ba707e8c187b07ed41e2b481f3b07d841eeb720065edf4d0bd40e1f6d0a8106806aa8ec41a41d90ac1eb442906b065d81f7625ea01db4002ac28720a80a0b81ee9067841e3d065a41c396fe3c197107bcc28819b700b8541041b7a07ae002d509c1141f73275517210a0402d4854100b5103041dec49090ef01eae0659908800a50a20a10a0a01ee3066ec1e370658c19735d09c1c336fa065ac1ee107ba4197507c079941fe807dec187307eb4a07ccc40a2e41ef54dde1907add188196d064b4192b51d060e1f422065bc20a1901dad06595e85e42406e85c002901e6863a872a05ce8eac00a207e07f079f9bd41ee0065c0825bddbd81968 (cond (Nat.blt j 31) 0x419bc066881ee8cbfe86a05f6f465b842a0405fb2ff52c107b91972d0a81066842c3b3ee1a81003f02827074c42003ec3e81efa070f028754e907a902830078f01d2a074d81ee04818b115e84f9f5d4c4241061db6e9c824100d7655041b230b5478003d83dc292507ee81d7c070e028714e53b237807498242a071e91dc2d0193206cd81abc079c000f63e63f006ccf29fb4ac1079b800f70f407fbc282b00dca87041f34581c2607f81ef50b07dc8721905c9c1967076d4407b0819654418aa42d06be41de3061a800f40f17bb07ef81c2442a7260a098407ad81db2065141fec181c320a1ac1e7a4bf232fb61a812018a65356e242e06b941868077850ac93118c1e3f003bdee4282407ef01c22428db87219041eb3062fd87219041fe8dca9329041f2d070b42866074c41864077841dbd93a642a05098a079d12e7b2ff62c1dba7219076e9d0641061f90ec1e37ca6ed4b06e9fb52c1ca7ed4b072e3b52c1464422068a54a727ae9a81003941bf507aac1c230a0f01fbd062cc1be35f81bb2bf62c16a20eca76807729c8641003841c6b0a3801ef107bb418af0ecb93804186e063fae7b21a810719c3fae4e0106298007ae42e828a40bd06207dac3f41f7107ecc1bad0b4062ac1eeb079f419e907f942876501e3b06edc1bff407a81db5075a41cbf301afd06adc1abb06bcc1efb730 0x10a2801dc1faa073d9f85f81efc18f8071f01f32072a828e307fe81fb007ea01d8e075981c64064e99fcc4eb1c1925081cea06dc11e418f2060fc1eaa075f818e50a97ef0aa345bd18dcb01d68005ac193967e0a18c287f07607ea41cf5072a428e24e806480032e99c100ba7640419b9073941c67075f41c6fc87d42b0450a74218045741ee70679460059819346790a1f01c6e0a5e91d196e1ca81060e018fa0eb65380419b4066901c6a06cc2ebb21a81641ee306787aff21a81005844f8192f67407c9c384183d063e81e63079842fc19b107e063d83b298e01072f8013c13b07cec18eb7b27b307dec1a41fa30a1c41f7d073aded01c6f07c94036e1dc107fb0286607b907063df6dc842410a5c4296f0bb0ba00b742004182f46c301cbc4b90d2ec1838d752109041e61078ec1e3706107bf43d41bc18ee004e81ee007de02188068729004d01dff3c348013306391eadeb01f7406207df1eb41c6807bf8286a07f981fa80b84b768182b0c1dfe38a00fd845040136071d028ad52107af01f74865d42b04fa418cfa9c912a802d948c1b65d42b04036e954100dba6704d8179c02994841004a84ac036e11c1db421090418b307acc1f6b072e403b5d14117f508424106be6e1f50ac1cbed76a041eeb6f806318007d9819e207ab01eae0a0c06062ef2a3b52c14344a4caeb86a04193e)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1076e81f640a1e81f7c077e81964076b81db4079c01ee00a6d81ce00a3e4026195810098536041ffe077a8282e07c995ac2d10e0193313a20193906ff81c20778566009531405eb002550401c9ed76a043b25060108dd41b3236a0a0f01dfe005e01fb1dba6329048e08982832062cc1dfc0c18b022f005d81faf0a1ac18a9077ec18af36722e372dba6429040174072d428ee0a1bc28ab0a20729c28a907dc41fb50648dfadfb02dcc181ceb073a41db3073bc19eb07ce4b07bf55882ac1ce7064a8fbc20a18418ec3e40799494af078f42c0017307dc0286e0a2a8284b073a819ea0a2a01cee07ce01ce8072981cb40a3b5fadfa85076c8a07bf02a819290829aa24192f005c81f6f0a1b428a90a0281ce9067a428a7073b41f370739c1ca5072cc28ec7ea7e9101db1241efb0a9064a00361d4c1073802822093c44b819ac06d881a2c07aa81e3a063b41c207f7005c1f9c8d875309041cb00a3a4286a07289f9c28a607d073981ce4076b8653d07388fa81f6c0679828a4073a81f3407be0298192500d8755041cbb07ffc1cf14a13aa3b5d852109061d750ac14ee3ad0a807a941e35063a01bfb7f2005ac1eac0750639dfc4016d16a07ccc1ffb064ec19bd6a0064882a81ceb0ab381cbb0eb5bd075a41c6b47007aac1e3b0639818e27f006499190016c1671690a5dc282c077b82864 0x508cfe002550a1c41df7074dc1ced06c941ff907cfc18b0072dc28fe0c1f6706bc65b2dd68107a905e000a4d06e47077d41d3507fdc18ae4c8567073ac1f3d07ffc1af907b8cf075a429b45750c1dbd06a9cb069ec1a7756217409842080559001b706c841ce907cec1cb3073ac1f69074cc1ff507ff41af707b8515730a1b45d402e908c106eb25b6dd6811740a09d4f95dc28a5062cd5e6576d0a8127607ab83fc01b53402594cc10a6b4286867e255e81cf80a2f81f321c1f361ab141dee074b81cbe0a4d41ff83e7562078a81e2496ca85a04282107cf59ff276e1681c95db4b054f159401b01ad0c1f321a72029a9141cf41c1f6006c8828ba07cb8286407dd95e81cf85620fb0a85318041db15630029271ab1802619481074ec29240a6982e54c601073c0357707cf02860072f01cfc5763aad8753290401aa07f9022eb072881978074b01afc6b16b5006986a41fbf0a0f44b828370ed07cac28bd0a2841cb90b407dbd306efc1ee7079dc1dbb076f480768c1977067e5f9daf039851871018bf0ba64380772990a4176206381dfc01a607fb068c3a81f280a1f828ba0b10a0e84ad006ef01dba1419f60a0d01da07e4076e01cb607db019746b90e30eca658077298ca410ba63180418b50a6dc29aa07894187a0a1d5dec193c0708c00a3ec5f85fc3981f240a2d02836127301bb8) (cond (Nat.blt j 35) 0x1009c81b3b009c41ba0009c21d750ec1009b210f6cac1009b21cf50ac1009a81c3d009a47d00268076f40267078c80266078dc0264079d00264079e402630bc00983f610ca41009801ee5008ff61d4c641008eff6108641008ec1f2c008e81f3d008dff6108241008dc1f78008d0192f008d41fa8008d019f0008c419bc008ccec002340ed86580402320ed863804022e27d008bc898022e06394007f9c032a5cc1008a003f61d41008a46ec00a6841f000a08cd9800a08899802200f8007fc036e1001007f4036a11c1007ec036a10810029390649401f900dc74704007ed402a5d0c1007cc03b591410029e000975450400a4c01969001fae00a97330401ef00d87330400a098029d8c41007a418f1002928065f400a0b801d8c8410029b400764130400a0b818a40028a900764010400a4f87881fff74c98207d9c1d650a2f428f7241fab459075cc293c0a1cc1ff906cdc1e255af0a5c01cbd4ac074f41f6b5b04f50a7ec1fa7074d43fd0a41dc1eab07bec1c71064f818680079078428ff201fa8061ec1faa401ffe70c9429bd0a2e81cb8072d06ec19b206bb81ff207dc81fa40a3b002e5504106cd56b41f61074955d772a1024112d075801d2a07ae81e6e077902a3900a985304fdd0c15d01b7d0a1bc28653620a0bc3090c803f942b4e80a2a81ca412c42312d001c670985218041861 (cond (Nat.blt j 36) 0x46981a78ec7fd4b043fae5601b9ec76a04034283c0a79029a606aa1507f7bf065b4a1c29620688dddb6a54ca4167c06fd446a60720651e80eca9580772a50a411bb6a60a3d4024283806a901ec1969076801bf81c30a4f9dc01ef619dc840a842180429f041eb9ee829a10a6fc1da907ad41da73819a01e477306c0028a00a0d81e3e0b20719029660643dee41d7e0a90a68029be066a81a25062076a078cd00287f0a0d41e3d0b10718c2965075f42a020a5d4293b070066a418e6005082834075f029c1e7e0b80a1f81a3c064c5db81bc2afe0040a1f42833078ec2bc1c610a58c1841a7f076065901d7b06fcc025d4c812ded4294297c0a6e82aec064bc2067e01da407ac09065d46fc18c0082aeb072d4287b0a0c41e7b0b5072bc29ea29ea01da1079fd9f19e41901ac19f60028ba0f80a9e439028660bd0a08829781820a0c070c90a391ecd61bd002ec2f028210e30eb0f7078078b429f606fc59a41d77799a99b41def0030a5b03d82a770a2e02ec28200a5d840e20a1903a8282e141d761c3d5ec41de21bb062614065e828ba0b952180419703b5068002e03d02a750a2d82e41ffe0a5d372a552410bf0a18439c30a0ac3b2a5a01075c8307d7ad0668c6dd441b0a2d8196d002d42d81ffb0778c29710bd0a0fc3943c41beb62c6390a88958129978c02780699802770699c02761fc 0x107ba82b01d722ae0a4f0412108ba968c2876002ac293b07684193c369067ac1ca90a0d72a3b4ec1001982a429390a3942af40a5d4296f2e757e0a1cc19ac0729c1a3c064e13a8192517a0ba3e5128001c451028e474286e0c2b265b7438123077e90ec2a656bb0ae07db0025d0d01068f918d69c28712e03fc001bdb0a1b01df80c20a3890e41aa1069d9ba540acf829be3fe0b958192f0a5c90d82807a01fb4001d81820001b418440e20b00a60a3079f01a746e73c29a80ad0a6f3fb2a12410a7076bc1a694330699c2a680a2fc1b2d0740ecb958040781a960a19c1df30a8f8e2262270604344a4302aff0b00ac07d07bf4bb16c10f41c3f4310a70a6ec29a90a69c2cc2841d670a4c46075dc1d210a4cc1931064c83a59460162f07af019e00a0aa553b4ec1e9fd86a043fa5460101907c0a4b3729cca412b9964a73b065529cec1071e42863064a018f513d0a7cc4ec2ab6e1cca410f90a2882e9906011f306cbc286501f2c283c077a1542900dca83042f00372a14106991adc025d08810acac29ab3eb0a6da4210904025d0d81063e83b290a010a4f1080032a1041dc87329041a028741acec8fd4b0402550a6f829bc0a806ca029b406ab1e079c829ae00dc975042a6807ed41ee77e6dca9639041a73069d372a592410798c3ac1a396ac0a4fc28a1079841c7f0b964080429a00a6))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10600a3e41fe3539741a042ba007bf01f6c72d0a7a01ab16b1071e81e620a2d01e2c0a9cc2a2206ae82a7707b981e3e0abc44f02ab1009853204a3bfb29d24106bda1729ce814ab00ca732053cc29240a3e8032dcd81c9da76a052ac29a0072f01d2407dc0036d0d416e806fac1be9da7fb4b0428e8ecfda8a0400a95428ee0a0c01f627230a7e01dec0a5e81e360a2a01ab00ab9c2aeb00ca8640729bad2c1073f3fad086410029510a3a82a6907cf9bfc29f43429742b83c1eee0a6e81aa30f00a0b01de80a5d81eb80ab8c0329d8015660a2dc60f6077fc03729c4186da72a065b69ca8196da73a051ec3b91f429ad0a3ac1f7367b001fc70a5b8b0a3901ee807ce1be429b4069f43a900ac84297c0a09829ee077881c66078b828a0077e029a206a9861f207fd81cfa26732ea6db72a065b6dca813f50a3a0fa91ea996dcec1c9dba6a04007a1060a2fc2ab80660a1dd59c1bb947506bbc3001e431428be070d81f3206a81bcc29e86b3078a0287a06acc2ab70650a1d81cec0ad6a36b506de95981bb806bb91d03fb25601001dc30a2f01ee020297a07d9829ba070d01f30069f9bc429e66b10789828780a8ec1eaa062bd0ea9cec82c12a96b20a08c296532c0aa77a06ddc00690750610a1c81dfe0a9a4906a9c80a3a1afd0fd2bc70aca82dc2a02b56ec1c6643c1429e60a6d029b20be (cond (Nat.blt j 39) 0x116407ac832e5460118abc2921079e5ec080b9069cc00ef0fb06506474292248d00ca865041ea3402af0743c0adc292f4e407b9d79cdf3729d0e4107de81e220a8d028fa0aaa86073a938019e2067842c44d36e10ca4196cb84a04aa828fc96ecb4a041e730a2b42e9d46010678400e807dd428f50aa942afe079ac02e109c10a3e3fb2e0a4114293307ba42c829b973b0a7d419ba97cb43a041a68db43209040683bc2aa60a4d028f40acac1fa807ce01ee8079f81e7afecb429041df70a8a429b50a3bc1b330a6dc1feb07dbc29230728cb0a3fc29390a3dc1c2b4a295c843a052e41ca00a4a81fbc066d7b23ed2c10698cde400bf5828052a7072f03901d6c12012f077d029b2066dc19b30028f12c2003a4423c07da8d0a8d028ea0097530041d6d079dffb2a0a410a4b0044398cb02bb51611620a9dc1b3f0abb029370a39c28eb07ffffb2c86410f44ac6f60a4a81e7006ca828fac97db4b04292f953cb2b042a326fd6ff06693b2bed2c195ca43a0400b40e024282700ca9650428e600eca940428f3071bc2f021395ab0a3f49ec2aa007bc400b10ff23007cf82a2c0a2f83dc1d72079b1c982002f019ad0096530040102b802a590c100313d0020abec00b60a20a2cc18828fb0abd02a7a0a0f41f6f079941ee973006bc028b70a8941df90a69c30eca868049c81d2a5a26bf002d1e 0x44f01d2d144074bc0329d901feca649042ab307dc41eed12907cdcef02a3506dbc4c01def0798d4842aa95221a4002902884e44b4e0b0a05ec40add46e41d2a0a5f86ac02594c81077b42c230aa9dcd868819f806cd5b913fc8cc2b340a6ac18fa0a81600a2d4032a1dc10ed079e81c2806cc8012a13670b0b0953a0293d0ad802b3e07ab42b701fe102abb0a6a4293b77c0a5b4f0a9ac29777a40759430798e5ced0ac15350aedd3fc2a3207b901ee007af81db00a4d81b7a3e407ab95e429a0533004a01f84d1a242c230acf290ed0ac107aa829a61fb7790a9a01d6c7a10acf429383029740aff02b6dfecb749053902c230a4e419fb067e419fafec9649043b25460106a9139019fd2aefecb40907f50c4241731b40b0429fa074e94b429720a8b8388b2ea001d81dc1d44b0481206e0a4cc3ad08601077c81864301df40afa0d399fc29fc0a7e81da0075f82b210a5c01841b8484ba13d41ef83ad4c29d48601078cc2a65282b340acc81ea11f20a4bddc25a908681fecb8490403b2d1c12a50a8f03b2586010a59ffb10ca41965c43b057c949019ec0a7ac2a25069ef29f50ec1fd4320904006c0f506b06a1210a4a07077a2592a06c100642100429f0075d02af5077a001d084010a7b41d710a58d42bb182a393a00789c1eeb0600f4073bc3dd3941ae10679c19e50679802e108c1138)) (cond (Nat.blt j 41) 0x10a7c04a568d6880510746907f86886c42a6b3829a51f50a78c2b6607edc48429b722700dc433041b01e380b1b07b81efc0aeac2a6c069b01a6a069ac1fb0865d43b0619710ec11f106bd41a6d1ab0a6ca576e0e8195db73a044a003fb250113995ed43a0429321821ae0a9a95a41c41cba0a3d002300aa841af30aaa41da9a87d43b06e90c824196da43a05098ec41c7a00d1783020a5e429bd5627a956c1a90a3bc2a7306bbd0e803ca305dc5ac1f3407c98282007ef02b6d0a6f15842c2c0aac1f84bc01f660a1ca569d4e815a91a30a9dc2a3d7bf1a70a2ec292b079fc1a62068f800bc20914a175eca643904ca81f715c2ab10a1bcf075f729b50ec100db43304eac8881da10a9cceec283d07bac880297353c07c8400c2f002e5d0c10050a698014706e80010296a0040a6fc00c2af00020abc40083f00402002c059c2b8e202b7107af82ba10abb829ba0a5901f642878149e56994e810eca75804f9c1dfa0b0c1d8c20a5981ebe07f98eb81dbc004e02ac590c141ebb0abac2961182aa10a6dc1f615240adb829697429a51c032a58410acbc2af407bc81f3a52d0a8aae1f50ec11221f6079bc2a6d068a81bc1ab94f4061a6cb43a04afc01600a70a9201d331850ab9c29b30a594293d527dca64390729b6d2c11f00a9ec28391794ea2f10a4fe9f2e12810abb819800a30a61300a5 (cond (Nat.blt j 42) 0x10aab52e41aac7e2074c5dc01b3b23b22b4670ac8c1dbd1710a5b47dd2ec1ab00052750051e20ab005079060ac0142a250051bf0745a60041b2076bc00c1db00020afe000701bb06f0af8c19429bc0c2af00608422a30a880283c7ec001b86e820abbc1e6d0c19029bb07ecc1f630aee82a751297e50a2bc1ae6078b4a9c283b0a78c1cf5006b41b421828b60630a6e82be10609c1b3c46046107fe81d70073d029e2006e050620a6e48a429f70ade888c28430a7f428e70a1c41fb107acc1e6d1c2a7f0b2942b27ba7510905ed41a7f2801b606a2301b40c18029b72270a7d42b787e76fc07fdc2c6ba75b43b044001a02aef0abb41ffddca84390429f801e0fd0fb06506b1b21fd07b0799c2b210b1f5ec050a9ec1fbf3029e3069ec2b7e069e9c0a6cc2bba3c28adc97ed4b048e0da54f4ca84e90d11d829f6073b81cf057d3e90a28003b6914106c9d97690e815800631ae0626029af1ff0a7b42bb607aec1eb77e80829f35787bf5ae0a0bc00610f60661ad078d82c2f0aaa87f829ec0adbc1fe00a4d21ce90ac107bbc2a790a9f48679073ac507ee41e211f87e8421b10b061b690a810a5bc1cab062b81bff1335a5a73db1b040506a03c8032a18010a6e01ce43bf5730a7cb25b6d2c15a35a25747e20729c05591a50a4b01ee807cb81efe0a09828fc077f01df8078802a7443436d 0x400831fc2d7dc00db59ca400c2cc68c010b181b700042458b25bb52c1004641abe003601abe003392e400cc07bf000c2944ecea8010523b0053828eb004448d800d006ab800c2b3c0030ac9c010a07a80014a133dba74390400c81316ff0021c1fb60020a79c02c7181e080712361f100b84330428251ef0aaac2aa743907bc41ef3))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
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
        exists_eq_left, v2219, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
