import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,false)],[(1144,true)],[(3567,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004dc0372e4c1004e0036ea501004d8036ea401004d0032ea501004c8032ea481004c0032ea401004a403fb61410049803b721010049c0372e1c1004940372e0c1001fc03aea0c1001f4036ea141001ec036ea0c1001e4032ea141001dc032ea0c10021000740fb00ba98404007200ba9810400f200fed750400f200dcb7304006c00ba87704006a00ba87504006800ba8730400ea00dcb6304006400ba86704006200ba865040440365d901002a00361d881002980361d801002900321d9010028802e1d8010028002a1d901001f802a1d801001f01e40261d901001e81dc0261d881002d402ea5501002cc02ea548100a00ba8570402002ea14c1001b40261d501002a00372d0c100000027c100ba84504006c00a874004006a06400987440400680620098742040066008754504007f00a654504007d00a654304007b00a654104007900965410400770086545040075007654104006f00dcb3304007000ba932040380261cd8100c009873404006b0065435040069006543304006300dcb23040100261c98100000007c10098724040000000f04021d89810000002bc1008742604068019509410180065423040580195054101100732120403c01cc840100d00532120402c010c850100900432120401c010c84010000002fc10c00000fc10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x421f10021fc008c48b8261d9201009b02ea55201009903b724e01009a03eea4e01009983aea4e010099036ea4e010098832ea4e01008e83b718e01008847f8261d8e01008d83b714e01008e82ea54e010068026194e01008d82ea50e01007e87d0261d0e01005e826190e01007cc7c0261d8a01005d826194a01007c87b0261d0a01005c826190a01007ac7a0261d8601005b826194601007a8790261d0601005a82619060100780261cc601005982618c601005e42610c601006e8261c86010058026188601005cc26108601007c832cc8601007c02e8c8601007b8364c8601007b0324c8601007a82a0c8601007a0260c8601007982dcc86010079029cc8601007882d8c860100780298c8601006f8258c8601006f02d4c8601006e8294c8601006e0254c8601006d8194c8601006d02d0c8601006c8290c8601006c0250c8601006b8190c8601006b0150c8601005bc5b0261d8201005c05a8261d0201005a0261cc201003b82618c201004842610c20100588261c8201003f426108201004f8261c4201003e426104201005e02cc84201005d828c84201005d024c84201005c818c84201005c014c84201005b810c84201005a403fb6d41005a403b72c410059003b729810058803b729010058003b72881005840372e9c1004fc0372e941004f40372e8c1004e003b72581004d803b72481 0x40134edb75090401fa37efed74090401f8edb740904037afed73090400e7d7653090400e5b765309040166fb7430904012af764309040128a7643090403740bd765430904036cfedb20904036afed8209040368fed7209040368dcb72090402e2ba8720904013cfb742090400f8d7642090403640ad76542090402baba8320904012cd743209040338fedb109040336fed8109040336dcb8109040332fed71090402aeba8710904007d76531090400feb7431090400e27643109040328fed210904007fa97210904007376521090400fcf7421090400fad7421090400f8b7421090400f6a7421090400b276421090402fe65421090402f50edca980402f90feba980402f70fdba980402f50edba980402f30fcba980402f10ecba980402e90edca680402e70edc8680402e50edc7680402ac0fb87680402e10edc9580402e50fba9580402e30eba9580402e10dba9580402bf0cba9580402b70edc8580402b50edc6580402b90ba965804027a27709876580402af0edc9480402b30dba9480402b10cba94804022e0db974804022c2ad0ba97480402710ed874804026f0ec874804026d0db874804026b0cb87480402690da87480402670ca874804026523f0e9874804026323d0d9874804026123b0c98748040287b402819401d50dc100806b0075427040181c401d505c10040e90075407040)) (cond (Nat.blt j 4) 0x1010cbaea1ca41010c36ea1ca41012c3fb6d0a41012c372e90a41012b3fb610a41010a36ea10a410109aea190a4101092ea150a41012ab71950a41012a36d950a410129ae9950a410129361950a41012887afdd950a41012807a75d950a41011f879f1d950a41011f0796dd950a41011e878e9d950a41011cbfb6cca41011cb72e8ca41011bbfb60ca41011bb72e0ca4100fa3eea0ca4100f9b6ea0ca410119bfb5cca4100f8aea1cca4100f82ea18ca4100efaea14ca41007b371d4ca41007abedd4ca41006a7dd94ca410069f5d94ca4100696dd94ca41010d3fb50ca4100ec2ea10ca410088bf9d0ca4100883f5d0ca41007fb71d0ca41007f3edd0ca41007eb6dd0ca41007e2e9d0ca41006f3dd90ca41006eb5d90ca41006e2dd90ca41010905b5d950ca4100ff3fb6e064100de0ff372ea064100fe3fb6dc64100fdbfb61c64100dcbaea1c64100dc36ea1c64100fd84fedd95064100db2ea1cc641006fb6dd0c64100fc04e5d950c64100fa3fb6c864100d93eea0864100d8b6ea0864100f8bfb5c864100cfaea1c864100cf2ea188641004af5d948641004a6dd94864100cdaea108641006c3edd08641005b35d90864100ee0485d950864100ec3fb6e024100cb0ec372ea024100eb3fb6dc24100eabfb61c24100c9beea1c24100c93aea1c24100c8b6ea1c241007f0e8bfb5d8241 (cond (Nat.blt j 5) 0x101795968c8681016950a61c68101790cb5951c86c100cad94dc86c100dc990dc86c1016ecc9d95cc8681016e56f1518c8681014caa1edc2c100e91d0ec82c100ec9d06c82c100e81d0ec42c101099dac8428100c8e5caa02c1015b48661c281016b19521c2c1016a8bcd951c82c100bc594dc82c100ce190dc82c100cd9905c82c100d918c5c82c100db10c5c82c100cc190dc42c100cb9909c42c100c9945cc828100b8595c8428100ce18dc8428100d810dc84281015c9518c8281013a15abfb6ea241011c95a3fb6e62410159bfb6e1e4101593fb6a1e4101383faea1e41012fbf6ea1e41012f158372ea1e41012e94fb72ea1a41012e14f372ea1641012d94eb72ea1241014dbfb6d9241014db72e99241014cbfb619241012bb6ea15241014d14c372d95241014cbb2995241014c372995241014bb6e995241014b3f6195241014abee195241014a1282ea195241014989bff9d95241014909b7f5d95241014889afedd95241014809a6e9d95241011d93eb72ea0e41013dbfb6dce41013db72e9ce41013cbfb61ce41011bbaea1ce41011b36ea1ce4100af93b3fb5d0e41013c2e9950e41013b88dfdd950e41013b08d75d950e41013a88cedd950e41013a08c69d950e4101383fb6e0a41010f138372ea0a41012f3fb6dca41012ebfb69ca41012e3fb61ca41010d3eea1ca41 0x406e2a6d874a0406e0c5d874a0406beb5d874a0406bca5d874a0406ba95d874a0406b86f365d874a0406f1865c74b0406ef65cb84a0406ed65ca84a0406eb65cb74a0406e965ca74a0406aca6c874a0406aaa5c874a0406a895c874a040639a86b74b040637a85b74b0406bda65b74b0406bb865b74b0406b86b965ba94a04067ca6b874a04067aa5b874a04067895b874a0406766b165b874a0406af65ba64a0406ad65b864a0406ab3f4765a84b04066e1e5aa1d281019b256a1d281019a9a9596a1d2810023ea0199d985a899661d281010972636cec1019eb2eb60ec1019e32db60ec10119add360ec1017c2ea35cec1019cb2d75cec1010d9db694e8100fe9d7694e81019bd96ea4e81019b9952a0ec1019b19529cec1018a55261ce81019a19521cec1019999536cac1010c1d0f6cac1018fb2e35cac1016e2ea35cac1018eb2df5cac1018e32f618a81016caa1edcac1016c2a1adcac1016baa16dcac1016b2a12dcac1018c9952dcac1016a2a0edcac100fc1d8ed0ac101692a1eccac1018a9952a0ac100dee5cea0ac1018999529cac100dde5ce9cac1017859261ca81016fd5261ca81016f54e61ca81016ed0e61ca81017e99521cac1017e0d85951ccac1017cb2eb5c6c100f81d0f486c1015aaa12dc6c1015a2a0adc6c100cddd96c86c100ee1d0ec86c100cf65caa06c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x40060b72e761ec1001829edbf76b0400609fb6bddac1001825ed9f76b0400608fb63ddac101dfeea3ddac101fffb7ee9a8101ff7b7edda8101f8eebe1da8101fe32bb71a81005eea7b5da8101ef72ba1da8101eef27a1da8101ee6e7a1da81005cf2a761ac101fbf2eb5dac101fb72e75dac1005b72a75dac101d96ea35dac101eb5f9f2f61da8101eaf2b61da8101ea6eb61da8101e9f2761da8101e96e761da8101e8c4fea761da8101e86eb21da8101dfee721da8101df44e6a721da8101dedcc6a2e1da8101481dbf71681013f9dbf2d68101eb7b7ee968101eafb7edd681014fdea7b7e1d681014f6ebe1d681014ef27a1d68101e972eb5d6c101e8f2f6a5681013b9db6e1681014cddff2f61d681014c72b61d681014beeb61d681014b72761d681014aee761d68101dd72f69968101dcf2f61968101496e721d681012f1db29968101dc12e9daea568101da7b6fdd2c101d9fb6bdd2c101d97b63dd2c101b86ea3dd2c101d87b5bdd2c101cffb57dd2c101d8f197b52c101d852a9d97b52c101cff1979d2c101cf597b6128101cee9976d2c101ce61976d2c101ccf2eb5d2c101ab6ea35d2c101cbf2d75d2c101cc71975d2c101cbed975d2c101cb69975d2c101cae1975d2c101ca5976e128101c9d976dd28101ba9c872f61d28101ba2eb61d28101b9b1b61d28101b92db61d281 (cond (Nat.blt j 8) 0x10ba6528042e99460100b9654042e590e013351dae1a983faa56010f556e4a61bf00d8733049eca9dcc82d50c2010b5431804bc4dc4cbe1cb5c6c15b6009982e550e010b954180539cc9ddeb61c842415e095a872a042e54860101aa19e1ac930614673fb50255082010627374ac5a05e0ca6ed4b05dba4e990a81003d02a94ec023f6732390feca5804cdca9639043c5a3f47314b8096431804bad82418296a40096530055812802e94c20176aa5c643a056d96b825908601a64ed2b07193b4ac10ba643804f019a19e1a883fb2a6010e73ea7274ae6a300d763504035d0c4147a35bc86ed4b045c90ccd0be0feca38048b772a54a41dca9539048a6a72196816f42f6194ca415a80ba653805cd025484201bafe76a06ebfb1a814e847416ba3c652a0406390b942800d7645058f978772a4ca411ff72f0954218055fc006288187dedfba9a04006283b3eea68101fdfaebf62c1001877edafb8b0405fe061d7b67ee2c101fc6ebfb2281017e3a7f7228101fb72ebb62c100186c7ebbaedc8a0405f6c9eda8a0407e7061af2eb722c101f941869cbada8b04006197b63f9ec1001863ed8fd7b0407bfba8fd7b040060ffb6bedec100183ded9fb7b040060efb63edec1001839ed8fa7b040060dfb6fe1ec1001835edaf87b0405acca9ed7b0407afba8ed7b0407adba8db7b040060bf2eb61ec1 0x157d4bb12e5e900d873705ecdfe58ea1ca8196a872a051c0caa1c28163d37f28182206c7b621a870a0656e98e812fd00ba210043f2e56011bc0fcb218072e79dac11663330b96218058861c2c1019e10a0b9c02e994810fcb658045fd2b02f91b1df53d8bb14a994e1cac153a872a044fc02e94c011f00fcb5380402e34212bc2e07f666f060819ac3c8183e06606306506426006200feba60403fb290100fea8504281516f17106d0b606e06f0b96418041bce8c1d5c99bd06e9b705168c9ed76a07fa1cca415bb4f32f522c2e90707a03b9361fe872090402ba2383f92b4479b5c964a04800b653105df1dd8cf658ea0ac1b4c963a05e894d41a81acde41c1ef90d884281b3c962a076a58864100ac802d50d01b5c963a04ba76a58ca41d87320905058c82813740b541080406bf7212a50a846277f0074321057b549432590e01685bf721cca411d3b4254c82014656a1ce8100ec96504032a54810fec9580406b66e66f027c4397764fd241c41c93ad2941fca801a01e5ba81f09f8788a0a15ff7aa07a2d58c06e56b56ef0fecb48047f83fb2e6010fecb58043fb2ce013bc27727b0fea65805e00eca6704806a07847e43206b76f4e45be4f61bb00964340444bf0606e22760095424041e17d9e841c6cf194a8153901c3267a70b53208057cd7aed7190e817818002753b326e272124126)) (cond (Nat.blt j 10) 0x402550d0148186a4c2f4ba2dbb612810fe65380403fad90100dfc18fe00eda85065bb6128196eda4a0610f5cac1a43d72b0596a10e810cba438041861096531804e53a842a054e9086811400fa0eb13c060d727b61a8163a842a043be10b5c6c12aebb6128100db9becec6592a0ac1b64d72b0590a1c2c100a6421043884a2e935cac1c9edb6a06572e92810e501dbdca5cdde98187a6f31fc6efbaed86a06ebb5da81663ba6d74b04aedefdeb50a15eae9b5cec106088d5eb52b0619818626ad677ba6d72b0618f5cac194a863a0656a18e81060b818265bd34b49ed9eba56a192812dac1915653a862a054e988681862d71b040061b5b99b8ae975d2c128b13793a542a05ae8186301cfdcb58d4ab9ec8fed5b43a5e81be5c9ddd8cc82c652a1ce817fd060956d026150e01095431804e653d72b040361c8c1164ea1ca8106c7a8060f096b3baed85a044ba1535cac101bf802a5904176c00d8643061935cac10f353a642a043a432e94e01060d2ebb596816a2263018ed7850a4f9c254c420100182406063900ba53206d4f5cac100dba5504076476e00ecba70418bc0ee5fa4b60ef00ed875045a9fc959c4b0bf15e5cf9b8432e996012f9ba6ed4b042e432990e0101cf9aa51fdec191285291018b900d76330403618dc100bdda991f1eb4495498bf1e9d0d8bd469d0446bcbfb2fb5da81 (cond (Nat.blt j 11) 0x44ac1dc494ae819eb06806906a723372066bc19720767e7066901a6f6802a550c13ff0ec53c6fa5ec5b00cba518043ed0ec18f666f0064325055ba6e74b044901e4ddae7b69a8107c07d192901a002594d810fe9538042a032594e01062fa57b692817828c2a02942cc03fb069b4192a06390259486010a2653870b0596a10a81432870b041886fc1f01f82802b996908681096510804014c400151a320a050c61c2c1ba3d72b040290c4810cba3180400e595a643a0418b401c0618d4d81a36774063fdde03c9e0ec2a1066c8fbaedb7a04036dc8c16e8060a41937067cc025508811e70c964280432e50a01068f650edcac100954360402590d81062ac18a5189fc285ad82ec68c2f018ef0acbad865a05cf4e4b92fa21a540a06eb610a810cba2180403bf063c9dadd9c39510bf2740669432e9da0100dba73040369c8c16ba329064ed10bfa63d72b058e950a810693b7653a72b042853c5abd9842594c2010b0c9eda6a050861c2c1062e54e8842810fec9380418bf6feba2d71b064f2e8a8100ec418fe0cb96580418e373c7380b600fecb2042bc9901a4032e99010cba6280432e98e010cba648042b819b200a86420402a194813a667f6315715351f4062b018a84313e36a76f36bd061f0bd8c801c4fad90ea0ac1b9ed86a041fc32d90e0100feb94043fa5960158612a16c441865 0x12419b9066d5c53b962a064f2d8a8100ea72306e7b5da810f3c9ea75a043fae560106e95ba64a04014606090d4c3fad0e01b4ed72a0400ed72180419af065c5c86a02c17f500a73250432d4860154ba73a06d7b5ca810feb5480403763f46f507243ba72a0432d50e010edb43806d7619281b4d872a043b6d4e010cb4218054ee9ca817f1065f807f61740e016e084a8ae45c51ac006681fe42f42065b037a1018d98c11a4c9c5bc0769067d42ec183b065f9fddfcc5c42f45acc8019c194036e98c15be3251271296f062e5f473c065b418f1069fc19637b406485db19e04a0192948197b064f41939064dff9c842415fd4a14a312aba4d73b0618f9cac12bc0086327058ca1c2c10cba41806eba196811790cba5480552988681a54d83b04255042010c954180727b6968141a320a043fb2520106b94cba3a0407fb6b734851ac43f0ac82dc2550c2011250c9543806eb619281074063f7276196810be12d0f9061b10e98868116a064fd0e8842810a20a101fd018a100a6432041955ec70e60ba063e01bc3a032e94a011280bc00a5321044a9f31a420a0418007ef068e12d4021908c1642871b0465fb0a5421805eba5d84b0418f012116300a6532040064e9ecdebc4b41e449caf019ed06a06b06c07a07b07d12a07e07f4244a36fd5ef5b3461063e990e1cac10b80a10109419387b17ad)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x147c3fe4a206f385e8c5f75fd5fb0cb54080432d0c2011ddec0190c8410e52650600793a70cb9638042e58c60136b5fa43b972a04150c42015b05ba013dc187f1f7068a019ea00721050552e5ce815b37c2dc5999070072013d07e859829cc847d81880361c881061ec7cc7f41a266314f03a222b0624760cb641804fc418d82a05b6069cd9d819a77227e05e40087203041823381a220679019e07ff281d545af6c32d5060116107754ba63a041a9ccaa02c106b954b83b042bc010c400123f631a80b06d8f60ac10cb63180404e83a906d1e52e9ce811c3b6e5201cbeda9a04e904d800777b25b6487a84d8186c1e41ee067dd889384dcc7f132f11e646713f50e94f8d5298a01abf762070241866181a152e9ca8100da72204b8003b69d414bc0eda9580404bf0619c6fc2e5c86015a0206ac4be56e9d28161a0018ed4bc067bc7884b81bcba46f8eedce81a11941b19e818641bc1e65fa4b936b1f42d0fc4dc4d5ea96b8d00ed877057f4e73d067a819e60972108041b14ee5ca8172a810a072e7a1ec17fd128a72d81b05100eda700524c1f81fc8811b62d81b04484d0018e44b21b9125060ec6cc6f419e60665f14b03621eb0edb65804afc6d10d44b432d90a013b042ecbaed7b048f95d03fad960123c5f100a8750059b1df003b5c881b6ed72a0432d88201962a80b04c728123590cda (cond (Nat.blt j 14) 0x5cc1fd018607f030a3e1736061917e10ea1ca81381a5088f1c18e966560306408ce5033c7e916c3ea060006ec18ea6129c0063ec02ea540195ba43a055a01a3436b7af2692a71b80639cf983f51e12903ced7610a81001a7a069d97bdeb4a948ece3e400ba93004e680063d41aa60619d59802e995017e60ba5438072975d2c127e0b533c2f353f06bd1b3f761ca9bc0183800a8720057ad52a1ca810cb9438051066c8cb9ab592a1ca81096420804ca50aa1c281141a6f069ad7909ea4ee9ca810cb953804eb9d865a040063a018b41a7630062d8329486010cb9218051c6e7610a81a5d842a04b95b873a0419fe1e2653842b048c83b694e014600e546a0bbb5da42a0401321ac7ab12e3acb9d864a0450edb938042be4ee1ca8132e068ec18b201eb50b8f992c8fb82ec6a83b6e56014b71a70ac0be1ac0f71fb0f8067d58c97c10cc3801878065942c81a392790a7b62d71b04052b5250cb96480442bb41e8c9d0e9122d78c3ed8721904dec7014a5e9cae0b8149019705220b964280402e591015ad5ab065c81a3694a872a0418a80b94218040302c5e8928508cf942c01812b42d01b01a33062982a02d42bad369ca81f87210904da4077f066a178db94a47e3726210cb43180485f2013f82c9af58f53f018a72251711ff3ae2ad5e3579068c88dc1b998c1afa32c7a1221065229070 0x5485902c12e80740db8658041dae1bdd2c10783b10036990a010ca642804ff81d41c830ca5438041b95d419206be067ec556f032bad9681cae865a055d95b1aef2b6e1a8100187506789d9c9cc1aae2b21e4065cdcb49b81a725a02a657c06d9c1aa22a5062dc182906a9818ed062849809885acdac7b818fd1e34ba001ae319b81ad0a895fd0c4cbc22a40628114ed069d41a713c06bf57e14a850c0cbd9941ae26b32b90f06e506df01823061bd2810e0fc14907f044600bc0740e509ffc4b45ac7fc5a89b94a92981a6867d663131066e04cc4943a81aac2ec0639c3e83b805234370af06ac41a6f0ba1250b373a872a0448d8f45885852919f4bc8196b0af2818b10b600fb50fd1f5cf1af15ec03b2e8c127d42c32b6615f732a57606af9abdffc186b0730723ee0b906ab81a700a9063d42b8412363b144841f063e4001aaf06490a887b89f04bc1afd061a9ce9c81ae8ea50ac1a315795752b432932a7aa7ac0eb6605f607e061e939cb06ab41a6f069b41a6b063d2d9360ec1211e90f10c8fa84842a8506e43a0713ec0b70a70ac0edb548058e2d761ca810fd078b5da72a04efc042e0ab47e0b20b10fc0aa0fb63513a13947c6752ea0658c18ab94cb63a06d8f5cac101ca0fb5bf96b16b88fc19a900ba94004ca42b970018704bd37f6f60689de815d9ac15bd084da0bfcb56b6b6)) (cond (Nat.blt j 16) 0x401508481066067069d41a41a8192006d843b72b041b81bc32a10e0106ffdca87905706b1e56a18a8193a821a0721b5cac10c9310805c00c953404062722e0065321041ab1674062901fdce01b75066b01b7b0c9521804365486011418244ef061f1c422069cf176a1281c86d74b05ce953c3b8036e948101a901aab07906dbc19a606dd51e4037218c148bdcc070a0bb0ff4f9da9c1cc1941a6e065c4be8374447a6694ee54d862a04600d1832a1920100da863051d9536a0a814e90ed5438040ca8d76b072a36dec12ba0639802e189415405f467866295db74a04e95db84a04e06388f411494ea0868127b2ec32b065863b72b056069ccc5908281017b99c87c01a7963c06cf41974a53b72b06952dcac100ca532043294c6010c5421804f9c1a2ec5db74a07176e128195c864a06572a1281062d402e10941ca8d72b0610adc2c1821b70b04c55082810963108058ea086812335a3081a273d695b00bdd4d90868142192dcac101df81a613fb76406ca41960065f019aa067e56dd6d4aa8a94cd0af41ae506aa41aa1fb721090418372f42b15c19650ceddee58a41d90b32b6d9681440067a9decbc8fe01829060d56d019b52b9062d418a906ca81939222064c41a2e1b600f764507a1bdd2c14ec4280db643807adbdd2c1241bbaca6d74b055f592a1c28106c0ca65380432994a016e5 (cond (Nat.blt j 17) 0x41abd069b836e94e0106d181a79b872109065761ca817251781f2a361ec147b0ca8658053d8006599ec1c86e02c1205e15b92f91e2576dca810ed9538040069fc1aa97a806edc029d4c410cba73804db1ea01bbb06f9419fa06e9c183815ea802ea1c41a5b872a0598d8fc2e43b294a010ba4e40bc061c419eb268001ae54b1060d01af70b86cdc8196e7a406edc1be1067d850eca538044a81c760eca648043ad8d41ab7cad865a0418af4e6019b01ae1069d01a7f4ad060c01af30b45cdb8196a064f9df81aa9689b81b2d06eb4d901bbf7a006ecc1bbd067c81b7f0b3341ce4067c019ee2b70679818fe0985428041ae20db8428042d42d96858b58afae3dd2c100eb866042f81c6f0b7123ba5f74b044066fd4861c2c10b863a852a058a8ae8066426b12a65d842a044b04bddec36a1960137c0ed6538042c92f98980660069a1284182406b9c2a1dc81a7d389881b2106e84ce1dd01ba706ec419e6068b8a43e072a018606b06e8075066e12e52cc2a41aa90b40985218042e01d819ad0706ab063c4250c420194a853a04bfa53294e81853b72b052d9a941a2743ac9db85a043b6552015657618a81001aac4787fb06af81fc1ae26a500b742504ce0193446ffd7210905ecd1e3e9c8424176606dd4cb01a7100a9531041ba876706de81ba4066e419f3230954a72b043b40150c801069 0x1069073a402a54cc106f84193e06c7bc06be819b84360bb5774fb0a600dba53041aa756e1e757072b5f400a653304ff43694c201067fc1c3200da5340403728cc100ca530041b3b0a200a7435054d884281066c890bf653b72b044a1ad01508420106da6e990864195da64a07176992812b993c542a07276d968106c90006bd019fa3b806fffb6dc8641feb721904f0ec543804032150c100ec8540723adda8193c862a041afcc9da65a04ab9d983ca5769d2810c542080419fc4ff01399fe7ee1c86413b0001839c9da86a07276e1a814e2060d40c5da74a043d13e019e3001ae300a753304500ba75406e9c842411a3183b03fd3d16a15369ca810be00685b8c1b7a3ad3b27f34ea5646b23384ab134063dc3b2d4e015295bd001b3006de01c2806fa1f95e13206bc1539988d07088285a8002950d4163d66f068e03694c60117d0e756a06bd98e094b06d8f835001d084417704ae121070062b14b4067c00db873058f41b35112b018b40e354d872a043d42d54b003b59501015918e81a2d068a41a2506c899b024113e50fc06b670528001aa86a74af0fb0ff3e40fe0018fee950a4106888380006ff003721cc156d068b16944068c98956a402e9500137d0ecb5480448c053c072a03d419fb5a40fc064841b72068069bd6a01fc32950a01065b0325086011670ca541805cf818a07b2))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4183446f001c6adca642905cb48cb721c82410074201040067b552a1ce81070f539bf61cca41db873290652e98e8106d9d8bbb2ff62c106be80769201cff062dc61c1cba06bbdce81cf7441d37732070b81b81c019af066ac0194c8c107638836a3c956f06bd03c8192828b06317f31206ad81aac069e0d062456f44064067e819e612b071e44b42d81b340696a18f6cac10ec96380509d5dde01d941c2a0669c1b018b300b965204032e5941072d01ae9066a41c402e19481073e36d94ca4100dba65041aec064832b6dda8100ca654045d59653b10b041aa1653db1b05cb41ceafb653290403ee194100b9650041d277958038d300da656056b594ec82c10699dfddda41a651b06e2a5db74a069536cac1872db1b041a3c57554806ac81c3f061424862db1b0698b6c6c113d0ca8628064f298a81201b67561c9db76a043b259601005c94ae1936cac1a64db2b04fba57299281a8db76a043b254e01539001b3006dd04f9f9c1a7513d06db03294c201063981beb065a0196c0b248d06de47c95ed4ac40054302041a85070c01cc1bc5b465a456207a86da74a044b01b7b06f06a984f00066d419a10e6070d03a01a7b06d16b06bbd5801825769ca810fe001b2a06db81aff066f41be60658c7b55d819670ad34858406f06b1690ed8658054f61b69ca81001b2706dac1b73068b036950e01 (cond (Nat.blt j 20) 0x1073a81c284af77006fe83001c2506df01862baec86a041cecdc86429041b385a4001bee063e5ed0193f071c01cfa1c1cea0728830087327054d01bef21fc99b41cad5b6068d01b365a55a20690018f7073e05073a1ec99c97b019d5c9690187b081cac4a6068cded19b07001cf7064a89c418f6101ce7671571061d82e9506017b05ea0650ba6418041c7d564061e958c196c06966952811ec55b0de13994a5201464529ec958c1879075ac8c95896ac1bb53d9b819f9067dc1b93c37294ca416674170eca95805eb95a4c0eca54805afc474190023600fecb40407a806ebc9755e8e4deb14f19a1ea9594de11f1af01871455a01cba4fa93ba62a077298864101ea56889941bac199941c715724819f006298186c0d1edc56506b801cbdcaed76a041a2913d26576801e9d68098d006be01c6f067b0a2c18bc24e537663060b81bf17a55600c1d6a6b776552b3d5d4d077f81a3c3a513c264a5c864a0407a77a806ea00372a1417a4535061ad3fe5aa1ce810719f7298ca410ba63180402e98d0100cba6204600dca6304036e9881062c94b55d88e58e41bb54fa5360719d4bc19e4067898c4c4bb181aee141a3223a23d57e5210ecb93807b2bddac123513046e239072a41afa007f16a800ba5318040150c4810a43108044f292e94e8194ba53a048903b2e52015a3005dc87219041874 0x1db7210905a06ef43c8036e95c1098b81a32140071881bab06ec41ba97a2072989eae1b5d2c15432e196015d59c0070d13e01a24dc8542904032e15813b6b54d72b047d7b2ff5ec1ecfd76a05532dca8100ec654044f407f10c01712a106ebc0070a81bfe0b94ee14fe552e1ca81fd8542904eb32fb61681001c3106fe82d5fbc1ba006de01c75269d86f74b0440fe1d4dc0642801bbe7f7075ac1ba26b500dca65057a01e819bf3c1a21067ec18a5067cc2f7b2fddac100cb65604a062dceecca8900edb85041ba40b9067c832d94e01062dc406fcc2b82aff61c824157054b873a053c138818f701fb41bb606f936e1c82410a8063c52f95b4c881ce24eedb643290418f45b6001d6e06fac1b7d2819b1012fc506aa829c03b6dd4106fac1b7bdb87219041d6b001c6a7e6281c41d3c06dcc1bed06707b06ebdfa1a98193f5ba070b17ad6a95d04f81e969bf61c86410087215041be3073d978828a4e994a815a906ab01be6063c02b36e1c424100b872307b3f6e281fdb721904006fe178419e75e306ab41b615a4073c00072ec1b74501d23064a019225f767d7bb00dc87704900ba76404192a6a5671065a819e4065e01960071f41cb5ec8fd7b054e41a31068ec1c300c1c41c82990820157d15eec406df8006fc81975072c81a39070b819e15bb7b809ee94e56f41ca606cec1a23)) (cond (Nat.blt j 22) 0x4da06d15801dee1b5cac1074267001c64061074841ee80b70fe077a41c20067b0029d94410eca758041d77dca7209061ce9cac1663078a0181cbc03b2a5010f4070dca2c19019ab06ba41c2113618206fdc19d1d12a01d3a001cfb0f8070d81cff6721d1bd2a05b6572e128195cb74a06e135cac106a23d002b43d01dbf63d06fd8afe9b2dd28106af41a00072f54c41ae8723011a0acd2841841d345a7001ee2074fd9a818a4002a03bc1dba06fc41c2d347f4206f9c1bed2ba46a47e001c72070d029c3b8c0eca518047ec1de606fd41db806fbcb987fd0077ec1c2b6671802e1d5c1078e9d9402dd95410eca858044a09c1607852906d90ab0ad429908601001cef076cc1bea066d90f41c26078d07a5b421a041a2fca6db4b042484901abe06aa11d81d29008cc18af27595a843a041d27001c67076f01beb1f5076b81be52802e15141101ce943500b8423072976d2c1068a00071b81db806f9c1daa06f84ae01bfd06edc1bb906ef41bb52aa060890e91b8a981ca40f36ae2a4001c62071b41dc2f81da906f81bcc18189c2e41bfc070a81c7953b075c41c3a060d42d1f073854a81ea807594021cc9415245b3074a01d2006add5d1494c947ac3ae94e01595fecb879045076d0ad32b6e168106f88263406ed01bb07fd2a1071fc3b9aa49fc0068ee152dcac10f6100072e8036e1dc1 (cond (Nat.blt j 23) 0x41dee387c862ae00b76250419340731a40eca83805a80706ea4019084c14b60778cba8a390501e3dfdb7109041c69013077b43ec5881e2d071902068e01d2706c881b247731a0071a81a7e0018bc076f01bf34881ec077a01dee0fa161078b1aa82901e6f0a70718c1cfc4c032a190128b9f72a1c64106cbc1a7b065dc1b25b2dd2810719802590981678078d8258842014ae2032e19201001ca0072f83cc4e81e250622c1de7064f03b250e0106ccd6841de0070ec1a2775e076d1f6a207c0799c1fc1c77073d01eff06dfc1abb06adca90193d06aac5902508420117647d073f42a01bcafa4ea18a81101a73070fc1e30db86429076e188641074817f00077844d01c7206494cb72a041cfefecb719057e618adc6c10018ab071d81cb4074cc1efa07bf03a44c01dfb070c819fe515076ad6679073078f81d81c6e071f0032a5841481ef306ac41aad27a064cc1c2316d07f26d07b063dc02dcc9410652b4181efe075e55acaec1d6b075a4197096cb73a0729b5cec146a0a1fd7310904010c4081001cad0e2129077d01c2b06a9c1aab16707507bb41bfd267063c4180abc1dbc0eda858040372a1c107bb4ba41cf206a8d9c01a81e3506d0a906c840150c841643b72b055b55b81d81b45070b419b76f40b306ccadb64a041b3a2320eca43804af4aa10ea08681001dfa066e41bbb3f6d681 0x41e24066dc29ded003725841065e818f1076e41da7075fc38c1ba80b0072f1e9de8c1c200ed9438041ee395db64a06572d92812b70739c19b1c9db64a041e3b621b70b041cad94db62a04aa80062feca879046ac1b41ba0063a41d7700f065bc2073a450648807ce065b81d26501e617bf06ba9207da06a85d8b597fd86209042e9882017e7004701e3e7bc00d872504a14036e0881079e01969063e86bd7c01d60073c44f4a177001d7d2019680748197a700e87250402e1c84100eb822041e387b606b84906bec1a736fbecafd8b049b4e87fa1c864100feb85040075b92078d1ec81abd157a06304a41ab9079c01ca506b8c18f21a7101d38073a41cbb063d04d45bc1bf7081870001d730758419bc081b2e06dd9aa81de75e3017915d57c400759c1d6b3c1e317af06aeb2bb61a8100b742104706ad01ca006af81cf400eca850402dd8841176162feca62907fb21ca4100ba62205ec80072e07078a41a3e00a7653072b69da8100ca76404036e9dc1caedb7a046ac1ca906ad41aa10a8060c81dbc074c81b6506cbd3f41db0001cb212516c078dc1c6e068e81c01c42bc606ac802a1c8c1064bf72a1ca41071cb29f6cac10a006a941b7900a8651046981d3f065e00072b41d38074d048059c1e326b00aa079d42b41c69068d41ac1b01d22077881d6a06d07cc4196107bd81d7a601df4))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1631078fc00a807aa8a076901a41df607ef44ddba41e361bb241dae72b1e5071b5aa8182863f079e85b41ec18e6076e01bb5231070a58f41de20739c1d6d5f243b66706fb4ffd7e0776d0054216041cf0073a01de56630c18a9caed65a04bb90cd8d5b073e418a001bdb42109041c3b00dba45041cf6001d71635063101d7e077c01fb71316e3078c1a902881ea4060886d43076a18e41e741677251bf0708d0998ecf8b2bb61681001d310a006adc1ec1f47adfd86dc1ae50c0074c01801ded07ed04b81fc1ab607a07c065f81e39101aa41ea065850f86d81f34ecafd7b043b2e560106b89fd40076e1d077a81fb112b065ec1e36067941e6207c076881d25064f84070071e4257a13306edc1c77079b89c83d46e5c881c2b001ec1e7d1e207536d00da861042980076d41db107488193b07bc81d7f681de707eb84a01978078cc19e6076ac02a5504107806abc1e7a32a07e221caeb76a0563e300feb75041a7706ea72979d2c1ca6e74b04b0a05fedca8709042832a3b5ec1534078f01c3706fcc1ca3ca6d72b04306408df9480ed41ce4069b80073e41d7656a6f6120079897fca941ce300193500a964304036a1881069b018ab62a0769dbf159dbcd0803f41e3f5fc072b01cae07380fe8186707092976d0a81421b70b040064c01da6076881a81e6c0701f32fc2c1db807dfc3e41969 (cond (Nat.blt j 26) 0x17621fc06ef03fc1e6506bd82e82f003729d41070fc0371c8c107288fcc1f3607a8c4b81a2207edc1e3b060f48901827181902c0700a8646041bb17e43ae066acfac4074bc1ab92f142057ca53c72b058b4eac1be43a30084213040442e4182300dc86104032a198107742306ae01eb9060dc2a81c701fe783641abc076f5ce87d01e01e7d0072101041ce7073a41e24070dc1981c7b3ec076c81fa606bb5595d955f16c01cf75e8067675062d16ed6f41a735be5bc001d660b507adc1d81e2307fa97341aba076edce07c81bb20f5078ec1c36065075b01f2e06bb02c02c81e7b126067e81faf078cc59018351fc07fc01e6f079ac1e6913106cd019b6ca4d73b041cb923d0ca4208056c44682998ec1c6c5353ab5366b03f706ac01d265b863153953753a53c0f553f631870b056a40298c4815aa001976075841d7f071077f82c12201ab5076d9ccc7b41c3107ac81e6a06cbc8e56b81fe513f12c07efc1cef3390678c1ae70ab0ad079d848419f507ea81e2e067a43b5fe81a01b2b7ee33f1fa079981bad0f0078d81f2106bcc1d676377f0638ca8e76b0419e0060ac32a1520194ca83a041dfd074821535cec15390718df9b27b6168106836e95db62a040065bcb076941a81df707ef84e02a41eab060a41f341eb6ea078c41e376ab1bc281daf72c6601e6079ec1c2a16e07c630081d60 0x4907bb01ee612477a104804a42884872a3adec10b307af50fc1d24feb7109059fc4b43950d96841aef075940073181ee9070d96856882c81ff70982108041ee207b983c01ef206806bd41df677322d072d50981f6106ccc1e3e071c41b3106200a864304186b077fc1e25075881bfc06fe01aba060a49e01d205ed00db71304b8c1a672e993ca82a041deb001dbb0ec06e06406bc41df276f22907cf41b2f0ad078e81c6d072c41eee601c31631079e8d064a81e26077f01d2b06fe41bf5375275060b17a81c27067fc629e067f41974061a032a14e01078ec1e29074fa14f5cac1074cc1ca10609003b615017ae0a63b854db62a040076d81a53070b18b01e750e77c1aec077b5da88901cac201925077dc2a01e35071a01ee906fd09c1794af01bf00609d9f01e21074999e81f385660673f7ca5e72b041859fc182000a521205ea81d385ed074b81d26bad642a0418e6002901e310e30656c1ae8077a5d988801c6407b94f070a18a01e71072a04064841df306fc09b17859dc1ea9381cf40734230c1d2c6a07a8077e4efd52a18a81073eda859bda919b80341c264216438418d8981e6f06b981de77641fe072982063fc1df106fa88ad0b41ae207b8c1bee26a3f70a2078bc1c62076f41dff5a7073001d71062301c25625079b836550e015700bf07b842801e2d07fd1706b901de5)) (cond (Nat.blt j 28) 0x41841ea80a1bc035cc941068a8b85ce019fd073e01b3c069892f01a7c7c196d1819b5140325950195ca83a050e9ad81ee57fc6666690ec6538041f28281a99a80079c419fc6c1da8065a432a10a0107de95a8af1ccc19f806ccc1cf3067b01f786c1a3d4b700dba67041db4099941f29069f9988bcd7f99900079b819f9601da50659819ae076fc032a1101068e959cae419eb730067a41f75612d01a74079fc2866067d41c301ad67107ddc1b30073c01b3406cd8c067b4ad4036e5941304a4d0ca421805ab59fd9f47ecfdb9a07b3f6da812e70ec64380725b5d2c1c64d72b05ee406a230ac6eda4a0400798c19ee075e81a3053d2af06785c9819bf07dace4aa069a81e750a0f019eb0709868d99c1c7807bc4036e19412ac0689c1b2b301ff26b55eb07db01b250739419e20edb628043f819390edb648042cc3901f75074d51c19f41c3706c9490a0f41efa07ac97c57c99a59a03a5946015f300fec94058d32579d2c10c64218057c80325940167d0fec658071bae9281001e380678d4c81d6f2a46fb067801b2100d7425041fe76aa6ba072e819b307cfee1f5cac10688d1f41a3d064b98a59b18a99ad7959e5cf98b8262c07bb18b58c18bc07be66c679677004075c400c19bd00ca965040066ec3d41ef706cb02d81e6307706d07db81afa077edde08c81cba071d90ac29402a588c1 (cond (Nat.blt j 29) 0x16b6739162002a82b41b7c4a606de81e28953a82b0436e54e014b72ff2c1dfa30cf5ca41a61068d41b7e47106df03b69960167c074d41ce9a6db84a05aaa9935cac14a2603298c6014744a673d0029828c1b73079f8286a060fd9e5ab06a41f6c1aa731332a62b71b051ac1ce4001f3672e00872050419eb2ef7fb001eb20a2068f41fccc0707e811ec2823201df30ba24032a1801077c00372a04107dc0afc1e828606b3068e019b006acd3d81fed00a8725041b7200a872705190b13200eda64041b6e66f2c1d28072f01a721ed7b507ec4e06af1a818e8f88fe01ef9066c51dcd7f536746b465730001eac07c079068dd1d41ffd00ca760041dec0b3a84c72b041b6707da81d01f6c0eca6580403b29881383b29da010a0ddaa81a2f06aa803b69981ca7d72b053ac1fe243bdca873904f841b651f966600db743041cfe072c81a681e3067cf276e9a810779c36756b73ed43d066991aa10adc6c146c33b001ef407bc9acdaa4ff46e40079fc1bc1b41a2a069076d95e43b6d8e0107ea01fa6069acba81976067e9d0694e5761067f002e98c812e707abc1aa40a0b41a250a1d9bc01b66071801d2006d818981db80a0f46f41ebf6a1b83d72b047683fb29a0100eca64046c47bd32f896cb83a041ee56b31b4066de5b2e1281077a470e9643805273c628001e76068841dad570067c81f7e 0x400e70ea0748c1f2c0a3cc9b41a81e3906b06edc1e652667ff7230a0dc1bbd4b076806eec185af1a811ddea818800e60e94e20a1a81bc1e3a121070069078e01a81ec1bb6079901a1606da01afe0a50a2df2a35cec107ce8e07ec81f6a6ee76526463e7b90ca621804306282552a0ec1764069f01f740a0cc1a01bb94ac06edd9f1d6b87a6791cc00e20e54be481b6406be828b307cdc1fb53247a307f8c1bb2079801e6e0a3a944686bc0ec95480657298e811499a9ae1ca8176806ecc1bb54a895db83a058075b20cadc2c16e1641b61158f5fb800bf301b3e76975c861c2c195d873a041b3663a06dd832990601067f01a624c6061f000b8069d82ec1b5a201b3a07eacbe9de539cce4da41812d1b078a9c06ea01e3640cbce287765a87d72b058064c81b6d0798432950201101cf232707d8ca6baa63b82b04f06acc1878079bfee1cca41002d9389cf98e81b7306db5db1dd81b31067d81a3c34ec81876002d43299460106ccd380cc81981ba1078f48ddea4273a52c07cf93a01ced001ebf0b30b006506e801e2e4ac954a82b0428b74be3261ccc1207885300d7625041ffe06e911dc5941ba221a8c1cf06324e06b22a53298e8177007ce81ce91eb4e4738634a5db64a043881dbc5361be7657b547a473001a690ab4a706dec1e290cd881fac3f307df8bb4d76c33c4c1ea62c2241efc))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x5ee1ad01f2206eb41bef0087101041e300cbf50ad1b4036e0581063b81ff4060d0294ee8ee0007b901ee2078c01db40d79d1c019bb064b53c1536dca81004ac1ff1060c4ede98ae06c1004984a5ecc292c52206cf01bf60dba658041ea30774419e807abc1eb10739c1e79160a87c72b0403721d810a706dac1ff207ec1eb01dca06c94d1c1ac421a8c1ba706dfc1bc021c84c1463fb82109041e7702e1cc8241732b80b041eb6076a00069801aa607706a06380006ee0182d72006807606be818bf07adbee1c8241003f41b81b620a4888be98edcac1a64b72b06532dce8106dedf0a1859dc18fa060a3e1cc8241019f59d81d3106dc41fe45b2078ad0d81934063e12bc1ead062c81d7f47b43b43c003dcf077079981e02a41be4079c83781d41d01aad06ea836550201001f250f50f206ac13b8287607b079984b41f01d41e640760a706f901ffb0ef07cdc28fe2782651428b306ab41a257290a1881be84bb06f9803b6a5016f96e60ed965805ac8182573696db84a051fc00f106ab01f330a3e89d09841fab07fc42872077079884a41e028c1fbf4fd201f73073c850c95428042b4eff27adda813b8feb720904007bf43a83b41bbc0a1b81cc1e3e1250741018c1f6f4f906d078f01b81bba079a039ddac1aa3c95d74b041a766a206efd2c83254c60106ef1eac189af41d2a0634ea07b (cond (Nat.blt j 32) 0x17a007fa5bb01a271247ef0a4ac1d683f41018bb07398cc91cc1be232b063a9ff41eaedba6429041c23073accb01f2106bf83b83ae996012250648d694006bfc590307db9fb1ba4485df41fe607594fc41daf06b801d610609029260a4a01fa6060e4bbce7776eb4a507aac3b02060881c3d3a35bc36f063f48901e7932301eec1a41e7a06398006bf45885e00365950100dc96705de41fe26e5068803f5b91fa01fee0065430041e266f9075d81d72075d01bbc079b37194ca41c9da76a041e7a3ea062c5fcc03299581da721090418f42e615bc55bc1b7252b07a896cc38c19ab077b81c344fb16e060b1fe5fb86f9eec1db07b5004e81af52c1f343310a3e1598ee1fe81ea50a09828240a0801d73075c41d6d6bf6be56e0f706fc41bf906180507cb019b23e7101ea10a1c819aa0daa8c8cc98ca9ebc1ae2762063e327ae9681004e098428f65647f84a66ee060b5f8dafd3e1ee46ec1e3d001965428426420001ef91360a0881d6f7bd85ca64a041eb47f5060ec1bf406fb01d6c07fec1fff0a3cd584607cbcb3e1dba6219042c01e7b075cc02dc40c1075bb236dda81078c41ee74293bc076ac2a50b41eeb4ac078941827004c4032e98c107ab41b750ec078a41fec073ac29330748cacc187d0a2bc1eeb07ba41ae607b8419a644283e079ddfc0182f064f886419e2075a419f0068 0x1078c01e2c066e41ab74fc001b3b07ae41eb57a64f67ea7620a4cc1a74066e13ec1ab665db42a047bc00a588d0a69c1eaf18296c07fc01d6d0c1b3606db41cad0a3a41c77078c402550c814a27ad77506ed01ff9064d81eb47a306a95f9c017c2c1c691243fa5a85a907abd7f437b55b007ff9ca41d7d075ec5067b0c9d194a061c52f42060e81c753bb0758d7d018723a7061cc193523c4a407ac41eb9069881fae33b005ed69c27b407ff41d7a067aca071a01d7c10c991909061c12f0fe56bc48c293f656b81eb8064d06b97cc1e2e1fe061b01df00b57f5005e8fe169c1ead5fb1222429a307aac025cc9410a59c1feb071981f69077981db2073b01cea0a6b028230edb7680419e8064c4c8c0295084106e8852fa06ee92e04081f22060d5fcdff5bb41e2a1fa061a01dec0b17f1005d968c1c6f3b5073fc18e77fcb9ca65a056f8eec00679819ea3418323b30018e707c9019e56e330ec8007ea85c81c3f0a2a8293647e07ed01beb064ac18f5073dc025504816ee6ef074b81d2c06ed81b293ef57d4ad06fb36e950a4100ba650059e473ae00cba6604182c6be00cba5604cd5f8880678d8e7aebddac1060b02c5406fa43b2506017f307690cc81ff5061e02f01879dba632904016906c843c41f2407ce4dd03b2d9601228066e8edccb8187d3b67fe7f007094006c881f7f167181827)) (cond (Nat.blt j 34) 0x41d7d34e0bf134141faa3c367407994e9c1e2f0aa5e6062bc20a191dc01e71079d50e028b611ff9894c0a49c1cab006e5006f91c07c801d740679c29bc07bb01f6212a060fc1f600a4992a01caa5705e85a5060d419ef06ef8197307ff54f09a889001b85e443607fe81c31070cc1c352ad4f4061b818604261c01b707fada381d7a281efe074c8b07e9cc0b00bc13100763110429bb0bc00ca644041875066d5784507fdc1c30070c8ea4186b0ca43180692e1ce81f8731090401b12029b6502a81ef8074b02dc187106ef02d81e3c066c4df81e68079b029b407b910bd8c9b5bd075b019bf07ce81e2666b0629a92e1ca81072856fd6c55f020a0e8182c121067981bb507cdc196a07fd11fd4cc98559c7ec01ac486075c836e9da0100ba723041f7d953a72b041ef30759c19ba075a41e310a2a01de52e71e2731060d17803f81eb96244ae061895a06e15bd536e0a811b85a623c57607fbd6901bb056b001f6d07f886a869cd07bc4296e4fb0658ddf429bb4b607b841ebf07b9c1ee30094325041a7707eed6f01b2706c95e81e84296b0a0ac28255ff1d6d56d82881ebc00ba645041b2e6294e6071e4187d5b74e952200b8645056df2a35d2c1b8421090419657eb0fc62ca6db74a048b47d0007eed2bc1ebe0dba7480529c1ee907adc1a7007aec1b3a06c89e9436e98e014f8081c24 (cond (Nat.blt j 35) 0x14b4067c8000ca85004cc01f770e794c863a041f7ec9da85a05dd16b41c6f53a4fb5f94b0067b8007f9428bf0a1dc1b0182e070e82241bad075881de80a5a10001fb70a2f81ac1db70770a3c1fc82876060b41ebd0a1e0c070e41db507f901c750985418043655060176f0768e576dce816e110282d32e9cc4241fb7310905288e0679cc9c01ee07cd45076cc1de10ec07e9c1ba6063f039c4cc1b74204e059419ae007b428b707007cd04e81c6c0a1bc1ab707cf80372dc415f90e5203d6572dce8100b7323041daf2fc1280608c1eb35f60065431041fb9132075801f7e52707189d99ae6e98c42410a0981dbd0c1dbb13207e8419a813fa64db3b04912c07ac81ca01c01e306eec18fb5275ac001f6a1e207ea079428af701da007698ca01a036e9d60107cac28661310718c1fb40a1f828263670709d3a429b4063e5c9028365aa525067e91dc197e56795da83a065769ce8106fbc1ebd00b7203057901eac066e4be44e019ad075c83f8261502010fe072ae98f6cac1006f81842dd50708c29e107c941d39079a438c20a181ed43f039cd841c2118007e806f41ff10600b607c901d380e21372140a78838c187d0768104429e007bc14e81be4079a019bd3aa5e943b07eb52181e326770ad062c850a19c1df65f1a54d72b04300da85004007fb86e910a6fdd0b307c841d350e0061e819ba 0x42a3306fcc1b3d070d09818876a3edec1060fc826263ca82a0418610a0d7b3f69a8106d907dc02340748028fd4e4069c4282993cb42a041dbda85db4b0441ac06fb402a194015fa07aac8f02a2e064a48e56bea0b6c6c106da41f32072f00232073ec29790a3e24f2dca8100b7213041e7f4bc0ad4e1072e4507cbccd12e8006fa88bded07b1ecc18b70a2f5b0a7cc29ae0a6881d6407890297a068dc28330a3941e6007dd81e30452f0032994810a0801faf1828f4073d52e83d6e990c6410a0dc1dbc06ea402590901066be4f190a8107ab01cb432fc6da74a041f29068892d0684007fb08a4297c541d3e0a0b4b4a763d078981a3f078a92f029a80a5d1eb418b17ae23f062c02802a2e076e81db800da85404283200da650041ca4072f94b0252d5ea53706ac41a615f762a008981fe90a6941e7d074ec282a0789d2e418ad076dc036a148133d07aa829781d28c1e24078881a2d07db01aa900db875041cff0a2c819fc6ff078c589c1ef35e00f92305e7001fe907f981bbe2232203c01d4c8410a7d01e3b075dc1d75075c40150c9c106fd80194c9c10a3b028aa0a90a307ccc1fa907357d062997995842973068d92cc1df5ba653290419b90a0f51f56887076c01c26341c78524622721b10b05cf81efd146ed2ac1fa516f94ca73a0698f6c6c100dca73045c819f3004dd6c419e6)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x41f370f00a9fc18a20779c4a840e23f00bf0c1ef907caea36dd681070cc5e89d0a841cb50ea67807dd019f20029e807cd418a00779429e40ee0a9f43b69da013ed0bc0a1882fc2a620780a1b01f2600cb74604187f07c704982abe0bd0e400bdb72bedec100bd1af402f61a200bc85c002f45a600bcc9900072b14a002ee3e800bb72936cac100bb95e802eadca72190402e836d00ba01a7200ba49fc02e64f100b9c9bc00728418fe001ca01f3001c7f572001c7e063bc02e26ee001c7c0628002e00668000a288196600af9bac0071e032594a0100aedbb802ba227001c742ab001c730d96518040071c43259460100ad07e402b31ed001c6d061d002b10ca65080400a1c82614c201001c68061d002a900dca830402a70b000aa44f002a817900a9c032a194100a9489402a422a00a8d48402a2075001c3c00e9654040070e88f00070e403259481001c37272001c3500a96570400a19c1a300028667400a8bc02615001009cc032a4c81001c2e060c00070b402594c8100287800d74330400a1d802dd0d41001c2700965220400a1e899000a1e4cc400a0b819c0070880259448100287d5710028f600b74050400a0b001d440410036e99201126001bf90a0b08f88ed00eda86805f841d260a48df887e828eb06900b7645041ea3071ac1e3d0739c1ce5729541a041de266707aa81f3a (cond (Nat.blt j 38) 0x10a1f4b9548c1f750a8d8292807fbc28250768ccf8ad418819a0002aa252007aebf6e1ca410a1e40346d86a8287a1c29750c196c066ec222c073ac282607ad01df006dac19e9076b9ab81d2a071a41fa2076900076bc1cc297407ba41cb8071076b419e8077bc283d0a0948d46bc28eb06bc8aa402c6a01ef2141daa062bc2cd6f828b8062b82a780cb7218046cc287713c0accc286307bbc28a107ca4032dd581061c002d4c84107bcdb9039c2b2207d9c4b029b807c85c0a39c1ce622727707a9428e327806bb8a945a05c01ec1ff90779c5b801391c6902b306e307bc06c02a29064ac28740e663207590898312b4b01fd66b00db7220428e166f07ecc0146b86881eee0a89c1929630075888901a82a44dc2b2e6e10a1c818af0fd73f1e50a3f426690c1cb106c0019ff7a266b500667721810b047f000a7cc1f60062ac1df0081a03a01f3e077d06c002429ee0a7c81f3f0f80aa9c18aa077bc18ab0a80a7b04c8706bf87a828f80b20c1df962120036a1dc1072f41cb11b2002aa507cf418a90a61e80a3d81ec28028730a8f828bd67e17707dec1f35067e41d67c8da74a041c7700c6532041abb5f093c842a04292107e81ae800a79829ec078ec1f2d1a95ad070d81ded0a3c820750a2e59e8ca01f770abe819f53257d9ec1f71072801b380028f7077c97e81cb7072947e000a79829ea 0x41e660aaa4032e0d810a6f0282d4ff076d403250d01210079d01ffe1ec07683276a0e81c9db63a04a9b276e12810798c02d8c9c17236fc2e64204eb0bda84d72b0429b40a28cef81c3ca6db42a0400c1da90748829ae0addc1fb54bc0ad07907dfc19224a70a3852e8ff028b306de80083d400acb98181fb707e8c2b7d0a8d81b2306bb47b41daf0a9b828b100dba740428f607b901b6907fd25cedcac1a73b72b042b35074e029b92601aa26d0a78c29e1077a02d03d45d818e4069d49bcaa29ae1ce812a6078dc04c2b290a7cc7a4197e067b41f74064f429e70a78440be07394293f07f0a40b51a8078a82a2b22c13900ba643041cea0a5b81ce00829fe068e419ef6a56be07a3e7078dc1ffd0a0ccaec19bc0702bd0a2acb0ada41e6526e014b94c400ac98798193a0a6f81ab440207c0b223b06d068806941a350789c2aa0078ed6842a281ef56d57f4220acb94c819ed002b251e5064e429bd0a33c29ef07dc01cbf065e829e30639838c1cf912e0aab81e3a0a4ec28ac0b9342b3b0a68c1a36076914981afa06a8c6e01af30a89cd98c078b81e3807e981fb4652871b04a07ed41b66cb8ed7b0727ae9a81101f6706cd0207506598f84d980ecfba6a053c0bec1cae002a73071a41c6393a842a076e1086410729e4f194a812f706580c8000ee2e9071940073b820a7c01e2f065982aa9)) (cond (Nat.blt j 40) 0x1001884902928075841e2e077a029ed0aed81ff44fb076d019b109ce1ce549c4942a2d2b507ea01bb90018448c2927075802af7079ec2abe0779c29ec0aed41ff34fa077ad3cf1b6e12810a3f8df9a2af6e40ea4f807ef01a2706edc1bbf076b81b630a7b50d90e90ec07c1de51210a4941d3e0a7a82bb307fc53e02af54f6064f83a4ab81a202660a1841fb10a2fc1bae42b06df829ee37d0a3ac1f3511cd857350e5c6eb84a041b6337e01d0ff0a48c1d3c0720a7a14c41de30aec41fef4f607ed41d260e00779c2af30a7d146c50a3b419fe2640a0fc1faf0a2f41bac4290a7b028e907ccfae3f5ec173396ca84a05cc438727ae12810190fb0a3fc1d3806e076fc29e40aeb41feb4f207ec54b41de30a7c105c30a6b01cfe7c2a3c0abbd5bc282d079cc1ea30a1c41e250aad8d0a3dd3adcbc22ac076adcc00603e828fe074dc2aee079c82ab50a7bcc0a3d93a95b8283a0a0b01b41dbe0a78c2bac07fa93c41fb052c07788f5ae990ca410a6a81cfc1f90a7b003650d0100d9541041cfe0fc0e10a2c5ffc2f42a3a0a790010840410a2c8fb6106dc2c1071a81c7400b4325050902b2c95cb43a0429fc069bd4f6d0a816ba6f30ed5318042901e6b53a841a05ff8030d0ef0a3cc1d2c062076cc29b80ae841fbf4e607e941cf4073d83d05fc28f50ad9829e80a8c158c2865c83d72b042ae2 (cond (Nat.blt j 41) 0x41f2f13e06a9019f7067d42aa00788c02a18881dba72090428b3534643a72b042b4dd419f900cb6520432d94a015a60cb6518041a2f0669021ad001d81e34066a82af9075d41eb207ae02ae70fd073bc197b07ca01dfc52f065dc1a62065e0287207ad81ce706ad19461c2c1065fc2aa80a9803e44f83a590a0106ab819e395cba3a0419f30e9510806e5b5d2c10e9621806569086813ad0a4b41eadc96d72b041a293af0f43ae37e001b4286b13c0acfc29330ef0fd06aa42af407abd7d41e35263075a97850b81fa700ed871051d7b2bfa2c1070801b2106bfc38c1da7061d82a620619d6901ab4078c41e6f061e0006a12c0a4c01d6907f0a7d41df00aef81ffc52307f881d330ed0f2142a7d07ec81aa80828fa5210708c19696f40f4436068ac1efe001a44ac292f075a01f81def0a7d02bbd07fed4881fe1074c83c440a9f01aa707ebc1df167c0a9e02aff0a6b15fc283d07fc41ea306f80286b7e1081e4d89df08b1bdc1a3006db01be8001a02f41dfc6f20a9c41be7074b41b6b0a7adbd9906dc2c143e001984a0292c075941ec1dec0a7c42bba07fe13fc1fbe074bc4b829300f20ee0e90a9a42afc0a6a54e8a2028f657c0a0e81ea00a1a0287e078c850a7d41d828e40a3b10e42ec1c7d0728c29e10ad801b69074ac5e83ad2e1bc029a196db42a041a7f865b72b04325886016ab 0x43881e335660a0941901eef0689c2b610aac1351106ff029390a8e029610a0ec2b630ada41a740ad9c3b6e1a0107ff81beb0710819a5066981fa26bf5a0254fdfb16a51e04b400aa0ab06fe829370ad841f3d078c55901ffd07006fa81eed068942b3f0aab91481efb06ac87842bee0a4fc2b65081b2606ddc90a4ac2abe0aae8fe41ae90a19c2e04ac19fc4773fc002a42a81bf90a4d82b6007cf01e3056307ff01bc1be91a407fd81efa1e00afb41eec0a4f8512a4760c5d84ccfa81ae80aaf4292a0a8e4fa01fa006d068db6e10ca41001bb25bb52c107df419f80a8d829270aad8fd4fe02863001bab5a312c4f100290295c076901ee7067fc293507cdc2e81e2b53e0ace42aa82cc07bd41aac1bb0acec90a4e42c01bf40a4c41de10a8c0598d396ccf063e01ae30aae15e4407fdc292506f901a82a3407dec1a3137f77b081b713e33a706812b3e506ea800acf81e2806bff27ae1a8106c902c5680ed43002882841ef2076841ee406aa46e01ae00aad458c19fc07cd01e2853b0acd82aa5209068842b3e067e870ace029360ad0abcc4a41dbe0a8b4287e07b885cc1cf3066bc1a2e37c067c5de0577206f843078981afd06ba41b230b057f3b464cb72a04006db0ef903a2c6ed74a04494efcebc007d07bb86d01a3624007c07d0a4b41eed502b390a1fc1cee441d7c0acc41ebf0b2))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x4a902aec42b0f1002ec2f095f207bc829a0076ec3c42abf0a3d02b7207bd82af307be82f428b00c40732fe07e809e41e3c0a3801da31f22a50add82b78081e6406be86cc5942aa17240e8069bc297a3787fc002ec1c82b77201ef10a5fc1aa207d942a78076e81ff72fd0bc07dfc9e01e3b5740f0066e82b7107bd428af00ba7030402a1c0c10b0bc2aec0aa9831710699429771a706799ebcec429a3068a01e81b343f7078f40078a81cf50a99c2936002dc2aa2101eed0a5ec1db60adb41ef10acd01f7b07bbc29ad07d8402e5ccc10afb42a71078b02a7307fc81b4be02dc9cc1e3656f00ba733041def5eb0a2dcebcef04a800b406b0a59031a30ae98297a13616406bc02b3b07bd98f01e7c2aa076c58a11d52f59b003f61d4112b077bc1f350aaa81c6806d9c18af062f97b17881e7907adc18e0002c82c560a5881f220690adb07076c419b30ada02b6607bd039c1ef20a2b81f640a5981ab9068b02ab5078e02f47a1856b64282a3839460748ee175d2c1069f41d280cb8528041aac0cf84f8820ab8db8c1aee068fc384ee01d67003902a3a06607bc41ab60a58d68ddb9dfc59c1bee5ac066f0a3c19fe06dec00ae0a4f81cff07d801e345670ad901ef00a5882e42aff1350a2a81eee12e47a7ee0759de94ee01b2f181a6a13706ca41aec078c82ae13c19fd002b4293d076b01f3f (cond (Nat.blt j 44) 0x116d95c843a0657290e81c84db2b0690f6cac10709c1aa117c0180f706fe85f01e7d0aa882c695e35b00aeac28710aeb48f45a9e843070e06de5b69d281241b710a6d1cf00583d4036a18010aa8c2ba807de859c1e7a0a9fc2c665e05ad16322100da8710488cf381c38060cc1dac0a6f4217906db81bf8079dd0cd0c4c0029b006a9325b612c106dc81bbd223c64db2b05088040f0ef079d42a7a0b1856ed6a02af20aaf02b220aeac2ba90aee42bb51b52e10a6a41f250a6ccaaccc41dee0a1a458856e50a6b65729d281076c5684182e1ae00dc871047cc28630a5bc283b1c1c2e070c82a7c0ed84380429201f91c00eb301e710a9d82c3d5b75a40ae9c2ba50aec4af41f210a6bc1ab2067a82bb52a70a194cb42aee0aae05c46dc1b660a6d41e6f242a7a429075c08af1b6dd2811f00a1801c2b00fba75041c2e1f606fb90a71bb612810c02dc80410a3ec0a84db2b041a71843db2b0400e3102b7d0aea4ad41ef90a69c1de23250b0e45ec2af60a594296196db74a0459c1be50a2e81cff068c419ef0020adc400e00770adf0d07bd81fa40a2d029a40e10dba628046076f81907101e310a9b820abc8906be480a4f52c8297d06f881cf63b716407d07b002f42f8b07e883078c02a6d07bd029a2076f43cc1ef60a6d002e5c8c10aff828e1076901d0bfc7cc1e6506bec6d05982aa2 0x10a78c29bf0a6ec7b01a6022f5f0ba6f74b0429fa070fdcc87841bb707b004ec1f02ae606d1fd0a8841e3a072b029eb101ee10b2b589d7d02b260adb82aea4c6f888c2a253860a7e41b22068e879420a2c418a70723aa479004e81ec7901e391ad7e42220aba42bee0a2d01fe00afc0a801c81c3d1bf086a499cfe81a01d9cd01c7f5ff070991e01dc4801cc7811e81c3f001c7a77f06406ed0007900db7240428ef271004d8e1fe1b90ab941ebc0ab842ca86225ef0681f80a7f01e350afa828b00ada5e901ee00ac841e782429f4286f0506e070e54b04071ac1c7794da72a072769d2817b8001d1cbd40a2cc2aa6004c81cc1eb80aaf42ca45fe5eb07af028a8061fb276dd281077d83250c2017b40aa8c293e94db72a041cae525070c8006e12e5e10c28a4001b9181c8c1bf90a2b428250aa80006d12c1ee0a7c81e2b0af8028a617f7c688186c1ececafb7b043d4e071b11ae57190e811a4460453001a44a41a9b1eb0a7bc1e28071e829b907abc2ab40b1ed7d57882bbd07ebc7bc29e30a1f45e419be07fe42ab80acf371c8424100c732504032dcd810aadc28340a281dd02c7c1be0abc42af30b0b6996dcac1fba6539069976cec10ed23d061bc1c260a9dbb6c842411a707990c00a864706a1b5d2c1864a72b04286d00a8423041bea178241c3f070cc69325b6d2c196ca74a0429ba)) (cond (Nat.blt j 46) 0x460621c2b260a0942cf7264005410204aa428bc072a43b6546017e7062dc28fb07dd41ce60a6e4acaa0f6cac10020630a3f400c2b790040acf00106801ebc0030ac900082cb70037828b9003741fba00327d0150aec4051a1790aeb1d709f81ef30a29c80a8dc1e7f0acd040a6b4d081eb5382b70301ebb7e006d0190a2d002a1cd4107cfc29bb23407e8c05da07bc002cc80c10828b107cf41fa123200f0b44980c2a32142ba75c6b89d4286424746c078078f42590c20107d8404c2c8f485c8d07bb028a00b2956c25532cec1624062c42b680a2fc28eb0adc82901f3f1ea0a69403d10b017034b502cb90acec7cc8808e01b7707ce028ac07ab02b67082a2e623062c018c28be0a6902b7107cf800af40b0b0287fc1f370a2ac2ba24d21a92700a0fd6b49d041f908df01cdd942835070ec1f2742f76906e005b8e0af3c907aa82b650a3a02af30a0e01c711f35ac1f406fa41e42b4283426a0728ea1f6cac10a68429251c1f27065e80345b02b4707aa02b630abc500a0d81c6f1f10a6a02b7f3c28ec0064323041f31761065e01f6f0c963180658f6cac196db73a04297c731b20b0401029f600507fac0142946dc0102901cb400307e900082bf5002160078fc00a00a88c1d7407dd4cc4013e06fec28fe7e5078fc1e3d078cc2a22334001f44f41f82b700aba01ee30b2bd8a57d81bc3 (cond (Nat.blt j 47) 0x480a807907ef42a33a72db1b042078d41b3606ce02b377e70a1a11a0192a2f70ac944982b790a9b14e02bf932153b003201c5811212a082901dc9c52a429337e37bf072d42b240a9acc840089c80144a020a91e70660a59c1ae67bd06eb82aa50b28c8f46c4014406e0654c28c9b09bc1cfb070902d018700030adc00082d270120a40c20720777e0073e000ca0748c00c1a505c008781e06088014d0670a010e1200630600ed952804186c2bc2b607d9a54f2cac1062f029270a5f429f90a9ec1d5ecc1d01c01fe107e8c19ea002261002072f80081e83c800980a4bc00f81b80f90790600752aa66b0a9d9eb898428fe081cbb0a2881d3706fd81862006dc3dc3e067c1e182a966a0a9d5eb499018b6063a48f018650f606f07cfc1c3206e0a5dc29f307df41fbb0679000c3dc036dd1810034c1ef60020b3c8006d081cd64d40f307c0a798296a07b33b07da82b3d0610a1f02a70072d5ea08dc1941f78066fc1fb606c06906b001b02d2126e30207e8440a79401b00f154980988acc18e2079e4cd9eba6a04034c581bc6b81ac8f81ef00789c988896ca83a042b720acb0282b0ca863805da88f82c6a2692b423d2af0a4881cef201e3d7ee953db2b041cf0073b01b3d2b87a87caed0a418eb0b3bba7f69a810ab943981ab10ace657b5d2810a8ac29f70aee13dd3eaa0b5c6c10051a70e8 0x100309119fe800d62a2003207060d80082c3300306c0aa9400c18538800d628196a0023c2a01b6c0030adb000cae400c287b0030a40a4f000da328002659ec0068341896242d831350aea02a7b0b0a159d5a8cc000d806fdc00c2c82a3f0037c2a6a003781fe70050adf40102bf4004389bc0102b2c00406f0a4f80141b4a0f40042590f20030aa206cc008a07dc0014298731607318b607aca694))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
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
