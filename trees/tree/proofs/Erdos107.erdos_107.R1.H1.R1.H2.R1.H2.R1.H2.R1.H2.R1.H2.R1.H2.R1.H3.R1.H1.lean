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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,false)],[(1144,true)],[(3567,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013900fdcb104013700edcb504013500edcb304013300edcb104013100dcba304012f00dcb9704012d00dcb9504012e00eba9004012c00dba9204012a00dba9004012800cba9404012600cba9204012400cba900400ff00dcb850400fd00dcb830400bc00eba850400ba00eba830400b800dba850400b600dba830400b400dba810400b200cba850400b000cba830400c032e61410021000ab0ed00ba9840400a900ba98104000000bf0403fb5d010029002ea1dc10028802ea1d410028002ea1cc1002ac02e61c01002ec0372d8c1001e802ea19c1001e002ea1941001d802ea18c100f00c97640403802e1d90100c00b87620402802e1d80100800a87620401802a1d8010040750098764040000000f041c80261d881002880372d5c1002800372d5410028402ea5481001a80261d501001f402ea508100c00e87400402802e1d08100800a8744040181800261d101004780261d0810000002bc1008754504006f00a654104006d009654104006b0086545040069007654104006600ba932040000009f0402ea0cc100c0098736040280261cd0101e0065433040600372c8c10040098726040000001f040261c90101500654270404c0195094101100654230403001cc848100a007321004020014c8481006004321204010010c84010000001fc1000006f040000005f04000013c1 0x4022223c0c98748040307c403019c01d50dc100a06d0075427040201d401d505c10060f10075407040107d0025d51410021f40021fc006f08b4261d9201009802ea55201005dc3fb70e01005d43fb6ce01005cc3fb64e01008e03eea4e01008d83aea4e01008d036ea4e01008c832ea4e01006a87ec261d8e01008b82ea54e010068c26194e01008a82ea50e01006e47cc261d0e01005f426190e010089032ea4a01005e426194a01006c47ac261d0a01005d426190a01007f02ea54601005c426194601007e02ea506010069c784261d0601005ac26190601007c82ea4c601006ec261cc601005942618c601005e02610c601006d4261c8601004fc26188601005c8261086010078832cc860100780328c8601006f8324c8601006f02e4c8601006e82a0c8601006e0260c8601006d82dcc8601006d025cc8601006c8298c8601006c0258c8601006b8314c8601006b02d4c8601006a8254c8601006a0194c860100698310c8601006902d0c860100688290c860100680250c8601005f8190c8601005f0150c8601003cc26194201005e82ea50201004a458c261d0201004882610c201004fc261c8201003f826108201004ec261c4201005b030c84201005a824c84201005a018c842010059814c842010059010c84201001f403fb7101001ec03fb6d81001e403fb6d01001dc03fb6c81) (cond (Nat.blt j 3) 0x100683f9d0c241005fbadd0c2410058add90c24100e883cdd950c24100df3b72c824100deb72dc824100ce6ea1c824100cdeea18824100cd6ea108241005dbf9d08241004cb5d90824100dc838dd950824100cb6ea0c8241003bea5cc824100da3b72c424100d9b72e0424100c96ea1c4241005c3f9d04241005bbb5d04241005b3add0424100d802c5d9504241002bdd94c4241004d35d0c4241004cadd0c4241003d9d90c424100ccb72c8424100bc6ea084241002cea5c8424100285d9484241004bbdd084241004b39d084241004ab5d084241004a2dd08424100391d9084241008f03fb72a01008e83fb72601008e03fb6e601008d83fb6a60100bec3faea60100be43f6ea60100bdc3b6ea60100bd43f2ea60100bcc3b2ea601008a83fb6de01008a03fb71a01008983fb6da01008903fb61a01008883fb5da010098432e1da01008fc32a1da01007f03fb71601007e83fb6d601007e03fb69601007d83fb6560100aec3eea560100ae43aea560100adc32ea5601007b83fb61601007b03fb5960100ac42ea59601008a49e8261d9601007983fb71201007903fb6d201007883fb69201007803fb6520100a943aea520100a8c32ea5201006e83fb61201008b49fc2ea5d201008b83fa1d201008b03ae1d201008a832e1d201008a036a1d2010089832a1d201008908f83661d201 (cond (Nat.blt j 4) 0x1011e7aea14a41008aff9d94a41011d7aea10a41011cf6ea10a41011c6ea190a41011beea150a41009b7b5d50a41012bbb5950a41012b3ad950a41012ab6d950a41012a2e9950a410129b61950a4101292e1950a41012887cfdd950a41012807c79d950a41011f87bf5d950a41011f07b6dd950a41011e87ae9d950a41011d3b72cca41010cfaea0ca410088f7260ca41010beea1cca41011b372d8ca41010aeea18ca41008f3f9d8ca41008ebb5d8ca4101096ea14ca41007e3f9d4ca41007dbb5d4ca41006cfdd94ca41006c79d94ca41006bedd94ca4100fe6ea10ca41008cbf9d0ca41008c3b5d0ca41008bbedd0ca41008b3add0ca41008ab69d0ca41008a2e9d0ca41007b3dd90ca41007ab9d90ca41007a2dd90ca41010a05e5d950ca410108bb72e064100f8508372ea064100ffbb72dc64100ef7aea1c641007dbb5d0c64100ff05b5d950c64100fdbb72c864100ed7aea0864100eceea1c864100ec6ea1886410069bf9d48641005879d948641004fedd94864100ea6ea108641007abadd08641007a36dd0864100f984ddd950864100f83b72e024100dfffaea024100df7b6ea024100deceeb72ea024100ee3b72dc24100ddfaea1c24100dd76ea1c241005bbfadd424100dc6ea1942410048fedd94241008e3fadd0241008dbb6dd0241008d0ea372dd024100ea83eedd950241 0x1016d18a61c681016c94a61c681016c10a61c681017919521c6c1016fd960c868101780cc5951c86c100cbd94dc86c100de990dc86c1016dccad95cc8681016d4ee109cc8681016cd6d9518c868100eb1d0ec82c100ea9d0ec42c100ec1d0ac42c100cbe5caa02c1015d90a61c281015d08661c281016a0be5951cc2c101698bdd951c82c100bd594dc82c100d8190dc82c100cf9905c82c100db98c5c82c100dd10c5c82c1015e8bad951c42c100ba594dc42c100cd190dc42c100cc9909c42c100ca145cc828100b8595c8428100d990dc84281014a7fb2ea2410149d59bb72ea241011e9593b72e62410158bb72e1e4101487faea1e41013fff6ea1e41013f7b6ea1e41013ed4eb72ea1e41013e7faea1641013dfb6ea1241013d54d372ea1241014cb72e99241013c7aea19241013bfaea15241014c3ae995241014bbb6195241014b3ae195241014a939eea195241014a09e7f9d95241014989dfb5d95241014909d7edd95241014889cfadd95241014809c76dd95241013f89bf69d95241013f09b6e9d95241012dfb6ea0e41012d7aea1ce41012ceea190e4100ac7b5d50e41013cae9950e41013c361950e41013b88ff9d950e41013b08f75d950e41013a88eedd950e41013a08e69d950e410138bb72e0a410128538372ea0a41012fbb72dca41012f372e1ca41011efaea1ca41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x406ff470765db4b0406f9cbad74b0406b8ba8d74b0406f5cb5d74b0406f7b65d74b0406f5865d74b0406f365da84a0406a16edcbd874a04067fc5d874a04067db5d874a04067b95d874a0406796e965d874a0406e7a65c74b0406e565cb84a0406e365ca84a0406e165cb74a0406bf65ca74a04066d96c874a04066b95c874a0406b9a65b84b040674a86b74b040672a85b74b0406b3a65b74b0406b1865b74b04063fa6b874a04063d96b874a04063ba5b874a0406396a965b874a0406371e5aa1d281018d656a1d281018cda8d96a1d2810023f0018c19a9a819661d281019eb2f694e81018e6a12dcec1019e51c9d2ea4e81019e1952a0ec1019819261ce81018f95261ce81019c99521cec101089d4facac101199d0facac1019a372f9cac101189d0f6cac1019932e35cac10188eea35cac1019919535cac1019899532cac1010e1d0f2cac1017eea1ee8ac1017e6a1edcac1017dea1adcac1017d6a16dcac1017cea12dcac1017c6a0edcac1017bea0ed0ac1017b6a1eccac1018b99529cac100eb65ce9cac1017d19261ca81017c95261ca81017c1ce61ca81017b94e61ca81017b10e61ca81016ad4e610a81017f99521cac1017f0db5951ccac1016dea0adc6c1016d6a1ec86c100d9dd96c86c1016c6a0ec86c100fa9d0ec86c100fc1d0ac86c1017ad968c8681016d99261c681 (cond (Nat.blt j 7) 0x101db76ffb6a8101daf2ffb6a8101da72ffb668100182edceba9a040060a772ffa2c101fa32ebfa2c1016e3727fa2c101cffaffb628101cf76ffb628101cef2ffb628101ce72bfb628101cddef2ebfb628101cd56b327fb6281016a367fb228101fd772fb62c101ed32ebb62c101693727ae2c10168367b2a28101eb9fb72eb6e2c101faf72ff9ec101eaaea3f9ec101c8faffb5e8101c8727fb5e8101e92ea3b5ec101e8aea3adec101eff72fa1ec101ef72eb61ec101bdf6ffb5a8101bd72ffb5a8101cd3afe1da8101ccb27e1da8101ecf72f9dac1004d76a79dac101dc2ea39dac101cab6fa1da8101ca32fa1da8101c9b6ba1da8101c92eba1da8101c8b67a1da8101c82e7a1da8101e872eb5dac101dff2e75dac1004872a75dac101def2e35dac101ceaea35dac101ddf2f6a1a81003e6a76dda8101bc1dcf2f61da8101bbb2b61da8101bb2eb61da8101bab2761da8101ba2e761da8101a972ffb568101d9f72f9d6c10149773a1d6810148eeba1d6810148767a1d68101cff2eb5d6c101cf72e75d6c101cef2eb596c101ce72f6a5681013ddcdf2f61d681013d72761d68101ccf2f69968101cd1299daea568101cce997ad2c101cc5289d97ad2c101caf72f9d2c101baaea39d2c101caf5979d2c101ca71979d2c101c9ed979d2c101ad6eba1d28101acf67a1d28101ac6dba1d281 0x1fe87309044ec05e36215ed0640ec0c7d86a03f2d5201009817ace8d523c23e0a53bb13c00ba6520402e995010ba65280418c1dd632407806506b72b73146e47a00ba63604e17c0fcb948043f2e4e01060f402ea4c010757374b20954318042e950e010c18d733c2fa095310804093a872a0552a1ca81653872b05d981e6e76196815ac5a66b3d86e74b04022b06d792a0ca9da5b5a095a872a042e548601008b48b16dcdbc898182b6b067e66c00b9650043f2e56010096512043f2d96012ef13206306d408d4e8dca849802e591010b9642804d0b963180442a42a267b73d94a872a055fc2e50860100eed8721904c90b98150c4201008807fcd887e47f5eb43fb2d2010fecb58043fb2e6011ac79107c0613770f80fa0ba6538055602e590e012e1565aa1ce8100b963404566a6382256fa4611a000b5434042d50c2016e82f5273ed872090401a41f095a873a0510b95408042e54c60146a2f85346ebed87109042e4c4201b4ca93a064ea1c681007b4cbc7a83f2a56010fca938043f2a52011e5203ee996010ba6518041a4ab8ced8732904d8652a1ce810e36e300b9654050f42e550e0101880cb42f863e509542080484ee53893a642a05bd001bf5fddca9639042f9ab0035d91413f43e000ed87505e6245a1dca9329046ddbbc2550860153101dc7b3fb6e8101dbfaffb6a81)) (cond (Nat.blt j 9) 0x5d9c2d8007352bd54e72b042d04a9d958f802e26636a16b742513813016c2e007712700ed873050f003fa1d411bc4390a30a40e60fa1ac3a70fb0e87ae1c8a8890f0ee41ed067760730ba53180588845645380b4310805fe2d3694e8162e06c06f06e00ffcae84850dc6e01fdef829949522600039c2ecef8df829802ba3fd2b80ff4351b60f43a10f50e27a80e007e0ba6508041f0acd1d99e1ab819802e950813dee94853fc8f0e0e40b800d872504ed0fa3b60842410cb53080460ba643806d76992810b2eda6329042e98c60100b643a82b04f0964318058ea086813b209631080402ab2a90e53720e654a873a05eb13c76979d2c10b17770ee4242a362a6681c1dc60b96408042e9902011a5da6e74b0501832e54e0177732200a90a882f8dac2fc2b1dc98ea1ca817a543a872a05ce198462ff7ba77446d7698e81b5da43a04bda4e72b04b0ba4218057e4027b0a30605fe6e17716ef409e41c02e94c20127f14e95ce0254842010acb3da52a054aa1c681002d82fee76996815f2eda6409042e990a0100fb4580032d510124a2d5c93b0a80db8cd0d7ad6b307ffe7210906d36a4e815e207f782e948601764730da5e72b054ea1ca81c9da53a04026c3af2660e24292201fc1b217e0cb54380432d502010cb54180432e592015673613330b80cb43080658ea0ac1b4d873a06d3658e81 (cond (Nat.blt j 10) 0x1061943b4186f0605ea1b80aa12700cba5404282e975cac10cb9318064e94868101fb0db418e407500d74250582f50608419bd06d4620cb921805ccdee1b9dba6e7618a81621870b04e954a83b0656a192815418680cb95280432e54601643872b0656a10a8195a821a0656988681242af29b5cac1096421806d9360ac14032d90e010032e55201b95d73b044a4182d3bc1281a006e6ae421870b047f0ab86c9d653a05fdc03374b123a062b9f7a4061c0186e061a96bced55fcecd20cb943804aecafee5b5d2c10b093a842a06e575d2c1407b9d864a04484ed04805c419bb6108241642870b04032e9981ca6d84b045b80ed86219042588420128025909017a3ed864290404a222b062b418af00eda8505c95aec691aa4706180183a57f56f93a862a04ac6a575d2c14c2550c201db86219050436210a05dec0065c9234035cc9417b9a94d73b06e135cac17fb0cb84380610f5cac100bedcadec0196c00873250418710cb9658048a9b85bd5d98187e2f40e5134126060b1ee9fd9fb15c42ac26150e010cba5380466e16ab1740c4f53e61535cac16ac1c066f66b7762a0b86d74b0432e19601015aae7550e817a6135ed72109054e2e975d2c127811d8ae7594e810cb653804dbc6c04cc98998405647a152c0babad865a0460a5421806d535cac107e00cb654047ef2ff9da810c066063a 0x41872060c8fac18b80fdb9380402e58c010095312048dc3fadd2010fdb6380403b6ddc12ae5390ff2ba5375f91e42aadb9e75b05c83136a4e811fa0c4310805980006389fe9d853eced0ee01960343f6e5201066f0740ec512a9508bc7e12fe8721905b4b3479703255020173276996814b7eda6429042e99060100ecdfcd3d0ec54e818771a01c18e7061cc6ec7847bf2761ce810628018a6062c03c84c05958ac5984dbae76b0432e98e0117322617a0f11285f701fb445b07241f600eb9fb1cd54d418724ef105ec021cc9c106384186f1b51b61c039d91415ad7211f300eb1fadcc93b01931edb872904e883f6d9601279107fc3abfa1c82415214a3db9e76b046d879003a47a310ad0800e98182f064adca9c89c91d91ce1c9859003fb2c010e3063f1fc9e85db42b4ad8d5673a23a00cba6580457382217aadb87219076e1c824100742110518479c55a357b4a17370af060b1af42b800629cdfcdecde46ac5fc01d0804143f0964208046f425504201dba6429050815c91f06da4e9906811a21b61a8061e17cc58d1fc3bc324c42010bf0630ae56c23d00de5fe01920063c0284aa8036a1dc14fa0cba76805cfddcdf91bcc18a2060b3ae9c82410679cfa819b4060ed6801f18f88bd3c09e41bc18029c1dcb3b0b96d73b04be818622539fb618ca410af7f195a863a0652a18e816e2)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x45fc042c3367bd00dcb610509419ad0650667aa3c19a300cb9660450096434077258c6412300064313049881aa14ac26e001876064b81823061d01866330066a0180025d8c41063bc9808cc984192367e387b842312250a00a852a4e6149945e97e3ae950a4116a93a541a043b42ac023e064819ecb061888c018f606691c7418b80701efc9dba5a0419350638403ae94c1072c9d543a0403b695c113913b66538dd07b43a003fd060f4fec95787f02732f913e1e01e12374e4488948ac18eb063c45676174064dc18f50ba5408042e95060176c4f64bc1ac2271aa1ae1adc4da53a0403f71bc060e5de0183b063ec32550e010f61e263f0631701731671a41651681f75231eb1e622923f773064a85fb0f694a8117f00fd9dec197877577d072065811414dcfd097a11eb3f21c03b61dc15702f11b71b81fb22f1ee4bc2ff1b623000dcb9105c487f088803f2e501067d81a2d0638418e70fc9548048b9d063c05859ac5886f04e06fc7807841926239c9d865a044b4000eb87304b84f9c7a003ef3ee77552f3e8773065c0825eac73ea067b4187206181edc7903f6e56011e52630654b42bdfe87329044b47d0fe5594ae01987cc7d47a018ae0c6e51a7176a4e81062ec01e906337c4e90c543080403e876f5293e676d065a803b6e1c100edba705d95ee418263402a54d4100a96350419fe 0x51d5fd01868064ac1ae717d27d0658c7cd1cc18e74710c38313698e8107d065b1bb40063951bc19672267f2066bc192906b945ec187c16e069940369d90136654d00eda75057b09062fc186e23e2ad066941931065bc38cf2256ea401cc86b4260daeb76a04283adc842411ac653b72b0403fadd41c9db65a041df6ff9da810018be1344ed3e02b17bf008f1195fa018ab061c859119cd948ac8b49881b4ec70f61ca810c952180419797b800933a062e1189f8df9419a2061bc584dc0306a268066a803fb2c410700018b6460064e07dc18fa061b44fc18b206185fbc8c4a8019780649019620b600c9534047ddaf05f803b695410646a917f3b807212c2310018b1065a4dac506285d064ac9f09bca996f10ed0fc9b49843914f1488394a842ac025500810e56610659801d0404156032927b2707be064f42a9ae003b699410aa2276310ab56333a1b3062b06909c84a0398043e43d2a25b817d4374390638418af060988c88d402594c815f95732b23385237f917d071264469064a8193e39a95a8cf80b202590c2011a81b61403a1c94126623a53f56d4fdfe8210904314c42011ac0c04b41b50649f17698e81004064dc0190c9c12334f94b11b3065b019247af1e3c5da43a046d86d40064d00190c4810ba4318048bc6bc0064c418fd4291a417f17e1ad23b5340c543180468717699281) (cond (Nat.blt j 14) 0x5680186c098521805afc199bbc8bc1905e0fc3ae990a4154f0755ba5bc17e6cc7f877254cb63a04010c4001067d7ad8c424133212beb8732907a1cc8241063ecda15dcae76b043298c6010ca641807ae98ca41416320a0400622b72b95b35f30ca643807ae1c82412f81653f8063ccd360015c018a8622063a18901a67066847ccae41f4c9c32e95201067a03add8c03b295c13032950e01c54e72b04e00dca55049d473780018a25fc06ae45c003ae9d410699818e15fd0698002ea1c416a65fe065e55981d432a196011f1edca879043f72a60114371506010dc5438056a5cde18edcac1066ec5b4054cb62a05532dca81eb6210904dac1971268b86e72b04000a8650052d14e59e40060e81a3700eb86504a0feb658044c402e194814b05356750019b9061b97a048cdfc1aa513c06b94bc4be04d00108404106ca8182513c7f10054315050e55068142200954340402590d8106680197a1003ae99410fc12963a842a052a05cddc40064cc1a2b06090192b7feb86e74b0418653fa37241fec4a56fc1aa30619d0a108803ad9141eb6410907a1c842411baeb421090594e9cac127253cb42a044806c43714c6010fdc538043c2e9b9d2c12f353a641a0436e94e01e86f74b06eba1968101fd5fb432d90a01eb6f74b040064b41ae917f062805c818340ca953d018b70659dbc5d873a040 (cond (Nat.blt j 15) 0x41878dcafe8b04b06801fb81a732b54334b10cb721805532dce81065b002dcc84194d873a0653698e8177977f065ec65ae1cc8241060061a64cb3b04566f0a000b72030698f2cac1061b40065c94f418287260da641805ccae02c1a63b82b041e801838c196e42506090700b7325054f2dca8195cb73a041a38001b3e064819f08a81981ab9063986d50b41959e818dd73c1c1bb30b732c0a614432e626b872109042f819694207ff0a9721b80b040062a599418a724806194c063ec032806ce818fc67822606206ad418e21b14290616767d97380dd901baf4331ab0bb624622066e41cdcb0032a19015052390019b127255ce94d76bae1a81feb87290403235ff0ae06cd418f7673221741ab0062f41ab632563f06284021c80c11436990e0142c0e906bfeb720904193c00b8723040a64b72b06992e0ac16f2feb8209069b2dd281dcaeb8b04372996010002a1c941eda8729041831061e4036a19010da8658058bc36994e012f4653821b04063e72e1b25ac06bb469773ae9a8100a86520548d5e16a1cd15a002e9c841ba721090418285326e20772212ec6282ee5e60dc6538053895857bc182301c8199baebddac106a17e001930062f05c4fa41afa6381e600db955041a74062858d418fb069e81a6600fecb50418a20feca98041aa0069f8fa803b6a1c106bbc699806b06dac1b69 0x43698c601001abd06b85fc019a47be064b82e55060152c06da018432550601061901b25070b99c01be8066a04b43b4037255413a20ea00dca900438c196c7e21419f0067b952e1ca8154b873a051bc03fae1410a01fb4ba0720018e40ef060f81ae366a7ea101ab15f69b9cec117517806cfe7310904e069cc0067cc1923124065fdbf5e7bb7e34ac1280985418041c246667e6070c402d8c8417e9854cb3b0403721401066a470064217041a69069d5da00218c841feb832904206316c07206e0ad0ac067983e9fa97a8006998182192dcec107007e01bcdee528838418b70e2ba6410905ae0406500b87330418b9061ed7958c6dc2c12e40699c3e406397b9701bf63adda811647019e57618e8195da63a0418b27e40660dca6480428419bb0ef062d58cc05b07a80a700da65405ebc1ba9065b4196b6e72b722806c9019317b56e5239065dd8cdecd106b901a7c679483c0369506013c70af0d95418048c42b0036595010bd1819a4d9eba5a0767adda81a54b73b0500168d6d1ed805a60658db85532e0e816bc065b818b8ba7320905606f8e5529cec13ab069a429418b4832b70b06536a0e810619b6a3adec138801de01dc0194c8c10054326041bed0064326058841a284dc9c292992dcec1a64b32b0418fffeb732905e8803ae1d412c1a81a419a30b77a75a700187c2c7c019a2))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x13326b966d081b6201ee019e452d06e9c58c1af5529065e9dd81a2806db51fdb63b2fa3ee06498bf6e139cac1641870b04c897e6572e12810fec658043fb2560121ac51c64e72b0432590601dc9eb6b04371906010fdc9580773fada81018d1db0cf0adc31908201b96e74b0725b9d2c1dc6e74b04372596010fdc6580773fae681006846b6d939cac195a642a04006cc03b84f419ad2ab7eb468624001a64065a0196200e7545054f0ef9dfd3c01b6c26076173d067bdcfc1ba2071d819350aa00421000420eb066a85c44b5fa1fe9884ce9400182377d06ae9a9cecccced539cac116ceb8f76b0419a74f000eba55054ea18a8132b002a0406c840190c84112fa63b72b0419a20e70e306ca4006ab018fb62b12632b6ae98c4241b86e73b041aac017e9fe81b3f73232227306dbc197c06081cc0a9019e206dd538c18b40c193a67e071a44dc1a20067f97c57dd7d418b67b44a132e3332773c40e73b11521881c2067f14c53b52dc913b0af0a7017e419ff062d418b3004210205cb819e07fe2a21355f373006dcc19fc47f7f84e15ef32c5f52750719dec839419383313af406063d8484025504813003259501dc9e76b0437250601061b01af1105359e08a0480e467065e04d048448848c49049400b052a16e6b51250019325e932b3a9063c0186a2c3ec1aef22694cb63a053918c6e02c1 (cond (Nat.blt j 18) 0x152c2eb3d3c02b07e8bec03b698c127200eba670418a3263db6e74b0422372a24b906c7ae001abd7312e7060943b01c2eb85e74b07276e1681db8e76b055ddfb1fa8186c06bdcaa41b3f72c2aa510e0ae4ab00295048100e73250761b9cac13e40cba4180761b9cec13a0a4b863a041b6306dfca9418fc001baa2bd068857a8c9419b14ae4e922c067f5f95f8c1bb606bc0a8a4e950a8130006ea1fe41a2556e0708819e10b606106ef0aac1be430aecae95b08323066bc019080c1099ecce81966371019f81a3b06b801a6700da9520419607e04f30698258aa02c126022662e2f50c54218055cc19f6c3d962a041bac001aa867967a067f819b4066e81c307f40af6819f657900ca9560432950601ba5e74b05fbc1bb22a100fedb004ac15841bf72af06ee4032615c10fec8580419f2068c1584010841c106e0054210048acd281c70068e96d43fae5601064cc182d7b34e6428964a82b048cc7e55fd4bd88580c5420805dbd52e9ca817602e6721a80b042e5c8601db9e87b0559036e596010019a907e6643237ab7a9064bc182b7f1373301afe6bf67537a441b6a6a120c984da56990e811ea0c953180407be533066801bf1068b9984c81e98192c060a321b9d2c1201afa6bb00cb8660432d906013f12d8c9dba6a0407b9067954b81c3406f89ddc1a292eb63c2fb17e0649c18237e977b 0x41aa05e9073bc1834060c97941c7742406da41ae43a62a31819b8060d9906e02c12386f26ee6f86f626842f3bd37867a075d0dedbb00190c5410ca6428054e42c88981c2c06fb08e41a6b26827456c27d4e7dce865a0406f7061bc1a7b5e4073a8182d3a106afc1c3e1fa5e0071e01a31541b7826f075999a803fadd8106bf10903b81c2106eace841d69eb8731905c8c1bf60b600643250515cdc41d256f107e066e8ff9fa0a66d149c54ea10a810c9653804b0fe35ab4ed07c0ee838c2f81c25724f190a8101bc01bf1075941c2706f941be3096521807edc8424165a843a049805843b72b042c0ed02c8eb860bc202f806eb7bf0cb652804ff996a10a81266eb84209041bff3b03aa0c94218065b2e1281dc9e74b042dc023926563d07d3f806edd2c8006bfc1bea060ec1a675b0072d81c64067f42f4a901d2e06345fe428f7279d6c106cbcdb3ae9c42413548149c02550901362061068e990a9c6c106fc919032e992013b95b3eba620907ae18824114406b88fabae1c4241652871b0407ef06c99fcd4b07d8cc529407f0070cc7e03f724e011e493ca62a04006b95fac1ab1067d43d01823060b56881c367390bc1fe7ef1e03320b60ae06e80192d6e306ec8f8cd93ae18ca41001ae34c19ed067cc3c81a37070d08060841c69067bc1bee068c4af57e89c95d74b041bf57403b61c41)) (cond (Nat.blt j 20) 0x1076f01a7100a872304fb8f0fe3efc5da74a0725b5d2c1da7eb2b04190ea65b21b040767071b81841ca600edba3041cb906ba01b2c06a801aa6327074ac3ae98a010eba658076bae9a8112200a8622048f5cfc036a180116c701c01a7906bd45d818277ff653871b046e4196c07184f00edb810462330698cf8401c840010f06ef3361facac106687fac8424106fbc1860324098310804d7e7001c3b737071dc1c6506fbd4a01c71070a53a0bc5db84a04606dc5d843a04dd84e72b04906fc1e8c1aaffdb720907176dd281001978069c5da84a047f06cc0732731070ccd7f072f073bc1841ca506ad04a86ebfae1c241176070f01be64ff075b07e81c68070812fcfa403150d01c5da83a0432588601c5dba4a076a39d2c196a842a0690edcac13f22f765a421a052a80070bc1aa406a9820719c1cbe062881a62069a0ba41ca9061915c485a17254b3192880070b9c9c1cbd062841a610699cba01aab072a0194c071881ae306a941aa33310b23613601d2c92845724073881867063a43981c3206ef03259460154ec5ee0a8c1c3d06fd52d3176e8e81ba3e72b0403a036d061944e1bf0b9832590a01631001c2806e881ca233a4f15fc2762a206db81ae900edb670485600a64208042990860167362906ef4e801d7752e5293e7643871b042d81bf02ba4eb32c01bf01ba5681b7d075ac1874 (cond (Nat.blt j 21) 0x4007381ee1ee49071b01c3a06bcc1a98f16a42cc1cf80b2074074b01b3b283854cc3a07901e2806dd41b37073070881bfa37a1969c18353761734c1c7806bed546010abc8e42b9f4529a4ea106814a0842b71b056073a174bb06bb5968077f06cb81ce75b0f618a8106984006ae01a3e077062e01876edb210904def14f6cac101ec1ec41cb80b00ac061dc19bf7bb0aa06ddc1af11bc1e622a072c82ac1cf006c074901b3306bac032a58410b852a077fc1b6c06cb81a802e991410606320be0c96528041bef070bd3067c802190c0100a864505000653210420792a113d57942d06abc0072c41aea36b22a27e43fadc4241070f95dc182500b7215045883254c2012ea0054310054d9086810eb8658040210c54146b0084103041cb3536210a07fae04241c3da62a0698ae06c1001c7e067840210c9410618819aa072cc1c6b06106d36632606006a0729c1c311fceda8709054a49910ca1c2c146207117d367516320a053e83254420195a421a040071f41bff776077941b3206bd01bd0070072d51073a41af8074b01ab233706491dcdd8dcf41c7700b7415041ab31f5241ca0070a802dc84410828c4181841c6306501d80ac9da86a050d018e806ba81be5072a4401dc5cf83f25960107f5f3ba65329041ca6070f81ae7518070a3613acac1001c7476d76a074a018fb071b819bd 0x7fb29ca4196ca74a0400609c1af7075981af9072b018ed2fd071e81d2a065bc1bef078bc1801c6806fe41be306e9560b82326aa274201abb182074a01901a6b062d43b02e840f0062001a7e27f073f48ef13618e81063bc1a3700be81c77078b01d25501a68c5d864a043b019ef061001d3b064c815084201069e41aab061e50a40071fc021d0841072e01b77074d81d30061ef0f610a8107800d8644041a00071ec1866072d41d2900b7425041d3a065841d6e06df41e23064dc1963075d00372a50166bca8d74b041c3a337da8e76b05f849071e41d290982108041923c3db72a070f6a0a81edb710904187a00af02f8cc9db76a041b70001c214fa06fe41af51760c18693f9001b6a06da01c717b9001ca8174060e419bd2b818806db4006ff81b724f706fd81af200a8545041882ec036a1501071b436950e0106d945c018633f3c9da85a041b68dceba5a0773adda81a54b72b04ac0000721050418e90629ceb4007394ed81c770b2068a00072c8319086017b1b6a128117b3a906894183d071d01ae5063940071a5180187000b421304021c85417a7060b020b02b4072b56b000b206347b4a501ef02dc18a2067a81dfc072841b58fc2d81cfb0b5077074bc1b3e06e881b7806bd8c101cf3072bc1cab0a195a843a04d942902c01fc1b82b41ce6071d0182706ccca9363add281))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41b2b06595a8419a30d963180658f2cac196cb73a041b7e200073d01d7e06b841db81b8061825b2a128196cb74a046c002dd0d4106b93b23edec112a1f2cac106de01afe731b20b041925677001da1063b0ca43590860106dd75bb21281843cb2b040073ed3c81afc063b94bc1da9069b842109046b00061c01cf94c3b254601666064d43fadda01076b41db7234066881c362e7075bc1869601da90ec95380438aa3adda81641ced0739767aa1281dcea84a04372a120126bdcaeb7b041a7a073e424e807906bc81d7f0639000619c1d680788950096502041943650860108196306da41cfa0638cd8945c0075941dff0dc4308043650c20143ca72a0418bf33e06d9419250658d9840073e41ce5064981e68066a01a28069b81c2806f901ea00749440084322041d600618c19f52b82e62c3b255201001cf60689c1db006effb6a10a41332073841922079901a6a079f01a2406f801be4066901be8070901d3f6c1df7062981b6406ab01aa00098430041d640c406ca41ab1063941cb406e942a44801a27a84cb2b041870061b13f03c48a9328880b06ff1b9c006ca4c881822064dc1cb2001df300ecb730403b6dcc1c9eb76a06a32dda810631fa0ec9508043b250e0100dc952041bf32a86be181b3507398cb8593b2bedec194ca72a0480d94208040365910100192a95a720a0436590e01 0x56bc1d285a106cb43d002590981077dd6f190a1c6c1a62b71b05c905998f8006ddc3ac1df00ca853804606fb327f9da81db8fe7b041b20c9db86a0402194c01421001cfa531060c06c81c6116c0e2068cc006cd139020c4881b70001ca3071fc19fd067c5cf01c396af7ea72847e001d6307b901d39073dc4075fd4e81b324e206c982f0193a07cbc1df1076a51cc3ac1c34070b81c2c070c11ac79dbf4192629ad1a4b17b70769c3071d86b0207ae01ca2067f118dac1c9c0070bc1c2d062d16d43f41c3b001cf507b8802610d01075f0192300a8430054a819ec2e2071f832e90e010a50fb56300ba841041c760609cfdc1c38d9eb86a07ae3dd2c1001de80709c1c250e207c991a818aa1685c1e6e067cc1c2f0a106dd41c79060881c7300b870305086dc2c195a862a0765b9d2c156596cb42a04365886010018aa741d81de9781b49c1c078077cc1d41de5066f9a841941d02e41c72065c01e818a5323071b01e65076acc841afa143c0206cf8192a077841c2407088a400076c81d6206a07af81b750086433041fce0a1065d01841ba80dca868041b80062981c9867d065b01a59077941def26c066e81c6e062841ab4074d41e63cb8eb7b041c02d01d41c672fc2fe07699eb01c2732500c9650041dbf0bd00dc652041c6f06d5c4a01ae75036a192014460d96428041e0a8d4f81ba5) (cond (Nat.blt j 25) 0x1001db9700210c8c106dcc6d16bc1ba7537075064a81bb9318581cb70a607ba9c06306ddc1aa906dec1d70073ac1cbf072b41cab13e1e62ee064063f0197b2642c1cb34e206dd42066ac1fa4079981dfe4e8221077001db7074e82941cb24e106a994d81d019292d754bb4183d13d5ae06ee01e3906fa13ac6a01ded246f6576a12811fb06a8c5803f654e0100c5424041d7e078f003f661410c52108041a31c3d952a07f61c4241066fc006484d072b81a68075cde1ac12f078d419e05ee5e0133061078dc1897f1d9818da806a00076b81b7d52d06b06480032a544134b2e300842130568c1bad072a41cab00a9543041ebf06fa01ba206ea97a81e31078e41e33065f84b85f130054302046081a7906d9c4a88856edd001836a3f9ec106cfc3f694e0100a6532040673a5db84a041bf3700068f01ca600edba1041a39068d41e3e760574001cb8071e803729481079a803b72941068d01e31078cd48000749418f506db53f5b063c01a37079b01b01eb000eba7104032a54c15fc06cfc18be07af180096536041de566d4af0dc9538043f254e01076f41daf0f70ff00fca940427a6071c41b375eb001d7756e5018e906de01f36068c01d3b07aac03b69dc10699c1b355bb1a4071b7b6dc8641068b01c722ab2836a10e010ca8438056dfb6a1c64116f428ca8d76b072a3f9ec1077d819a1 (cond (Nat.blt j 26) 0x47f91b10c61c2c107a881e2c067bc9885dd18d8bdc950fccc369b9cac153393a621a057f00065bc1bec091a01bfe1b1068e00067ad8c0be18b49845f00065c81bea57a0b8065b41bc1ec1e41cf807cbc1bbe0ef06ab1d0a233d1620dc95280437254201074c80259488112a16e58183850f358c4dc4c06f8484392a4067b58b037250e016280cb864804183a066cc1cf107890daf67ae128112894cb72a06532d8a81070b9886dc2c1001de70074321042b4196206dd41df607c901bbf27a06c941dfc068ac1b29071add9c1ceb069a7adcc424142b077dc3a41b780e76200b4b8643290401b82fd6280c00e927e06c849e0000feb71041efe6231385386b3141ce5d9eba6a050b09cd0a403adc941077d01a632244246b3863b21b042b00069fc1ce9069e41aff460077c8c89bacc90ccc732900288193706ea13bf73f9da817ec072fc3841afd060a17f41df05f54ec5f8105001ba606c801bae4ed7ed7eb2f3072f83801afc5fc077bd1853af73ee9a8164cb72a0437190e010033627e10788c1b6a06ea84077076bc1e05001bad53d07b064c1279c072ec1ef20ac0611ba185edc963904d81efc1e2106da01ba8eb84329041d01dac07500b8645040076e96c41ba9539077064b01bbb066bc1eee06df418448419ad073cc1e680a1162072ad7e53892956fc2c41bf7077f91d01cb507f221 0x1080083f419b2001df55e43eb7a8061f41a76f87210904012b074381eb506d981eab07bb4282b07df41af607cb41db033c0bd0bb2832550a015e13e800c95440437255201068d7f25cca41073c01a7a069c0ba83250420136e3bb07fb4b89cf41da1079d0ec819fb53bc4da83a0592341b794a621a0652a18a816640019ab06bb41d73424066dc1ffc079c81a7106ccc1e6000eb7350425944201074b419f9feb3209041ab60019a7076dc3f84901bff06fcdac16bc19720ed0a4066882c01cc1e60381eb0078e8d06fb49074ac6067c45b05a3fadc864116e0da85380418aa0086537041ab6069a08cc02a1918166707484db85cc1b61075944a4188006fe96a83a01b890f9065f41e3b201be8101d2606be81fc2ac2a41d2807cf42bc2d81bea06b901def1e80b853f33c0b22284761ab07984037259412383607f207ab01e36067e58ed9f06bd98c1d3d1a132667246d63972f315420a055cd89cb300078e01f8197a06b841b6706d84ca479402a10c81078cc19f66a83380ea17e53a421a05caee939cac1002a54b81cff06d8c7842c82b02d42b4006606fc968838019750770a30a1074803c41f350a70ae06f881f37241d36073e06a48c4252d0bb073f81efb06cf01a019f22622ff018ec1bf15a10bf065d01d8288280ce01bbd078c81cff06aec1de606bc46077c9bac021909c11ed227))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x1067d04891e42679075c41ca307cc01c3b069d41e6c12906dbcaa00078d41801bae07be41c6e079c41963073b998419f30f512106dd91e01fe507ec54d01d7c06dd01bfc687e0b6ba1ef76a06f901aa62a74ed07588af41d763e31e84e0a64cb2b06993acac1076e367b29a81d9ea86a072a3adec1ea8fb7b06a1facac116bdcfea6a041ea51a90ba4ed64ca72a0400789c1dbe079b41e3d0799419ee581ba407bbc5070d0c341b6e075f06065bc1da4070d81939073918dc19e90a806ff01e7d0eb0f706db11b81fbb07e9c1c3e45200cb761041fbc00cb86504032dd8c11682a23bb075a451bb07c3b1181dad1a6076dc4fc5bc48458c00789c1e390798419ea481ba007bac8241b6a075e3b6d0ca41065a81d7f070c41b6707ed81fa2525075b49064e0b166129283e9f816b41a73070ac1f20075841d332ae068a419fb18a80ee65932cac100dc95404eb45cc03719401341db2d6ec74a040077f41db4078841e33078ec19e4301b6207ec41f7d520075a002dd8d4100b7431041b7807b8ffad0ca41064c04843f2546017b7069a83c56901c2207bdca9402dd9141074dc1c35078e0192a072d58a019ba0bc0e843f00c975004031d954113a67f1b406ea49b0ea06b428c1d7f0a7d9ec76a07193acac100fec7504dfc01304c1eba06dac23c65e70f9001ef10a0bc19b167a0a08c1d28571 (cond (Nat.blt j 29) 0x1079c41f3f381a350a2bc196779b841ca600a7545042dc28b0072ec1cf17c1f7607dd0b07db81f6adc95329041ea7068c41873061d4ddc02e5d5016b77ba2003a9d481073881a645e7eb9fe7b0403fa9d4100eb724041fa20fea938048fa4e994a8107384036d67107e8c1db05b7728060e4007ad81e690a2981cb16ad0768c1da1d87210904ded098186936b66f5b507e841dae001e680799d10a2901caf4c1fe806db41e783cb06d30e141da1076941d7f004210304de41eab42457d36907bf4307da56f41b6a2b507df59d01dac5ec7a47242b0065fc186a7656f207ba58e5bcd94e10ac1001e6441088d9c1f63076b0c898c81fa91695a016a001e3707384e2c19f206da41fa022e079d01fe40a2801cab0a1f81f3a3a693a852a045076a81fa7062fc1ca6071b81ae0ca5d74b04dd00255098112d7217a912beb85219041da96223793ad164073ec0078f81e3f06d901e6f072f01f353a107ccc606400b754507276dd6810c287707cfc18b55b306cf01b60071a01c66061c41f735ff36f079841da23611387777a507cbd8a49e294adc6c1006c47a41f3d001fba07ef01cb5072cc036e5d4147c07dc41d7e001ea4078ac1e7a07b072d426150a0167a081fa107888aa48c41da0072901b7022b06da019e507c941e6d07cc41d7e220228070f0007a881e360616c1cef06ddc19646620f6 0x4ec17e037294e010eba638041a6d181efd07bcc1df0632daeb65a04ad436948601a5cb74a06972d0a81075807b80073069a95c94fc0077b0da87a5d8832e10a01001f2107aa01eb307ad41a77077d81bae07b941fe707fcc8074c81fc28f1007431105bdc28ee077ec1ff806f94827ae9cc64100a97310428b307ce950a0c81cff074ec1baf101def077a5cf41ef63a26e9067a00210c9c15ec064f65aa10e817a13b007d81b8d7a4007a881ead07bec1df607f841fed00ca952051073c41b2b077bc282e06eac1ba707bb1bc41d2b07806efc02a1d4010cba75807ae9c864100a97210428b35a90748c1eba07e809dc1cf51c40828a03ae1a87f27632c007fb428e343095cb74a043063f1ce01cb1066f80077b81cea07fac28e107b9dc06c981bba0c1cb0364066f5bb9cdd0bbae1086410018fb10007ed81fe20779569cec569a4f2a0a81004b418f60dc6528041a23001fe4073ccea8193077173eeb8621904007ba81a61077941fe2076fc1b7707ab81fb007ef01cfb6e1068f81a3c6be3a2064d802594981101f737e5736060b12eba621905a9fae1c8641073b8e9c18b1077d8007e901de15b200ecb67041cf6076d81db04dab56ad6f419b333600dc65404d8c4855a15ec0062065a500c1dbe081f7f3e507dd5990007b881fba6b9359cd9c81f6c060e018255e207a981b6f001e74)) (cond (Nat.blt j 31) 0x4442a0aa7bf0c1d75862b71b056f88815a01ff7360005c1f881f602f02458c1eb10c04aa07c33007590029f881bef116b8cf614edcac106dab67ae1681581f280367add68152e07c989001ef007fdc1f33074881d7a0e72f462a07fcc1ff50a4e41d640a4dc1db4075d81d2a0e400da852056d47d41ea92ac073c49d14b2572a12813320fea8480436550e017b97bbeafb76a0767a99681075981eff93d862a04007d841ab807cdc1d6c738075881e360a4c41d3c0a4bc28ed070b818a624a1b8201aa7b8642190402dd08c1075b01d2006d982e81ba4feb4219041d3b5aa077a41af55ac069b81a22101a725b3dcea86a0771bad2c10e23e30e43fd0038060be141ef7001ab10a4a81d350965308046c036594e010758c286c06fa471fd5ad07bd01a6a069b0be41d2d069b82cc1b7d93da82a041de2a82cb1b04007cd4286906f99cb01d36078981f2d4c707dfc223c0699c5ecca44061e96a8007aec1aab0a1a01be5481dff067f01d650b20788c1a762bc24e8036a14a015a0069e773ae1a810a15a7069a01d6d1fb1fa65cb42a054861c2c13b9001dfa067dc1dfe0a3fc1d2a0a3f57e6572d0e816c02d0c941075a07d8007cb01ee006a881b6b072c428e307da100a1801bbd281df76f7065b18a419f4077edc8c1d2d07eb81bbf0a3f01d271b90ca842804ba105225e107dd41f6f56b (cond (Nat.blt j 32) 0x10818a0001b250775fc1e606bc800a3ac1aed52207df41d76001f3307eb01fa206c8de8c1dad0a5ac1ea10a1c8287e0b30a1c0287807a942b01e0cb428360a0e81beb074c4296307fa0282e0a5e828be075cc1c3907dc01dbd12a0a5f01da76c2c028307f00a0b1a501b81df7076e41d6d06ecc1bf306f076a41e3706d8d20a3a01c7907dd81d653b5653cb2b04bf0bbc3a0407d9d5e419af577caeb76a041997ca5729d2812b900286c0a1d01ea10a0d81c7507dc81d616af0a390ec42832079f403724c8193da62a064f21ca81dc8eb7b0437219601101fb1062a62cb1b055997a81ee32b253b85ca74a04007c9c1c6d07da8282e0086426041da286ca74a04dd4ab82614c2010dca858041d2b001af2079c01c2807cfdfb57a179c021908410e90635e806aa81a3e06026b2aa06ac97bde7c4810844890ec006bc028230a09c283706aed216c07ae840a62ba072b9a8c1c68066e6572d9281643b72b041f6706add79039840600028f707ca41f2a06bb44bc3b40261088107ffc28230a3fd12275617e2097881ab5075e01f652000e306ae818c8e57a41f3006aa9e075a41b7100efd5a81de267d001ef907dc81f2506ba5da41d730a4c41e670a0e028640790a0d8283e079ac1c9e2f307ff0282007fd028a60708c1bff07cd81da30f00a5881d6d075f4bf5207cf1fdc1d29074aca0e9 0x1073e41a6a101ff407ff829f80779c1af206b07eac29fa078941d01fa567100fb8710424b37261ec07bc1cc819321221203b612312412507990bc8006df01fa966f67007e8c1cb507fb028b2061d4196b0d9a41eb31fa0a75f672f07f9028c0072d01b7b7fb07ea01c41b6d1c1fe318196c0c1fa266e662872b10b058ed9b81eb10a2c018730a50a1001bd6d9985f901fa206db41a6f077d836990a0107bd4019084c10a2b4ff41f8006dd81caf07f981b018ad67006dc18f44f01cb30659448028ac001cae07f941ac1a6f2e65b27e00659019660a2ac18ac06dbc1cb20ff001b76065f8006dd4490006dd0192f001b73962a81b04006dc83f659601001b70421001b6f561001b6e061d8006db51f0007df01875001b6b3be001f7a171001b69464001f785a7001b67096531804007dd59ac006d911d8006d8c32594201001f6d00ed98504006cf8032a58c1001b3c3ae001b3c5b1001b3b566001b3a00c965204006ce01974001f74179001b3626500293f009843204007ea8ae8006cc83cc007ec0029d0941001fae1e9001fb77ae0028347af001fb50b507aa81c6207de428790a2841eae0a1ec28a70bc7ac0a68c28e9076d81c680719829740a10a18c283f3362bae3edec1eb8fe7b07fae1c641feb8219041d72075ba4f2e0a81281f6c101822feb8629046e81834262063d01966)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x10669818370ff062dd9fc1cec07f801bab060881e3406ab41af56a207ffc18b90be43d002976141cf36ed0639c1c3b0029250a4b41f3a1e00a49c293316807cd8d3b8076f028f1078c0190842015e0094210804286f20207ae84070b81ec3ec00a3811e01e3f0a3901c75070f41839078ee5532cac10028f20a3f003b2e0c107cc01ce807ffc28ff0a49c1f340a3ac1e2a067076801db2076d828e50a3a41eb60a7e81c30070a81c343bc265062bc18e00c1e7c67b0ec268864b72b041e2f0a0a83a818b00028e36306270f26a607fd41f7a075f17f428290f8062bc1e3c001fb3073941ffc0a3a01e270a3881fb906eb01baa065ed9fc3d018ac6796a00740738402dc84c1229078d1895cf86e01fa694da62a059d41cab062b110b507b8401b40a8941fc1e66078c05cc28fb0a3e41f2a0a49c2921073884f01f2e07fe44d42841ba906e9c3c5bfc19eb4ed0710a1fc2801ec20a6c81e6207c918d028bf064c4e17e078f80070073841ba8060a01fb507cd41d4500fcb730403fadcc162073907fb8207c8cf06de99e18c59e99e40072f81ba5060941ff507b0a2eca065d0d001b01cbd06e90182407fd01e61781e87073fc1a70281ffa077946feb85490578169002e19401062cc1cbf06dd820a2e0197129fb41fea06b8000a7f41e2807bf9ca94e990a81125062b4ee41b780003faddc1 (cond (Nat.blt j 35) 0x1077c029650a5b41f7a07dd81c34077f029613e33e24317a867800db7260486ed0a8ed9a0f9023b06e80f76ab06a91a9c1fef025329ce8195ca72a04037250810d95218041fea0b7669001c690749dbc1ba81de90a2981df7061edbb81df307e9c1922070b41c73077d429300a4e82981dbf10eed0a9e840371958166273242654ca72a0419bc3a866f0fd6e53bc001c66066d9d859c428c1d246ed077b81ab7071c028a30a8f5e849a41e28065f1306c8c19a3626074a17a818fcdceb85a076bae168171cb9088286573154cb82a05cc50941f3307abc3ae94e01066d2086dc2c12a153a821a04287fda8e72b041c2d6bd001c6a1c1de807df0287b063dc18e7071a01c3e0a3c42a3307cd82881de6077a829230a4947b89981af53f57f5c95d72b072575cec1c96d73b04fc479819b60a2d828b0070addd82b218f5cac13f9077f01970060ec6d42937074901d2207d90282f07ef9f8418bc3eba53b72b054ec1870062f028be0a2801e39065d1f89dfc18fd0028fd0a3fd51e80a3e428f72cf80a078e01de4077881de007507dd81dfc1c1aef1abdc954290772590a413ed00954300419fa062e87801afc073bc8e018a8854b72b054c81a37533066ee52e18a81070f418af7ea00f3ba076e028f3078c978c28ed1e20a4a4292707ce029350a4bc1cf016a07cf028270d7d16e0206edc1bb5 0x1078a01cbe078f829790a7dc1d7c079a01d7a071f81f3e6ff0a08828e90a6b41fbc72e47107ee01df8087c1acc29c4a01f3a07b80f901ce8068e806ad062f43f81d396b03a70a3901f29070a01c2272f009801e42aa507ea0c101cf82420056610a0b428be00da94104022a6f37b006df0283b06dc01fb307bc41901af26f495cb72a0400a1c81c300f3072dc1e37151bda9d8f43e01b6e0a2e9aa9ae83069b82f41a600d9431805fc41d366f5067f01cf4019ec18650a0d59ac0376070ac00ef078cc1a3a06dd01b7600cb950041fac0a8b01c296a2062c83cd8d5a95be1bdc006e0a9e81f7d0e9078bc1fe3072c41e2b078b41e330a5b029762350a3881ca7072941934072bc193e0a9ac28f20680a5f0297a07eac29a80a6881d6307ebc282972c062ddc99ca9d0a9bc1f2b07a9429360a4a81a680a7a81d67064ed8ad691500ecb7705acdefca9fb1c84241070bd9c419b9071cd6901c3f40282339db818ba4340da8548061532cac1854b73b044071b8598f8028bf5dcd6e988424195ca62a040078941aee0a9c81f750788c1e293f2a86c72b072a39dac100ca863041ee60a2e5c9bb23ddac12b9d9ec85a06572d8a813800a3ac1ce80e9672d95e73b040071a01f7a074c81ff80a5a4297107df8a67b94db83a06532dce8142307af818a967873d07391cac187e0029b6071f4029cc941)) (cond (Nat.blt j 37) 0x44f4297016107afc1e7d1700a3f840a0c42073f42922069bc1eb33f91b207dbcfe0052307ee14ccfdf29facac106be8036095da74a041eaf5230a3f94c01cf9002ac9c81e6c073b828207900a188282c141d2a065ec8fdca0ada5535cac106ec01c6006cb81fe7dceb65a05c85c9653714e8107afc296400c0a0a029a51429bb5e907fa1a073a829c9b83fc1e340c1caa73a47d07f901e24087f1afc2ccce8296707bb01eaa073d028f901ce41f690789c1ce9079cc2ab4063a5cf81d65078f428f0078c5cec1c737b8068b5cdc0602949b15063a0223972206ead9ac1fe20140639c29a22403b6e5410a6dc1fe40a1a8193c070fc286c0a091794283a00da94204297e0a6901ab00a6f15073941e650aac02889a43069b01bf806da81ba872407efc1d77668062f9dd5cae1cac82c173072946e07d81e81cc5fc01c49a9bf5e859cdca01eb86eb6e20a4f5ba5bc000a19c1939070f028690738c1e63074fc4069e41bf606e981fbd666feb873905aa21ceccac172d6e407995cb91d9fb41b9bcdbe9bbc2a7f002864064d81c39069dc3981a690a4e5fec1eb46ff068901cfe075801a2600f07c0aaa01fab072fc1e3b078fc297a2630fb1c1cfb08d070e01c343040a1e99bd9950bc1bb81240a389ac818b46e20a6c0b07ef41a760e5069a029387fa07acdbf81a23073f41d3f0689400f3 (cond (Nat.blt j 38) 0x1071e86ed5e81ce707ffd7a10074cdb077d42a280a0dc296e00a8423041ef847bda4eb2b0429bc0dc8438050b3213acac10a9d8a1c292a864a72b04197214287295dca4a0657690e81a43cb1b04006ce50811f44ec1b31001fa7ba6430904183a95ca64a0431a90a1ac1b36010881dfe0a3ec2a6d0a5ec1a7207ba94e949018387792b21a895da64a041b340a1a402ae0fb741aec0c2a2f0a8959a839cfb01ca150293b0abddbfc29a707490c0a4fc1feab843109041feb5f43bb23b0a08c1cef0798c00f96c1aea3ea4829390abd5bf429a50a78c1c7f0779029f70a0981de60a984015084811600e40a4f0aacb72346807bac1f73060d8bf97c88e41dfb068c4282107d9d2b02f41dbd064f599d6e002e10941feb84290610adc2c14e612b0b80a5cc296d0cc844e81a6e4fd0f07e3316420a042930002971069a019f2067c418eea65b72b0420a3c1dd01c6c761013e01a6a0ec4f90029ba076ec29ee07ff41dbd95cba4a042a370a4b41a41ebe1bd0f6a3b5ec16f907b84bd17a16b81ff763d076cc00a4ac1ebc36c00da8440428390da4318055b43a4bc41fe02a4a43cb2b0767b292810029b20e8281ab93b9071b81db30a7981ff50a8b81df70b427b76710282f07fc72769da815e1dc9543904182007bcd2b800a6bc1db00a78c1ff2764073814941cb40a8ac1e2e079e089a5532cec1 0x1066d84067f01d27067d828b70a2d420aaa1c8c1ab806a801ab4068901c2c070901bb40a1d42a26063d418bf0a8b000a9a4297f34286e13f0a68cbc81e240a8942868063d018f90a8ad0ac1924069e018735b4664078b327610e810a4d829a80679000a99c6d0293d0a7c4b13d2f013394b872a04cf01e210a8882865063c418f606d8819bb004ec297f24286a07ab8ff429ef07cf82a670a9d42a710a3b019ea0a98429330a2b9db9aa01fe0202af906cb019a807b981d6806ecc19f4eb8642904293e0829f80679019e02a4004e41b2a07b98287a1791c28680a997ae150a4107b8c297c6a50a5e0bac1a717e4067d2e3f9da810679773ee168163706084283fcadb85a05ffdfe01aad0029740828631342e7072e81d3727506de12fc1f27069b58b81b700a0f5ffdff801330a5dcb981d41b2442406c0a5cc2b2f7370a6fdb0a99c2a3d6a2081d285f33f401a0a9982a3c2e50fe13207406c8d08c1cb806b0a5c82b2e7360a6f81d3b0630acc01dff0a8d81ca20a7f32dc8424112f3375ef20282652a073c98ac283a07fc073f21ff071a4ec210f2c6c12e90a29c287d7bf43f463065f767b21281479082933065d01fb64a7001976864cb2b052bf67b21a81003dc190296b721b10b04af44a81b01afb3fb0ac99cb829b60a7d04a148c1ceb6240a0cc1fe9072c02a707b21a51b633046e))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x5bf803b6d5c1082a31067c819f9001f7506aac1a39677063f819f80a6f0007bf81bfd075f8186a0a6c41af4068d41b7906ac5cd152e18a81078d72e3f9ec10a1e01929067b99d01aa8001f711ae70287d0a9e853e700b8545045b41eba073d41cf10e906cf81b35061ac19f506b801efa07be07841bf50a9cc30a9d41eb8286073bc1e2e7246ff06f84707dc81975065f08068b0906fb41db872600a643204193f0a8a819f606da8ae5980007bd8287a0a9dc2aa10a3f0306184ae4182a07ba81db6077e8197a06b817c01db8068c01a2a001f6d1aa16a0a6b980a1e41ebd0a9d829fe0a6a0de0a07adc3981b3b061a01ef54c30aa8028fb0fcb85804183f2b7060a01ee8076d01df8065e01abe5ee076d81a2e068a0016858287707ad43901b3907bd41b301bc06fc02a6e07bcc1cec073c02a740a9c01eb3073a85078a5bfdbe81bbc00edc85041f6c43e065bc19760964108041a25a64b81b041c6b076c1bf819380a88c1b63060c18e5ff4ac81823067bc007abc1ce60a9b859120a1cc1eb10e006cd41ef10a2941ce8066c4bdc2a2a0a1b418f906ff818a30a8c82a3006da81afa63f00edb6507b6d90a41063841deb066c4007d90f0a1c0bd07090c81ce70aaa41ba5078981f340a1a98ec00a6806dc680e0a1bc5802afe06cc41b2807bb41eeb075b46d028a106fb01bb8060e41be8 (cond (Nat.blt j 41) 0x10adfc28a21ee07bd8187b076d82a330aaccce819af0709c207b881d60076d028e606db0183d062b41c79077c828b0066d9ce400740a2d46981b77242a6a0adf828a11ed07bd4187a066b81c260a8c81ee306ff82a2e0a4b419e00a2ec1db514ce41a3f06eb82066f819600a2bc1e6b0abb9ce01b6c066d41a38077c418ac0028ba06eb4ce02aa700cb952046901b75076cc1c829fc077e47e819b36295a56e1ce8173506da028ac071d400700a2c450a8b81ebf06fe81ee10a8a82a2c0aab82af80abc01ea1eb86439041c270a6c429b70a4a028f4077c819bb06798183700b8635059e02b6b077d429f0066bfae0c8241060ec006c0a2b42aaa17e33107e846f953f74910769c297e282ab400cb85406a72e12816eb6620a5d01abc06db41a24067a41f270054321041da872806fcc1a34061919cd5e840a9ad9f420c186606706194183e06bcc00a8e01a2406880b900076981a3207c902aaf0a2a02aa506095c8019018c010b17832b0660a29c2aa43cfc5b9c1b69076941a3107c8403b2e081060941f7a1b72c28a0064b19e36e3ddac10018c28a4328091981cfb0aaf41bb9078e81f680a1f99bc00a9f870a6d01f770620a28c5d0c9c2b3206d9419fc07c841eff0768428b506fb040ab801c2806fa19bc2a3a0a1f41929064b82a620a9801b7a06f8018b4064e418f34260a5a818fe 0x16615b65ba378064a000606d059a4860a4f1fb42a7507ee0ce823c1dea0a8a41d6f0a8b56c81dbe63d1e762763900f4dc14293b075b91f11e828f97ec0a9d01fe96a007f9c28ed0a8b040c2a28068c02ba8068b55f01c600a3dc1be40a4bc292342056d076f58fff6dc864100d45a0c2939075b11e9fa81f3307fec186506f881e355ae0a4b403120829387e9075ad98419626f55ab077a0287401b341feb07ac41ea5075a01d6a0a6c0292b66e281b6306ef01be4063e01932074901d200a4c420a3a436f40130aa9c2a7f079f81fe6066d819a5071941a6d6f41fb0192c907abc1d6806d841bba064c01d220a4bc1c2c07a8c2929073f81cb207599cd480a4fc1f290a0bc707190607f942a64c4d963a047e01e360c54108041b22061f152e9ce81732a80b04006bf4193a6fb078b1bf004c50c1e7d0a48c1ea9075881b3b06ed0192a073e018f006ef01d600c9643804197a063841d72078a81938009078ac030e47600b06f9802cc56900c200329958100b1f300a1f40091f50081fa0072210062210051ea0041ea0031f90021fa001e0d0a8d81eeb4e8091ec1d303ab00c0a8d41ee80a3a81ee00a9b41dc28b81a933c06de82ba10a2907c01ef8061f430a9fc1e76079a81be3071c42a6f0a2c8193e00ba6500419ae0718818e70a9d81bae06df81c22064d801a706de01d428b6282a6b)) (cond (Nat.blt j 43) 0x41ead5e466d66f67b66e078d4006b06e0740715818c28f806585a0a5c01da30a8f41dfe18296406fe41c630a1b81939093c028fc069c01cfb24006306606e07064296f076881bf807b8c18e6060802aa80abf88e82a605e6077c52f9af0277877677a77b001881981bc1b580a5b81da14af4ad0a4b1ffc2aa70ad8c2baa07fb3fa10ca414e606ff31b6e128177701f06306606c0620650690a8e110a7f028f3064f150a5ac1d7e4ac4aa0a4a41fb10af8c2a687fc0aa902b600c1bf4063881c3e07eb41eef06384193406dc42a72674675dc5e74b053a81fe80a8ed38d0a19a9adc00640670a3c4193a4c2969075f060a19c34e90a3d41a69073d036a10a0101b7c1ac1881841942a34442967075e84070e819300a3bc1df7005421604c641df44a74a50a491fdc2a7f0acec2a373d7e81de86727385e46b36664bf67706cb00150408142262662701871f0687819c188180a5c1df20a8c42aa70a3b01935382964075dd29528dfd42a7d0a48061247fc6224e406ab4192f061942a3534019084815f7a84d72b041b2866e0ca621805ccc6cd0919c16fe54ea0ac15ff0a99c1962065941af962267062163562077b013641def24293f7f0099a1bf02a665a806d94186d01649971806220293e075c42aa100721010428ad0d0077ac29ee0a394192e07e8c2bb50a8e91f998c20a3b428e936c23f (cond (Nat.blt j 44) 0x419787b1073b0310006a4c1b1f6c181a0acec18fb07ce028ba06fb9ec0fc41977072ec1ceb63ba72a07136d8e81001841a907185ac00eb9770419340a2d83ae5520195ba72a05ea801c191d2174d8654141dfd0a7bdac84061d419a506fc419a1062cc021c84c1062b029f8eb821090406090621018565500ae0bd49117b6a0ca41077e5ab829750a7ad7e959019a206691fd01b7f065f5da81ce447c00e8733041e01c2b06aa19d800c2ab40030a5c00142c2b006703a95d72b040142c019a30050a50097325040106281af80050a90a4d802040a4cc02c297a00d0aae80302afb00c343250c20100b11be402c1e7e00a07a9c028287600a07db40241f6e00807dbc01c1f700060a0bc01428b400607b42400507a7e9004079421003078066e800829f0001ec1b01c01d41d81b41bc1f01c8188297806a881dab060a52e42ab1202ae75af07b801ff00a0e81e2c06df98a81eb86300a3a01e6600c962204032d89810cb21080435b60699c18eb069a93a539c18ec0685f2079854d904281001c01c41b41dc1d01a5d0a5cc1da60c2ae207aec28350789d8941eb30a38d8ac1e610c96208042bf25b406de01fea07fb02abb062801c770a2c0292e06fec29eb5b65f6078c1fdd888006906507206b0676c2971076901fb70afa52c81822081f6b0a0cc28ad061f4292d06fe89f02965697981d3a 0x400c2079212c400c1f43cc18a200306607a8000c3e470ef0a20a362e002070312940082a230030f90728400829b3002074073ec0084065ac0081ec1e3a0040e70a0e40103a40372a0c10020a8c0065a06d0760f0070781dc1d43997630078bc207cf41c7806ac4906fe41ea9065981965001b18075781801a818c3c4389d0760746419038c1941a56078b98bc2b610a7e029b6c4d973a0718f5cac100ed9710403298d810aafce2819b3062f3136dce81181a2b0ad8840c1bf307a8d4a0193fc4dba3a054e9bf41bae00189e3f4065e81cbe073d01a7c01506e06174189c0aee4036e9d0106fbc28bd))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
