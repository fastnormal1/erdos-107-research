import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,true)],[(2221,true)],[(890,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4261d0e01002d826190e01001f03b724a01002e03b6a0a01002d836a18a01002b826194a01004c82ea50a01002e43f4261d0a01002a026190a01003e4261cca01002902618ca01002b02610ca01002983b6a0601003c4261cc601001f02618c601002902610c601001e0261886010028026108601001d439c261d8201001c826194201001fc38c261d0201001b826190201002fc261cc201001a82618c201001a026188201001c026108201002dc261c420100a00fedc40402003b72d0100600edca60401003b7290100000027c100edc940400bd00cba940400bb00cba900406403b6a10101700eda82040540372a0c101300dca8104044036ea18100f00dba8304034036a614100b00da8620401002e1d80100000003c10730098764040071009875404000000af04036a108100300a9840040181a80261d1010040680098742040000008f04021d5141001dc02d95141001d402d95041001cc02595041001c402195141001bc02195041001b401d9504101000ea732040380369cc8100c00ba7320402802a1ccc100f0098734040340261cc8100400a763504000000bf04029d0d4101a0065437040100261c98100000007c100987240404c019508c100e007321104030018c84c100a006321104020014c84c1006004321504010010c84c10000001fc10032103040000005f04000013c1 0x1b7631090400b17653109040130f7431090400ad76521090400f87642109040265da32109040263ba321090402610b6f73210904023f0b4e73210904023d0b2d73210904023b0b0c7321090402390aeb7321090402370f776321090402350be75321090401770fedcb80401750fedc980401730edcb980401710edca9804022d0feba9804022b0fdba980402290edba980402270fcba980402250ecba980401650fedc880401a10feda880401610edca8804013f0fedc6804013d0edcb6804013b0edc8680401770eda8680401370edc7680401350fedc580401330edcb580401310edc9580400700eda95804012d0edc8580401690eda8580401290edc7580401270edc6580401e30ba96580401610da865804013a1ac09876580400ff0fedc480400fd0edcb480400fb0edc948040683b6a5201003dc3b721201004cc3b6a1201003cc3b71d2010031a00060a30050aa0040bb00316a00216b002166004c44a036a1d201004bc5cc3a61d201004b45c43661d201004ac5bc3261d201004a45b42e61d2010020f2004985a82a61d2010080f80087401d50dc100668029d51410040fc0097545040083f00084a000ed13f09876480400b20edc5480400ee0eda8380400ae0edc7380401300eda73804012e0dba73804012c0cba7380400849c00be13009876380400bb09865380400849000e712b) (cond (Nat.blt j 3) 0x4037eba6542904037c1bdf76542904037a1bbd7654290403781b9c7654290403761b7b7654290401ecfba87190401eaeba87190401fee76431904036e1af76543190401bdfeb72190401bbeda72190401b9dca72190401b7db872190401b51bcfa872190401b31baba872190401a1f76521904017fe76521904022cfe7421904022afd74219040228fc74219040226dc74219040224fb742190401e0f7642190401bee7642190401bcd7642190401bac7642190401b8b7642190403281697654219040323feb3219040321eda32190402ffdba32190402fddb932190402fb170fe732190402f916efd732190402f716ced732190402f516adc732190402f3168fb732190402f1166eb732190402ef164db732190402edba632190402eba8632190402e91a9f7632190402e71a7e7632190402e5cb532190402e312776532190402e1db432190402bfa9432190402bda8432190402bb1a0f7432190402b917ee7432190402b717cd7432190402b517ac7432190402b3178b7432190402b116276432190402af2b26543219040128fba87090401b4edb7609040120fed73090400fefeb73090400fcedb7309040134f764209040132b7642090402a20e376542090400f2fe732090400f0db732090400bd765320904013ce74320904012676432090400eefa871090400ecba8710904012f 0x1011d65369ce81011cd5369ce81011c6d729ce81011be5729ce81011b6d329ce81011ae5329ce81011a55329ce8101289952dcec1011965ae9ce810118e1ae9ce810118656e9ce81010fe16e9ce81010f652e9ce81010ed92e9ce81010e552e9ce8100ba656e1ce81010d61969cec1010ce1929cec1010c61529cec1010bd1a99529cec100afd0d19261ce8100af50c95261ce8100aed1919521cec100ad1cfadca8100eff176a0a8100ef7136a0a81010f19529cac1010995261ca81010e19521cac1010ccaa1ccb6c6c100c91d0b0c6c100a8e5cae86c100a861cae86c1010ad8cae86c1010a68cadc6c10109d8cadc6c1010954cadc6c10108d0cadc6c100bd1d0acc6c100ffccae9c681009c49e21ca9c6c100fee0ca9c6c100fe58ca9c6c100fdd0ca9c6c100f915261c68100f894a61c68100f810a61c68100ef8fbcca61c68100fb58ca1c6c100fad4ca1c6c100fa50ca1c6c100f9d8ca106c100f954c9906c100f8cc86dc2c1008d9ccac42c100efcc869c2c100eb08661c28100eecc861c2c100ef07f5951c42c1009a1909c42c1009d58c9c42c1009e10c9c42c100ed151884281008cbfb6e624100ec372d9524100eb87bff9d9524100eb07b7b5d9524100ea87afadd9524100ea07a76dd9524100e9879fdd950e4100e907979d950e4100e8878f5d950e4100e80786dd950e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1011972e7aa2c10149118ee7b72281010ff27b6e281014fb2fb6a281014f10ef27b6a281014e90eee7b6a281010df27aea281014d90df2e76a2c1010cf276ea281013d36bb71e81013caebb71e81013c2e3b71e81014b32f6a1a81014ab276a1a81014a2e76a1a810118f2f69da81011872769da81010fee769da81010f72369da81013e72761da81013dee761da81010dee729da81013e32f6a1681013db276a1681013d2e76a168100fef2f69d68100fe72769d68100fdee729d68100fe6e721d681015aceb1d97692c1015a6d975d2c10139b276a128101392e76a12810138b1b6a1281013825b6a1281012fb176a1281012f2d76a128100ff32769d28100feb1b69d28100fe2db69d28100fda5b69d28100fd21b69d28100fcb1769d28100fc14bd9769d281014b6d971d2c1014ae1971d2c1014a5972a128100fa25b29d28100f9ad729d28100f925729d281012a65721d281013fe196e92c1013f6996dd2c1013ee196dd2c100eea5ae9d28100ee21ae9d28100eda56e9d28100ed216e9d28100ec93c596e9d281011de5ae1d281011d656e1d28100eb13ae1969d2c1002326011c12d13a19661d28100ea31d35cec1013919535cec101187276a0e81010fe5b6a0e81010f7176a0e8101286db69ce81011fe5b69ce81011f71769ce81011eed769ce81011e65769ce81011df1369ce81 0x41b004ff37816b00a87130590a9c6c1842a71b04abed76992810cb8428042d4842010b9065b5d842a050d84e73b04e8805601b75230634690e80640f61b453d3b90985328051f03ec190e92e5b5cec10642f112806a06bb9d865a0402a14d4106b0095322041ac0258c981581acbd48bc6d48b41cc3fb596010985408041c832e1520100eda6104ae4fcc032ea101cb8d73b042a960697b6bf9da81274853a71b041a8dcc254c420194b832a076179cec1a85e73b041ac032e5101cbfea8a042e98c2010670cb420804018c404142eb4d852a07fa9842416a14a986c10198118973ec3ea2ae0962108054999862a71b0761b9d2c1b86e74b0432e18a01cbfed8a0404fe1756394270a60cb9658042cc5c53e8dd90e82e403b69d4136100d743505494ab90c83f2e4e010fcb948043f2e5601cbad76b04cdae535cec1b95d73b06e575d2c1009432604254c8201009532404909543280400000bc13b63b42780952108042e990e01eda71090769b9d2c1652a71b043012b02cc6f86f2e7699681098542804bf8250842013eb3e30ba63280769b9cec10158b6fb72a81017fbb7eea681011e7b67ee2c1011dfb67ea2c1011df27fb6281011c7a7f72281011cf27fae281011b7a7f6e281011bf27f6e281011b727faa281015b3b3f6a281015abaff6a281015a32ff6a28101599187a7f6a281) (cond (Nat.blt j 7) 0x10690c96528047652871b044a402692e65ff0964318054990c681edb96490449418e56e10a810169899c2594ca0100edb850429d4853dc5d83c93e51c4d84ccf6eb9d2c1db8e74b076e79d2c10ea96b843a0596e90e81683258ca0100b65120656e10e8117a865a71b043254ca01c9d865a0402394eb16a0e66ac96b542a0432d50a010cb6428046945c72db5cec12b12320b63208042d50ca01cbd865a042dc02314e31620be4e5edb5439076d79d2c1cb5d74b046e50e8ee81c80150c8015ec0e743b6e10e41c95d74b07b6d4c2410700c95308072e3f9ec127e2210fdb9580571662a1008995956bd5c9ba92e04dc2cd3b03fb6d20148181f17016a1640b33a32223f300a8723056a82cc1c1099206fb85d73b043fae16010ae06c00cb9540432e54a010cb95480432d4ca012a02ac00b54340490b84314295a80a6864a72b05c00964240429828428ed7618e813f4096320804cac2dfb61c424107f2eab5d862a0432d48601015f87d43fb6d60117f382812984942852e84e4288f8828ee5b5d2c11323939c150c82015b10964328043150ca01b84d73b049a56a3176192811c2b040790d1f11d16af61b9cec10043400cb864805020e5a70542108051dc01e85230fedb98041cd1e43e01d12b44b01d4ed531261e40fedb880401cc40412f5096310805686e1b5cec1ed863190432e19601 0x477aa57f4ef3bd178dbae76b05ddb8e76b0402990d410e83256e992817e52e18a811a60b21b023d4ac3681af018a989d9d93fdaa838002e190010fdb64805695c842ea1920173f0a457a1f912a3be70ec15f1a97b6e18e4100a8635043f4ec04ec794260c820125c0f9db6e73b042f83f6e5201c9d864a042a652d8ca8195b864a0432550a010c942080549002bd67656f1ee16a571563525cbafe7b0420be0b636a243d11d007326614bd6664ef2ae3271750a13ff339132c9da65a0401fc2e707b00ae01d15d1bc15a87a45955b1d6f600ba86605d0ca00dba71047e4bf81e002b55f40f75716ed5671e61625694b33ad3a1db9e76b0402190d410ba8638042b00190c8812ae864a71b0656e98e814bb6353af075137076017b5dc98dcab95a9b9904d5806fc3c0e9032e4ca01561445a14cc039d0d41db8e73b076e79cec10a400fdb94043f65960118a94c8802e194810b64328043f6d9601db6e74b0405e22a30e554780032595015419162aa0c9521804dae56e0ca81016dcd9c029c854173332e0a340027d6265bc0bf67aedb864905ae83f6dda01edb710905bcc03b6e0c11285356b152b1aa12652d0b136d642871b0432e50a017c19c3f6d46010fdb53804cd4f63406a1402a1914196ba84a046c032590a01016c09c42cd4b5aa548c6883f94942d610e9c6c1142ea196011ae1ac))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x100d91ac17d89d47c4ccc5d1fc95997e18a8cdcec07f84a8aecad4888f811c06d803636b85f52741f05ff17b6e9c6413315f662857656e0c9643804039d91412a327d0ad1fe33d13a4726e63ac1f856201ba1b8d9f8cfdaad8957487b97c49c17cc68584355ff447c07c47c9f149f0d94cf10a5b955846a900fbedb8539043f2e16011b30be1b710ab84cc26fa5eb0a92216e84fd5712201f73b901b959e19eccf1aa17c17b89b4e709e4ce5b894f869c7b85f90c83f24ca013614250bc0fc952804aac6c98812c95d73b046c84807a86cc1d5bb07a05b403618d415be5a0ed83109047cc7ed4ae0c6814e0852a71b053d43f2d4a01d8fe76a043f614a011f5125d85e74b04eb54f43fc06b433067c5e45e226100fcb9404f26c32c6b553117a5f51c035d8d415ee1e15f200dcb8104900fcb8405b0fc865804fdf21b5cec16e701ea13dc6dc06b13286646745e47605bc1b7603f6e0e010fdb848043f6e16010fdb868047ec02ea0c8100ba862043f2596013eb2fe264c96d74b05c6a600dba77055ad5a45a84864b73b044b94a8fb02ee16e90e8101d98dabb6e9c2413e36b46a652f1c026150013a80c4f52ca16e992812801306e357e3fedbae73b0612e8ca8100d8d6a56ec6bc3f2552014383726c50cba6580616e98e815c6e12f002f163d5ad7295a322217e5a569da19f0a6775254f3 0x15fd0db8658043e44b08c004831e57c1c01a59a5aa50dc3d87990bf176592813c4c84a8073c3b341dc9d06e06766d6790ab2626652e426066767d6a7060a10cce882d10d46a448c3190ca010b20c96518047885cccd8a901a402a10d411612e3064310807f6e9c241dbafe7b060c69c2c1843a70b055d54590c281b96e73b06e139cec10c9510805dc5db84a0656e0c6810fb01cb5b8ce8ce90e1e67d863e66a07c2336362b52316687b86385b04724a01c82b716119fe42965929c6c1b96e74b045e032594e014a15c59e56e90e8100dfdaf818636eb23a247851d58c4ac08b11b5a4d6ad8cd8e598decd1ec32a10e01ba8e74b04ac04ea5ae90e811ec2225b072767070ae4de43b488dc891f079c2805ed3225224c9db86a0458b17618a811381600c52108044f54a59068117900dddb8d22d8c58a4aa08918ad8f59ac73bf366196b56ad68c26150e0172158dacae4acc5d53d08d0dccd4a86fc1fe17e578863a72b04314c8201c5d863a04062662c34214f03f6e9c641eba710904a89db1394036e6b56a972d2403fb6c016275ff27e1fa62163366100b9857045b83fae560116a3ed00edb87045e45ecc84bcc8a3aea10e411a547927c15c988ea8431904ec0cdee7aa1a811a41773e11a617a00d99a857e09dc7cd8b1889df8584814cd441760c5a0580fa0aac2cc8912f8688150c4201) (cond (Nat.blt j 11) 0x16640b90b25626b858cec180cc44bd280d07b06c22e062b18802a031e412b00c95440418c5bc190bc058139d3a4195ee89dc1985cc28c07686b02075bc0b70b05606b650ce5e32f12d47a07906a22c062a97f899deec299b883d1c98db439058c9d0ad4b889d49ecb8612e98e8127c6a90feb84807b69842412b50c42108042bc9f09cf13614a8101d891e0ae44e11c8d9c0734779102c02a41fc8ddfc9aa4d6af6bb3381465331c5f01c818c894cc91bdeb818a35f77b46e900543260488cab8894f9c4d4df480ac00e763504c9849049419849c1b88d83f007317390ad0a607c2347ef6a629ab1ae0cd403b69cc100eba77054bb276dda8117606c747fccb11a5ea1eb92dda84c81b8c2907c07c47b93851c51f42987f8880de088832382237ac67d227077233c5d842a040673635225642b71b05693176d9281dbfe76a0407267285c199ea19ecbe81cc8ad2fc4f42901f5a8c32e5ce0167c6bc343250ca01187a41f51a47d87e0dc01fcbe8362fdb9fe7b05a110d8013cb94e73b07176e528100f89f407c818705e41611a87a167c6a67f66766b642e00eba75056d452f4a84b73b04da47c5491192ea39dac10ca86580403bd68b1ed061ad6fc4f068d0a42f4ac00325910177b0660770707f44256ea0e815a54f54a552e579cec10eb0feb948044ad295ddae1b9cec11002550d010f943b 0x122d0ed12d0ee53801fb819296797f0677320586e8198f72b13d2f46f73766f97393342ed10eb8ea0e8b25b5cec11655e2461509a5fa88acddc9a9998884ba88a8257626d3225322eb0e50eb2650ec53601181fa59943c09ac3c43bc006499fad189df818c186100fec9204c5bd6757ec486d8cc0ba4bf1c9418756f57351f40e16632832a18e010a320dcc36b457217c0eda83b72b051a4077b6f036f0777d6e802e5c8c1063b426084201730060e47c3fadc42410e3a82b71b0538807e24397786eb36a2e666d0f9428286b9a0c3e07d89ed49c2f94c47ec07e1063f10e1ddc6dc2e18e87f9ba8da4b959b03e109df8d9a8bcc91ad6403fb6d016eb72b1cda83d87d09e54942f02e07e48e018f05292be0bf0be0018fa7ab436668599a9f8418f75f666c2f16fc12e4dba0d9cb8dbe8186a72a5727adda81c5db74a0479c2d03d003150d0100c5424058d10842fc2e81c9590d85a9aa1add2c11e507401db5da50c116f406191c9003a5cc81062b17e403fa5d4100fea7504b0fe9658052c802dcc8415ed1c4acc9050d8fd8f43ae5badd28101fa08eaa13acec13b1015bd2aea3adda8106901eb9de9bac3f43fb5ce01157b803fadd4100edb7105aa0ac5ad8cfc48d400b7645055cd8cc8e48c56fd1edee806b46ba0bb07d06e23060cf51e8f31590188ccc03f6e941097a41cc59406b2289)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4285d9032e32f952a26708f8c3c5cf0ba04e0bd038c04af060e1d8ddd469ccf997a32e02e25292bf1b07613e033c47e4ac06188186e2d198db50e09809982803b6196012f70ff578060d1ac02ec2bcb078121124183e48925ae0ca810c962080432588601862a70b044131132012a53061a02a8673b3ba3362b94780fc0ff07307a1b377d00b8645046c4bb02ec4c16b88590c28186ba32a04186f01295f81f91288182b6a73c18640760a600fedb605cd8ed4cc5ce1de0b8018a15b02e6316d0186108ae09acd5262b516042d2b72d3f8edcad04d51cc07be7e27ef060a5a956bcb5b306180bd418a02e52bf76907435d9c18b717b0618b2135cec100ca846043290ca01da4e73b042801a5ccc8ec3fb612010fed858043a0036a1001854d73b053944dc4eaea10c6413ad00373f17172d2a83314fb1610c95408040060811dc186807806173d16f32672b76b6ab6a90608931773ba3b4505e17d51d019cea803b6e8c11bfae9c641333466007410105698f096410805112aed86419040470064d51c5fe9ec1eb41c9b0621e67256a57fc6a3345c4eb8184e908b8cb1cdc5a4c805c819327350629721b5d2c100ca8660432990e0100a9647059cc3f250e01dc9421904025909812f04673ad329061a403fb2d8173d2ab5372f053f12f46fc9da63a054c94d0690182586ba43a043ae196012eb 0x12b927353f505997e40061d85064dc1d56e819a47a6503f5ac98e81b81f03cdee07a8795e91ff02dc3ecd20657cc4d863a04e9363adda810cba848042d42d80061c9e8900f96ae636078062b42fc3f03bc2e1ed1fe0c0f700c4324048062a96e713698e8109a1fd72a3ff12d0018371818a85b70ec0b50bc07577f343d9aac2d08420100b4324076d39cec10f177a3f956a2ea4e5061b9ba8ccc18a77f20ee23a00db84004ab4e801a90e0e8cd886cc3c4077a203c5a983bd5915a02ddeb1fc002a18cc13ab22c06e1f25f93b436c2f9c4d862a040777143b9ca418be7753f45652e55614e0061a5b9418760b40e40600ad7a977176f73f062821298ca81a86b73b04e9cfd08a07aca9c9854b656e8ca811335e60018680618c182b6d2f018656e132a0690b00ed2340e0702a418be0777737a57b30854328043acde0bbcab11d519cac0df0f38187720fc47bc676c762061ef61bdcec12f100fdb8505f0603ab00db84204036e14811bf01fe0bec18c18780aa76b3ea7ad2f12fd2fc1e11ed00db85004ae5c5aa3211600eb0081c187077d4deac184ba11b8dd51812d0183d6b90e4061d82a03e002ea194100eb73305d84bb4be418b06f9ba64209076badda81c5da64a040060e92c5b0a22267771a936076552b3392e13a01b21b101a061bddd8c7a42e146736e4392614ad060d9ac82f41863) (cond (Nat.blt j 15) 0x121be250a9c6c137b2e1064c969c5c45f05060bc032e54815293f06785b45aaedaf76b072f6996812fe018c9db64a051bc55ac774063ac0061c1632e528064c9188da4fd41a19f56fe52e9ca81cb4d72b07b6fddac133000cb940055e4183b2f3c9db65a040064f5488192c43c00dca73051ac472c0c19eb3623ee440250c9015ab56b32b060dd5d5280bbc03418664ff064a51a432d94e017290cb6528051edb98bc15e847fe5644eb3be3bf3e06383e273a730062c53dc224a17120ae80a86f74b05dd859cae00523201861064911e1b8cbb55dd8e436e596014f156a4334af4652e41e273633113c6325722ac0098420057d7ea108641871ba0b07b6fea2c10db87380404fc060ddfc1f89f81ec1eb8193042d3a90fd0e60a6062ec913f4395a032b32d4b34a508ee8ce18b06e0af828d5910bc6ec04fb060e8295efc192f204f95fc0150c9010ccc9fb8cad28c18b90eb064d83fb61a013627ad4362ac33b33d2ad12c1a1013e018377ec0a27bc064b0513b57c3294a17ac435062a418b70e90f90e27aa4293a57a67a42ba13956042b2221fe00a8703057f58861c2c196ba32a041ac007e0f50be7a64257a87ba7fe070595d83fcbd9ad023b21b152a1b32109c3f5e89e8018b15007a5424555d4bd53c018796f5062983903d01c02f5e9c6064e01d827a177f76f062c133274262ba1fd (cond (Nat.blt j 16) 0x16380ba21080419b3068c7fb688641782ea10e0160ebc1a2d7a109bf5e7c1bcf85cfd9cd188ca495ef4ee1b93695205f3061dd0e57015f828dad01f55b4eb81a2c7a05f01818b05e6065fd2bd3cd2fd394da552b717fb6e1e410a072196b872a0508bea1886412d4a13c92f86d4d84cf57ad79cc94df57f58a4ea8ecdaad9bdfb40063981fd5e818b86b00795e25693aa5ec065ed2ecd951067c4032a1081062ad3813b81a2777b3e45e7067e92a81f479036e152016305e200a854504193c064d01a32862ba1b0465234ed1b033c5ae5e65aa5e208c80de17e1890e94eb9a999a9fa0007a462edfa85a0460ed9428043b6552016666203aa00187f061a653218a81210d10a9cc1790ce8007407100b8713059e99fbfb6dc6410ed540804ded536dce81001bc18a85e41ad5ee0713794243a295ca84a04bc818614ac32b6797bb06b06c06d0018bd0629c1b418a6065e949c186a4ed068a5df1dc999018f32282cea8bd5b1d294e0db65380436d90e0174183e768642ba1b0568e57190a813fc4206760600660670680158c18a2062e01a0197567906253253a0659196e1feda719040369c9c13a30ba710805898977476a43ba72a0418ea1ff00f764507b6fdd2c152e432f6d0e810db65280433f795cb32a0418324771e05dd01e54bb5c1a4014e1d066819b97527064e51a4da019e65aa73a 0x4010840014e20954108043d59b41a772e9c64100cba7504036e9cc16e643c6e44a8066dcce819f7474fed710904f9772dc424146e0ecb648050dffb2e9e414340edb858053f2152dc6c10fec94805196532d8a81726b62d71b040068892a99d08cd9b948418418fc0eb954804184a4f46fb7af12612762f7f729c424100ff41a7b7ef067fc1981a2518ce039044a76616310edb5480419635fe5fc3ef561063e018a2b4c532a0559048867ab019b0180ee01841894bc18e00cb9648053e80065b01927064d03b41841a2038f0fa2e02bb067ebfb69c2410a642931e9daed2a9c0710b954280528002550901095420806e72a168172566766147f061e42bc8991d82c18f4eb4197cb54d73b0552e98e8154ba83a043b6d4a016ab065f218e9c6c13fc426310a04fd08c90ccaa00063ec385ce8ee41ed5067d002ea10810edb8480419ec062063b03b0ac8fc91f83c5c98cf19999a02c83c8298bcc037298c100dba63048061b8eeb2eb5cec14790edb9480652e98e8194ba32a0652ea0e8167f77767d065c2e1b68ec142c3e94280138ae7299681062f02e550201b4ca63a05b899e90d4196bb4c862a04a90062e95ba84a04de43b6e5601b5ca84a054b0187f3334ba0018e55a80ad0639c18f40678019a96befedba0907fb6e9e41fedba1907fb6e8a4146b00edba5052d036e5ce010a1579571))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1067ec19e1066c45dd9c8da92d1d98ff018190689da521064c1b701b41a2b06aa81a6f069f8192a06a913fc19286f4379008543705db402190dc176a0e54a03eb42b2e100a8433052cd0818f91f72db5d2c1ba4d73b04ca41d03913ec29c1d4b88036dc4c1193ca5ad0ca8196b842a04647c57120996c842a065b2d0a812079cb539308f40067c199d3d8c47900b843305756dcb4d73b058ba18adc6c10ec96580419f636496cba4a04fe4193afdcba79053f657218a8195cb42a04cdad0b5c6c152f96edb4a048c804a23f54b24f840fccf137b65d73b04063a0678c19a9067bc02a550414e8063dee975d2c100ba750052060b419f0069bc1a63063bc1a694e4063b5ae4186b6b76b100864330590e1c6c10aa1ec5740cba86804bc0a952e82ac46272a9480138063c5fa51d83fc1f2e76992813660a901ac419ea3e06ab33456c56e0edb86804fec19284621e572e12810edb628052918ae0c681001934131065e019eb27d0a50edb65804c8ed935cec100feda30403f6e841068e802dd94410edb75805ff1381da1aa9a903c89a41b81bda80cd019bf5c18bc4280f34e8071213a50f818818cfc2152dcec14e173306467906547ee9c4241066dcba70905bbd0d519d4ae10681841a70b0419be467141911dd52e0c68106427500193e124065ad2e59f5d843ac1a0cb5a8cbdc1e018657bf 0x41a72063b94ddce81a6d06aad4a4ea32a10c64147c066cc64eb1b634c00cb850043fb2560133b2ff6ac1fda71090405f7633066f03e7f729c641b5c864a05fd01aa172edc86319049fbaff72281015ed573d066fc06e01e556d1370ecb958058917a05f807ea00cb856053f432d50201726730069e53adfb000698c1a275264b906b9c197306bb51065e41af314032ea1811ec0cba858053e54b1a4f7735069901a76375063b41a784e846a7e9dba7109040068fc1a23067d802ea1c41060e14852d002e19401065ac19734c02e9d0010edb748058c019b906dd95982e14e88069c939460679c19b146452b36f0b5310805cbb2d75cec100b85400548c3b2d52015b8001a6d06ae81966065b0275399cf0006c892f43842880068d1ab019eb1b14ee7a242006ae0196406af94e41962065a8a00da7400419b1068f81b6e062fde9dde41a3656832e0eda43806e7690e8132e28febfb6992410ff4e595b862a0539cca03a958cb52053f0699159cc99042811730a64a953b841a04006588036e90c1004310304f0a2b85da4b06e1b5d2c11418a24614a3076b5da43a042bc38402d9480107d432cb8d74b052f40066ed9f0698193a06ad02594c2010965318041a200053101054c61c2c16750ba8538056ca1469c2c117062b851a057d01a0006780280194de18f42614c601067e418eb001abc) (cond (Nat.blt j 20) 0x17a706b981a3937e573066bdd00dcb87048d50a459c3b219601158e83b6996010fecb980769bdcec1629001ab1232066c403dd8d41166687e018321f9b5da32a054d8006fb88bc1aa906cac68d8ed79419b8066b9206b9dbf5dd1791eb81a30375508b40141b2e22072006aa01baa0edb738043f9ae5cd0d0dbeda841f019be064f19a432d90e01001a3e06995c988ac3b69c60106ca87f159d2a0d636672b9ca72a041a30067e82e594a010b96538042e484201b4ca72a06d729ca816e2064864b29c681235565141aab062f9fc12c9cc8ca41a240ed9528053ad7a819310649c7e81aa8001be02215b7066b019aa066801ab90cb6328058f019f1066c5af99d13a42e54ca0177e77c72e068806a445e701be41a785a61e4761067c4263e63c1704bb1720669c06f8068fc1bbc1fd3ad1e369f813e9e989067c1695d81bbc1a771323fa0d6cc19a6065f0506ad52e9d898d4dfaa1bdcec11fa001a35068f47eceac78587be4f87a41d4e1fb11a9bb41a7516f16d06906481f93b6bdd2c106d001a331f91fe7bc16b067065e1fe9ff3b6bdcec1b9da32a0432e48601001a6f069c45b81a6d0689019e05fb5f90fc6ed214c096e100fda75041a7a062ec192352506ab948406ee5fb0d7e41a6b204858edcb10187001a396ed5fa6e03a376f4fc4bb067cc3ae596016bb4fc7667345f7068801a69 0x6572dd281ba4f73b0402e90d4100dca710469fb7eea281060e46dcbc21b68ca813f23c1b652f60cba62806992dcec1001c3d06b949f81a2f0689c1b3663406ce019fd068841a2506e9c1af206ab41a77069a4184ee9dd81b2c2ec067d55060201b1fedbfdab05559306bddaac0372ccc1061e4b06d801a6f85cb32a06176cca813eb069c43b6152012ee46b7f07ee62e95c864a040070d81abe06989dbc1b25067b9906e80b958b41b3106bac867d06bbc1a28068801b2f067e83b698a010627ef2b462b459e96c5eed6bc4068bc5f449437418773e416f2a1b2e8e810a8060280067dc6e44009cc19fa067f01b2b28c2402e9c0c106cd8e001c30068f1da589c1b2b06b9402a10c41676067e41b28067bc19f30ffdbaf73b06172e928195cba4a041a640a043fecfdb8a057009ac19f2067d01b2386db73a0419e9edbf73b07fb6dc24186db32a041864001c2506ba81aad73e06bd019bd2019f7067a57c17f01a230a31ab384fc1867621a70b0596e8ca812c1b280ecb658043b2e1601dcb8629043bd1f52dded8073b06a9c1a2b73806bb819b709852180419f80678819e806bdc1ab300a863106e9b5cec1067b819e84f3066f29975cec12803698d41464066d868216e8ca81161115cd0b15d4563e6301c006fe01ab7239067a819e206bc419b8066f17bc02e9d90177d7265f85ed7b77b1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10ef6b206de01a61069d568001950c41061981862060f89cd3c81b7d0698825508601108d03a87d42e5486017f66ef1fc0f0063a25768ca8100183e101a68069d88a831f5060d152e8ca811bd06394006d88b8c1a6e069d01a620b30662aa2ab5e17f00b2001ca106bd5ef4b881a6b06de81a61699e01bbe063cdbb8af01be9065069d46d422380609c18250b457f0f71f072006ad5e899dc186106b8d0a039cb8007bc06ca01bbd6ed06fa01a7406fb81a6c627577069a050a30ca8528041a37a85b73b041b6d0dba868041831001c7c06cf0af41a66068f02b41bb96e90602a40da6328043941b740698d9c87671060ec183506af436e996012f6ba6f73b0402e98d410dba858057068d4182f85da32a05f001c757b12b606ec9b881bbd069a4a06f9c1be3641a6156c66c06dc01a35068f41a3f241829865b73b04021949c117c3f076e26706ac41aa77344353fe571060bc21e97bd199e019e71018b90c0071c81aed2b3669068e81b6d3ef06ee81a6606f81db41ab07333fd060b81a32582f0ae018b4062e0ae432a0ca01323ba8f73b065b68ca816740ed964804006b841b32071b41b2d2ae06ca01baa6ba06ed41a6100dcba1041a2c07d409d07c198c03dd0d410b30da4328042d01a3006c841a3200b7435041a3306d881b640072103041aaa2e40dba84805ad81a7b71da257299281 0x41beb431a70b041a7dc8da43a044b80073941baa32606d8018216bc06ac41aab06a941be05bc581b7c0651818a5061e5ef97bc1bb206bc41aef12f070d4327829d81cc81af77e42790a4a84f73b048e9bb4ca8192650cac1d99001ba80738cc901b3e7ff06306af41aa306abd6e84061dc1aef12d141bb06ba0628dae41c3706aa5406ef9fc89d4c22606ad48e5ce8ca4192547532a215430a04609652180440bf1f3001ce006e941b6832106006ae81c3406a91aac1aaa06ee5adc1bbb06a801baf06c881a780e359ad8706ac82904a8036e8cc111fb89c48888d419214710e70bd2271f1639b6da32a054ec18745753741ad0cb6218040072f1fe0bf4281a941aa4703c5acc02e5940126e73c2b6231124001b7f072e81b3d7f606cedac505e46b006a901bb306a801afc441abe06ea41a722c1a7a069f8032e6141726b95c74b06e1b1cec106ba523ae7b619c804a12a4b623061b44c13a80372614113106babf729c241dcaf73b065728ca81063d4006ddc1b3a7ee072c8bcc1a7806da5aa485bc6ff06b91ec41c41a7c06eac1af4249981a720f86bb0ed9658041ab506e801a690b400c7435041bab069d03e803728cc1225461063c41861728ca8106b9938449c18645fa364b96c74b042e58860101f9cbb0b06a941a6f069d41ba406bb4c8c2c01a71a86c73b041aaeca6d73b041a69) (cond (Nat.blt j 24) 0x107d732ba8f74b0419bc4eb06590006736c0619c1c6c071e5de01c6806dcc1b3d2be14a85eb0cf8594598182a0629c18a3069a402d4c88174616d00b432605ab018a337c06cf41a25470633069e41a6f065dc1bf00b9643804d81fddcc41e0006ed01b6b0618c1b7e77407190ae861c806ce41b6f071a055ae13b7a833a00a710504584182506288187e67e069902d4c82010b43108041972066e98b80060fc1bb006d9c1b7e7cd9002e5d40100b765505db81c3e0edb768041c61071b81c66342d41994d0beddc59f8183e070e4b060e41bef06f881a3e163189f9a8c192e0c1bfb069c01a66064a81be716833895da43a05ca04fc006de4cfda060dc1bed06788c999f0192c070fc1c6c064d86b818bc064a8025509c1627005421004ab59f57a59ed7bc1bf1062c8006dd97060dc183406ef41a39063fd9e5da01b2d070e01c3c071842c01c6952f38306fd86ac18b9063958ed9bcabc192b67b48ed9cf05b03ae50a0106e22466606fbc18b000ce81c3a068fc1923161b5ca43a04037290c1001b71060c9206db8cddd9db80bc59d01c2f23a00dc71305d881b2706cf41c360718c1c3b00cba83054a0032a18813f00ca8648051c6e72a1a8106bec19255af12b006532105991782d0b1c6c167200b53240402d50981b5ca83a04a8018f266cb5c832a06d7210a81c83d71b04e90260c4201 (cond (Nat.blt j 25) 0x41c67072bddd5dcddc5eec1a2cfba84390432a10a01061941ba8060ad3d4192611af9cfb84219041c3e634a86b84b05f840067bc1933681ba90018a20a206f84e9c1ca7072d1c72f6a436d28192406de8c2c1ba406a912bdae9736135b901a74068d887b50ddad8070ed1c9efd8c41922081c614f14e30609c006aac197d694900070a41bbf0a0062801cea3a568dac1b7819eccc6a2064888241aa24ad6b8072941cb272d281ba254cfdb881974071f4b068d01a7257872f0b432e1c0261900196db74a055fc182546e6254bfa84b71b050f81c3c065ec1aa7064fd8fcd865b6d0e8100187b06ee81ece815072801cad72867d063f4d981b73141b7d0c4069f52a1acd033a6bd065c57bc68c19630a52f657d2f21ee06a9419691a71f3001beb06e881bb9061e81e8dfd467c063f032e54e010096532041a7a4a56b0071f41caa72536306dc00325940106de4cedafb7b041a2a069a0cd5ae196803b6e9017a81dec929f276e9a813b4464132071ac1c310719c1bffa63b70b041a6fa64b70b041aa633ec9da64a052ae53698e8100dd01c6c4b45fe52f068957e01aa33620624a93af94db63a06536dce81070a8192b5f4001b0dc4186c7b17af7f97fb2e32e577f119ed2ed29818ec062917ec27350a02fa5b406580197c06b80006886ea3ddac1066f9d5f300186936e069f41a735297fc 0x13f53e63ba065b0196a064c0cd84e5d805c653298a81067e41a21078a62b71b041abe2f56c0071cc1c37070a83acfc01cf05e3072a81ddb06fe41be3205a49f72935cec100ca740041bff131063981c7c137073ec1880372e98116106aa1eac19647a2062b46845ace9c1cdca99e41aba069f01ce51682f1a42b71b0657290a817a21ea069b9e999f4ec84c65769928116c001c333e900feda5041ce83c1aa3200369d5013b90da54280418a677b068a41a2306594193f063effa950e4106f98a00ea650041d803b595811fb7edda81141aaf001c283e1071eddfc9b01ce1073b8dec19c1aae4fd12337400ca85405dd432950a01067f0193ea54b73b04e941bbf0703f9edfba5a041c750ed54280419a354da63a0400b53ba068ec1d6747a072e81ce76ed77906894eb6532a0a8106e9818f647b1373687c0372dc4106a96532dce810018b10b13b6072d81ce328395f901a372018ae3fc070dc1ab30dba419fd064fc19fb37d3605f867795da63a0418e406aa1b071b41aa23f00018af3b40e318fe81a6f4ba6be1c19a333d0c1c6806996e990864137a793a018e67cdb59065e81aa0071acfb803b2111f6a1908641069800190c801597cc00aa3af068c01c69072bc1cbc46b07d4ed7e7064b8193a6b96e20819a26335f2639541831069f13ac006fa0eb9bac1afd368066e57c403ad0a8)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x477ec3a90649d4ae9c6813712b110200a00cb652040064b02ac4074c41d3e081b2e072c819291200619c1be2001cb4064ac1ca0071a90c04ac1c77281b352372a90aa24fa819f95ac76d068840254c9817e6074bc3e0fb4fd81b3e072d402e595016217b8074eddd1cb217290e81070912e4306efae72196810fb06490006184fcc19237e6072e4000cb65604ff9c9c1b260048c237c06cd49c41b370a2074a0fe99b8187c063e81bb92f90619018b41fd001c774270749c1d3417b07285506cd81b2c072b4f948b8fb83c0da836990e0114f80fe018b6085a41834063f81bf90729d1d0193f06c8c695ee4bf81a330048109418b9077841ae006cc82e0186306fe0193e06394cf1ef0306dd01a74068c9ee01b223c3b594e01063a880108c1b3006cc81ca94ee56107e6b2309063a47001c3c0fd422063f41b31072a01b2f73f067ac4076e9ee5eda57290e8106fd0182f07c4ec7e54bd060e44c019f46be96da43a040071981c393ff063e819e873c06cb81ca506cc16941b2406cb0706395ee81cad063dcb9c1eaa16dd2c1edfba6a0432a14e010ed65280419f065da43a05ac00070cc1c603f97360ca65280432994e0113d6a606bd2e9bdd2c106fddcf138617690e8113e1745bc0ed8528040071d81c3a0ee3f307a073cc75e6072b5e06ff01be62c5b04f0a805181c2411c99ec81a3a 0x1090341d2f06f3e9067c819634773777a842f2ff001cf8072f05bcc06e3e80ee6677fe075d091442680c1c2506a9dd88b8c02e550c1001cba16d06c3e60c02dd4c41265243ad9901d71063943065b819271792e000196b16b14806a3e40ea663075b81d702bb0669c1b6b0708403729d41caedb7a05c901b39065aed971cec11752bc011b059c40663e00e6070f4032e554100cb6550418a6424667068b4ae00073b51a41ca31640633bd0e363c7f306de01b6e073bc9c0b8818908de981a32068e9795b060803644c0b981c3a3a6061fcbdd4ad906816b4001ceb0728519c5881962072b9306106db09b8b803841810841a305e37a4068e197fe6979dec9fa0eec1b742b07f0074fcda8bdc1d67075d01a3e5e537c06dd81ced06de17b41e2163a7f100cb965041c2d23b076d1cd0af9ee8306885bf1eb194e1c6c16642a636c001cab064fc4fc1c7e464073a01c2b6377ee06dcc8e41db273275fb4ff9e841d3c367781b6926b2bd068b432e90e01cbad71b042f16f81a3351fe555e27ad7e33b606dbcaacbc81d62075bc1a395e037706dcd7a01ec3b6d4e013dcfc3b2d4e01b54d71b0418b9652b71b041a3332c0edb638041ceb62ba41a0419f106491cfcca0c9504281b85d74b04cd7fa9042410cb8538058ae10681cb8ea4b040071bd0d44c0f06ce88f0ab82bce3ef067f96c5dc81a26) (cond (Nat.blt j 29) 0x51981ae6001e81d6507c0a706f1f907e4fe071061ac1b2d062801871062f01bb9062f41c3f077d01b252ea06a4773ef078941cb1078ac1caf2bc06488186c2ae975cec1a64d73b05fd50f819e12e94a81062c9b8943fe06569c9032e9520100eca8404af5e5d4a98c681061b2172d8e81db63109040074f07c13d41e41c418b306ec018b4070d81deb061881b246f206f981e28070b01bbc7cc89bfaebb5da81dba6219043faea201ebfd76a0435723b5da8147c06398fe4006285cb73a0723ad9681ecbfd7b043fb212010feca880613298a812400646e98b5c6c13f284ba62a04fc2132d8a8118fb81cf227ac85d73b043b214a01001ad57818e6060c1eef2bb5da812dbab6ebddac12a485ca63a0653298e810ec854804f989c800601b74bc06ddc187b6b906eb6572dce8195cb63a059f4ef81a730738d5298ca813e327d3e40cba64804eef2ebb5ec1012292d83b255201061a6572d8a813bffdb621904ed818a395ed73a043fa552010034c02a14c41002073d5fd000c1baa0074d3e80181d2c005074e00101d730040668cd8401019a22b7004065f803818ab00d062b00301c6e00b071dc0281c7a009072ac0201cae007073c80181cf5005074980101d370030768c0081da4011e05cc1d780723ec404060b41abb06ad419f113843fbada65a0402e994012e50019704751700ef068 0x195ba42a0772908641151d4cb41836cb6da4b041c35fda420904194196996eca4a058f000e7069995ac3d0ce003fb25010b463a46d96eda4a0690b5c6c1003ac1deb0e0075f159c38dd901c382be96cb74a041d23420dba421904fd0035cc4c1070affb4c424107807a376ca4ed3b045e000e40e30bd56106280bc81df577d06fcb6d908641061fb2e35dac176e0628018ed073f023722f30cfb9b071d800ba0e207f66572d92810ec9528045db6320906132d8e810ec842804192f2ee366061981c20002dc2f02cdcd41c29077c25698ca812fb06ff8d901b0192d86cb73a04c8400b8079e81d6b0b00ae0b10b306ac8183f737078f01ce8079881ce6077bcb98de5b850d4186c06d80dddbb01ded061c36e90c6412e73ee2e8074ac183f36706aa40190c4c136cdb86319043b2192012e6002d01d7722b078dc1ce372d07a8018e536b060ec1b7106db41aa9061f418ee06cdc1beb063bd48c23740c00a20b8069e81a7844187d064cc00b20b7075d42b08a42d01af107aed7b802a08441061e81b3c062bc1e21063ac1be8063b01b342f9078d01ce0072f9ca81b6840032dd90100cba71045073a0be0d3018b97f2281bf2dca620907b2bf5ec10eca6580400a3527072e3b2fddac1cbed76a050b90a0032e50817ae8b5c6c194ba62a06532e8a81062bc0072c41cbd0ecb9480418ad73a)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10678db88bdc1cf0001df6077ec4d84a04c4abc4d049c1e6e5caec19e0068a01dbb2c18e7065cd7981bff06ff41bfb5b65a7076841b2d06cac1c7f52006486e571cec1a84c73b06e171cec1b94c73b041bb7065901d730eb854805bc92f41966dcaf76b04fa3aff2a281774cafd76a06d3214a81071c83a0012d12e078b81df112a12512c12806a94d067f81a207a7071ecc841ebd07990cec1c65065a01b21064fc1a7806a80ac81c37070d41b3900dc875044ec1d76066f419bbdbafc7b041d6b070fd8f82dcee72a108641078edcf81e7dca864390418b1183ae90a01ba4dc3b07f70c4241ebfdc7a04196e674672001a7c765bae9281670065f0197052e1b692c1004844883c41db81200fc0f52790f9069e5dec1c6f078e0cbc1ea5074bc1d3107aacb07ba81a7006afd96d0ca813e4064c95ff72e14e41068062bc18b9060a018bb079d1ccc1e72181e3006bc418a7060b81933590dcc34e4928803b2e1013660d9ac19770659cfc86da4b0400f2068d4e96ecb4a041c10bc1c3f004818062d4036e99c10eda6480400fd26f0f2074953b41e2e46506506bc41a62061f95d818a7060081ae9078a14070a400f6076b43d43a83b09b81a6e06406bc15d418a606985f062c81e69078b5ffdca818b0079ac1e7a074981ea007490c90187e7e97be060941a2f064aa56d8ca813372e90e41 0x54981b765fb064b01cb0077981ce4068076f16fcc82e131cec1072a5ea43ae54a01064d96f019350eb84280532bcb9ca64a059bc1a10bc0177078ec5d8bbc5d05ac5ed7d05c81eae3a5079b81dad07bc01a2000dcba3041efa076994072b819b106da819a8141d286ceb1689f074a802e9c4c107794890187e064c4e981ee8227228066a5ee41c75062907fd7801b6785db64a041ea5642b70b040173079cd7bc5a05b50076a01eeb067ec1ef6076887072e8bfc8e0032dd1810cb432807fb6d0e410c1dbf6f9c96db4b041ca4063d81e7f06d80016d078c45a85b81e6e078917a85b05a0584b945cc1ae50768c1ee6067d81ef1075f403729dc1232281ca40669c1b60063cc197e07a8cde81aa936407190d801c7806ea018e106fa372bedec1fedb319041f74372936cec16a606dcf29f6c6c1061c4192477c10cfc1923079e41b3a063c01877065f257210a811fa63ea42db1b0419af07b6b30059c52f9074ce0a98c681005805a41e271672bb16313e077dc4cd7801d7907af019ec07b9c1d73063cc197f070b41c275e25b35ae06ce41b373263ac064b4da01be706fbe176d8e812c1de806bf13b41ba406585fd81eb31b2b6dda8185db73a047b01bbca62db1b07fb6c4241016e84ec1eb6067981ee1075b403b6dd41372073c18cadc2c1a62b70b065298ca811e52ed004b84d44a01d6e) (cond (Nat.blt j 33) 0x1006074f40141d3e004074fc00c1d6000207584032a079bc6b81e7b1ab1af1ad079c46a46c46c06b01ee9701f14f003ae55017bf06eac3ad50e0162f06580d00c98570452d0fc032a14c1078881dbe078981cf624193606e801ebf072f01ce00ccc81a37069cd4401dfc539463065a97c01969ec8f76b0550f22f0581f9a901fc1cf1001e6b1a61a81a71a41ab1b21c193406df8900ca953041dbb541d54d41ba562a064c96855e8036e61410eb9538041ee0463068a81961081ced064cc193f064dc1ebe0f2070c41ea243400688c806846a469d2072462150e14c81ba2627064e01822073d81ebf43213a439067ee132dce8107a803b03c01963006b069c1ea717f079bc680bf85f05f5007053006e8189419360c0325d401077f41caf4357ff073ccde55ed5d0cd42f4192b43f072ac4dc01aa1a507a945f8bf05fc5ec1eb306bf0e06e52e06df988c19347fe073c8de1ec95e95cd79c1ae3141b76064b0cd2e5b712c100c7423041cacfdc4219041d81f419ea6f06ee00be05e81e3f17f1a1281a978cc914a81abd06de97fc19307ae07adc1eb1072d01dea073a01b0607780252b064f05201ce4067d50a801792f7078c85dc6941e36241a54a41b795fe064bc1eb0072cc1de90739c19267ad575064cc1ef40709d0ac1eb4462325feb8719043ae19201001e3b2f417b17a17607acc6066 (cond (Nat.blt j 34) 0x12320701ff681e088ce9c1eec228301c81e489c1c6f0a0e5db068019e907e901c75079956ccb062ad1dbaf74b0418b4069981a62082812f81ea246073747600e0776aa95cb43a06572e8a81cbed74a046956a8007b807e81d4e84a2261fd07822d247e5a981c9406a0730678c1f7e071bc1967068e90841a3decb710904186c069801c622b20cb852806176d0e81062899888078f018acba6d74b0400c1b819d3f40081981b6c0021fa066e800889c1aa200c6c1a8b06f1f01f13781fd078e92eb2eb5d2c11402e5504106da4196957b0ecb528041c637f6061e41a2e00b8522041a300618001d10690601ec37306a19e0651f3701907f08847bc3b2dce0146400edcb105eed6b41a29068b41ca357a23943452400b8643055850fdc851801a6bda6f74b052a51801a2f0020789001ec06034968798db41907a4c06ae8237a0e05be5a9068941a29071fc1a2d5a0007ac7e41eb37c7b8795c1ec5de07ac5d2c18cde2e1b1d2c1726069f01e61069b81ab8063060841ac3ad4ca0100fecb406d7210e81ec8f74b050ddbe0dd92981e3f4a3dcaf74b049ac1c340045ceca6d74b040101d39007078a80201d3100b1ba521b6dd28100d1e00eb94380403c81e1a85c74b040341e7000d07ab9ce40346c06f616990e8100b07b8402c1ea17e000b1ad0054321040246e01d380081b8074e401c1d3a 0x10031110bb432b70b0400c8e8a0650030a26e647f0020b16e56a4002079f40082c029c1880086063ac0082b81bc198008b233062fc010189c0032652eb003234241a7800223c2018a30023b6069c800c2897c400c1ef0063c0010800323a071f00082a01c7f0018dad41c41e560a722922d22823107b0a2548c03916d59901e6e5018614f9062f81ce2069a1968c8281075d6172e8e8195cba3a041ea94e573e46747d001eeb23a0a306d067b81c7a07ea548cc101db0071b8036e91c1fdb7109041e6601c07107a6ae3a90d8899b43e80372d0c107a805001f81ee6))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v890 : CC8.value h 890 = h 3 7 10 := CC8.value_turn h 3 7 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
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
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v890]
      cases h 3 7 10 <;> decide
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
