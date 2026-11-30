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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,true)],[(2221,true)],[(890,false)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4012409873180400b6098431804012009872180400ab09862180400b009842180400aa0fa09876080400a509865080400af0f609874080400f409873080400a609842080400a409841080406803fb710101800fedc20405803fb700101400edcb40404803b72c8101000edca60403803b7290100c00edc960402803b7250100800edc920400f400cba940400f200cba90040000009f0403b7210101400fda840404803b6a10101000dca83040380372a04100c00dba8304028036ea04100800da98504018036a1d810028c03261c010000002bc100da8640402c02e6180100b00e9764040240325d90100700b9764040180321d8010040740098764040000000f041c40261d881001bc0261d50100606d0098744040101ac0261d08100000023c100875450400a100d654504007f00b654504007d009654104007b0086545040079007654104007100ea73504006f00ea73104006d00da73504006b00da73304006900ca73504006700ba73304006500ba73104006300a873704006100a76310407c029d0c410018c01950d410018401950cc10040098726040000001f040261c90101a006542704060019508c101000a732304038029cc54100c00a73130403401cc854100b004321304024010c844100400a730504000000bf04029cc0c10000001fc10032103040000005f04000013c1 0x401a30fedc980401a10edcb9804017f0edca9804026b0feba980402690fdba980402670edba980402650fcba980402630ecba980401730edcb880401a60feda8804016f0edca8804016d0edcb7804016b0edca780401690fedc680401670edcb680401650edc9680401630edc8680401760fda8680401740eda86804013d0edc76804017f0db87680401390fedc580401370edcb580401350edc9580401330edc8580401660eda85804012f0edc75804012d0edc6580401f90ba965804013e0da865804016b1bb09876580401250fedc480401230edcb480401210edca480400ff0edc9480401320eda8480401650cb97480401660fe87480401640ed87480401620ec87480401600eb874804013e0db874804013c0cb87480400cf00a9837040085c801370ff0da874804013517c0e9874804013317a0d987480401311780c9874804012f1760b98748040083b8012c1730a987480402048c02110075437040197007542704010488025d514100212200212c003e05a0261d920100213b003d4594261d8e01003c026194e01002138003e4580261d0e01003ac26190e01003b04f0261d8a010039c26194a01003c44e0261d0a010038c26190a01004d0261cca01002fc2618ca01003902610ca01001e83b720601002b43b6a0601002e84a8261d8601002d426194601002fc498261d0601) (cond (Nat.blt j 3) 0x100dffb68c864100df7728c864100defee8c864100de7ae8c864100ddf6e8c864100dd7f9cc864100dcff5cc864100dc771cc864100dbf6dcc864100db4dabe9cc864100dacda3a9cc864100da4d9b69cc864100d9cd9329cc864100d94d8ae9cc864100d8c6baa1cc864100d86a18c864100cfc78e9d8c864100cf46da9d4c864100cec5a5d94c864100ce4787690c864100cdc6ff290c864100cd46fa9d0c864100ccc6d1d90c864100883b69d8241007fbae9d824100883b6dd0241007fbfa9d0241007f3b69d0241007ebee9d024100ca04ce9d95024100c83fa9cc24100bfbf69cc24100bf3b69cc24100beb729cc24100be3ee9cc24100bdb6e9cc2410058bea1cc241005832a1cc241004faea1cc241003fe9d9482410068371d08241005fbe9d08241005f2e9d08241006b371d0424100b9369cc4241004c2a1cc4241005c31d884241005ba9d884241004ea9d484241003add9484241005b2dd084241005aa9d084241004e1d908424100ad7f8c8424100acff4c8424100ac7b4c8424100abff0c8424100ab770c8424100aafecc8424100aa7acc8424100a9f6cc8424100a97e8c8424100a8fa8c8424100a8768c84241009ff28c84241009f6e8c84241009ec38ea4c84241009e438ea0c84241009dc9d29cc84241009d43e5d8c84241009cc3b1d4c84241006943fb72e01 0x4b85949c42c100cc9909c42c100ccd8c9c42c100cd90c9c42c100cf109cc828100add95cc428100c8949cc428100cd909cc428100ac595c84281012915188428100bcbfb6e6241012836e195241011f8aa7f9d95241011f0a9f6dd95241011e8a97e9d95241011e0a8fa9d95241011d8a8769d95241011d09fee9d95241011b3fb69ce41011abfb29ce41011a3f729ce410119bf6e9ce4101193b6e9ce410118b72e9ce4100abbfaa1ce4100ab3eea1ce4100aabaea1ce4100aa32ea1ce4100afbfb698e4100b87fb690e4100affb6e90e4100af772e90e41010dae9950e41010d321950e41010cae1950e41010c2a1950e41010b88e7dd950e41010b08df1d950e41010a88d69d950e41010a08cf1d950a41010988c6dd950a41010908be9d950a4100b8bf69d064100b83729d064100fe3fa9cc64100fdbf69cc64100fd3b69cc64100fcb729cc64100fc3ee9cc64100fbb6e9cc641008ebea1cc641008e32a1cc641008daea1cc641009aa9d90c641008caea1c8641007cedd948641007c69d948641009cbb5d08641009c371d08641009bbedd08641009b36dd08641009ab2dd08641009a3e9d086410099ba9d086410099369d086410098b29d0864100982e9d08641008badd908641008b29d90864100eb06ddd950864100e9ffb4c864100e97facc864100e8ffa8c864100e87f68c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1da7fb3b0405e6da7ed3b0405e4ca7ed3b0405e2ba7ed3b0405e0da7eb3b0405beda7ea3b0404f3daedc3a0404f1baedc3a0404ef87edc3a0405b6ba7dc3b040460a74dc3b0405b2ca7db3b04043ca74db3b0405aeca7da3b0403bd765da3b040436b74da3b0405ae654da3b0403b7765ca3b040428764ca3b0403b3765ba3b0405a6654ba3b040569649873a040567549873a0405a0654873b04042cd74e32b04042aa74e32b040428c74d32b040426b74d32b040424a74d32b0404bac5da82a04037d765c32b0403fea74c32b0403b6a87b32b040377765b32b0403f8a74b32b040373765a42b040371765a32b040529649872a04056236d654732b040560546432a040538a73db1b0403ea742db1b040537a32db1b0403e6742da1b040533732da1b0403e2742d31b04052f32d731a0403be742ba1b04052b732ba1b040526a73b31b0403b8742b31b040525522732a41b040331765a31b04036c872a31b0403b0742a31b0404e5529871a0404e3429871a0404fc327654731b040325652731b040376642731b0404f3321ba0b0402ff765a30b0403a0742a30b0403b0741a30b0402f9765a10b040334873a10b040378742a10b0404e2732a10b0404e62f1654730b0402ef652730b040360642730b0402eb651730b040368621730b040334521730b040368421730b0404b82e3654710b040 0x426150a013f485ba74a0406fcedfba9a040567ed9fb8b040565ed9fa8b040565ec9fa8b040565eb9fa8b040561c9fed8a04053be9fdc8a04053dc9feb8a04053bc9fdb8a040535e9fcb8a040537c9fea8a04062decfda8a04062bebfda8a040629cbfda8a04062752be9fda8a04062552dc9fda8a040527e9fba8a04052bdb9ea8b0405ea527c9edc8a0405e8527b9edc8a040523c9edb8a0405f9cbeda8a0405f74ffc9eda8a0405f54ffb9eda8a0404fdb9eca8a0405f14fbcb9da8b0404f7c9dba8a0405b8caedc7a0405b6baedc7a0405e9c9da86a0405e7b9da86a0405f4c9d876a0405f2b9d876a0405f0b9c876a0404f5c9d875a0405f595e874a040675865da4b04067347e765da4b040671865d74b0405b596da84a0405b3c5da84a04066b65db74a04066965da74a0405e5c6d874a0405e396d874a0405e1c5d874a0405bf95d874a04063f865ca4b04063d468765ca4b04063b865c74b04063965cb84a04063765cb74a04063565ca74a0405b1b6c874a0405afb5c874a0405ad95c874a04062d865ba4b04062b436765ba4b040629865b74b04062765ba74a0405a396b874a0405a195b874a04057f62165b874a0405ff865a74b04009090057a5e15fc659874a0405f4ea7fe3b0405f2da7fe3b04047bda4fe3b0405eeca7fd3b04043aa87fd3b0405eada7fc3b0405e8) (cond (Nat.blt j 7) 0x113007c5c289cf803b69d414ae4a44643b61e40a442e6a12ea1b10074321049b59f18e8c8cbafb68c42414032e196010660a70ea1aa1a81b500cb954041a832d502010cb520804606f096421804bad3c61928cac166fb5d864a0761b8cac100bacab58d002590901ed864390425884201b5d862a0618a8c6c10030642a73bb62eb86d74b0402bf4e9664b86d32b0406245f862817f0660680690fedb68054983bc1994e8029d8941411c4dbcbfc029d084146006b3b2e3e9ec118fd48c570965208053005420006e57692c1eda42090405ef5f6430625250e8db803690d41b86da3b06e1f68ec1b96da4b04032e19015fe2d3ced9368ec14543be016c97a05bcd84029d914143274bc803aa1d41365513d42f95583b15856ac5a05985932ffb6281cbfea8a043fad96010cb95180432e54a0109643280402594481009652204dd48ecdec150c4201fea310906d93a8ec1d87ea3b057b938c150842010c5210804eb717590a810cb642807593a8ec1cbfed6a04013a4e20ab0cb9658043fb6e6010b30fedb88053cd3b43f2e56010fcb94804ba4c244b85b9da76a06e769d2813253f7095432804042b4213e133312e1eb5b80095424042550860123127109521080404b54e9cb8da7b0772e1ce414255f8015e83f2e16010fcb86804a916bd698f982614ca01b85da3b04e81bb06f0782e369da81 0x1434236088ac4881b06ac1b406ba2315ed4ab07f0eb2eb07c5b91a25bb6250cb9508043a4d0096502043acdfccc41f851a80c3c01d828cdb55cc291bcb176192810a500cc4dbdae02982a03bc29c2ab17618a81008adac055b317c0f35ff18706cedb963904c32e01ab88a41d1066500fdb85056c05e43c07fd2d8b89ad401d8c8415b15fb781901803258ca0100c9644041987f83fae5601eb96319045467327c5da74a054d831508201426310a0402b96ac0e00660c94218046df176e5281b94e32b0761ff8ec153f007e96885ad69194418c55c9129092a1a9cad018131f3036fa9da81143f6d96011f2019bc7d99d95f859d535f5a83b81e70fdb768053855fd6c42a0fb4de52e4e1eedb8ea7b043f6e1a011221e60fc965805aed9e4be8aa3b6e8c24146b07dc95da4b0725b692c10fc9528042a2192e8ec167843b0ae56f56395b732a076dfa8ec1007a82c97f36e7a9ec10b636d007a198032550a0100c9654072769d681c9da76a04029d51413b54a70b2007899ad5d0dd15a84cc2a95b15f92c91c8f925ae9d2813c1ec42e566c0c96428044e42c3aa190e411c4808018b95e92e1aad5c0dc12b8bd0261502010bb0fdb85807b6e1ce415f946b27556312c5af07c0ad0c54218059fe56e9d2811680a40fdb958043c43e46f2a138cac14fb006d98fd4f849c1f95c83fb6d60107f07e))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1576dbfea7a049f1dc9cc0ec56c4cfff6e8c2410985208054859133682f42e41ac58616dcca810ba6287311674f401ba1bf8a944e15a5cd90a44e51dd60b40c96528046c46dcce975802a30ee63362b1f416b62d63f6776803ae9cc100eda7306e7a9da810fea768042f01f02b82e8325942010c96538046a94eee3a9da810c953280656e18e812432590e010086431054f830a514de0c0c95418042fc095b873a049b94ac2bccbc06b00db865804e7202ef060e43105686009c97e878c4e99989a42c85981fd4d8389c8c635bfcbb818380c5432804150c8201fea3209056b84ea3b040060e5ca8ef4c9ee1fa8ec112a00fea3504d944b02c9cc16bd24c026a73f0b507100fdcb6057e57c46e84c57cd8f5fb93ddbd8c8d08c6f0fed50cba768053fdb87390470a4076174eb8731907ae1cc241082982952a4b944982b1ca96a56ecc103013c8bf9fa4df8da1ccc19049418cb5ba2e484ba32a0569f2ebf8ec101ac5ab1cb0984036e614113d5e81b11285ea5fc6347e953a5304622640074301041fc4f42590c2010feb85807276e168100edb80041d428cc0f460d0f73ab33d0aa106d0f0fc0a272057fc5db84a06e138cac101407937233c60325082010f86dc57b008d8285d5e05e64e46e33f01a900fdba504bbc03ae9dc15bc1a50fc5f000eb874059bc8a803b6e1c12ca7bb52c 0x10048c4f17b1f8c013d2ee621eb8fa7b0402f367d6af12d12c12e1e326c00bc977d8060a99690441819e898c6e99f1ab9b98aad24cf061e55d9dfceb032e910a5e00f108bac7884b09ac4b407712f16e56792621b97973d07caa9148e061e15d5dfbfae1ce412e7c5d964a04182759756500a4323046a1293b61cc241ed8731904e982891a8e0bd1a500db952042f469c643b3edd9ea86a046a02f86ac4f90a18b84fdeb42f458402e458f6736a50690f2d9ea76a04484036d95010fed95804afc036e540100b91ae11299b08d46b003b6e0c100feb8505027b00ed8730403fa1d4143edb9e76b0438c466967b06190bdc5fc3b03f02fa52e1ce812b50ba5a20c943280407352bc2403fb6d017f3dbeba8a0403fae9411d9848a8685bad98d9d5ab45b16852c52ad0f50ed5f43c81a439bae7e9ec12712b32af2b1172170171dbeb95a0539c5c85cc036d94011733ac4ec0fed658045cc5d45e9d898dc5d85dd48c5e0072d6f72b463c22517c63e6706a80ff0bb4859d5f12b12990e15e03ac3b41905a09b42e0800edb85043836ffaa2812ad2a92ab16916c16a16b0af00edb67053845b05b45b8e9d39c5bc5c6e53a8ec117573d0094324058c4250842011704fc17101c99bc1bf5cb43e18dd8f4b57700ba875047fd1b89f44fd5c1cf51f9d710c12902cd9a1a801cc8c9db76a07276e1a81) (cond (Nat.blt j 11) 0x100db852043fb616015f47f34fc1b422063c36872273a12d07816507d13a227060adaaa12e9ca81da7e32b0400b00a95253342c2ad3d5b6ed6ff7370e369fd171fd2fc12a00b84350485fc5345727f11ff00b86310450b70b862d334060a9fe91a50dffae8c2411fe174db6ea3b045d5fa8864b732a056b1b807fc033d16c0c96518045f49950c96a87e87f47f1af9fa407a67e433b72f6f70bb0a80a14ed3c4e8029d094106c48484bcdb91100edba3042843e9b843c85885d81cb176d928116717907326106e544ac021908c1143a031f8842ba1b050e8c06b46a7e301addf887d56ac3ad92e8ca8167814719fd400610609828003fb2d816ba3ac954ba3b0419b72e8c2410ef4341f1674721a30b0761f8cac17ef01adc46c57696b512d1740bd4ff3a70e616a16e431467873ba1b050f372e8424101e8d7c17b82c86f459c032907606f6b127a1f1061841c01c5408c80a00ca01d41b8186006f0704d706d0766b02791f06b27305783e2063e018f66aa5be5b85b60c54318043108420196b873a0458b63a9da813a000c4324043f82ea19601c4d863a056e403207a506d066060e019c1a0b3c194036ea1014b175a9c9c079c3fc0315090116530a1b71ba2160d964280436590e014204645e206390029c40c10abfeba10904dd16c18b83d03ec3658ca01963ba1b0405ed4f54393f91b9 0x1061b81fc0060d4eb1cd9f7680f94d22ff1787342fd2740f253e1ec30f1be1bb2b56700740f40a477026d4a620928190c8201360286164081d85a42858852fc9ac18380018333aa76e0a27322fb272743dc3c1cd102fd53c1ea66e26b4a4187209766445d8a346f06e4acc49c183b0720f277e061e52f02c610ee86c10643108054990c68126526920900182f3a676a07e72e2f726e643cc3b1cc0c2f95381e666a2674a0edba31906592e8ec10c64328071b6e128173e245b8029d08c1106cc6c0aa83f849018320690e97754af5b74370a82635f706cd84ea3b0717610a8100e93b6908641da4e32b05b808f407be7bd7fb383a003fb6d817247360ef00ba8350548402e90c41146d725b5d2c1c96db4b0478cfd36d3f8ec15ad6b923601edcdd03a58a0182167a0e17681a327d092d86ec183932d3232485e800dcded83a189c18205a10f04750f64e31a227c0e07674e92355a53fbc5d872a0419311c26084201feb310906a0acc6c101ec4db9be1ca9d8862e10e36224f67fb57c674112a11c8183d16e22f3272fda84b32b05af761facec13a22751a917b01eb9fd03817fc6e4895fd86b2ea190e412e300da41dc2d82bdbc4ae914fb0b11d8dc6c4888894206c1b007301fc5ee1eccda02d42b900b01818ed5666f02b94fa0766361b013913a4b822622122446a06012907e0a3265266)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x5ad19b819ec06b4786aa48c8535f66b25c3fedba19041813adf00186c0685f44b66ac6b266c067a81a51e097a84760cb95480469cbc09acbdc5b8e060a72f69da8194cb62a0419bf6ad06767946f0639819eb457bc3b6dda0171a883b6e1601854b73b048e94e95b819ed8b686c14c0060dc1807060892b9aa999019e20614706a05e87e4167166066b5ac91b882f725c28b0638419e64b046c5ec6a4319f1a9ae729da81b95c73b043ae592010b9540804cd54d15a0c06194c862a04d3c0060c4183768fb92a1a918f819bc6d1a99e9789ef858458019a76ac46800fa87504bc03b65520153b63e9ec10ed86580419b05e267e619a918018b7066f19e83b69da010dba768042d08420100dc9850488f2369da810ec9658047fd316a52853c57fb68424100dba130618b686c14afb4c862a06576dce817e9edbfa7b04cbc3b6d96013242a5dbfa76a04ae0aa652e18a810fdb94804000dc871065761ce8194c873a044f1f90ce403b57bd73f1220ad218956b51bc19a373766b6696656630054324042bc18a10eba768047c10b50bc19a51e21ee1612bc0c95408042bd3d94ab13618a8100a71010618ae86c10b60018373ae0a60fb543d1cd8bfc9d9ce1da9e88185432107656017a0f61ee381d511e01bd12b2b70dcc1bb8183b1f5061ccd9c5d418c9b803facd416236f146316b0a016607e 0x13750cb54280552e1ce810018e00e9063f41dccf940698c18c1831dba4219051b4295ae9cb8183e06343b061b1ad9ca02c0dfc1a5cc81969069c1cb002550dc195da74a05cf80150c801064a8250c82010741fe0095324056aee571d2c146f95cba4a06572dd28136706080da45aa572e12810eb1118818fa6a9652ba1b043b02a81e42d9bb2572d9281322002f03b6e1a010ecb86806e1368ec1cbeda7a07fb68c241011a818ea062b42d9bd81f8db57068c106fe00965360418cca8c53706d0a20dba7480436e9d60172163972b723096320804cd43a54ca01732b10b06576e9281fedb10907ee908641521edfba7a0657b5d2810018be0628418bf0aa00fedb505ba41c7b6fea2c1061e05a5bb9ff962fd068880290c9c1dca421904fe4182a07d00dcb7104032dd98133b15bb06067a4732932b0c9119bbfb6e8241070012b10acc95be80062d818780a16e10693380ed95380402dd0d4195db74a04f8db9832d94e010cb652805bb9998dedfa76a0403b595010ed542805536dce812fb6f26f0578062be1c6e82c186ba74a0594a1c6c10eb86580404270736775ff4e1067d45e819ed6bb6b96b76b30741790750607c19e06a76e547d6818352802594c410b9532804254c82010095322040258c98100b9654054d49f0f7deb418084ef26532dce81300372dcc106306200186106a4b8) (cond (Nat.blt j 15) 0x53c81965064d44f81b1e07c3e50aa2ec0b9632804197e33f0eb3b2069c1c3e03ab6e36bf600329d9010fe061f1aedbf76b040372d8c13449837fc7305e86201271220e0065edba109042c94ec1929107897bc01386be47f197b819730ca6528042f03b594a014e76b0560edfba6a07fb6e8e416a00c01330ff6f56f10ac0648c6f03ac36ea1a010ff4e36ecedfba8a0418fb0fc873da1b061b69d281121065b97cd7f4012e069b419fe66c728fed87390403b6e941062b83e52f41a6f0659c3dffb6dce415e173db71a056b95f3fb6cc64107c864db3b0402dc40c10659988c0064a8499aa818aa0b437b3b700dca7105c8598c18b50629f2a150e414b5061d8193f6bc5ba0019274b7064f0192a0658048c186b44c941a363713a60b109542080401d4c8417cea0abc1964065881b4dd8ec90980372e9c1198f9be818a24b1064ed6d9f99af1ae1ad0c3b285ca74a042f418addb8631907721cc641321063a4fe8f983fb2e6010018636a100dba73043982d499c32d8ca010d48d28b72e8c6415a6003dc3bc1f16b41a75069cdefffb68c641096310804cead8f686c136c0e65f01ae0129c18ff064802841a6d73d73b73973778183b7292c2e550a010710a60ea14dd5db1da8b90ce6db69d281b9ca75a0432d90e01060bc2a80063c8dfd9d13fa152e8ec10af0ab060b4df42a0bc4032d9501 (cond (Nat.blt j 16) 0x45f02bb27b69e8152a100065fc19e553c1a81363fd246f1e9018fe1234fb064b1dd9df85c10fd8d9e8819f963e3f83e30678cae43a594a012c185ab53e01aa04f666507b154a0db83b254a01477c9ed86a07f69086414bf0068c1921783b4181fe9fda7a041803fa54a010606805341a00886363f0066ecac54c419224ad6be068dc2ec40019ac065d94cc5fcf9819e05ad7e77e57e37bf0cba748043acde930b9166064a90d4dbc70ed952804862d2280b5432804b86d729d281663064948952817f4fdcff070f40f9172065ac4965b6dce8167832900197d0669819b252d1793e042a7e373b73906185cdcc9c18eb4307310ed965804d07a06490192647f07c73406590dd0a0eda748065b69d28136736b3251c3b6e56013f60cb9648051e418feb5c964a042d508201660327636963da1b0458c017072e0e9128065807e4016f6ad72346e4380fec958040065d05b43ecf881ec1b419ae2a70ab3f44036ab767063be5729d2814fd0669d889cb1c9018be001972066a13fc5ac1e41aca94e4ec0fb4f80a93f20bb0d953280419ab0f83bf0a517e7687665f8063803952f6e57292c1063b418a973795ec74a0483a30668c015080814bc6250639721f68ec106a0b066ec8eda7a07f68c42410fec86807b3f69e810058402e1ccc172a7285f612d1e9dcb7319043dc2803f1cc40065ec1977 0x16a27680ff1e652f1e7b9ed86a059cc3ae54a011753320aa1e9064c84e11ec4e84d00067a07c56945fd1981c9f9dc0a51b94a87ef7eb7ed0659c1a32061a57fc1d8cd950751ef1bb6b933507a068d99fdeec6f86f45dc3f078c7917671134652ca1b045cc19a41e71e8365721ce81190f50d04cc6a81979064bed4b286c11b07c2e590a014a83c3fad4a01b5ed64a04006bc8026190015f500d9643047d8037191c1280361914100dc846046c0f17101eb8197000c952205e3b447c0fec5280717b59281c5ed84a0590b686c1843da1b04ecc7b17a80066d019e15711bd6a51a547406642d0098522059b1e986a46a06b86bc037284c163d952ba1b0654b286c1852ca1b04196406598ea721f686c1536065852f10cd0e018c4c04d46b819a716179ad4d980066b419ef066cd5a86d8f16442b5deb05f91b5f6647b07b27b4060b81a81820061f8d9094267a077e1a31a20670e11737a818032615c10658419633a60b91a63644b0db8731904bcc1810d50c12e4193e064b94cd4c418c2d90ca01679964da3b04690e9c188d9c05657fb5320f20b54aa0eb9658045c818f000cb952041c4de00067f419eb066946b8713c4233de905d9194789ea819241297a87ac00a74150514fc07e11ddc5e45fc99da9c325482010b95208054e018c1ac18eb014f86a8f9419e52bb0644fb06a959c01928))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x452280e55364f06a32290fec658045842da1b071bb6128101090fe418354a1b5c642a0719368ec1001a27069908c17906069c41baa1aa1be4a5061e0ce419bc5371695b3061d819a61ab5a106d956d568c19b47fe0618018740e406bc8ec003fb68c1066bd3f8fbd4c14baa190864120186c0e1ecfd86a053d83b0a067e48251ed932dce811751734019b606698c34ef4e3c0068881a3f22b5bf069b01ba51a51b94a0061cccd019b75321645ae061c419a11a657c06d80186157e066bdfe4183b06ab01bb300a430704186e0be565d86421907fb6902410a55295274f70bb0fe9658053c039819f3425bb1d281c8fda7a043b190a0147264cba3a07b2ff6ac11691819ac065f0032e5441b64ca3b04ec43ad90a01ebfc86a040068f818615224a60ecb95804cf00068e019f21fb5af0af1a947007c22f061cdfe5fddfd5fc419711e34b2066068f18a4280d81f07f1f91e52c1a3632c08f881d93b01dc1e14d805ae068dc6a01ec8b91bdfd81970175281a3556b065e0706bddfe1fd1fc01941a3b061c98a01fccfde0ae30613357f57d142dae7b69e810ee00ec8640471b50ec652804cdc2bdfa55c019371604a013e0019ed5aa068cc7d86068c46901dc8a91adfd1fc8196c171567065d01842a88c8dba7a044b95e02e594a017ea1bc4ab7ee068d4186c622079339601e07c86f9af01a39 0x126307c0a24310a3015f81ae00638c4c84f42c44ec006ac89f81abf4ec5a306cec19e006fe018ae6a40688818ba1f80638818e606bfc1c2613222c4f37431e8062a89a959c1824062801a6a52106af41e970fc86580419fb06e0a91b61bd62007c1e4018c04c1b4ea5a106ce419be06af41bf6062b1a8818be0096532059e433ceecfea7a0418a4001a7d069c18b41aba062e49854c89a84b5857e06cd819bb06fcc18a9062f539c89d3b94a8b068942afb23e9ec114187a0daa215328ec11c1a252670018ba061e08c418be3e34f93bb1ba73e642ba1b04bfc006aa01ab54e257906cc419b606fb818a467a067e018b01ee062f01ab906acc2590820107030010c8081062067c03b21960173906895507d6a15e80ec8428046a53ccbbc6c0be80069989bd88c18af2375260f8062cd44607c187106c001a656220698018ae23652723f067c818aa062d81be81fc4e300ec76407b3e9da81ecfd76a07193a8ec1ecfba7a05fbc186b0628c187b4ec06aa01be1931cec14304ef95c642a0419f337200cb866076e3e9ec14bdecfdb6a06d935cec1001a3906a8c18a222aecbfa8b0419405f45654bc06a8418a466c5eb2724e93432e10a012c006ab41a35068ed7c88f82a819ec06a8f21368ec1069f8187d2254f40e6067a4037259c100c965004187f007421106d721ce81b5c842a07721c8641) (cond (Nat.blt j 20) 0x1791062fc95e20602bf2aa42a2a92632af367539063c4a0ff73f53e06fb81bec2642651d5801a01a691704aec9ed64a04ed031685b795b864a055ac006ac59b8ae8a895c458c8cc8e0ac41aaa16194db73a051a03b650a017b676a26200adc1af8063dc18fb063f47a8980ab803fb0656e41b5001b26070c41af636f77d7b13fa1b46e300ad018fc062d90841c2e063a81813e49b0cf8ab1df1af8fe4006b9cacc1af4070b418fb0bf063a418f3063e41a2922d22e626068dcac09f56e06e14841af8063dc1b34070eca47bcbed86a049f403b619016e15343f67792a32a40fb731733392983b590a0152812c64db73a0592e1ce811612a55371f01ef1f3019841ae12ad393b53ec1aee063cc1a2323b5220709c89c8a18801a31063a418bd063b418f11614c18ff06cf01a370689c19ed0ae2701bc0b36bb0b52108044c4fc402d4c90162a7732a827506e101a29185864da3b05316600fecb4049ed0e83cc2dc60bd001abc63c063b819fe0708888888d7ec1a2c0639018ec06106b9c18aa26a2780f95a100a9c1a2595c864a07723e9ec1109dc3bd90a1c6c10b80730a6b9ec86a041cd0d03001a245a30754330710a4072ebfdc6a04006ad0a813b81ae10639819f622e4f506fe87e87ed7cc1a24062f018b0063901b21070a04d07a818ac5a126c062881abf6420d5a419fa067801a6c0a1 0x403226b62b8dcbfa7b072df686c12f7842b71b065bb6d281583e175bd001af46b106cc4bf41b3e2ab0687e506d895c81963069cc1c7727727867006a8418eb064f4b956d06986c5872966816b00db8770418ee96cb74a042061bcbb5384301ab81b3b064f81c745fb26316b3c1a3a1ff0fe1c98819265e91b90f40f5001b2d06bc1ab4be41aa506ec81c2c0ff5a00652108041b39064e0b816bc68598cb88036591412a556c064f41a6d071c49c49c99a81a7b063941b68071d46ac0368c541770942da1b048f4b96cb84a04382dbb61281103ae50a0165b942a056b14f0006b9cbc1a901b31064c0ae169c5e58ecaea5bb61281b9ed84a043a04fc03fb2501b96ca4b042ac1a2c019fe56e10a8195c842a044ef2135cec1b96c74b057804e0006be8b98a06c9c192c068f09d14ec1c60260261639069a81922064985e94d019da07f741a40372e1c10674c3dc1a711785f61612af001abb6782e406c949c8f7ac06ca419242ac57b16d064a01b35071885e01a8193653900dc96204ad0032594814b14af5e157b5bd0ad0e86f0060d87b4ad08a971676024720cee8006ae19d4b841b2206484aa55e05a98b0aac2902881a6b00b819d01b2126e2dea0ac56fcac96ec4535512d57942cdd53c5efb87da1b043b6e52013b5001be52bd67126b201afe063f41921064941c375320f506bf01af4)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4ec17a1bdcc881c7f1725f3a964219045958e8722c072b81bec06eb0032e9d0153e067d81ce4066a819e25f3065d81a8d841baf0064320042d18b98a02983a58ca01060c3f2e8424112b074c96da3b04f941f81af200d95be44fd8d003ae58c10e9650804be492252390619c1aab00edb96047fc7adfc091ed53627b0628018aa6615cccc006ec0d841b3c6f506c9cbbd6d84a01aa1dcb72190402e5c8c1072c0e8d6edba8bd4036e1c41071c4591794f06dfc7fc8c8300ed9850479806f033c069f0bc88c81aa4cb7da3b056dc22ccb18e818792661e67e9001b7733a67b2f023006a881c241fc36e00a8423047914b41bbc061dc18a1061841ba26380ecba880402a08441cb7ed3b07fb2dce41fed31090479ee8b4c6c195cba2a0406e5331069c43063fc4b16b49a86061e5494192b7bf23c27a108d86b87c006e406d90cc0af96941a7000dcb750418fd12a5ab6ba2e5071884d56d81b74072a41979065cc196f2a907a5b83267f706c70632127896eda4a048cc6ac7b4006d841b2406d88cb5b85fd419754360729ca9cabdeb49f8ede5b2e92812652a00edba78057f89f8495dfc9001b3e06c84ca9af802e10cc106da819692f15e01b2065c50c81ca32a37b106de81ca750036905417a27a0cb4da3b053b41ab395cb42a06d0b686c110b7a52f896dba4a049e09e57de5bb5d2810fd 0x1001bb206fa41be236362a3a410ae41bf6074bc19fd067e419f532f1e113e2ee16573a3a5c8db76a057ec1a22066981a2c06fdd6135c86da3b040070c41baf3b27663606273a10708c186a27fb21ce4106fc149c03b261411603a1dc864390403219141c86da4b0549372108641064816381c2f6ad40197e069b87f441b800abf721cc2410618018a0631001be673ddc96429041d2056e067f0b902594ca01dc9643904ec0d00dba77052bd5e55d9ca9eb4ee76e8c8241dba420905fb48f56f803a200edc9005a8159c18f501cd0e8053716a767b338001b7673337f32d5f4243065d4d9d8d88a0182d067dc1af36a45fb72a0a596db74a04dbcdd59f59e42ecaa5780073137d06bc5a897e5ca01c3a06afd5c419e506ef830a30dc965804db59ec18ba2a32276a3225063a18bc037b72f065b4196b06084036e9d4100fb875041ae162e27122277122496ca74a0418b636967701cacc941caa17d0ec00b5424041fd7ac196a299ec1c2306c801abe6f50718080ab0b0cb964390419eb0658cdfc806be5ecc65697696a0fdc3209043faea201632ebfdc7a045b25badd281001bad3a4065b0bac1ae601c8cdbc1af96ee06ff0bf57901c661e02b5670668062b403721d4126a1f406799ff09e48a42ac1c8072106ea97a42355bc19e5066d558406ff06eedc80db01b322fa5e113306ab0d381cbd) (cond (Nat.blt j 24) 0x10678c83e406e8c1b7300fdc84041b7017e2f67650fd8658057069ac7e41c3813713e0f767a864ca3b0418ba53486db84a058fee1b1d2c107206cf839039c03b69d013e1001be57a23ee070bc1a2e3b66a5277068c81a34070fc1d6c2a211da49e49e01ba22f9c6da74a0440699d1e257190e8106de0006ffc1c2c07594d94de59801a331f73247700698c216c281b4aa419bd6003ea070acde04d418b212e070bc02190dc1068c47d58f89f5716b3bb3bc061a41ac4dc4f4006f95df0fa083b707b37663d066d89f01cba0c6073f5cf4a98507598bb01c2916a7f8068c01a28064f0bccc1f43b2116b5c8c9c49ec9902069804941c753a03bf136061a01ac006fa0f9ddec1be437527b3b663c1c1e819b573c2a510badfdcb1ed13c072072e403725cc10709c1a26ed9fa7b049b81d631672f0068a46065f41cfa27026b47006dbc4cc006f841bbf7783e43b300dc873041c34061ecadc9f829c9b0277406d95bc019215b826e00f881870066f0bb49f8006f881c3006ef9dd4f849d459cdbd8d8ec00372a58130a2e427b4001d0c44140ec1bb2ea194e41064f9dbdb9402550d0162e061af6e8c4241279dca310904b9a1f2e8e81865ba3b05ae86e0c82e1f28ec106e99d95a8d5a4006ed01beb76b0cd958b01ca93a606fe01d31067fc19f73311e3ec9fa7b04bbce9dce5b8d385d9c2e81a2e (cond (Nat.blt j 25) 0x1071e41bf64290fe86580418f3ca86439061928c6c132d864ed3b04261486016e006eac032a0481096410804197500dca770448daec4801afa86eda4a04036cc4c1a42d31b0418b986db74a04300ecb9504dc06a57880070b50c0ffc1bbc06ef81b702a25f995ba42a04c9419a706dde172e8a810fc001c31071a81b6f073cc3fb2a601601a7662e24867a3ba6bd6a114032a18817bc072a0306ee4cb41d6c0678fb28c4241064b8032d07b063841c68010a01ba62e632c2e3c87ed3b0418bf00da313043cc6d0192e00ecd9e82bc2a40071841bfb4247b8401a6e6263b26792b84380688819fa062c82d54b4fb1dddaec1ba80fec7680419f100ec871044075c59c01982b02908a0032e1c010628419f312a00db875042841fc4d07e85071f5dd41b7e2be2bb7c00708c1bfc3ff3ad6740b077206e8cff01bbf067ec18ad067f4b6b02b30cca803728cc12b93ed06eb01b7c06ea86a1dbcd062071ec1c3d224062d81a206a52ef26e3f0067c06002b81bbd067dc18ab2b93e92bb0668c19ff067841c3c66e3018c03fc3aa6710a607e06dc0187c067b844a600ba103043c15a0cd018650f118dba1fb68e81061c0000a31030418ba063f002e9d8813e43b42a800fd9280fa1d061b81a280f436b001bf9070a41bf23f507280e8da999a8aa41c36075bc1a3b068e4dbc1b6b37006895da01b79 0x1327b87d32b056e40072d8182d4790709c1bef4f43340f02c1ba5065b425948601063883b29da011118c03b68d413e0069f13f321f4cac1073a80072c41c2232f06e813bc18aeda72109041b6f06db41ce806d87ca32a043fb21601ecafd3b040072b01cbe46f3730b132a4a306ae418bd6713236e4181a6d0699418fd069a419270af27b37a072b81bfb3a836477043b7f442c067d41a610b36e00f13b032c0b50b46bdecbfa7b058d8ed42dc1c3c7fb7395ff001c7146d10fedbf8206fbc1cfe378066b4ca0dbc1bfb001c70072a41ab666e0686ba0c2f0fe9bf5b85ff41ce91fc06406fe8db81dad081924065c01cab0b2441bbe001a2b0688c1bbd001ca7071ac1c6c3f86bf07606ad19b019c199ae04780372a4c100ca985041cfb068a01bea06480d0729c04670640630733f56bc0779418ff072999d19d8406f94294cec3072881bff4320bd67833995c862a0419a42f976501194fcdae81de3062061063f47cc196d07108c8df132063841be30a3339075901be907e7f67a406fc41be71b50668cd85eb0be8cc1ba82ec007284fc9ae41de2063f01ca307006ab9998184181ac9c86ca74a061932cec1ec864390403fb2101070a0183200dcb310427b47f0068b41be1768073c00071ec1cad071890f9cd5cdc1ca5073f41dbc68fb1acc18f61ec0659889418ea076c52881c7d6606ac)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1473db8643907b3f6e281068a80072dc18722a52ea001d21073941ce1061e13901cf1072edfd4ee11c9ac8ba88e45bc01484081096510805da47ad2c448c1b2c6e4730737729069a019f806b90196c064b01aa60746274aa07484bd8028c814106bddcc81cad06181aa5fd81c6b5ec1033747aa37e7231a7072cc3b2dda012a0012fdef8ced0a48d8006ca0dfc32dcca016a6072bdcf0b89ea81c0de8dc08d0ce40061c0dc09891a9cc41cfd078d81b2006bc818e447906ab81afa13e1c3071a159dca8880782192dcec1421001cfb06c80db8bb01c4308023c22d00186c23e06ca80150c8c106cbc3ecdb00073dc1afa0dc9648047c958004b44323a9067e91b019f26a50d189ca419341366a966453f065b16b0d941cf51ff06bd1ccae82c11fa001ca9061992c819e00db9658041be7721ba0b041cf11419a24a5adcca8196ba72a04e90a96db72a051d4cd9d9004ac06d88b425070c80072c81ce8060fc1ca24ab067a41af5063e4ead4981b7f7310b542180401508481060a81828481c355e30c95218041c32063c99e5eb59adc9003f2e5017281ee9c84241fa72109054ad7c91c91b7f2e8c2411e56e8ca8114cbc19754213fc873ba0b041c28001cec060d528419bf722070b59c91c801d88441073d43258860196ba32a04436b46b06c9018e473106e80c9fb6becec196da32a040776 0x17a442e2c4161075c019b5066dc2550c6017a5074f41aa406a8819f406fc8fc01ca206ee1bc0fe90bc1c3e4b977642e0909418a74f607347c013f41aa34ea3ec06ebc1a7d3ed4e801e8427a307a9c1c3206f901d3d001cff062bd3ec1e791d0a92bde85e80fe9eb01e2e381db03a406fac1ae53af0624e72a113f0b106f8c1ab9076b909801950c414bc0fd070e8a912d41ca8170101cec73c5a3092c8fa139c1af8001c614b700dba33050b00074c13dc1b616a500dcb8304e46f06294ff13b9ceddb819e46ab066e8e993a00073e53d41d3207485dedde8fd1091e981e28078d01b39068cc1a2f06bbc76f7074d819f707295b9dde1d8cfc81c670c1e730ab06ef509800c8404177b0a83e7073801c3c15ef41ce63f97f1001cff4f3076dc1c75062912f9b9419a9066adde81d3206f9419e90e206e8ffb5cc2414230b000edb7504a841c397ba06e94fd91f1fb9bd4006ab0cf5e892b8006a8c1b7b0669419e57760018a24ee6bd0769dfb41a2c06989afdacc1a7a6bb001d264ed06285206cdd9ed1edd89aecbcc9885e034be6e267c37b7ec7e8066941c7733a079adfc8187a3f8769379b96da3b040074a13ac187f4796b906cd5bb5ce5d81fe086bc078a01a2906b95fb1fa8dcc187c33c37e0668c1d6812b074a9be019ef072dc1820fa8643905be5ecce9dbec600cb8730432e18a01) (cond (Nat.blt j 29) 0x41def3e37294c38d27e10f12c1bb2067a07ac1b3606cd01d7f073e881255328ec106e8d9f82808f41a211e31bb96db84a041cac22f22c52a16a001d3b074b818eb4500e0062e0f0ee2019e506ccc7a01cf71418aa072ec1b2506cd59801b2d4ff06ebdef83fc1d780bf0e9072d418ac076d07071dcea41cdc821728ca81081d751657a41b8066d81b2813e5e017d06da018292ee3303310019ed06cd41b373f75be6a2076fecba19040feca319041b620bc065f0006394182a3a2072bc1cf12664f377f06ccc197b075c01b61160001d6d074bca062c480e712c3e52c1b760e6069c0681cc819e807785df81d6f072c818310f5063841ca22e0069c84a01cbe1802e615c16e000cb85207aff72281cb86439052e40075a01d380c49c614f8038419e32b9772062b03881a6b076f13dc1d6a06dc5cb5de41cad0f0071f43d81be917b062f0aec3a81a3311ec9bd1c9d1a81c6bdcb3109041a72066c01c7646b1f6003070fc19ff06ff41d6a06f84ef81c7b06ee4006cb0ea4cb81bfc0018bb078e8206dc419754364267ad252ec3001d6706d070f00062e41d62525075802b81e7b078e01b6f7277a877306aac1aa506a8c1aa1077e41ca70728c36990a01076dc1a62077b372990e41b9ca86a041c624bd4a7064b030cba868059b81ded06bfd19cfa80069a10a418a9066b80075b81d2b4ff7a5 0x4d9a1f6e8e81066a4187a181ce13f3064b918899e172dd281066814f53fbb6fe8ec1068e40372ccc185cb32a0400760af16c4342f472d001ea3064bc1d418fc062061072c41dbc00c8733041cb41f407bf81ded4cb073a01cba212e0407aec197e5878ee5728ec1121073f41ca5072841d674ccf771fe8ec1061c41b1ca40079fc192b201cb779d072b419e50ef120076e01c50077c09063e01ca5067843071dc19b70ff5391213e8128061c01c71c85d32b04000dca3504196a0789d58000649c1db0101cb30738569da641ca9067843ac3f01db406d0b95218047063fd0a818ab1bbfeca429041963071fc1c71066ec19b10fb001e78064917581ca6066f83a03e41db106a241de900854270418f0061d01e2c3e1072c418fc06bfdfe43dca2418802e108c14019b80f819985ba32a043a5486010fd281c66071bb2d34cac1066c657b2d2816b72c0076981e71063f4186e078981cab06be503c1c7f066dc3843c818c02615001063a41da90f000c8545049066c43c4ee418f47f185cb84a057865728ca810e30f6feca30907b2becec1070f41a235e9071941de80669c19a984b721a05abf2df4cac1fecba39042840063cc6141c7507681906190ec418ec420071e46e41db8063801c6b071bc1c672250659c698283fb2e8241ecbfa3b0419f784cb32a0404e97b00018ee53a5018bb06d)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x6e934cac185a721a041d2c4bafedb309061b6dca81721b30b0400a70a60ba591d41f21073b878c3b68ca01079c80065c81deb0638c1e6b074982942902e1447307bfc1cec060941cf4068b04d859c193f077fc0321cd410641c1cbd072ec0371cd4100dc835041a019af066a41d3f062d01d2d7b70eba748041d3c5a6072932a194a4176a066a41979078c21ae8ca810628d5940065ac1db65b707e07d073b41df8079c81b2700cb985042c0c46b068904b84fc1e2f064dc19f4b84c32b041d3900ba846052c02e90860106bc41d77074d418b4a84c32b041963074901c6206bd01aa4078a6e1b0cac153e00eba840440679b2934cac14ee51d807fc28ccff21b4cac10030740730a7072a41ca7065d403f68d417a8061ddcf4007acc193f5ab0720710738419f9123134077b0294192c064241cb9067d57072ac03728c41067a84c83115b0fec18ab0628c1afec85da4b0405a8072b81caa066884b15d00077901eaf064ed69c1b81e2006d141cb50a1064a01cbd077a019f50ff130067c530729c19e712f0603f9064d0d4acecb873904185be01ce6621067a819ec5736f3473ecba309072ebb4ec1561069918a81baa078a419bc0634e5064001eab064dc1db75a3241a81a41cb9077901cbd1fd07d701dfc541f27077d8192400ca435041ee3066984a81d26701b55fc1cae072c81caa 0x41a7c7fc075a0aa10801b6c06e886e46065ac5074f82b81a36088061c019bb292e81cfa062bc062d075840360c881074a003b60d41077d41d61079b06d80368c881074e82a81d243fc00fda370569c2ac1ae300db3220406419225e44ba00fdb75045840066e41e244d7062841d3b069cdfcc1e660f70f27b5da8172e4b71341605e2061980623074edec86944e12bd6842941abd96db32a040481d37069bc1e62064981dab081cf51a9178066800078b419b4620064941daa074d81a6e0619d2997885dd1c41cf6064850d01b3e4ab00a241dfe44807ea81d35079801ce7069f40371cdc1073f81cf8073e81a6c7ec00ca876041a3d067d419e3066e47dc1d234419200eca8680419ad3ac4911019c032e54c106b7ac5a8ebfca8a040075941d393fe06d85fd40101ee0005077e08e00141da80060768c01819a83ba005075fc0101dfb00c9750040081ded43c003a42017b8196f0b50b4074901e2f0644a33d107aac1d2e460074c1fa81eb4181c7e067981b3606cb01ae0073d01d3a075c01e65065fc5073a81ce8066d03fb2a2011e7ecbfd3b04df21b2cca81001dee5ea0e406047f2cd07a9c1d2c071e803729cc106c9c1d6b065e81e3606ae4261442010af0ae073f81e2907ae12f16cc1aba078fc1d78079841eae95ca84a04abc1d274397e306cbd49c19744a8066ff29f4cac1) (cond (Nat.blt j 33) 0x42a5c0c1df507c801e4191b32f7c1bb306ec41f34068076072066f81a41b2978189376526196da72a040077cc1efe07507aa51b53981a1806b3c1de9865a32b0400ed0e91ef003a03b07c000e7226003a88f800e5721003a1fd406b5065a006b4065ac00e1066e806b26a9002ff276e9e81002f419bc002f1ee000bb061f800ba066f406ab22f01aa84b006a9ed7fa3b0400b106a8c00b2561002c48c400b00f701a8d5c006a206f8006a157501a801bf2019fd7f4067e5e80029c1d2d002a0bcc067b66d001a2da9621090400aa52b001a2b520001a2a667001a29063c400a64ef002811f400a40618000a37ab001a242ea002847a00068887dc006885e90007600dcba104007994cb8007998ae80073564001cca940078f4032a1c41001e3b76d001dfd00a7655040079b818a8001e3600fa835040078d19e80079d8021d8841001e3f4a00019ee062a8007a906e8007a9cffc0078d019eb063068065075b41e78075a41d331c1d312138195c42a80788c79d8a13c86fc19640758c3b29d2010679c79cf9a1b28ca810019e8066062075a81e75074b819f206a881822075b8ab83064cd89539c5c018fd4f50a9076061d81d6416f068f36dff4ec173d0019019e6632062b81d661c1d2e201dfc075900364c88100ed935052e41d66079c41d2a067b81fbb073e01aae00fd7350403b5cd41 (cond (Nat.blt j 34) 0x4032e9d81074f41cf337907cd95f418ea06eb400829c01031ec0030bb0030a00031b600267d001e28078901f81f2f0c2c81f6507d8c1dba06f802876072076a01da471b581e03b81e820626ba065bc1e41c55e819e9641930001e2307cb8207d901bbf07207ae41c41da3681dc3b42e8282a075e4d066d81d80078881f2d078981f01f42d81a50281981aea1c1dfc077d02bc1af40ad6990760ec142a81db8076e81f840617c0361ccc10630e80e70745818b4064b76dfe8ec1225002076d4326b0060620c1df00a9541c83a01d01df80ab582825077f81f29078881e1c065a41cc226a0b04019e3574064a93001c85061081def0a8501c439c1cc1df70aa541dfd07ca01e2107706e0e548192906789e0690e606e840077f01f271018428230b006cd01d44a08f0299a0d45ed1ef0638820704c1d7c06ef01bb823d268069949a41e70072067ac00a08990937c3949a81c499c19660ad571340077e81f25070c01d7e401bb606e266269002b41807077e41b31072077bc507e0c1f7806e06c07006d5419ac0aa0a90e3201b2d5c1881c7106a941e730eb07796a16ccac1066fd0063984ac18f71a31fd060bc1c26001ded077dc1b2f07c881dfb071067801808dd70640a10778c2869541bb706ecc98c8e01a60079ac19e606d06588990207cd9d9c423406b5e834f070b40241b2278e001deb 0x10020c1c3c00338868706e00228e880081cc008406e002501bbb0040d2516a800d42fd00307d8400d0073e40081d62002101c402420cd3c1c38070c81b6406c63506a841bc1ac1cee06237e00207fd8034b0a50ae067e42070d81bbc073f02dc28018ef0686ed37c06de8020c2829019f807a10184036e98c100ba76005ad1d379073a402061c28419f50750af0ab6e3))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2]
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
