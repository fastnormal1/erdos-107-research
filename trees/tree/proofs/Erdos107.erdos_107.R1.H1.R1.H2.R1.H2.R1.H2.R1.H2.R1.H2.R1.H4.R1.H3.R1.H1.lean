import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,true)],[(1691,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003ac03261c01003980372d981003900372d88101100fba640403c03ae990100d00dba600400e600fb9640400e400eb9640400e200db9640400e000db9620400be00db9600400bc12700ba9660406c0366180101900c98600405c2d802e6180101500a98600400c03add9010130b000b97600404402a5d801001cc0361d801001c40321d901001bc0321d881001b40321d801001ac02a1d881001a402a1d8010019c1e40261d901001941dc0261d881001c80372d4810039402ea5581001e002e59581001d802e59501001d002e59481002cc03e1d141002c403a1d141002bc0361d141002b40321d141002ac0321d0c1002a40321d0410029c02a1d1410029402a1d0c10028c02a1d04100600d76410400c900318008f001f0000003c10087644040079008764104007700875410400a000b654304007e00a654104007c009654104007a007654104000000bf040372cc8100000007c100987240401802e5898100400b962404000000cf0402e588810019c0210c8c101e008741504070021d04c101500c43150404c0290c54101100843150403c01d0c44100f00c4215040340210844100b007421504050014c8541012005321304040014c844100e34010c854100c2c010c84c100000023c100874050401401884101003005210204000000af0400001fc1000002f040000005f04000013c1 (cond (Nat.blt j 2) 0x43721da01007b43ae1da01007ac36e1da01007a43aa1da010079c36a1da010079432a1da010078c2ea1da01007847cc3e61da01006fc7c43661da01006f47bc3261da01006ec7b42e61da01006e47ac2a61da01007983f72d601007903b72d601008dc36ea560100780372d9601007a03ee59601007983ae596010079036e59601008b42ea596010069c6e4261d9601006f83ee58e01006f036e58e01008942ea58e01005fc6c4261d8e01008842ea54e01006b4261d4e01003dc2e994e01006c02e594e01004bc26194e01007dc2ea50e01003bc2e990e01006a02e590e01006983ee58a01006903ae58a010068836e58a01007ac2ea58a01005945dc261d8a01005c8372d4a01007942ea54a01005c4261d4a01002ec2e994a01005d02e594a01003cc26194a01006ec2ea4ca010059c261cca01002c42e98ca01005a82e58ca01003a42618ca01004b44fc261d8601006bc2ea54601004ec261d4601005803ae58201004f82e594201004d4261cc201004e82e58c201001f42e988201004d82e588201005ec2e484201005e426084201005dc25c84201005d42d884201005cc25884201005c42d484201005bc25484201005b419484201003e803f72d01003e003b72d01003d803b72c81003d00372e9810059c03eea5010059403aea5010058c036ea50100584036ea401004fc032ea501 0x4037ec95321904037ca95321904037ac853219040378a853219040376c753219040374a7532190403728753219040370168765321904036e36dfe4321904036c36bfd4321904036a369ed43219040368367fc43219040366365ec43219040364363dc43219040362361cb4321904036033ffa4321904033e33dea4321904033c33bda4321904033a339ca43219040338337a943219040336335f843219040334333e843219040332331d84321904033032fc84321904032e32da84321904032c32b32487432190400cac000cac400c4d80084dc03263252a3764321904006dcba84090400e8da984090402fffd432090402fded43209040065cba81090400be064cb98109040061cba41090402eef8741090402ece8741090402ead8741090402e8c8741090402e6a8741090402bffe431090402bdf8431090402750fedcb80402730fdcb680402710edcb680401be0fdba680401bc0edba680402750feb9680402730fdb9680402710edb968040085f0026e2640dcb9680402b70fba9680402b50eba9680402b30dba9680401b123c0dcb8680401b50feb7680401b32380dcb7680401e30ed97680401e10ec97680401bf0dc97680401bd0fb97680401bb0eb97680401b90db97680401b727f0ba97680401f90fe87680401f70fd87680401f50ed87680401f30fc87680401f10ec87680401ef)) (cond (Nat.blt j 4) 0x1012d772195241012cfaa195241012c76a195241012bf2a195241009b3b7260a41009a3fb660641009a3b7260641008a3b2a5c641007af2ea10641009907ab2e610641009932a6106410079b2e5d0641007fbaa5d0641007f36a5d0641007eb2a5d0641011b3fa1d0641011abb61d0641011a3f21d06410119bb21d064101193721d0641011886f32e1d064101183ea1d0641010fbaa1d0641010f36a1d0641010eb2a1d0641004eb6a590641004e32a590641004d3b2550641004cb6a55064100ed321d5064100ecaa1d50641010df2d950641005ef2ea0c641005eb2e5cc641006cb2a5cc641005fb2e1cc641005d32e54c641005eb2e14c641006aaa5d4c641007f31d94c641005af2ea08641006936a5c86410068b2a5c8641007d29d94864100fbfb710864100fb7b290864100faf6a50864100fa72a50864100f9fb610864100f9771d0864100f8c5caa5d0864100f84f9361d0864100efcf8b21d0864100ef4f82a1d0864100eecfa46f9d950864100f93fa0c864100f8bb20c864100f836a0c864100efbf5cc864100ef3b1cc864100eeb71cc864100ee3a9cc864100edb69cc864100ed329cc864100ec84daa5cc864100ec3a1cc864100ebb61cc864100eb321cc864100eaaa1cc864100ea3a98c864100e9b258c864100e92a58c864100e8b618c864100e806829d8c8641 (cond (Nat.blt j 5) 0x4ccbb2e6124100eb3f2a6124100eab72a6124100cb3b2e5d24100d93faa5d24100d8bf6a5d24100d83b6a5d24100cfbf2a5d24100cf3b2a5d24100ceb72a5d241016b3fb61d241016abfb21d241016a3f721d2410169bb721d24101693faa1d2410168bb6a1d24101683f2a1d241015fbb2a1d241015f372a1d241015e8baf2ea1d241009e7fb699241009dfb7299241009dbb6a59241013d7b7219241013cfb6a19241009b7fb695241009affb295241009a7f72952410099fb72952410099bb725524100993b6e552410098bfaa5524100983b6a55241008fbf2a55241008f3b2a55241008eb72a55241012ebfb615241012e3fb215241012dbf7215241012d3b7215241012cbf6a15241012c3b6a15241012bbb2a15241012b09ef2ea15241012a8bd09eb2e615241012abfb1d5241012a3b71d52410129bb69d524101293b29d52410128b729d524101283b65d5241011fbb25d5241011f09ab2e5d5241011e8a8b6a5d5241011e0a832a5d5241011dbfa1d5241011d3b61d5241011cbf21d5241011c3b21d5241011bb721d5241011b098b2e1d5241011abea1d5241011a3aa1d52410119b6a1d5241011932a1d5241013a7b71952410139fb6d9524101397b69952410138fb29952410138772995241012ffb2595241012f76a595241012ef2a595241012e7b6195241012dfb2195241 0x1b93c81b0406fc6fb432c81b040463ba8c41b0404bc462b98c41b040460b97c41b040478a97c41b0406ea874c41b04043ab93c41b0406e3842c41b0406ecb32c41b0406ea832c41b0406e8732c41b0406e6532c41b040468974a81b0403bc964a81b0403b8954a81b0406e1654a81b040460973a81b0406ba732a81b0406b8532a81b0406b66b5432a81b0406ac874a71b0406aa874a41b040434973a41b0406ae832a41b0406ac732a41b0406aa532a41b0406ab654981b0406a6632981b0406a4532981b0406a26a1432981b0406a0532971b04062e539871a04062c629871a04062a529871a040628678329871a040167629851a040674329751a040672329841a040670329741a04066e732841b04066c532841b04066a46a632751b040460653741b04043e652741b040664464632741b040662532741b04047a627531a04063e532631b040634874c10b040639432c10b040637432a80b0403ba971a80b04062c874a10b040631432a10b040628742810b04062d432810b04042c632740b040422652710b040428632710b040460627530a0403fc657320a0403fa657410a04043a627410a0403f6657310a040436627310a0405f83f2657210a0403bafedc98904037afeda979040378edca97904033becba8490403b0fed98490403b0edc98490403b0feb98490403aeedb98490403ac))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x55f2e5f212c1016d2a5f212c1014a2a5b212c10148d5d6e97212c1014895d2e57212c101482a57212c101e895f2dd7212c101e825d7212c1001825b65c84b0400608e997212c1001821965c84b0407ffb65c74b0407fda65c74b0407fb965c74b0407f965ca94a04056ab7ca84a0407ea87ca84a0404ea96ca84a0404e695ca84a0407ef65ca84a0407ec7ed65ba94a0407eb65ba84a04076256a975a84b0407e7965a84b0407e55ba765a84b0407e3965a74b0405a2b98d43b040560a97d43b0404afb5d743a0404ad65d743a040520b97ca3b0404feb95ca3b040536a97c83b0404f9ba8c43b0405724f8b98c43b0404f5ba7c43b0404f4b97c43b04052ca97c43b0404f8b87c43b0404edba5c43b0404ecb95c43b0404f2b85c43b040576765c43b0404e6b9c873a0404e4b9ca53a0404e2b9c853a0404e0b9ca43a0404beb9c843a040467b6c743a040465b5c743a04046395c743a04046165b743a0404ee975a43b040560765a43b0404ea97a853a0404e897a843a04043796a743a04043595a743a04043365a743a0406ec659873a04042f659743a0404fc4a2b98c42b0404a0b97c42b04052c765c42b0406e2539872a0404f2c98da1b040428964da1b0404f0476b98ca1b040474b94ca1b040720874ca1b040420964ca1b040724723432ca1b04046bba8c81b04046ab94c81b040468 (cond (Nat.blt j 8) 0x1a87fc4b040064e321fe92c101bf263fb528100193f65fed4a0406f898fec4a040064ed97fb128100193965fdc4a0406f8b98ed4b040064ab21fb52c1018a2e57b52c10018aac75ed4b040064bed97b52c101bab663b12c1001920d87ec4b040063fb21fb12c1017faa5bb12c1017eb657b12c1017e3257b12c1017dae57b12c10018f4d87ea4b040063cb21fa92c10018f0a87ea4b0405f0c96ea4b0405ecc95ea4b040668cb7e84b040674a97e84b0400639aa1fa12c10179b25ba12c10178b257a12c101ab2e63712c1019aaa5f712c10018bcc87dc4b040062eaa1f712c1016eaa5b712c1016dae57712c1016d2a57712c1001836975dc4b040062eed97712c10018b9a65dc4b040062de597712c1019dae63692c10018a8c87da4b0400629aa1f692c1001828c75da4b0400609a5d7692c10018abb65da4b040062a6597692c1018a2a5f612c1015ef29b612c1015eb25b612c1015e2a5b612c1015d2a57612c101fdb1d7612c100187ba65d84b040061e6597612c1018e2e635d2c100187565dca4a040061cd976e928100187165dc84a04056495da84a040061b5976a1281018b16cae63292c1016c2e5f292c100183ca87ca4b04053a5acb95ca4b0407bc5b6b75ca4b0407ba875ca4b040060fed97292c100183d965ca4b040060ee197292c100183962e765ca4b04057dba8c84b040 0x1009752004183a0065326069b21d68106393a1d486410128c1820061888cd23803721141298d8c3c18e101eb1ff8186076700edc95043fb65a010fdc968045e08b9ba18c8c2cbd818bd062ccf29ece5b61ca8196d875a0403f72101dc8721907b7210641064d83f71da014fa752841b065b1d4a81013cd8a659710ac1062cdafa59710ec1152194a56bc182496c875a04ef91c8a2c8bafdc8a04c7ba3883c186834b013b9ae83f72a601383f72a20173400edc8506ebfb62810fdc85805ed16dd4c6a1f10ec17fb06184ed8194c8201098532804c9d04281a85c43b07b71042410ba85280614b106c10018ab73b7bf53801ec3727fa2c101eb3b67f22c101eabb67ea2c101eabb27ea2c101eaae7fb628101ea2e7fb228101e9ae7f7228101e92e7faa28101e8ae7f6a28101dfb727b22c101dfb6e7b22c101dfb6a7b22c101de3727aa2c101de36e7aa2c101dd9bf32e7aa2c101dd2e7b7228101dcae7b6a28101db367b2a28101dbae7b2a28101db2e772a28101cab2a7b1ec101bbb2e7a1ec101c9b6a7a1ec101c932a7a1ec10018fcedf876a040063eb73a1da810018f8dbe876a040063db2fa1da810018f4c9e876a040063caa761da810018f0a9c876a040063baa321da8101ae2e72a168101b8adf2a168101ad2e729d68101acae721d68100193ed87fe4b040064f321ff52c100193a)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x769fa12c195a843a05e8405a4061d419eb4d00760618c3f721a010f10a85ff27b062b018300fb779009863205cb16c81ac3f690e015f92f1965a43b0403b691410b3edca749041edd914fbb729064100dca45061b29d681064f003710cc186ca53a04ffdd4a906c109753280418e6875c43b04052b4f70ab066d82815e430a60750625ad0e7062f0036a1cc15ec2e0060f42a1a015cc1826529066d01f95dc2a53d4026194017bc0fec968041d803b725c15fa5f64b20ea3fe064957c018ab066d43f6a1a010fda768053d3b6a0864100da971055e0938db6c875a065aa1d6810b652080402d94901062bd1064854c12f03dbb6a50641629741a0418b3529410a05e840069881925006532406596a0ac1659842a04cdca67f1ed013981829652981b0418b05ad0fda6280450097522069b1d4a81062a53524edca8490442a70190660e8eda8419043f6a5a012a401fa9dfc60fdca5804d2c1a8c102913b12e019770f4061061f41863060ed4e836d7813e0e3d03e000ca95104cac18a2061a92453063d94012d89981941855799a818018c18f500182206091dec03b729410660730feda880418304c03b661410c037261415c18547e67fa745f407e17a7060b4183700fcb91043f729e0100ca971043f729a014e04ac065ad552e28f5b44ecedc974907727a1ec1edc972904ec43f254a012fc 0x597fa73c0a8965a42b048067913bc2b019a0065ca5b294e813d2a02b031d4ca01631625062b84b05b41a6267d00186a064401aa106088f0801c30fb65380419ff16e6e86624ec064c4006bec1aa00a05bd2f11c284298029d04c14a2065ad3a2db294e8163f0fb6328045a819fb017e41a7c07c5a51340b76c19ba2edb6ca85a06db29d6817ededca409041e81fe14e902c1065921d690ec163809753080458d88c18a00019b506198923a5347be0f71220018e6554b568c183b063a01a34062e80329d8010b6703ec02a610c133b33900a9813051a17c81935063ec3faa5a0100ca960051d11d83c56b8032e54412454b90640cd659843a05e7e600bdedb2a56817e806400325d4e01b6c753a042f402d8c90107f065f407e7679edc741904325d0e013b737f2f50ba0b63208042d94ca017fb325410a0407e156f062d01966064c018f40638818bc4f377d12b12d53f1018a624742b0ca743804eb8eab72ba1ec12819387634a72dfdcd3806a4ea872190528ed721ca81065d40063b9ddc18bc569062b81f7b72a0241edca819050bd08c97b165a843a065aa10e810fea65804192f73a47eb5ca63a05d06a02c10b5320804c9904281001a24dcae84b0458197290e810fdc6580401819fa0638018ae062a1da54f43dc3ec2e54ca010fda958054a54fd4b4ddc59419ec061c02eda06d) (cond (Nat.blt j 12) 0x1873a40b054841861421b65c43b059660ca81c97e43b044d14a5cc28100187c7040096533042c0d849bcb0618c183b1a9c95e43b044a00062fc4f4196006bf03e81879060dd906ba01a20067a8197a065d83c078d0e5d95ca73a0403b21141060fd09c3fb1da011c79003aa1d412ab7eb0619419ec95ca43a07aa1cc641a87e43b0772bf92c15a1062cc0062d835f2107a83fb6d601001b3872e176064ac05a1535579068a81a2800b5324048b5dc73a05ef419e2109ffb21cc641c87e43b050579062ac0064965721ca81321ca906c1140dc7fe4b0771fa92c10608ffa90424129390b0018a71290800b600fdca40403b7284174d7fc2c920183e12206b064941aad066bc193b0b51aa95c843a057c56f4597723a92c1069ee5721ce8106c9403fa91411637be5227fa067df71f90ec195c732a0405e7104e81a95c43f72560100ca95205fccdd4dfc1fc1aa44ad0ac0a70af060bc04d7d06b16d84063ec3e01f92b0298182e061064dc0325940107f0a8066b87953f5bb400649515f056c5e2061e8196706594c063e418f50f607b07c00fea8504184dec1892841976064f01912f52e44d0196a5f12529d2ed5065801c01b17d41c819e8dcea96a06506a02c1629841a043f718a01fe84109058b250681dc9e84b0400690c9532805e00193c064f865e55b706aa16a42a05fc4a8bee5b29d681 0x13e6a87521905cdc02a1d541066c58e5d4a8126f261062a5b941c42cadb214e8113313100edc1b720f492ca41a0402a104c15bb0e2068801aa6731b6dc92a049a03fb6da01001b6d16d326062f1ab019756f816e07c0ef062b16d81cc79c1aabec9521904025d4981069fc29465b6067ee1d6906c172b008752705c898a5d4681263066901a7e0656b9b6c852a04016d13c0f02a9068c85b006e26a06740f73b842e432062e1fe83b45981d06a059438039c18a4066ae5b2a16810be06a896b614a906c1169068f41a2f0bf0ed5661fb16a0ec6f05ea065b41a7122c96c852a0721790ec10018bd062e4fbcc8c5b40064917e19b81f8187c341b3d066944a3b72a0e41dcafe8b054d04605a82a03be596a0ec106ca84c81a04d772be12c1062c80066b0192f062ec1b380668048d4c43a818771c18b306cb84b0bec9ac032e90c112c65ba43a0437194a01066c49b03fb2d601b5ca43a041a41a6f17457c353f86ac3c800669818b50e30e8066d83fc1a2e57d4fd76d0f126b1aa300072063e01b35062c85d819795ce345068b4800e843204187100fe845041807c092e896ca43a04187f0019ab060f15e1dd88987f07fea74190727a9da810019aec96e43b06a5b90ec10dc96580488373faa681629003fb256014770ba00a8735057a8da89e17903fb2da010ac1254c186b064b037254a01)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x5cb9ae8bcbb2a50641ca9e84b041aad064f1c0f5065f2a7210e81329410a041ab50019b60ff066944882881a7407c1ed6d7381a2606ef818a53066e10609cdfcdd44fd8a58ac192f0bd23a2771b66a506bf83063fc2c03bc9fc19e80be97ca43a0585daa83649e0006095afc1bbc0ec06ad09dfaa104241541aa70bba95e43b042d402b62b20b80678c2e50118994e5d0a81ec974190406711f317706bd90a45ba54a906c11b800581ddc18f1064a4ac45d42cd09c006995dd8ab019bd280325d5410c0068941a6766c1f617c07747a47c163068f56e88b41af11830698c5ac025d4c817652281c05fc1c5c04a01be10ae36ccb5e84b054add0681069dc006880192f13e5777e70b97438045a8ad888c2a837254e011235b50019a1067f419244f413a00cb953057d498468048468c29c1a74529841a054a5d06810fc6732610b97328040067e01b320fec868046c819c1a390e46e0065a98f9b903c019ad0660dc96380437258a017f436672e200372a1411e516b0666a117b1325a90c1a322e7c9e875a045ddee97b00067c84bdccc58c31a717675a843a04b880731573062e42e5d4e012a607a12013b13713d06acc3c43bc0335063ac19616bb06691c9dfb5e0bb067890ec1b7c402a0f9c5c836e54e010fb9538041bf53c02e5490106aa480c1a295e4062c9f8327a9d68126506b001bf2 (cond (Nat.blt j 15) 0x106dec1b290c68aa5710ec117007a6a5401b2e00197a162233070ac006aa8197900ec985044009532404006a9c1a2f07a0650b0134066756065d88bc2001a68100372a50100ca97304a001a3d241c419d51c1ab506ac44b4ce81b7d3f636c73c066b81bf5069f656a1ce8122d0dca768041930ba8fe4b06569cca81065c329f90ec1016888b725fa92c1065f4000eca9104506da8306ab95fd5f52a47066a419731e0531060ed965cca8166a00d94ecc1869065c59cea5b10ec106c8c0095ec2841aaa0619cd8c0060fb25fb12c16fb66d065b4806bd299710ec1001a720652104419e906ad89071fc7068b01e41c54e5d4a81064d18c15f81c801d484c10dca95804182aec8721904193b0feca68049e8006094662776306ab0006b9c3edd885001a6a067848246edd543e529c4b83d94ca01370065883594ca0143523506ce0ac41aae0736eb00dca96041a21b6dc95a041942ac7fc8e4e3018c8ac32fd6bb2ae07006bbb2a1042412b00019ec069901bc032615c10fec858041ac3f6e5601068853d8a12906ba4ab03067bcfdbfecaa05b9c07e600a9655043fb2a60167b2904241001a35edba84905fdc19e8275220001a3d0fd065a05e94d018d4a5cc681ec84109049c0a881a2506afc3fc0066f469d2ac88c1b2627f069f01a7e00ecba504b89f90372a1a016ed068b9a852bc372a5a01 0x43a5681f00eca85056fc1bc1841aa706adbfec8a04006c98df41b3a00eca950490ab36d06abcbe438b6bfb228106a8c90078c56fa06eac006bf81aa67ef06ae01d803b2e44146843c060e803b25d41067d41c01b62061fc4ac4b01b02002074a01beb2e8001afe060a41b3a7f106cf8e00ca98505fd14c028c2b41aa72f10ba069f0b3632b22a1365b9da85a0403f6a141101ae5b9dc85a041a45a2e761d68106798fb807a506532dfdc840904c8019e432e753840b071d790ec12e5629530a041bae006cdba81b796ec06cc4183a06af5fc8ca29b214e816e1001b3306cd419ee182ec2c55a0032a10411b011ba41b2e96a753a041836060881ab906b00dca84041c3e061f407f806cbd5a15901b31067a837290e013323312a127096a532a05699689200edb92041a6939e8ddec38ddfc0372a1813bc0dca858042c4187328036ea101dbfca8a076ffaa281edba7490421b812d066c42946a4cac1b680329ff92c1066bc1844c02e9cca010dc852804c9c4b0284006ab436e14a0157312a06d881fcc940534070ac1fd996a752a069d710ec100db6e772968176eca5e43b07b294864106ab419a40fba528053001ab106bdd09819bc3f0066a89065c86995b85a42c89f819a206e87723f92c10f7069f81b2c0db952807b21d4e410cd941f01c89d1d9c006ab508819b83ec06698577e0699c4)) (cond (Nat.blt j 17) 0x13640b8327001baf063c81cb722306eb44239143841a8c996a08add881bf3373070dc3062a83c4032a59c106ef01e162b73af40006bb403b7290106ea88d803fb71410bd0663225a422773e36f070cc1bef568587c971311271803fb6c01dbfec9a041c7506ed41b210db653804187f5f540025d4c01068817f029cea02c44f04a0484c90ea889c1be7001ba2062f437298a0106e8d6e01ba506b801aba3f4063c018687f6eca8419041cb096a853a041b353210bb72e12206298dd818722ac1a006ca41c4292db7296810ab753841b041c23068a98a94c6810a5001aae22812a0b168bd95e14f031fb5c2b17b81bb306d84ca84805883e3b1d486417b906ae4cc8406c905ec7f9eac1bbe1603a11200018640098532057cc49ceec30f80a906cfadb6a56810f417806ad8ee003c1bcfa41ab5401b240780649c006ae41b7910506ac81b71060a030fec758047b01ca0062eceaca16906dc91c419f9068a4c1c19250f406c88d38f9c1ab3001ab706dbc18262ee06dd55d94d15c01b7700ecb950403fb2d0106ab803b1d1410689403b2904134e98590506db420ef20f881aae241afd064807728001b2e060e4a48de8900feca40418bc10dcc3faa1a0106c89c94192100187606be4506aa8ef84061f83ac1b21377bafec8a040060d0b90e801b3d066f8cc41bf506dad4a8dbcdb979040f3 (cond (Nat.blt j 18) 0x4025d0c010709c1ac706ffc1fcfe07ebe1d48641d875219041bfb06ed41bb106e8c1978fed8419058d55f419418df752a81b04369d4e010018e606eec1aa606ff41b2e06cc81aa47b437c3f7076c82d94c2010eb65380402d94d010edc9680419720739490096530041fddb41a75539842a04bcc1af6065a1b814ca042c106d98c8040eda9580419f8065d94e5082811a77bd01629597da84a0419fd2ca01ea01da6065a81a76069e01a7a06fc41beb54f2cbec506f9d8a8dc7fb69d241066865b69d6813fe0ed963804006eadd818e610a8138ba0193d6b5067dcf0ed953807fb684241537420a055da10a842c1001a7006f9d4c9d02c1532710b04bc41db4008710105cd41ae3001ab006bb81ae606dcfb6be1ec1feda80904369d0e012fa001b7d73218aec19f0feda819041b6e001a6606ef50a0197233d06ecc3b6a5a01064f4197ba9d875a0419e806b898e5d0a812e62e40018be065901bb57700018a106ee003b72801135063e01be706900feda004da018b306ed04916d56bc1bb8063ec1ce022c06b9c9843fb69a010a13b933c328070fc306ebc1f01b3d1c18ba1e106fb41a60688f6a771d681001b2f061f04841bb15ac07f33a070f48c48a01a6606ecc4c418f406f8c18b00feca7804dc41bb4063dc1cbc2280e106fa00261488133e176ec85219055371a6dc85a069b725681 0x1071a81a3337621707c073e81ce41b1d3686c10be3418760b952080654aa06c10e8070d41a364b420a3e0061ead721ce8106bcc0079b81bb473c3710770e1004310304029d054106ed81c6372a7283bc0620b631080654ea06c10e2070bc1a304ae0ed96580430b5963da1b05da01ce33b900029c40c106188186c96da43a041ce0001b6600dc745043b710e0100c743204006206e981c63144001ba92e072106ca6dfb7128101cc41e277a7067ac2d4dc81c2206cf41dbc01e070fdcb81ba2063a81d7300da760041ca01a000edca6041cfd06eb8182006088fc002d948813f000532020549d042810edb528041ced280371d1c106bfdad58a60c6812c03b5d9012033ad3683d7e56bc1bf865da83a04799045348006cc41b29060c57d7b6be12c1eda81090597690e817a6001cf006e841b736a36a15e70ed6528042d4c42013604bb06dbc1d7e01bf05bc1ced06df81b70ed7f84b0403b5d14106c83fb5042413a133c00dc41307fb6a12415eb5a100ca413041be9feda409061ce906c127f527310a060c6902c1001b65062dc3694ca010aa00dca5304183500dca93041b66006532204cec1c7662d5ed33200dc74304037290c1feda41904dfcc8003729cc100eda7505cfed741905b8db854a9d068153a741a041c38b6ca52a058a54c681072a0006bc81b3606ab801d4c841070901a6b))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41d211360a50a6075cc1dbd06ba99981bb83f106fa16d9cca102c106dfc2d4025cc80172ca95d43b041d2e629731a041d23a93d41b05cc6102c1529310a0400e50cf06fe81bfe079f81a7408fd1ea01841a6a12e01afd19d70e80e9071a8006fe01ca9078841d390748c1cb5072c50a4187a06b914c81e7c069c83b69da01069ed5b41c7a0edca98041a3c1108018ba06206cc01b280719d5aad729ce810e50f0ca7d84b05df000909cfe43b81d28567069ecff81be9001ba8062b01e2363c0718c3b7fb604241779a74d81b040070b01ea90ba00edc72041941b7272800ecb710403b7208106fb01c7d132064f82a82a01a1200ca950041cf0529831a04b073d41ca7372061b03b7196010698c3d97141ba306dec1e22074071a02ac3edfedfbcbc31b690e813f20c6310804fca58ea06c1073ec0079a41d2606f941c7610fbc18a9b5c843a05006bf8037210c1070d02cc006f883bc1e66071fc2071941c61068a03d0fa1fa01cf73ed001e7b06f843b8f06f941a617f57f74bf0a44d50e777b28fb1cdc1cf6454001841d3d06fb81be076c781860061881ce943006206306406506e077fc23af3e56605f607622e078070fc1e4bdc1e81ec006dc41a7b5be12c106d001b6b06d958f7b5be92c13ab06b066001de20a6077583060f41ce60803f36be06da01b7463a3a9006e1d841bb9 (cond (Nat.blt j 21) 0x1073c90d10e0db214e906c1367063e81de3001cae075c86075f01d780a40e806fd42941c71071d41df0681aa10b877507c46b5636fd5c507bb818c8d01a2b62bc7eda5a0729750ec11ec138071e694b506c15a8122069b01cf17a606ad0b340068941d6e06fec01d94841075dc2cd4f81a7a0eda92805dbc1d7253e00875370401d4c80107b881dba076d094ab063c41a3100eb97404bf56881a66073ade801aae070b01eec531840b042076c0192f064cc5061fc0962a41b065aa0ca81dca410904ca104281001d68426078f01ce406b06a9c1c25a75d43b046c4329d4a0106531080729f50ec106292a731a040070fdc9c1dba070941c235f55f7ec7fd4b04c0feb628046d80074fc1ac1c3c0788c1d37071b45b03b6a1a01068841a354b30975208051e01cb9074ec2e5a881bec141c2000ed845057beea3b52c1072946468d875319041da40fd0019fc4ae074dd9f81d39070c81c36875d43b071d750ec1481ca1b6c752a043fc1da01a00f9001c6b0679818418818c1c2e070c81dad2680f95210605d5062c0c4285202c19640688979003721c411aa06eac1961070df21f50ec1566074f6a1750ec14ff3ec0bfc87d41b043c85d43b043001a384774c196c001875074b01d2613b061cc9075e10e0bf2e7b61681852d41b040311c93a000708c8881fdec5ebc1a91cd1d03ad94a01 0x106ac4df81b695b54b21c42419294647376ed07516f3a9851a40b042dd44201001a266f696da53a045d818f1010fce99cc8e901c00076c81cb1167074c01cab076e01aab5af073c01981dbc37d324eda410905de9bc9bb869c3b658a011148b25f692c1001dae074e81881db61f306adc1db8072b41ee64777af7b1074b0325d4a01528076ad1e561be076c50e468c5f018b4c97d84b052993f86e00076ac1d37070886805fc1e652528c1dbf7d3ec1dfb078fc1eb1076d41db15e406aa01d2d0d1d1eb1eb94982e5d4a01076a06f41dae4366f506cdc5e52901cfa2fc071fdcfd3f0007ba41a3e06bb81c6c07500854130419234a20098530047d44e81d6f076946eaa57506c1069bc2e544201378751840b040076a41926064801f260c1ae8101d255bcda87519040076855076ade89e90da01d65001da00648c1f23501daa076984d4dac1cfe162069e5b855f41cbe1a16bd367001cbb075fd30b2095c04843e93b80075f81d3c073a0d481da6076a01da4071f41dfa1802dd944107a8d1d83f82dd4ca014ac0f90609418fb12017b1290da7528041eb900a9757042f42ed2b50f84bc1cf8001d79068c01c782019ea1351be136065a84dd5acd0768c1d7f071f1c91cf91a5e13a070c02d81c04ec500eda85044b459dded2ad4ea1068152a841a041d7413e13f077980720070880372a0c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x49e81d2763706bec1da006acc206d8c7b418a1075b83070dc0065e01976061f825cc8201001ef9073e83b44bc1f41cfe12d171071f8183406406eb9f81e980372904171a009862205f91fd81dff06bb01e75074981e774f3ec7410904da81973141d7a0ba8538041af206bd003b2a1810bf62f363862a41b041cfe3ed079949c4fa41a7e00196f078a01dfa06aa49881d2822706af4025d490106a07984507dac1e6347f2402a610410feb92807faea12410138edb21ca810bf3b66a700dc853046801a74872d41b041d3c001966065076cc1aa02391fe201e3106ad01cff07df8193c53d4773be62a841a048072bc19c1885f4014c40c1b95d41b07217506c1329510a041835077d02e4c42010e8001aad07e914d91c0edee5fb52c1072a01805d98a5442817400779c1e29076fc1dbb7d7e81df50063202041abd4ba07588cc81a75064ec8b80076fc1cc1de9077941cbe073888901a301761a117c063f11f04077cd2dd2ccb078bc24901745bc074f41ab8001ce1223072f41a2f17b063ed1ec34b64b83304b2078b8497da53a041cfb469066d0071d001cbe220072e81a2c178063e11e01de14b34af4b5078accb4192c0bd3819361700da8538041d3810eac5c8c9d44281077a40076e01d76070bc1b01de2076f81e34073941cb7706b06b54a01e72078a16077b12c0e1fd2c5b41d36 0x40062645dc1d62075984fcf001da8077e81efc53b160063bc19e306eb4058181707cdd81b707390187a175075801d6430de84f54e82241ba8068f01fe4075ec19e2079ad6c469c4f81eb1078fc68479c0073ec1ebc0758c1d3f1747d613c0edb65805407cd5600edc76043b5d0e0107dec3b1d0e01073d41cf1073b71f6a128107dac1dab106f54cd6a819bc1611e526cb6da43a04196b00e60f07cbd016d5270798c5845d019ba014c4dc41d37067c459f1d3606c1066e01e6113517813407c8c0078d81df42d5301f2c343a8e07981e8c1ceb082e94bd6942ed4906e0499ba41cff001aec50d078eca6272c1f2b47906af8c074e1f81febb23f52c1072bc4915d429d4ca0106bf8183413d06bd0500ca8530449c03b2a1010bdfeca41904000a8757053b81f28303b29da0100b00ec875041f210edc768046801cad0618d1b81ab3074a41d2d1f40730ec752804182606ef1ed1fb9d93fb21064106a07eac19a3068066ac288fc01e3a077c14803ad8ca014fb2e252107b85b881e770edca68046e58fc19774b20e306aaea17506c1503803b2a5a014e4feca849040136074841d2507a804d05e01ca5060ec3d02901adfb4306694283fb1d0641074a89f400f21340a20748c4c85d81ca3060e41a41bb37e57ab1c1884f41cb70075325041e2506bc81cfe079f454f74f2b6c873a041ab7) (cond (Nat.blt j 25) 0x5e00edc87041c247220feda98041e6807bb9c8c28310a0f7b72086414f900a97430419afeda741904736a36f3b33e500ca843048d7b29d06415bc0698b6fb2a6815b1069ad3ced769ce81a73c82b040066a1e287ac1e3f4f10a09803b728c14a05a73c03fb21410788c1bf607eed1a01c2206afb73a1d681074eda85ad41de20ec9658053b1696c843a040372d401fec8109041eb21ba0087103056981a3c001fff06f8c1e38064a55a81bed065fc1d353f257f07ed01dfc015d01fa15ab24ed14067f01ea55ea5eb0db6528041927064947807f07f41eea07cd81e78101c63060c52f58c98efb7210241073e99b819f2062e0dd85e45ec1e7d07a9c5f45faa4f106c1001ea11bd079d41922064901e7f3ed07447300feca5041a7d52047a0c1df6061c5972a0e81074b958dfd1bf94dd6c01cf222d061f88b87ec8bc05f15765780688c1d275a15a0001dfb30ae41a6206aa01db5077a7fb72124100c9843043067c81e7b063f86dd4fc1828074a8f9e5f2a128118007797fb720641edcfa8b041a3c076be5d3206c106fac18f9077b81dec078a01931fedca8905b808ec3729d6013a4a74c81b0418f0001d23077e01d670672cd781f3e7c6f9d1958474c8067ac1feb16e00c7413046bc1bae1e722b1ac1e4c4da71a049ace6a74eb078886e81cfb0edc958041ca806891eb15bad7258e81 0x6db72168106c8d8ddab4ce92b6d752a04ac81f39001faa341ff20a168f981975065cc8b81fb22c1d8443e43d061fc1d7f00ec843054a97ac03b611c10759c1d636b6110d12cc007e9c1eab3e307e201cc1fef22b06a069981970065c89281893841afa070078ec1aec56f4e9101d7c528dc8ed4b04b5b25e8075941d617630618d986d9750ec15fe0798d2c09ec1ae0078acef41920434001fec065bc18bf075c596e50e8106298187665c843a041f70078a01d734addb9e84b04007e801ea4079981fe8224065acef001d94c4100ba652041ee2101baf432078c8306c061c56a84cc1d75062f40079e41ebb0798c1d04fc1fe15b41605eb105bc1ee107b941ee306eb81968221078c43431081ac18705a9132075d018bc001d715385be0758d8dd5f81e3a001ba4061c18d13f01ebd074e8ed8007ef97a16c4198207d901aed070c5de52d01a39074e41ee267f065947f97fd0b8fb00075c96c01fbd5e7065070241e2d7548c1c2c707f5cb1ca81ef7079c4a211956b854b3541c2adb9e87b056cd9994856c93a01fb80c1e36062b41daf075bd71f207ba96fc1a715e0069a41977edca1090405705ef5b65b75bc0679419b94ba4bf5bd07ba16f800a0d828621cdcae7729e813ec257941939201a8aedc810904a069a93f16e81a742cc001dfa5a9069078996547d81eba071ec1fb65e0))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x41db1076fce066d4a0c1b3506ecddafb6e5d2414e966706dc86b81f3b4a566a001ea007ab1bb83bc2ad9c01fb6579076dd6881ded079f81e61062dc19735f86710c1b7107ae3f6ea12414a54f142f7b2001e7c0ed00eca81041eaf7ac42d06a812921c6902c12ea07d88197d7250db932805c98ca5c428106884006f9802a6140100ba85306a1790ec107ab9cfd7c01e747ab062b509999d2c0006f89bf59b06c01bf2064b01e736a873e7a6fea853904006f801e7307e077803881bc189d070a9bed3d9e062d026af6636644a45ea06ec81b3e6761b506ee83ec192a4e566a001bbf079c81ff006e4f50619c18370e1061701c29741e3507a00b8652041c3807fe43fb5da0107b5690769d5c9bdc1c390a0c1be1d94dd4032a18c16f90a086db6a168142c541ea6064ed406ce7b23f92c10fcfec8409059bc1d7b6e5d85e43b050feca749046d86dddd6a5b616c10eca928041c4963f0ec06f941bbb4b2668146dc307d981ae506ba7f6904241068d001b83be1baa53c41b05bc000a2cc6f01aa126707db01f6a6ef3bca52c41b0769790ec1b6da52a0403e836632db69d6811b7b9d752a0769f90ec11f707cf46dc0079f81ef0078911a01bbd633156ed5f8807d88a00cccca0006cb4032a1cc132606c90006e941bb962f0a75070c65328041bee00dcb6005af81c313f50759539b5d790ec1 (cond (Nat.blt j 28) 0x45063ca87319041f2176d17b61cc64156b1400a4d81efb07bf41eff2ea23f676065e9db81f6b0a4801cf6073d01a7207389088197e066805e9af81eb307abc1ceec875319076ebb22c10dda55a01cf0b6d875a040edafc8b07fb7106413aa062881fb1009531104407e92a7710e81a93dc1b041b211004ed32a53706c106bf7fb704241001efc078ac196d077fc28f300edc8305cc11064d03b41fff073894f3b6ea0641638069c53f02e4609e067841a3706c9c2f80329810a053982f01a33001ef30fb07891ba019be5e807bac1ba677c07ab568e5f210e814fc4bb103f94dddf41eb20db9438059063f81ae0329740a041e6106bed3882d01a2503ea1cc64107397ea10424107dd5ce000a2983f42a81f529060e10ef009754505a901b7807ae438403fb7041077e56bb723e92c14f4077a01f6509af81ee106df1895ab9f801ff143b52e774013f19cd9c1ef5efd8f41c2d01fb8e941de006f6e54ba002901dd1fc18b30a1a03dc25a10c1dbf3a43a03750018f43fa4b306580007a9828240a2581c6f06dc41eb23fb60283846406e07af82c41d5cb428660f5077cd5fc4d43ac1dbd510b8307ce10b01e724254ab0ba7528052adbf90d5ee8007f801b3706ed52a53b19a99b41f3e001bf007f441c3c07fbcdcdcad5f01dba066801df007272a0a18c3c82d92d01b6e0e45c4cbb23e92c1 0x59d828f6db5e84b05b9036d4ca016e253b941a05bb449de07cb4197a0028f607ce0297b0fd07ce80254c4c107b881d1c7b6065e15dc00c1fb02019e500ca8450400a5dd2f8c981da306cfc28ea07de8296307594499fb41f6207cd18ac1d250a3d028f2074dc1eb71e0079dc03f2a141d9ec76a05b8dbc43f2a560107fc6d7658e8107595b95b9800a3f4297207ae81fa9066f81cea1321b9081b41bf477c0ed72942b6fc079072882cc1f23134001c7107ea01ce712d07ae419bd7374fa7ab6b37acca85319040214c4c107cb841569418e74270ef0b500edc4304606fd3b6a0c64173511a0bb06df41ffe001dc1bea001c6b07e893fc1ce3066dde95e990e5f854801efc071edbd5565c881d39581fe47a74f817fb104241853c41b04da367b21681343001875061b43654ca01539841a040075b11c9fa08ec03b2914117d078b41b908c04eb060d81e2836a07efea5b50ec10fd07de13d41a2f00a9635041ea807bfdbf8282177a1265626e352407ca41bbe1347b607f07bc41d6a10192e064a9ae54e5d06810699c3d01b3d932a10b0419f8077001e336e1953a41b055e80070ed39418fd07be82e01ca56f907ff19f5dd844fa1a172a53d00dca87041ad3f81f2312e095c1ec01e41eeb10192433b6be002dc1fc192d2306bd001f2d07acc1eb76f607fe59e90c41c6c06ec9b8801d4c4c1)) (cond (Nat.blt j 30) 0x177f0621751c185ef4193596da85a065b729681070f41afb6a1024177e12407e85db65aa1ce812b70a684286600ba845051b4bf01be406fa01eec73e06cd01ce45b10018ab0be568473079f4007be8253c0c197049e855d8017f06de4007cac1f2f07be1bc9fa8907db4547e56f07391ce81e81f84076d828fd3027e747c07f5e6064a11a028018c3fc1d6e07c0670a0a5fb0006d841f2e07ed01ef707de819f7075f41eaa1f106c10a09dfa94edfb01a8192a063d9ec81f22068560065001cad07df81f6a07bd772bb22c156b07381cd81e81d93d54d5f981fe107ec41ff37e7076d01fbd72506700ca95504307dd802ea1581075e01d460a08c3e5f99fa019260649018a47ae42d46b062e0184007bc42901f2407ca1f811d41e01eff4a54a6061062c41d670750600a089f9400a4cdba819ee53107c9c29a807bc02cc1c2607d9c48c1f730dec82721061c1185cc82bc1cbc0b9567001eef63c0a69c18c1a47fc3a14fc007aa94bc1eee0b1070904841f7116d7e06e807c9428bf0a69819b0066b019aa166066d09d1bfc2e94ca012780a1f81bd6ec2841af92d9f028fc6fadbae87b053d42c02e9d0e01ca7410904190007a941f200a6841ee9065c4196f065a4032a11c1065b09b9be5c0a3ec1f6b06a07cf44bc59c293306798488197400ca94505ee54a0287853e5b56ea6eb06bcc5673 (cond (Nat.blt j 31) 0x1001fbb00cba810400a09c182900282800fc9850400a0995f800a094182600282600eb9850400a09803aa6141002824528001d2e00c9850040074b1eec00a0c8031d94c1001fa1674001fa900cb84304007fdc7fc007fe9cdc007ea4032dd1c1001fb500a974704007ca402a591410029a700c85410400a69c48c007fb802e60cc1001cf90098534040073dd2d400a09468c007be4025d0c81001cf347a001e3c00b54240400a0e401d8c841001fbf00c981304007f85bfc00a1b001d9044100297400754130400a7a4df4007e8c1e2c076b01fa90a6e8183c07fc41f7707ce81de6075e92d48d16c01e6a5ef066d02076d01fb1482d41f65001dab07ea01fae0c1b631ff0029e6073901fa107c90de8bbc1aec076a81fa707cb047ff0b1726241b62076c05060eb6fb2a28107dd01f37075dd2c87f7fb28424106ef81be00e4069f03ec043272407fd01db9001f2807cd97d818680a800407ea029bf07c9cdb81ba70a4c8286807f881fbe0769c1b3d16e060d41867060a4182b0609c1f7c673763075f46a01ae717406eec206f8c1bbd0a0f18cc073006faad761ce810798400a6f0b1148cdac1ba40a4bc1fbb0a6a01daa16b06098182807e9c1f79075e81901d6a0a4dc18780fed958041ebb00da95205cd80072e487f406a077841ac29b907c841ff03e17f3562068941d31074bc2836 0x1266069e97a57ec9e41b68016f81f370a98c2a6f07994286207a941e390a6d828702792b70a4e0293472e06cdc1eb70d0f41836659742a053c81e2e001e370a6d0ad4286e06cd41eb52a80a6cad7218e8107f802a6007988283f0788829b70a0cc0372a0410a3f02878064c4f98707dc429ec06884282c7e33eb071d41c7f0c1eff06d85ed06b6ca73a041eec06fa0f913b000a3f828ee63a810a058e9d0a814e9dca741904f80f881ee801fa4fc9eedcecabcfcc28ea2736eb4a507bef27b61a81001e2d0a0a829aa0a8dc1dfb0a0d029ec078cc1fad078dc1f6d0a5089a09b4aac2a6b0a9a4dd9e88286c3ef063b400a0cc1fac0a40a7ac1f6c078d01be807ac81fe0063c82a36077e81fb26a06fe6ff7ee0639029630a6d41a3e07fd6db210e813ee069d51842a691f807ca428a04a5069ed9a427aa4ba7ac0a1f01e63001bf24e64b406db01a661fd66f4b84b7001f270a1f82a33077dc1faf1620a0902901ead06dbc1e27442881fbd00fedb4059f01fb81e410282f00dca80041aa3063b418eb06f8c18356291fa27f068ec1a39068dc3f258e014a04a20a1dd2cde952d12c000a08029be07d8c1ea90a8bc1fab078c42e0282e077c41aaf06cbc287007ef9888ac4187a077f41ee707885386db61ce817a3001f650dc743804007d8d2dc007d89e8c007d842ec007d818cc0074ec1876))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x41c2027307fa09dc1cb607cc01ce000907fec507ebc28ea07dcc70a1c02a262620a5c1da828b80b407eac1ea10a1f828b60a8a847670a7fad7250e817ab72d06dc9fc49a003729dc107300297f1ac26406ff01d400a3981f6f0c286c0a8888f8296c7660a2d0196d5f60a2c8507fdc2a7b0a1b818b9079f4287a078f50d0182b0a7e828a66327636f6fdca819041e6a06fe89881cc00a9e41e7b0a1e01e3b0c2a28079bc1fed07eb439c20a39028b20a2c028ac07db43bdfec1923063dd294292a761079ac2f83c41f31002a2707eb01fec079b81e7a081ff40a9e01e3c7e31790ec06606a0a68c0204079e428760c2868079bdab4192bbaedc8a04ff428ab0a09c1e220060922ab0aa9c296a0619c00a5b41e6e0a1a428710edca8805d070942864079ac1d019274e60a2a01ff9069f7aff72281fdca419040079a8286710286d079b0a87b6fea2c10a1881ff906eac192bfedca190400a9b41e6f2a00a1b02868078bc30a0f829fc079841bbf07e845cc5d025e826f7fd067c5390007f801ee60a9b0286b078b828b716d06bb18fd3f01e3a067d19a828b1002a6b079b4286a078b49f81e6173420283e0a2d89effb72024106ba98f41aa60a2bc4741c80b041fb777b73e1ec1002b81c27062d41c290a2daa53206c10b463d3a50a3c4486a4f206c1001e660a6ec1e3a0a0dd6fc272d277274 (cond (Nat.blt j 34) 0x109ff84a429700a3a828e64bf064f4196f064c4193577b06327c07a942a3212a73607394070282e0648098c48c1e300070a2b81eaf0b56c282d2b37b809de81fc48818ff0060a2b41c6268282c07ab8193e0b600ca9620418e86a27c1ab10a0943f4ac4fb82ae30b37f70a9983881fbb0a9901fe50ec84380437210e01077064f76faa5a816e9071b06fc18fa0150a09c2aab07ab428aa079b530a1f818e906b94c06cac283e2ad183d040a0d428336e8edba809076ebfa2c1071a41e7912213a3e80a10f7060b800aaa01eaa0a29c1e6a241b280a3a430f10719920a090aa828f1070b900a1ec18e60a1e44070d01c680a3b41ae432267b00edca7041826075ed9fca881e773018216f107e0a6d0182c7e17fe7fc002aa607aa028a5079a0706c9900a08818260d9e40141f8f0a0842aa507a9c28a40799c606c94a9cd0a1e018e30a1d9fed9881ae71e40a6c8a81bbc1e7526d00e0a0802aa4302877063881ae00a3a440e40a3cc1ef407a9828a307998506c90a9828370aa882aac0087311046cc1feb6ed00831030429af3e106b903ed3c9a813e81cb6002aa107a8c28a00798c206c84b07ff41c21079bc182167400a07ff080a1cc18ea079c82aa0062f8287107a88287f0a7dc2a270a4f428eb0a2e428b707dd17ec1972065c098c9c0297176b181fb00a8ac5768098949ad8dc1e41ba4 0x41e265f65bf0a5bc28a336e064fc1e3c07981cbcdfc29bf0c1966b97dc4b041a7f0638818e00a78002e1cb106c1761b6d872a0429bd018486073c429360a380c0f607ed4293407ee41e3d06bd473819ab079ac28ee0a3a81e211f55ba57f078d41a77fedc409054cb102c1875c40b046329750a0429760133cd073b029310a2ec70f107ec0292f07ed01e38060fc6079997b028e90a3941dfc5b506fa0287d0a1e4d90db07b41e3207e885fedc549047bd5e41a711f00719e1d7106c1a9dc53a041cb70a5c80730064c42e41e3200e28183a0739c292c0a2d80321d54107eb8480260c820106ba47c82cc40a1b4197ffedca4904187a72c071e2db6a0e810090a2f41ce20a49c28b106b981e340a2dc196a1320a29428680789178ccb81db0071e9cb81baa072c02e4c82010030a5bc0082970005072f001049400c4980082ae70018828343828b507ad82f027a110ae9efc70a600206fbcd0a2d02a6c07fb41eb507ccc18428330aadc1e7b06bc4a2c1ba70a15f30659ca8028ee0a1f1bd08901ce7060881ae96b51ed0649403028b30a9b43a41fe20a9ac1fec07ad0282c0600a0c82ab6079e86081af024a06e9828019660a3b47adbcc88c1821071d879c192401f0a0c42a6877e060a030a300dc764041e320be01d0a0bddf028a406fbc2ab3063c490a2c028291210a9a01fe9071941e77)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x132b31de83fb6ce010a8f02afe7740729c18a40628002e4c9810a7ec29f5104a41e605f90a6a4183713e064a1c841e76a9c853a06a57106c177c0a6dd098f90006e0740700a3f81e350748c1d2d06fdc77750a8e1dc0187c0a7e018a00a2d65b214e810a5c41e74067c8037258010658429280ba843804ebcaddcac1e7e067819901dfe1428e773d7fd97c853a041cf53f277576d079affb2902417373ed3eb00296c079bc40c2924079ec1e7d00fea860419b47f90a3a49c5dc81e68073d00066078d5bbd7b828b6004c81ba0073d1cf49bcba8006a0748c2968079d428f80accc28f206c9cd781e6f12807fac1fe7605d4a1419ab0a8f0297a0a39828a9064e41e656243ac0a7b04073c49b831ec534441cbb06fac1df1066e41e7d0a4825aa1ca812230a2cc00620a3c01e6d079cc28f60c19a90a8e819370a8901b251f10698419b7141e7b1828fe0a3e81e2b2225ea0a2c80061079c828f5066a028a66210a3bc1e6cedbfc8b042a38064d42a2206c8c021d44c15479c7b81a3e066d03f654e01079dc03f6a5010a3e428f5fda8519047f179028ac00185b7428e93c5b01cfa0a4fc1afe0668028a229d882a250c1e7473b066d01dec062c01837072c9d98182b87ca53a04183172c0a69018683bc0a790ef81ce501b65f073e0293d0a39d307f802b28c875219040194c8410a3cc28f1 0x42a64875e43b0419b632b2b97e0227002e01f211f506580372a4a014f5066d0addb881c2c0adad2d42a3b00ae0ab400669d00679110a1c01c28061b4287832c0a1b01e280a584df8a85c0a2981c6e1823211dab880619dfac90090a9882a640a9986c0296e065adbd82534071ec1c79060a41d6707fcd8002cc296f0a8b429a90a69c29a3076e81a621f02640a9cc2a6fa72c41b05c981d6533f73b6f56f6060dc28652fab5da72a0400b017d063bc18b80a6980589ec42c286a070881e220a4ecde019b62fb6a800fca8405f9003fb29c12e5078882860067e0300bfccb000ab0a8f42a39142a250a5fdfdc1db2067e25b21ce81060e0182fd87e43b06d761ca81001c6c7fc7f7073e800acdc8ec4b04286006fe0bf0283c36e271306c025d042010768cc38260c42010a7f41b3c076dbb720c641211f81d4c4201066894841c66965d43b0403725901074c819740dc65080427b4064d4301cb49e81bec0a8bdb9c0067c59d4d88e9c9f81cef0a8b9fc400adb06c49f59d000a007e07c0a1ac5b8282b074e4297e07aac292e5d7a9fdc292a0a0d41e61065d4d8c196c060c8cf01d2f1c609841080401504081062b02a10420106cc018a97790a985df81dae4828f90a4cc1e782e3097510804695e84e84006690300af81934729001e41d41cc1d2816e0a5d578c2923078e81bfc074c82977) (cond (Nat.blt j 38) 0x436ea160100ba852048cc9f01af306baca2a07e02dca000f976e06e8828ba76d06ae01926079c81dae0a8dc6c06a82af70a8ac29637a37a22294ef1fe201a21067f41a230a9bc01cc4041ca87109041d7a075e02a390a8bdca0193b27d102067989ec1a22068809e4addabc00f6076ac2a3406cf65b721681067f81a200003b7104106bb01b3a0678800f20769c2a300a2a428a706ce41b3506785fcc1ae306bac1a33dbaec4b05edc9de56e90e816fe0018f1569072b81aac0abb428a077806a067cc19be0a2901ae0001bcd0a5e0b0a2e42a7a0a9e02a76065dc1870642146ac1a617780a6f15a000ed0e70a68c20a98429bd0a6ec1dee077982aa70c28a4067d9ccc2d1cecb015981cab0a4d9dd81d79ba8dc4b05cbc28a2070f800818ec072a41aa7067b8287b0a1fc1941abb066e400e90e30a8f429b90a6dc29b3077a81de2068a819fe068832a1c86410619c2b71b5d843a05a0a99d3981aba0a1e09a49caa0b106c136db5da82a041e36002f81e2d060ec28793284c2a6e6f7064fc19bf0a8e029b40a6c81de572a068ddccdcc9d9256a1ca81078e000be0630a2b4aa01e2f0678ce95837e0a1dc80a79829e4066a81a41f270a9b8bd02ae80a1bcbc476b53281f20a5e12e022ee2b92bd064dc293e07af400e10abbdbf46c5ea019360a7e4cadb9c40a7cc292b76b0659ea721d681 0x1004cc2bf0067fc2ae30a8e419b9484ac1a62004d81d429e00b71e7073069077ac2a744c29ec0a7a829e86ef266342b2e068943fb61a010c1c6c07de01f765af066dded4ef14ac4a76a3b12c12390a3a4ad8f068fc0133077a02a6f0b40a6f41c028fe0a994297d0a5e5ef4bb5ba81f32060d003b6e5810669c30a3a403b711410729019a71828e20c2a6b068e88d97a149c19b43a3001981b73065a03004bc1de40a9b429b9068e8de82d94c601066c81ced0aaca1cf106c1563006f48942a6473d065c18a41b290aac06b6d852a0428b833f004a829e0076fc2a680a6d07881b7100dc9620428e02a7068913fc8b94102a3b0a5be5b614a81068a9afccf003fb11410a2d000a6f01eef066a25aa14a81065ec2aab0778001245c1db90a98829418c29ae0610a3bc1e7d58193177906eb428e5301f6707d95e8ceac1e750819f30abd88e01a771c077806eb028e4064c01e7c0adc434f9228081f36182a3d334060901a641440024f822777706eac1a75069c4297e0a58caac1efd1028b7065dc3065e02a3c01dd81baa775068986c88c4aa4077506ea5dd01a251b10aee57a81c7b065d1ee08e4fadcb8cd41c79069bca981a282a4068a81a2b001a6077406ea028e006890192c1b0102069b8aa028b42a1071e9aa800fe076cc2a3e1af07db41a260dba86804c01dc41ba50a2f5dc01a21)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x10a8a5b991bad76a12810b1ac296d07306688017b17f17d2a40a6d81c3e0a98c18b91598819ab078c819ad066b0017a23e071843b721a01070f829b4070f03b729201070bc2a601c18b6b6ca43a0402d8c8810668802d4c9810abf42b214662300a8843b258a010aef81938dc841090400a8e82935076ec1be10a7f918c2c6c0b1842afe0b65108041a09bd96610681065d8021040c10a58372a04241b5ca84a04017016c23a0a4cc1c3547b5fa0a8d02ae40aab82a3c079c41e69078944d01abb00a4103058d82af7063c46a418a900dc94104292d076cc03b6514100da745041bb700a8107057c0197f082b790a7f56a1ab401640aed81bb70a4dc1ab796d843a05a895a21cb686c10a7b001671610aaec1e600a8d41a70079a90a818ad0a7c4206ae84f46c418a6074f82922101b225ec069d801600a8c81b7f06accac81eb90a49c25eb069dcc06bfdeb028f9004fe5b710e815ed0a3dc8004fc29240a99c2a65068ac1fb207e982aef201a6c101ebc00ba843041e019e40a5f41f6dfedb8490429ef0029f606407acc1b7918753d0a6841b7d06dcc19a406098895dc43a0657690e810a3c7b6bf12c1004e01a240aba02a3e7bb07dfc2a6007eac29e61ed0afd58981a647f4181eb507abc1a600600699bb7f2a681edbfcab042a7e069943b654a010a5e81d6c72095dc73a04197c (cond (Nat.blt j 41) 0x4292600fda750400a8bd3e2a571cec107dfc1a2a141bb10a88c01e11e50a699206ab42b714b20a9b41fee0ab8c1e7e2760a7f01cbe06f07cc37214c6410ec85280440a88030a8ad3d3aff72a8107c9c1f7b36f0aaf801bd0a688e06aa42b6d0a7e028245ed5ff066d56c818ed001ba706eacd9c1a24006ec6fc29a00a7d8b904d8e072e0c06a9d6d42b6b4ac0a99cb0a5d8306ca81fe80acbc2abd0075311041e77101ae30ac881ae5006e46f460a9a41aa50ada52a82a652e20acbc2a370a7e81d2e097310804307f97721cc6410aae42aff079d01ae206b800108801ffd96a410a057dc88001b807f8c1d2d0aad82afc079c41abf06af401b76c2bb50a7fc032a18811f80a9b0db01fe90abe82ab406af41e6f06aec00ad9429f606a845e81b200a8bc00a7ad8b81922063ac29fc0a5aeebb71281006c86bc6b82d90420107aa84a03ed94201342b760adfadbb712810a5993a81cfc081a770c01ae07a9cb0adf01af90ace81a3147b6650a8d82ae807edc0063f026a366b1210a5c82a3f0f8676001d6b62606be5bcc28e70708c18f60a5d42a620f7ba8fd4b0428240a4e81e38073a9fbc01aa1a80a7842b3a00c7412041c6e070f00329d00100ca412041c664b263166f6099c1c6a2ca07a802dd042010b54108043ad9420100b6502042ba30edb5080440a5841de706fb6dfb69281 0x5cc402270a9b8507f06a2e80a9943fad960106dc828700b0cd4c9ac429be6ef562075d1bb81bee08ea418f14f40b3c82bb30fa27d07b008888982b383afb6ec43a054d81a2d0aea419e506aac2bc1cf0008801ec198b9029e50a8ec1cfd07106bb02bb04f10aab003b721810aa9cc0a5c80321cd4187da43a04706bb4286a0a0a819d8a429b8063ac2b710acec29b20a6c01d6e075d8191c801bb8ecafd4b0403f691410aaad7d7720c42416680acd8362a06c882a6652f0aad0182febafc8b041a610a8e81be8001b6d382a390a1a53002bad06d982a387ab37d00edc46041a6708283d638069a829b1181d6f2600aa98006d902a362b10afdc2a617605f623b0c2aaf601c3214006f682baa1cac01b630a8d5ea0de8e85ab030afd82a6073f5f523a00dca97042aad581c300c01f21f01f11f60aea01b610a8cde98de0dfc1e82b3a0a6dc18c1abe0ae882a2d0a0e4cb58d01f6d0699979c8067a829adfdc4109041e64064848ee1b29ce81201fe9075be1a9d4e812a407ab001ee1f20acd82b680690a6cdf06ae82b7e4bf0a9e82a29073ad42b206af8283b07cf41ffb00dc8750429a86b9062ec2aef0a4c9ae0dcc1eaa37a2a2075b0d5e70fadc87109041e710aca0a0a0cd7f1062e06d843b2a1a01008532704c0eb8528056f82a2a0a0e83b20ca01c85d73b041e3aebfda8a072369ce81)) (cond (Nat.blt j 43) 0x1edbfc4b04023f2ff364107842e104201073c41f69071c429ff2340aac02a7f0639c1c7f0fe865a43b041ab20abad8cc1b623f206d90292c0ae84023c1b33610abc028b7068f98c81b6106d8c2ba0201b6d0aab81c7d181ab10a7bc1e3307bf4fc4a990821cf706c197dca4a042abe00fca4507b7f2a281008dc1b680aaa46b82802ae52a00a9e07f25f710e81063f800a18908c2ba5078008b88d0607cdc2aaa3f20aaf93dd3f13ecbe803210481078c83c020a8812f908cff93a02ae7338065e42860078068d42b3142107bb01b38008b02abc4f94f50b1f81d6b0aba02ae6078ad3f01e77061b818270c1deb075a41bbb069adadc29f70f8ca7f84b04022f2300ac8018ba4280748ca982b680aef018f7008bc8a42af30a60a7c060ae8c2b6d0acc42aff0abec1f3007ca01ee4077881de80af9c2bb7102c3906ee01a6353a66d6b97246206f7066ddbd82ae5069f18bd9b01a680b3b029f80bd0b1cd9bc2ab3b5ca72a059c69cb606c1008b028c30acb82afc0abe02af60ae801f25081b7706fd41c636f36f4008941b760af8c2ab306d882c7107188eb429f60a78923b4176061c58ac1b7c6690ab841fa2008a8898709a901af2068ddcc82bb607b8c2bf84f70aca01b750aac828330060a006b2e90aeec2a7109ee4eacec9af54e910a1c82c355346b30a781506807db81f60077a84 (cond (Nat.blt j 44) 0x42ce40a9a420ae802b6e0adb04e07a42c380acd06d0027d06f06a0b38c7f8cb82a687f707f981fea43b0f5fedc7490503bc181ba1101db308ff87009ece801f7606e899c42bf70aefcfe020acc429640a3d19ad9b400a2b50c02bea0bd009d49e41b610b0941b7e3e50a8e82ae30648c60a1e01960529751a041fb913f0aae41cab23d064f8937d06dfd9b819600bb0a59406f1078e01a793c2ae107ee01caa13e0aae002721cf882a373b61f70a9841b3e0b0885082ae0064803064f01fab072a44f42ab7009c41b3d0b0842a363350a39028b81331363fa07fb82ae706bdc1cb67f906ba800aeb01cb30aaf818fe7bb0a0a44ec2ab5072c41ab8062942a2700fc845044dc1ba213613b009b0ce42ea1060106aa819370aaec2ba942b06ae02ab206ad41cae009a89b09c02a3b0a3aff21042410639c1a7106aa036a10e0106cd90ac2bfa7b50728c1cad064d42ba6009b49a5f682cb31ee2fe0a8e10adf9c394cd42a2632a00ca84204e3ee101b340638450afe2107282c11ffb728241073cc06e3069ac18f3073f08fc02640b2b87a4be5f881fb12ff06cc018bd0afd04074841cf106ab0ac81e3f12a081cfb064b800ec95280419e00a8841c2112e06dd4023b3ee06ee0183e0aa98db83fca410904c065c029f70619c1dbf00c12a073b82a66065bc18660ed8528041dbd85db43a0429f4 0x41dbb07bec03290c01078e90dc1a74d9ec43a043075f41f3f06ce92e02c38533b6d932a0419b400ab8ac8506de82c3e502b2e066901f6b06afc2d30073d419b3db5ec4b0549d0814ae50681067a82be600abc2cfb0ad8c1de40913b42266a5075e0efc19a107da002ab2ae2900ab8403190481727079b8506ed81fa61280cdcc1d7806abc19370a9e82a7406bb41db4dc6e84b041ae322907bc41aed00d1cdac2abe0c5ec2a3c865d43b045d81bb33af0a9841df7079a4e802a7506a907d41aac0a4941d3d1e91750acd01b3b06be41a2706c802b3e7760a8dc2be41fe0ef7771fc077ec1b2d0ac991941fbb066ac014b0aaf020a9d01aab0a4901d3c17406be402a4101e697220a8cca0aaec2cee36e075cc2b3006aa819321f70a9d42a6f06be0037291c10b0bc2cf3072c8da81a290acec1abe07bb2d7690e81066f41a250adb8ac84b0400a949fca8470aae02ce30afe42be30ae9c2b750adcc2b6d07df81f3a269078f81bae0b0b41a27102ceb073075c82b2f13352907a905068901bec532064dc2cf1076f87c02b3b0a9b01e7e0b39f29fa12c107ba41c250638036d8ca0106bcc4a402a227e0af809981f370b0a81a24102ab50afd81f7b06eac2b700ae902a6d06db87b42b2c0c1bf506bc819b20fc07fac4d01be3522068841e79b5dc43a0400aacc196d063e05ac007108043c06b))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x10b2c003b2a001067b01c320ad9c18f90768019b200b98ba81b1d0abf4526b064f81ca90a9ed4c828ff06fbc1af737b06ec82c760cfbc9841bf16e00b0b8fe82b7ea87d43b04fd429200b2f41bb847122e4af47a4730020c1901a82afb06fc41d2f06ce01bb406edc6cc1a419e7070dc196900b8cb841a42afa089a02ab2681baf0b1cc18c1f01b202773f70acb41be96bd3ec06fc01d2e06cdc1bb306ed86d400680abe4d2c260506fbc1b3600b9419c2af80b4ac2b6d60c149b0a5765a40b3076d95c3faa106410ade01c290ace81dbb4af081dad0ad8019b6066b01c2b07df42a35067941af106ca01a77064ec02e30657c1de01bb06ec819af0b4a42b6b0abd9628326a575079a82c4dcc8e81f6e06da51941aa54e70b19d00b49558910679002bc2e2542be20640abd491c1b7c0a3ec2d280ada803210c812685731393a90a9e8e9402e10d813b10098430042be5079982b41df406be032a10e014040afc0036a580106bcc1be643f069fc1bac069f0a0b3fcc076981f6806d8d3842c6153c2c19be00ad82d220ad9818af56706bd402a10c810ac062c002ba584c82aa7077cc1df10c18f60ab00ca7470402b52b8682aeb0aa94a06f842d6b0a9fc2cfa0ace029ef2cc3437194e010aedc2aa0074e818254c1d3c06e981dee0afa42d230adac1dec07ef81af7065981aed06bbb72ba0ec1 (cond (Nat.blt j 47) 0x11ef066d0078f7f30aba942683e10adfc2bb32aa3ba1f45ba0a0c01be3067db72bb12c106bf92eb72bb52c1066d82bbb2210aae028705e60b5d42ab406dd772b90ec12890b2c8506ccd5b8293b081a274320b3a94dc1afb068c81b7a0b1801afe06dec1fe10a4842caa0adf87f01c3b53a01a070a82d7306dcc1c6652f0ae865d728ec107ca41e69068b41e6b064c81fa5066a549c01cc40c15286f952747507cb80497142cae3e23f8064d01ee1079875ca3b041e681f5069ac7b42c710b0ec1f6e273007521104bd4b9c2071842b7c064b81e650669400ad801a205712e706e882ca35bd00be8e06f989c802fd2f7482c710b0ec2beb0af9c1a6307ff81fb2070f81c3296ca73a04b8c2ca4069ec1f6b26f0b1809b8040608798500f349ec1db306cf81dad148e42ba43b207c9c18740a18cec4206e942ca6067801a660b4069d06f02ab50c030bcc1a3f068e02ab4072d3b73e92c10709c6d5df402f72f1301bb1076a8032104c12350ae80eb89dc2ae106694283f081af80b1a82c340af902be0068f01ff707eac1c37068d4af42c7e069d42ab3269073d41c2b00bc41da8076b81bbd06c882ca1076d019bb0b2e41923067d81c360030afe80102c7300407dac0101e3e00407acc0101ef20030b69c0082dae00ba0bb01b82aff7c1bb40b1e0726d06be419610c1da5438075d41dab231 0x729f60ec100cfccec1d0cf81c81bc1a8c8c1ff40b39c1ae1282c230aca81c272aa09ef81fec0b3bc2ba00adc81f6c3b506fa9ee419a3076a02ba507ac06cc2bb9001c8cf8ce81b81ccc881ff30b3981ae007c959a41c260adc5d9428a53f2081aad07bf41f6f13d00cf41c0cdc1c82dad0b0842cb10b0b42c290b09df8828360668c2cf5072a1dec1da80abf01a770609c37650abb82aec07499cf41c740afcc4fb72a1ce41072b4006e33506906685de42b6e0affc2c7f47207ea828b296da73a05de41cabb5ca82a04186cca7ed4b041ca57ffa82d41b04033233606906b3300610ac842da02750af81c06080e0bb32c0c1bfe07faca842ce026a642c260b090197c072a428a9070e87f02c7a7bb07da65b71ce810019c1a4c7c9cc2bbe0abfc2ce00b1c82065983b01ef3065941ea72280b1b019b9001981a02c710b2fd92cca42d7d0b8062b5e2720aef4ad01c38142be90af9c40adf419bd0bbfedba8904293107a941f392fc0adcc1ba706ea02c6c20906dd819630b1a81fb3066de1c7102c13d4d9c9c2c734a35ee001942be40aee8f841bb21f53244b300190ca8189fe4f801eaa0aee42d7d0a2a040aeac2b700a4a81ba406e942c6906e8d7e959030a28aa1b10ec11f5232001926436068e4193001f061071fc293f46a0b1981fad752c41b042c63b9dc75a041b6e07e9c193b)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x106dbc2cb807ccc29bdfdca74905edc00ab0ad3720630aebcb1c2d66062801e3706188d0b4919942c200afc8297306fb41bee0b2c81bec06db4542907bcc2bab0b2d86e82bb50a38c407cc46e1e906d86b3aff2a2817a2ca7fd4b042b250040aec82bbd6a61b40c07c2d260c2bb10649090b481984192d5a90b0a02de2002a080b3fc1f8292c0a2a82cab068e400a737215d1c2cfe63f0afe82cb00ae942ba907d072f4688297b0b2b02c700a0ad08c1b7f061841e311b40ddf46c2e7b216811b106ed418b87a60b2a41ff2068dddec1d38060e000a53700a36c2ba70c50b3f18f42bf8072ec29790b1b8282906df41e2f0b2c029b9068e81dbb4290b2b81ec2b210abfc1d37074ec1d27172171068d81bb41750b2a1399df019a10fca9680400a16430b3e98ec2bf60b2b02cae0ae942b390abe41abc865c43b041b6f07cb19807c41d347750abf800a136c3680a05c3b71060100dc841042b7d0ae842c2e0750acd41c3207ffccb81f31b65c42b04ad02e3f0b3c59d02da30b6e5be41aeb301b7d7e807fdad71cca81282cbc0b0e02c340a1a41cf10b481e9830b88c2b290ac8c7e7b63e92c16b00afac036607b0793600a0fc28670ade42c2a07be41aa0060c01aee0aff02bf807ac5d98182f0abdc182d7a34f1c73d41b05aba9cb506c1061c828610afa04de569cc68195a831a07b60c4241 0x59c55f0044f3540be3b14d506fd480b2841eae0afed7dd8f0a0b19c1ff618c818ac1a255f907aa969c29e60b5d598cd806813841ab27a73bf4b606dc040f607da01bf86620b3a59c01a78069dc1a360a3b01e7a06dcc2bf6faa568106fc028754ff06ba94ae5c6810b39403ae382b750b7c0243e069d58b419bc00e4496270b8ac2b744fb4fc0adc81ea60af89d981e765a40b0a41ae162306b9c3f82ce30090e10ba28eace40f3a8141ff12e76370c1cad0b1f02d380b4d01c34071d10881b2e0a3a41bae079dc036a58810adc81a3517a06fac1db646e06b941ae20b7842c7306ca88c4edc4a400bf18ea4c382e42e880b1e81ea70afc02c6e0af842bbd060677062d01ea30b9d42e730b4d82d3227d4204a406cb01bac079ccf902b770adcc2b6f0b0908f48e9ccfb67e12c11fd00ca81306d725ce810afe41fec97da43a040202c2d0070b0b801c2e003210581005079c80101e750034650020b79003790b237d0680aed120b4a42cbb66a0b0950302d6b0aee9aac18a5078f0186708283607fb82c7b06db829a80a6982c293e30a499eecf8829e00a6c02be50b0ccefc00b10af442d2806742d1432200729c20b5e82be41e73be072901ca6002c02b8dd44282bb842c07bd900b49c1983b721601072946b8f802bb1342d68062881e390619199c2c220afd0297506fbc1bf00b2d01bee) (cond (Nat.blt j 51) 0x1060f81cac0b5c02074ac1ae50b6a01ebd071a18f82d680a1f41c6a06ad81ead0018c19cf8c2c3f067c41eac06aa8008198ef19dc0082bae0040b8b0011b6e30036c19b10020b1c407c181a3b62473b8201d67667542dec06fd41ef30a0842ba30b7e82caa0b7f82ca4083074f59a44e84e498819f806ff0078eed764ed5f203c061d9981ef20b2f54060a428780b7e58d42d6306cf41bf40b9e02d2f0a2d09a42ba40b7fc2c3f0a2f02ba00a0801d660b7ac2c7f0afb81c5fe41af57fe6f67fb061e46b9fe06bc075660ed1e1c3bd9941ef10b2f13060a028770b7e18d02d6206cf02d2e0a2ec1bf30ae841fff075942dea081b39102df032306bd019f606fe8019c0ec3b306fc82b7e1a8edcf84b049d4054ec5b1130d9881eee0b2e500609428740b7d58c42d3f06fc02ba0078d02b7e63e06cd81bfd321003681ea30023af07db800e6503a439d060ed0ec02ce62c30acfc286d0a0ac2cb20b2c01aa807a9c1a3e0a4fc20b1a82c6807ed41e7b67e07fdc1ee933b06a999981e7d0a6d41c3a6330b4e01ab506ef02d7806e9403af0e54d05cecc20a0a81aa70a1b02cb1377282ce5069b429e00a788296067b073e82c2906ad01eaa0b5dc1aa507ab01e7c070dc1c390b4dc04943ae38384f5890b2882db006fd820b1981a3b1e40b7f82b7f06ed01c7a06efc1cb7068982d3e07aad6a02d76 0x10020c2cb40030733c183f0032c28f1003141b6f0032c1b320040b5cc0101b0a06fb0010f94eb400cfa0287d0023e3072bc00624c328f981983d418c1a891c2d720b491acc18600739dabbb73faac10a4b029f20b38c287e070a41bf2073a96816bc01c620344f80180f901a02bf7071f81a736a30a4cc1d290b0e81b2a06ac01ebb))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v564, v3021]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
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
