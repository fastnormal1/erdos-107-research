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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,true)],[(1691,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4038032a614100400dcb7604000000bf040372dd0100f00db97104034032e5d41003b0032e59410031c008a003a04b802ea58810190e600b98640405c02a619010170e200b97640405402a5d901002a40321d8810029c0321d8010029402e1d9010028c02e1d8810028402e1d801001fc02a1d901001f402a1d881001ec02a1d801001e42cc0261d901001dc2c40261d881003c002ea5481002b40261d581002ac0261d5010029002e595410028802e594c1002b003e1d141002a803a1d141002a003a1d0c1002980361d141002900361d0c1002880321d141002800321d0c1001f80321d041001f002e1d141001e802e1d0c1001e002e1d041001d802a1d141001d002a1d0c1001c802a1d04100c00d86410402802a1904100a00c76410402002dd904100600a76410400c90031800910018c000003c10087644040060008764104078021d5041001dc02d95041001d4029950c1001cc02995041001c402595041001bc01d95041001b002ea4c81009009873604000000cf0402e58cc10040098726040000001f040261c90101d00c432304010021d054100000023c10087413040340310c54100d00a42150402c01d0854101100732110403c014c854100d00532130402ca0043215040248004321304018010c8141004004320304000000af0400001fc1000002f040000005f04000013c1 0x11fa0db87680401f80cb87680401f60ea87680401f40da87680401f20ca87680401f00ba87680401ee2280e987680401ec2260d987680401ea2240c9876804012c0edcb5804012a0dcb95804023f0fba95804023d0eba95804023b0dba9580401220dcb8580401200dcb6580401ba1f409876580400fc0dcb9480400fa0dcb8480400f80dcb6480400f60dcb93804022b0fba9380402290dba9380400f00dcb6380401aa1e409876380400ec0dcb5380402210ba95380401be098753804012a09865380400e40dcb4380400e20dcb62804017c1b609876280401f50ba95280401b209875280400fe09865280400b80dcb4280400b60dcb3280401eb0ba93280401a809873280400f4098632804016a1a409876180400f009865180401a0098731804016417e09876080400ea098650804017a098730804017809872080400e409862080401b109821080401af09721080401ad0a621080401ab09621080401a908621080401a70b521080401a50a521080401a309521080401a1085210804017f065210804006a00fdcb404006800edcb404006600edcb004006400dcba604006200dcb9604006000dcb94040780372e481005cc03aea501005c4036ea501005bc036ea481005b4036ea401005ac032ea40101200dcb86040400372e10100e00dcb8204060036e614101600cb98504040036a6141) (cond (Nat.blt j 3) 0x100dff214c864100df6a14c864100def9d4c864100de71d4c864100dde9d4c864100dd61d4c864100dcc585d94c864100dc4dc3f90c864100dbcdbbf50c864100db4db3b50c864100dacdabf10c864100da4da3b10c864100d9cd9b710c864100d94d93ad0c864100d8cd8b2d0c864100d84d83e90c864100cfccfba90c864100cf4cf3690c864100cecceb290c864100ce4ce2e90c864100cdccdbe10c864100cd4cd3a10c864100cccccb610c864100cc4cc3210c864100cbccbaa10c864100cb4cb0bd61d0c864100cacca8ac5d90c864100ca4ca0cb1950c8641001e7b2ea0241005a41df2e9d8241001d7b2e90241001cf2ea10241001c72e9d024100b97b21d024100b8f6e1d024100be3f90c824100bdba90c824100bd3a10c824100197f2e842410018f2ea04241001872e9c424101fcba41090402b3f8741090402b1e8741090402afc8741090402adb8741090402aba8741090402e40af76541090402b5fe431090402b3e8431090401a60fedcb80401a40fdcb980401a20edcb980402b70feba980402b50fdba980402b30edba980402b117a0dcba980401780edcb880401760fdcb780401740edcb680401720dcb8680401700dcb7680401b40fd97680401b20ed97680401b00dc97680402240fd87680402220ed87680402200ec87680401fe0dc87680401fc0eb8768040 (cond (Nat.blt j 4) 0x1012c89f72dd95241012c09efe9d95241012b89e7a9d95241012b09df29d95241007e72ea18e41007dfb2e94a41007d7fb2e8641007cfb2ea0641007c72ea18641007bff2e90641007b7b2e90641007af2ea10641007a72e9d0641010f7fa1d0641010efb61d0641010e7f21d0641010dfb21d0641010d7721d0641010cf6e1d0641010c72e1d0641010bfea1d0641010b7aa1d0641010af6a1d0641010a72a1d0641006c72e990641006bf2e95064100f83a1d5064100efb21d5064100ef2a1d50641010e0caaa5950641010db21950641010d2a1950641010c87f71d950641010c07ee9d950641005f72e94c641007df1d94c641007d69d94c641005df2ea08641005d72e9c8641007bf1d948641007b69d94864100fd7fb50864100fcffb10864100fc7b710864100fbffad0864100fb7b290864100fac5972e90864100fa7b210864100f9fea10864100f94ed7a1d0864100f8cecf21d0864100f84ec6a1d0864100efcfa86d5d950864100f97b70c864100f8c4d72e8c864100f872e4c864100effb20c864100ef72e0c864100eefb1cc864100ee72dcc864100edfa9cc864100ed729cc864100ecca9ea5cc864100ec721cc864100ebea1cc864100eb4a8aa58c864100eaea18c864100ea469f9d8c864100e9c6971d8c864100e9468edd8c864100e8c6869d8c864100e872d4c8641 0x7fb72624100ccffb2e924100cc7f2ea124100cbfb2ea124100cb7f2e9d24100cafb2e9d241015fffb61d241015f7fb21d241015eff721d241015e7b721d241015dffae1d241015d7b6e1d241015cff2e1d241015c7b2e1d241015bffaa1d241015b7b6a1d241015aff2a1d241015a7b2a1d2410159f72a1d24101594bbf2ea1d24100bb7b2e99241013f7fb219241013efb2e19241013e7b6a19241013dcb972ea1924100b8ff2e9524100b87b2e95241013c3fb615241013bbfb215241013b3b6e15241013a8ae72ea15241013abfb1d5241013a3f71d52410139bb71d524101393b6dd52410138bb2dd524101383fa9d5241012fbb69d5241012f3f29d5241012ebb29d5241012e3729d5241012d8a8f2e9d5241012d10ab2e5d5241012cbfa1d5241012c3b61d5241012bbf21d5241012b3b21d5241012ab721d5241012a36e1d52410129b2e1d524101293ea1d52410128baa1d5241012832a1d5241013f3fb595241013ebb7195241013e3b6d95241013dbb2d95241013d3b6995241013cbb2995241013c08ff2e995241013b929f6e595241013b12972e595241013a8ef36a595241013a0eeb2a5952410139bfa19524101393b21952410138b2e19524101383ea195241012fbaa195241012f32a195241012e8a97b5d95241012e0a8ff1d95241012d8a87b1d95241012d09ff71d95241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x196a742a0405ec96a832a0405ea96a632a0405e698a532a0405e696a532a0404fb76a532a0406b5874dc1b0406eb6ea432dc1b0406b1874db1b0406af874ca1b0406e8654ca1b0406e3832ca1b0406e16e0432ca1b0406bf6be432c81b04042fba5c41b04042dba4c41b0406a1874c41b040429ba3c41b040427ba2c41b0404bf762c41b0406b1832c41b0406af732c41b0406ad532c41b040673874ba1b0406ac654ba1b0406a7632ba1b0406a56a4432ba1b04066b874b41b0406a132b751a04067f32ba41a04067d32b741a04067e654a81b040671742a81b040677932a81b040675632a81b040673532a81b040671670432a81b04066f632a71b04066d532a71b040439765a41b040631874a41b04053b973a41b040471762a41b040663932a41b040661832a41b04063f732a41b04063d532a41b040467762a31b040639732841b040637532841b040423653741b040421652741b04063142f632741b04062f532741b040439627531a04062a432c80b0405f1874c10b040626432c10b0405ed874a40b0403f1765a10b040620432a10b04046376a320a04046176a410a0405f943f76a210a0405f765a210a0405bf742810b0405f4432810b0403f1632740b0403bf651740b0403ed632710b0403bb657320a0403b9657410a0403f5627410a0403f3627310a0405e33b3657210a0403a1 (cond (Nat.blt j 7) 0x100182e865ba4b040060b17ddd96e92c100182a7e3965b84b040060a1f86596dd2c101ea1bde5d6a12c10018246f6965a84b040060897b5d96a12c10018206f2965a74b0405e9765e43b0406eea96dc3b0407b3b96d43b0405e3765d43b0407afb96ca3b040563ba8c43b040561ba7c43b0406e8b97c43b0406bfa97c43b04053bba6c43b0407a3b96c43b0406baa96c43b040535ba5c43b0405af765c43b0405bd76ca53a0404b1b9c743a0404af95c743a0404ad65c743a0406b2975ba3b040771965ba3b0405a1765ba3b04076d965b43b04076b96ba83a04076996ba73a04076796b873a04076596ba53a04076396b853a04076196b753a04073f96b653a04067c97ba43a04073b96ba43a04073996b843a04046f73796b743a04046d95b743a04046b65b743a040669975a53b040668965a43b04053f765a43b04066496a873a04066296a853a04066096a753a04063e96a653a04063c96a843a04043963a96a743a04043795a743a04043565a743a04043763496a543a0406f9b96ca2b040636b97c42b0406f5b96c42b04062ca96c42b040523765c42b040521765ba2b0406ed96ba72a0406eb96b872a0406e996ba52a04053776ba52a0406e596b852a0406e396b752a0406e196ba42a0406bf96ba32a0406bd96b732a0406bb96b532a0404eb765a42b0406fa43a752a0405ee 0x40063eea1ff92c10018f9c87fd4b040063dee1ff52c1019ff2ebf12c10018f3e87fc4b040063c761ff12c10018efb87fc4b040063b6a1ff12c10019266f1765fc4b040063a7a1fe92c10018e7c87fa4b04006396a1fe92c10018e3c87ed4b04006386e1fb52c10018bfd87ec4b040062f6e1fb12c10018bba87ec4b040061d1aae617b12c1001874875ec4b040063c2597b12c10018ee865ec4b040063b1addd97b12c10018afc87eb4b040062b721fa92c10018e6c65ea4b04006392197a92c10018a7b87dc4b04006296a1f712c100183fa86dc4b040060f19d6617712c100183cb75dc4b040060ea9d7712c1001838975dc4b040060da1d7712c10018b2b65dc4b040062c2997712c10018ae965dc4b040062b2197712c10018aa675765dc4b040061b721f692c100186bb87da4b040062919bdd97692c101da8186787dcb4a040768062819772d28100186387dca4a040061861f6e928100183f87da84a0405e7ba8cb4b0405e5ba7cb4b040060e6e1f2d2c1001837b87ca4b040060d6a1f292c101fc2dd7292c101fba1d7292c100186ab65ca4b040061a2197292c1001866631765ca4b0405b3ba8c84b0405b1ba7c84b0405afba5c84b0407e0b75c84b0407bea75c84b040060ead97212c1001838a65c84b0407fbb87c74b0407b485ca84a0407b4875ba4b040060c1fa6596e92c1)) (cond (Nat.blt j 9) 0x17740e447c0fdc868057e558db958cc99e19710ec12f4096532804187d1aa71d4e814e839a88dd8258c8201edc410904c950428101db02f0196d3f6753c42b04a0fdc75804063b7690b9065a81833140371d141a95dc4b0450095424057f8187a001823060bdd942d419666b762523da95c42b043f71da01061dfb71d06413e801ed7b67ea2c101ecf67fb22810018ecb9fec8a0407ade9fcb8a0407add9fcb8a0400639b6e7b22c10018e0da9ec8b0400638ae7b7228101e9767b2e2810018beb9eda8a0407a1d9eca8a040062eae7b2a28101df767aea2810018b6b9dca8a04072fcbae87b040062dae7729e81001960edf876a040729cbae76b040065c76e79dac100196fcb9e76b040065b6e7b61a8100196bb9ec86a040065a6e7b5da81001967b9ec76a040064c373a1da8100192edbe876a040064b32fa1da8100192adae876a040064a367a1da8100193bb9dc86a040064e6e76a1a81001937b9dc76a040061baa771da81001933b9da76a040063f2eb61da810018fa064bee761da810018f80619aa761da8100192bb9ca86a040064a6e729da810018f26bdbac876a040063c01925b9c876a040063b8183ca9c876a040060c25f72d68101cc5db29d68101aceeb21d6810018fb96ba85a040060d262e9d6810018f796ba75a040063d65ae1d68100182c96a875a040063f721ff92c1 (cond (Nat.blt j 10) 0x100db8660436e19601b65c43b0619690ec10db6528043f6a1a014795270649e56a1ca810019f07796bf067c803b1d14100ec845043fb1da0100fec840498c3fa10e0100eca45043fb29e015fa0fda768056067e02e9d0a0100ea842076ebb1ec100eba8705fac6a76ffb2281060a807e1063f5fc5f8d7b44cc3f6dda014ea06c7fe061190301b43fb6e6017311a3db7ec4b0403b6e141067a03f6e120101ef44b53941ac19be00fdca4076bf722810609c19e84449dbc51e418afedca21904cd818e643842eedca31905527f86ca43a048b81a9de81d8701edc49d2fc185fcc19b85a7141c01886fc1b81d5c9c187322d1796f773500eda8504198bf83f6a12010f70679369fb12c101ecc48d2ec19b472567328187d061c4cdc1c41cb71fa92c143a43872c0629818e62fa0fe0c193006ea86c43b04182d5920018267b01204b800dc985043f72560167c00ca95205595a742a07b729d24101ea99a8ca818b66fc0fa4b2603f72160157900c8651056807f1756a074603f6a4e017140618cf00c875107b729064100dca65053f0fe00329d80106101e81e883c92a890feda880491eebf722817f017c5f66f200edc450509c9cdbac1873009632206a1b50ec1061b42ea1960124077900edca5043f72a6010feda9805de03a128003f721017b30609dfccf103f710e011a66e60fed868044dc0 0x4196c0018a10b70b500fdca70403f2e94100fecb604187800feda1041871067b478d5ec28df8d5733dcfea4a05fb036e26bc062e02d01b9ae018e200da8730418ad5003f0065f018741e00a07e0362660067a819f9066f9f4f8065904881dc3fae1a0100edb8704c5a2062f83066893d020fe4f8064a989988018b406a001e0600fa819741bc067981eee5710ac1cb8721907b21c86413c18af0a6001a677f0064c81d43dc037219016c2061b41801841887ac182703b6ea12417596a10e816c0181c4187f5f1063fd3b43cc1bc192d06d0fd8658053a06ed862190419751e56e18a8100cc58bc19b9067a019ad38188284800fda84076ff6a281061e43f6e4e010fdb9580498da85cccd063dd38c0254c9814e4064b8196e0ea0604e02803f619013800669870678419b262832a6c6a15f15b019fd062a01c29f710e814dfcda857a418f3092fc3a406260c3994c9d02c1006901a35069a403719141066f019a10fda95805de1d65dc43a04f0659436e54a01b95c43b052cd2d4254c4201063e037194a01683f594a010bb00fda64057cc2e994a01badc86a04182fdbfec6a076ff21a81c65e43b046a818200018b6ebb22c1060a80009532406569cca8195a873a0721cc824100186466e5b6268b87c43b0529418b977b063f418f10af4a70073201061b710e81b86c43b042ab2e1c8241)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10018a4062881ba41340a100fdca50418f30698c4d43905bc1fc1a650fecb98043fb2a601060064d49840372a1010ba643804032a1cc106acc19601280dca768057adc9ce9d4c4e06db81d7b72106410ba74380518d1847a41ae4062f418710043103042fc917c09532080594ea06c10dca658069b210e81eca6419042e98ca01326410a040060a866ac5220fda638045dd49c5d4037a66256a240194c8c10095321055a82e994e010096526042e9d4e016a5067a56f43f698a0162a741a04006d803560067b82e44be56a10e8114183d00dc05a0259482010ae0053202050b81cf69fa12c1061e40062f81a220a3060061062e01ab35bc0e4060f018241c032a1c810648c03b2a1415ae6646fc77a42436a95a842a04196d539163067954ed4dc5841941b8032e99c10ca65280405e20710bc063a8bb0182c7724c400ecb830545ef5bd06063f065a48b54dc4f41ac2e419b9066ad0dd687b61c8641001ae8533065fd6fc1b818e72e9060a41ab800a7541057d16a8192c062f1386ba73a04183f6e752353d065ee1f710e811c3818a08921ae9d68106694197f065c55ed5bd4b7b69c86410985108040214850185ba72a040064a0029d95414f543d53d066bc19b913486ba52a05d4a906c1a52c41b04196687dca5a04006aa5b9bb29d06414eb00ecb85043f29da016b7062adebe1ae90e81 (cond (Nat.blt j 13) 0x41b7cedba6390418bcedba54907b6e9d24186ba53a04384c1b2dcafe4b0479018b05e45e2068e802e1ccc1cb7e43b04197a0c02e9d8010019ea0e44ac0065326056dc1a7b069c43961ad4ca81068ab2d790ec1875c43b04ad025d4ca010018be062e0fbb2dfa92c1065c4017c17a064e81ae306ad8ab01b3d66400cb747045b00372a141062c018aa066a10b01b670096324047ac6f0e0699436e4ca012a45ac1b4b9ca43a04e8418f95ef065f4caf6e3a92c1edca109043fb20e010fec868045c002e10d815283a60f895b832a0419fb06995fac006dac5b8192e069d9bf89d8a801b3163826a381a245c7d36bfb2281065ecdc49ac1b3c00a854104a105849b04fda985f4187e86c753a0418a717d5b72271bdfdca749051d09e0025be41a717313a1dafec7a0418a826c47273a1ba00965340489c6b3b72952411a40fb932806e7294e815a2001b32069ac9d41b2600a74130478ddf09887f8de86800069a49cc1b24060d56ac984788016006480d069a09c81b2362a23c0818345aa2601e10099cd1ff7312631418710af33f061fc3fa90e0100eda4704186b3e11f96ed067cc68861eb06e0ee345bea5710ec123a0e5169068c9d91ab169019ba067a16a06b46b802bf16a16806cb05a407a66eab9dc43a04fcc6b86ac6bc0069809a81afb00ec8750721b90ec16fe061808db71ff92c1 0x4406a8d812b875a41b05e7645fecbea73a041ab3001a2606ce10201af033266e875a43b041be5b21d681349c881ee6f410046a1f90ec135806a89e981832faa1a8100b965105cf07a9526e668002955d54bd3ac02a104c163c0003b2d9417a0cb6e43b042d94ca0195b632a046c81aeb63d1ae1ab6dc0019f806ca8032e1cc1323069dc1a39218adcc68100ba652043e41a8cc498c5c196e1ce8116e873a41b041a21001c81a6c4e476c0782620688019fe06af0991ab0a2dcf18aa106812e300ba622041a70001bea064c401d504c106bb07a80329d1c1490dd395307323d22e17206adc1abf6311a2308ed8d48fc1a670ca7538047dcfea8a05d9419f9067dc02ea11c1dcafe8b07fa10424173262b841a04ae41a6703fa90424172162ba41a072fa9da810698c0069a86f8197e246b04f45d04f371bf92c1dcea86a0419ee06399ac299790ec1dcfea6a04006aec19796a372d7e536d062068dd89418ef067a41a3b06ea1214032e90411e342695ba43a044cc8a45e197290e8106ab05b17f801b5065d59fde067941ba406c729068cdf8588501f3062ff21f90ec107f069a04c17c0029d4d4195ba73a04bc85cc8901aa865ca73a057e459c006eb41a6606ac86c019700f97c3fb212010fec8580419b0788cb72bb22c1067e419b706684032a0c8106dc4fd819a406ddc02a18c4117e060)) (cond (Nat.blt j 15) 0x5ae4afc7b07ac1981a7f065dced43a040b0140066f15b95b0ac47d41b620f606ce8b813881b6e26c068b0aa8500ea43204197560294c141c3806285fa4ecc19b76b306ba41af72246b7060acaf773ea1a810ad0dc64380405680f206cd8af01afe40a24273c061f9f98506b981aec6b4070001b69069e41a77066edc9428c02a10481102dd0420162b741a042841ae806ff4ce80066c52e41869339dbae87b041aa8138566741a80b04accadc0070fc1dc1876069c81a70060e81f1980186607033606a9804b5069ac1e41c2e063c46097410807fa9d064107f06aac1aa307191584abcacd4edd0a81ecb5419041ab50019f207a638101aea012bc1be006ef818a7563a86e43b04aa81c8ab819f0078636cbea43a041ae7001a3a06db01901bb5068b01b38238236181bbb06290182656000ea875042ec1bc03fa9141064f82c43edba419041cd2854bca94a9caa404ae065f99a1806c800070c01c2a068d41b677cd841bbe071888cc1b35231067c42bc1a2776f00cb74507b2dd06410b500cb743072dfa12c11c032d9041063065c818829c9a819366640a900b973104025cc98106bd100dc96280422254a3133706c99d41aff27b6711a81e2001c27068b01b3e58196e3380a6067f8294e06bd9f76600b9751041b2906fe06942802f81a39872a41b0656e1ca8106bed9b41ab11c1ab9661 (cond (Nat.blt j 16) 0x4006a801a24066a81aaa066b06a1bf819a600ecba504decddc2947ec1aef1a55b563a742a0437298e011ad060f46bc6d46a419b90019fe00ec87104f8cf845fc5f87dcdb46940067f0ab81a6e2819a606691be01aa4205f42801c7906be87dc18ba14329d0e0108e8c1b230c193f6af06af4c01bd819a206a881f81c7706be07d418b806ac019a4064e818b263b742a0439c1b2106aec3b418e106f0e500aa81a6a00ca8760772ba1ec10e4062b803b93b5071a803729d413270019f306e9ca9ca941a6512c06bd41aef06b845d03d8e00a74320419e60678019be6ae1294f200ea745050e7b72a06415a45a206a981ab212c2f62e7dc8ea4b041c6e06dbdbec8a819ededba109044b81b761c1a3814223610dc8fe80063ed94ae86c10e006b90006ca48cd0dc50197210e816312ed2f10176e206bf81b263700a34343f4432dcfe86a048bc0067981afe06cb89e81b7c2780e0069f0ea01bae1ae0630718c02e5d04100b7432055d81af80dc9638043fc906d8c1b3f29aac600eba81041aa0cbea84a042b402ea11816a4066f99b81b22732fa10e81781a8197b0019be270084bc18a616606a80cb82b01876001af5066fd5bc3e41b3d6a537f161071e8029504c15702b31f706d90025d884106cdd38c1a7106e8c1ec1bec0698deac19c1b6f26d29ad41af106be4898d8c182d0709819b30a0 0x10dca93805da850fecb88047b0b9818af5b15ab36f3620f42eb06f9c1ba90dc865804ba077647ea00a8723041bf10f72a32fa30798d068940071a0f068b00329d141068e7b29d0241060f802a5d4c107299ee50dcda4b941bb706ec41ba37ad7a77a173feca721907b290424123323406fad8fdcb48d656e9ca8106f885fc1b3806cc09f218a906c12bccb9e43b0436e18a01067ef6ff2a281ca7fe4b040068f01834101810806f4eb079329fa12c1ca7ec4b041a32067f85001b7106bec7f01afd072981ca400ec747041a30067f031b90fecb6804187b3fb57d7b3060f45cccf4cb81b6707d06dedcd41bb333b2632b626473106efcaa8ae89f41b2b149c461c19f342f001afa7a65fc17233c32d06ed81b7a1c0194c84172f06ef41bbb2a8062f47c402ea540106ca0372a560126d3f9ca9e43b076ebf22c1067b50a4006ab81b2a06bd1e801af21f3147a837298a011f4061b49e8fc4e95eac8dc183500e7655042994ca0106cf419bf014e01cb97a07be1e427772a23d330001d2d06aa48073f8e071d81a6f0688c6d0706bbc1aeb00cba850418be170063b94d97c018e806b90cc0258c42013ef3ed3ebedb8419046a81af61a91b795b843a07b298c641062c89b46c86c5ae0ca8cb800729818f11ff0c0066b9c806a87065901a680c694fa018e216a06b901ca5063c07f83fb2a201))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x14a01ec001a6d1ec3bb06fcc18fb5b72ad238065a400759c1ab62291fb36a06ca003b71dc1064ac2e82c9c00dca720403b29d010dca748048e003729d010dca758040369d98127a073a0d00da86504ccc1841a7206d9020699078ca06fa87fcb6605f422f1e5065818f0006edc19ad06fd401d94c4106ef06f818b2570070e0f881b3610322d063c17c8025949013b1070acecddcc1a40061a0a941b6606cc16a06d8193c77a002dd4ca011be6e60629a5f7296815f1228eca52190418766a806cb8006a94332a069a5e8c6e81be1098dd7ac8986f19858cc6dc1937070c49ec006a90371d0e013280699c3658ca013a8076a84070b81be0ec75219065b71d6813a463c3a3069b87893a00072d819e31b1066b5abd8ec1c27eca4209041a6c2f14e60cb9256dd0a811fe1b4001c7f00b985704ad41b7132c53906cd4007706f881c0b0781fc460073bdfd8bfc1a3e33e5e25bc3a037112306fd83062b0406eaa9d710ec1001af61fa43e063801e01887e41b3c06ce06f8a90187e06ea1dd8df0a81dc81c202eb2fb2be06db0ac87007e50f41cec2fc068ec18bf0750feca68041cf7060988a87c43b0436ea1a0100ba864041ba306ee45fb6ffb2a817700679019ea2ac376a65c73b045c8af0ab1dac1bf9001bb8061a15073c5fe1ff002a1d4c125600dca86041c600dca868041b7d068fc1a31 (cond (Nat.blt j 19) 0x49b11c403c1b74073c81ce4065a12daa7710e81072ec18ed4403b710c13f64e400c8753040321c8c100fec45041abd075c81879061d41c2d06ae4fd50c12ad0edfef71f90ec10fedb5804ffc0321ccc13fd071801c383f3327410a05fcc18a9fec4109041ca0071f218b106c137ab5d862a041be6d86e43b04b00e981b663093f10f2276072d8193a4ba266075a41870070f12889bc3fb20a0142b1cedd8ed8d48bcfe4fa85f01c73261071bc64a5062fd09bb71d0241edc7219048e4cc40321c8413f43f3070b8fa5fa818a0bafec8a041c7706efcdc807682670053ea4a9074f01ae706cfc03b729c126e4b2075841cae23e072b0f801dbb06ac81ab0068d0fe54f14898812801bb03ecbafed8a04f8aea3712c156e06ee8a981c28325067d81c72001b6706ba48f08b940fec75804dbc8cc1cf3069b96c8e264070c01aba3fe22e06ea0d0e800feca404dc83949a403fb2d01065a818f8064b81b3e06fd83f659601069e4fa58c41aa9dafec4a053fae9fb12c196da43a043faa1a010fba7680436e9da011fb064ceebfb128106d070f81bfc2bb2f8ca862190419e92f207194006af01d6d1cd8c1ce72383f206d988bc89c369d0e012a65a506ab41a6136d06cb403b29d41364067c80329d8814a3069f5ba59d41c650cd1e63a900dca45048941a747a0067b18981c387a86ac6e61ee239 0x10098326041ceb0f0241da6070d402a19481181daf95a632a05acc36e9960137eedba81904ca4182906d949a76eba12c1001c2f3ff078101c3906552f1c18e3fec721904eec1b41c3e3ed001b693fd076077a81aad063e51890b530e70c036e5481070d818844b00df06cd14a1c90006ab41b670e5063dd1810ac1de8072e41cef4760799cee81d01bb930606cec1b3906ccc187366bec7fa4b041beed9ec76a05f95dca4a0462a4b72ca1b04000a863305a941b81bb36fd23d271062b41be914ac848418a33763bc4a56e57710e8195db72a0519adcb106c1006f41b7d07f061fc19f3001ce406a803801dbd072b81e3c3af06900dcb7004fc3b6dd0641db7ea4b05d061ec1b2706bd41888d4a7ab95b732a04795ed8798c280078dc1cbf3aa074afb6dc864100b7420041c750c032dd0416a46e80708800749c1d2900a8635041ca47cf901ba43f5465dc7ec4b04abc1aff061cc1aed6b6df90ec1546ac406f993d0032e1c411fb06ff402e1cd812202727fa01a06dfc18a9503901c733ea00ca41305fea1b29ce81feca749051cb6fb2a2810eca828043fb656013a500a821304bc9df88c6576e8a810113b606dd81cbe065992d93a003b71cc1063bc1d78061fc187b3a814f990d8a8524b1461070cc1af106afcd8c92109ca6bf426071a538c1c612dff4c0729cd38f3e206f8d2cc1da43e7)) (cond (Nat.blt j 21) 0x403fb2141001eb5074a8ccc988efd96e90e810719c1cb906a941c7b280329d041feca41905b0b70eca768076fb1da8106aa69d3206c12c1ca042dfec841907fb204241b6c843a0418f102db290e810eca43804500feca504322b001bb407ad818ae06b892e878c1ba606e881870063805b87901a079cceb6fa9da81071dc7a0bcc36d8ca0106ff01caab63ca1b04ce86a40077bc2f5d91de9c881dedd3286c132006994b0fdb758043c01abf6e9064100fed9404aa03fa54a0100ca4310418b695eca3a07fb284241002d0180fb01c750a1009652005bd818818a0fec7419040076fc1cae073b12a8b801d2447b073a1222d0748028d2842850e13501cfe1230b107a911074b0ad8fdd04a7301934283741c7207e568d9ec86a0418fb001e232ad078841ba0064ca56ea0a8117b07cedba21904a86196e8ac107094427bedba409047f9cca902c122a0738c8acfd4006db81b6a63a2bb070d8000dba840449c1c343fa06db81b6c67c6380708000728c1e7907484fb0ad41cf9181ce147f470072f47222073d41e11d81d90b43e01db0070f41c3b3c1db83ee2dd8daf440bb31adc1a2f66765a732a041b740a0061b0cd32a104241001db53a628cc8183206db89c8b001db0071fc1e75073f4fa0ac41cf5006521204a991ac1cbc47a072e0025d8c411fc073bc1c91c01c0ac109c02618d81 (cond (Nat.blt j 22) 0x42c8f4ae5b3dbec86a058e01a80074d41cef1a0075a52acaf402ea1881075981cb0252ad2a596e9ce8106965ba83a041d3e0ab2a8dbaec4b042ac4ac1d6d06f8cbad1fd49cc4281073820c6902c1db8e43b058ae0c681036fb29a812c1b419a7001d2a07c899074f85fccf01d68526076813dc1d640ae2a9075f03fd3f43f4cf41f41e92d04b41ef334437114a81c881ca606b901cba1f90c1ce4079fc1c6a06bb01bfe3a90f865b843a047e51981ad2801b2527506d0019b80b2078dc18ba6c006ff41e7e3a5073849b91b81ab56c007aa4db4029d0541edba649049e9195be93f83072f82bbb6ea0241062ac9ad4840074d81ae0071894801af406bbb6faa1a810749d1e14c9c42c1061e8029c40c1228001ea407b9c021905c1074c4306aa44d41e2c078a81af306a841c3d0794fb4f7060c65b6e968173c001bf307b901ef90fe0718c1e747210dba8480464f4081ca65b237737407ab5b804062a83070b01926001bf1079901b31070d41ad4e9d0a814f62436e94e010da6438041abc07aa4006fac4c41e6e074a41ba54ee7b73a80da6528056b36bb21a81065840073c81941d304ee324075a12fc1d2c0762710759039d3943951f03d4be81af606388412a069f9ed01ed6a9cb01e3d0da63280418f6bb1da810018bf06bccbdd3ac3c81c37482001be40c1e6536c072a08d50d41a7c 0x10ee18197e00ec44a82854ca902c11af3b2b6ca53a051074affb295241065e81ab0b6c853a041d3d069945ed3d01ab50759c03be07888885f100073fc1901ae10b82750bc065fc1a69b6c753a04007cc0da0eec1dff0e96328056907f41de642d0dba61804184c5a1065ed69460b1065b4029d4c81072f01a787a00dba43804036e9d01074881c6c0db753805cec007ca41da846300ba54505d9c1cb7064fc6e41a732293c369d4e01074e94dc5fc032104c106394cec02994441072802594420130007c8cceddc9ac82841b741c7fc5077a819b6072c8193a863a41b046cc9a41a6d071fe1a9d4e81531740b04086a532a048b55d41cad01de01a26067f01b20071e01ea56621ae753841b041a670a75328058a9d4681571751840b045c4014c40c1062dc8fcca94428100a6313054062ec00965318042994c60107106a89eb0662a531a040072f81d7e064e259710ec15620753fd4439419f9067bc1b67079e01cff1a177d72d070ecf4e04be00cba6504fb52a436e98a0100a65310596a1ce8146c62a731a05e936a3b12c106bb41c650dba52804192c731840b054a8c428100a852004029cc881528410a0436e8ca0113b062a0000dba640455f2066a0007af0ce9647aa65c43b0420b90e243e475063a90fc1c7e079e438d6d01b92bc0075ad4c01cf107ab01c2b0c1c2106fe5cbc1cb3))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1064a56bc4b4183563397dba5a041d76001df323e062b41b294357e906f8418ab06b941873062dc1fb05f13c1d2922b066c40077c81f23078c07d45d85dc32674245ee5bf371178079a01e2c079901e621e75e51e557c4251651621210e90a9095a4e959b84b019e606ac01df81ea06ba01d7c126001df107c887d03258ca015ec422079996f45d45d81e60078b81e2a17436f0798879578c78d5e899508c58c5803fc39c29c1f2506bf84d41994c4407e841f690da74180429d0420147e47f3ab0a8067881dfa077d1c001ded07dd01afb1323ff0798d7a45c41e2b1f04ae0623ee0819e30a17ef7e36b54f3072dcd8c1da74b9375077fc00c19e05e67e26b4362753a41b0403ea197902e94ca01007532205fa9ef81e244ee16133e076894c6902c13a1097310804007db01deb3a41e85e34c1df13a232a101ef2075fc02e9d88152b4ea075883e0e80480ea5eb36dfa12c1061001de856a074a81ae806ba88075b90ec1ea0079fb73f2a2813a3424532069ec1eea281d3f0ff29042413a877817e7801819a53a8364b7ca53a044dd8add4681201aa12436dcca01001ae300a875504ee9dd071333302ccfcef01d3600b8622041abb26f075a498c1a733fc62b851a061f294e81851a40b041df2327510a0407a837d075909a0688077f76f0de9c1d63093e81d6d06aec68460eb141979001a6a 0x1001db300cba55041af007383b7f2e281077961f6d4e817ae079e3fb710641067fc19a301198196e7aa067073d8187a001dad074c41dab07afc1e3f2713c1b2b00cba530402a1d44100ca85404032ea1c106cdc1de513b6ff22c106cb81de06ecfedc849052b5fe41fe6001a24063a91901ea807ba18942073b08c418419a2001e310688c18e946307a9c2c81e3727c7655e86b14e1143ac1b67001e300a0989ec8cd20890729818ee43806ef08268001e2f0749d1242825078d49e8282b232501ceb7637a16ab6e10db653805885ab84e436994e0107f8040c5338652a10b04cd4026313506bf4298007fccb7f0628166075981db40048c4900078a01e36078b89cc8ac014c80c1144850a04892d401d94841a87520905d4aa06c1076f86b80141e2907ae57d88ec1af507e12d118841d3f0074103041f236ba074d910dba6380419b5001cf806fa01be66a007ecc4ac007cb01bf5074fd7f40077f81d72269426078f01e2407fe888418bc062d91801af006fb1fd070864650f9074d17f10a8a00881fcc1a3f7f9fec4309041cb8db8ec4b05dcc1dab0fed968041afc634001df9075b49910edfbc032e90c1062c81b2e7fa062c01aea061e018bc07ed419ee077f87ec642410fe0d4fe17136e061c819b46bc4a14e906c1068cc2e14ca01079901ab02ac0769838c1af8075c8022d07c9019b3) (cond (Nat.blt j 26) 0x41870077001a750a1b0dc85f41d2307fe01cbd071949c47946ecfbc183b1e7076060fc1ea1067fce858ee10a813ab23f842a10b043fd4dd08281001dbf3e7078e45f400a0941ebe20b313074b828742a107af12999e92c01d81ef443d0076411041a7100a74120402950481319e40299048107a81eb8029040c1176061b5bd41e2906c1be07f0ad0e7066f419bb07a947a10fc99c021040c106e806d41e325bf001d6f10c0749c9e828650ba4108046065d01db8069a01a6a07bb01eb46721c1e7c43f7b07aa07a8b6eb9dac16f14ef0681ba0a0a038c007fec03b6e9410748c8181e770a1a49d858cfa41d2d952a41b0444ff07ba02431069903005ad2e00074a89cd9b01fd9b819e026f0002594c01079c802a5944107ea8187306e8d2d01a3f0a1001cfc064c12b81ba4061897d91b0f8818e6068c80079ac1ff2075841e3b068f41ea942a079c4ad81f21076f41ef1193a436e9d6012a218029d944107de01a7163c06dfc1be51e6077e4183d06dac1aab6a3077ac1c100a0f43852ae5b6e8e817e0072a01a6c66606b66507af819b696dba2a04007fb41a38425075901b383818fe0f3664662001e65074ec1fec076dc1eeb2b0079b41e6b4e30e227d0dba7380549436dd0e0107dc802dd504106ef81ba8fedb549046f99ac1df10778c183506d8c80e1f6e968116a077a01a26101be6 (cond (Nat.blt j 27) 0x13c18fa0a1cd2fc1ea2064d08fc1e78281db206590807cf15ac025d498100985260437254a0107cc41f2d07cac3064fd0c41ac1a7f43e06aac1f27172007320204007ae41f37065850c81d79063d41e7d2bc2cc92dd710ec1063e81d7c233276078d1bc8b0bf07c801eec181cbc06aa01d221ff06bb80076bc1d71063cc1e7b009643404286b40a2b92b0075a0606490723795ba84a041da9064ec1925078cc193d42e075d47110ac1939075f41d7923000eca44049c81e306ee1c2eca901efc96db73a049ac1af1073f499c1ae922206ad403062b52ac075936eb90ec1063fc02594d81075a818ec079d08c41924064801e2e064e10a41d70065b92c41926fecb74905f069cc1a7107bac9b93a49d86881e3f5fd078adba6196d0ec127e07bd89981aec06b9899cab40077d58dc1f3d06f953d5a9c20759c18e90bc063bc063673c06f91a981df407cf1d981afe730141ee007fdca8c9c9cd0186c072b81d7407ca8193e5f5738081e660a08dfc998d9d8063573b7b707fc01d7b00fedb4041df82b6ba8ec4b041e6f53b01a841d640758818227b467e001def074dc1eaf70263107cddcdd3bdd852e41af907bf5cac1c77609f9ecc182167d001d3607ab8aa5306280187c061f81e240965308041e213c8073fc1a7744286e070fc1e350c1e3f22f5ec068cc6e478402e98c81070c81ea2720 0x12f2ea7fc4b04bc81dbc6be001f3767a679223001eee06de188c183000db86404036e1481d9eb86a059d83fb616012ee06bb8182a07df25761ca81001d81c02a8bfc1db62f6076b81b0a006532204194c82016f44ad3e40065324043c418ff063ec18ef070bc1f7b4fa5ff0778c1b3b46f12d7e107acdef579614a906c107ca92814903ec1f6e067c819f8067f01bb232a410a076d790ec107a98bd41bf8730079e03f5ed25b6d4a81b52c41b0400a0901f2106d0672f62ed0769418c1961063ec196359d841e710985328053401d7206b901d3c1ec539468198ec24e4301eb607af9eb1ea01cac06d80afc1ea26392e007ab01cb4001de706b63a00b7430041efa0642f3201db206a881d3eecbfa4b049e5e941ea907acc1d290758cda656e1ce812ab072a047282be001abf06706162818456d5a2065dc365482012a995db73a04007780029d0c0106374bb01abb1e306b06bad5bcfc86069941ee700189c2eb06ae87894bd0f81a879028af075a12e87fa16e90e8156707ad41eb306bed5b41ca10087103047a01e76087fcad08841ca822307a818b40076f489c8d10c4522910007bc81dbc0759001d8c841074c41d2f1fc2272320db643806d93286c1001ee007fc41db86942e32ba075c90064b818e872e07db037259601064bc1e3d009865604ca4192a075e0192006c0ed24197c))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x41bb987ba43a0418f63fa07df803b29041fedca4904cf94a0fa8fd8006cc41f7d63207aec193507f94307bbdacc1933063cc1f65dcaec4b041b323e87386b4001b2f064cc532b0718403ea1d416bc00eca47041f61072c51841b2f27f7352a027127b07ca4006ac81cf607babb6fea2c1001f6633b0b20ac741872061a88a1e9819c1932064b81eb6732081d81db806ca81da223206c6a106852a2e707bf0ca1fc9fb81ba632567f77607bc81cfa001e2f0b10ab7089c192d731064c41eb5079fccb8ce8b077fc1df906ba4b841ef10a2b01e2b1828819bf066f52c1b8b2dfe92c12b1077d9da1d981eb23680fe9658042a028e5b710e8196eca4a041f7b075f41a7506da4a881b35001e28181dfa0ac0a606b90af01eec063a01d6c063c97222064a1cb01e7a329062b83fb5da0133472d3a616006ccc031d0c81069c90e5aac9fc1aae2e2d7eca4a04bf4bfc1ebf95d742a0418e207eb01eaa2710a107d8800a70a14818670b95b207dac7f41923727060fdc330066fc19b1067066bdca5be8e881ef94ac07dfc467407b9c32600739c1cef6f507af4beffb298e41017f8183d68194192172526107f28407aec072632d06ed1a98282d139069b803210c8126606cdc0063f9c888f819ba07c06189dd8cac287f060e0606be01fa66714fa2b707bb18e0be1efb6ffaa281d9ea86a0767a9da81 (cond (Nat.blt j 30) 0x106e8a14ad06c107f943b614a0128007c8c1ba107fb5a88036e90c11b707cd81dcfb5367010262a077f01fea6710799955c18fc67207fd81fe206706fb01be606df920a0b8007df418ff07ecc1ba107efc1dbd076677068fc1ab30b40a0bd9e41ee3ba4dc1b04ea9407fa01ba866f001eff1b43eabaedc4a043b729e010eba768041d22001efb07006de41fe567a1b0068070b49d3fb71024116c772078f0666866a06da99c81fe207ee15821f714e8152d67306bed9c8307ff41ff306dec1be1531c40b04066e22dba5d43b0400a1dc1b7307efc1c73ba7d43b050c889c02a1ccc10a2d81b7307eec2b81af385dc73a0400666edba7dc4b042968078d1990031040c1edafc4b07fb7042410eda768069cb706c1001efe079801e3e078e0196e064a818fe3c1eecfedca1907b73e92c106ad9b900079a7fb6ea241fedba49043fffb6e8641fedba7907b6ff2ac1edbfeab041f270659c196306bad7ac1bed07bad406cfc1fab1c1e35078bc192500fa74507b6fe92c1061c7b6fe9ec186db43a0511271e707be5406cf418fd12d76307b943b6196010bb001f750a1e01b39064f41fed06e9c2a403fb7141067a9d895e12880261898107eec1fb707ed47077fc307bd4d333071a4afa8721904cc41f6a072e9fe81b3807ca1cf93a07ec1fe206cd0006cd41fa163607afc19e757507ee5cfc1fe9 0x5abdffc19bb073c772904241062d81bbe001f6b062e41ee707b9419bd065f43b721a01001f69074ddfdc18b10728403b72901343b6a1a01065841eb77372e476473c0a1e41beb001bec0a0e01ca00a5c438c2a1c0a2e8193e065e81f2200db873041cf9066b56bc19e907ad41ebf07194293207ffdda9d9c1bed00ba86604283c0a0d049c29eadb872190429b90a18c2867007420005007d881d30068c9fc1fc81aa8068e018ac0edc7680771cc824100dca7107fb69d24112e571cec173a0a1bc1be10a095cc9d9cae818a50edca68041c74001c755447be0fb8658043ae19601063841c6107a8457bb060a40071c9d89f943aea1a01061fc186f071bc1c3bebfdcaa05b983fae5601063cc183b079fe19750ec1001fe706ee428250b0075402a01886b690b102c13b106ce8031d8d41441a0186d07e00ed8640552830a19828623cce91baa0b106c1001bb20eb0ed65280418a565dc73a05ee800a5901f3306ec41ffd0a4d01eb30719429360a806d0a284287b00edb84043b6e16010edb868043b6e560107d9c37210e012a70a3bc292500c854104191ab07881de92c1e7572a07cbffb71d241fedc549041e05f5e8c1e6d1428390a0d41abd633865a42b041ffe06f06fd21b71ce81a72c41b041b284696fe54006e941ff16a607c0a4a85079bdc901f2917906bec1f3b064dc032d04c1)) (cond (Nat.blt j 32) 0x106bb40072895884a428fa073a00060841f7307db41a33ed6fa4b044dc4d81bec76d7e41bd0ea7f3071e8292800f0a0d429f40a7f81f7d0ed8438042a230a0c01d2e0af0a6b42c45c429429e10a2b8197200b8754041c7b2b206284b1c1d2707dbc60a4947b01c770a3ddfa1cec28435293700a38fb7f29a810e00e67e0001f6107cf419ebed6fc4b042a83904ad97690e810029f700ca845041f697ea6251b4a87c32b061f690e8152107af41f37a87dc3b04494290000edc870403b721410a08d4940372a00100ca862044e8494036a188100ec864041bb90b4081f3912473a7b11aa0b77e00719c28f501c6696680ec652805ef81c650a3cc007da93a0007da48c4007da8df4007da5bac007f9003b2e8c1001fe200dcba104007f808e0007efd4e0007ef8032e9dc1001fbc32100282500d98530400a4f938400a4e402a614c10029731a500297200986520400a0bc031d9541001fb100cba4504007ebc99000a6fc28800a780031d50410029be00a754504007cad4e8007cb802950d0100292800a97230400a5843b00079ac183400283c16c001fa100cba1504007dfc032e84c10028691ad0029af5e7001e6300542020400a7f5a900066f81d2c0e54ae001f6f0818b71c1d2b06fdc28290029a9101f6e062f01d3c06fd17841d6c7780edca88058a5fed98d1b41bf57fd0a1dc2827 (cond (Nat.blt j 33) 0x10f90ee1ab074f1fabb7f6a28100feda7041d6a40287a074f003b219810a9881fe110186307ed41faf06aac19f12fb7f21a8100db84104812b5bb072ec18340a5a40074d81d700a7bc3cc29f10a1a0287a0a8fc1fbe184072e82968060cd6e87f4036e10c107cf47212a01fab07e86df290e8156a1a95720018281271fb7ea1a81001d310a8e81fb965d843a045ed8fa4b07b63f12c107e901f7a06d5641a356c0019e7066fc1fa307de41b0ea86895ac1d61563719761ce811200110759429e40e80bd0a1c42a3407ecfb73ea2c12ac077881ef207890032e10c10669daaa56e10a81062d8293a5ea072b1fe8007584388286900eba8404c1a31681829f50a1f848019740c18b408193e060074a82e4196e074f83c43c8192c064b83cc19e207dc00062c81a7707dd41fa1067fc182f064fc00a1f019720a7cc1caa072b15e94e594a810a2f43ae54e01069c01dbe076d018fa063b85dc00a0f41d3b0bc0a6e82f85f858c29bc0edb7680460729828f20a8a41fa80b26828600fb07b0fe305072a028ba069b81a2627a47f070aadf714e8186dc53a059803b618a010a49d59c000ba871041d350a6d02e02b42a2407e8d50f60760f90a0ec80a8a82837072843714ca0111ad818a80a4c01aa4065e01d01f78636068805bcb9c1f6a12927477c0a3a91e61cf106c177a0829250a48ccdc1ba3 0x43b658a01070c4007ed0192e776336064c0007ecc1e6db95ca4b041ffa06f90192c774334064b80101ef30aaa07e86fc2a6c0ed0a3d45dc28fd067adddc197507bac1ee7dca74190428be065a019e63c1ec1be20096532040076d02aa51f71bc0a6d81d200a5b04d42a330a2f160a5d829620a4d818fd00b8652041d6b075957bc1cfd0edb6580429aa061d4f0a3c05c819e62c1bbe066e019e213b0c5901968063e81a7407f881fe8ca7ed4b0418e5065ac0076c018f90aa854ec1d780ec86580450638c196debfca8a05d9f29ff52c1241fbbc86d43b0400a9f01fe107ef41a6bda7fc4b07aff6a2810019b20a9a428e6066f02a6d07fa81fe807f901ae206a901aa0ed7fa4b0419a9065df71fe92c1138ebfdc8a0400a2b02a7307fc9a89ac97b9a86db610e810a0cca95bbc1fe307efee3b692816bfb6842410a28e1cb686c1001d7f1200a7f84881ac28a9073ac3c878869df076bc1d651419a913f0f70c1ced0a3fde9cd801dfd078841f7f73b7f2a28106dd028a40779018f472a06ac818f60a5b86e4ce41cb677400781d0758dfc49281d7300eda840469019a613c0fd0a2981dac00db853042bc28a70739c2a6a07fa41d7b2245c4f0032e11c107ed03b6d0e010dbec18ed0a5d41ae9066dc19bd07ef45999effb6906411fb2fc06fb01ce80a5a0000fed85041e30062075d829f5)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x1070feeb71da814418214000a6850a01f65065e4026322844293413007cd02aa10e70a4c82aa707c987cc32857f6692d729d0424133f301ae51829250a5fd7a01f63065dc00a392ebb72281068c41f2d00d0a4b0292e0aa8c8fc61fe7f2a74dc1b052c07f882c292107c9c02c2aa107c8002e9d90146f0a4b42b3c07bf41b750a4a4292b23c075bc3b710e01fedca8905fb52b29c7042c100c810307fb720641076891bc1d7c0a3e9fcc1968061d41f20a6dc43a043b699601edafc8b0402331f80ab85d07bd81f26201f2207c901ce2073a82a261ad1ae1af0a3805804f8032d04410a3d428f132f06bb41c7f06aec1ab30a0a47c4296f00ca103041d620c1d780759029a6060ac182a0a691cca842c10030a6b8296e075981d7c07fd8c07ed09d616e9ce8100adc182826b07fc004d607c941eff0aae88b07c42a6a0b0289517cff29d0641a74c41b069d31c6c16605ea1600a0a01a4c9828e8071d81ab21e80a5981a2a00c7103041d390c2967064e5e841ab94600ed863804193a07ed800a3941fed062cc29a51f6089c1ef41d6d074e4297b062b4007ec1ffc1d72074e00067c5edc28a71e707e071dc28e70028ea07bd819640a1e84d82aaf0a0b81f3009541080470a2941f028e50728c1c752ff1e506a94307cd41beb061d82821629b8dca4a04007eddcfc29b9101a2106abea1d48641 (cond (Nat.blt j 36) 0x41a79069dceacb0706680a6844841b7f06e9d9075a41bb9181bab6a5081ba1103061ac18f30689c19b70abf018e40a2a400aeb0186c073982a32001db306e941b7fa74c80b041868063c019b40638428a61a5f710e81063cdce07e42a2b076a440a8dd9b80076a81a70060f41a720a5f0a841bc2970068069d19f0296406b3a60ab9418340aea0183a063e42e994201060e81da7077d428a30a8d69cb206c1edcf84b059a8197423a009f440a3c028ec0a5801a6e0a4813fedc80904581d07202c100a601c6f0680a5ac2b7a07cec1bb30a59c296927a201848e41ce7ba8dc1b042938068fbfb6106410818313c188293b0abe01f610a2841943064001c70074d819a8066b0013da6d843a06993706c1060c01831006985d02b7307cd01bac16007d9029380a3d930699029720a3e02af507d810071a82b040639c6d83b71d60107e8c28330668c03c5c9f0a5882b7107cc81baa13e07d8829360adbc1da40c28f4441a620a3d82af307cf828e4302abf71d0641352a06cc19a106fa40341c647429600adbc1f3006ea0293e26f5890a4c81a3e64032a04c10850609c1c67074b4197f0668c0741c10b0428bb130edcf87b040131a64c81b045f0182666e0609698f206c1001d7a145a150a4e02b6707ca01ba00ad9429342670aba41f30073a028ba871c10b047993363076c4347e065dc1bbf 0x107dc41c6500fc8750428baebafc8b07b5ff12c1238069d802e82ad075be98b106c10a306a98193f264077ba56e98a810a9ec02e50ad9c99436e60b32aa0a2e0f881c3e0a106a90193d066262077b01e3a0acc42a7a872c41b041974001dec2e30a2a81dee6bc062982a2000a6524041aa707e0a9b41b6b075a4efc0701941dea0af0a6c81eb40a6b82b252e1408077b029fe5c1ef20a1f02b81cae2a1060a82a6e62a851a04206d9418a5709f00542b611be2603bc271075b21d7106c1851c40b069f714e814a143f0ba7328041ee4002b3a0a38cae89fc2a02afe0a6a4284186d1a807d944f829ab07ab46b8c80440300c8535057f428ac3b607089fec1d62381cfc0a998006fc418f6067a400acdc28e00a50a6a0adc2a2006ae819e8063d52a97ec0321cd410a2a4ecc9a01d3f06ffc5841cf965a832a042a62062818aa0c6814bc831c40b04007bfc28029a12b22a4078dc18a20acc828bb2770abd81e418651a007cf44d829a307a946982a3d0fba628043b298a0120bd850c1ab30678418ee4b0ba8fc4b04287e001f0297b2ae7f0fc875390428a007a06ce860029e9632076e40321d54106cba14f106c13a7001db207bd818652a90acac6a08a81dc2976076d029e607ae81d83b698a01a6dc53a041b34074d0e9002a626b0740aba8297506d060e45d01f3112a0aab0a0a5dc5cc2969)) (cond (Nat.blt j 38) 0x419236720eca6580430a3f729b50ec116327f06af0a80000fd845047ebafd8b041abd27d002baf0fb0a7f8cb6ebb1da817c500ed745041b6abaed76a059a41c6fec7fd4b0428f40028f5fed4109044e618b506c1b5c862a040078b429a706bd42ba6068f828f7071dc1a28071c5ee82aad32400dc871041ea60f10a7d050e407ce3721c86410a8fc19b2078b42ab7723078a42a6d065eb72194e4152ebb21a8127006cfc28ed001e280a6881af00ae841a390a3c81c720688c29b00ed0a7c07b0bfcb902abe0aba029a4303ae4ca01666071bc1ea35bd0aacc1e250a9a45078a5bfc19aa068b90065dc6ffaff21a8107a907801b26ebfdc6a0428e7c65d43b04006bac2a37b9c753a041f3207cb81ef00a6f84c800e60acf0297b06b941ae90788429e91e5c8edc7a0403721d4173023900edc86042d88f429b40a7d0297a2a50eba6580450c28e7071b41c656f5074e41dff0aa842a31341f2dfdc41090429b812c002bf90b82ae06df428e1067a01b230aa9c1df90a8f4406e8c6001d41dfa0bf0a78029e22f10b806c0adcc2b71079e89c428fa4418aa3dbc8d06e918d41ce4060e82a7e28ab8ac01d601818ba065c42aa6077e02a3c065a4984036e994106ad4196906dec1e73068803ad94a01baed86a0428bd0a5cc1affebfd86a0400ba0a6f4bb0ac42b380a7ac9a41ab306aac2b6a (cond (Nat.blt j 39) 0x12c506aa41d6909ae8296900807bfa5b720e81345882a65374072f42a0c8201377470077f00372142bf42f20a3842bf22c5802a3f0a98c2bb627c0a4941e7b0a3ec4b82c720a0ec1df3067d0283313f46f064a4cc81bf70a4e4193542506ffc3b698e0177f63a842a042833132064d610b042c142700713c0a8fc8ec2a3d36e3330a8c41b3f06cf42b350accc2a690a7c403b6e5011344721371e8077a04801ca03e60ed9658043069fc1e3177b95ba63a041c7006488192e0a4c8096c843a04db4296c0ec00206ce438c29eb003ac867c0aae89d8259042010a64108049d41a7a07ad09e030a50a10e6ba6dc4b0400ab8829e607ed03a594201069ce5bb712810a4d01cae069c52cc9ec8003901e6912e0a8c48b42ba20ae901c029e307ec41b312c1fad5fe2029e52f00eba6280402a188810ba2fa0a4c41cb1072a418a70abad8aa1c681531089dc1a6d674069b81ac1e681760a9e82a2207dd8007dc7721c4241dc87319042a7757252d069ac00a6f01b2a0aee4296207ea82a2a0fa07db82a76079902881a6aba8ed4b054ac2925c87d43b0400a6e41b270aee01fa70a8bc1e3f0aaac4902a273362fb0abd5f07efd400dc743041a6f0aec41eb80a4a01ca8061f82ae2482ba10a9f02a700a8d02a32009652204ff83d41e3b07aec2ae52018f0081eb906dcd9f0d2a306af400a8882a24 0x166c0a9fc1ce50a6e41d7f3f62b50a0a5ae828750a1dc196662706cb53d92d420a2a52941ee30020739029b8075f8fd4ac829ae073d0ab82a6a4b20a9d81c600abd01ee21ab0a1e80719342b2b06ba41d75064bc800dba82059a436ea0a016677740accc1a3f77807c8402e18d4100c86350429390b290260c82010a4b8292c00a83210429274a0074dc195be42a6506c841af34390153d4181ae2076901f7607db02bf50a9f01d7a6fe072a81c760a6e029a607688287007ac029cc820107bec1cf90d9650804297e0a5f25b6d0e815a1edbfc4b041ab500b1900a5841eb36f90b2a8286d0b0e8ab41da15e853d0658428f10a5c50f440a9b41b79fdc8419049c13802c73079b9edc1ca60a7c97a81eec53a420a0401cd301eb00a4f9bd8286a0b0dd7949d028780a9b8293a0b0a428f60a1c828707b5068912ad2f98c01ab107fd17bd2c80102a610040ad800102b610070ad980202a290070a8a80182aa10050aac80109a000c2b680020ada401690a9b09a14382bfd0829fe0c1aae0a4b81ea42be0a1b0286813b12c0a9802a201b40034cde8cfc5081aad063e492f70af980302bf90a68859c2a6a073b01d6c0a5b1af401660a9a4994b00cb877042bf9062f8296e401f6a072c01d200a0e0ed42c77079e81ea0075901aaa00dd8cec2b3d285902a6513d0ad9ddc490afd8297f3c2a67))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x10aeb0c8000c2b6b00407b7538800c1efd0020b3e803c2ab9080401dd90a3881ea02be0a2a02ae206d882c7f0aaa828b44bf7600d3bc029d4cc12c00754cc0aad828e02bc0ab802c7d0a2c9cf829a60ad902aa2079f82076e0ec41f284ea0a8d80074341b922c2ab507a97fb6d06410a2f8ae82abe0b1ec28b04e10b3b41e7c00ba8140402a104410a9f82b2a0d65328041cf90729c28a70a7853942aa987db43a041e3a0acf3fb6c42411b900ba103040381a4506c0c2aad0a8ec28b72b30aadc2c740a2a5cd428f31e5079d4287d06cdcbe5491bb5ac029e5076bc1af706531080588428f400306506a301901a480b3919e1fa81fab073dc2c2a06bd5ccc28a7076ec1dbd6a406ecc2c660b19028ad0a8dd9b429ed4e82f7a6b843a041aed068dc28f462b2a962a0a2f819a00070800610660671494fa7300a2902c715ff2ae0a2c82aa80c29a25f9875320904ae42a2b07ab58841bb95ff0a2a41aea4e40030657db113e1cb828a20b1bd7f4ab028b00aa982cbf0abf139d3b138c1ff00aa881bae5ca981cbc0b2a40082cf101d063201cfa073d81cea0a6f81da43fb0c1f6a0aec020aa802cbd064ec28a05c287e72c06bc0607be12b4293400188407b9d2a406c3061181ce80a6f01da23f9073b82aa206ef1f8429a00b2ed2a0006007cd41f6966e0aa84059bcceac055e0cabddc82839 (cond (Nat.blt j 42) 0x17a00c2be6067d52b41f380aef82bb80adf17fc2a220a8818981ca0182078a81a6f074b02a3a019d0606f9c8070fc7002d41b9d0b007fd82c7577e07fb02afc06abc1b2506ac41d2a0a8e019f80a3c18901f300a8801ab0075e800b30b406d702bd106ce0e07fd41feb0b1d02afb77d2c20af8c1aae06c901ab0074a42a37067dc28ef62307cbc29ff06abc1d79002ac2c41d5a071702b41b01fea0abe8cc41f340ade06070c1299ec03e893350aee81a7f06f982bb45fb0b29429fe0a7f02a32622071f3697b12c1070ec5d59c002994881dafe86a043f694a01002b9707cbc1fef0b1b9ddc28310c6e8752190428e806f801d600c00ac079945077b57f036594a01075f01bbe0a7d81c700018c19c2902a81feb0b1a9dcc282d07f8518c1b350aef41d3d0709c28e5752841b054f8029d4881075e57e000a7341801a42902af26b57bb06de82caf0aba32e1d4e41073ac2b69082b3f43f0a2842bb906dd5c919bddf81a23001fc294a6b30ab982ca56b10abc02cad6b2077a01aaa76e06a9dda829f000198290bac2b290b2a0206dbc1f77065896c400a270c0a30650abb82cab0dba818041b2653a723101b2d6af142b7b0ad9ddac1f7107dac1f230a4cc2bb132295da72a05c902cf206ba42ba273100a8211041e7f001fc1ca86350a7b01d70001f9aac1de10ad8c29f90a4ce576e9281 0x142c86a732a041efc002e120ed07f0b47a656d7a5069a82be30110ec07e0b37710aaf15b1e901a690af8800f107b07a07d0b60f4079402cfe0b48bfb6a12413b3feda649042b3900dba8604182b00dba7605ac428270acc42b2d32f076ecd066b1ca82bb311bf4d842be90aed41af5060b81fb907eac1af27a007bbc1e710abfd3cc1bbb0ff53b0afdde8427b9078cc2a6342c46c56500b07407fa01db456486da73a04bbc00730e20a60ed242b2e3ad975c43b042cb44ac4a506ddc2bff075cc54a6069a436e14a01533b85c43b041fe3076bd4fe1769ce813eb001c429840a98c2aaf0a3fcaa1ddc2bb506b9cbed4f42b210030e100fedb50400e40e10e00bd0a706c0a306e0bf07e0e506b06da4e28507aa01ea6201e242c2bf40afb018f60af982cad07d9929460dba85804036a150107fe820a3f98c82a2e62b060f81b6e0a2a81c6062e62062a003842f82e81a02fc2f41ec2901a42801ac2ec2f0b95a532a042bf007d882ba6078802ca94a100a853304372a16013250a2d01a83694ca0100da754041e7e0aef81ea0063b82be400a9531042e54ca0106cfc1d6e067fc1b660a2881c246236790b2d42a260a8901becdaeb86a042a3d0728c1c63071e76ffa1a810abe81ae1570662002dc2c02d82e01e9f0760610b206cf0cd85570739580372588165bdc1ff807fb8e3270b1dc2afe)) (cond (Nat.blt j 44) 0x14fd5674650772ff005881f90f81ef94ac060ad6dc283b0039c4d83e83982de00760b4a54841b6307806d981dd0f53ec2c74003983f84ec3e43a45802cad0adf419fc0ae84e9c287706cfc1cbd00a8732041b3806fa82c6e6ac07f81de41b673a906d94013e13807a76c3002ea10c1004d84f03943e82b7d0db843804206ce9d9c2c286687ea0ac88007613a0b4f020adcce84480bd96bc1cc1de56670ada42aad4b6004e44d81d74075c8194012d13513212f0be0bd0f60fa0740f11330bf0e106d0b4813e02d620b59960a7c429ef06551764de9a60036908c15002ea104100ba6410402e9d0416fc0aa8ffb6e1241fedb64907fb6dd24142b0adca1d6d0ec10afccb0f106cc819c032e1d41b87c42b041b2d06ccc1902bfb7bdcb7320905ef42af407cc8500eda640428e7edfcb6a069b71ce810bb06cc1d8c1b320b0e41fab004a44903882c83060f42860072981b3306ed02c3865db73a041fa93f9003802c028684233f70b0e800ac0fb0bf0fd12312006012600edba704d9c03b2d1810a78403b711c100eda44040372908100eda460403ae9081502ce74bf3660acb039418330dba83805b2ba00a8531042b36077b89202003f028429430afbc2be146607d941f7d3f97e50b0b41f2107786169cca81002803bc2cc3e8f0b3892ea196d0ac186dba5a042c2b2f9069d52c9580fe81dbd (cond (Nat.blt j 45) 0x4a2c2c68082aec070b5be81bab06406ea41c4fb5cb1ef42b2607bd81df800834c284a86885e490be17c1e95770b2942a3300a74200436e90a013f50abc42c650a5d41d31170edcf76b04f06db91c01e7a071ebb7ee1a8100fc7450403f21dc1074a57e82bbd0043e2005133070940145e41862005178730004078a000c1e29002078a8016e0fa0b012d13216f0fd0b68970b3842bb50aec500aaf459063bb0a2d428ab076cc3bc2d340aeec1cf10ab94288036a114106ff92b40369904165db43a069f6d0e8137e06da51842c7f07fc4012816916f0ab0f812d2c2abc075a94bc2ab813f0abd12542bb00628c2b06076d01db277b00fca45042abf67b2420b2842c330a5a4ca02ba74701205280b0ec2b357fd003c859c5b42a42af241311de59e82a2e242ab613d0aeb81db00aaf92d818a10b5dd1a41f244b7060dbb7eea281ba7fc4b0400a616416a0ef0a7061f860aacc4e82d74102c7d08efc2a2b0aaec94b3005a43b82942b76142ab2302baa0b5ac1df46760ade12972dff12c15bd0058448028c3c04942b740aad01d625270aac04dc1fe80b0b01df03bc073b82ab85bc85db43a042b7f4680f85200b0cc2b2d7f5004e83f84f03a83ac59480b2c82ba20aba82d6f07a0b4b5494e7ed85dc43a041b6506da090b78c36e90601067fcee02c260aad04129061dc28030adc020b1d82c28 0x1003082b2d003441dfe0035468c1aeb0031a212f06fdc0084fc1ba00020b2d00084b4282500594c17d0bf1a3))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
