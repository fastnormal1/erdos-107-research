import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,true)],[(3567,false),(1691,false)],[(3567,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100238013806e00ba962040540366180101313400b98640404c0365d90101100c97640403c4b802e5d90100d00a97640400e100c87640400bf00c87600400bd00a87640400bb00a87600400b907100987640400b706f00987620403c0365d501002fc0361d401002f402e1d401002ec02a1d501002e402a1d481002dc02a1d401002d41840261d501002cdf00987520400ee00b9655040000006f0402ea508101800987440400e700b964504007c00876460400a600875460400b100c65440400af00a65440400ad00a65420400ab00965440400a900965420400a70076540040100261cd8100000007c100987340400a0006543604007e00654340400af00e87250400ad00e87230400ab00d87250400a900d87230400a700c87250400a500c87230400a300c87210400a100b872504007f00b872304007d00b872104007b00a872504007900a872304007700a87210401c0321894100600b762104010029d884100214006e000000f04021d8901001ac021d884100800c75210401802dd484100400a75210400850018800001fc100875240407c021d484101d00874260406c021d090100600654240405c021cc84100000017c1006541204048021c854101000872130403c028c848100d00532120402c010c840100800872030401c00c840810000002fc100000af040000009f04000023c1 0x10eba9480401a40dba9480401a20cba94804026b0fed8480402690fed64804017c0ba9548040086b802261b209875480402310ec654804022f0dc654804022d0db654804022b0cb65480402290ea65480402270da65480402250ca65480402230ba65480402210d965480401ff0c965480401fd12c09865480401fb1e2087654804022a0fed9380401be17609876380401e81740987538040172098743804013009854380401ef0c654380401ed09654380401eb0c654280401e909654280401ae16609876180401b81640987518040162098741804012009854180401bf0c654180401bd096541804013a09873180400e809863180400f609853180401b506543180401b306542180401e50da32180401e309832180401e109732180401bf09632180401bd09532180401bb06532180401b909432180401b706432180401b505432180401720fe09875080400bc098540804017b0c6540804017909654080400f609873080400b40985308040173065430804017106542080400ae098510804016d065410804017f093210804017d063210804017b0532108040179043210804017400fedc604017200fedc404017000fedc204016e00fedb604016c00fedb404016a00fedb204016800feda404007b00dba9204007900dba9004007700cba9204007500cba9004028032e6141004ec036e5841) (cond (Nat.blt j 3) 0x40166eb75409040164ea75409040162a7543090403a5fe872090403a3ed872090403a1ec8720904037fdc8720904037deb8720904037bdb87209040379cb87209040377ea87209040375da87209040373ca87209040371ba8720904032dea85209040160d765209040162d763209040124a754109040367f872109040365e872109040363d872109040361c87210904033fb87210904033da8721090402f9d8521090402f7c8521090402f5a8521090402f4e7521090402f2a7521090400ec754210904032d0fedcb804032b0fedca80403290fedc980403270fedb980403250feda980402380feba980402360fdba980402340edba980402320fcba980402300ecba9804022e0dcba980402f70fedc880402f50fedb880402f30feda880402f10fedb780402ef0feda780402ed0fedc680402eb0fedb680402e90feda680402e70fed9680402e50fed8680402e30fed7680402770dc87680402750db87680402730cb87680402bb0fed9580402b90fed8580402b70fed7580401e50dc97580402750fe87580402730fd87580402710ec875804026f0dc875804026d0eb875804026b0db87580402690cb87580402670ea87580402650da87580402630ca87580402610ba875804023f1eb0d9875804023d1e90c987580402790fedc480402770fedb480402750fed9480401a80fba9480401a6 (cond (Nat.blt j 4) 0x4a8369d50e41009fae9d50e4101387fb21ca41012ffb721ca41012f7fae1ca41012efb6e1ca41012e7b2e1ca41012df72e1ca41012d7faa1ca41012cfb6a1ca41012c7b2a1ca41012bf72a1ca41012b7eea1ca41012afaea1ca41012a76ea1ca410129f2ea1ca41010dfb7218a4101187b6e14a41010ffaea14a41011f36e594a41011eb2e594a4100d876a594a4100cff2a594a41009a3fa194a410099bb6194a4100993b2194a410098bae194a41009836e194a41008fb2e194a41008f3aa194a41008eb6a194a41008e32a194a41008daea194a41007fb29d50a41007977260ca41008dbf9d8ca41008d3b5d8ca41008cb69d8ca41008cbf9d4ca41008c3b5d4ca41008bbb1d4ca41008b3add4ca41008ab6dd4ca41008a32dd4ca410089ba9d4ca410089369d4ca410088b29d4ca4100882e9d4ca4100baea594ca41007d32194ca41007cae194ca41007c2a194ca41006df9d90ca41006d71d90ca41006cedd90ca41006cbdd50ca41006c39d50ca41006bb5d50ca41006b31d50ca41006aadd50ca41006a29d50ca410069ae9d5064100abea594c64100ab6a590c64100f97fa1c864100f8fb61c864100f87b21c864100eff721c864100ef7ae1c864100eef6e1c864100ee72e1c864100edfaa1c864100ed76a1c864100ecf2a1c864100ec6ea1c8641007fbb71d4241005a3f9d50241 0x1865cb2b0403f4753cb2b0405f9b87ca2b0403e8865ca2b0403ee753ca2b0405f387cba2a0405f187cb42a0405ad85cb42a0405ed87ca42a0405e8965ba2b0403ba865ba2b0403a2754ba2b0405e2963ba2b0403bc753ba2b0405be965b72b0405bfa87b42b0403b6753b42b0405bba87b32b0403aa865a72b04047d963a42b0403ae753a42b0405b3872cb1b0405b1872ca1b04036a754c21b0403a6753c21b0405ab872ba1b040364754b21b0403a0753b21b0405a65a296b321a0405a43ac75b321a0405a1872a71b040370865a21b040337764a21b040336754a21b040372753a21b040577872a21b04057643b96a321a04057437c75a321a04057264a321a04057054a321a040328543721b04056c326547321a04056a435321a040567872ba0b040320754b20b04036c751b20b040561872a20b040336763a10b040336753a10b04042196a210a0403a875a210a0402f2541730b0402f0543720b0402ee541720b040328631720b040328531720b0402e8543710b0402e6547310a0402e3647210a0402e2547210a0402fe537210a040520edcb9690404feedb96590404fcdcb96590402a1edc98390403ebdcb97390404f6dcb96390404f4db965390403bbda965390403b9ca965390402e2ba865390404ecdb964390402a8fe754390402a6ed754390402a4eb754390402a2ea75439040))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x406f596d875a040730b96ca5b040522b86ca5b04072cb96c75b0405f3a96c75b0404fcb86c75b0404fa86cba5a0404f886cb75a0404f686ca75a0406e3bac875a0406e1a9c875a0406bfb6c875a0406bda6c875a0406bb96c875a0406f696ba85a0406f496ba75a0404e686ba75a0406b3a6b875a0406b16ee96b875a0406af5b596a875a04046fd98ea4b0406b8c9d654a0406b6b9d654a0406b4a9d654a0404a075cba4a040465d98eb3b040465c98eb3b040461d98ea3b0404b675da73a040476754cb3b0404ac765ca3b040472754ca3b0406b2b96c73b0404a4865c73b0404aa75cb43a0404a875ca43a0406aa965ba3b0406a8964ba3b040464754ba3b0406a496b873a0406a296ba43a04047c75ba43a040567965a83b040565965a73b04046e865a73b04056196a873a0405e5659873a0405e3649873a0405e1549873a040673d87ec2b040671b87ec2b04066fa87ec2b04043e865ec2b040426754ec2b0403ebd98eb2b040667d87eb2b040665a87eb2b040621d85eb2b040661d87ea2b04063fc87ea2b04063db87ea2b04063ba87ea2b0403f3764ea2b0403f2754ea2b04042e753e42b04063387eca2a04063187eba2a04062fa87dc2b0403fe865dc2b0403fc865db2b040629b87da2b0403f8865da2b0403bf764da2b040623b87d42b04062187da82a0405ffa87cb2b0403ee (cond (Nat.blt j 7) 0x40061a7affb6a81001867cbfedaa04077aecfba9a040778dceba9a0405e7dc9fe8b040060ff2ffb628100183dbafed8a040060ed78727fb6281016f767fb2281016ef67fae281016ef27f6e281016df67f2e281016d767faa28101beee7f6a281016c767f2a28101bdf2e7ae2c1016bf727aa2c101bcf6e7aa2c1016a767b2e2810169f67b2a2810169767aea2810169727aea28101ba72e76a2c101b9ee772a281015ff276ea28101fdf2ffb5e8101fd72bfb5e8101b976e7a9ec101b8f2e769ec101b86e7729e8101fb72ffb5a8101fab6e7a1ac101fa36e79dac101df773a1da8101def6fa1da8101de76ba1da8101ddf67a1da8101efb2e75dac101ef2e7721a8101a8ea7721a8101ee2e76a1a8101edae771da8101ed2e769da8101da72f61da8101d9f2b61da8101d96eb61da8101d8f2761da8101d85eaae761da8101ea2e72a1a8101e9ae729da8101ceeeb21da8101ce5e8ae721da8101cdd9a6a721da8101d86ebe1d681015c2e1b9d6c101cf773a1d68101cef6fa1d68101ce76ba1d68101cdeeba1d68101cd71ba1d68101ccedba1d68101dbae5b716c1018d6a5b716c101daae5b696c101da2e5b5d6c1014eb21b5d6c1014e2e1b5d6c1014da1b6dd681014d21b69d681014d1db69d68101bff2b61d68101bf6eb61d68101beea761d68101be71b61d68101bde9b61d681 0x10ae4ecda854290432e9d6010cba86805dc1cb801d08041ed42109061a9d0281ba7ed4b0406e75e6162076357817c0a241d41eb2ebb5ec106666d10fdc6847ddcd0029d4cc14e2eda5329057ec0061c81c5899fb17897d1bedbace813e0029cc8417725af0965218055f01b1e5f400eda750521a701ae56f84e81b83f2e520100fcb94043f2e56015e50fecb98057b16d17a81b05e05e85f32eb5dac106099bc9b883fb21a010656ab0fc954804dd50a418a970e00dba81058e97a8af849002ea1d810619402a0c8411ee769d681eda732907b69c8641eda7209048f252e9ce8160ea4dad700cf13a9cfdbffb6884241b94da3b040368c94101acc3080194f54bd8c4a01aa401d50c41363d874319053e93b02ea1d20118019789af4d884da87329065721ce8141bbca30df0b01ae8cfd8a72ebb62c110e2c824de806b833d6a83f500eda8505491393b61cca413392c814637701ad4ce9a9549939bb21cca4133795b873a0486e7094310804dcc2594c6014a2da653290596a1ce810e45b43ec019f8a4ab42f6e60fcb8680652e1ce813e501190ec1b85fa8066c6e856b56d5a13a137f37b0f50b90a707b6bc6ba67a4fbdc8732904035d954143b43d52d00752010529003b61d410ed096520804250c820107d42b0fca86804f902ea1ce0194a873a0525fc00186ddcfedba040061af73fb6a81)) (cond (Nat.blt j 9) 0x6a190ca41009f0ea0fdb6e88424103b6dc86412418f11007bb7750f90a50f7070edb7209047063bc3f6e0a0101ce802a195414fe5fa0f501dc18e5bbd9ed9d59c58fc6ec3bc1e81a818ac0cb95480486726600fe6f82a0081a8307f4bc4fe074016ad68daf4494076d7753fa7650629c1a0fe01f42590c6014f5119f448daed8db87329076190ca410f27aa01dc4fd818a56f85be0bc103c5e943810c8384621c8c5c807327ae7703f506291bddd81ed06cc18b5641e43983a47e4f00da872042e56f15f02e83a50b10e0fc8b9256a1ce810eaed8210905dfde84742e42c0bddb65329042f9bf9c985b41ef6e98ca41ed6532905bae5298c6812700b941080402bc6b6302d8d0e76e8076dcba82905c818ea08681eda652906d3698e8101ce9d88f9c1e069418a900da72705cc5e941873062e11f81e01e45d9442a3e43fe2b406907c09641080402594d010af864a21b04ffc32e192010963108042d0c42010ea863a21b052d6d3618e8101ce0ef5ca1df05ec036a1dc106c00da87006e76a168157c3aa53800ea87505eb17b41bdc873da2b04be8bf032e1ce0163bcbfea8a04b83fa88424101c9dfe9bdc5c88c08b92810a06d06c91d1590bf1691d9429489801d484414ed0a91250652108043825b2dd6810fc9608043f2592010098602050a9d8d499bd4348e23c00a7531040626622 (cond (Nat.blt j 10) 0x418342ffc6db85a0419745621f20732f64385e03034746c182385ba43a04371b010428853ba2b071b6dd681061841f36dfa8ac1dbfea7a053883a007be0668c18e16b76bb6e307f00edba70562f62f4065b0196652a06b1ae0fdb858041bcbb43e11c41b0cdc182a0085321050b83e168bb6e90a41c96da5b043f2586010fc96380439802618481009863004ce0cc818275f07f57b927b6e886413f9863ba2b06152e8ac1063060f818367f406f1250e8ea42109072df68ac10cb7408076dfa92c1010f21ae88681065310807b6e88241431a20b0407fe6ad6a16a5063c9f81ec1df91948844dcb6b10eb20193f5839d361de8c9c3f2dd60119610036e1c81698ac4a44e11e44cc4e82590c20169fd54e1b7007b47bc06080192d4f5dcb7219044bc2b929038db00c1234ef01dec18fe06480193200da72204036a08810e0244b53b04c0480399dc407741f77b643b7a6063a1a8cb062b42841a1c94036e9dc11c3fd95d3a98884810e018860ba72080431b9dbae76b04d76d0fc00c9df9158d6972ebf9ec17e9732131019f4036ea1c14e4064b85edba629042a9da32ebfa2c10f65261c6c0076a1ed7ac43177c7f0062f99e419234e9edba729042cb276a1a81edba32904bc03f6dd6013c5bc3f6e52012c947042a5070fdb8680403b6e1414ba5f20f05200fa4600c9430805ef327619281 0x5af57acd1f052b06e0ed062a02d03bae190ca41001866733060b0abc186e4f3060f818b20668018ee063c1f8c03fae9411f26c3a56883e06e1ae803b61cc13fb13f4ef5353b5529245d04f44b56a579d2fc38dc4c00618dcc1f81cd81d803fb6c0100fdcb6041d570e55b657e064f0da03fadd601065e818ac061a018380609803b6ddc14ec2a800ed871046c43c5accfd4ebc4e53a54bd48c5b849d78435a30bd0eddbfea8a044d92e0c540060f1ca55e4d8c18222a50e0061913a46bc1976060d03bd39c3c592e1ce81066a018a752c0f713616b6b04fe3ac7b80df8878c380da3276d92810ee01ec018a5edba829076ebfa2c15b800fe875076eba1ac16a07f7da6e75b046b86b13f47121c4da63a043dc0061e0183a4bf1704ab3ad0965108046a401d440414f9eda710904310c42010fb863a71b0713618e8101fd418717dbe1de019a458e00a765504c065901876060c9fc12df2769da813c03b69cc132b00eba77059d002dd9541c9db76a07b6dcca41fdb72090469539869c1bd6aa192dcec100eba85042ea192011fd43f07e00ca0c80197e56c07d1fc01ec0949badc9c18ff00a7543052898a14b95d3b6950e41061f0183e1f96bd07c369151e590df884b3276e1a8142a017767065ccd9509c18380c65218047140066ec18200c9641804f01d8c196f6e36ff064f418267ee7ec)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1069f401d50841060c01a3c00a7421053a58ed8dd3ccee65972cac10fdca9804eedcb729057cbb72c8241edcb21907b7290a412c6cc3f72160196cba5a0402dd50c152256800ba54704192a064a2906c82c185ca41a040060a8182200dc985049ec98579d8ed7ecc844b46cc3f72e601061cfb72e8a414b90018287b477877606900fecb6041934064c8180eccec56857cd79c193c0a077b0615ef2a76f1731381a6963d00da86205ee8c53456c2832a1460196da85a052066ec18f1062b43190c2015775335d09509c3194c60100d9642055b40214c441060c01db13594e815f597acac155100ea5c9db9c192a577064c9dc57945063a018a457152d0698516373ff062f92062b95a530735713614e814d0d0f001874061c890c0061f4e99b905e1c912d890649d5d0192f76e5e2067f029481c19e4061c418bbba85429059b418f02801d080c1feb420904029d0901da7eb4b040061dce80192156e064a5da16f1af85c81ff1b6a16811726fd00ba8750419f45aa520ba85439071b69d681061df69facac14fffeb2109041a32ba873290589cfbc18aeba8532904187d538098310804186a0ec86c1c4da83a040060d418b1063cc18f57380669418730618c18314f8064c0ad0600edba305fbc18fac9dba7a04999ce99d81801845e8c087b47adbc1af848c6ec07352b15fb0e71ba5ad1bb 0x5054c8281001935069dd50ea0ac1643a82b04032950811a61ef18c5e53b57ed001923069d418e84300a0062bb72bae2c1edca8190418e0064bc1a712bf54c873a0419760fdc54805ce0ec0039d9541dcae76b0418f3652a81b0450cba6480592a1ce8117c1e5435210a056e9f880ba6e75b050c8182066800187f06aac1f9d06e069981934064916e48ed7061191b41801a850bd6797736bf00ba87304c7fe5b60da864804196a6651bf0e4dceb86a05038006a4c187b06a9dd0648019305b5237edca329051a1b06537a07b069841e43f7256015d500ba725054d021b43c18741f12c606595cc06b08a45c445e8340377078064b16c418fc068f81877229cbda86a07b72e8241062f0a5e516e15d8faa1cca415ac94c873a049b89dc193c5e9653ba2b049dc03710722373aa1a81061b03f719201873ba2b059321ce81016a9de818680c01a71e3dcbea8b0478c000fdca4043f72a2010fda86805a900061941a715018fa57f22100ba3210418e90630fdc9480403b72d415e4edcb3290418c19a442b1f3543f71d601edca72904a060d773aea281115b1e9bae9c8641127065a836e9d6016f40018f05750638019345b9573eba2109055907afae9cca41eba7209065329ce8143f23b23c5ad0018eb064bc1a365fcedc7219043f721a015b23b44e2dca2109054f40069d41871443f725a01) (cond (Nat.blt j 14) 0x10fd00ba87704ed804e106cdcd0ed96ca75a043e8da86e400669840ea4bd06cbd2fc1b3506da4b151ec4a83f8b89e85e9caaf73ae9e813a2eba5329043dc484ac44a57a404ba06cb01b644bc06cc81b6623b7294a41477126edcb529040329d40100cb75005fe18d03f71da010a84ed4ef067b01a205e35ab5f11230f70f94e14f7a43b20b040065f12d456f10b80fdca78043c8dc81a614766b000fcb93045067a05a8477976d061fd0c52af6ebb1ec1061e00065e07061e43bdaad0c51cc19e6edc532904031d4cc1003ec1e824ae7226ea061d800fa07973306af819f0066b07063ec6955b5ba5f9c182700da8750403b7294167366700dca7204f26a00ca87106193086c16b80bf001976066983d01cc1b3d341af16b700dca870403f721010bcbafdc8a0438818e0063f81a2f6ec140150c8417a1ca9432905db82b4bc7b71c82410b76616232ef0189019f7066dea531cec12feedc7329061cf70ac10a8edc2109056f00065e97fc1aae06484193806ab03a019dc841a63062ed1a4f9403b721410feca98042dc39003b729c1edcba8905acc32e9da010638bb72a0a41554eb8732904af818ba4243b43b03aeedcb81907b72e0a4107a064a41923652b81b069cee0ac1a65b82b0562819e60669a53294e810a207adcae87b07a1cc82417f654a721a05929c86810cba548048a694ee0ac1 (cond (Nat.blt j 15) 0x1fdcb729054b402dd4cc176afeb53290773fade81001a283640629ffa94c641dcfea7a0404644b8067ac0068b01a3c6a3060f47901ab400182aec65329044a819e8001b76069bc1a73005431404190c4201a95432905bdc37255201068ec61bfb8543290432a152010327aa1681c9eb85a056ee14ec86c11b7001bbc00c96420419eb52c0fec96804196d4c03fb7001060d04a95c01bf1068d459c73b806590d6a6676111404e41a3b6b0ba874290725facec1069e41a233490018f3dcfeb8a04aeb87429042d01a206ab181a760003a1cd41fe8732907fa1d0a416a7067f01a72417320a07fa0c8241068b9bcd4bc3725860167a66aeba320907facc8241063a00064f43ed584697fae8ca411290019f216806e5cc88bb47062a418a5062ad1951b4196116600dcb55043f714a01edcb80904032d4881521b80b040066f01a3206e8419b64419e40682fc4078cdc0021480c136d33406c9c197a066c45841a6b06995fc9fb83fc2e01d37279dac106cfc1b3d543c72b043f724e010fdc828052f90e82cc1e04b84ed1881e772b9d6c1060e7a1d0ca4193ca52a0470781836a1d201064e3b6a082410ab0a700feb850428818b4eba520904006cf818660fb0f5001c42f419350e601fa018a2068f401324e54e306cec1b6f44b4a12f200edcb7044660182d419f906c8949a59728ec16ef23a 0x47bdcbc02a14cc1fdcb329065972cec106bd49a7b294ca414ab96dca5a0419e4001b7106be81c6a06b896f56ec19a77ef00fecb4051f81b691647fa0e20b1466067d16d01c2c5c2c02f43725920100edc97052a1c9019386ea433281aef2f75122633132620a700eb72507fadcca4163023f00ba7330402d084c106afc7c42b01a7f4c1abd07d954a73b06152dcec10d954180767ae1681001a785b106fbd89cfc48e6ea1d0e4106afdcd01aa90a706bfc2cc2bc006d8c1aec070f16bd1f4192d42806ed01ab4065e4a2418791c8e08dcbb189c806ba06c9eb75a0500793c1e01ab5b94310904a0dc9438041a75c9eba4a04284a1e606ad0006cf81ae7068cc1c375aa064a108c014c80c100321000401d4c84122f06aa1adc02a595411eb00ba7500418a51eb06ab10c5c82c1069b41e86fcc5d0828106ab0886e9084241a87eb4b0654e90ac106f0dc95380404282770028c1cb71bdd6c13c5095f0306fc80069a8e881873064d41af2001a23069842801bd283b7194e4106abb71b9d6c1060b88e90900372590100dc65507f714ca410e7c6dc75a04039d50c1dc6fe5b0403f9514162bdc6eb5b0771ba96c1fdc6529055b14b95881bbe37b06ee1df81bf4c6dc85a0403721901fdc52190403214cc133d069bff9084241069cbf7150a4100c8543041aa6068c8753fecba72904193a))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x5aa83654c601ba73109043b25520195ca73a04062b6a16792b3ba8320905eb84a41b79018a4d98010c400167e06ddcac1eb00073c01b7c364063c4006bf5890594183262606591ea0186e067e8183e0669001d4c4417e5ba87319043b4bb99f0406dedfb1fa81b630c96408043be5b2e16810019eb06e89fbc1baa067a58841c7714aa1bc4a9c65ad0689c1a294eb6a9771361ce81161069d01992a80072b17fc1867067cc197d5fd13e067a41ba07ed06ea019e7060ec1831071cc1c75070f41b6806ce81b2606ba81b343018e7ba82109041f772c842412a406c99bb5a9ca8c8e09e49de5b69d6810f20eca8580419fb068841ae45d295a8767aa1681077ba743290436550e0133595ca74a046539821a043b254e01001aeb0728419323e63e7437210a041ca906af03a48b80064c01a2a279071c97eb2b041afa539721a049b01c832a14e010bd001a7706ad57b01c3e0f4066e132019e20aa060812c01b7b1760e33e223223373a23438f06c8c73f1728062d90131084b419f44ba01096dc75a07f7290a415ff6bf62b06bcbf72c8641a43b21b04006afd7981c380ee066c8d00ecba30419bb0a33bb7f94a906dd05bd79c1c3d0bc104a1cbfb29c8641ca7eb2b048989b0edc888ee005e45e2066b9fd894a606dc45b01822070d03a96f01c3a07f066e02802e41ae920494ee25b2a1681 (cond (Nat.blt j 18) 0x41a7353d4fd1b30af0f50dca7580772bad2c177395ca42a041ab00d952080773faa281d9ea75a07a9fed2c1001cf866b06e80394bcc1b6c6691aa064cc18b106fc81a330629c18af068d4187d062cc1a3d77f067a418ad072ed43db94e060ac1b700a82be2f4fecb72907fb2cca414f12ba0da854804ba9c069ba1532cec11590b6d9ec85a044ca152c86c1061cc1b7e073fc98c3719060102572dce81953cb2b05cc6c82c1fecb209040073ad8f8197c09f80706dcc2e0b981c77062901be506898187a062981a32062898f01cae37b1273282e87a66b62e92ea06ac93a09f42910c80198f4197b073c4706d981b260628c1be406894187963b062841a27061bc18a5068c419bb072b41c3b06d901b282b70ba743b21b04ae01a3c3792ad0da8538053949ea54ec86c112b069802f02a6572dd281062001ae1638065d81cec0074213041b60072b49cc1b20061f41bbe067fc1873061ec1a21061fc1a2b066d58d45d81ca7072ac606e801b3e06c8992b1064ba74309042ccac802e9d1c1068d5864af0dc8a9802dd51414be72407c068eb67add68165ae5c06f79d0b5001af9072fd8c8187a06891d9819b0061d18c05c419fc06ecc182006eec19fa072a11c9fb0183e3428c1b3706f06cad2ebfb2c86417212cae003acc9416ba2b6541a364fa63c06c06cf48181b650aa2b92b85c1b31 0x1060f01d7b06efcbc41baf874a32b050b16a41a7913d0726ab06ec002a150c16b2874b32b046b72e1d0a414f2073b86dcc1ce06bb01ab857a20906a98bd8af06921d32cec100197a073b81836075d41bb9062a81a786f24da98b081834401bff06eec6bc6c8006ce0806ad4a0629c1a75066d42a5bc5bfdc941ceb073b526af07495ab52d4b848f32e1cca412ab4251b36a60dba7680403fae1015742bd5a03a77fe06b9803fb2d41ecba32904037259810c198bb59bc5ed2e13d4006cc43065c81ce6060b81d6d06ec418a2069c018a0069b9ba9be0b67e6a8073f85212b8ae8ffda8043a3eba543904006cbc197007390182c075ac1baf062801a6e061f81a6c6f6259f1a901cf657233406ab15e8b96dba5a0659768ec1069a0394400b7321052e0ab42a01a7737ecba5429040060941bf006df06821528cac1eda320904006d959f19f818e6063886f5ec81a70181cbc06691bd0187c4be062a82ecc983bc1bf958182206ddd4a02fea1f2cec106fb01cc0372588117d4f917b06ea41aa27f600feca707fa8c82416aa001c2d06ed81d26679062fc1c200698419f74f2062f41a630699c18e1069b5ea59dc6e01cef0f406eb83cc196132106ef8f00a8743045b83a6a1ee92c12b20074302041be106dfc1b670a3dcb420904bcc3d3ed0842410bf2fba87cb4b04bcc3cc3d01e0be01a79)) (cond (Nat.blt j 20) 0x17260af075f05076f01c2f31bfae9fb12c1cba721905d4f6ec42109053d80076bdaf0295be01d2b06f72035c882ac19c1d78076b0cf4029508410a0db87429061d2e8ac1ed87429072e9d0a4107906bd41b256f542b43b431edb742905a98187276843943b001be2070901c666f9181801c30075ad3f819bf060d5106be7b69082411c1dae1f692c106bc65b6e168143606090ff88070fd1e90c818e242f0086f500b874305b070adbd81d6c071dffae9ca413a86ed060bc029080c1fea420907fae8824142c7fe96db75a04006edc1cdb981cf975bc01e5bb81d60075e150709402d4c841075941ab95bb071c003b6e54106bd0df01c7706a5e206ad81ab20732fb6e212196dc85a040321d0c1401bf31c1af2e94ca41070d938d3b83ae9ce010efda7ec4b06e9f10ac1fec42090402c1bfb0696e4074d83b2ea20106ae41f12e5fdc4070c0d8c02d080c1dc7eb4b04c8c3e1edc0075bc706fddfd3fb2d0a412fc854cb2b07b71d0a410a10af0f40609dbf4ff10c6c82c100407706ac4b9c006e8c1d6906ecdf6b26ba6bc073e819a6062d1bf818b64fc061881aa206a901da106f94bdcd1c1bb506edc1948289eda7429050c96bc1a7f1169cba01ae106bec38170602c18e7cba5439043b41c83b2e9e01001b7f075941baf06eb4900764110401d5044106ecd96f8062b81a7c6b6066801cf4 (cond (Nat.blt j 21) 0x101d8020f02735a906ee9d03fae90a410a706c4b7003e99ac2a1ddc4802f01cac077b41ca0401b6b3bb3b12032e90a01062c003ae914176d06fba7e42b048b372ff92c1ba7fe4b041870dcfba8a041b7d001c79072edc06dd8285db81ec2d41ca5075b8beba42090529be908424137f42e1fa92c1953ba2b04187806eb07b8996572e9281eb7fa4b0436550a0113701406db81e5d981cdda03c42b41c7d076f80372e8c11dcfc18a100a4213072908424147c376b87ca4b04187062c0dcb758072dfa92c101d07a7c087cba4a07b21d0a41eba4219041d084201001de8070887073b01b3d06d841b02f9cc41d640a807589cec1db1077942801c70206d5ce55eea150ca410b40087435072e1d0e41eb87439046072b81c703345ff4ae23c3680ae62b0dba868042b02ad3e0de9bf02b95941b700f35a2228001bfc0660b872b074f8289cd41dab076fc1e81c6a00a532105cc845740aedb87439061d2e8ec10ae06ca92a40076f81cfb6eb0620b4727074e81f9cc42e81d81da7076edcbc1c3830636c47ae950a414524fae9d0a410ab37306c9d18c1b375e172743d43f00db8620432e90e0143f468001c331c1b207403b2e88106fe02b9c841d3407807007181cac1da1076d5ca41d7b077841c76070d150a12311af1e700dc960053f8db8183ceba521906e97ad2c1eb42109053e8006ff57 0x41aa35ad063ec29c1cae075dc1be97bf0ec00a8745041d2b073a43b494f7073a842109053f41f01cd17e1539842a0418ea6a677407d06ef81f1a88c80ed0be372fa92c123f421ba0b058d418ba95cb42a041bfb16d2b41a9072001cb1202981be07ba0ff073bc1d6b06ef01e30394bdec81aa000ca87505a8c18f37b7074b0196f5d3b41e6f0749018e35aceca4209043658c2010fd9638056a01cc0194c08166f063e41967fcba109040079801caa07f075901bb51c3e01ce87b3078a54a1eac18ed4e1079072e9ec4fdccf829c6062dc2d4fb840749969818bd5a50c963080418f60658bb6e84241001cb97b00f5073941a7257c063a81d81c7d07c075981bb84e7d87ea4b05d941baf6732f1060013b13893b419244eb001d770be1307ab6a1078401d202028cfc5dcc372582010dc963804f94193f00986320418b40638baa18ca41feba219043f96dc1a41be82a113b2a2701b7fa908641001c7d07206eb03ac1cbb7a6077f01e307a4077d81804078f15e55e0029484c106aed9b7b2dc86411418818b0001e3006f06ea41dac1267797a13bea854219043c429001084081669ecba219041cef854a21b040078addf01a81d2f06e8019b20af06da91ac1901ca506e91df849c38c1cb3077d01e2820ee41f83b49e02801c1998ebddd818f42e04bb17b2e88241ecba429052ec36e90e01))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1cb8542905bb8007ac81823079d5ff402e9c9c1601ced169074e49f869dfe81824079e85801bf800cba840432ea120150e076cc1c2807091bb81a364fb3c4b90d50d10c01be606af85e002a1ccc14603615f57e9267630061e41d3aeb74329047075a41d27073ac9f6172dd28153c0c8b614e886c142f0036e14e015fae150a412f4004fc1d2f17d7f028197c0cb854804b8819b9073fbb214ca41eb8532904372152012ef001be91781317ed13a074a9fcc1e657f5079ac7e8300eba75044801ab016a2fa2e96742b02775e8179001ea0071f07072f04e01d2826d1767e97f10798dfcc1e6906ef41d740689d284036ea0016e606fb01bb61776284786274315e61bf0d1e46dc1938073e41ced854a73b0400759c7f81af0074e407e70c1ea107a8c5c9fbc1e65074e81cf846cda84209046e10841be86246ba1f306fd00072d04c81d221707e37ed0798c1e777eb077d85d84e83f82e41d7e06fbc1a2127b6e95241ba5e42b0438ccbc2f03901bb70dba838057897b402a14c41079fc1cf24b60dba73804ca16eca802a038ae97f92c106eec1dc1d437214e01063980079c82ac1cec0b1075d81be706fadf8c3c04a81cfa7e5078ed953a7bd063fd3cd3150804d039dab7fb2e8a415fb2dd0a412e9060bc287f72e8a41001cfe20f0ad06f9df844981cf6075c81be3078dd55367b906a9c96ab 0x41d361b0076819b8ebc79c1c711ee73f07bfc1869079a41a7d17afeba109043fc19ae2ec234120075cc9cd680ae40074c01cf21ae075f8566c06cb41c6766d7eb070bc1b3107d074c8186707ae41ef117b1ec7354f7dbeba7a041c6e73c1781e4070b08d45f8ea8eac1c3c2a827d061f0193c076c7f72c8241743b20b04007907be46a81d7a1e8061941ebb0618c183d06116222f075b84077b81c2b070b41a795ba1c1f09731071ac9a878769fb0ac11e317a00a8541041ec1da2074b81d68068ac19e5300072d01d29061881eb8060e9edcba729041c21391b4eb4ee41a714ab1a6075d80372e4017be06080bb0ec8007bb0183f07ad41837ba7ec2b05a6068c1d732b8204ecbe41c81e611e1060d0183c069c96cc36ea1201581b419bf075f01d380db8548041a24067e026104201101d6084a531a072e14ca4116f7211b5070fc007b941deb1bb12306f070905f41d6d2b2060c14cba73290402a5ccc1079b4183658032e9d4106bd4032e9cc13ac07aa8e2ef067d12f8bf5a8802a0c4c1062ae1929cec10db86480457f506bac197300ec8750466e4dbfec7a043f65920113e01bd43fb2e20107293fb08424194dba3a06e8f086c1001820060a01e7e57d060981a3c701ebc104947c81d31cba720904b881e77101cf016c1aa7fd075c01d2e073c88d4a905d10e15903e0a1a3301c2d) (cond (Nat.blt j 25) 0x4e1c1df40610cae419ef06f87b2e84241772001d70074c82f41d72065745076c11075d0c163062a47b81dbe06dbc3c5ab0184fb48941caf77307cf418a7a742109072e884241101db0065f56f4372e1601001d6c204fc185aa07a81dba062941b6b0ed74fa48841cab76f2e706db47e41efb07cbc5c818a307bd41ba7077f01dbe1065383aa063ac18e91631419f7eca2109059d0197acb7ea2b05dac007cbc1d69076ec1df91e7076dde6a568f987f81b6a1f6062881b6466e2fc06280193442f063e836590601074067cdcf59c4007299cd83fae1a01072060f418e37671f6001f2b0759478c1db368187c6a106d881c7c6a2060801c6406ac96071a95acf80885dc8f88187e07bd01f2816b2f81ba4e206190b90206e801db7063d818e242b3a33771f4072f9ab5ba80074981d64071c47881db264187b6a006d841c7b6a17ff0718c1ab1541c6956a3bf442c41d66077981da44c534b00ba10307b72c4241081bad066dcdd01ca7001d230ae0758d6381da1743a21b041d640778911be076b81b3b07cb418772632a7076892a9532e8a815ae0dc5438043fae1601dcfb85a041927b8fea7a059900061cc6e01da83c1b3563f0a7074f0187100ba2150419b6065b8a801cb236b225064919880073e81d38242941d3a34029d4d4100a7431041db8eba430904029d5141743a20b05d0e842c1 (cond (Nat.blt j 26) 0x7723a8ac107680372d9201b65c82b0401cb261066825361ce81d9eb86a041d6400407e8c01c1ea400907dd94900241a6c00b075b40281ee00098546040241d7f0080768001c1db1006076d00141dbf0040788800c1eef00207bc000768c18bc062e81f3207d988841df11a90786bf06e881ba0124072e9b80183e072892633449078941bbe077d419200dc0af1c1f7677c066c81a30fca21090400768418ba07cc01f641ff077bc69c1d9af41b7e072e1af8183c0728106311c1e2306480f062e01aee06df01ba007ca87a878d78b6fb29e81854ba3b04be81db32fb068b13c1aa019b200feca504bb0ef4de40075f418b607cb01f601fb077ac68c1c9ae41b7a072d1ae81838071f0c62d0c1dff06ee01def063e818fc2c1b818b406ba81b786a207c981cbc582a5df81f7000fdb9405dc41a295a26a57794cbedaa40075ec1d3d075cc1c01a03a01f6824d076f4a062c87e41de96b706de01cb26b8060d81c7a06ba01b7a075f41eb206ff01a81a41dbb075fc4917c9c954ba2b057a432550e012bb00b8655046eb276e1681079f81cb6071d367b29e812fe3f130196106b85d066959fc372e1a01dcbfeab040074d41d73087c41de10686af06dc01caa6b0060b81c720600e0075d418aa0788c1bae077d4188ae83f019f0001d34075c87c01de00676ae0633ef7c2fc1d74062a489c1cb1 0x107806efc1b3d06cec1aa746e074c5db5ce819fb074ec4541cf9061d4183106785256b72307d068af63fa9e814380618803f72141001d41c41bc1b81a41b3a074b81aa476a46b737067e01d38070c81e6707c981b3c5b3075d87720066f819e2061c01cf4181da806452d00eba230402e884c153b0a8075b89aa1cf2cac1ecb210904006c06a07006846673207c841b375ae069fdfdc1814f01a31001bc1ac1a41a81b41ce80964218041b330749c1a7d763067cd191cc01eff06cc5bd41b3500fea84041d62142941c81a2042e7373ea2bb00dc766041d67076d323ae9e8153765cba2a041a2b079078001901a419418db741b2e074881a7873e43f72b067b01d2c070981e3b06ec03fb29e01066fc1d763b29e8100ca213041d790f7561cfb0ac100181f064781b277f943a72607bd41b2b5a206eac59c1a730fd06e841e4500eba2205bb96c4280316e3b29e81074ac075b541bfe078cc1ef206c91ba01a70079066067c90881d602af5b7074f19d4977001e06069c6d9614069bc1ef106c9d5f83e41d41a2343672206df41b25073e5cd419e30748c1bfd078c81ca16bb06c8db9c1ba7163072b419a9060ec1cbf4fc1b9381d3fdbeca8a041dc19f2b73ca2b044075c41825d9ec86a046066a1db018620dcb94804050f060d81cba2a536dce81873ca2b061cfa8ac15fb074cdfed92dc8681))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x43a81e6d0e5060401e99e81c81c1f99df1263f75900da725059e81d6f41206cb5cdddf5ec819a512d569cfb0ac1181be65760d99f2a1cca41100069b81a7e7221250a8dbfecaa045f400bf06c77653357d077a8ce42b41de61230b3003942f963c1d6300a421205ac802e99001071077c41def56b663dbaec8b051fcbec821090403fb2141a73c82b05294cbb72bfa2c1001e3e0bc0e00b606b66b76d0fea7680418818003b6e84162e308ea72109041afc726076d018a200ea871041e280779c18f56392402a0848164ba73a07fa084241a73e82b0400b40b7074c81b02e9c860164ba72a041cfc0feb648041879063b41e200147aadbae87b06e9f68ac1073e0c002b42c01e2e73d6d8ec1d2b0652e1203a82dc1a6347300ba871051841db800ca827041fb3062d5de0553e241cf542ecbae87b043fb1920164cba2a040243851c01d3b001e27518d0ae8c2803b72981094e070bf46e074e400a10a30a0941fbc00a7212041cf1073b418af061bd3ac1dbb1002e8c941065139062e81e790dba548053f40a21b80b042e7fb2e0241074c000749403b6e94107b8c0077f01e32078c0281cac962907af81ebc074a41d2107495aec187d061cc1fa10739dbe9cb401d8844177476100a6212041d3d00ba625041df1a65dc2b0425d5bd2f01cf9000372888100eca22052a81f98f80073074072 (cond (Nat.blt j 29) 0x1076942cc1adb901db90bc0bd00da625041ea90fda758041b7577f7e57fa0a185f8c1e01e61078fc1e3d00ba82704036a0941dafcb8a0588438c1e7f2c84241076e59dbae084241a65cb2b069cfacac1a65eb2b056ac3fa992011969d0981f21d9eca6a065369ce8107980007aa01ebe12c0ad0ab0b56b57b706c07b06d67a078241ea007406e7b97ee06b0a09d6101e35078cda9c1981c01c819c1a299720ac14ec381a458c3729da014c012312812207aec1ea51290aa0a87fe7b407806a677075071682c9ac81a41aded9fad3edb6529041e74cbda76a0419bc00db864041bf5581c4195ac01da5063e436e5520106d8802e9d901079e05841bfb5ab25ce0613c12906ff4d06adda064976fb21a81060ac18327eb07bc4182c00ecb67042060b01b7d074d41d2b370077a404a2241e69dcfea6a0400f30ff06fb83876fb29a81074d5106098182d07bb01827ca65329041b780609c00f6079e01eae0fc0a56a571e7a97be06ce76ffa9a81671a65ec2b05cec9074b4182207ba3a994ca410608c1b740608818280be063e818f800ca725041bf10b3346a4007aa43dc3c01e737a2078076066619947062581ff20a06a07ec0637c86a1075d9765e91ee5eb41e610fdb64806d97b0ac10c1dfe06fb15f0490386d9728ac112c0af24694066e66f5d9003996912a81dfb66e001ea30f10eb0ef 0x122c1fb008ac7fc022ab73c82b040228171008b81bf600899ba8022567d008a950ee0ac1008a1a940227543a72b040227070980226070ac0223543a21b04022354a731a040221676008801c3f007f41c60007d9ccae02c1007f41c65007cdccaa02c1007e9528c4281007dc1c6e007d01c6f007d41c70007c81c75007d01c76007cc1c79007c59a801ee678007b3f7258e41007ac1cae00787b720ca41006ffb6e0ca41006f7b6a0ca41006fbfb1cca41006f189801bb4eb006e9dd401b9fea73290401b7062cc01b6eca73290401b46ad006cc99001b2576006c418e2006c018e3006bd88c01ae3e8006b59ac01ac0eb006adbe801b0075a401af075a801ae075ac01ad075b001ac075b401ab075b801ad076bc01a3ba732090401a15fd0068321cc8241005fae1cc8241005f2a1cc8241006841dff0069418af005e82610c60100681fa401a10618c017e133005f5df4017e062d0017b7f8001ea96a1005d0032e59c1001ef300c865504007bc402a19441001ef100f765504007bbd7c8007bb8031d9541001eec6fd001eeb6f8001e7900d984704016b00d954404016900c954404016700b95440401667e2004fc02550c41004d01831004d81823004f15e8013e009641204007bc0fd4007bb42fc007bb9fa400a28948c007bb04e84d04e01eea13307ad84b84c838db8c2ec2e4182f3c1e3b)) (cond (Nat.blt j 31) 0x107ee1e94013b2ab2028ae0679428aa063d594f2cac146113707bd01d36007244d44ec1c2b0600a490292200dca90041f3c066b81fba07c905f84e41c3c07df01c2226216b23200ea725041a81fa507faccd01f390a78c29efdb6ea2b0428210b500eba7305e88196c06dac294b90a965761ce816aa066f828a3074c1da44c400828ec0028e7674008ec5908cc8c419a71a707ecc1efd17722b1321e306807cc45e41da909ce401a607ec81efc1761310a3ec28f929bd0ba41c640af13023a163064f07c434ff201fac07207b1028b107cdbae9cc241065981b652bf2be005d86901fb007be85d04bc193a401bf4081f3477b076b81c7006598af4af801a307ebc1ef900a7210048d84fc19381ed7fb7efa7eba1a0402e884410054f83340dc8648040064cc8c44e87a05f41fa907bcc5b44a029849c5bc21eb2ad33906ffc98c006606f901be223b0fea868043fa1920132f00a9188c027663600a89cf402a10608802a0063840278dc9f76b040276dc9ea6b040274664009cb67b2da81009c05ac026f23b009b8998026dd9ea86a04026bd9ec76a040269d9eb76a040267d9ea76a040265068d00265061f402647f50098c1a65008faa771d681008f01ab6008ec18b3008fd52a1ce81008f81ba2008d85d002351fd008d04c00233873eb2b04023806ec0023067b008be9cf2cac1008b47a00 (cond (Nat.blt j 32) 0x112006ea43a4ba8b9418e120ba05e868994edcac1129001a4a946b81ad72710a9e09d934503c1943fa9d6010a4ed806bb81f7c2c7805ec606ec01b6207ef81c642e907feb6fa9d68194db53a04ba170a18439c1c681721627b52bb4723310e30e22bf07fd0b805f4b9018bc125653c82b054edc86811730018c194a25f27f066b1126b1a81b20a3a028e416307f9c03b69c4106ba01f76dbea76a04283e7a8170106e43c85d05cc19fd643ba2b041d6e07c91ba01ff22bf06df88801c3e00eca23048b0ad01ffb07ca4007cf9c86a02c107fe7b6ea024101b277066905a45bc8dc18f523807cdc1f3507ccdb8c1aeb2ba07dbc1b7906ac4283801a20989dec8e49981f6e07cd01aea013ecdf9de828be0a7fc03a9c8010be0a7a09981afe0170a998523f264642b89cc5f05945ac1f6f241c630a498e89de08d81f81aab2690a7d429fd26307ff41aaf07f9c1f3337c0a0e9dbc28bc0eba648042f190e9cac12630dc6438041b6e23b013161167541c3706c26f1780a4c01fe70a4b8d8829f107cc41c33381f671ab1aa0e423f07da45989a4594f066ef69ba8ac1da7ea2b041c67dcea76a041d4283307e98282b07fd81fb0070b0a060b03ae9da0137a2f707dc772fa8ac11b00c1fe807f99cf06b06e0372992010a67381b40a2c80301c6c071a831032a19201581e237a600a0a5127 0x48906fc1e7828af81e36202a701f20a1f01e7478ba01e2e07db01c7800db8660419733e91660a2a078819bb4e4067d43a81e3336d36c078bc396db29d681fdca72904372a1a01078d09c0fb01e2476f0e50029c7b03b018e61ab0a0dc03aea1c10e40a9903941bee079d82a81abc3e36af0b107fa01bbc060cc00ec07df47f46e01e377e007dc41e7d07ef4581f843901e251bc071f438c187a864b21b0400a30a1a43a81f7b134386d47ec6d8afc7a0283f0a0f4283b281e2176c201fe500cba87041e720e0101a6f7b80a7c0286e07626f079b01dfe06c82eb721a81065a028a8269eca65290400e60f217700c8733045dc9ac283007ee36ffb22811673e10be1261bf001f01f41dfa0a0e00372e1417730a0bc28690a8e41a68060a05cc3d82e0e8c1bb112f001e81ec28340a0d84ac50a180384282811dc828680699c3bc5c372ffa2c10a0b45c802e1ccc16bf1650a80bb1bc001e01b2f0a08c28251280d9431804283c0bd07ee00372e1012ed06ebc1b2b00cb8730429e294ba53a04287a068d41bb316917a0af262264067b87f459419f967c12294a721a04372952010d94108058804bc02ab1b40710c28350b60b40a7fc03a9c9c1001b570a9f1b27527a0ee06f2a91b2554066d9306918b0a581d06bcc7d01fa11cd4080a1a850a0a4282376523a4803aa09c1478071a803b208c1)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x15690b01a47ea1fc003947fc1fe81f707ab829f407f805d47d82aac0a9f828a0201b7413f7084241073cc0371c94113a0a0e01b66072b01f244260a59c706abc28aa003841e791f93f00aaa42a7b1fc0a1f42a2316a22306d946b5ebc1c6b071a47c01def853c21b041a7c067ca52a14e811428a794d863a041abc07a9800be0bd2230a28c28ad12407ed48d45b87c01a01ea51828a107fc41aab06db4507ddc6d01ca706dd41e3b06cec1ea710287912b071fc1aaa0a4f828a507bdeebfb22811eb420077a819ef067b819f1863c21b0400bb0ba0c1fee06aa00372e48106dc41e3706cdc7fc28a906da41f731741f02f51fe06db41ff50a1fc4801fb12311ec0a9f41e6d441af907abc1b3b063fc1ce77a07ac002e02e4287e0ff07ec05a418cbd07f43f41a8ba960a9f01e62501af21c28661851003fa9d41fea7209041e3e1791710f51ed0e806ff81b745306fd002d96d8ddc3a419ff001b6c0a188180cb01841a76002d10846b86896d004028782ee090806a86b83bc1aea06fa869000b1078bc28773cb8c1e3b341aeb0a9d43e01fa91627078c8a479018cbb47d829642c60a1942863069cd700dba8404ca01b64103bc1ae407a9836e50601065d8c9088ffb29ca41066f920b9079e000e1071ec1f7306cbdfa41b3f168065d01e391e42753f1078a5dd03a800ad0a1c83cc1fa4 0x428e01b933aba5c82b04286ddcbe87b05e8432dcc6011bb004a0e0a38028e20a3901b0d909b428b400edc830772bb22c106a8c282206e901ba627e0a0e8283c7c8e4bcc7bb6bb21a8106bc979c29281a00a822d34c1ef27b1af2340c8f07807902b3a653a82b05ea001241231e017e1c28650a942bdcbec7b061f2e0e81831b20b069b2dd68164a831a043c801f2cba65290463800a2cc28b70a8bc2a3d7ccdc9802a2b236281ff707ffc6b08b81d3b07b9580a7c8282f0a0c542e806ac828355bd24690032c84c123c1a4070c0606b9dc1f107d222873c21b05a00dc8710489c507cc8283a1b7407b48bc1ee864a731a05ef90d4907bcba65390478028f92c00f52370a0bc1ebf2270aaf42aaf2640a5e81ab10a5d85181f2f1c8901e237e300dcb7504283630707b9028f7432241e08003d028af22e07fdc8981ebd4028272e00a0b429ea0a0a41d330a88c1fef1a42250aaec2aad0a89c032a18014090a0d0a07b8882610a5dc1aae0a5cc7cc1f34c864329072990ca4107ca90b836e992011fe073ba6c75b041dfc0a3c7fb1c8241daec76a0400ec3272300a29c8981fef1fe07ad4807ffcae16b41d2b240372c9410a0b06fc032ea1410a08cd0a780036a508107ff829f807f901ab526f1f01e20a1e8287806c42c13913b3f306d801bac1770a3ae53694e810da521804bd1ffae97b0ac1) (cond (Nat.blt j 36) 0x4292c26926a334268279070881bfe071c81c2c068e4d84d8c28a60a5e448018682fc072c89905981af8068d418772212a9122231722005c45c81a890a998293d0a29c1b3e2682690a3fc1c2b0ca9050abb829780a5d829740709c1bfb06fa428b31211e62673600f90619c292526a0fa7b823e1a1caeb75a0400b31210ae80b9d4e4286700a5325041c320a8005b85b4198293906ce89941cad0b1149906dc60a4942a620a28c8d43fc44b23a92b262f0a49c764a90322a0710a2bcd2f71610700771e61f0475061a81ba9f2e0e81005ac29233a72b062d0af4b00fd0a4de50e886c106cdc18c98803b721c12601b300dc94204029948c14c9f81ca7071b428f50a8f0287d0a484292318ae36a3acac100ba82305fa5cc6082c10828f80618428a64aa071f87ecdc80164185d01938002a370a1e029929cdf8a9d890a0a2902136301e2e34300588584186f33223a2370a3d41863060f818e31e400584290df0a94ba8037299811331bf0a4e892e60c28f30a0f61cec86c116f0618c1933064c8013e13d0e57b42333365369fa0ac165cb72a041860721b80b04000dcba1044b192a086810788f720842411c01350a38c2a2a0a1ac7c0010c40810ada5ee3b720824122e1cc4241e8731090428e50c2873ba3c82b041c6a1e033e004bc67a694cb73a05cc6e02c1004b0a888ec91eb236233231 (cond (Nat.blt j 37) 0x12752f12f00be003ad7006e06e429702a00a5c82974074fdca82904183b062d06ac2bec0a5ac18ed27207b9402e1cd412ed2e50b91af0b74be006d46d8296d27d0a5bc2971241c418390afa89c01ee32ec2e407fc440a3dc18b20a5a4645fa029b80a6bae994ca411ad65cb83a043952ec2d82d00071a8293e0a5b81cececba82904efc1b2c2203a02a7001fec13d2a907cc0032e19010639428e70a6b838403ae99411801ad0a4ecab0bb8abcbc48cc18b83bb0bf0739c28efdcbe76b0429ab2829af0a6b76badda8118507ae4ae994ee0ac1eb653290418a600eba6704293c0a3801f28006a028670a0fc293b12f0069c2936daeb86a05fb02b6307f87fadc82412b307ac801a3062ec1ce3062c45dc01a2070812c41f20070e801a11a20a898a80b88bc02a220a4ec293d36e066bf6eb9d6c1068ec89829a7062981f418782af0c8c4ac81b3c062ac1eae00ba64204283b3fe072fc1cbd1730a5f0dc01bf50a0dc01300a1d8029c84c137d163005f028829380e012e3b807550c289cc9d07a41c2c070a01c7c0b50a2c0036e50810a6884a5200a9433044fc19a8edba4390460a484de41bef06b881aff0a5d8187122e072dcfe0d9442b006364ba21a04dc76eba0ac10018c8d54c6a02c10722a4002e01e823b02b90a1b03005cc292f06d8029610ac061ac1bf30e007bc40172173282928 0x12a8063f909ccc19f4ae001f9143f84f0c992204d89281dc292c1aa00ca21204037289410a6c87a81d360a3c8db8ca4de04b429380fb1280763e30a300ec8730401f50fa1383223841321460730abac292a0a7ec29f7071b03c030a9e4288bb09a4ba829a2072a8293612b17c00cb2120429a7067a0bb0183a007cc3e02b240a7e4c13013632000c4212040371094100dc947041b82ae60a49429f20719c28e700c7212044b6eb71da810a49cd900318848100dc6250429e60adec48003b1c9c152e27b0e633d943dc2b04b06e9428a507bdcbe0789ff448050a4ac29e600cba65046007a079c3b429a142332c27006c3360a9b02a682e92e53261fc0660aaf828fb0a3f419c29216a9241f650a38dfa80372a14133e2770a784be4be01ba21c3e06e850a7a43881f620a2881ef42f57fadbfec6a0403b299410a78418bacb65329042abe2fc007883903d6996dcac1065b829230029780acec3c418eb063d81864243a02bf50a4889ec390bdc01e01bf3fb3240e50a990af4bf87d1e0a3cdf6a10aad828f52be1712ed2f3189c09a82bec0a2dc28bd0a2d4fb402a08441070c81c360a5c8296e071e81cf80a78418f60fba6480428ff643a81b042cc18331a964cb72a0428801ba0a8fcae4ca42a3b0a5c829742ec06dd86070b81c320a6d429bd073e82063c018e5060f833330afbc1dc28fc))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x4db83bd50acac296c07f82536a0e810afe51c4de9bdc02e9c8c10a4d0eb0d9c7981ffc1771c2bbb0aa8d2d81e2a077f85066d819ae119b46b41fea07f801e720acb42976064a819e153c578a8cb73a05d8aa0f086c1068a80077c41b6537f36006d8c1f3f00c929cec86c10a59c1a24008b81fac46a3736f0347815f0cacc94aa4c8cc8999c4dc29700a5981b3e13bdcbeb2b048f48e01d63008b02b210a5891a0dc5bb8b0a4b0e90cfc29ba063c81921062cc1ff4081972066b8ca4c8019a7008b0a07ed4292b2bc16f1bd4673700e42cbb09d09cc8f8022a22b242aff0a5801fb40afb06f036e8860100ba821045b15b5190db5ba829283a033b2b900a8213042bbd0dc821804032e0841063e818ac07fb420be14b989b89b48e00225063a909c2be8376065a819a62351fbfeba7390402231661b443e3673303360a6f029ba12870c48581334037250014ceac2802af80a70a4dc4e8e2bb6990a411829ae06207580037209c1102b42c42d8036a08c127e33106e902e025630ea3350bd128007f837c58448ccad7344ece3c1f028d0e4d886bc720e9c29ab00dc825049f01ba20a6a029300a93fc007f04204844fcca552c4e4c341e82af20a4c4292f0a6cc29b74373600a3dcdccab0cb8cb42d419312f327632306de0fa04c94fdaf4293dda8ec2b07697b0ac12ee064902a7e1333a0524 (cond (Nat.blt j 40) 0x57887841ff23ac12d067d819ee0829a8072d01cf60a1a802731b707fc4eac4b160720b0dc1b3606fe43e4032e508107299bcc79801b507007fedd3ccb0ea142234ad3b6075ac1cf700dba7304fdc29e60660a6903d81db85312829fe2104f2070c81e3a07fc81ff406ce2536e0e813fd0a9b031e6361a73c21b050d96c801ff06c342bf42cca0e9104ec0fecb68043d56c01af8b83c21b05cc6882c10698802690684a50aae0c98d94d8cd84b9829fb32f4be33b07685d98febb72882410a99451bf1139c026714c88df8a0661f94a33ac07f94cac19ad00cb8330461b43232260a98c1da44e564b831a043ba0c6882c106bc00264263181882c271a71f547f3a807cfc292ddba720904292a06eac1daa0a6a818ea06f9d48c1ce83e90a49829760e80a7d01aee070912de1ce886c136d3333b773e370fdca20904af429ee1ae2312200a8ec2a3d653ca2b041d7d2fe4be3760e8008f88fdd0a4f8ed8dc4bbc2c221a23a647a3a30accdc802974542bf80c1be3066fd69a9cac82c1064ac1d37074e4297f4a50a6cd5942a380a3dc8c8023c441fba6c2b310a5c81fe60b0811e0e85bf891a05a10a5e0293c3b436f1ee1c29be0a6c8036a1481067e01d3500dc862041e6a079b0ddccac192dedb2109041b6324b8e53698e810aaa41d6e00a63130419e457d0a5e402362372f136d17a2c1fb4 0x10cfe42b343ad10ff82b300a3a44b829e30a3b53acfd10fc2ab6077dc53fb3bf0ed0aab10f464640a0dc70a0ed59d1888241c2a00abc2b429ae33f4c3250c6013f70acc8eaf727dd6c13fb0acb428e612b0a78028ea4e83f143c0aacc1df41c2e50c6013f73bd3bb26c067c94a82aa8439dbea86a050fc2832ea8432904283556143cb9ca84a0403b2d9410708802a62a70a50a698cdcee0b0acac28e63f50ac9c1c624e20fb0aa94206fbc192e63307ed019ed3b500a9419fc28fd02b260a40b1a41b6808fec2af43b43a20a38daf802a42a5242b293a60a30b1a01c41a31076e819fb06d9d2d8282e3f30ac9429a433507181f9460c1fb23b307990510036a19010a9f0282b0aa990d802a20a10a688ccced0296e064a5aecab56fc02a107985972dce81067a42a7b009fca8019f607e0b18c1b620a5fccc0ec440ac9028e33a13ee0ac801c3b3f73b21e33e736deb7310905eb41d765f9dceb76a0569429f30a9e09c89d829373ac07eac027c07b0b1812e0f85f189067cc206cfc1975009f09ec5201e8297b3f33ae1bf22d628edcba69054f02aa1fea65290428212b0067a04c82a2d0b0dcbec1a260aba05b1cee88681009e09dd53323ae07668282b0a5dcfbcea829bf0a6b41c6700dca82041ea40a1a8032a1cc1065a01abb07fcc193c073d402740730a5d0fb0e9c2c381b807ff84365)) (cond (Nat.blt j 42) 0x1068cc2ce32b55e94b206c1daeb75a04d9850acd0032206c0610693be18f88ef01a7953417cfeb810904da01de5a52b81b042b3193da52a04074bf8ee8021c40c13b7dcbe81b057c0b00b810304032dc50100eb812047c05cc071858181e2f8069bd4a81a74071f29cae06c12c3902a2f00da7640419f22c80abe42aaa00eb875047dc50a6842aaf0aab41a23eda8219051f8ba019ffa72cb1b050a179cebc02dc40c100bc9538a65a5cbc69cac86c1069fc1a6c0a8a02f7fadc86413320aad46a250f2cac1072aa9cadc6c1edcb719041e22fdcba79041c35069982a792f607dd6a190c6415be3ffa72b10b04e8c00cba4bf40210a002109402109c0210a00210a00202ced0070b3b8020efc01cef4018efc014efc010efc014de40102b790030adf80082cef00ae02d82c7b0a6dcda1c4260acf01c732c2b383b54213120a7e4286d097fc1fe53e60a3c428f51366f00a7ac1b7a00add10b50a6d8d9db071c8fa02c7a2684f23fb077f95dc43e542c07f901d829a00a5f0297e0a5e829fe0a9a01ae1070ed4d41d3c0a7a94afb29c8241077b48b02ab2275220ea7310904af802b4393bc1dfb574068c02c829f50a1a429b33646073fd0ace0ec484220acd01c6f0a3b44c829e7181b3f142ab253265ba73a0596ea0e8106806e0ac80eae1ce882c10a8b0da4dd8f9c1b002b00ae0a6bcd814 (cond (Nat.blt j 43) 0x100280a3650a90ac3642c2a82cfc0a38829e007fc01ae8077a02a785310ac802d280a0a8282006f9852bcfdca109041e7b00a7103053ccff82b3f4772b93235e1edcba1904b9c1ff30aafc036007c07e1850a60a6f02cf806b901de40a9d14b42afc0a7a82d244ea00dcba70418e86205b40a78c2abb0020ad940141ed3b40102841ea40030a006ae00081fc1ca30021803390a9b81d2808007d33807a00dca9204e841df0fdc7219042ced001d41e8cd41ec1f01f8b0a9d9dfc2cf80abb02aee0abc0eec1ceb0a6b81de40a9a09186d54d148429ac0a6c148c1b63525079d03fb29a010fdb93804b88c9a4ee94a812fdeca521905194fc0007707907506b072076182a7110989de82cf30abac99c29b30ab84ed82a6953d261079a4bec2ce70a6ad190accfbc5cba521904dbf6bb1d6810acf8f001981a01c830a9b9ddc2cf00ab901ce30a6981dbc0a9802ae82640a6c02abe0accc2b2f077881be72610b39029a80a99bfb1c86412af00cac1ac1c8ca81c01b819c03b72cc106a81f53b482cef0b3b4ec02ae30aafc1a2f1aa0d0f81a3423b082ab92a4068dc2ce70a984bf5bd1b22b17f0acb0032806932906e069fd4e829a8069802abc0acacac01da00a680006d3283e1281fb10aad42065b82a3f1a1077b4007006532606c06a06306d3e228907ec02ab4edc810904f941a7c537102ab5 0x10021119c011315caa042810054bf0060643a90a50077c1bbb6ea0641006083b81ab10060e506e0b20070ea2e9cb206c10060acf8019a3750056c0372a1810030bc5280030e30a88c00c60021800620e137a061501c3493ba72a041a210dcb93804075e3781c2f4e0be502fc3842d8ddd21fb06fe420a7f42b330acc41a6f5681029ef3be078e41ded0aea050add01eb55f63384ac43343707b181cc070ddc70bc182ecd0b40bd4c2f83802d4dd911fa06fe0187706b97fa9c86410dcb54804ee4cb8cd02ba593db52a042b7007ac57c8cd12a10bd0cc1ded4b206c106e0030b93f50040ac900102bc6edb82190400840a3bc01c2c8db130abf80372e18107ff4b0020a9f80142887a0014b07aa00101dff0030abd00082c75))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v3567, v1691]
      cases h 13 14 15 <;> cases h 6 9 11 <;> decide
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
