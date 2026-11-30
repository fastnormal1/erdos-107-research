import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,false),(837,false)],[(1931,false)],[(2237,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001b03b6d4601004802ea54601001fc2ea14601003f02ea50601001ec2ea1060101a0765418040601d94c601003d02ea48601001cc2ea0860101207652180400720ee0ba98080400ec0ba970804006b0ba85080400690ba84080400670ba83080400650ba82080400e20ba9108040000002f041d944201001f403fb70410030740033000818c0000009f041dc03b72d41001d403b72941001cc03b72541002c41dc032ea501001980372e08100e06400dba840403803ee610100c06000db9840402c036a600100900ca9820401c032a60010027001028002ea61010000000fc107d00ba9820406c03b71d4101900edc730402c0372dc8100900dba7104007300ba97604007100ba97404006f00ba97204007010036e1d41001b800003fc100db87304006b00cb87104006900ba8720401003b7194100000017c100edc6304006514032e5941002280062000008f04032e58c100220079800ba9620402402e9d9c100900c97610401c02a5d8410064c02e1d9410044402e1d8c100000003c1000001f040261d8c100800ba9540402402e1d5c100400ba94604000000cf0402ea51010000003bc100b8747040000006f0402e588c101400932110404801cc8541010007321104038018c854100c006321304028018c8441008005321104018010c84c1004004321104000000bf0400c840c1 0x49c7f10c8641009bfb10c8641009b438e610c8641009afd90c8641009a7990c86410099f950c864100995950c8641007a3fb7182410079bb7298241007a4793b7258241007afb6a58241007a7b2a58241007d08845972e1d8241006f3b7194241006ebb7190241006e3b71cc241006dbb718c241006d3b710c241006cbb7108241006c3b7184241007d06d32e584241006d72a584241006abb7144241006a3b71042410069bb70c424100693b7084241007f7f8c84241007efb4c84241007e41de60c84241007df9cc84241007d7d8c84241007cf98c84241007c794c84241007bd94c84241007b7d0c84241007af90c84241007a710c842410079d90c842410079550c84241004ac3fae6201004a83faa6201004a03f6a6201004983b6a6201004903b2a620100488372a6201004805f03eea6201003f85e83aea6201003883fb6d601003e85d82ea61601005d02ea5d601002f03fb6d201003d05c02ea61201005b82ea5d201005b02ea55201003ac2ea15201003b05a02ea60e01005982ea5ce01005902ea54e010038c2ea14e01005802ea50e01002fc2ea10e01001f81d950e01002f84e82ea60a01004e02ea5ca01002803b6d4a01004d02ea54a01002cc2ea14a01004c02ea50a01002bc2ea10a01004b02ea4ca01002ac2ea0ca01001a81d94ca01002a84982ea60601004902ea5c601) (cond (Nat.blt j 3) 0x40337eda9769040335eca97690403342f4fed87690403322a22fcedc87690403302baeda876904032e2b8eca876904032c2b6dca87690402f4fedc6590402f2edca6590402f52f0edc96590402eefedc6490402ecedca6490402ef2eaedc96490402f1eda96490402fc32926dcb876490402e4edc7549040325269cb875490402e0edc65490402befedc6390402bcedca6390402bf2baedc96390402e1eca96390402ec2f923dcb876390402b4edca5390402b2edc75390402b0edc65390402aefedc4390402acedc74390402aaedc64390402a8edca6290402ab2a6edc96290402ba2e722bcb876290402a2edc65290402a0edc642904027efedc61904027cedca61904027f27aedc96190402a1eda961904027feca96190402aa2b71fbcb87619040272edc6519040270fedc41904026eedca41904026cedc741904026aedc6419040268edc7319040266edc6319040264edc7219040262edc62190402a6266cb9621904026f1e5cb8621904023cedc42190402b523aedc32190402b3131d9832190402b112fc9832190402affe732190402aded732190402ab1b8cb732190402a9ca732190402a7c9732190402a5b9732190402a3fe632190402a1ed6321904027fdc6321904027d22ba96321904027bfe53219040279c953219040277e653219040275fe43219040273ed43219040 0x10078d2c54c9d86c1007852bd0c9d86c100ed10dd9468100ec909d9468100ec12a4c9d946810059d4dd906810059549d906810058d28cc9d90681005c551d8c681005bd49d8c681005b509d8c681011ed0c9946c1011e54c9906c1011dd0c9906c1011d54c98c6c1011cd0c98c6c100da663508281011bcc87182c100d96630c828100d8e63104281011a4c86982c100ade152582c100aee10e582c100ae6106582c100bb6086582c1010fcc86582c100ba60a59028100b9e0a5cc28100abe1258c28100b8e0a58c28100b860a50c28100ac60e54828100a861658428100a961258428100ae60a4c4281007cd50dd82c1007c54c9d82c1007bd0c9d82c1007b5505d82c1007ad4c5d82c1007a50c5d82c10079d485d82c100795085d82c10078cfecc85d82c100c810dd9428100bf8c9d9428100bf0c5d9428100be885d94281002c4c5d90281002bc85d90281002f551d8c281002ed49d8c281002e509d8c281002dd45d8c281002d505d8c281002cc85d8c281003cd51d84281003c54dd84281003bd0dd84281003b549d84281003ad09d84281003a4c9d842810039d45d8428100eccc85942c100ec4c85902c100ebcc85502c100ccbfb729a4100cd4cc3fb725a4100cdccbbb72a5a4100cc0cb3fb71da4100ccbfb69da4100cc0ca3b729da4100cb87b7fae9da4100ce4c93b725da41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6e31d0a81011d6631d0a81011ce63190a81013c6e328ca81013bee324ca81013b6e31cca81011ae631cca81013a6e318ca810119e6318ca81011966310ca810109e15258ac1010ae125d4a81010c60e5d4a8101086165d0a81010b60e550a8100ff6165cca8101086125cca81015961e58ca8100fde1658ca8100fee1258ca8100fe61254ca8100ffe0e54ca8100fbe1650ca81009b551d8ca810109e60b186c1015e6ccb186c1015de8cb186c1015d64cb186c1015cdccb186c1015c50cb186c1013f6a5b146c1013eea5b106c100eee617106c100fd660b106c1013d6a5b0c6c101096631d0681011e2eb18c681013ae5b18c68100ffe631c868100ff663108681014ee4ca986c1014e60ca986c1014ddcca986c1014d54ca986c1014cd0ca986c1014c4ca99068100dfe152586c100df614e586c100e8610e586c100de614a586c100df610a586c101494e8e0ca586c10148dcca586c1014854ca586c1013fd0ca586c100ea60a5d468100e9e0a59468100da6165d068100e8e0a5d068100e860a590681013ccca59068100df60a550681013bcca55068100cf6165cc68100d86125cc68100dd60a5cc68100cde1658c68100cee1258c68100dbe0a58c68100cde1254c68100dae0a54c68100da60a50c68100cae165c868100cbe125c868100c9e165886810079d50dd86c100795509d86c1 0x406a6dc9e63b0406a4dc7e63b0406a2dc4e63b0406a0dc6e53b04067edcae43b04067cdc9e43b04067adc7e43b040678dc6e43b04062eb97dc3b0406ab987dc3b040563984dc3b0406a7987d43b040665b8dca3a040663b8dc73a040661b8da73a040620b9d753a04063db8d753a0405f8badc43a040639b8dc43a0405f0ba7c63b040664b97c63b04067f5e3b87c63b0405e1b85c63b040523985c63b0405beb75c63b0405bbb84c63b040523984c63b0405b8b74c63b0406715b5b87c53b04066f5b3b87c43b040661987c43b0405afb8ca73a0405adb8c973a0404fd98c753a0404fb98c653a0405a7b8ca43a0405a5b8c743a0404f598c743a0405a1b8c643a0404f198c643a0404e1854963b0404e5849753a0404e3849653a0404bb859743a040625879643a0404b7859643a0405eadc7e32b0405e8dc6e32b0405e6dc4e32b0402e9b4dc82a0405b9b8da72a0405b7b8d752a0405b5b8d742a0405b3b8d542a0404e198d542a0404bf98dc32a0404bd98d432a0405f753bb87c62b04047d985c62b040537b84c62b04047f984c62b0405b5a96c42b040475985c42b0405eb52fb87c32b040566a87c32b0405bb987c32b0405aba96c32b040527b85c32b040469985c32b040524b75c32b04046b984c32b0404ffb8ca72a04047d98c752a04047b98c652a0404f9b8c942a0404f7) (cond (Nat.blt j 7) 0x407fd761b8ca97a0404f72bf9ac101eef727f9ac101ee371ff9ac101ee99dee9ff9ac101f96e5ff9ac101f91fc6e1ff9ac10041c03b298410037a70027a801ef9faddfee1f71ac101ef1fa5cb6e1f29ac101e93b73d96c10199eebfb568101996ebfb16810198eebf9d68101986ebf5d68101deb72b996c101de3727996c101ddb71f996c101daee372968101da6e372568101d9ee36a568101c9ae771d68101d8ee371d68101d86e369d68101cfee365d68101bdae9f196c101daae5f196c101e95ba6e1f196c101b9ee329d68101b96e325d68101df1dfe1eea568101cebb73d92c1017f6ebf5d28101cdb71bb52c101cd372b992c101ccb727992c101cc371f992c101cbb71f952c101cb371b952c101d8661f712c101bfee17592c101bf6e372928101beee37252810109ed772128101ae2e771d28101bd6e371d28101bcee369d28101bc6e365d28101ac2e771528101bb6e365528101aa2eb5d528101aaae75d528101b9ee35d5281016fe635d5281019f2e9f192c101bc2e5f192c101cad9bee1f192c101bf661f192c1019aee17192c1016b6617192c1019a2dd7192c101c85996e1f152c10198ee329d28101986e325d281018fee3295281018f6e31d528101696631d52810198aeb195281018dee3195281015fe6319528101ab3b73d8ec101aab71bb4ec101aa372b98ec1 (cond (Nat.blt j 8) 0x10a04680a153c7220a21fa003a5e9c1caa3190e81a85c64b04c8d400dc63505ae19a98a07b98d00190c0c1087430804b0a35246f60854218042842e9c86017a2368974c32b069d30cac100a7426056dda739a4c652a06a5f196c12e9521630b0425d48601002e8b90ba0a07146043e0ba7428041be9d314ec1280314c8c17775af0fd1b10875428055098c6c1002c82d1d2fc22a2246360084326040214c9814821084201068210e579c3dc6ad9bc21d50e01a75c64b041942e9d4e01752c61b04ffda94214c8201432610b0400aa084320804a2c884d0fb74280402e9d1810fb754804ff9d0b186c10ba4328047d96e99f293194e810e9532610b049001fc284ba588d3c5af5ac59b421d0ca010854328043948969d318ec1754d63b05ac43fa9d2010ba75480421d4ca01a75e63b04056a53a07800dc645059956d55fd5d43cc1d9042013f607642080401d90c01076430805062f6730ba7328059a0021d0d016656fda73c41b049b94e021cc42010b51f5531640b0421d4c601a75c43b042e9d4a013e9085210805a892f05e9d718ca81014e94a81a16d89b18e96a85e01d8c4201669972c31b0421c8420167d076432805588490a8021d08601421630b0406adbafed7a0406abbafec7a0406a9bafdc7a04006096e3f71e810018237b7b8dca7a04006085ed6e3725e8101ffdecee36a5e81 0x100fe645052e44ac3ac01346a47f26dd0fc06d06e141bdc999d9a881c0d881c430a407b4ba0f8a8c742a058bc06241326740ec06d6a023a6b672464db83f1a0fa0f17640700f07f23b807262a531630b0489541770e50666270f50196a07ee0695c3e0de0a98a801f81fc253876c7603740b2234703d01842c07a8012f58ddcdad707f0e6244943cff99086416ae1a62323682ba3724a6ed7421905285a8d98c03f5d08117c0aea54d73b04897997dd2c10a713ca4c753a047f75d798ec1478134180389dc3f7296010ee180329d44144aa47e402e9d5014764740790ba54280695318ec10a44fe6bc2ae17a004848158dc7eca9c59c9c43ad107307206c6bfe654219042844ca5d318ec1283ee5d2013004a547507e0650a0003f03fb6620166b7b9060c03f7262010e40fdca48043f72a2010e0762061943fb5d6010b70fdc748043f71d601301f8d38f00fb97404926a2640740620630640ab10227a62a47c46c075701dc026900c6535044e07b04d84003c429c1901dc19518dd5318ec16e8065072066003bc1869d718ec10975438041d1aac1941b81b01c1b955069003b0ca076be67062e1f463a2094c2ad4b1bf8a0aa2deb0dc8d397901c8f130a75c32b0504405ac0ea1ac1686b86285f25e816613c07546a0760780a76a667a6ea0796e06be77622207b2e85b207c13027007d07e07f)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1502804e03f40173635062a01e81e418a607c13b1420fd6b10fe77342d42b061a4183d541e135c6001e1b8818300629c1e418a507b108c82ac8e1fc01dc20613018c5019d45c418a4062981e08ddfbc1d81e81ddb84182f0aa23113b0fed978041e04e1ee83fb6960139ad4d94498400fdc74041e41e84c9f31ac01ec64f20a697d752a04067016c062841ccb6b23621233660bc3601282323a80750726bc060a82948b03f724a010666af00c9721043ee5ca011c413f70784e8cbd53bd3852f5aad9fc3acec4df41a1ba4526d17b3ad23d6bd4b9337067d54e73b045b8006e56f58eacebc9adddc066a16606d3a206115ab0d80cf02d83f4413c646f8e80bc93b12f92e9aa19f03a0eb8de8195b9bf99486411772394b5754e63b041885b8066716306a076210805aa0ce03e4cf02c81a84a9c0770058058588c031d90010ea159f99a18f98f13803b03f43c0e91cd8626e33e7782c3dcc4be136243a4013e62113f0681272211bd11cb59f599d8f46ed2fc3ac3b43f1cd5ccdbeccf4af5fac56271a52e500875440460e50f320e996c03d52f03d07122622004f18bd7fc4f4190198494a0e700ec64305ca99e99918e86e12f03a03a43a83e5cc83b1cc1be0ce821cc82017e7623542640b04680b802954c9902c10e00ee0ce856ac3c12dc3bea31d4a810fc5fc004dd9e499ddbff90c82410ed 0x163c01af55bc039d900100e643504039d0d41107c03ac03f98d41e6fdc4a045992f1ff0ee001f500b9744042e5cc201642e50ca017e27fe63ea94c73b04585fa418a9942c61b0402676eb7a917000ab818380659c1965062c8187e061a00325c4410a400c9741041b40371d1416c06bc1ea2b006e3aa5f14ec1009743405ee9ca84c9b9068818a84a66e00b862612c097531804215042016bc5682ba007941c8aac3b9cd418a30fe2a51ad060bc3f71c6010fdc728043bee7f71e811a6063483f710a010fdc438048061c1f0640b97438054cc584472d00c7321044a97c63b05ebdbfd7f449001bc0f72f21c3b44d02e5cca010b97548057983f9e980141833ca97219058066adc982e5cc601a97dc3b0402756418377310dc8c0310c8411350f40b616d006ce5d370ec12e61330784641287aa01ad46c5ec421d04201241bdbd8ea8481bf0031d08410b97428072a5d0641974c61b0418a8060f0182e7a47280cdf0b800310c80107112101be058e5f0c82810ab0ff12a01f90010840413790874208054e003710dc100dc42705bc9ea0390031c84417fd0b9721806a5f0cac1006809989805a1fa8031d04415370b9741806a5f192c1060b5fc65cb106c100d97510420fb189e4013600421000509c8428100874240401760f677e0b1974d32b044b8017463607d13c0fe6b20ff77442e061a96) (cond (Nat.blt j 12) 0x4fdc1a661f1060d5e94b8decd79c18234654ab063ccdd5cbd7061fcab581fe72b5e547901ca0998032a5c4100dc9740419bb063d018e6062f818b87727667327226fc5645621f3064880329cc413677cdc5ec519440c8805f0187b7a11ff729641a04026173f073321009814f818fe00ca74106a31d0e811a6749653a05d0a586c1749632a05ccc0318c8c1061a8a8015084201754962b046f84d05ac9a86fdf9006f92376bb13e4110d8fd1ed33657a5061bc7d1cd420142f6062c01a01ac07392356b913c00dc971043cdde90a10b90a87c018ee1a41eb778ed972190418e318efcab4aac031d09c111fb1fb8f8818be06081dc1be8019500c15af277087540805189bd006f122f2481361ec0a572d34072022e2071351bb5a272c311e1df0031cc801a84dc3b0471a43d9e1b0609097418e4008ac193e134061d4186d065803fb656010bb1301f41310fdc918042fc3f7252010fdc95805ddc18e50b50b42e71600636993b357b47115dd4cf403710d4100dc735045cc5f48469518b59c6a5370ec11747fc062f150088cba4b8d53af5771a543d0a743f5b943168912e7f992811fa441a0e62a66ea94e73b045c5fe418b948022042a42e46a146dc5c16995e1d89cd91a255318ec143377f0bb325323231b9fdc4a04bc8d56e3802550881062d401fc62446032019df018224643ba7ee4e0 0x5c8c9a007722b026d7be76e7345ae46a105065b875b01e9176061f9fb99d8ca59028106e066cd026b3bb0639c02ae2721ba1b9743b1eb0db947bc77c7667325ac00c9722040325cc81200325d481065a56ace3f70087326045c0a266729651a05efcbbea3194e810c8a418625ac2fea8c943a04072a00c974205e9decc18692281ed06a06d06e22b1b822c532960b07994c824174c953a04ac800619598d9941977a8c932a06a318ca813a1062bc027e33e061c018227e066a4f8064729631a0419a123b239a8c642a048ec027b77933b23f1a712e2651a24b73611021b6061b46c1fa5aec8e83e88e43ec6ec18f5009e9de0d8018b61fc33a1fa1ab0fd754804077c27877617f33e7ea23c1a41377be46e22f100210c8c15ff627008543605eb1ee0af0dc069818341e81e701de49d44d1eec5f1dcccd48e47d837b700c6327046ec07772732710fdc738048d88e05e44c5ee11b070ddc0cc87cd1a08a4788ce08f05f92e85c85d1fd02c418eca97d63b042dc02705207ea061a212e9ce816bb1e701dc89b85a45d83f728e01176235062dc86f15c5d019819c19aa19dacd32d3330a24a73f91271705e112c12b1ef7b32634674630fb8428046f088d7c9791eb9e892d0f881b9281fb0790bf84a0dc003b6554127d4afd54e63b04cf9ad96e81862a8d542a053c4193f01ca89a01d90c601224)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x10b854180551cc42817266aafe63109042e10420142a84c731a04032406088f925d298ac106900a97450472e02a3173942a61b04193d062ee506982c137682c941a054d4601ea9fc03f720a012aa2960722d1fe5d2986c10ab72467c3402e0c901342e084201360b1d068137101e90be9fa83f720e01064e418003f729017a877006089ec81a3b00ca83204b8d6fc7f1de492a297a643a04d0c97328051d5aea97419059c83ee0ca010b8320804c9d042812e9fe641090402ef2ed77f068c87d1dc5d9caedee5faceb421f80694d426e0629c07782ee069f0bb1df81a311f37707a200a965305d94ae5eddfdc3f7216010fdc848042a4e0c97438061725d2813b563b0b84328061325ce8147ba97e63b05ef0ca8784ca53a056c49abaa5d4e410c9754804cac3ee152010b8542804ae5594183f00af9ed8c91cf80329d5812eb7b3061a49900974a63b06a5f992c10c743280418730018fc1dd99cf83f6a0e01064c4a95cc49fc7801ac6fc6c8408a73b07201cc06f89f8a800325d0c10756c07762b47e473a064d96d16c8196477427146e1ed2c5e818a27f2181cc1970270da9e43b0418eb01dd0ac4ac818f4067943fb6a201063ec9e46e86e429c1903bc1809d4423f06b26e06ac021b846123b176061fdfbccb418a57fd631061b50bd2bc5dc193d7792f743763b23826617b2674f962f 0x5db802e610411be061ec1dc182f06376f06184ca73a059e9cc6982c144192d0a706562962b006532305bb025d086010ca74280402e10901330741a60b042bc500b8545054e42e148601215430a04006090c9840ca751804fac01d5044107a00e8c186d0658dd5298ec1753a60b04ba90854c2c1001821c97e63b0725398ec15f30dc9428053429731a04006aa0de81b2806090182e0ae0619018018a455fc8d981a0da0193a067a00372d481067b40372d0810dc974804325d06010c9742806d725d2814600b54328042b148d9a549c372152014996382c1ac37210601007410304010c4081971a60b04682c971a04346d5ab84c932a041c437700018e90635e76ef0b842180407f31466a720184006bd8d99fca5ce982c168d00a961305a8818a64b02cbd8372086010fec82805499c218730a0721398ec118463c01fac1b41eed325ce817660dc84280402d0c9010b42108058dc006ba8ce802a58cc1677061ed294183137f00a973504d6202ea931a60b05143957782c931a061324c681703fb21201065a321798ec12ba0b8532804837c01ef4cb4ccc1ae133155b0690686803fb290100feca60403fa99417be00fdca2041a7265e9c18ef060e4182d7f97e97e32342fb5f70637b140a0a90660673fb2386a10680694e3973a61b04182406f37206a5fa2b3975a63b041acdd42e150201) (cond (Nat.blt j 16) 0x53b929905124402a5cdc1063e5ba519c3724ca0100ec93504c67b07474a632a04e941d0029d4c41063c53b55298ca8136718409381190df81f4013d00b8524056b0484195ce83d003fb06ea418e50e1066ec010840c10710754bc5aa0730740003b18c4107cc9e632a058edced00fc3803f60648018744e000a743505afc19b5743a60b05d0e986c100a74330418a674a653a04187347300ec97505d88ef818ba065bb1d398ec107200e6535041ca9d398ec14756613f9731dcfea7a053b8ff12e98b12f002950dc10f0067dc8650c281ea5f63b0437248601c9ea52a05486982c17d2a10b0d9819403e35bb661064a41bba001af23e406dc9cd818ae0aa063b81862068c81b01a3806d0c1ed980196206763a7ea6ae0a8b4ca73a042980068e0f881b70061b0f8018ac0a8734402edbf8192252c061d83d83ed5d818b8487bc1864063b01f419a206181af02902e10820149aac8742a61b041828b5ca74a0419b506d56f0cdbe5cf186c122242057072e0ca002d4f7c03ba063f0fc14a108866fc1f25798ec10b300ee81b683b806290281bd818fa061b83b95b818b0063901d5ac0197a060e01aeb3c8afb69d0e413fb52156b6ef7292c150c420156810fd1491d4e986c108531080400f50a2425310a05aa00068a4ecc1b613b1060f418670e70ec567062a4fdc18bd06e6a9065cc02a580c1 (cond (Nat.blt j 17) 0x4192b469139063a419252904266250c1a370669d39771bf92c177673a0689019f606bd15c819302386a64ae16f062f0fbc4dc34b0001b7646906fdc1939064a5090fd01973124765063f45f418e14350639dc0648c1a295f517816d1d2bdd6990e81152b0fb4316d09490f30848edc046706dd018e569c0689ca9d2a5dc5dac2f9f001aa2062e0ed5d52982c1011881978064a9da81aee16906a8000648c1bf1064cdcfd7bc59c5c8fb9800a9643057f0ff41c2212f060e8ecc46401950cc1069f5c20599a2a176500b975304006fb418374fd0ae008754005fe1cc08062c140b97538045882d13e5d9c043c43a063980372a1c106de8cfc18eb06df98062cd09c18ef063d41925064e41965067ec1aa9064dd3e4d13717f97a654a044f4b88ee41920067d81a74067c91f8ea4fd325f992c1d97e64b065d6992c10075423065ca986c13fdb5d972a051c85d04bc2d4842010f0528741a07217992c10dc852804006cf10bc1bbd42d064ac19390ea72b062b4032e9c41067b8a0974328042e9d0e0126c5e20699819e47b26fa47e065816c91b84ec4c04c5cd9cc028c40f906090c950428137c6fd102e150e01140429064cc19e90629d3ad1bc989d46982c1754a61b050c9442c1338010941bb3423062d41b680fec9880418ee0ea061f0fc03c8fc818b8064b819e406289dd82ac18a6061 0x40065d92d09c01938471066c95d01a38068e819640feca58054dc3c508cedc19e94f922c3f75ab0e8190d4ec83ca754390418223af3b0001bf962500ba842055c2a31d52814354e13e15390019704ae46b066b15d0fa02b41b6413473200196f4ad06547506bdc5f41cae06adc18b506dada46a066ad5b50b87068c418fd06af41a794f31418c8b48991dc1ae13af43406c9cf8018ad2f172572306d9c1b6332a1718ec13e61e717b42e4e22ae06ca2a5718ec17ef06e86a31cca815ae5344e60be3bb46c430001a71ca9e63b04186c06d9001777c1af146f509a7c632a05bb82943701a6e064b81bfd06cd8f95c86582c10019664a4070c003258cc172106cf41ca44600668558d09018a5223225a84c63b041b781bd218430a05f9d497b250c24100196147f16f5c1ae9467310f0197d53f3ba069c569f71bf8ec1067b018be06ac01aa467e3c1b3e63e06dd019764e4214a8c652a04888f890f021d4860143aa75c62b0422fb06bd47f8eec196946501f91f881b6806d92a130cac13b31323b76ff5313ffd75e32b050e000659f2a78cac1219630a041b69011d01a7e071c41ab006ab81aaa06ab17c03fb10e01dc6f43b047a7b108424166d0c1a3f0629418e3008721204406d980069e41b2d061dcea29f190e8110ff418f606f9401ef0096320043fb2a20106c9f2a790ec1011ac1bf9))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41b663bb06989390a06e82a5718ac109521080402614c4106dfc186d007543604186a42b77a0953208047981bb52ba101a35430431e64320904ad94cb1d7992c14254b7001870061c818384aa1fb4b46bc3ed013cc186706906e9d4fcb06d9c025d4c81009752204ab4cd41863065d4025d0c010dc94380450fec9580549003b251411bc06a86a1710ec16a406e88dc1d881a2a061b00067bd3acea81a311330ea068f58edb841ba94604a2061a654b186c1068a01ae24234600044b3975c63b040325d54146e069c40067d019a47e47ea7e806e909811b54f1d6590e812ed0019e8066993901a68065d03fb292013a2068a5add1fc1a2b4a00678568d1911998ec4070e81b7306cf41b3742b43d3e54604ad067c4197b5e52a823b2a72ab067e43e0ab14a53cd1a693254e81a75c93b05f8d1a00066881c284e047d066f96811841a64069981970389f0c9019642d15640fe6342530084320050bd0dd28402e1510146006df03c93d0ef55a0b817881b3a5024f00f323706aa819f4063a8183454406ed018ec7f802a31d4e8138182c060a8ee8210c42014e3062ef15398ec17fea8c542a041baf00197a4b8070809068f11d419b65784396304324351402a10dc1001b2e4b6068e8be81a3c1281f12e562c542d41b7013c72eb5dc94a04182f165067ad99cfe41b336692818277351a40fd4eb 0x1001a3f0739c2e401d8c80152206e913a52880329ccc174c632a04bf97881bb206ca0df01920014d419f95370679c2941d42ac3bd3fc1ba122706e9c1abd06aec1ab9441ab753152d52b529521253d01a355f74b84ba43947f06ec4dec56e9278573468081a6d062c418af7af4a70019f8068e94d8fd41a7c4bc0bc4694f3068d17d92dd2e402e9d1014b257b4b34796e94bc7a30a84328052b09bcac929180a40019f55334f0068c52d478c0150c9015f8b5dc74a04be44c3b1d08641163001a3352f3ee069d5c8c1d2c06b9418a306ee449b29d086411cc069915d1206bb11fd2825d7192c14a042a06e84187f0ba532804ec297190e816e377d00d6435043ee14e014e05a9565439001a2c067a94a19d0f9c1a6e6fc4e44b206bd81a665a44b3062a01ae406ca073ee06ed0eb41be6067c01bb82a156e36c3f077e4af4bf43b062992f80068ac1ba752706aad9cc1ecf981a6d6fb0bf4ef06dc41b7706454f06eac1bad34c081af50699568c18a706b8c63ed06ecc1be5067bca815b4fbd2b8052606af01bb0a95c64b043068ed5ac906b8d1d8025d50c147606de11dc44e60018ab061f50f0021cc80106f80000a87510402a5d4c1090e01c2106ef418ef7fd76f0659c1afb013f81ab406ea01cfb326062981a34a8c654a041abb46e061b4977106206eec006df01a204fc0700b4) (cond (Nat.blt j 21) 0x1a7c943a0498c18a13624fe4e5520015f01aa026c13406f995903c10ec1ae2770538201ce113217b06ab81a6c06893b29c8641073c81c2b06ff42e9c82012feec9721905ca584281061e01aba56206dc149db915aa9cf186c1ca7e63b054a09c00069e41a375750e943406af41abf12d06efc995f0086320044a41c32070c0032a4cc1140190c8c14ab4fc06d801ab012b4fd06c801b726a212667ea93c41b05ee41c750719d4ec19671700668f25f90ec1062a80069cc1a3156f069850b81ab500c6320054d81bb852b069b18b93bd04a906d801ab052806dc0182a316d003194d01063ed3d054b416c0c94bd063cce4bf523063c5491fa5efc1a3bec97439054d80069bd5ad0a81ab1071ac1c25064d41867068e4ccd4d5fc7b25d4e414f07b80f0001a6d068ad5a54981a676294ea42806abc1ab1073814af2a5d0e414ac0c1c2206191ed8cc018ec7b44ff06f9aa1718ac1001a6a068a159948c1a6442506ab2a1318ac14b5063ac67b70639c1bfb4fc47f063a539ce83b1d50e41066890b41870070e80068d558c1aa54fd66b068ef71bf96c1070d3f94c4241016981912ad2b000698c1a21073ad4fd3f01a3d5ff4e03fe06a9c3d01bfb52706ea42f5e94b85389ef49981c6306fe42f89e85072d8bec19e35e394c632a041bf6a94c63b0418a3064ac193f0668c193306cd6a4f186c1 0x106457e068ec189591e85cf4b980b5da74a058ac9f4b91dfc06ac56ffda7419055b1e8c7114f405ea00dc655041aff06f9c1cf1018ba9f19528153806e9405e6072995b41abe62c014e188c19372b40178c1ae85e4730576068f96b1e4a306ca9ee16801a418d106ef01988a41b81c66573069a81964064f81b2206be9a911a14a041bba74c61b050d018ef2f62eada7e64b05ea00075b41a3b5a913f070c41c37064d55902b54f857731049c2d0c4201774b4da93a0419314f20a4195940062d842f9660009b48a2d7729281a43c61b04053c064a0480250c420172d07d071c50a4c42811fa060e04b81c345f0549310a04ab802e70ba320805bbc1861001d605b4062c84c88563064d0192e068801af20064103041ae9006510304b8d9c908d7e021d442016efeda751907b69d06415225351a60648419f10648d490150c82016fc7602a5001a275756f906c9d4fbb69cc641472241c681018240d4bc266c13f52d522016ac1a6d53506ba41bab536013c98d819f41ec032a5cc6410d5d040169dbccd8d5c41cfe070a55cc1ab50629d1b54d855390097313050eda9319041b7d07184ca584281016881d2f06a9d68d1881ae977753f56d06984cfc1c3336206b841cfa06ac41c250628d4c84d998c484c9c1bfd2003fb194106fe0018c40c127b06de4ea769f98ec1a72c61b057d6d369ca81)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1065dc1ab306e9458d6e4197b062ed6e8de189dea7b5d50641019957b16e818c19e15bb074841ba3a9c643a04006d9d98d4881bab072cc1cb9239075066d44062bc19b30aa5b3329078c818e3b4da92a046e2a4b186c1679070e4ce01aa3001dec660072066c81aba1be181c383cab42d4c42016deb6d76a4e811b43a0123073c9fc14a4c42810a12a1690ca81001aa1082b8506a9c18b1001de61b87ec066a0215082010a106a8c3f4025d0801073c0006be58dd7d01b355b9095432804b99be84cad76a52810b85208041ce80f8529430a04006bd18c81dbe078b57bc1b3000c96130419273206f56670781680f60095320041cec001af162f06aa4025d500100a75400429d50e01072a0372952011a11cf5e8221381c23a53c61b04a154170365743c61b07f990c6417206fa6b200e6545058e400953108041977753c61b040254c8816f5a9c754a041cbe264072e839c1ac00084324061294ca817b3065c401c4065c0187e00197106eeea7195281072904b40101a3ffd7531905ac9ac08f10a50a54c2810bd072c4006ae96d6129d4e810a75328055b8cc55d5bb801950dc1001af85f406ca1d816981a6e5bc4b306ce81c6444025d840106fbc1b23062a418a7070dd6fc1a51dc025d0501254d8025d4501182577177062060fc1a00075f079c196416e0075437055841a31065842 0x106ca19d98f49845d99901af64537fa293c81ea712e06490c66007b66506fb9ff1dc96f9ba8006ec5aadab41a7f076ac19ab06c9c1e7e174070941af9070c41c2f00ba736058843e43dea1758ec106ed4fec0071d01bbe06eb9aa01aec06c919c97f169c2e95020130e201d230b7065943153b4412917006ac41af54c2d81c2b0fc53ba54d63b0406a706de57881be9072a59840071c01b2066e63523916e63c06bb892e9f18c6814e9079f818fb009731404018840c107006f8d8e9fc5d9dafd6cc06a206bf19a8406f814997d01df9073d82e9d4201175759610a059a81bae001c690076100041af8666067f84522a7c641a041df40ba710804006cf59ec4801da606de771bf12c12330f0637070b01c28064c1fd9ea80258408153f075fc3daa718c681074d03e04a18a820f3001b3906ded9dc1e7853606ef4906cfc1b3d073e45113ec1bb5067dc18ed0097322058b41d32067d0a00975200419ff074a57f07ac19f1071001b78078c19d01aee63c073d90c01af8079d54cc1bbaa97c62b041e700678c1b390679c025d91c1060a8afc1e6d0d7e579cd84e067b97a1aa01bb095c643a04006cc99c01ce80076540041b3706ba58dc19e10097530041cf21c1d2aa9c653a06a71d4e81067d97ac1baa0ba0b932080459c85bd7ab00985410425504201579118a4066806b898c0025cc801) (cond (Nat.blt j 25) 0x143f077bea1358ec1002e05819bc7a41b397b10768419630c2e94a584281001bff079dc1e7b6eb201e620669c1941e7d3a800ba6150419aa07b8c1c3007806816a065f84858b9cb019a016056e7a67aa52e060d82e81bf46aa0f806d91ac92981b6e6e05b0065881960075076918e81da00769829d9819ac3cc5068e82a02c7b6a5c64133466b439ed7431906a175d2c1002e02e51b81d62ed75319048ec3840072b81e706e406dc019c1b3e6ac069182d01bf206680197a065e01bee6ae784e83ec18300606c1ebd16466a0620f15f70feda48050cc3f803729081203070fa5f194e815a766001c998c41b3a6a8075883906ac06bf06ce5a9c2068fc1a39066fc1b2b4c1bfd06fd41d61068c4d623061cd8c57cd8dc38c0072a1af81b6a6bd06ac81dbe06ac01dbc06106306ce1a999b46989060a9a5a407adc4f81c24719c19bc5a01bfe12ba73c51b044cc0319048106f990b03cc9bc4a85840372a001a8dc75a05c829f194e8162f13817522e5f32381bd63863b6293264f43f4fe65419058fd7a5d4e586c1227001ca06b665b06cc19f81ba0404ec1de11746fca7c651a044904969d70c6c163a693081d2e001c7d6b377306cb59ed66171215246390ba7518058941b20068906157b41c3606fd0c070801938068d29d30c6c1062dd3b17e616e9d281068d82e144201477067ecd001c78 (cond (Nat.blt j 26) 0x10bb01cb81bf0081c6c070b01be87aa06ab9bac2d01cea076e99fc1bf677401cb41a81ea47ed1418755716c1f261ad071cc2ac2ec30718c1aa70a73208042dc19a4077a19f03a41aa46a20f56ad077901aa21f017401cac3646ac1a01ea25af283f81da72a156f7e772177176d66f67c12f081de51340661266eb070d4012b066a818be069f00728076ddca41981ea05ad203f01da56ff66400ec633041c6a06fc82881c765321ad067916a2a570cac1078c82bc026148411e4078b1db19a99c440c2901d2ca9c621a0418e501aed9d01aa8065c8006aa59bc3b04a01dbb001be47227c1e795a6079dc2d01bea0d5981ca0060d01ca6071918071c019a806a902a81928078a0aa9c651a045bc5c02e54f07f5f941db5073581a6d0ee07f065cd3a41aa7001ebc720444073c81c6200c6434040258c10106a801aae1520789018b0194e45b000739c1eb96fd07aa4e06cfda079d1685ef41e700a006ddcb17d301b79072f41c2706dec371c420100c9603043ac1d6100961000419f807882a719068116756a57b070c46341a6d066ac371d0e01a9dc43a04183b74c610a041db2161329740a04006299894fadcc00066d41f01ec1df9001eae075c9bc00261cc410097637041b32341e6757406da9ae12b01b7407bc5a881e81ee35391018a20b7068f81d6e00854020419752350ad071c41b75 0x4193f6eb01cd486550281a9c642a041e6801dcdee41981d6d069c41d6b06fb5cec1f7006b9c1a77077ec5e2a53186c1074c1b8c1ae268183a6e460a06de81a72068881df452e5f606fd8192a6e13dca5e99ea0aa41e2626e19da0182e102062b9eb91e1347906a9007e9072b529029d04201001881d69069b418f92d2801e2b329410a041aa206db0036400ba75605afc0329d0c106af4031d4d4123f7a626052a01da41be37316bb701d61067ec03190d8107d941ab8075881a6c077c0032a50c10699418e34be06aeca074841cff0768def5c8dcc48ee5cb186c1076e848125ea0788819bc063faa71d0e816fc5250818297a1159d40076d97074f802e614414320b95428041a6423e077980761501d3b068fc1d3977777d278754c61b05ad01df423c069c919d19819280629b5d7992c17ad6ff001bb87262f10fb6ed00a7324041df907ad002a5c8c10f6001ee700c9643041ae6069a83dc1df601ce1ce4c074c419eb07cd9dfc1bb37216e30749c1c77070dc1bf3072941ab91beec6fe4b041ce6061a0207abc1dac6e70a006b89afc9c49d1c881bf601cdc186706adddf4a074bc1bb16ffa97c61b06a5f10ec1a97c42b042fc19aa077c03a01abe6bb66706ac0606d981a6e101b6806e98025c8401a9c632a041e2601ba10e01aaf063e5b9f5d790ec16f0001f3012b6e62a506ab41de3)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1078980071dded5dc81cb368ac41e69070bddf5c9c18757360a8076b4f1ad0699572c36e6085431804187848d07cadda807b30799c1c2d77b7256ee076941d37073d44b41d21068e4356f146061dc19bb2257190a816f0769771001f2807894480a95d658c68177a071f807af0798c1e770a20769c1c2977756b07a63362f00c975704025d4401952c31b041be84270fe067f81af406cc81bec574001c6d7ab401f81da3768072a4186b72c141a3b34a9c1e3f0dc751805f98371d4a0109b901d7b074b41ceb073dc1be506f841a2f066bc3ec5d81af506b941cef071dddcc9f41dfd62d137067ec1af106cbc1be957101ea01f344a007b07680031d0d41068dc5fc1da107085dbcc9418f372a548732a04407bf41e20077e9bb9aa1d658ca8156a76f56d075a41b69076d5d324ca810629807a3076075ec1bfd76b53f5e700c97470419f83fd0054210054a50c6815b1264078e0077f072075dc1d79069cc1b21754961b05f073801df27ba5e24e0549732a040070f9df1ce41c7a060f1bf46b81aee06f075d01df81670c1afe741cbe7b62f20b95328040077c9de81df613106fd1d89bb01b41d720c27b47306ab6ee6b5075b01cfe073a01bb0068801d1ae0a845001df1779077d44c01b01d7106aac2e5506017b26a96b3075a81cfc071881ce606eb819fe7380726b6ed7543904247e27e 0x41c7d07fa47bde801ca9077a499c1f7a07a95cc6582c10ba731804006081ffc1fac072b0df8a949fc1e700f3077e00258c881069ec1ebb07ad47b11e8b90dd078c5941c214f956f0a0da9e63b04b887a807fd07ea4dec1c777e5073eddbc1ff20064313041b01b3c069883ac1aa2069e198148c1ef0219730a041deb150a58c68107ac98a90cc1bf206709543180418bd2f547407ab54a58c68101cd401508481062e91c407f5071bdef5d9c3a01ded7300779c1d79074dc1d63069ec1b770656750e0679241c330097412041b2006bf81ee0a94c32b0450074215041c2c73009542180418b52ed16307ae54650828102a71d0a81068981ee24f50bc070b8000541020469189cba018b007a804f85e01b34070901c2c1b95b4068f81b7201fad70dc7418043076f01d2c072d01c2806db01e3a0b5410804ae40071d01ef6072a9fa01f7407dc5e941ce6062a1da47e81b3a50031d51410608d2d8187152206c0ba076fc1de106b943720ca0100cb837041a6f36300cb6330402d8c98107ebcc627141a2f06ccc19c1beb069cd2a61771ce814a70ed854806d371ce81071a81e3601efc1ab7521065c50a82d50c6012ae07a901e70078b802e1448100b8522041c66075f01af2068c9cc7182c106f8e1371ce815a20ed8428041ab500371d0a01078c41e2b6b957c5a07a10b54218041c2e2a6) (cond (Nat.blt j 30) 0x1384c81e37078e41b3d07a07b06ba5ff01d3d063fdf801d41d3b06b07c07d0a0ac1fae072ecb9003fb1d4107ad09c01bb0072e01826071981b3e076c9899eb94901ee006aa80150c98106af54897e41ebb3b3073841eb9b4dc93a058f81aea061caa372568107bdd4c96af6a79cec1549210a047e07e40072c818203207e7a4c732a041fae062e59ed3c01aaf001835060d828350a0bc1d7c072c8aecad44a41e2e0e52faa94c62b040250840127c0942108041f2752d070ec1937180060c41832073d1fbc1a01d30063c9ecc1d2e796072b8adcac41cac06e8860619818f67b4070a81ba073173000a5424041ff1060dc02a548c10095420041ee72f327706dd54a419335e6067ed4d81c37468a9c732a041f2200182c07ee4182d073bc1e7f072e41b7d7ea063074ac18ed7ae074a5944eac1ca92b22ac079f48fc1b7f120078941ca77f50eb4fc56f0b3066fce8d2f41ee1272a42c61b040290c8010dca32804b0064320041da96fc064b4bc4306ab4bb41ee11d8e9aed5e4dd40372948116e072b178c0060941e7907ecc1ce90609c182607285fbdd0728cab0a99f901d250639dea01d234cb23906de53d8e955a419b94b70e50ad37d07aec80769c192b2ef076a42820075b42f41e7707af52885f55dc50e163700a9746076a7992c1061ec025d0c410a51b21e50709800608d2cc3d81dfb 0x41ea00018b307a940062c81eaa001d3d562001d3c4a3001d3b573001d70061ac0075bc1d908601001d3700dc98004007ee11f8006299c0018a6326001fb65300018a400ec6530400a0cd6e4007ec94b4007be53cc00a0c11840061f85e00061f9ee40061fc03298cc100282b563001f28175001d7d360002828535001d39061dc1cf1060fc4941834075d419377f87fa062f577e224290842015c029085013610a0ec2839065ac192900a9413041cf6061a8a801841eb407aa01f687fb16300d7533041df307a85db01833078cfb57d8ec1065b81c26b9ed54a055370ca81001ffb074c4186f061b41ce9060dc3f4182c075b4192f7f07f23ed1620799c1aff00c7431047073981e2e00fed65041d672437108601063b92a818f8063c077bc073a8032509c1079e41bff07ac6487182c1065981f3ea9dc32a04007fd018670f600a432404f947062b41ce1060bcbb0b983063a529418ff7e5a4c632a05ed81de6079e9fb5de5cfdfb01826001d27061941ff13e30f31418220758c19257e600c9653044dc1e3e072f8182c57f4fd067e81ae206af01de46a847907eec1ebe7f37ea766777060b89fc187406d9a9f254e81001da206599fd14f000748c186106181ff81d3f06485f881dc1cbd074f4b98b801b419ad06540c0a09c2e9086010890768019647f253a001d2107fa01ceb07db4183f)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x418ee061c8890d81e98e001fc1f8ea801f707306ed01efe075f818ec1b20770660679018a50629c2b8c7682af07f80ae0196a0e4061bd107e811e81c20069c02a0497a632a047c95e0884cf8388bf81d235fd24500a94200401f407bec1d7b063a46bc1d018c19e10628818a40ab2418650659c384186c381f7d477069b41c028f607a8438040c3d8032a5141066881fb863b181ab42fd006b42fc371d52011f107be01d78063981c418019be061fc18a11818620659018692c1f7a47400ca953041b037290a012050a3881fb4061e5cb50a54c681061e7f994c641064a8bdc197e06ab98d400a1c01f7306185af80075c818e01a606b6819b8061e4187b064f82e018631eb0672fd3bc654210905c98197f2ef061cc1c3d060fd7f818b706b875d398ec1007a0190193b1a30b5061801eef542961b041f70a95c61b0550b186c10655019b2061cc1d6a7418bc7f407db018360cbdcedbd9508641720063d419a10028b607ea02e908201429751a050a544281751c60b040063ac19670018ea067c80063a419f90018e806aa00063a41d3d0018e6075e800639c1d7b0018e60768000638c1dab0018e2076b000638c1dad0018e0076e00062fc1dbd0018e0076f80062f41de30018bc077900062f41de70018ba077c00062e41df70018b8077e80062dc1e3b0018b6079d80062dc1e770018b4 0x48cc2bce0bc0ad0a70a12c1cba0a0801ee8077201fba22b7a406ee02062c01db0075c08bc8b8283401b341f4282f376201a290ac0a6072e42802831241ab9060941feb0bb281fff07b9cb0752223018e007a1818ffd74e53b04288283600c521504507edea5f14ac1072c81d66073072d0c941b2607fd10801ca2663421650b055d07a0282f016202841cb40b6141ec1ffa07b881c4207ed1df81bb2076d019220a0b0dc440780a0a830689029c1ab4060801fe6181c07f47062ec18a3426060f83ed7cc18aa066f01daa0f50151c1dc282937000c5415041a220a507f072c81e4282a00c5315041ab17fd07f8c2cc03f9954107fd81ebe00e5435041ac7e10c9942c1062d41ac18366f8063f81dec00f22607cb41dad063ec540fec2061dc28aa07ed418e2070cc03841e00f20a5074067c818b33c6b020b27613f607fa99b4894284507eb92a08a57ac1ae632d074c9800d065dc21d50601068a01a22066e89e4196200b1bd0ef0a2071067bc197522207e076a418f70b20b107d07806e079f5ce4a063b41870187e818737af0097542041faa2280b522b075b81f341fc071e019c2822a9c652a0418724b24b30759418b3063b52d819e50678d8a02e508601419520a043dc1ff70028a107e902e9d02010ba741805d258c28177c077d418f1002a41e7406f065b06d039818711f907c801da0) (cond (Nat.blt j 34) 0x1061ec329cca0172b065c0a072c01ab4435201ca41446bb6ba06f901bf206cf1ca99068107bb41a2732a410a05b94006b65a07006906506e701d250c1cb9072fc3e03e41a6f56d06da5a813d16e15d4006a619781bc1a01901b5b07490329d0e010a5e189c02e5d0c156d6b506d9819f2072e81cbc3ea072d189c3d96a56a16ad9f569d5c805419576019c1903072a44803bc1a6d064b82e026e85ef625072941b636b40ee0739c19f162106d857e01cff06cfd7ec19f506bed7e57e80066063064081a7806c816f17bd3c81b766206b30739803429c1a183c195a06206bddc8829a8301f2b0c1967063ed9c55e59c2d365ca815ea201c760708800a506806145854199e4ca07ca41aa90a6981db10758c56e466206cfc1c2184ca32a041fbc06bc86068b8f8d8e19f81b3a067a02e5d4a010f7076ae1728ca8162100188284191d51b7c1d3f0f90ea069941963181f2506a95d328ca81077d03c41dac6a2068c81d365f98ec10075427041bf8076986b17f5d5298ac1067a40295683d03941a60064f81bfe5a3639069b00281c7d00a0f900a0fc00c5403fb698100c0a2940303dc0303e40303f40343fc0381fe500d07fa80343ac038b061e003c300feca504038852700d0aa00c0aa00b0ac00a0ae0090b00080b50070a20060779c01428790050bb005064c80101fab00307eb000828a401c (cond (Nat.blt j 35) 0x1428001bc2ac1b81dc2981c428c1e81fc2a42801881ce813e281d6c075981cb813413363fb5ca73a041b6b5a5068c5bf002e0c8816f000b532605bc16e41ce313a103724074f41fa16f69fd92c162b424645060ed6b96c56d01fa6064e400690a60e30a107e0a20750a407b072cc4e21729ce8116e07d981d6612e5a07ee06d99bdc1d6012d068b01ab206af98a509401d0c80142107e8d500a75350419355aa5b0001941d81f41e01e82881c81bc2801dc1b2f73a065fd6c59062a4b06cb5bc056b812512406a8c1a29101aaf06aed8981836729065901cb34ee07e841a375ae064d25f290e815b15ae5b20c97538041a21101d331326b014006b06207a06a0bc07b06f06c07f07306e07707d074225e994e8112006895bb04841a7f06cadad0197106ca4c736065ed6b55072ed8ddb981cff6b946075f9d7d16b81a33067b56bd4a1cc68112f101d32072b9fde17290e815a63f907dedd4a986c1064b565a8001981c81d41e01c01cb712d064f1bd9c85be4182e072a57f8fda1729d2816b00608419fa074a9bf000620b50780610630640730703c1cb57ff0c1f3906ffdb801cf9073841ce76b3120121067f55cc1a774685af09bd17ec1cb106dbc1b6d62462e06dad89c1a2106c9d895898007206f06a901b2c5e84fe001881981c81b9907106b0760b30e973280403b65dc1070adfec1b21 0x400840ea07180011c0e472a631a0400d47340025419e80024d53883050c3a98cc00d9065980085ac0085ec02d30b743ea42a041fb400fea450400c708753080401110065303040182e99dc028f4b30090699002850b242a631a0402030768401c2901d3a00707a0060a2071c80142841c7300607d4b400512d00413d00313d002160002a41e02c06076ac30a09c4dcaf43b041c2e002a42b029029c2882b81944077d59985884c41aaf065c1cd57f98841c611300a08c1a3542a5f7002a01d81dc1cc1f02882981df66d6b4282a0a0901a3406eab69fd0ec14295a85aa))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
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
