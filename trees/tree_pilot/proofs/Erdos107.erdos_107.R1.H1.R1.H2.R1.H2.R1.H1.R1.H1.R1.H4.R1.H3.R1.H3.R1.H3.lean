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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,false),(837,false)],[(1931,false)],[(2237,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42ea50e01004941d950e01002883cc2ea60a01003c42ea5ca01001dc3b61ca01001cc3721ca01003ac2ea54a01001c43b614a01001b437214a01003942ea50a01003cc1d950a01003842ea4ca010019c3b60ca01003b41d94ca01002ec2ea5c601002e42ea54601002dc2ea50601003941d950601002cc2ea4c601003841d94c601002bc2ea48601002f41d948601002ac2ea50201002a42ea4c201002dc1d94c201002942ea48201002c003fb7141002b803fb70c1002b003b72941001f4194032ea5010030a800edc8504000000ff041d403b6e101002340101d402ea61010000000fc107200ba98204006d00edb7404006e00ba97604006c00ba97404000000ef0402ea1c810018403261c41001c803b7194100700cba6104044036e594100f00db96304034500cb96504008f00a000008f04032e58c100600da96504010032a5941002240000006f05100ba9620401c0365d84100500c97610400c02a5d84100000003c1000001f040261d8c100000027c100edb5404000000cf0402ea550100f00a76500402803b7114100b00765460402401d951010070076542040000005f0403b70d410000000bc1007653204058024c84c101400932110404801cc84c1010005321504038014c84c100c005321104028010c8541008004321304018010c8441004003210504000000bf0400c840c1 0x42dffb718241002d7fb698241002e42cffb658241007e07a32e5d8241007db2a5d8241008a42b7fb714241007a82cb6e594241007a07832e5942410088c29ffb710241007906f32e590241007fc28ffb70c241007806e32e58c241006f72a58c241007e41f7fb704241001e7fb184241006e06c32e584241006d72a584241002b261484241008a7f8c842410089ff0c8424100897e8c842410088f28c842410088724c84241007fea4c84241007f42d260c84241007ef1cc84241007e65cc84241007dfd8c84241007d718c84241007ce98c84241007c7d4c84241007bf14c84241007b694c84241007ae54c84241007a594c842410079fd0c842410079710c842410078e90c842410078650c84241006fdd0c84241006f590c84241006ed50c842410030f00020f1003e45b43fb6e201003f03fae620100313e00312b00212c003dc5983b6e6201003d83faa6201003d03b6a6201003c83b2a6201003c0372a6201003b84fc3aea6201003b04f436ea6201003904e03b6e1601003a04e42ea61601004dc2ea5d601002f43b61d601002e43721d601002e84b83b6e1201002f84bc2ea61201004b42ea5d201002cc3b61d201004a42ea552010030b300ba8320400ae1220edb8380400b21230ba98380401210ba97380400a70ed87380400a30dc87380400fb0ba95380400a10ed85380400f7) (cond (Nat.blt j 3) 0x1feda6390401e91e3fed96390402fffea9639040326ca976390403391bdfedc5390401bbfeda5390401b9fed65390402f62eecb965390402f3ca9653904032f1b3fedc4390401b1feda4390402ee2e6cb964390401abfec54390403271abfedca290403251a9fedc6290402eeca976290403211a5fedc5290402ff1a3fedca190402fd1a1fedc61904017ffeda6190401a317dfed96190402e22b2cb976190402e0ca976190402f3177fedc519040175feda5190402efedca519040171fed65190402ae2a6cb965190402e916dfedc4190402e7edca4190402a82a0cb964190402af2b098764190402e1165fedc319040163fed631904013ffec631904027e276cb9631904013dfed431904027a272cb962190402ef139fed32190402ed135fec32190402eb2b1edc32190402e9da932190402e7ca932190402e5ca732190402e3a9732190402e127498732190402bffc632190402bdfa632190402bbca632190402b9fc532190402b7ca532190402b5c9532190402b3a9532190402b197532190402aff6532190402adc6532190402aba6532190402a9fc432190402a7fa432190402a5ca432190402a3c9432190402a1974321904027ff64321904027dd64321904027bc643219040279a643219040277c543219040275a543219040273954321904027165432190402350b9fedca09040233 0x40430428b96c41b04042da96c41b0404a3932c41b0404a1732c41b04047f632c41b04047d532c41b0404243fcb96c31b04042b3ea876ba1b04047732a832a61b0402f6854961b04047332a832961b040471732961b04046f532961b04046d432961b04046b732951b040469532941b040467329751a040465329651a040463329741a040461329641a04043f329541a04043d532761b04043b432761b040422427651a040420437327651a040435327641a040433327541a040431327631a04042f432651b04042d532641b04042b432631b0403b23aab96ca0b0403b9876ca0b040425321ca0b040423321c60b0403aa3a2b96c50b0403ff321c50b0403fd321c40b0403a437cb96c30b0403a1a96c30b0403a9368876ba0b0403f5321960b0403f3321760b0403f1321650b0403ef321640b0403ed321610b0403eb321540b0403e9321530b0403ad231fedca690403653ab22ffedc9690403623a922dfedc76904036822bfeda769040370227fec976904036efca97690403a1225fedca5904037f223fedc659040221feda6590402251fffed96590403791fdfedca490403771fbfedc6490401f9feda649040228feba6490401fb1f5fed96490401f71f3fed7649040338ca9764904036b1effedc549040324cb9754904032a322cb965490403651e9fedca390403631e7fedc6390401e5)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014b21ee54e810118a12e54e81013ee1e994e81015a21d658ec10159a1d258ec1010ca15258ec10158558a1da54ec1010ba15254ec1014f54fa1da50ec1010d2125d4e81014ea1e594e81010c212594e8101092165d0e81014d21e590e810108216590e81014c21e550e810148ea5b4cac1014893eae5b28ac1013e2e5f18ac1013f93dae5b0cac1013eea5b0cac1014a938a1eea4a81014a0fba16ea4a8101498fda12ea4a8100faa16e5ca8100fca12e5ca81012e21ee98a8100fba12e98a81012d21ee54a8100faa12e54a81012c21ee50a8100ef216e50a8100eea16dd0a81012aa1ee4ca8100eda16e4ca8100efa12e4ca81012921ed4ca81011d61e98ca810138a1d258ac1012fd3821da4cac1012fa1d64cac100eaa1524cac1012ea1e594a8100ec212594a8100eea0e594a8100e8a16590a81012ca1e550a8100ed20e550a8100df2165cca8100e92125cca81012aa1e58ca8100dda1658ca8100dfa1258ca81012921e54ca8100dea1254ca81012821e50ca8100db21650ca81012c90dd94a81011c0ce2e5b706c1011de1db706c1011b1192e5b286c1011ca5db286c1011c61db286c1012f64cb286c1012edccb286c1012e58cb286c1010e2e57186c1012d64cb186c1012cdccb186c1012c54cb186c1012bd0cb186c1012b64cb146c1012adccb146c1012a58cb146c1 0x1014f2e7719281014eae7699281014e2e7715281014dae7695281014d2e75952810198ae5f292c1019a1982e5b292c1019be1db292c1018f2e57292c1017dae9f192c1018e2e5f192c1018dae57192c1018f18d2e5b152c1018cae7299281019858821dae92c1019997fa1eea5281019914aa16ea528101989d6ea52810149a16e5d281017da1ee992810148a16e99281017ca1ee95281017c21ee55281017861d6992c1016fe1e995281018b21d6592c1018a58aa1da552c1018a21e595281018e52f7b73f8ec1012efb6bf0ec1012e7b5bf0ec1018cd2dfb73e8ec1018c52d7b73d8ec1012c7b27d8ec1012c7b5fd8ec1018ad2bfb73d4ec1018a52b7b73d0ec1012fae9b70ec1017a12c2e5b70ec101796a5b70ec1012b2e5770ec1012aae5370ec1009ce9f724e81009c697724e81009bdd7724e81009b5d3724e81009ad53724e81009ad1fae771ce81009a6a771ce810099d5371ce81011e2e7718e81011dae7698e81011d2e7714e81011cae7710e81016a1682e5b28ec1015fae5728ec1015f2e5f18ec1015eae5318ec1016815e2e5b14ec1015f6a5b14ec1015f15d2e5b10ec1015e6a5b10ec1015c2e7298e81015bae7194e81015f54f21dae8ec1016894ea1eea4e810168119a16ea4e81015f91ba12ea4e810118a16e5ce81011aa12e5ce81014c21ee98e810119a12e98e81) (cond (Nat.blt j 7) 0x6a7715281018bd8c5863c0a9658faa7719681a95c41b06a5710ec119b84da0feaa7714e8125af1ca594681329510a05947102c10189d8a50634458d994f102c1653c41b05ca54c681087210804efc8654c2816e5a9dc32a06a710ca811765f201a982bc21d482010875218054a4c4281529631a058c7102c1017e57ec03fb694162500feca50589aa4b042c1a92dc1b055ec0476430a94c63b04afcbf54b61f710e810aa017cfb7f29e81017c7b6bf1ac101883aebf1ac1017cd7b7b67f1ac1017bd7afb5ff1ac101cc7a1ff1ac101d8d79fb73e9ac1017ad797b67e9ac10179d78fb5fe9ac101bfea7b69a8101bf17cae9f71ac101c91792e5f71ac101c8aa5f71ac101be1782e7729a8101bf9bbae5f29ac101cc56d7b73d96c1016cfb6bd96c1016bfb27d96c1016bfb7f2968101782e9b716c101ba96cae5b716c101b9ea5b716c1016bae772968100dde1f72568100ddd6aae771d68100dd6a771d6810169ae769d68101692e77196810168ae769968101ae1ac2e5b296c101abae5f196c101ab2e729968101b899ea1eea5681019e21ee99681015bfb6bf12c101ba55b7b73e92c101b9d5afb73d92c1015a7b5fd92c101a995bae5b712c101ab61db712c1015aae57712c101a815a2e5b692c100cc5d772528100cc5592e771d28100cbea771d28100cb5d771d281014fae769d281 (cond (Nat.blt j 8) 0x10b4542961b05509842c1671005d1df50858c2c1642c30b05d6508681519420a0421d44201005b9d95d650ca81529431a0438007fb00a965505cc402594c81423532610b05990000c6435058b13f190f142c1631c50b049e2a5314ec1073219430a042c00009643004ff10c9842c163b0194f042c1c653109058c90a4c4281a93dc1b0406a96ab0b26b606206307c0b36b8a9dc62a06a7710a817c182c009721105d942901a01a59a99e81b41d90ca0106e10c2cda92c30b05562473f2200094211041ada01a89a91b94026150416ac0aa0e36ae0ab6b000875460430a0a64dc3b058c50e46cc7a57d43d41a86f41ac05fe56c1f24d99825508601732654c32b053a8780067b67d0a46a80a56aa087432804025d0c4129d81cd00250804106506023c1f24be5f85660f2621c30b04af6a570cac1749652a05d2588681652c30b0421d04201419520a04067067207967d07a67f67ba94ec3b06a5370ec153a5eea94c32b050870c2c100974210421d08601019a59ac1c99daa57712c10097541041c59db2a484241a92c31b06a4b146c107006c0625224f05ea0093203046fea5770ec10bc6f3729631a04025d4c41a9dc63a06a7710e81518cb042c1432c10b054cb042c1a9d632a05d258ca8107543280421d4ca014f787ed65a0595370ec16e4179087420804025080c1542c10b0402a50901 0x109743180425d0ca010700a5011dd9e4c946f406ee63c62c00c630304ecdd658c281759621a05d5258ac13325ba2263403190941642c31b043c81508420100b883e5d5258ec127308543280405ef5a947332712b01d89d905addbce807c9eadfa45b1dc54a588681549621a0459021d50601759642a05d658ca8175dc32a049b1d77192816bf6bba94d32b041dc073973b3291627661637681429176a55bb5397d387c653a04dd037e5264086984b81a41a01ac2b8494066106a0ee12406b0ad06401cd9e961f718e815355b76a10a032513f764162163a9c654a042f002610c4110685df65431904210c420101cc9cc04e9cfc4f84e5cf448449950f186c14c1d0c4201060006f41cc3dc072e06191cb04d9cec4e8032584c1471008732604032580c1132736734a9ec93a06a4f186c176a7194e8100973110421cc4201383d43e9622a5718ec17aa1b314485ca50c681431c60b07d90c42410e31b801bed486582c106212201bfdbf449dcb1312672a00a9534043e6a57192c10f96f74b109543280550f182c10687bca9c632a043e1ae8998053d52b16500c953106a7150e815fff65310907d950c241a9c532a043bded43c01840532c60b054c7182c1749532a050a54c6810a401bb1bb83d5be43d9beea7190e810ae6251a301ab95258ca8166d263541630b059a16d81dc1c8cb81d4007e)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x109753280418a1203adf8000649d7948d59c43954d5d84371cca0137c5b43e2180210c98101fb1fb88c97d0bb825d0860106f2f9085421805898ea19b1cd87cdfdc7d1fe53c12a89084210804183257f4c9ac39c031cc0c1753c60b05d9c79879c18aa01f99fa19a07bdfccdd13b07c1fd4381888e91cc88061ccbd10a5cc6817c313b08542080405b9549732a05509d86c1060a8371d52010be143d007bf7e11e87ec36d00c7531058916f89a97997e99807a1fb4a987b018950692600bc0e4097542805d4f186c1754c63b04254c42010954318041a10c5d82c101eddee4781f90785f995b4865cc281061e42fc6d9de0c9007b77b55ab1bf7e46a73a71fb5bd2b752b5b526163772163d1be7e227d0a200a943506a53186c1741c60b040250c881329410a05be0214c82010975438054a93f8371d4e0106091d53186c10b209541080407ac7aa1f05e636862c4b04681b47b90a46f61b37b70618c1831060840254c4410095431048731c60b056529731a04031d0c41743c60b04214842015f30f2421c60b0418650fc0079d6a4a8d88c150c4201085310805d0f186c13b401df5dfd6e57dd7fdba4699ea869deb0996a5318ac1742c60b05d0b186c174c632a0402508081094210804186452d7391772e5006f15f89e17c0ee1b88025d08010974208041821542c60b0459001b857a2746be 0x1087540804021cc90127312206e0018656ab00dc75004182826e061cdf90ee83e00314c0c1060d437bf6b342b75c432a048dc99000618c18613a77f13b7060cc9ac18707e1621066f9cadcbc9a8186e2a90629818b20638911819262652f1234a95d32b047e4031949411ed00952120402548081064806dc78078c02a4062844fd4870c2c1521630b0418e1a9dc52a0437194a011e41f1063ec86550281654c30b0418e537a421530b047b000054212041d508601236372001833060c4bb48ec186047723a060f89e4186c062c8183c75dc62a05d7710a810097521043c46e078ea578cac10ec061d83b82dd50601754d32b043c41885a0ce46fc0060a8182c7ee233060dc9c81865234060e40365d4c100ed974049283b5d42010ed7518043a9d524cac17a937f0b8a9dc64a0437190a01331161680060881824064e88ac182f6a426a060f48b01831060b403258dc13a70ed7528043b5d52010bb101f5d4a586c17aa5326b42ba105a45c2177192810ba017997a1de9e99e91d6590e810ea7b192811650018743275650b601fe019305ee23e5f82a46343b667a0ee7642220609c1b0025d4c0142720186e4ffa95c61b0440629d5a0189d47182c1061c07b5584210c820101fcdfd47f018201fd060883b87a5bf498407f27f42385f227e62e3b06741fb7ff1fc06084400c9730053dc64f54b1) (cond (Nat.blt j 12) 0x4196e3ed1be1ab1f132f2b70018e0064bcba818ef1cdc06f86a002614c411310b93208045c00062fc18bd2e7063b06e07cc18e81b6a97c65b04192d064f419732e5063a4baaa75952811b0008753404da86e07813d818221a55a6064f40064d0f948a49800062e018ba73a06090b8418e52e20639caa4499507182c11280090e36386247ee76aa95dc1b0421d0c201739652a041839439520a0594b042c1018a9ce550a812821cc82010ff329540a06a53706c1654c10b041831001a61678061b99cb2a5502410608d88dd2594e81103c01925004310307195042410195318ec106288fa08ac0064c0ebc6dc8e80064bceb9086582c12380018a2067a4833c009764304aa018ac2e70639018f00648019360cfec8f95849f83fa1ca011f6065840061fca9818aa2f77fd744c400752108049e54b54f594b0c6c13f4738001879061eca8818a62e1063e8a8c18a87f572f6e900dc54404031500c1632c40b050f89a14e002bd063d82a50ca01173071643c51b0400649c19213b60054321047e08f87e489018fe429530a0478c0061bc18710669c8c09e0187c3fd575279061f85a4595eedaad9dc716da97c63b046911c818f5062dc1925063bc18a916a4b186c14b94b74b50a50eb26b1a80875428044a01d09e85ac206f27126f005ac5b08b8c8c00668818a76a600c96330479152484281266 0x522894fb4f96eb13b0085326046904f87069d8197d065bced99c0984bc02e94ca014ab4a900eda54043b550a014ad12b16f1a70689c2e5d0a01a97c64b041972064f19a449081224a32400648819206f4068e01a2d72058b0dc9328059cdec5e847d5994ca4192e00ca933053c84c8186a1f66e213673a0b6726327064acf3a022400c9537059dc031d4cc1125681a20061065b41961664742961b041b82e9cca0147c00eda74043b5d0a014a0060785981845a4d9bd95042410018f6063e01a2e6ea7781ec63c1ed6f66fe732061881a232ff0648cc8019255fa0669d2907c08b07c57f1d801a4a6f04660dc9718043725ca010dc9738043725d2010dc9758047b47b829c400ca953047b87d803b255413611377657f91fc22206d2fd54b807e40063b81a2672a0a6060e8799dc0be018fd065d4df87882807c418b02f21b20018ed0689418ef76f2f6063e91ed7cc180036a4cc16ec00c965305c9c28c78418371e36f32f5063e851e9065c8193437b1bf0096542043241f40365cc4107b06680196a064907b19fc6f8bb43c46b469418ab43743b1ae0eb0019ff76a0c1834103dc48c0067f818e97692f0063d11d57b4031d84c1060c8031d80c108a9840f41200018e406399d98bb418f14725ea5c19f12ee063cdb906fdcb86f9bb1c8018300ed0b97538042e5cca011c60097313041926)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x437250e0101eec371d0e0101edc3c007b80dc75280407b60dc74280407b20e001ecc7c007b00dc9308040066f0f8c0066e4f8c0066e803fb654101ea80372a54101ea00372a40101ea003729c010019e500dba730407a400dc9700407a200dc870040066a803fb19c10019a900fdc67040066b4036e98410019b900dba5304077600dc954040066e40261d441001ab600c965704006ad02c8006aec02a594c1001a6e00cba43040066e80261d041001aad06d001ab400a964504006ac802a590c1001aa700c7643040066c4bb8006988032e8cc10019ba062001aa216a001aa1121001aa800a9633040069f4031d8dc10019b30a60019e20098721040069e4032588c10019be0098521040066f00260c841001a3000cba13040069c48bc0069bc1cc006a80025d84c1001a2a00cba03040069ac8ac0069c802a580c1001a6706c001a6e00a7603040064b41a65337064f1ebdda5cb418c74fd53f7ff0c8ac25f55ad1bf001a64064b0197b183336064edda0222a2ed0bf065c419ad4fc7fe3dcd0456472c06253e7ae066c419af06d00192d0698c197a064accd4193a767140261cc410bd06595cc8032590c15617ab1ff66f066f00361cc414f8061d0880cc41935066bcee01bc2e81abd22b6be064908a9b32c47647a1ed1e312a0019290649c1a3f6fb7a91fd66d061cc7fdcbccc41936330 0x106e981aae06ba8e0dc6538053b83719520187dc65a0576be3af065a00194c8c142b7f127d067bc02994c41064f819ea16a47c47a476e9fc65a045b03b654e0174da63a0447a5954dc1b04f843a550e013e60669c070b95da64a049001abd43343906a84c065a19064f019b800fc655053dd1b5ca5906810da653807299442411802995141ca654190729904241325410a04006ac15432510b04006b982e54ca01ca6531907f194c6414b6460001aa407a47542006b901aae069c90a8e4a5423009653604600c5313041ae06f533e063a4e8109c98c6e8ca018e1c65421904c98fb4f8c025508013a00bc06ad819af3bc3ee3282e6c6543190403fd47f074064cea7594e8117f00c5323054cb102c13ea16c063c819aa3f506680edcdecef4c8cc81ca550681320654dc1b07150c4241069f800619835e23e0005e158ce980065d018aa36ba93c51b04be8be40065f15c194f0c2c10678c1ab0001881a2906ec440b1066c81aabca931090419e706ab803194c41061983b018385721ef1b4003ad0ede068910fc1a68066dc3f819b306eb01bae068c9f068982bcee43718c2010dc632804bce9f718e8106a95798018c40417bd2e70fb066ac1a6c0ee065f4197175dc63a047d07c5da8ab8031905411f91ee01f9048007e30fe01f883725520101f888b407bf0f901ef837254e0101ef88f007bb) (cond (Nat.blt j 16) 0x41973063e41cc1e41dc1d804ef06ebc2b02068f01972063c01d15f03813a41cc04ee06c894ec3c83855a419fd4e80a4012c5806d8d4d81a5d80ca1706c854e88d72a5d5241a97c43b072a5cc641a97c53b04fa41932564241b69630147ac186c427531a04014c40c143f0b397a653a040ca9743906a5f152c108743180439400710bb00ca647049e0657290c4241fc43109055d403f1914197da43a053d560329950e41fc65439061f6996814ed003e0025d4d816e34ff0688c1939063cc18bf062dc18ab665cf286c197ca43a065d7292c156097ca65a0593b2631ca0b0509d8c6811b2974ca3b065f2952812595328ec10754318050c7282c1fa431090558e997e92c197dc43a053a43b65ca01001b265ed067b50c00ca97219065ca906c1972a51b052881ab6064f41935067bc192552f165cb286c147b2880b6187141c8006bd81b3a06c90252d4fb062842901ab4001b2347f06b9d1e4a06acc19ec0648818a8632ca0b04715947282c1653ca1b05953286c106c0099948c0194c84106d015d41881b3807957906c5c1a14641ca0b047001afa47006e43900c631504031944410648c1abc06ed0e0a000c6536043714ca01201b3206200c65450401950dc111b0da643806997106c1741927614b40061e92883fff19042415801164a0fc6541907f194424168051664006b84032a5541 (cond (Nat.blt j 17) 0x1060951b94e4dcd4e194f0c6c1536067e019f02e94f313177613213306f9d0e53b405a106df81bba06abc19e5065fc196d3f7061a44f5bed8fdfeddc54dc0190c8c12e44f84a64a506f959912b949401845a10c1a637697395af064e419e3065f46c818676f97317f9a63c51b054d13d807fd125533532007c46068b001d4c981066cc1931060cd6f4ae1d954c02d401ef11cc07c01bb31707a206ed4da8257c066c8196c064e019306305bc76e7640a30b4676068148c428401ee008753604021d4c4172d1e5064841b60062064065fc19755ef5a776b761072068ed9cc3fc021d0d0106406822d007c47a1cdd5cc1ba0481b7e26c72500973260402e5cd01573062b401d8c881060a0186233e26d06cdc1a244ee066a819e036256053c06ac01b3b5745e80a17fe062b8b229007642207299086411c029951c1071e83c0029d50c1327510a042e5d5201ca975190405aa97da65a043c88fc187d025f699281974dc1b043a8c9d0428100780fcd3e81b6f0095326041b720630097323049b43b81b272c1bb106dec1b3f00da972041dc5882e0bc88064c43b92e419bb1c1b2a5630b1182c95ff6bb196810b307c0e9770067c819fa46106290cc14a81aa20bb1fe060f1d52586c1220478087543805d3694e81068f51f0053e064b13ad3c440a10e40e1068802942f02dc2902ec19aa5b0001a3d 0x15b55ed0da65280729950241001d37148b41c2d6ac2fe0096422054994d93d1085942c12f706bd80060fc186573f06d9c053d06ffcd7a8009543505af53dc200306b9019b4065e03ad8901c296be17c531653ca0b04d94006ea425624f906d893fd3994800341c260c19795a91fd6b517952efc6530904d8805bf06e982ec44e3a64c53b042e50ca01663001c21066e01b3c5ea0709dadb2994c24152833d001bf306fd40150c881538070905814e5aae1d7292c1875dc4b041977065cc19bd5f55b7a65c43b0400ae0bc5b506694006cb83b96c08941b282a922106f841c3d06ddc1b7b5b206ebcc13f532201c2d531081aea6e0064a01b3c2e956b3419ba4f25234e44f14ed001b76074801be05690648c192506bec1abf06b95acd4fd4b14881b3306cf51c01bfe13a4bee65fc3b06e7b596812e50054313054c890b9431806e7995281001b70073e81bba562219650a04031940c106add4dc1b2b06fd92d94f0afc1abd114913e93a52c01b354684e8c65430905a90006db169c1ba406f801c3206dc01b23073d819ab065dd6dc1c2a072e01bbc06ad419a53fd16406cf418f7063e5c854fd2ecaf81821070892a4cf00070c41b6f06dac03250c410095437053bc19ac06af05854ec1bff4b64f14bf4f3001841bb25a13c7c5ce57845070b81b6806db168c1bbc06e8035b376d0699c1823))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x10b05753ea5ae5b767f1899899019803f190c10a306ef803f591c106fbea750ca81571067dbf50c424172d72513b12e001bac06c62e16c241bf5630071fc9fc1ba0071e4a8c1ba63270aa1bd070b56c029958c55a9072ac85b2199e83072ec1bf94f7068b84a9d753a041d7c070f98857ecda01beb181f8062c2a106e90c9569c1baa16a27d06df81c771c1bf30a81bb62e070ad6b82901ca9196c01c7b06a071f55843a1c86010f87218041c65072dd8b81c67075e41c3b5bf06f07406d819da1fe996816a153b5f700fea67041be6079001bab066c56dc7981b375e1065ec027b06df8bfc1ba4064604072ac1c751e506ea81bac73a081856a00070907c43d25f294e8106fbc19bc009e01b7b2fc57e06e84185506e071801a290096531041bac5a6072071adc8060da654804b06c9419f5065bc18cd3a7395c968c7b65f28ca8106db9c9a997e8ec197dc32a057d8f001a236cf068070e81ba75a106d6fb071981d6e52c00953120403b69941067cd79c19ff00fc65305f6aa18e802e508601191f65e98ca8106fdc026806f88032a4dc106d997e86e41b747c1815e085d4c28106fd02e5c8601a97c32b041b3f6f500fc635065f68ca815e10ed974804006e9c1b7d06dec1b7f07098406de7197d0ec165ca43a045e16e419ad62f5f1700070ec0194c981065cd953282c1fc65409041aed 0x1468060b81ca31eb06ce819bc623070f47a99d8be819ac26936e97dc65a04dd01ca0071d019773353a23c53007dad0182c072847a47fc1b3c06ce019ba076e41ca3072958841c3b1e8519d09941aae06880037299c10648e54b286c10649818a4066a04ad190994da85e09888f8197433237f3022401fc07289950c82410b95438044d04cc50dc6438054ba990c8241070e1d7299281067e001f21ac1b706dbd8ed8dd9bc7905f07a002300064322056a95ba1f719281019942e9d0a0126122c74dc63a069d318ec132763e62e06beb2a7d96c174ca63a041c2d067b80071c8d7ad2270678c1b752c706ed4187b07280206facc1ec6a10089819e206dd01be0660072bc6cc03194c0100a65300419e608780366206d8819aa075066f81c7533706fd9a1fa001cac067941b656292e9075066f41c7433606fd591f9001cab067901dad0738451bf076065e01c7333506fd181f8001dac072f81ca600953020419b80095322041967005310104b8419a206f881b6006cf06e98f06ec01fd073901bfe070898e57916cc1c3600c6535041ca107294d9c06352aa2a606ecc1bad06e9c5cccb81ca0401ce206ff02c41c20639074a98dc7901c345b70ad072c8f072913f830a407e068fe997712c1018ccaa01bab32c2a406ec45c4e0af1e206fe98d41c325b5076901ba5071f82ac1cb0341ca256236b) (cond (Nat.blt j 21) 0x1611073d14f41dd9bc1e4ca5adcf90ec02cd090fa81cf206e3b966800c6513041afc081d2d073b488c1bb2071f59840075060857228074c01dfc58f66d6b53ae422073c1998c9c1cf253b3e2077074901ce622706dc42c4fa0ede5f718e81181dab1fb0065425044ca95419048e42071e47f41a08d08cc7f1ca01b22018b58901cfc06f9c1b2166463f6630198488c9a07f41c7762c3bb073ec007699fec8889073b14d41d2a077d81c41cfe32100c652307f1948641652c41b04a06b901afc22e678071cdab98a17fc1cb7072ac1cf706780efc18c43b9005320304eb4ed58d81beb00c543504ee41ce14b53bf001df4061dced419b123aca95109041cbf7a623006e90eb58cc1cbd001d22077b8bfc18a9063841de4062dc6071c9aac1b335fea92c41b041834060c01aec06bd81cb33fb5376b87200779c19a200843220418f5063ee1cb706c11b8077bf2994864106f8c1ca22342253ad3b6072e9e841ae106dfcea81c6a3ac62e072e0006af01a3a652ca1b05b9418ed009c41cb12cf071ac1aba01f06a6bf060dc2077818dcfd000696be229067901af206bd01836072ac7cc1de3060e07c99f81caf2c1c69242e5482011c1be1064a56801bbd3aa46406dfcf1620095425054f001508081642c10b05ce590a81537642a041ca33701640170626b7222076f01ca8101c62ca952190418a8 0x43072f1b847d5d76992811b9001ba3073c81a2f06d841ba56a066606ee41ac006e881cf1068b81b6006e90998f8c3c81bb806a6be072e40062d46888366066a41b2b6f506ea41d22072f098c1ba56e1068b41e320b16f1073f018a30ed973805bc81b34224072dc18fa063e1af13894a06a41dfd06e27300a65130402994dc100a7533041b353e51b91a5068b468c9c92d01d36065df295086414e5f69528101ba81b01e24075948f4f881e31281cb506fb81b2406aa81aa206a72e062e0306898fc8894ae87be5d7286c1068a45fc8992c01d20065cc1be7407cc0201cb306a81cb01aa877c069d01b2206fb0bbc1caf060d01a88ec1d63078bc1a41881d2556e0a86a0074dc3718c6016e73f43e05032221b857e739641a047a4ac89b88b488c1f00676739651a04af07d55ee5f298e816bbfa63109040060b418c8d01d3c078a0189b073f959c2859e4ccdb841db818c841b2f069fdbcc19fd06fc41b2706abcfb8ee9e84e1f24740097213049858de993146c1063952c419f93a207b0763e10688ea53146c1071227641c50b041a794e8072901d28639001db3781d370788dd6bc077d8ed08bc1ced062a8e1819f83e40739daf86a05d01ca3067f050054103045c528819650b97438072a5d06416227b723e22723b6a50089c8eda908e80641d26073a08a41b73076b8182322a074c81dfe)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10019bb075d8c06bec1d6a5f95fa06cbceac1b7527f096919e90ecfcc7721075d17957c802c1b2e3aa063e03075fdc806819e9ef81d630f500ca9750402e1770241b723b806bc01c3c6246225356665216bd4353f6074d40201af7075997d57d81da006bbd7a81b715e93b8070ec1e78069ad8816841bf93280ac0b93108041972065b9cf03c9f808954981d716e417c4fa87dc54a041cfa63b67406b941d7a74dc53a04cf50a5d4681430074c1d0a4c6c10eb3f3a74c53b05be400ee065081d791ae011503b418f15801d8c9810762108041bad72b42406237c074f00258c9c10096320043c41bb5067bc19f9932c10b041bbc062d818b200a9735041b6d06ddc1c676f96f747c0087322041d25738066c89fdaf93d13e0f98fa450094320072a50864142643774da93a041be96b000025cc8017772a27336b200743230508820739dab59cdaad0bcae01bfc52b074dd0d40077d9bac9f01b82074d89ccaa01be5068001c202a30b076000450db82f41ce800ca932041c2017c932ca0b0400d10ba062f909c1d8c82010628c19b317906ccc1ba50739003cdb418bc074a41baa068d06a41a3a066c019ea067801d2506d981bac06cc81b6806cf9ba01ce36fc76e271207e86e5081ce54ca81067e41fc0365d44106e881e3b070e819a2062901dc1d0018c40c1070d55fd9cc1e624bc1a8101bf7 0x450fe9950e4137a24007406cecf81dddce0ce55fa6531904cf0006eed085dd432994a0187ca65a05f94021d5101720066b9af4aed5b81c3243c13b37701e841e6406e06cd4ee81ca1426771503885071f4c925f1952810ba654804dc7e994424172901df41a81c7d422402f81e6076d06ce41bb33682856eb068ce5719068116553286c132030bf0006da8f99da819f0066b81c2a063e00779066071e4ff8c0ba078f01b353b906ebcfd9da4d9066e7060c657299281954ca0b04bf02e5442010054100041aa51919cbc09d0d9c0076941b303b47642337ba2f2fa65419049f01d50420106ab3e90c8241fa641090518c9b8bacd880076d1c06cfceec1c6f3f406c8c1b2b06e941d7a5fd629639141eb2432760b050cb182c1070ed1a5ee57b818b96e4071a54066841d2e62d0f947b6ff06be51ade94bfc1da24519a9d7192c1573018078b01db006bfd7e81b6906c9c1d7662506e857e4ef0f9c1a653fa57d06cecedd89912f00679c19e977f6fd537752c61b0559001d4c80120b36c06bd41d2a116b829d0ca014643fca7dc54a05ca41d7c5ed5fa00a99306cd8ec81b7c064803f4b0769dbac02a5d181542c61b06a5f596c153b0019be075ecb9ddd8f06bf81d6d5fc5fd06cc8eb81af606cf1d90fed49de890ed0d41d77074edbcd88c2063f19f97819901da3019f17a21f1952815e3) (cond (Nat.blt j 25) 0x106cf4506dc4369d4e01081da906fe01b6a07a9d4065d16940102c01b7706fe429d2f29d7186c106ba000ae06fdd0f821a306bc4eb81ea206dd4fe81ae90709c1ce1077b01e68076881da6071941fd680196906b9d689685db400ad06dd01b7c06ec01ce007894e3c1b2a2cd95fd018781c1b6607695aa81d7067b5ba101db90a44b95a5a75c63b056b4369d520177106da81e35075fd9eddc81d340638000aa07888b308362101b637ed06eb41b79061d41da26a7075b59e295318ec1068e01e25072f01b2607c9cecd0f81b704706a3077c53bddf98f47f99e81862061919e1afc1e33679074c818be00f653505dbdefc1d7c0029c1dff209141a36077cccfc1e23072e90fc1b347aa06db81baa7ba7b800ca63605fed2b01e60fa65309046d2997d0ec172c1bd073fc1d3d1be1b21fc37d419f81dfa078722537001cb643b06cc01b6a3ef7a6074e81d34074d81b38665075ec1b3c7b60ca6538052a3e99502411aa07794da81d66002801b6706fa50916e52a819335f9009b01fc1b6e064075dc1cb006f981b6c06ce19077add91208766d1f8061a8cdc07b107e06f9d0b8ddd190b8819b557d09fccac4cd928c1ae1001f5e801b6c3f523cfa64219041ae306d8c1be507ad9223d23e2601e5d7186c127823e252865f194e81001e41b7c377954c63b05dec1b3f009754605be0025d4cc1 (cond (Nat.blt j 26) 0x419313ba06b841ae5078f19bea4f106c17ac008060e418e90628c186506ebc1bf9076e9df801c1f3906bc81cae072b11c01c2e06ae81a7e069e81df1060e10ac1c2a070f81c28074b81cee061901db92b3539642a045072bc5e421d4c20157f0ed7538059ac1869172072ed4e508281077fc39c0081aed069e41c23076d11ac1c257e9076f93841c2d06bfc00bb073b81c2406ff01baa06e89ef91c11ad1a91881ae83c1b660e01b0071f81afe1c18a44e00c1db3073b01c2206ea01b7407ac4197c6797a0081b93d41aea3b806f2ed2ee06ca01f000ba073b51bce06d941c2346906b9def41bfb4610bf071f42076c81b7307ac0197b67877f077d8643e47c5ff1681af233062002e41c22469346b81afc06ea05062892f81ea406a90f941aa8073b11b81b6407c8c1ba042506ef10e11a01df70d4d13941970067b01df15b806ba12993cc68420e20e34e84f9064a02e01caa4a91a47b0002e01c21301aa33e4073aea4f182c1065b91981b7e4671ac06be81ba60c18a04bc4e3077bc1ae64f1077d5a901af806ba81df95ec66b5ef073992a13a1fb037150e01002d41bfe465246a81af83b546406df01ba4077cc206ba01afa077dc4a5fa0182806db81dad6a266906bd81ce45f15ef0080b406ff41a7f3ad00c973504025cc88107c801dbe4621a706bd5ed41bf34390b7071d41ce5467 0x42068bc19eb062c4ca01c65009078bd3d01bfc060f01e21060e82e5d4a01074c46841c2507cc01b19940214c901670527641a0423245302f53bd3a33a00608c0078ad3c01bf8060e01dfd060d802a5d14100ca945041d2207cac1cfe7b332f062881d740609018200ed975804cbcbb94b0006b06560b009753704f1cbd88061ec6077f1bc6a57292c17bf074a01cfe070e81cfa06299e8ccac1a22077dc18200e8732804187d87ed95a0657690e8100195f4801d50d010075322041d4c82012ee0095434041e3f074b01c6206fa01bb4432ca0b0418bb07bc018733ab0748419f9078d15f0183f7bf0b395ca43a0657190e810ba073c4d98187500fa64504e94cd1ff0cd40581f6e55e9c3077b81c3d06f8c1baf06acc18b706ca578cfdc1cfd942ca1b0418e41b7068e0fed8e96fc05137a507da8e5e1073e41cf5061cc375dc43a05a801ae4070f004917a307da0c5bf073d65d7592c106d981c7c073c81cf606fb81ebc073c01f691c55b234307589ca98a9d64c8281066a41ca900f0054323041f665bd5b80f8633067fc1a315690628c1c37001eb65ad061b81c3a00db743052e56d81a3163100a7b50ba7528056c8014c80810b14f87e0ca9f64b04006ef0186a07c8c1c64071d01ae0975d43b0569835ae5a75b0759210a058a85b419f600a0619c1bfb7a0065c41c610749d0dc1bb3)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5bc01cb34f906dcc1f62072ac1a73072d4186f145c41b37074bc03254d41068b894b146500843240470097540059a19c000ae061ac1c21061ed4b91841c694e3067f41caf4f506dbc1b2547212273a060b41c753ac069fd99cdf4466f76a32c462975ca3b0654f286c136300506ff81878064f9ba54ad0f81c664e0067e81cac6690dc54280553298e81074986bcc8509cc428156837200943a081e39072a01bfa06c80187406e986d400a6148079b02801fb6072c41ba5463068f46d0025d0c8167854186c07a85a901d72072a01c6212667472407ab54a5d068100c7413059cc1cba57e675066f04dc1eb56fe00407ed01dfd077fd0fc6c31d084241075d0186e061a0025d090106f9c1bf3070a459c1e3207ac9cdc007f079201fb7077e01df4077f01df6068b819e6181c28061983075f818fa062f01bea070981d7c2f742c0096322041e3053e07ac1fd109c406085b8c007d068d81e73079c426247e8062b8187c7f37c1e2f070900078e0253c06f8c1d7106ebc1e2e0759c042d078dccbcd981e2d07088007a4a71f47418fd068cc1d67079b93b0187906f85f954e98865f190e8142b001c81fa8391e90a81e38141e2a0758c1c7906ffc1beb974ca1b0418f2063d018f097ca64a045074dc1a31068bd9a466751c237e0f41f0060cc02fa5705356f333f00a078c13d41bfd074cc183b 0x106d2c18b0072c01cf64a54b2641cf406da9557a4b5071e8196e403290ca01072b41a2d071953a05203075bc7e21f18ca81060c81870001a802990dc127511fdc0068062ac1cf1fa6431905bc61f2992817f4003ac1a2673f6ed069c9ca0183919e9c547f953c61b0400e947b4a83c1cea06d80b570071c01964072901a26068901c3c076d0806da81b2c07bb41868060a8edc5069c1d0e586c1060d9ba9c9437a4425310a051edc003981a23497f140639407c1c6c065802590ca0107395fb1ce099190f286c100389c06ce41bad067d432607ea07b981ea0065f41ae906b8c19a377eb5dc63a041b3e060ac1faf067b1580046d4a2266263074f55a818a1002fd9141c7a067e802594c01072fc1b3506ea41c3107db81cb7069fc1d0842016766f806ba25d328ac106094d07a911b81b3d068e5bd09b81d39061f4187963f3f846c0609c0541c2e062a01c76067d81cbc4e607a851b81ea3282674301aac06c881a343b906cf01d32060e9ca17dc0501c2d0629c196d6f853a46d071d53bc1a29072ec1b3107694ea5d0b286c110b775181924677061e803b5d50153754dc63a0419e83a506cd905773a1002d81c290628d4d91a41cb74fd06ddc1c71067cd1a82e550a01299d8db0ccc900e0709c18a1534071bd3a41a233a30659dbc81cb506cae55328ec176f4b32400b2301c25061fc1965) (cond (Nat.blt j 30) 0x400b977d067b81901ef108182b063b819ae36e002e01d3306307bc1df019ed22207bf0192900c6431041d2e201ef9009752204fdd6f6a5f712c10618c1ee90c191ce81b7406ce0ed7f1908641066ac18ed032990c641161f699281063a800b0074adb07ba1dd019e51fa1f907da1abc814021d48816b707cfc18ee6af6ba073dbf190c641062edcdbf18c4241002b1dc019e17f7752931b072a50c6414b9732002a58d9cb9fd1dcc1b2c065f81a30769075b804c1ee02c282a3001950cc10075433041f3407484f9c1ee8769d975439055901cec068981ce86a5078b01d6a06fa826ad6a66af12172a061a01af60048cf07af0196f771942c31b05d8c1f3706d89db6a530c6c1727062b14a590681529410a059070c2c1001f81ffc061b81821ca95439041cf8064d00259500116e63863d7bd7be542631b0765d086415690749c1b73075941d2367a0789dee5a8c36ae549320a041a74075c807730618d2b8007b8c1bc1d28071e9af818f257c003f01d81cfd072dc1ca3071bc1b73068dc1a39065dc18e964189e5a34be007432005380807e9c0325d1413ea00c9737042fc182106dd819b41418783f706ba01f236f80c1b28527431a05fe962d9f400714b70a600c975704f881901860001bc1b3806d881af006dd81a36001c6707e901caf068bcc062c4207be01ee806cdc1a6f075c40 (cond (Nat.blt j 31) 0x41bf13b17a1067a418687a6003ec182807f074a9efc1968068d001a00fa0a5065ac1f3207d17907cf81cdef81a2f264341827063d9ffc1d29075c41967066f419e1062e82f41f2e302548420106dd8ba818fe09f0629c19dffc2a01fa112e432003e17841fa87bc068b4196907cc32a50c24106e77f1c1f7f4e51018be5b7069e01d3c076f217699281a64c31b04017a0683c1931064b43b654a0195da63a04043242a527430a0449400ef07a07c9cb9c18a1774077901b7206f901a76003b85b4e9c18bf07907c981f7c482061c42c41d2716b07cc000ed07ded107807c95ec41a2223723607e945b0f7ba00c6433041d631402a5d5c15c0369d40100da9540400e83059ce8418b97ac067f41cc1f2023223107e80a4fe7b50758c1f2c064e41f7007ca8181d00875240418f1063b0579dbc4069a1ea418f407bedbca631090418ff75da63a040079ac1da90610038c97e9529430a041870c64310904f643c10b0418ec07bd01e6d060f800bf06a07bdc1e32075a01d22073b9f8018f45e606ec81f6707c8418e47e5060a818e9063adf99f9c3710ca01065f400bd06807bd5e8419f222722607dd402a5d04137513b07c803101d65073fc1ceb7bd57b063c578c19e306ebc025d0cc107d8c1efd06381f841826063944c418e77e3002e8afc183d073c41cf3065fdb881efc074c5e941aa7 0x41ff9076c03a01f75a95c53b041da9061841d7f2c7076841f70064d8192207b8c1e310788418e8063baa570c6c106a9818c025d48c16e86e606fd418ed064e1de4192e651c30b0550b0c6c1429510a04192f07fac01bc0e107db8707e9b2a54c641060e819a65f5064925698ca8106f8c1939063ec0318c4c1077e01ab8063e41a7407d9c19270600f3006e02f41f6a0c1fa2060dc1e3300c632304196a078981f65063dc01300bb066841f681c3e9dbdfc41ba3127ca95429041b2a067981e2806f881bba272077f83ca97429041f707ec6ef6ee0b66e9063c41db7077cc1ae706abc186d078cc1e2f063e41ae90659c1ebb07d881961004b41f6512406ca01e2606ee01ae0065f81f79125075e151d8ca81078c41ae7081db5075bc1c396e606fcc0065e81ae407cfc1e2c06590012a0b5065ec1f62441f761220097547041d74076e8981dc0f07eddf07439fb40215090176c7ad527631a047065d0197662d07cedf07499e1840659819600f662c54da73a0553698e81078801819ac49118000769c1e250780076320044899a50f800fa07db81db3769202879143c86e82b001a70f907db41e7c543760b04010c800177f076c1d9850a1d82e950a01079c41da70758419331b66b807ec82a1d841aaf06ad5dfe4cb182c1061e81fb57fe003f1ed029c1f34068c41a35065a41da5074fc1931))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x590f282c1fa6430905e8819e0005f0196c13d00884e5b5141fb307bb01dbc075d01d36953ca0b058d41b3b06cf419ed95ca63a041b6e16b06ae81f6676c181937065a16c85ccfc8fccf9c1f3406bb003e98d413e8066f4fd801c7f4a181fe70a2ed7a41de2ca9530904187b076e41f610678c19e507ea832c19673ef3f03f13ec079ac1af506bdc1afb068bc2e5506013ec567011e0a06916600207798008282e0041f707d9800c292c0020a4b401f40f907e9819bf7c1fbe3c18730799c1db1066ec507ee827ad06fe41be53e90798c1aef070ec1e7306406ca401f30f807e94407ee41dfe781fbd061c81db0066e99cd94aaca97539051c002e5d5017b213d007c05a9b07ee81e770a0981dbd1b00f507e89642c065981de100954360419ba0097437048c819290d8b41ff00097427041ff14a86b30b37f8063d4186107dec1ab24ab007b03c41f7e5c1fb6061ac1da90c1ffc0709c4e0196b067cc1aeb56b078ad9530c6c1007a83bc1f7c541fb4061a419b5203079a41e65073066843b655201007a131820789c1ae706a8c1ae30a2901f7622c0ed07de81fb2381867066cc1931060b41c2b064d9bbc196712233a064a41bc01e75e30ec07de5207ec402a54d41078e41bf32a3079b41ffc076cc1865066c4ea62c31b041bb806ee8196477e064f43969970c6c13ab0078ce22707eb41e6a 0x10773c1ffc2fb06a10906be43068c41f370789c1df30768419f96eb072e51e4187c0a1d01ab1061a0fb8193a85da74a0428ad0778818f307fdc1fac067a81b38007881d41a0025d508118c07fe41f3c076b81dfa065901a3272706be9ded489ba01e24068c01ff5101c3643b0a1c5aca6430907f190c2410ea067e00071078841a2d07fc8907fd8bd41f39076ad8a40329cdc107de90e01f7643906cb019fa43a1f8006f01b81bc707fd01f37076a41e2706280021d50414fb0c1a287216e1775421760b041fa57f80af006e48fc1b0187d060e4407fc41f3407699f07cb01dfca97c60b0419ed7720a1b1ff90865c2c17f5008f06d81a5c07c9c1e35077dc1de3076bdaa41b7766506adc1a29075fc1ae71790768dbf115ee009753204d825cf282c107e8418f31018787f2007543105085cc2c15286b8001901b7206891a901d7a075f9bdd7a4cf01f7e071f028610a18c1d6c06baa1729928152617b1819f5067cc81eb7bb421ca0b0401d0848107642180509d9328ca813fc07d9c1aff01e3e993e8ec10c1f654243f801c067b819ec1e47b40be301e20217430a065f710a814210191a6076cc1aa7169075fc28bc3002a5d541101f72954a63b0402990d410619c1ae0006895076bc1aa31650778c1b6307bcc8063841c6b061b5dd8282c1c8841865975a64b0419ac215430a0699084241) (cond (Nat.blt j 35) 0x429630638c182e0a0060a84a42067ec1e7606b887881801844a81a380170b01fe065a01a2713e07e847841ae1007f42ac2c1607fa028313818e11428ab0a1b41ab43c2068a1fac1fa6064f018e05401fc0ab0aa2a2615582bc283010286c73a06accd06380a079dc80a2c12941b2f07f9c1e3f0639c1fa506df58a81e65065841ef100ea9740418390719803b69d81062e018230638dfc81938007e42a09fc2b029d3141b2c0a2b428bb6292818bd181e70079981e3c00a95450428c19f2066f80255088107df81eec7ea076f018b2066a419b57e3066a9d2548681066ac19ac066b4027b1f50a40a33c2a18946062e403150c41079ac01950c41079b81873079801e367f7066b41f7a07ba01db87b8062b819ae7bf00974230421760669019ec7bc0a2f01973066b8197c066c000a4281aa8064d419fc062ec007e0a36ae07ebdaa81b250729c826f1c19fb0c1c45d01bff0a1f81f79009652205ef400a12741c2807b9aa01b236ac07eb41ca5185078c5fc828a65fd0f8081f7506dbc19b4064e019f712e07dc46c41ab1002801fc9cdaac1fac0a2957f00310c0c100c4301041bb80679c19f4007a8307d078b5fb81fb56a8064d418b54b5062b01f7307984296e07dc41aad07aec18b4066a818b8064b800c5b1efc010282a0030a0cc00828f3007941ad007ff424fe061066d45a401e4 (cond (Nat.blt j 36) 0x10ef141961064de5d718ec16b50a3a5d06595cc01fb207eb8183b6710618c02e00730ed0c193f06bc428e86f966d064941fad06995cbc196400afc3b01c82064f81af00a39dbe01fe006eb81dfe0a0881963064901a64001d03988e01c41c83ac297c6f6079ec282307fdc28f0701e3700da9700521028a706bb9dd41a6206688192200a943105bd81fbf079f41bb707abc1e7b060d81f2b06bfdae01ca106480197ba64c32b041b7206dc01873063cc18fe060f81973060b400e72ba23406d3c1fff068c01eab089e81a2406becaccc068fc19e6063fc1f2906ed402b90e623306d068bc1eaa06bd87d9707ff81e766a51b7067d0311d073d1d2550a812247ee0a39828bc06afd38c02b706b06ec81bb606881000ad838c1a81ac2ec18235ef6ee07fbc28e800a9531053079f9acca0ba52180428fa07fe4297207ed41f23a52c30b0419bfa65c32b069530cac1749520a042e54860106ae01b680ba7408041e6d06799d298ca81002d42d0ab08981802e4a079a59e04006530305fcd77f5072f819b80a2cc28af068841e7c06ba07a00190c0c10a50c6a01ba9067941fab077a5ea92d4bd9f8019e27f7002d9d2a9701fee07eb018be067c81faa06ea030639820a1cc19626c02a80b51a60ad1f406d8dfd419e001a0b30b42a72216bf07f8028b96300096316041fb50a2c25d4842410c1e62 0x1003099063127003250062b800c41351230032a10659400ca06aac00c2e1906588008bf400846c488058855b322104bc19bb6b606ef448c1a3a061bc010292b0050a4900142cd3069a001120758c00c2c11065880090074fc00c4a0286000207adc01222091261232733cd0ac4ab067942070b1a981cfa073f028600a3f42923635061f81a64064dc4064d9abc0122342ace302b04941ab5141a63753960b043064d1ab4575ca63a041a3f0a0f4026f184122242a0193306eb03b43cc283c0f0064e81a7a004189b8c34a2f4121202a0da028f80a3e81ab106ed41af333f068f88bc3d43d8ce818610a0ece881a3d068b0012033f060a41a2b061800109b08bc0183f81e360060a6800181b6a0062ee070ac0141c28005077f40141e3e004079c400c1ea400207ecc008287900b983c49801e41ec3cc96ff065941af7064ec81c1e330a0a41ff1141a6b066ac1a75061bc19230ba754804bd03078a828f7ca9f63b041a750619c192a674077ec1fb1003b8b8c8f43c01d866fc101e3007fb8196206bd02069a019a8069c8186c0648019380daddcc81fb407ec0183d6730619802e20ed075))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
