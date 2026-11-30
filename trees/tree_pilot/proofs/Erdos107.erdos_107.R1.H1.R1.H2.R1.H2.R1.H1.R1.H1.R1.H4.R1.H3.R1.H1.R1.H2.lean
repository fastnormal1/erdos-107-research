import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,true)],[(3567,true)],[(2509,false),(620,false)],[(2509,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4016000dc9820400b800da9820400b600ca9840400b400ca9820400b200ca9800400b000ba9840400b300d98750400b100c98750400af00c98730400ad00c98710400ab00b98710400a900a98710401003b7194100000017c100edc630402403b25941002d4036e58410030b50043c00d20020ab002bc000023c100cb9630400ac00ba9670400aa00ba9620401c02ea19c100500ba8620403c0326184100d0a200b9861040340325d84100b07e00b97610402402a5d94100700a976104007d00a876104007b06100987650400797c0261d8c101800a98520406c0261d54101900987530400a400c7650040540261d141013009874304006600b9645040069008764304007a007654604007800765440400760076542040000003f0402a60c810040098737040000001f040261ccc101400b963504006a0076534040068007653204007900ec62504007700dc62504007500dc62304007300ca62204007100c96270401002e589410000001bc100b962304006a00c7627040000000f04021d88c100194031949810018c0319490100e00765260403001d9490100a00765220406c0319090101900c64210405c0318c9010000000bc1007651204048031884c100e007321404030018c840100a005321404020010c8501006004321204010010c84010000002bc1003210204000000df04000033c1 (cond (Nat.blt j 2) 0x401260fed878040085d401221230fedb680400c4a40372d481003f83fc3fb6d601003f43fb69601003ec3fb61601009a837261601007882ea61601009983725d6010030fb00dcb420400f00f10fedb480400ef0fed84804023e0dc98480401b60ca98480401b40ba98480400e70fed7480402360dc97480402340dc95480401fe0a765480400be0bf0fedb3804022e0fdc9380400bb0fed83804022a0dc98380401a20ba98380400b50fed7380400b10feb7380402220dc97380402200dc95380401780a984380401e807654380401e607654280401f80dc98180401700ba98180400a10feb7180401f20dc97180401f00dc94180401ba07654180401b807653180401b607652180401e50b832180401e30b732180401e108732180401bf0a632180401bd09632180401bb08632180401b907632180401b70b532180401b508532180401b307532180401b106532180401af0b432180401ad09432180401ab08432180401a907432180401a706432180401a505432180401720765408040170076520804016e076510804017d0b3210804017b08321080401790732108040177063210804017505321080401730432108040000009f0400002fc100fedb404006c00edca3040140372e881005b003f72501001c45a80372e541005a00372a5c1005980372a541001ac032ea4410058803726101 0x100c9f261cc64100ce8ab72e58c64100a83b710c64100cdae590c641009f3b728864100bf7261c864100deffb18864100de7f718864100ddc9d3b718864100ca89f72e58864100a9c2fb2e18864100cacbc661d88641009b3b7148641009abb7108641009cf2e50864100ba661d0864100aa7b65d824100a9f2a5d824100bf4b8f261d8241008fbb729424100bd099f2e594241008ebb729024100bc098f2e59024100bccae661d90241008d3b7150241008cbb728c241008c3b718c241008bbb728824100cbffb18824100cb48abb718824100b808cf2e588241008f41d32e18824100b84a9e61d882410088bb714824100a8e61d48241007fbb71082410089f2e508241007ebb70c82410088f2e4c8241007dbb7284241007d3b718424101bcba61090402a81fbcb96109040225732e184241007b3b7144241007abb7104241007a3b70c42410079bb7084241007b7b2484241007b72e48424100b8ff188424100b87b1884241009d2e5884241001ef2d08424100216f005a45a83fb6ea010059c5a03fb6e60100316e00dcb820401631640fedb880401620feda8804013e0feba8804013e0fed9880402ad0fdc9880401380feb9880402230fea9880402210fda9880401ff0eca9880401fd0dca9880401fb0fba9880400c4d80372dc81004ac4b03fb6de01004a83fb69e01009e43f725e01)) (cond (Nat.blt j 4) 0x100ee4ecbb7218e4100fd7b65d8e4100fcfb25d8e4100fc72a5d8e410119c7e32e1d8e4101197aa1d8e410118f6a1d8e41011872a1d8e41010fd097661d8e41010f508f261d8e4101087261d4e41010d0e9f2e594e410078f2ea50e4100fef261d0e4100ddbb7190e41010b0dff2e590e4100ea47832e190e41010b4fce61d90e4100fc661d50e41006d72ea5ca4100dabb7298a4100dcbfb258a41006bf2ea58a4100db0d93b71d8a4100e9fb65d8a4100e97b25d8a4100e8f2a5d8a4100fe7b61d8a4100fdfb21d8a4100fd469b2e1d8a4100fcf6a1d8a4100fc72a1d8a4100fbced7661d8a4100fb4ecf261d8a41005df2ea54a4100cb3b71d4a4100eb7261d4a4100ca3b7194a4100ef85cb6e594a4100ef0cbf2e594a4100c8bb7290a41005a72ea50a4100bfbb71d0a4100dff261d0a4100bebb7190a4100ec0c8f2e590a4100cb45932e190a4100ec4dde61d90a4100dd661d50a4100bc3b728ca4100bbbb71cca41004eb2e1cca4100db7261cca4100ba3b718ca4100df84cb6e58ca4100df0bbf2e58ca4100b8bb714ca4100d8e61d4ca4100afbb710ca4100b9f2e50ca41005832dd0ca4100cee61d0ca41005a72d50ca4100be7b25d864100dbccd7261d864100ac3b729464100d98ae72e59464100b8c3eb2e19464100aabb729064100caf261d064100cf8ac72e590641 (cond (Nat.blt j 5) 0x1015a21ce50ac10168159a1da4cac1015921d64cac10158a1e594a81015821e590a81013fa1a590a81014f21e550a810169d0dd94a81014e261f086c1015ad2fae5b086c1013b0cdeddb086c100bf6e13086c100dbad0f086c1016b1968c8681014b21d6586c1014aa1ce586c1014a21ca586c10149a1d6486c1014921d2486c10148a1ce486c1014821e594681013fa1e590681013f21e550681013ea1e58c681013e21e54c681013da1e50c681013d21e588681013ca1e548681013c21e508681015b13ba1e4c8681015aa164c8681015a1d64c86810159a124c868101591d24c8681014c50dd946810158151cc8681014f9518c8681012fa1e550281012f21e50c281012ea1e588281012e21e5042810148d05d9428101484c5d94281013fc85d94281010b7b729da41011c3fb25da41011bbb6a5da41011b3b2a5da41011a89bb2ea5da410138108fb721da41012f89ab2ea1da41012f128bb661da41012e9283b261da41002275012dd1f50972e61da41009872ea5964100fdbb729924100ffbfb259241008ef2ea59241010d7b65d9241010cfb25d9241010c4fdf2e5d9241010bf2a5d9241012948db2e1d92410128f6a1d9241012872a1d9241011fd197261d924100faf2e5d5241008b32e1d5241010ff261d524100eebb7195241011c0f8f2e59524100edbb7298e41007f72ea58e41 0x6e1f18ec1019e261f18ec101186e1718ec1010fee1318ec1011d6dd318ec101282d5318ec1019ba61f14ec101a857d2e5b14ec1010d6e1314ec1019a261f10ec1019ed7bae5b10ec1017f119eddb10ec101282d3298e81010aee3194e81010a6e3290e810109ee3190e81017c9daea4e81019b65ae1ce81019c21daa4ec1018d21d658ec1018ca1d258ec1019a98c21da50ec1018ba1d650ec1018b21e594e81018aa1e590e81018a21e550e810168f713b0ac101a9168771ba8ac101a895ff71b94ac101a815f771b90ac1018ccf9ee5b70ac1016c0fa6e1b70ac1016c8ffeddb70ac100f86e5770ac100f8ee1370ac1016b0fe6ddb64ac100fdedcf58ac10108ad4f58ac101182cf6a4a81010facf6a0a81010f2cf660a81010eacf65ca81010e2cf61ca81010dacf654a81010d2cf614a81010cacf5d4a81010c2cf690a81010bacf650a81010b2cf610a81018e31b590a81017ad4fae5b28ac1015b0ededdb28ac1015d25db28ac1016c261f14ac10178d4dae5b14ac1016b261f10ac1016fd4cae5b10ac101580eaeddb10ac1016ed4bae5b0cac1016e65aea4a81016de5ae1ca81016d65add4a81016ce5add0a81016da1daa4ac1014f25da98ac1016ca1da90ac1016c21da8cac1015d21d658ac1015ca1d258ac1015c21ce58ac1015ba1d254ac1016995b21da50ac1015aa1d650ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1b8dc74a0405e0b5dc74a040579b8da74a040571bad974a0405bab5d974a0405b8b5d874a04056bbadc64a04056fb8dc64a0405a5b7dc64a0405b0b5dc64a0405a1b7da64a040567b8d954a04057db7d954a040563b8d754a040579b7d754a04053fb8d654a0407a56f8b96ca4b040726571b76ca4b0407a6876ca4b04072256db76c94b04052eba9c64b0406eeb97c64b04052fb87c64b040762987c64b04052bb85c64b040561b75c64b04073c987c54b04076f6e2b96c54b04053bb7ca94a0406bb76ca94a0406bcb9ca74a040562b5ca74a0406b8b9ca64a04053eb5ca64a0404f7b8ca54a04052db7ca54a0404f3b8c754a0406aeb9c654a0404efb8c654a040525b7c654a04073596b874a040738876a94b0406fc875964b0406fa879754a0406f8879654a04072b4bfb96dc3b040526b54dc3b040773532b4dc93a040522b5da93a04052eb4da93a04052cb4da83a0404fcb5d983a0404b5b8d973a0404f8b5d973a040524b4d973a040522b4d873a0404e5b7dc63a0404f0b5dc63a0404fcb4dc63a0404fab4da63a0404bdb7d953a0404f6b4d953a0404f4b4d853a04047fb8d753a0404f0b4d753a04047bb8d653a0404b1b7d943a0404bcb5d943a0404bab5d843a0404abb7d543a0406b962cb96ca3b04063a4a5b76ca3b0404b0b54ca3b040464ba9c63b040624b97c63b040465 (cond (Nat.blt j 8) 0x40061b2e3fb1a8100186ab8fdc6a040061db65fb1ac10018ecd87ec6b040061cb25fa9ac1019d6ea771ac1019ceea371ac1019c6e9f71ac100186a671b97dc6b040063819cee1f71ac10018bea87dc6b040062f018a2987dc6b040060e1a96df729a810018600609ae5f29ac10018b6667b87ca6b040062d0187a987ca6b040062b6e5bf96c101e9aebfb568101fc772b996c101fbf71b996c1018deea3716c10018a3637b96dc5b040062858d6e5b696c1018c6ea3596c1018bee9f596c10018e7633b8dc95a040063959a6df7256810199edf6a56810189eeb661681018aee371d6810188eeb65d6810189ee365d681017feeb61d681017f6eb71968101886e3719681018dedf7196810018657b8b96ca5b0405f4ba9c65b0405f2ba7c65b0405f5b87c65b040060a261f196c1017c6e329d6810189edf29968101edae1bf12c101df771bb52c101def72bb12c101de771bb12c100182f37db96ec4b040775dc6e54b0405bdba8dc4b0405bbba7dc4b0400609d6eee5b712c101e916f6e1b712c101e997ceddb712c1017c6dd7712c101ffd6cee5b692c101e817b6ddb692c101df97aeddb652c1017a6dd7652c1016bee17592c101fd56a6e5b552c100183f5abb8dc94a040060f5786df72528100183b5ecb5dc94a0405bdb7da94a0405e8b5da94a0405e6b5da84a0405e4b5d984a04057d 0x54973c52b043eea12010fba85805891300c521306a1318ec1064daa1718ec10fdc758051060a01864060e97d17993985c64b065f194e81167494c5882c108543180421d4c601c7543290725d4ca410a9754804073c565060b41b97f4bc01825065c56d59c4e6ff6bb7684e0523770061f5ce81c13060ecd0873108042a5cc601973c42b07b65cca4100c4213043f65d20107642180725d0ca415e397c643a047f50c5882c108743180407305a90626af539060857c4b901965665076210805bc818700fd98380660f086c1683f661601985c63b05f984c63b05ca1cd92b9cf818a9061fc032a1dc1973c21b069cf086c15c3f65ce010fba73804210c42010853108050dd88681537621a042a5d0e010a9753807b65d0a41d97e54b07b65d52411421d08601e54210905eb429d50a014e80f900021d51011e70fba87dc5b077150c6414e47a6002a1cc60100a873404c5d882810a831080406ef060c01e41d41943f7192010760fd9848043ee1c6010fb8738043ee1d2010fba87804ef56a0ab53e81a5fe9fa9ab32610ca415b30fb84380448c3f4bf42a190a010a84218071908424101ffaebfb668100196dbafdc9a0407fabafed8a040065a5abeeb7262810018e1cada98a0407f4bafed7a0406afb8dca7a04006585ab6e3725e8100193fa8dc97a0406a7b8ca97a040063d2e1ff9ac1)) (cond (Nat.blt j 10) 0x418a96396f50b273f065dc19a70619418777f4064fc19350b806966f2aa07d06c3879263194e81182f82f01fc3bc1f950dd8ac198c731a041f99e329d4ca411c2e9d520101ee9fb81939064bc2c83e81971066858cdbbc2b0182d5e3062ad9ec2c418b97390636692a4066206f81a9ffc1dc21508201060fa63190e810ae0a898c743a042981a19882d41aaebf71e810b6ca75429042e9d4e0100ef40371954163316c062ec18754a4739fe52109069d314ac100fe655042e9d0e01ba7fe6b0407e0064ad4c83f7216010fdc84805ea96cc187b6236f3063fc2f019bf7296bf66b281f1db41bc19237894210f086c1063054310804010c40817a15318ec10854108054b551d88681142a1d52013ff1a77189018660019b77a25fb6b70747656eb7210076200056a818726627ad525568063d9ed419f206d1b506b0a8421060d02a1c820156f528067a4691800652030421d48201665d710ac1061c81fd4dd90a8101ebc19b077b5f46b006d73e7a74ff3c1e01e81f25d3086c1060a568c186b63b3280a9310805be018fe063b9fe0019080c162726293c641a042a1d060108742080421d042014fc974c52b07b590424128b3418350705f307298c654a045d41cd50d886c1975d64b0421d50e0101db55d8183e62e321060d819a25e66a27dcc1bb1de53c54d018e27a107d07b513d40325ccc1 (cond (Nat.blt j 11) 0x1739621a05ce59068100b8734042ea1ce014b02ea0b83108043dc3e60e5086815f133a00a9423043fb2a2016b1eca9429041833016d03f2ebfb2681062b00060e8182606694197b67f62f5ed5ac3818f73c182c356984068edcedb9c3e0ee9fa418ef0c3c82943c05983b82ea5ce01002068e4182467d7390f67e70659418380668d6a8197930d060a8b0d6b84e18b418f56e50fb3b80650aa0b80ff0ea0fd001964060dc19a25a90608c19782cc060a4a00eda95056b04d86a05e04d43ee1c201136344dc4e13d5b80f958c8193206489f904e9bb10bc4ec8f48ed5cd4e50dd3b4018840417eb13d7b9da9ec6b044ee1ea5868100a8644043f6a1e01da8ec6b040060c8182e065e5681fe8196f00dca850403f729017fe060ddfc81b44e2ebf72281066b8183c486845f45b44a83f7196017f412b0fb8728044ac4b03ee1d60100ed9650539dac8edcec58917f81924063d018ea7b66bec98532905ae6a5b70ac1a96dc4b042ea14e01a96dc5b06ebf716815254b9a85dc4b04c83b58842411280854218071950ca41a54d62b042e950e0101f81b126065f419ad060adfe1f997bc18b75ad63f7656fb3f26a70b80bc062ec7068dc039908810b106a1f91f1fe42109043afb508424100fe645041875596c4f068ac79a9d750ac106306401f8048018255e9062c5a842d818b5060cc2dc18bf374 0x10962108046a42988420177752c06c8dbfdcec1961064b50436210a04e0c2ea1d2010637a53e83e42c595501c914a419e6778067a81b3b87a963a06a1f18ec15610a8eca96290418ba7bd6ef87a210a04e0dc870805d24842810b8740805df61f29928107431080590e886c101be41ec1b9bf54e0507f187062c9ed406f84fd4a90a96438041e41b002a589416fa739210a041efb2a4864100a92130418ac7af001d50c201759430a05cd82e1d4201001a2f7b206ac81aee481a01844061805bc1908420153cec94219040068b01a28065781987986f81aeb3df6ad065f5d9403250cc17ae00c7213055b82e1c86016958d5e4da4ccc03150cc10649d99d1d8900731020545ad4f713f536421a056c01d4c42014710ba875806a1f10ec187a943a061e9086810666f6067061e40068801a5a1ba062d419297ed06afd36a1065c5ce50d8193f0063203050cda00c964704019081814770032100054c5902c10a613b25082417f35a44ea1dc6588281010536420a05d658c6815760b87518042e1c420143a719530a0419380b7531807b254ca41227014d890fec9880491a9063a01aae00dc64505dc5eeca0b87308042e1cc601739620a0401d8c4014ba316420a05f880441aa70d189dadabd7f44a04881cc0401aa6dc6fe4b05181da59f57bc4984801c400f900642160419ad062f45f818b5176)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5ed1ee8025cc44106813b00ca8520522d1cc1b42e1d4e0100b875405d4e586c1759643a042e14c6010b854380616a58e810ad0659a172a4e81062d9dea4c6882c10611b30b2004803fdb949f44b01aa40dc8738041981d0b87a965a04c0a8065861f2a5681062c5dd654e886c106806789952882c107c739540a0400f90076540042a595201464782842e1d0e010087535041938749653a0401d4c48176b289001af85f10097623041b6700b9321041b3e072063b1684032884c1771065bc197f06dd5eb5de5ad09b01ae306bc4029d88c10ab7bc0076426041a717b706295499f77b0fd681d41dc193006285d94640f50025950010ca6548050e13f0197d653a21b053067e9d254c6810e40148dda819687726ad069b094310dc875804021d4d810bd76e87ca63a042ec3fb21601631a20b045d402150d0185ca64a041c8055f015754963b0444f1067e1ba6543290402dd51012fd002e1d52010dc8748042e1d0601007541205952886c187ca65a0405a35b37b2475007632405e9538818f6eca932904087a964a0538da471063cde88067422c0ba8708042ea1c6014c1d57d0fe8fd801d508812d50d882c16341c01d0c90100b4322052f0ff1e9fb24c8241416320a058b01d50420101ebc2dd0c201ec9432904cb004bf0b7543807b2550a412a1019907f01a2371da5fb41b60067bc19eb (cond (Nat.blt j 14) 0x1839621a0474b207c85ca74a0615298ac106ba5d0e98ac15c29802e14d01315420a046d401f721d5298ac13e501732a064f458899c186d4a626aec974290403b25d41078547620a0418f02387672ff069c0019084c1207c42e150201235ec7542904df983a61200a97418041862819540a05ce02ea042011aca8c741a040a85c64b0616a5d2811a8733001b3e13973c2f4067cc02150501859721a04191b2ad859743a04025d0c812ad1be7e9a85c21b06169886810ba943804681fa068419b3001b3973406bcc4b018394b80a92ec137062f41908941bbd0f1065ad9f819eb060dc19270671660682a8517620a041a82e1506010b851080616590e816e4500324c8415f907c48d0750b300b874404a8505d88281382d5042010b84108055e98543904fc12d8186300ec94304192c076320804298c820100e984605dfddeddb403aa10811700668e12a586810e9003ec1826060a02bea1f192c100a9623045b1ed0398197f001a79720066dcc859431a04f942e0006c901b230629e165886815e76b100ca967040372990100ca64604032a4881063a002a4c841060953d215258ec1859631a0450b54318047883290c60146606d00a64370402650be602f0006cc81b7a0ae064a18edbc4aa41b2006cb81ab00e97f67fa06006ec9c7ded9eb96f5fa81a20067c019bc066b1e6d4e4e13812c 0x1060adf98df81aa9061eda0f606990c1a72c18fb24af4bb45a01a05dce9906c2e10c201ec97529042e8bf0025d5081849753a05ee8cd82ea55201849531a06a5718ec102a1f196c10fb2281a2001b2177c060bc5845800061c06ccae1a3ceec1964076063801c6c06081eecdcc2e45a45a8888476d17512716c1681720b74218045b41b2f13a5686283f616e063cc5d9518c828177b01ee0dc05987fddf05c85a4052f060a8ec4ddc1afc7fa1f7063b01c7442d062e978cab4ab81b2a062a084a701ed81a7977c762382b17894b81b29090b072ad4a60629c000b87020479c02e1d18100b74050401d0400100dc13b10981a4adfb1d0ca41160087430804006ec87f019a01a52aa305a819e67ad069c01b6c064d81b680b52d505882c11c5060fd66952988681fe6541906125886813b507f4fd00eb04a84bd0904ac4a1c902dd04201007d5888d12cdcfea6a07fa88424101f98197617b2a0075420805e88ce81b611270975418042dd50601087541804eecfd44ec48dc8c3721c6011b112d0c1aad719540a046ad99c1ec196c1240be007acdb325f996c1ea6542907f9950a4197ca65a0772bf9ac1001b7b0a606ffc4cc19ad77632e06e941bb3068b41a6d06cd45b81879063fd1065a49cc99d00637e937a3364b206aec9d818af39b0dc8518042ea146012c1f019f27640609c02a58841)) (cond (Nat.blt j 16) 0x11f32624607a27a406ac8019484c1068a018ec4f906eebb690ca41140261d44176d875a43b07b25d5241701baa06cf92b4a8c1b09e9acc0060f81af5162270172104b81af9517640a04186c001c7d1a7436060f01af3070e819615e016f26e1704d6201a7b759621a043d8ebc1af60b54218045c418a953c12b06dfc03190d41ec64329041971ec6320904150c820116000183506bb0f070cc1bbe06ed815084201753962b0614e58ac1ec64219041aec0b85308054ca17719281065e14dd8428100b542405bac1a3a0b521080614a586c1003e4588becb841a6906ed40423060a41ae006bb01c271ab73540dec654290615258ac14754730dc6518061f7196810b752180402dd49011be00b85440401948441069801bac06e882dc84201843962b05ae5dddb068b150d842c1001f07ec64209051a80319514100fd05f1c981c6d060fdfe81af106fe0ce8019508c1073c40150c9410b754280401d50d0146406d87b1950241ec65329059a08bc8e8c5d5028106cb08ee0e594a810a1ec65219041a300752108040065e0a77b09f841afe3af1fd2220090a962080419767797b37ed3a506ac0794184ba818f0069ac1b070098741054a15caa5f192c123f1fe00fba84047e02ea5c60106be2ea7f9ac106e070001c28084c8182a07290af419703018fc482edc16b06943d0018290728caf0196f (cond (Nat.blt j 17) 0x42ec1be37221622f0001cb335dfcee81be400965210419a57a23ea065841a37072a8025d4881087521805ea846320b00a3ec6543904ac81d508601070841a98b14f098419ad06a9dbe81bf30b506ef5bf04f0ba800076521046069ecdf0197f064ec1a314a0062990f81b69071941ca42292671791ec22a1e43f9209d82e10c60117b849653a04183c0b11ad06fbf2a1d4e41875ca3b04bb419af26706c800073891ec18a106d901c7f1ec4888c1e5eb4a241ae00f9789fc46297bf174225ec65209045d905d48281001cbf062851e01c7c181abd060a909c03ee61014751e8682e5c8601065d418fd4a406ecc1cff36006f8718f94ac1c97e52b058e81b7906ed4af9ea8ad40071dca0710dc65480403b1954106df11c47e5e8c187742f06db81c36070881bfc06fe88d42a3b150ca417a6067ec2996f06ccaf5ef029494721bc067952a81ae47a4222a87c54b041bf4eda5109041d0842012be642a51b07b2a5964123b06bbcc011a8187042806c9c1b67070bc1c6e0739d5062d4c0064212041aae067d01d6b06fe01bf406fc9e77f839642a041f4f806acad419e557e4fc06884032908c10c6814dd9068168187b06c9c006fd01ce2062c1ddf2a1d52411a807b2b507aeca96490437194e0106b9994e90ac100dca65047b40072981cbc062a8a1b043f06194ff41afc0718dfc401d88481 0x1066d41927ec9743907b25d024146a1e443600754310402dd010122b1e4067e47d57d0797b190c64100183c0064102045ac18b9009641504c27c5b838027e2f2061fc18696730b75108041d3d067cd4590828106bb8012f2fe759421a042067c10ac192466d336337009d9d65906812aeec6410904ccc79c006776906bf935337b93f406ff819e07b1234060c41b20065f01abc4e10639d1fc1ca62a81ba22d26b4e306cd522692f9301bf606ec81ba2009741104f201b64a94c21b0421b935fa44001b321b91ba5b05ae1e1eda9629040eda920907b2a482415aa32b1b5066a46d00071e32b6a4a8106ab4400a92030400699c1ab1062f01b73072e81979064ac6a90bc2cc1c211ac067d46f4798006e981b76061d5d0e586c1741920b05d52486c1751920b047806b069c19e41b86b7012c18d9f0f963a06cd08dc1c4055e9cf881bec066b8196a4ad4af062d51b41c74072cc9101d2c1fa63d2370b9754804a908dc9d47e9fc03c46f72a1d4a4106df8bf87ec9e03801b3106ff819e0480181cfb49ea0fc019674ac062c91a81b69072c02e0a070ac1ec52b51e52e41e6753c21b041d7c1e8ec651090468468019b55e0859421a04fbc18e86312fa2fb2f906cb419aa001cb40b42b7072b060709c99de90fb029c77a03bb06f9419a70658c1a39062b81b6506e7e46327200eb2bb066cc1bf9))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x51e81df5067c41a2d070cc1bef3217a8161536210a056842dd4c201069bccd4ca72a1cca41060d5d648428137b32232306eb81ab1002bdec41b2406da01b6607b0b857d069062ac21b02af1a41a9001b67068062a8192e06fc458c2b9ec01b6507a12957a57c060810ec1c650689c182446c0678c1ab906c8d4a13981be5074b01814a81b7c145c4984d80206fa419eb064f581e64a21fc46e6818302651fe068cc8bd8b87fdc01ffd0e81c64068985c0c90182346b061dc18801d040811a6759410a04cf819ce897cc1a40074bc192a4e206d8c2a818207ac06d851a01d95e0495c06bfdff10dc1c614200b752080548c8c41ba70e41c5981c38118e56dc1a2406ca002a5084132e719420a04ce80074ac1ba40e11003b2a50122d064952f41b3e0a57fb7a706cf118c1c55cc48171df5717ef2724ff07391aa49e88e0cdcbbc8ec18bb06f2f122e1f52262b000754330400648c1be6744e028de941b3a06f56f7f946106ab93ec1bba06ef82e5d4e01066fc19314f2325f299281475461071dba990ca41237068947c40074901fdfa4222706df418c1aee001d3507e076c402dd89c1076b802e480c100b720705df41b32061941af0009620004025841014f392b870a053d01b6606cc52061d018f806eec4b4191591fa90941c2f067c5fb90d819ad06a8c1baf073d84ec8acca87341bb3 (cond (Nat.blt j 20) 0x10096510042b82b4eacee1c64c42810b5310806a4f086c1727006a8e9019a11ae001881b685433069c5065f819676f9070c14d4db1d658828100f89f0607f1069a371bf96c1072a50d80781afa36922c065c54a41c2806d91110523e1fc0b94218042227001db0701af822a069c9aad3a55ccf2ba06d888a51b0196f5270709a165882810ba8508041c641fc075f01daa06fac193d5310688019b46b92221fe974a62b0615298ec16ab073907f48cca887f87fcecc0076ac1d705c1b3d0789d180032594c1065a41c2c06bc891e1071807e2125882812b3071ec1c6d6e46f00fb8408048f48ed065882812ea071dc19b952cc9e654a041caa36d415320a07f994ca410e07a30bf3ab431520b040381dea341b7806ba81b34065853e41c24074801833060ac19f646e2ae339271071e05068e81a361ec1736bd18a99ba41c2e2612e43220d6dc690a9cb941bbf4b4235067d02f48dcac82fa12594681062c8ac81a6d1a10bf376072ac00819f430cdc31ea077a0b06dd8183146c2e10b64ff17c00b0779ca06dd4183046b071d41a3706cc419f33360096421047a05bc025950812a1067cc5f08f01a3126c064f13d01bff0a953e067bc1bbaa95c21b04c80e9aa31952810ba8408042ea10601849510a06125d468122400206af8bccbc819ea0019344ec074c94b82d01abf7fe067a46072f41cb9 0x10729cfb802ea1d8106a9819fa067d01c6133a065ec99cbcc192f064b4186342206bc81ae45223fd6614c1cfe00ca977043a75c64b05dc493212bb2bd00e52406600c9755041d363bb654ca4187a954a05bbcdb4afcaf40077b41dee07400c963304d07b8c1e7006ff81941bba07788fa802ea1d015723a737437542d065810d15e01834066b0196c065c02e9d460100fec65042dd0c601062d41a7afe631090402590dc14ee75a964a041cf7065b81d50c60133f06ae01aae5fb060ce55318ec14f16e60a953180765798ec1001bae066dd5cc1aa8068e14fc1d2053d06bc1f8c006a8cae54b4c800077e929d299fa4ab92a8c901aa6069c01c705712f22e30ba85480404fa87c643a0401d90c812a63f02fb071b0c5d0828106ad40076e01c3f45200c94210418fc067dc1e77061e8fc46e8025908813ea068e18d4036591c1075c55a01baf0749c1c22ed9432907fb10ca417fe7e8073cc1ae32c192e064d0388fb03066e42a594e014243ae3b03af7f9013b019bf076dcd3fc14eb402594c817ff0ba953804f901c1ce54428100ea917f4975c63b04ea8df95a5d64c428106fd10eda964905cd40076a4032484c100942130538819b53b5331066e5c901bf0069ffb6a50a410ba975804fc06e05753921b048ccac8dfc18f9739651a0401d440810b10018e6072c4eb0ec06f82ea546015b9)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x142c36906ab01ca3eda9639042072c81cb006d84ef0cf4c8819e8324002fc1cbf06da01d7806a9819f300dc6330403658dc1077c81ca346906a882c819e7167ed93209041f81b351683e512632516c6fa001e350bb07caca0e707507ae01c66070881f29077b01dea1c03718d4106d8c1d73075bc1aab06a84187e069dd1981ab12623730a94218041927067b41ec1c3006cc82a5906013e13e24fc7b085a964a050b8372a160106a8c0078bc1a2107c94406ff018c189a301ad5848077c81cec094f06061d428cead7a400065435043011d418a406bec2d41d3d4ea001e2b0bd7a11a21a1001d6f074e54e4db77194ca4143e679001d3f06807bf81eab070e41bf506bad6990f54f4021cc4815e152b0ba8318041e94b41d3706bd6a3194e81263532534001c6646d00dba910418c4470071bd6bc1c6b076f81ae8dcfba8a0549d4a00372a00143a529078f81afe075b94b14bd2c8007880b4d4076dc1db5067c8706ac42a58c6010064312041aa13a453c101abd06b84bac372a120117384a963a040074c81b7e06fa15e53990c14c16d5fe54c8415bb4ba4ba80078d45074c419ec06df41be707bb8cfc8a15e139419ff42f52f0964218056cdfdd4c01af672f537974c63b042e5d06016e92e52e6001df2077d81e3124a067a01dad581eec079e41c273ed06de41be37f87f63b3076c41cb3 0x48841dc1d6c07ac01c7807a80a101dfe3b1007432304a99db87881cf206daf6a1cca416274be001d3b3ac42027912306d84007a9c2ec1cc39c1eb007af81c2a071d01b666a56610629def5894ced5c803298cc10fa076f57902bc66ba7e05b40e3754a63b04025504816f80ba9418041a6da94c63b041cfa003f01d3400b985104cd82e5502013a3077c8e943addc56da165cc681325368a85d94b04d941ce50097512041a6a0fc7601e50e98ac1073cc1b28001d2d077948376181b396787b052b5b85a80954318050dd882817b2362519430a043dea57192c1073b81a6006c8def0c880075a002610c411ea0749cdc02e50c601079891fce84aecd8002e5d101759431a04cec1879074983b145d08281517430a065d328ac127e0fd073981afb070dd0c990e882c1001ea707d80025d91c106ef01b6a6eb0a50097433040190c4015a33650074312041a77069cc847437607cb51cccc85d81cfd517320a04957d001e65079981e81eb7079ac2f81c3307a9c1a7f066e818ac7e406bbc1a7d0075417041daa06d91dbdb9402a590c107e00543120401d0c401067981d714710b97318051b84072e6a5f18ec10a82720e5134064c3fb108241001b33068fc7c9ad0007ab81b6c075f018a709eec1ae607a981db006de00078ec1b6b075ec183406aa41d770b40ba9218041cee079801c28438467) (cond (Nat.blt j 24) 0x4606ea41af95b562406f9c182063e628073157e0ecd6d1d5318ec1004310004ed9c91298c741a041be000fa97c56b50001ee516b07ba81efa075e01eaa072c81fa84e70f9071a01eba07da01fb907ad06074f455ac0a307eec1cf610fd98a41e7e4f700ec98404e07f0ec8758043ec1f13801e13bd3e028c3ace4a10a406f816e838c4f81a81d2b2a30621fb7a5001ee207d941eb70f60c1d3a096a41fb8073cd7c1ff0fc01bbf07d4b4001b6a68fbc007b801d730f407cc41c63079cc1e6b079f41d2c1d6a169c2d0c4201063a4f8c1b684373ae3ed075d04e96a8dd41b740669d51884281547310a041873eca2109065ce886c1001eba160079bc1e7b4ec079cc1ebf07bbc1d6d0729c1f7d4bc0ee07cf41fae07ec04073ac1e290f20757787fc42906f4e63e80e2141bb75b1061943ca2b05f072881b66943a20b04b06a42b3a23bd001eb507adc4f41ca407ca028c1d6a4e907eac1fad07ce81ce80f707b0eb07de92e41c81b02590c6010065437057881e70074842f41bb27f14e407af81eec079b90916b1c3cf8cf992c8031d8cc107aa418fc3a143222a281d2c069f853b842c0dc854804df0a901d6812e547631a0419b2065e81b3f071ee17298e81424001d7107ad41e233b60fc2ac7707f8065d0ea81c7906cf5d06882c194ca63a043650420142094c631a04007aac2fc18f3378 0x1001f2c1b22c5802820681f79666070a41d90c601167073e01efe07c801f7207dc018616a3065cc1863060fc1971079e858c3913c01ee66bd53d079c12943ac28210f7075dc589d84483f990ca411670fd0628803995141d65e64b04d88182a6354b34a113977e06aa92c54d6a1f596c1075bf6a7996c17e80c1d7e72c06ecc1876543a62b0400e50a3336719430a040076a01f2207fd9007dbd8f01bff070849d41cef07e943ac3bc1c310ec07a8c1e61078ec3dc1d3306dbc18fa07ee46d17c8f1c18a406af0df52c9ce044b136495c641a041a7d1a152e081d7906db02b0cccdfc006d841c2777610006dd01d6b063dc1b6c073f03a80328c8c1067c81aaa654a32b054a9dcd4941b3e32f075d41b68001e3b06da51e01f790065323041e3806d811e0ce8fa12f91e41e284653350cfac9dc6ca1d70cac1073dc0078e0193906db81d6506dc01db6063c41aab1b40e400a932305458c828106ff81d6f06d886dc2ea5d201749510a04007ddc1c23079d41d25068e01e2f072ec3801b370c4001f7607f9c4072e81c22079d01e32078b81d2406da81a376a50b70bf06cd8018c40010a9610804007bc01c731241c2f02001f2a1315b663a458ec18b50075435041b77180361d50163b06ea10c81bb406e801da806df99fc3c95b4036a1081a8dc75a04007ba83f81c6d072dc1fbe077bc1d7d))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x1076c0a80283c07607ed5a881c67112c8e881e294352be4e6073ac1feb3a44b5749530a042141d7807bb08bc1aa72be070e00081d330a0f19cc4ec4f0007d95a0641790731a10a0e4ae01ce8074c81f3807fa01ba406e8bb5950a41138541dbc101f334e04315274e22ab066a9ed984e3341e216f60a73b34ff075d50d11f1e3b6076b01bf527c06f099c4dfd5cce81df000a5749310a0418ee1e6001b3e06f0a0d4ad16481db907390019509412f817c134074b53ac1b7d67e7c1fe306ffdbe819607b06f86a062c2b11c1d7106cd8d00b9846042e50c2010bd1002a61001077f99881b2f1296e966f07f671ed975290418f26a3007841d2806906de1eacedcea85dc4bda064ed06790a0bcab8c6f3a74c63b04742a2b06f41630097540041bf8076c41cbc07cb99f8eac1ef456b076945c0eec306fa8190dcea5f196c13743713736a6001fba072e81bf6677075a01a7b5819376f106507da81f3c067669123074eb65f996c107866a973c61b0418eb013062170074841838064e8182207a859fc0150c8c10ff660076b44ab69d4ca41ed7532905795b9c007cbc6d81b6d072cc1cfd07c941ee543207bc41def5621673b273609cb9e801bbd3ac3b83a037f3a2061f9080007cbc1ee407bc01ee84ac077b8032a5881072c41cfb4aa3fb4f14ac0075402052b01c0df0e88ff52b8dfc1bba427 (cond (Nat.blt j 27) 0x72a4c8241237001f7f0a1cc1d6c074882b41fec6b9071f81f81d1af5b4e9281c3e77d7396bf1a8174231063cc18f54be12d2f5201e603b90aa111e41c2c077dc1a03f8eecee03f5bb54dd882813b9419530a051b40141e3d601cff1c1c3b6bc171063c81d690716ba12507b065f1de81e6507aa4283f57e0aa3ee46c2330b52315c3e85cea7195281077cc1b65070a0329d5201753a62b0400a60c1cfb070ddae05b5fa19901b6e0a0b41ffb076a59fcba54063b8bb81dc197806da859046aa0ba6ac5b6064ba12a5ce81719f1c8c0481ac2901cf94f24630c5898f9198252e3e816b078cdfa00069841c264b4071a1e841ea607480007dd01faf0731a80a24f0066e81f632bb0694f2461401cf7075841f79078d49078e41fc70a1a8f16907a8c5add07fb01dec092e4f991891900068dd1b41d3c070812fa5f298e81653a20b0539105d4c281849631a050fc007db83079078bc1f7306343b2e406d1a207c4ea066d01f3d2b529ab01cf163656a43e3e0068c91a0207bcdab81aae0709c1c6107798b941ce906fed2e92e40241ec6a41ff0162075f858164b44b9077952e01bfa001f6c078b41f7106b1a007a4e8066c81853a94bc81a8074e45749631a041a2f5354650c1de3073981d3406fe14e12d94b45804f802994d414b64bd56601e52c074d9d258828107db41f2d5230676a6171724 0x100dfc1da30a1c5886942c10018e0067e190f14ac107cd000687ba33c4b63e206ea81f35564068b8007f8819dee428365614c1aeb0a2e428346ff073914bcffc1ea67819675624b2563146101f2a068accf81cf80096327041f2306dd81b784b40ef360070bc1e3c379076a54bd94a8c2c100191ed8283353e06ba0d9428b6065912bc2e108601849652a04cd8ef01f65c6521090401d4850107c9ccd5d8d4f3194c82413e419dfc50075310057c41ae6417320a052ad0b4fd828a36c1dec078cc0372894101b33c653ca2b05ec01e244f194c42411bfb08424167e078b92996849521a041979d95ec2b0400a29c28226ed072c93f4fb557a50a090be9e9d4bccd81e74076881d38069fc1a77068bc1aab28193506bad2815d8dada8cca4b32a0c1de40a2a41f363be27b073a96bc2078ad04c2f81b40367074b53f53f8000c6535041e712cfac5067d81881ef55ac00c631304f076f81e2700dca35041d7700ca630054800078c803658d41072f8192f0b0001c7d7b607aec1d35001fa60a1f41ff86e3075e1a801a25069b41a75072a13ccf8cb77b07fe8bc1df5494cb01eb6079a81f6e00dc86504bf91e001084001076e1ab81eb8071e99dc19292fe524525562653c21b051d0c881aba06aa82077f8cec1d6f072b53c4bfd65c0ca97529049902bc0254c4014f00ba9318072a54ca41)) (cond (Nat.blt j 29) 0x1075ac1e3706fc979d7a002bd2730a1e02e419f52cd06a07be01ffc27a381bf1075a83a41a7d06884a07abc77be6bd669061fd0b7fb18c6415b007aeb5fb1968100b743207b610ca4107bd81a7b00d874004006406fac1d64141aad078801ef2071c073a80a0d82cc182507ed81fa0079881a79654c21b057cc1878a8dc65a043e18f81e7713a73c3670ed00282b06bc81dfd0608829cf8c1da95a500282a07bb81801c6c0a4840210850106d06ef80210c50107af81ff00a0c02b41823079ddffc2911f509c1a028f307ec01f7e07de81f7452f078f01e64069cdac0021504817f05a77af5e506781fb01820075079c99e819b6a93ec2b04707a841c195328ac1061c1a067b00254c9c10d68c1b2d5603fea952109040501bbd07aea5cf28ac1001ea90a08c1e7507b901bb5066bc02a4c9417fa079b91d01e3b7e8066e1f0096320059f5fd54832a484241ca62109040298c941066f803b6984100fea6507f98842412c19bf081f60069855dca06ecc9d89001ead3e3067800254c941953a62b04025484c1d8ea95a04182e079e8fb61f6a56810075321055c25ce98ac1754962b049b40d95e62b0767b196816d1001eaf07ecc1ff30700a0f4391c281da9071a4183806507cd40314c941067ec636320fa41b7f43f07dc81f3c07cd84068d41e655a8a93c52b05f881978078d3b6a59641 (cond (Nat.blt j 30) 0x16a71c3718c60106fd15e514f1060e8196612a5f206af0416a1bf00964300419a122806afffb290a415f307edd098007bdc186907af5bb41865073d3b590ca41224067b8192867c53a222003c55d4196b7362725e264ca63a0400a0072b01f2e0a0c828720ef061941eb90a58418d43283e40610a3e01e3c06cc4507eda4ad0c6811ae00b943104addde028e60fd08a9d5c41921377064ac186107acce8c192f3c1ee3420078d06f96f800a19c1efd060f838cb6f01b8062c818b067957b06ac1799beca2e50748c1ee23ff078cc6e96f4007ca81bfb741b3f56c06b941b2d077b81f6e0098411041ec282d0a1b43a8183c397915d9994183e07ac0e80a0065433041cec40507fb01e7806eac1baf0828e2075e81a3d079981c215f6075b8df81ebf37d00bb01f27984c21b059dc1a2307be0183d07ac41fa05690f75bdfec632905b4fa07be4afc182a72f073f419fa07af1eacfe41e2d1a8069f16dc007bd81f24060ec1eaf543632b05bce5d50ca419854329041d73073d41ef52bb4f60f2067d81cf91a307ae01e713f5078a5e9c1a781a45b3001ee518384183707aac293307ec9c99594aac192300d9645072a50ca4126507ad40190c8413f1078941d6f069d03b96bc007bf21250c6810819b80738c28a307eb41d75001efa06fac1b01eec0a4b428a6275773074e802190481094f028b3 0x41f680a1b0187b12007f88f4a33fd4ef07790981af01bb107ef01a61281c275ac6b400b87120548d8bc1fad205f07c61e990e81076a01cba066cc19316b7062141bab06bad1f01feab7ec65a0499d94f10ac107bec1e7c072c00190808132700287e327072d9acc48c3e81c214fe066bc1fbc07cd018756ad2366ac2fc072b81ef9436078f97c98ca902c1001f25061dc1eeb6fb061cc1d22404067f419376ab569239001f24120061c81ff107cfd1e8fd13981dbb2376b306ea01fb3068e1690197a7650a5d1eb0ae81f310a18c28a3061d81eea6fa2a1ec63109041d203b190c8241643ca2b0419f9064cda9dbd99e08d4183d061c55941ee35795776eb0a58c193f0e67c03b2894107bc0007bfd5fde9cad41fec07cb0283e0a1f83ec187107b95bd4186d079a0507bc4227c073f0a067dc19316a5676061bc1ee13b1064f5d5752295632f4561074c8007bf81f2b101ef00799de98ad01feb0fa061c01ee46f4061b01bf857d081cfb2419f6064c1a91589a8d580bcc1d3100bf4287c0f90a0f1880186d07afcebc186b6a407ca8307bbc1fb2079999e41b6723507e981fea16d1e2075e81cac064a4192307291aa50c01db0079c12a48b10c9a85a95a9aa5710ec1062b800a1c8bec1fb0079919dc1b3923307e915ede8cac41fe80f7061b41ee1061a43b8282a0a0810a81e3e0a0d819e1))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10a954180418bc07cc1d8018b80a6e0021950417687f10ba0a85418056adeb02190860117e063c418f55ef07780e932550ca415f82af0a0b59a4b941c6c136077ccaad9bc0161062cc1f720f2581e41d622578c6068f420d6a18f8192563d76506c9c282e0018b24b75ab064901b267640a0b403631c406c8c28220710f007dc01f7e13f4335ad52cc654109041eab064b92c92e1295bb81f600a0941aa207a9f63b19681001f6d4445be06e0ed13c062c81f26062b98d97a18c968d2cccd41c725aa529541760b05e841eac07aa01e6c76a06f8c28226ee069bea5cc42410028b407cf428b60a6ac3a8e071074f9fc41d3a07da8287c0a2f04e418af07c8c18ab13012d078b01dea06ab429a307fd81c71073f8607581b8daa1795ad168018ad07bfc9f855b907cbd1b01dbe079f16e81c67071961524cac133153c5a047762b066a190a8c2c1974a32b04994007fc82834073f8cb8f951cc1c6306cbc9f81ee46625a23a3065dcfa400e5241b01de507fc401d90c41071ac28b600a9633041a3406a981d33073bc4c818a40a69108d3bd4ad98001d505011b00a3d818f707c9f2a5d0e41654c32b052fc1eaa4ef63c070a5ae94accaf2a550e411b632c00965120400a5f81ffd081dbd06af81bc1de37e4064d800a298cbc99c1fb812b5af06694297d005431404015084017b52e307fe81f3a (cond (Nat.blt j 33) 0x14c28af0a1e428770a1cc1b7214cbc18af32e35a998e0307eec18bc62e36d7275e063d064801ded5be5b706ae01ef90a0f60ea58a81001fae541ce2078ec2846a818fc06a063d0192007dd1e93b59506414028ac0a1c0287606dbdd2a58e81062ac96a267e072f98d02e1d4a017c29f90054214041ebb077ac1e31521760b05fb81abb0b852180429ea07cf41f3b063a81f3385a962a0418e707ec215370ac1363064f818b00fba548040072e01e31074f42a594a010a4f18d41b636b80a18818af064b4196f077a9de83b91bc4fc29d4860106b8818be0a8521804192d1660fba74807617b0ac1062a40141cb2078ac1c41d376828af0a2b45e818e4063b01e3977e06580193e00b75460402e1518132e46c078d4becbe8267262e065a1ac418a8001d7e7a6076f01db80629dbc801765818e0063a018ec0a7a0f1c63305fa066f052f62f7075dc1a7209bc418ea67a066e9784be51a8007de45d418eb07cfddbd5062fc29e710bd4bd829003719181062901976061e42a10c601001e2306c902d41e29060a8197c00a0840ae0788004028a50a28c5c018ba0a184283f075c4af4af8afc60c1e631429ba06f882a588601005b8e062e018e45f01819260ba5418040077f41a6e67907b9c06790a54108041d7154a963a041dfa0a0981d3e074e818796e4001f6c1682018b20749402a59501 0x106a06200da832041c250a1801939001ff60a3ac1e37062c01ef3065a01fbc064d81c220a3bc1e7d0659018f4064c81e6b4f87ec065981fb80a3b428f30a4c429390a5d428630a08df8260f14ac139fb07981efcfec4219041af0067d93efb590864114021d504106ba81a24679537061f54dc842813e6ca972190404f1078c018a907bb0196107ed4193d0a39028e60a4a8292c6e50075426056995cf1950864156b839542a04197ed95ec4b072a54864106fe803e907b894b5eac2836983c42b053bc1eef067a804c28bc078a018a107b90193706fbc193907eb41935075d81ea60a48829240a4a9a858b8e9f25d0c641576437210a050dd8428107aec1f650b872080402e1c9010b82108060aa58681064981fed265ca97209041beb063ffb190c2410618c30087543054a199401c1c766b20075432055cd0d48428153e00ee4192b07fd003661081063f9de81fed56087a962a041efc063e41be50020a88001b10648c1c418fb18297e66e22507ba81e22076a869828761631684a50c1b3b06fe4021d0c01726071b81cf60a2cc006f0a39028e2106e46bc18f90a884297c22366c1a4076a0287416116616d84a962a04cc128818029f807a841ee7064801fe9062f94a028b10a1ec1cf406dd1c91b9ea1f14ac1001fb006c0a38428bf1ac063d8192207dd9e9818fe5c1ce40a3101e3d)) (cond (Nat.blt j 35) 0x1003bd78400ef07dd000eeed943190400ec0bb003afb590c641003a53fc00e807dbc00e707d00183d07dd400e5fe431090400e3077011d8182200297600feba20400a1cc18690029ec2bf0029e900dc7650400779802e615810029e700c96570400a7951dc00a1a90bc00a78df9800a788032590c10029be00c76430400a7e4025d90c100286200d96270400a7cc026188c10029f36fd0029b600c95210400a600943250400a400843250400a200643250400a0174001fd6c4007f007431304007d007431104007b00543130400a68ddf80078077076ec18e007a94297b065f81ff2065e819a60a5a72a1cc64107ac81bf50a2e8a2f2990ca4106dc9df81aa27b1dafec6a041d2d1eed94ec2b0400a09c1cc1db6062ec1ea00a6982976065e41fed7fd40296277e72a7e206bfc19f30738d3d1bec907ec81bf306ff72a550a410749802ea5501066dc18230609dfbc18260a0b0007006af01ab60a5cc1972341db30a684196a2818b80a8fc1e7d00c542705c8dd987d1de9ef81923643c21b07190c424106bf41af9067b41eeebafec6a041fab4edc654319042dcc42011e306fd152a58a8106daf553b0ac17fe065e80076a819200a96428041f33067f085d9028107c81dac1c610018c1e390a3c428ef0a3b418b2079fc1ef707bd5ecc1966065a018f65a306056e481aaa079b53e900c193e (cond (Nat.blt j 36) 0x1069fc4e81ee00a9b02a6e0679401d084016eb98c421a041fa8062844b4c801c2b077844a41a7f0a3c418f90a3f41b6b0a9124062f818e9068b41a6b0c19eb06e063addd13c3b5908241104f41c2606d81ed5ee51001a7b0639c18bc07e89ba01b6907af019e107e981ff606efc1a7f0a3cc2ec2a6a0a2e0bcb593b0ac13018b3575102d93b5dc4213b070901b3e7b37b73c05f806087195082416e2002a64ca94109042881eb7066f01fa10d74218041a790a3b41a750a99018e306390482a53b0ac1071c1cf6506815220a5d087ac06ff5af57c8035d51011e3d7ea95a060e5506810fd002a3c6bc06cf41ec1eb0066d41f7a069cc28e7069bc2a3e07894021cc5810f9c983109041c694fc537421a05e941bf66b65eb7f20a42ba06ac01e200f9073e82e550e010059c69c01674b6005992e0016577c013e018ba0018ba062b00161543d62b04013f743ca2b04013d1f2004f0a94013b43a862a040139664004e1d0e58ac1004d9d0e50ac1004d018f4004cc1da2004cd90f286c1004c41da9004c250f086c1004b8384012d943a21b04012b743a21b0401297fd004a210e586c1004995d40125843921b040123743921b040121439621a0400ff438621a0400fd543761b0400fb076fc00fa065d400f9437521a0400f70649000f60658400f54bc003cc1f3b003c879400f10669c00f02f6 0x107e9c2aa916f3428f90b9201ab40a2b418f907fbd2d41fbd073881b301b30a6f419be0bc067844181eb2068c01a2e0c2b360accc19f50fba838041a3d069ad5881eb7071bc007e945b4b0a3dc606ac818f707eec2aa74b306cb82dc1f350a7f41fed073806c429bb066f02e819bf975c64b04307abc1a2d068ac1a2c0aa8002ea1c817b5771068c02b3f0a3b428a9067f819730b9067c018fe068a01a23071b819e5068b419e2069a000a9f82aa606884306abc18f407ee05a92c01b2b2028f407e882d01f320a7e81fea072f46b829b8066e42dc19bc4e97700acf828ec0a2a029ae0a5b82935067f41972067fc19e60b80689c1960063f41a290728c1976ed75429041a70001fa01681828f20b207ff801d8840107bb418b07f8076981bf007ecc2ec03b19141ec421090419f007ed41fb36b5fec642904187e074941aa1063a818f50a6a0292f4fc063dc18fc73e0a3981d310058c2abd0abac28fe07dec286b0a9dc2a7d0aaa6e9fb1ac106aac1aa70a3fc1a791c2e1d0a017f2061b5085d82c10aa0b80a0d81ba367210182d00b875205ef81b802e9d5817e1064dda8c4e42962069ec006d6ec5f62f00a8002aa206a844f01ee206f944c029a00c1a3808286c06cd44ec283a062941d7b003f18e41cfc0a6fc18ec004b8293e0a5f829b00aac01ffa07e981be906f8c2aa006a8c28f70bf)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x41b3f068f84e429d50e010a87538041f660041c28fb141afe06b0abbc1af606be01801f3f0699029d90a011b506be42aa8069cdcea18a8100206bec1a02aec06bcc1af5741f3c07fb830699c1841da50a4e03b181b30a0a01a6101c064fc28230028ac0a2a1f06bcc00650aba41ab007bf02cc1ab41360a3d428f10a3bc1af806bc81af006bb002a189013c2beb38187f0ad881b7507fc0a0a9f82a08420172d076c81db6982c41b0726148641077a81db8377fec521904183eba8ec5b044a88d85ec4b07b6150641fec41090418ab00187606db02b3941b07cbc292b1a6068d19b41ffbc98542904a0af37000dc52504183706c884902a150e010028e75c28e306b902a1886010aef41aa50aae829028e006af41ae106ba41aa107bb4b0abf01f2a07ef02cc1f30060881b37065f5220018840c133f1a00a3e41a2e6b50064210040299054107fcc1bba06f9802a191810a86438043c41feb069e84801e7613b0ac15720738400a9c42a6953a862a041da10ba53080428691a200c07b842ab007ec828300a2882ab40708c2a1d0a010a87438043843883c028340a1c0286c06b841abd06adc1be506efc29350a00a86548042a1882010fba438042e90c2016e50741a806ca41b370a2c028ee061841aab0a3065b552a18a81a5d974a05a9029704d0aa18681daec64a042a3c075f4007cdc29ff (cond (Nat.blt j 39) 0x47072b019f7068f02e41860839741a0450a7a4206af419b306afc1d39001aee16d009731206a7190e813ed00f07cdc1ffa7fc0135819ec06da8282b1a4061f8187d7f90f606ae8025d4c815bc4f60a78c1ff806195fd9fd1fe419ad00f4829370b0a41a61072801a6406c902b86a41fb70aaa42879075a828290a3b41c7e06aec966306ae0187b060d459c1a7e5ed06ac41cfe0100a78c1aef77a069bc1f3b282bec0a3b14f8297a07ab490679070a1981c7b1028281b016207fe8fd41ab885a961a045903ee14601069a060019e10a3a42bf813f13a06ad41aee070881cbc1291620699c50fb85380616a50e8100a7740a6f41ae91028e65380c19be07dc81dbd0b0881a7d0f3067b801c1afc0a4bc283f068e41c780a6068f01ba206acc017d06ec4187906b901ff207b9c01ddc41ae60a6e81b3406cb019ba066ec8c01878078b0edc00c2b760031720040ad9802029a800816c00706bb001829ea0050a7d40102a280030abbc0082af0001d42af907ca81a8f06c881b2006ca0e06cb029250a48d10a6801803ac1bc2bfc2c283506513e00c6433041af91370708c3b41ac282e146fda0a7421805d6a1928106edc3ee9d60100a06c9c297b16307006bf460a0c01804dc2af406bec194394e98186e00d6545044e01af420b0a3fc1f240abdc2ab10aab418870fba538041a7706dac1b71 0x11b107be429a207cb4fe819e9953c21b05ce58428100954300588c29b5061e14f6a53186c1739541a05ce5042817fe001cc1dc1d02c310a6fc1ef250192a07bf0297b0b1b5a7211ed0b0cc7cd517c5a30b1941a7e1ea0ae8d7941e240a4c478c2b650a8982a2400feca5041824385f418ed074bc6a4182f065881bb30ca520804029508410a2803067d5ef42079bc18a50a5d02838070849064ac5d4193b077eca0678019ea001f30066c819b7001cc1d0694193e065e02c6806a802b7a18506ffc28360628d8e21e98828143a620a041830065a21f290e810778819e8066ed7b4006f1e40c192516f064d41de3077d419ba06c8c19e7060b85079a440a5b8006e1e3079a81ea40a5b4283106fe8029951410648c18be16d064cc1de1077cd906882c1066de0e5906817a90678c00a7e02b6f0a48c2be70b974380432a5d201061ad1bc5d85dded01e64079f90dd442810a598282a651a20b0418e7001801901942c201e0ed92109045a0296756f0b0c41a6a1b60a3f4283907ea41b7806cd01bea173105069ec5d85e018b997c654a041cef06ba0183c00b8434041f6a066e8183e06084ff818720a7c02825001df10a1d049c1ab106888079b0600a58c2835060a828f9069844d05bc1b3006dd02bf90a69c2c350ba069b5085882c1303a5d0e0106b8c183600974340403b65dc10ae941f64)) (cond (Nat.blt j 41) 0x41e20073e05848a029b9082a6407fe58d01efa07dd9ce019f9065d418b6671062d01ebc067e029e506491b801ff17fe002d42cc2b7e06dfc28780a3832b6a528100ca872041eeb068b41a2c735062cc18b1067d41e2f065a82b2e77d87c653a041e22067f41a2a06d9800ac0ae0a90af0b206d0aed82c6a0a7e06a41f2d0b1b08b01b8296a0a6d08a0898e1bd0759419360679018f4067cc19b8063d45cc18f95e70a8bcd07aac192e282bec06384b242a3f07ec429b00a1d06776853921b0437214e017b0061bc193a7b21ad0640a7a01925537410a061d3186c1002a82ca106ae488488c18f316f062b59946b002d50d81074b400a806cb85b818f1062ac07ef0a1e01846e000add4286f0adcd6b96bc00a307a8419240af898e13a1bd418ed6391ad1ba1a7063f59818c819a10759d987fb298a410a8c800a30a4f829a8224062e418a30629400a007f0a40a10b1e48b028ed1f90600aea42c3f1ff0615af1f60aebd7c42c3d0a7ac293d0a69c193672107880d4a3141c26073b0222307de86b018630658819b9067bc19fa06ce019fc002801f81efd0a1a919418f1066886d419fa1b61bb065b82a550e0107ca098419b4d95e64b041bed075e44001efa064c81f240b1d48a028e9077f07d429390a68d3841a201a6063d81d381b2065ac1bec0819eb078981e281b3561066c989c3002938 (cond (Nat.blt j 42) 0x107bdc1ef511ee829e20b2b1886902c106dc819227e4064d418aa063b82ab9853c42b055cc2b643a4076dd6f41b39003a41ef2067fc283526506fe02a6a06fd81a2e064bc2a7a5f30a0bcc881bee67867d07ec9d4e50ac1a93c42b042b61076a80072ac9102a3000c421204037109410038c38439028ff06fc019290b1ec19f7072a07ec1e30067e41d78072c01d2806fc82a64068a02ce1064a819ed06fb89d9dec2301a606760a3cdca828f1063982a74064842829068d19dd9fd9c41da66a00038038c3881bef064a428fe064a02c7a067d8192c072bc8801e650ace81ca71fa078bc28220749c1a27009742105d99caa14e50ac10628018e30aab82b3a064b16a81db5076b41be50a7c99d01b2f0a0996cc2a717ae0a6d803298c81379002f82e42f42fc2c7a0a7901e715ec0a8a08cc9c41f588c2e9c8601408d0037190c1068a028f21a500c6544041f86dc8c47cc1a7f181e3e078a02b330a48c3142c7b00a7621041ff40a9ad8ec773f067fc1921062f418bb002f42dc186f064a4196107dc81f7c079801e38ed942090419ec068a419ed002c82e8029d90c1073ec8ac29bc1002e1d581063f01df20acc420aeb42a66074c860a38d6c41a3207bc07078a01a310688c1a3006db000b70b30b41620a6e81ffa63507ddc19fa065d99c8192507af41ff20a799ffdb8400b60b20b40b31eb 0x41a3a070cc2aa5070c419b90b2b8196b0aad45077e402e14c813f90649c1c22077c030b49029e50a78529c7e81825342d2a074e01d2e26c1f6005310204197b0649419e17a706aacae81cff078ac8ec0064070b88d8b074d87fc9a82a6b07ad81a7807f801a340699c0121070cc2ab148506dcc2938063070b419b50b2a81967065981c2b0ade840b3902a280a6f81eb50a9b88d42a6a065ac3081d019246bc236003fc1ab8065a58a1ad01c246b3003fc1e428f01fc4ba064881822003f43f83f03ecf081b700a4d41801c2a065901963066c89fdff9ffc7d01ab60659c19686261bf06e90182a0708829b54387f76b106ff01d286e5003f83ec3fc3f44803f0d7c1c29066c42ca6068c81c2b0658c19620709e61084241654210904a84a982e150a0106da829bf0a98d1f41cba07ab82cb31a70639c1bbda642109042a68074b5ff402d50d010aafc2b71d8ec64a05fddfe03f610e0106a06ab803f6a101066897f76a7f1ac17e10da9758042aa3060ec29e00b97428045e800f00f30f1093068981bff0a9c41bfd064dc1a35064d82cea07be45f81afc0a7a01d330ada8addf9c1a21063ccbe41fb70649d9fc1db3282aa17be0a7982cb01800ed0f00f3481bfc3240b3941936068d0193506a8c2c730a7a41d38074d01cbc0a0bc1ca0521640b048b0c981e710ad989fc421090725084241))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x10a8c01ce9652a40b04013713613807b071949a819b11437190e0128296f1bc077b81ee0068e41c367e306ac41aa506ac01c660aae01ae00c1ab206fb828360a8fc2a2b07de01aae077c818b16b700d9732041d751ec0ad910ec0139138081ebe066948077b01e018f70ee07ce81f3207ba93942a7f077c09a81a23072d81ca643f067f87ccbbc2ae60608c2a37068c83b401371c1dc1c612782bd077ac19221442320a9f81ee907fcc18f6069e8fa01aaf0699c02dcc54100b87360400759018ab07dd8ad13841dec266061a819ff072c802792660758c2a38062a81f7100b801a77069902b67072c09e01868004c84bc4b41c41c3b066d81974065d4181306e8429662c2bf27fc1c5064c832600a80669ca874ca2b047ec18a707580012d12a09e441b7f0a5903064c0506f070e419e10b2d82a380a3e8989ba01df930012c12908406e070e0197106ec81fc1eea0eb004944b84a01b41c37065c419bf0b2d0323f065d470a0b5fe1c3c1b7d0a5881970070d41fc1974060b819b8063b41bb17f207ca41ee90a6f82a2c0ea22b0e2303942825d2886c10049c4a41ac57f60b3a02bec68d06dec2960070d4196f065b819bd2770a7a829e600a621305886842c11fdfeca219042a3f065c018327ff074e81d2a1fe1f1064a4197e065bc1f661e70049048c4944896241b770a4f07a02b78067 (cond (Nat.blt j 45) 0x5be01ef8071d8906bac1abe06ba9bec1aee072801aec0a5fc2af2282b227207b80a2ddda8b6fc005cc5bc5c01c7d1fe074a4c076d42bee2b706b8419374828296ab0aee01ab806ad81a32071d59b01ab3071fd4a02b210abc540a2d81ce1062ed4a41ab7005b85c85ac1882c81c7c060fca841aa0067a1c64b985064f42907f4bd01fb80a99c1de8074c01d2807bd3150842410a8d0a0afb02ba807ddc1b320a398eec193007efd990183fd65e42b04187d073b90901ef4079c81abb06ba0c5d9028144016a16b16e169782b81c7822f07ba9406ef87e42cf30b3c41db0074e028e3181aa0069fc18376f46f207bcbfb195241071bc02a5914106b8c1ab606b89bccc06b902aea064ac1ae5839651a041af107bf41ae50b17af0aac829760abe428ae7610da973805bc801691651660a9071cc1836069dcf06ee42cee0a2f81fb71f4073fc03fb1141006421404019504c13f60b3a401d908010075423041d2607698299086014c8901ebf0aef8a9c50a9a01f6906fdc2a7206ab81ab10649c1ee70096312041ff867a06a9d8ec1aa206a941a21071902af0da87549053d828a40aaff6a790ec1062a01cae06a913d8013f0b39028b4074841da107f071a47a8f07dec1ffb061b01aa2072f4206aa81ee36383f30abb42a6e0a288fd1be803a8071801da006ac8c5d4828106af428a00abac1828 0x1072cc1aff0afc818e806d8c2da907d9c2bb6067d8282d0b69d4a81cb10749c1cf7521007521004183d221d7292c1b75ec4b0403b10941102b33a97c42b0466dce5486810080e2061b42a750b4fc2d4017d17e1a10e1073fcb8c18b7072ac71e40aaf8282706bdc2bea0a3d818e04f906be01cad0abfc2a36071067bc1b27073bc1ced0b5fd4882ae8181af9839521a041f382600c1829071848ac1de0074f82a63a95c42b042b2d061a82a720b4f02c80954ca2b04cd10e82b29005f02cff082a370bc072981b01fb81bf0aae4282206bc82be50a3c418bb4f42ac067c81fba062c9be4e22f0a9c41825227070f4017806b0b3c82ec1ca5282d6c0b5a8be81fbf07ddc1f310a6902aa80b4f060ab882aee23c07bdc70a6c01e2f0609042eb0d4b03f9bfc1eff141c7d06bc81ae62af7220729c18b90aec01a660abe5289fa420aca54b8cc921220018650a9e41d26067ac00728c19f206806b901eff001831073d8aa81a63005d85c85d05dc62f60b4e01fbb00b9421042ae90660b60b59c1f2c0aaf48dc1ef20829ab078a9ffc29af07fc01f321330a0809e8297f07dc81c7e07281be81efa071e01aed06bb01ca206bb82af431f91f067b019796f2279063889c57e16dc4c03b82b24061842a75067dc4c401701721752360a5f81c7f06f9488130065421041db6074f82e8206a981aa56fa)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x42a210a0c81f66066ac1ab0062f41ae50b54308041e7306bc81ab20a6d829a60acf4182d076e420adb42a702bb2bf0a6896e01e3f0029ad2f476f06b880142a260070b1b40182c6e0050b1bc0102c700030b1c40082de3006bc6c86c46d86903d81ce00a6702db80b6d02a710a9ac1b700a9842afd53707cc82c3107dd8636236006c841a6a07fd82c211402dd4d81077941d330c1e6d07ce4bdd4d11a41f3d07afd4c81f3f442b63075cc1d793a726007ab41c7656b060f81d23376073bc1b73a54dc2b04dd02b7706ce800f30ccf590a9b81cbd06bf81ff30aff802dd0d01077882927073d14fc2c3d0aaac9f81e2807ce001b15c7d02aee0f1072ec283706c9c2bfa182063c03074c42b3f4fe003c018690a0582a6b07fb01cba0a6e54a01e682e00689801ab1ac1a81af0ef072e5506da440af909d81d7f23a1f20abb0283506c981cbb0acb41b250afe02a640a9a8a9018ee068942aa053c07fb41a6b421650b0428aa06cd0192506c981da606c9ea5314ac1006a06b46a46b03b121ef0aba4283206c8c1cb80aca81cb606c882bf5067e41f02a6707fa02a610b48c2921063ac19fa06cc84062e54902f2994842410aa801a62078fc1876063941a3b0ace42bd6a819220da9748041fe827a0688001aa1a21a91a51a60e93c7b02ae60a0bc1b20072d42b270a8f81e428fe067dc1b2f 0x590b286c113d2f200743020480aeb41db10acd80329900100ca5400590a842c1543a10b0420b83eb06b981d790019a906f981eae077a01a3d063ed4dd0828101e1f81f31f41f506375706dbc283c071b82ab1074902b760aab41d22073d01fe013527d06ad01b7e073e81d20062ec2def094210804f801feb379241a3a060981eab0a0f41938181b77100365510107f8802550cc13e806b801d63007bdb53c3e63e4739542a0407571ed00a975504ef97c0f9021c842013e007ef028643e2007b47ac7a944d8682833071942aa4073ac1fb70aaa01cf912d07dac4941a337a0063c0ef0eec01ef1eb1ea1ec5d961406d941a3b0a7dc2d6d0a9d42a23076901af70aaccedc283212c07fd01c64071c02aa7073e01cfa06ce02b6c242cb90c2929068f0ff01a310dca8380418b20a4d801e71e8557441da20a8841af53b50b5ac2ab10a0c01c620aa841ce807ed01a41daa0a9cc29f50b49ddf41b6c77812206bb41fae007530206a4b106c10acb54d904281526410a05db9ce54828176e0690110b59429fb06bbc2aab07898cc42cb30add1ae428fd0a9a430a0b01a7d0649d94a906c1007887806fc934f0a0a01c3a0a9e41ce007eb02a7d073b84881a27068a03e818e57753b0972a41b04024d0a088282a0a9f4bd020b58429f70aa9c1aeb008306f850a0842a7c06ac021884201070d81fba) (cond (Nat.blt j 49) 0x100ca6500594a842c10029c30a994b064e418fa100082d60002942a2f075901cb037d008d81e01bb006e8c506bac1aff06a9c20abd140a1dcdec1aaf43b008c48d428c1dc1baf62b6680aed81cae6b106c982dd502010a7f818a50769420af942a263ee06edc1aa9008dc2841cac0a0c81b2507506a8c2ae70a7e41aec06bb402322330a023007406dfc1bac07ba41a78069e42dea0c1cab6ae060cc1b233670a0c42a2e0a1a41a21064d86b81a360b5c01b250775c2a200a8b01e3d33833b0aecfb6a5864106cdc1e2e0ab941dc2be2008c42af20abb8c9c193d069ec007823222b22e22d23322f07707b07d23022a0710653c18f5067f4ff02af10abb42aeb0ab9c1931074f01d2e1a406fa01ffa1c1ee6326069d41a76064c01933069e82bfd3fe00543020661508641736972ca1b041d317e03fc0aef6172a52810a4b82b65067b88743a10b05406a8c2af4008a01c88b08a41dc1ac1ba37c18ef067dc2ae5074e02baa074d82ae10ab9c90a8d41abe069e8286806ec8196d1cdb8ff194b286c106bd80255088100954200419b8075dc02a551413fb942a10b042bb50acf8022206b0ab84286207fd82abb0aafc193252800d8732042c30001a88908881b41bc7f48807fc1a418e70b7ec18c2868385881ff8071e8fb4fb82abd0aae41d2e0748367b1928106db41feb00d97440403195041 0x1003082c610045061ae00351987dc64a04010b2990b146c10030e60a1dc018398a8019630061c3842c51b040189f837210e0100507bc4018b0aeec0183901937008277367008082b700080b4840202d240081028b200826f0aca001c2b2b0060acb00181db20050a7900102aed004501ae30040b7073880109ac2c419aa00333f0020b8e80082def1000b20a6581e8010840812c0262309902c0b0ae06bdc2ab20b7a02a6e07bf4183a06aec1b3e7e1101aba06cd81a683ef06cd41cbb06ccc19b10a1842a3c0a1e42a2c366063c8da42be3066d520618c1b6807b0abd82e5cc2010afcb2a5cc6415f90ba63300923e2610a923d23f0a723b0ad0a9ac1efa06ae02afd0abec2af73310a288287e074f81bb97419a30a0a81ab0ed652190570758c1e7f066b4cc50dd482814386a142d972a51b042bed0aaf02b76))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v620 : CC8.value h 620 = h 2 6 12 := CC8.value_turn h 2 6 12
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509, v620]
      cases h 9 12 13 <;> cases h 2 6 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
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
