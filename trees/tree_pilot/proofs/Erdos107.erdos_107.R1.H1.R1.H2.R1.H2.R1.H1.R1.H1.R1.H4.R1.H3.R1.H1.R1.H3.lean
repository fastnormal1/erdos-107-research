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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,true)],[(3567,true)],[(2509,false),(620,false)],[(2509,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004b02a610e0100807654380401280a98428040101d950a010000000bc107654180401330fb32180401310ba321804012f0c9321804012d0a9321804012b0b832180401290a832180401270b732180401250a73218040123087321804012109632180400ff0b532180400fd0a532180400fb08532180400f907532180400f70b432180400f50a432180400f308432180400f107432180400ef05432180400ed0b321080400eb0a321080400e909321080400e708321080400e507321080400e305321080400e104321080401400002fc100fedb2040000009f05b00edcb50406403b7294100500fec950400725403b72541001c1300edc9304006e00dca9604006c00dca9404006a00dca910404c032ea44100900edc8504007500ca98404024500edc65040085006000005f0403b718c100600ec96104011a00dc96504008900b000008f04032e58c100800ba9670401402ea188100a00c98610402000001bc100b98610402002a1d8c100600a876104011f0098765040000000f05c009876304000000df040372554101000a9852040540261d5c10130098755040440261d4c100800a9842040340261d1c100b0098745040000003f0402a60c810060098737040100261ccc100000007c100987250402801cc8481008007321004018010c8501004004321204000000af04010c8401 (cond (Nat.blt j 2) 0x402271eaedc95290401e8edc852904023be9875290401e81e4edc65290401e2edca4290401fd1e0edc94290401beedc84290401e01bcedc64290401baedc54290401f51b8edc93290401b6edc83290401b4edc73290401b61b2edc63290401eddc953290401aeedc43290401acedca61904014784026184c10031e100976130401ad1e31a6edc96190401a81a4edc65190401a61a2edc64190401bd1a0edc921904016aed972190401a017cedc6219040061cba6219040174ed65219040162ed94219040174edca609040146a4026180c10031a900976030401751ab16eedc960904017016cedc650904016e16aedc640904016c168edc6209040372e98824100583b59482410059858bb7184241007cba610904013aed62109040160dc621090400c3fc0372e881003f83ec3fb6ea010030fb00dcb820400fa0f70fedb880400f50feda8804017e0fea98804017c0fda98804017a0fba9880400c3bc0372dc81003b83ac3fb6de01003a43fb61e010030e900dcb520400e80e50fedb580400e30feda580400e10fed85804016a0ca98580401680ba98580400c2f40372d081002f02e43fb6d201002dc3fb61201005803aa61201004f832a61201004f02a6152010180a765480400c2bc0372cc81002b82ac3fb6ce01002a43fb68e01004c832a60e01004c02ea60e01004b82a614e01 0x1004add2588281004a5ce5882810049d4e588281004950e588281005acd961e584281005a5ce5842810059d0a584281005e54c6182c1005dd0c6182c1005d5486182c1005cd086182c1001fc86194281002a486190281003b506188281003acc6188281004c50e184281005a5505d82c10059d4c5d82c1005950c5d82c10058d485d82c100585085d82c1007e885d94281001dcc5d90281001d485d90281002e50dd88281003fd4dd84281003f50dd8428100a8bb72a5a4100a83b72a1a41009fbb729da4100317300cb9710402b32b727aedc97690402b1eda97690402af13dcba97690402ae274edc87690402aceda87690402aadca87690402a8135cba87690402a62e1238ed987690402a42bf2a7dc98769040268edca859040266edca6590400c9ec026194c1009a49fc98bb725964100983b72a5241008fbb72a1241008f3b729d241008ebb729924100526f00986430400c9bc025d90c1008ec9c48d3b7259241008cbb7295241009b48c3b7255241008bbb7215241008b3b71d5241008b88abb7195241008a3b72a0e410089bb729ce410020730021a3008a48fc88bb7258e4100883b7294e41009cfa61d4e41008807f3b7194e41007ebb7290e41009b661d50e41007cbb5950e41007d3b7298a4100522900986230400c8a4025d88c1007d48ac7bbb7258a41007b3b7294a41)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1007e60e590a81007ddce590a81007d54e590a81008d550e18ac1007850e194a81007ad4e190a81008c550dd8ac100da90dd94a810079d4dd90a8100b86ea3186c100bd6d4f186c1009c54aa58681009bd0aa58681009b519e1d6586c1009ad1961d2586c1009a518e1ce586c10099e14e586c100995d4e586c10098e10e586c1009850ee1ca586c1008fe14a586c1008f5d4a586c1008ee10a586c1008e5d0a586c1008dd50a586c1005e60a594681005dd0a5946810068dca5906810079d0a61e58868100796165886810078dd65886810078612588681006fdd2588681006f60e588681006ed4e588681006e50e58868100fe61e54868101088fde1e4c868101081d24c8681006b54e188681007d5509d86c1006ad51d88681006a54dd886810069d0dd8868100fd151cc868100894f9e1d6582c10088cf961d2582c100886152582c1007fdd52582c1007f5d4e582c1007ed50e582c1007e4eee1ca582c1007de14a582c1007d5d4a582c1007ce10a582c1007c5d0a582c1007bd50a582c1007b60ca582c1007adcca582c1007a54ca582c10079d0ca582c100795d46582c10078dd06582c1007860c6582c1006fdcc6582c1006f54c6582c1006ed0c6582c1006e6086582c1006ddc86582c1006d5486582c1006cd086582c1003ac86590281004bcdc61e588281004b616588281 0x50aee3150e81010d6df150e8100cee1ea58e8100ce616a58e8100cde12a58e8100cd56ae1d658ec100ccd6a61d258ec100cc615258ec100cbdd5258ec100bb568e1e594e8100bae12594e8100bdd5fe1e590e8100bd616590e81015ee1e550e810158549372798ac10148b71f98ac100bf93f358f98ac1010decf6a0a81010d6cf69ca81010cecf61ca81010c6cf694a81010becf614a81010b6cf5d4a8100ee6ea318ac100edee9f18ac100ee6e1f18ac100ecee9718ac100ed6e1318ac100fc6d0f18ac1009f697260a81009ecfeecf260a8100fe6cf29ca810099ea325ca81009969325ca810098cfcecf25ca8100fc6cf21ca8100fbecf298a8100fb6cf294a8100faecf254a8100fa6cf214a8100f9ecf194a8100f96cf290a8100dceeb250a8100f86cf250a8100efecf210a8100ef6cf190a81013c952a60a8100ad61ea58a8100ace16a58a8100ac612a58a8100abdd2a58a8100ab552a58a8100aae0ea58a8100aa5cea58a8100a9d4ea58a8100a950ea58a81009fd52a18a8100a8538e1d658ac1009fd3861d258ac1009f615258ac1009edd5258ac1009e52ee1ce58ac1009de14e58ac1009d5d4e58ac1009ce10e58ac1009c5d0e58ac1009bd50e58ac1007e52be1e594a81007de12594a81007d5d2594a81007ce0e594a81007c5ce594a81007f52961e590a81007edd6590a81) (cond (Nat.blt j 6) 0x175a964a04043d6e5875964b04042d6e3879654a0406a966cdc9e63b040537b8dca3a040573b4da73a040571b4d873a040531b8da53a04053bb7da53a04056bb4da53a040537b7d853a040567b4d853a040565b4d753a040537b5da43a040535b5d843a040533b5d743a04052bb7d543a04042d4f7ba9c63b04042b4f5ba8c63b0404294f3ba7c63b0404274f5b87c63b040425a87c63b0404234edba5c63b0404214efb85c63b0403ffa85c63b0403fda75c63b0403fb4e5ba4c63b0403f94e7b84c63b0403f7a84c63b0403f5a74c63b0403f34f3b54c63b0403f1a54c63b0404e9b7ca93a0404f9b4ca93a0404e5b7ca83a0404e9b5ca83a0403a14e7b5c983a04037f4f1b4c983a0404b1b8ca73a0404edb4ca73a0403694a9bac973a0403674abb8c973a040365a8c973a040363a7c973a0403614b7b5c973a04033fa5c973a04033d85c973a04033b4bdb4c973a040339a4c973a04033784c973a040475bac873a040477b8c873a0404a7b5c873a0404b1b4c873a040471b8ca53a04047bb7ca53a0404abb4ca53a04046bb8c953a0404a7b4c953a040463bac853a040471b7c853a0404a1b4c853a04047fb4c753a04043fb8c653a04047bb4c653a040467b7ca43a040435bac943a040437b8c943a040461b7c943a040465b5c943a04043db7c843a040461b5c843a04043fb5c643a040 0x407e37a6dc9e65b0407a4dc8e65b0407a2dc7e65b04076cd97e65b0407f3987e65b040669b87da5b040673b7dca5a04052dcad985a04052ba7d985a04063dbad875a04063db87c95b040637ba7c85b040635ba9c65b040633ba8c65b040631ba7c65b040633b87c65b040631b8ca95a04063bb7ca95a040629baca85a040637b7ca85a0404f5a7c985a040627b8ca75a0404e1621bac975a0404bf623b8c975a0404bda8c975a0405fbbac875a0405fdb8c875a040627b7ca65a0404ed87a965a04072cdcae64b04076772adc9e64b040728dc8e64b040726dc7e64b040779987e64b040722dc5e64b04073d720dc9e54b0407226fedc6e54b0406fcdce654a0406e6d9e654a0405f7b5dca4a0405bdba9c64b0405bbba8c64b0405b9ba7c64b0405bbb87c64b0405b5ba5c64b0405b7b85c64b0405e1b75c64b0405b3b8ca94a0405bdb7ca94a0405e1b5ca94a0404795b9b7c984a040477a7c984a0404755bbb5c984a040473a5c984a0405b7b5ca74a04043f57fbac974a04043d5a1b8c974a04043ba8c974a0404395afb5c974a040437a5c974a04043585c974a040573bac874a040575b8c874a0405a5b5c874a04057db7ca64a0405a1b5ca64a04056db8c954a040577b7c954a040565bac854a040573b7c854a040561bac654a040563b8c654a04046387a964a04046185a964a04043f))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x5f89350182a0750a43208049da9321ce810fba548057d09884b83f720e017ea42568fe429d48601e6521090558c2fe0f254a810290f18ac1446a909193f60627ff7f70a72108054e9d0a8147a68294c4201a3c872a044911d111ee641910882e21f255281003f72a20141cbc8adeb9a8c3f729e010fdca58043f7292010fdca38040325cc012a22742a427e27a2780fe9738043f71ce017bd0fba308043ee90e01303ee9ce011c0294c0811b60f60e65e2e975309042a1d4e014bc1bea3c750a0480ab4c06686306222fe1be7a93fa27826e7b50fba838050b56f42a1d0e01019b47f42fc029d4c010fba538044e429d50e014ba3be21a540a04215086012149073780fa008a5ec093e707da8c954a0403b50a74218052c0869d02814ffe642109043ee886013710f300891ead2d39950ca41a7c954a041d001ef12977663d3ef00150c8201074320804b987f83e9d52010fba748042a807b5bafed8a040060fb73ea628101fbb72ba62c100183a7ecdcea98a040060e1ac6eb2a628101eaeebfb5e8101ea6e3fb5e8101f9372ba5ec101abee3729e8101ab6e36a5e8101aa6e32a5e8101f8dfe7727f9ac101f83723f9ac101fcae1ff9ac101ef5fcdedb727a9ac101fb9a86e1f69ac101fb19f6e1f29ac101ed371bf96c101dc6ebfb568101fa5eb3727a96c101eab71fa96c101ea372b996c1 (cond (Nat.blt j 9) 0x4a869f21528100e65450528c3c01c806a87281a0528fe65219069f214a81ba8fe6b05aec2a19520106c0ee0018e4060d82a92dd484f72ebfa6281142e9d4a0107500ba75405bf8d3883c64781e0537421a0439806f27261f0ba7fe6b05fd4029d89010a01e9721d2810b60db8458401d50c010e400321d52011a84bc0ba543804046e1b60bb0bd00182807c47f4f3211ac2b06942e94c2010ba5318054dc8428162053e0ba310807f9884241a3c721a04ec400a75208068f1d4a81fe65209044b40062ac1d01d41d81e1e889f818216f60a31c1e4bb0bd8bc8bc01cc1ec1f03ee8c6010a707d0a300fe965041f68f19468117116163d56107e5394b907f0a75108044a3f994424101a91a941b81f5df09e1fec1bce063dc1863060941823009832705684df49fc9ec03190d410064327043eea1e010fba708042c03ee9d6011361ae00a870204aa47869f195281162396c0182f46073e0a843080529429002a084010a85438042850cc1d50860157c07f3f0172001841c01890d51c5afcd00a8734049b2a1f196c10fba848043eea16011e3a8c654a041d09d0582a17192c1087543805fe50c90b29d7192c10854208042e9d4e0153317f06983a742a04182901195acd4dd0f50a5506461906515885f0a87308042a1cc60112317b57756172537d08c2dc1f301206100a873005b1210615fd 0x16f772773b73d72f06c383901e81a0196200ca973044d802a5d58129b69c36d239007654004025950010a9654804d9018f152a0ba7548042ea55201ba9fe6b0418e60a753180575367a40f306643c77f994c6411e501bf02e41bc1971065e81880326148106000c984205b12a12b12c4322b6063d44fd499490bd01882ea1d60100a854104ce818bf5387a6a87c64b043b49cc21d0c6010ba8508042ea14a01759917e93e90da171d0e817f50ba52080418f9141ba9d318ac10874218044f58e88c297250a81007078232fe643190400a97c1961065a910f0343f02ea1520100a875604cc87f802a1d44132b062e13c418b00e3529bafdc7a041c9df935450e1087542805572522fa8c753a060f150a81062980fe65429053946ae131d4e81a8c754a04901ac01f43c03c5000c973404da4dac187e38193b00ca87105ae9ad02ea0c2010e10fdc848043f72160100c983004dd0db93c13e02ea10e010ba8538040214c08173d7650ac0ff1eb0ad5b70a90ae5b500c7530042b92e20f1502810fdc538042b82b47f1efe642090406a06a233a061acda018a500c9732043a038cd8c2e5cc601065ac1b43843902ea1ce01bafdc8a05a902ed6c93a12f9cf1cd06b1200a8750040329d4411b81ac0a44a81740ba720804a0752108042a14860172b5af317520a042d0c4201437521a0439c2e9d0e01)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x136ca4c853a046902e90c6012780f90fa000150c8c15e0063e1689dc80290c841064d02e9086014683382603761ea01dbc69875a923f7ff1e917f3750f106227701db82ec197d065dc3bd5f16c06957f83a97f061a223e0f701fc46a1a76d0ba0b81341a71a91ab065c819257b718197c065d81d88420157a061903a10ca9721ce8100c8732049c86ac5883e1ec0a8019e8f214a810ea5f900196d21da02d4f14a57200854250419fd0087522043f801d508410fb56d01ae00250c9411ba2ada3c942a051a01925000190c9415aa4aa064c4077d076421805fd9cf84dd43622f60f42e40c87538041bd5c5594af43bc2a1086010fa7f2a5c843a040063c9e91ce829c19fd0c85438044c402150c8100dc8550489c1e08fc02610d010be402ea1ca01064915e491ac7ef1a601cb9cf9e91e941fc3ec1979645b85bc5c03f721e010b00a20a30640635ce9c192e5630a658d067f419620649019220a97218051f11e0df84844880194c9c10ba8708042ea1c6010ba8748044b8e6a646e5fe060e819317b8166566a7c543a044bafdc5a04ac9f989f8295086011a2003902e948601a54c62b045e45fd9f09c81900294d4025cc9415685700a27b67be122128127141e02ea106015395eb064e0183d169d718ac10875218040121174019c44c59cc2e9c86011eea7c952a040366228063b5eb95800 0x4883995086410742108040064dc19716217e921fb4032e1c415fa536066e53e91b8ce0184b31af8d01fd5a064c41ac1a267e70b91f913a00dca8504032a1c8100ca832043e41a6e5fc7be4cf99eea1f2a528127d2832a5c601eda9429076a7992c10a4194ba1f2a4e81e643209057719320a05acc2e1c420101eec32a5ce0127400b8734042e1cc2010b873180419a4739421a060f2a4a81230eda921905ce48428100021d0d810669827a75b35b1463065f8026a202e1d0e015e90018f84819ed7ae066d419b3066c53c8182c14484032a10014ed7a384ca93a049984142e1d06016a30019b14ee066ac18f4067a5ea9eb91e8511399e810c832a5d201eda932905a8007fc066a1ead1dd6e4197a7f94f107b066b93ac321d0601069e819af4280b54218050d419bc063bc19e47a50ca87480402a1d0817f37b377b22d0fda7480419715aae98320904825a94d0ca7548041a38eda75390769f996c1065f46c96c84911f8182e01dedfc5fc819e61bf1be1bd1bc0a61680ec069901b9e843b95421301a71066d019a406681384fdc6b42a1d0601073456b9398f994d8196f00c6535041bc196a3e72a76b9060f41fd05cc82811200a54108042e904201060a19f29320c681a7c853a042a5d52010a8754805af81a2c4b60753108057fc07760e359790512e063f15f169894c42018226260fd) (cond (Nat.blt j 13) 0x51065c87061f018722ec064062f07f998050be12b3fc4325f0063f19e99b8ed82e10c6015751f7e643109042d4c42010018262b90b8742804ec40065f8186000cba810450ca8528045f8dc8dc1fb1ab07e02dd48601637663310ed0a4321d0a010b4060800060ed0ed5d43068a19a553a11f437d6af0b85438040061e41a3263963b3d4f51bd4cd4a4e84037215c1328061e8abcac84b95b818f2001877061a42dc1a720a606d741829342a590e0113f6382d9915b81a650688c01d0c8c10fda8780402dd0d015373e537b6670722aa561063a43e018690ca8758052e15c10d98b81a2d00b7534048a8320c8201008532304d8c03214d01da8e65b043dca9c18e756300186c060f81a6749ff84d42a590a01060ac19fc4f54f36290688019f40fda738058a98983f694e010fda83804182a0ca87380418332ad1c5008753504d986f8793b6950a41da5e64b049ec6d81f18b0fc007fb0b97538043981ab64262f827c1aa1fa27962c1fb001821068f01a285bb6af1068829484201062b818a80e40ca5308046f807fe068956e1ab08cbb694864100a752604be81edab09d96f87d0186201fec1a6606585fdca9432a5d6017419c2e9889080019509c13419ea1754e30c8731805fe819ed00fda84058a43f61ce010ba3fad87e65b049bc2dd50e01324eda952907b6a55241739521a05ce550a81 0x755398ac16f44fe0018f9309d0788a5fd6e50098545041abf0542108044c5bb5295b841a1895ba4200206ab50917a0033ffe64329043d42d4c820136f5e5135065ac1bc2e10860106299180197aa50ca4100fd09ac1e42e1506017257b106ab9afd5f4006480192133806da1ad97b92d01aab2a96e06ba59ae11e1247a127161267201ae306ab55f16b1cd9af97d8193c3a006df01a7d1321a0fe6532907994c82412be0c87218041f4d9c4c08bc4b42e1042013b417f67e061f81a303bc849521a07aa54ca41064d168000628c18bb6b12ccc5afc01d0c8416fe6b6064e15d02c491ad0ba974804eb4737715cde93214a8166806ab5fe10ea54a810dca4380418761ad7802280c8521804899ec88940062cdbdcbec6a8187312133926722b22422622500321d0e016f54690688c3b1acea5f996c10b843080592222ad06a910dc8428163672a0018b927432313e1b60b74218042b56e928002dd5101471069f028458cda419332f32a91e1e654209056b96b0cc81a650f86a648284186a317420a041a273a70b8310807aa550a41839521a0432550e01063f403b41360b853180488c0067e819f46a4067a0187000cb531054e55fd5ed9f403721141064881934859421a0403150c415ba009542304af099018b146f0c8510804321d4601517320a040066c418ed0629c186707c0a9620805c)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x401d508c17610eb73d0ae13447146f067a5d8c3f0bbdcfc021508c172e72406f981ae806ab81aac064c8192654a972a04372a160139da13d13d93c802d50d010b54318042d50c20100dca520437294e01060ac18ed063f41aa1068943ac1a3f10aa552a1ca816ae7ba53a821a042c01879001930064b2a1f18ac127b538721a04187806cbd0e08428167da82c61b040063f42e5d0e0100874320421d0c20136d064a09d2a1318ac1068b419f9061f418a37fd62da8c943a042f82ea0c601318740a040064ec7801ab51250659db2fe2f60075432041d50c60112836a42772516942577f7232a10074210042e1c86010c1ba80668c193d3e7066cc2a550e016663280a162c3fe13e06aa828829428c03b506abc19612ef3ff6ffea65429050e9088cba1f254a81060b4186700953210419b01021743ac284e04e89c01f8bc1b981fc500192b06394032a1c01438001b36421065c4a00032a4cc106384fa4372a0e0100a9830060e9486817b60679078d9d003a90a1065fc1aa3064d4b8cfcdbe58d61f250e8106add57b852c0678ba98842412aa3a55298ac187ca95a0433e11e01be87a543a04eb0adc042d062de1f290e816e60091b10dc8738043721c60100dc872043721d2010dc875804dd9bb1891df81a2c6e65fe5fc4e206bb41aab06506b841ab92b727f6ee413d0eb003b615414b1 (cond (Nat.blt j 16) 0x65d6992c1001b3f06eb019bb065e4585dec6f80372a1c10ca853804036a1501173064b83694c60129e8d8ac1b780019e0065e89941a3a52c00b9756042e550e0106b1f80e83f15a406ce01ba53c216f06fb46dc197213a0019bd43d0e7262068dcfc149c7dce202dd585ed41c25065d54e4413d0d48caea5d298ac17761eb065c00547accbde94043a066e819a00e423f068d0fb549053c1aae0b41f46247f865a0c19b0943a62b041af36a712f068bc00708019705307ae53c00a9745054a4790196b5770019fe0a9621804196906c9c1aef061841839122008310205400b851404c53b810a04014c40010019b05287a60843108054cde9c8d01a291f14ed4296019770c183f09a8d9f42f12ec04f81c4b83ec1866060e8b8c1c303700a30019ad065d47bd09de948c81a274f70699c018840c106a90cbce841aa000d642504f4b70c9421804025d09c1062ec600b8536044a03d437724ee2fc0b87538040066988ac1a202a31b63fa6ee2a20612ee2bb6ec36883a721a041e80065b169802e14c817e15a10053102042e144201109f86c75d398ac13f427c2e885a743a04fb4cfc0065f888c039909414a9a87c94b06a1f592c1301a7f85a421a0769398ac10019781fd067c89b0e9402a1d4813a057f4b97610a83108047f4eb4ba92e83d8cad7895d8ee81822d84e62b04be00064b81b3b 0x100d984004706dccfbc7fcdbddb53ec18a143a852a045dc2e90c20100186606a8018265ac5ae7f6146b0dd09f43710c6010608cdc9fc50f254a81072a01b72063f819e006580dc0372a12014f53e92e0000210c841061841a7b4f77f1067acdc0193d3fc84c952a0693254a810f50fec8380437210e010ef070901873064dfa5fd96c106da81b6800ea973050ea5ca811611fb066d87f14a806a376f065841aef0019ba0bf230060813b81a7201fe579cfe50ed2bc006f941b78068a8409754380401d50d013bf0e3071c81bb94ea0e222c1f17e60019fb066d41be22a0069d578559dd782a10b8e2355651a157f5737f370d539081854561063ccbe00067e9fc89fc1a7416c0b7531804653f2f62f042600974230418f00649819e0069b8032a504185a943a0429c2d02e4c61082810b90019f47ea279069b8891ef8306eac01d4c8417e57e30719c7ec2904fcba418e92e727a53500923446c66e6e6063f03fc7e93f9f89b8018f4064805b42a10c6010715332e50760a2071961690c681061d0f941aaa0019ef066a51bd006ed89d01a6953b45207c2295737e74225390054212042e1486010f75b3241b2753f144fdbedeffa990ca4106e8d5f99a01a2e063d946ba069893e05883e47b41b03ee146014690b87518047c8595ee80067a419a35af26e065a4f315420a046a51b118329908241)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41b3f7eb087210804025c84c106ce41b371018f528b5311e73b50608c1a3384a752a06a365d28106dcc1b7506e8c194b80199ee41a330694f3001a385fe062d183e10852108050d484281975a62b06a1724ac11e02b0843a62b041a2d06f0018705f8062c018ec3e4438752a053d43ee10e01001a2f069a53d41e018a506ef45d41dcdc86c01865062acf060f41d8186d062b57d57cc1ae71a42e856327d27c07530d808ea652190510ba6548044070f1fb431b5071e81bb92a206bf41869972a61b046e06e4006994cf16b45001a6433b0c18a8462f652109053fcd5a90620018a606b8018665ee060d8ed47b0ed018643b3073a81bb4065801a223b206453842c323001c7e4ed06acc03a994c1253f003b594c1060cc1c342e23ae7ed06c9c18bd3d306bd419ff4459c0068901a264ea06ac018a206af14e09c41a89c8186200c9742040321d4c1060c01a8187806ec0187e0b9754804186106a9fa9950e41f654329052861f2996814fa4f44f8c87e65b040365d08100d9744043f71d20100dc746052070a0ad8e89f841af9062c4032988c1743a62b045dcaf65b041ae67bc952a61b04187b0ca95480419ee001c22060c56dd6e43729d2011c182e17e067a85fc1b2c062a29cb186c17737712251002a1d4c1a87d65b049d81b3900dc90ea1ca81477438001bfb061a81aa4060a96c01cae 0x41ab1063e41c311e90eb086a4ff418e33b4062854947e15e59f4006a883ac18f8063f81d0ccc1ab03ea06556c070c07a01aaa0a20638818e06686661f7414915f8b064f03062b0187e06280cdcff10e148681001bf806a8018e0063f028018d5a818be394895d8cc41aae57c24207494193a4c18f63e8337062e8f11100ec8884032a54c106a073ac1b26001a7d06ca559c18f907d33a0052102041b7c0b9510804290182900975170418df0097211041b75015b818b663e063d821d4820137d008752404198019480c159a0b72213ef06ea41ca40b4069b5c74187307e06ebc1bbf07f00ca61304bec281fd02842901a6e0a3001a7306ab418ef594f418f106cad7063a4c901aa13bb32a073062b421d4c2013a306650306c915a0025d48c14a9377001a70069c81be80ae062b80325d101320069f5206f00cb95104f0b9521804dcc025d49c10669819e42c18a8074b81bf8069982a080c9430804306dfc1b6b067cc1961769a8c953a04fd85d01a2a01ff5fdc7a83c62b050e1c86811713f3318520a040068e50e14828106de2a1718ac1001a626280621ee22600b843404eec1a35068a47d18a41b7506ddcd2bd068ed3ec5f0d9848cdcdfb40068a819ba401fc2880068fc1a7906bac18bb0b87548054a018bc06bd8032994c144db8187b623062ccbb81a6b3a574187d071b0be9ff41b3d) (cond (Nat.blt j 20) 0x50a81abc73c0fe01ea4182f7eb072e81b79064ac036843706de8ce0006c9c1af906cdd694fc0fbce073a1cfc8d01ce47a7073a81827073e81da100ba84304182e06488da0f4f61c18245f207384ce03ee1d20123723800fba840403fa99413ef0709cfb88e9ee41b6d749521a048e08f08dfaa5cca41364001b2006bc81afe06ae01ce1060a0f9c2e0fa41c7e3e8072f5e81ce01cf307b3be72a5a2068072c41b6a067f02681d2906ac8d815e08c92845066988d4006bfc1af106cbc1cbc77f729072c019fb5a100ca63304f9c1c7c3e6073841cf1974a63b055cc1aaf33d56f57553822f47e415320a0419a40a7410804006ac83edce0cc8192e064a01c601f806ae83e8fd4290d8c1d41ae057c446dcfbc6e46e018f842c06da8ee41d80372a00106fecf388982881c55d4300e6525050811891f8307b18c951e498c1aaa066887ac1d78001aaf1b51b4063d41b67302815941bd5e41cced871b63ec064ac2bc18ef5a51a5e995281d7e654a04c895a6a75d0e8106a9959879d4bc7a0843a3330730659819e6077431520b041a2323e16d065f4183706eac006aa86c06bc18f006d88706a3b10097425046c0f995c419250a9543621b05950c424106e9fb69886412391312fb06a8158078549c369d0e0143332c060c41b059c193f067f41c0006391aa19f94995e8006af43b018ff075334 0x69cf18ac12a673f73d2054710e7a85d62b045901c7284a721a0769f98ac10018a1854d63b05521c8681072844001b305ac0a872180761f98ac1001bad0c5181b81d247e7074e85a1e94dfd7cc1af91b1064853a140689c1925973e62b05ed96d805e3166061a59841b01d227e5074e1e8cdf41c7d32c064bc9d41a25067fe5ce98ac123c017845901867101a81d207e30615bb3ce0719ce8c506bd418cca805e0074dc1a41d217783b3073fdf8858d40605ba07198e88bb1138d06bd36a7f9ac142d071e48fc1b2169b1001d50d410619001d4c8c141f001b6f06bd81c76064b81ca2074c41cfb58fb94b81cff7760f6064c1ff06e654109049c89cc1ba77f327423762bc7da95a046d03ee14e01b8fdc7a04006da41cf644dec1cfc060e401d50481087541804da588c0096b8dd9d073d5db0e9c1cf776e263073cc18f6063b1fa0f5f206bd88d005ad375701cf476b3a6073d9db49881cf213677336d073c01cec060cc1b690c18ef063ac32950601341af47e04ad0648819f4016c41d28073b1d8c1cee060c56acaf403f6e981372401c36641cef7b213377036a06b90ff81c6a063f09883ee152015ad0ac060d419f10ba9758050001b6006cb41b2b06c856074881cec1cefd3fd800e6535044bddb0d990d8983f98c82413f4008654004fd46075320804214c8201060a0dccb06bc01c6e))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x13f60798980b906af01abe06698ee821d4c60167f002e41d737ec00dca82041cb3078ac93f1629076901d6e07063f0619c18310097323040254c9c106b851a81abf065f5df4a068d61294868106022152f0610728369798ac17797a1757fc4a0ecc18ab87dca5a0401d4c481a53c61b04006ee41b610b007598182906a941977101c41d6c062a4021d5001160067636060f8280fa81d697e0071d01c6006ba01ae6068b15bceb41b6e6745fa4a80ef7bc065e81d610ad7ba2bd17c84a751a040077801bb60ad0758c1f8fa1fc818261a77e406f8818aa6a26a0062142a41804069801a302b6547248d51943065d01aa254a873a041b6b461267301afb0f6071c4007585fc01d67062901d357ae7b03b64763e77aa069f81d2f001dbd06ecc1b3d0aa075d81d600608c69018a77d1a01d1e9c1d2a381ab374f40032a59c10a506067c67e06ef81e8f91fb81d65062881e307e0070e948c18b63295358ec1072d492b10b54108043ed50601854a63b04010c408100fba54048ac1aa243b081d2d7a67a83ae46e3bf7a2069d81d2701fec1969069ddda5243723d418320a043ac0068e5529c868120b764001b3107e075a81c6d553e01c2f074d1fdc5e0187b4d0f01a1dec1cfe0097327041aa64002a5d4810dca75805ec8eb001d5094106bd59bc6959b41d347ab0ba5418054fc1a3206bb81960 0x41885fc1e3b2e50a6675281e71075e1fc4abcacc1af9076a1ffc1daa0639cfe41da4061f458818e5076881ae542a2fc1bb6909d8fc57bb215a1b001bf606df8842663e0ed0768c1845f81e3a241d777f0161063901da1066d9ef81db92e40a5674079c0ab8ac81af8075d5fb8187c0be428076a418e61e74a57f2391e589dab98a14a02a14c601d85e62b041a70565001b7b181d70781d747ed13e06384dcc567d0ea07691fec1da60638cfd41da00a2671061e41d7e06b85098be05ec1e37066ce94f18ac100a8530041c797e784a621a051cc6d1fb0063d06ddda081d707e913a062f41d7a177078ccaf41f85c85e83981d7c66d061d59ac1bff061c45065fcae41b71001b76077dd8f19176078c8af01b7e0e5075ec1f59b01874060f81d7f7f6076c4b2f314ed4032a1881078941b73060b4197b06dbc1d210698cad41e98cc4e019a32b700753200654e98ac1001bea06dc83841d7b7f21cbbc1dad075dc1e59a01870060e8b301aec066a1ea01ab6545c82c8ff01d7d062e8fe98c922402a1d0011ad1a00c1b7f422065fce956a17eda8d7d803ee9c81001be706dbc2f81daa075d01d9994186d241ae9070cc1d7a062dd2405bc2bcfe51a92dd5d2a1724ec1572075bd1d019a84737b0115e81a62622537d75e62b04006f901b6c0bb075c4183406ac019a23c1f05b01cd988186a0ac) (cond (Nat.blt j 24) 0x49c8025d5041732070e01afc101a3a4f206d9aa3254a810da8218041ba60c1cfc5f2001a41b65072a59a17c5cec86150281a8c942a042ea08601001c3e077916b8b29fcc1c37088101db67eb067a4f9c1873067ec1dba001901881e2f2ff081db506281fd92b12a4006307aac1b3f068cdb662428001892070d01b3e06ef01d7a0ca9428044076c81a31839542a058fc02a550413e40018e6062d03e5ac80769661071f41879068b41dae001c3506ef1a06fd9c5a507800e632505fac1ba70074325041b36364008743404e841db26a348e06e8c014841410052103041b310b97528041b201c1bb406fe01bec0ca743804329d4601090a41bae2ea4e57be52010006ecd306dfc2e5d0a0123312507091950842416e54fd001dfd077ecbacba8bb0257e067e819f8061b01da101a976a7996c1062aa0ea54a81075f8007490019484811d2ac1c630fc67f6ed6bf6a12e64b113e0629c19f900ba956041d7b071a9cc20ea50a810060708887b8075d41b2446e06dd002550d810096530041c72067e8180d90385ac18941b204f26f83ab0ca52180418b500a7541059e01d755b12bf003079ec0081e7c0199c1ba10f0076f01dac076a81da6063a418210a817c677061fc1906841e3d2e7301d7a7f31643fb0639c6901da406b9d0b0bf8b106f41e630c1a6fca6210904006dfc9097073a43b81dba 0x1063e418f3071941e34078a01ab106a9d6c81eff077bc02a14dc1070c0600dca32041deb002d02c81c344f94fc5b7063b81dffa3c642a041d650708c1bb15fba3c921a040071d5bdc2c41e305fa37106eb41801ee178186b061a41e26078881a675c1b90cc1c2f44183f060dc2841c2b07a881de9076c41d41a7906a841ca14e50ac11a100a652505abbd90842417a077e73c942a049060e42dd50a010c7542805dddd8dc941d33954a60b06a57d92c1672421a60b0485d502816b333736e87ca42a0400a507095ddc1bf107406e84b942e1d4a0100b8754041a3d06fb44f09f6a5f992c115ac84001fc2841c2106fb41a01b7d538742a04ea8fa0a901c286ea7200dc8538041c61070d4306fe41db7474069bc1b59f81a9d8ddc41be985c942a049e00070dc1f54b8182506d0b85428055a1cf01826001ec1e7a06feca84906f9c1a81b67070e4d2f700dca5604d00dc655041eb00709c1c235205fd62215006dbc1bb5066bc1d2b0da5218054d01be2528741a0418836a14a0106c997f8f001d41b71066c4b3c1b6d06dbdd9cbd93ecafd5c01a6373b001c3807406dc0010840c100a8644041ea2381c3047a105070803074881c646be06eb01db837f95042412ddb400834f710006f06dac1ebe068ec1b65072bd9b9dddd84a2400ee4e206f81dd81d20001b41bed06ee5c06fed7c41bf75f6)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x107ab01eb206df444a47e11710b85308042845c41c72061a81db606ce9aa769f992c16622ab067ec00fa07abc1eb30097545041ab306cdcce5a99ccc18236a36a5003e01ea77ea069a81b3c075c01eaf06ab818205fc07ab41eb106180032a1d412305b357e67b06cd5ba5a801e1a857c9ef48d41ab12616a306cc5cac19ffd75e64b0400f5071bdf941afd0698c04fc6aa072c81c6e4b5069e0007bb1ce41cbb072b43c43cc1bef5393d9906e5ccc3fa50e01076f93e919003f7298100ea94707a9084241101c6946d5a04316ee6a57e1cafe64a060f290a81065f41e3e001c6c7320ea0ec1b2076e01be8532070e02ec1e240ac1dbadefaa7f9928106a068f4197d065fc3ea5d6014bf728078cc1e6706a90187800fb73404ca42e57e6dff99681061d00150c9c147c003914b81ab6064881e37001ca90e372b072f81dbd0e53a500a6325041be052a07307bd18b4e07491b8d77b6068d81974065d81978078b41e35078e41e6100fb834041a795ca07a981c6107285ecd300a5325041a6aeda532904a00a65370694f98ac1070e5f7e572f076fc186db87f64b047c4f0ae0b95428059069ac186900a752005149ea1dd1cb81d6451a955721a60b05b9cdace896002e82e01bb652011ae5eb0196e078dd88c19b21c1ea718032a50c1077bd4ea50a81200071fc2d588019af110d41aa34ff06a 0x100e802f9a9c194013f079dc1ef407dfc1aed42146a668353e4fcc4801d2b004f84f1e901dbe06c34e07cafa990864107bb01a7d07bc81ef407bd81b73069fc638182f06abc35321cac81e29076b7fa98864106a80013b07ca21f2992814fc076aa50a986c101df84d84e01ce006bb87f9de01e246eeea97219054b1dd539948818e54f952406bc7aa508641739420a04dd41b3f3f7007521007aa5486416ec073fdea53b1190007b841a7206bf81aa8277076b01b78004c41f7306db41ee006a941ee806b9c1ee6075c4183963513f9908641770538741caa072e018b600c8744040072c01f3012c12e07b941ae4060d98c85d4adc1ee1075c8fa16ec1efd07dc01b6a07af41aa207b8c1ee706080182206a80fd41b72076981a7a6ddb9a5ce94598fa41f68853a62b041df72c1abb062e5f84af98d93e81b6563f12014af03729ce012b600a9730054841c3987a954a04bc81de406da92fc57ac4af181a2e004a41eb87fb069ec1b6d076841a7506add8c81dad7bd062d41daf07af80329d541141b680754208060e950a81070d92ac1de0068aa94b186c100489de81ebb06ae9b91c9d3e8ac800728c48c4841eb2069ddfdc295fd41a7506d9c1d7b069bc1eb81ca8c021d51015ee6ab265008742604015084c11fd73a26506ce98c82e10820183a752a041c2e525076e019fe2ae001c7d0fd) (cond (Nat.blt j 28) 0x5e9c1b3b29dc0017c17a07cac1ad691ef01b4186e06bb81e2206ba01ab6069f81abe074a82a1c8201070941927060bc021d49c1007520005b9c1e3107652d06ce5e8ddc03ee9ca01060a80175177481b336710749436a10e0106ec81df606eb01b6206ce01d81dae060986073f8cf8de5bd95f9ed819c186887c942a041c7107cb81f2c07c91cc4b301aa176177fd87e64b07617992c1069e4207ec41b2106ead9f007617fa6b96b7005c45bc1bad071063fc1b33076a41df1069fc1b3d06e9c1c27301b2d66b073fcb181c6d7704b81615b70618ddfc0150c941068881a2407b941eed1c60653eca7c942a058cd7e01821766063ec2a1d4201060d801d4804162e005a85b01f651c1b2866606cb81da47fc06ea01b018fa06ce01ba2073e81dec07c941f2307bedca14ea10a8106c85cea10a8106af81a76431736060f9b6bb6a109ce418326b16af0059c1ef807e9c1af77e767276b06e85ba41ab3074dc016607cf41e740ca8438041b2301eb05981de607ea01ba207407bfc1efd07bec1ef506bf1529607ccc1e7e079981afe24aac2dc842010074213041a7206400b7424054c018f1061e418b9076ccb06ad41835508a41e2f101af166c00b7524041b7a09fe81aac42941ee81aaa4fc074b848c01617a706bbd9a9007bc01ab3060cd2227078b41ef84230cf52c3f5341d2d7b74724fa 0x100310198019484c1004259f0010f36a3194a810025418a7002077900081f350041f05f95084241003681bbc003063ac0141d6c5730055c3a8c642a0401084a4004501be80043c688010c075800141f62005075c80181efb0050a0a80141a2300528980024446f00a0f90091bb62500806ea00241de93ed008077997dc01c1e2b0086210040141e2b00762100400c6d4019084c1006c46ccc07fdc1ef124c8c30bb06fb499401508441006c01d63076ec1d311af1b106c281ef3073a41f6006a0086420059a41eee07fd8706d06f981af2074e1a9dfc02842f0db01af0078c01ae4063b802d50d810738d3d41f6832f061c41bab070bd30085430050a018eea5dc84a041cef42907aa41e6753a872a050ac0074ec6a46ac1d3d66407ba41ff1438742a0419c1be007bb01ce207ce41aec074c9a85fa81aac06e880366108107ac41bb353d0766bb006986a018c1b6406f91a88189300a8434041d3507be912270087320046073c81c7e073e01cf40a87428058a01e37078d41933062c419e7060d45d41f220a8542805a081fe2064c01c320fe0068c1c7f7720a87528041ba206cf01cec7a14e90619188818747b06663fe006845fc02a1090100a8720041d2d07ce01f2e06e0a8210805406ad81ae006a801be0074981df63a15a63fa7be06f0ddb56bc1b3806ff818600ba542805dcc18e9)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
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
