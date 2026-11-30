import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,true)],[(1692,false),(583,false)],[(1692,false)],[(1690,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002982e990601003c02e590601002882e98c601003b02e58c601002982e5c8601003a02e588601002c02e548601004b83902e594201003882e590201003802e58c201002f82e588201002f02e5842010048c03b6e9410048403b6e8c101c00ecba5040680372e941003ec03b6e54101a00fcb95040600372e54101c00dba9404006000cb98004010032a60810000000fc100ca9800400ec00edb730404c032e9c0101b00cb97004078f00ba8700403c700cba6404007600fc96104007707400cb96204007507200cb9600400b500ca9650400b307100ba9630400c70025800af06d00ba961040381ac02e6194100700ba765040301900325d84100a06500b97650402029402a5d841001a8000027c100b8763040067100261d94100194000007c100987630401402e9958100285700b965404007f5402e5948101000c964504038032590c100f00b96440403402e59081001b402a59141001ac02a590c100400c963504000000df0403258cc10000001bc100b963404006100a96370407c02a58d4101d00a9633040000000f04021d8cc10018002594d8101600a96230405002a584c101700a321504054028c84c1013006321504044018c844100f005321104034010c854100b004321304024010c84410000003bc100a96030401000c8414100000023c1003210304000000bf0400002bc1 (cond (Nat.blt j 2) 0x400a826eedb9109040000005f07b7184241007f7b258424100983aa584241008fb2a5842410088c6eee1d84241008846fa61d84241002c7d94c4241002bf994c42410028595084241008dff8c84241008d7f0c84241008cfb0c84241008c7a8c84241008bf28c84241008b41de60c84241008ae5cc84241008a7d8c842410089f98c842410089718c842410088e98c84241008841d594c84241007ffd0c84241007f790c84241007ef10c84241007e690c84241007dd90c84241004a83faa6201004a03f6a6201004983b2a620100490372a6201004884d82ea61601004d02ea5d6010040e90030ea0030ef0020f4007a05f836e59601003e04b02ea61201004a82ea5d201004a02ea55201004a02e9d5201004c02e5d5201006f05c82e595201003b04802ea60e01003f82ea5ce01003f02ea54e01003f02e9d4e01004902e5d4e01006c05982e594e01003d02ea50e01003d02e9d0e01003f02e5d0e01003c82e990e01004f02e590e01004902e550e01002d03a02ea60a01003982ea5ca01003982e9d4a01003b82e5d4a01005e84c02e594a01002f82ea50a01002f82e9d0a01003982e5d0a01002f02e990a01004982e590a01002dc2e950a01003b02e550a01002c02ea4ca01002c02e9cca01002e02e5cca01002b82e98ca01003e02e58ca01003802e54ca01004f83d02e594601 0x100ddea5908641006ba6150864100783d9508641006fb99508641006f319508641006ea9950864100dc3fb0c864100db849bb70c864100db3fa8c864100dab728c864100da0a9f2e8c864100d98aa72e4c864100d93aa4c864100d8b2a4c864100d832dcc864100cfbf98c864100cf3b18c864100ceba98c864100ce3298c864100cd8cc6a58c864100cd3a94c864100cca5d4c864100cc0693d94c864100cb868b994c864100cb0683194c864100ca85fa994c864100ca3f90c864100c9bf10c864100c93b10c864100c8b2d0c864100c83a90c864100bfb290c864100bf3250c864100beaa50c864100be04da610c864100bda9d0c864100bd25d0c864100bcbd90c864100bc3990c864100bbb190c864100bb2990c864100ba84c9950c8641008b4283b72d8241001fbb7298241009ebfb258241009e01ebb725824100aeffaa5824100ae43dbb6a5824100adff2a5824100ad7b2a58241008c4aebb6dd8241008bfb2dd8241008cb2a5d8241009d08b32e1d8241009c87b72a1d824100693fb1942410068bfa9942410018bb72902410038caabb6e9024100388aa3b6e50241008ebf2590241008e3b2590241009ef2a590241009807f661d90241014edca3090400b527cedba30904022eec96309040271ca963090402361f3987630904026dca9620904023b7284241002a49c3b6e84241)) (cond (Nat.blt j 4) 0x100b912abfb6e5241008fbb7299241010ebfb259241010e08ebb7259241011ecae3b6a59241011e7f2a59241011dfb2a5924100fcd1f3b6dd924100fc7b2dd924100fd32a5d9241010d8ec72a1d9241008abb7298e410109bfb258e410109089bb7258e410119ffaa58e4101194a8bb6a58e410118ff2a58e4101187b2a58e4100ef519bb6dd8e4100eefb2dd8e4100efb2a5d8e4101080ee32e1d8e4100ff8de72a1d8e41009d3b65d4e41007c3b7290e41009c90e3b6e50e4100fabb2590e41010b7aa590e41010af2a590e4100fc0eb661d90e41010bbb6d50e41009cbf9950e4100783b7298a4100ef06fbb7258a4100ffffaa58a4100ff48ebb6a58a4100fefb2a58a4100ddd083b6dd8a4100ef8ce72a1d8a4100fd72a590a4100cf46c3b72d8641006bbb729864100eabfb25864100ea06abb725864100faffaa5864100fa489bb6a5864100f9ff2a5864100f97b2a5864100d84fabb6dd864100d932a5d864100e98cfb2e1d864100e90bff2a1d8641005e3b7290641007e4f83b6e90641007e0efbb6e5064100ed7aa59064100ecf2a59064100de0cd661d90641005b3b728c641007b4ed3b6e8c641007b0ecbb6e4c64100ea7aa58c64100e9f2a58c64100db0ca661d8c6410078ceabb6e8864100783b65c864100cebb258864100df72a58864100d88bfe61d88641008a3b1948641 (cond (Nat.blt j 5) 0x1015cd4ae58681015c50ae58681015bd6d8cae58681016d24ca986c1016c9cca986c1016c14ca986c1016b90ca986c10169e58e906c1016aa4ca906c1016a18ca906c1016865928c6c1015fe58a8c6c1011a19690c68100ed214a586c100ef210a586c1015f0f9a0ca586c1015e9cca586c1015e14ca586c1015d90ca586c1014d93ce1da506c1015c9cca506c1014c93be1da4c6c100eb210a4c6c1015b14c9d86c1015a90c9d86c1015a14c9d06c101598c9d9068101590ee14c9906c100ea95098c6c100ea1509886c100fa14990c681013d5cee58281014d658a982c1014e0c86982c1014c658e902c1014be586902c1014c8c86902c1014ae5928c2c1014a658a8c2c10149e5868c2c101496592842c10148e58e842c10148658a842c100dba0ca582c100e92086582c101480c86582c1013f8c85d82c100dc14c5902c100e91485902c1013e0c85902c100cf95058c2c100df94858c2c100ce9509842c100d914c9842c100de14990c28100d814d90828100cc9518c82810138ffb2a5a41013849fbb72a5a41010f539bfb6dda41010ec9ebb72dda41010dc9e3b729da41010f3fb25da41010e89d3b725da41010e3faa5da41010d8bc3b6a5da41010d3f2a5da41010cbb2a5da41011d09abb721da41011c90a92cbb6e1da41011c10a3b2e1da41011b909b72e1da41011b0f9f72a1da41 0x10149369f90ec101a8325b90ec101b8ea5b28ec101aa21db28ec1019ea59328ec101af6a5b10ec1019da5b290e8101a818e21dae8ec1019f98da1dae4ec10188dd2ea4e81018b612e5ce81018ad52e5ce81018858ba1ee98e81017fe16e98e81017f5d6e98e81017edd2e98e81017e552e98e810198d8921ee58e810198616e58e81018fdd6e58e81018f612e58e81018edd2e58e81018e552e58e81017a9d2e94e81017da1ee50e81019d659298ec1018e96d61da90ec1012aa15258ec1018d97ce1da50ec1012b99d36e78cac10189b25b8cac1019a6a5b0cac1012d19530cac1018825b28ca81018a978a1dae8ac1016bdd2ea4a81016c56fa1ee98a81016be16e98a81017e56ea1ee58a81017de16e58a81017d5d6e58a81017ce12e58a81017c5d2e58a81017bd52e58a81017b54ee58a81016b21ee50a81016aa1ee8ca81016a21ee4ca81017b95a61da8cac1018965928cac1011c19528cac1010ea15258ac10179968e1da50ac1017916861da4cac1015fe1e50ca81010ca1650ca81016ca593286c1016c258f286c1016ba58b286c1017da4cb286c1017bea5b0c6c1016a25b28c681016c95aa1dae86c1016c15a21dae46c1014e5d2e98681014ddcee98681014d50ae98681014cd798cae98681015f5d6e58681015ee0ee58681015e5cee58681015dd4ee58681015d5cae58681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1018d76ffb2a81018d36ff7268101ce56bb72faa6c101fdb6fb29e8101fd36fb25e8101daae3b25e8101fc36faa5e8101d9ae32a5e8101cf771ff9ac101d876dff9ac101ea21ffb1a8101ca55f372fb1ac101ef57eb6a7b1ac101ce5f8b6dfb1ac101cf2a5fb1ac101dfb61fb1ac101df1cd2e1fb1ac101bf55c372fa9ac101db15bb727a9ac101cb5edb6dfa9ac101dd361fa9ac101ca5ecb6dfa5ac101dc1ca2e1f29ac10159372f996c10158b72b996c101583727996c1016fb6a7996c101e9b6df996c101e936fb2568101e8b6faa568101e836fa9d68101dfdcd5bda1ee59681014cb72bb12c1016d1deb6e7b12c1016c365bb12c101dbea5bb12c1016b9dd36e7a92c101c9b25ba92c10149b72b992c10169ddbb6eb992c101699db36e7992c10148371f992c101da36df992c101cfea5b992c101d936d7992c1016a3197992c101d836fa9d28101cdea5b292c101bf21db292c101be9aca1dae92c101be1ac21dae52c1019f5aba1eea5281019edd6ea5281019ee16e9d281019edaa21ee99281019e616e99281019ddd6e9928101b85a8a1ee5928101afe16e5928101af5d6e59281014f5c936ebb0ec1014f1c8b6e7b0ec101be6a5bb0ec101afa1dbb0ec1014d9bf36e7a8ec101abb25ba8ec1012bb72b98ec101bdb6df98ec1012ab72b90ec1014b1bcb6e790ec101bc36df90ec1 (cond (Nat.blt j 8) 0x4f950e488418418cba418032dd4a014a02660772ea4247235be602c0fe8c9828832e14a016ba1fd17f0c85328041880321d5013f12e132dca8159a7436d50a01221060431760b04181be6a5f992c100488e0a63fc1764ac2e800fdcb40429ceec190321d4e016ed4c02d4c84156d3233e92b7177a97e65b043b9b9c3f72120108751080421d50e016b684cb52a0403aa5541ea95109056a88560742951b041987d432dd0a0100f85fa43d5b6997a00fdcb8805d5a84783ae47e46a4223ee00b76030402dd84c123423022e1e66eb1683c2108420106b78accac43f6d4a010fdb7280434832dd4e0153c0e600bf478c32dd520100cb75405509d86c10cb53280432d50a012a64381220853108042150c601e6431090400e472163f3626391c32dcca0116b1b90fdb7580400e10fcb728043f2dd60127f1b53021d4ca0163900ea43f6e16010fdb848043f6e0a010a82803f729013ab36f43f42d3e33af7680691f16b01270fdc98804de2e325ca81b8c974a065ca986c10872108065d298ec163808743280400b163a43f42b3e33ad37506b72a1ef6ee1a31276786620614f12b33670fdc63805b9c3f729e015e1a73c61b0421cc42012421d4c601a75c63b05ab19a83f69d601752961b05d5258ec11380852108042150ca016250158d7994c6582c107a66d01cf772ffaac1018ddffbb6ff2ac1 0x16fb6fd72168181c8c3adda5d9c36dd5201975a63b07b25d4e41a75e63b044d04c99231d798ec12803725d01dcfea7a058ec184ff5ed801a006161e6fb0e3062e97992b8a060b5cb43fb262014a96a323122316d4276fe6ea50372e1601692e003b2dd414a129395eb07ccc3951d8ca8173d4be00dc97604371d520175ca32a071d78cac155af404631774ad23167d3510feca88043e1bdcff9bf52d91f82ed21f4217630a041d90ca016bd7bf4e02a22ea5f0cac17a21e9732724421630b05d5258ac10854218040060d85bc76ea0b200ba75007b2dd4e412632390fecb88044e91d9be52899c803fb290114fcdbc871e9a75c32b05acc01692876e40ac7ff7fd0fec978043fb29e010dcb758048f19a87a91f0fb9ac5bcc21d486012a52712776aadcafe3b0407ea097f5de0efc00dfa43a03811c3aa7d8ec177e6b4001b02004fc18337c38d7ccfe43957e51b50e41b5df08c5ce06cc76ba3bd6b46e40a20c8732805ddc1f02b48d10a2a5f98ec137d23707225bb801d0c0c185cb74a042d02150c20100182d4250650bd4e33390db832804bc90c86b11988a92b89d184bc0675f23f24280a52f8382c89da172dca810cb8548043f7216012ab3ff0542108040321cd010c87318040321d1010c8743804cb8320c4201731960b04d8032e10a011f10c843280407ff12b5c2bd2d4b4af68a33b)) (cond (Nat.blt j 10) 0x17e1eca75390407ad520274105bd3a1eed6c92d1934182900dca74048cc0329d0c1014ccbbd6bd395f90ffc54fd7f66bf432960b05aa1fb72a7992c1013987e94c0bb16b1389f84ff021cc82017aa060d95d5aec1803984a42a4cec2804fc46371ad0730db732804bb8ed05b44ec5b1ce54ca582c14df8007e51f65a852c00e65350517be3f91382eb07306f2801f44e04bc7af5a6743961b05ad5d0e582c15282ec7a3060ed3c8fc0b0db842804371d0a010db742804b9c210c42011821d50a011660b42631321a1dbfec7a07f98c4241c74e63b0404e923d4b17a457b742961b0421d082016a95ed542960b072a7996c17a2007919d83a9fcdef7b1908641432610b069d7192c16fa7e213900f88fd9be4019040c1327610a042150420108532080729d506416257a6006e9299cd43f5b7f743e72f73119d9dad9ecc8b9cfc4a4407406513c130a74c63b043f9de08944d1a944c90ddda9fcaa5f18ec1019e72a798ec14327eb0128567f272a72e43907372407e4a746b0619176af7ae22973a1241c8acaed800b85360402d50d0167d4a11634310fecb5804481faed725d281c97e63b04047b2107ec4334a1060f916a97a873446b72272472806706d0db8548044a4aa8372d5201126754a63b05cf6e329d681060671cbea75a050a1f8df841bba9fd8ec1730006a01a51e81837290f897e5 (cond (Nat.blt j 11) 0x10076432056ecaec02741e30662e82bc77263a5e257a2ba56c060956e95a09e1d650ca811dafec4309054800271781b5ff819e06fd061a81868065ec197576d63556f569ca9421904e4a81f03e81b31447f16e86e635f2782762741f866a7f72b63706dcea6fc4b05f408e47a5385d962a04026d0818a64a51b03271018aa3637fe4f11c31f76404a25722b2060cd8b11d8026b537325062d019b666533d062a128c6b818a4301cea5f10ec1326410a05fe89752941b065d710ec11e1d8ec97a04e90a00db852040066cf2a50c6417e46bb3499c7fcaa4d8ceb41d9042014781c6bf2a5042410d87328046e9cae506811ff85db72a043fb61601008f11d05fd4dd902812c21d48201060ec014c80012bb10c824100ec645048ec7cdd6e50e810db752804052023441f841ec3a83fb296010ed0be1b57ba5ed5b357353b1791780762108058b0dd0dc05886b0511af8182b5f623a46a527641a05aa45d01832a75c43b0400bc17e57b2a3013e88b85cd18001d90c015792a31a8117ed19d49d8c681060060b729d50e41013d88a90f05c018673223240843208043f6dd2011e4626668070a54c63b041830060e04f9fa1f9aa5f196c117c7e11697d2c9cfc00e67b24b953b5252418627fe2791740c03990d416621b62d101f9888dec13aded12dc1a95fd6d40399514179fad09859430ef242c84 0x1437203990860167c36e06c065ec036e1081583fb612016361018b3602cc361d52010d87218045ec68878c07fb73b0f01a3062d8196017a1a11e20019ed062b418f92f45e00628419750e106c069942841f4025d90c100986410419fa067e01921063acd9803a5900100e76400403a1900100eb64005200e6425043a9f3c03fb18c106a00ec6370419a700fe64305ca1bd803e591c13c19263f74c03ea508122b7ee5f4064fc1935fec620907f98842411b31f643c4280db840804372e1201240215008162126f547630a065d318ac106288187cfa9753904006390afc19b8068c01b01a0ccd100e87420419e40b94218049fc9e403ae10814819f47220065321047f8c009763705bd003aa5081009732306a530cac10e06e300b743104cd8cc9d2e4ca8184b932a0403add0811e3b75ec3b05fe44b3ad3f0ec113648588c9c00619019e806885d64c9021d0860126d06180cb5b9daecef4fcc35bf00feba504026926f38c8c4f9d524cac13bc12640f0019fc063a0e8c18200084324046e802a9076060d8196b6564819b1062e003ad9081ca6421907f990864100ea6420403fad94100fec650403fa994126423e00ec6420418280feb8580590b0c6c123d2f5060c07e843791f80feb748042c83e1a9adfb19681019a8be92dbfb0c4241085420805098c428100197100976470578c025d0cc1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x440018fb068c0f066adec9107b3a03b406afc5811a11801ae116a0679c198032984c114bd43729d6010dca738047814d4a984b2176dd2813c4b802819be5418f6066a2a5718ec10649419b106acffb188641761290e419a4103064b818f85692e0065f9400ca735040060b46b978c197e018c08c49d12e87d1e4a61b7063d41b10e0032a5c4106c0d853280588363b25681001a704403b18d4176b00cf98a818eb060b018ff139063e418fd06806b3703a406abc4c04e819b30669c9281aa92a1974c63b05cdc18b87a926d47f06518af41983e363b29e816e4ec9f65b040329d54153e00ca95104192201e91ba32a7d96c153b064800063d419ab42cfec6309046bcaacaf4062006384185b6b63a80a606a941aa7066d49bc0150c9013a92200ef1b6062983ddff56c4196c0f417c063b81cc3b9fafb27d8ec15ae00ca93104196600cc018bd43e0669c1a9ff9d5dac8e901a68776664060d98f164722600d84218040210850106aa16d80188404100d874404021d0581ca93109047981979fec6109051a6a570cac10639491b946e954c62b04c843f6d52010db54180431aa754931b0598018b50018e217da75c62b076ff29e81017b018ad6342a063234cc81901a876a206684dda176a52810db851804684388021d440163b0b8975c61b048062b405e72fb062a18bc9ec1821761429 (cond (Nat.blt j 14) 0x40190c1810669d2d86845cc3add4a0117607a32d17932f17800197b5b61bd57066a1b0068b401884001062f53bcc815ccb94cd419ea065901a340dcb728042fd2912b05ccc984fd6e019a3b7c943a04032a5141060b8617c32832a17317437007500ec643069f190e81975c64b041837168ec9f64b0403ab6610b83bb75ba43a05088bfc18a662a01ce59bc7881964019d11e85a41f47ac3610ca01063811fd6946dc063c236064ddcf19b0af4c9923805295fb062c40437620a04018c80c126917a060d00067c8e85f9c1ab933b33d1ddc50d418a77bb0ae4fb0a87233f50f31018ab77b4af0065201045bc18e9167063b4ff0fe9d6e8ca814eb43f0eb1f9188908c0066a37e3360c9acab93d13807c42982ed2f029daf0be0cf85cc361d4a0100df0cd80372a4c10a80a26fd3ef0ed4bf4b73376232374bb1f5088b08808adadc192c00cc8cd8fc111fd13e6b833a2260a5006335067891ad1cc1ae4773081960064a88a48a89990063a84f44e8ce40067841ae3772066d5cb96a025018ef0198cddc990a9d3b52e47a81fd1ac281633700d875404006488288e9ceec1ae61675819be066c9806b8001d50dc176e08bd047be5a406495ca80060cd8e41924223260063997bf2a7d8ec10669c04819e67418fe066c0a064b81a33066e81abc2c032988c176a0679d30c18a906423d35d5298ac1 0x137b00985ac1cb8192037a2a90a607a002065f8197a067c92cc18f5068d99f403f8062a8bf8187c06da5ab87d01a793419317a83782c19b3066a418a0201a3d067c51b11c001908441062948d8361d0e01008743604ac036dd4e013337ee0681fc753962b04dd4182f23877b85db73a046b46d803f119e84dc4406d89a9c3f908d0dd0841afb7b54314291a2061cc399042016281a5061b94e93c06c0ccc6c419ccf46cb63aa5e811bb1b31bf1b2369001b3f6a40fb15e9066200678c700a9745047061ec5f819e6063a5ec46846a803ec06b94187e2f206cf5a883e4025d84c1197c57f4032a5cc16b000ca9750419ba066f8da45eaa5f192c1c97e64b0418750678018e37ab17b1a4001a3f5018f05223335a667c1e2066b419a1065dd7a07fc19fd067bc31f82f818da0d99be9b9138019bf1735ec061c019b7ca9f64b0406b0068f52063b99e83c4780ec0e80db003a590c15419bc2235c19e436d33b33d5213283656ef068e02bc8ac5c17a4186da7c943a05700f841972068e8f063ad3f4cb96859dc3b8fcd09c6f47ccbccd8ce06c8018276ed009632705ec11e818e65e4323106c85a50d10e0361d0a011ab3373391a21a337f17a0f9975c62b040066916fc798196e068d8b0639d3e4ca95f59cc3a8fbc6e41b2c0064321040190c8c15e10094321040190c44143c642a06df990e81)) (cond (Nat.blt j 16) 0x1060d94d9fb0ef1f91fa81abd101876082dced478da4b20f32bf2207f41f70b5010ec594ad47d94c4590dfa136a4e816e6232010e41aa206e90183352b06db06882e4c82011f96e41f337b1fc52e13a2b21bf0b30018272484f77730608c19f2742931b0401be4a90699099c9bd4bd3dc18251bd1bb12c4b174b931a0404336e91604654792251bc4a74c31a5068f89972a5d0e4152c06d060889999b001018210c9a909d8c681067addb007633af6e50bb0af010b8e06a9c1f0193856a37b5ee6e40c4e019ef2a8524371061f83dc8a4eb819e92670ba33e3ee84db72a044d8006c95be01a75301aa507a064d95c0189b884e50f91c87f86d5280d4a40a700db75404be0c9c1998a428d49c1888eceac93a66e95230a40e20a51ef3eb183123344068c806f6069cffb18c6416bf13643b28b068c11bc7ed1941b740608c895ef5b84ec49c41a322019e40606ed2242726e7067a81a620a4068f050658848589e50b186c123800c9545053fd084284c8f63b252814ec1ea3a1128009a109d842810543208046a94a400e623b3ac7aa01adc4b90cd19c7cc6a81a300b943280499c7068f419770bca94c63b0419ba0689838c33a93bb062dc2ad086582c100ff46981a2c101a3a065d02e419b806dd41a72006320104192606dd8018c4041064d0197633e4f14f52626b122d2752340a70a30a9 (cond (Nat.blt j 17) 0x403b2ddc12e73227fe26f061e16f0fb41a7f061d90b81a314687a206f8c19b5060a8182606c9cc98c8d6f8fe86061892b1ae09c018fc3e30dc752805d7290e81c75e43b0772bf92c1063c0047b064b4e841bec06aa81a744f1ea6421904ae402150d0175ca64a04af4371d4e010638400dcc80101a20003068840081b2001cf91c9ca09b85fc1af14a44b820ae4ca0980cb0bf4fd03fb2d201067e0182b7f17b13b73b64a92604e74e5061ad6cd6bce84fac9901a663e00087432043e1d0e0136d064841dc18e90085436050901a35067fcdd129002dd0d812ae2aa0b7320804046b7211780818fd07337172343742707e0a90bd067f01a640bf067c0fd4281fcc072017747c4b023c06a11fa1e890988e43d818640615a606de9dd8183a50edc4b0fd01d8c4201069d07bd8972c31b041a670119dccdbf45d11e52b48e47c12ec1aba0675419a07f75ef24f9ca4d106ac01bb2061842183ccddc3bd6a45c45bd09c5c0006add199bf05cd1e12b08e145ee1ef4ba06ae4197f20949006abc1bb1061814e01abb06c3ba006510104da9fef2a5d4641ca97319041a24069f02f9f01be05bd1d12a08d105ea1eb4b606ad4197b1053819fd0df742910b057bc197101bd85b51c92988c8e5e81e94b406acc197900641010421d04201281a3d0097421047b819f8c9742190419ed0688c606a941ba7 0x13241108150a586c1063cc1aacea9f65b0407fd06ca819a9769069801b223ad001e01ec300ca972051e41951d4c061cdf8dbc41ae406af01975067001dc187e6fc06afd2c9fb1e241a71470301c2d061d01870652e25f2992810dcb83805f06058a9dbf8193cfea4109041b20571575973a41b05767000b8731050e403a98d41fea310904006e3a306f4aa581ae5061d9bd01ab77e40618003b2a5c17a33bf00feca5050f8196c32706ae41ab72af06289ed818b82b04ae43a3635fe01eac1b1afcea01b38061cd29d306ab1bbc1ae26f106ad03cc1ab2070c01a66465fea6109048f5ab250a986c1280259054106f881aeb06ad48dc1a61065993aba9fd92c1b8ca43a04cf616e50a8143367b752a61b04372d4a014b5b5ca43a0436d4ca01001851f0806added81af906bddba8a91eb9eaba9bf92c106bb03725d6014a00649802a5cd4197ca63a04ccd4f19e3a9bd0ec185b932a041a2b428012b4193f3b3975a64b07aa5d524100ea645041a310649bfa990641975a43b05b80fac05529d6368064e4eb4bb8ca41825276061fd78cfd01b3906a981a38437435061f4cf081dab41a78141aa0064cc1931c75e64b07aa7d92c14233285e33ff3fd06a987a75e64b04c9004a336441aa41a7400ea9450418fe06191df1ae81b293283e53255e03fc3fa1061418f61c03d04a1362381b33431336))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x41af31e43a826f6744627b006a95485d82c106da0ea54bc1f436d48601b5ca63a06d728ca8106791dc800ba7f906aa10f59bc9a93ec18b3071c1be5cb6e3294e813f5002dcfb02e5fdc2d82e12060062a41b01ab24a93723ad2fa0648c23f843b6a11f966d37e2684714f93a14bf060d4e80187d06bb10b800b60b53eb06ac517c182c3b7061d15f91e7aa5d0e4106cd003aa5d414a60694f00618018bc0f9ea742190418f506d901969350f9d729d28106cdc62437150a0100dc7540773fa96814b5a54e63b041960002b02d50ca0147bb5ca74a055d4db8e89fb400a93bf0ab54ca63a055329ce812018a26e6064e81b353e0013eccbc1abc06484ff800a90a63bb4fa7fc3ce9c1832061e01bac4aa412a1290186429b4783613af37d2372e907b570063c91d58e18f11d10a8306cdc1828063a0de5cd0bbccb81f3b1d50e4100ee429c2902953e0864cfd2a11d88d4e4a2061d8b9c18f063a42835fe8e95298186237b56e47306ea8eb41e55b119c1aa906acd3801c61064f8193a5f04712f00c1c3b062881a2f061f8ddde90dfd0edd7298e8100edc28cc90cbcca4432c4a8dcafe6b04c99d3298e8100ed01afc32aa74e63b04c8cdc800a04f119fccdf91fc183b5654604a106a881aac06ae12e41869061f41821066b49c3fa990e416f206cb4bfc192e57842e7aa37322d5606323b7469 (cond (Nat.blt j 20) 0x1067e80103f10c03061941ec18f50638c1b7c06d996f5784ba81cb26ff4be17c16557d7a373d06bd019f97750bb0ba06d8024f54ed0eb00fc42e1aa1cc13a0042e0fa060e43e0253b061dc1863079063cc1b7a5bb2e8072c15eddb5dad0d8df42d0873b552f0dfd8ec00f90fb060e03dc186e5340a13f9073062060b81f53c81c785ba4bb2d8d12e8f06ddc8e85a939d788fbd4e81a22063c81ce17e4435b8ca93a06e329ce81732a60b041ba2973a61b052f24c6982c10d0d1dd4f377b8ca74a0400f2060c41b1b0609d3ac186707a3f252d076071c44213816ecfa14cc19fb072e8b901ba00668d7adefdea436e08601b8ca32a0400ef061901dcfbd4a980735b0071b81a418244e8068c8187a06690186c07f06dfd4c01972061c0f956e032b43f3974a32b04f98706c886003b55814a019a206df4186e5bfa98c641061a418610743ec070066061dc4c1de41b6a3730770b40ae014f83ad49942bd062c14c01cc18603eb06f5ac4ad065060813901a2e063c81c784ac62e66406da4ec8c291d4196206bfc1afdea7f65b04ee128040a00638c1bb697ca65a0418e60dc974804006141ff13801bdbb9d0a986c17250dcb428055dad3294e810db432804062506da10c655298ec153001ffd4cc2f838094fb06de81c7efea6219041c732b106db419705b83a565fd12e019f63e3191d4eb41b35 0x13f207200a7633041cf7070901bf8074a019b93436dd0e013ee75db74a04ebc036dd5816bc4b66b60d0f4bdda918c1ac94d48dc1a60248d82f0ffdc88372d4e01011e41c3f53e53606588187a3f106dcc006c3e000db7340433fb0db320805aa5dad0e16011d4352f62a437070ed4e94c81a6e061d9cca582c106de807e43f106bb40066073ac195aac18d359243467b3451be46c44180ee9506ea819b109fa5f9cfd97dd7d4197106a95ee5fe4fd0013d065d9cc14dd90a8106aecfd01821327640a04006df16b44e81ce76a77c184f48e430677259d402994d416245f66a2b7ca65a0419ab0875308053b4372dce01060e5f85ca40259044106ad019681650a842c1060cdcee50a813ae004c96946072fc1bfe7a500a6103040214c98106abc25fb6797234e67bb001c7b5c6e01bbd1af17843d7b2b7ca63a0500ed3aa141cc1b7a0eb7217637b74fb069fc1825011841c275644fe064a838c1bf9001bba0064322053b402990d415eb004a55f1106f8c1ce7181cbf06edc1cb67a206db4d1003299101069b4b00a640305ec9ff92f4d67006c1700e6001c3357972f072f1dfc1b6a28372cca0176606efc1ce300a621505abd8fc1cb110300cb734050c52d9cc87b57b81bfb4ea4eb069b9fd80070bca00cba43056e2df290e81b7ca64a04dec029905417a7010c41bf74f64ee061a83b01b69)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x13bc7ac06efd6a25e90ca814b9071e001b90e16b86b617f5a64b8061d836dc8601b7ca32a0401b662907fb75ca4b07b2dd5241069e4196b6294bc56a06087fb10c641b75c43b040063c13946c589018fe00dcb86043721d601074e01cb82714bd07a1711019e8065c19a1999990183a065a01af60678069d595ca9fd1be018687f21ba4c33b077e4be0618018aafe43109055b9ab5300d069d1db9ab00070917fd3806b01d35076420804806990d915843065918a1c9802590c412d2a8a069e49d1ae41af11a2341a7176b6a9006a57f01cfe07498f9c1a7c4a96b406bf019e400a63030650a8c2c17f076475b942a04ee12d65068c2c106280ee959405f71a4074841c346e96ed53a060bdddc025904c106c8819b6070632a10b041c0ff4006fe52d46857d01a3a076320804ce54d81cfd069d4ef81ae95fd0096403041a6e2696ae06b9819b0177932a40b05f841a651a967d931a40b05cae4c68175b932a054ed2a81870017b41ce10a217a1784210a100b76450513fe48de001d90881512067ac019084c10dcb748051b13958fcdc00215090100642030401d080c12621555616e20c1aee6a66a4475066c81ae85607f21e3060d9d0a8c2c17a70e712f005c46d509d8c281765060dc1aef005b401cc8081004320204018c8081067ec1a71069941a2524385c9c7016f81cb007316b169 0x4e069881a721c1a7a076a01ab67f24f507e06df13a83b64ca842c10e5063e429d2a4eec01fb66e123341a70141c6906c816f490dc9548043076c019f31212cea81a77072a9d95d9d19429438d39d6901baa7f9063e41b7b072b01e657298e81001d6466b1201f80ff24ea0a069c58f41a6d0087546041bad0629818a4069d0a800258c5410096215045e8182c57f7607a40718c4c53896d41afa73e060a11816dd6acaddd882f8406bf84cd4ca982c1131001d3f6660fb105069b019f0065d18b18e89f05e0182a0728d5f41c6112f06aa13801af87320e85a9734061a8036dd101b4c953a044bc0524081a67073a97a578419ed1761750708005230a50c1ce96265e0065c3fa98c241072d806601ed0740a3065a91d04071bc1c396b46b84fb0ef642a31b041aef0689d6badd328ec1007a8192963d0f26dc0f14e00a00659d1c41d67068f5a549a90a4f67f0af34a42d1424ea06afc1ab93199c01e90f1068f1f07599bd002590cc106cec19a10629c18868d6d46217640a046400070a07983b802194c410085324041d735b106ee9391bbc1b37750868c2c14e2b7ca42a04b007841d3e7b47c182a06d8019f4067f1bb13841ab6432a10b0616e50e81477001ceb0e60be0bf85ba43a050e418660a1013c06f01d6506c8419eb065cc6d018210608dccc02a50c41071ac18747fe4230c1aa2) (cond (Nat.blt j 24) 0x15be0b50b001e6b75782643c1df106785a954e81afd72b72d72f42956808754080421d506010659c90ed7f97eb14182574ba32a05f981bb6069f95c42e818ac064e928c9de4868c2c106fe1d2e486817bc008f81dbf077a41df606b95dbc406ef4028c40c10622683fc0096313041a7b001df506a89f89fc81832060d11f4fe81bf9730001cb26ad23a06bccfcd7c01de7066dedd728ec112206af81820012238067e41d9086017627fc06af003daa48d90073e81cf21466fd087431805e8838031ddf97f57ac1df506be81af6cb75219043f59e51b81b3d17b328063a4030b348c88cc1972073bc0190c4810096435041ce13725ff5716fa4eb06fdd49fb2bd8ec167106ce41df80639c18fd161160004dc196e248b48bf2b6dd6812774fb073a81dec069f5e9ddf53d13d436d50201547620a04bec5cc7ac23bc66d4f5066a53d00133148ac1d7027446a072ecfd1f81c916b81bf717006cd0029d80c1063845b45c05b800c1ded002077b8012f22712e641a7c062d81a7660edd0076f41a20281cb77723470718c64f42705355b10075423041827060972dd0864106ea01ba60bd2f52f47be4ec0db5438041b2946f532910b042887885a00071e88919d54148a954219052069d8b0065421041a736ebb7ca95a055e02a81b2476c5e1019c47f84990062ac70096311041a3c076cc19f6 0x400c20739c00d7608c000d3119e400c2070e800dbe99bc00ca66d00331fb800cf062a400c6ad5c000c6a93f800c91969000c9063d40141ca3004072e0011f880201d96f00209066c002419fb0080698801c1a7500606e900185a80156980116a199400d9b00081d6c0019b06e406a06b2711790e20e3701dfe06ca819ee6b25672d4f92c15fc2d9c98869ce1ce90d95d55a5e91e89de81afa06f981aae00dca3504183d06bc6dd30cac10db7418044064bc18b9417620a0551d886815230019aa6be06426b173065581b24154e01df8067a1ab15842f02f55e52a82c1c801d90c6014dccd5b9589dec1bbf06f94accfe81d2a0608dffd4c57b41965621a30b046b6d7298a810099c1ca97dae92077d019e46a81100065431040190c901)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692, v583]
      cases h 6 9 12 <;> cases h 2 4 7 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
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
