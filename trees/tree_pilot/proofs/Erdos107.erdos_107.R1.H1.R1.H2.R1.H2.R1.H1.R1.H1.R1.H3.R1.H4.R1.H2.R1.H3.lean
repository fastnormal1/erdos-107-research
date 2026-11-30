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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,true)],[(1692,false),(583,false)],[(1692,false)],[(1690,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10a965080400a60a974080400f50a963080400f30a961080402003fb714100600fedc10401003b7294100000017c100edca304012b00edba504012900edb950407403b2e54101b00dcb95040740372a541001c8032e1d41001c002ea1dc1001b802ea1c81001b002ea1c01001d003261d4100f00dcb650400bc00fc9650400ba00ec9650400b800ec9630400b600dc9630400b400dc9610400a50b200cb9620400a30b000cb9600400a40ae00ca9620400a20ac00ca9600401c0372194100500ca8620403402ea18810150a400c98610400c03b1d9410130a000c9761040441c402e5d94100f07200a97650400771002e1d941001d4000027c100b876304007200a876304007000a8761040097001b44009876504006b000001f040261d8c100900b98500401c02e5d40100900a975004007f00d965204007d5802e59501001ed400b96520400795402a59501001dd300a96520400750098653040640325914101700c964304048021d914101300c96350404403258cc10000001bc100b963404000000ef0402a58d0100600876350401c032588c100000003c1008762504000000df04032584c101600c321504050030c84c101200732130404001cc844100e006321304030018c844100a004321504020010c84c100600432110401000c8414100000023c1003210304000000bf0400002bc1 (cond (Nat.blt j 2) 0x40236ec964090402311e898764090400e6fe654090400ba269edb93090400bccba930904022cfc9630904022aec963090401afcb863090401b7c9863090402211b89876309040222c964309040220ec962090401fec9642090400b4f6532090400b2e6532090400ac654320904007fed961090401f4fc961090401f2ec961090401a1c9861090400fbedc41090401ecc9641090401eac9631090400a0f65310904007ee65310904017898721090401e2c96210904007465421090401f5fe321090401f3fc321090401f1ec321090401efca321090401edc9321090401eb98321090401e997321090401e7f6321090401e5e6321090401e3c6321090401e196321090401bf06065321090401bdf4321090401bbe4321090401b9c4321090401b7643210904013e0fdb6580401600dba6580401b40fd9658040082a401b116a0db96580401af16b0da96580401ad1690ba96580401210da86580400f40a975480401a71630a965480400f00a975380401a313f0a965380400ea0b974380400ea0a974380401390a964380400e40b975280400e40a975280401771330a965280400be0b974280400be0a9742804012d0a964280400f70a954280400b80a973280401270a963280400f10a953280400b20a975180401651210a965180400ae0a973180400fd0a963180400fb0a9621804013d0f9 0x100ba72e190e4100cf4bd261d90e41007a0ddffb6e4a4100cf3fb258a4100ce899fb7258a4100b84dc7b6dd8a4100cccb832e1d8a4100cd3b2590a41006f0daffb6e4641006f8da7b6ea4641009fc8efb72d864100a848e7b729864100cabfb25864100ca08d7b725864100abccffb6dd864100ab7b2dd864100ad7b25d864100bf4aab2e1d864100becacb261d864100698cd7b6e5064100a932e1d064100687b659064100bdbf259064100bd3b2590641009e72e19064100bb4a9261d90641005e0c9fb6e4c641009db2e1cc641005cfb658c64100ba3f258c64100b9bb258c641009d72618c64100afc9da61d8c64100b832590c641009a32e1c864100af3f258864100aebb258864100ae37258864100adb25908641005a3d95086410059b99508641005931950864100b97fb0c864100b8f2e8c864100b87b24c864100afc7df2e4c864100af48ea61cc864100aeff98c864100ae7f18c864100adfb18c864100ad49fb258c864100ace5d4c864100ac44cbd94c864100abff90c864100ab7b10c864100aaf250c864100aa6610c864100a9e5d0c864100a97d90c864100a8f990c864100a843f9950c8641003c8a87fb6e4241003d3b2ea4241006d45c7b72d82410098bfb258241009805b7b72582410079c9dfb6dd8241008e479b2e1d8241008dc7bb261d8241008e3f2590241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x4c86582c10128cc85d82c100cb9485902c1011fcc85902c100be95098c2c100be15058c2c100c994858c2c100bd1509842c100bd94c9842c100c814990c28100bf94990428100bb1518c428100be9498c428100ba15188428100e84cfffb72e64100af91a7fb6ea64100af3fb2ea64100ae8ce7b72ea64100deccdffb72da41010a0cd7fb725a4100ebd0fffb6dda4100eb7fb2dda4100eaccbfb72dda4100cb7b729da41010dfb6e9da4100ebffb25da4100eb4c9fb725da4100fd7fb21da4100fcce83fae1da4100fc4df90b7b6e1da4100fbcdf3b2e1da4100fb4deb72e1da4100fafb6a1da4100fa7b2a1da4100f9f2ea1da4100f94df3fa61da4100f8cde89bfb661da4100f84de3f261da4100efcddbb261da41009a8fe7fb6e5241009abfb6a5241009a8fd7b6ea524100eebfb25924100ee0b97b725924100cfcfbfb6dd924100d9fb25d924100ebccf32e1d924100eb72a1d924100eacd8b261d9241008d8f97fb6e4e41008dbfb6a4e41008d8f87b6ea4e41008d3b2ea4e4100ce3f261ce4100bcffb2d8e41008a7fb658e4100dfbfb258e4100df0aa7b7258e4100c8cecfb6dd8e4100c87b2dd8e4100dccc832e1d8e4100dc4ca3261d8e41007f0eafb6e50e41007fb2ea50e4100be32e1d0e4100e97b6d90e41007cfb6590e4100da3f2590e4100d9bb2590e4100d9372590e41 0x152e876b92b040575a8b962a040573a7b962a04057152887b962a04056fa5b962a04056d85b962a04056b75b962a04056984b962a04056743b962a0404fc87b942a0404fa87b932a04056b876a32b04056285a962a04056075a962a04053e84a962a04053c74a962a04053a54a962a04053f4f6876932b0404f4879432a0403f2546432a04053c963c41b04053a962c41b04056f932c41b040533876c31b040534964c31b040532962c31b04056732c731a04052b4b8876b91b040563732b61b0404fd4b487b961a0404fb73b961a0404f953b961a0404f782b961a0404f572b961a0404f352b961a0404f142b961a0404ef53332b961a0404f7876a91b04052f832a91b0404ec75a961a0404ea74a961a0404e873a961a0404e643a961a0404e472a961a0404e252a961a0404e042a961a0404be4ff32a961a04047a872961b0404fb732961b0404f9532961b0404f7432961b040472873941b0404f3732941b0404f1328751a0404ef328741a0404ed532761b0404eb432761b0404e9327641a0404e7368532641b040362542631b04047f75b960a04047d74b960a04047b53b960a04047943b960a04047772b960a04047f876a90b0404b7321a90b04047485a960a04047284a960a04047083a960a04046e73a960a04046c53a960a04046a71a960a04046831a960a04046621a960a0404a5) (cond (Nat.blt j 6) 0x406f26ab66287b965a0405606efdb9ec4b040560da9ec4b0406ebdb6ec4b040539d96ec4b0406aec96ec4b0405b9dcbe64b0406e3dbae64b0405b5dc9e64b0406bfdbea74a0402b1cadb84a0402afa5db84a04062ab87c94b040628b87c64b040679626876b94b0405fd85b974a04066ba8b964a040669a7b964a0406675fe87b964a040665a5b964a04066385b964a04066175b964a040669876a94b04066085a964a04063e75a964a0404f0db9fe3b040664c96fe3b040662c96f43b0404ea679db9ec3b0404eada9ec3b040675db6ec3b04063ac96ec3b040565dcbe63b040563dcae63b04066ddbae63b04053fdc9e63b040630c96e63b0404b8667db9e43b0404b8da9e43b0404b3d96e43b040628c96e43b0405b0b87c93b040624964c93b0405b6987c63b040620964c63b0405a8b87c43b0405b0987c43b0405fa96c643a0405f55a2876b93b04057985b973a0405e7a7b963a0405e557c87b963a0405e3a5b963a0405e185b963a0405bf75b963a0405bda4b963a0405bb84b963a0405b974b963a0405b754b963a0405a0a4b953a04056a87b943a0405bb876a93b0405b285a963a0405b075a963a0405ae84a963a0405ac74a963a0405aa54a963a0405af566876943b0404bddc6e32b0405aec96e32b040536b87c32b04053e987c32b0405a8964c32b0405a696c632a0405a1 0x5485d82c100ee43f6e16010fdb848043f6e0e010fdb828043fb2e2010fecba804181c84036ea0010fdba8805cc83fb6a2010783a63e20fdc9880558d1ed1a509cfacea4aec8959c86c44cee325ce81b8c974a06e325d681b8ca32a04aec2e9cca012ac087310804500fdca404df059ae329ca815ed2ad08721080400e11252021d50e010ba7548054b46f421d0ca010875318046fd6bc3f69d201da7e65b04062f754962b05d5258ec11280854208042150c6010fda75805d0a582c1e643109042e9d0a01da7e64b0400b03b63f246837e0ac0a87538042a1d52012b00a8532806e1710ec11764e63e8547632a0403f725010a854280579c3c4fdc2c41d90ca014ea01ab772ffa6c101abf72bfa6c1017a36ebfa6c101789dc7b6ff26c10178bb6bf26c10178b6ebf26c1016f36ffb2681016eb6ff72681019f58ef72fb26c1016e9d976ebb26c1018df72ba62c101d876fb25e81019ef72bf9ac101c93b27f9ac101c8b727f9ac101aa76dff9ac101ac725ff9ac101a95cd76dfb1ac101bdf61fb1ac101bd5a8ae1fb1ac101bcea1f65ac101b9dbc6a1ee5ac1017ff72f996c1017f772b996c101c9f6eb996c1017e7727996c1017df71f996c101c876df996c101bff6fb25681017c773ae168101bef6fa5d68100bb72b6e168101be2a365968101bd9abea2e5968101bd1ab69ee59681))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x43fb2a2012f3cae973a042108420133b0cb42080430796ed63ce97f65b0407e847e6f352e3d7d8025d80c14b937f2690610cb754804cb9509d82c10853108041a09b83950c5d82c1f64310905bafa5fd92c1005d85c84e83a83a0de007bf7bd5254f32af0b432ba5cb72a042948420147300cba50046e06d8026184c10097613052b002ea15810cb8528054132852961b04dcae985a04dc03fb292015d423f59960006c0801697a77a900fdcb4043c16f13c90c0ff8fd17813e13992911a01b002dd84c100b861304a808b06a9b16212a1a60a87508042dc2a1c82010a87328042a1d02010a8743804db4d8cdd4eb4dbcd94032dd5010b400cb744042a10ca010cb53280489c32d0ca0122c36c0cb854804db4a0fdca48043f729601a4cb72a06972dd2810a42108042950ca01542861b048a032d50a01004a85983294c2010ca4308047e07f832e952010cba42804a88bf015084201004b0bf116b326673e00cba800432ea160176f0fdca88049d4f845639375633087532804329cca011ab2251eb0dba75804008521080418cbc0bb832e94a01247ac484329d4e0100ca75404c8c3294ca0100f8dcfcf30b6e93e53f50fdcb880545723aa4ae47c43a00b760304bb4ac48ec8dda9032e8ca010dcb907611a03b66260cba72805a2e5003e83d82f88c02a1486010a87528042a084201 (cond (Nat.blt j 9) 0x10818c05b23bc0dcb428054f4b9c4f5485dd95fccfc9a43f8ee4372d4a011dda72fa5d681542731b0432950a0132108543080459c01d0c0410a47b20a5007e93e88f94d96a81ac2e9d4a012f726913d13a6e966707b13ccbe974a04be819059c04bb4bd1350fecb2804036e0901b2ca31a0436c84201012d87c8f88e0dba8480436ea1601cbae63b06eb250e8142a33e42823c0ff3e60db8408041b436e14201085432806e3255281123542961b044c821d50a01012ad48cab55dcedd294036ea1414b40dba3280428eeb25ce813b800182d5730744ff0f54a910372ea2010dcb858041b0aac0060a9cbc7813f1d9c5d97d003994d414bf73400e6435054f0be15b8de81bd1d04e08f87a86912b832cc82010c5adfb432a1d601060846811d02cc2e0ca00060946ed2ad3dd5ad4e4bd43e8e943849fc3b52852ec7fca84eac1b03728ca0134be0a9088960b70653ae3a60b05c32dcca0184a732a0437294a0154d9d70f33a53713d81418262a32210fb0f86a7625643eb2ba5d2812a8742961b0432dd0a010158c32dd4a010cb753805d4a586c14f2ba5d68101fe03811d12b87c94f8cf1f4ea52c6260cb85080593e70dca548043fb296010a22ff16f1eb07f06b42a871a04d90eb837290a01281b32ba61281278842960b0432e10a0101fbc6942dd1ad4d564a54e152326f1ed401ec32ea1201 0x40278063f5c98bb1a993b885d8c2817710875218042e9c8601ca7e32b05d6a4ca810dca7580402717adecba63907b2e992410dba738045a5d6990e8100a753104da96fbb2e94e416f92bb0dba548055298c28108754080407771bb331063b1bd59d52f45be16e4ca813a42b83707600018af2656bd5f55a15651fb0e94357ec32b7ba6792eb3419327754b176d77d4ab13e1237ea363331062a08a4617613b0e3082841d85801dcaccca42901ec4fd3ec6fcda53f43a830ba1ae0b700788ba13fba5fd8ec10cba318046913b8288aa81e0cd86ac372d52010630018aa5240e44ac0fe2240628d2a12a8032ea101b8c932a06eb24ca810db82180436e88601218730a053d11e85d407a84fd5757e01ef66d07b2255397ae07c2695e93e73f54294f75b76b10774e5073061ac182d061f81a06df6ffb2a812bc4f22662225244c2e8c820117242b253f45b8188036e0d010db83080436e0ca0100db324051c4ca1c42810600dca838051d53a6cb29c6810018795bf3eb0dcb328054b9e8c2fd5a96b04fcc06ecbe973a04dbcbf4dac9d42b44a8f9cd14210c42013f40ba432807d90c824142e0b477b00187352977e5b90ba6a10ad56541dc9509d86c10ba542804cac5c82bc2c1de82c407755b65a43601653f00685622ec67e4663ecca7e63b045843729ca0146a2a61ec384d4372e12013650a3)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4d80d91612c0733c0061c0bd4187c3a56c7b802590d0100e643204d2fd380061b4bc89e018793a2607ac18f200cba7304280284d843fb2de0122100e964305984be57d49280061a4bb818756e041237e5079c032e9dc1eca76490403b29d41c75e64b0403b1d141ec754390430764318048c98e4cd40ec4310907f90c4241b75c43b0403f991410db7528049e40060ecb81690998186706595ac81d8c4201ec931090429d8ca016eb433076210805ae8fd87ec0194c8411b45eb0f60a457572a931a0418ae5a60b727b29d4e414250e11b6527631a0400628c18a523d657e56f4e6f13673357657eb7b50612303e36290a872180418372fa27a421630b0421d08601427630a0432291fd3210e40dca858041ed5f802b1061fc187d4c18a123720cbdebdcfd49dcb75c32b04ce1f806a5fe4bec975390499cc00dc9740403f98d410dc754805e9b1d78cac100aa95b81878061d8c7264f6060bc8c168037260e017ad0767b91a2060c0dbce9cdd53e5ecc59d872b249b5ff83725d6017e01c2e02e4ea0bd802e10d010bd1f00db754806e31d5281dbfec7a071d798ec1008a01827c97e63b041aaeb725e8107c1bb0018e627f7af178065b0894187f1b00bf6402a1950100a8754049e42f1bbd6bc03b2e9414b23764e806387b2e9da411b62c7fc7e403fa59410c182b378fe63109048075 0x570b123b4036e10a014362cca869418e968196477e46a43a954c63b044fc36d50a0100dc954076ffb1681dbfc95a0437150a01c54e63b05dccaa2eb25d6812f800c842b05b98a4498033c067f5ce9dd8193026547c743100190c8011fe6bf37b01bc9bb89ac03ff1f7064b47914f508c7e45e4df58fdbf54fc05fc3fe2be0085422051e529e10a586c1854963b0436e10e0113245fe9de9bb07c8150c8201327610a0405f514add0067c9cbddac1ed89c37261601063fa15258ac12770db85480429cfe1b906e449c19221ae2d1f8032d2b33019ee72b767077063ec021d510116526d27f061d5de89bcff8942c47c0843208046adcc725f996c10dc97480440a42e10a673dc74e63b04207b07d00c9cbd429488105a11737ed00c98fc8bd87fc36dd0a0157f1717eb00ba04d0372a12010ec5ef00c881b018ee063c0aa018a90669dbd1cc11e019dc80213b27552c2e61a24644721201326640630018ed2a71198d09c8c999d984cf4372dd601007643404da59c40065a0bf8a901a018a50668dcb11d018dbf0025d8dc1009732305bb818e82721f01032251ba0a8742804190cfc7e19b4c950e44ed884ed49d1cf40061d4be818e80646ca8018a16ec2701ee427631a05b065f9c9d1bde6f77c7c818e52bd13812a4651f6062061c81ac1b0371d0a010dc75280462ca1755ff0d9a40190c8c1) (cond (Nat.blt j 13) 0x16f07642bf067fc18ec065f03fb2620133d2e20fdba5804b9002e9d4413ab23a3d1e6e1718ec13237e800ec63505fbcc8cc98c95e95be726150e41054310807b18c42410f32b2b85c32b0616d90a8106299ea89f0066b6e57392b43ef08cccaece8c8c8bfd1c4bf5f84066a3f618accfb818fb0649db91ce018202b41ca063cc3fc192d4764705a806b23100853220419e82b90084326058f802e9d501086e529c5f45f088d7bc18ad064a048c05a67ee063d4b00e84aa86a419e436563b2b501990ab4fa0fc018f506485af9cc8ab84064c4192747046a2e90698c1948ac2ea14e011b577d06788acc18b76390ba753805680e213a89ec18641ef01edddbc182b2f30e6085421804021509010e7278004d8196606e24f901ec2061018f4bfc1e0196706595ecd9bd306a068e9ddc1a438c9b4189446979d4912018ee7e506d3e34e527647557d063b325f992c10eb0f1187a4183e432610b0475790db753804371d4e010f2ec7521904007d0b30aa0f0018d8dc8be01c41960064f9eb19a0c063068cddc01882f0999b35189758b281a374be26f46e065c819f10a473637c57a26b0853208050f4c9904281071ec941090450e20e8752941b05d4e506c10770ad1f40ea0a8c75e43b04036b57326466f0bd527641a0418e100f17f6ed3b7018b019342ee0677a2064d98f837261201601a28765 0x1064d818be622061a10ca582c12fa33e065c02e9d0e01a8c943a06e3250e815b246a27832b1fb07aca7e64b041e86a07ecdd4a8c06bc3f83250699419320699c9067881a0e903fb25e013297b172106832b6e52a232036a4e1985c43b0725d48641975c32b050fb25d50a41060b5d6d8ca8146e063c0b98a81fd296d90a8173d3f736a060cc06b43f006694bf41a3d190e9ed1d897e0ba52f01a754a07fe56610fb0ed0be54c018a87ee0065201044d1b0648e1650ca8136773442a00fb434377b15f52e673f069b019ff06784c841a326e96a743900ba75204d954060c006af3eb2f90e022432c33e060e41a2e3af32e2ff19beda94cb484bb4e94bd0e12e40fdb7480418a83ba01ab4fa4bdcbe0822232a33c064c802dd5101060d81a2b3ac0b7432804bec02ea108100ba83205db5bd4dc59fd694c9c24b54e34e70620bb2be334063d418a363f2650bc062ac2f48c403e4069a5ed818727f25ee84a932a045c498c5b98e406a63e240df9b9003f6e1010fd875804bb5a069841a3f3cd06189e91d91cc829d902015e75e50764108041d9082013362b6ec942090418207fe14bc002ea14816b767585a942a05d6a50e811e10702b6629063b4196046900ee1ae9ce1da8ed0df0b849d828149d9028187dc43a051982a148201061fc18e94f35330fa019e03f6dd60136f068d003b191416b4)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x769fb1ac1fec631907fb18424106bfd8e58dcae98fca9436e90a0153e0da4328076badd28114a943b2ea2016fb00fecb504acfadfd96c101188cec1af8638bac753a06eb254e81ec7f65b049daec74a076bb25e81742c61b065d318ec1066e000dba7480402e9d1813e422e062b9f9bb27d96c1532960b05890f2ae010d5be44a8dd818a33783a8069e0021d50811271ed067cc1a22067ddf80f99bb018ac7e47b277000feca504029d84c1062e0329d520156b56f5333fd3f95f352f32d62f087530804ca5af07f59c8186e626b8ca53a07a9fd96c122c4605700db432804ab6d3254e815e622c00b882010a81979065a9bb82c4c33a3393383374c1e018818a43418a27ba7a876672a3e05be56c568066c53e8197f060f8cc43bc9b09b4cf81a6d3f64386e42c8817c87fc5065ccdb15e14a06d4db8c8d4c6582c1064e693254e81b8c953a04a9cce17d57849fc89ce8c8b800659819756ea0ad20f79e901d018a03367b65ba33356432d33a762066b4ef0183a2683f0253c02a070be52a2204fa0fdb54804ccd59db8dedcdb47f801d50d41a8c975a04fe4a8d894a859bc192b0ba53280419a71e0ca5e63b04df49d8006581b9108029c03f72d412177af5ef73b06698ed4183377d06d061e4cbd6cccb14f4c98ccd28c7a403b7244132c4ee0e306985ae1bf8197326142e32d6818767b0 (cond (Nat.blt j 16) 0x10065211041a6e5ef26806d8819bf201c92edd698ca8126a0a4cba6309054d5cbffb0c8241087410806e9b0cac174a621a04006c07aec6fc3b0438819b1012d0406790eb41886a4bb419ac22142706bdc19fd0699d8981f12c81a41a8c078975c62b05e23efec630905ca004b106784ea9f4244750649dfadbedbe41a3857d277066e4cdbb27d8ec17662742ef01dcd2bd0891ccf88f901af20a507b38cbc443b76974183d060acfc4ea1a957fd9c418ed1ad6ad0790ba832806a3254e8101dc12b0fb418fa0a23ff4703bf3e10782ccb00210c90126472f0d875480419e62ba5fa5aa06cec18aa63006393fb188641069d61298ca814662e70fed848072e9886411a13698a81725da6ec3b07fb0c424101288fd51981ae5067acaec5ddab018aa4418be4019be381a6c7b2e98c6412c7f15b41b28062ec196f615298ca815b6bb19681236503694ca01baec65a051ef2e94c6410eba74805094c428174a632a0421d08201010cd09ce975c63b0404750cab8187924fa10e419be0608debdf6632ad2e656138b92eb25528172a2b3011ccf981ab63ff72d7ad3b5571011c819ed3e54363b306380dac6e018ac145a0290c82010043202055c14f8a802e9082013fb63d7fd0019e946e1633af062f0ec4d9c6d018a85705602a7061c8015084c16773e043106ac019b66e7511adc9c369d5201 0x163838bacfba5c63b042d805327f612806ff41e56b01bedfec2109041a2d499ac1ae44bd069b41afb069850a81cc1bf000c7212049ec1abf6b800ec725041b724f30eb36067b0db852804b4296660610e40f20a607a00c9737040318c80100c9631042d9dec1ab6fec64090401d4844106eaa5f190e8157006980cf9d5318ec162bdaec75a04af436948601661014901a343fd574672754a93b04ab9dc48550c281cba64090419b72b5012b01beb0f6067d81be306f841ab163206e941a226760c468fec20671745780b6553001aac4ff0f5067d41be06310632aa06f881ab006e901a2167500762120429d886015cf06aa12a4fe01bae06b9df393842e4cbb2e9d9241cba76390524713a169c86810b0fec620907b1bd0ec1ec6fe3b0545d88281068a019f00d85108051b97f7fb190e410dc641806177192810064211045d804f0248ec85fe013bd1ecfa91e41bba06ef1a0da721804369d4601a7b932a055901a93975c31b06e9f0cac106b88ca76bb262814ad0da8758040069d139c1baa069e01b6c067a4b27206ea11cc1a2347106ec890bd06ce13954dcc2750dcba7806e9b10ec1065bd4fc19fb31d650ca815f4060a80250c0c175a642a053f81d90c201cba64390407a3069b12fc2d46d021d506014310689c1b214a23f13f3401ba9067b8edc1b019fa381aa807a2c19b406e841b7f)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x45dd59018340b943e0dfb019fc015fc1c26066e418bb068b41b6b06da4ef92c558c3b82e36bb2e2815c1a2e58057d06ae41a71070c02801a7306ab51d81c6a111e036e9ca0167a6ea069a8c9dca98c6817f10e10030708c1a22062980258c0c116f323062cc18bd07f0b106ef81ae000183c578576060901a6c070ac1ec1a6e6383220c1f418537e4084b84b57318f01acee019b26e4068a103a9454f02c40141aec06fe019f706e4f916d001c6306eec1bb90a76318041ba70698c032ea14163a067c10c9f80071efc406cc3fb69da410e146e9f18ec1001af506aa05982c82fc1bf762806bdd8d81a7842e5343a15be3a6759d12e7b1fd8ec132600c9733048c407b90700698cc6312c19a706a8d38d39823c1a23453654016d16b87c585c006c4f706a9c1b35070d82b45842c979578d8ada2f5094bc49c5068466015a828c28819e8067f1ed90a18c188019a41be0a86328076a3b1ac100182b06867f593cc1b3113d06de448cde01bac06c41acc85d902817b264029cc8013a116eb190e814bd6c1a7a0faba7c43b04369cca01001bab137070b02a16e41af40097623041a782002590941964ec3b0419f400764200769fa5ac1217430a047a74b93b04012f06fd09cba760905e90031cc801241c2207e5af5f707957f57936d10c4ad0af1bc0ed421760b04369d0a01001a64069881a60 0x15e70f11a7001b2f5ea06588193a56a1e06aa662067d1be960a76428041a7d009643304192e00ba94304193957306c8c1bb10719a50b0c6c176a72c85b942a0445e11a11260eb4e006a75a942a05ca99068136e522060e405e22284ea5a62794eb001939007642404c94206ab8ca51b9bf14766544f80321235009631306152e4ec10669c05bc070f4192c53c1b20e9064a81c2f341a72066d002590c41064841933063dc1ba7067d41c6052e4e40f4064f418fd064c54c41d8c8201112b8bfc8066f0372e960107d40afc1c8192320b074310805199bd0c73e344d80064e41c3606ae426e70790fe06ab58bc2e9bfcc880064e01e81d9086012bbc9421090418fe6fa07a2ff016cc187706e9cfb81923533064941c341a90e0064a490feda5804036e9481064cc18ff070903fb59601066a12e529019b20742b6063e949d0c68143dba5c32b0697590a810f4d64ec3b0405ab0e4101911fc2a190a01066b0006bf94881c28067b419eb6a15ab016a0384380187c52a53431e0b90169c1bf108aac18e3241aad06dcc83e617e56b063843811942fc18bb063ad4a4cc5d0b8016981be606ad91fc1b2d66c67206ab8606dc819fa060f01834530062992a83f2dd60117b06be9fc403fb2dc106af1188fb3adfd8ec1567daeb75a04ecc4948e99a9a991d005a106ac51e99b599c3f72ea013bf2a1) (cond (Nat.blt j 20) 0x47a10f55845b420ff7786c4b41a2e520018ac1cac065ed6ac8844e0f069943065b4dbc19790705ed5601e1065f56dc1b6706fd57bc79c5b10f05b56841bfb5e7064065c41ae10688c19a33967af40ed9136b629cb75439042bc4a41a15a40063ed8a41caa065e56a47fc4d85ac197b5b506d94197d00dc986043721d601060065b4b069841bf106fcc1abd067fc197507298197f4676cdad5f4807381ea5eadcdc01d9040107206176c0620656226201e253b1671bc44369d06013b02c029d504152a641a0588436e94a010a7cba543905f120560018804068e819705a0162065d01bec460515d8196e071cc1c47d8197206fa819f86b40c99802ea14015775e306113852806bb45f4288da19dc1b949cee81b214f37c1a21017f802590d41068dc196d57d13f455ccd841c7e1f312a065bd6a41b3958196306f9c1ab3067d4196b065d57e57dc6e54c84f86cc800875240523a70da752804015080815f806ad01fc36990a01081ae71776731760f707f0f853800ce89b85e1d5298ec1001be05f21b25a200976400450096427043d53a019f600764220616990a811310be4ef4ed06414006cd8b009742304c342f13ae9ee50a81cba7439044841801c93ac006cc97b46064cc7064f55b478c193f57906edc19650678dab419b7665067ddbf45231105ac186f429310a0421d482011c82374e6 0x5cd80150c90154a872a04cf4cd90876ba616817311ec001c2523e001ba7072c4192b141931555e8426a067dc196700fec95053dc18346aa6a6064d87fd499cd0186a220529dae984a05cd4cc0c800064d99901928064b8272a522296d9cc16dd2577070c1d3657818f80649039c19fc065a93bd0f4186a72e068a81a2440f6a86a4321524738061a0cc949cccdcd07f01b262ff060c8d1fd39cc87f80065fc56a7603065edbc59ac8e403fb1141065f01aa217a5bb065b00072841b7f156e002dd8cc1066888dc19760e3018fc197b070ac19295b207388d941b41a616a936008306684197f0e2001a2c065d8d988d019a2065e05d800649c1c61070fc1b7b5b42340c1a77065dc01d8c8811744fa06599be02d116a0362364068c0f018ec18ff070f41b795b2232070fc1c695418fb070d419255ae5ad255b9c85c9d3e4cf018ef0be067cc19614e643406185c941a211cbe1cbc6fec6419059d2a37192814f9060f53f0c9dca4ca0bd07c41cef842c61b041826daec84a047c07c5c940063e98d819205a942f5694e172000db85404bc9ca5bed3cc03b6a14100dba87041c315f35f10ec16b0aa068d59dd3cc0361d101060d83610ca012ff721320daeb84a041af81ea42a861a05bf47a000dc6328043947903980063c0197e40197c065e81bf65b8069996b01b6816e10196e0715a25f05ee))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x41bb26f86f24bb5a1636064d81b201fb4ea46b01aa4188d075c81c3a641f9bb421d0c6017aa075ac1c2f071841d6f587859b01bef073b5e77c7ac1c7f94a01b7e1f55f00075425042071c58cc98c9bc5d04d41cbd01f073c01c2d06eb81bb606106bf07dd4a818f0063c96c41c2b464dae975a059ec8a036d4860176cb5c932a055d518c192f01b06599dd9da1999e89dc93fd2c8192e068a8192a62e4624a0061807901a30064f801d50dc15ea0628d6e81b4dd036d4ca01548732a06d725ce81061c8067d581ca907590b1b666106f901ce2074901d2206adc19b9066dc03298dc1071a18a12ec1bb84ac1dfd81c5b80fa434fc7ec1f500ba635041aa77e510f806f41a775fb00806f841cbf06df01b7a0c6f019a812974a932a048b89859dc05ee754a32b045f55c803d9d841af63a066c188929c1d3d56a2fb0758db901b6406b0064316057b8019084016e00709c196e17500193767330184193d35798206ab419ad1ab066dd7a559c3b03b40065919c819362cc074e41d3b064f17901816941c2b0708dce00190c48152f066074b9ac42a10c601760141c3c06946e06a06bb01a28069a81930062f018724fb56473a1873634277381f3daeb85a076bb2168162e854c63b046f0066c06eb05072d81930064d9cc94a81d29181d335be695fc9bc19fc4a61d3f4183e0e6064f0186e4f7560 (cond (Nat.blt j 23) 0x11690e36e21e97ac0d4d43a8aa09ea5d7192c12320aa26e063ad6f00074b01ec1c7d573070070a41d27070ec1c2f3790639002590541264070d80369d50106ca89dbb1fd92c12771ba752c61b0406bd0760749c1c2c4f607191406b1f66a1070901d22078069ac1a39066ed9c55b818777f7070f9c9dcb41af11d3fc44fc5b40cba758041ca8065c9a89ba1ee1ca81828065d94b14ad6a94f44d818be7b053f5b85b9374065d018a852d060814998a5cb43a048f806ba073066e01c2f069a018aa070f7fb255241065d41a3506cbd3c819c7c99f4b093a93d5ed4182527a5b6062bc18a53690b86ff37c6225a506c8caf4e4ec001d226b80709c1c4197c281962065901c3f66c06bb13e8f066d81c39fe64219053c1c9dbec1c2c0699418a7568068cc1b2d07206506ff81cfc065c5ceda85b94ce92fd2852c418b97bb1018bb06c84aec1c2a2bc31584187b062dd290af93ddfd56d14a0186f6ad0ecb528057b5c943a0406b406d065e0b06988186e4b4066c9be0197006ca9de81c3b0621ed6785f74aa36c7b6061f0be988cca93d14817b0036e110136e2a7428731a06d325ce81731960b040073e41a019ad6f3070901c3006c954cc6741bf6073d01be7421960b045e7d9084241063d57c3b27d92c17aebac942a057e91c4196501aa818d81e366e075cce070ec1c31770681fc257e32f 0x4072a0e330f069901db15630b8071c41d6f2ee2e0c97543904b801ca2472001ca37280e128d06d882d8985bb01a64073d159c1c6f075b72e9d8a410076320048ac8b01a606b253746c5ff076b41c7b7e467f460076941b6a18796169cca812e92bb6222bcec6fc4b051b519bf10c4241071f25d710ec1006fe9ee50e8106d89c8806ff074fc1d82b48e1b8c1c66075901bf70d3e29d5086415b8062f01aa606aa17e54f4f002d81d09f0ba406fc0b5072d41cc2a88d5b801c63075854d41c7f06007399aa0ae14b43221319d43c5d99da94c9fc0ee4036dd5016ed6b73b726a01be81c367e05f54ad7f800a754305da57c81afb064872e99064106f914e990a8173a642a0436e94e010873208072e950641325410a0406f10aa2c1da707f22a6b5559f5489fb41cbb2ad52a072a81c38074db2e9d86411f57b4063d052b42a62a80063101055d82063dc18f10b6070f0d01bb829d79cdf94dd906813bc3770b4071c879806ea0da753804369d0e011a9063b32e9d064172b063bcde41bb5327410a0406e70a02d9cc1c230752206ab072c4a8d4801c78076a81c6e075cc1c2e074b04062dd48c206ffc193716b1e41a45e21be7ff27d1fa001d3007f6e60741ff6aa281cb02a2672062d94895dc18eabac743a053d81c76076a002588541060c1ff93f41c7d070ac1d296235e1062b818b0)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x53c00765068a4c35ea41c75073b98f80261d401009754504025d4d410098537041c67071954b85074d519d7fc7b802ea0dc197421090418257f106a841b6b06de41c614a30e80a5421805e906b86b41a6a6be062981bea4a94e8001a21141ca2101cbe07681c859c15b99c9eac1bad6bd57300ba90305a94197406dd81be80e54a83e1003073f00081d2001ce43c839c1ca0272075f9bf42c1b781de0069d41a7307495b955e051bd0074211043098cc8f5ac44b41cb977a4a41342a72ee01cdc20c3949c1bed9701a730748d5d95c01da87a712c6b006eede8c19a5069fd3889d00736076803bd86d0e82070f01a706e2071c83909bdbe81a72074895d41dbd56f071f41d7b071a81c6c071a1f89eb08fdad8bb08dc7d48cc7d18c40072c1cd43b838c9b9be57681a6f6e1566071c41a71074855d01b6f47b62e56e258c0029d4cc17a4076cc4a53a1d141b7837c73806dd89c2e9710ec185a632a049dc4c58bc5a14a98c681066bc18ad100072adcc03a52541a6a6bc071b02f89a5bd01a6c073f15bc462b06da91d98a55a5e804953919076846d5aa5df01a7873426d062a05999bc19ac066bbfb10c241fec4109049a818aa1b400399cb42ec999bc4f481a676b953e069a41cf956c06d9c1c74075c9cac723320612243877b76f3b367756362a104cc7e47b11db2e9cc64106fe909cc4281 0x5d888ad9a81b3606b8036f457706ee19a4186c00a4324040069801abe06bf9f812899c1bd0295082014a37e3167438061bc1bb5071a41d81c58e41b6701de81a3e7be06c801af406a981a2c068a9be81924062b8183a069b92fd0d11ac1b760dcf9ee9895a8dbb52818f418ba0a009bc11b01bb446d061900068f59b50d92841b69060fc186d061a58dd19d0d11a11901c3d01f6f806bc818ac4bd06dd01aa4060e01afe064881a2a7bc6bb5a95a87e60639018e85ae6755f809f895c52e01f90d5384186c06da007776f70689c1a295b0073813c819a106dec1b67c97f65b041862061a0187646e66f47246c5e2067c01c3a01c75dd41d6b0d9c0cf47e9aa81aef069b5bd418a97b14ba6ee06dc45a818af0639dee5f95ad0bf96b8193f067b41c3901b701cb9774072919b44075aaa36e9e8166e6a8061c41a7f6f3077e01bff00ba933041c74067a14813f40771072859a8032e9d4111ba459452b2069f01a226f04eb060f2dd724ec106fec1c7106795d6e4ca814f9001a732721fa076c01d61001a30501cb14dec1abc8181daf73023567f57d066e1a85ee81cf106ef019fc6ec45397f25d0e41fc973090725fd8ec1066841ce8421730b041c700f13ed00e3deac1d3b46d5a11f44e006f8c1aa9066cc8c81cec62500c973504182c071a01ba06bc25eb06d86d41a726e6062b81bf24b1) (cond (Nat.blt j 27) 0x41a2e66d00cb73404037290817f60628a932cca816ab4b27b36aa54cb73a05aad1fc006a84f34c241bef079b06881bf7060859f40372e0c1070e01b740dcba480488c1a27066fc18a906085f6a76a60605b400c1ca241aba1af07699ccc01d90c8122107a819e41bbb537642a047e5cb026760b3066f81bf20729018a2062817e0d06dd83c401c5c01e361ac73006fec1ab70768c187d22f062bc1871078f01b737b95f70096413045d47d4fe41bf60a90618019365710047b57280037b47260027b36bc0037760027ad001a74081e1b8d7bdb941a36001a730774026e21db901ce707385cbc1d24060941c2f074d819ff01eb81d8f3819b207681dc88ec189c819b81b30066c1fc81b6c7e61a306fc851fd119b02a419b406fa01b6e071ea97658e810e60a5320804022306194006a89ca818a206db19a019b0001a6d07007107491ea4a6bc5ba6be06c8c1ab506a841a3b068e5ca418bd061a5f953b81ba5063d5a98506f8c1b790096327053b93c40250c8c16a04e775b943a04006c7a507684606fcdb981e6c074b02b018a106eed60c1cfa06d9c19ad43c67e4e5b75c63b0407a31030669c1cf606fc5b905e01bed7edc97f64b050b53893ec19a45f3432071990b00069941a41b39064ac8b81b276b46b6001a6406706834c51be45d472e20feda48047b9ad0036e90811ee6b17e477a 0x10030971d79c01018b500b5081e34819aa329410a043f0008c071a000904d0e800760c1d0b251c9cb949cc428156e073cc00ce067f800c826a0040716e0004070ec00c1ea50052419fb0052418e80051b61bc005064880182062f401c1a9db801dfec0181b3e00506ecc01486360052539801419fc006060bc0141af800406bec00c1bb8003076ec00d500206bb4079871b060c13c886aa00743210418b1070941b27076dc8cc18316b7081c6706cb5d842b81c0ad806d96868d619aa018b006c981db607090182a5e862a060c9d882a1506010a8540805cf81c7c06ef818a8068e81a6806fe018600a8420804193d365064a551d88681065b00594541e25060a5a941825243070cc1c2d067a42a150e0167e060881b6e624005f01e23078842ad40a906a9c1bf5079c86a01bfd6a6062cd7843b2e1201076b81c3606db01a78069c0dfc1b726e667c67d065b81908c41aa4065f819b6)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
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
