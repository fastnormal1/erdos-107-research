import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,false)],[(1110,false),(2749,false)],[(1110,false)],[(564,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002e402ea584100184032a18410018c03e61941001840326194101f0b100b98650405c032dd94101900ca76104006f00f976504006d00c976504006b0a700b97650400b200d87630400b000d87610400ae00c87650400ac00c87630400aa00c87610400a83802e1d94100298c00b87630400a43c02a1d94100288d00a87630400a006000987650401002e1d5c100000027c100b87550401002a1d54100000033c100a875304007b00c965304007900a96530400b500d76540400b300c76540400b100a76500400af07100976520400870024400ab06d00976500400a90087650040000001f040261d1c100b00c96430402402a5914100700a96410401c02a55041005009754704006570025951410018da00965430400610076541040000006f0402e58d8100c00876330404402594d4101800654370405801950d410140065433040000000f04021d88c1006009652704010025949410000002fc100965230407401d94881006006542704010019509410000003bc1006542304006300a432004006100943220407c0250c80101d00843240406c01d0c90101900643200405c0150c90101500543220404c0150c8010000000bc100765120404c024c854101100932130403c018c84c100d00632110402c014c84c1009005321104000000ff04010c80810040032105040000008f0400c840c1 0x1004a3b72442410089ea5944241007aa590c4241006de5d4842410088659484241006ca5d0842410078a59084241009b7f8c84241009afb4c84241009a7f0c842410099fb0c8424100997ecc842410098facc84241009872cc84241008ffe8c84241008f7a8c84241008eee8c84241008e7e4c84241008dfa4c84241008d724c84241008cee4c84241008c6a4c84241008be5cc84241008b658c84241003843faa6201002fc3b6a6201002f43b2a6201002ec372a6201002e43aea6201002dc36ea6201002d432ea6201005dc3fae5a01005d43b2e5a01005cc372e5a01005c432e58e01005bc36e58a01005b432e58a01006f435d94a01005a42e58ca01006e41d94ca01007983250ca01007902e50ca01007882a50ca01007803610ca01006f83210ca01006f035d0ca01006e831d0ca01006e021d0ca01006d82990ca01006d02190ca01006c81d90ca01006c02150ca01006b81d50ca01005f41d94c601005ec1d948601005e41d94c201005dc1d94820100690150c8201005cc1d94420101200fedc50404003fb704100e00edcb70403003b72d4100a00edcb30402003b7254100600edc930401003b721c100000017c100edc8504070036e600101a00cb98004010036a60010000000fc100ca9820407402ea5cc10038403ae5881002fc032e5901002f4032e5801002ec02ea58c1) (cond (Nat.blt j 3) 0x100d90ceea5950e4100d88ace61950e41008dbfb724a41008d3b72e4a41008cbb7218a4100ca8baa61d90a4100ce0cbfe5950a4100cd8cb7a5950a4100cd0caf65950a4100cc8ca725950a4100cc0c9ea5950a4100893fb72c6410088bfb72464100883b72e4641007fbfb70c641007f3b72cc641007ebb728c641007e3b724c64100af3e590c64100aeba590c64100ae32590c64100adaa590c64100be0bbe5950c641007b3b724864100bafe594864100ba7a594864100b9f6594864100b972594864100b8ea5948641008ee6194864100a93e590864100a8ba590864100a8325908641009faa590864100b80ade5950864100c9c6d3b70c864100c9772cc864100c8ffa8c864100c87ae8c864100bfffa4c864100bf7b64c864100beff24c864100be7b24c864100bdf724c864100bd7ee4c864100bcfae4c864100bc72e4c864100bbeea4c864100bb72d8c864100bafe58c864100ba7a58c864100b9f258c864100b96a58c864100b8c8965d4c864100b849be594c8641005b3fb72c241005abfb724241005a3b72e4241009c099ea595024100593fb70c2410058bb72cc24100583b724c24100893e590c2410088ba590c241008836590c241007fb2590c241007f2a590c241008f88d65950c2410079f25d48241008c6a5948241007d3a5908241008d88b659508241004abb70c8241 0x59648428100da3fb72e64100d9bfb72a64100d93b72ea64100d8bfb721a4100ed4d83b72dda4100edccfbb729da4100ed7fae9da4100ecfb6e9da4100ec7b2e9da41010c3fb61da41010b8cd3b721da41010b0ecbb6e1da41010a8ec3b2e1da41010a0ebb72e1da4100cb3fb72d64100cabfb72924100ca3b72e924100c9bfb72524100c93b72e524100c8bfb72124100c83b721924100ddf2e9d924100fd8df36e1d924100fd0deb2e1d924100f83fb25524100ef8bdbb725524100ef36ea5524100eeb2ea5524100bc3b721524100dbb6e1d524100db32e1d524100dbf6a1d524100e8ba61d524100fc3fb19524100fb8b93b719524100fb3fad9524100fabb2d9524100fa3fa99524100f9bb299524100f93ae99524100f8b2e99524100f80edffa59524100ef8ed7b659524100ef0ecff259524100ee8ec7b259524100ee0ebfea59524100ed8eb7aa59524100ed0eaf6a59524100ec8ea72a59524100a9bfb72ce4100a93fb724e4100a8bb72e4e4100a83b72a4e41009fbb7298e41009f3b7218e41009ebfb710e41009e3b7290e41009dbb7250e41009d3b7190e4100b972e190e4100bafa6190e4100ca261d50e4100ddbb5950e4100dd3b1950e4100dcbad950e4100dc32d950e4100dbae9950e4100db0d8fe5950e4100da8d87a5950e4100da0cff65950e4100d98cf725950e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x187b932a0404ef86b932a0404fa87b632a0405e64f887b432a0405e475b432a04056e4f9876a92b0404f7875a92b0404f5874a92b040578654a92b04056d965a42b0405644ef876a32b040569965a32b04052c964a32b0404e987a952a0404e787a652a0404e587a942a0404e387a642a0404e187a542a0404bf87a932a0404bd87a632a0404bb87a532a0405a24b987a432a0405a075a432a04057e65a432a0405284e8876932b0404e6875932b0404a5865932b0404a3864932b040530527654932b0405724be879432a0405704b7759432a04056e521659432a040571932cb1b04056f632c91b0404fb965c31b0404be964c31b040476874b91b040567a32b91b040565732b91b040563632b91b040473873a91b04053f732a91b04053d632a91b0404e9965a31b0404ac964a31b040537932a31b0404e3653941b04043b864931b0404e84bf654931b040437862931b0404bb652931b04047e642931b040529632931b0404b5652921b0404b3659431a0404b1659421a040521321c90b0404ff321b90b0404fd321a90b04042d87a930a0404a7653940b04046a643940b0404ac4a3654930b0404a1652930b040431842930b040462642930b04047b651930b04043e641930b0404a0477654910b040475652910b040426742910b040436642910b040423759320a04046d659320a04046b 0x406aa876ec4b0406b86af965ea4b0406a6876dc4b0406b4a65dc4b0406b26a9965dc4b0406b065dc94a0406ae65db94a0406ac865cb4b0406aab65ca4b0406a867f965ca4b0406a6a65c94b0406745fa876ba4b0405f8875ba4b0406a05e9865ba4b04066e5f4876b94b0405f2875b94b04067aa65b94b0405ee875b64b0405ec87ba54a0406645ef876a94b0405ed875a94b0406705bd865a94b0405e9875a64b040562edcf93b0405f3984f93b04063f965ed3b04063d965ec3b04063b965eb3b040538dc9ea3b040536dc6ea3b040635965ea3b040532dcbe93b040530dcae93b04052edc6e93b040626876e93b04062b965e93b0405ee964e93b040627965e63b040625965cb3b04062c654cb3b040621965c93b0405e4964c93b040626654c93b0405fb965c43b040578875ba3b040569864ba3b0405ee574876b93b0405fc654b93b04057087ba63a0405e8573876a93b040571875a93b0405eb965a93b04056d874a93b04053d864a93b0405ee654a93b0405e3965a43b0405ea5e1654963b040578875943b040537865943b0405bb965e32b0405b2876d32b040536b87c32b040569975c32b0405b3965c32b0405febac432a0405a852e876b92b0405b6654b92b0405a452a876b32b04057552887b962a04052687b652a04052487b642a04052287b542a04052087ba32a0404fe) (cond (Nat.blt j 7) 0x10fedb88043f72e2010ba0fe3fc76601afbb73eeac101af3b73ee6c101aebb73ea6c101ae372faa6c101adbb73e62c1003efb7eea281003e773eea28101ae7b7ea6281003d5abb73aea28101ad5ab373aa628101aabb73e5ec101aa3b73e5ac101befadfe5ac101dfa1ffb1a8101df21ff2da8101dea1ffa5a8101de21ff25a8101da7b7ee5a8101d9f63ee5a8101bc769fb1ac1019db71fa9ac101ba72dfa9ac1019cb72fa5ac1019c372ba5ac1019bb723a5ac1019b371fa5ac101aff6dfa5ac101af72dfa5ac101aff69fa5ac101af729fa5ac101aeee9fa5ac101ceb61fa5ac101ce321fa5ac101cd9af2e1fa5ac101cd21fb69a8101cca1fb29a8101cc21fb65a8101cba1fb25a8101bff2bae5a8101bf763ae5a8101bef23ae5a8101be75fae5a8101bddc921fae5a8101a86e9f71ac101c81a9ae1f71ac101bf9aa6a1f71ac101bf1af261f71ac1019e6e9f65ac101be19fae1f65ac101bd9a86a1f65ac101bd21f72da81019b6df729a8101bc21f729a8101bba1f6e9a8101996e3725a8101996df725a8101ba21f725a8101ae7236e5a8101adf1f6e5a8101ad5b8a1f6e5a8101b8199ae1f29ac1018f6e9f25ac101af198ae1f25ac101aea1f2e9a8101aadae21f2e5a8101ada1f2a5a8101a9dad18fea1ee5ac101ac98e21eea5a81016db73add681018e6a1f2d6c1018ca1ee99681 (cond (Nat.blt j 8) 0x4200256c232062904062dcdf1c88180b80006181cdc02590cc1eba9439048cc03219481703f71960165a942a05488032191813faea4c2415f8eba931904db4d94ee483b336b0c76418041d908201076421804c3f2421930b041bc1d48420175c842a0403ae0c86418041ccfccecc1d504201070158864c2c10690c76218044009e4a8ca85cc5c9dd7219281066c7dba6a041858ca442c137aeba9109040fdba949076ebfa6c1fdba90904d3901f91f54a96fb1230f106d2790feb8480432194a0100c86440419135196a4ca81642a91b04bb16b818032108601dbae93b04eba12e8ca81005f1fed0903f6ea2013fb00fdb84041bc1d41b52a05f3b6ea4641edba92907b6ea5241edba93907b6ea42413eb6bb1e52616c32e9ce01009643705ba4d8499d800cba640432e98e010cba6480432e9960116933f00a64310590ea42c12b92630610c873280431d8ca01edba439041d50c20172175cba4a046e83f71d6010c87528043f61d6010fc8758042a1d6a4ca81d87e93b058e015084201ea642190432190a010cb64280723f6da811c03bc0cba75807b6e98e41dbae96b04036e99414b257c5b64feedb6439042950c2016b075a632a04150c42011a0edba5490421d48601e9631090432e94a0152a631a0407100fdc878044a4012412000dc961050d403729941dbaec9b058c44ad0ec06b6 0x4329c8601a7b932a0402640638ddd003b6e5c15690e806e1365712654b906f0feba88044d82ec1f091ae5ea5a04fc2305f05bc063d018ea7b67bc7ba0096435041bcbcd89cadd4ac4b83f04c401d94801527631a04cfc3214860185a642a058ec3f5ccdbf616a4ca8107400ba93304023a06512d56823c4b006612e07453a06748182a442e032194e013f30638da941ecaa5ebc19c02a190413802a58c410ca6318043298ca01064d5cd59e41986b436e9d2010fa24688187a00c76440431d4ca017a03203240c8754804321d0a01754a62b05d5298ec10ee7b2742a91b0429029407fc2439880a11de998c1330022b583f94e48b5285752b601b81bc2a4f941b49ede855c41c5906388032195017fa0cba84807ae98c2414900ca621804562b5b53bb6656fd2f3074210804b74ca62a045cc3f71d2010032990a010c85428047682ec50c842080420670680724220e000bae12a4ca810dbd05b02f97f006a943b16b0640c7630804ba007754a152a4ec1438061007e402e98d41624368ba6e93b05f9c03f72d010e95241f846c0cba858053d402a194410723ae58991dabae990e410ca640807ae988241eba621906e9b8cac100642010431d882010c86208041d8842016ab6e137f3290754208076e7f8ec175ca64a046e028801e90cba628041d81e3236e9a8100a96220402a58c81)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10d8532805d214ca810e07e57b90cb632807adbe4ec13f1d8eb65a0402e10dcba8804af0194c67a7ce371d7a4ec14a50fec74804d00af46d9800fedb10403fb2d0100fecb6043955906b565e85caf14c0a1e60fdc868046b418e32b52b356f6735f100fcb9304c88bf803fae5c1060b56ec1963a64b93b04880891c8a1f299281682c85bd40ee75cba3a05847a762468087420805b85d328ca8133c001930feba9490403fae941feba91907aebfa6c1feba93905fc8bf16c0de04e818221f6104f04f44f84fd1f3fa990e413a1feba439045807b8182416316403fae98e41ebaf96b041cdba402a606495ed81941916b04ac2c54c85e4032ea0015b30fdca8804a993e818418ac2a027e2a253a62a5bc5a45be7e82ea3b01327fa064c05a5bc06065d58c90e07f07b87c85a8913e754a93b0421d4ca010f8754805d7298e811ba0aa6ae009e5fd42b4d955fd4943f72160106298c13e11fe021d50a015f787ca65a047980087947a42d04d4027a0a64f65f466067816707978fd85a96d821484201087210805a72a631a04329d4a010cba72807ae9d524101fa53bc47310721bd5ed29bc5fb5da48550c2812e87f0161064a5d6990a8124b28d300063bddc13b02ec0150848107542180421508601009642504b8a1729928113a1b55a700e963507a588424113573f00762120436e9d601 0x10e1301e02989c44061b4372996016ba3ae062f97e8d801a443b64faeca94390403621210a80750a3061b0192e26e0767486b83ac5f833e0780670dc872804ecd3deea50c241ba943190402a50d4106422b77c2eaba93109053a437218a0106e53a4ec172062e83ac033b0a15e50b70feca8804ac059c32994e01581ac19e34f30658ca9c4099c4cd41bde2e53a17c000b943504288df418ad00eb05bdb00dc75404cc4cccac4285e9dbbd9b59bc3fb212010fec8580418a33f90e9062ac2c43b69d2e4ec10ca7428046735547632a041a2e060c298ae46c108421080613298a810018a408542080437150a01427630a0553298e81a63b90b0403260669c3941b1906726e5a0060c018f2232066a418a044187c009543505a9d9ec193b5c32994a01064b89c8371d52011802e54d41401b572c03fae541dcafe9b0723ae56812fd5402fe065fc8a818786a04002550cc10bc06341e6352f94c3721d6012a8feb9439048feb930905cd032e50a014f94ad4a71660ac16500be003299501223061c59e490b674a615c432dd5201064b03d4707a0ca5428042a01e93dcb2a1feb931906152e4ec1a54b93b043cb23ae968100bc07f19c837219601065f5cecfa42b9500ecba3043aea16017f777b6f14a1067a5cadbec3d0ddc37215201303fb21e010dc87480403b72001275c85e93b07fae48641) (cond (Nat.blt j 12) 0x12a426f27012f131184c84cc742e52a4b4064d01938212c90c0aac90e32cca81e0a809848fcc27e5ee03affb2a81122334063a05d836e992010dba65804e804ac4b7faea4a4112d12efeba90905ad90a14912b8192e064c990ea46c14ab4292a42730d8751804361d4a0175a931a049c81b843ae0b93202762352745e4062a032e8ca01ebaf93b04000dcba1072eba4ec100dca640436e8ca015bd26d22e0d864280437190a01d8fec6a07193a4ec100ea03b018b21672b40ee00fedb4042e803b6e8c10c43a00bc066c8eba6a054ec1a82ddc9cfe419819c1a09c9f8c1a54c54d568c19231bb13400196a6a80a400e8c5883a42d83917f58b43fc1a8abcbacbe5f065f5a84bb4cacbc43729d6010dca748043729ca010a06cf9818f6068b1fb0c063e82ac1f819b61020604f80a30ae182d4037b87cb65a05ad919800fc19d72d8e8100dec4e83858943dc188a9c2c5b0ab4ff4b70aa7a90dca54807297a4ec1001f4021d51010fb373060954adcc4395e95585d298ca813c03751342a10bb0a80b65ff0f170bf503bb063ac1d4187f3bda75b94b041e723ae9e8136f0617e572d6ab1390f1063dc18eb85cb64a0402d90d41643b90b0590ee46c1632b90b048ed8c6e42c11030087524048ec3d43ec02292377791000f472a931a0729ba4ec1fe931090405fc06c3624fc1803651240ab5ef (cond (Nat.blt j 13) 0x43fb61601210e5fadeddd941b2c066c419af339065dce6ca3f752f7311ae477479066b46d818bb06084c32414798182f56b00b6522046fd372b651a072d7a8ec162606e01ecc19b7066c4c896955dffa8c8241cb4ea3b0401a11a31a50796a64a050372dd2010dcb72804fb819a45002e9c88106ae418793c6b002dd4cc175ba63a057eca586a41d4afc19a32f885dcb4a042060e03916a8ba03886ccbe46e40cb4e93b072d7a4ec172b431a055a95a002d0c0810dcb52804bcc6b5486cc2c1006982b018265b6087421804182f74b632a0510109d1c53d419790059459c5a0591242016f17106617306767446e0dcb75804372dce01065c802e9d48100ba732057a0361cca014e35e9090851ad3bc1973013b0361d52012b33418dd6e99281754a92b041ab1752a91b05d6d8ca812b10d8521804182085c632a072dba4ec127347c0dcb6580596e8ca815fe2ae26f063064065066004cd9dc032e148113313513613e7a076c06b841966064b01a764e44bc16342c42e06588aa00361d5015977b506b881aa72b8061fd6f41875a9631090436144201cba310907fa8c42410d85208061718c6814a9cb9ea3b0616e4ca814677f1062fca8df95865a6c0184a19b03e0197833c1420023e37757616ef06ad8193b2ef064843992e508c4e0013113563600dcb8404390f9d0c52d4193900cd818ec 0x14a157d1bd2ef00ec86705a99fd81b437194a017f7dcfeb6a0404a33fb0608d295be58369421dcfeb8a0418241b406ab0fc01b30063b8186e50fa81a2e00edba70540feb8580402ea1481066bc03ae98c106300eda6705fbdfac19019376a367d00652130542e42ad1fa2a317a1b1343fd5a86c86cc4f01d4c820100ec855055b17917e81d0c4201274eb9320904187c5b0144cb73fa5a81580371958154cb93a045b00c54e93b06d53a4ec1169dcfeb5a0403b81ef1751f01f40f53ec3aa061d03e44f458c59003b700ecba704f981b7206dc019ea2401950c417ef7ed17f46f069ddb8ceecccc32e9d20119127a7be087ac5c4ced1a1e90b23232a1ea061e85a89d83c07b400cb65080419e86242ac06db819e606bd12f03b44a979832b76ba5b2eba9219040065a019265ea1fb2725fc064f8006795885f9d1a4aa432f946123753d2ac2ae062957ed7d47e8ad0acc00679188019e00c26bc6f84684a877416b36846200197343f2a716a4b70019bc066f819e25fe3bc068c802ea59011ca94ca52d45a0cc90fcefd7addef72ffa6c113022885cba4a04bfee93a4ec1061b8043f06af82e06948feba649046df2eba5ac100eba65046d819ae17d2687347b41fcfeb643904e8c32d94a01066c8187c0e9060aa1698ca811fc005f8ea82c46a82c85fcec01f01dd0d10c8ed0684498689b3b2))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x42e9fa970e76260be27f2790eb0bc0e06e212a01b941923063f44a619324ec10781631644f193a8ec13a900ecb65052b004eb06ef81a2b06dd48bc5902b5d46343d0ef0f10be0bf46906a069dc1a650624671b91d3b48b178fb2e90e4152a0698018b43b712152c2690bf065b818c3fa1d60152d0635b9069841bba067e6193a4ec157600eb933042fc2f82c5184e8c4ccaa5d6e4ca810f50678853a6063a004e52260a94370e9068fc3c01a6906ed9044f514d54dc1a3b496e4615917a6656252d294372d92013a00cd94e91bd019ba64ba32a044d4013718713913a063c004e106994888d0a54330e5068ec3b0c531068dce632a90b04f5b4532281bb124ebcdf83b864a037c0f60d87218043b9c86a42c137e33f13385c642a0763fa5a81133134063a80ecb6439043add6d90a81066bcce8de404b81f907c42a0bc068c838fb2ea4641ecba949054981a2c1203a3ecba9090402990d41631a90b04d9d497b2ea4e410a50bf2610fe0f87528048e91c4fac5a5cad8c68116a0e1001881a3b42d40e4273f70611c1a290689c64ab42b765061a5f9c19213b106e17d067cd3d53de14ae46c17bc13d06890021d49814af00b64330402d90dc113d13c72127137823a23706713f2342b9162261006bc5a93f13b19818c0bb0d8419b60109c86cfc403fae101060a818280fe8658052a5bf45339 0x58bd013e14192d3ef2e70689419f9067bdaecbd2ea7f8ec12e707d43607026f23387cb32a0772ff8ec1014acdb55ec1aa106addeccec8e98c2ef33900dba640436d90a010700c18735fddcfe98a041dc39003e917c363d8fcb6a0438b2ebfa6c1014907062c81bf9069916885f5f913f01a7a06de4182e061b0186a283fb262014bb4b706b903fb662013fc060d018285243f7bafec9a04e9c36ea1601293c8ef04d85b019a862613b06798f8019202e417532ed8fba6a0404fe17747c4760e007f0a0283fb2e2017bd4f54f1069cc1b72062bc187b0609c03b258414665b8061901862069d83fb25e014310688d2bdfa403e1d50106a060b0fd019a26204fc3f20f85208043f6e9e01dbfec9a053a4ecc5b85b018f73b7066f419efba9ec3b04aec04f50b716e46d2394670672360f90e70b90fb081ba3061d419614f70607c1903dc9cc9d09d43fc3ad0bd2d5b943d004f416d46c4662380b60660e70e80f80fa235068a01a2400ecb97041a7f47107206f981be4069dc1a6d068cc1a81af946f1e13d3d418215eb067d4a53524300654200418f4666063a8ec8384f8419e812f3404f123206f901a315e9214c41a67062ecef81a6b5337ff067cd78518c3d41a250c213c13d06fa0c6e312e12b013c08c41be3068c17a075300699818ba3bd065d01a6a5327fe067c81a684620e30f446a4b0) (cond (Nat.blt j 17) 0x403237743aa0d8652805dc56ac8e0006cf818f206a801aecfecba49056cc05702b41e9073063f818ea061d01c6506ba81ab0081862060f8183c5e25b206907446a0e756c12f2b10bb0a7572668015bc1c818fd071901aaf5f557b063a47a0acc1b01b2c2eb07306d23606bec18791c1bb106cec187d667069ec1a7147d426fea430907fa90c641061a419772725ad43a4b36bf6bd5691a732e06bad1bdd84888bf05801d9042012f5fea410905cae90681015a418f7070f8ba01aa906fcc186d0638d5ac03aa588100fea95059533441965187f10d908819395635651262682a852b7e90b2061942e9d4a015b60ba652807b29d4e4106aebb2e98e411e40678419292f24302ec4332ed01589453406bb818bc06ae81abc061981bfe6fa064d0e93b6e50e415b106adc01d9090110a843fd4f2172e528126432200fdc85054001bf963d064bc1bf4063ac1c32069f57b41861dcbfeab05ef8032ea4c10dcb858053e88ec2853fa16d90a81eca643904b80ba01a2e2f0067e06dcbc44248014dc18e5070b01a775b35e75eb060ecfdcba419f9068b41ab542663906fb98dcbbc19f72f03aa00fe63507727f8ec1dc7fe6b0403721c0152f5310f200ca933048cc9ccfc1ed06c42e9c8601a7c932a04052f06aededc18bd070901a6f5af5bf062a41aa9060ccfac5945eced81beb6e73aa06f981921 (cond (Nat.blt j 18) 0x15f3070b829019c9c02897d4198cd14ec1941ca3072841975065ac9d4193f068fc1913fcc94ca8acc1a43721c20106945c91039fc81aac14fe5b901824072fcfb419f67700d854280403619501d8eba5a055e4bf8bd805ee06132f0623b4068b00258c8417a14242fa00a931504ac2a4ecc6c1575066a43618ca0107523f060d1098c4281a91b10b0618f2c6c1fecb1090400659c1cdcf763ae9a81064e80110c00007532405dbdabc19ff017801c6106cf81c7706588bc9ae8b901c70508f5789332152806b80bf402d90c4160c3a5067f7fb2e4e41772371069f1ce83068daa4ecc2c106242f4296cb95a2e3567001a7a5be3a2067a64cb3b048c363b29a81564d8ea96a0403fb2941feca93904afbfaa50e410ca9428050840208c53f1ab81ab42f1071881a203bb7342e906ab81aaa06aa19f18f0bc8bccbbc78e172e4e8185cb32a07fb2e42417bf00c84c94ca86c805af060796c7fb2ea6412ef00fecb5041b275ff5f52fefecb949052e01ae65a826726c00dc87205d85bb43fb61e0126d26b26ca94ba3b07fb2d0e41532067991d5cd1cd89b1506c9835d486013f473775d864a041a782b80d8651804c0d86218061b2d0a8186ca32a046a94cb3b061b2cca810eca968041a67ecafb3b040067d419a5421b30b06a52ccac17a501886502c1216430a06a52cc2c1864cb3b07fb2cc241 0x4e061b938c74fdcba93090546d8dc18a9062cf2e950e41cba643905ca9906813f7188695028118d001d66064c09b90aa4c68153348e3233f4141ae521a930a054864c2c126eb254a8102eb24ca8106e187001ce60748c19e363b369062066fc1a3106bac1cf5063edb9319041a262663af72252c00a642206eb194a811490dba218041a48690c28110fa4006194183f06be41a2d741a213e82615270dba728050ac872a431a0419ae9724ac106474a532a0436e90a0143500a5420041a3d001cb9638066d17d14c8199233c541ce606a9019b2066d81be87bc0c2bd8917e019ac76c060e16067e88e81854821f6e96810019b80640c391dab63b2da81066a40072d58d0d073881aa07b8066c17c14b8188e33845cb819ac066b819b2071bc394183406bb9223643b722baec96a053ec032e98c1486e3fb24c641ecaf96b06e9b24ec161ec436e952014a5a54c93b0529763b29681d7eca5a0614aa46c169674d852a041a2d424001ca9628070e160ecba880418ef77d0095213072ea48641072cc1a717a97ab329cba94390419a2066981c3f0b5060060901abe1a9cba9319048950a9bc5e8f2e9886410d753280469c024c814100a8623041c631bfb24c241d8ec96a075fb25a8134831d3618a81067fcfd80ba4c93b06e9724ec1d8eba4a049d7eba5a0460fed7480419f900d874004fbdcf80))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x61fb196810e87a300187e0e17366ec2e652906c881d0187853047701cd41c3d068f56ad5b8b94006fb9b901a76069881db7070f01c22066b9c91ee96f15e406e10ef0bb06fcc1cfe17207294032ea441060076cc1c3a0708019b0066b1cc9cdb2e9d5241075a43fb6a2015b80bb452568feca949041877061cdee418f1062d42801d4c420100a9722058c6502c1308557066da6ec4b041984fec430907b10c42414662118007e0ba9c43b06e9710ec107436c4d0f407b1061b45841d3d0096431041c26061a058c5b99e04a47d03e761bb12c1729431a0492000ac7ad061a44f72ea50241063881864075d72ea5064113e0094310042a836a4ca01da9ec4b07fb10c6410c5959be99710ec10ff0ef01ec419dd9f2e994e41ba6c43b0436994a01410bb6bb25a81410b01cc2b08694c28101a841d220af07b132074bce941a6d067fc19fd067ec19f906bb41f99dd8f55ec1a901e30d87208040361c8810fed72804507c2a076c56606d07e06146b06f07388189caa4c2810730a20a00710a50700640a600a5422041881aa00074212040073ed9e81d0df81dc19f8061d8187a06ed81ff5fb2da81064ec19ed0db652804227a16f5230019f566d067c6e9b256c153e00a65220580dba52805ca950681100073cc19f066837606f074801abe066f819ec068f81af8074899918f81936501d32425 0x106fc14a8c428101ce1ea01cae077902cc3a9b25cb93c8a239681c7e1e90e81362c35f8064e835d90a014fb192fc1b419371438c3900009430305cad3bc70631e64e4072cc1dec5a744406bec9fc3b06e97252c106fdc840a3819733000b013775da64a05201c993a8029d50c14419f7747812b43801b6d0bf12dba9c93b0436e942010dba518042e418b800a6502040299448100a9522042d41977065a41dbe0658c21d442010875208052dc19295e757975a621a0435d88601ba6c32b041bb4fec320905d5370ec100ec935043fb5d601125001df006ac41aaf06ab418b36f56bb06cf57e51f579d2e40075f43b4c76e071d01daa06da91f41c645ac1af071e021d502014a13a70e8754804c981a7a069e01a7606580193406ea81b2046a6a26766f26b86660fffec9109043fb612010ba7548057cc3ae9d724ec100a7533056fcddc480e883a81bf754a210a04fa6e8b246c184dba2a0406f31a41210ed493077dc1df5071c41c6f132062b41d7d5600075212043bc1bf2762764071a01c6c06de01a70069b9ba1ac1ab955ec412fcf0a4141ba0062981bea06f99ec0390187437d1c8d1180e87dba4a07b1be4ec10f8bac632a042c02bc0071a01a6c071b018a84a106eb0186a0da6428043a1c860122e06a0b6fec9439041f00295090100a5212042a6eb190a81bac942a07fb190e41532) (cond (Nat.blt j 22) 0x12dda49e8fa8fa47e98fc0361d4813ed061e018ee0a3079e43662072881c7a06400c96350469800749021a41a53f50626215f770006a9c1be506d9c193f06dfc1859b3fb0c42413f3276d7eba6a06d93b0ec1ebafc9b0763fada8101de41df80a7072941e62cba942905fa01cee078901be44f706ed81864078fd898036ea0810ba27800dba840489c4a01e47078077ac1af4060c01b3e0b1073e81c6e00c932305989add8d41cf258c424106dd018f05380a84fd4fcda6ec3b054d53f4369d4a01135cba7539040077bddc0036ea0010b2074a89b81c81c5efc1ce5121077ec3a81cb55fd76552953c060073cc1ce7381bad060ec400edc9105d73a00d764404f072e41c6d5e4060fd8b491d5840077ac1baa06f781b84edef01ce2077e039c1cb25fa07a1fd3c28bb24c8241069bd913d0f80f7198e818f3637173071ac1bad5e213275dba4a04f62a13b181c290b246c106a33353dd7eca4a05b881cb40d87428041839001de57b6072f01cac5f44f80d8c8dcd6f72ea44241007d47069a01c9e3b0066a9af81a8cb89cba4219045ac1e2824edc1bf928b001de17b2072e01dee0bd0f40654c1cba7384fc501ca85f00701f300963230418ed28182d5ff00a93220435d8ca0162e64eacecce00fec95041d01a6231ae03acca03a94aa4c68185dba4a0419a212c16406252a431a06e8f246c1 0x43074b018360af0094313041d3b078e81b631201776b27270680740669c1d45e06a007e442b06e127275073c01e3d1e113b17613c074e819ec06a81ca9946811a601f888075801cee17212e065b81aaa06c17a0ba0c193816f109cc495a429081e3d13917312b57101f841ac1ced06aa45c45e436a54a01064d82123074982a42b01b3e56f01efc1ceb5a506948ffeda93905ec003b6a1010ed87280407bb078a41ce716b356841967065bce079d01975206e0c24762756e060b432deb4f2fd6e14018bfba9fc3b041c7e01ee4196d281ce516906594562556c07b8819731b6415fc18c9a83f114200a2063842dc1c7d2e4da9ec3b055ddd76a5281eb9fc3b042ddd9007b50788c1e6e0097527041ce0164721930b04196d1b0579746064b57e0bd4fe9e976e7b0ec1fedb939041c770f407a062e407b0072f0196a1ad060801d261ae066c3f2ea4e410658cac03b6ea20166e5fb536066c0193c5721607743f50ed8758045edfcb8a0403fb6d4106bcd4810807a001a813a064d8193e073982981e61065917f069d9a9fe819ac074001935064f41cb526f075d42dc8e81df106aaddbc36e98a011cfd0361d42015e40a80798c193f665067cc6904dc6947c5fdc20710a3066a57e599c0d7eca6a049a65c32b04abc2880078881caf0b1234079fc1e6c079a81be117f318c4186f7f3073e41877)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1077854c0f97fb150e41071c003b1940177573500ed6560553724e812c0060d01eb36419220a7075a15d55075e818a4062990d9b881daa076b8032e994107afc1bb106eac1ba7071fc182bcbaf96b07b6fe5ac100db65204ed8294036d950187db65a043b61d201072063fc19ad07be81c69358a01c310db54280460ed542805536d8e8154db93a041c69edbfc9b0419aa1c7e8006e9403b59501edfcb5a07b7f25a81b54c93b07f24c8241001d21073e419a31f3001820142a81cc1d2c00ba943047f3fb6e524107b9419b47f0174063feda9490418407fc074a01de806f00a9634057841c3907a8019af0669c1ef0074ed30768ffb6d8e4107006a56f074c9fb1c989074b94ec1b059818195bb075f068d8c1198015080810c7d85a019af063dd8a50c681075b1d2a617016801fa4186b061a4a941d7106dbc1b6bed8f96b07b7f2da81683b594a01065b8182acb94209040070c019a6071801ba806c981a647ee4f74b20668019a8101864065b065a563f63efba930906a4f2c2c16ec1c0fba9439049b9ba81cf600183f0759c1b6506295bfcda419edfba931906a4f2c6c16e70dca9480407e9073d56bc9e83dc252a1e306c848f5f954f93b9bd407e80720769cb9c1aee073d01c26065f01ebd0f656712b279065d01db400a9636044cc794d19f5a842e064fc5915c0036a5981074 0x41af05bf079c84072d01cb0061abb7f262810f1001b3406bd1e801de673e079b818f6070a01c78075c1cf0007be9507ddc1da76c90ef7a1fba92190418720ef4a44e607f07d854f418ea077c0196e72807888bb41870fcba91907f2ea424163223b4a414dbd2f836f9738075b0eec1aa8cbaf93b04ee419b1013acdb898bf2d90e410018c9981cb6760001ef2061cd3078341f3a5360638c1de907bfc1cbf5f272107dbc3981d7f079d41865060e41af7060fc1dbfb6e4641062f01e2a070aaa4ae46c100ba91304b98186c06b896c41830061989898a98f45e89e47f47f05067e1cf09e01d70072c81cb01a00601c8077803b5d520174db63a051e83b5d0a0172d66101cedcf81c3cb63c91b05bed7f96b05d76d8e810ed75280400619c706c3680f1067ec80679d8b04a06f57ac1abb4bb00dca8605498186206ae169c19c18b6076f0306db8183c158801afa06df01bfe7241385e413412d7351604b2076f87cc4b81aea073f03b614a0112b12a26d001864103b82dfb6bf26c17029c18350b70019c1838060b97f12b9c800066381bf706dd41aef06acc1867060f440ca93280419e006ad14800372a10100183a075d01f25067e948418b0460076e01bb6063d81e307625754fe064c01f2b141c62639074f81d38074c819e0527a6cb93a06e9be4ec10dca64805cdc006ec9db003719501) (cond (Nat.blt j 26) 0x5d8d8d40063841887bd3dc1ce52f1072f54f8182907cc4dc839819ad3e20dba848041dec63a7ec5f25e5ec8f96b0418bb071e41c190ae46c1842a91b055b21f2d92810dc8428043b214a0117400d87440509d8c6810788298ee46c184cb63a051f81aa00018b55878c4d06d8d5f63662af3295327fd079fcae85e01ce3064f41de107ec418635ef282e81f7c578064941e2b07d841d214eb5f04bf06684ed89766181c61854a92b056958b8361502017bf06bdd7a3fae4424185cb63a041a7b001f2f062c113611be12f1b120aa8c917c53981f7773e0b5065f0ec5dc19881db0076912fc03e58d414776297bb5b4062ac1d2106af56a4e8c85d8c2813f0001ebf07ea4183b5e700ba923041fa65b95f700a642505cf44bc029d89c1067d93cdda8fb41aba075f8fb019e44f9001f280ae07dc15b018f973707e94a33a065d41db54fa36f2fc2a51311273a00dba638053bd3b86f81cbc067d018e6065f81e2c1c5069e1ca45a9da04901d7cfeca90907b2be4ec106ad83728ca01001db036a14cd42a41970160feca91905be83fc5940077e05b0de88aad9324ec10018a00a5076b01e6c0f30f6060681f67563063c01df607cb0197415694187c06bc97843070c81ba8064e81e4499d075e0187200da96405cfc3cc1c7f4f41b32bc23100187e7980a307d9558418ee077d019720d68c187a (cond (Nat.blt j 27) 0x4b0001d5094175cb64a0448590ae42c10018f70783818bd17f6382253a82f136b574061c41eaf5fc063cc1d69072c45a818e9157dc1d25060fc6848e8186b07fcfb6e48641068881ff02b307ef56fc3ed6e41966079b01fe507ee0e7b922a069c98cd9e8369d0a015a75a610207995791eeda85a959cdf91f89a916a59f99fc0063d01d4e94b062e85f0bb8da15c459c1fee06398ac41fbb5bd6f3060f85f88dc03b6e4c15f30748489f69ba4ec10f75b5065881e68633220061b01eaa5f7063b81d64060e9ed568c1cac5a407ed19d81fe162f069b8fcdad8197a061981eb13f10748803650d4100db9430419bc00875460419e16f64775a309ac59f85f99e15f19e59ec07bd67667e217430a041afb56c0da7218069f2cca810018ea0ef07ec56b4193a0798019be06b1f837b066d8fade985a54814d87ac1898acb90cf959c1832181fb93ab0076420054f9eadeb01d8c82011a2060a01834fb932090419b95ec0638c18e1072856c15e5aad49d0c6814f5001f64063941987cc590799d6263762bf339562060b43a81fac5a8064d41e3b07dc41d314fb6204ef773066c4f9841a7077941d277f90de941fb66636ec7ab00eba7505fc17a57e418e0501c7e06ab800638c190dd0af4cdd8907c41def0ddd018bd7645e86367ef0018e20633731f01611e368af0cd988c1dee382773166 0x163c064cc1cf107e9d9a41f6106295484037214811a9064a01918d81d64061f87809e418aa0a0c0bcc1ffd5ff13b5f9066981eac07f881da27e4068881ea638182520c10369d5201626078d41aff6bd0a50085324040064cc2d0984b06089d1bd2761a60a0b41a819252f0063e46ec1ffa5fc3e432d3a75b00629d9d0187b0616330758418ad4fd07e8c1eeb66507cf418a1638064bc1ced07a8c52401d5084107aa81da4066e8282e741a3e1375f5066881ea807ef81d7e6b159ac139d8c16ddd72cca8106bec1b3f5bc7676b906062385da62a04085dc74a04985da64a05d32d8e815fb6c1af67f27f800021509016be6b2077a00064a41e794c1fe7078d42a818018ef1b166a2373ba32337d5a60628c1ee162e064941ce30ba075ed3cc8c018711b326c061f41ba317c0a08c18fb2e612e067d50a8c801cf90778d1f4183d6b22dbad4d9d4ae46c17ee064b17de9cae46c14e1769d28184da72a041e7d5f8074a57f17ed532dce8154cb63a041aeb5b70da73280509cc4281a73b91b040063fc28160639469d9808b4ec0be4dcd5f0187907add89018fb072e4907ef52917c41db9075c41f6f63107ca4186d226172063c4d5ff074b418671a9262061cc1ff92bc12407f99788196f079d41fab075ad9f87e46b8371d4a01a75b93b056892c81ae70da841dab074859ad7c16a213698a81)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x419d99dccc1c58940065c01fbe0f127e481b240a195bbc025d4d41201ebf0097431041eae07fe08b9aac1f3807d99bc85cc1aee1f82b13ff060f56e92f818290cb7528041933064b418a5062a4196900b7545044e87201ca4074981dbe743b90b05d0ee46c15e7633754b93b05be01836062f418e307b85bc97f47e14cc1b5d6f56216f3623078001968281afc0a0f41ea807fc88a1a941f320e92766e716d06ba07c8aacfe51a41e9dbc6060dd6d12e03a1d4a0106088192d0649c187f0628c18f706fb419630ac13500fecb70403fb25c1620071f41cff076dd92e4ca815e107aa019aa62d278062e01eba1f35f65f5068060c5bcdbc17e1bb57f1bb97f81cc00658c5a01a350a400a8741041f3a46311c9c7b038ca949c0fcc1afa06081895bf019b200cba75041eb76a233b3b55befeba7490418b4061b1994193c0a5071e01cfa076c97c97c5bf01ec1d5ba01d00064fc7a4380a889b4fc05907a86c8283b0a0e42826622066bc1eb5076064c4192506d2fc1e76286a033900dcb9704ec81d2c5bb63e062c818a6062e01d6c07bd94a019e666300db852048064e41cf7076bc19c706f87da64a04285aa01b20854c92b06152e42c10695ea06307d0629001d084010054200041b227f806d232060901b6606e5b7001fb6064dc1842e01b818fd1bf6782653e83313ab5b4062c41eef 0x100b074901964074a019aa2b606289cb0183372600a078b41e27078ac1e2506ef41f210658c19a9dba94090419f85f2065c8306280186e060c82e990a01060e400788018b6077d17e990f242c1005078f028620a1dc1ee20a0c81ef87310718019f20678b6e90c24100a9433041b26069e01ee206688182a061e803b6e101070cc790196b00197e07aa88a068c3fd0bcab0b841801b3206bf8bd028737226fd25afc61f6061b579452a86fc088f4decbd41b3832a32b2eb1bb2e772772d00197d0fe2ab7c1b3172121af842bf3601a26fb14186c1f50a1c81ebd0a09cbcc1afd2272e042e068f41a37075ccbe8372c7261ba635067b40324c4c107bc81d64061a48a47fdc988a80741b2f0a1c01ebb068ec3f0aa43550b01dfd2e407bc419a500197a0856bb2240fb2bd42b435229065c018bc07ee81c6e00197911ae85f91e9b73e06c9488c3e8af0a9d0a8891ffc1ea50a0d41b31060dc28307f963c7335e0067a41eef22a07fb81aa1075bcad16a1c8418bb5afc962109041e3c065a9cc76e7f0ec10ac73300207cf83dd09c1f20062f94d41c7a001fe3065d570f62a306ca4286a6f41c025cc8c107ad01ffe23417947573906c807f8add0941a6007db1ac4d07b905060c9cb946b536e3e85f106fc818e8062801cd9e437214a01065bc1cab074b41de566207407f0ab74b932a06172dd281) (cond (Nat.blt j 31) 0x42e9d0a0184ba72a05b981df76e91e90a3e41c3b54dc73a04f732c90b07fb644241602e9cca01a73d91b043b807712f517f079ecbd9d7718e8173a66c06ea99dc006e063f6eb719681068e81f600a1d81e36068f17b21f71968106adc1f6300dba6304ee88b46f15bbb6be5ac106da41b31068d58cb242c17e1a54d93b0553718e81077a003b695011b90019419ae648d979000640a284287d0a2d81f213c1f3b1019e3073c41ced06ae41ee506387fb690e41066b0036e90c162b068840061066f8c07ce0287c0a2b41efc0a1f828b307bf8287a241f6c07bc9bfcbfc19b4070c91e4807c901a2e068c01f3462a673066a819a2767074881cf4078b81d76a65c93b069d7252c147863d3ae7660c18ee07683e58c4241062a000a2a4a630631c90b0590f246c1062940066ddafedba990419ae07d900372e0815dbd8bba9c94b041b6a071a07e419a000283458287307cd46ec28710a2881eef0a1bc28636b7074d41d33074ad18419b51be063945a8036ea4c1203718ca0152d16a00c6431041a6e073c01ce6065f0722f1f5066e16c81b2a06782ea770ec11f200eda64041e241bb942c30b0419e100282b3c1e6607990286c0a1a81ee82dfb4673b074b81d2c074a01d2443a066b81966071cb6ea50e41466106d818bd162527164069a41ce1065deeb725a812291ef5ac06c836ea4c241361 (cond (Nat.blt j 32) 0x1067ec48c19fd0cdb41aaf07ed428eb07aadef819390a2d81a61063a818eb0639c1d63066bc192738806199f6a9064b025ad003841ff00759019fc00da8520428b4068fc18e8061901aad07ecc18e5067e44841d6106495d6a7064a81b2907e8c1da1066b419f77ff0db752806dd7252c162e62f5ac6f3077f5bd46ef6dba4ec185db64a0400a1a82ec1fea074f819f4064c828af068e818e000a7637041c250db732804d901aa607eb028e207a89ed418e106c8818e2067c01fae72c06cb1d0af4f24f163c070d9fe18e81df85a4b74c93b0436dd0a01071f04d01ee6b73c91b04057f62848036dd50107ea489952e98e81002c81a2f0a406f0789c1be9078a41e21077fd6d01c35070bc1e23068c429419ad065876ea48641dba93190419e90679c1e01a7d00edb86041af80edb858041fb90edb848041fa00ed8658056ac1f3d76a0a0b4da87801c7d06807eec1d6d074fc1e7907787fb64c641ba9c91b0594b246c1652a91b04ff1b8878698b246c1a64c93b0595777ac1a12e98a8185ba64a05bd01f7907895e95dfc94bc2df8c7de98f246c1742e98ca0106ef400a10a2a81e6a77d06ba81ffa064b819305cfc181028ef07de01f767b085dc64a0590b246c10637be7a64b767d061001ae70608801d50c4112c39de1d5364ec14b40eda758059dc03b5d5017b9a74d93b069cb246c1 0x4ef8197507eec03b6e841064901a7c07bf81b7207fc3ae90c24106ae40069e03ec1a8e981a700a1b0287600dc984041a610698c3baeb725e8177b0fedb7805aadb84361d4e01069c0293007af80372e541079adeb94e81a75069c57d4a2c18fb063f80372a541469071801b81b3e72f6ad67a060d3298c4241281c3d003ccdf828240a088ccc1d76075d01a2c065a819e01818fa069c81ee4078901df0076881d7e079a00150c0013730a5901f7707dc4197d0a4ac0194c80107fb9dcdae9c8d307eb01b66069a9fdc1925076c0197006abadd7292c1068b41fe366006a9c1e376393f6064e81c3f6a46a75bedb6ea3b0400ee069ac1d6f07ff41d710689c1965064cc1a253790a3881abb069b41fe1063cc18f7063d828f706cdc1eb71419e56a16b77a6678060b41931073854c97b616e9ce8185ba63a051801c375b76a4671527310a041c34003a8dd41ab707ef428f307acdf981ff9075b41a230658428be069a418f006eb4187d063bc1d6b066dc192f07ffd2f8db9db07069841cbd0689c636b7eb0db7548041caa079a81bfa63c07be1ce41e74070dad8b246c184b632a04b84db62a0400e537007fd01d68067f8193c0a2e41a64063a81a2062c190e56d9fad2e41d66064a81ffa767068f01cb806888da4036e1081063b01b2d0c1e65732734070c4292c84ba63a0400e207fc41d65))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1063f9adc34b607fb7c932a0479850018fd2ff0c4004cc1ab0064ec2862076d81a6a06e982dc1962074995dd8c818b7101c64065b818646b607db1ad01f41f01f2a063f0bfadf250a810db7218040130064e01b79064e41cbd07e8c1fa5064c1d6e8ca810676b077d078061801e41f68001aab12e62d064dc1cbb064d88061c0192e07e84006aa84b4283e36d076b8283c076c01a660669019723b84029ac06a881832177301aac064c81933064d41bf006dd818e0241ba000854310402e99481064e81cfe0dcb848055b9ae41a18a41c77061b018ae1e085b632a041eb417d0085426041b0192877685ba32a05ab8caa44281067f41f353aa7c1840125101aa420182a0a0d8d941da60a0d01da8068f8197c065a81a603e5242820070f01a7a0a5cc1ffc07fe819620c03b72c41073dd3d41a7b63d6e40a0e419fb0048c1aa00a0c81da6068f0197a064ac192a06bc01ff606dd019280a0d0d8c1da4065a1f8559d3cd8882801865064841eb66f556822046c069813dc01221418273ad0a3bc2831076941a3b065e429a307fec1ffd069dc1e33077fc1db1076b41dab06ddc1bf1064fc282307e941fa1066b41936eca3209059b41ea07b07a306af81b20069e81ff45b106683b2fea6c16f2564565b64ca3b051a01a3c4f3003f81a730f006d10282f0a0b4c33e076841f21441a39068dc296e 0x11720e80a3d03999c8183106aa81f2007f909881b6806888a9c580e421066fd830a89f8481c4a53884a9ae03e59a7dc32a056fc585ba74a0617b19281a74dc3b045a888000a18c187f0f207e9c3d83e001660ea1e0005b019b5061e461bf0e9001ae816b0a7b028640a5c81fe81330a1d81ffc429074f018293bb06ce0283e077b81aa416a06a8803b6dd010edb75805bb0507bd81fba23806cf819f81019b533a066c9d770ca8106aa6e9b64ec12760e26ef0029e70a0fc296d0a1850801b352e30a0f4ca01ba10fb0028600718819a065c932a04c9819b006ccc3e4283b067cc1e39002872077981a7c0a1d0e8c1de40660a790283c0a5a8283e0a5dcfb819ba066bc1a305c506b881deea9621090402a58d41070c019ec07ee81fae7e3071a81b6006ae8187700cb9330419bf417e0c6e1004fc287037f07780286e077881a78066d819a40620a78028380a599307ef02f829e7069e8ffc18c19680659d8a81ba80c76318041a2909b074c54bc1ab56fe5a900292813d06ac818028380a5ccc9c1c74077f8286c077801a76066d0fa019a90a6f821d4c6010a1b4df01dbd066841a294028350a58c1fb92828310658c1b290a0bc1965073a41964069cd680f0b96e80e8521804196c85db74a0403a1d5010c1fac07ea81fae064e42d0b068e1ae88c428adf28ca811e9200065c992a4ca816b9) (cond (Nat.blt j 36) 0x106be86a41afe0a2c01cec0a8d051a85711f506e88e99da0ec5cf018731b476a5a517d066e81a2a066f616a4c68143252106ff6db724e8106084abc19f0067066c401b206bdc6982a330a2ac29b90a2b41ce90a8c41b270a0bc1f77074cc18b706cc448c7f0036ea5411a416d1f11b05f5066d83981cfe001b2d1b00b30a8c428a90a6dc2a2f0a2fc1e3306ba41ae706e068b41e6307df41ee507ac41e3906cbc5e05dc28bb1af12306e841b7d0a184186e1256af0a28d1b8032e48c1126ba9c92b04292f075fc1c375818b3065e019611f856b071cc388dfc1cf906bac1aef85b732a0449e16e98a811624fbba6c91b05bc01f6a073981a3a2bfdbaf96b0458403190d41a7dc63a06df718e81badc63a061f718e811370fdb758043f6dd20187dc64a044a01f021cc82012b00ed750804286d75a610a068cb242c1754b92b05d3728e81b61c90b0419b82ac742b61b0400a5901af61791610a290282a681bbc437075a818373e906d98286c077f01ab20ec67817806ac028740a6bcd8c29fa0a1c829a00a6b41ff607488f06ae03d07072a818bb54d7c2e9d4e0177412e5e65e5062b8d8c9a3e5884241fed9309041a2512d1630fcfec6309040318c0c11c1f67105185bc894006bc05cc1b600a1984ec287e0a0910c41d64073f0906ac83b829f40a1b0297a07fc1406ed81b64077d81aac (cond (Nat.blt j 37) 0x10a6b81e6406c90c06dc06f41e7606c881e78069981a6832c0eda8580458c2a620a2b41c2d07ab4c1ef3e106dec28e30a6f45976ebf26c107d881c74063d01f72064c18d219370ec1a64dc3b06d9370ec10e86428041ae8e8fdb6a059fc01e907be02a3b0a2981c260a6981e3c06be81e70101b68068f81a6007a9851e83ba06dd028bc07fa01b781b5079b8c901c2006ff01af807b9028320a0f81c76063d428e4068d429fd071b87bc1f6c0a0a818ff1b8636068901ce616f47ba7d932a041ae9ed9fc3b04007bd42a380a28c1b7f079d41c3b0a1ac1ea5007941ef40a8dc28a2070881ee00a2f01b7e47006ed01df207a88286aba9dc4b041e7306d8c01e306d80293406ce039828be503a86dca2c406da01cea081b624d1f488c18a1001ebf072c428b90a0c41ba100ba4350400a6a9106ca438c28bb073dc025d0dc106cd029300e61870a0e9d901b240a7ccec1dc8eec021d4d811bd76a0b106cf616ea4e81079981f01cac0a0d81a640a0a01ce60dc9328050e90d7b27e8ec153d00296f5fe060f03941b33006e42f02a380668d5d850a2f018be281b220a4a838028b410286406ce01eea07ad81e68079881ca8072901d28067d828ba0a0fb2e8c8241dba4219041ef407cd81bf606dd17f018393a80a2a82e41b3006fe02e1ea5480006ccc6d82e471418bb0ae6b50668001484081 0x400c26260020a3f00094007d429b207c901ef0079f01e7a079a02a670a3b01b2606c9028b20a7f01c3245006dd07841a6a069b07d01eb23303e606e8028e8341f3a068fcffc50a8b98b48b01827a75dc4b041af1063e83b69ca0106e80eb818fa62c074c2e9b70ec107cac01f107c809068b81f6e))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2749]
      cases h 4 5 6 <;> cases h 10 11 13 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
