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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,false)],[(1110,false),(2749,false)],[(1110,false)],[(564,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4060036dd8c101600cb76504050032dd8c1001b00365d941001a800001bc100b976504006700a97650400b400d87650400b200d87630400b000c87630400ae00c87610400ac0a600b87650400aa0a400b87630400a80a500a87650400a60a300a87630400a4061009876504007c00b875504055d00987570400ee00f96550400ec00e96550400ea00e96530400e800c96550400e600c96530400e400a96550400e200a965304007b0e0009765204008a0026800770bc00976500401003b7114100000017c100edc43040000001f040261d1c101700f96450405403a5914101300d9645040440325914100f00b96410403402a5914100b00a96410402c025d51c10029402d950410028c029951410028402995041001fc1f002595141001f41e8025950c100000027c100b873704000000cf0402a1cdc100000003c1008763504006f009653504006d00965330401801d94c81001a4025949410000000bc1007652204006c00c432304006a00943230400680094321040780259454101f0065413040540250c4c101500a42150404c02508541011007421304074024c854101b00732130406401cc8441017006321304054014c84c1013005321104044e00432150403cc004321304000000bf04025941410000003bc1006540304010010c81410000003fc10043203040000008f0400c840c1 0x1009c3f10c8241009bbb10c8241009b3a90c8241006b3fb704241006abb72c4241006a3b72842410069bb724424100693b7104241006f7e5904241006efa5904241006e725904241006dea5904241008cc8c259504241008a7e90c42410089fa90c424100897a50c4241005d661c842410089a59484241008be60c84241008b69cc84241008ae5cc84241008a658c842410089e54c842410089488bd0c842410088c88390c84241008847fb50c84241007fc7f310c84241007f47ead0c84241007ec7e290c84241007e47da50c84241002e83f2e6201002803faa6201001f83b6a6201001f0372a6201001e83aea6201001e036ea6201001d832ea6201002dc3fae5a01002d43b6e5a01002cc3f2e5a01002c43b2e5a01002bc372e5a01002b036e5ce01002ac36e58e01002a432e58e01005a435d94e010059c31d94e010059431d94a010058c1d94ca01001fc36e58601004fc1d94c601004f41d94c201004ec1d944201003a003fb71410039803fb70410039003b72dc10038803b72d410038003b725c1002f803b72541002f003b724c1002e803b7214100400da980040000003f04032a608100184032e5d0101f00ba9730400ef00db8730400ed00db8710400eb00cb87104060036e590101600cb9600405002ea598101200ba96304006000da86104006200f98650400603002e61941) (cond (Nat.blt j 3) 0x100dacbcea590864100da4dbcdb25950864100dd4ad3b70c864100dcfae8c864100dc72e8c864100dbf2e4c864100db6ea4c864100daf2dcc864100da725cc864100d9caa661cc864100d972d8c864100d8f298c864100d86e98c864100cffe58c864100cf7a58c864100cef258c864100ce6a58c864100cdc8c6e18c864100cd48de618c864100ccfe54c864100cc7a54c864100cbf254c864100cb6a54c864100cac9965d4c864100ca4bfa594c864100c9cc93f90c864100c94c8bb50c864100c8cc83f10c864100c84bfbb10c864100bfcbf3710c864100bf4bebed0c864100becbe3ad0c864100be4bdb2d0c864100bdcbd3e90c864100bd4bcba90c864100bccbc3290c864100bc4bbae90c864100bbcbb3e50c864100bb4baba50c864100bacba3650c864100ba4b9b250c864100b9cb92e50c864100b94b8aa50c864100b8cb807ee610c864100b84af87ea5d0c864100afcaf08e6590c864100af4ae8ad5950c8641007ebfb72c241007e3fb724241007dbb72e4241007d3fb710241007cbb72d0241007c3b7290241007bbb7250241008c87be61d902410089eea550241007ae61d50241009fee9950241009f49ebe5950241009ec9e3a5950241009e49db65950241009dc9d325950241009d49caa5950241009cc5f661950241006e3b724c241009b2594c8241009cbf90c8241 (cond (Nat.blt j 4) 0x1010c10ab72e1da4100fa3fb72d24100f9bfb72924100f93b72e924100f8bfb72524100f83b72e524100efbb72a524100ef3b729924100eebfb71524100ee3b72d524100edbb729524100fc7fb25524100fbcecbb725524100fb7fae5524100faff6e5524100fa7b6e5524100f9fb2e5524100f9772e5524100f8feea5524100f87aea5524100eff6ea5524100ef72ea55241010dffb195241010d4df3b7195241010cfb2d95241010c7fa995241010bfb2995241010b7ae995241010af6e995241010a72e9952410109d093fa5952410109508bb65952410108d083f259524101084ffbb259524100ffcff3ea59524100ff4febaa59524100fecfe36a59524100fe4fdb2a59524100cfbb72e4a4100febfb10ca4100cebfb72c64100ce3fb72864100cdbfb72464100cd3b72e464100ccbb72a464100cc3fb71064100cbbb72d064100cb3b729064100cabb725064100d972e55064100eff2d95064100ef4eebe595064100eecee3a595064100ee4edb2595064100edced2a595064100ed4afe6195064100ec3e594c64100ebba594c64100eb2a594c64100cd3ae1c864100ccb2e1c864100cd8bce61d8864100e93e594864100e8ba594864100e832594864100dfaa594864100de7fa90864100ddfae90864100dd72e90864100dcffa50864100dc72e50864100dbfaa50864100db6ea508641 0x1016fd6f10cae46c1014fe1d2a46c1012e6192a46c1016c5952a46c1014e61caa46c1016d60caa46c1016cdccaa46c1016c58caa46c1016bd4caa46c1016b56a90caa46c1016adcca946c1015fa596906c1014a61ca906c10128e18a906c10168dcca906c1016854ca906c1015fcca950681013fe1ea4c681014812f61da506c1012ee1d6506c1011e6196506c1015a994e506c1012d61ca506c1011ce18a506c1012a5d4a506c10158994a506c1015ae0ca506c1015a5cca506c10159d8ca506c1015954ca506c1014e194a4c6c1015854f90ca486c1013bd4fcc9d94681014f4c9d90681014ecc9d50681014e4c9d8c681014d10cb2c2c1012ea1db242c1014ad953242c1014b90cb242c1014b10cb042c101495952e42c1014a10cae42c1014a4c86d02c1014910cac42c1013f5952a42c10148cc86a42c1013f90ca842c1012861e94c281013c994e502c1013c1946502c1013e4c86502c1013bd3b1952442c1011bd90a442c1013c10ca442c1010ce1e50c281010c61e5042810138996504281013acc85d82c1011e485d942810139cc85502c101093fb72ea410108bfb72e64101083fb72a64100ffbb72ea64100ee7fb2dda4100edcfebb72dda4100ee4fe3b729da4100edffae9da4100ed7f6e9da4100ecfb6e9da41010d8fc3b721da41010d10bbb6e1da41010c90b3b2e1da41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1019c21ee94e81019ba1ee54e81019b21ed94e81019aa1ee90e81019a21ee50e81010a599a1ed90e810109e16d90e8101095d6d90e81010959821ed50e81019861d6a4ec101aca5969cec1019818f61da90ec1018ee1d690ec101ab259690ec1018de1ea54e81018d61e994e81018ce1ea50e8100fc58c61e990e8100fbe16990e8100fb5d6990e8100fb58ae1e950e81018b17a61da50ec10179e1d650ec10169619650ec1018998821dae4ac1017fa1ee98a81015ad7f21ee58a81017ea1ee94a81017e21ed94a81017da1ee50a81017d21ee4ca81017ca1edcca81017c21ed8ca81017c61d6a4ac1017c97be1da90ac1017b61d690ac1017ae1ea54a81017a61e994a810179e1ea50a81017961e990a8100bad78e1e950a8100ba5ce950a81016fe1ea4ca81016f61e9cca81016ee1e98ca81016f15e61da50ac1015de1d650ac1016e15d61da4cac1016d9da1cca81015bb73aa4681018b58a90cb2c6c1017f650b286c1018a64cb286c10189d8910cb286c1017f5953246c1017d690b246c1017cd90b246c1017fdccb246c1017f54cb246c1017ed7e10cb246c1017ba597106c1017de4cb106c1015d21cae86c1017ce4cae86c1017c57b90cae86c1015ba1d2e46c101795952e46c1016f690ae46c1016ed90ae46c10179e8cae46c1017960cae46c10178dccae46c1017854cae46c1 0x407a67a0b87c96b0407a47a1a87c96b0407a287cba6a0406e97a087cb96a04077e87ca96a0400d4d42ea10e0101b8dde9ddea1ee5ac101de1dca1eea5a8101dc21eea568101dba1ee9968101cb3b73ed2c101cabb73e92c101f85efa597e92c101c9bb73e52c101ef7597b12c101c8b727a92c101d82e1fa92c101ceee57a92c101ed7197a92c101eced97a92c101be372fa52c101bdb72ba52c101cd2e1fa52c101bcb71ba52c101ea6d97a52c101cd21db712c101e96997712c101e8de82597712c101cba1db692c101dfd976e928101df59772528101ded976e528101bf6a572d2c101ddddd25972d2c101dd61972d2c101bdee57292c101dc6d97292c101dbddb2597292c101bea1db252c101daed97252c101da6997252c101d9dd92597152c101d95972e928101d8d972e528101bb9ba21dae92c101cfd986196e92c101ba9b921dae52c101b8a1d6e52c101ce6996e52c101cdd8e6196e52c101b89afe1daa52c101af61d6a52c101cc58de196a52c101cbdcb2596952c101caa597d0ec1019cb72f90ec1019c372790ec101abae1f90ec101c8a59790ec101c8259750ec1011add7590e8101a9ae1f10ec101bea59710ec101196eb190e810118edf190e81011869f190e8101186df150e81019ea1d6e4ec1019f99e21dad0ec1019da1d6d0ec1017be196d0ec1017859ca1ee58e81) (cond (Nat.blt j 8) 0x44c4012a12600dc9610548403729941dbaec9b05cdc4d549c07a40fedb88043f72e2010e21244e8060d000618bb73eeac1001860edcfb9b040060fbb73ea6c100183cdcbea9b040060ebb73ea2c1001838edcf98b040123edfba8a040121dcfba8a04077eedfa98a040060c373b2e281003ec182edceba8a040778060b373aa628100182aedcf96b040061ba1ffa5a8100186c87fc96a0407b3edfb96a0407bfdb7ec6b0407e1da7ec6b0407fedc7ea6b0407b9cb7ea6b0400618321fa9ac101fe372fa5ac101fdb72ba5ac101fd3723a5ac101fcb71fa5ac101eb76dfa5ac101eaf2dfa5ac101eb769fa5ac101eaf29fa5ac101ea6e9fa5ac100182cd87e96b040060ab21fa5ac10018280608ae1fa5ac100182687edb6a040060921fb2da8100182287eda6a040060821fb29a8101ee373ae9a8101ff21fae9a8101fea1fb65a8101fe21fb25a8101cfdec373ae5a8101cf76bae5a8101cef63ae5a8101ce723ae5a8101cdf5fae5a8101e9b73aa5a8101d96e9f71ac101fa1f8ae1f71ac101f99f8ea1f71ac101f91e8661f71ac101cf6e9f65ac101f81eeae1f65ac101ef9eeea1f65ac101ef21f72da8101eea1f729a8101ee21f6e9a8101cb6df725a8101ed21f725a8101bef1f6e5a8101be5ec21f6e5a8101eba1f6a5a8101eb21f721a8101ea9e92e1f29ac101c8ee9f25ac1 (cond (Nat.blt j 9) 0x419ad060c419660b45bb1ed5210cba858054d114890087322041fd4b478c7843f72160153ca6b943a04032e148185b943a040214c98119ed9ec0ab03298ca011210018f0572066902a54c60100975370419a07aa46c085210804800853240616a50e81006f003f72d010a45ab1bd4f156b52500cba80043f72a2012ff2bb2f95314dba7aea5064152e630eba94090402ea50c13244664640ca9618046c4dcdfdc1d8c82010c76328041f4c94a076210804025884413c443955d72a4a81403c85e09e36e7f92c172f0032994a013fae994e41c8dba6a04077c4a6ba9e43b0432a4ca0101af4bb498c8fcbac31d90e01064d9e89ab90ebaea4c641062fee9ba52c1eba92190439432e9960117a0fdc758041ac0321d4810e03262b60c865280432194e010752108059a594aa46c1075320807aea4424147c012e76ebfa6c1187294f8f80ee91205c0c39a80af001774bd0fdba88052e03f6e0e0100ba83205f065755905dbb6ea5241edba919052a0ee8ec832e90e010cba7280432e9ce010cba758076eba52c13af67575a943a04ac0321cca01087320804021cc98116152bdbae96b0418686ba57a00ea65004887cba5a04d32a540a05ca9506810cba3280421c84201dbae43b05ccc06746784a20ba74380421d50e01087532804029d5041ea5320907b6e952410cba538040060403f721e01 0x100995dec192f1a70dcba88048f99911e96e0bd08f0be06881d81cc1d2992e46c172f4fb12706a083e01b03d80060f9da89f8a81d72d0e8185ca42a04371d4a010a1527641a04023d12c3803fb2d0100fecb60403fb6d815a200fdcb2042815cc4882858a48ed5bc384813f0fdc8680448819242322302345ac00fcb9304bad8e403fae5c147e5fc1741780650660b672200cb752043e5d6e50e8175ca43a05cec9c400fb622234570feba919041d91251cc39c0230766060f03faea20100edb97057d82e01d15e03dc1d57f81d88c15902d81cc19a60611839018c01d8c881061085bc186d0a84b52e50760019ea67063e6746e44e61c32a58e010c8752805680b9002295730700710f25f922b53f69c56556d2232212250620fdc838055f17f98a16d17a01895f98a818c032e0c8106337b4370bf50192577963966f0076520041e8329d4a0157d21ba54cc3904eba7549069ee54e814bd2806343436e9ce0172a641a05189ed02dcc9504281000194c801060fc01d4c8010a9632804b8d8dc329cca017ec0853108069ee50e810b7e9631090436e9ca0172a631a0401601320dba7580432994e0187ca65a04299af42d407267206f82a8064a81ac4b84c832990e010c1b041e7007b9c902dd6f87c14905066b847ea6fe6f640a981928441a44c0cd83f71ce0106a00c87320479001eb)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x101ecd5ecbbc4d003f042a67432067a063f9fa818f43f463a010dd148189ea4186372137743b136064ac3ad7dfae90424113753801fe4b9c2ac18ed0b90eba838043aea16011eb0aa00fedb405a62c00ecba3058a44a8280036ea0010feca88043fb6a2010600fec878043721ca010dc8758043721ce01c8eba4a0419b37697bf3f53f7007632604f38ff8f998b881437218a010dc8638051778060c9bc10a849418fa0ba5e6ba94109044994ec02b60a8260418ebae7ed2c118eedeb5596996d0ec1063d8000a865105180b23cfeb940907fae50641538134062816b3ae7d0ec10cb93280402ad7bf73b007532604ee86c837210e0107d0629deedee5ec44bcd9f23ae5281eb6f94b0437219601c8eba6a04ced0d4fa5dcc4b56a7fae44241852b91b0594ae46c10dc85280723ad968100a85edde27b2795f57bf6a1dcbfe9b04cd03ac02ea40c100ba913059913992f87a06e87b84b832d90e010fec858052992a1828818cda1f2d96815634a307541080510cef996e50e81131062ed69c4e1307a50b0018747a0290a81e44dc07ab7af63d1e10dca738052e0372996010dca758043729ca011bb0da7438044d44ddd52a46c1754a90b046778ca6e94b07297a52c13b80dca538044c54e990a8100ebc48048c4884bc1b5fa55e5906e42c10da6538044a01ab69ba52c172a941a07fa504241 0x172b541a044bb2d7a52c112e0073780ba6528042e994e0100ba65404183b23322400ba75004372dd6012b37b54351af064fc0ecba649072eba5ac1062f1df1cc372bfa6c10f29f90ec14300f6066a85a99d818fc22716901de419390639c8986a7727f92c17aea7c943a04029948810f20dca5280459088297250e81063dbb2e952411630ba5328040066ac1e419af00edba70403b2e9c11214a34a175b0bd07f0a0548f561bcba6fe4b05088182a01bec1aa540cd4ccc706bd5247f4670ccf6ea7b12c168182e1d0a0072d066dc193d0fec98805ac003b2e441327107cb9ea4b041b57981836065e11d007775735a35b75350fecb8807b2ea4641ecba41907b2e50641ecba10904cc82ea50e013bb4ad7ab07642080650a842c10019b506e0fecb780430700087324048c81ae46fa56876a32c0c3e8046d0c8c48a5be4cac74773fae2817f63ee00c9d1d5ed41b90cd1ad0d5b9c3721c20106a62a47607b78ac003b2194100eb94505ff9b681966598a9691940c9bfaea524116d00ba94507b2ea5241682f8032e99011194a906c11a3063c57ec5dd96a4ca8100d11faf19790ec1b65e43b04a300ba9fe4b0772ff92c1dcfba6a05972d0e81140433063bc18b3062c45e4cb72dba92c1eb9fa4b05cfc37194a010cb65280773fada8132a004e3ae5042412f0004310105cac1d4c4201) (cond (Nat.blt j 13) 0x13b50ae3b7121063a41afb3330639c19bd0fb1a552d5274ef4ebba5e94b048f72dba52c100eba4504182ecbae94b049c7aebe52c10dcba580436e94e01239062d04e82ccfd98803f819fc5640e523e23f0ea0e93fe0eb00ee41a250f352710298eb41abd7a57710fec97804da8aa0a9898f6ffb2681067bc19ed3a1061c41863588913ed2941f8193b00ed81b24524068883c110699c5e81a266fe07a481e5e88e1aa06dd1fe893b220ea1bb02d8291846e5f8659b802e9cc811f4009641304372dce012f97e57797fb061ad9b41ac6b837258e0113d0ba752805eee9d7252c100ebc19fb173184bc03ae181b68060f044fc1a26f61f5068fc19fa0e81720f100dca84040372e1016e21e31eb1a12fe2f80a523e17c5ee00eac19f70e5067ec1b81bc5bd7a5fac1e45ec29032ea0e0112a0ef0019f50e3067e41b01b53dc5b4306f5630a053706bf93bd2ad3b47c82a02a58dd8c5fe44a48a07d9596e9b90ec1065e8192822c06d5322a80ec00e9c19f30e100eba950403b2e5c1771067d41a01a5bb41a361690087320042ea0ca010650d87328048e08e4da0df8488dd1ae028bb2ea424106f0ba732804372e160133d00ba85205ce07886ecd73c65a943a059b56e402e9944133c0679019be00b65320530053201045f1aa0372d4e0173f238ecb520904af802e949810dcb7280402e9c801 (cond (Nat.blt j 14) 0x577f106885dd4fb43a8cd41a691e17eb13706cfc192d0e33251603f72c2c4a1ea3371a22382393c1a3f007532204214c82012bf53907a87dcb5a0419a0180064bcc3fb06c85fa419f97b506aa137ed067f5dc4fa4398cc41a651bd7e713306cec19290bf32113c3f31c290182f0a61802ea518172ba41a04906506edc18e30618c1f5ced94a8107e2adcb5ea4b047dc500192a06ad461cfd81afc7e4067d1ec01aa339fa019f876c3e40e132c069806e1f884b81b36064902e8bf04dcfbb72fea6c106100b9732041f41828065a83882f59f818f20712a95303b0068d1eb07d1c83fa9042412b063d72b651a040064941a3b1b312908fc41b31063fc1af70b57bf2f71323e9069f894fb0b700fb81a3a1281b2581b7e067a818fc063e818f8063d89a81b2c06ca81b283e43e23aa36012e0bb12f106ac1945b831711be2757ee0e76f0478133132524274062e93d837194e014310fe00fb01a381265018f406c98ce019e8063e01b2a3e03e212c0b9089f86c018f606ca0ea04b418c5b0c62e2a20019213eb06c94cc5c842e4f0a20600dcb838041b01f9863200ba434053ce16e90e810ba6438044b09d1d6e90e8100ba730045dd89589c9f4888190a9089ce8ddfc226a1f51f42a9062c4006bf8ca81bc02d948812370dcb528057f81c01bc0629068b49063ac1afd37b2b137d122063b41aff 0x146d069954ec1bee068fc1a6f30032e50c127b1fa2ac0eba75805a32670cd5e1f722e3ad011c0de9e8819ac061b9f883718ca0122cba6c91b05b631c90b040298c4010eba31804006ab01a6053a1d0c01a645a8211981a3e534424068e94a81a3c532069981c263b60ba731804533937377d7bb00ca9430597250e8112387dc65a047ccca8bec0068dc1a3b5350d87218050a94a01a3e5a20c87218050fd1941a3352352b06ef81a2f068fc1bff3a70db72180436dcc60175020b8036e996010f0466776edba90904bfc1a23731087521805d6e8ca810f1b7c943a06df24ca8106685cdc0610e81a2c4fe068d8bcc2cfaebe5ac100a63220403fb2d410dba328043b2ea201bac943a04197a21a940a05cbc91c006fe10381a24068a1488fe13d81a2c570434004210307fb2a52410f727a2be00ecba007fb10424172a7263f0bac932a06e9b106c10dba218040298840121a530a05886502c1ba5c43b041ba80dba5280438c0067fd58d09c1a217e50a93e72b3002069c80069bc2007984f1542406d901b2a065e819320e808b8419fc730560069900064dd442306d8c19313802e50d0125206ca1fc01a207bc06abda7f406891de0fc03b4ce01a6c1e47ee13a0e63281633fa382ac1b8183606c982b44063a0800b953005ee429cef4b07e061b5cee90a8100193340ffc1b257ed067f5ee41aac))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x136b76fa52c41b0436194a01661d8eca6a06dbb2968167b7fada81060d03b594a0165dc93a040071e41b2106aec1ab906ac57f5385c1b66235eb08cdcca59ddeec04be06ae17f13801aba630070e41aaa06ab81ab206ad01ab62b03e42373067ba67663eba9c43b06ea750ec1ba9f43b048b4727847d00ecb9304f012e42df6ea50241fba9409049227cba9409051e03b2e9a01272210390f4b067bce9ea532c2c106ae004b30b106abd894ee48b0a941c2e069fd9bd884c841aa557b3f506ab57c52d41aa306aa41aab220ba6c43b06e9bd0ec126e07d060952ac03721c0116a52d02c11fffecb409049a6cb43a04623943537f0c0624069f01aa47a80a51ff6641fe110d03fb61e0137d7f706abea72d0e81001a7b56b06a843618ca010d86218061b2d0e8186cb32a0419e7771001c6a0a206fd01ae6069e15b91801a74564069d95b01a7a57406ffc1a70069f01aa0074071dc1c3e071801881843a1c86010f87218051f11a1090eb9598032e4cc160ffc7b921e200edba104fa0369c86010da731804c00ec9450419e3070779775a7b932a04c10025500c10ecba7804301dd41a6f06e06d06f07007107207306fe81d04d8006dc81c3e076066b91c81a725b647a069a14e01a01a3206fd402614dc1068f41a73fecb90907b2fe5ac1fecb949047e0afc7f08a87e8047306ad41a6d5b146f 0x14f43a7074a1bf01cb737b0097323041ce306fa819290649d9dc197706cfd1850bc1b33068e41a3727142956b47d86c943a0436dcca010b00fc0c6d82b598d2fc39899403b2e481120004cd0942993fd28d4be1f250a81db9ea4b043fb61601ecbfa9b04fc0036e14810ecb72805cae5068136a009410504cd49840064801b3006db99a81a3a67a0729c19e8379060801ab8073881b8faca068b15801a2e5aa6b0068a81ce62236f84c8e834f64f200edb91041ba1001b6c668068a01b01ce43e92210729419e66ae073808068a94f818fe06cb81a386783777fe06ad9bd9123800cba1305cac307006cf61b2e4e81060e02841f92c00073841a435c8420100d7324041a3367300d7634041b6666206888f8c7ec1c7f06781aa01cba0087424041a23537288c52bc1a25063c59d41b3500ecb96072e7e92c106de418833a5065b5d67d0614a957dedfcb6a041d80007532405af9d7724e810ed8758043fb5d6013fd003e18e019f80e4441b2c0a9ec9fa4b06dbb24e8187ec93a0597b24e8100feb6404f0fe652805ad01960378003c41a21637665661071b8196d33c1ba1f17a100fec430403fb1141067942ec03fb2dc133d6ac00fcb440419bd5bd06c8403b2e08116700cb94106e9790ec136400cba910403fae1016606646a20bb06180ca5042810bc6e7a62c41b051892a03fa1d6016a7) (cond (Nat.blt j 18) 0x16e95ad069dc3b41ba167b075f969569c4ac032a4cc121775a932a05d6e4ca814c1aee1370c1ae4062e818bc731c90b04d90cd15e498c4fc01a42e74764ee4ea181c0ebc5ad0e43b2dd601fecba9904006df5b855fc1b7566b6f13f14e506ddd9b54f54fc1a6f0e506dcd98cd9401d4848106d98338187a06ba04ec4f0898ac48c92b0b8d1c93a85a50ec369cca0112f001cee17e06dd19a94f01b7a6be071901a6c0e206dc99a01b7675c943a07fb250241063c0025900c120af885d9028100a97220538d8cc369d4a0116ba75c43b043b29ca01001ca506ee4186f073fc60b9721940b0485d4c281009752505b90361d4a01001ca0073e81cef3b3687c59f9ad95574061a99734073f0f8470e80ed8708043b61ca0107506389190186673012912a00fb945041f4fcc372a5a0106999183eea506417f56fb27c2ba4e9015b05a81cf46b04c1be2064d14981ce700c9635054fd06bd3c03b6e1013f8241b7c13646e0ecb858041fc3a54ef2ea506412e185b932a044e1b9cdc9f9cea5099ca94c6811dfbae9724ec10a2160a6c932a0402994801005801cea66e6a66b4072f46073b04b03bc9814f11a0a94a98aedc88f983d8eba6a053a48f8ac81a3b7e92ae6ef004f81f02e5fa09fec9419040071b04f01ce66ac072e40258c8c13ab0ec93280403fb2541064851f43724ca0106ec01922 (cond (Nat.blt j 19) 0x1ba5c91b06e93246c13f606180ca9042814ac017d01b2806af81ae032f06db17d8f9818f206da03fb65a011cdb8dd818330d8743804361d4e011677f706cf42c763ae8e8106cf8360c820173126e062a4c9d0428106ea000e35755b7163017b01b605a64bc06ae01b661418ea100294c841069b5fe4ef7b6e442413655b4572160017a479c1aff06cf5694ca81b3b06ad41b6346c5290709d4ac36194e01063981da81e31ce946d14906c8db01d30feb54090403ae95411032d94e0100a652304d84df0cfd5a802d6f44d0c984e5dc41b310a3001af81e0063801b385b4bac653a0463ec074b5dd484a01d1fbfb2442417b0001d2f5bf1bd06bd41b375e106ca41b3106aac1b394624ff06cd45940254c94176a009543704c816dc537a1aacba540905f074a36bb25a810da643804006cad3d41af72e906284006ca01af44e2061e87b00073946d41ba706eb41bb1074fdc95de41d34074c81aa36f56a73f807b0f95b907f0d763280401d8848106ddc18e1217630a041d7c009630104706cbfb27d0ec15780dc9628075fb25a8122f06100d8722046a1bcc3fb5ca010f84ac001cbb06dfd9d41d356fb074a01c4fed3bc1a790ef06dbc1d2a3ee07506e9dbad6bc20fe2f04635d2cdbc4fdc0072e96b01c41cc1d293ed07406df99d01d346fa0749c1c0fe93b8371cca0106dfd9d559559c1ba5 0x1322463008f99801d64067e01ced4cff57d019f6075f81b6c068a98a9b4eb62200dba960580688ce815cc50bf45046d101b2b72f06cd41b33875dc4b076a7b12c15214f2008e81a7006ec81c7e77e3f44f333343e6c1bf243d1cb060e08bc063b06dcc1ab9239625074fc19f156f3419f3073a0e3f85fd067fc1a6f06ec421d50a0107543080401d509013bf87da65a041bed0dc9dde4cb9643872a651a045060c88a4023300eda65041baa070abfb10c2414b7663da6ec4b041a7c87d652a050c90018c01d34067a01cbd0cfb41d6e06cf0643906c887018bd2e82bc1d330679c1cbc00dcb6504fac1d6c06ce8369c8201438007320206e9f10ec143406eb76e7f12c1018a47edbfc9b041b680eda728043b6ea201670a7dc43a056f4a9802b45e64f24f4edafc9b041b6357b66b013841930164001b3540a801839062ed406eec00718818a4062c0da1d819e19d190b35a84f2176001b355ff06ddd884fc418fd06dccd4cde8e896ecd806814941b71077a81b6747a561076fc186526611406f8c1bed06177254842413bbbac953a04006cc97f01b705b833d17d06dd17f8fb818fa29037737f0618898c1b6e0779c1b6447753e06dc879c916d5e287dba3a057d41ba90c1871a54b90b05f06ce0edc05f906dc57ecdf0183f26006b9418610dba438041b6a06db81bb20608145343b55ea))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1076b41a6163b295e419f7072b4032a59c1398e01de606ed1fd81abc47c064f8196206ce81b62062903b698e01078881aab0076530041cec6ee0ba7538041e67a75dc4b041aee0eda73805ce994a81001da5068e58cc25711c94c027e6fe06e881da4068e01d2d073068d81a6c06fd96c95b9a881da6069d1cf9ef81ca45670738819fe06f901aa8063b01cea064d818f4951a40b045a5e8e5b294e81b7ca53a04dd01cb532807c06895cae5468101be41a65079067a4036ea4c1071f99f01a6e019e5da41cbf078ec1ae3075ec1cbb06cfc1d7d068c58a4be81d2606c43662d6ff0698c1aad06fbc03b6e941071e8ee41ca6069a819f267a068b1ee14bd136f2f747a077101c81c29f714e81532c40b040675070ac1d79068b41d220684320699d9dc1a29627068fc1a61075ddcaa54681475101c6547102c100c4105041cbc061b80671075d41a29073f81910b81a35ba6dc4b05b069d0186c001ba566f075cc1a27417fcbc01dad06dedef4ed9885bb41b71068e41a3b06a8c1be5077d403290c01071901b6406d801aee00dca35052f1addacc1c710764308041a6000c4305059b58dd4e6ea7712c153a0edb85805eb419cbb14812843a1cca0133f5e04ac064b92957a019c1bf04aaed9fc4b0698b706c106ac29f650e811230627c3b694a01ba6d94b0548297650e81463ba5dc4b041bf7 0x44b002ed2019a906c95bc41b7d0ed8738040361cd010688c5a8c9363b2da8106bea0ed94a810fd327540a043a819e8cba91090400daf0009af402e46e6078901dea075cc1afa06ac01bf2069f81a7c0b9060d19e928dd073b83841d7700ca9600454b9065fc1b7706dfc36e98e01078fc1cfc06aa1f074a82f41ea642506cb97e018c369d4e014e3cba75490406e1077941a79075b82d11f9cfc1be3603a81b33061a41ce9069d42f19dc1dff06fb4182f0778c288d81f8c18257ed060841b7b17a06e9c4b01d23060cdec41cb706ed41bb35303a8db9ec4b052c81d24eb9fc4b054bd9af2ea486411c28840fed9880478c3c5d76a4a811f85600659006bb481ce3077e41be707c33a7ff076f41dbf069cc1d680ae478069bdfec1ba1073f5eac1badba9fc4b041cb0060b1ef01b740b573006ed96e0716b1bf20a2cc53e06c9018681fa427edfba6a0406b8076e81dbc069c01d650ab4753c1ce0069b01e4cddfe01b7e073e9ea01baa072b81df606f90182a7fc1717ba06dc9ff9cd81bba0e10b366c72e06ed01cba3f900eda84043b690e01da9fc4b07b6ff12c11651641b90ed8658040369904165db43a061b6d0e81061b019b6758632a07b5bf12c1a6db43a072e9042415301ec0fda65804eb40076b81a6263c077a01bb67282d5e819f8401cae069f9ab0248a06e80ca4185fb80727) (cond (Nat.blt j 23) 0x107033306f8c46fb076b47ec1afb6a3076bd1e81c71067d41a3f72f0699cdb01b3300cb9130419643b66f206a99ed019ecb64c91b04186357057562906c85cbc1a677354b6065d52f93c1c941eab52707bc41b7706d8c1b79067b54b8e90e8c006b73206d06f801db700d8732041907a070fed73807b7f2e28163106bf5cc7fb6ea6410c1a604eb720fcba919054b4196f001bba07a914801d6672606f891c41de162800ca5cac1bb907a8d3fcf07a981bf7066e41be733072d0087535040361d5010d853280452f21a553f061c0372246d62efeba649053dc3065ac03241a306ed01e7e4fa2b345ed92a419be065a939032e98e0101d7dc901c3a32206ec81e7c4f8074d8bc06f08e9bd86f4e9e16e9ce817bb567061ac19650d76438041c2eba6c94b07fb2a464185ba63a075fb29a8106ec0060bec1b7b581da206ead01b4441e750780758c1d3912d07afc5b9aa478c1ae325ecdeb5ebce1365a0066d41d508201066d81b6806d898f1bf9185bd8644a06ca836d94e010769bb6d906410c4c419f8067e9183b642a044ac0311ec19280f812a00bd4a8ffb2e4641132063f802f306e8c1e6d4e9087801d2f2bf0668d19802f2341dab066a8a8ca845dc6d83b2e0e01067b4196f00b983204c9d44281065ec48c06f006df81e6806b1207a67a2129573066a98c10d5ba824ad06bc18b018f8 (cond (Nat.blt j 24) 0x402dd8dc172f4b46bb522070841ded4b876d73d07bad59c1db53785783795b607bb8025d4d41732940b052074f41c2dedb94090469c6c56c9dc818204f3533066c9e0ecb638047b0be988549a9d2e46c11a1002a01e2e36b44379c733077948cc1b336bb23c0778c1b3572763d06fec1de74b2767737078d41ee556137c065fc19f91a4078181b773b5fb2da817fc06ff1fb81a24073072181c3837200298da41bf969cc41de323106cc5ae4f00fed84043fa1ce01076fc1b317236396ad2380778dcdc1e356ab4ae763078a1ccc1ee153d1491c19f5064fc197bedb9419041b72073d81cdfe096be068801bf87ea0c1bc1ba176d8e81070ccdb407663640a155cb01dbc06cb81e2500d97320419f106dbc1dbd22b06cadc8494a66ad00da7320418fa06fc9ac81dbe4a973e6fe6346a800db73204197506e32fba5c94b05cc01e2e6a400dc732041937073bdcca442c1066888bc8c41eb8534061c1ced90a8136506eec1c2b7615ee7213a606fcc02994c0100cedcf41d81e01c71071cc1beb31c8c1db522306c8daac1db74a273707bdc1c7963306abc1b3b069bc1b2b7bd293e9becefdcfdce419f54e072f069c4b065fd7fdbf4186d4e8a64c91b069cb246c1a74c91b046846664edaf96b0437190e0113200c641305907242c106ce85a4cf01c2207080da82c819260b3067c0073506e 0x44a2dd7252c10db753804007381ea8ea01cbe07be03941e5dc01e2227006dc01e2006dc9d901b99e9bb8534606988fdc1bb452e6e6567065801a419ec6f827927b062e81e2d63900a973205dacfc01a81b6d3af00a6532041c74001cbd7a73a5072ec1ef50e2079a01c2507676d077fc9b41b6d077f41b6f76106b6776eb0db743804900b7641041a3d3f206ebd4a5b85588193b0640679c70db6438041ee4681d5db8ecc1c2e066d8199cee50a811ff1ba06ffc1bf7062d41901aa37a56290a8632071bf5d7a52c100dba6604fa29b5d4e81063001cb50ba37d06e765077dc9941b650948daec1c2d6ed077e5391de41ab70aa3ed066c400b9079b81eec37c06d764077d89901b64077d01b6673806266e6e273a4bf6e6070b1bb01df84e377876848c0db7308049071a41c670bb101a353ea0a4581ba70a37ff3c2a09b419a9066941b6b068dddfe9d6e52c11f907762e73a642a04037877a0b5069760077c01b62734799a9cd92ec1c28077c89801b606e8077d12fddd1d90182a06099f99332736676c17b6904241edba419041aa073a57873a650a041b3b00dd1dd82c41c2406573c077b88f01b3c6e4077c12eddc01826323362768060b81dec06cf9cc1a666068b019e2067a1de15d98900072a41e650b007a8cdcc191cec1ded23b06cedb8d9264077ac1b3d72f6656b926176dce81))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x15292acb7c963a041afb57e079f01cad06bbd8c0462e678069bc1c7d00875340418e8009410305f841bed566278061e407be0f9141af857b078fd4ca442c1b7c953a041b3e7a222c43b063f018e206dc01be8060d9ef96f81cbe962a41b044c018e500ee01cee073c01f287ba0f50a97a0078c81e302a006e881ba077407e6aa6fe55d594f81a726f642757706f91eb084265ba4286731def023bf401ca63d1ac1a74067d99a407b9073bc3d01ced07b9cedc2a1dfc1e3127f06dfc1e2f06e85dcc1f5aa5bf54715069c54f5bd55d9eac75b96723f34250fdb7380457bafdba90905906a42c14247242a52a7063981941ca03bc0771e91f7b74c91b040073a01f227b4073a83bcec828dde81e2c27a06de975386f05717a6090810881e2a06df1db81e1a91be0f401a6c42106ef81c6207cb01bea063b01a6e12f24a001ce97b33b10739c1f210ee0a2779078ac9e41b79078a41b7b76d0776a36f73963c1a6b42006ef54ddbbd5c1c84a88a9018e30fed83804036e0c8177b070fc1f295a507dbc1bf5067cc1d792cffc31e80e906785ecd7b81be75f3069ac1bfd196b036dd4a01001ce307bf41ce50ea3ad07e7750789c9d41b75494cdbac93fd078941b7776907367f6f328b0699cff01bb96fd27e2a0062fc1a6507cec1c3d07c9c1a6b009631104024c40c15b511ebc1be306fac1a67 0x4192769b541ee23630607050668c899e2b82b37cafa0a98c6816b437500dba6404013d42213f06cf9207afc1f66065881d34077f81d26074901d223e96a806280183632c071c036d94a01065fdfa76fb25a812b32b900182113a074d41a0ffc4f15d81f01801cfd06ced0e16f81ebc06bfdf0798db9456a706484021d4c0100b8531041b210658ed7250e816d4cc1c81fb62686a206ac0ce8a06080193c074801cfe073f0187a060c0c98197a7e464abc07fd064074c4fec4e01e3f06bec1e1c073e4b9c1b375ba07ae108d9803d802194cc107fa81afe00d865404f81862352f06f741fb307ebc9958f41aad09ff41939073f41cfb073e41877060b4c8c19777e158ab001337fa0611353f806cd16ddfb08079eccc0032a51c1073ec500a943604193c47c066a03e1cca014767fd1f67257bd2003fb25c106da18841bbc6e66af004b84bdfd44c0fc81ea607eb41b2f5b27e7079f81b3900dca80040372e08115ef5ee5efc1b654ae5346e307385a876e790ec1da9e43b057f0197172a931a047bc01287ef07e9c8e41b290dcb8280402ea08815aa07aa06b65c43b04cc0196882a931a040361c9010d821080407e8123072f81cbc072e85fcdb003f251411e2d8ec96a04cf04cfb7f25a81135325003fcb069901c2206fb9f99ea89f518c192801f8c3f81cf7281ae178032dd141072f818be) (cond (Nat.blt j 28) 0x10611ed06be41be7066a41e6d06ff41c3d061ac0061a068c1ce64660af33200cb7550419cd074cedf194e810a098193e06e8188c183807c841f2c060b01be8077d02ac1a3e3c1d2e074a01af6078d2df2a568107d841c6f00ca913050a418e60b906ab01d6c075a8196c16a067808acb0628bb17e52c11fc7220608edfb14e814418e60feb7280436dc8201301866428edbf96b049843ae9ca0187eba5a05ca9502810fb00183b0a21765b0325064bc1b755f8079f5bfd8060f45cc1aa3b7ca43a053341820077a2dcf246c1101ae14194b246c10718821cc42013f23fc077dc187900183607d17143407bc41e78068c01adff01eae2fc06ff1be8c80192a06dc17cc182863a066c843fb078c81d3e6f5061e0187414fc5fd83b6dca010689418b9060edbb99821f6e96816f10f300183316c16e43107a7f907aacbe41bf9068b4bf56a10060d41cc1b6d0615f007af01d3f070075e41ba52b15681dc8dbcadcb246c10fdb7280436eafdba9490418364b4005a818217f163a37e63b00182e169075881d4be168cb060c02a41b41d2a06e06da17ad2b450cfcc197206b20de558d8c6502c1005941cd2ac193a06d99a07b9c1d38074d018ae2819a8db6e94b04af0b880065c01ab26af00a941504182f065b44a41d3500a9dab0da8016007ddc1b8182706d857912981d33065acdc81aff3ad (cond (Nat.blt j 29) 0x41d71073ad99dda7b5fe5ac13260ed7528041da975dc43a0418b00018a1076e43a11fc6e86f01f2a061941bbb0af07be4d9c1c677e577106fcc1921071fc1dbd342dcc82010a1b948a16dcca814b600b8731046118ec18704ff065d14ea9cf246c14ee079e419d3b5afd6c59805a00076d01db20b75438045859f18a18ac19e50b75328059f05941e2c1637a4006c818791b4477073dc3801bb3636061ad3e829c1f221c1f20060f41ef133f070fdef5da41db576f06fac1c770719c3b8187526006eb41839063f4187f263179066fd5c0353562709e8c1de9072a49e18819e81e2b002fc1dae066f95bc584306ce81a682775ff679163006c82f81dad066f55b8183b071d41a71076cc1e73075f5cd81faf06295e844fc9cc582df719681270069999dd7f458404731ae1b0060e41baf0a307bb4cec1c3b7b9765071cc1a6f06f9edf710e81439062881d7a0018730769c2e81dab1ac1ae06eb58c0186500ba752043b4cf02c42c81d6e065b880075434047b0196fb75c43b07f2dd4e410e4b75ca4b041d64075881d7a075c0037251413f1722066ac1833061bc0361d48137132513e06be8dc8adcaf40061ac2c8cd4506e958a01ef407c981ad1074dc44ea066dc19730639c31a3061b41c3f079bc1be9071ce1f294e8106af80061a41f24074d41971063ac1d75066b419b506e8d8981aaf 0x565657418a54a43e81b53e93341e6ec9fc4b0699710ec1076cc0063801df4127077d87e47ed2f81a193130db750804ea44e81bf9561659f018b107da0193f4a41be077bc1de539028422df298e811818a06ec3e31b03e432f1e12ff1bf75a910a040062f07dc48d2e953a6066c12841de2ec6f94b0418c713106fd59e018ad1bbdbaec6b041a246e8001ded1204b71123a347e077a41ffb062ec4d03e01db5066d418457a77682fa06bf41bbb726001dee4b60ff4f2077a01ffa062e81de0064f003299141478076e5e95dacbe019e106ee5db80062d87c41dea0fd077b0f3a047b076f81ff013107798507ac81f3f064d9e1270a0e43b6dd60106fbd9c818a707206bf41f018f30dbdd9e1d4aa46c17396e266076d1794ee0018b3077a41de70fa4b11ec30df51e01db912e0778edf2a528106f06be81e7b2be52c106a8c19a506a972dfe52c10ef076b019ac5f707ab1bfc1f39064c06bd80fdb75804036dd48106fa14c0853166b85a642a0616e90a811acdbaf94b0436e98a01061b298b246c13ae1ac17b3af0018a81e10778078c3bd2990381be252a00b8751042d59901f2807cc01f6407d801f2e061ad307bfc9068a4836d071b5fa5fadddc1de377d06fe41ca506dac1c750649c5d018a90628d8aaea7242c106ee81866064a866336346372a52dc86a42c11a516a6e7536535668)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x17217f700cb953054b96a41b6a5282a307da3b6e9024127f001a20068981b701a5005888d81f25063f419b9073bc1eff071e4032e94c10a0f01e2a069a01ce807dc8187c1418e02b3076d819fe36536b341a6a66f111c04d434360065321041d650f20019a6069a86841f3a06db00078b48c84f818f90a0e41e27073941f6f062f41a650ec9638041db2361367241a6666b061e0abc1a220f5173073a81efa07c83fb6e9241fedba190403fb6d41071841cef0708c19fd06bdc1f2707bb41df1065b6e53286c17763f2edbfa4b07adbe92c1067d81ba0074f01f320eb6528048fc196b42f3f00028cfccfd1fc000818ed77a0020a0f800c4c832dcca01001dfd1304e72242220708d5ac1c418c188590ecc4fdc1281290a1a01de506794a0c18eb076941a27334077a41de7063ecfc72dfe92c1062b8ce4fb4fb86e802200639c1ff54e512e0a0dc2201df306f060138374653070855a55a93f9dd02e1ed5dd81a2b72b36a3a906c9d6f9c911b41b6d2e67293720018e612d077e88847fc7077c9f1611250778819e23b012606e644f04dc1c205680606a3062e01eee6f477b10dfc1b7433175a632a042434076ec1db9079469062accd8fa8fac6dc0063904ac1df81fd1ff4e2744fc48c1de006780eb84901eec06ff9a841b04e85077c018b66f277937d06dc8cbff2ea524107d90fe52d02862 0x10fa00dc432041ba47e106e881a6606ae01f7e0b2b65d43b0597710e8100fdb64043f594a0100193707ea41f6b193981a6306995bd0c0669eeb725281b6dc94a041a3f00edb64041b7c0ed6538049ac1dff070d5ee40064c89ac9b47073901a72068d01fa41603e906089bbc1f662b9078f81ca406a801a3e069d818f8badc96a041da73ea2e8feda94904f850d41af006ef81be00a1801e7007898193677d07dc84a41e2047406ee299750ec106b9c03b69901932c40b051b51b8026526717307cd81f32064b8286e0a0c81d20073f01cfa078f01f30060d01a7a00dcb80059c998c307df41f397fb3e207cfc1821071e41d270669418f114642306be41af55aa3bc06cac1a37068d41a31078a41df3064d5082e7710e8106aa80170527064ac2831073e41f29073941f2f0a1ac1e39060c41a7767066107fd4183f073dc1f333cfbca00ca94104fc437250e0100cba4305ff04068a21f250e81068c41a2f077851d92d01e2347e47b00ecb940418ac4ee63201b16a0a1941e33073cc1d39079edee57e9ee968818fd3227fb4b2063856b96dc19a53f66f06783a2075bc485585588499cad4c681075801f6472407ae9af5cad906810f7013f859d8181ca007ca81922066f81cf407c901c7e1c1cf007c801d36079e028264283e2077f81a3e07d881bb00dc953804193111ed57d9ed818f92fe) (cond (Nat.blt j 33) 0x45b8182c87db65a056c8183b015d01eac1bd2b10ae081ac186443c074f0182f5b00a388183d060941bbe538060901cb8079881ec1bbc62766d060b57d4183e071981bb2064f01cac375778621064d0784407673007681cc419f816c27c0019752ae0ad1bc2b007aac1a81fe707f941fa97321a3620629badcb7a052a8186400ba722044881ca7559a8182a32c5f2064e419330739419f7522244075dc19a1079e5d802078fd8909cddd08f48f0187d0768c1f2577500ab41938073901fb4060d94b21fb2d68152c174061ec1c01dab0019700a82ab2a907f881fa417e06180193607ab0032e40c1070e4372d0e01070c81ce04fd075b018e26225f972b187148061e003719141241d7d00cb641041b01efe76e6f3060c019fe00da8182a3b44ad078dc0065a8288a94a8c1ea0233062f81fbc178060e8193007a981c2eb6dc43a041cbb067b41d675fd5f472672b631a0698f246c10c2078cd7e15ec99c1b37768769232001fa8060a8401d6e98e8106ab8990007b27e27c07ed45c41833064a41d615ee4fe87edb5a0594f246c1b5dc43a05f009e09e81fb116d060bc1f73393b81a6b07994196d0c192587dc43a041d3c06ce00276064f41faf6fa481f71313b01a6906fc4a805ac182d0798c196b0a3941de307ce41aa91fc069841aa323d3f44733ee462068dc196306b8df847074ec1b37 (cond (Nat.blt j 34) 0x418e83c372606da01866094cd4e000639c1eef101b6f4fd069d52840066ea1f2d0e81076fc1bf5018067e81ee407bb214aa46c106189cec42c1dbd06fcdcea172d0e81d8eb65a04ad005b87660eca6580419f700feca50617290e81ea6f94b04abf63a99681015071a0a07ae828ec07b881fb0062f81ce6066b81a3ea6cb94a05bddb881b39060dc183857473fba6f94b0418a4001ee75af48ba81af507194707adc1ebd07eb41a692b0069b41af70ac00cba4504ac32ebe52c13240ff07aac1971570068ccac845f409ac4183306cd45912d12d4a8403cd065c13a81b2a46e068c14912bfb6fe52c14ed2fd00d2c1af007ae01af22ac56d068c01926065b81c6000a9215041fa70699c2e53894853953a01b314e7060bc68801828260090a0b002028390080669c36ea160100606694036ea0810040668c182e00306688df40081fa9001d4c080060b4182e06f9c206b8c1aa907a9c1833015f0794907f80a073061b11901d64060dc03b6e8c1060cd9d01975072cc218183c539015e81eb22b50b46305fe1c1fbe201c4186a4620758818355b6060a81a34331060ac1be46b0076410804029904c12235b35b57a2060f994ea46c1065fc007ab82c0acd5d86fd7dc1b44061990f81d3e060c4182e065c01cae064d8193e060981cba62319cc81da2067e98b035b20609c1be053a1e3733078 0x10a6b4bb4da54812b01ba51f41f206ddc8d14ec8c13f0007926107a07376107ca803aa50c106484e061936e7a52c10678819a600eb943041d6b068cc0372c541067c01bbe0ec8758041b7f069b4400ec94104292608283642d07290197c06cd15a81a680768929c18e6001ebf0ba1ec071ed4bdc894cc197b6fe56907bac19234a5001ac1c81af407281690183f07c896ac3b250e0163c941a0528c28640763108052e15a108c18e1075f54e41b2f531940b054ca502c10a0cc79969c1c756fc01cd1d941c7007d981b3e060ec282e073e8006c07c8419eb5e93f406cc41aa306cbcba81ef707bc4309ea16dc1a275b5318c1cb818f1017a01acc8c394ba9c13a066b16ad1ed0f01a6e2bc43d2ed001eff5e706a068181b2d07bd41ef706a84fc81b2f1c1bc1c01c230d864380430e32e83f3feca4190419a95a81300708d491db93b01a790019c1efc067997902920069f83101b01c200c8643804192507ac41b29071e5b06180192707bac1fe106a84fb81af306cade896c41a21496bc662a73d53672953b06dac5061a40065067901b2807bc01ef206a8028fe06ca81b300a0981b263fd0619c1c2a069e0192406ba019a62a36257a14a4454e8006407bdc1ef90678d7841b27071dd90a3f41a7b060f8192507ba41fbf069fc021d0d0106888fac1af006ca01eae49dfd6b819fe5ac62773a))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x4fa006ad6a2004b9fe001297ee001aac061f8006aac3f2ea201001aa9675001aa80619400fe3eb003f8372a5e01006f1ce00124062c4012366300488ef801216e7004812a0007ed01822001fb30b6001fb237b006cdc9800fb0629400fa674003e436e90a01003dd98402bc4f500aedbd402ba27d00ae50ac02b86f000adc1926003a0187500ad41925003b05ec066a57d019a58d400e90640199c9d000e857e00e81af000bd00ed9840400e400ba9470400e27610038418ac001a3e00fa84504007dc81f4007dcc02990d01001f7300a54340402a0730009fddfc027e7ac002d9ee400ad00a97140400ac00a96140400a684025504c100297f5b50029f200431030400ab62a0ac07be06076817d81a2672a064c9dc1dbc03721c8106ed56848913ac1cb377806ee403650a96280aa07cc81b7c07bd828f00a2f55983698ca01072c48881bb31be52f47a00ec947041efc0c03b72c41075ed7c41a2172576b064b400689829989029c283a7e353c5755f75e7329166004e42901f81a250a507c071941b3f06c9db07cd41870079fcd1fd2ce3c03ae5041064b01bea072c829b6067b803b6d0c10dc832804186f46dc8e943a075faa5a811c28347bd5af00cb945041db356a07bec1b3f4c286106dc4dbc436352500ed943050c9d7650a815391f607294033507c07cb0283e06db84e802a505c1 (cond (Nat.blt j 37) 0x10ac068f41b21066981eb307aec5b0f0a1e41ea3532b40b042c21b2d4e815696ae00283c071e04e82ae632c071801c360a0801ca6143a019c1ac1afe068e8307aa01ea00a1b81b2e077c81878061dc1cbe32d076f01ce208282e0a0b0183106cf01ab816200183e06280186206abc006506bf01ffe0a5982adb844d01a8282e304dd78d289976e4e81541fb70a08c1ce9780076f828380aa12756400eb9470428291240a58c2a03a42d42b03a1af8190f1bd2be0650c1cb926b09a94b90b63512812a06d001af831367d06c001dad07fe41dbb326076d4206bdcc2c48d00a6941ef1181ffb072edfa819ec06fc42d57a17a400770fe6a25ba0d1859a41c7c36126c061841ca80ab32052b67b064e001aa274006a8d8c01a252a00dbd69804603f9011841a3401180d80043f06a9801a406b94043d06ba0043c06bcc017906bf001a02ec005f01970005f11a8017b43d005f21f6e9281005e81b67005e2ea7252c1005ddd76e8e81005d18e0033a072dc0172ba9c41b040170a94b41b04016dfedb9490406ea67901ba5af0016a7e8005a489c06e6079a00165079b40166079d00165079d40164079e006e107aec0161fedb9190406be3eb01af4f80013e062b8013d3b101ae95f8013b56f004e95cc013907ccc013807d8006b553a004d9884013507ffc06b24f5004c93a80132fba9109040130 0x41c29070941cb10f20a1e41e6f46d066e83b418c0298c8c146f07fc020666a96725a50770a0e019f20030e4072c41caf0a1dd1ac1a550bc00a941404eb01e6c0a1e02b84d5b819bc2a41ca6070901bbc067c018f10a0d81c7223807de19ac04c4d04801f690ff06d8c2b01a6f062b41ca5141c25072b418e20a1dc1bf386cb94a043b020638c1e6a067b82834072a9df01bfc06b90013207d9c287506fc41b610fe0fd0aa069b44f41aeb06bbddedaf428330a28419ed079a42daa472c2c1068e038403c4c01f6506cfc3f03ec2a01a6b062a41ca112f13b062a01c7f0719c2875125282831072dc19eb33e062f896bb201ded0760b8062d81f6b13806bb45dc40a3bc02e440c1078c98ca442c16be6bc0039a18f2c6c1864cb1b05ae4c9904281002e01cec67a5725fe1684018ab0a0e000a0a4cd8286d072bc3f41ea90a1dc1f37077ec3077941ceb2c28370a0d4183a06d941ae116b00297e101ea807cd82077b01c7c07706ec01a2e0b700286a532c6c1068b02d400a5ec3e428690f00ef0b3081a82b018aa07cfd5b55c81f7106ec4193b0628819a607fdc00b20a5e83bc3b81c6c07ad04841c3a077985b41de8066941c78070f82901cc1ebc079995b019a76b14040a1e83001c71120070e41c6b1330a0fc1c7b32f0779419a45a21029790779c1c77070f428c1d01cc1c81c41e650b0)) (cond (Nat.blt j 39) 0x43f43fc4812fb2e9906411227610adac19776b012f0b0066fc1fcbe429ff16f0b10034c1b2a002401afd00307e800203c80205c00382d40342d40301b7f00b0a9e80282a7b00a0af00a0ac00a0ae8002c2c00281ba800907bc40202a760080b900713a00613800513600413a00316e002136001cea3428a80a2981dec161070c81c300ac2ee072c04a475bd0a1c050fed6580430a6cc3e44f03d03941ea5d6eca4a052941a28071b9aa0010494a0a2941c2f077a44d8394390306a9c18fa0090a2901c2e0d3b8490287e161077a01e81a7a0e4063e61b2e92810070a1f01baa0a2884f428a000ca9400458028c2941de509bcc1aa710286907295ec49ac1bff070959f838400738850a1f8b9828a000ba645041de36b863b0bd0be1341300a5e400c287e137072982b220e307788594287806e984f42804bbb63e5ac167e072bc19ff079ec3a818f40f24c0071e83e818858c59859100f10b51e907fa82f03a41cb800a9514042873009610304025c40c100951030429be2028a413407d0bb077b81e24077c835d842010a6d4ec051031270a60b606cf4361c4201677623072b81cfc6b50629c19f63e6077e81dea06907f004c43ad6941885ec013006a06be01845e800a6c42dc4bd2f5aac4a81a41df7060368b9e941a045c45c81afa6740171429a11260af0e60be0b113843a0729c1cb3 (cond (Nat.blt j 40) 0x401120698400dc66d003701e640020a3ec00a97125480aa07529d4cf06e0740a50a651a0a9c070a8a829360a4d01aed071a819a6a7cb43a049c819e9069c019ba066ec1a6f37a067bc19ed06bc61f72968187eb65a06972d0e81653b91b05b9000900a44c90a9a81a31066c069819ae06af41aec0051b3005501fa200707900dc852040181a81b6b0060ada80241ac1cb50081e00090646ee0081720081a0008681e26007078c401c6c001c1b01f6d00606b0a4d80141a81f29004741b3200306807fd400c5b00085b000c201c30b07d8c0401ac3c05dc1e361711d2bc20a6a81aad079981aaf17b0a7b1ef4006c3c1a4d783bc5f0788ee4029cc4c10c5e57e8caa442815f813a00199b7b9ba3c91b041eed138014299552065064078c05ac3a85c41fae12f13437e1ba079e86f019ec5ee5e90a5e85d56d6e97106c132a510a041ee20055955018839c5b828390a8a42b62084b04c41dc6e419a15e601006006155d0a8a03985905b53981d301b006aa8efc3a12972e9486411ab00a5320045bc1cb67b10a78028ec07b981aa3070984c59fddfca900085940081e2a0143506c6b01fe112f13a07afc1ee3082b251a50781267ae16c069f5ea92801fc5882b3c4a40126d63114ca3d768d506ac1fe013912e07b801ebe5bf62ccba6219040299080116722f0a2e82f84ecdb45909b03b41ee0 0x100308e063067e400c70a8067e800c5101a3f0040de067dc01018019419f30041c19e90040b56390040b3301a3b00707f06dd801c1801eff006062078f8018f429f2d4e810054c19eb))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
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
