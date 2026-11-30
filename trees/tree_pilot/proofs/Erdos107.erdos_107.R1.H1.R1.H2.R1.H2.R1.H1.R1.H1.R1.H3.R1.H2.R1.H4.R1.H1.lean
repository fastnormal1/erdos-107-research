import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,false)],[(2749,true)],[(837,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4007500dcb850401120040680041800c70024000690e000dba8404006700dba8104006a00cba8104007200eb98404007006100db98404006e06400cb98404010032a61010000000fc100ba9840400af00dba740400ad00dba7204064032e1dc10039003a61d410038803a61cc10038003261d41002f803261cc100284036e9981001fc036e990101a00ba96304010036e19c10000002fc100db86504010032e19c10000002bc100cb8630404803e6194101000e9865040380326194100c00c986104028600b9865040280325d941008000006f0402e5d941002880321d841002801ec0261d941001f81e40261d8c101c00dba5404068036e9481001cc0261d541001e402dd9401001dc029d9501001d4029d9401001cc025d9401001c4021d94010019c0261d141001a8021d91c1001a0021d914100198021d90c100400dba3404000000cf04036e8c8101a009873504074021d8cc101e00765360407001d94d0101a00765320406c02d50d0101900a54340405c02950c0101500854340404c01d50d0101100754300403c01950c0100000007c1009872504010021d89c100000003c10087623040000002f0401d9498100000037c1005431204048028c8481010009321004038018c848100c006321004028014c8501008005321204018010c84010040032102040000008f0400001fc1 0x42a550e01009942e150e010098c2a150e010098435d50e01008fc2dd50e01008f429d50e01008ec21d50e01008e48d81d950e01007c436e9ca01007bc36e98a01007b436e94a01004a02a594a01008b02dd94a01008a829d94a010079436e90a01005fc2e5d0a01003f82a590a01006fc36e9c601006f436e94601003e02a594601007f035d94601007e82dd94601007e029d94601003c02a590601006c436e8c601003b02a58c601007c01d94c601007c42950c601007bc1d50c6010069c36e88601005882e588601003802a588601007901d948601007e02a4c8601007d82a0c8601007d02dcc8601007c829cc8601007c0298c8601007b8218c8601007b01d8c8601007a82d4c8601007a0294c860100798214c8601007901d4c8601007886bc150c86010059c36e9c201002882a5942010058c36e8c201006901d94c201006942950c2010068c1d50c201001e02a588201005f01d948201005e81d944201005ec150c4201006b02cc84201006a828c84201006a024c842010069820c84201006901cc842010068818c842010068014c8420100400fedc5040000005f0403fb7041004800372e981003f80372e8c100700edc910403c03fae5410018403f6e54101f16e00edb950402403b2e5c101d00ecb9504007900fdb8504007716600edb85040093001d058c03b6e0c1001dc03b2e141) (cond (Nat.blt j 3) 0x40234edc921904027c3abedb9219040271cba921904022eedc8219040368e987219040366c987219040234ed9621904023aed862190402e6f9862190402e4e9862190402e2c98621904033f33a98762190402be986521904033698742190402ba98642190401f6edc96090402b8fe976090402b6ec97609040331ec8760904032f32ae98760904032d328c9876090401eaedc9409040232361edb94090402a8e9864090402a6c9864090403232fe98764090400efe9654090400ed2a098654090401bcedc9209040224333edb920904027ae986209040278c9862090402f52f0987620904032bedb42090402ec98742090402709864209040165e94320904016398432090401a8edc910904026898631090402e0987210904026498621090400af654210904027f0fdba7804027d0fdba6804027b0fdba580402790dba7580402770dba6580402b80dc76580402b60db76580402b40da765804026f0fdba4804026d0dba74804026b0dba6480402690fdba380402670dba7380402650dba6380402630dba5380401f90b985380401af0a9853804017a0a9653804027e0d7653804027c0b7653804027a0a765380402350dba4380401eb0b9843804016e0a964380402750dc54380402730db54380402710cb543804026f0da543804026d0ca543804026b0ba54380402690b95438040267 (cond (Nat.blt j 4) 0x7261d8e4100fb92f7b6e14e41011fbe61d4e41011f3a61d4e41011eb261d4e41011e3b261ca4100cebb7258a4100ce3b7218a4100f812bfb6e18a4100ddb2ea18a4100fd3f2618a41012a7b6dd8a4100fcbfa5d8a4100fc3b25d8a41011afb21d8a41011a5193a61d8a410119d18b261d8a4101183a61d4a4100c8bb7250a4100da91e7b6e50a4100bfbb7210a4100e991d7b6e10a41010dba61d0a41010d3261d0a41011bfb6d90a4100c83b6590a4100c9bb6190a4100dff2e190a4100ec3e6190a4100ebba6190a4100eb326190a41010a509261d90a4100bebb6150a410108261d50a41007c7f9950a41007bfb1950a41007b7a5950a41007acdfa61950a4100aebb724ca4100c890c7b6e4ca4100d810bfb6e0ca4100fc3a61cca4100fbb261cca4100af3b658ca4100dc3a618ca4100dbb2618ca4100facf9a61d8ca4100f9261d4ca4100da26194ca41008f72e90ca41008effa50ca41008e7b250ca41008dfb210ca41008d7a610ca41008cf2610ca41008c7a5d0ca41008bf25d0ca41008b4ec261d0ca41008aff990ca41008a7f190ca410089fb190ca4100897e590ca410088fa590ca41008872590ca41007fcca26190ca4100e94e83a61d864100ab0eefb6e5064100ee7b6d90641005b4c826195064100a98ed7b6e4c64100decdda61d8c64100dd261d4c64100be26190c641 0x56b21e4c8681017a1d64c868101799964c8681012a0c6a582810129886a582810169d68a1da502c10149a196502c1015fa1ca502c10148a18a502c1015fd5ea1da482c1013fa192482c1013f2186482c1013ea18a442c1015ca1e484281015e085d94281011d3fb2ea241012e96a7fb6e1a41012f7fb2e1a41012ed0b3b72e1a41011b3b2ea1a41010a3b729da41013abfb25da41013a1093b725da410158ffb21da4101585083b721da4100346000ba87304053d4a6575edb876904053b536fe98769040539534424ed98769040537532fc98769040535530ec9876904043e3f2edcb95904047f3f0edcb8590403eeedcb75904047b3ecedcb8490403eaedc96490403e8edc864904047053fedb864904053dedb76490404a6fe976490404a4ec976490404fffe876490404fdec876490404fb4f6f9876490404f94f4e9876490404f74f2c9876490403b4edc95490403fc52bedb95490403b0edc8549040438527edb85490403e0ed875490404e6f9875490404e4e9875490404e2c9875490402b3fec65490402b13a2edc65490402af4f9edb65490402adecb65490402abcba65490402a9fe965490402a7ec965490402a5ec865490402a3436f9865490402a1434e98654904027f432c9865490403fd36eedcb8390403f64e5edb86390404ab4a6f9876390404a94a4e9876390404a74a2))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1668865943b0406eb6e0879543a0406fbdb7e92b0406f9db6e92b0406bf876e92b0406f5db4e92b04057adc8e62b040578dc9e42b0406b2987e42b04067573dba2a0405b4ba8c92b0406ac987c92b040630986c92b0406ad876c92b040523b43c92b040521a43c92b0404ff843c92b0404fd743c92b0404fb643c92b04067c987c62b0404f7843c62b040678987c42b0404f3a43b92b04057aa83b42b04013ba4b872a04013954b872a040137a3b872a0405ee572a8b962a0405eca7b962a0405eaa4b962a0405e854b962a0405e6a3b962a0405e473b962a0405e253b962a0405e04bb43b962a040561a9b862a0404b743b862a04042b654a82b0400fd53a872a0400fb4b143a872a04053454a962a04053273a962a04053053a962a04052e4a943a962a0404a743a862a0404a543a762a040626875962b0405aa865962b040622874962b0405a6864962b0405fe873962b040479843962b040477743962b0405fd5f8876942b0405f6875942b04057a865942b040578864942b0405f0873942b040574863942b040469643942b040570865932b04056e864932b04056c869542a0405ec537652a040568865941b0405e0872941b040564862941b0405e15bc876921b0405ba875921b04053e865921b04053c864921b0405b4873921b040538863921b0405b0872921b0405ae879421a0405ea (cond (Nat.blt j 7) 0x5aeb72b996c101fd261f996c100182fdbec95a040060b76fb2168100182bdbe985a040060a76fb1d681001827dbe975a0406acdce875a0400608f6fa1d681001821dbe965a0407ffdbe865a0402adcbd985a0407be987c65b0407e4bac765a04073c6e0a8b965a04073aa7b965a0406bca8b865a0407bca7b765a0406e0db9fe4b0406fe7eddb8ec4b0407ae987ec4b0406a4d86ec4b040730986ec4b04057b965ec4b04066adc8e94b0406f27e1db8e94b040666dc7e94b0407bddb7e94b04077e987e94b0407b9db6e94b04077f876e94b04056bc65e94b040569b65e94b040567965e94b040636dcae64b040634dc9e64b040632dc8e64b0406ba7a9db8e64b04076a987e64b0407a5db5e64b0407a3dbec74a04072975dba4a04072753565dba4a040666ba8c94b040763876c94b04052fb65c94b04052da65c94b04052b865c94b04063cba8c64b040734987c64b040525a65b94b0406ada5b984a0401f7a5b874a0406ae632a8b964a0406aca7b964a0406aaa5b964a0406a875b964a04062aa8b864a04062475a964a040725720876984b0406fe875964b0406e175dba3a040620ba8c93b0406f8987c63b0406f6987c53b0401bda5b873a0406745f8a8b963a040672a7b963a040670a5b963a0405f2a8b863a0405ec75a963a0406e8875963b0406eb6e6876943b0406e4875943b040 0x42e43f721e0100ec42a1d460130d360062e02f93d2e9724ec173f4dd4e58ac1bac965a051c403b23ac0fd98580403f6610162a62e0fec968043fb262014604363f07340fd8658053e4182b4254d000a8754042a1d4e010fd875805a9801d94c010b10a3985c64b054c99c090fd9638043f659601b8fd96a07258c8241e9653290696e18e810a532080404e84a41e6537642a05ca404263f00f46a03f4a7b865a06e3f71a8100ddd08c3ee1ce010fb8758043ee196014be4320ee06e6f8726ec65329069ed94e8101ee372ffa6c101ed018e3edbfc9b0407b2dbfec9a0407f0062ffb6fe62c101fcfb2fe62c101e8bb2be62c101fab6ffb228101fa36ffa628101def6bfa628101f936ff2628101f9dce372fa62c101de32eba62c101ef818addbec98a040062af6fb21e8101eeb6e3f9ac101fcb65ff9ac101fc325ff9ac100186bd87fe6b040061a41864987fe6b0407eae97fc6b04006197a1fe5ac101eb0187bdb8ec6b04073fda8ec6b040060fdccb61fb1ac100183d060e261fb1ac100183b060da61fa9ac101be3723a5ac101e80186fdb8e96b0406f4dc7e96b040061af6dfa5ac1001831724d87e96b040060bf21fa5ac1001865dbec86a040729a8dcb6a040772b8dc96a040725a8dc96a040726ba8c96b040721da8ec5b04076a060e76e3a56c1001837db7e95b0406bcdcbe65b040)) (cond (Nat.blt j 9) 0x106399191cd91a002ea10c1060d82e9f942e4f065a42c5f063f12ac5ec192822506e73d73b653e42b041d5082010754218046d11881b8032e9c010cba7380696e10a810fdca7805cea10a81060841ab99484241fe4210905da432948601d96fe4b072b6596810018660ed4bd7b35773f90ac7b746d061f56e9753290401d4c8c10ad56f5373956fd196c43d43e72b65d681cbd975a072f61ce8119bd8032e8c013c072c4206f87740e64f66303f206084039951411ef1611630a874280486f20fdca3804900cba32057e104577ea421760b0403fa6b067e67a643f72ea0142b4274253eb0bf6f96f54ef4af4a543f7a50a356972107e46f7a90750a152ba5b864a05db0e1726ec187a07a82a1d0e010fdb538050dd8868153b862a057c00060c9d9c02ea18c14387a207a5240a864380539f990c42410a53108054dd886815ea54b862a068ee18a811dee8900026151c1985e64b07a6150a410a542080429508601e9842090799084241a3b842a05ec407fd66266466646429b80600fdc94050aca6e9087f483f510c55cadaa4dcd49537710655393839c03ba1aeb21d6813cef403f7210100f8d985448f9c3f7262013b60eeb25d6812c07f563a63c43c00a965605add08ee9f256c16e063c42a1f40fd871804facd96e9f25ac1293e99f887666994e50ac152d4b1bac865a061d7252c1 (cond (Nat.blt j 10) 0x1155985e42b042a004b1195e4183f066ec1861066f418630678559c19275d60bb2bd0076430058d8673416617e4ba63c0e80dc9858052a49b5c974a05de03fb2d6013bd4a10018eb4ac061815a8b732060f018a4562060e17f1af019224910bb13106c0dcba5805cbc18311615f54b506c16f24b841c02e190a011c2b42d02c18c019c2a1086010613b9773bac984a06eb25d281984e62b045e3f9884241016a09d180e10019624a3060dd58402a1d481728061e93a0026190c16b95b30a764080500764218043a82a1c8601c96fe4b04c941cc016212e4a000193a062e828818aa0628803f72d01061ed4a92b11b058002ea0cc10a852f4bf060957a4188032e94817340fdca580402a14c017556fc50186e241d9082010a76428042a190a01469009864505aa82b885d90281a7b842a04329c86010018ad46e5247fa5be39fd16e01f5681307e0c1e15c88f829d086010aa0018ab46c06088d67c063f01ec021d0d410074325041c070b8621804de7a58842410cba43804ce43290860122ecad874a057c44e4053a6aa660201c0182e0018a24634f97ef5b307275a863a05ba29ee18e817e75ab0a87318052994d94e9d8a8153a862a043990d1a918e95c0c5d88281a7b864a0418260ca74380419c043a7ee0b6e9853290419200018774380fe4ee7e45a84e442a0670a86538042a194a01 0x450ac954e62b0715398ac1dcfe95a05ff40222dc9fe6b0773e6168154c962a05fe405285fe063d81d8842013fd3f36fd6f9b7d964a050dc84281a3b742a044b98a005237a37b95b9062bd9cd5a419b30747f112d6272818f5063c41d08420166a3eee9642190402e18c016f21a80fdb6380429c8420117a57ca7b652a055cd7dc18250752108049fba5948641013e96c01ac4917f9fa1de9df97c019aa1d8b002590941e964209042e190e010b0065f57fc1829ed90e81061f19802dcc5d0828112712817156b7fd0e3277635013d16a81943f8a8019a47e200e96450403a590c153857e07417a34e16e5687fa27417c730176065f41978217540a055bc1d0688de4ecc18770e71bb63b5d5df723f9ac12260dc873805187c942a0404ef0628d68c1879533065f41cc1c818e506284187d5ab067e402e1d481061065c9c066fd9d8aa09e19b8f7700fdb75804cdccc696e10e812fca5b743a06df72d28148032e104167b417bc1a42f7a5084241ec4210907723f92c100943250658f10ac10dc8758061f250e811f6dc9fe4b0404be38ab9306406356a061c15e002e194010dcb65804187057a6dd88186c062d15c81868522065b05c86a99a003f991410a7643805ea06125403fb2ea01325a5b643a0658f90ac1ecb6429042b18012fc1a250619d5bc2e148601062b13e93a3b2590a41)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10fb122265060ccb1eb1fb015d99b070f93fe5a023a5bc6220689818ea061c0688198680d9822c3e05b02f03e89907a8a1fa0018a13418e12f50c18771b01ae0018a0574708a95f82a19a83e91063c043018e02cbd0019084410639c18751ae17f1ac17d068e99dc187d007542304057166757b3801d884810f33f82345b65fc068803d41fc1f9c90507d0f23c5982ac2d8be03d14ee50a8123d00ba536042e194e011e11f1015b019e25b2009764005bc45d59bc19fb6ff66167d0b907407517b067c48e4a959cc384a0b4076063c5ad44b01dc5f45f879d784ac44e5a9c0061d9222057407e0f00ef009654504decba41a2c061ec18250bf060ec0294c84100a853207b2e8ca4112e0ba0b8b5c964a058a40228067d03f51c10e8182006aa818bc081b063760018f94315a90e83039418a1070061c4372e9e0100a872006eb258a813e80e413600197a061ad4fc029950c11a6060f019ee0f776e006542704025949412bc060f8217716217913f32c0019eb0f453f17442f0ad060b50dbfe95a042d8c0018ef065d14ed4e41b54f4193e23b23d62f769067a42fdfbdef5ee57069bc0190c9416ecea65329046ecda4d9c5fcadcae418f7062ac1835060e4183f36b06d402d002e1d10113916016c13c1621710efec62109050be55318ac10feb538043fb2560153cbac985a0428c1e403b2d5c1 (cond (Nat.blt j 13) 0x1a3b542a052f1ef07c6d76592810152ac1381c03fb2d010c22a12a31c0066c018b0061e018664b83f47019a22c0066bc18af0feba38043fae96014b53f164197f200063a81d88c81e81aa1062c00063a419b1066d41d4cf418bf061fc18ab00ec9630403fa5941767fe6532907217992c114fd4197b063850d884281ba7e65b07fa588641061b938005bb5bf066b433d9e42bc037261816a80f4012fc186f0a31f5853962b056c037214e010018bc5b013613506899da9a983901e09996e89d1006c9019a40aa065e9be8e061a0d068063b8cc0cc818b2062e18988b06ac7484292f92f0187a061b12882807d8290842011e72a1fe64219040bac964a047dc187643a761a0405ac13012f0be072260287065f9bd002e1cc810dcb738059f8288197647e4747fb25886417790659edf2592810a207f0db74380405a4065e1bb802a1cc81060ec19715e962f067e41a3365cddca43a86b5a9c28828c8ac7fd7e59f418ab0a832522d0a9629068a47b98845a3b652a040067801a48dd6ac9942d41a311271263802ea0d410dcba380451384ab46d060ec47330a70ac7418ad063ddf00a8212041ab6e982109040062e8eb9e015ec18a75a5067cc03aa1c01670063d829d8860110344eacbe418354c580587a9d4ca410ea7fe63c1e3015dd9b480fa3ff5a123b5bd6230689c298c0f91ff16d13e0bd 0x14b7060eeeb210e815e806cb419a0073066a979aeba60a810db310806086582c1b3c821a0403fb07d0dc84380721398ac10b8421804216a06bc51f01e419be018a418370c8bc8b00066f98b98a0196659706d065d0785bb190b60751f7464460168062b9bf321f992c1471231066b48cc5067c47a07ac0064c98b019bc6260be3a6064a018f406906b06c7b206e065914558c0806ba419200638818f852e0e0b54c92b046f9ba56401c85dc81019ef065ed1842d059401d0c8416f8ec873290479c7900622301d4c420106ccd1cc2c0587b21d0a416f422a22c00192b066d5894193d34e6290b737f0648418ed0ef43146b1c197311b8d0141b0906f231853921b040064a419b35fd064ecb3018989c2d4df418ff063ac18a1061f43b50bd1a4dfc1971064950e49e4a238146db25ba4ac137fa484241148b48b876ed261001926066c17e819382097c2c8de818fc063a0ae91061f8187a42c46637c065b819224362761c8d615258ac11b22803258941431620b07b2484241228753921b048a08edb9c0066a80190c841ec96329050f819a222f421620b07b25882412632367fcc97e64b047d4192b0018fa0a636e063c0192c7c42672a4147061c89b5083190842412280018f80a436c063b9d0679019be066e9cd0900fec9404990a843fa616016e2c9853290726150a41061f838802e14c01)) (cond (Nat.blt j 15) 0x10a521080400dc8658069f721a817fb065ac0066b9a8802995041069ddfd4c060d47c8aac1a6f064dd5b41925069e4880bf4784029d518106ea0c90906ad87a0bd0032591411468818735f9369ec9410907b25906410a6410804014029d09817a000a642204d8c79c0141e45ec029d09010019a26760e71fc1fb12e065901883e07b04d46f92a0fe01aac06a8c1a36065f92c92a8a141a640bf56c562061d83c28edd8a816838051b5ec87219061f25928116f27d00197e12a1f81f7784c4fd0197a4ae1ba06aa12887a1290fc81974066c038c50a9dcfe98a043fa592011b008ab41a0066f7630678caa888c1dc1c08a09e49ec066e065e87d07cc499a12d3f0065d9288372dd6014a92e91e347f06de419fd067846d4fb4196f064ec19ab0be34aa03cbe985a05307454894307607227e07827f51cf00064e4193f394fd4d418e515422400e9625041d01c09f17a09f54edd8681ecb7629040067f419a50757bb332fa592810db763804372d0e0143b761a050edc86815e04be068001c4019084c1f6421090418a92450dcb538054e14edd8a811f6cb7e96b040cbe965a072fa5d681fe9620904aac006187a5fd92c123c065c80067ac19610ed3b5064dc19730630648c298bf41cc3fb2ce011a807706906763e0790636c1e9f8182f207c3cd066c15886c018fe1ad57220037261013ff (cond (Nat.blt j 16) 0x101bec19bd7a10678c3fb2da01262365066c85e1ce990a81663ec9421906e9b252c14f506ddc36d94e0101bdc1c2b3fd1ff1a9060dc1ac18fb06e94eec19bb066f41ae7060f41ae306ba4ef42e85dc372e9a011b30dcb708045b28ed90a8100b87020402e1cc016b863a062f1fbbfa508641713dd2b72dba52c10da65380463876d2bcb0019f8066b819b4070881aba06b801b036990e01281b7b3f33b117f062ac182d7797750a5410804191476a542a04ecc19019a11e376f063accd05ac5a0bf9d9d9940372d98106b0dc65380539480eda738054daecb6a04e9cdfffa504241dafec6a052940066901ab476606088bf04268133081c8006ad419a306084b76506accbec31323a33c19796819a906be4d287907969f72da81760011c5d8c03fb2541fec4209065bb256813a600c96510660f10ac17340fe983804eec006ab0197a7f873a542a04196f45073b065fc31ff1ba3221bb00a752605cf1cd0cbc1b3c76436000498dd5406a8c196b5a1064d4ddc1aa906ab418018a963f37f062869cee4ac10fda73804f141ae90fec878047e82065e819742fd738001aa90609c1a7f0659d69c193133543387c965a04412a14006a9c1825069f4196557b064bc1aa371cdc785ce194a811c1970430066d829d4c2017e7536210a0415084201ec86219046a8afdce190a816e101fa06b802950901 0x1764067e81908420106cc41b3b2783bf2a32793eb7ab77d53f42d0ef06c6a5001a6a181b3a062e1ee82d90b02dc2c82e42c4006bddd841b37062d48a8ac8dac506ce5de51a4021d9041728641a04f8cf9c989384eec029d49010c073d06ccc18b106cac1b2f071cceec19ff068acee467e1061f42cc8f441f106f8ddd5eedd6190a810864208049801f49846b06e8fec19f1001a660c1c70068a019fc061e82c08e9ef81b2e06cc8021950c17e77e57a94233fb3f907c066e4afdf683a41b6f0a77e10b5001bf7069901b7773806d067e9a067f01af6071b81b2c06cb81be84603fe2621ec00865410418797e57e17a70ad4213ef00ba85304193c6cfc8c06bb819ee1f500a8702046cdd6fd67ffec921905d7ae97252c1067b419efa63c92b047b14e884281d7eca6a0614e442c10fed73807fb2442415b7ba2c91b040068dd0cc6fdee4fd5006e7b53e5067b5ec41c61235061b428419313e306eecfc4025950c1776067c81af800ba76504dd06ae8ee54a815ccf46a76b92b04885a8c18e3fec9419068ee50a8152d5d94e34148c1981843fb69e01001967063bc025480c16a40052100041ae9001bbf06788026195c106af69ee14e8106b853920b04196101bf81c324242261b0060f81c819227aa3e606eb0f8819e2067901af02a2081b323e40e121e906eca3be0ac301e9b901a818e8069))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x106a976ffb168101ec41bf03e033006ea41ba5075381927064a50ec1c21069a41a310db753805cea18a8146db7c865a04497b2190a412b775a864a047d41b6e001ba306f0648c4d882b37002e19501fe964290418bf32f32e2ff2f1102dd90e012b216d066b84f03f802e1d401063840073e81b7006dd0196e75b864a04eb84e41b6516a1ee1310669407a432a32912f1f506806dc01b7806df1a1ba7ae5d188e22646c1e21711e521bb8fc08881a3c52606ab036e62b627e145c87bdee2cf258a8101e8bb21d52417e33fd42902eba59681ba7e96b041a3a360001b336c9981b75061063d4025908010094213042902b4c065a4a9594ea4ac1c86e94b041a213e60a3068d54e990a8100d290d552fd2fc06dbdb063bc1b6566d0a620c3ac2bc10021884c16f20ed064c83cc1c819660a8ba3c82b042a0af4006ecc1b6c6018ec281b6266a14e8c02a19481067ecbe4be082b80a21a9449b4298842016b400a6424041e828c1ec290ae40060e11e0218842011ba00c06cf01a24067b98e81f4206fd0e064b000688c1b654418e506cec02e194813a1114a81f9ab81a099819286e80091bc2f106d8cf0638c1b390fb42b0e80688419eb06fd18dc1eb2d94ca410fdb65804192724fccdf81a711818bf7e1202f43e9d4e014320fe9658042f29ffa5a813b20bd0a76418041b82d15840766 (cond (Nat.blt j 19) 0x106f901bbc066a03d03064ba9d6e52c13fd3fe0780675e50c077a7783ee06ed0006f8c0210c941a7b843a05cee10a8106ec00073a0182906cd49e93a403fb25814e600ec981052f4e981cf21b20098647041c2026412d06536e076471071e01c7606cd01ab812300a87220402a1d081069f819ae0db7218049fedf2192810ec066e92075241964074d0fc0fc41d2606ed81a72681bae065eadf210a8112700ec845041ba433cb7c863a06df194e81b63c42b05da43fad8e0112e5e05be127dbfec6a04006d0738419347441e8061a018f6068badf214a8173f852940b041bbe00197566b06e8c5d037218e0166e06da1d89a00c942504c5508281fc92109041d8c420177a01fc41a7d3700620db75280436dd460166575a643a05db8196c065ab69ba52c11f85e7b76c94b041c6a75a842a0436d90e01984210906d9324ac136a01f9c1c2647d22c2384a74a54ef3f63664ed081aed61c63d06f0658c07e647c14d96df259681081b79073dd8ec80658c07e40708d288186c0b8652804fc8eb51e43fb2de0148cd8d840194c841064dd0b7b218ca410b8631804652dd7252c14839fb2508241536421a04c59082811bb001ae622b47a4780076541043330365061fe9420904006cb51d4183f53b06ae48a11dd1b458a5908424128e94b8018ee643921b04037215811bf1ba06a906c3153a4ac1 0x1071075fdb881afc068c81af60e0516320a0402dd0d0143a0a75108058fcb30d06cc4f06b9dce4181123906bc5d6d08681001c3906294372e92016380760652fa0768819819c1a01ae67663f86fc0695e006e8802dd8d01701cf5408d41cfd0600fb56b075d01aef075a01a9106c5393c2e52f10d51c12aa9d6e12c106bc10882d908601a76b84b058f01b660da76380429d8c6010e1da7e94b069f725281a7dcb4a0429d4c6010feda58041ab972b067b41c27a5db63a06976d0e8163b421a041ae0001c29061d58a419c372dd201441d65f984209054a610a442c1073901cec53a2244cba01d70515581ab4071a01c64070f84d1d4ee4ac10679d94ee4ac14f83b306dd8788369d4e010e91e206af43a9ced90a81fecb649044fd8a76bb2de81b62c91b043fb68e01a3db62a040061a01bfc5fc6892be07598a2cc101c3a4819b2ecb7329054bceb7fb248241001863061941d2214fc81d3666d3ba00b8742051b01bb600642030402dd0d8106aa9d811b01abc00186106fd57d53008432104ad81d3e00983250402610841009420305ad403a5514157806ceb2610824107152300ec943041b4ee81aa84613fd47300a7436066150824106ef0ea2dcf24ac1069dc0073cc1836073fc6fcf3ba3b92a50dcb71804ab01c802e1c4812aa4fa7e02f1065e12f29d6e4ec1a76b93b041972)) (cond (Nat.blt j 21) 0x1014d9cb90a98914941ab47266b243346506a817997803944c52a1b06c884d5e27212a005b02dd4c20162606f8296dd9281067068bc0074dc1d33063e83855801bf60bf63606fe1ab93902a1082010085427045c18d81dbd069b00372dd81985210904371d4e01293854b41d019677271360a75218041ec029d4d0100a7532046a42916a083fe3695c01d4c8410fc0a73108041e17d8d981a2473b862a04187316906da4be01aa573b621a050cc8b469c494bca976d9281769001a2c068901bf266c5746b05f2019fd2dd48c1ab1d7a52c112bda5e94b041ec3f694e0107d5d6800071ec19fb0054321041c784b206681b4c5815f01a7c0764308050a81d90c60175b643a0610e482c1843921b0419e706c8cba87e2992e4ac10f70dc6438047cc7f83f69d6011b957e1f82e2576c64e92b047e40062f01be60042105041a01e19d41d2d074d568c0372dd0106d889b19b8019508c14390a64208052913c018fa671dba52c1595b41bff06df41b63516420a054d9082813c89d0060cdd6e10e81068a0af41c6276a11c0e60690fda658055af6bfb1e81029772d281a5dc84a05d848f592b372f0018ae071886e5088b6620a006f324076b01c01c419f407206bc1dc0a076c81db0068801964065829dae0ec1a75b83b04ae00194c8c1071fc1c3157356106fcc1b37436070e69ae10e81 (cond (Nat.blt j 22) 0x418c1a3f110300069d0db4da102f22bf001e20065856f53b41a736274b7569501a6306be42806e93c138428c18e54780615730da531804aa5dc94a0418c446b060064841ba174da5db74a06df721a816692ed1b500193c4fd7d1f59a11f06d0bb00077e8193b381a3d06bcc1e92881e46d018a3069b53a92ec1a75416dc1b7f06c9c1f018fd062fd1c94dd90281683694c20156b00da754059e9431090444f8068cdb478691dd98cb9c6bc00718888019a6069906c02069e01a705e0070f80077d01ceb0718419371ff066946bcd8c9141a7d201a370699d7ed2d528c1b3b061f41a634e45232ab0b607106aac2f81943a458a9f725a81067068c05dceb4eb018ba33f33a864c92b04b8cabc0077c41c3e073a12f8187a068c01a645f823f73a53a3f1360180218c841069e44068cc7ec19a106cdc1a3f4e0086ac1a0a9da06d001def075e4021d900106ae41ae71a84af43d63b3ab0f84bb0086423041a30069817d01b0021909414bc064dc1df62e14c4f918d1c8bc97c51d46a54b92b04032e48c106dbc1af706c062bd1881d9042012401084001001de74a84366344b7341cb80da00196f068ed2cc006ec80326114113a5ef5e94b106cac9ec1ba112ddb24ac1b74c92b043bd4d8653542f001aba06eb84dc1844c02fc18a6063914dd90681533317640a050c6482c10db731806df250e81 0x589044392775e72685ee141a01c70184dc99c720937a07c001e38063841cd98ce063affb24ca412bb4f84e606aa18c01aaa63e06a901aa6207a46ec6d01ca056606ae90b18887ae9f61968143600c8643041909cc993fb190a41132262071af6bb19681653921b0597250e8137207400032dd94107a8add724ec17e506b941aa94a506bac1cff074001e2d065c0196e4fa4ee0686384bc06a818d01b264b51e706006be018b6062069f13f41e3f4ed4a3071e17a888c1bf43224b35b94e4119e8cccfa92912d830869c1b12dd1e4ff41cf406900196f065b41e2c4f9062d419d8dd3b52ec1b254b44ec06fcd6e07981a7f6334a23210ccc92d7fb250a416784a26304e25e87c1a6e0aa4fb1292390ad063c128c18c1ac1900071dc196d065ac1e2a4f7069f58c53ac1958d52e41b234b24ea06fc56d93855cd280bfc1c7506dc48d51e478c73a22fb62b2ae452acba92ccbb0bf41da1001e29071c01a7c6304e05724ea0646344b8741a6c062c845b80df801ae006b981cfa2fa62a2ad4a14a24a02b906baadf721281001e27071b818b00626324e84b6096d81aa25a2069e98b92f95c06e41b98d07806f0be0c001ae50698def6df725a811b7001e24065953c41b6b2bb57f069dd8ac1afd4ac27242456d062b403a509413cbe12e802e9d441581a650a24e34b14f2078d16fc20a50639c347a))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41bad071850c09841db90769c1ce9843910b050e884281086ec7f4067a67e2b6d7eca5a04ad8ad0186b0019e0077e81e29075d018ecfec9629041dbb5640b5a53b92b054d1be16841aa6209075e9ee14ea10a81241ef15e707ac01ca700a4302050c54547d0a8098c1c642e62c9949ac1be24e6bac864a0590e442c1862c91b04ab40077c81d6c6f257b06a800294c8c1ba3c92b041d2400ca923041d273b50d75318048ec00c84001070ec1c2f2bdba6c92b048ec406cb109ca00a431206590c4241292e81c20001c797a543a621a041d240002a50c01bac943a041c75073e402a0c48116e9324ac153a421a04c69082813a70002614d41162272831920b04e9ce900079b01ca93374e806af46ccbe40079841f19b01b3a1fb52252e08b9471fa6ae001e60514b54841ed9ad3bc1b394e81fa07306cac1aaf06acc55bb0c02e9d5815eb5c1bc0078f94ac1ab106ab53fc1e59a53b520d6e55b549418e7069f59941b374e607252e140326104106bf01a7a069f9fd01ac4c85c10f41bfe6661761b90198c1abf06adc1ca50728d89d0f01bfd6655ea066cc6e003c1d99994a01aae66206cd02ec7d418e4075e1110cc0207aa16d81d2c06ad81af20c007566552706ab59841b334e20638c9a4aa10e81a81998001e39063881d1990f4fa4e806aa98c81aac66006a981aa8072895a01abc42e 0x52b4025909c107ba5c84de82bc2a1882013ff76473e2c1ef373c576060c978d5f41be807b93b1fe5ac16ed10a801e2d0788dd4f24ac15f707f073c01f313221ed074ab6bb1d681001a320da4218057961d324ac163a063a8031d5141daec74a05df06e01d20a5d874a059859a000ec8628041c6eb218a8106f883f81da25712ae21a640a041c65001a2a078a54f4ef01ca44b000a62120418b9124075fd59c1aed06d06efca801b3d1720a64218049bc8f9eeaeb210a81001e3e07ad9bb9cf81f2c07006de9d4ea4ac12aa5e6072a41cab66e5e50659418b50b8563bac874a06e9f252c132b06b9d4e9d0a812a9066071b81b360b30019ff062ac1db367b064ac192300a5325041ee5427062b002a149c16e74b7853942b06614c82410b0701900067e81db0062981f3d07cb98901eed67607b841efe076981dae07ca0d00a432504b0649c18af12a3402a10801072a1fc108568dcc96fcf5bb6e06b006b809072c81ca000a86300594ea0ac1063e218f24ac12b900d6532047b08b03fb54e016af0d542180757b292810019f0076981da407bf818fe3f972a5b306ae01f33cba4319041c7f061ec0290c8c100a8327055e16d1ab5ad41f2100a74320402e9d141078ec8f199c1eb2f9853290418f0061e1ad002a10c01a53c92b043e57c81ebb07bb01d74cba632905600a6430054e988681) (cond (Nat.blt j 26) 0x5bbd6f842e362006af01ae00dc975805cedd650868107480b81c84b89ab80069ed7e81d216f7c942109059c019bc26d00fe94505ab18e9ce58f41cfd6ab6fe001eb707cdc1a7806d81a9c1fb307ca81b7006d901b3006c981ae0064e81c76071b01ce07dcb01e24663572521620b05306fa41f6a061f41b7d2b906fece317dc5c41bab23f5f95b3fc421090418260608003b191410608c55f46f1073edbf58981e250da72180697618e81da7ec6b047f0007ac18f5a801aff63b07c8c1b3106ba41e25075e72594ca410b46fa0fa074b01cf036d6627300da521807a5bf12c1dae965a040069b01afa7f0075b978d5d90b72590c6415ff630073c57a818a307cc98e929000064310042a10c601648431a0402a19101001dfb069941b3d66866f46267106ec41e2f626629001f2306cb81b2c181e3c32806ef0bc81cec36e100325090108295cb41b3b071854f4007ed81e2c07bd12ddcb07fccbc8a0ab84e95b0f9c19e6001f20078e41bbb0d1a8206378007bfc1b2a324078e01bb82ee073a02bcbbc1e2e0ab077f018f072a0098623051a01cfb00a530205ac9aad94e442c10a5331001a3c07bb9c98dfd6d5dd81f2d5bb6b82ea073881ce46a7ba7c92b042a8d94407dd94078cd4f8ba98070ec1cf70a76208059f01a20872c91b04cb40068e1dc81f292e607380d896dc1cbe61a8dad01d62 (cond (Nat.blt j 27) 0x54ea50a812f1076801da2a6b942a05b0bf0769d5e41e3d06dc6eb250a815a36ec2b747453c06da14f5fc2df250a812e1001f2107cadc06cc81d600042103041fa8701d3d06a7ab06ea5bc0032e51c1070f819d18f2d084241064cc19350688c1e6b079cc6bc1a2b0e406694a66a075e41d7b541da157306dac1a37068941ea707a941e3d247b29ae14a810b8078d85075915f41d3e13f7a649e881b2c2e82fbfec954907fb250241bac952a04b001abc501d36061067f158860637a4070e0192e07999507fd41d3406e89c94ab69ee14a816e15310665321a606c8c1ced5fb069d496af3988c36dc82017e4001ef606ae5106dfdb98181e841c35064ac1e630688c02a18c81075c01d32067e02dd8860106c95007fc01d2f0fc96380437258e0106bf41ce7851940b04aed486502c1a6b851a061b254a8100a621004ae01e2606bf2eb214a8156c6b52a043d52506cc5499ee6df254a812aa005063fc1e370648c0194c9c16f6006521305bf46e15a1ccc0081ea701db58b13e01ea3001f653ddc01b6e06807ce83a01b2c4eb06da92df25b90ac106dad3d90c0026194c1078f81d66060916c97d8019480415f14250708418f7078bd2c802618cc1077c85063e032e7259e019e62829d4820176172b074840078d12802a14c6012e50a42e3001a7e1dda01bfc063c81e2a4ef073e81b66 0x13ba53f00c932505985086442c1076c01aa600c9545041bf90b864180428a20064315053c02a9cf8d076ec607aec5504ee1b190a81064c0ed81fa0076d01dae6ed6f87ec42b07b8994f24ac112fec6f94b041de81b93fa07888007b841f6a0a50a40769c18e16f7320076dddae10e8107ad900779113402a10c817e10a40a1901da30b27f306fc4a4bd36800cba77049ddf904a8ff003729c810eca638041de2ba5c91b05088192500a6516041dc1e7c2048190018b907dcc182f6b4201e6b65a721a041eaa076aae9b24ec1001f3f062d9bb01dac2fe1fdb76c93b04bfd69c1eab062cdda8547d076941d7f076e4ff0bdc65036988601daec86a04007ac81f3b076062c9ba18ea10a81076d69ae10a810f4079c81c6e6b16ab2ee0a757311d8dd96eb1d0a810f50788598018b1062b5d9ccb81da34b52657e5062cce84e475dbfec7a041ea8075f18c0007ab41c418ad2eb5706a80a463b842a04372d8e01063ccba99adbf58b01ea5071ad4ee10a814b7201ac1c6c06c77e077f088dd88cde1d7a52c13647bf37b46f0629dd7210a81b5c842a047fc36d48601dcfe87a041867e86f94b040076cd684fe1fe52c818ef7ff2eb635ec8f94b04bb0007c941f3407a841aed06500cb94304032a50c10640a0901d63075941bb1627068ae1b250a81068b0193c064f94079d01e7c068d18ea50a81))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x1060ec4cd9ac3b1df5e91e8c7895ed3f17b12d17b54e8187d007bc1de0001f2506dc41faa0a0a41e7b07eb83a41b6f6ad06bec1ab10a94218042e5086010678402a1c48133b0a871080402a5910100b9746041d7f07bd41ea900b74150401d04081009654104025908c1541940b041ab0086421804019084816e40054210041b795e9cba7649041ebe76f6f83336b606a981afe7217e572a7243a5772001e6b06cfc2e42e81ff7076ec3a018290709d7b41dbd401ab34290c1cbd0e607e066cc1aa16be7bb07bad79c1de577206aaccc9ea9c81ad5f901eef771753942b05c883881afc075c8007e981ef306cf42dc1db94fe0b8070941d0367b069fc1cc19b15e56bc7b907ba41de306aa5ea29dae52c16b27e47e107bb0007fe81ef106cec2d41db906abcb076dd7a41ea73363733300708cc0a2b4d0a1d81db5153f02d99d86063c59a434686b15fa2b467207b8c1eeb0600687ac7b74fe007521105f881936063e99e818ae063b81ac1a8007de01ff807bbc1b39076d579c1ea533437132e674063bdc9510788c38818233bf5640a1d01db30dcf018f50a2acb0b407085da020a0a9ae03f8f9c1dbf6bf07785e9018118da804c819354e9679001f7707fdc1eee06ce02873076c801d084c173a672063cdffc1db35e507a8ccc8dbccb018ed7233fe508424100f984505fb40250c8410bd7fe (cond (Nat.blt j 30) 0x16ad43e1750096213044ec187c071e9af0026189411803260841075e91f41da00dc964804372192010096433054901d2b07f8d3f0fb1fecff41eb500286b07ae04981f3c074897071d0193007ab8021d51c12da941da70768c1f790a2e41e7516d30025908413b60d0981ce47f83fb520061dadf619281076b5481a987bd8ac0122079901f38071c01eb007ab81832667078a1fd5ff01870169071b8f94006e9c1e7d0798c1c6f064ac1ea9130061c58ec1a41e237e262f7ba4018237f47f267700cba5505fe81ce0071b01ff80789be6150a413ef233060f7fb218a415af4a1854c92b076bb21681001ead06e843ec1c69078f5ea81ef507d844a8186b318d5aac021909010a2ec28e0077a81da0071d8d816a95857a5ee9ec83ec1dfa101ea83fc072e94d1ff07071b835ab068c9f89b81ea14c16981a20067f018f453b721a041e7156257b003e01afc3ea5aa5365295614e163a071b81e70063b800f8078e449818670a1a0029d48c116e9724ac17ef5a6229001e2607ce81d7a5e307bb89dd6948a0372596013b5076ec5181e6b001ea40f206de18ddbb92941c60281c7600ba76105c6f920021951416a077f06081ec41e7e07cd81eea3f2072c14a9fc865bf077811c01c640f15a0076e8036dd5017a70799c20758400ee06bc8f817bd8c17c14dd0dd8428153b861a041b360028300fa 0x1181fe05f64620a4a11ac1e7c061841ea4149944077d81aa82694a507b817f36bb21e8123bc86e92b04067b7b5079bc1feb001bf85fd076f12fc1fea63f062c01d6873206488007e9c28300a2c05ac1bf7072e5bec1da54428fd7fa079d5d9c6cc5e818bb48182000a8642041ea40715fe075902964261079b01f66465079d9ed4183b0a74318059dcdd01d790799c80087545042078c0ead8ec18ac72e063f80078dc1a7f23c72d141cb307ceeeb218e81001fa1759801f2507ad40290c8410e220183506bf0dbc1e341c1fb40c1e2c23523907ce0c6988281001ba8631920b04c69d8281bac963a041f33018e41eae060bc1af6077915bd8e08dc1b622334b1001be3079d41e693e0067ec28b60a3d41f3998431090578800a28068c1ca96eb16a062ac20a3bc1e7d07aadfa81f350610dfcc29352320a3078f58d99a41a80222075d95ac007bac287e06f844e5f0729c1e7b7e807ad41f7f0a3b41ea96e90601681a106a641fad6b9076e41dbb061dcd6f407ba55ccc203b21920122453b3bd6607e65ac56e43456a62900fec850418e9fe86219058e36ba196816b718dd01ba1a3db72a041e30b72c91b04006ee058418a252f2200ec87580434ab06df47f90dd882815647e0001feb061cdbf41e6b22000287343f1760c4f4187e105075f92841da41d4ac1872079a9ba95809bc00a1c93)) (cond (Nat.blt j 32) 0x1065c000a58418ff0a39c1ced07f844060fb2e94ca4106a82e97192c10a2e4192f0a0addc81de31bf77c76f074ec3c40070c818fc070e818e60a2b180a3dc1eb63bc063a06064d01930064b818f206d89f8018627f57f707bf0282aa4b862a043076fd99419297e5221074df6ba5d281060e81db8001c2f079841a35daec64a0418311fe060d00070b428a9070a41e3f0a498606badec01b3306cc41ef70a096e9318ac17bcfec6409041a2f068c4182e060c47ede8f6bb21281984c62b041ae907bd40070a0e0a59403b18941fec620904b1e20076202052dc1a2b0a8720807fb0842412af06b94031084c10e00028600a5bf2e94c64106cb1f8c02ea154107a8c03258841060b419386b8063e94e188681677fec62190418b2001f270a2e81fb10a0e85d42986f41ce31a40086426041829724065f818e43bd2c1d6207ab9e89b6829266b40608ddc01e7e14293d53a831a043081e7f32a581dad46520006fe029667770a2fc1dbe7e05fb2730638188d0dd1a000a0d828b61710a0c420a5941cbf5c2923060801e7b76d1b97211a006385806098807aac98c9988cc1df7077cdee418bf062dc28418626620648c1e7d1f51fe07b847e48f50c4007eb028350a2d45c01cbe5829227ff079e9db028bb1b872017f06381706094707aa81dd8901d6a068b0c076a01daa0a29028a6062b818b63a0 (cond (Nat.blt j 33) 0x540a86218043b400a2f028cd2419c19a518197907ce41ca776d0a0b429760748c19fd067fc1f7f104ec1a020be07fdc0060d5da1a9018b700c6425041a40071e81d2007eb9a954808e01841fb806489d063d9485902c106ef4ea000a2cc29a607d881f340a0a14f14a818fccba62190418eb00a962605bc0306da158dba18853cddd8007e84507cc419f30a68c1f3f07b120060b5fb1dfc19f906dcc18ff061f81941f7707df53c440a18c2a4842016e6062a41e3e56107ca9b957fc193406f89f881e285a6c7dc96a04289390e845f0eb00071c81fe6071f1d899f43852f8767a06ab818ad063b99fc00a2c01c710770a5f5d071ec032609812d9ecc061fc18287e700b864404183406dfc2f8029d500107ce327a58a8100c962405dd01aa87e500ec967057d81ba97370718d0a3b27f9ac10b8430805f8df95d0e482c106bb018727a8874c62b05fed3b4894e00283e4f806dc818296e006680007fec1c6506b06544e0a4f99c13ac88c03b251417a000c432506e9710ec1ba7c43b04292407b941fe70db531804192e06ea8707df9fbb27990a81065e41c337a5ec9640907fb2592417b1060cdfb418fbb5c873a05eff21f90ac1003d97f1797b27d92c1002877070e01cea0a4e8196000ba867043d42077ac1a655e206d0699c1c2f0787eb06d941b6f07c8418617b106ddc007c9018667a4 0x5d06694296d0a4dc29350738c196f2c2a2f0a2a55fd5b418ed00a6533049ac1f62068e81a3c06407ef01fe2065074c819c193607a981962c975329048cba421904566306ba81ae8072d01fae63f7bb07ab01ba40a6d41f6e471137dae975a043066e4d901977fc653190419ae002967c964219058fc2e7b190864150193207dc40072c9c91ec58a01b7a076e0e9c1ea6062f028727ae001fbd4c197b0a58c1841f6d0b713c0c19b9061a418284ef062eb2588424121dd418eb068981ba407e8800a5c01caf4419790a4a429617c1f6b0a0fc2d429ec10282b7600619c2c818320a4d419ab0a806dc58e8025d91c107988032590c1078d48e418b77e9076cc5ac1db57b67b80a0cc1df9061b9ee418bf063801929074941a29061f01deb001fb80a39c03aa5801065d44dba98842410618c1fba074b018f207ea03066b019a6060841a2e062cc1fac0818e56e306df819f607df00072a41ebb062bdaf418ac06abc0072b81ca8065c81d600a0d00258c94106bbc282907ae428aa0a681dce60f18ac106d903f660e01060a018e5060d430818ab062a01aab2c1e3507b7b26bb5ed0058818bf281c8077006ddc19eb07dd4007eb81ca207ad028fe12d060c002a195017a91c1fa362c06acc192006a9c1c7d07d8418a4853c62b0418a6067a818bb07dc81b740028be3c294b0690669c86aa0c19b9)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x12bc6f600aedf8c02ba7b900ae03729ce0100addc800074f82e1d4e01001d3a066d802b36f6001d380658802b10dcb728040074d42a1d4a01001d33064d80074c818f3001d330b87218040074bc18b2001d3477b00293600ed9630400a5a8193a0029695f5001d2b060f80074a018a7002962065bc00a58402a595010029e32a100293e00a96420400a78018b00029bf0628000a0ac031951410028297b50028281a70028275e500293800ba933040073e9dc000a4c802a58d8100293e3eb001cf600b8722040073c93b800a4b002a588810029ae2b10029af009762704007fe1ec0007fdd0d400a280182800287f6f70029a90097603040073983b029bf30293807fd01f7e07de01f6c07d99389d9138c1865079c029ad00764360428712840769c1ced06ca41b27076941d3d065ec19790a1e7fb18ca415e1fec53290419bf067fc183a07f95b6fc062c800e8201f7a1c1f62066b019a608283e065067f08f848c1fb00ad0619868018b8001ce10739c39c707de46066adbb01f61066941f670618029a80a8b40258844112f0096315041cc1d01b2f0750759428737ab07fcc1a3f06fadcb81fe107dedb9dc56527d0a607ff42881cf30a30618c19dcb0197d062d42a14860172ec85e42b040072f1ce828b056e078a14b81be60669819f67360028f6072ec38429b406b0a7a4286b07ddc1fa5 (cond (Nat.blt j 36) 0x4699e06071b3e3066d5bb419b206aa01d70631062e96531905fc1ca97f29f25968172e07cc8187e0a29818ef061f5bd019ddfdd5218ac1062f401a20b77020a5a98b81c72066c45fc7ac1a7807d986841ab206391fd829a7002d965d91a10aae0d06995e98b22d2390b0284c07a83f8193306acc2a2106a8c1e7707ef41ea3009620305580307e07aebfa594a4107cb419686bc0638818a47ea0638429290a3fdca429af067f450a3ac19e75a6062ad2b01cff005f819300a7f81ea006a8135160aad4283a06be828a015aedfa5c8c18e072807cb029ae0638418a30a3f8406799d6190e81062a54801cfd531620b052a407018b5066a1dcc19a7064064e400acfe96329057ac1bbf0a1841ba506ebc28e769df419a6066940077e018e006bc828606fd06e9028741b36b5066b41d7607199de8286406af800c1a3b77c0ac30d3c2a6a5f70a832f06f944e028fd063a0206a9c1df77a006bcc1bbd0f80a4840062c81bf60659800aa0a9a01fa1075e4297c062dc2065d439dd063981b75069ac5a05941c2d063fdf002a41d780a5ec18b60a880c2c8808b01e6c06dd81a0286c0c59c5c43b259318ac1066a01b7f0029fe172071069b81a68064901af0065d42f4286e0669de941c6006ae0283e00b94fa402e44b100b8d2f802e272800b841a7b00b80196e00afc182400af99c402bd062e40 0x4288207be41e3d7693818cd0a5b4c063ac1a3d0a4fc1d3f0a4adcc53b018e25e6006f88227065c01e6a0aae81ae0076a1d8c1f6c064a428418290a589d1980730760abd41b380c19eb06233a35da01998c01c24538642a0429670062250a3e801948441541c41b374e40a2f46ec196d06af41da57600638c182613806f078d43a0025c84c10a664372486010c9210805eec1b41e4553b181eec677062ed8a96fdd8939418e40c059ee9106c06d1b70abb82af907dcc9663061881839134065a428d6881ac1ae906ae41da1078c5da0182273c7b707d9418bf761064881e866c29651418e3738621a0430a4d938dca018b9081b320a2e14e41eea5bd001eef068cd6f029210029624be068fc1b30068c80341a029e36fe17362d07bb4197c063a019a30638018ef006c8196406ad01d7c737062e81f6012f0660aba4183d07e63e3019c1a829e2078073063b019bf1727ad0818f5063dc9a818e70668818bf063b80402aa40a4ec19bd4bd068ce1cf24ac1062cc1e418b60090640650670a6fc6bc2b82af50abcc1f6d008632504906587e58842410a8dc1aaf06adc2a35063f81b2b068c419b0068b01a610a2a428af0a4ddcc819b45f206b06788b0639f2fa1d681dc8f96b05cd41a7f54c862a05ea82874854e92b0773fa1681001d6d069a5fc806640a5b829740a5e02af415ea429b60ac)) (cond (Nat.blt j 38) 0x106be9fd8be4371d0e01c74e92b04006bd418f707dfc7cc38c1cfd0a2dc19640a9f42638181afd064b41af34330a811df4007106bd018f6072a003259041074e41fa11f10e1073ec28b50a78c29b9066b81a200a29c2ac1a2d3b006bec8dc01f006bc819a20acd018c38019a90a1c019aa0a5c019af0658418f2239063d01f7c073e828b46357f0065f8306be87064aa1cfa4ac106506cf50bc28bb0a7067f419f206890006bc02f87b819a00acc818419a70a1b819ad0abe82a7606a801cf80a2c86e03b41b6c0a3a81af6281b43b2196012310aa90ed803b1d9413b2062c8192e06a903fb216010a1a498c58801ea06bb02e81cf40a2b81ce40ac182b2106bd018f606042ab4c862a05d3218a810a0064a836d0860106ed419ea2253ad067f01abb54c762a041b320a2c000aae07072ec29c206b9dde819360639c0781f0293a0aca04e01c2a0a5b81cb80a207a070a02964072d81fc1cfa07e072d029ac0790a7ac29f41028f206cf81b600a38020a50699818e676906fc1c841de2077773067e5f9800a3941cf106fe41e3363d4ec063bc595db7fa5902410029370ac944d41c250a5841cf70aaa82fc1e61078fc1ff9068b81f6f0638c28818e876b063b61f258a8163a0ac063a80641d01d5e1bf0ec7e22481c8a0613c065c42ac1cc1e6b06b841da9078e42abb060a9d901f6d0639c192a (cond (Nat.blt j 39) 0x10fb074d428ef061e87060b84c448c28b90a58c4f698ee4ac112e0a690bc84a01ba40a49828f207381ebc2a2706bb82aa0078b01cb206a8c03260dc1077fc1ab71320a38c03214d410a4c07b829b20a2f81a2b1a10a3e029f02a1a3dc92a056e800a52261250f406ca03d8192a074c01cbc0a3a84886124143e428a610187506194182900c9627041ae91eb0789c29af0a2ec1ab3068a05f828f50a7b4ece8f658a815b70088c1b250c4841b730a3bc1a31066d42b67076065d02ec2f41a2606a881a32068e029ad0a7ac5d41a2a06b9c3841862062e4006c901b78070e01ae60a490186106a9818710b8002801b23064941cb70fd2210f1074ac28e5065c82aab0abd01fad26f0aaa41ab31829af0e2066f828b7068905068d999829ef0a7a54bd9b41a300bc0a2cc2af80a2c42eee9f196c15b306ae9180a0a4896b81f7606c92dd7192c1875c64b054999a48914c493210020be06bfc192107ea47f43b41d270a3843f01b7b0a3e5907c07b068ac9d428ff0a3a41aa106d842a670b30a1dd0f48631001afe064801fa80aa901aae1fc066b8196d063f89942b6006f0ec0749828e00fb06de828f80aa981ec2aef066d4287c066ec19b60a5f001d4c9c1249ac1f6b875c92b041f7e0a7b029a40da7438058f81a780669c2ab80b10a1ddd2e18a8157c438bac764a041ab1061b47f7b23e5ac1 0x5f9080f70f90f506eec2961071d449448061ef77c341fe50818a40608839807e377b078f01e30071a82b640a7a04f01bb80a4e82976074b81d3206aac2a260fc3bc0708820e7069cc18f406180292a06e9007e277a0a5d5fe4182106e9c2929063cd117049485d82c1b5c942a04d9800c3c81c660f413812f0a4c82972542e41afe1003258801074a46c42a21069b86ac00b713e1300a398297016a3c4f029b232013606ec829340a4801cee7bd4c90788030a8d41afc96ec92a042aad072fc1ab03c29ad078b458028f140293f1fd0a78428ed1ff1a60a49c29ff2b0457a800b50a3f81cec1327bb0a5b84d08d81e280829e00a3b01aa4069d82fc1839281aa30f7071b029385c28e81757f207798b1f80a6a0db4040296d1677ba7720bd0b42350828b5071fc29e3067c81d3b06da41838008d07a4f7b9141b2a00fec650403fa58410b10ada42060d42981a77062d002311e609ed82969074e41d370a3d42b79062807d057ed181de11f30a68cda000a5a0589ed42bc8c04801d3a0a3d0187f060ce58f24ac1141e210c19a3075a43c81d61081a320a3947910ac1dbf071e429a10a2bc19ee066f5fac41f1366008b83f81d380a3c8187d7b313fb258241077fc2b018300a5944b02b330a48429b7069b42d81a7a0ee0718c292f06ac428bf16c7e9076f5086582c11ee0a5f8d8c00aa22b))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x41fab068bc206bfc40a9bc7a002ce3083ff068b81faa335079f81b2a07c90192a6b40a2c15c18f82a2a13d06fc81eee653c42b041b250a5f41b7706bfc292d1311ba1fd066c50801bff0708d0940307181f2c0a8807b8ff43b41a2c079f01b2807af019bb0a2b81fa8073901afc0a3e82a6c0a8901d64068901af91664210ace41d325fe0658108c00c5a80105a00141ee100707fe801c1ea70060a0980145cc0105b000c5b00082b3f002b620ee06a441ffd065e019730076432041b64131101b320fec9280593b24a81073d01c6c07b804e08f01be2067d84b42a3e06bb80066341ff92829ef069d4196f0acf880a784196d1bf0c3bc1aed0a8f429f5072c448c28e906dfc1b33228079e48a419e1067d44e01b231370669721f98ac100b18196b0e84429bf06407fdc1a73065b429f712a0ad075dc406df41ee9226079dc89c297706f8c4d9b807ac03194941062c86955c41a428e206cc01b20066fb21798ac100184807fd050a7a831ba072a029e2065a1c982884803f03ec19a8074d81caa2247a20a8b829e67b10a5d01be27b80ec87380428c07c6065b41ff2065a01b3a00ec6470402190d010a7981a6c065a81f83842b35061941b760fa0f80669003fb114177e00fe941043a1ac81ebe06295bac1ca62f80a5f81bbc0a60a7a8c955a41ae2075f83fc0688fc2b7613d0a5dc2927 (cond (Nat.blt j 42) 0x4c98c83fb21924107beed7218a81070b8fac006206f06c06b0a9a42be50920a3d49f01a2006c905dc1b3e79f37b0019c1a81ac1b41842bea0aca82b280a4f85d029381b16eb069dc2b7f07dd01d2e07dd9e06dc0283606de0de9ed5e981cb27e20a0d05b829fa75a843a04293f6fa0a4ac1cb76a406dcc40d76438057d41a387a75f800a6423048063801cab52d00189d00a8512041fe90d642180460a9e829f851a320a06146482c1d76e94b059b03fb5d6014f9073b006d600a86500596908681078b418b65230a5d41ca3075843fb59601d6eca4a040682bf80a8982a38099e01b3207fb81df80196100aecc2b740a4bc933907e94706cb019bf3296e50e8107ef01eec36b0a09128429f07740728858450a08828f87e9060d81b687f5067997da9b7212810a09419bc07e9d96108681758421a0418205ff6e45fd001c3c18292e17a6b716101750ccc4fc29250818237ab06bb11f019e807edc025807ff81f7c6e4535073d85cd4cc1b3e067801ee2011488361068dc5063e43e4706c902b2d0ad904f41b3762906ba8292d06798207ff460a2cc1cf507b845c819bf0163607a8071e91d8aa829f64753bb726066e403c1fb3138070dc29296b213e13413501432d067f80341a330f40af94030307fe01cee0a8981a320f3621940b041afe3be0a3f41b3700206d8803c90aca41ebf420 0x1006532504286406ce01b767285fb73d27406fe02928765002841d01e461b20aec82a7f0aae5ebc22af0c1e2d06cdd3c019e53732019a533a0799c28b54ac0a29c6adf9c00a207c7670a080dec29a61a85fb16a73a729001c82841ec40a9f5eb428610aadc6c0182c57e086a46941b730a7c4183d0a08c183e060fc28e9064d028ef7fb061d58dc6841bf51aa73a72c001f81ec2801dc1c41e95f4182b2ac0a9f1eb028607760a5c02ab60aaf02bec0a9d06bd489fc948c29b24a74a55335bc73a142be576c0a683e594ca4106dc42b750a7bd9ec1b7f06cd4bcda80006f07d07e1c2abe0aad0283c1be1a51428ec0a3a81b6e763060a427ef101ce20678ccc0699da8007d06e07b182abd0a0ec40a3add88aa42ab50a0ac7b02ab30afb47f01e2706cc54e819bf36d0a6bccd028af081e614a50a284695f84007307606a9c1af90a6806901b38001b1fb1fd5be01c7d0a5bc007a004210405dfd5d01ff7001bc1dc1a42be82028360a0e18e06e5db828340a59829680cdc81801fbe0653a50a3f01ff607c99995a1f672506bec1af27260a4b9c902dd086017ad072ede17a067fdca0186f001d81b41c019c60a0d01e340af9828e43a006d981a7606a841aeb0a3e81efc069dc198297a1a22660c2068981b2406c80e841cba465001bcdfc1aea1a1062904e01b29071f419f8001941d10841cb8)) (cond (Nat.blt j 44) 0x4192a1f236e061f0a891e8e9d6b5aa02dd4c60106ea1ce4297e002b02982cc2d580aac480a1d5eac29a517d3131e40609c40a48de8c1a383e87a6064a01a2b0a6e4fc5fac1b6a0a7cde94300cba750448c2a2406da9cfc1be876d002c02cd698f9c1bb30adb42b6b0a684297b7f87355a83f0002a42b42c82c028d50aab850a1c9ea029a2060902990c601061ec2bfd0aa954cc02a18d8153317810283e1ff1bf0aefd3cc282e0a0a82968068fcea41b630a6d0297c0ada0297e06a8c1bb8770193e95b1ad55cd7e82a0c4201002a01fc5d853110afe82aa20096321046f02bbc0a99c29bd0a6dc19a907dec283707e841b600ad94297b0a5d41bb507de4357e5aa074d423b706cc1f8c29b106a80bf55c14d93f0007d0a60a3066a031740a6d81f7a0a6f01b3f0ad90297a0a5d01fa006ed01f78096a41cf60a4d0a3c2aa806add3ac29b00a9b1f88600295badcb4007b0a420d0aa98e90ed01aaa065b01e830a4990dc794de837218a0106cf429b9066941f790ac9c1baf068e4297106cf0007e0790a218e88ec81aa8065a8b0aa906dc2bb74f5066a829ac0c6b10b41b647be0a9a01b3c21a540a0419a30a4bc00a010e80ec01aa606a9c90afc82a7a6e11f71af42c0829b4066881bfa0a4b9cfdbb1cc419fe001d81fc28080afc42a796e01f61ae0cdfcebc1aa506a9819671b4078c42aa1 (cond (Nat.blt j 45) 0x1079a818660a7e018a2071b1cf81f2a069c01efa7320a5d801c3a03c4d41728623c07f9437258a01079d02a740a9d82c2f076c02a660a7901ba97312671ffb7c962a04206a94187f071a5eb9cede801f270a5c41ef700d283b8395472f2651fd23907f881e720a9d01ba71f70065320042a710adc419201a10030aaf001d12b30080ea076980209b8020b00642020401883f30070b1f40202a620080b70080e64fa0070e7079a40181dfc0050aaa40102af000323b00223c003842fc2ec1902abd7d80a09cb1e71e5181a710828a10a7c429ef3ee0ae5a8069901a371e1063b87a800ba0e0285069c078c79079977818c7bc2abc066f01bb20a8c18e1ac42aae10fa81a633f306cd58f10d87b07a72fa1968100ecb75050e58fd0e18d000aa76a0a0ec00b618789a7c46ad0c19b808f982a5da4283a002b02d42d82ec2066ddd85e0d8cc2aa9496e07a82a2b06dc5ab190aadd7dc1abb06cc18ddda01abc1e71e43ee766774070bc1bef77c3670690a4fd0d81a8aac1c7b434002ac2d1d098c82aa80a8a915b70619441be1e00a08180aad87fc287a07e9829ea0a7a0f9c1c2e0a77733e47656361e3002a82e42cd05b60619031bd1bf07ffd70afb01bab0728c1ca76f33e60a5841d2307e941c2d068c4299681bfcf8c1a3cb7c862a046e078400a80ae0b1395682ab317f2828770dcac1ffb5b4 0x1005084904c4cfc0181c421c2dc0181c44653962b040141a5fd0010183a0030ad8c0082b6c00495b0fd06b0fc12912b0601213dec41a380829f922f0a7cc9b01de3070dc2c3a0ac9c19e2079fc2a2f06f9c1be033633706bdc1fa92fb070c41b690678cad8adc07c4a84a03ec4943f1a7091c1de8181dbe0a7d81c360c1ab906ef6e9f21ac133433506bd41fa706c841c2f06d9c1ab126333701a7dd604983e47144076f029f40b0d41de60a6b01fb4431070a029fe6fa0f30898d2f81ab033407ec81c2e0049419c1fa30a68c1a3007c9c2ae721a760a0407de0f60abf42a2906fd50c01fab06ecc0703f81903d44883201bf606cb1ea81a3123300a7530041e7f0a89d9e81bbf2f332e00189b61a0fc0f31200fd71cf49cc8ac606fd057a8068bc8a01ab206fbccb818ad0abe9e9822f20a6986bdf8c1bf2071d9eec00f20ff0f70616ccb41e6322db5c962a04aad9dd1e617258a81079ec1cbb072c48b8eac1bef07e9c05945c3e03e5879b09e901a2b0adf07988908888841beb73906fc02af60a9b81e60069cdf948a81a78064b418f61a91aa07e888b4192c0021e5288840683d9255c5c3b41e7a00a6520042a7526007fa429a30c8b4891e889c09b02c7b7361ff068902abb067981d6086502c1060c129c02c964e4c3a8c203079dc2a7723e07f9c1db90a6845b7c963a042ae4))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 3 4 5 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 10 11 13 <;> cases h 3 4 5 <;> decide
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
