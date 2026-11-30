import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,true)],[(3021,true)],[(1400,false),(2749,false)],[(1400,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004e84f403b6e8c100300ecba504013606200dcba204013700edb9504013200dba950402803f6e10100800fdb820403d800dcb8404008800314008800a4c0372e08100494036ea14100600cba8004064036e6001017000009f04032e600100800dcb74040180372dc81003ec03b6d9c10000002bc100dcb640400b600eb9620400b400eb9600400b200ba9660400b000ba9630400ae00ba961040342b002e6194100d0aa00b97650402c02a5d941001bc0321d841001b402e1d841001ac02a1d841001a440098765040067000001f040261d8c1002e403a1d501002dc0361d501001dc02e59501001d402e59481002a802dd9401002a0029d940100298025d9401002902ac021d9401001ac02e59101001a402e5908100294021d51810028c021d5101001e801d95181001e001d9508101f00b96360407402e58d0101b00b9632040000000f04021d8d41001d0021d4d81001c8021d4d01001a401d94d810019c01d94d010019401d94c8100c00b96260402802e5888100198021d490101d00765240406c01d948810000001bc100b96120405801d9448101e00732140407001cc848101a006321404060018c8481016006321004050014c8401012004321404040010c848100e0043210040000002f0401d9408100900321060401c00c8408100000033c100000bf040000008f0400001fc1 (cond (Nat.blt j 2) 0x1006b42e5d4e01009c83e1d4e01009c03a1d4e01009b8361d4e01008b82e594e01005d4372d0e01006842e5d0e01008a02e590e010099021d50e01006e021950e01008e41d950e01005805a4372e0a010059c372dca0100594372d8a01007e836e58a01005bc2e5d4a01008d0361d4a01007d02e594a01005a42e5d0a01007c02e590a01008b021d50a010088c1d950a01004cc372d8601008983e1d460100890361d4601007902e594601007882e590601007f821d50601007d41d95060100494372cc601004c42e5cc601006e02e58c601007d021d4c601007ac1d94c601004a42e5c8601006c02e588601007b021d486010058021948601007841d948601007a436cc86010079c2e8c8601007942e4c86010078c2a4c8601007842dcc8601006fc21cc8601006f4298c8601006ec1d8c8601006e42d4c8601006dc214c8601006d4290c8601006cc210c8601006c41d0c8601006bc190c8601006b4150c8601006a0361d4201005a02e594201005982e5902010068821d50201005882e58c201005f821d4c201004f82e588201005e821d48201005c41d948201004e02e584201005d021d44201005ac1d944201005cc20c84201005c41cc84201005bc18c84201005b414c84201005ac10c8420100000017c100fedc504016500fedb104006c00fdcb00401403fae941004f04fc03b6e941 0x13a8edb76090400e7ecb76090402e7ca9760904023cedca50904037d3a0edba509040266ecba509040236edc950904037aedb9509040232edca409040373376edba40904022eedc9409040372edb9409040370edb64090402f72b29876409040226edca30904036736aedba309040222edca209040363366edba2090401feedc9209040362edb92090402e92a4987620904006698542090401f6edca1090401f4edc9109040060985310904007f9843109040632e48424100aee1d884241001e661084241008b83fb2e201008b08d43f72e201007f83fb2a201007f83fb66201008943fb262010060fea988040103b2a62010000000fc10dca9880402bd2260dcb968040147c002ea148100322e00b98520401f72200dcb8580401fe0dcb7580402f10fe87580402ef0fd87580402ed0ed87580402eb1bf0dc87580402e91eb0cb87580402e71be0ba87580401f00dcb6580402a50db9658040087f802361b40dc8658040087f402331bf0cb8658040087f002301b10ba8658040146bc02ea10810031ed00b98420401b61bf0dcb8480401bd0dcb7480401bb0dcb6480402700db96480401b70dcb5480401e30b975480402a80f875480402a60e875480402a40d875480402640b965480400c5dc02ea0c81006806a4372e0e010069c372dce0100694372d8e01008e836e58e0100684372d4e01)) (cond (Nat.blt j 4) 0x14b54b8fedba3904037efecba390404b14b4edba93904037aecba93904036aedca6390404ab4aeedba6390401ed4acedb76390401ebecb76390403ebea976390403e9ca9763904036cecba53904047f4a2edba43904033aedc94390401a2ecb94390404253e0987643904047747aedba929040360ecba929040330edca629040471474edba62904033aecba629040332eda96290401af46eedb76290401adecb76290403adea976290403abca97629040320edca529040461464edba52904032aecba529040460edb952904043eedb75290402f6edca42904043743aedba429040320ecba429040436edb9429040138ecb9429040432edb7429040430edb64290402f6cba64290403b537098764290402e4edca329040425428edba3290402e0edc9329040424edb9329040126ecb9329040420edb73290403feedb63290403a536098763290400fecb943290403f53f8edba9190402beecba9190402bcecba619040133ecb76190403ed3f0edba5190403eeedb95190402a6edca4190403e73eaedba4190402b0ecba4190402a8eda931904027eedca2190403bf3e2edba2190402a8ecba219040278edc92190403bcedb92190400beecb92190403b8edb621904033f2fa987621904026efedca090403af3b2edba909040278ecba909040268edca609040274ecba609040264edc96090400e9 (cond (Nat.blt j 5) 0x1876a92b04032d864a92b0402ec854a92b0402fc873a92b040327863a92b0402e6853a92b040325843a92b0402f4874a62b0402e0854a62b0405612f0876a42b04053f2ee876a32b04033383a952a04033183a652a04032f83a942a04032d83a642a0405354f0876942b0404ee873942b0404e9863942b0404fa52f768652a04057b437652a0404b975b971a04056075b961a04053e73b961a04053c53b961a0402a485b931a04057975b321a04057774b321a0404fd2ac876a91b0402b9843a91b0402b7842a91b0402b5842a61b0404f52a4876a21b04056b96a321a04056975a321a0404ef4aa876921b040565759321a040539437651a040561547321a04053f546321a0404e5274876a90b0402a1843a90b0404e1270876a40b0404bf47a876940b0404bd768320a040529317650a040527217650a04052b52efedba990403f4fecba990403f2fecba690403e2edca969040267fecb7690402683beedca7690402664ff522edba769040463fec9769040461fea976904043feca97690403b4edca9590404f54f8edba9590403beecba9590403aeedca6590403baecba6590404ed4f0edba9490403b6ecba9490403a6edca6490403b2ecba6490402294e8edb7649040227ecb7649040427ea97649040425ca9764904037aedca5490404bb4beedba5490404bcedb954904037ceda7549040 0x4042e874ca3b0403fcb9ca63a04042a87ca63a04067d42a876ba3b040428874ba3b0403fa854ba3b040677424876b93b040675422876b43b04043584ba93a0401e73f285ba73a0401e543184ba73a0403fa87ba63a0403ec85ba63a04042b84ba63a04067e3f487b963a04067c3e685b963a04067a75b963a04067842384b963a04067674b963a04067454b963a0403fd84ba53a0403fb84b753a0403f984b653a0403e287ba43a0403b485ba43a0403be87b643a0403b085b643a04062d3bc876a93b0403a8854a93b0406293b8876a43b0403a485a963a0403e384a963a0403e184a953a0403b087a943a0403ae87a643a0405fd5b8876943b040669547653a0405f9876ec2b04066edb9ea2b04066cdb6ea2b04066adb6e92b040665668dbae52b040666db9e52b040664db9e42b040366b94ca2b040364b93ca2b0405e7374876ba2b04037e864ba2b040364854ba2b04036e873ba2b0405bf36c876b92b04033e854b92b04037d843b92b0405b9366876b42b0403af83ba92a04012b3ad83ba72a0403ab83ba62a0405e875b962a0405e674b962a0405e454b962a0405e23a383b962a0405e073b962a0405be53b962a0405bc43b962a04037b83ba52a04037983b952a04037783b752a04037583b652a04037383ba42a04037183b942a04036f83b742a04036d83b642a040573322))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4056b060ab6dfa5ac1015a72dfa5ac101ebf61fa5ac101eb61fb29a8101eae1fb25a8101f81ea61fae5a8101e9e1faa5a8101c95e961f72da8101e8e1f729a8101e861f725a8101ed9dfe1f6e5a8101df61f6a5a8101ded49a1f2a5a8101de549a1eea5a810138f72bf96c101387727d96c1012ff73fa968101f95fa36ebb16c101a83727a96c101f936e7a96c101f8b6dba96c101ef5f836eba56c101efb6dfa56c101ef36dba56c1019d372b996c101ed5ee36eb996c1019fb2eb996c1019bb727996c101ecb6df996c101ec36fb2968101ebb6faa568101eb36fa9d68101eab6fa5d68101ea36fa9968101e9b6fa5968101e89e86eb61d68101dfeeb659681011d772bf92c101deddfb6ebb12c101df36e7b12c1018d3727a92c101de36e7a92c1011eb2e7a92c101dd36dba92c1018b372ba52c101db5dc36eba52c1018db2eba52c101db36dfa52c101dab6dba52c10188b72b992c10188372b952c1017fb727952c101d8b6e7952c101d836faa528101cfb6fa9d28101892e9b252c101b8d1c21dae92c101b851ba1dae52c10118216ea5281008cd0fa16e9d281011a21ee99281010ea16e9928101bb91921ee5928101bb10da16e5928101ba9d6e5928101ac51821daa52c101abd0fa1da952c1010f21ea59281010a216a5928101c836fa9ce810189e1f72ce81018961372ce81 (cond (Nat.blt j 8) 0x1017c97d9eb8bf8bd92c1613007621080529ccd405f05f412e0664a643000e964505d52a4ac11f475a942a07a50842410854218041d9086011e8eca64290405e85ec061c5dc9bd9ac0ee3b298ca412352317637372454a5e9621090449150d886c147b59d0ea4ac101cea58a81543962b05ffc2ea5520101ded518842812e2eca6219040752a91b043074210804e65000cadd0a986c108743080586d967f01ce98868100652130421cc42016f3752a60b045324742a60b0421d0c6011d0c5482c1459dc000754260401d5084175a964a04c5508281e9642090403b40ba7438046850dd886810854318040768e96432907a590864107643080415084201754a62b0599c01950c41435210a0402594d012403a71a7a7c964a04215042010ba74180505cc828101188489ce948681e965219040768ecbfeab040573dcafe9b040061e76ebfa6c100187aedbfa9b04057cecbfa9b040061cc1876dbaec9b040576edfa98a040567dcfea7a040565dcfa97a040061bb6fb29e8100186cdbec97a040061ab6faa5e81014f772bf9ac1016914ef71ff9ac1014e772be5ac101fae1ffa9a8101fa61ffa5a81015fc183edb7ec6b04077fa97ec6b0406f4dcaea6b0405766f2dc7ea6b040577060db6dfa9ac1015d72dfa9ac101eef61fa9ac100182d060c36eba5ac101bdb2eba5ac1015a9b9b71fa5ac1 0x403aa58c11ac1aa1a61e61e40fdb738043f6dca010fdb748043f6dd60162253a5204e44bc06732e2aa7f84402e98d810a21b71330653d8ea50a8163a952a04a064ecac4fadd4ea42c174014c8001181d8c42010053100058ea48681060d02890cb2cfa4ac101298c91fb861dd28c35e80f166382801dc2c506401d0c8c12b54935577a701290c89fb00298c941621a90b041b58caa42c1ecb632905700ba74205f8c3843e1cc601065631a90b044f7b2d94a410bd74b631a05d6d8c681a63e92b05eb4371d4601072601a428fb2d90a41282a0021d0d4174b653a04150c82010874108040194c4c1754a93b05df5dcdd4ea4ac1415320a04046e15f814441d7a990ca4149d6d90e810b7778011ac99402e9d481783fa98e012a774ba63a05d7ac7740dc753805d79cea50a81ea621090500a7531a90b0402e94c0129bb42911777ecb620905d4aa42c100b7521072d7a4ac165006a15d7299281754b62b07a99082410a70018b86f70a00a101f89ced94a81fe95209072dba56c1010d8a73b621a051cb6e92b04e00019480c14d0a65e92b04b009421305b0064203041e8dad6062a9bac1d01d4042e00ba732043fdb26b75ba63a05dc1ce1ae9cee98a8173a952a043b3b2988241ca6e92b07fa484241009521305cea4868173d067eca65290450ba65380400065435051531620b04210c4201)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x42ec2fc00bb16b74a653a040722eca7529048e419b2061c5d6a58a81146b170dca738044d9bec8e59e439c186b1dd2a58e81060c83b04ad9f16d94f8595ce990a81001bbfa594a41fe9620905d6a58e810a9653804484182c0018ee7306f3066acd8cc8d7e96310907b2cc42416e7067a819ec060d501c894206606722d1a10018645723aa37a33232a06d5a056a00b4313057d4b948b41d90c601965a32b07aa590e417762f04bc7fa00cedbbc3060fc183d3755695656f9229eca96390406ed0668fb29d4e4133806681ba1bc094dd78488032a598122517733357d0dca748056894a90d1d298868137d08196e7f307f0a3004e9d5298ec116106194077076e4ee6e21c197c215b0cc89065e9b99ba8a2dbed691598c547621a041835e96320904b5561f61fe1fc17053c5201f434dd83e85995b8cb0ac8de04f81e41d0c820136beca74390459859c5a0076b7694e96bd00a873104197600a753105594cac02e1cc41065c9af9b8819e028d00ba750042e9d52016f153cecb732904182b69297b258ca412cc0096313047ac7cc7c47bc5957f53d47a43729d60136a0ee13a5623202a636c0064317044c7a590424106b13a33e001869007531504014c408100bf9ab9ac91d16d0ba01822009632507aa58ca41fe963290439879c4edd69886811be5660e42f4012d5acc18a46e61bb6a96ad 0x418bf0619c6cc7d45f01c06d801bd1a600e96250468c07a077c2ba5b410ad8ac02882dc6ec5fc6dc7a06818e031a51770ba654804192d1b41ac0018be20a2405a507d3daca7e95b041cc18b806884187820f815063d14887c8dca7e54b041b79508424101685dd4acd6d4ded8ad2e5ab54bdbcd59d6b4ac41a2a063a418e577977d74e00653270418b80a965280418ad00e965507a5484241e953109045cd0901a818ec56c4fafe9650907b259424100965030479c7f4a8dbfdd2a54a81072063eca7549069f255281e9542090418690019ae76c062e019fd062f1da0a99b994e9a814897f92b16a0db9000a975204a8c18c18f90629fa5948241069846cfd9484241e65210905485902c1521a90b042a59520112a17c2b9ca7e65b04ef05fc18bc06643ba52a047bc1821e97f65b07fa590241cbe974a04d986c9d0e58ac11ac0608d950c4241015949d402e9d5010ba7538042814c5d82c10ba531804d3e73e5062c418ad543762b054dd90a8153a962a045b46ac019084c1141f8785cfe96429042a590e0133b431620b046a8053923b29d0a411821d08601317420a04ca8688053507f606e401d8c4010750ba731807b29cca4101c9498d6eda8c98419ba061e4187572924a160386d48e4b06012e13f732a90b0474c2e98c60174a631a05a916f9598a0c183a0bf75a643a05e066a8182f) (cond (Nat.blt j 12) 0x40060a01aa7063f830f40a946a5b952c1063ec006390182600ea96704a236a96e52b048d818a4ea96519049a96ea5b05790193c062f3a9484241fe5210907aa5d0a41a96fe5b04cd0ac9d3294a81240061d018ba068c1ff019305201ba0628931d5f02e3aa594a410ba974804187aa97e65b051001a41bbaa594241061dc05f826610371d0e012b32a71a9d398ac1031d398ac174ca62a07f98842412ac001a237e57e97f35f7eca962907b2a59241eca9659042ea5d6014ef062fcf8c186b4c187100ecb75044062a39950c6411ffca9e65b047fc05e90a7631754962b0403729d811f11a11f1d7992c1017941a6e064b419297b97bd2f72f566f5f94fd3bf0652274428828c48862691260b44213ff064d419311c29829c8247d0a0a800964250437294e013e3ca5e64b047b39908424100bc97d0ee99a93e1cc969819fa12a466464064c0192c0853108042802854dd886810ba5438042887b152a58a813bc4e0753962b047941865421760b07d9084241cbe975a042a5d0a01e97f64b0405b57a92e75e93af5e12e5388e43fd0ec19251b721753343fa59524168889d00765400418a9068c01f5085942c1f542109042a590a01e96f54b0405ae067a1c2e05e20ac0621029d2d018e206190181e0660653ac1f8067062881a1950842411fb07774a962a0400a97ce9431ba1a51ec1bb 0x1536210a041a270018a2069cc18b53aa061e07c01f86981b2d067a019ec0e01ed066b93b93a819f4067c0fea631090420b3241e9f01a893a019ee4ec067c819ac06ad01ab6062800190c4810096435051d91d0bc0b948e57f818ee0a47360b5063f85879950ca41063d46f02942904e4ab81c89f819abec7532907a9d4ca410dc754804cb004e10679d39419eb06abc1879075061bc2ac1c81afc60192f141b819ad57d23700642120418fe00a642505fd42b91a50c5d82c11620a1012f419e313e278064c419a3192fc4e418a46b3019d819e2067981aaa061d01c0186a2780b80a606d06bdfb2d952414802e99581064a10536421a07aa590a4146846a27c061fde89ca029d50dd86c1ec75429042d030b312e22aea7542904bfc022a53ba62a0418f700ecb550450dc54380715398ac154ca62a041e0c8c000dc75404dfcc8e95398ac107500186306b9baa595241064c98f8243c501871064d1f802ac0501861ea9640906a590824100a964306a5b992c1a96ea4b06a5bad2c10ef673ea4210907ad084241065bc3753b42b043f0186767600183718196ba96e42b07f908424100fe64504ee0bc9d7290a811ef018d03c87c1d7298a811ed2ef2e3062a75e62b040631004210504182e066b019224280064201041bc183cea9620906a5f992c10620ca97580419c1c87983a8af29d7992c1)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1061841aa972566772d66b0609509d0a41aab06abc1ab13f13eb26726926a2fc743b92b05d4ed8ac13ff06694decedcaf8606dd019b3335543b62b04db8196a652a91b072fa5968116e96543290406f22a906a89d6e992812f8366fe9421907a9908641cb6e94b0589006ed063a41a7d5ed06384ffdddd894bc467f967b06af018fe3fb3fd5e306a85fcc1aa50639493713f52f03257fb7256fd66163d0065217049108a48b41f1a0ccf8cfc01d90c013263391b401ba93a8d9573386403f9069e57a418bd3fb7736212ed14db418e5ec9621905bf1389fd018e03393320669150ea46c16821bf401a6d17600fd81a765e6062e8fe1dc17f8babfa58864136906f841a776233277f1069f418bd1bf1f43642f65ed2fe581a6b01b901a787ea069e86e965329045cba59442410076530041a67069b45ffb29d46411ef1bb2f9001a6f5b53c66733324bf4bd008542604021d098108521080421c842012f5247f006ba004210204cb8bd1884cd441f6a7c965a05d4a986c11e62f31b201ad99901a665ac066754a91b042150c2011f517deca721904c850dc84281001a614315b9068dd6f7b2948241b7d965a043729520100fdb740552a58e810fd752804196775d964a0401d509412fc2fe001a385a8068f01ba4061f018a01f10b9ea96219053b4aac3a41b6373f5730ab07c7ef064edd4e486c1 (cond (Nat.blt j 15) 0x4adc206ab56b569cac4b9c32e847b062e4066a33ea96210904b991e418b7001b7e766064e81b35065dd1b003b2d94106bf41afb06bdc1af56654803b2584143c43a43646e2b200fdb7204accad18ec03fadd8100b975204be0a068556743b62b041a818a4067b8be83f9d4e01421151c4186b7e977376b6b16ad326081bbc067ecdf41a8edc19b306b70006bb9d7a992813643b2642a91b041b59c81bc006bad0b58ccf06263b452061d4186d66b66359d7a5928148ebea5908641499bd3001c3406bb0183e2af33c181bf46706245fc3277e006280187a1d1a9d64842811c1ae50fe750805d7a58e81181ab7067a42c40070c01ae8060e8aac192855ef119863380062104041bef7e95f732206580187500521000658e886c106afd5e6596886c106ac819e40ac0107b746106afd8bc02a5884106b910d01922064a95fea621904198025884c1962a41b0658a946c13f83f443406190183c064dc186e63a63250b905754c92b05484df8df3fa90864163ecb6ea4b04006af81bbc3f4065d0f06ad81ba306788d91137e065ebfa948641cbea65a072dba96c1a654329058c019a0a96521904006ac18805e003aa488163700fea9504c89a0018f1063ec1e81bf906ad41aad5fd07642f7a7635321ed9621904266040bf80063bc1aea064b10841e018f907442d7a56332ffecb6219042a484201 0x110ed402d5084101dc0df8ddc037b4bf069d4606a9c02d90c015cebd6cb6ea2b04ad874310e073b651a04dcc3b01b2600fea55047b004ba069c32fa99281cb4ea2b07fa884241543a21b0590e886c1cbea54a041aa0964a21b0659294ac173b641a048425429001ab6070fc03fa98c100ea65507fa994a41ea6fe5b069bf2ca8106d941af573bfea5209046ec1a74421cb6e52b050ed88681069c32d394ac114a8c02dd0841974a52b04032dc9016800064211048902e9906012407b206e8419e34b8066981c7f0668801884141ecb6319041c3306bb81a0efc0258c9c15f95f306bfc1af31eb6b56b106f8c1be1069941a3347dfea620905c068e89b0f070ac1aa2069a8f88f8cb486068b08a259698ac1fea650905ca9df81a6406af072761fc1fbea6f54b065e990a810091fdea7f65b049cb2fa9d281974a62b05d0e98ac1068f40fea965907aa7d96c106883d950ca41011b81bb206ed01c213f6fea6549042e994a01232faa5e81fea964907faa58241069b55c4e9478d086582c1ea9f64b042ea50a01025d698ac1975a64b041aa9fea640904898006eaddcd6dc1ab7675067ddebc18ef5b906afd9dc19fd06e956f41ae35bb1b9753a62b048d002e5d5810679c6972fa9d681964a62b048c1dcd5942e550e01cbea95a0655298ac13761b31b40ba742807a9fd92c1001c3446143b)) (cond (Nat.blt j 17) 0x42b81b71070b81a7056506ff81a33072f01b612458bfaa58a41570066c0196a063a018ae061a9af01ba63bf19aa1fb9b98ea14e94d94c103ae6a06643cef833e23b70043102050dcfaceddfa4040f881ab03ea1393ee653a92b07fa54ca416ae424001839068b55ac18650638c19ab376072d81c28069a94fc1ba90087436041b7c2745303a63a842c4233ba42f47a4693ff3fe4793f806db00068f01aad06bcc1b39072d01b6953d068cc03b2e441068a803aea44153907195939fe5194ed91e8506e950dc4d0306a8d48c2e460a8975a63b050cc1b6000fb19fc4a963109044bc606a98053706ccdfd4ec99ed9cffa98ca415204fe0fed848041a7d635104b01aa354b621a0552d8c6817c3f4194006cb81ca9a65410905952886c13b80627b6cb3ea2b04006ca81ca506a98a88b06df01b78ecb6439059c402d95001069e853ab46706832e67a06ce93d01920301aea069d18d0f9c1b6ecb5ea2b06a58c824170ed83d4ec9d2d94681019b01baa06ce801948581073c00194c541072c99d01b680fe963a52b041900278069f01b3000a9623041af1071e80150c841a965329041caf072b41ca906d8c1b3f37c693a41abf069fc1a6900b732104943f181ba206cc8f883e0e7c7e5cee94a817f2cf94ac1065f0f901afe962a50b050e4c6d882810138c1ab906ac41ae94360065421041b28 (cond (Nat.blt j 18) 0x1250ebb2d94e412601b20b3075a01b740e8070901d62fe54329041bf7cb6e54b041b8006a941aab072881ca000feb86041ae106afd6d86d05ac3fc1be2072074c48f01901ce4073881cc2d1d3fe42042100b754105d6ea5281442003677675064c4197773b06fd4a6f16f506fc41bb92d1d48ee59690ac106d8000064216052d41d7f075f6a50842410064315040250c9410076434041bee11bb9d6e50e81963a42b058c09a40074c41baf06f9d1adf4e417d06edc03fa9141249b32d790ac1cb6e42b041b2a53b621a040676073fd0a0d88019509c1964a32b048f12f4197606ec1aa9d52e8ec100b7523041be206fc0feea590ca410aa42e6f306cbc1ba5102c42d42dd4ed906814ba06c8938fb2d50a41002b41c94ed0868106bfc0073d41928063a818ae56052c06ef019439c03a989410f56b36b50ab0f606efc1be34b433406e9c4fea6429043f82e990e0166306bf5384ad0ce0acc047b33200a4213041afb975a42b0400bc070f01a7e57117009594dbcaa40061b01a6057e063d818bc06eb0196c6ea06ed0c06ef018a0066f81c3b069f55c8ee8ef50dd08d1cc317c00cba61054fcdd4a9c0664643a92b04dc036f36e3fe94319045ec00619d0ed9841bab4a9422141d90820173b642a07fa50824117700fb590aa42c13f74ad06db806ab7a53ab06edd4e5d52e4ec13b1001a39163 0x10c1c69113f019f900a6437041952f41c7206ea93bd3ac2ed5993cd4ad3a8076776146d5f700192206bd98d0192e066b13d81c6600a7321053e019fb00ba630041ba64eb4e7215893bccf17c88c12e539803e306bcd7e57b7b2dd4a41ecb7539042b01be9076ac73390018fc2cf801c2e06bc002e9d58106ca019b15f55e90ec0aa158b5685194fe8273f001aee33606eb01b760d8731804ce8c5d882810179419ad070a41d2b0ba0fb7396e96e717b16a0719cf87b2dd0a4110dc0306ec959828d59436dd0e01001c643b54f306da81c200e1004d44d01c2b061c4bc41bab13d001bb4070901ae606f90a06bfc1a22065a8192e5ec5e00076210041c394fc00e96430403fa99412ba2b9963e42b072df90ac173100b87210436dc86010d8721804c981cfe0ad0ee13607706ef8006dac1abd317ec1a3b065cc1939063f55bdd9c1c310d0901b6d00b7535057881b7a3240018e70d2ec23e3773070ac00064327041825008643005af93bd086a42c10064320041f418fa081b684ad07906a98d841d3d442ac1f81c260002e98c8163ba42a050c99cc1f0006ec01bf096a642a0402a59141181b600801c1bb306d841af65e1075ec1d28070cc1bb706e9c1873076c81d7e075e419b5965a40b046acf6e8069983c81c226a200ea42505391995163b942a040063cd697b2dd52414e112c06ea8c980))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1064d97a97881841be406eb81b6d77e672fa96209042881be54f80728fea590a41fecb62907fb2d964159cc14a14901bf85a157e52b5a2001d22072841c6d08336c381b3d0603c0073d01cf70aa00193966b0699418e7069281965065b419e306aac1d20071fc1c6b5bf5c1c7d641a33681bbf193e10e18c58bd8ad8cc1bc2e98860177a00ba626041bbb06e941b6452f0729dd0ee8ac152a5214ed52b4ec52d578071886a53f42e15dc1be0071a88cd3d8d4fc7e60065430053e49943bc0064d01c7a6665ba4819be061b02681b616d8b80064cc36655b9068fc18e1063101967066f41aa5071e402dd514107d06ed81b0e001931071dd98d6dcf068f418bf0610ba7218041964066e81aa206eb0db18a18a836dd520106ecc1b7d0692c0073a01cf5071d01c6007588cfc1bd48c1b3006ed01bbe081c5006ec880f0106001d6106e06ecddbc1c7d76d071e5dac1c7100a9633041b2a4e44792ab2b73232b22e8001d3f520070dc1b01bb1769070f44bcbf93a81b290ad685f81bb53ef348a01bef06ebc1b7900a65350444e306ef81da706f98fd15bc5cc4e80064a5838b06fb402e9c88106dd81bac3ec06bf04074f1d981a53841bae081da506f90fc95b54e05c41ba63a213816b0b716a0b807180fbcc9d5a85b93d0000b7543042a40064953e52f01af9637069dc19af064e419315ab (cond (Nat.blt j 21) 0x167c0e1479fec632907fb194a414a44f30d9a803fb29411781f766d42f0e2029d718ec1a7c653a041cbe5b3001de50bd0b74318059f11dc1c6a16033f13f06eb8007aac306d06e8da5a106a941de3568081e2c7a310cf8f06eb44f000778959c1eaa621a20b041ac1ba1615fd1c41aa3477141a7d007543304c001dbf7ed073ec28019297f7ca96529041bf806eb10068d8056f5ee00a5203051bc7941c62001a3b07965a9754329054c5c82c10db531804ee2d7298e81068f7fb298a4106e880076071849072b5fa41bae081c3b7774685f1032a590a41360964a20b041b7efeca64904c5d90281b7ca63a0436dcc601015e97901c2da96542904006c06ffc18ed0698dd841a2b06adc192d072a45ec1b3300a620304f076a002ea498106d8c1da97b7574142e86c51537641a06506882c115d6e50681001c2d068941da3070add9dda402990d412bd06df436dd4e0100db75404ba436d50e013a10689c1b6f067e6df299281b5ca64a041dc1bf5437610a0418f0961a20b040079915b072360789018b206280182c067d88068c019f006c901aa87a87aa23773067a00a420304ea41cf50042100048dc1d90420106f8c6855901bff73b436210a04ac401159c29884201077f819f8061e81826067c94988428106db819e906a8c8c14d99cc1cef0738c8c8af41bf5001c721819ac064f01938 0x401d8c48101bf01c2f7fa078d05d55bc1c20072981ea307bf81eb0061981eb61f107bbc5943f01af81a70096423041c3c06bec1aef654ba3b0596e50e81075d6a50c42411a65250019fd06fc41ef972f077a81b6f06a9c1a6b068bc8074f5fdc1afb1dbbdbdc1ca1070a97c56d0cb46f9cc6a42c1623075c86cc6d1c899c148c1cf81240043101050c6a42c175a941a04186ffe9410905eb00729069941875074fc1a297f106fac1aa1064bc1b23066941ef3081bef561060ec1d3b4334b3072a53dc0076eda8803aea4c12f800fec95059e8dc40067cd4c01caf079c046384aef543109052991911e12e10c5942c101c881a3e061b81d3853a060e81d60065b8e4ed063d800789c1e230788402a580c10b731ba60a041eba073cc6f01837060cc1831074f41d39074c50ee98a813a05e207300db7340419bb731960b041d24965a60b042ea5ce01b3ca62a041c651401d0c4814a10728832a62f6ca975490419fb06f9c00760774a306100db0182f0db431804036dd101001c25077d01822074c02d4707af01df211406b141f81bb44902f6064f861687b663054ba63a041c33202071cd7801ceb0609c2c594a0001c2307ae92069077c81820074b8193c00a762704029c80c1431720b04029d8cc12f01627b062a0e596882c13c19a90600019b807606eb01cea077b1fe81d28073f81a6c6a4)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106b84706d851ec1d6500a9321041a24516320a041df1008071886075b802a58d415acea93109041daa07bd018f006aebaa594e4106b940250c4c1071b41cbe060a959c1a24569075881838003070f403aa59415ab078942a81f3a22d3bc062a018a406288ef44c81dae076a81da246e001a3d079bc1e7107ce4307ca81c2d2f722c0629c18a1076b41da10658cbd81cf307385caccc4bac1ce94fb2be07ae81d31073e59c59c8ae8b865ce98ac12b4075912d81a2c2b1001f370f90c8abfa98c64107b84187e728073801cbe072a01c675818a617d07adc1cf667f4fe5244f51c1cb826a001e6d07cd43076841eeb0639c186d0619c1ab15e806ce41b3306a8c1c6607ca00250c8c1067c05ec1d70076a019ba1bd560074d01830072d88a00070f01cb9075841d691fa0f500ecb95041f320096321048995d06c88c88dc1b357236ff06bf41af5072e41ca3071885e13e4c07ac81d37073c41cb14ff73b73f00b7423056d402d8c4812275b9074e41ca70dc741805780cbcb9979089fb2d4ca41072bc02e14c4100b7533041ebb074ec8fea54c424167374c953a05d2e94e81768fea531904007c981eab1c61eb078e01c65101da0b65ea4b04187ffea432904007ac01cad72deb63109044b84003fc5a00078e01f206fe571072a01c3107088307ab41d682bd1670fe072a9ca81eab12c1f3 0x1072ec1c79071cc025940416e25a207182dd328ac174b952a041ce3754b92b041d7167b5709543109041d326e9a96520906a5484241077a0007eb53dc19b3066b458c1d3513857bb75c64b0459439c1da40e3524070901d2e072cb2a59424100607b801ab2271fea963904cc8ccd2c818f70759c18a1077f559dbcbd90c4241431960b04ccc2ea50e01001981c7d0f50729c1ca97c9e018f3077e46ca96549043fd2c2a5bb16c107ca01dab06897fb15064107c8ea5b152c16ea074fc2d4006a901841c78689cc18e8077a018ea077c018ee077d01ca20f0079941eb6074e01d223819a60feb7380474b74a84e953d076bd5854c5902c1461074f018766e753de64310907190c4241074f2dd7992c1a75c64b044c1cc8007b8470097623059071c1226b063801de0063981dec0e8071f01c7a06fe8d06ae9d881da4fec653904482a5f196c1439fec6409041cef061bea5f192c15396e8074c10840501c6b3499818bb076ec38c1c7700ca963041c7407aa01f72469a96ec2b07fb258a41a96c42b059d3fb084241075f8031084c10d2941b2bca97329045e41d7800c0718c523e062dc18b5076ec1cf7071b725d4ca41753942b05c8c1b3913f060ddd5258ec16773fb0749818625336bc002dc1c6b071a41e7d07ce01d75075f56d2a5bb0ec100a962506a5b0cac1076c3fb0c824107be41875) (cond (Nat.blt j 25) 0x1141b3f063bc18ed1ac072d41cb106bd401cc40c106bc25c6902c126a16006a8c1e21581eaf651a40b0400768dc36a5904241078c80190840153c00a6201041cb80ef07ea81e62b73ca2b041e674be0755bf09fa4ea8dc06883881e25001f6020025d91c1281ff72271a21ad06bac68002994041964a40b041c790728edf295281b75ca4b0695084241077a80074e81ce107f981f2707fc41df5076bc18eb00643110585bb5cb8c1cb607980947da74310905d88193f9743109041a7000a7603041c6b3ab074fd3d802594941067d01c6e075b81d7a073c96ac0299514106bb41c63b7ca65a06d729d2811a01a1001aec072e018e02b5078c018e23c1e38076981b41b01843f16cd0074f81dec06407c801fe807691ce8e8ce075073b818a62c1dfe067c019ee075d81d701b29884241070fc2c0d983fc1df35b5077c5cc6982c1421a60b0418ebb3ca42a041e2200010c40c1a97410905a0f55ac25d0a2072e41ef907f865f29928117a1790db741805ebdde4cd8ce03c0d994f54b95f81d7f17736d060ec007be9a07ef8df0b98828cbccd41b6e07288b6ec5ac7ae071a87b85dcd073bce88e00a975505a9d0a975209041df4001cab062ccaa01e23062d402150d81078a81d787c3b9696990c4241074bc1dbd401eef07ee53c43d9dd47a4d377ca9620904025880c1962a20b0402588141326 0x1b7ca53a041d2d531a20b0658e882c1931a20b04f079f19dc18898836dd42010db7518041842865517630a046d41daa071ac1af50d851080445e176dd2810a97e7417630a04007aedeb8bc4193d001daa00cb765042fc1f7b07aac1ff5066ac19a5007531304cd42835079f8d2401d0c4c100643130401d90d81066f41eab2170759419b9431a20b07fa90c641073ec18efb63ca2b0436d8c601001ea2066881f700a0cd995da46075806d72a590e41ca96329041dba075e4193207a901b20766065c01bb8078f81c3a570754932b04006ec0182607a88cac008b84af81eaf07aac1c33070c4196b106077001f6c0a0948841be4079f01e38064b8192c00874340446e5075b74ca3b047ac1cec641a30b04007da028211fd07998500a6321041e6f069fd8ec1ceb076c658a8c2c106bd905d882817ad001e74065d01fbe070a81c28064fadd728ec1079dc884cb151d8c6817ac7aa001cb906fd58c6902c12a9078d8007dbd745a23727012e066e41f3d12906becbe92076cc1971072ac1e7752950c4241077983063d018f2072e81bf6072d9cc6502c1069fc5888c83101a2d006b46ad0073881cb2072497cc6e93a17a8007dac1da9281ce14cd581fc3e01e7107ecc1e6b2c332b962a40b04de41cb27f2063b88c86b41c17c5399cc57a0b001da7201cbf0f607ec41e692514e606cec1ded))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x41eec1e6060ac385d52e8ac107b85e940195044142307af018fe12c7a6004c0187506cd442642e506afce063a402590981075b0025900c1001fec0ba972804025cc8410094327041a655bc009432005d0e50ac1128061b47b86cc7c07b02b4e903847a01e3d3c1d65076dc60ab078e4007fb01e6e2f90a2c067bf32c36f07fa0d91212c108e6a5cc424123600b9732054078d8006ca41eb92382b949cee50a81062f10064e8007f8ccfc1be5341e692f407c8c1d63066ac1979065dc1bf3072dc1d3b071dc1a3d06de402a500c106be002a508c107bd428419ed67f066dc1ef952d10e00b9730041eb4078c0288ad46f802988141001fbc0a2996f878c4f82881eb62311293b2078f9486902c12fe07afc007988bb41fba124ca96409048a41b01eb1067b549cc590828107bcb150c4241ca94209041e640fd078e048c1eb066613806f916e000f60fb06ef4186f060eccc803a9914142f33d227fea4209041ea9973a42b040077901d390a31c8993fc1d4029881c10ae1b000db019e707bb4286607ec428792b94fe065cc19710a97ed7e2067a41afb1bd1bc06a8c6c90ddef81eb10c1d39074dc1a61b75ca2b058f49b80631a20b046ec007ef41dbe07eb41ea366b0097637044d8029d8dc1009732304029cc8c1071bc1c6d0668c1ebd1732f23770691fc070ec1c31064f41e6df290e81 (cond (Nat.blt j 28) 0x41a2d6c1f2700eb07f41aa0066c800a0ddbd4317b0ea4d40ab07980192f078972a594e4107ad028b6001ca7067ac19e907dd41d290f506abc1f690028e93ef069901f64081f28297856841f81e4a9c1e22070d8288a9829c03ee069a41f6f0a3a028310a0cc1bef141e2100ca965041dc5c32990ca4157e079ec19ef1291c186d236c654329041cb61a36bd079c803ea081a3f07cfc1fc1eb507d06d27e2a0001a3e07cf81a6407da85b45c8282e072b818e60783235bb46d0a1c44988bc2e50c601238943a62b0419ba00283b07ac448c2bc1e6900976430461cf941a6007d981b7400631030419eb061945a05b428f1101df70790638418ad0bcfea6109046e40298854146623c001a3c07d881b700a09068c9a58997dc18aa079c069dab0b912b04dc1a3a7f107bf800a2d82a800a0d05a028246e20b707be81e41ec1e01cee077c81a240b507ce0007aa43ec29c2868078fc19e31670a0841e3d077f01a3b74ba93a0419e63bd0b33eb3f007bc01df0072b078c427907f07d74b931a041efb77b77f541620b04fc81e6a001da707694ad82b01f3b0ad77177977d753ba2b07fa94ca4107bd41929778068f4016007ce8dc1df41ef4006531104183207b941aaf2428627ad6b142c1350649dd2d94a81004f4018c41413b300963010402590dc1563068b81a2a00943020436d90e01 0x41fab07e8c7c48d84f91d8b30fd85b41e7b070075c461c3900259084106fc9d6e50a8122b2704320d86318041a2007f88cc019a207107aa763b2da81001f7e181c828a80a584cf41ee60a6075c8007df46138079d41d6b101c41ea00a29dd9459c1a81d6d4700677ad07b841cc7acee0377a12b3fb069ec1fe93f907fc41f7507bbc19790690a907fb4bd801950041009d04c0fb41e2b06cc4006e07bd01e7d07af828a47620700a4f4ce41fa207de87a029200a3f81f7c07c881fb807ed0197c065d84d51b40258c8c1963a32b051c0fac1d6c079c02801d661cfd80190c581774007643204ca04078a01e2612d12e0c010841c14260a4074f4062a0ea426067e003231b02e22f1062bc1f27001f7212d079a81981e7507ad8780293907ef01fba00543100659294ec1069b81f03d4007195e88007191c8800718c18b1001c620ba7528040071813d80070fc2e9d4601001c3d72b001c3c32d001e7d0f5001c3a360001c396f6001c387ef00286f4e700286e4f6001e3a00cb943040070cc02e9d101001c317b3002874136001c2f0608c00a1981f40079c82dc00a1c06c40079c0283f6fd0ff241e38079e4b0b51a30a49c28bf76575ba43a050c01f76b65ca3b04400a21050439c9c1191cbc36d942012e33af074adee41f7d07ca43001f300eb078a01de00e70e80c1f7c07de1d52d8ec1)) (cond (Nat.blt j 30) 0x4c1fe58c42417bd631940b058c6542c1065d819b0066a81e66078f81ae40ca642804a06bdc1ffb302823394ee90a8107ce8bcca1488c1f7200d0679460679c1ce706abc18e047000764220429b02bf06be81af80a0801ff87762c1f3810186f07807290ce4025901410f976b1fc0798419ab078e463651edd7252c11ff07db802419e100dca950429ac06788aed1b5086542c1062d41a3f078d419a70db742804d82df2552811b71fa07da401019be072f81aa60a6a0adc1e38068f8029900c1468330061981bc00819bc077e829a6072f01aa4062d4fa1194ad41f03061941a3c4670029a50a2f4884d0a5c91e02a8292e07cc41aef06bb428ae07cb41ff507fb41ec187f0bb3ee62a12207aac3ec4464062d03d90843b43e81a33069a41e3912972873ba42a05ce950a81078cc1ceb0fe00a4750a4ac296f0a706ba81fea0a2e81f2a061f02e189cc590c2812ab1a60fe07a9c1eb206bb41fb107bcc1af106e9c292c07cac28a81fd6654e212b063c01e61078fc39e59328ac1b64ca2b0418690dc9638053802f939c19be0dc731804025881c173c952a04025480c10028b10a5e5dbc1f41ec1eaa3850a5b01fb507ec4407f941aff06aac1cfd078d41d7775ba42a050868c2c17a3062981ef9420070fc1a7307df4007807a9cbb75310904296807eb428ad76b06d7b306407b9c1e42966 (cond (Nat.blt j 31) 0x5f73d0a97e55419f8067c81b3e06d8028644cd23b6a9612c1906a42c164a952a04019085c13bb07bc7fb250a41fec952904207dfc1f280e4063c028270659819220638418bb06390282f068f5eb948c0072068b01e6a07381a8d0981da2070c81b899c1fb60693ac7b90d853180429620688c307adc8fc8422b7c963a04dfc0b74c92b06dcf24ac17e037c001b01a260799018780a7c0bfd37b9067981b360a19019ec066808241d7c070b19d03610c6016744ab631920b041ae406b881962064dc0361d1017b2071bc18aa067ecf8c1f3f07abceb75c92b06594842410a08c0066068801e3e061c829ea2f935ecc19e006cc0283e06798197a00fec9107f2590a419642109041cb10043207052a51e81abc06aea590c4241064e418f3064b950dd82c1005430304015080c107190187f0a23b8060ed94aa42c107ccedf25968107fc018e296531090406819f4078c81866074c01b600a0a81cf406af0ff91f598880819ba0c06419f3074bc1b3f0a0a41cf306aec29bd2ec060ac18e777906c951f8d982825061f029406019f2073c81aba34284196c073a81e30066c803b258c106bf41aff0ba64280428220a0a957a036507dc01ecb8cd8c19e87b812464a950a041e6b0798e9d7252c176707de08a404c19ed078ac29b7073b41ab506398fe41d2906ce428233f763b47620183f0728419eb 0x1068941825062981ea3062cc1e3d073841820068acee81fa112314010c80814ef742a90b041ae3081d01b210677fb002a01a62075881b2a076e01ea04ef4e80a7060dc287433706e98007cf03e01f7d0a7069841d7d06eb428770a8acce82839061e41a21060840298c8c1078a029fb3f7075801b28076d81e7e4e9101df60c28720a6f01ba4062fccd41835092d18f828a44e6002941a3f079f41d7b06eac28750a8a4ce02837061dc19ff7ff062b429aa0a0bc1fa9062fc1a33062ec90029f90a4068f81d7a06ea828740a8a0cdc2836061d819fe3f5074f81b264e700a6421041df307ce03d01f790fb079edff418ab078d41cb97f80a3e0286b078a41db3071a50cc1a312c28b300a6521041de81840c21e7065bc193b2ff0a28018e74eb0a0d8282c062ec18bc003c82841a3b074ec1b23076c41e79060c02f8cc018ef120064c02835065d000f10a0068e81d3a06c881db0079e029a506be03064bc2878065cd3802834060bc3fccbc007f068e41d3906c841daf32d062d4197b06bdc021d0dc14be0a1d800f507d068dc1d7306e8c286d066c41dad0a88418ab74a921a06d8f24ac1ec92109040079068cc1d6f06dfc2869074ac29fd32c0a0ac186b067cdfcc1875078ac1caf7ee067e4ea01e710638418ea0a0d41a637b45290029fc078068c8cac19ac501e70073981d2a076a018a4))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x1067a4d074bd0fc00e4069f81dba06fa828b40a2b01e76073e82a68377067e01d6007af01b42876060e435d8c601062d41a63068f4fc8183d7818eb641a6507cfc83028e10a2f41beb24aa4036dd081183fb5d2015a98f24ac1074d7eca6a0428ab06797fb28ca410a7d019e2238074a10e000bd069dc1db306f8c28ad0a984dc0198286f062bc1a3d0a29419f14c1a3f07ce7fb24ca411428b6b74c93b04a8428b906f8c1e6d073c418303ea075b41a35060d418b7069241deb63a920a04b0a1badd724ec1433234066f47e000b8069c81d7206ce820619c1de8153e000600a8b02dc1a71076b41bbd0a29c2a3b36a0a1a418a9068c50a01d7106ce494fa541e27341e69073b4182c068dcf981831062c819eb068e41f33064b7c943a041eae365431920b041bb32828a1069002d01a6e077901ca0181e66073a9d060a41daa06ee828a40a8e0d9c2866062981a343e3281d66068b8182e062c019e8068d81f30062b7c953a041c7300a6434041b2c06ca87dc21508201522066a54f8287d7fa0650f51818ea531920b042864002bc1a69076941bb50a1fc2a33362602861062845068c41f2b075a41a29060a418aa07a9c18b7079841ce5060901a2f3be0678c010c8001153cc025080c1073f41ae7fec920904506006c9028784fd002ac1a65075941da106ec4287b502a2f33e0a0f4187d (cond (Nat.blt j 34) 0x10a2e000c6603ec1ab5077c428e3078ac1cbb07bcc1d690a9fceb81a2f076b4ec51d43941a7d103725920107dd81e7e07d80188ba02a300a2b92ac28e606b166429065e41a02a0011606ddc3e41ab3078a41cb907bc41d67068b42a7d3a5141b81a790e3c9e962a04b99886482c14c18b32bd067ec9bc0102069d8301206dd45903d41aaf07bb41d630679c4e8183c060f41b730a0dc1deb06fec28e5078941cb50a9e4ea018e706f9c1be30a3b428e9060f81860067b4187c0619000f406ab81eec075891081b743b9381920078901cb4068a02a78069b82f81bbc06ef900a3a028ec4a8730060f419ad063ec19e90100f306ab41eeb075842a773a60689c286f302a290a2fc29c50ac0a2bc24223a93a00bd06edcf0b80a3ad29c2b41cf9002a760f206ab0e941da4069c81aea06af803fa5941fe6542905ff01ff6065bdff84f01d680028330ef06aa41ee70a28c193400a5435044c8b0a0c02a723a113d42800b7544041be700ba544041a6c0a39023e53a4060bdfe81ff2003ac1aa5077841bf10a2ec1ee3074e42a6f37e6fc073c42e90c601061bd0ea58a81004b020e806a881dbe0a2c03401870462061cc1a680039c1aa1076f428af00c932504306d901bec0a2d81e78073f02a6a379067e81ebe0a1e0183b062b418b8b7c964a041a65068fcaacfd0183f079063b428b1067ac29fb 0x12a730297e0a5f02976067a92c550ee8ac11fc0688c28390a59c1a3d6e106c8cefe9521904683db62a041b29066adb8c293d06cfc0194c04183db52a046b52ca1b041fa602d8b286c107ca01fa40db63080658e842c10160a0dc1ae106b9c6b89981eb906fbc292327c0a7bc19322019fd0a1dd9d17cc19a7071c403a9494184db63a041af7066edcee54a81067a028360db65480402a59541b65ca2b04c9028eb001bf8073c81c7e078f01ef406b99a900381fe00a0845bc2a7a0a59428f70a9841bf7063dc01d48581075b001d50581072ac1eab06efc28f9063ec1aa375ba62a04374b621a059a4192e06b841eff00916a0a3c82a3c063c81d6807aa01bbc0649428f606fc829600a0a81ab4141ae067e063df2a58c64100a2103041faa07eb81f725e4b63ca1b041c611001459828ee0a8e018ee075901ea406ee028f20a4f0282606ac01e32068d9d6a486810a80668c29c1c6187db63a040082aa1002aa20fe06ae01ef6078b8ec41d6c6c30a6ac1ff407ecc5bc1b7e3b4069e020a3a82a3406f901937064a81e800fd06adc1ef5075ac2aa13b00829aa681fb206df4ecc1a7716e07fcc5d4282917706de428a5076bd8f8197c5f2061bc1d41dc1929064f8196b06594196e0a2e41ae7060e16b400fc06ad81df20708828ec0aa80ebc40a1e05802069f018ee06fa018a40a3a0e079a0b)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x428a71f5201b35078b419fa07aac1d3b06abc1df707cb4287f06cbc7d8ab81f21070dc197a070069941d250a1c47cc1b291bf0a2fc2aa01429bb0a6cc1a27068d1cfc1a6106bd41aff069ec187d781a3d06072f0a6a41b65067a819eb62b07fdc1b6952a910a07fb2442417ed8b246c1007c41b31078a419f607a9c19fb06aac1f6f061d819f90fe06bc403a549416b706d8019ea626072d818b10680a4dad9724ac1001dc1a8287806ca028a01ef2a707be81c30065cc1a41a3e073f87b8286a0a2e02a790a8c0ed15071981c6a071a019fe0a1c01a3a35ad41a2c0a1e819c80a4d1ce548681069ed1c9ffc18f907af41ffd07fe41af773b951a043b610e01081f377c00636e973ba21a0429a507ece546882c1001c0287106c847a0a801ef3070a4196c062068dc286f06bdcd91e00eb953041b3200fe95505fc5fc97ec1caf07dd5cee48681921a50b0400a2b01a680819f4068c41d6c0028ab0699c297f073c4286b06bd41afb72b769ca9621907ea5886416e406ba41feb07fbc1a7507bfc85f56e906cad628361bb42975066d654a842c106cc81fb228f001a630a5ec286906d9d50d882c12a58a842c1281faf0018c286406bd0286c1bb589cc1ee606ff0193f0a4c01ff50a0d81aee0a2902a65064c9ae0193173ea58ca415e906b8c1f2707f941fe9069bc3fb60e01072a81f245b8 0x10a2fc28b706d9c7dc20aba41c7f065fc5077d419b207cd41c69002d48b41a7c099c819018c1cf406107bf01b7806066e060e400b4069ec297d965ea2b041cec0a5c019ce9c1a02841fba06dd99801836002b20727119bc00b124806da028ae06be028a40a3c8292a0a4e029b40aacc1dfa546310a043062a418ff074c5bbc1a65068dc1c7f725065fa58fa8ac10a0c99b000a3bc01950cc114406d9028aa06bd028a00a2d828ae06cf829b00aabc29ea0a7901a6906a901d3472707de1cec1a700697ac0650a0c028346ff43f0ec9648041a41ff7962ca1b04006aec1ab543c4f6002a4287c1fe0a2c888088428aa06ce828ea0aaac1f0ae41d3007cb01c62066941ec1a704c1b6007ce01eb6078881aba075981a2a07dd0c1850a79829be068c81a3f543b92b05da5d981a6b0a2841aff06ca41ba906cdc1aa50640688c1a01b58aa44281b52c91b041ff3002947f028a606cd87f4ad41f28070f819a1077069b01b3c07ac81a2606ad81dfe0a5c81b300a39818a1068904a41afc06c984a1b8d7f019f6068e81ce2068b01c800a41c28ad1fb0770a2941b351fc2b407c9c1c3d066801d81a6b381b3b07ac41a25077f4287706cbc28e50a4ac29a70aa9ba5950e4196541090725950641734654910b041af706c8419b306cbc29bd0a5d41fed6be5f7077067fed8f246c1072f01b0007e071) (cond (Nat.blt j 38) 0x4c802a290a884025944410af07eb81da4001a7d53207cb41d3d26d0db7308041fb873a210a0400a3c0506ea02a26075d908c032a584106dcd38428f106dfd0812882a2d441ba10a4c41fbb2c1d61069e5db1ec41fa706db41d7d5671b2b7ca95a04696a550ca410a7e4f85ae01df106ebd5fc79c00a8881d723828ee07df01efa079f01e6606bf81901daa77a077806981a76fc9621905eb41b7b06da41b6b06db41fb55630a1942b068a0f6dca810aca829f67b6068e6dcb246c106ec41bc1d7706e003a42a200a8881f74067942ec1ab00a890a26007dc3b2dcc64117937153f0a1872dd4ca410a7b8306df81ef406be01a68fec92190400a7e81d6a081a6e7e60ac9828fe76a140962a21b041effb2886410a19c00a5f834bd0a7d0286873707e9000a4842ae20a3a428b361706ddd00a38c41829fd0c0148408106af029f206a89cd54bc1fa40028e70840a7d56541b75382a73062f490a38428bb06c9428bf06dbc28bd7630abfc29eb0699def41d9ce828610a1941f7573066b47073f06d8c1ba1502b02829078002f029e607590018c80810a69419a90729400bb4d206dc8b0a9c018ba1828be0a39028bc06db0fe050a0f9080183c06190183b3ba0abd029ee0a5e02aeeea9510904183e06a8419803fb1541db9fe5b0549000b73ce06db870a9b018b600a96570428b90a2cc1afd 0x1a93c51b042a67079e429f1ca5210907fb1442415e3fc52109041bf0e96fc5b05d2e94a8100feb9504197d431c54210906dfb152810028ae4fc43c0a2c10fea4f086c1004a4231106a0a4a81bb40a2895b01ba806df01f260a7d99fc28ac067dc19e6073e01cf40a7c8183900b401a41bbf07bed2e01d2b0a7d430a2855ac1ba700a96320419f6004981b3707ccc92670a49c2b2843806ed45123067bc4065d420ace41aad06bb41ce706a9c007cc81de2352d41b3607ad0198296606be41aba543921b0499c2927064c81aa41af0a7847f419a75b506e84007ec81e365b82d2cc190297c065b01a790649c18f80a5e81c66063e8506e816f800a48c1b3343406ec41ef50a79c590507ec41e355b7292c81e7b0630a58c297b0ac901aa11a6063fc1b7f06e8d5e56f59e459c7906e02b350a6ec29eb1b91b384db73a0429f6543e92b041e230718d6c6df250a811af065b87d86147e0019f0a3f429770ac802b6e73d06ac9886542c1c96210905dd81bb306de41b7306dec1ba107fc55cc28751a0fec95090419ff1bd1b1067f829b4073886c829f0077f96b07d06ae55084241065a40682a2e075f91342aae06ec01d7619fe0287c772081b6c0a1c800a8b41d7d301baf4050b0642aad075d5fdc287b77106da55bca0a1fddd0025885417710a3e01ba80a3d941c1b7c06d0a188029440c1)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x58a909d3575282aa60a8dbfb148241066068070dc1a41a81ac19e747b06c06d005dc29b807a0700acc13541d3e06bf81b2c0a5e82a6c06f07f1120d8a05472a584241005d41b9af42b2e0a6d81e01afc06ca819740a9a81f429ee0addc1be606ec9d998a019e40028f75654a50a3e52a06005cc29b406c3d10acb01d81d3a06be81b28065c802994dc11a20a5d45882a67074d41a92bc1e82cc297106fe429730708c29eb0add02f8d623420332a484241a96c52b06a5b086c1115ad28dcb02a2c00ec52504029484c1741c2c79f060066f11c018418800740a5b41bfd0a7942b6e0ba076942a296803a9480174b921a0403b148c1069f01c28006410305a0a7b419b74697000606f00a3b8907de08001e6907aac2d1ef1c8c01650aecc2a320063102041cf70a9cc1fe307a8401637002a58dc1681a8296306fcc1fed4b3068f81fe52d83ae082c4016169ba819029a2074c01ae806bd829642428e807dc83097c81ea606cd5edc1daa0a09800ad908c828429a142f57a0a08dbfdbf8297f3ee72207e8400a39028e65c18819c28029b80ad842b6300764260419ad236007621204fb419613eb5f8071fbfb294241b7ca42a05086942c1004e4293a06fa920a5e9c074a01ae006bb8293c129074881851d9107ef02e4c420138290293706efc29b10aceaa4f14ac1ca96519054c8032a5541 (cond (Nat.blt j 41) 0x69d318ac106fc81a240658400adad00bc0a8b42bb662b078cc2a6d10293b099941e350688c19ad0a80a6dd2d52ac2a2b066a001b23c2abc0f806a801da20aaa02ec29ae067c81eb6064f7194842414be006c0d628078c02a6a0ada82aba0f6069f81da00aa981e3c0a7b02e43c829f20a8a8807f881f6c0a2a81bf007d9150e98ac16e5521a60b07f990ca41066b403995141066981c7ab4ca52a050e836d08601570006a46a86621078a42a630aacc3bc1a77075e41b310a9fc2a610b20eb0a88c2bac462a652109041eac63a06a067e10e50dc28ae00a650305886942c107bfadf298a81661006942b439829a6070d81f9cb818428303f806a848070881c265fc0c1b2c075d0590fbdfe81bb20a4b3728842416fb0a084290fed0b42bb70a9b40181c205fa07c0a60e40a7901b380a6982060a15fc2a3c0a4a9d3ad6340a1981ee87f9001ec29e30a506cdc29a51720afe0506ffc1e82a838c29fb0ae902be30aabc2a3f07a941991d98cd8f6df254a816c032a55c146a441b89070fc1c821d08201067b81af60730a7d9280017e077681d82b370a10a60a6fdc075941b2506ccc29a100e965304406f98900fec650428ff00fe6550418fb0649018ff0a8d8017a0730accd6601d6106c8429bb07d06cbc297d100259454107af81d3c06d801ea2065e081a90710a10ba0a5e01c200a7c82b7b 0x43b29ce01067fa9f258a810f3337067e81f64007acb0728c1bfd0680a8b42af513106ae41dbb0ab841ba5079c41f3f0f412d0c1c69071acacd98c2965b7c962a04ab446a6066dc1f622e3067e0b903c401e91ea0f2241ca157a06612e0b73108042ab00abc84b8ca829ea0a98819ba0819e2066f829ec0678019f40a98019bd0079c7071fc1bf907dbc190ca41a660aa842af112d06ad41db70aaf41e730a88c3c02bea068dc19e232b0689c1eeb0dc97480419fc07289f941d3076d3258a81b4c952a07fb258241521960b0401e1782a230abac49c1aaf076c42ab706dec2a790ea0a6f42b7906df0f070cc1b2311f901bff09fc82a7b00781d0aba84981aae076c02ab60a9e03a4e070c81b220af8c4068c02a2206de82b7806dec37e306ff9f8429fe7e20ade99d1fa460a5a01e6c0a7f0c8819f7067d81cae7bf074a97b4ca62a0550a2e52006f86fc40a590c070f1b0aba04901aac076a81dae1230aa9839c29e0071a96c018ef00b070bc2b770e60a8dc19e2066cc20a8d4a98193b7b90a58400add82a360e5066d819bc281c2e066c419697b70a58001bc1bb0a7f580ab944841aa9076ac2ab10a9cc390907097b1884241543c62b041b730adc41b74076942aab06d843f82aa10a6d42a330aef01f67a95c62b052e8196e0097523042a2ffeca959042a7006fc050a7d0beaa5f152c1)) (cond (Nat.blt j 43) 0x10a2d41b260af8c2bbd0aed82c2037837136c00a9653041bac0a7acb06ef55e828ac0f2141bb006ef860c1bb9064f01d78067c0287a077d18e5086810089c38c28b206c8c28a2064ee593a8ac10a6a5f8c5d5f9c1df1638067b402250e10a2c01b210aef01df4077885d03ec0224381d7f0a98c38028af06c8018f60085434043a150e01067a42bee067a8283b079cc1e6b078e58e828ed0a58d8c54d98ec1f63643a20b0698f086c163b63a0a8bdac41f2b63c63d00a36d36e36136c0afd42ec2bb63790aca02ab606bb0192bed62109041ded077a419e00abcc2aef075e41a64067a5d4f58ac106eb018350679819b607a818d81cfc00db756041b3d071941836fec6209041cf4a54c62b041fa3073c57ac01f9101cb00a0981fec07ec01c2a5a907ad81dfc075e02a5086010ab941ba82a206b9c1a622ec0779c1de3075cc1be73640abb419bf06e9cce81a3e0678019e106eb019e20020aff401f50afe0cdc3f81c82aff13b06b8c1de50abad5072b48ac1a740709c2aaf2c65e707df470eca438041a64067bcda0ce02e908601068cc1ef7a4c962a04d068a50073991a4c952a0401f01f1401b44d490aae02afa1360f91323320a7c8296a067881c70007bc2a690f8067a429f306c079d41f63066f0cd853c1ca7070844d02ab706ea02a310abe44d41abd076fc2ae506ea5787fb259641 (cond (Nat.blt j 44) 0x41deb0752f60ace41b6806ff083b73606a36a40c02a5888106dbc610bbc9001d41b6d065dc1e31077842b3f06fe41ab054ba62a05a88007326807c941b21068c01a2f079a420b2f82b637b1079b41c69001f307a452f076f8026607c8c18e006d901a2e078ac1a2d001c0994287207c902838079a01b610aedc2b2a0a3a01fe0071d8293a0a9b829f73bc063e9eac19720ad801b697a20d864380440ed9324ac117e06d841be4078981c2a00988ee57c8286f079850a01c2906ecc1be3079fc1be1001cec3720a7e4006b1c29f2076f42073dc1ff75f0076fc1aaa06fc0006a23f1829f1076f02a681a33b755ca42a6c078a01c2607da1ce5086810eb0a2bc1dad73b941a041bed66406a9d80a7917bdfea5bb252817fd94ca21a059f0297a66e001942bed0af981891401e290acbc40c2af106599d067f01db506fa41c3507af5d5358ac106de99c81caa7802380633c180e0789c2b2da754329041e22067f82a640afc01beb7e021dfdda47199b939b2dd506410054210042af20cac18f3fb290a410a6e4006f8c1966076802a6c0a281cb400b1acc065940701dae66846938023069b606077ec19f71c29b3621065c958429b596eca2a042a6856353f06588032884c156006589d4e886c1076a01daa0a8f99901bbcc975429041c67008ac39c28b606c9d5b81af817a06bc04840508a920e6 0x42b65963a41b041d41e72069b800b10676c1b780a8a42c3d0a48490788ddf81a68964a42b05bb5ab18a9ebc18e4072d02a2c0a49028f07b05340ae802aae7b2181b3e10186652b0a5a818621220054102041eef0aed4185d6d8868106307af8e991a402a213e0a4b41b7e0818f70a59c3fc1eed7c188e94186507a841c6900a8428fc6e20b2b42aae079a82aac0a3c81c6806506191ad0e9029e000a804f0292b06df01ee900763260429e00a5909c418f4061801c660aab1b8028f06b2063009f82a028f94c4e8292906de9f073ec2a306b54b50b3e820a5bc1ee70a6fc296366b063cc2a60079b41e69070941a65070cdac01b8183f01e073e9ad52139073d144f00a3f050c18bc068fcb0b1e42e508601002989ec2c6f0a8edac82a2d1370a4981b7706cd01a63201a626a2079982a22063c03e0df81e7c06d8990e486c1520181c7b078c400a4279384d5a073c01cf66b1413b028f80b1b42a396b00a8ac1b6b20292406dd44a6486882c12829fdfeca20904de85062d81b30068fc1a3e079e01b3e12a590c6414fc0543108041c76078b0007e2740a9ac1def064071d41c297bd001f81b60181e62077b82b68070881ab907bd9ab0007d12e07cbc3aa486015ae00a9627040250848100964270402590801077a846a5009b01dcd0738c1ce90748c29610a1e4283f0a08c1c7d07ca41e6f))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x41ab006cbd485d82c1071ec1ab407dc01ab2ec9f64b041ab60abd41de30dc97580436d48601b5c942a06d7258a81063b829bf003ad30ec2e106acc2afa2ee06ec01eac0aecbf994ca41076bc1ea90a8e41aa106a982af700afc3a915c2a38201d760a3b028b266f183762082ae8074f81aa00abd81aa507788040af960a8dc7075d59b828eb0a2c4509d841ca50ae9dc850d418fc06ae81d3500e0e80ae8829620a2d802a58c01fe96319041d3a0a9b4197006085fe02bb600b383075c428e707de59a829af482a330abe41dc1b24074c41d397ef0ab8c19e706ef9bf41e41bb806fa41c390b1a01d65102a70c64e92b04500a0e324c41c902a3115bec61773241dfb1d881d2b7380ab85f802c660ab8c1d630dc6438042ce30a9b4192c0a5f0187407c8b193a8ac1073d8fec6a04018ad02fc8302a2d0a69418f30b3c47e01ba1069d82aff0adec2abd07a8c1e7f078bc1d330749c19e40718c1bf5069c818e70ab940142f8b6ff0a8b02b6a6f66241720a4e0273d078c1fe5f802bae0042b218a0a8d419e606e82a7a58e810b2bc1ea0079f01e7a0aa9819e10ade800cac01bac0020adf000a4e41eb116a0a2841d6500ab456f90a8981c3d066e5d8428b8078b01dfa6f00a8c0190c4201ea943190428f807af98e90868106e9802a90b378594293406e944070e551908681077d41d02965 (cond (Nat.blt j 47) 0x65d7292c11a30a8e82b7e7f7004d41de17f44f70759c19337610aa8df956e5c86502c10a8f94841e78feca4090485d902810aab14980130069a01a6a0ade41b3d001dc9f01dbc0b6067073f4029908016610b70b2d47dc507bbc2bf553ba92a043fad4e012660afa42bb90aeed4098ec183a464739075ac1d3f168066a965c1d3b001cc2bba4c1db8963a92b041eeb0afc42b3106ae41b670a2fc28e3738b5ea92a05c001c04a0bf41fbb46906006fb4cac1af007ba42cee0afbd50b2dc2cb563b0af07dec1a370a1c42b2d06ba82b73208e1706ba5806adc2e54860100a9525042073d01b630a2ec28e173415901d0042103042b7f0adc7f9904241181a72627077cad72a4a8154006912112207ed0e0b2b9906bc01ae90b39c2e550a0106f941ebf0aefc2b6907b842b274381c2baf06cb41b330adb41e73a642109071908424106b85cac19255fce95f64b041d30074b003aa54c11c2ea54a01063f04bc00624320ac841fad1d8b42ba70b29c1bbf07ae42bb907aed275ba92a065d6a4ac1725074dc1d2b134a75c62b041d260818f7063e02b64063e41aba063ec18fa00bb0e0b5902a63008432505af019fb003d03d41abc0acf4c0b5901da10a284242c072e41ae506c9c1b6806c842ba301b2e9076801cfa2428702c29be0a0d01ab50acf828a0079a01bb807ad01ab00aee801d4c941 0x106af81d23060b8032590c107494287241ac0a7ae626ca421090430b0bedd710ac147f2c1e7e005fc5f988c1aba00a65410430af999c42afa0a4e82aa2570060fedf294a810a3a4182d001ba81e9570964a60b058a02af5feca6090401780b0076dc1da900ec64707fb195241679ec4210904032594c1975c42b042bbc0b0881ba0001dff0b5812e02b7906c842bbb06cc01baf0669c2aa10a49c1eb50a4b41ff106dfde802a790abbc2b770a5621a40b042922b5ca62a0401703646f7077f029c2bea0aef01ee2064dc1c41c81b2a06cc819a431007fa81fee0add81afe283b25d6010a2dc2b7306cc01f82bb967297ea64a058940325d0c10aba42ae70728c2a3bec7f64b041ea000eca770419745fdb5ca42a041e3a07c002c0cf45a52a4280184ad41df507edd9edf0a2c42bab2a207ca41b2a0b0942c2f0aecdc0097541042b6c0a4a0d0aed01eba06a06c88807706106215bbc406bd83fa5d60106297ec64a04780016506c947771075d403392b0077c01ec2db10aac01bc2ab2069a4197200fea930403faa5c1005842ba50db7528065d7192c1975e64b041d6edbfe97a05b91df8033013c0b38942242a8077a19b89d58d02bf80adf81faa0a2903891f01a77341ac2ba0475007532704b0aacedfaa4a811819356f000a9725042aa70aad42be36e00a3a428a50ec9728065f299681)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x1079a81f2453b067c818b00ace836d886010abc42aa5b6c942a0658f28ac10fed758046d7ec96a0401b71b80096541046078ac2b25078a528050b19590798c2963076f41f2bfec954907fb250241575521940b0428c8a41864006cc3a98dd3512c9e07ac400f91b13a74f20e906a0a6d01e3e301c7606de41f7207dc02bfa0b1e01b6e0b1c07075fc1aed06f901d32e96fc4b07a5be92c106ef01d33fc4210907e90842410b0f0287e3dc6bc062ed395ee81de0a75c42b0419ac076ec2dc01ab0f33a0071c01f6a0b1a81f6c0b1c829ae0e306de82df90054325041af60b2842bf706bdc2b02b41b6d0709028250a0a428f30aebc1b6c0afd41b700c2e41b6b0ba06ce41b6e079f5ab82af90bd7b90ac9c2b25ecaf64b04185ee98f02a78006a43802bf506dac2ac2a81efb0a6ac1e350aebd381ed419af6a6076ec1db7ea92109042c81cf3066a819ab003b869df0a6a41e330be0b7d02af30b20b7d840abd5fa01def0a9f429b706da030b0842bf307bdc1ef5065b81b61664063a819bb072f72df992c10b1b02c64071a11cc1b3006af01a819ae0690aeb0037a0ec1a50abcc29b50a4ec186a077b5f982af77429a7078c42f01d7206b801b3157e0ac841ae4061f01f650b1ac1b6106f841abb4d2f01824067cc19a000de4691c0a6981e300bb16f72b07d9003b258810b1a41b3f501d70 0x10610788418001f83ed12f1c2b7f1018e5063a82bf633107a91ca81a2c0b8802c240b2d81db4079f81e785e3074f81efc07be01b370a34ebb6ca42a05bfc2afd0adce486902c107bc8dfc1b3a0a0b80102bf356112c0aafc29a1062b420b7f42cb3074a93a01d7807c84012b0b9842abe062b147790a68030aded4dc2e6356575a943a041eff064980129061079906082abc077e029324ae06ecd0812fc01f11f03e512806efc2e3e0670600798c507d8dff9ffc2b3d0fc07d85ab82cb70aef42d3600ed96305ff02c3c0f20f10b1a819b7079f01a2400da9610428690a1b41baf0a4dc2bf306df41bb07ff0b0e4037298c16f10ada801343e2701e39078fc4914e11f65d0842414a94b900cb745072d0842410a0d937f6081f3e07cb02976062f02a2c079d818e107ea82cb006e99be01e00130158078ed219fd44811e41e350b8d82b350f41c1c250b80b2bc187907ea41fa36a6082ab30a5d418a1072d89075b01fbb07bd4012e12f5c1e3c0acd83fc1e7407cb818bf3b637c062e9086882c106c99a0ad8caf82afb07ba7b27e92c1301e6a382b73341dee004b14078dce00db75205fc01e300fb4744a1061e81e380acc94902e310acc03bc1b2f0abc96912d035d90a0106ffc2ae900a4201042ca807e881fb407ee19fc1ca400a432504032d90c10abb2d93282c1061ddf0aaa4032991c1) (cond (Nat.blt j 51) 0x107b8429e13a10a4841ae001823465559a0788c1de914207b802ab80a8d81e3a3a00a3981ab60a3c81d3f0a3a93881db2071bd5dd206beccf81aea0aeec2df707ae01ea607a801ea807aa82af20a2982ba23b64b91c18ba06bf4e3603a33ae0191790c1db10619828710abb41a7d63a210a042d2c008c56557482e3f066c42be8066bc21084201077941dff0abd81a7f36306c90ef41c6b0abc02ba80aeb0287a753b92b042877069f42ae70aed8d06bd81e756f30b7c818b5079e41af824ec4f86136dca810adb8900d22d4913ce07dbc1c690a2dc4ec029d48410a9902e3a064e01c6a0ab982af25bd0719c2bb306fa880b6d81eb80a1f81b203b93ba066b01a6e0ae902ba80af8c1f7c07de81a7a079b81e2e281af3079c82def079d8f84cdc4cb7421904183a4392a2642a10b04dd42b6a00a4f6062bc01d084c1437620a06dcb286c13b80ad9802889462c70718c2aeb071802aa90a5cc1e2b3710a4c41a64542a91b041aba079d81e70079e01f7007db82b724660d85438041ae142a910a042de506b88df01e7832e3b732d0030a1c4008287a0050b4a40102d2a0030b4b40082d2e007ec5845884c82e68282bf90ae88cd1d84707a9c18e8068bc18ed0a3ac18ef0d7621804307ef018f0063c4fa0eb81a6456006ce41b42b7626c07c801efe0a0d81802b6807a81d76e4e81502ba6 0x4008378187f003389c9ce000cb07a8c00d60acc000c607006d8c0081bc1abd0020735c1b630020b1e8008726a061b80081ef60020a9ac010f268077a400cf267a975429040081ac1e34001a8a081de20a4d028aa076bc2b2400190c24e2630660652030b7b428b507bbc1ab306cdcfc0fc42af50aeec2bbf079941fa50a3b41ab106ad82af307aa41ead07d9c186f3f80a3bc1fb5064c1b9c1aa50b1841979065e01f6b942a10b04fe82ba23ff00406706230a261064063182ae50a98c29ed0a6bc1e673ad742a91b0428f207ed0292cec942190428ed076f41aea07dbc1af507dac186b07aac1eb50a3a54a01ae93f40b0f41a7e065d4197406bb01f71782bad3f73b93ba00523e00a7545040141ebc00407b840155c40102c3f0030b1900082d330030805d66c90ab9c2a7707d8428f9076cc1aa5))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2236]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v2749]
      cases h 5 7 8 <;> cases h 10 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
