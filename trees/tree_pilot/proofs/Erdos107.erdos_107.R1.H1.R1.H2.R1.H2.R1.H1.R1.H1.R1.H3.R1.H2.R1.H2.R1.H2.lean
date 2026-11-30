import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,true)],[(2765,false),(1930,false)],[(2765,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013e087321804013c076321804013a08532180401380753218040136094321804013408432180401320743218040130064321804012e05432180400f507654080400f307653080400f1076520804012608321080401240732108040122053210804012004321080400c03fb2d41003e03ec03b72c4100400ecba0040084003c43cc0372e941003bc0372e801003bc0372e541003ac0372a101003b0032ea00101b00eb982040643a0032e60010038c03729d810038403729d0101f00ba9730400e000cb8720400ba00ba8710400bb00dcb630400b700dca660400b500dca6404007d00cb96204007b00ba96304064036a184101b07700b98650405c0369d94101500ca7630404c02e9d94101100ba7630404c03a5d94101106b00b976504006000d8765040780321d8c101c00b87630406802e1d84101807600a8765040581d002a1d8c1014100261d941012000001f040261d8c1001b8037295010000000fc100a98520404c02e5948100800876450405001d951810120076542040000000f04021d8d4100d00765360402c01d94d0101c00dcb23040000006f0402e589810040076526040000002f0401d94901016009321204050024c840101200732120404001cc840100e006321004030014c848100a004321204000000cf0400002fc10000002bc1000009f040000008f0400001fc1 0x1001b6ea508641009c9efedcb09040270fdcb90904026e6bb72e4241009b18edcb509040060eca9509040061eba95090402664bb72d024101aeca94090402623bb72c824100cedc920904053b2a48241015eba92090404eea548241011ba93209040236000005f07b72c424100cba9210904022f0fdca8804013d0fcba880401670fec9880400c800316a002177006f04d832ea6201007b83fae5a0100888372a5a01004c032ea1601007f83729d601004b032e9d601007f432e1d601007e0372996010049832e99601006f832e596010048832ea1201007c03729d201003f832e9d201007bc32e1d201007a837299201003e032e99201006c032e592010079037295201003c832e95201003c032ea0e01006f83729ce01003ac36e9ce01003a832e9ce01006ec32e1ce01006d837298e01005f832e58e01006d432e18e01006c037294e01002f832e94e01006b037290e01002e436e90e01002e032e90e01006a432e10e01005cc1d950e01002c832ea0a01006803729ca01002b832e9ca01005fc32e1ca01005e837298a01002a032e98a010058032e58a01005d037294a010028832e94a01005c037290a01004f41d950a01005b037294601004e41d950601005a03728c601004d41d94c6010059037288601001c832e88601004bc1d948601005902e4c8601005882a4c86010058035cc8601) (cond (Nat.blt j 3) 0x100ea1924c868100e9951cc8681005daa572c2c1005d2a532c2c1005caa4b2c2c100ce61dae42c1005c6a4ad02c1005bea4ec82c1005b6a4ac82c1005aea4ac42c100cbcdb61daa42c100dae1d2a42c100da61ea5028100d9e1ea4828100bde1e54828100bd61e50828100bce1e4c428100bc61e48428100cb485d9428100cf84abfb72e64100cf04a3b72dda4100b93fb29da4100ce0493fb72d64100cd848bb72e5641004abfb2a5641004affaea5641003f3fb71964100cb83ebb72d964100cb03e3fb72d241003dbfb72524100ca03d3b72e5241003f3fb2a5241003f7faea5241003bbfb71924100c803b3b72d924100bf83abb72d5241003d7aea5524100be839bb72e4e41003bbfb2a4e4100ad4a9661d90e4100a8e61d50e4100bc82fbfb72ca4100bc3f72e4a4100bb82ebb72e4a410038bfb2a4a410038ffaea4a4100ba02d3b72d8a4100b982cbb72d4a41002ebb2a54a41002efaea54a4100b802b3b72d0a41002d3b2a50a41002d7aea50a41009a661d50a410099261950a4100ad828bb72cca4100283b724ca41002a3b2a4ca41008fe61d4ca41008ea6194ca4100296ea50ca41008e661d0ca41008d26190ca4100a981cbfb72c64100a901c3b72e4641001e3b2a4c64100a801b3b72c8641001abb7248641009ffb6e48641001c3b2a48641001c7aea48641001beea548641 0x1012e61e994e81012de1ea50e81012d61e9d0e81012ce1e990e81012c61e950e81011861d254ec1010f219254ec1011b50f61da50ec1010ee1d650ec1010e61e550e81012a09d372fa4ac1009feea794ac1009f6ea790ac10128b2f69ca81012832f61ca81009d2a572cac1009caa532cac1009c2a4f2cac1009baa72d4a81009b2a72d0a81010ce1dae4ac1009aea56e4ac1010e29ee58a81010d9d6e58a81010d292e58a81010c9d2e58a81010c152e58a81010b9cee58a81010b14ee58a81010850fe1daa4ac1010f61d6a4ac100f9a196a4ac1010e61d2a4ac100f8a192a4ac1010d61cea4ac100efa18ea4ac1010c61d29cac1010be1d698ac1010b61d298ac1010ae1ce94ac100891d2a58a810088a0ea58a8100881cea58a81007f94ea58a81007f10ea58a8100ffe1ea54a8100ff61e994a8100fee1ea50a8100ea219254ac100ea61ce54ac100e9218e54ac100e8a19650ac100e8e1ce50ac100dfa18e50ac100ef54dd94a8100eed0dd94a810078aa4b2c6c100782a72cc68100e9e1dae46c1006fea4ae46c1006f6a4ec86c1006eea4ac86c100da2192a46c100d9a18e886c100ee61ea5068100ede1e98c68100ed61e94c68100ece1ea4868100ec61e98868100ebe1e94868100cf2192486c100cea18e486c100cee1e50c68100ce61e54868100cde1e50868100ea8cd61e4c8681)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1013ed6b21f2e9a81016cd5d69f2e5a81016c56a21f2e5a8100557a00c3b600b4f900b3b600a3e20093ef00842000743d0064ec00dba84040113a8036ea0810024f1016895e56dea1ee5ac1016e372ff96c100e8bb73ed6c1016d372fe56c100ea32a7ad6c100ea6ea7ad6c1016b8deb72fa56c100e8b2a7a56c100ddb71ba56c1016a0dd372f996c1016921f729681012ca1f2e9681015aa9ee5968100de15f61ea59681015fb72ff92c100da3b73ed2c100dceea7ad2c1015e0d9372fa52c1015d8d8b72f952c100db6ea7952c100da2a572d2c1011fa1f2e9281011f2172e9281011e9d72e9281011e1972e928100cfaa72d5281014961dae52c1014b29ee59281014aa96e59281014a1d6e59281013f54ee1daa52c1014e61d6a52c10138a196a52c100cc14d61ea5928100cba16a5928100cb1d6a59281014be1ea55281014b61e995281013b52f61da552c1014b0be372fa4ec1014a21f728e810149a13728e8100bf2a532cec1010ca172e8e81012b29dae4ec1012fe1dae4ec10139a9ee58e8101391d6e58e8101389d2e58e81012dd3d61daa4ec1013ce1d6a4ec1013c61d2a4ec1013be1d698ec1012bd3b61da94ec1013ae1d294ec100b913a61ea58e8100b8a16a58e8100b81d6a58e8100afa12a58e8100af1d2a58e8100ae952a58e81012f61ea54e81012ee1e9d4e81 0x56e481cccd09c7956ac1a96cc7f419c1929b2e56814744ec2ba17a643a92b0402e50941069481a95981b255084241003e83bc1bc3acc0dc871804cb50846f55fc3721d2011be2c3721c2014bb0feba88052a91d10e0db9756e3263ec1f017e1075f907deca652907a594ca411f20039c8a4fc44ccc97ad084241fe42109048d44b400e557657c0e10dc8758043721ce014b21ee16ceb94329047ec6532905972e528153d4ff531920b0550e486c107431080403c37195201653921b065950ca410753108041d50c601431920b040422009521305200a952407ad4842410e701281486502c1653940b054c837194e0165cb92a0400ac0a80dc8728052a12e990e54ac126d0dc643805098dc9932e4a81639542a044f81d908601421950b079508424126b0f5002887887c3f94842410af0199428372ffa6c1010e7b2bfa6c1010b7b73ee6c1010d7b2bee6c1018f50a772fa5ec1018ec1db72ff9ac101097b73e5ac1018dc1cb72fe5ac1001c373fada81001bb73fa5a81017e7b7ee5a81017dc1ab73ee5a81017d72bee5a81017ab61fb1ac1016cf69fadac10189cfcf72fa5ac100fc771fa5ac1016b769fa5ac1016af29fa5ac1016a6e9fa5ac1016f361fa5ac1016eb21fa5ac1016e2e1fa5ac1016ff63ae5a81016f723ae5a81016ed6ca1fae5a81013f96c21f6e9a81016dd6ba1f6e5a81) (cond (Nat.blt j 7) 0x10087434061f2d9281007f42c41956e550e98ac1006e86d99ecd8c3d06b803ae9941678370338076210807fa588641171754a92b05d72d9281054210807ad908641fe9421905ce990a81ba6e94b04067417ad948641435210a041d48420154cec00cb6548061f2d96810ed4805611a47d29d0ccdbc68038805601a553f6380a964280419879c2a59520107907800fe9650403fa58c122e00ba90304fcc215086010685ce0a02550dd8ac10cb754804bcba5884241fe962090550d886c1531620b04210c420100c087543806d5398ac11f8fe62109041cd4dd8868101486e42c1006521307a548424100b542507e58842410cb543804cad50e58ac15a4bae954a04052452200ba9530520b95218050ea54a8139485d82c1f652109055f5d0e54ac10a9752807a5fd96c1bae974a040fe9652907fa59424100e9655056f4cc5085942c1fe952190432dd0e01087421805d2e54a8100fe96f54b042bbd5084241017c9cea54a8173a652a07fa548241ca6e95b0404e94e800ba943046c82a594a010a96538045baeba59681fe9641907fa590a41fe964090403a59141537641a054d908281521640b0432dd4e01fe942090421d4860175b942a0401270fc492ed4ad3e43e032e54e0100965310583803ae54c12221fe22c00fe95507b29952413fa5ae53606efe543290489729b952c1003d03c122a1 (cond (Nat.blt j 8) 0x50ea4868153a921a05f6a467e0cb5308043fad4e0112013c1aa0e62f40f40e52ec421760b041dbd90842411660a9742807a5fd92c1753942b06eba5d68100988cedbbc60cb731804c5d882810e63bf3b50cb5318044f94c5d82c1008f97dc8f4ce9bc0ee9cee50a810e206a0e41b50a75318044d0c882a590e012e70be431620b042f02150c60101b80bf0fc9b5fc0bd70cc82fc6017c5afc8c16ac2ddccaa42c14f012951de47cdce53f8be1b808ac1fd4a9dfe9532905d4ea4ac1268087531804371d4e0118210c820184cb63a06132d4e81694ee486816805e729ad489939c480b4f56af0095327056802b1bfc1b81846605d993c4b03d10752a90b05d0aa42c1169431520b04f5ab0b3754c92b0405e12204e10fa147f01c2e9ba4ac11ad97a4ac1077076181c81f01ac05be6ac1fd4be0f773a942a05c989fc7e01b01a0021d510106e10e00e942506d93a4ac107207100c73a921a045d821cc4201eb6420904c550828101a89bf47cd388af1a912d09d9cfd2807bc18d3b801d4c881085320806172d8e81b63e92b07fa4842410094213058ee4868174a921a05d6a486811690cb751807ae990a4175a643a040190c4c10cf4021d0c601440673007432204150c8201008743505d52e4ec108741080421d50601415320a040875cb3b05b670eb653290401b94b4743a92b0590ee4ac1 0x5aec3e88b9fd1ce44ac3fb2a20128926d2712776b26a06720fec848043fb2160117b0ac142e9dd1dc83e03c01efae98864107c0f50f312007643080421d0c2010ee0f001990a9c795fb499ca8d5f802ea48c127e0f2060a1ccdcc42d01e82cdcedcd428c1d81e002b02a52a76b01e32a15623242257ed52e0609dcc9cc06ed32ce802d1cd154644264246ba7c30671c6805c986fa105185e802af2a42a66af1e22a05613232247ec52d06099cc5cbc6e8989237f733282cd44254237832dcc201065145f85c166f800753020401d4c481fe9654904900a889fca858ec6f49ec7fc182172c34de9cb850ae3d08003a589c137d73352d6a97e65270fd32b1621750fe2e300e652504ae8a06117e10c8821d50a01009ec9fda986e49dd5c8fb07edcf83a10d83a4027a27d3271b82761fa7fc72720de5a955c4fad4a57c5f8948d950842410f7009e09f06d89c14f402e990c12352731f75346a27bf52017117253a641a060e990a816aa73816a009dc9d18c09d86c89c07d1fd9c87fa58ca4136e72237272867e5302f256a3e47bb4fc33c183e45b83e1c32212a08543080440e000e9625050d88428107f009bc9cd8a99e86b49ad4b0bb94dd90a815e54b91ee42d429753962b04fa9a89cc0d0f120928b009dc9bc9b98a189cd9dbecac4dadbdcfbc6886e45bd86752af343dc214c4201)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5e847d418a5062ec9ad94e54ac100bf09f08b8be14ac8bc06b80a91e07a86ea3e85e600ba9330403233242f96b62fc2fb6b522f06d061ede91c908dde985d818612f55a26705f05b65a827907446a37806b5d117a0a73f83f47ae7a8247c07c45e4cf8397f994ca41721335ba7e65b0403ae9d4120a00eb950043905d0e882a54c60117207b0b00a9542807a57d92c101ab41c86e1eb9d9bfa5502411bd3a316f1b400be9ab0bbdaac79c8b4bac9bc187177c07d5e606a31dc0d6fa5ac36e66653a57e060dd5e0894292eba54a81007a3a5bf92c11e807f2672271ec1ed0a7521806dd790ac101a94bb1a98bacba489cb9578019216a486810dc85180612a486810dc84180402a484817650b92108056806e4aec186577059bc002a58d8112e2626ed060a95ac182876d13f2a22a02a62a86e76b56a700ba7260402a5cc011b00e10e60f20f300b7321043bc39832dd06010f20dc7518057b060ddd0a366202a8025d4c41019e0aec7e4accadd6c892795849c8ed5a9d2e54e8174a653a042983e802b86752761f62b45af4c8e1d8c4d4bf46c4295bb402a54c8100ad99cdd847d0ac95cc6b02ddb84cd56b5133f754b92b044942982e802ac2b05aba65b92b041d50860112c654b92b07ad9482416ef3650ab0e800ae4ae99b0abdae87b4aad5b0cb8695699080a1e52a7060c5cf3ae98ca41 0x4ae4f00dedcb4dc8de8dc01e0391aed3f401d4c841007532504021d4d013b2853a92b0437214e01063f818302eb17a06b4246282614765019206ae4387f80673292a129ce1cd91d06dc5a478003b299411ab2aa47927d27e38ac0037195010064327055e4fd50e7217a52c1964210907ad8842417fc1e92ad54cb62a0437150e0100db4d8884e90dc8658049dd94ea4ac1eba652904ac8cdf197a4ac10fec8780403b2194100d94d99be0ced70634342716fa0af7be063e1406389191fa1566e48e6a64e8060805a9b35ac97e17a86f87b48c47d9486a42c100b532504f811910f9ea9ea003a50d4112700ca65106e97a52c136dba6e95b04dc119a1f2d4e8163cb52a05cb80150c9c12660fec63805088f91fa0988980ab0aa7193a4ac100ce899427b2063b084386ee1c183d2342230fe01baccb909dec418eb1c18b57bb00963250418bd27a0096213040254c9411784302771e653a5ba23e32700ca9eb4aa8af0c988fc8f425ad53927600ca5089eb018e600653250418af7b50096323058e8c8c8ecfe1ef99c92d1fb0827c47aeb9521904ee48cc032f33032534ff88edb901e5af403b259c100e9635046062e018b666e66600963270403a4c9414ae3ee7e67ae130eb921090469ca81bbcbf079c8cc8d08f54c4fc4fbe9b2e4a817b67b0060b48dc9d09c86cc9cde8806ba0c2b047ab) (cond (Nat.blt j 12) 0x4b1fa1f91fb00f90f95ddc4b9de4bc03882d818fa37837e3627ad77f0a060c061ac18692c18e03b63b20663a66b16a56772261eb0feb858044d0183e47e875b93b0616e50e81436065c87a47a8186400943270432d886011e900b632107ad8c82411e36e232e1e84e21f71ee0743208047be1d32cec11f01ef1f100ec0b8cbb57bd1fdb8c03af09a98eac42e463201daceb84a56f45f8b84188e988a83f194ee4ac14b600ed8eb04812940194c84107f009652105aad2bfae54ca410a36bc7783a50cb954804aecaf0b941b16dd1e51ddcc4b84183f42f4b34312e710afc18b62e42ed06d2e90dc864805f99b9150e482c10fe016d1cb91f9dc92b83e0bb16c0bb98c6482c100eb4e8c1a42add883dc19386ee6e6530061a0290a7a077237f2f730ad8adcb816d91d11ca972e4a81060e41833063dded5e8550ea4ac17d532e4a811594e50ac10606a62af76a428a6cb94a043b54e990a816004a52efeda65290418a700e94e90de83b8192f6bd4670609c289b9549c183f0763382b02fa1a908182b4692b7372187986a007363a337b379064b02843b5b91498183e2f91a807963626f4a4062064b9af119818267c1d4cdcb30e34f3be965210904906298ca329ba4ac1ca6e94b046905d52961f2d8e811f03802d90d412a72a8009654504e85cb64a0569568d18c7db297a4ac13418283818e6 (cond (Nat.blt j 13) 0x51fd5c5ddd9ace8019686a90668818ad062ac5d1bf4600cba7004f8c6b53f818b412f065e42a5946012f627e46346100cb65404019484412ff1bd2a71b22a52ac2a92fd4a13202f722c37701095ee0fedbe0197d062a0ce4fccfddbca98ee4ac10609daa4ad418256b74792f017537a77106589a8c18a5305b818fc7ff7ed7bf1fb2ea22022c1ea22a1682ad00b652104880371cc6010dc741804be0031d4d013716f5109ca1d6e52c1069652b90b0458c4f059018334a91ef22c01ec1da89d9ba8bd87907b07a5d32d4e81089fc7d07b48a806e876813d2611fa642b90b0403f97ac3f1163066b018b606280187e061c81813a81935063d4facf9c19377666e66ba6ac36f13d67816a061d12d182e546e0f57ba061f143ad3b33b93af69fd1f89ed05952c07f002d8c94100b6323058cae42c1621b90b05be88107e87f47f87ec7fc4bcd98891100543210616990e8116e22f23900187300a7323041c4a73a621a0418611eda31b90b0403e60668418755418ea3e06af34b9c18734bf0619cd903a8ea0182700a752105ea1ed9ae8eec4c5eb818aa1c7c81b41cdd6988681060e421d442010d8751805468c828147aca3e92b04077a3bf3b96a806188186c67a2b385a943a0474b7065e4183f33c0e237a063890ec186d15acc4dc19246653b41ee1ef1ec1f0337a64b92b053a87fc7d8a1f8 0x4a8c6c88dc19212fb29d524100a7543041966061a48d89952f690ee4ac1061e831e92b44212b62b30ee642b91b04ad805fe2701f1264ca4e92b04ff83af297a52c12af2b3061cad908424153a421a04043c7f800754370418663794376f84ba00765400419a26e333b3ba0ca753804029d4d013fc00a7430046f46e0186e26632e1e74407f343643906184dd10c9bcd2d5cb569c6c5eb5a84ed8197e6bf066e018e31e9226753b92b05fe8032dd5012ba3f81ba1e232f2635331e4063a57ccae418690619cbad2dca5b12c7bc7c0c34043d4337f04367ef37142f6e22ee060f9bc12c9ca9691dd002ea44c17a967d3b2065e9aec19b4062fc18bd0641a600a9210045bc18b03c19ec0096211044940258c5415ee5eccae962a054b418630618418372af0638caf44f97bc0398c9413243252ad4700619003994d4146918cb4acb2badd6811be2b013f2e24ae5a80a542180479479832dd0a01eb7f64b04057e13d2e6327eb7f65b04c8b2badd2814b24aa5a00a7542804bbc6b0042d7e04254234267bf3613ff6fa161545f82e1ac8af8182e6e04a257477a66e3a3065adab019a5062c018ae177101bdba0f84eb46c548818b813318beca8d1a081ef12c326060a118329f996c11e32ad1b82ab2b22af3234a775b642a04bf0042a7bd4224204237bc33e3fc6f713e485ec2d5abcaec182b6bd))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1cae965a0418ec062b8c8c029cc8413780eb1310b50648dce94868131a520a04ab404af061892a11f5285df02b018b27343604250b71f92bf064e969212a54e8123227346246846e378061dc7e47b09e03e3fad8ca415c0060fd2b12892a83fb6a2010e806f3bf47d42124ac07d42cc1b1c062b1cf9481de07f1db019e972a0688c192e064b071215a400a543506952e4ec1064d08b40294c8c14bf0e10d87538054e91943fb6120101294183847772a3367383713fb7720ad1ef064d8ca13812f06ae94ee4ac143e062b4187f709ec9f40060d91e528c7b419c2ac19143b7475065bdf8019fb064991c5dc028018a6728334062917a87d0fe5ee8192406588193c2e61ff43743d463061f8186c0fec83804da0af60f2d8a81feb6219046caeb64a04af418ac1ee4c30f532200ba545052d40061c802950c8118ba87011c4182e064e8ebd1b5da07b07dd0d418642b63f1067cc18fe469078061f818fc72032c061d8d84187c5e22beeca621905cb53bdec4ad87a093eb074210804b802d5890361d0e0110186dcaeb65a0594ae46c11bc2e4062ac0a54c92b0552990e814a82f6011a0182546c1ee42c061b4e99191c94cf8192b83a942a0419e9063d10fdcf81b818743e77a8063c8ae860f22bb001823466061c419ae6ef367067a018f33a443e46273d06d061cdc8ccf0f99cc5e9c18f14ef 0x11418be062f3aebe5ac117b5ff643921b04183a0601a40761a5c8eba5a040ba65329046b5f7e7012eca1b05f43f5067e418f843ec65e94b07197ad2c1fe94329057cdfbdea5d9dbfeb42090698ed0ac101394fe4fe1c91fe16d84d81a6a065c971a56b86b26747fc7ec7e6060c0196200a9540055bd7a580648c04ed4e30f5237063897d0d5b8065c0500feb950518819be492d12f803fa61010fe8748046916dd2c0197748e6ad5737e10138d3a48cc3c418be256d0196c28b5b826d47d0c19e54bb4b733b7b676e0e613387b953a0418eb5e72ad3b20139d2f48c57b83bc18bc1d2066896d96c8196a1b13f23f03f11a11818387be7704f64f0621950b05aa5ce5bdcf95bb4efeb5209050e8eca6e52b0698ed4ac10639804bc4b85e9062dfb294ca4100a853104021d4d814fa5ac065b0ff55a9b896a81962062d96e95a0a93e550ca41b95432904e9faebe56c1caeb95a0418be15ff3fae4864163f0b70dc86380723ae9a8101af0fc018343f13ef0018694ac639677227060cdfddeb5e8d6c52a0efcf81ae568d4fcfb8fbcfc004b54b34ab061a018670bd2c3c87fc1a2d064d818b63e9064e019f34a773476873a42b52a3660790763ac0664cae8a062a87086ec8ece88cad9a19b018b2063893b829400619d2a84e81a2c064dcfa1289299e842c418b773936542a06084193546846e) (cond (Nat.blt j 17) 0x588c006880af4df0e84ac019363af0af0c05367e1064ec19e10608d88c19e3474532060b54b84f4196320ea9b4b87e742625bcc18fb064a4182f0688419f137b1cdb8322b3ec067f4c983c4f8d5edaefe59486413ae01efc19770064213050e9886813fd065a4029d08412005307bb064d419bb7fd5fd066f51b94b01827528137064f7fb2992413a353fb298a41168feca3290419a86ea060996e9689adbe5908641f964209043a42f419623e1feca42904594c6908281330014a127f55f5066d419af4ae7e70608419f36b5633067b45cce00dc872050e90ed1903fb61e017355affb9210904962e301a33064c91e04b07065916c1952a4ac157f0d86538049cb63ae9a81f94210907aebe52c101fb17c019b67b05b27f817f06c063fbb2be56c1013f45b819ae43a5627f6346fbb2be5ac10639c04fd47d7e85e8066a17d0aa52e5fd1aa019e04f74f31a7061c9fc84b84bc4c04884c4182a064a04e3fb299641ecafb6b046b988bed94ca41064374013fd48418b44f907726b13e12906d5f00819fd4f34ef7ee7e27a64772725bc686b019a42e60630fe2a5064912d4facdcd8805ac05204f84f6504a09a90ad0a50a90cc6e859dcd568c1a7b060a419a35e7066b524e6feb9329044854a93b045d01d8372152017ee1804f44f24e2454dc1931205d3e594ca417f85fc57a290ec2cc1924 (cond (Nat.blt j 18) 0x166b061f5bdc18fd7f1007643004188d805241a6006793e590ca41fe6432904039951416315bf36d42643959bfd0e00064f9684193d5a4065e12d55f4186c666068b8183043c068911e00194c80177700f9655041a34f952109043ec9d005a5064e81a6a57d5a0064e419744b1579063d1fa01a2868ce029c03b2e5410619c1a21fec932904182a436061c9bb13ec1ae3060915cc1af7069983ecba57065c29cee4ac1319e59941a2f3ff420663194f0aa91c8fe96ffd950ca4136a174daeb74a0436908601090b4ffcb42142201cddbbc19af00a0da7548069d6e4ac15b67fe5948241437521a04c5d482813fb015bd5c819664a356b060e98d019fc067d018666e0062c1db13bc9b8bf50954c612988681437621a04369cc60100763100543f60043102061369ce810d84108040567064f91ed58c183262c067d139c1aaf7f02aa0da7418058c54a0bd000648959d594193c479561062f1ec019f0007432704bfc182f26b0713e8060ecafcf9c1aac7eda74c93b04029d0d41743a62b05989be8aa4192632f3f7754a93b045ec83e636737e240194c4c109690cc0de0cbc006ef96542904df419b6001a2e53c066060d418297ed7e74be62900cba76041960064b819e85019e64796f81755375333c1832162066d8196800a631204d310a9f3ae15c10fc05d5d298868118d809f0dc7e58c4241 0x41b16ac1a6c401e113e4067c8fc089005e80669419a4069fd3f179018774a3568066fc1b30061c41b644f937000542130519c1a4bdc1a96a52e0e067c29ee552810179419a1069c019bc4f95e1062c1aa81a72565062896f41b6106892996e52c11d2ec195ee4019509c14b5364f96540906597e52c153c067a968c38515d2a75b94b0485d5028100197b5be065e978019fd3f6069d41a69066d53c96e818b572f33953e06c98186706ce90474471254e52a4746b0d9bce9d9b598c19a50085434052f8546d10dcd5fce9d19405bc065e56f802990941069c93bd6dc18b233653b066c81b23061901b214b6615e55f55ec7cc369d0e01069a69d2e4ac10678819a01f41f83a93e03ed2fd3aa1e9017f5cf41f001d508010019735b65b8066b53a96c818ad72746c0076212041864470061c92ad4d41afd060f81b310a300964240403e591410b3009432504ecc7dc19bb069869ee50a813640da7218052c55c92d0b812cd7d405af065a96c419a606bdc18384790a97438053896a81879673068ed4b81b2a2a276b009652505ca1aa019b65f25f0478068f10e84009642504cfd2b4369d4e0172256d2e14a74ab016a96b01966066852f9698187566f068dc9f9a941a39769066fd4a81af2060cd0a58bd8b4d992ac36950e0136733ddae975a0405a75a94bb5a352700fe967041a31065f41871))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x418f75c19ff0688c192377d5ac062ec19a300621050401d88081502f8369c820100a7524069ee54a810c1ae806aa93e92e58fa9f2d4a81018958a14e588418f0a75b93b041ab5667067ec18fb7755a45fc3724e95e2a7cb65a049ddcb212994e8106ab52b42a4f942dc0629066f988d8858902853b019f85355fd063b1b981aae32812e062a068418f877237c065e0186c4a45a1062f81b69062a97e41b7d06ab1800a762005886a42c100ba62304d302c92c489801950d41066063f148030ab1d6ff69fa4ac13aa42b6fb3bd4a70019b86235fb52f5f7065c97cca063c819f206399b801aa8222062885ecc88dd95ec19f006789181bf02f01ab03a943a0d8754805505882c15e143717e42b84da63a0509cb017dd7fd4ad7cc187e177067b818ee7680638a9d2e4ec10a40b00a32951d8868108541080405f3066c17d419af5f65275ef062f8be84811dd2f81a7e067a818ea764065a97ae98ae42c1327620a0418a0a6b952a04dad5c01b70470072073069cccf81fd2d4369952015b1da6e92b04ff4ca440c19e30a8075417620a041e429829405ec066a54817a018e33673343fe0af42a017ac19a84ff5e706388d9908d23e64cfc819f43f1017c97a819a7066981a754fe5e6061e52955a818e1067841b32061cc1b6616a06406a852d1088600543250424b47644b547f47246906b2f9 0x15f1066c819e806ad81baf063e9c06af02c9ad05a75b91b0433a062e63206e0e100752100418f40b151175c90006ef19cd9b81b3b068ad9c8029d494106c901ab0667063d05dc18fc528064a958d7b41964066b83c802a1c8415e25c1ab506ac4029d894106cb8ea52e1390182683a952a04893fb2486414b7394ca1d324ac162667f1fa06687cb54a052e87f150ee4ac16b383a652a041aa4a65cb4b04066706a998f578c192e066901c202f606fc41b6b06dfe1d2e4ec100754300446a4081b2a06c912b818385a97fc4af1f65ff4bc019a198c1aa363a0639c78178019b706ff4ba4ce418370e006bd5389f622a65b90b042c018e4001bac66666206a858e018e51be5be25d960e9d4a810c1b205ff0744bf018f19901baa2c75706380638c6f16f128c7bc3073192f8369d4a015fd019886e81afd3e05fc62283da72a043fb60e010019f463f06e958dd9e95ad8cc18f407806bb91f81a7a00a7627041bf3062f46d818e54f15b6066b41a2d06df818bf06ec8afc1b4d98cbd7917e032d94e017780a607ca74cb2b041d81bd3fd952e42c156406aa0063263a56662e062e46c96c818e1064a41973066a4ca72b91b04a4fa668da7e95b04447707706aec1e02dc021d0901068d021c842012538006705ad062f074f64f45eb664063e0196e0669180688082d2fc7881af606090062c560628) (cond (Nat.blt j 22) 0x1001c216bb6b86b56b361006806be81af66ad065f96072064e86f48cc1a2a063f98cc19aa06ea41af806fc4193c06fb41f923691ff06cf83a85c04e94d7b1fe5ac146d674078128c9da72a044880369d50156e753c92b05c86e42c10da52180403b1d50100b742506172dca81a5cb72a0490d85218041aa752cd8ec75a05532dca8122b0ec5438044f53bc1b3a001bf2068fda99a90706b9d9f8192b065ec1ae906f88192d21a06db41b6b06da5d0ee4ac1853a72b04182f33806985cb74a040361d5010a70d85438054900068e59f9a8da99a801ae1678064947f9306b94193b6fd067d57d002a5c9813402a1d441101b6306d84182942206363a63e7e10d87208048b87fd38c3881a001d0808142d2ab001be767e6a1241abc673064807e4e06b8019366f85f9065c01abe064113808b01b240b01204fb63b6610ef7bc0ea0e00fed8580419466f985da73a04cc81b2642a001a3367b678068c8606cb4b06af41ab967006585cec1b23064954c419336f55f606aec1bb4063fdc8c24243a657157357277156d5f14e906c955d90a4eb15dd5e8006f8d9d59e99f59dc1826722141b2c06ae19bc18fc1f5281abc064c9bd0196c067b17ac1801ae06336374bd0eb0e64bb217640a0401d08481a64b90b04cb4aa90941b21001bbf676068b99e41b2806ad19ac18f81f1064814b0606ae0192e6f0 0x41ba6064c95b41d90420101cac1a2272763e065a802e4c841068e41af906c9cfa836195201864cb3b059524c6c10d86418041d504201641920b04072306c801b32060e08d4df599e1b2d4e8137f0d8631804006af5c81af91ec18ad56563e5ea0dc743805bedd32d8a81066b4cd17a8306efc1ba15f15b073574cb52a04006ae5bf18e9bd11dc18a55346ba5776be46a32912e1324f752b52312f337001ab86fe6dd8198dae55d9af41a30072801c370708c02e9d541ba54329041af8111d21d6e4ac1874b92b045f84fc18c3986b04f81b7a1a73245a21a801bd819ed921b90b0402e4814100b9207041b2206bc1bbc032e408100b2105058918bd894032480010629e1ced4ac1068a9e9294b082c1067b488c1baf06dacdd066320764318054c6e42c1369a64b53b0418f606b929b2d4e810139150ec86c11fa07631080436990e01a63b21b069b2d528106bc400c1a7e00a97220406e906c981b246bb065a1984984190372407507f0075212041b631315a56a2001a7a069f1b9db91b85b89afc1b2406c89ae419aa0620ea07406c99e901b6c065986908fcf981a36064a98fc1a2006ff4196806306470d06db9ee91b5a844c0369d0a0100da744041c76071d10478167a73b91b0402dcc941a4cb72a04192172dce810621e7d8eca4a047943610860106dca132dca81843a92b0437210e01)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x186cb52a043618860101df01b397a7672068e5de1abc9d93dc19e5067a5ad41aef06bedac89dcffeb920905da49e4000a94250418e2067a81afc001b357a3778301c2966e068d5dd1aadab49c81b6706e9c8067cc76b16ae10fe81aaf6bf2418e1690e1b841a7d06bec1a6b3f5431b20b049ca1b2d0e81764076001b3206cc5dd402a591010096541059a41a3076f6e9241a3a6a8067b818e01ca00921050432e4820106fb8626f0658002e508410094203041a74578865cb4b042a0b8019a5001b2a76d663068a9da5aac1c325be064f81abe001b2976c662068a5da1aa8187500b9541041a326a00679818b86e167e26508a1499819a8068f818b4001c2b06fb4025480c1521b40b04192b06b9deec006c91d9d8f41a247636a5061c0984626206ae81a20421cb0b0418b52c03ee51417ae6f965dc42a043b594e0101d89a819d5cc030709d6cc1933eb9421904076b72e67967623ffeb942907ae7ed2c1a65b42b04197afb4210904006be01af573b068c9cdc03721d0166e5bd066c4371d020166c065e0198024c80c10663c1a6767566d232732071a00250c881070815c8190c82013a57f50660689c1a2574cb93a0418680609802e4c14100b930704032a4cc1064cc1a65061f40254c0c1066c83fb29e010688c1bef00b3105046d48a8192ad8ec96a044069961972cec17b83a7 0x4186c096d5af4d6b845de58bd88d8ada996b51d96ac1ca2001b777ba4818636f77b606ac41c6526106ebd4d41aa54e106e849ec1c755ff629061adce81a6106184b085420805ad1ddc35ff62146836c00dc85205e8058407b77bf6f47b3068f8cdfb6990a4106ab41c6123d06df41af706cb57b055a737500b6425056f98996f0facc01ed1ef01b7030183d6f17b0068eccd01b7d069fc1879074d01a717ac1f173406aac1af506cac1cfc068f4183b21ab018bd00654370486b4534070f93fddc5dd45fc32d90e012281f306eeda916cc02d94941116e03076420804dbd884f98701edc1a3632f72f06c98f81ac588c5001b6a7b67ae074b86060ddbadea81a6b7a61eb062dc1c3906ddc1a79061cc01d94c01068d0cb5cb5a954b9dbc88c7b81bb65ae073cddb55fddac1aa4073d41a366ae4f90da6538041c295b53bc6ae620da6e94b04006d9dec81a3132a06a85495ca8f956c06f56e4006d941b6606d8dea41d29599fc032a50c1581a65780325904106dd9e8c1a6e6ba6fd6e56e4069e01ab2071881ae00678018be063801c34070e1b40e065e90a4be41c66062c0c066d87101afa069801a62069a819ee921cb0b05fe419696f76f6070a4a8997724a8173906301e91e809f8ab89a49fc1c6f772d8eca6a07fae552416b0001a3e06fb89fc1970501c2406c8002e500c165886502c1) (cond (Nat.blt j 26) 0x1072a01aa237b06bc8196c06999dec1d6306a91ef48816856a5bd9a898a818f65bc062816c5bf1aac006edc4e9fe9ff1ff59a81c818a373766206ffdda7cb62a05fd41ab6070888e81b3a1e906f881ae4062f81ca652006bc0196a57477906a801b70073e4ab89bc9800371d5011018f34ad1a25a6072fc6850b9f80890ab00361d101403610c601323162072c407f506d061f81bbe7327f106bb0196606db01d3d069f92ad290542b2216a52a90dc5418056a96fdcc6e42c154cb73a0407f1069061e81bba72e7ed06ba01962072e90dc8428167557f001bac7f77ef7f1067061d8180187872c7eb06ab01bf8230069d8be41cba36f06ee01aba062d01ae656a06cc019ec3aefeb642905ea8a8c990a9064a3109a88d48d8c5d08281537421a0568807eb06ed1ca1f9c1ae2064f01b62631478072d18c6e42c14205a067a01fa41ba67eb061061c9c99f941ab44f006ec81ae0064e81b60072c01c783ff4211731f562f0d854180588cbd407ef7e71277e97c18707247e306a901bf022806cfa9cae42c123606fac1a6d36676606c9c186d004320005b9c01d0804100742030401d0c14160029d09010618b69fa52c16bd27523677e0074312069f2d9281643b91b04fb8fd55c01c6c001b797bc7e40719d406195be5ee01a6333c06acd4dc1b3363f73ceda7329056f09881cbb06ec01ba2 (cond (Nat.blt j 27) 0x106cbd6cc029d51412f867b073c8006fcc18360749c2b818bf773060c81b2d060b81bff06c8418fb0738d0f54f56c5ed81abd073857075b96074d81d6040af41c2b06ff418e72f7073c59ec347c73117167c67e6a63e96287fe6261bf0739617698e81001bf1060d02b018bd771060c01b2b072fd538aec1bfb063958d41bfd066956bded01abb06dd4182c062ec295cd9cc44073ec1cf76a1624a62b91b04ede0f698a817fa1fb001bee060c45c42a418ba76e060b5ec41cbc48b632062e0289ccc187e06ea018296a51e0074f437190a017ab06c9cadc1bf7075a01d3006fe41afb063d41cbd07d0065327041ab63395aa6b2721a90b05cb8932e73187cb42a058f2d0a8175cb42a07b1be52c10d87218057edf8d7e46c81cb885dc63a0400609c59c1d3f07f062c1d9018237a706b901b7e062b81c30070b09dc9a09f440787a25ba729073b81874421b90b069f2d0a81001cf5164060901f018ad761060801b7b070b5f074f0369cc201007320104036e9981074ac806be1fe50c919c3001820060a05801cab078062a5cf5ff01aa73a07a006dddfe018a7065070a5b11a07106b0c206bf5ef9eb888d699bec8dc18ad004fc1c241c644006099ff84f818200760629418c1ca90629dcedfe81b750709d9007320305706e00ba723041ab923d1f500b7521041afa065c01a01be406b9818e0 0x41cb007290f954a57888063a81b3a1c1b3844db5e99fa41aa214032e9801070fc1da05330e196e52c130dbc1af833636c0ef001c2a074bc1b2d201a370f00e90ed06f8c1b2906cac1ab70eb0638c1a337e17e0073ccdb03b0182412e0018724018713c186f070a401d90c81072b4197d341cff5235240639402e9904106cc8b7a0069f1f8cd9c6e41caa00b8541041b33854a92b056e801d90d01073dc19f93bc06695ac59b018af0658d4f8406c9ee5084241068c13ac38819720e90e6081bbc06c881b2436506ac039018bc7fd068b049dee83941cec001b2546f071d55a81a790ea2250e906f9c007091cf6172e52812a3065c41bbd06bb5f981a2b37f0611f5361766062ce172d0a81d85e94b046f4011aa999418a80075436041cf3060f8183a6bc06ce41aff27f4b6065ac0081dbf0018600b80639c18e9070a5df4183c060e01bb706cddf80b065ac5074944201cf9065bcde529818ad7bb87cb43a05a00b432504006fe81865060f4183f0b5063981c2677a060e41b28064881cea06ed087bd064d97adfed3a51c81ae43bd7ff06cd21cee4ac1069fd58c19692f700743230505cc8281675267367001bf6060e42070802c418e2776060d5ee41c2206c9018fe073984064c979dfdc1b305b426467d073c0006fd418380b006385dd418347b8070841b23063f41ce50c19315e67f653f)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41cf110021950417819ec0646f86b3063d81c18b01c63078f01ba806eb818ad7e40819bc06ae87201801c7e620076fc4b81c2406e901afa39fd80070071071b418b0062ed8ac1ba7062b1f8cea81de0073bd2067ac18dbddac818f506f0758479019dfa5f98eec40d4c84e44d4006f070062bc1c6c062e81cee4419ea0626f66b1063d01b81d601e3066066a1d62a071841ba6076fc18ab3a97e22857a57e841f94ee830095423054c04dc4cc00719c49819f6fec9429041b7f17f3a70018ab06b06c0629def819ba623066d81ab400942110418255f9ba65429041c7452ca64cb2b0650ec82c1070a800660718c18a6067518841b7d06289eec1e3106e8c1c38067841ce565bb5aa018eb065065fd5071cc1db440712306fe41b7906bbc5066c41aff7eb0094201059532cac107542080400620630628150611b6644ac19eb854942b0400600610937c6d1734300181f061fd6074b12786ccfc54fc1a72064a81bac128126001c30074bc206ed4192906eac48c49c074187f074b8dec036195014fe7e300b94230537e40d85318041b7f7f5b943109061932cac14bd06fec3fc4893d448c5e005c1c346018775f2078881b74181da5071901b6e29676d7b80cb94380419217bb53606afe1b2e528106fa036190e010f1013061d81875501873066b81cb219207490a0748019a21bf068894a09 0x400ed00a75440400eb72c003a8021d5001001ce11f6001ce362d00192500dc8320400649c02a1cc41003842e000e00b3003802f800bf0075434040077b8032e8901001cb400ca923040072d402ea4941001cb36710018fb00db826040072bc02a58981008c44c400b100754260400af007542204022a00973210400729ddb40076b9d841a7606ad01836070e01ae806b88197c071e150e442c100b9103040063981ca3063c42981d250680cf81fec2076ac1b69069cc1ab7070cc1abf06ba5985ff01c75070941c2b43706ce4f845e018b413707306f002981d24097515267441c98d04002901dc1dea0a287b643a041ba80028828c18e2076d01d21064067f41d42841d733bc7f5060e01af110032e988100cba64041cad077b84bd684a060cc1ba7071060841b673a53bb13e001fc28018bf7f23b9073f81c9c99b841924066e01d81d6c5b307e075c019ee66900ba645041ba3ba42109041d3000ca6410451019e51d4f94c01b633bc00cb65204f94ed82cb63b1968100bd81c80078079062e01cf70679d98802d9504106df9fa81ae6060b59067c81a81d81d6806eb8ecc186d095e0bd01a000760770696fd6b8063ec1d41d67067941ca1066fd4e54e01b80075076062d41a1bf1adc18fa06790019508c13783b1061881ca1071fc1c93e8d7e9070dc1b2f00b9203040072071bc18b2073) (cond (Nat.blt j 31) 0x1069fc2b01f5006ee4025948c1070981ddaf81b53d93b4c178241b38064ebed48424100eb9550403ee5541066d938c1d3b065f019f7070c54872c2c10ed64380593714a8107f07a2771c02a50901069840074f01ce2071c124be063b93889841a32a64b52b069b2d0a8107610006ea41d6d5084241064f08068b81d3806cb9086d42c1001cb4066e41f41c01d02f402e5484106c8c1d67072fc1cbb074fc1caf7b77950ec82c1a21b20b052d4bd3fae54a4106f8019a706516686cb54a0401782ad005d8af002f53a400bd0ea001736e30019b1066fc0066c019e20019b306abc0066c8eb802ee3a900bb46a402ec06c8402eb3a50019ac1600019ab63e0019ab2f40019ab33e0019aa36200b94dd402e41770019a2071e00066841cf70019a95210019aa6f40019aa062d40065f818b2001d390da9648040065ed7d4013b06080013a426004e4dfc0074cdfdc0065d818b40019754e70019742e1004d01820001972063a001326f60019700628c01307ae004b8a88012e062dc012c0639c012c6ba004a9b88012a07543080401271b8004988ec00659803fb2dc100196b00eda84040065850ec0078c82800073ec03ea580100196300db86604006584036e1881001cf67f400193a2bd001cf4060b40064d803721081001cef00a9742040064d402a1d041001cec00a9642040079f0029d91c1 (cond (Nat.blt j 32) 0x1ed8f96b05cc9aa54ed3d8187707bf003fb254107bfc183f7ff06db41a6718197857d06b9418abeb6f95b069972cac1064f363ad928107ac01da4377062fe132d4a81001b3c3ada54b92b0763ae9681001b213856fc196060e040c1bb50a107bb4021d0d816e206ad0013112d075c41bff073f41d6f0a7075941f36067f0ef9484be4006bf8b006432305be00190c941441833075802a41f670ed8648042ac3801a67141ee706ebc1bed070841bfb07097b6a48641076c01d660a513b071d190e442c12b80b807b841968865cb2b04bdc0974210905ae0361d0a0106aa4006bd03f03ec2c8186207aa1bbc4d90cc4cd006ea81e2c0a7106a01ba60b0064b1d065e21ae55281063069a41d7311d53f86cb42a049f400f9060fc3bc1a3d133065801aad359e01df76e20af13043006bc43e01ea56ec06c9c50ad064a41975301aab075c41ca50e000b9503041dd2f01ca653cda6e54b041ee5067c8369886014c2d4006bb43d01ea16e806c8c2ac0259084127b06bf83075981c7a072a019ef065ac290196c070893bc9b819a7065dce64dc92a040092d93b03002c019e4067b18d81b8007af819bd4ee26deb94309058d19c41b00063f8f06a80e9c1a6a32a0ad07c06ed01969075a01c3226b075813a000a30ed060cc49c49109038c1a310ec079e41afb07f0fa0f70f5075f81ce3064bc19e8665 0x763ae4a810638d6d418a5001ec19ec13907dfc032d8901077dc1b6d181e6d079bc1fb80fd06ae41db100d8644041fa75a50678049c9f81ef6066ec3b19edb992941ce4075c81d6a5a800ba6550419a0069b81f3107bbe94ec82c1953b20b043cc1b6736e066d08001fb30f806ad01dac0f5160ba6432904197d643a52b041a6517817600ba521043bc1d6b0769c5077bc1db11ba00b92130590e482c157c122066b819b26e736236a07684da41ee7531b20b040139066fc197707eb03c41aad076943b820719c1c61077dc6881cbb06932012007ca419b006a3600019be07eac3c01aac076903b55e419b40fb07ba819af06933f004cdf0fc67d06c145c41841d3d0798c1e350698819bd5781260e9066cc3e81da107ba419ae066a81afb101f74066b03076e41d39072bc1bad653cb2b041b6a07b8819a7014a54fcb880068fc48c4916065c5c941d360e553e0ab068c4012f6c3e19e41a01bef0bb065c42e42e81f270ef701e3b5ae06bbc1aa7066e504bf00a95250419ff06d981af4062944843c81c70394f01db4074d01ce8067b4af190f2cac100dc64404753b067dc19e354dc92a042066996b01af3065b00074c01b6e0ed5438069532cac1edfca5a040954b92b05ae4196600dc540041aec00d654304197e00dc65605bcc0681ae1e9643290419f14b0c964329043a19a41a20325))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1073d81ba806fa8eb81e6400a9325041c21077941e68078e41dfb06dd402e48041074901cb63a50ff07dd01b60077b0ea41f2e13b063d41cea17000b0a1cc5a41f6b1bf070fcebc307ac41ab000cb924041cf413606ff81ba4001ff6070fc28692aa07cec5d81fbc13b07f98907da41f6d07dec1e29075f41d61074e41a321ad17a57706dfc1ba306e841bb700d7634044d0361d060100d8742041f60061f8192b063843fb5d20106b95952e4ec1062f35fb29a8187cb52a052f41be8064f41f81f2e005fc5dc1ba30b00779c28c581b841941fee07ef85b980a913307ed0fd01aef701ea3481a213c1bf106406ebc41b5070dc48c1f6f13784cb92a044a2132d8a81074bdaf8a10007fac4c01aec07eec1de4075f802e4854106a884a41b391819ee144f88ac29d0a07803f41e35071fc056a07dd16bc1f7007ee42c41baa06df82adaf17079f81fe912e06ba81de20a4070a03f83f018f207ffeb2109041b37953eb2b041aba184075e83067ac02195141424227001ee04b35ef066bc07a2076077dc19e8064c92c81f2307301ad850728950ab0f67a10749819ff564061b81f6e06ad81d69b2d4a810679802d484c14af07c801c0016007e982881db907b1a10a0941de1075bc1bb92481a800b62130402e884c15a40c4d80504f41fa307f079d81b26075c03f069018bd0002a484c1341bfa 0x107be47cc7b41b69072a419a0170061d1de01fa7065f41f63061c819e917616f07ee40101fee00707cbc0397980358a80305fc03079803079c035749c8c0318071b002c89403160759002c8bc02d1078a002c5f40301a7500b075ec0281da2009076bc0201dbc0070779c0181e30005079940101fe3005075d401c1ae300606b98014282f0050a0c00147f00141f7300517000407bbc00c1f6e0020a19001bf06ee841b41b007ad81eb406fb81ebc1b906aec1fb7078e01db8076b01d68069855a01f6606e905841fa6077c81f6e061bc1a7f06a8c5a52da9d724ec14be12d4ef07dc41f6300a652505ccc1be8001bb7541fa707dd481c1e35076d41da9075941a3e1b913e06eac1baf07dac584186c06ad81a7c6e576a6f16f36f41818ed0c1f6f06ec459c5c21f698e81063f53c018fb5a501307dcc6141db30769c6dc1bad13f06ad01fa5078cc1ba907da41a3c06ed4186a069e9da1bc01f61075ac6901be1062d04063ac03a5494106bc9ea002d4c9c1065b01f3d060a01be31a00a0901d631616a672e76e064d80401f700c2076906d01ba607d981baa13c068e41bb20619c1a777656ed077a01e306ee07cf81d681a106ef818b1076c06b9bf41a2672c07cf0007fa01ab417816913b073dc1ba91b2077ac1c23139076ad4f96cceac0381f6a07db81f7007e804076b8df41ab316813a) (cond (Nat.blt j 36) 0x46f41b79da6e95b055f8cc01fa052a4fc06ca53edbd0007b06307506e06c06e942063b86b86c41ff5001841ac1b81d41c9107007f7b306c845065b8407f88b062b5db0196f0629c7d418af0054203041f7d06fcc21d08201573001e9f06aa43068b4006206407306807179a07707907006e06706c74d06bec6e1ebc1ce02cccc1b236e0226181fbe067b41823101fb007de819f00d3f42068b02841b72064c11e13d41ff0066bd0f01a2306898006d068067b01f6307cfc6c06b56f46a8007707ef01a2b06fb81f621a5001b819c1d95d402d950c1068a41dfe07cf06a8006506c60806906765b942a0418a300b65230419371a6061f0ea41e3306e841fe93aa0c1f39a7cb54a0469d3b8cb81f721e90628c006807006551e0630723a27680628019a66201e8062881f7106f9d0dc19fd001a54541b419c206f0660647418930c1af17a5073d01cf8077064d01b6806df829cc9419e332c07ed079c187f0628468c1f7006f981fe6067f05f10c81f380022250166c1b47f81f240c1b74072d05ec1fb2067d001d4c80106bb0b01f06d50f06107c886a41f201418b30a92108053fc1aee079cc021d49011b3a75c92b040441efe1f80819e717501a64a501a06d88e01efd1a40074213045f07d81faa068a96d46bc1ae9066a419ec066bd49c6c429d0c201543620b0402c18156900625c6234237 (cond (Nat.blt j 37) 0x4e2d661d0040ae07b74a631a0400c2d1cb001039933060b10b6066fc0202944d8eca7a0401c2b0384197100822b00a0a80730679802880085431040242a01bc2fc0201b8029d4d410060bb0087535040109f000c9e801028260030a09c008283c0021000a90a00b307f079c01e2a06cc41b2157600ba6530418f85a92690709c1bb7063cc00b10730af06307e07d0ac407fc8849a0a0c19f3063fc8cd6a01c72fa621090419a85a9067e55f8007a0a00a707c0600610760a238873b065809987e07fc7f41b2f06cddbd03067a94ed5b418f763107dd01a3a082824066d11c419a7472067e1e9400730a90a10ae0a5239065895dde84e95e9019753e5001e81f81c1f07207906f307d81b356f219f8430a090282274a953a0418b4575064ecc001b5d07207e0770ab06cb49887e419b0081fee069b9de1627c065e968400a207a07206d07f07607b06c701f42801a42a14942f81b2a068a2d9484241411068e91a94ad7b01a341b9068c529819bd002a01b9a06f06b07e07507a07307406606a07b0a623f1f11f60a0c4282b063b819b5066b5fa07881b30336063841f6953106780990cde94ae46c1752b91b046c81a2f6f083da52a0421d4820107db446efdaeb65a05dc01a35002881a1406906507406e06407807106f07307e0739c19be0c282b0a09418e8066bc19bb0669c6f0cc1bdc1a2b 0x40084))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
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
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765, v1930]
      cases h 10 12 13 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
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
