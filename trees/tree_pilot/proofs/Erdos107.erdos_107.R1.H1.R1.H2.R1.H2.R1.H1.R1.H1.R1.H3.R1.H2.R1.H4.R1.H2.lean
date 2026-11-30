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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,false)],[(2749,false),(837,false)],[(2749,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4006900eb9840400670ae00db98404006500000af04032e610100400ca984040000003f0402ea6101004bc036e9d01004b4036e9c8101d00ba9730400e200e98750400e000c98750400be00c987304012300dba640400a900ba96304007400db8650405403e6194101300e9865040440326194100f00c9863040340326184100b07b00b98650402c03a5d94100907700b97650400e800c87650400e600c87630400e40a200987650400e20a0009876304068036e15c101800db85504058036e14c1001e00261d5410019402e595810018c02e595010018402e59481001fc029d9501001f4029d9401001ec025d9401002c4036e9101002bc036e90810000002fc100db84504006300987450400a300876470400a1008764504006c007654604006a0076544040068007654204007e00dba32040540261cd410000001bc100b96360407c01d94d81001d002950cc1001c802950c41001c001d50cc1001b801d50c41001b001950d41001a801950cc100000007c100987250403801d9498100c00765240402801d9488101f0054327040740150c94101b0054323040000002f0401d94481016005431504060024c8501016006321204050018c8401012005321204040010c850100e004321204030010c840100000003c100876030401c00c8408100000037c100000cf040000008f0400001fc1 0x1009d43f6e8e01009cc36e9ce01009c436e98e01009bc36e94e01004a42a594e01008cc2dd94e01008c429d94e010099c36e90e010099436e9ca010098c36e98a010098436e94a01003ec2a594a010089429d94a01008ec36e90a01007842e590a01003cc2a590a01007f41d950a01008cc3f6e8601008c436e9c601008bc36e98601003a42a594601008ac36e90601003942a590601007bc1d9506010089436e8c601007ac1d94c6010088436e88601002ec2a588601007941d948601007f82a4c8601007f02a0c8601007e82dcc8601007e029cc8601007d82d8c8601007d0298c8601007c8258c8601007c01d8c8601007b8294c8601007b0214c8601007a81d4c8601007a02d0c860100798290c8601007901d0c860100788190c8601006f436e9c2010058c2e5942010068429d94201006dc36e90201005f41d94c201005ec1d948201005e41d944201006c82cc84201006c028c84201006b824c84201006b020c84201006a81cc84201006a018c842010069814c842010069010c8420100000017c100fedc504017e00edcb104017a00fdba404017800dcba3040785e003b6e54100900ecb970407003b2e5410039403f6e1410038c5c003b6e1410024800e016d00edb830405003b2e14100550015c0040650041800c70024400b616100dba840400b400dba8104020032ea041) (cond (Nat.blt j 3) 0x100ea3f150ca4100e9bb150ca4100e93ad50ca4100e8ae950ca4100e83e550ca4100dfba550ca4100df32550ca4100dea6150ca4100de25d50ca4100ddbd950ca4100dd39950ca4100dcb1950ca4100dc25950ca41007cbb7258641008d4dbfb6e5464100d98c9261d8c64100da3f950c64100d9ae950c64100d931950c64100d8a5950c641008a4d8fb6e48641007fb2ea4864100bdb261c8641009cfe6188641009c7a618864100cc8bc261d88641007a3b614864100bb261d48641009a66194864100ba261d08641006c3b725824100a80cb7b6e182410098ffa5d824100987b25d824100c83b21d824100bf8af3a61d824100bf0aeb261d82410079cc87b6e54241008d7a6194241008cf26194241005f3b724c24100ac261d0c24100bd39950c241005dbb7248241006e4bcfb6e482410089fa6188241008972618824100b98a9261d88241005b3b7148241007fe61948241005a3b70c8241009f261cc8241007e6618c824100afa550c8241009da61cc4241007ce618c4241009ca61c84241007be6188424100ac21d88424100acc3f6e9e0100ac43f6e960100abc36e9d60100ab436e99601009cc36dd960100aa43f6e920100a9c36e9d20100a9436e9920100a8c36e95201005c42a615201004e82a5d5201004e42a5952010098c35d95201009842dd95201008fc29d95201 0x100e8d2f7b6e54e41010b92efb6e14e41011c3a61d4e41011bb261d4e4100cdbb72d0e4100de52cfb6e50e41010912c7b6e10e41012bfb6dd0e4101193e61d0e410118ba61d0e4101183261d0e4100ef7a6190e41011f90f261d90e4101280c93b7150e41011fb2e950e41011f3fa550e41011ebb2550e41011e3a6150e41011db26150e41011d10ba61d50e41011cbf9950e41011c2e9950e41011bbe5950e41011b3a5950e41011a8e8e61950e4100bb3b7258a4100ef11a7b6e18a4100dfffa5d8a4100df7b25d8a41010f3b21d8a41010e8fe3a61d8a41010e0fdb261d8a4100c8d0f7b6e54a4100c8fb2e54a4100bdb2ea54a4100ae3b7214a4100ea10d7b6e14a4100bf3b2e14a4100bbf2ea14a4100f9ba61d4a4100f93261d4a41010afb6d94a4100cffe6194a4100cf7a6194a4100cef26194a4100dd908fb6e10a4100aff2ea10a4100edbe61d0a4100ed3a61d0a4100ecb261d0a4100cbfa6190a4100cb726190a41009dbb724ca4100ae4fcfb6e4ca4100ae7b2e4ca4100d88fbfb6e0ca4100e93e61cca4100e8ba61cca4100e83261cca4100f9fb6d8ca41009bbb658ca41009d3b618ca4100bdfe618ca4100bd7a618ca4100bcf2618ca4100ed0dca61d8ca41008ebb714ca4100dba61d4ca4100bae6194ca4100ecfb6d0ca4100da261d0ca4100b966190ca4100eabf950ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x15a4876932b0405a2875932b0404ff865932b04057e874932b0404fb864932b0405e0543762b0405a7547652a0405a5437652a0405bebac321a0405bc54a321a040570872961b0404ed862951b0405ae56c876921b0404e9865921b040568874921b0404e5864921b040564873921b0404e1863921b0405a6543921b0405a853e879321a0405a64bd769321a0405a4759321a0405a2659321a0405a0548321a04057a543761b040561437651a04057a547321a040574543621b040576546321a04042d21a960a0404a7864950b0404a5862930b0404a3865920b0404a1863920b040566543910b04047d862910b0404fc879210a040529317650a040527217650a04053c543620b04053a431520b040538435210a0403f7fecba890404203b8edcb8690403b6edcb7690403b4edca769040469fec97690404673b0edc9769040526fec87690405243acedc87690400cf9c02ea1cc1014811e949fb6e1da41013f92f3fa61da41013f12e8eb3b661da41013e92e3f261da41013e12dbb261da4100f94dfbb72e564100f90df3b72e164100debb725964100de3b7219641011a13d7b6e1964100ec72ea1964100ee8dcbb72e12410129bf261d24100dbbb72592410139128ba61d924100dabb7258e410139fb6dd8e41012fbb21d8e41012f11ebe61d8e41012e91e3a61d8e41012e11db261d8e41 0x1a9b874a0401fba5b874a0406a5a7b964a0406a3a5b964a0405b9a8b864a0405b7a8b954a0405b5a8b854a0406f5db7e93b0406f3db6e93b0406ef74dba3a0405adba8c93b0406e6876c93b0406e8754c93b0406a0987c63b0406e4854c63b0406e2a54b93b0406e0a54b83b0406be654b83b0406bca54b63b0401b7a4b873a0401b56b854b873a04063f577a8b963a04063da7b963a04063ba5b963a040639a4b963a0406376ae54b963a04056da8b863a0406aa54b863a0406a854b763a0401a16a654a873a04056174a963a04053f6a254a963a0406a054a863a04067e54a763a040636874963b04067a854963b040678754963b040672630876953b04062e874953b04062c874943b040639670547653a0404f2dc8e92b04066fdb6e92b04066ddb5e92b0404ecdc8e52b040620987e52b04066573dba2a040662543c92b040660543c62b0404ffba8c52b0405f6987c52b04063a543b92b040638543b62b040133a4b872a040131a3b872a0405bba7b962a0405b9a5b962a0405b7a4b962a0405b5a3b962a0405b373b962a0405b143b962a040626543a92b0404e154a962a0404bf43a962a0405ba875962b0405b8874962b0405b6873962b0405fa543962b0405f45b2876952b04052f865952b0405ae874952b04052b864952b0405aa873952b040527863952b0405ec543952b0405e6) (cond (Nat.blt j 7) 0x406feecbf98b0406efecaf98b0407a4dbfec8a0407a2dbfe98a0406e8dafe98a04077edbfc98a0406f26aadcbe98b0406e36a8dcae98b0406e3cbae98b0407760608f6fb26281001821dbec87a040772db8fe6b040735c97fe6b0407f4d87fe6b040731e97fc6b04076a7f7db8ec6b0407f5db7ec6b0407ec6a4d87ec6b0407ea7a8987ec6b040670dc8e96b0407607eddb8e96b0406b4cb8e96b04066adc7e96b0407e7db7e96b0407be676d87e96b0407bcc87e96b0407e1db7e86b040732b8dc96a040678a8dc96a040679ba8c96b04067f7b9db9ec5b04072a7b7db8ec5b040666d87ec5b04076a987ec5b0406e7986ec5b040766987eb5b0407207addb8e95b040674cb8e95b040664da8e95b0407a7db7e95b04073c987e95b0407a3db6e95b040622dcae65b040620dc9e65b0405fedc8e65b040732987e65b040779dbec85a040777dbe985a040775dbe975a040773dbe965a040771dbe865a04062dba8c95b040724987c95b040722987c65b040632b8c965a04072dbac765a0406eb623a8b965a0406e9a7b965a0405ffa8b865a040725a7b765a04073ddb7e94b0405bcdc8e54b0406ac739db8e54b0406ee987e54b040735dbe984a040733dbe974a040731dbe954a04072fdbe854a04072bb7dba4a040729a7dba4a0405e7ba8c54b0406be987c54b0405eeb8c954a0401fd5e0 0x143a852a046d1a894fa92e14a81d86fe5b072f618e812a9ee5528100cba700432e9ce010fdca7805cea14a8173a481d9086010ca4218053a32b61928100ed81dc6a138818330ca74380429d082012ceaba61082412c3f728e0172c00cba30068ee10a8100ebd9858b588c80fdcba804ef0e802b91d8fd9ba13e019dbc818772f40617f613c43c560702e1952014af7212f7e985209041b68ee14a814b717d7250a74218079508424100400fdc94043f72620138ec005f962337fbac974a0456e825188f80ed0ac1d0e58ac11ad62dbac954a0429d0c2015b312b019d0bb17d17d97f87dae9324ec13bf00dc935052c8415781964c82816eb017c17cae9f25ac1bac965a058a94c0037f379443f6612010fd98380403f661015ea5f40fec968043fb2620143e42464f1a6a7b854a04a00a843605ad8029d0d8167f2b7c98432905a8a60f14ac10a875480504ae46a0c3f61ce014ed0e100db03f71520116d5a930e00dc03f6616013f938ecda8d2d46fe92e18e814acb8fd96a04036836600b875404ecee3f716814601226a23ea00c6543052cc58c5957b6e9314ec1984c53b042a1d0e016a40a8430804aa50dd48281c96520904033e0fb8748043ee152013ba13c0ac6a04ba01ca772ffa6c101c94183fedbfc9b040723dbfec9a0407236bcdcbec9b040722ecbfd8b0407aa060dfb6fe62c1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x44ad2addf4186f12f16d46d00fe655048963e52b0661394ac12b65534700e600187d43f4a77795a96118c49c90098653059a15806d9eb1099da3b14842410a8721804c98bf3f94842410c3f0e95dfc3d0e6b90e1139c96fe5b0407ff4a17735a30752bf6bd076775064811dd5948ac2c42842c15a69ee1928101ff50dd1fddc56841ccaf5aec1d1dcc18fe410ec3fd3fd8ec18350a86528042a9b1fe65421090402a151810a8421804b794b42a1d4e010e5532760b07a5d4ca413760a43208043a1cac372e92016ac42eb25d6810f97d09d0dc3726120112a984e62b044dff9884241010a58b5c4521b7010a1fb81e9efc03f72d017b64333f9127063060cd8ad3bd1bdd855c4ab5aac191d8c18ee0627ad76f76d76b7694a974a863a042fd1e832e9d20100cba400432e902010cba418043f72920100a5402040295048154021951410065425069ee1968128fc829d88201633a5b862a04437994842410a875280469800a7521804a4f017ecad875a07f995024112200329d52010ca7528040329d501547621a05485d82c10ca521807a58842412e201fdd9ed9d5f3e100e9655057d13b0ec9bd0329c8601e952109069ee54a8101eb0f983990b9c814c0ee002ea18c126b669a5b863a05c8018ab4224ac3f200ba85304fbcfeddc8ca41d8182b16717156b5756736715cedd395cdccb580a4 0x430a3ec96219046e4ed5db401600dcba38068ee18a811292222bc075012dc2c12ec5fd3d41e43065bdff45e029819a05e32a923b22d23163312f63f6376390ff12e2b906d0fa2e11bd072ec96429041cc88004b54fd7ef077062f57dc2b92e45f54cc50627bf5b354432b70bfccf4372e960172a13a1a0ec963290404b24fa7ec074062e97d0193f0645300a8741805e7bb5af44d7f30aa4b5179579062f5eb4291cbc5f46ed2ec6bcc56b56527523f0a852180458c53380a7621805ccc29aeb261681985e62b0404f47e6574132ecba76907f258ca410fecb4804cb4be6d3260e810aa7b6983e62b042e41f8073673012c1404a57af07e4a916d56d3eb43a762a04029d5001136288c41d9c858d44a45bdcb7b2594a4101285ead5a418ad7e53e70074323044cd6f88b95e82a1cc601631437521a05ca0290c4201e96520904c5d48281011e9389ed018a6a4b653a04bbcb97a58c82415b6417320a04295042014261295704e60a17b623ce9653290404764744f200a8744059dc2a1d0a01421760b05f00b8742052e1ea92061e16c818fda74b93b041a11cc4dc187b0659c015084810a10660075425041d9cdcedc02dd50011f01e27b00dcb54804290f00953250487f76e80fda74804afe92e54e81963c52b04700cb951069f725a812f727f96c10118d99c1d81b07c5b72b72d15c467) (cond (Nat.blt j 11) 0x10a81f32640fecb38046c87e54b043721ce01b3c872a04037261014ab6f3014e87eeeb21d2814a3c87e65b07f9948641001d450c1a3950a3c2e80062bc1a387e77b342f3890b9014d018ba6b032400fec5405acc18ad607807fc1a8790cd5f9451f442519bf40532062e01a3507158290842010750842108058d933908090b41419819c41bd1e16fa63e0b84308047c10dc84281001cc1b52fc19f07b70ac002741c9ed92f80403fb256010fe954805acc0068ac18aa67607631080418ad37dcba432907b258c6410fecba80418b7014a578403726181062a002e9d1417e177f00a7432047e07b19e01983721d2017d79404223f67be0018a306798187761110fdcb5bb503c803fb250100ec9830401fa0627ac1fe1e61f400fecb40403b258c1243fae8e017f1006521107fa5886414213f9bae954a05ed0026f061e419bc38186d3ed169008542104f1f863b2588241c96e95b04019484c1006520604183a001873066d880619c03a6150100fe955059cc7943fa6120177c3e45a80dc95480431ef3fb254864120fd8006184ee4186d066c0015084c1c985219072610864113a0087426048d4b9598c04e20bb063b96a93986a8c067941868060f01d8842014276af17426523726f5bb669661673075210805dc1daba59486414291a0074310804193b5ea2b02e067c07421080478fa6108641 0x41a63009865705da4193b6f773528372d8e010dcb648069f72da8100b86300590ee4ac10fda7380524ef076430804ac8991690cd3fa54864100ad0193a064d9c881c03f1b72c601a31064b92b8025884c17797690618c1a38069f01a32dba56c100b652507b2d94641738247ce9d2e4ac13b97690f3521642951b0610a546c10764208068ed90a810f2fe54209072db952c10018fe064b9c801966064891e92883e9d0e010da74380470b27e9f721a81ec86219043b56e1d2194a81728651a04029d090106200afa9ffa5a810e8fe95109053c000648dccc18f7a3b652a069ed952811fb5697710bd1ef2b9015e81938063d9ac09e81920063f1ba160e73be063d03891d0372e9a0116c0679c182333f33934029d51811ee1c02e9d841094a5d9cc4bd46522a12d066fcd39c8c28d0441e526ef5651f7015e018fc069e42e43e9bba90ed8ac112628372dd2010b4ecb76290407fc063e01a7514018840815230a76108043d139290ee4ac1735015b89b819bc0dcb65804192b063cdcf7b2d886414b217243a1ff122066d21f259681cbe965a05bdbfa588241dcfe98a0437215201069ec8521905af94d079801eb7f53ed6fb7e91ec0019a4564062f018be0639018e6063a828c99136e0455b81b42c8fa1fa1023c23e00fe96504e0097623051990e10d90f11b12a018220a521080429c84201)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x15e106ba4cbc1ab01e000b7640041d06f401d9088117d00764120419ea3f60b762180418675676f112d0e46ed14196f39de4193f5bf1b6416320a072dba4ec1fe9320904062706bc80190c8417744a4246f06ab2fa5d681531620b05ec829d4c6012b67750019e462206780c881af806bd81874ba6210905ef40298c94100a963604192b7354631018ad47da4b763a04fa06d019620a706b9d591ec1eb90edd8a817b31e92b00629439830b42742325252be0ff27b0b6144017f01af0061b06061b819ba2fc388c5346e064b949856b64723e2065802941ae55624fa7ae7ac1e82af06290372d0e010e42720bf5230b42bce97f65b049e32fa5d28100be0186806bb00218c941248b0e469064a548419b5063a418a1353fc40064212049b4025909413ff009b3d50842410b60b70ace96f54b07fa59424106385085942c100cb4ea7b863a04372dce01063fdcee18a81017b57ac1abf17c2ac078288800258c9410096525050fd4cc192d0049cba07841aeb065b8196a06589cd82942904c06ec3953881bddf81878061d8212858a7ae181e85b005e9a76b92b041d1eb0372dc2015a900b87020405e55e3065a41a37771276779061c419a12e31742a407052d571cb7e96b07fa59464112307a1220e3ec87529040067f4193f064e4afc196506585cb41ec49d2e4d7a5a73b92b04195dd0186e 0x10a732080406a1681aab37f0f90fa34e1210e6066c450ee73b652a0418be66a41ced886815f91b2dba4ac10019ad5b100e952507fa548241fe92109059917d0a00192143d6291201807ee065f81a34060b0ab4197606499ff8a005421104197f0096521047e5576212d2b70ef00a74340429d0c6012e90ee63eec8742907b2194a410a73108044ccb8dce18868172e00a91fd41aea068881a2b2a65a5843952b0453681250d2fa9ee10e8107e1b922b3b523122846f015f0a85fc81820063e9f881b2006bb41b33065f02d16804b81dc4b61f2552812b12e07e54732261b4225019a95e81b3106898da18e96fe5b052e5f8c197957d00b8732041cc1e82dd08601cb7e54b0406656633631f43240f0381aea063cc18f1063b4bd900a20f1065f50dd88681007621204898347fa594a414b65aa06690066163f27633f06b807c120a53201ee00a87420419fc33a0f71f60ba160ec86329041fbb21d4e41065f07a030668078001d0c8415a5247806f47840067e321f94ac1067b92bcbc878469ce8fb2d94a41065889c47fa1f254a811f4018e18d81ab71a62ccd879c38d0f819f406bc17a0019505c11601fb2dd8e410730e2065b9bb8fe88fc30ed1360752e757a266065e06fd2a92806f7b21cca411bd018c90e8688193a0eafe963290505d882814a64a41bb1b4065b0988d2e339e88062f631) (cond (Nat.blt j 15) 0x1068c036d95201b65c92b04006ba5c8c1f0197b00a8752041b6a06be9ed036dd52010e4061e41bfd07542180419f600a871205a841973008743305dd802ea10c177d4233392f8064b4029d0cc106de5558197eba6c95b05d2994e8148197e00a65400552a18a817b4065a0306f3f0b7c865a0570002a1500106b44ddc1a2b067c4193b00a8412048ba6c92b055298868150010c400141a320a04193cba3c92b040298c481067c002ffb248641841920b06152486c130006abcc9402a19081065a82e19060176f36e28ceeeb21968118ef9cba6c93b04d9c19fb068d618f24ac12e5fec920905952482c10029721ba4ec16740b90754108042d806e4060c81bb6067e819e845fc941bd3b60dc8648041b8006a840254c9c106b9ced5c9c02ea54c13f600e96540403a54d4100fe95307fa54ca417600af00e932507e54842410a532080402a550010a9541804025950c16419ba064d1054c8281323627ba5c93b041d9042010b7410807fb24ca416250fecb7804e8adf2192816806a806b060801ba4067c1cb0bc09c48e97b1ef806a706a7ff06e8c19ef72b2ef06acce9cf8ceac372e9e0126f2385ea7be001ae36a70e93e30b86218041ab03a47fc060e8183006cf01934064c8be01b340e3066f82e00218c841781b2e14cc5de508402194841060a819ac2e52bb062a96e96e20ca542c10b4 (cond (Nat.blt j 16) 0x42deeb254e81531920b0400a900a831205bce0c6482c10b22ec46cb4c863a0449000a006043a621a04c69482812b301dbc1ab50709ccf81bb7063ed2acf8d4dc19250648c02a1508152c067c91d0fd49dc006ccc1b3276d13006fa92a4ea41b7946d063941c9fb41c17fc197d7e9621368071a41ab54737e543f7e37f127607100ba94304ed03983941b6606d901a620679039c19e00feda78041b41a9195bb5ff41b01ac2c01bb300ec953053a81a002190941066e4f0bf3eb864c93b041a640750c40a300a86520419eb067841c800a407b07c6e00ba001b2b76506084c57f069cc97c1a6f128062f41c6106ab5fa4eb41a1ef41a5f850ddf951ac81f20dc062067a5d2d94e810b7062e01aa00019ef0698c032e9941d7ecb6a041a250fed7480402994841577341c419e36ad001b2473e155e01a6c0085327057066e448018b5070e41aa57e13a50607b50617bd46300cb7650514d006780d28006c85cedd2a14e810fd7ba438062c81c3675ec82e10860100874270419a60db7218041a7f7bb37f6d0f43fb2da010ad42eec8643905f7f13019b91d00be00c932506e9724ac107f23217a4ec11adf214a8174a521a04a01fac1a2f0629c1a777b36a7853921b05aa036dd0601068c4286dd324ec106283f24c824107d001a2a49654a852a072e990a417e6148424106cafb2484241 0x1062b418f10640086525041a3000a65230619724ac14e0068f9c69482810ba653804369952010a10db7108076bb21a81145cb217a4ac168a881ab406aa1a800290c841076ba3c82b041ae8001ba506cac032a48c16e4069a019700b7b7c921a044ebfb214a41069501ae406a881c407e17eb06c9d1992fc1c7906c84ec01c29065b41d01a657c180188193506b941c7106bec1c7707191e0b41802a18c01cba6329058ea54a8173c0698072b864a853a041ae75c19fd7a90003b248c17e506c851812e5800c9826041c72071a81af40728c1c70070f56069eaeb259281281ae300952130403a549016ef643952b04bb02e190e01064c4dedba59ccff4a1e300942130721b952c100c9424052abb27d52c1001bee7b006bd81c6837f06fe0193c069c2eb21528137220021948c106280406ac03840290c48172b72d0dc8638050ac4f544a4001be936e101a6b0718c1c3b0ccbca95cadca50aaeb218e81484ed288006f9c19e936c0096523041c6006ba018fc06ab01c3e070ac1aee7740764318041921bac864a044dd1f8e0e43d001e941c3d37406fb41ae5063e41aa97af4a3fc92109041dc1aea064c17068a32e94ca4100a85360402a1510100a98510402a10c8100a6430049e4ef50ea54a81843921b0418f606fc81d8afc36d0c60106a946069f6eb214e81061b02f84ad1cbfb254a41))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1564001869070bc1baf074850e01cb1067d54a81ce600ba845041b281740ea06bb03b458c1d44d85890e9486810018665270738c1bac0e11be06c986f43a15aba610ca41007d41ac1b6e47d001863524073801ba91f877700a8430042b81b220ad0aa001861071fc1875424522072f81ba7071cf25bb16c100c965504ef88426061c419bf06ecc1b69066ed0958ffb25482410ac1f30b864280437210e0126dc84e52b050a400748c1aae4bfba7c54b07b25942414af4b0269c96e54b041b25001836071d0186a3f94f706df1be98e14f01cff073b01cb9fec965907fb25424107c643950b041fd67eb47b21a640a04981086542c106cdc286eb250a81001bef060bee9324ac106dd01ce63fd071d819ba0a006b72e06ac9bc81cbe06da01cf7073901cb1717a12b58ea14a8137e066d419b3739069d65508424106b881d403a615415a7cbae95b0403e6154100c9625051c036908601ba6c54b0592e14a814f74aa2e14ac57300da644053f81bfe06ae019ba43b1ad0ba46b0a8654806eb19528153edaec54a042dcc82013e4193e18ec6f95b0619324ac1daec64a041a590f14ac10321ba56c1ec8f95b041d05c01973b7c643a0436d90e01c64e92b076ffb1a8101fd01b3a6b85f44b5071c41d90cc6a56b803254941001c3006ec81b383dbc81a760e0072a81b32065981af6009865504197d 0x1062b01978065f15b4193806f0a95408053b80150804106ff88e53dd095ec8183cc962109040062a01bee075c55a4c7ba527141a281025a006bf01bc1c01b324ff474001cfb27d96c106cc01a360018a506fac1d6e2549003b25541068901d3c074d01bbe7bc37f6a45330e506ce81fd5941d212395660ec86380418ad074dc1b3b074e41d2652852a5f10eb57b5a11f40fc0eeec9fc5b042801bac0a8643807f148424106b864c52b043f139c3b0ab43b83bc0072f0187e062c818b446106f901d3646d073981a2a074b81bb853f073ec1d67074d01d2134025509417b57af2327ad00a863205bd9b06e981b3206cf03b93ec03b21541067ed0fd9f41d9d8d6841895e5b337641b3d06cbd38df73a642a0402a1c8819842109053c01ba8074d839b2eb952c1b7c863a043ac7b599018eeb210a81821950b041b7a00a8212040061c8192e06c8818a6062a01d2a074881bac533073bc1bb83c1ca40728864f7578071b01c6a06da01b260db7438046073f0467f1aa0ec301af306cc403fb25410f8061802c85d98a90e994a810eb07e00186e064a81afe2ee9f21ac106c8402a1cc81073dc1bb2071f93c41c7c56a572074d402550841061fd4b01ce8074841cee067943943083a02e02d12cc1b75065ec2f95bd59419630ab00186a06ec01d22439072c819f60bc078713a428c19f27ea0601f3) (cond (Nat.blt j 20) 0x41d6b0699c0072d82a41bb01720018f5063bd60779c3653952b041bac1674a577e070a018f87a0060e0ac41c3206db95d10f02e818fe0b77643ed062d81b6c3f04b35ec5e62b64b54b4001caf501de54a477d0709cf06f9c1bb500965260402594d8138fd93cfd948424106ec15c4e3c0318c94129dcc606d9c40dc952806eb254a8106b841bed061f400639818f000c9856041819c56f4f9ceb81ae74ee4f800b076f01dab0687f2ba4c63b055881c2766d561060a43725d20106dab25f996c1001ca206380706ee8fac02a5950100a9522041ba456500ec96507b1884241076d01da3063990be15254ac17c1d276eb06d9529d2a41ba34b34e3070855f04fde841d387ed06dec9c14c84b4b53a0a366717206cbc2816d4284fc5284006f902e548601132074940062e01bfe3b3075b01b7021b1c5a81d704a7074801a6412a06fe3b214ca412c1b2b141b7106d859ec1a690a85318059916c0dd03427c85e62b052b01bbd0619cf94fe0ac80062d01d6c4a3073f06b83f42986bc04323e406ef53b00539620069a02c00062c41bf73ac075941b69075a52801cf9572074b81d61071bc03b261c124253536c5375fe5a85aa072a81ca806e981b64069984e01942b99a81d3b063903c02882fc6a81bba00806fd4306c8d69c4dffb258a4152d7ba001bf33a8074fc252c06f7b9237140 0x44075f0824ed08c85ac1c620019391a0062dc1c61b7c954a041b7636a06488bc4ba018b2003989a8afadd324ac12bb7f03686b073b852a048b41c3d73b521a041b722e4063f80064c419333d9b41bbf6730e12c1ba1071ddd717c81863067f583ac06f84de1694b80afd7068fd8dc3881de9520075e41abd075d41d7374b852a04037214c1229b7c854a041c3836206db8ba418fa2e0062a8ac898caddfa08ac8a80064b57b818354c1a3b6330a0071cc1de54fc075d41ab90087423041a3200b85400496675d647806abcad5b84f841b7bf96210904036d510143b862a05d2e18a810db421804cb02dad3218a8162dec8f96b0400648c1c693ce47006a9c1dec5e4081d6f06eb4ab4a4ef53857a060ac0064888071a0e077ac1db80769578d4e47060d0406a89c918a02cccc8233033333106fc00569578fe9642905ca80063fc1c65076dd3b81d6706aac1de85e067100ec957056b18915d5c83150842410018fc533081c62201de55bd067a14d43070990dcaf55cc2b41a2a6220018fb071847106468069fce8d5b93b81db3076ac1c355bc3343f82fa2a52772a60018fa071801db24e9075881aa65a853d67606a880071cc18e736506bad9d55bc0063e01db04e75b9070f90ddba99b803fb1541069cc0072857d834355e6009c01b69081cac017d14bc18f85bc004a4b843a0402e90cc1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1a62c91b06e8b246c1d7eca6a0418610fed738040065f41ce3078d55b01de506ca58f82a42a139428df073dc1877200108408146c4e046d06aa818ae06a981aa26a2069a19b99c01c84b428d4c8b3f747d5fc0a741080419690a3063cc1b6f3e707784ac01e3ca3b752a05bf17c12e84a929819dad914e30eda438053081b2f0658dcbc193b50b300061c84a5291ad01c285ec5c1b6e073b0ff496fe2a936d8a815c0065d81cbc0a20a14be601cf0061c01e794b907c07f5e9078b95941dbe06c898dc1df3078fc1e2c077e52c52c01b6e67c0076426068edd0a811254684b43b64a03e26b006ce92f41860063981b6052a06cb99981ee8ee54a810ea743804fb56fcef8015080c16ed5e7852910b07fb244241b52c91b0614b246c10ec854805f00fec85076bb2de81fe8621907fa1486410feda3805d868f6d4a81a3db42a05bedbf6d0b246c106be81b3a36a06fd10ed94a81a7ecb6a05ba2d8b246c1a3db62a040064fc1941ca506b06a620076f01e287460e85b736d52b134063008432505cb81bec06fa1d80bd1a819901c700ee1ae73b842a04dc4812a0096503044b01924b7c942a048940619d81ca0066077c01dbd5a2096c418548c1a26061b80064e576757c1c7f065064077c54a01da15fa0074326041a66061a98f81a241e07ceccb98b9cc06bb81be806f996b19e83a0226d 0x1001d7c073f1a079fcf4f11ff06df818b6070e9089cc81aa2193bc35f416cfe9421905e8490019b4066d8c079a81e37675341bac0604f4073e81e7d4ef074d180758c1e6c5a3077f0032e9d413e70719cdb828418af06bbd3e5a95aa58e84881b6906ea41c3f0749dce994a810632b8064072a81c764524d4061d150019b1281eb44f4074c41e695a0077e59c81e2e6b700ec9560419ea06bc13a9db803b19541679164078e01b710690718c1c3fda7ec6b042d50a40066b41cf3079955f01df506ce42801e76193a07d850798c1e3066e06e9594ed074b51078f5398b881e2dcf24ac1062e036dcc2014f1007430205198196a070f9c5f1780066a41cef079c824e4074a4d079855e01df106cd41d313e20768c1da1070f41bfd23f13913e6a106b9c18bf6ad6a33f532072907c5f04640019a807aad3acc073b81e60577077c01b34078f81e2b078e19a51e13b11e52ac1ab406ad818ba06ac1ab1ab8ad11f01c2c62d4640f76a2076804e032ff6a007b081cb2065d8ce4fcc58c1b2200fcd189c8c1e00066981e3e078d81cec291d92a41ea94e96674ea06ad1ab11e91881cf000a8702041969574077b41b3147606ab4ac41c2962c06cec1c31070941c670f406abd9dc18b7074948b59ecae9cfc9cc5e1d2a14a8146400a7521041c6306de41e64073dc4d538d42a9541c7b0719c02988441) (cond (Nat.blt j 24) 0x106db01ba0073d9e071d81af06fec965329042e194e010019e9076bc7341b41d2f07a856e01e3106dd41e790748daa81e66079fc1e6c1321a2073941ca90719c3e8684bd53a802610d411a4262141c6c7e600a741705badb841b617e300a8640041c68228084d45a5af89b9e80bb09885e07d40067941a41d2b6a60798890c4b83d8685ba45f42dd0c601527072c139c1c62079f16cc1e2c06dc01d241321374f4071f9ea0cedaf0f842dc4b84bc00678c19e91c19da901e60074a44a818fd063d4de03d03c59881e77071ec26e90f716013306d8c5986a84c9b846b019f35aa4e206cfd6a46a1ecc6b46a41cb32ab3f40019e2076a1a8c1e3f074a0ddc3cc1e7a5b1078a8026148c1063cc506db41eaa079dc1e64077bc19fb7e377f6ab06d841b3f0e506dd5cddccd3629638071adfcd885bcc1af366f6a31bb5fd161076ec1c35c964309049d9aeb6ba59281e96fc5b040066f41841d23079d56b01e2506da59f81e3a079b41ee0074f548165420c18f7372063cc3b85c98f01c714791376e3067ddefd3dddeda9c1b3d079981b7f72f3c1dc1c6d66b410e00066f14541e745ab078919f41e39074885b5b89ef93d81b3c071b9cc9ad80066ec1aa767c501bb3074841ea44f607af93f81d3b7c1e73079ad09cb4f41836dd0a0100b7422041db1a73b42b051d0029d0c014ab071dc18e3636 (cond (Nat.blt j 25) 0x41f31333672008532505ed002e14c81a4b853a043f6d4e01075e4197f43b852a06594842415650fdb43805fa199c182a064f80064068cc1a3173706ac41eb05e200b87440402e190011c1cad072943f6d92010fdb74804183511b81fa42062001a2c7dcc81a7e075b01b2806ab0fbc1cac5ba078e81d3606ca9c5af63753156b0a8431805fc5588185af16cc1d6f01d068a81aaa57a069d01d6406bd01970075b8187642d062801b6a76c5b35b4066e96d40701a2972f06aa56e01a316f3069cc1d6306bcc1c2f078adbddbd41a2534021d500106ae0196e0075427041d6b63a1bfb18ca41061981868061c9ed81e7e5f9536bb216812018a5061cc5072a46ba5c62b07fb188241001de806bb01968075981a6c074f01b6e068a9bb1ce9cd1ed18f8187e6bb0db54080418a7079e551d8828107290e070eb6ba616816260da5218040067f41ca34520749ce07584d6b00c02a1d50100e067ec1a7b5a9327071fc1ca10688db941ae5077ec1e290a85418055ae61718ac1c985209058ab25d506410669c5bc4f3f188424106cd818ec72e72ca4d873a04369482016ee0feda4805c8f6ba5d681004067c41cfb06bd41a713b4071c5ebc1aed0d7f1c8d7d80067c01af406ae819366a37ae06e93fb194a416637210019ee07a981d346af074b96f41e3648c19bd01dfc00c985505fbdeaf25484241 0x1076a5d07decccdbd81e2c6377bb73807aaddfd7f9cc81ee707c89f06784b06fc41843074f589d8ed3981b7d06ecc1cad9324ec1001da70065321052981cec06f89df01cf00086531041ae906fbc02e1940167fb7d865a04a47700a753405a8c3f6dce01965310904da50a0dc4fe8c3b3064c0d38ffd4bc00a8075fd307dc4ca5bb019b706eadec5cb81ce9076d69d6e4ec10a75418043e9d520167d140218c8c1141bab0fdb658069ff6da81062dc1cff001da806888a073f800a07a9726079e5db4c841bbb072cd1dd1c0efc1cbd7af0f336d06106795d2d886813670649add724ac13a83f40fdcb78053b148c1cfa0dc8658041b25001ecd062f9842906c899f47e41d68073e178d98559569dcc14841e26426ec87439043721c601067a01b7ca76b93b057dc1d7f5fd5ee4ac4e142e2225ed6b95f106c94eddd21886810ea001a630760699418af0087431041aba062e01ee5007643205bd01f2c06ee41bbb0064323041bb25f1481bae06e9292dd4e814d2462b7d965a041b3c7a05e65ea001c01a3f07a9450759c1cb1072ccd076856f41bb51685ee4430096527056ec1bf26e1073a9abddf8ff59c47b4fe94e4006e068f41d7f06eccc07a8c1be71310fdb548041eee075d81bac072b85956e81cb0073d01ce406081fc10e1994196066f067b16f90dd5a93c9afc7adab54dcfe0006c)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x172206ba9f99de41f2e06188df490740da754805bc01a2306fec1e01c33074ad3bd2a53a01d350609cf9402dd48c1101acb88ffcfb95e259504241654921b056fd5bc5a11ac1dd19c0075841ae57e106df41d7163c5285be53047f66900b6542041c34676432cb5e92b045951a01a3700183a0a906b89f803729d201074f5ef41f2d6e2ca7e95b06e9f256c106ddc19fb0feca48056dc1bf0067077e81c2e078b01dbe662a4c653a0614e482c13ab4a1073b91853fe996e4ac1c65e92b059b8bb36bfb1a81001e28076f90f01fac3ae060c01f41fc00846ea47443b0789c02637ac08006ac43917c01b2f074c51d000e306ac0192600e963505d881ef707cc81bc1d39061cc4070077a41a6307eac1af73f10b63b07a9854932b07fa590e414a6076ad2900064880258c8c15f947b0dc9658048ede901bbe6a35e972c772425001aa907b9dcf01ef1079073fc1cfd07106d063fc866c074cc186d061bd7e8029d510159acc1b7c068f01ba2066b81cd7d9ea1cbd4f9bec46bd4786312395610fec878056a5f46b76006d9d4e1886810634a412c06fe0fe000b8074bc1a3907bcd6063c41901afd7e10fe965804183a73d06b4ae17a073d0eed52d8868142c064f4006a89cd41981eea06a076b01cf6073e01e2f0726c2001aa106a8c36325f1075007541205f881d2e4a3068d01bee001a7f0b2 0x42dc5d938036dcc6016a46a6001aff1320ef07706e06c8dffdec81f6707e88196b065d42f81b7706d060ececd8a1ee01d7f681da106c58a7f17f3209071b41d41d650af529522070d51d41c39075bd1f8186163106fccffc3a84773081ce53fa4a80692c03f1078881c72078f91c2dd724ec11a35aa069d44001afc12f7b5075f05194991ec1bf00e7075b01d6207dfd7075f819680bb06dd01b207fc7af07d901bb806ec9c8444a56cfbedf2596814f95a8071b402e1d00146c069c8680062b7b2075e420c2a41c33065bc1bc1c2f11faccfc5001df80a606ed1bf400aa06aac1c2d76b068dc006cf01c3e078c00075d5eb830a30a80718c1d3b863e92b053dc5060f0fd0007d8dbe29d6e0ec106eb81e32328071999e8fbd4e76bb2da813a7001af07a331becd0a6066b15f469c3fa936d4e811019a9a4db63a06d8f24ac15a1534064d41d7d014ed886810a04e9171070f50f4006ba83f42e8189837e668075b81f6d141d6c075a97cc19360a906d89906bb9fa9b91df41f32081f38062c1dc55f81e179d3a5685a807801a10851bd1cc00fc06ba4185f85df01f310b96165cdf599c1d6d075a4182506ed5a881aed7e96e30ae0d1c10c90d01b734720b95418050e54d9cf198c1a285e54e14a643a069805b8006b9c1ead0fa0b537b665075ac1f6a00a7640041d6807598182277f) (cond (Nat.blt j 29) 0x106ae549c2a41aeb53047952e001b3606cf1fa42bc029d508176000a7412041db806ab1eec1bf22a7633060b18d95d401660a0b41ae1068dd5cdda01dbd06b94006cc85941fb50f2076e9f944882a82841b36060c9407f981e76437079b801d0c941069ec1db10728c2074b4186d060ec28314f20db841dbb063dc4073854bc9c54e0706b8dd981a2f068ddebd4ddad09c01927141d2b22c18006cc058df8d207f901e6c072890d41db0079d01a7a07fe44802a01fc1b34060c01fb30f0076e095ee4f1fe64329041db9063d403995141072f9be94b09b94d4406b801d7e763227068d1eb14d1ac49b41924521960b041d27228b4c962a04006cac4f81e6f069d53b01de543000a8746041b2e1206ae5275e2068a210e58ac13af063f4006ca04ec1b2a0f80a007706cb01828281e6c07281ae56d43e5eec1f70072d07f81fbc079901c7a42d076a01ff16310c1fe206f901cbe6f472d062f96f8e52622062a42822306188186a081aba4fe6ac075914940075e41d7752b22352d001b2813907ea43988079a839c1c7442b076983d98bd7881c7e061a80361d08107d07406ca418256b65b2069bda981fb9079841db3076c5de4186756407094cd81d65071e5095889fdc1d75078a4eb4f9844ae069ec1ab36a90d18c1ae13af06baedf254e811400b91786a910013507999a8cda35dba4ac1 0x41d2b07ae5da019e1062c4182e074e41fe907abd5e01dbb57f062dd6d01de546967212ddb24ac17a66ff004310205bf41dbd1e807400e0c588fbd2c0519bf401a406dc4d0708c70a0f81af90729c1f7d061c4585de8283613f19af819b5062b41ff80749c1eb5764060a81fe50097545041faa062d818684e6066b21d324ec107aa5afd2b0fb12b5d52486c1741920b05be0006db01ff3070901f76060f81d2207ac01bfe0a8751804283806bcd9d11a81de306dd5fc4407e9c18b10618d387b1fe5ac17ec066a019a607f881eba067c85e01dee76bdaec75a052a05b129d0dc006da119c1fba0778aeb21d6810dc8758041dea62c067b81c7a072d12881e7c001b6517813507fa1fe1407ef41de30b406da418657382018a13f966e07795b8dfac6cc1b81de907ed41e2f077d4369d920106499fac1c20062904c81bfc0a347f0dc754805db81f6d43e4ec060d43e61d724ac1c75e92b045bd1876bb21e81dbfec7a048f0006cf85c44b8d076f02b41b62060f9cc41862077f81fb47f15fc30283c3e443f1c1e660698048c025948010698c283373407787fa58c64100e652505f8819bd076ec1921066b5d981e6d3c1a65fec96090418326b2623b4c873a04006ce05ac4a07076d829c1fbb0f80ac078d81b3c060e1cac1e3400e962505380e801e614f8077842063f41e2d076dd0e419b9)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41ee97254ef06bbc1ce70019f6a5b864a041ce706bd4006ec01c624af078a0283706d901b3a073f81cea068e019f6060d9bf401e206ec45fdae11126065941ac1c61681fbb062bdb4630a0d8286b070cc1e33060d9e88806d8c1cfd547631a0425b806cb01dfa077f92a41b607e06dcc96c4007ee418ad6b6060d1e801963063a41a630a0d01866068a5fa81ef176307ba41af3664077a41d7d6aa06cfdcc56a836d4c601b5c963a06d4f24ac1631920b0539c01bb0639028787330db54180428a55419f50688dff829508601077c81df054b862a04407884298347a311e41ebf417630a041dea06d89cb81db81f9001ba3072dc1db106b941abf06cf5bcd5d00067c018e4182dd8c60154b762a041cee06af15dc1de457907ac019b4001ba106dfdb070c550a1b0183b0a0981c3b1260a0ec1c23281d3506c9c1ee3072d44077f41df50fdb758044bc19e2063802dd906015a0073ac1eb106cc419b3728576574001b7e06df18070b920a1a41b24072c82823074c81ee07a50a1845a85b003fb2441181fa7061ec747a077cc283706ffc1ba541db9ba019e7066fcb599841caf141ce9137b76c93b041b2e0a764180436dd920172356f076f15c41ea8066b0006ddc1b791aa4c1c2900b8752041fa2061d8372dd6012c286206bf45941b7f15063b072a51a81cab77e0a0e858ca6e2066e41ffc 0x5d1f31720a60c28f507cbc1b3f0650096313045e028f807cf17e01c64007c45c01e7f07a942f428a806c072ec1981bb106ed401d504c1081d344ed1774fb76e06de01a760c1f64002ec1cb11ef3b016f7f86b80ba16e079f45081f63069ac18a15ed6fc4c01ee16d079f0ebc5b9fdc2e81cb0681e7606d901dac077b81ce27f25bc6fb008c0cbc022f339008b82b4022d06ab0022c743952b04022a06d84022906e900228071bc0227075b0006fcc18a6001bf27fb001bf1761001bf20b8721804006fb9ecc007ea403b2e1c1001fbb00cb95504007ee4032e54c1001be9072001be61eb001be54e4001ffc00b974604006f91dcc006f85dbc006f8168c007e8402a58d01001ffd67c001bbc06ef87bc1e01c6e1ac36d12c7b56750770fe9858041984a9e078e41e3f192e81e330a1882877070fc78028ab7661e20690759c1a67e963109041efe0a2c0407bd16f429d8c601727b7dc96a04183e073b1ad41a95d80073b41d25173067cdf116b8006ee01bb60720a0f42872070e81c6806c0611a607fb01fe2103fa5d601366062bc1d6306cedeb81e33078ad807be41ceb66e063dc19f9070656e019f10748fb24c824106da16adcfc01e606ecd19c2a81fbf062cc68daf018ef06f071952c82825078b41e2b0a0e8286f070dd512a152fc40a28c28b17fb09c801839068ec1d6f0748428a9) (cond (Nat.blt j 33) 0x1ec6fe5b05fc819a4060c5fd400c194537e0a4bc28fe3bb7ee781a3d5a607aec1dc28b627207ae41e01eb70613624b0769c65210904182e067d0193c36a3e7062a5ccd8d400cdf0292d7ec0a3f01b6306bac1b7b06df402594c4107de0182c06aa8192e07ac802230ef0a2e81ce50a3bc1b41f850c6881eb107aa42d81df3069dc1a3b7c2931075a402e9d041062a41b74001ab506d0a28c1eab07aa41c3b070d46958841931068f4292507dac1f6707a9ddfb2e9d8e4156c7a206db03a56981c74064a0007a0eb07385e06a0a2d87fc1c3907accd070cdbb4192f2ca5ff06af49141abb0819e3078b41cf1061881b7506185e801f73060981aa507ab418220e90608c1c2d0709dba4192737b00c0790ea0a2d4a257f87f81c3807ac8406ae81abc06a981c32064b9bb01ce0741a47d42077f8182506dd01f7206a9018210e8060881c2c078b81c266e806184192677f37a001cbf068070c47064b41aa57e306aec28b407cd41bbf060fc1cf10dc9758041820073a9ffc2881aa20a1122001c2f064ac1aa37e10a2cb2fa616810dc98580419bb77c0ecba48041a7e07db01b6e06c077e01ce606ee81f83f81f40069fc8b82841ab3066e400a3885e81f2407cf81bba1787b15ff5fd00029d50410a2ac1f3006ea01b6006606ec17d029220a3e01bb8061ec1f2c7af06d99af145f5002fc1cb5 (cond (Nat.blt j 34) 0x100c9530041f3d07cb5e981b7d00c6531041e3407db9fa829c010a23fb24c641002190c000c19a400325ca800cc48ab400d13a600249acc0181ef90063c2e4c420100535dc00182d00142d40181da90060778001c1ec0181f401c1fe900607fa80141fef00407fc000c1ff10020a5b405cec02961060801af907007e8c2a81ba107ba4c071b4196924707eb460669419220a384183c06d065bc1935079bc1c71061f019330782770689d407ccc2e194a01da7e96b041e73070bc1e8369c860106cc018a0fec52190419b500207ea07071a0196448eac293c7fb06bd01f7e63406ae81837068065a81e6a061dc1cc1a223c1f2c2a76743e5070b01b2e075003181c670658d13aa0a4edfe81a8292a06dc41b41ac1ba94bc5f038186b37a07107bac1eed06d841a2166a060bd9a41969068e4df8cfad3254a810043cea029397f806bc41f7b06dbc1ebf098c41ab707e941ac1a41ba75ee37807ba41b3f668230068dc03a70a4e029273e47f706707f07d00b9540048988cc19a1067d41efb37200c3a50a4d9fd41941f41aee081ebc232108066801fa266100906b2ce906b019370658c1929065d419b3067ec1821fec6509041b26070901b4024e8829337f206bac1f7506dcc1881e81eb922f141f7f06ac5fd18f818f46727fb0a2941cc1c419ab065bc1cfb061c0182100cb65105ff82a188601 0x100308c20196f003060070cc00c19f0003079e400d40666a20030671dd8c008606c98009506288009674191da80090510800081881bb00018818ce69344f34185d07dac182f15dfdd9dfcc307cd46c41c3d079ededc1bf1a3b762a056a819ec00180184b65f40c3427ea060b42d028fd66a079b41e37067941f37063f419eb06ffd6a56f88fc07cb06061e28182c07da0277c0a4f01f607ba079f81e7806fb82d81e7c7b40c19e4079b018fc01d643341bb306e8419267ef00a318064b46b1fb8cb4008c214b4065411668a1c183b4fd631))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
        exists_eq_left, v2749, v837]
      cases h 10 11 13 <;> cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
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
