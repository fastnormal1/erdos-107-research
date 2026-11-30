import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)],[(1110,false)],[(2236,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10042403b6e88100000023c100dba940401003b6e1010000001bc100edb8204007500ecb8404007300dcb8004060036e600101606f00cb980040000003f04032a6101001a8032e1d01001a0032e1c810029c036e580100294032e59010028c02ea58c100180032e190101700f9865040540366194101307b00b98650404c0365d94101100d97610403c1d402e5d941001d80321d841001d002e1d941001c802e1d8c1001c002e1d841001b802a1d841001b01dc0261d941001a81d40261d8c100400cb85404000000bf04032e1481001b80261d54101e00b96520400a900c76540400a700a76540400a500a76520400a300976500400a100876500404802e5910101300876470400a600965450400a400965430400a200965410400a0008654504007e008654304007c0086541040000009f0402e58d8100000003c1008763304006900765320400720065437040070006543504006e0065433040000001f040261c94101e00765260407001d948810019401950941001a00290c901001980250c881001900210c8810018801d0c9010018001d0c88101e0074320040700190c88101a0064320040600150c9010160054322040500150c8010000000bc1007651204028019504c100d00432160402c010c8481004006540504000000af04019500c10040043204040000007f04010c8081 0x40703b71d601005803b6dd601004d03b69d601006c832e1d601004e83b6d9601007bc32e59601006b032e19601008e03b1d9601008d832dd9601008d03a9d9601008c8329d96010060edca4804012512a0edba48040000004f043b721201004943b6e1201005e43b2e1201004843b6dd201003d43b69d201005cc32e1d201006c832e59201005bc32e19201003b43b695201005ac32e15201003b83cc3b6e8e01003c43b6e0e01003bc3b6dce010058c32e1ce010058432e18e01004fc32e14e010038839c3b6e8a01003943b6e0a01004e432e1ca01005e032e58a01004d432e18a01004cc32e14a01006fc29d94a01004bc32e10a01004b432e0ca01006e41d94ca010079c32d0ca01007943650ca010078c2e50ca01007842a50ca01006fc2a10ca01006f431d0ca01006ec29d0ca01006e42990ca01006dc2190ca01006d41d90ca01006cc2950ca01006c42150ca01006bc1d50ca01001bc3b69c601003b432e1c601003ac32e18601003a432e14601005d429d946010039432e106010038c32e08601005bc1d948601005f4290c8601005ec210c8601005e41d0c8601005dc150c8601002dc32e10201002d432e0c201005841d94c201005bc290c8201005b4210c8201005ac1d0c8201005a4150c8201004dc1d9442010059410c8420100500edca00401403fae9010062c03b6e901) (cond (Nat.blt j 3) 0x10039ffb59024100cbccea61d90241004836e550241003aaea150241003bae9d5024100cca61d5024100deb7195024100de36d95024100dd83c2e995024100dd3e595024100dc8aca61950241002c7fb64c241003b3f6e4c241002d372e4c241002affb58c241002c372d8c241002c2ea18c24100bbcbea61d8c2410028ffb50c241002fb6e50c24100bd261d0c241009f26190c24100cea5950c241001e7fb648241002d3f6e48241001f372e4824100ba261d0824100cc259508241001bffb4c8241002ab6e4c824100b8261cc82410028ae98c82410099a618c824100197fb64424100283f6e44241001a372e4424101ffed6109040064dcb61090402a52b0987610904067fb504241001d36e50424100bd259504241013fed310904073724c4241001b36e4c42410019ae98c4241008aa618c4241009fed2109040064db9210904027a98721090402e265421090401ac1b10fedba8040000005f043fb2ea01008883fb2e201008802903b72e2010068c6a03b6ea201006b82803b726201001f83b729e01005f46883b6e9e01001e83b721e01005f83b6e1e01007c83b2e1e01005c03b6a1e01005cc5e03b6e9a010021ab00216f008ac5d03b6e5a01008a43b2e5a01005c03b6e1a01001a03b7296010059c5b03b6e9601001903b721601005a03b6e1601006f03b2e16010068432e61601 (cond (Nat.blt j 4) 0x1007effb590e410088372d90e410088b72590e41007faea190e41010f51a261d90e41007e372d50e41008b36e550e41008a6ea550e41007d2ea150e41007e2e9d50e41010f261d50e410129371950e410128b6d950e41012807eae9950e41011fbe5950e41011f365950e41011e8eea61950e410078372dd8a41010876e1d8a4100ffd0aa61d90a41010a261d50a41006c7fb64ca41007b3f6e4ca41006d372e4ca41006affb58ca41006c372d8ca41006cb7258ca41006baea18ca4100fb4fe261d8ca4100fda61d4ca410069bf72e464100f9f6e1d8641005effb6506410068372e5064100f84fb261d90641006cb6e550641010c86b2e9950641010c0dc261950641005bffb64c641006abf6e4c641005cb72e4c641005c372dcc6410059ffb58c641005b372d8c641005b2ea18c64100eaceda61d8c64100ed261d4c641004f7fb50c641005e36e50c64100eba61d0c64100cda6190c64100fd25950c641004cffb648641005bbf6e48641004db72e48641004d372d8864100dd4e8261d8864100dfa61d4864100c9a6194864100497fb508641005836e50864100dda61d0864100bfa6190864100ef259508641003effb4c86410048372cc8641004d36e4c864100daa61cc8641004b2e98c864100bc2618c8641003dbf72e424100cdf6e1d8241003affb650241003c372e50241 0x1017d569a1e50ca81017ce1650ca81017c5d650ca81017bd9650ca81017b5ce50ca81015c5da18ca81017a5d610ca810179d9610ca81015ae1db646c100c9b2cf646c10159e1dae46c1016e9952e46c100cca98ee46c100ed68cae46c100c929cad86c10139a0ae5c681014e212e5868100bfa9ee4c68100ede8ae4c68100dca92d8c68100be29ed08681014f21ce506c10139218e506c1014b54e21da4c6c1014da1d64c6c1014d21d24c6c1012f21924c6c1015e99524c6c1012e218e4c6c1014b21ca4c6c1012d218a4c6c1014a21d2486c1015c1952486c1012ba18e486c10148a1e50c681014821e4c8681015a150d8c6c1015995098c6c101591518c868100ba2952e42c100ac29ed50281013a53d21da4c2c1013ca1d64c2c1011ea1924c2c1014e19524c2c1013b21c64c2c1014d1952482c1013a21d6442c1014c1952442c1014b9518c8281014b1518c4281014a951884281009a7fb659241009bb72dd9241012bf6e1d92410098ffb655241012dbe61d5241012d3661d5241013f099372d95241013ebf6595241013e372195241013db6e195241013d08faea195241008ebf72e4e41008c7fb658e41008db72dd8e41011df6e1d8e41011d5283661d8e41008c3f72d4e410089ffb654e4100897fb650e4100983f6e50e41008a372e50e410089b72dd0e41011cb661d0e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1019b69f2e0e81019ae932e0e81019a5d32e0e810199d532e0e81011a2a1ae4ec1011b29dae4ec101a961dae4ec10118aa16e4ec10119a9d6e4ec1010faa12e4ec10118a9d2e4ec1011aa992e4ec1011d2952e4ec101bb1952e4ec101ba9952dcec1010caa16d8ec1010da9d2d8ec1019b21ee58e81019aa16e58e81019a12a292e58e810199a12e58e810199152e58e81019c21d258ec10198d9ba1da50ec1019b21d650ec1017d219650ec100feb2db64ac100fe32d764ac101ab995364ac1018de1db50ac100fcb2e74cac100fc32db4cac1018c61db4cac10108ae534cac1017a6932e0a81018ae1dae4ac100fba9d6e4ac100fb29d2e4ac101082952e4ac1019e1952e4ac100f9a9cee4ac100fea94ee4ac100f8a9d2d8ac100eeaa1accac10168a16e5ca81017d0fca96e58a81017ca16e58a81017c212e58a8100ec2a2d94a8100ed29ed94a8100eca9ee50a8100f9a96d90a8100eba9ed50a8100eb29ee4ca8100f8296e4ca810108292e4ca8100e82a2d8ca8100e929ed8ca8100ee296d8ca8100fe292d8ca8100dfa9ed4ca81018c4ddaa2d0ca81018bcdea9ed0ca81018b616d0ca81018add6d0ca81016ea1d658ac1016e21d258ac1016ad6da1da50ac1016a56d21da4cac1016ca1d64cac1014ea1964cac1016ba1d24cac1014da1924cac1017d19524cac1014ca18e4cac1 (cond (Nat.blt j 7) 0x1721940b042a1c86010015084201759210a05d52e4ac1467006809a82a194a0101bf7b3f6ea8101ddbabf2e28101bfb2bb6e28101ce72bae628101beb2bb6de81015bf72fe5ac10159bb63e5ac101ebb21fb5ac101eb2e1fb5ac101eaae1fa5ac101bbb2bb6da8101bb2a3b6da8101bab1fb6da8101ba29fb6da8101e821fb65a8101def23ae5a8101de6a3ae5a81014df2df65ac101de321f65ac101ddae1f65ac101dc6a32e5a8101dbe9f2e5a8101db5dc21f2e5a8101caa9f2e1a8100253901da1dad4aaa1ee5ac1016a6a3b7168101ab72bb6d68101aaea3b6d68101aa69fb6d68101bf69f2e168101b894929ee6168101ce93f2a2e5968101ce14829ee5968101cda1ee5968101e853daa2dd968101dfd3ea9edd9681019e69fb6d281013bb2db652c1013c3257652c101482e57652c101e82d97652c101b969f2e128101b8e9b2e128101b86972e128101afdd72e12810139a9dae52c101bfe1dae52c1012f2a16e52c1013829d6e52c101db93a2996e52c101db2196e52c1019fa16e5d28101bc12caa2e5928101bba1ee5928101bb13aa96e5928101baa16e5928101ba1d6e5928101bd21d6592c10129372fe4ec1011efb63e4ec1011e7b5be4ec1011fb2db64ec101afe1db64ec1011eb2d764ec1011e32d364ec1012b2e5364ec101cb195364ec1011cb2e750ec101ca195324ec1 0x5ec81f94e053242a84320a617c076620429310a04f941d9082010a85408041d86b400629d00a1070526310a048d57ed0b42845dca9549d906810842108065934c6c13a41a8075019884a43a83fae16010feb8480402e9d841061bd7062d418b37a277473a0a853280468c88f658c8241007632204bf42a1cca01342b01bb65908641007642004294a0a31821484201072527431a041836590c64179cb549cc42811683364a401fa082ed2e16d90a813fafe932190458ed93a4ec172800186056b4ad06506606706806906a5e526d06b01f8c03658d4100b98520400c84041d9321090535152e485b932a04fc5595f13b5564f75d8001839434cbe965a041917341d8c86010096325040258c841d962109050fd8754b93b042a1506010feb7580551d8c681547621a06ddbb4ac1963d21b056f00060d402590c413e23f02c00c840c12f658c42412d49d8c68113d302a1486015323216e50a81421930b053881d908601964d32b04006089ce7658c8641547632a04ac42a150a01076210806152e4ec152846acb9ed3b040258c0c100963130549d8c2810863108042a14820157c224962d31b0401ae1b06b2a8cb54a0400a7521804029d4901215430a0429c8420100bbdca18c68143a1660028c2d4b00875250401d48481217430a0659484241874b93b05d2d94a810a8742804007b37b4b326b)) (cond (Nat.blt j 9) 0x402a1d5012a62a47fc7ee0a2532761b054c9842c166a01af068d517a6f82565c18ec062801faa3b2da813c6341a01a4df03b0712c0a20a312700b87430437b10a54a975b642a0429ce0a24a20a30018724391eb351fc02e5d48137201ae1558192600186917c6b50a8061e41dcf25a84e1730ea875804f0a80a90aa0bc0bd0be36d0ab47b5ef00cb933047902f82fdea8381290386a3b25a81fd3210907b27f4ec1002a82fc2ad3b9fd9f913a9d52d8ec10ab0e20c2b52f42c007221f21ec1f40bf0ac77a0ecb758042f49d52ec29c2f02b9fcc2a401720fa875806a3fada810ca875804599b902a1d52010a8752804186a0ea3fa5a810640018b4087a478ddfc2d828ddc42d42949b490a80b366301a9440a963280402590d41063c40060d059c6074062c02d96ec434e0650720660af09ddc6cd19d3bcce4e841a42e81b02a42a00062bcd301c41a88281a02a0150c42010a60070ad963ed2b05efdf8d8ec2c02801ec1f40060bd9f41bc18ab0a963080551d8c2810b1482cccc8ad91806a9dc2593b4ec10fa58c82410737ba4b20ab00acc0365894106294218c8201086321804cd01957b02980364c841063069001825065062c418355b24f64b41faa86ed3b056ad3b52acbe46521630b041e4ca0ab10d81b06801e81c41ec1b81f06d01f54f17a2164c8681516320a042a14420101ffdf (cond (Nat.blt j 10) 0x10a54108076e1cca41417320a0401fa53e228773062ed4e1d95cbc3b2d960122b0ac1630a401ccc7e0196a253f8b53c2262287710a965180429d50a0153007c081ade91d842fc1d0072e1f576a063c83c1be9ecb7ed6b051063e5cf496282c6c45e4a421760b0429508601007c43f5d99ce92b418214e553b063d81dc78028c7a0284294197e060fc182326d00d9643043d36590c241fd96439053d02a818f2a3b5ac11ac12e5560fec858043944b86a69721d281db874390450f916b172b87d32b061ee4ca81071eb9fd3b04013217030398ce9113ac64ed3b05acc0062c47901a86cc1d86ec1e0193d4c19777390740777c18e10f17524019710618018327f80e12624401d8c9010ee0ac12f16d07a0720ed0e3ca8e96b041dc38c59c59471240e5963d41b04395fc5fbd5ac8b6a1bb52c1feb941905a9e14a506c1526410a044c001bc062a43a41b86cc1b018b90be0a5210804eb4cc43ad2eff65886410e22243dfaaa3fb1a810feca5807193a4ec1a5c642a0401b50ce0671ac1019686c1a01a50183fc51200fd00b8545041f401b30651aa0a8751804196572760194198d063ed2981edcf800e40ef006c0906200ca8630418a41a6062063294b54ac38ff658ca410096323043d438fb2ff66c15200f90e30e400cb752043943983fb1d6010e7c76ed2b05a8401a80a875380418f3 0x7650842411ea1bb009d819754d6e9fbca910454067a06d55d96c1fac3f04a9691d5ae064dd6d01d8c42011af1b71bf07632080469c2c86dc024c854131b9c78885770aa2ed43b7bc00d9645042946dbabf662810fea758043170942d31b045d9cf55dc6f41dc01b40611b5a74ed3b05bfc026c5b07e50f3066f82a1d06011f0417630a045ac606e1f42e61b15746fc0f30ec9658046dc3cddac026833a1eb0771ed1005ad7e25e5750d4685ec16ec5fc6d002665a07bb5aa2747bf5ac7e10ca5fc1eb32c338427631a045fc1d05f46bc6c9b7ae001963009863305ce588d8852d52ad1fc55a95a77be00a865405eef6e18c6415f76337aa863b92b046b46a86ac0067b818bb061c43ec183b13c2bb0a7632804588186e2a85e66247b71eb016855dc47b67b21e05f3002a18c6010c1e1e901ac1c801d50cc10019a20a76318061d6e52c1758631a054d8329d460122e01dbc8d15e0991e57a7af56e2660ca754804029d51017429d50601063c1f95d90032a1d01060e9cb83fb21e013355330a74218053f84eb2bb662813f53eb13c0feca480458818744a8db86329044a293218e81180194c441748631a0429d4c6011969d054c828100182f5ed32b1621666fd00431020721bb4ac10a7410805d2188681015a9591de403658cc11331680730fc5751350619d5cc6f04e8bc69321ce81)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x57e8183520ce81d8cf0f63e06b626060ec19bb6242ee060e43888a58e84cc7d04d039d8d819606341350ed27f1f61c7ec7e03295060100a5412048ae17259281caeb85a043b290601060903c02f00060bd890fe81823203ddec82807dc02b9218dc1a645ff060d019b45f3060b97f41832068ad79c2804f7659082410096425048804ac193762b1ed3a923a281b42f801d90481d96410906593486c10b87ac1efcb9ed2b04fcc07ed2b25ec164166079068905a881fc1b00f0746c42a18ca01083808eccb42e83883956dc02b05f42be1fb0609458859018290688820e11b05b61b10e42350b90e72331fc7f91ba12e00abccb4cacca5fe029508201233db873190509cc42810681ed01f9819ac2ab5ef0609019fd1ea5ab009763705791ffc4c04f8ae02d01c578819f366a57e065060d9fcc025cc4c11722c19e100a874404c0a8641804e0948469c7c8c9405ea7ff5e07fb36c5fa46857a7ef060c97b01821066855e0ad02a1086013fd0cc8cc945dc6f44cd51cc42811bf1f21f877200a8c19765e77fc5bd7f83695f7465067b1e5e97fe065f95d55e44a42a1d42015ba067d02d5924c428117845dbd21ef244bc29d886011231b622900d957cd185bcd5cdfa0182b5755ad2f94670b23d0107952469649320a042a19020100b63c17c0a76428042a190a01a76ed3b053fc5a149d90281 (cond (Nat.blt j 13) 0x4abdb1b740ae1f066c83b61d601064e191711b817f067d419363a01a812600d7637048bc197f2fc19ed4035cc8c100d9323050ec8809b402e1ccc1088c1ad89c07bc02ff68193316c1b317a065b4193137b1a32682721f20bc26006f22417d6b713c00bf941b024ac582f764193037a1fe066d131b2069dc5e419f70ad066fc576a852a049c09807fb6d9482412a117c085f8490192c2206241ff17d5fe1aa00bed6406bc19f4065a4192d37717f2641282691383e106b23d0b800be819e72271a04019f1067cd3b08857e8d908f8192afd94219058842a470aaa7ecb6a044d49981fe192e4ec100bd912c5f06a85c4c067b419ef06590192837217a23f222127065c81aa35ea5b20b9064987e988002590cc15fb306c4ad08d88dc8e2e174cac17a60c9f84e87d02c11d01ec9e57f06f8032dd9411720b800bc85e0822117b22210bac9832e7f4ec11787f62a217b0a2a7ec96a0402ef1a11490fca75804a8f2bfae28112700bb05f802a1d481067881939063f4d9c5bc8d07dc3f01967069e01836060d03ed6fd69c2b818fb5f1db8643904aa41c478c7a88c5427477c1f91732200a86218061ae4ca812361222e127d0eca758040620060ed5101aa022f13f3ea067a4182f0cb5428059a5509d86c100b8cb33f5fd060e03c843e33bf13c06980192b1e2060b029084201321760b05bd402e0 0x132316636100dcd58d1f402a1c9010753108042a0842010043105060a50c68100db41afc065a659750ec1065f8fa05f9fa9fb0197a53c2f90ea8728046b000629cda98c003f6e541068a8197b3e51ed16b00db6370588019b60679019ae53e0096525065974cac100b943505995fddfe418a436033eb94ed3b054a94a01d484201db32109049e07ac44b20c8621804cb84ccce0bc03b2a1e010032a196010761320feca7807b3f66281ecbfd3b043b21960186cb32a04036a06698196a3b41bc2a1066d01a66064b83ef659486413fd2af7eb4fb00cd81c419a4065a0ec86e89fc9886c47a81aaf06b1c9953e020f90b77b226c2214ac27900cd4606b1e70602e806f067901c01a87a41aae1b00659cec46e498459819a332e1030659459d8fc1858d422af609e09ec1909f00066c098819663b00e37e6060889ec8ac8a49e89dc2f89e0076f37d0cae49d9294063876c06589485902c137b2742b74a30019fd3300661e26cb8c1a819bd341ac1948f41a290688419623ac1b413238197e279161066b01abd2ba23014ca4c63600ed6450403b58d41064f9ca9f817a0de1188d0cb7328058b49e53fcf00cb06f8afc7801aa5068a42c83bc1f18e8de10d0fc98a9ca98b1bc93b018fc3270643108054990c68127627e0ec875805fec5bdfdfb3f6e281c86ed3b055cc5c297218a8100c941801ab2)) (cond (Nat.blt j 15) 0x167a3461419313e8064cdae022b81c44227019e83c3bc0005421204d80cb8b955e80063c1b0668d694a064b9ad4f942a594a01064a41abc0098651059d41a70064c818e6063a01a720ee0688419e542f2372fc2bf66b162068bc1b6008ff4e0678ca13a2b71e526f32a2f432f001aaf17513877200b764305afc43290a752080429ca93650c424101e996a95c82b8af7f64c8241060fccdc7cc8885fcc1c048192166e062fc18e1069ac39c19fa066f90a08c0bd4ae19901a2806ce59c913fe3fc3c19f23240675a8570758632a04183d7b52ba46d3351f12ab758642a04617e0e40eca65804412f6b7066d4fb69b2e5281247f45e87c7213b4ec12403f03a3066d82f403a517600ca8640419270ca642804fb51cc19b30018fd06500b8647045d76e1086411e9a5c842a0400cfb84062c418f3065b02e419b03fa2227760680ca752804197337a3763e7667066b4caca846bc8e4bd0af8be40062e598940818f163e065a95b018af0b7067e10619f1d881830065b08e14f9580186e5e62f306aa930662f62e82f05e8061a8196e65998832a0018b80b6066b4fdd8cc1b2a065dc198eb45958f76e1d5241660d965319043b660a0140184f77006206bbcc2f22e419467873e065a0dccdc48d0bb018a9061a818665445e43260ca8628058fc5ac3b218a01681bc03753706610c8652804dad5 (cond (Nat.blt j 16) 0x11f00ea7548047c08819bc800a763404029d4d814b9a7ed96a0402a14c8176d7ebb85d93b04c066e1520c828100fe8c387ac1aae3ed1ec3ef066f81a7000a87310429cc82010a83208041823069dc02484141147ac7a8eb7b6484241b7d965a06dd764ac137536b0064ae1e9b83d92b0723b65a81061e000c1aba00206af403ed064a160688ca81cc47dcff4ffc6f019a1067dd3cd0365282336321069b4c8c00649cfb1506889cc0ff06ec19f627f3fe066813c818ff1f74d97320659c0194c84167d0a7532805eb09146a8cadd218ca81425310a0429d082010019213e63c19fc72a3f61b5067c09e4fe0197a4ec2f2066d0933f1b336163000d9313046cc6d9ad5ba46e46e81aa41b772b0658018f81ef33d006521104c1ef2d9e18f8d8418b21230bea4c862a040063f4f88b067e1c98fc8533a1b1067b09d4fd019764e82ee063dc7b4193b3c8dffb2e4e41fd9630907f658c6414d59caa98e43f803be1c19f47223ee1ad067a09c4fc019724e42ea063cc5064dd6882233231499c003bd1819f37213ed1ac0679c9c0fbc19714e32e95a10bd7b500a7542046a86b5ab1b806c03b295201063b81a7a0a7540805c8019351ac1a7068e88819c0c8df836e1886413c2d02cc0063cc3cc1b65068d01a26067a90d059d9c08f0b90c85e069dc1a7506698192d063b418eb064dd6a01ae0 0x11394a842972613a064d91bc0060d418e3067c08882348d818a56e706bd4196f011d02a01c35064741aea5742212e8070dcd06bc018e2067bc1b6f465327326067a47c551cc8281468426268a4cb73a06931d8e810c1af1061ef6dcc86413a706784006d8832f23fb754921b0419680028419be2e3b73d21b06dcf64ac12e20658d700ed92504046907d070a99481abf5691f62bd0709c18a5069e41bb7067070b00150810106b801ae206b90196d7a24019f4065ed1e9ae1be0a06ba019623ea875b92b04c3bf28fa94cd4d4b0f7382a104201cbed96a04fe212d48681060c8192023900feca4055ce932d4e810fea74806d4f646c1468011c53061a52875b93b04043d065c169402e4c941a7cb65a04ef83fc32a1d2013ed001b41bfa240150410106ab94e0794ab01bf6061d01a6806e99606ac818a6066cc1aec42d00db863050a819fb2294d19da9db9c18a33f2181a1d3218e813f1fb65a8106d84031d8d010c7320804183f06acc192d3b5575240066065bd18909c19e606fcc010c400106aade85ffc18ed00db93304036e48c14f94fd5710753208042f88b6594c864106ab5d20c86813ae7031d48601748521a053a2e1764ac10fec7480419f0c7ed85a0614f646c10109593fa066e41873066801b203f60cb7548041a7a5241b127806f881860068d01b7200653270402a1d581))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x4024c84416802594d41965320905dec1937062dccfc1adb065fd6fc1a6200db861076d8c86414a42018b706694c0bb00db913041a31067ec2882ad1ac5e11b42bc3aa1d201853b91b0401d508014783e1063a4ae939c8929314ca81c53d91b0400f50f60679c1fa932d8e8174cb63a04ad42e72bb65e810ab2ad06fad6a4900192206bd018aa79db81870065e8906ae15f95f20cb646c10085322043fb152010b400d85350717b60e810b30c531080431d4ca01061e400ea766065c92ac1a6a34e287748532a041a710ba003a01922068bc1baf4a5063e02c53903b6596014e50e02a12a20699c19e646a06af56e482a8061ed8ca442c1069b8290c4201065b5520c428156c200067a838db2d9063cc1ae53bd367380218c8813fe06aa0906d8928d2841a622a00e60bf074210804183f112f6e36596812b7069a15218ca810019e707b57c73a061d818ae06598b1fdb83d91b06e1364ec1428310a041a7f0019e14a60ba0678d2003210604018c8441061e801d8c8013a233b3f3343218ca011f2063981ab8068b819b54b4732061b81d0c4201084310804343300ca872041989c50882c01c018310019b90b247e3363ee13f711d43faa1e01060cc193d462a8ed96a04ffd5a21cee46c1064dd082d8f646c11ef84b632a042a1082010018370639419f20629c8dc1835863b91b048e419a9 (cond (Nat.blt j 19) 0x42f18e4c82810e60fd0f677d081a7e0c60118d2e01936068981bac004fc1aa05204fc069f0ee470bc0e122406eaff648424122237f525004f54a41a663bb069f93f92f0ef0a9818bb0fa181ba506e841b7f0b75fb46016f069e820ba0bf0be06ea43801a21004f01a7d4fd065d81aa30708d3e6132dce810b606ac01aac4facad965a047f819721ffdb7f96b040524138069841a794f906ec4884ed92dc1a6d3b72a137e37f065c81a7f06ffd3d4280606781d72472e0eca32804237f3cffc016806995528c4281ca3d91b0404ff06fb04cc1a744f4069a0de10b0ec8de81b8446946a013f81beb132062f8196c069e41bf94ef072f0193a06cb81c6c0aa07a3c8d0de4ec4ec01a7327b4f306eac1a674b11fb42b0bc3672af100194c8c14672e03f946812026152442c1066e004fb12f3ad069c13c12b8d901a6437406ea07e0eb89e0dd4dd81dc1969069d81bf64ec06a081a74069066ec19b76ff1cddcfdc04fa12e072e0193606ca819b40086435041a6e4ee06988dc81a0ead2b0d88bb81ba61f63ac2763740750659c1a7406fd13a81c673cfd45066d53903fa1d60100fec84044a0bba9721928106606ca018e2001a324f53a1cf646c13cfcc294c4201732b91b06972dce81001a2b068b53c01f0ff81b01cae064b01b20070f8193e069ac193406c9818819a800a9636042a4c4201 0x5f0af0658c1905d41c21523793e41a84ec506ad04001b3006ed81afb064d81972069819d19b9ba82bc1af737f641c2052274b521a0474f713906ccc1ab406ac8190fd36e3e5ac1075ecfdb7a06e1b64ac150df1d72d8a81db621090405791ad0729c4fe9f2196817418f0531ec8f96b041aac874b63b042c03b21d201568eafdc8a050177a7ecb5a0419616a3001c65069e46946995c802e5cc810097323041cf7072b019ae066d019be06bac1c6b00dcb7704036dd8c100db765043f848ff6dcca4100dc7670419b306fac1893e819b14ed069952ecfd96a044bdab9ad03b1d52010eca7480453bd069f4dc13ac48b2ff65a810a14bf4f8a7ec65a043fa9ce01029f2e56812d2ec006c805d85d419b006af41c3d53307480197e06dc81cb000b75350402e9cc412340ecb738041b216351ef43d0075322045ad94e486c113b131066a41bbdecbf96b0584be068d93ac3b29ce011214b316948ec3b3f65e8175cb92a043b1d4e01005ad4dda073d4197306d9c0190c5c1063d819a406ac4fa4fa0ef01aab3f72b352b06b881a7f4e93af4a6382902edf98800b931506192e46c10ba00a8644050c81b39843b91b04fb828952a1ce8146817706a884db732090490058c1aa4524067bc19ed52a228227014b8588197a06a8d48c1a773a73e1065f01aa9070a41cf1073bc1baa06e981ba4)) (cond (Nat.blt j 21) 0x44cc1b7f06da03a04d19fc1a7f13b017882b01a2606fe039419a20768019fe06fc81d30068c01b3d0f7061a81872068b81a68066b86c85886ac183265385840806dd81af706bd429c036e19413a1068a456b36af22707a1a71e13ec069c47ec7e431ea0f7187e2972d8e81066883b801f31e04c78ad8f64ac1066b005bd27e0748c1a315b418cb41db6d8c82415b51e51bd016ec1af81ef06cd9127c4ba065ec1cb65ac5b02b42a2146b01a2f068ad6d96c81aec0ea8658077218c64111d2a18e8132817842c1bb069b06e478405b71eb5ac2b06ab6a553a1c3c418fabf6e2815b187cb65a045d41a7507a13b0ecb748045186d491b77b6069c005b31e7241973072b81a71068942bd613e7b96a106d8c1ae606ca81b14d84e7f6d8c6410a87408043ac29cc420174b310a046c29f218e81a7cb63a05707256665681a16d1b0a7ecb3a041a687ae016ac1c740d4e85c819fd394b81abe006f96a819ee06f801a3017a1737fa067d81c73067e01b25072955ec69c1a52a05ecaf98b054e032a1ce01065e0b873b92b041aba001c79067a81bbc065c84981a2c17616f7f60759019e206ed81cf41a45565c1d62659310a0419f1060d419f3183065d41a7f241c25745e419af75cb93a0419c00679c1d2a0075422041cbe0678019ee0758019be06ec81cf0067c01afd1676e86e61e86e972e4e81 (cond (Nat.blt j 22) 0x1345996841b23626141a750719dc8dc949dc32950a0100ca544041ba65e206afc1a330ca42080501f57be5b1076c41c7a1a2068018b49841ac1deb069a41c3d075ec916257d06bfc1841af306c8cd8d2fd7832a365ac13660eca528049c4def29f65ac152a761a05bed529d8681071d801504181061005210204062562423906df9806ce18dd2dd6e0400dca87043fd7dc9a91b4bf018a2072dbfb2e4241018888d85c0181506dac1b3563447b631920b041aa906de81aad631910b041abc06b812cd2d01d2a06ddf6d8c424162d4c1ae5066fc1a6d06de81cfa5f006e901b621c1c3353756a4ab56933c06dc056551c8428133db72d91b06932dca81001c63547321a046a46c0022d5f9074fc1a6706dd01cf45ea076dc1a35070a6152e4ac1676565005420606590c4241071901c28005430406972dd28110e74b632a0616d8ca815775355754f5017c55ec01484101742b91b053c95d01a71008884f17f8c0063103041ae3068ec1b68073a16f978858b6e18424106e801b6106ea01cf4068c03c6152482c1070847a0ee48c0ee8fd8eec1aa7069ce15258ec11f75a1230542861b044fe615042410e33e706db439632109041c2f1bc6a31f700c9552084281723b82d91b0401f7068c41b3e072f96d02b41ceb0689c78025f31315f51f03b12283b206ddc1af657a22906fb419ab1380be 0x4ac81be706ec57ad7a50f41cccfc32a1ca016a1621ed50a8106bb2d5364ec1019e8ab88cc3e41b2806af81c2e4f566f5e506f8d79c02ad2ac064bc1a6f075078dc1ab5072a41de7073e49b46b97a42dcc648428106da96dca5409041ca976b06fb81e41ae306b972b61968163106b8003299501063f54064841bf0075c19981df200a5422041a781e8077dddb81c2600dca7704c12c06a076851b4706fa01ba806e981ab70f6270108bc6c9d72d8e8112a1390f6fd93109043001af806b807b75d93b071d764ec14631260f2019b19b4a841a998198a1d6d8ec14ff36400c8752053dc1bbc1673644604e2ca4d92b06931d8a81235068dc027c668077af2bb61681caed96a041aee06ada15364ac107084263a0f05f822c001bf806ddc6c09a402752770a1078841a7f071cc1db17c5e16cc1b3506abc18f3063ae594c4241063b81ab006ef43294c601441bf506ed81b7406a948ac2843901c775fc06373306feca9d24ce8d7c01af1069954062c5fc4943558032a154106ba01ab006bf02a14c6010e426406fecc00d8755072bb61e8142b72775a862a04628be88d86c294b646c123474ca52a040639071bc02950c4116d4294267220c75318045072dc6ac8ac1dba1a373117672f00ca742041aa60ca8548048ba15364ec122e001b41b2d075321805df8026563106f077bc1a6d071841d7f))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x60ad4c681374001e3d06b9999108402f50ff079fc1afd073c41e2f0bd1f663106ecded41c380e30cb632805ec9ee002a1518109ad01c6b070a099d8b09a18a81b6f00bc8206fac2e819660fc06ed01c3306fcc1bf106c889e81b2e2e3071e9ba08d13a402f16bd0fb079ec1af9073b41e2b0b91f262d06ebc1f01bb3069f41ec19c1cef7b1070d02fc34a042d061a42d02c8329c86010604de7a401ae9aecbbc3e41e7906bdc1ceb078a42dc7c18ac1bad079065073b5ebc1c320bd06c9c1b2906667606c9419c2e1ab8196307a0096533041966069e94b8d0f407499ed056af1650708ca8589c2bd9b51e45cc1f17c82c4192a2bb06ed029cc8601853b92b044c8aa5c873a04007489ec01c6a070ac7066c01b3e06c9b29764ec11c1a354afca7d95b045b4329d060106d748531a0614f64ac100b901be5070941cfc7aa06b26c1690f12760a53218052a41a2f00b80b883b01e6c06ba81cbe077f02a878d7f81ba006c601ce07a2070942c00372954106bdd906be4193506c06bec1c2800321000543eb06ac0f6a112f070841be106bc12dc1dba0a32c19e2db8543904032a1501076b4f98506be8bf91f899ae3f65a8136d54cb63a07b3ee1681100c54d93b04b0ec542805aa3b3f6d68136701a88ad99dc1c700b85428057b0036e154143f768075728531a04d817e9a060841aef14067e (cond (Nat.blt j 25) 0x41a212d4ca81a4cb52a05ed4033a7264c1eb116407b901b62074d81e7412223b67606fe1fe81c7d1287f806a070cc19ae0e5079804e81b745350ad35aaca141bea20193206dd802a1c9813b60dbe886a8073c41c6e3bb074bc18d9c9ecd9c29f2d528172a0aa0019c1c3016107b841b3f074cc1e710ff0e2073c41c78070d82941b6732852e72d001ee006cf81d3200b6435069f2d92812e6074a94ac6ac1b64071d406ff33306f8caec1c6a070d19b21cad86c16693b44bd2a300cc5bf41b6713b07aec1b39074b41e6b0f923266d06fbdfbc3a950a0100ea654041e35201ea652a9642109041eab1240053202055b5fb5d070981b65066841b670fc674524061ee9f150a812be7226b16656634b70c1b6836c27deafd96a049ec06f607c0726fceafdc5a049e403286f413207ac81b30074901e620f022966406f99fa01c6b0f606de8197c0b300631050540628c187f4c2d40214c50100854350496e6072fc1c260732ad66c0ea7218041b6000ea87405e8ea3b5968106d92e358ca81074c48610c281008521004990a0738c0215088101ba4bf41aa95e75e824021d4d8112607a981b24073e01e360e40a7758531a042a47f18dc1bb97bb070f83a41871061dc1bbd43706db4196f06cd41c6207789ae01cb306fea1ed8ca8166e37c0075210049a9bac1b3506b101b108432dd0a01772662 0x41be1073b81e6e76406fec1be3070bda59da01cbc6e0097b9899aad7fc5d81ce41ad179001caf3a6772767073f9be8aacd90a9ccb21d6e46c13340075310055a82a1cc6013351e9728061f4b84b531a061ed4c68187b532a042a1c4201005321504a802076d95c1bb54800769324008410405384021d00c1007410004007288de5d954fdce81cae27e33706da5fcc617f2b96e0423062ce1d2e4ac1852b91b05727da7c852a05da1da8490c8b21764ec11ee001c7d374760735072a4cc81dac12f6e30a9b53d92b049e4485d94013a067981bae067a81be6641b6206b17c07bf01b7a075b81eac2736ae070c01832072d45802881c6b0738c1cf2072cc1c7106e884178076a81da8060e0adc1da0081da6070a9fe94f4db8ccc00085412054b1aa5d980071b84dc19eb06fdc19e306eac1fc1ce007be41b77075ac1ea9076ecabc5d8cbc1cf70f8001b3e0c1d74074a01c6d0087211041c35176478061dc0071d4db1ce01be8060b01caf06ff801d88401b62d91b041b3a00742120418a300a874604af49b41866326729872b91b041cf3071f0fa5a8090f566b00b853105f804071184de9321ca81135724072899a1790bd14ae932d8a817386e92f01bd01cbdabdab97896ec1ca0135133169a5cb72a055d0006cb52d91b04600cfdcadc801cb75a679cc4b941bed6abb52d61b04014c85c1)) (cond (Nat.blt j 27) 0x43b2152014a201ea0ef0ee81c3c77d061d9cacdbdcec984db8183206fe0ff0ead4e0da003bb7a777c348068ec00c841c1198818e401d50c4108186b53e6ef01e901ce13b84ba6367374be637068b01eb607af8a068e01f6206f80dd41bf8071d81bf6070e01bf477f77d754932b051ed4a4ed11f0196d642931b057ad6c4ab407a13b51c1f3f06ef41db1077bc1db7076d41db31ad0063215041be406f881be0067f81c240064303058cd8c58941cf406feddd1b855a01ce87326e24b91ae17677806fdc1ce206ec6972d92812a9db6430905d89d9958d4bb7218c241229001cb677b3af06fa41cf6079d9db01f3906edc1dab07ba46e41c71071bc02990d4100a9646041d7d17507acc1a252ae068a4691ba41c6b4350bd072f0307c981de7076bc1dad076ac69468c1bbd06ee469a972e528162c5fe073b41c24070e1db46a01ce11b21a04e817a73d01ddceac2ec1cfc1b507cd41bb30769c1ee51732ac6e7071a41be3136071b41be5073c81e72768061ac1cee1790a407206dec510add5b9cc0cccea01cac6256ae62a33a57107a94de820778c18716fa3372b122322476a01dd8ea8bcc6c01b6a2ea874b62b0418e32af221335768222001ef1076f12cc6b803a777306e0a01b107cc41baf0768c1ee116f2a86e3071941867073a85d42dc1ca0072d81cf806efc1a23067ec4c819ff1a7 (cond (Nat.blt j 28) 0x41863a8d652a04006188f9800618548804720ed98580404710ed9758040060f1b880060edbb4046e0fd965804046c3a60018373710018363fd011a43b6592010018336e60018324e80018311b5011903b658a0100182e6e200182d7b200182c72b00182b0ea8718040060a432a1c601010ec3b6586010018256740018245ba001d3e0a9631804006085ea40060803aa1c20101ff95f407fd26d01ff02a1c820101fe82c00073e403fb6541001d344af01fd47cc07f512701fd179407f300ca87004042500ed9640407ee00da86304007499ba00074a4036e54c1001eb76f7001ebc66c01fa0f9c07e766201f993f000748002a59581001d2000db945040073f8036e50c1001cea00dc933040073e8036e4dc1001cf83ac001eb9009863704007ae54bc0073d0ea407b6465001cf23e93c1bf97aa068f41eef6c1a6907dcc1bf1077941c23141d5086015bf07b8833a5070a01ca6070981c247af7ad4cce41ce547753b767dc86439051dd1e92b003e6073ed206ff01c200629018a66ff1a36fd13e135571072fccdcde01c22060f003e52de981cfa5c1a65311070dc1a3907dbc1bed077841eff006531304197c06ed01c64061d818a46fd3735790749d6a8036d8cc1201f320874308041db83226bdf932109041861b64d93b041836db6f93b0418330be87cb64a042ac5b05d81cbb73d06a46e 0x41b6207fd05801b6e074a819c1903fae1e0147f0779826ab061a01e41b19fd9804e01dab26914013813e06db01910137076a89a019aa6d32a957ccaeb65a040074881d24078c46077a4ce41e6a07dd44f04dc1b6a13106cf81aa2072e81d6a101d2652a7e506db17d50a93f93b819785794c2062453d1aac0077a81f7457c6a786cb93a05ca40074841e2e2f3125073ec4e44d04cc2871073bc1ee30a084492e1b64ec106598193c4284ea079b90992dc4989d04064e85181c9a901861004dc1b6512c1310a1bc1ced07b841fff122073fc1a01dfa12b073d43f41c02f429c1ecbe12c46069f41cb50759419a57fe060d01e280ea8548042833122065e10903214c6017be1230658c4901939125064dc49aa32d9681c8ed65a041b59fc183c00286a073a01ebc06ee018c1b3407f984b04c81b60073d81cfa0f90c197e066821ee4c68127c1b02371b122e401db823b471064d400f0073f81d7c073f01cfa0629418a112906a0c86428041838559ec04ba4f7012e55a404b856b012dd8d404b6678012d8da804b5eafd97a0404b33e2012cccd804b2ebfd96a0404b01a6012bfa3f65a81012b69ff65a81012ad0cc04aa231012a529804a8b8ed96a0404a63f7012950f404a44730128c183a0128898c04a1060f804a0263011fc183e011f8183f011f4ef800619ea17652c1001865a85d93b040))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x401d884810e233a0619018aa06cb61ed8c68184b631a04eb98ec3f06b46901de112f060b40301f6006df01ba017a0758890ab1440609c8066e9964c868106da41d670a86518043a818e9005dc1d3f071bc36ba01ad8707f07c0ba061cc1d640758818eb0639db882c0187f001e6a071adac16c81d7b062881d79063a81e20dc86329056d418e75e75b2001b7f060801da1066cc0101d381720a2a81d2807bf0283a074e81e6707eac1f26079841e21077fc1b62074c01d8cb0dbc1d3409b88fc01b7e06da0aec1da06bc066d800a0d1ac43218c6016b307607b6bc4ea061e52c02a81df707d001b7116f3432d8c601081dfd141c81d38005b45a0b069c41a77074d41e62141fe200b763304282c166075b01f45808841eb26b10e682b631a048855d8890186667e00590197816a165201a70069d01d32078fc02e18cc107ac41e38077d818600749d4e47d0183e0c1aaf439222137079fc183b85b631a0441f8065a81f261f60058419750759c1ffb1670a1fc1cfd07bc44b9bb10a18c6811e7a7ed65a041eb706f950e2e3590a811f307c880074a44f4287b073e41eed0a0ac1d2b078e002d94c41301e31077bc1d202fc33f0749076e70c488196a0659819ae5f84a2079d8ab41de900dca57048d80078bc1cfe6e5127074a01e35077b4be81d2207498cf42878073d81eea5f1077bc1f79 (cond (Nat.blt j 31) 0x48ec2e80073a81ce8064bea32e56817250f30638802d5e4196206de028601200a0e828e81870064316041ce12a7061f81e230739c1ce56bd064b0192a072bc1bad074ec70754208048083c17cc18bf070f1c882a02f00064a81e600638819265f36b662817d5f60070a3900190c4410054314041cb6071981c64061985983c81ea1072a81c20067c9ff818bf06ea01e75074d999858e1524cac13c01508501077f01ce0072f01cbe0649419236226b00b6623074b1098c428177267c434001d7607a8c28230bc1ae126171381ea1064d83c4b0bf064e81eb4079c43d83b84fc18bb281d78072e81c78061dc025cc0c1854930b05d524c2c106d8c1ae77e600a854404186f060f04f151d84281067a5981505cc2c1060f41e737b056267e4bd6f7069e81b32621930b04025840c163f323076f0c94c900082d81fac1419315fc0ed079a0192d17f1a5165066ac186c060e418370040e5064b86901bb2075b01e79079cc1e310a0981d620b66ee07aea1524c6c1548631a04ab01ac017b1a1075a41e7606e9c1ba34c1f6707d944201da3075ac58419e9081eaf079c01e2e074fce811d1bec1f3d6fa2690779c6fc017a06e887075a858019ee079c520a2d019ec72907d9819e80d93218041ba50768458c1ba9076d45fc018c84010759028b6074d01f280a1985a42bc1a38061ecc07a901e61 0x10f816012c064bddc8007be9989be41c5ad80071f81df2073c81d01b621eb63c0638c1afc004f859a14a4c6c1652931b043aa14a01064a04a4013a16516a1b413e141ded0719c1ced06cec1bc267112f42672a12a6ff6fa1f80790648c0073b01b3a077b04f83d46a05905a4282a064d56e0cb9db5fbc4a031d90a010c7621804cb87d41d9ad401b013b0f26af07ba84b04f85841970065b99b5cf9bec29d90601120073c87cc1bb80d9b5ef51fdde1e8d058c828106cfc1e27004cc58c1de4073901b340686f3063f01c80132134759310a04c17300e074841e61074941d231306fb065a81a7707a80715995db0182b071f5dcf72150e41280321d40113307b883a8491999ed9f92971d92810fc000190c4c1074c01f7a07dd819bc066d178c1eed5e20eb001a710659003b21d016603f407b944060901d30074b801d90d8176cb94a0409854319041c7e76107541080406c28f8073c81cf049607af45f970a95408041ced504bc01d500815a70a1a0286e065c01ca206e981cf20f10ea740804506438286407aa002e1d541065a19d4f85cd01e6b06ee82078c01d6850f582d9b943a83c5dcc3f818ed01607ae01cef0ea068bc1a2b0ca5408052f1a84bb18802a02dc0501ced060b4321502016f900c8654043a03943e04a1ca1502810ea7208044068a41a2506aec3a95020107e8bf64c8641)) (cond (Nat.blt j 33) 0x10a5d81fe3142863079ec1ba91b00a3d41fbd07da9da01b45a01c33064fc1bab07cf01bc5f81cf5068cc1ce70799c1ce506788e6bf060b45cdb81b881830002941e190a5d41fe21020739819bf15c81ec858c1c261ac005d9807fec1a35068bc3a9d460106c0709001ac06ecc19701b2172006b82841d1507fe01a3207ab130a0f81e761fd06e9828301ab22607c8419bd066ec1eef4028286a006ee1a8402e50c41079841cbf180190840134287a066df72a50e410a94218041afa0619c03f64d411370019b707bec1ff2068b07e87f01f37336d084241216430a047137066c59f9bcbfb2d0e4186cb42a059fdac44cee1b50ac100fd94507f5084241005d19dc196306c91e999d0580017c657660dca8549044f85c8689e901ba2065841cb0005f48c01fe7068841e7b009641304282c079907ac1b741791ae067063bc186c072b8d499b84fd616f63c0a0d3fae50e41005bc2920073d01ce4854943b041cbb7550739c1bed77d06b0a2ec4f912e92be4019a80669830709ca0075424059a8007ae01ebc072e45d05dc18f11f806ddc1e3f073f43072dc4f85ac193a77d1370e20c86418045001f2417576f66c12666d11c8f6e190a41dc8642905a819b8007c85906482c14ddec2dc01702ab0c1df609cac606fa00072bc3e8016e2a907abc197d641930b0418e60cb9428041c7e081cac133 (cond (Nat.blt j 34) 0x41b6674b621a0616d88681229063e81bf4517420a040067bc19f37627bbc86d32b052d80078b81eba063d145cc8281063d400ff273217540a04196a22587b942a040221065c829330a4c4292007fe5fb0029d89010a7620805e8802a1958106ca0018c8001073fc1eb106cd42063a83fc1962065dc1b7506eec1f6807dd06d80065e41c6807fb06d41a6a07d9de901a7c42727d066a0006efc1fed07ecc1f760a4ec1be9072ec29ae23207fe4322a4bb067d819f40a0f5df819aa203f41cf90a751080419a623c070f09ec1f717a2069a0007dd01be707da051f31eb1e1072941beb071941c3b06efc329c4201073d8029c85017e52391b206ddc1a690ca8528049941f4193d6b60029a807fcc1f70067b819a4073cc8dc1e06126066959464c2c107c0898c1ac193b6b401d72e52810699031d4420172d070cc19a607da06a800a4981d38070c828287be0698800a30b00640a680286d07fb41ea506eccf2cd073c41e71073bc19ec067a81f22081cbd072e41bb70a0dc196b064f41c3d07f8d9ed9f01cbb16e6ea6b5002bc28818c286c07a90a1a10a5fc1fec38c073c019e9248ac1bb4070c01efd067ac1f2f073b8283e1b91ea2342c015040810a1b5d007510205ab03a9c4201004210305aac1c24659421a0402e509c106c981ee4061cc0258844135616306780015c881c281651ae01a 0x41c3352206fd42e4c860106fd81b81b3411b341d682703b50cb54080429e3062a152e4ca816c1fe307e8428b269d069e019b36b8014062cc98019af0029a272800b94370429a9070ec1b730095433041bfe26a0a0e029f92210a19828360a807ae81dfc066e60ae4c68119be801272662b10fa07807ae01db800ed9350419b6070a53e01ac032e4d41074d01afc06414a981d6600ed945041c3506db41ee3078a4ac09942833072e485d8c2811fb26b6f50a0c1c650c281071c4007090286406ac01aac074f8d0a38819ae079a81cae249f48d48a089c1fb71f907eac19f527906b801ab8854b32b05dec19eb1f6742931b04afc1fa3234064c41ca21419a30629819a40659dcec1930069e81f2ea5cb62a06d8b4c6c10688c1a277e57efc86d94b053a80064c43842f019af527410a04006ff019a607298282c06ab81aa80a5881bfe6f80bf0a0b819ad0e100a852404188506addba8282507db01823069ac18290f7652930b042e019e682b641a047a819fc069c41f64069dd7f4018282407eac1f690a6a8293e06feae17652c1821930b044a828720a1e002148441b8d942a0419aa065dc1aa227f001a7b069fc9947941cb31e807de89a01aaf127301aa17fb22d224521760b041973247d87d41ba6065d019e3130065d5da8183f065d87941bfa642930b041f7253a43c1ad934cac12b1)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x401a9381f2007f948e81fe30a094296f069181b74060f1180ae8ab81941afa0a38059c9845bc1df642606e901dea1e6062805c41aba1721740052370682ad06406be428bf06dfcd07bfc9802a3c0a3f428e5066f81aff068e43e9d4601060fc187922a23306dc03aa192010ea6428041eae00690907becaa41901801afd0a2b429b90a6a028a10a0b8282c061d1bc8187122c078a41b717230a5a829680a0801fe007ef8282a077941df90a49c28f90a2f5bd457ab177066e81eb122a0fea65804307ab01830076e028b6723a6ed94a041aed063f8889ca8187b063c81ca707a8dc8c18ef72b0029e81f42342235b3063c401a00a6d5bb81de10a2e428f50a48c8c41df50a0a88a0287d0a69032e4ca01070b01c6c47c0a084ca592e4ca81060b07fae1b652c1005f0a85c6028a506bd4afc58d0162440250c0c10a3d8bcc6078d0024c414126a060b59c5cc41b6706d9418a506dac293e07fd8287706dcc1d2506a0a3f432dd42016f1009320505d6e4ca81009ec19ec581cb1072bc8266181b6122e00ea71204600e721505800ea726043a8842010029a60a2e018610a306cf81f41fed072e00072a42acea01d2106fec28b1060948b828e507f8019e4005bc9d0af40260c0c10a39ce281ae30a1dc1ae72b11350095437040254c0c10a8530804d8432e4c201067804c0ae81de12c1d6d (cond (Nat.blt j 37) 0x107ff019bb3220a7dcb9c2a2d0a3dc1a2806bdc2073ec3f49e81f39078e41de5071b41cb506990e281a2e0a4b42e001e11a74828b6201ffb066e8c880215010100875030401d500012e90a3e41af30a8841df72fe0a7ccb8c2a290a3cc1a2410329d02011a65a227507ce01e38077801cb0072b0900a7424041a3e101a280a49c2c801bb3019b40a8906a46a8b802a260a3c01a210a3d81af00a7f81df40a6841e240a1e81ff55651468428b0728541a0429fb2fa0a7bc1d392418be062807072b462380cfc81a3c272218540a041a25076f029240af006e09066c42a211a61a72bd0a88c28ed067f828f306bb429fb077c4297e07884287707fc958824ff077f41c3b0c59402fe076f81dba1ac26a27e062c01a6d006d87066bc1aeb0a7dc28f1074d45f05062e829ff061f0bdc2a21070ec3072a41ca1085421805de81a21233006d05066b4bd029e92f500875430429fe0a3a05e4215042010a7ec1867078b41e290a9ce9f2e528112e00ad41c01b1507c9cd268141ce90fea7180430a290286a074801cf83e70ea7418041c3906e8c18630a484006c8829ab26b22a06ca01ffd2aa138068848c019f70a48868019e4001b0906ddc183f441f232642b1068463089a81ffc0688028e906c8c187d061909e08bc006b201b76060f9189007c8898cac019c28270c28e8101b22071d83a9d4a01 0x12e308531080440a70a9ac293506fec287e37c0799c1bf91ec4b306cd42a69651881aa906ec59ed0a01da10a0d12a800a1f5189f90c98de91841bb037827906eb8b9b2bb59681007f419f633e79f0603282bf43343e10297436a0d0e9180296832408283706a9c193d0a5c018b200667c062c4296d007ecda01d340a4e819f406cc01d6800854020429710a4d41bb51c014c84011a6062ba9f594a812bc0c28ed0a0c9fb8d932a059dc1a790a5890cc01f6067bc1b312b13375d86432dd02010a4c01bf0005430504ac8d0a39c1a790b37ac007ccbe06e41902a3e0a8f0292e067b0784188292833406ca018b91e2068e41842a360a8d01e2c4112b10a3987201f6a079a85e81ce6072f83d5ee06805086071d01e227ab0e4001e39289076f41e3706fb41abe06af01de72b86b739ce41e3500ecb64043b194a01001e361c1b240a8c81e280a6e479032d94a012b5078cc1ab8001df4077c81aef5c01ec749067941b210a49c2a35062c8a2a22e926932c0a884a90b886f06f4217932d34e3c6d5a5c1aee07d9c1e67072fc1cb70ee7b100a84b84ac41b200a8b81e24078c83a994a010ca6528061ed94a8127a078b4abf2a36dac11bc07fec1dbca7c652a07abf71a81078a001e40a3fc19bd06be42a27077f4c9451873240a7e41e2b0a8b41e7d27c1ad1b10078c6a540a2e0a0a491c6150281)) (cond (Nat.blt j 39) 0x4293d602af60a5fc297b06ee61d7652c1078a02af70a6d829643e920adc29200a38e19764ec111b801baf06eb460a2a8a07da41af1983210904296000db83304d0002190c410758429730a4e41bad0028b7078881a42930074c81bf406ec81baa06ea040a2940528631a05ed81ab80028727290a3dc2074a41f613b306ba400a1c5ca02a253700650a4b01d2e06fc0e91ee832d90a010828e0061dc1ba75b50a5b479c19b43b206c9000630a4a81d2c06fb81bae00d94350429f80a2e8bc01924063849079a41af20a59decf29b652c10028a806037fdb8f93b041bbe1028bb061c81bfc06b9c31d8c601066bb1fb61a8100287870ba93e418fe065fb1db64ec1b76d93b0428b05b7008ad9378079e01c24079b028ad1f77792a100ca856041b3b063dcb90283e008a570a9c829640a3b01a22400150c1c106f8c18ee0a5fc40a3f428640a1881aab4b06a84b50a69c29790e1005320504ebc1bbccbed65a041cbf06aa01b8297141184e841bb50089533720a5801c20067f8b8c28f808bf0427f26806ed8022448dc419fd36506506606732f06ab829773ac36406fd42ab0007532604293e0a9e8decb951901bfc1ef06ff81bbe0658c3140222067ec1b3d2bd36306306406538293d06ff4f37406a9dee802213cdb819fa36206206306432c06aac29743a90a4c82aab2bf0a4f02a78379 (cond (Nat.blt j 40) 0x10a6bc193606ef4014da81b370a3942a7f0a2dc28e7067b4ebcce729f652c13390659829ad061edbc96f4306c98187c0a18c1b2d37767f5b50a4cc00cda01b353750abecfa028e30a9f428b50a3ec1b7d06dec1d78061e81965070d1bc56f3e58c824142a0ea06cac19ea0a6ad9cc187a06c919f4dd429315b300207d8002780a63e5183e82afe070c423b87e6069c56336071941969065a0d941b7806cc818b9009dc50a4d02abc0a53e40f90abf41901bba00cb956044bc1bbb070bc28f606fb58ec29b307b8c1c6f52354cb93a041ebe0a3dc9841ba00ec540804cec183f2694f9069b57f81ae80a39000a13e037806b44cc429660a38c1ae70aca429b00a5d8706ea81bea07190183613007ec81d6a06ae41b27074c01d2e653940b04de4da4da029a7eca8649041b3d0eca7280485d4c281b65d93b04182673b2b106ffc00652ccac2a2107b3ba0a9ac28bd06b842b230a5c2196e4ec10ed86580429e03f30a69029ee0abfcea41c38063f8193b3ab0a395ea5cd4d94ce0cdc1ab406c941ab5062b01d6406a89684c9d80f406ff028b5a76d94b04024c40413f30a68028303e5864d93b041b3406ce018f667a064d41920642b91b0721b64ec106bdc28b45fa3e107dfc1bf1321b90b06172cca81001c4da0ec42a290a89c29380a2fc287d0a1ec28e9074e9006ff04db217652c1 0x57b080a391df41970141abd06688ed01ba843446207ded7b97b41b2206cc8ecc1b6206b8949d0c2815e90d90e442c10028ef0a494287c7621c02b406ab4292442106ca029ed0a3f02ab636f5e80a8a42a370ada01c39068fc28ee0ad99ca97d4287b06d941b97b50f82b623af3653b006cf828777610a794606fcd79ad0b646c106af41afd068801d72a5cb42a041c6900ac4fc41aaa0a4841c363fe06c9428eb0709029e82029ea0a3e418e2068f02b650a8d02a260ad9dfbddecdf81b6b063c970a6e81f956e30aaccdb1794df4eac1ab43fa6622c18b062336e065a428ff1dc9c28783d167d069997c81d7206d881c685eaa7ecb4a04eac29e14802af06aa0ff01b23069c9d0ee46c162606ae829bfa7ed93a041b2706fb02870075b2d0f646c101350197506ded09d0d41f6e6771c1a60013068d7e590c641f963109041a6b00a9d03e706a8028f73f406bec29e00a3bc28e106fe829be062e01c2c068c82b3b0a8a829fc0acf5f95dc4dd01b61063a0d0a6c01d0b6b90aaa4d896ecdcce841aaa3f06386aa0629828ff075a04c41c3e082b667f906ce01a6a06bc50897a028a45bd424063f81b7300e3cd8c3065c1d6d8ca8107da17ed0bc1b7106dd41933064f5f63907cb803610a3c8f91be8286b632b91b05d4ae46c15bb85cb63a041aeb37c06d86172d0a81874c93b058cff6d08641))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x10a39029a606aa81fb800b981b8183408e902962071bc1a71069841db1066c0187106f9802e506e42506af818330a4d41c6a069c01b3c301f7e1c1be70c2a6c0a8e82a34639321a041f2506ce1ec01f3d3b10638c28e506df818e4377078f419e00678802e306c06b1508c1abc0a4cc1c68069b81b3a281f7c101f7e07fd01a3e0c763280419ac37906f88192300ca752041b77068fc02e0081be21d0801ab90a4c01c65069ac28fa060b85f01b34162066c429f92b33ad062fd1c0fc41b7a063801a3000afc1a0ffc1ab80a4bc1c64069a81b36181f783780a49c2ae137a0a3e42972060b41f7c17b06ccc1c32066c02b730a8d029f80a7d8eb0eadbbc1cb6063c01b7937500a86460429eb0c28a57706b4064d41aa15ff57506dbcd84dac1976a7e864a0429ee06d9cee17d97c58c41a2d068e400652bc0640a3d8182a3fc06ad4292c071841a670c5e019ad3b60acf0ea01b300a8c42a3f06ccc1f753ac652910b05cc41b35066941af23732ae065cccf802ba0633fa06acc292a070fc1a6542a3f80a3d109c1b2e0adc02b6e0a8f42a2f0a7cdfe1e90ed0e9c1b74063ec1803061f41ff907da41db9076cd8c6502c13b506ccc1ae5077e802b80600613f806ac42928070f41a6342506cb02b6c0a8ec2a2d0a7c428f20adb9fd9e88e941b72063e5e3b20a4802aba3730a7841c2b0a50a7bdc (cond (Nat.blt j 43) 0x16634c1bb30a0a4032175184186f3bf0a5f41f620aedc1b24060b429fc0a7d81df80ee0acc0293d071a8036e11417a00aea01e230a8845dc1b7f061e29fb652811e14a442c10a3841cddf42a2327b2fe52c11802fc610f0186a3ba0a5e01f3d0aec81aff060a029f7060e829f1077cc2ae0202a2d0a8ac1c65ec7f94b05dec2ba3077f829fc0cb7528041b79061c96cd4a10c6816a4f94310907f6e0c641528310a0402f507e07d0618d13b30a5c41c7e06a801f360a9a81f6a0a6c02ab90076430041fe306b06adfb1fe5ac10a3c120a7818d19f41ba467e07fe8553700bc81ec186038ec0296e071ec1a7d06da41f330a8ac2a670a9d41f670a79c1de90a6b42ab6342823062d5288c6330a2cc1e41ba30a6fc1ff967c5361c5882a2374cb93a041fe00ec7428041ab30c1a6037567b5a7b74d93b0402ee0c183c28eb0296a07cbc2a71071dc1a79201d428af0a6edefc1bb0245dc2ba4060b0dd96e42865875d93b0402ec060e883aa0a5a01f2d0a9bc1c75069dc60730a2b429b97bd06eb99d829a707d842a6162d06df41ff30adf81f3f7620ae88182a1c1ffd670175064b418770ca7428041ba1077b81ce0069a429fa00c7644071fb612813a00a18028ac769842d91b0429e700b9c1bc1c033a50a6f01dbe060d4296307ca02a3c081ff8062a86066c4aa41be70a7f818720619019ae 0x10ab062fc1e37074065d41abf06eac1ff10aaa42ab707ea429ef1217b40a8cc30a3dcf9876750a3d41be50a884283b6be06a06fa81d2906ac82a63c7ed94a0400bb06106e3f00a6b890ca7508041ee60a3e01e6000ca7540418bb0a0bc32948601065c03077903298ca017bc06fe000b632d061ec1a4fac29a9072d81f6e0a8881e24701f341029b7071f82a640a40a7e02ab00a3a8329cca0106c065b41ab706e8c1fe90aa841fa10a79c29a666d0a3b41bbd0a7e69f618e810a0c8191ad41bed06106f841d2006aa42a3a063002ccca82c8198fa02aee0a7d418780a6981f6b0aab428e7064941cb306ad41ba10af8018680c2ab33b206fa0f981fe3067d1e0a3ac2c57d6df618e8106fac03280b1061d8190f9829a4072c41ab306dfd707f941f690a9f41f7d0a7f41dff0abb029ae0a5902ae33e50c1fe1061e4206a90bec1aa3077cc6a45fcf8003270af061d418cf9429a307da02a600ab88f901a777ec0688019bf3ba3bf739067c428300aee403260af466061d0188f9029a207d9c2bbc06ca42a3f072bc2b350a7ec1dfd0f3060c82a21101a767eb071ccfb1e982bae0a8cc1e290a89ea3b6528106e90187d3480a3a1e900218c4413c2a676361a80a8e403230ab0ac4818717cf84297f072b01aae07d902a7807de0293f0a6f98a080c2a34401ff207a06b99bbd8c6e42c156a76a)) (cond (Nat.blt j 45) 0x157e00ea954059e55dc842a4260a6910d91e15e003faa5413fb070bd083fa4c42416255a10a6a803b64d815f087b540a06d53b4ec10f800ecb560400f22d440da4a10283c0dfc029620759029e767207588cd42a2a0a5801d280a5982abc0afcc1fb60a7ac1fb2141a2f067801b626aa06ef5f902b730a6ec29b9071e828742223fa6f30a5f419345e93b60f65eb00ec654057fcfc4040d9c8443c0ffc207ea0cbccc01fb40a7a4342e074f028240a0881c690719c1c650a5fc19326b76b6068b819350659c04470aff02aa30a9a41cbd2ab064a428330a4fc1b290100ee18fb4fa4fdd1e90f01e3c0d80a58020a0801bfb068f8fe1fac282a064bc1fb20aa881b28072f0283200f3640649c1cbd072ed7dc2aa1330074f4014e3630c2bf306af82bb80a1e0287400a65350419255f5072e4cb82a7f074ec03612022870b0882ae80aad81fa807e897d12d4cb41dae074e829624ae0a4e81eb817e3240020e906edc0081aea0050adfc0102ba00043f7006071b80141c71004071d800d1e80082b6c00cd82fc18a40723f40a7c429b20a5c81f7707eac1cbf0aaac1ae106eb41941ff33429e0076063841e21078e41d290c1fef0629cca4fb8283d06ac819ee06c06ad0ee41d2bc7ea84a042a6400cd02f418c1c0fc829b02c407ba428fb0798c18a2072f41f750a8a41e2b07cec29be072942a6b (cond (Nat.blt j 46) 0x1078653941b0400c1e81d260030aac400c2aea0020b18800740720d807664eac1fec0a1f8dcc1833060c92d81da0070d47bc29e5072f18a0182b1b20ac88009606584006b06a61906d07413258ea570700a6984883c5c0a9d828e64f00aac01d2023d0ab98dc403a54d410affc1d63076841da366e3740a899f981c6a0f29fa56c11aa668072c87ac286867b634075f09802b28074f1f90a01607112f06850e981b530ee0a38d3b41cfd0ab8c1da10a891abc1d7f372182a670aab418c29a30a9cc1d21631930b043f861029b9136065c03b29c2013f1ca4d93b041e3607ca98994dd8c04c028ae62862d72d0018c191206d12b3a20693c1ad00ea0a2fd3a41cf90aafc1d7b00a5402043b2902010afdd9981d7b074eda9c292f00931030429620f8072c0186c06fcc1c3f06de06981d6e0abd8676b061911941cac5b962c0a1808e01d34118a020b0ddea94f54d42af00a6e5ffc037e2c306ddc1d6d08532180430090a9c45ed0e97842a6f00874dec1e3406dd01d6a62453706ff429b56bc1e35b60ab9807c706137a20d892942ab70afc429b60ecb728041c230abe9ed8323272b540a041d2d4a453400414ddc1d7036907eb96a403b2d5011230020600759800938400d40a0b000928406da5580fa48dc50a4d438302bea07ee01fb207eb0286407ee8ce4ce8b7f80a5a81d6a075b0d8c29ef 0x400830630a1800113e40108))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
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
