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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)],[(1110,false)],[(2236,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1064321804013e05432180403c3b6dc201004e8290c8201004e0190c8201004d8150c8201004d010c8420100300edca0040000008f0400001bc100edba4040480372e54101e00ecb85040700372e14101a00dcb8304010f0034800c600224050000017c100cba8404044032ea0410153c032e61010000000fc100ba9840404802ea5cc10029803661d4101b00ba96304010032e19410000002fc100cb8630402403e6194100700d986504015000b986504014e00b97650400ba07500987650400b80730098763040071009875504006f00987530401002e5950100000027c100b96520400b000b76540400ae00b76500400ac00a76540400aa00a76500400a800876500400a300876450400a700b65450400a500a65410400a300965450400a1009654104007f008654504007d008654104007b00765410400730087635040071008763304007200765320400730065437040071006543504006f0065433040000001f040261c94100190021d88c10019401d9488100198019509c1001900195094100188019508c10018c0290c901001840250c88101f00943200407401d0c90101b0064324040640190c8810170054324040540150c881013005432004020021d84c100f004321604034010c848100000003c10087603040000002f0401d940810000002bc10065403040000007f04010c8101 (cond (Nat.blt j 2) 0x48a261d8c2410089a61d0c241006c26190c241001a7fb648241005d01bb72e482410098c7fa61d88241006a2619482410069a619082410098e59508241007da61cc824100682618c8241019fed91090405ffb584241008cc7ba61d84241007b261d44241007aa61d04241005d261904241008c6595042410079261cc4241005ba618c42410078261c84241005aa618842410089d95084241003e83ec3fb6ea01004a03fb2ea010040f90030fc0020fd0048da0edcba80400f10f20edba780400ef0f00edba680401640ee0edb968040483b729601003a43a83b6e9601003a03b6dd601003983b6d9601007ac3b1d9601007a432dd96010079c3a9d960100794329d960100000013c10edca480400b80b90edba480400b70edb7480400b50edb5480400b30edb7280400b10edb6280400af0edb5280400b80a965280401b20a765280400a90edb4280400b20a964280400ee0b973280400ad0a973280400ac0a963280401a607653280401aa0cb43280401a80b943280401a60a943280401a40b843280401a20a843280401a00b7432804017e0a7432804017c0b6432804017a0a64328040178086432804017607643280401740a5432804017207543280400630edb7180401680a7651804006a0a964180400670a9731804016207652180401660a4321804016409432180401620743218040160 0x133898764390401a4dcb54390401a0dc85439040332987543904037bf965439040379d9654390403772b89865439040171fed96290402aa176dcb862904036b172dc87629040369324d987629040276170dcb9429040320d9874290402aae9864290402fc9875429040365d9654290403632a4986542904013dfed9329040268162dcb932904013edc873290402f0d987329040139dc96329040138dc8632904032f2ea9876329040134dc853290402e6987532904012bfed9619040264130dcb861904026efd9761904032312adc876190403212bcd98761904022e128dcb94190402b8d9874190402b698754190402ffd9654190402fd23e98654190400f7fed93190402220fcdcb93190400f8dc873190402aad9873190400effed63190400f2dc86319040230d9863190402e72a298763190402a0987531904027e987431904022898643190400e1fed92190401ec0e6dcb92190400e2dc86219040220d98621904027298752190400bcdc8421904026e98742190401f898642190402b5f6542190402b396542190400adfed32190400afdc9321904026298732190400b2ba632190401ea98632190400b4ba532190400a1fed96090401ba0a6dcb86090401e4fd976090402790a0dc87609040277232d987609040077fed9409040075fed93090401a007adcb9309040071fed630904026d)) (cond (Nat.blt j 4) 0x100ffd0ae5868100fca18e506c1012a51921da4c6c10118a1d64c6c100fb21924c6c1012a59524c6c1010f21ca4c6c100f9a18a4c6c1010e21d2486c100f8a192486c1011fd952486c100efa18e486c1010c21e4c8681011e55098c6c1011dd518c8681010aa1ce582c1010a21d6502c100eca18e502c100ec21964c2c100eba1924c2c1011ad9524c2c100eaa18a4c2c100ea21864c2c101195952482c100e9218e482c101185952442c100e8218e442c100fca1e484281010ed518c8281010e55188428100de88cffb65da4100de3fb25da4100323800ba87104042b368234dcb87690404293e4fd987690404273e222ddc98769040227fed964904036022cdcb864904022adcb7649040368fd976490403fd224dc876490403fb3b6f9876490403f93b4d9876490401f9fed95490403321fedcb85490403aef9875490403f71f3fed65490403f5ed965490401effed96390401edfed86390403261f2dcb86390401f0dcb763904032efd976390403e31eadc876390403e137cd9876390402fc1e8dcb85390401e6dcb75390401e2dc87539040374f987539040372d9875390401b7fed94390402e21bcdcb94390402ee1badcb84390401b6dc87439040368f987439040366d9874390401abfed64390401b0dcb64390401abdc964390401aadc864390402e8f9864390402e6d98643904037d (cond (Nat.blt j 5) 0x69dae4ec100fb2996e4ec100fa29d2e4ec100fa2992e4ec100fb2952e4ec1016f5952e0ec1013e0fe692e60e81013d992e60e81013d152e60e8100694f8a96e1ce810068cfc692e1ce810068552e1ce81013ecfb692e58e81013e5d2e58e81013dd52e58e8100f9e92e18e8100ed296dd8e8100f8e92dd8e8100f8692e14e81015ed4da1da60ec1014d21d660ec1012fa19660ec1014c21d260ec1012ea19260ec1015dd95260ec1014aa1d658ec1014a21d258ec1015c595258ec1015a54921da50ec10148a1d650ec1012b219650ec100db32db64ac1013f261f50ac100d9b21f4cac100da29dae4ac100dba94ee4ac1012acdf692e58a8100d8a9ee18a8100da296e18a8100dde92e18a8100d9296dd8a8100dce92dd8a8100dc692dd4a8100cfa96e50a8100cf296e10a8100cea96dd0a8100cc29ed90a8100cda96d90a8100cb29ee0ca8100cb29ae0ca8100cc296e0ca8100cfe92e0ca8100cf692dcca8100cee92d8ca81013f8ca296d0ca81013f1d6d0ca81013e996d0ca81013bd2aa1da50ac1012a21d650ac1013ad29a1da4cac1012921d64cac1010ba1964cac1012821d24cac1010aa1924cac10139d9524cac10109a18e4cac1013991e21e50ca810139108a1a50ca8101389d650ca81013819650ca81012f92d5da10ca81012f1d610ca81012e951d0ca81012e12d55190ca81 0x5b8c04a3425417630a0551d8c6810a5410804062aecbf98b0406284f4dcbf98b040626cbed98a0405efcaed98a0405e1caedb7a0404e5ed9fd6b0406e167c987fd6b0404e1ed8f96b0404bfed7f96b0406bbd87f96b0405f6cb8ed6b0406b7c87ed6b0406b5670987ed6b0405f0cb8e96b0405adcaedb6a0405aba7edb6a0405ea4b6cb8d96b0404b4cb7d96b0406a94b0c87d96b0404a9ed9f65b040660987e65b0405e04accb8d95b0404a8c87d65b04063a987d65b0404a6cbd975a0404a4cbd875a0404a2cbd965a04047fb8d965a04047ecbd865a04067647ccbd765a0405aeb8c965a0405e1579a8b965a0405bf478a7b965a040476a7b865a04066f965ed4b040563a6edb4a0405a246ecb8d94b04046ccb7d94b0405fc987d94b040468cb6d94b04063d876d94b040661965d94b040462cbd964a040460cbd954a040460a76b94b04043ea75b94b04043ca75b84b04063543ca65b84b040570460a5b984a04022143ea5b874a04057b434a7b964a04057943aa5b964a040430a7b864a040436a5b864a040434a5b764a0405ba875964b0403ffed8f93b0403fded9f63b040536422cb8d93b040420cb7d93b0405b0987d93b0403fccb6d93b0403f8c86d93b040536986d93b0405ed876d93b0403f4cb4d93b0405ef654d93b0403f0cb7d83b0405a0987d63b0403eac85d63b0403ec))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x11bc570a5cb42a06d0b646c101dd18dcfc45bc29d8ca014bc5f473a63a1702d3b3e50c42410a7520805498c428100dc9cd9dcc5e0de83c85f02ac5d0b0b753280445ff2e323723547f2690a8752804bc9d527631a04076906421080539d8b4f9cf94594d5eb5b41376232734b7694990c68100dad48cf8ccb4aec8bc2a1c8601217630a0405a17695f262c0e800ba86106df659681b75d94b04ef4aec8b42a194a01016a832dd42015a3322b76d94b053e403fc3f612200a754204063e636622215430a0660c842411380a75218049fdd6e0ca81ed93209045b400cb75480432dd4a014224ac054210804294842014b023e013dcf8c85d90281217430a04bdedd364ec14ea00cbcd8d7bdbbd0ec03594d41b5ed63a072fb596810ba0cb5328042a1d4e01532761b04032806c6755ea3e20e800a7546056fcea42a1d06016a13724324bc3620b4541885b9c0a8732804695be17d4c85d82c10a4210805509d86c10b954280432d50a01954d63b072fb65681019d12dd0d61464c2c12a20a7510804056a2f66be3aa0b43ac0aa00ba54105d5258ec133807a0ac0b7641805a9cebc19f2fb5d681754d93b052bd0b59064c2c127e4c02f30a87548059a4eb82d029d50a010a754180402e1950100b8542045854931b051dd09552d8ca81126005cd52e18e8100d9633041a400086435042e18ca01 (cond (Nat.blt j 8) 0x133507642080401ef3f14791f516b1691f31568d2ecebcccc2e01d908601350864c2c1b7d942a0407386201eb3ed4751f11671651ef0fe06900db933047e072380ed865805aec2a0bcc32948601a5cb74a042bc61edf64ca811f006501cc8794f9c4fc7a4281afcc8c29e19364ec16b646e1ea1605a20f706213ca7ed86a051117f829828979418832dc86011ecb7d832a04072d1e03e213a07b7b91e40f379d6d90a8107c5350a5006f8f804e07883c54901e4150c42015bd0054314051987884e15e9da0fb05800150840107952b53100a7524043e9d4a0107e0a764280429c84201a7fdb6a041a5899cae1468172b631a042cad9364ec11e70cb642804042317363d4251ab7a876f66b66766f1a31711a5629593c460c181486610c42415d801bf044236691a15f476d66d1a367f6a77a41af3b11291b30e2356e41bcbb41c4c1bd097a83c4b8c1c101eb3c1b95fdd07649101bec342066217666817867e76c1ae3b01281b20e1306a8185b72a06606d5eb172cbed87a058f46dd5a4918801be4ff99805d19985d99f06b0eb84986c02fca7383bc1301a872e00b8750043b61d60100b86520579179960630685ea16d639565216430a042dd886010cb621804b8adb60ca81106bc06f167467c7791a43a60fe1a80b7009863504197e4c842411b040b0692ac0e42b4832910b043fb29601 0x12fe54b763a057edb9555f122500cb54405bf0c17f87d965a043a4667342b731a05bbad3618e81b4d963a046ebe58c424100a0a43108056c50edd86810a75328059854c9842c1017947e401d50d41542731b0401d4c8c16661380a5310806d7658e81b53d91b058ca442c1634005b44f859002726fe3f60a54208045ad098c428116163e13b52b731a06d5364ec16b200182a36b2b75bd006e01a432dd0a010ff5af0694807674346f64f07e22db912b07f0c1f6343c5bc13917b95b1498fe8ef0df8186500654210429d5020100a54240539c3f838949d9068101e89d89bc53adef466bf4a71f71c7c44a5b9ca4376eb4bf2c50042103065908424162b0b76428046b8e0fd0fa5e607106606701df9cf9bb539dee402a591816ba4a21f200b8645047ac48db8402a190c10a8651804026190c142e6e22e04b6008764005e0a54218040219094136d62d4f50065211048d81943cc6e8182df6196810cb52180491c313f6205fe12a0cb741804684000654110551d8868120ebaddb64ac1569002fc1fd52e0ca8122966d10012900b7540043859ac5e430bc07cb5d832a0489806e53b12a34f301bd8fb83c95fbfa4c8641b62d91b04ca32dba4ec1a4cb62a0401f53f716f06d63247f1fb1b71f91281dbc42f15e4bcc4b76d93b0418951d8ca812f70b9569007c8fd05b07d87b16992fa10a4c2c1)) (cond (Nat.blt j 10) 0x14f00618c18f15ba00b875205cb818bc197ac18ee0aa0075423051a9fb99e07919d802950d410097613048917b9a0018ec062e00194c841063a418aa72f29ee0da0dc92e00218c9416af6ad6f13b90edb73d92b054dd886810cb731804291ba004e37a71f21ad062955fc183a0e31f52a50b86518042c481c1ac29d4c60107b00653110594c842417af36f369853910b0618f646c16b300de8a4fc6761774a401ef421762928c1d59d4901ef13e96f95e0cf8d80de0eb9ed8032dd1010731b7765f653209054ca586c143723d737b4d953a0407b7777571061dc8d42e190a01276548d839c280417e16fb75d93b06594c864106c008cc8c5ecddcdd6e1928100cb754045003210704a082ac6b038818a16383380109d8c6811ab6b21ad1e3008b48addb437a70631d50dd86c100ca4ccd8bd8cc32dcca010bc06e1d09cc428147bb73d91b059f006be22513f7670619d9feddb646c17d9e85e840a86328042dd1dc1a509d8c281008858ac1906e0189bd404a076253c2202627a2061891f1b9cad81a80295098117d16c30183917b2ff2fd3210b7630805de9bc81897f88c8f72a146b45f59e0018c404161d173b5d973a05e732910b059c402fa7762f87fa008753504b4029d4c201b4d873a04014c40416f667242b751a0404746bb2aa7365301f4236060d97e82dcc8201616e42dd8ca01320 (cond (Nat.blt j 11) 0x53a5ab5d964a044c1ef909d8428152b861a054b80175785d19e58cd3bd28c1d8842010002dd50410cb5408048f82a54dc5c59d5a8d3ad3dd0dc8ec0062c5ff97e0bf88d9fd01eb6dd50e410ad7a2063dc9d0f949c9d2e18e81064b48ec4988e02a88e58f81c40062b81997209c89d0d8c2aa58c84241f63210905fe42a4888efcda48b5eac3e1b94025d80c1321960b05485d82c1b5d932a044d00062950003210305de002618cc11b46ba1e67365701f52f81f01ec7f00a21fb1ef063ec193e185906ec7884162062e13d0021d49416e97371713630ea7218050e800ff12a07a1210a2b7d964a043e0052b1eb7eb6eb13e521630b05b917f04ad3b91b058890fc077421630b044989471224104b9ccd8864c2c116d7658a8177b0099432d506012152e18a814ee0148d076a064b1fedfe5fd5fcc85bf57b3ad13b00a75410429d086011599d7fc4d0018c84014bc6ba5f20b86218048f93a518519d05d882811f90019267ef5757f37f55b928014c84811340f97ec3a00a5321805fbc4bcb6ef557b5c947b03f44547321a0505cc828123801cfc44e86be0fe4c3f6972dce810ca5418040188c87234408cd98d2ac04f673b063dc18f50638d1c001d509415bf062d42c0c00753210465f07331547e23765320096323049c579578c937b3651e20076302043c832dcc20122c288b98f48b52940 0x12f2c76d94b0403b2dd017f50019ac23a473060b4186f5e1061ac894bbe9bb2d2810ecb65804fbd3a405ae7ed0e006191d5e62a6497b0cb0ed019a5074210805c9c19615e32e40608524fb62363b6f7007642604029d91010743108041a5eb8b5366e26e03fa0ea64280432990a0108dd0f812b87e47d802e71fa1f93233210fea7580403fb2901eafdc6a04b8b19364ec100ecb64043b190a010168045be2fe7bf0b27f447600b8622051cc9a9fd47b47987bc7c3f6d90e412a01f13b6015f5fc402e1c8814ea7ec009643704ffcdf41831015e15e8767e5a22f8065f418365a05b86365b6064e0df8df11b0ce0183a060c108020bf2760ac2a72770ea27901eb15dc62f75b757f37d060e4ffdfacfec18675b53377ff5a1060d41937725727066880372ddc10600b82730623a8130272064c75d93b050cd4cc032dd581225521730b045d00102019060d42bd8b4182933300a754404056f1c2060cc9f88c007be061c063782a76f81fd3740096433057957f5ae4dbc9d5ed0036dd941228308dc8ac8e0197a6e86e613809c99a914c13d05f84f401bf23c475527431a048dc0062f0186b7b0063dc182b060958957e4cac98c18210a73ce69bcd6a4216513613423a0018bb3595a8061a9bc8182a62432a26206080298e0ecb758042e5eb82d091c4b44dc8d020b323801c819f990a4c2c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1965210904b9c606395af58fce849fc18645e97bb4356b9065b15b52f4cc9307500cb65404d808843063c08b16f0e89a0a96cda03fb2920100b8c894b949e0ba005fd060c8cb0b8e1d764ac106381ae019be32d4364e6256e00194c8c174b632a05d6d8ca8127e1b3061acb8c2902943b1d5201108d89cb61be4ec1ecfd87a0418260018b96b16371fe3ad1f6004b9df9ff888029d8860100b76230407ff060a8f1e05b97ab42544c85dc43c4c89fcc29d042015be7b65e27e67ac53c062d12b0dc1ab09b818330ca7548043a9d52010629803fb65415f29f65ac143836e060e41d4183e0b374b862a05d2e0ca8118abdfd018ba076321805d2d88681b63d92b06932d8e814b00018e72e31f276f4fba7ecb6a04ff800ce8c029d514162006298d899f8e9003e55e93610819653a3299f418a1062941d4eed8ec0064cd788f917a0d80fa0be499019725f636a0712ba119c1cb1e9002190cc13eb5d8ecd841a018b90608002e1c0810f26746aa2282a17e45b44caa9cb90b9ce92b9be01841fd5b007fc2b73e1065bd7ccd9c02ea14415e4066e4187c061d850629099d2818d08dcea877762e00094303042a144201516430a0407f15ba00ba76104ebcce58c418149c182d7800609818765e82f8066ccac0193c00ba7410418207fe26047962d37fca7d94b0418b8183fa9960147abf71e81 (cond (Nat.blt j 14) 0x152032712b37d091d89a81e50062d03acbf4f90af07c4182213932806e5a601984307f371068c0dc1fedccc0258c0c15a4137326001f48b8196163931fa4333d068c94cd3a7b65886413be018f4a064fcdb019b407b36d07d00a87460418f06b898542190402e1500110600d963405dc58ca4c6c1018dc1d4d9ded4ef4d999ddced3d550a586c15b61f042c062d868018e21a10019ed063d4193709efcdbce0732f7075063b4ed4fa43f030629c684063407222362e064d8d3640689418f8067d8bd8d8c1d018bc699d07b8ed0fa1df0dbc376c151b8d895a83b2d52013311b45ed3b5060e42f060629456800096313056fd7ad4accbc06302419ad0a4062e19c0ec0daccfc1b818f4067c961ea77836006884bc81c11906c4ec82e418a21158819ccb829d082015e9425310a04183400183b066818b58bc18a30b4067cccf01ac18f1067bd31e76a11819aa0a136d7cdd4f0cb63280418b466c3ac3670098637047e988c186e33b7c0260c8412b0060808ded8f646c15e30018ec6e40662ea3381f7699997c17e9ea0ea1f89ff8a990f0186b18192a622326237067ed4894e87c92ca18b646c1832d91b051b1ec02bd4f0db91803b295201236cad865a0418710018c184ccde8c48c7c97c5fa57adef5984e8d356f0639d2fd39419f20c21ccf92b43b018f3018881807c57c1fa0cc4cc819f1 0x1499e8e32f0da99af8fa0182c4a416f0649bf58c8641168169064fc59cecc5a8e992bc18f142d16b27e019f8c1b0062f449506783fc3fe2c193e26e1e90d0b90b10c0e941a2c16527022b2794bc754932b05db4067a67c3fa286b818bb1233fc249b079c193c32b069942e8193238b068e06f0dc04060e85c45c89ec9dc35bc2fa54b762a0418ed173167172060cc067a67820ca41a631ac062e4484fe87064e82e01930309068d86e8db82060e05bc9e54a853f826a1e576a0c0226227160063ac8e004aa060d92d85b83b61d20127227c019d19d8fd041a8062d43f4fd832661e1325068fc2d0192c53452c13d223060d05ac5b09d49c45d16f1d992a21d364ec127a2f00019a40b21019222ed47e722019c419a30b1064a450075437042b802a5d181063fdb9d40648dbac021d514147c724522060c19d81930332331334067c018af5b20f72f33f047a6fe064a0b9d0f0388066d0ab064c4df01a2f3c26ad4f152b064f489c6bc066c3819419e9062bcdec19e30aa32e37d07e0ac3ec42220193c2786284f64fc3ee061806983d41aa0061d818be3b4068cad965a0418b8141f0010c4001415320a06614c424176a1a8019a402e1d08107f5f67b40a05300a1001978665374787dcfe4f9429428cdd47061c45941a34066f019290689ca063e5b8518c02a595811a60a95328047f402614dc1)) (cond (Nat.blt j 16) 0x16be07606206509ba9c89f99e813a07e56d819a43e056a3eb3e13e34720019f36e16e30610640751210a6065d5cf52fc1cc1971739065e5184e4e34eb060add84fe908cd064dc19221f577732b0639c77ad7b33ad060f4183b0ca7428048250a0cc03b2996013324f933428197f065ec4a329b652c1064f04c018fb37312c3ab12da5c742a071d364ec100192b6bb6bd43b21394fd03ec19734bd060941bc7063f07bddc4c9418e1064c4187d0a0065bdcdcf8c02e151c169d0f86246220ea742804029d090132832a5fc3bc36532b4f232d0c1978526430a04480193501d98ca8c950d00095604f8d910ddd9538406b66b44345170686b0069881976065c1da9d907a0d9418f513d4362a91c1f0186e7ec7a62a163807d5f60b76108056c56bd9fcec4e810ae18681171642931b05d4a4c6c1064a92911805b43b2d0a011710019e06b00638c1a3c065a9cf818819707641e2063bc4dd0c0a8c3b8180193e72647800b7640050b5da4efcd41aa538c8b89dc18bd0ecb64804ea88b9398de4923c064801e80372d5c143d43b43fc54d93b065d5086417610ec5428042e150a013f9ecfd85a0615364ec101fa93914ad8c6814350ecb5280406a3541979065dc19717377315255211b56e1063884a908cab54bd03ab3e07e777f416320a0468418723200b73218057852d5dc4067e067c419f3 (cond (Nat.blt j 17) 0x5084fe8073407306bd197b64e8106ca81b2800d94350464ba7418265a47f87e200764220463263a01ab1ac0a874280504b2a7ed96a053ed2bd1cc9f07a5eecdc8db5fac19f35290ea7528046a8dd93f0072f06c7bd06ad49841885065c0e843009642204c84e84c4ae38798072d06a06006acc3065b8dfc27f536e58da4072a72c0697c1ab200b8650050e01988067aca1505ad432067e5900d97350419f4066b801cc8441424064bc18bd062ec18b90ec8728051a98064d80725727064239065990d019e72cfd81a720ed963804d1803b661012f77ce80c8129558ccdd6c47b019f3014a14b0036591414a101c81c89f068894e88d0196142f0678863f168ff8a88fb45464cbed96a04182b754f403658dc13fd57a3f70eb542804fbc06fc6fe069bdb230064f50ac01d50cc13ec40192b5c1e0a0f100d96350663b64e810ed9648043b65960147b47900ed98607e5908641061d462a437246706fec8f96b04187e07054c863a041b81b006f244192742157a3fb065983b65d60106706810fc1ff5fedfe43b21d601ecfd98a0406f0068fcd22200b97560402e1d5013ec06606500d95450615258ec1ecfd95a043b6616016ec001aba2b15fd56b4fd061c7a58c86410ecb748055bd0fc00db901a2a0e5653b90a019a6061e9fc003660d415214fb3fa53b3bf3e406ad819b33e03e23e1001a37 0x765908641d96310904fb07dd7a4406b8df853dc1823066b5a9da951a8fb50bdca18c68142d7f2875c93b042b41d80066cc2e50d169003aa19010609c1823eafd98a052f07d419a8a7ec86a042a400b506b8d3e93d92e819a60a80a70c182c061881a384625a0063c8f947c01a3abf65a811f2001a384a4363060c018f476e0ec8658051c418e566d014c95b01a36060b8182c5344f2002c01b6606da01b315a57c1814e41953e41f1e6c1afd60ebced01c01a330609d6d53fd3f52d47956aca094c54cd58d3c407700af069c92d019a006ba48852801a28201e81c01dd45f4630f653219041b62069ac1803b21d20146c3290a0fd961090765fd96c1742961b043b65d201001a6b53b063a53a519c1b3c67f5f3063cc00a75a206cf57067068a96b13d92b019787fe593c01cd5f0f3a606cd4d101a380b63218057ac1b81c539d4a57c51e168e18f64ac16fa20907800290197106ce940640689d6a53cd2a419750ed983805fe95e0024c84c12a54286750ea42180403a95101141847a41ad3848a8584193147c52356913357d00ea754043b219201441c458ff6484241001f01aed0664fd0642f75fb001d50860146b32f4fb06bac007906c9c1aee060a9fd97c01926064a018b6320426068ca97b652813fe0ea5208059a0056b00b8640056c192e0ca813a9378062c419783735ab060941a2d))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x5013f004914a43dc19f500183a57237e5c006bd8489f8c1bba062a41c818b76374bd069ec3b41ae50659d8c46810061942d070974f2060e55c4df5601f88182606df818a206eac18e806f9c1b2a0a9542804e9cef89fccd819b9535537067c7b23f5ac108590964ce92f018fe0138589c3dd5321ce81137003f1f8def52dc1a75060fc2b81aff060841b790e706afd306ba41c019ed253b113a33ba512332061c43b26160100ec85405ee44d15325ce81d973219052d588418f533377f58c424154c963a07b27f5ac1007103003cded1fe12b81a6c0be06ad93e03b419e40e62484e31803258d412e1f2596811b8758632a042b0190dacff9d218ca81063e108068951a350066f66d06236953bd6532190407f106da418b306ec81aaf4ac3e14ab141ba063101eb1fc01b68061b01b754a6069901aae00a875604dc4ded2ec2a150a01477061803850ec2ef658c864143b0609c01d8c801301e5290c8818e400399e9c30b15c506aa41929064ac706df8186d58187b5f906df0183706ea01ba6069a4d851cd6b4a22f964ed3b0483f52203f05f234a06bb1fa9480182c066d9ac1ab91ccfd90e0b4377fc302e028407a506de9500d9431040364c8c106a94192500ed435041926fd93219041b780619d0061d57cc183106d841b31565009653504bbcce8b060e8186ed964319041a6146b3e9 (cond (Nat.blt j 20) 0x1548070b41afc06be01af40a64218059dda9da8c406dc0186f0629418fb23b4fe0a7321804f32a00a7534055801877328530004fc182206080406bc1a900258c9c167f063cc1af366f06bdd9cc1bf6063942b8456320ccd4b8ae426c4c018695a3061f418f5237313e8c98c9d4f8013d063cb64c8424106bd59c41aed00d9325042fff64c8241084955f5ebd495aa54e818f917c001aea67e13f6590a417b506b8d4e05e8013706ba19f01af0062b94a5ed03502eff658ca417ab121019e818f0062c829018f26a0062d95d818b0d96210907658c82415b0063548621a05a8c2983b215201748621a0418f12221a901fc01b63068a44bc1be7062d81fc19828018e406ec01af2070932d61b041ac026194c10f80686624e806a98c4a8141f031270818a40604fe3bd0667e836c0658019306e87a84ec01fb41aef4fc0fe063dc18af060dc186b2ae0be064fdb9d3ad3b0d88190192f12452806501fb1fc81a2106be019fc06bb818818f8062c01838061b892ad0bd4fb06581b993a93acd8418c1930062805527523491064069805945896c54d63b05616f001afd7f07ea06f8418b0079062f98f93901aa206bb01818e069c03b261011418f5062b41835061ac62aa0ba4f8064f5b8d39d3a0cf893af060064b4a9f66150e415234ff067801813a55814fb2fa61681067dc916b5334bb3e61681 0x1063a44e19a5191698ef1f0eb006941868061981aee4818e00f55770bc5c1c2626c4200635aa17f6163f51c01d50c4100543150418fa3784f52fe5e61118568d0d02714c43a13d800618c181d3330e73b8134063845d01fd1fd96309041ae433a0199d98cf062fc1f45c8017f0618818600c7632804fb93a968c1a6f06b9cb062e43b9c641b216656610639ca00cb7670578018e430380d07a4a80e21d4881b2c5247a47a20ec0eb8758045b818e7062ed99d4b6e3b25a814f387c932a05ca7b27f4ec1fd3210904006aa0183800ba641058f454e206fdc8f41abf0c18b10e63f15230ba76173f2b15244a70be4e9061ed3a02f018a913200183817506be18f002590c41062bc39122ef24da4af1de53ed2884a049c03a9d941fd96439042d76590c2410b947c4f6061d82d92882dc0170060c418333829c2a150601169854932b055cd58018bf06fac19ef061cc0190c0c10ddc818e44f447b06bc13c91e98e98e11f81874066a83b2dca0147c2b46797b90659c0060b8182c16b065c80190c4c1061d419eb56f21db43b64ca01062e8cf92ec4ecb901981870061c98d8ffdc984e909d5a4c88010c40814f6fd93109045e40060a4599da41aff06be41af7009321405ef818a06aa1f600b8712042d0cd4c981aeb23d7e14a5061c54d8186b5692eb2bf001824062d01bfb063e018ea6760b40b3)) (cond (Nat.blt j 22) 0x41c418ff1340fb4d05e91be0da9d59c02a150816b07ec066d8ee56e0ee019be33e6f8063a819400628c1af31e20718caa41b2b06f063f44c83e42a14ca01063c10066e05e8d5e62f6064a01b01fc1e41932106b1fb81aa4060b0015085014670ea5428051cc5844ac5c81e53bd4ad19c19e6006f81c3f2a506c9c1ac18f912e43906d85b579286e0d07c07611f9c18fd37f2710c021d51811af5b20ba07706c201b20465001933067956b49c01837121006ec187e061f0a066c01af81d7801c3c2a206c901a018f612b436079064b08dc5b46e05b018ec0df8018ee562007542005dec4b82dc568183537257900187a1b97bc0f35760715a90c19e0063906ac2d818e21aa220754931b050fc1c91800061e05a41b205b64acfd96319043ed0f42ccfc44a819b3001876101afe062063c04941cdee03bd5c81c01c3606f8c18e20b3066d02a1d46015a40075411056c92a019a40f81656763ee43a006c81875061cc1c3327906bedf063b44890b41c01a803658c4106c0648968cd06efc18be064802bd29948d6301b3467867467c171063e870f4061064e818f406ee81bb85c18f6329063e17981aa2fec94390454aa53d0074212065934cac15265c03f58d41542bd417f00186d06ee8036590c10ef77653953cd9421090548a1f250a8173617bfd42109042a803f59141001867062cc1bb40c4 (cond (Nat.blt j 23) 0x100c063ec02c18fc00a063f40241c7200b06ea40281baa009073980281b6c00a061840241b7e00806dfc01c1ba000606ed40141bbc0040728400c1cb7002072e00062e87e41c7a0b70b458fa8f544edeb9b819e99e01b7c387cc7c450d6e0ff0e911d197787245e90e95e30f61ea069b365fd8ec15b606cf40062e07dc530f0b550fa136bc06dc1de06a41c781396780b2742931b041a35245b81c3012916c0f3007d4a0b348f9916ba06db81c761376762dea86cc2c0c23a5b400fd9650470f1127002c5025ea02b825b21ca001be61f21ca0b03cf8ce6b706dac1c731346730ad068ec02a58d810a9320805cd46b82a01a2f0c1c2a12376f0ed46b0aa16646c469168165743961b040062bc7b83182b0b3bf29ad41b715be5b81bf5ae066e419b71e00eb007b42aca3be25ad01b700879c7941c6e12f66c0de89cc82a02941cb55ac4663f00a7343a9be02f40062b44071b42a893bd12e66d009632105e802981a62066e03a56ed6ad6ab58c842415a86f35a7007a429c63ba15ac01b6c732071a84ad9a1fe04856ac784206ae968c391888006af81bbc1e80a614ee446af06dac1c6912a6671201e01e2062b428c1a3100a6535049943a1cc01afc1fe088b16a82f87808840062b429033b7009643505ab01b680719849d9903f46f43ad7c83c43843c07fc00629479018a70a2064d41b2d 0x10040d62f650c42410033115ea003402897c000db5e7002697fc044506008187806ab818b20ee066d1894183c0027c1aaf004075429bb212810022730730610024ce8400c1a8d1bb004069dc010193000ea874040101d16e400c1b7600206ea80081b1c8c00819a400221fbc009e2390027c58c02651c19280649966d8067381b41934236201cae43a5b75a30b8652804efc18796f5064c4197ffd9430907f650c641256e018610609568d7c168800de4bc0020729c06d54dbe9b88197a7e801b06023e1c1992e5f9419796f706da0406ede9fb6528100fd9430435a7060f578c035875506311f588edb2c34b67e2065d9bd01b6506de81ca223e06af89996a4183c06183f65086411212078c8f8da47901b3836a23f2600024c1a7401778d38969b608e1794019084815bd3fa0ed8328041869065c5bbcc941ae1061bc183900d8431043e803650dc1729a6ed94a0418220ea6208040258d00248c07bc0208bd8d801c8b98cc0281b7800a07180b8c03018f6)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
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
