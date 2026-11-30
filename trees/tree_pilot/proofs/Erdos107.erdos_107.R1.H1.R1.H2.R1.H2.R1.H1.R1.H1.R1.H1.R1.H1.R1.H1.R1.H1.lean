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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)],[(1110,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003c81d908601004fc310c8601004f4290c8601004ec250c8601004e4210c8601004dc1d0c8601003a44801d950201003f81d94c201003f01d948201003801d908201004b4290c8201004ac210c8201004a41d0c8201003c81d944201002d81d9042010048c10c8420100000013c100edca20401403b7280100500feba40403da00edba404035800edba20401003f2e90100000017c100ecba40404403b6e58100400dba96040000008f04036ea50100a00edb860402003b6e10101000db98004038032e61010000001bc100edb6604007e00db96004007c00cb96404007a00ba9630402c0366194100907600b9865040240365d94100707200b97650401802e1d9410040750098765040000000f041c80261d8c1001d4025d9401001b80261d1410019402e5908101500b76400404c029d9001011008764004044029d510101000b65420403802d9500100c00965400402802195101008008654204018021950010046c01d951010000002bc16001d9508101100987370403c0261cd4100600b96360401002e58d0100000027c100b96320402c01d94d810090076534040000001f040261c9410040076526040000002f0401d9490101400b4324040480290c90101000743240403801d0c88100c007432004028010c8581008004321404018010c84810040043204040000007f04010c8081 (cond (Nat.blt j 2) 0x400fb95421090401a61b10fedba804017d0fecba80400d800dcb9704017916c0edcba804017e1a90edba880401680edca7804017a1a50edba780401640edc8780401a10edb8780401660eda87804017217d0edba680401fa0feb9680400c5fc00c5a80085ac01f51760edb9680401f30fcb9680401f10ecb9680401700edb86804016316e0edba5804016c0edb85804012b0edca4804013d1680edba480401270edc8480401640edb84804016c0cb98480401600edb7480401250eda74804013c0edb6480401210eda6480401b70cb96480400f70edc5480401340edb5480401a50cb75480401a30fa75480401a10ea754804017f0ca754804017d0a8754804017c0fe654804017a0fc65480401780ec65480401760db65480401740cb65480401720ea65480401700ca6548040104b0026195c100212f005ac5d82e595201005a4361952010059c32195201005942e1952010058c2a195201005845e031d95201004fc5d82dd95201004f45d029d95201002f039c3b6e8e010059032e58e010038c3b6e0a01003843b6dca01004f832e58a01002f43b6d4a01002883b690a01004b45901d950a01005881d94ca01005d43a90ca01005cc3290ca01005c43210ca01005bc2a10ca01005b429d0ca01005ac3f01d90ca01005a43f41950ca01003ec4c81d950601004c01d94c601004b81d948601 0x4013bfed9219040174fdb921904013ddcb9219040139dc962190402f5d986219040137dcb521904016adb9521904036398752190401e5d9652190402eb9865219040133ba7421904033b98742190402e598642190401f9f9542190401f7d9542190401f51b498542190400fbfed32190400fddc93219040132db932190402b798632190401aa98532190401ab96532190400f5fdcb9090402b2323d9876090400ebfed9509040124fdb95090400eddcb95090400ebdcb850904017dfe9650904017bfd965090402a1d9865090401f90bdfed54090401f7feb54090401f5fe954090400b7fed93090400f0fdb93090400b9dcb93090400b1fed53090400eadb953090402e39875309040165f965309040163d96530904026998653090400a5fed92090400a9dcb92090400a1fed5209040139d96520904023f98652090401731329854209040079fed32090400b2db93209040237986320904012d9653209040071fed91090400aafdb9109040073dcb910904006bfed510904006ddc951090400a2db9510904027b98751090400fdd96510904022398651090402759874109040167d9541090406ffb4c4241001d36e4c4241007e6618c4241003b2614c4241003b6594c4241011fed21090404f72484241001a36e4842410098661c84241007ae61884241002fa61484241002fe59484241)) (cond (Nat.blt j 4) 0x772d94e4100ca7fa594e4100c9ff6594e4100c949bf72594e41009c6ea194e41010a7e6194e410109f66194e410098ffb650e410099f72e50e41011d7e61d0e41011cf661d0e4100d848effb590e4100cfc8ff72d90e4100cf7fa590e4100ceff6590e4100ce48df72590e4100cdfb2190e4100cd48deea190e4100cccfbf66190e41008c7f72e4a41008bf72e18a4100fb10f7661d8a41008aff72d4a410088ffb654a410089f72e54a410089772e14a41010cfe61d4a410088772d94a4100acffa594a4100ee7e6194a4100edf66194a41010a7e61d0a410109f661d0a41007bffb590a4100ebf66190a41007affb64ca4100893f6e4ca41007b772e4ca4100797fb58ca410079f7258ca4100787fb54ca410079772d4ca41007877254ca41007db6e54ca4100fbe61d4ca41007aee994ca41009bfe594ca41009b76594ca4100dce6194ca41006d7f72e4641006b7fb6546410079bf6e54641006bf72e5464100ef7661d464100697fb594641006a772d94641008effa594641008e7f6594641008dc687725946410068eea19464100cef66194641005dffb650641005ef72e1064100ea7661d0641005c7fb64c641006abf6e4c641005cf72e4c64100e87661cc641005a7fb54c6410068b6e54c641005e6e994c641007f76594c64100c8e6194c641009976590c6410098cbfe6190c641 (cond (Nat.blt j 5) 0x404af43c854951b0404a9643951b0405b7872951b040561862951b0405b3875931b04053d865931b0405af874931b040539864931b0405ab872931b040535862931b040428852931b040429652931b040465542931b04052d865921b04057f874921b040529864921b04046f3fc854921b0403fa853921b0403fb653921b040575879321a0403f7659321a040465549321a040574427651a040572327651a04056b875930b0404f5865930b040567874930b0403e9653930b0403e4852930b0403e5652930b040421542930b04053d871930b0403bc851930b0403bd651930b04042b541930b040535874920b0404393b4854920b0403b2853920b0403b3653920b0404b9865910b04052b874910b0403ad653910b0403ab652910b040525879210a040429549210a040526427650a040524327650a040522417650a040520317650a0404fe217650a0403b9421530b0403e9415320a0403b5425310a0403a1fecb76904047e2bfdcb876904047c4edfe9876904047a4ebfd987690404784e92b7dc987690402b7fdcb9590402b5dcb87590403672adfed96590402b1dcb86590402affdcb9390402a7fed96390402abdcb86390403692a9dcb7639040369dca76390404644b5d98763904027dfed95390402b6fdb953904027fdcb953904027ddcb75390404abd987539040273fed6539040277 0x69ee54e810149292e54e81016fd92e54e810138e9ee14e81013fa92e14e81016e592e14e81012f69ed94e81013e292d94e81019c9b8e1da54ec101b861d254ec1016bd9ae19254ec1012b72db64ac1015b69db64ac1012a72d764ac1012f2e4f64ac1012972e754ac101ace61f54ac1012872db54ac1012d2e4f54ac101ab661f4cac1011ef2db4cac1012bae574cac1014ae5974cac10159e5534cac101595532cca81011cea1ae4ac1014c51d69dae4ac1011bea16e4ac1011c69d6e4ac1011de996e4ac1011b69d2e4ac1011ce992e4ac1011a69d2d4ac1011be996ccac1011969d2ccac10199928292e58a810199212e58a81010fe9ee18a81011ea92e18a81010ee9ee54a81011da92e54a81011d292e14a81010d69ed94a81011c292d94a81010b6a2d90a81010be9ed90a81010b69ee4ca81011a292e4ca810119a92e0ca810119292d8ca810118a92d4ca81018b61d254ac1016de19254ac1016d618e54ac1016d989e1da4cac1018961d64cac1016be1964cac1018861d24cac1016ae1924cac1017f61e54ca8100faf2e7546c1011f65974c6c1013ae5534c6c1011e6597486c10139e553486c10109290ae46c1012c550ae46c1015d612e5c68100f869ee5468100ff292e5468100fea92e1468100fe292d9468100ee69ee4c68100fd292e4868100fca92d88681016f61d2546c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x400609661f592c1001823987d54b0405f1cbd954a0407edcad654a0407eba8d654a0407e9a7c654a0407e787c654a04077b5eda7b984a0407ee5e7a8b964a0407ec5e9a7b964a0407ea87b964a0405e5a7b864a0405bfa8b954a0405e1a7b954a0405bfa7b854a0407b55b9a8b654a0407b35bba7b654a0407b187b654a0405abed9fd3b040663965fd3b0405addcbf93b0405a5ed8f93b04063d965f93b0405a1ed9f53b0405badb9f53b0407b3987f53b040663a76ed3b040633965ed3b04067db64ed3b040725c5edb3a040579cb8d93b040577cb6d93b040637a76d93b040573cb5d93b0405a6b95d93b040623965d93b04056dcb4d93b04066bc64d93b040669b64d93b040667864d93b040565cb9d53b040563cb8d53b040771987d53b04053fcb6d53b04053dcb4d53b04063bc64d53b040639b64d53b040637964d53b04063564cb93a04063364cb53a04063164c953a040531a86b93b0405ef533a76b93b04052da85b93b04052fa75b93b040535a65b93b040527a84b93b040529a74b93b04062152fa64b93b0405ff864b93b0405ff53aa54b93b0404fda86b53b0404fba84b53b0404fda74b53b0405f5523a64b53b0406a7536a4b983a040534a4b873a0406f84f5a7b963a0406f687b963a0406f452ea4b963a0406f284b963a0406f074b963a040528a4b863a0404e9 (cond (Nat.blt j 8) 0x11f73b952d003b0182c0fea87806a3b65a810ed9648042842a1906010fea74805924c86811f0526004dcaacffd6d407274fe1b2fb662810fcb868040521cb9ed3b04ea17b0023d1ed46d4ff63386b954a04bf0ef01826001868ecfdbaa0406e7dcbf98b040061bf2bb6e281001877cbeb98a040061d72bae628101ae7b63e5ac101dfe9ff2da8101df69ff25a8101de72dfb5ac101de729fb5ac1001874b87ed6b040061c818e3987ed6b040771cb7e96b040771ca7e96b040061b2e1fa5ac101fdaa3b71a81001833caedb6a040060c723b6da8100182fa8edb6a040060b5d871fb6da8100182b763a7edb6a040060a4183e87edb6a04073fa7ecb6a0407ec73da7eda6a040060d663b65a8101cd71fb65a8101cde9fb65a8101cd69fb25a8100187ac8eb96a040061e1cc69fae5a8101cbe9fb61a8101cb69fb21a8101c9f1fae1a8101ca729f6dac1001824c87db6b040060881873987db6b040661cb8d96b0406ff63fcb7d96b0406ffca7d96b0407fac87d96b0407f8b87d96b04006182a32e5a8100183e6f7a7cb96a040060f1fca1f2e5a8101bce9f2e1a8100363b0026af0018367ec62fa87b96b040625ed9fe5b0406bde96fd5b040627dcbf95b0405ffed8f95b0405fded6f95b040060c661fb56c101ea69fb6d681017f72e3656c1017ef2db656c1017eea1ae56c1017df2e3652c1 0x107019b9403b54d4100d954305a94cbc18bf6ff00d952305d2e54a8106a5c6c580b500183615ee5df841ee1e8799f8cb819c18ac6a20b72a064b932a0419bcd932109041f80060cc5cdded6061cd49c39c1a003659541063cc3f2a1e017b4061ece6793290629c29d0860167c0ad74b632a042c32dbb4ec10fe864805d2e4ca8100fcb6406197b4ec16787fb060caa1b24ec1c65ed3b06a3fb1a81748632a043ea1d2010059002e550810fcb548044561ee5528152b0fcb878041f807ff06598036594c1060f93c82c93063d801d9088174b532a072d7b4ec16672f1b64d32b04e2f2dbb56c10018667f877b00954350551521003b59541702a86a0b06181d2e54e8101fd1ce84d10061991630063b1200d9651041833061dc03fb55416a8fe532190489489c3f2d920117acb6e53b0418392ab0a874280445b05b20a274b652a043f2dd201004ac8845cc18333fb3f90a87328042a1086011f5067389b612d8ca81d9632190401267677e600965330418370053211043b654e0100db957041822db53219043f2d4e015f6061909f9d8d6062f97602e1e00a8644042a190a010fea7380570fcb84804998b998f15eb2e7b56c1642950b0590a546c166f0a84208041d0842011bf84b932a04c86542c100182e241d8c8601235963d52b040531480254c8c1849321a059f50dc2a10420100182d13f)) (cond (Nat.blt j 10) 0x116adb63209076d94ca41061fc1d4c82012fb0019fd1f606c060e5ff8193a06536e009530307fa54c241cb6e95b0439058cadc3e9d06017620076412044bad93486c1db641090402e1900100b864205f8c4819ff2e7b4ac17c2b6196e4ac1874b93b0418b20a60a4007a018a91750648c193d064bc18fd005210104014c84017dea401d4c541500194c941067f15009520304cf03c81cc7d85f03f2d8e01765b63d92b0401e10628418fb32306484193506091ff4193c0bd33b33d32d064943bc02a1d0810a874180403ae54c16fe5e40e4009632507fa58ca410f600fe95505886542c119cc04d859818ee2ae0affe52109042a9d2d88681cb6e52b0407bc061d9fe5ef98441a27063c018ec0f30eb0ccc0c8838d6f02f0025948c173b063ec07ba061d06cc6d018def160689418ea0f1063b818f4064a18258a00254c9415f90639693194e81d952109046f654f486c10639167a6064865ed2b07197b4ac1061d9d2194e81067069006b06adfbd4e838002a1d181075321804014c848153b062f439c3b66120133e0690b8875b93b0407ac1a621fa42f1eb81bd4d06065902f44f84e8390186e0fea718042fcb0e400a8712047d8399886ed95a04833b0628c38e196e4ec101e9c18611a17e452f00965370403fb65417a70623803658d4107800d953307654c8641061f14c03d83c003fa6101 (cond (Nat.blt j 11) 0x10ed00192d377066ecb941ec4f818b05fb2bf7777752e10fccb8e95b046ac5087d068ccc1d006b4193316e0ea642b91b04196a060914ca442c1009a018ab1a71aa1291390f487b932a045a83ea1ca014c00658c025509417b86fe521930b053f45b40262062945e0a2ba09a8868d1f1db8192a687a802b966d132068e818a436b36565b932a041aa9007532604825cbc51e70649c1d5cf45f99cb8e93b0660c8424165b832a040db6521904bf940e7008e599c6d44b8187c0658c5cc794f37fa4c8641009321305c9c7068b84a83cc02e1d00100b8644041ac18fda8fcb6a058899801a3174b653a043c9da72d7a4ec10f7001973064ec18741ad1261c55fb0680f216f1bb64c8641063d9d2e18e812f37b9761120232dba4ec124380022d1a91224670e2063cc4832e3a5ac10630ed0018eb22a065b48ac0259494166a16b77e6e44627365264e2b65d32b040150804107521080418be0a74208058864c2c13b746106e06700890197f06f0619c182c069d419605ea0645b213813e0b5718c86803e402e5d0010c4c4c8d98dd24c868143e064008801829658bc5f43d819750608c6b418645af135064ecd8c1a72064dc1961009632305980b1d7b819fd0bf0c1dc2d4c86015b10792b90e063b13d007f99d19c999818e41b61ea0bf542a1d02017dd2d4c28174b521a054a4dfddf406018b1 0x11b10611b8068810e818ff1f21c6b50a83c1ff1ce87882c6e3f2da810096513041830061805ec03fae181068a4e84eb518418750722672614fb1e50fe8748046ee1d2e4ac106e1e10019e4065d8ad86c819fa4341a0063e434323fc1a21a97341bc632951b04182b1673a30019e02b4063dc1a22066f8cb0bf8c98c885f002590d417f37310a8060a58ca542c15361733a00743108061ed8ca81631950b042a1c86015c0065a8ab418f01e3718ec1b019f306785b066dc79c8e4e16b16c2c72291a2242a04f86819dc5b45b87ac28803fb6441636065c8af8ba01e83f2d0a0177142b651a057d10ad4c681535fd9310904d8800659c03a5954163e0b3067a80067ac4bc5e7fa5482410b200196f06aa818e663116116200cb765045cc7c85dedb655281304985945985a059deb402a0069fdfb99c07f05d44065a019660751610c2b87c01b4b13c748652a04027e1722f81710019bf069f19b47e45c83f2dca0106788c35fa819a6185b42a85c11e81a81dc4b5d8802194d41535061fd79429c84201061abfa4c424172b631a041ac0069f888c18ba6651e7063f83e9d0a0113ab64d92b044f1fdde846ca9fb656811b50a80f90f3065d00064c019b5062d988402614dc12ea2e4009540505efc0254804107e7f4161436304066985e83f149532109043f192e0ca81065b8cc8c887d86b41936)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x419fa00cc58f58e528d10e62790cb874804c90006cd819ef13f1b01f21be1b200d962504b141a60068b92985fc6cc5f01aa217e064901a62a65ed2b06d97b4ac10679f2bfada810019ea32a1ab0c891729598794183a42843000ca8640419e40019e832777c7ec1a96a8069f05885fc1a3c6ba42ca75ed3b052f46808dc03b4c9410669418fc964d21b04006790c906941fc1f803a58d4120ec5adc9f72bfa62810ca8748056fd4f4036484c100e9323040364c8c100ed327041829063cc1a71001a2e067f05b468654fb4ac1063c41a6f0019ba2782ea27000e9653046f06a003b595c16ac17c068f0186e001d8842012325aa2207ac06082e1764ec13690019b4ca8e96b0419bb00ed963046872bb662811766b3067c402f0069ac18f8069c419331a038032a11410fca4180419f20fca42804193a0feca48050b8567a0c3f29d2011ff1667c02686702ba26006400d963304591cac7dc02e8066a01a691782304b8422067c0192b1e4466434068b002a190010609dd95bb47b43f299201132060f09a81a2cb84d53b04ee4186b1ea1b64713af5634ef12c832951b041a380019a306a9cb8c1a3e063ac4b838171bf1ac0678d8f4ac46e03f2dce0100b9732041aed0a00689c66b12e5e9fcb6a04cabf54c8641067a4eb50ed09438ffa58c24174b630a0402bc065f01a371a56362aa (cond (Nat.blt j 14) 0x56e01aee06af1bc17065d003a50699402a1088122506bfcae819e006e941a6c00864220403aa19412b9d964219048c0036590c1964d32b05edc1b43f2a12010ca841804021904810780c1972141dd5dae57b4ec1001aee2a4274062988d6a1bb4ec1007a0196e06ab01b01b41a3306e00ddc19b83bd3ef1b87217d5c4fa43060b418e700ed93505ec861d6c99881a3e2a006288bf84d05b81aaa0019b63ed111fc306ef01ae306ad41a7512d127064ac9fc036e44c15e00019b400db9330504782f6068b400609c18e17ad842931b056a96b09e81aa412e00197553f067e81aea06d901a79067a0aa4294029d08810ca740804329d06010fea64804bdcde5d3231ed6f50e53862b307933f068cc3c76e194e417e010de9598206081e998816901a7e029d764ec1186fc19ff061e8ff95d0060663d067f818b7140065d0d9819a700cba81041959b58ed68418e7062d4036e48c14eab65d93b042b419fa563065e4032e1901441b650ca85480548518dd2148681748532a041961061d41ab3001964065fccf8bd9ba061e02ea06a881a3e4b616a16b00db6530418ad3418bfb65d92b041a700c1ab0f95321904186f3654ad0f014d8cbed084621b1c6bcdbc0065ecce8036e54c1533f9521090419383625340ed00db85104cfcbdcff432e192010d60ca8648046a4da4027cca8ed6b06e1b656c1 0x10770610019e406789aaa58b4c6c10ca862804cac0068d0fc50cd1a5df6a36552814246ac063e018a83fc0a10a0a84d93b06a3b592814fc06bc01b3c00a86460469cddc19a54b3642d91b04500fb41a2e068e83d01af106da0c8d80ca4208043290860106b9c64633847750b33fd43d0cb642805a9018a00794ae4f636e0ca64280403e806b990b88a4241e0791a543a5c18a8066d9cc800f77e13ff2ea7b30b50019f83e63e500cba71041a6a2ff0ca74280418e66b20e432c08df03d019a806190500f8c38dbfdcf72a365ac13b606aa802e1d0810669dbc41a38427510a041976b75d91b040067fc18e243642842c642910b05d642930b046766065c8192c0a406906a42e173a4d653a0418e1068d8f96d97646c10a70ca8428042950a1946813ec001b752ee0e70a300ed81a7306cc4bb130681f742e4203fc060490301c2306bb040e600d985505dfdddc1b2306ad7654c82410019f4067bc1b2e0c1ec7d818ab56700b95350587fe0b706b9819607705ec6fa07e101b246720108cf942a41f41a6c5ef14197b06c8d9c434b74bb06b8c487654c42410018bf00b9325041b22066a003ad0795eb0a5069a0b8c6a6ed95a041b01899b92e15d018bc066981b20001abb3f100542110418b4d9842190418a10b93fb069062c6a3b65681007d40254c9c15a006a996b818667647680b6072)) (cond (Nat.blt j 16) 0x1cbed86a04a217530a0432dc8601b7d932a06df60ca81f93210905394006a8c02e194c106be03c1585eed0bc1ae606decdbd6e56a418b7067cc0218c9412b77a8068fadd764ec10a74108041ab52a774b651a056f5be41929001a7d0eb53c7e646e0fa06db81b3c1ee06dd8daa932d8e81b63ed2b049e41a30066f2d8f486c1531920b041d8c4201001af3069dc3950b83f87952b8da91a07a07ea9f2d928106cd47a0ad13a50c40068e81b324342b67a47be7ae06eb72ba6128113a2cd1f027410032a110132a0710bc06be8290842010e128006cf90c01ba9009543105fcc1b65ca8d94b0432a1c2010861018693b566b32f010a9d90c063e2a1364ac1001b2806e8c4c444a27b4cad954a047982065e42d018651e76f506cf41935221001ba112f00ca744051ff29364ec10b406d801b261b80109508c1ba033b068b44e803b2a1c1609e84d8036a1141479281b396477ad0ad0af4a93654a8108421080432108601008642304196f0aa060ec032191011bc6ea3a406cc8192a1f600ff41abd101b33071a8ab51951cc9cc527e06de0ccc1a390c19c3a41fc1f029022ac46d5f76670a6002881868066a83dc19f27640f806db8006ff18b41a403fa070851889c002a1d10106dd0cbc1a350648c18fb00a85440401d90981141c018ff4697a5066062dc1f4196f06bbdcf4488276106cfc18fb (cond (Nat.blt j 17) 0x14ef06aa6932d8a81b62d31b04006fa01afb4ba06ca52c818641a20ac061f81bf0070d4fc0433000ba841054bcfb53bd3ad2d4294feceed1855f4e814d7f4c84241001abd06f941af84b64b74af0a9061ec036e50c1061805f8ce08c01830070c4fb0eb8a0689858418f26ee1c02e610016a784b952a04ac09c81be86ee7b006df10f043656f02f6417520a04f98f9612d88681066f8aa99901b69014a4f94aa419bd001be66ee47e06c8cb8d29026ec36152807c4e2006809e8a901b2606dd5e8dba5fcc1be306a26db7d952a0404ad06db41ab306bb92ace941bb532f2270609ccb81c283e313c061072c01b7506dcd0d6a1b64ec14785700cb8548041ca806006cb81c01b6252356106ed4cf1d9632109041be4622a4cb83a040194c9c106aa89071dcafc1abeb84d93b046cc32e10601168068e84b83d92b041a27065c6106482c176206701d20c8681418320a04190047f4a006ee8b885c50821d6d8ec1070b122f60ed8748041a32073c483b100431000505cc8281417530a041a6f7a9067f401d4c481873d92b042a1cc6010212d8c68184b521a044b53d92b057e2932d4e810019f4064f98c6482c1737075310804032a3681600feb84804fb8006ca9f9d0ec1af27f706e8c7f01be860e9cbf8fe54c43fad9201441b233148802e18d81287f48bc1b6b74b832a0419ea865d93b041ae0 0x106fdc006fc1f12c3b1261072ac1b38072910e8010840810ff6ff3949d1062f40248400106ba11a81ab24680f16ec4e62393bd22142813afd9621904ec9ce41c2d141a3906be40364c841009310205ccc02e4c541001bf552952146a3bc06f82d97b4ec100eb765043fadd20111488b3a5874b91b041bed3e1a8feb6a040061c46163066dc00759c1b324b2934cac1ca4ed3b041a2c013fc1bbf071cce801c7a4f7062b50edbe4dd50e50c92dcf88eb8fe4e901bff0678c18b9062cc5132ff66281cb8ed6b0418bf06f8c04f82804fb4730ae76b84b951a04025c40c10095103042a1c42010719dcec2066c50e10dc1ae36ad6c1c3d013d4dc212e4c6810a6009310304006ca47906a9cbceb81bbb0688d7c404f206ec81b3306ff93c43b8dcc1c6d42806be8186c061f06e82fc3fb29e014e9601c650b4210804fe83801d3342c074d41b6942a47c4c5fd6d16c16a1be01ced0a500cb54004ae41b720fec5480419ba6701f9341ba56665a406891bea9314ca816fb067fd5fd69c02190d41634a4cb52a041cf04b7061101aa1632910b04214c82012f31f536306bfc04e7070f2ccb646c1b52d91b04b8021484201875b32b06e1764ac106be400749c186c4f41a01c2a01be2b62d91b07ad8c8641069d81d8c8201277001aff4bd1a66b8065d05a418fa6f66f42b81e977607091af94a4c4281))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x6e3b65a815ec003210304cac03fae101071e10b10bcfd81b647be001c37577071d41ce90680a6072b45ccfe0aa01bb306dfcfe90290a001d085015ee5e00074102047dc9c41fc5e81b6b5e7964ed2b049bccc41b403fad9011280708820a356b4a74b34203ff001c325724213e2072981b68ca4ed2b041c802990841072a997a98a8127c1f83ff015b81ce006ea81db514032a1c0116700ca746040321d0815b56757a7267201b61015a81db1562063e021723e07a647e674069e80561063dc1db0201cbb073911856451f528c4b0a015a01c281cfdc1cba641dc1db51642790738d1f81ba406dc01c7a071a06e4ee51e654f4cac12b7084310804290c420106cec982e4fb4ac1065a84ed3b059b41cd0ed1f4fd04984001c223f1fd953190418fb071cc0070801c2c5605383ef348071e82075e41c7207181ae09951b8ec4eb8db81b363b0126375071d049da6de53c376070a0ed1d3fc001bff53e5374220688c19b3063cc8e0de4ed8b00a8751041c72063c14e82a1486016f33b647f46d07588ef0edc2cc3fae1e0122db85ed2b05d219468106cc1e88006fe54e54c418e73ba3bc3e83fc2eb0b03e6070e5dbc18ed007621204aac4761ee54a812f13a7cb9fd3b041c6a07f6ec0186418f706fec006fd0fdced765884241377009632705c90018c84814620e4070c418e54a95945418f3 (cond (Nat.blt j 20) 0x106bb8dc9d2e14e8106dbc32dd0a011ff0629805b70739d6d8d075d5822e06ac41df506b841e281b3074c93b58bd8ac9073a41cb70095313050ed39cda09f17a17981ae62e16e26e000ca644041d2336d181be50e55f3cad854a0492e45be5bc06da8a872bb61a81862d91b0432e18a0101ae81cfe5a817c5ac0cd9805af072fd006abc1ab9623627148981d2a4e50659435a717b064f58841ab7061a4dadae42073f56fcd956ac05364e56720699000c1d6b386a41bbd0bd23b08af419370698c6941867005ec6cc0071ad6acc077f069d0b0af01d264e106ecd1b90e8192b06a430072ac193f077082ec694fb17d48ac1cf31e51e41b2001c6a073b16a41ab4120077ed0e50bc1caa06ca018f0069b81ab242b4a4064a968969819385fc5fa1c1b6e7ee0054101045b030ae427531a05088193a4e9069890841b74239063c92c405a75f947a3a2467748531a0418f006b06dcae17b4ec1016917d8187247700a74240518cca81bb90cb872805ca194681238001c605a057f17c4212b106ef01ba8077b41cb60af071150bdf28010c408106da47c01cb1067cc18e7d9632090423f442f17847657606b0663b83f54ac072c8193067e7343f74ae0179d7bc7fc688057c06d0ab072c81de9073dd2c81ba4074e94d12e92d820ac1e62ac1a2015ec1cf64b14b20718d4cd2d55cd5dc19294af4bd 0x51f958888978188019b2066d819ee2c1cc0258c4c100973130418b0632931b041d371ae1018f3427631a0418b0008763105c8c1ce9066941b771310649d7dc9901c7652c16f2b40188818bc5f04f506b0a0077c538adf6552812b2070dc1cf7b8d954a0402e1c8811418b15eb3a607394196506dfc0072f81d2e5fd070901c3d5fe075e54e16d92807e17d96a91d01d26071dc1d285ec27506be01b2847f06ad01ab800da93305ad595e9173550073f401d4c8012ba4f3072cdac894ef3f7077ad0cc1c321763280cb8428040214c881428531a0610a442c10cb8328041beb06eb6e0f646c1428310a0405f306bd8b957a05d81da30719c1b45dc1be80c192812b427530a053b13f0006ea01bac873d91b0610ae46c1427310a053e005ee5ba078ffa54c864106c8ce941ba30d380af818bb5e12340718212d94e81010890fc2c2e1ba56c1001cf95e8260078e81e3e074cc2a4c820112a3e3263db63219041ae9fe95219046b0adcfd05a1cf8fc01afc001cf5065bc8f01e36072ad7841ae35f5074ac3074bc014c808173606be00073cc8e81ae1073b41c68281c7a7e167910da41b6306aa4192936a0cc3beb74d93b04192c072e01bb236b01a4b51a3070e00071941d2407381cd8eb8de09070dc1b76062b88881ba6005310104c9d442810a731080432dcca01b73d91b040078ac9e01cba)) (cond (Nat.blt j 22) 0x1001d28564075a01dac73e2e906ef81a3419f9027b407ab41da22381c06670789cd9d2a002e6158156ccb8ed5b058f4cd8ded6f72bfae281001eaa0768d5b754c84241001d6f072881d21661654f41d6107695efd4acdc81dbc577071a41eb2214fd581585de470cea0192f5347bd075adae5aadacdcdcb841bb700d53230558c9e14a15981b6c2776366f04f0336001d6d073fc1d6f63e63f2b606ce41e7d53b075c54a442bf06c9c01d908015317ba075a0eb9ac0014c40c106ff40073f18f01db75720d4e94a81cbb6a66a406ae81d660759127b81ef52f064a81ae406af96d0cb44fc5801aea07488063b0718c1db65714c27b95f35735722a553f53e16b7a556363306ae40075a01d66071ec1cfa63a07aad4d81d3a075f9ee149019b43d1eda91a81ab1aa1ed802590cc13a7321625067f41b7506acc03b6554163a0096503054fc18bb842951b041bac5265393a6716f8ea1ca89b4183a060e14a05074a81c6c82b631a061ed90a810a8210804e98197701898db82c5ca10c681079b0ee1086542c1821950b06e3650a810cb821804062c073b01c6d066997e81cb14a2074d81d347a84ff063e8dcc1aa62f47784f884b953a041d75072881c7eb7d953a057f81bcbec19685f6073c01bf0064e81b41be026c001ce9073a01d37628629076901c314aa0097537047e88902a41e7907e072 (cond (Nat.blt j 23) 0x41ca9490155f41db357eb52d51b04da0306ef01b785ac06af16a89c0eac186a062c018aa062b16e8e81cd1cd98b0dc6d8b546c16731e45e73b4001cbf074f99f81df9076781ca63cd57a076c15ec1b7600db955041d7d57d076cdfed6cd8d482e75b71ad4be7b3675269062b5b06ef5d954a569d6a40074f01cbd076a01cba67c077dc1d1c07290d2cd901db2578075f1fe96c81ee100a6433041db5075fc9ac02a5918164a0a94218047079a1fd418f90098427041da2007421005b94fa998c3cbed96a04b806999b89881bb673e5225a2001cb606ec5bed68419cc910bc1a41cabb8d932a040673074cd9852d15996b49b58ad9ac1baf6f973b755fc19b752822e073a88bc0076801d3266007afd5b81d72076914f1ef9ef1b91b881eb7076b04b95d81d7c075e8989662a7ee53e068f532109041ce807391bdd994d898f41d37070dc19610b606806eb5b57d066d48b48b00074c01ebd56c076d09073bc23b7070d01aee0b27bc12c001d2f66f201cee1dcddae41d797eb6b7567067a5fa5fb41dea076fc4575069d41c2b4bb076d41bf557c064fd599ced6b4d81ebee1f54ec14f1073864cb546c1578001d2c66c141ceb11ad81d767e86b4075d019e6568075b1ee01881eb1076987fc8f0193ce5321090558ae1f94ec173633b5a8001d29565075a41dad06efd5bded41eae0768c8e48 0x100ca7400403fb2981cafe74a0406bc201da4076817ccc5f22d017063a01aec1ce35f900d953505cb01be2072901e2c0ce9418724fb6ee3a65bc3ea5ed1ea008741705ac57b57e54f94e01db9001dee065e018f632a7e207bfc1df85e256501add9b43fb1d20100ed962041e731d8cf2bb65a813e416800ca742041d6e0fec8780723b65a81075d41b3d064f4196d37d060bd4d4272306ee41de7063bcc8deddeec1db106f00182e2ff06dc0c881c7e063b819fa077e000688dabc1cb7079b57b5a667183fb2620100feca4046f578d79da95aa57909e403b2e44106ca81d747fa5e0064e14c7fae4c641076ad4a806aa073ac1d6a072c81e255e00a2060a01a9b64dc823f106c901b282f46a21ba001cea6a9075a41e240a1069072c5a60dc41823077e41c6939fac4077f41de95b7060953b53a8ac53acea578d8d59841aad06f941c93d418bd0734f0071941dbd7f1067a4035485416745bbb63d52b04de19ec1cfa5ef1f63bc060cc9b400739c1d666a6078841f81981cae5d5077d81c662df81fa0db99d16881da6077a818200609019763f23e300763260479c806f841b9a9c1bc1bfb07187f94c82411025019e872a3f723f07afd0260670738073edbc88ed4d406a3072ac1ec18d45ad273062fc18ad062ace8f2e394ec176a37367a6761b25ea001d6107389a841dfc079061))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x4dadfa0db54cae46c1c8eb64a04da81836078a0072107523163757d2eda7c931a045cc0077f5bf5bfc036a19414bb06ed01c6e06ce8ea419b8067a8193a070a98a12f01e324f6a65d32b05a941db86336a107101bf01e2a073381ea225db9799d89dd14f41b76077908081bb2071b0d066d81a225fe641e6e001d3c7733aa3a93a7060941dfb00a7423041f63078e81c2e4ac3e00ea7328041869623eb6f95b07ae3e56c107ab01ea409d94f8cf900074dce9418227bc06fe8590cb80078941e236f5075901dbd06c1c1e7bfeb951905d996f81b6e76c72673a5350095411041ba306722362956f0fea72805ba8af82634074e5bb818e672872223a766061983071f819fc078e81c762bd062c0ff006f1077fc1d326e9076e5d8d6edda5c8dcdd4c9cfd7d17cdaf423a02bc065ad8b45897ec0077b92b41ba63a0066a97a006ed07ab41981cf76a76a507a62d39a0769943cda86d95b057b03b65520156bcbed95a0461fc6e46e8a7cb54a058b41c3757fa7c864a0721bad6c100fec8404007a9543f707688ecc1bb10c1e390ca6418045a1fc81cb4131066801df8077f01b36064901a2e071d80076801975081be9078b4bf41f3a7f1071d41cb35f6068bc1de506e9c007494d3733727ee077901f2b078917b91d80077c59ed9e403fb1d013421c1ea0301e3207289cd085ac017ec03a9d081 (cond (Nat.blt j 26) 0x41fb207ad55ec1a2b5f2079d41eb1066e4197d068f465a32affeb3209059cc3290420184b321a04ce0abc06e906f06edd006fcc6a0fa01b790d5dc1a27079c41ead535519320a041cea01ce9cedb9c1efd00d9734041b01bf01352e306ed0d1a5079b019e4204d0f94f5b00b107b8019c1c6653207a806139068a04dc1c3c0679b6d944241b65d31b044d81dfe37907493fae18e4166027b0eb874804a8dca81da9001d3b73506707295b84f801c6152d079ec1a2f079a41b710ac06ebc806fac6801e6724a1d2d43ad90a01065c81ee900d9634054d16d52b56a41eb9060074ed7918ac196f5374330d1a098c26ff23872707698a813c4c8c9d8072e4fe7622a3064b8c8807316bd00ea87404306f985ec1e623fd2fd07bd8fa8d99d80192c001e2d72f0a600d9534041be417907983fad94e4107b881b690658cee01c7d4ea0679c19f95be070e4196952542d079853acbf50e09c019e14620648cfe8072c078e828de07ac9956d7a477277e5f61daf8306f881b683b73819e6067e01c38077d01e62a64d32b05c33d001ea76b600eda7205e869d364ec17ec3e6079a29fad92810789d03ed001d2c078d1c901d67074c1c981f5807ab137785f05a877006bd81ba077e7385672d9077a883b500dc93304182f07db01e730799456a34333b31b9078941d12dcfad2f5aad8bce072effae44241 0x107e882b57f41c0c2c1ebf296a13d41ea506fd5da41e200768c1ef46f90e923042f3b80e6079fd1ad8fdc941cfd52700db655050fc1eae1840778423b03af069a01c7c3b8001fa0075fc1b82ad7ec84f36f70e70e406fcc1da122e079f41ebd5a642d469073edc8ced98f54941ea314373d077c818fb079e579ca060c43c10f07007632005a982801cac43e063a0288000b864304301dd41e3d5e94a347501dc829d18d181af00737062ec1ca507b9c1d7343c065bc1f4007a8019c3a42901ef807f06fb18f018be167079d8484da83981ee8010bcffdbf4395aac0075d9dc01942881bea5f20e7063070981ce006eb13a86ec1ea228191407c95aa83a9d0a0100ea744043a9d06010e1066a403b290c107b951b02bb2a3656c14794380b60a85318041e3272e067d81a3efeb8539041eb906aa41a6b0ea41080419be001d6d76676707ca4e07906ff4588bc01be1686c81e79541ba3568067c45857a5384fc81cb7716f42f81eed074075bc1dfe141c73063e44085981a35164071a419f3069ac5941e2d3a8459c120dcec1dba01d9819665bc63e37c33684b652a04cfcad80763078901e74764065f16e94ec19fc06980197e3bb53e078a97d5581cc019a02725a67382b2076dd9dcacc0075a5d89d8c1d41ee900ed9330403ae4dc106df4197906eed406fdc6b178d2ec1cb1596dc2e01d69)) (cond (Nat.blt j 28) 0x1001fa200b97120407bc639001e780098513040079e5480007ba002550541001ee642d001e7517f001ef622c001ea300ba831042a0c82010b832180419ba1ee6613a0067b0021d094136636d076ac1e26060c4da8db007ae62407ad8ca01f7d00cb866046cc1ba307ec8c8d2e46d11bc6dd8f96a06d46d81da10758c6e46e007ac0be0a175b28962207ad01eb6123073881c22075817a01bfe07c801ee407ebc1e72076b9de3ae3e5ac13211c182507784c94c98ca462e932746c74cb83a0713ae0e8100c7412043fb10601001f75074a01c7232306990da40079941dab7a47a50b707a5940c206fdc1bfb0799dbcc1e6b771072ec1ef95e10769c1e6d07afc1ff4074e41bf3078f0183b07e801e286274ff6265fb5e74a54763284b37794ba077e0cbdae089ccacca81d7906acccb01d2732e32d01e901e395fa07ab01eae77207a9018fc5721b907fa41ebe07aa07b41df753637e7783741e007299dc11d4007791e8d2078077f14060ed0c81ead0b506ff5dc5ed5307b9c1eb507a8c90f74b82b36bd72f1c667614da4307bddac57881d2500ed92504dac1d7836c36a0033675331bb007632404b892ad4e01d363e72e0069b8b94dc0007f901ee907ae54dd4c41d3536f3e6069b405b55f2076d11b40077d818357791b97ad081fe207adcdb54bc0362063b81cb006aa1aa81cfe5bb001da1 (cond (Nat.blt j 29) 0x40062e53ac0062e2a1b54ec10018b7875c93b040062d5cc00062d21d6e4ac10018b206bac0062c5d618ca810018af06e880062b81c270018addc87539040062af6e1d4e410018a9070f00062a01cb30018a7073d800629b721d46410018a4db87519040062881d230018a1075f00062836e1d424100187e077e4006fc87c40061f5ecc0061f03b2a1e0100187a7360018790ea8748040061dd5dc0061d83aa1ca010018740ca8728040061c9d94007abc2a590a0100186f766001eac0a96328040061b03aa1c60100186a0ca8718040061a1aa800619cfc00061996e40061959a4006190db80079a5b940079a003fb64c1001ea100fdb95040079fc03f6e4c1001e7d00fdb91040079980372e1c100183600dca87040060d849c0060d4032a1d0100183300ca872040078f40372d941001e6900ba86104007be4036dd941001ef75aa001e6b729001e6a1ad001e694f0001ee400f985504007b891c400608c02e1d441001ee200f965504007b815ec007afdab8007af9b84007af402e59441001fbf00b97420407f966f01fe108007f7638001e3417d001dff0f1001e3500db935040078cd284007ec402e60d81001eac57e001eae66f001ead009653504007aadb9c007bd802d90d41001ef4536001ef3009643104007bc402190c41001ef16ad001ea25b9001ea162d001fe76a4001ebd57c 0x4981100953170419b40a0a8024c8541065a41b337a82f600494f06de04f028360a0d01a2070c46c141b76069c9cb52e46a8e07cb018ae0a0a00214c40146f6210cb8318051bc214c860116e07a9d1bd1cc00a0c819fc067c818200a0b028662c4e82862063809a42ac1f178c18e6741f65060e9da499989c182ca4cb73a06932e4e81062b8187c15cee54681068ecfd82a4706088282147507a8c1bfd474feb9209061cee4ac1001a2e73026307bd037f2078b04b01ea81387330a0809941c2c2667ff4b243b069e000fa0a0ac19f5067adfe428251028a926207bcc1835062dc182907ec41a33341aff17bfeb9529041ffc068d80254c5410018b607db45e43dc4f4809cfd2a9307cfd4a001c1c41d84f07e46f05e05d85945901f7e065f428a10a3881f6a0a56610fa0f60ef062d41eef141faf07eb57d418b35fc5b8062ed207ce9bc401d4c8810075324041dcbc9ef612d4ca817bd065f8fed0ec1e7a6be4b43ff3fa001f7a065e41f780f507cf0197b07da128d1ed9a402e194410798828a847b077d14890901aee07ce4c8129054b247c47d47e47f4a006590013617213f07de02c47cc6d85c04fb19764ec1065d81f750f207ce41978074e818ae07ba0193a064901ef622f133062b018f0065d01fa647866647912e081df24220cbf800a0cd1f807ec06ba9a892b80062f2e1f656c1))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x16aa06e89eb018bc063a01d6c072e86007f41aad06aa41864060f41d6b7300019260b21760a1f831640a0b822e62bd067d8183407ba8b881b3606cd13f88f4af818e6066d0006aacbd01865061901835060c00064905d05d41915072e9a98283e581b7e065f9ea018b8063901cb608cac1bfa001e7b079174065ec197d7bc0608c1b670e4091f11b93ec0173065e90c51dc183d0095215051dc283d070940061170063d81f301374c1bf80ba0a4d999481321310b706fd818201c227c0c186213b0604418b46740a0e925e6066060cc1fee07dec18f4436063f000b11310a280186f063dc18fb2753bc5f853d066ec1b31004f0282600d953005e16d142d01bf312f13406895006fd4a84287507cb49e58e90d4183f2b4063f418b10fe060ac1ee1093d430a5a99c41a6700ad0ac8062e4f32a506cbd1a019f1002b04b028e0062e98c8183c27600c130068b44b1a16a0a2fc28f006e849137069fc1a7d00b95300428200a59c282a065a81972065b84e43e418ec66c0caa0182a2aa2a92b00bb2ac18182c0798018fa063e09bd0c09c18c03218ca015eb068c405c59c9181a7a0a0a019700f7065a01a7c12d068a84a81f2606098182153608aa49ac7f818b6001f25084b01a29535078e4b9018290a10a827106e8c18a16a4067841b21004ac3b64ca0106c84b883982983a9c860106e800162 (cond (Nat.blt j 32) 0x1003dc4904e4d16f2e4070d41ba95aa066fc1e7506c9418770074212052d4329c8601eb9fd3b041b700090a0c441350f36616355760a0901d6306b9c30a1a41e2d07b9c1a6f081b7f06e9c28b10a1fc1cb3072bc1f3767406ff4007be16e81cb0070a028ba007073845a5fb1ed41db30a2ecab5edd7f0287b070941b2b07d840181ce01682bd676062c81cee074a01df4075e028780a198287a0c28ba0a28018747b606aa018757b4fd52109041ab10c01059859caec1c347e90f6068c01e226a6060bfae7f56c1062e41aad0ca732804007da41e9a22f4428ba12a064ccac0c17706afc1abb2340a2942861281df707ac41d7d0679cca80258c0c106dd9d841eb6061b8bc19ac1be8158b02a18ca010ea86480418a6b86d53b05106ccd4b40064b15ec28c3a4399e7f7728630a0418e157806194329c8201068b819a4642931b041b3d0110c8ac4bc5b8283806ad880a2c4484192a2a72260710a3d99a172a862406ad028a60a1e36d4c82416a3069a590060a2bcf06f06ee028f42ad06e7c28680c9ed9981dac0086533041eb5073cd5897d58841bbd068dc1be50a29c1c7d07b941b6b06dcd980286b071ec0064905f428ba07a901cbefeb9539054ac1ba506e9c19a50ca7108047d179c1c32071c83a41c2657107fe80281a8aa02d01f392a5666461064a4a9803fae5410c29a1081cbe 0x10d7c01ded7f17f40a3c428eda86c95b05fc81f787f17f60a2d84a5fd4183c001fa9173075e49776141841df50a3943e829b8124392c419792f62f5073ecbe06fc61a90a2ac28a906bf59c830b8feb95090418a61e01ec07bd828e6073901a6807c984ec18ad73a062b0006bacdd460a2e41ff21310ff321750b040741df10a2bc480a4ad065d4bc85fcbd028f1061e818220fc1bb0a6ec21a50a29c28a506be59b831e507d84aa81ae93731028e707fc04bc3e4f800252b01974701fa40679819ee069c818a20778800a3bc1c6b12d0a3ac84ab065cdac1b0a4cc1fa312a66c071a41abb87b953a04cc81874062801e01f3600bc03f064a9065c4bb81a81da7077fc1d696f30a6e419e30a28c1af51280719c36a4569fe96219041b6800bb83e844a7065bcbb01a01da50a2ac197b07aec3c029ae2eb5c1cf14c18a4321650b04c984a7a5bd4ec1014073b85dcbacc09a9018e06a2662065076881dfa07ae01d28060fc28ba0a298287407be9106bf828e812f072e002d31760a4ac036d95c11742e916013e0fc2e1101de60c6c01aee0a6ec28e00a1f117019bc067901ab006a901a683f5fd53209041ccf064b405bd076f19d428be066905c47f0013b07fe84f4af81d670a5d18bc3e43f0f1712e60a1bc1baf068b41d2d0a0cc192b743feb9329041a72069c1f958c1fed6ac1878067801e76)) (cond (Nat.blt j 34) 0x132d1ee0a6079f0785aa4a0a2802103074895a418e112d5250a0ac00773828b71eb0a4ac18b106432b13b06db41eb307b8dec58fc498007ef8cb490761b93428b6075a81d704a26a7079e84e418d39819ae32b0a3f024fa56732c121001d4306fe44f070a1f4186f0623291bf063bc590c0a2d47a5bab658c424107e80186d0698053b15a4004e850a1ec186d16232a1360604e3066acca0a0a2cc7a42841cc1e776e81b50a48c1ca120014840010052102056841f3906eae93194a8118186907df0013e1b8712fc1fb732600fecb6041b86c450a2b81d62075a11e819aa13106698c8c7901f01e721b0665060b42821061feb930904c8c18ee0fb072841c397a7073a428fd062d8014c40814f907de254b4c6c1001a81d2407ec880a1c871e806ca0f4828b400ed961041b2513808d0639d2b41da9078ddad01c77079f55e41b7f0051e63428b206c904dc60a1c154b8066801a01d2207ec04679063981ee207bc1085d82c1073accfc1a7316106b8c01cc84410a38000c206c8c18a70a2b41941df90a3a43f829bc128492d4197d2fa2f9073fcbf01fad1c2f06062ac7947c41efb0a3ac1ce9069b41f2b160062c9cfc18b10020a1b01901df80a2d914b4065f01cfe1a607eb018297f27f50a3e1fd01f7a0a2e1ee41db67ba0638819a00018c1df70a2d506b81281a507eac5d41d7b2dde07 (cond (Nat.blt j 35) 0x41d7e4b01670714f4066f0ce47e82c81aa20a5f018bc0c18f8a7cb84a054cc1870063b819240028850c8852c01b781028aa6428e207d801d2807fa8ce551e5075d81d7c4ae1f61f806f4f2066e81d3c061cd2a81839139137060edacc18f206b8818f0465074a9695d2188681071fc1b7d07eec00a05c28e007cf83074981b53c01fe83374c78c1d74075e92b019bc163066e0cd47d82b81ea41e20a3d14e5fe81830222068c81a30061c418b84ee52d4aa0a0cc5ec4d55e8007f5828bf07cf42074941b13bc19b707f9ccd921e2075cc1d794ab066ec19211623341f50ad1e1075f59d8183e063842832072062dc1bf952c0a3cc182f001ad3b81fe6335441f878550a2f81d72075e12a819ba066d82932081b74201eea0a29818ff060f40101a93b41fe5334401f478140a2f41d71075dd2a419b9160066d4cc86fc29230a3c5308183c333063f94841fa90028f007c1be0d2141a53b01fe43333c6fd30a2f01d70075d92a019b813f066d0cc47c82a81ea01f03301600a291cf818e607b910e41a2e07e81edc8a41d2657f241fa8748631a0598c00c19d3a81fe2331341e86f510a2e81d6e075d129819b613d066c8cbc7c02a01e7e1ee1fc06fa81bb2068b0187a7b576107fc10e41d24671071b070a2881fa8728631a041ab7001fe032f2c1e06ecf0a2e01d6c075c92904ec1953a019b0 0x432e14a014401ba721065e01a24001a419731f0076841941e6b06673f073b46e4006806cb8193c44296c06cd8296e06ce0296806dc3fb2e4a41fecb90907fb2e5641ecbfd9b041b76fd9632905a91e3702db44296f0a4f40194c801061842828521b90b05bc00214c9410a48002d4c9411ffecbf95b041b765b20a1c419f4541968ecaf98b07f6d44241db8f95b046ae1d2d46c10a0d80641d6b0a290293906d842e4c86014ed06bf8192c0a4f81b280a2d41b76ecbf96b07fb2d8a41079bbe58c8241f962109041871075896f16f428710618c04c02d9494145886e42c124a064a84fecb85904a00b8650041e25001bb80a2bc30a7ac5f1b95afc19e8060a828670a2f212e48681065eca6b8001afc060a41cb048282825adee1b64ac1065d419ed0eca748040241af91a86a42a3076dc197b0dab419eb27200807ed94f05984ebb2fe62c16be000364c9410789ff648424106688dd4025484c107194287227c27d0a28028fd06eaca8994ae42c1536001fef0a7075841d13dc19bf7828e71fd201b7d0c40a5e01ffd061802060f818f71320020c28390a67428e607d909074b018be1c1b7c06a901cd3d819be07fb8187307bc818f10649c018833c1680724f5066f4ce9c0a3947ec2cc2941aa30a5f41fed1ed068ec18f9535061c819267a60050a46c28e407d887074a81fec33b5c79c1d78)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1609066c0ca445401fd0a9b08d09dc9c419aa1000729018ab06391a06a9000a7b87efabf662810a8c09b819a1063884b81c6ceb8fd5b072e7f56c133beafcb8a041dbd002a019c29a206ec01eb2068a01a26270065f418be12a062f3b27f56c106ee4032e54410180a6941bad06e53a0aaf029ab06dd418fc06dac1979063068e50388907cdaadd2e4c6810a8c06f06d403b2e1010ec8748041a3a141a20067e01efe078d81afe0a995d2d8c6811c30a5ec193b069e403f6554107e8848818ad06fc818af001ba70a19c1e71061ac1bbd06fa57d00068c890a2a4197e2f7eafdc8a043a908601078f81db8070f030a5d81868061e01e640a4a83b2d52014b40a8f800a2941f7869ca43b2d4a0106994006cf8196c0a5e01ba058184297e06da02074079e81d419f6073f0bc80281b3d065ac297706dfd5068ac3b2dd2010aab4297c06d9818ed061cc3b2e1e010689dd2e18a810a0e029200788819a006ed8e841a6a74b852a0428390a5b422ed067c419e917b069ac0062841cf60a0c81bc1bfc06ee028f100ecb640419e70a3a81971c65d92b07abf71a81001b82aa50a5d01b3e063941b340658970a5b81b7600fecb50460a7b429e6068ac28ea0646e8065dc7d87d003fae5c128187711b80af8306eb81c62061a41dfa073c01aee0a1a100a0b01a6672a0a3b41bf60a59828326fb (cond (Nat.blt j 38) 0x429f00f417893d952a041d8006ac828ea0a4e429f406ff02b2b0a7c018bb073e01da2067d4218c8601270067cb72a18e41003c4606abc28e706ac428eb2e7fecb839041ef4728067e88ec39c1aac0a5f8824b301d7a0a7a01f2c16f7a12b6e194a41ecfdb8a0400ed0a7cc9d019f72382ffb2e4e4106ab01aaa06aa028e60a38838c3b29c6010a5e4aecbd81c2d079ec1d7972c5dc8c3a41d730a7943b215201dc8652904021948c10ec86480772a14a4116574a853a077214ca41009a029e306fac2afa0a6fc28ee07ba418aa0739c1d7100932120419b62ed26523d0ab841e30078b17075b83b2dc6010648c19bc06384ba81b330a6edc64c8281070f02834002fc29bf06f9c29e506e941baf0a8066cd5d01ee90720a8a08a9b2643c28a72818bc079bc28bb06b2c9b080a4b819bf33906ea42a20501d63766063f3aff662810a1f8287c071901eac0eb8538041c670ea85480614f24ac10a4e82aa4a86c85b0403aa1901001be0068d81a2e069814855b01eaadc86329041bf506f941ef1079ec1de50bd660002d88ec28e10a6d82a7322413b3f66281294066c019b5068d41a2bfec9329041ea61e306fc818f107bb800a6cc2a371f007aac18f00a5841eeda8ecb6a041bf007a900348d819028bc0aba029b706e84192806ddc19a50a6c41bb90a6ac1c0287707206fa440c9bb6d484241 0x41a7e27f004cc506806bcc292d329064702829068f49f81aef0a78440a1e41e3f0a8bc1d377e406d7b0066004c8cb8406706bc8292c3280636c2828077c018b6078f832e54a010a8b41ea3074d41a3b7e227c06bb429bfdc8653905eb41a818c012f6028250ac9c293a06ef42869192d06d829f532b07ac41ea3301df5007210304abc7074c040a8a018b2065f81cec0b91fb06b881aae07abbfb254e41461f254a8163b0ab072881e0012b502821101d2d2792fe141cbf0a4d81bb94b00a7c41ead00cb9330428640ac8999d5e028be074a829b8079a8ec96a04d638072941ca13ac0029330a189106ed92b429ee077981e34324079f01e6c2fbdb32109041ffd065f81b6506cfc1ea3062a42dc2a210a6801d27072e429b50a6981d89c7abf2da810b85b7c65d32b058d00077881e300a4bcc801e782a70c021d0541074955d4197a077bc1b3b004888e4a94a077b01ea42cbc8bc4a8490aaec2b43b2d9201079ac1ab5079f485d8c281417630a041e7f074f4a8019f837e84b651a04ddc2937069f8aafb27f4ec162c071cf21f4cac10680ec871804026f27923127d0075100041de32740a490bd41e6d6a3065a41e75061f41a029f30a69c1cf90029f807081a0c292307bf818bf076981daa067b01e62070e180a3079b002e1c4812e3065f418bc276003d9828bac29fc2c372e071a86)) (cond (Nat.blt j 40) 0x1063b4bb800830a69470750a8c818e441533c33b2ba0a8e81a695285270a1c81a2a068f81a3d0020a59c29a40740a8c418e33d3c16e42a75573501c270a3d41b7906df42a392e0527077fc2871068a41a3d068f0016a14c881cc2a3006388e36e4e04ef5b82f70c6ec1e722e32ea06ff138c4082a3a072b018210e906bf02d89005a41b7906e841c2512506bec3d401680cc801c42a2e06380c36c4ed5b60a9c95c0de8286e06e801b7e0a8e02a36072a86c1ffc1afa0a3c82874077f8b801bfac87d53b042cc398016606f0a8b018be072a92f13ad6d02a3e0a3f82a7056e0a7d028f2077f0af82b3a06fe01bb6063c080a5fcbcc60a00b2102872db8650904021940c106be01b787f50a1b02a3413e5720ef0058c1b018bb14297c0729c1a2c4b94e8186d0af07af65bd4ec11ec06bd81b767f3066e44f01bf20ed6bf0029ef06adc8650904a1b11e8001ca30689c2a2d068a03201a13ec2865371068c5085942c1068bc19fc004f41ca1181982ab60a7d432e4ca010cb953805fb19e019ae068b4283f06994a981af71e3b86d93b061b2e4e8106c073004e01856982b3032e0a3b19d4a06d06906be029320c2a300a7f95a52f52b81c7c06e99fa41a622a306bd078321b54ec11e107106a004d82b2c23fb2d8e410a6c81a9e3283c282b0c286dfdb65390430a8b81d340739829e20a6d41af0 (cond (Nat.blt j 41) 0x106b8003fb25c107c944b1081e8dd9cdd81a65069e0e8c5901f2706c941ef70a2f5af801a611a3a00af067bc1b3a0a7c43082b3f0a78c29e772e060a9c982a2372717072806fc1ca802f32fa0ad882b9937f6e206e064d819fd064dc1c21067a82a220a8cc182906bcc060df819ed06ce0bc8be42b610ad6e106d12f064d419fc064d81c20067a43cc2a320068cbc4be02b1737d6e00a39c1e610a3a428e506cdc2a3106a801af10a2e76d94c2410a7fc5b01bfe12d067e800aa5ef54293b07ab5780ba400828680a5a8f005fc1a13071ac2a203790a835c8c41419f2067a01b3337b37700f98350419286bb082a6e067d45d4197b66917806fe04a5bec017d0a9e41991071a429fe3770a672100f963507b2be5ac12e6064ac293b067b819e4377373064941c6d0a6f81bb90749dffc7d829bc06bb418f426814297100dca6705dfca842a280a7cc19bfecfdb6a0429a6db8f93b0402cdcc28019ea4a46fb0600718c29f60a1cc1b7f728a7c532a049f42a2406af8b804a02874dc5f93b041bbb321b90b0429bb073d001dc074fc1d7508293d0a9bc19ea1ee067941bb11ef07bbdc9401720ac9db18db9e9c1baa067e019e93ea0a5b81e7e984210904bf828b50a2dc28b306bbc29fbec8f96b041ee00ec842807236552810160760a8cc18e53714440a5a42067cc287337f068fc1e77 0x42b69775131dc86319043f801e34d406e8c29bd08da81aed32e06dfc2a710b407dac286f12f0fd44c0a8f150a2e41dbf0779c18b40abc41e3d07bcc2977001ba00acec1f6208ec85e46e4048784ef41b7f2430a60778c806ac43b29ca01281aea00f1bf4028bb0acfc2a3c06df42b380a2d4c072d510618c18330a8e01b2b0eca548046d41982a68a5cb93a05d294ca8126e068841aac0a7a428acfdb853905bdc02c6e8ed81b78076d81fc1dbc062ac1aaa7bd101ae40ed32506dd82a680a198183706fb81d74076f81e340aba0296e07ba80286e4ed41b790a6cc5076d41f81dbb062a81aa90c1ae332406dd42a670aa0a1943cc3b218a01076f01e320ab98296c07ba000a0d41f29078dc32e552010053b10acd42a320a2aff64c864119fa418280a8b4bfc03b2190106dbe1b2e56810a9800082aeb006c02e41e4190eb0ea0193a0c2b300aca41d5972e4e810a8b15fc1a227330a8a018330608d72fa601b6b0a6f02a3d067d001ae0620770b73cdf4c8ce069b0c241a21068a41a7f0a79ccec513906d881f2e08cbdcb8bacb9c3e84b401ad06107638c882d88068801a28104e01b6107cb41f2f37d341d7b13242606cb4df01a6b069f829e633a0daf02c41bf187c932a044ac3e1d07cd02a36006ac2c01d2112a0f7006a9e07cb0b37a2ff281cc2cc5067f41d780fa42180403e9d101))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x428e90b0c818242a60c1cf10acd4206bbc2863074c53065fd40a5fc2a62065f80220070181b2a3a70e506d073c82ba07fd7fe072a81b6a007fc1c01bc2abd742af706b88d902c23063c0025884c1101b280a2c8e94e9c2ae40a98c2b7e14287c00b93270419c62ab00b53230467f9073e81924072d9fe81b66001b01ad90ab841bbb0a7d41bb90a8982a600aaccd987c81bb73eb0aaa513a607ecc80a3c403ee4cc1067840254c841077ec1af000f953404a803a01ae8074f003f655c13f9070aca8018ff2b1c84d53b04a00c864004d001901947d0a06ec87ac2b6d482aba0a3b832e14e010adcc1cb10b80738c1802c200ac9c1ae3081d370739c28bd142a207f0386e41c7d07b0018c1887c8cf41bae0aa801cb006ec07a41ce20affc1ae207391fa82ae006ec829ec202ddfc84d93b0490ac943b29ce01382ab60adc02a6d0a8d41c2406ae41abe101d20068efe54c8241065b418a4122db6f95b04296c0a8bc196b007b429730a0bc2b23120db865190406dc1eb33606e9c2a7906ea47882a301c28e1072f41ca9072edf8c2bf80aae41abb84cb93a0421360adb81faa060c01ab3001ba90a78c2a2407b57a0d8dc8651904296e0abf801215428b10ec6428040587941ba31bc3b533006e8430aaac2be406e9429bf0a8a82a7d066b02a81de706af09b41ab5074a41aae273060ac2979 (cond (Nat.blt j 44) 0x10a80a77ed0b1882931075bc2933075d490789419e70a3b41dbb064a0292b06c9c2c640749c1cfd3a50c1d6906a8818e33ff070b41c2f06a063b87b8d848bbabf6e28106fb01b360a9a41bb447c0029542353a30b1801d3d00c9635041d341f00a1e0032e54c1064d8196507a841e2373b078941def0c4cc1ce72a91aa1adb8ec93a041bb24e306cc8da86a80231407b41fe5073ac1ba700cb86504a981b301a71a8002808bce06bfc2c3c073fcfa42bad0a9c01ba10a9b01b2f08a075cc1d7106b841a2937d07dac7ac1be11b31ad06ef46b8007f06bf82af40828280c00a9b82bea37b0689c1b7b069c82abb001f01f4b06bf02c39073f02af2073e02aad06dd888c1bb80a8fdf881dfa06df81b2c0aea82aabeafd96a041e3abf6da81066e828e00a9e41db2067a83a9d02010aa9018b1068981f210a89429a906f652b91b069f2e168123e06ccccb86e4007707622606bd82c33073d9ef02c310a4882920069c418b2074f81bfc081a2346f0a8881be81ec1fd06cc00225101d428ff06ddc1b250ae8cdcc6f07f01bb10a8e293214e81ec8f95b046881bbb1a70a1841bef4e7777008881cc1c82b7b0ab802a670600abe82ae806b9428fc367402c26063cc5201b2c3a90a2d81fba1b9081af20b0bc19320759029fe062b87a002210ade870a9981b2b3a807ee46e1f0ab9c2ba10a9f81bbf 0x51d82937742951b042b360a4e018b4db642190419fe0a2c41a6706ffc1a58a418f90020bd064f40082c6f0033af0030a4e40091e400b70b806626706cddff42c72077f41d6f18293d073d429a10a39c1e63079a589c19384373b50a3fc1ee10788c50b1982b710acfdfdc1a39fd531090402e54d01b9c953a046ec6f81be413c06d902af21bc07e9802630b30620b47f90828e30a4e41e3f064d01ebd077fcddc1a2307b841e2906ccc1e653b14330acfc1e6717807e9c1fbf501bb91b21e106d8c2af117d1e7134009881842c82cdfe02c6d075a81b320b1bc1d32078c142c2b28078d860affcec040abc01d260828640af06cfc7fc1b221b137707ef81a22078a02924009842c42c6c075a418e5073842c220aaf879c8ac4b7e58c8641078c800af23f078b42933066ac1fe707f9619724ec106a8c29361018ef068e01e300ab23813e072e800ae0ad182b23074a42abc3dfcc1e2b0a4c41b2d0b1a81d2d0b1a018e50a0e41a3a874c93b042a361033f40aba01d6a1a412d0a4d01e2e082a418e0072e02ab9008ec69c6c01be306cec00ab0aa7f00b1941d6206ca81bec07e881afa06aec0239602a42a35067a428ef1e51f60a6062f4192b0aad81dff775062f81a350b08800a90a8238281b280b1941d287ee0b18c29340a4c81d76075c02075e81aa3063901c2e4a106b06fe81b6222f016)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10ac90d264263282ae806290032d90810a5c024aa076e01cbe0adb82b764ff661077a01c243fb0a3d01f3a002903d4a95f241eb707ae55a49881af0064c5ca91a91949a02e09fc1baf064d8fc03b290a01a8cb54a05fdc2b710aecc2b6b84cb53a041a2000ea844042ab80c1936c86d95b046cc2e8027f642b2d0aca41b7c1300a7ec4c418ac062b800ee27e601f7fb2e464107ac42b635611b2075bc8e48e829770b1f02c360b0d11e81db7067e81db10a0d58cae46c1061e81b73064a1e903a51848fc1d26122074f01bee3e70b7384915e09882a720aaa418a1067e004d507a0eb4370ad8429750af901bf117b22b2263e60b0c81db5351ac3142b2906ad47a82baf3e51e0081daf43907edc28bf06d841b69075e42d8917622d1f2074cc19a3001e540ea06dc41ae50649819f80a5c11893d829fa075b02a7007ab819f7215d82d41c01c660e722c0748800780e9076f41ba106b903b2e1a01071b80076442b3d06fb45dd0cc88894670ecb638042c704760a0882c2d2260adb81caa1d1e81db800b9540042ba9076a42abe3250a2e42075cc1ebf06d8c1d2f066ac1b3e0d01079053bf001cce0e443207ec028b832406d881d7206cf43a990a010ae06f8402a194c13bcea6fd5b0488c1979074a400e0281bc1b670a2882966071a81d60067b02ba400906e0bf43b0b0990f539d3a02b3d 0x430aca079c196b2a40689bf654424107d99aac1cfe01007f07de428610c02d94cc107be01a6114300e07d2e30e2252ac28630a6c4a801cfb070e54ec030d07c201f76094e81c34071801d6c0a0c8293e6a7004c880791c1e8b07b30b843804c42bf72f66e407dd41cfb073e41a630a6bc1f610a6b41db3072ddbe929818bf6f80adbc1a3d1671223730abb81a81ead066cc9f84b802c1e060790bf07a2e00065315042bf52fa07dcd0a51c08914dc1cf70698429ad07cfc29ab076c41da74a74a4062f41b5ab45942d43aa10a01429067f5c074f80090d400c1cda9c0142e8282f00512a0a6d8010283b0034b20024b300498ad82b7c40206c84196247e072b91ec1c6a073d0a809842ba6069a8006f1251262b53c286946b0adec1df90c28ff202bebdc64219041d76075b10a81e7e06df42a38066f0286e068841f2022e4251ac001b4acc2bbd47d073c41cef077c41def0ae8d9b82ba10af8c2b7b077d59bd4b10a02aec070c52e81f67460063e538429230a8f429210ec964807fb2546416b96bb088c07f4fd429336ba429021f254e813ef4276b8001a03fcab83f82b41df24b22028620add3fb2d964100cb6530428f607d881f60424421077b82b7c072f01ce40738028f007bd81b7a00b6422041e730e60ecb428058fbb1bf56c1066c41d3f16162282b431a042b6200a9c2981842b6d) (cond (Nat.blt j 48) 0x10adc95ec2b7c074f41d3b06a9429f1077bc1ded073e42ba206bccabc2b01a7f27246d4740f906a8ff64c824142907688ad0aa0296007cd80141b1e00440296a00306a00b6535040341943f0bf41981a01d3b0afb440a69c287d0aa9d4c018a60d1c95d41abe0a2b41f714ae071f4282d0a5f7fb24c6410e232f0bf3280aea81de0002d01983e82d4bec20a1ecae029bd0a69429e373a06ed50e0a9899c287127a4be4340acb12a000b42029e24681c2ca6062802ba8081bf71400b20b30f81c29e147b072b42cba27f2a40a6d41bb3742b91b05d2d4828107fcc2a7700bd8599f0b00f56818440a6f8342e074c82b732e01e20b70b6320805ba002f47c1ca8066ac18fa072989fc2ba02ee0a1e8065d0ad0ab2f3781ca7074bc2be1074c42b6e0adc11a018f656b06ad01d33071c42aef0a18dae0296f060cdbd41ca5060bc9fdafc19e52bd428530a042a34002ac2a858972f1701fa546611480ebc1d2906ddc1eaf0af842aed068f8287f0a2851f81f3d72b951a0461dcd48f0ba828700ecb728041ca30028c2a04fcbb9907e8918c019485c10b08def07074ac1eb1074b42bbd565068e82ae90a1f51f9cad946814790aea3721d0e410c286b2370b10ec8728046edcc004d40a33d5842bb9071f41c676f80a0e42a656ee6ae00d93150402e70e648284d0aff5ed82a6724c881f7b0a18c5 0x400c213933a26f003211a800d9238003343c5dd80103c0b0ea0030a0676d94c641001f86132203b42b741270b3a829b33e100215f00207c0a2c4033012f444143a822ed072988c01c300e42a5073800091f40103a029f60030e70a7cc0094cc03c1d838c2066bc6071f41d655a300b684a4ca81d4e17a202b8623f65b931a04b9819c5d81a680a6941ef50a0e41ca70ea72080401d08081007188176326071281c0380494423b077b02a82ac182e653b91b041f39fecb5390418819a8065e18c42b65071d91bd5f18802afa064a56801aa05a10acc419f6002ec1a42f01a81b4406e0c4882f41841c792b3223))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
