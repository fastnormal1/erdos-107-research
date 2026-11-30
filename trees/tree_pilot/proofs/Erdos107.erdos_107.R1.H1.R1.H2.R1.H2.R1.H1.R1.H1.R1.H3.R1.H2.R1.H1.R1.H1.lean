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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,true)],[(3021,true)],[(1400,true)],[(2749,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43a00372dc81001d8036e9d81001d0036e9d01001c8036e9c8101700ba97304013700edb6504006c00dba640400bf00db9640400bd00db9620400bb00cb9600400b900ba9630406403e619410170b500b98650405c03e5d94101500e97650404c2bc02e5d94101200d8765040400361d8c100e00c87610403002e1d84100a00a87650402002a1d8c100600a87610401050098765040000000f04000007c1009876304010036e958100000033c100dba520400a300d87540400a100d875204007f00a875404007d00a875204007b00a875004006a00b965604006800b965404006600b96520402c02a19501002b802dd9401002b0029d9501002a8029d9401002a0025d9401002981a4021d940100000017c100edc430405402e5918101300b96440404402e5908101e008754604070021d5101001dc01d95101001d401d950810000002bc100dcb360401002e58d810000001bc100b963204038021d4d8100c008753404028021d4c810019401d94d010018c01d94c81004008752604000000bf04021d490101c00765240406801d9488101800765120407c024c848101d00932100406c018c848101900632100405c014c850101500532120404c014c840101100432140403c010c848100d0043210040000002f0401d9408100800321060401800c841010040032102040000008f0400001fc1 0x40234087543804026f07654380401331fc0dcb8280401aa0dba8280401a80dba7280401fb0db96280401a40dba5280402260e875280402240d875280402220a875280401ec0dcb4280400eb0dca4280401780dba4280401eb0b964280401f8087542804023307654280401700dba7180401e30db961804016c0dba5180401ee0e875180401ec0d875180401ea0a875180401e8087541804022307654180401600dba3180401e208753180400ad0dca21804013a0dba2180401bc08752180401f707652180401fe0dc32180401fc0da32180401fa0a932180401f80a832180401f60a732180401f408732180401f20a632180401f007632180401ee0a532180401ec08532180401ea07532180401e806532180401e60a432180401e409432180401e208432180401e007432180401be06432180401bc05432180401740d875080401720a87508040170087540804016e087530804016c08752080401a707652080400e40dba10804016608751080401a107651080401a80a321080401a608321080401a407321080401a205321080401a004321080400f300fedc50400b200fdba40400b012000dcba60400ed00edc9304017500edb950400fa00dcb960400a800dba960401803f6e10100b0f400dcb840400860080f100dcb8204018032ea14101e00db98004070000027c100cb980040) (cond (Nat.blt j 3) 0x40324edc4109040060cb931090400b498431090402feedc21090406b2e48424100aca61884241009803fb2e201008f8c9c3f72e20100ad43f6ea20100c8c372ea201008c03fb66201008d43fb2620100528032ea44100323c0022670000000fc12a80dba9880402f60dcba780402f92f40dcb9680402a20fdba580402f00dcba580400c8fc02e614810088cbb0372e1601009e836ea160100ba0372dd601009d836e9d601008ec36e5d60100bd83fa1d60100bd03f61d60100bc83b61d60100bc07a43721d60100bb87c432e1d60100bb03ea1d60100ba836a1d60100ba02ea1d60100ac8372d9601006c437299601008f836e9960100ac436e59601002227009d46d837219601002226009c86f432e19601009c036a19601009b82ea1960100a80372e92010031ef00b98420401b327c0dcb84804022a0dba8480402780dcb7480402260dba7480402740dcb6480401730dca6480402200dba6480402730db964804026c0dcb5480401fa0dba54804027c0e8754804027a0d875480402780a875480402b30a765480400c6c402e60c81005d48f8372e0e01007b036ea0e01008e8372dce01007a036e9ce01008d8372d8e010079036e98e01008dc36e58e010078036e94e01004ec37214e01009803a1d4e01008f8361d4e01008f02a1d4e01009dc29d94e0100890372d0e01006c836e90e01 (cond (Nat.blt j 4) 0x1010ebb7258a410078d38bb6dd8a4100787b2dd8a41010d3b7254a41005c3b2e54a41005a72ea54a41010bbb7250a41012dbb6e50a41005a3f2e50a410059bb2e50a41004ff2ea50a41012bbb6d90a4100eeba6190a4100eecef261d90a41012a3fb6cca4100ff3b724ca4101293b6e4ca41004dbf2e4ca41004d3b2e4ca41004b72ea4ca41011f3b6d8ca4100eaceb261d8ca41004d3ae14ca4100fb3b710ca41004a32e50ca41005fbae10ca41004aa6150ca4100f93fb724641011b3fb6e4641003e7b2ea4641011a3b6e5064100ddcde261d9064100483ee1506410118bb6e4c64100edbb7248641010fbb6e48641003c3f2e48641003bbb2e486410039f2ea4864100d9cda261d8864100eabb71086410039b2e50864100d8a61d0864100e93fb724241010b3fb6e4241002fbfb2e4241002cffb2a4241002d7f2ea4241002cfb2ea424100de3b7254241002bf2ea5424100dd3b725024100ff3b6e50241002bbf2e50241002b3b2e5024100297aea502410028f2ea5024100fcbb6e4c241001ff2ea4c24100d93b724824100fb3b6e48241001fbf2e48241001f3b2e48241001d72ea4824100bd4bda61d8824100ce3b7108241001d32e50824100cd3b70c8241001c32e4c8241001a6ea4c824100baa61cc824100cb3b7244241001a3b2e44241001872ea4424100b84b8a61d84241 0x4b9a1dae46c100b921d2e46c100ac214ee46c1015f952e58681015f0cea0ee5868100aaa16d8c68100aa216e4868100a9a16d8868100a9216d086810179ca8a16cc868101795d6cc8681009c14ea5868101785d68c8681016fd528c8681013b53ba1da486c1013b21d2486c1009ca152486c1013a21ce486c1009ba14e486c1009b216508681016c49aa164c8681016bdd64c8681016b5964c8681016add24c8681016a551cc86810169d4dcc868101695518c86810168d094c8681012c49ba1dae42c100a82192e42c1008a886a58281012a218a502c1012aa1d2482c1015b8c9d94281015b085d9428100887fb2ea6410139bfb725a41009b1393fb71da41009b55b3fb6dda41009affb2dda41011e3fb25da41012f3fb72564101593fb6e5641012e3b7259641012dbfb725241014fbfb6e5241007c3fb2e524100797fb2a52410079ff2ea524100797b2ea5241014d3fb6d9241008cd4cbb6dd9241008c7b2dd9241010ffb61d9241010f47ebee1d9241010ef6a1d9241010e50ebe61d9241010dd0e3a61d9241006cf2ea552410148bfb6e4e41006d3fb2e4e41006b7b2ea4e41007f53f3b6dd8e41007efb2dd8e41010a7b61d8e41006abb2e54e410068f2ea50e410108d09261d90e410119bfb724a41013bbfb6e4a4100683fb2e4a41005d7fb2a4a41005dff2ea4a41005d7b2ea4a41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x403e6854b63b0406393f6876b43b0406243e285b973a0406b0a8b963a0406aea7b963a0406ac3ee87b963a0406aaa5b963a0406a83b885b963a0406a675b963a0406a442484b963a0406a254b963a0403e287b943a0403ae85b943a0403ac85b643a0405ff876a93b04037a87a963a04037885a963a04037675a963a04037474a963a04037254a963a0405f35f4876943b040636dc9ec2b0406bedb9ec2b04036bba9ec2b040630dc6e92b0406b8db6e92b0406b6db4e92b04062adc9e42b04053a83dca2a0405e783dba2a0405bf37a876c92b040360b93c92b040339ba9c42b0405b9374876c42b04033ab94c42b040338b93c42b0403a1863c42b0405b136e876b92b04036c874b92b04037e864b92b040336854b92b040366873b92b040378863b92b040330853b92b04037e843b92b04032c854b72b04032a854b62b040328853b62b040326853b42b0405f4a5b962a0405f232285b962a0405f075b962a0405eea4b962a0405ec74b962a0405ea54b962a0405e83a683b962a0402f685b942a0403a283b942a0403a083b642a040565876a92b040563876a42b0402be83a962a0402bc73a962a0402ba53a962a0402b843a962a04053953a876952b040537538876942b040536873942b0402bc853942b040532874932b0405f6537652a0405f4437652a0402aeb94c21b040529 (cond (Nat.blt j 7) 0x101daf61fe5ac101da549ae1fe5ac1012df73fa5a8101d9761fb1ac1014c1ea371fa5ac1014c41830db7e96b04052fcb7e96b04073dd87e96b04073b4f6c87e96b0407394f6b87e96b04077cdcec96a040060936fb25a8101cce1fb25a8101eb35fae5a8101cbea1f65ac101e8ea372da8101e869f72da8101dfdca61f72da81019f9c9e1f729a8101cadc961f6e9a8101c8e1f725a8101df2a36e5a8101dea9f6e5a8101de1bf61f6e5a81011e1bee1f6a5a8101dd1be6a1ee5ac101cf371f996c101dc2a2e5968101dba9ee5968101187727f92c1011cb2e7f92c1010f771bf92c101eebb6fe52c101cbb727b12c101edb6e7b12c10118eea7b12c101ecb6dbb12c101ec36d7b12c101ebb6dba52c101c8b73a5928101aee1db712c101cbe9f72d28101cb69772d28101cae1772d28101ae6176e928101addd76e928101abd1aa1db2d2c101ab51a21db252c1010a6ea7152c101aa519a1dae52c1019d10ca16e5d28101c829ee5928101bf91821ee5928101bf296e5928101be90aa16e5928101be1d6e59281019ee1daa52c100fda16a5928100fd1d6a59281019d59da1da552c1019ce1dbb0ec1019c61db70ec101b96a372ce8101b8e9772ce8101b861772ce81019be1f6e8e81019b6176e8e81019add76e8e81019a6136e8e8101984ff21db24ec1018fcff21dae4ec100fa2152e4ec1 0x11216ba33b4691bb6fa00ecb650599f18f90ac1ec6310904c16e16a43412628b61d9405670fd6b67765ac0ed72e062efb2d942410609802e5d4013354631b56f469d6d8c681625754b93b05c985d598079cbf4b39ce96310905d6d90e81ecb6419056105985890b03f98e508681753942b04e73b014dd9068170a0a5310805ce0b305f43e4d014e83c17edaa5fd1da55fc3814d9581ddcfd8ef0e982a1ba4f0618018439973a58f90ac14cc7366ea745ed51d886810a854180459c6a403a591416f93c793b2d902412d45d902810764218042a144201fe4210907a50842410ee2e8b3c942a04052e0e476b3ea37a07c3b06bd2c0258c9411dcf15c82cfb2d8ca41060c97b58a5f988f8c3fb2d90a41547620a046e02a15020113917be96432905bac05e86247e141ae851c82dc994dc8428117b2dc86411c8cc4d4b2800723703e05240ba5e56217be7335690aa1aa1a617e6e135adc2a14c6016aa543762b04c537642a054dd886812620a8543807b2d88241e962109044b48b7a5908641054210804037c6a93b60b05f77b4ec96329045ec5cc2a14c20167f537620a048e7b25882410149bb2ffa6c1013ff2ebfa6c100186eedbfc9b0404fbebafc9b040728edfcb8a040726dafcb8a040723edfc98a040722daecb8a0407b8edcf96b04006183b6fe5ac1014f12ff71fe5ac1014f72dfe5ac1)) (cond (Nat.blt j 9) 0x13cbfdf903ac18e00b26fe0648dcd819257ae064ed8d818a30dc965806a3725a81fe965090659790ac13b50a86218053808c9dc4910f3a9f725a810b20b13c36e50a011a00f6018b8187b4371e53d5952acd3e333716f0a7620804077e7e811db001d90d012781bedc9432904067f062cc2941874064902a1486017b67280098531051808ebfa58ca4107f2034251bd5f44a3073759421a040624061c429d90e010a20aa1381360fda758042a190e01dafe98a0528c00a10a02f4db9fe4b0405aa5b47bd7b15e15ae5f316400da872044cdaa8b00da857043f694e010fda548043f614e01283f614a010fd85180489c6d4fdc3e50b4dd41c9cd92942bc1be952e4ec113276907f23400cb645041ec2941cde881d81d4ba458c032e5041015fdec97a04a568c4e5da818f77818636646a06f2060f56a41a83f6dd60178cf08986d0dc92807c8181cc5d942901dc2a9f12e703d83d03fb216010fed858045ebb2d0ca4145d6d0c28175b431a047872cf90ac1cb3e92b0490e315b85c643a05013cfe9432905d6e50e8146469b0687750190e482c1643921b054affa48424127e771015cc4a5e896e03e5ce818e73818333c56e23634711e372206840182d634441d5cd99c07dccb4a85dc64a0617718e81ec6432904540066c060a41e01b5d4e442c1753b91b054dc077b5b10f2cb6e94b04184c56b (cond (Nat.blt j 10) 0x4182a16b2b913013101cadbdc2bd3b9ed4d7f513b2f4006432705ad1c98182c06484b9c02dd5141276754b63b0448018262ce13c36d743b92b041cc183f0a87438042be5908424136075b421a0429d08601234a7db64a042ff2d3a4ac1dbfe96a042f82fc39402aa4be53867742a0f6017bd5f4f0e538026a2686750085434053d44d801ac56212f00854360499406f96b263007d4bc2b60a7064b5100b643307b2d90e4100cb76505a906dd9b9df9bc19d83b4193242152f2a1654b93b05efdfcc4a7ad90ca41643b92b042c069165e45720b90ba0a5430804150c4201224631920b043fb696010a76318043618c601da7e96b0420638d9d81d580018ab1bc863a92b0589d2f402a6620006543605f91c4418a81b963e62585a643a051a94d92ebb2e9924123585a943a0614ea46c1853a92b046a14a0196a7fb062d198c36148601299c07864a92b0436190e01d8fcb6a0763fada81127b65e94b0428005712c3972eba52c1421a90b05cc800ea0aa200062bd98832fd4f936f537112fc025084c10601f87c3805d83a006b6660760062ac18ad691e4193b7ee64ca4b167161dafeb8a058b5e0ac085d1d1f65764bc18da0300c9c39429435754bb10536717f0a762180401f33310bb0be015c92e1e621940b05675b621a042eb2db90ac1017917b818370f006477706a23e00b062841931 0x14ad5bb17b7a800b973204025d4c415630a2061a8bb51d45b5ca8197533f768fcb6329045dc20689018b7061ac41220ec1c18610a22fa2058059c043527fae50a412be00193200b9752045a00214c9c1776060912956cc5cc18782e7062c818660e7a5b643a04ff01f01d5d6e48681072075160073078874e92b04aa01d403bb1b10791a733f0019e30c197209ac8999ffc1dc183f0fa33433232a6ed56e4fe1aa060dcfc806ba0678bfa594e4100a965205c9018e3fcba639056060e4183f0f632e01a9dac419b87a87a6060d819322612356ad062ecba6590587b77773fa73a652a047ecba52904029d4841061d0019480c1e965209046c2eb2596810019b0060b9e808e5a95df88b428c192a45dc1ce990a813f20638c36dd4e016e05395187f8061b1dd9cf14e9886811a4061fd4e884281543a92b07b2e886417a2754ba2b04ad06886840677066b8706698182e3fb148c402a1cd0106084ef00259484153b09ad94dd39c7a45cc013412a01be99e41920154bdad9d4ea4ac1003a19c4bdc188c8cd063f08adcf9ac19dc02a14c41ecba769054ad3cfb2e94e416b10757f772d061bc0258c9c10caa5d52a4ec114183301f81cb87e46ecba629045c9529886810149059590ea4ac1cbae96b05bfc072e2f70b24f12eb0648dee1ca907f813d00963230559836a55261b8091161001866)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x418a57a50f82700feda48044b03fb69e013c190032e48c12849c2950c6011bd1be6e4fec920905ca5d76e4e81436210a04290842010fed758059d6935d8a81d7ec96a0400669418ed0096431058cc1d2976e528139ae99a0c759210a040063a72590ca410648818b600a543406976e4e812476b50f60cb00fec95049f002f906f1ae3e90f4a5db43a048b43c92b049e403b248c100024841410f21a80f1017fc3cc6e09fd7f72d90ca41a5db64a0403403fb2cc15a957553952b5232232fd7346f92ad06199fd1ee1d992c41a073291b5fecb3290418a7062e4ce03b76a3a5ac11078cfdc593e590ca410e7ecbf96b05e9005a452672f4fe6f42a87ef753b92b0418ee533060a1d6e50a81664f94210905086e42c1ecbf94b04182601bf5bc9ba0b13f06207229074196526023c16c7292419225345a456c0a3cbae97b05cf01d4bfc187037b7bc7a027572a068d418e8061f97a4187a63a942a0402a59001065fc18ae060d9ea1cb83b469d275a920a05d6a48681062a83c59f45d01f0fa45b83b7193a4ac1d8fec6a0406f5064fdb81a00fecb605ba403b2e4411932327ad1c856a6ff366348d803fb21017246f66e3277065f418307f87a27300a84b13fb2f3dafec8a056f84b85f837712640b8084b4b999996b10e03cc68c3d818bd0018a20a70b200193977f00feb9504e22d6fa20182c (cond (Nat.blt j 13) 0x488c35d90e011cdadedc1a1fd1d6990e81cba642904182a33d069ac29c2a75fb2da81fec9429047a65c94b0470680ea664001a2a67f0fa0b80e4069ac19767fe2e900feda4046941ec3fa9d60133d3311eda7ec96a059d2d9324ac1234fec921905ce91a1d4e486c10a3431920b07fb0842410763108049b2d8f086c1a5db63a0407b406e3b50659909c2b02e01ec1fdab47065a818f27f206d2bd00cb933059f002e4c9410feda38045dc1b5975db94a041d81cc5cc1b81d48adddc1976071a3d762a05b980065801a0ebc1e6590c82412750b10688ccc8bf1df83fb6a20138186800a753104a007531504196c0639818e4005310204c90ba8bd2590c424166f1f8085431806e9724ec1371062f8a51a320a054690c28100a4312047f418e7062440064d1c3a306d067e0c9ddcc47b007e26a12e3f506a914bdd690868109ad83ec196d2dda00064c81ac19f6325771ba7c96b05eb59c828c7e82a058dd690c681725621cba432904588da835d8c60175a631a05e1c1835fb29a817e0fec93290699724ec101dc818f90658c1ec02ea48c11240b30fb06a7fa7f8cba632907b2be5ac11d3ba3c92b06e9324ac13ab3a90619151e2a43c92b04acb5fb292810d8743804643e00ae76bb25a810e8743805d7698e8143a3835d086013c035d910101da018fa007543404da123ba7c1ac18fd 0x4feea16e4ec12742b72b23784f04b6a5db73a05eaedcf24ac106b23e517320a056ecbd8076606ae694ee4ac1068892941b67761475066d01f0d07ad6ec94a041fa58f10ac100ec425069dbb12c13ed3e92ef07ec942109058ee50a81008074078180126061b0cdc3a8e84eb47d01b30241ab72ff0076430046f01869065ac19e31312676e44222ea1dcf13f94813f09acc894dd08681a8fed6a04be12a14901c019ab00c92130697590e81072d64ec2b0403fc06106ca401950c4106d0ef2f34a14a36e506b0819a62bb4ff06e7a7003c41c4406fc943109041b2977252817a2001b58ee4868106a4b0001a6a7fb1c02e5d58100ba953041ab5061801b20122069d0e8dfbc2801a2e060b0036dd48100a97500580bf5bb2366b93ff5cae438590a4068d018620a50db6438042881819f81844900064e036dd4601069bcdf81a297ea07b001a626eb0f00fc7eb13246b0097533045ffb658ca412c19b8064d01932069b0decd94de4dbcdc5f9c1afb6a54e416bc077b75c93b0418b00608b63b2de810693c98c1bae9b252c1064a9a9ce9dd8402a54481519420a04a898ca502c1fec420904197006aba3c42b050900068d84981aee0e40f022614aa54d9086813e03bc6a277828db01a720ae0b0070316420a049fe975d8e811af2f20609cdb8fb1ee9a98027706ba86d43803b1aac1d90c601)) (cond (Nat.blt j 15) 0x116606cad3e06b4187c23106c56a3c4910061e85dd0b81bcb8819393e6070195f81c42a1cc601062d1cee48681754b92b0470a85428040062901a781c806ef41b264f322c5650689819c3fc187506a2bb429064d019e217c16157b18c0690f006ae85c41a7066933d4a34e7068d801d0c84111890d841b145d082810f60b407a1be7f3ed6420905180a900069d018a017813d577a5d863a0470644e2068c45ad1985c05bd1f81b214ee22756000dca520694f24ac1068841803e0187ba75b93b04186d421062e8e942f82fc680186fa5dc93a0403b724411682b33b706106ecc19fc0602b1066e03982941a662f6114c4700fbb63b2da81062b8006be46cc1bc1ba6060f83985915913987d81aad52cd64e92b050d49e5f9c9ed7e49e0cd15751940b0406ef1ff643c92b0439c88e977192810bf5f7525061f8cc2dcf18ac168006dfc18370bf4af0a80618fb6484241a53d92b0419f053b06bc12f47b40365894100d9325045c00324c8410b1dc921090418403724d810b200ec32507697b0ec10bc3b6a85d93b0418f60819f813246313d1313af01299d5370ec12fd1272fc129c962109040060ec1aac061c9dc41ae43419e4068b81b7376d4a1067812c4c941b7100b9754041afe00b96500418a217a061b02a5d4601067bd717b44900c93250403258941b63c92b042dc2802a0182d12a (cond (Nat.blt j 16) 0x187a654a0419a079a7c18a50018ef069cd4d092c1b7e57447a06399f901c2806006fd55070b81a6326c7a806ea81b6d5c19230fa6b4068c51d9d81da8d941a2f52006addd9018e0061c81c3406a95dc0ec9406a9c1a350da5418053edd524cac1601a021508601068a92f448946908281519320a06e930cac1fec3209040069ad5e00190c8c17e53204e10018f3069a54a9d470065ec1bbb6b43a44ea4e221ed11b01b727b606484fb86b819297b83f42b106de03b69d601469527062d45c81932061ec1a7c069eb25950e417641ae0a7641806975d9281416320a04295042010018ec591a41a2252356f49a85a8da9c1c23069d0e8818f40a8741805cf8183e6303a0062600069801be20065323041bfa068b55b01b6306dd81b6a00da851041b3846553f06d94193a062c53b72e9d8e417ae738066ec193d348a002a5d001069c2e970cac16a0cba543904186b00a854104029d504106e9019fa087410805054c8281001aab062dc18b1681b391746d5d81bf00688cf06fa81a350a9621804ae1c9d5853d53cc1e849402e4c9c100c9327041be30094323059c036e4860106fc41a62060b5cb4dbc306ced0dc18a3134ba5c92b0419ad1fa0018b800ba85204db50d019ed064fd8e0d9c18bb3680054102052b5295d064c2c1642930b0436dd06012add30cac10018a9069f4c341a2b 0x1072ed240f00a96420436a59201067d4036a55c1281b75067881be80c372592012bb1f106d063b819ed06e0bf06f075070001cc196806dcc1978066b81917c57bd78c1af006ba01afa005320305d91950c82416f2e9942410a9654805ac965209041a3b43a652a04006c5418f0072bc19bb064e19c93b019f706694ffd5a11b3e5884241065c91dc006706a063d96981c2f087421804036951010da4218043b6952013a7067ac1ca706f84e51354014c40410da51080545436d4c20100ba537042064b938819ed065ecfa9188196946e01e0610729150092101072e8c8241ecba51906e97246c100a6323041aa90648bfb24424100da634047a4064018c80c1062f108469c010c80c10678819e04b74ab0648c6fb2e90824100a6430041a2201150dd419b9063800190c88106ae802590d41f96320907258c8241632950b042063ed2bc19ba065a0edd0bc193643b00b34024c80c1071c01b2d061d72e94424127306684036a540184a763a0469c1a390668c029d4441069811f51fc037254c10628ae9b256c107274a652a04796521090401018f92a7069cc02a58d010027f00018f6070bc1a7a06706ff1c070d41a6a273401c3b06ab1277706ec41ba56cee41b744a157b0da52180402590841063adeddeb5c7e9065e01928743fdaf5ae41a36473527cba6539072e990e4111b8402995001))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x127d00a65420553550e98ac1ca5432904d80dc32e98864100ba625040329d54100ba921041971066d550d886c1546210a0418676773adfeca629048c0210c42013763b29e81359620003a41a7253d2702559529c1bb206dc0d9419af23f258ca4100c96330468258f086c14e0fec632904d8c8a4e993e769bb0ac14e13698e81003892801bab33e066a01b69069ad4d89a55298c681069a01b7476b5375272aa3f54fd1505f726a27b00dc92504e8019a054a310a06e8f086c10019b3069994c54e41c26063e418f7060d4eba6c92b05486a42c133906c881c5887242c1ed7f96b052fdd7718a810ed75480400b30b50b6066b019620659083fb54a763a058e5cfe950c8241066cfa58c82410a407506ce88c17a41a6a066f0cb81a3c52f4ef5e30fed848041b27063b9ccaa42c100ba9030400ac0669019a30af064ed7ac1c74073c01cf20da5428041a57073a81ce875421090595084241b54210907150842417700054211041967068d01a320a97548041a35681a2b97532090428f2d484241008743605494b95bc41afa065c451844f9a63b52b05dd950064325041bcb941a70068e8720928b001976072f1bb82a5d0e019742109041a2da64210905085942c1067f4f48b801a6b068d6eb195281ba7c54b07fb1942410da74280769fb1ac1001d4196d44ee419fd064916d01c3d06c (cond (Nat.blt j 19) 0x4f0a9653804016f073b57b8036e55410785efa9da54a05f5e4071c01a7506bd438db0054321041a802a14cc10758c1be30da5318044a01937641d320b800a7546046a8029d4cc13ab4c906c89cea54a811cb0874318041fdd0e98ac174a653a054c5882c1cba6209040584f81bad067001969ee55281c954329040068d41bb577a3a21f90730f20da6548043c90c5482c1087310805ce99468173a621a06597086c107727e00021d0c014325d0ca41004cc4d9d0f106aec1c36068ec1920854a93b041cfa06aa82801d6f0094322041bfd06eec3b002a50d416a34f1641abc5b15af5a700da95504ae612a54e810095327054401aa916e381b79131cba652904dc85ea12994e81067d030670681e7194a01a95881f4806c245c85c4b974c21b041a89c401293735a2063b819a62a2653920b043694c201004a55f4ac16959e539c1893ec78948f63b25e8107784da53a041972e94ca4116a16974a631a05d29886817c1849a00183f43f83fc019484c13691bb032e9d4a41ba7c95b041b66c9521090400fd06ff41a6a071c01a260da754804dd09e429019e2598003e03ec1ba266b4b906f901bfb069a01c6e06394dd81a24278106d12b800fa06fe81a67071b59f92e040688c029d5081276cba7629052ad3846c41be1003d03dc4dc1af267b06384dc81baa06a815cd5ad5a402e99541 0x41e2b599905c98d98e81ce606bac1e41dbb070ec1b33074e41b3b42d36363c9654329041b7c06cf899c6f8cd888c6fd09509cebbfa594a41620088bc90b90fa0b7003694820183da52a072d948241f965209043fb60e010db65480579401b9072f01ae1066982a01da1cba5219048990d4842812fb087430805d0e486c1006d02f85c82881b3c12a0690b21d8d403b6a54116262a072d81abb069076ac1c2b066802881d7b06c8c1d291cff4ccd8b01b6d06cbc8e06bcc9c6c0fd8fe06c86dc8872e94824100ec92504db82a4be01bae97086c106b170076651920b041d81dc0072c41afe074901b7606ce819d5e81aba0ba001c7f072c01ab50b706cd448c1ec1882ac18c1da5070941905ac5a41afd0748c03729581074a98b58ad88c1f9f781b280b8578081b0b48006a8c1cae06bec1d2106c9d0981a74cba7609042a548201441b79a4b952a0459448048bd5084241421760b044ec4b44c04f003719541130127ec6f54b0437190a01001a790fe072941af2073e0ff41a6b0a50aa12d11138bfec960905e91486582c11a4001a77fec952904290a06fa81be82e5d718ac137fb1886411310b2001a72069cc3dc1c7e06bac1cf13f60699029c1af30da431805eed0ea54a81130fec962904032588c123307a56507f84a753a044876bb25e810aefec652907fb18824100c97550403259441)) (cond (Nat.blt j 21) 0x42f41982e18c19a93dd6841e46fa0f69ca8185da74a04369d0e01cba7219042150c201437210a040076bc1bf40d85438057e128dca1ff01b375fe3abc96421904006dbdaa32595064106fc0ea12801b3401fc81a34068d81a386a606ced8a13ad8b81b636aa060f81af6068e8006bf41cec060d41bf806fe9f062d418b9544062297d456ad06cc81af5132001afc0054316041e3906fd81bf8116e9fbc1ae9062cc18b74d952486c11d7c802a5d4816a906cb81af112e00018840c10096211041aba0096103041ae354a761a04306efc1aff060f01ab62b9754a91b04df01b2802e95042411c010840c100542120401508581007e4806be01ae5679075f41ba406cc87117896b01e3307280015085017685b6397981aba636a54b92b049b54e06c81afe4225fb063d40074ec506b899d81d7a06e84406cbdef81ab806299d52486c100a8542050a46bc1afb5f8065f00076f81cbc067ad6f16d41a25127007bc1cf2066f01b3f06cb41af70be075941db70f906ddc5946b42f42903b43a41899c19b838428dd701cb57fe341e460688819fc06098b5bbfc9621907b25886415ea06b801c85e18903d53416070dd7a75b92b05706da1d0ea4ac1007a81ced06e801cb083a952a05fe01af1066d82e01db106ce41d3f009621304025484c1539210a041d8842013c3c5006d85d2a54e81001ca9 (cond (Nat.blt j 22) 0x1575cbaf94b041ca5015b3f2d90a4156c320001d6606ff1bcd9fd2067dd1d1aad8cd1c818675b4009e4206fece2a2077b47981be50749d44419b66aa5b1471001b74075dc1b7c27627927835bd41df91c1baa06fe81c36071c8c076c0b53a0eda51804036ea0016e167567900ba857041dfc068f06bcaa1ec96814e070c2b296e4868157206bcc18b7463068a56b1d94027406dbc9c4521bc01df40d85418041ba4534671068e5ebc1d20076a856bd077e4a946070c19d46b15f41bf4071b01b3506a57057322906b859fdd8e9f6e528106fa429d90a014fa4fc4fb4fe060ec027006dac1da76ec06e8403b6a1016b9077d4a840372e441070ad4bd9c069d5e06073f41b79074d50c87065001de8075070f019d5501e7f0638c198194190806db01b6606ce6952e46c1ba7541905bac1def06e918dc1a6f17b6bee2c1069989f03b694e016e353a762a04043a52866b001b8d07784e062f1f79d074a41c37301a68060079e01c350759b2e950641069d41bf806da81c24394c9a069bd76b9cba6419060e990a81201b6c754a92b04191d912dd8c81af8073dfe5908641642910b059b94e9082810854208056832e908641723001916079b81c2d0065413041a3d0da5438041db50db54380418af491069a41cfc401d3906fb20e9d8a81341a62281c418640709c01d504c14afcba741904ecc1afc 0x1072b01e6906fc81c2a071a01ca4077f01d220749018d3992942841c3207081d9c1bec06ecc1ab11b3075d132650d76428059f9ac01efa076b41d635b45af28585a942a05a80ec1386e9ba52c107094ffd1981b24ecaf94b056e41ce801cf81ca707afc1cf9079881bed072ec1b34067c1dd9788da519003fb1141fec432905567aa65c43b049ba6e42b041bff01c941ba906f89ce41cf4078f41cb6543faea2013e6cba640904e999c97990feb940907ae7f12c15b9fc421090616988681ba6c42b0402b22b473506ee81ba1069fc6841e374734a84b4075901ef306f901c7a073b01e350096423041a6c38e8cfa4fa8ed5184fb4fd32d908241cb6421904406b881a3006cd0fd196484281433155f15e8fd0fa4fd81c6c2698f086c1060f0fd0072f06dec1bb4854a92b055f4967e57e37e3280d85318043614420157585a921a04f8cdf7f2484241d7eba6a04fb5a96d93b0ac157a00a90a9c1d3472706dcc1e294654a6071b01ea4072f91f91b508d0901ab7070801bb05270ba4fc070981c24434075b90b90be1d2a4ac153106da10d10850e0f9d0c10c81c7343100a89c841bb6071a81ca4070981d706a3069adf841d322c1bf006ef9c941b71fcba76904197a0689019b406eb5d6a50a814f8075a81d20158ed5c8247a7fb1c06a00688b2ebe5ac1ed8f96b041bff570520001ae147b))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x57a92ac21504201073d01c3e076c8019040c1065c12c7f2584241fc962090419b8431620b04214c42010051149807fe4664386f8fc94329041daa0628c04635f5070d41da94a96f664007084caddeddfc1e744b12dccc9cde852a01aa3068cc1ca4070d09c0fad0d44f9681d76d8e814610ed7438041df00ed7518056b97956cdd698868187db64a05886e42c12bd74db62a04006fe53773777079b01bef541a2d7f351bf41a7d067fc1df60b7074f81efa075915b41d783797ff1cd33fb650a4100fc96305ca49a5ddc3b5d4e0100dc943041a7742956875db64a050f80071a81e7006fa42c41d38072d0029d4c01cba7549042cc369d4e01feda769040075b5db1cea50a810dabd583f2508641420001d6a064bdda7f2590a41f964209042cdda4c55082816e2069a86d8aa08dc6e002ee06f9c1dbc06ef419e7070f81e640c19fb7e100ba943041a6a47606ad02901e70073bc1cb5070841f9bb9fa8182c06d075f41bf906e565076dc1d6d0726a8062f01bd39c1d0186801dac1c20077241a2f0dbb7b6be62c10709ddb9fb01bba067f802ed1c1aab006432005da01d2307bd01d7b07ca81cb1079b01e6e06fdc1c2f073953ad2a82981c2576c7ea06fc41bb806a901b60679064b996508281659421a04dc41db17d7a940d76218075dbb12c11cfd8181300b901b81bc1edd8c1e67075 (cond (Nat.blt j 25) 0x4e901af606a99dd81964065b8186c0631277fc061d1b841d63078a461c369d8e016783af00a764405ac44a802590541636570178073d01ebaedaf97b044c10f81e3f6230ef6255c196207afc85257766217a4073bc03772b00a40638dd841df400dd81cab071e4dcc4a8df82a01b3a74485aec1e237f6072bc186e06a801db100ba877069d6e52c1061901aee065981bb02002a18d010779019a311ab02a190a0162f569073b41eaf77a0a512a3a443867c620078e41aea5fd457fc1eb90ed863804193b76f4fe77d5fa073a000738c1ca9074dc1e3b00b864104193b068e5c9dce55a01e36773255ad5b0e84b7fd7bd372dbe52c1071fddb00071c0da8484dd41fc1b31503e1ac81dfa7ed072981865069dc183d06b9ffb6a1a416727b800da8630448c3b694a0106b881b6406e910c296e50a81078c085a06af4a9b64c90b05c8085d90281563b42c91b042a1c860100f964505fca1f6d0a810e4071d00362064e01c7b064a97a17fd4e4fad7b5da838dda2a3719281071c83b610e010a84318042a10860166136d8a815e7cb62109050dd8868100cdc1c3033a06c73406bf802ea4cc10ed361075d01ca6070941eac081de6062f56d09c81c624b6001c2e070b560687ac072941eab070901c3d06a06988182806ac92f9cc81b740ec360075cd694b282a5906010a96438041836060b81838 0x419254a125a07fb41e2007a81e67a5b80eb07ac12907137da9ec4b0403b7705c41d2207ca99e16d81e340648cbc4bcccfc1e7e77547047f1d8301cf0060dc1ca30e92e0cba76490401d8848176d0da7218051fffb108641a7b942a04186400ec418fd585ac1cea060c41c7d072d81cfc07c919c96c05941dec062c418b366513f07d072e801d50cc152d30ba8e84bb0ce21769ce81372e9cca41417320a0403a907288eac1b6a078a418f8078ac1e73445981ce5060b01c78073dc1eff66d0be06dc01d05801de7637114a41cb5627081de31264bc4a8001ca1071ccea0eac2f41b6f07313f07799016507390182b071dc1cf607bf83528072d18981e3807ad81e7263606da41e7e078a018f74b1078a81e2c072c1ffc18214e300fdc93041fd3c9db52b5f994981a326f5121533062f003a6071fc1b6707898e163073881829071d41cae073d01efc66a5a80bb06db41c44f41de400c964307fb190a4132f19fed2fd9c15b41e34078c09cd8881cc1cb0c964109072e9d0e41007641204369d060100dfce88e872590824100c9645041dfd063b258f24ac1079998a84139072e1ffc1ca4071adcf4e841b3766a06cf41dfe073a81ef266057e0b106d8c1e76133076e81f2107bfc1db6072b94f44b418bb0f946e4b44b5063dd4b250f086c10f04e2da9ec2b04037937c071fcdec2b81b60130)) (cond (Nat.blt j 27) 0x1455a81cf640010841412c49c24fa545a92dd7a13d81d2d0618149c1f6e5aa56e070b04a9b881df100fac1e686c180a126381c06941d24061ac1cb7074d81f3e3d5a01cf4073c19c5ad04801e6a07ac81fff6ac5ea0fd07b887069cd3e818fd063fdae56a56ac03fb24c10fb6a50241070d44942f17941da42d5ac1c291276bf077b803e806d079946881d21061a01cb4074cc1f3b315941cf1101a704f7063e9ccc19345e761d1c48c1e67063f16996a16c5bf01824079dc19a65ec5297a607abdd6a502816e706bd43855a44ca98f24ac10768403e506a17f073f81865072c41ff93e6ba5c42b041df7074bc1f37215841eef073a41e6151966a6ad064c01e2b5b707a841dfb4e7060e0183ab75c42b053b53b01c2d72e4f0063d54e93c803e2141e3f4970f7064b81e3d06717c073ec1862072b97843d018b2061d01c2e1234efba5c43b041df43c2079f81df853806bed3c1cb018f300f801956fc3c818b0061c83381e3d064b1df81ea7070b1b801b72068883e05e81cf9062f81aee061801cac074ac1f33114f41ce9078fc1a680ba4ef12b063d01d7b57ea63c42b0558403be081e3b393664078f418c5e01cf74e24ba00ef41cb2078e8d483c81929078f81896f03bc1eb42ac4a51c1ce64bd15dd418ad06dbc186f6f20fe4eb079ea59710ec1516420a042a59460100ee43073881e36 (cond (Nat.blt j 28) 0x1074905801bf20f600a9530042c879c1d66062b41cf96d6d1bb98b01f247a353a921a04990fe01cae0b0570077e5906482c1ba4c21b054e904281001cfe42542813a07bec6f01e63064a829908601ed96429042ac7801d7107de4029d90c100da755041f2d06fa03b19fd8074f418a4073c02821679066914ec1c3456c5a052700713507be8bc948d70a81bd074f018a3073bc1c37099e1ec01c336fc006d81e3d13407be4bc548a5d5086410a61bb074e818a1073b449c1db80648d8810a41ffa07fe01eb6077981de4079d818770619d9a8037251416ab1e07efba5c94b041ee2060b4183b076f9d849899ac19b7ba2c91b04f906fc78478018e41e200b442886dc1d36061f41ce95fc53552700ba64504406a1e000ec94505d4e90ac1061801dbd001ced1ad078d8019508c107d1b2074c41878073901e330fe076bc02a5cc8112907bb8b993dcb5f6005421005eb81e3d0639801d4c84106e9c18a7068e5e89ce5086815222b8078d448c0073a41ce83f03f31c1e06b41d2c061cc1cbf074f81f6612506edc2ec1eea2e21a7078b81e3000ba765041dad075c41d33061981cfb00a963004dec02a59401654a93b041e26076d13bc1fec66477cc965329041bfe56a6e74f24ea00fb41c869c1d26061b41cb9073c81d3807d81ab97b03fc1ee41a1078a8282107ad01e6a078d1d0626736b6 0x41e3153a742a041ff1427620a0401d080c106aacb9f2e9c82412f507cc4be4fd818a223a2b1005203c889c1da6063b41d39076e01fe072e66c22147500a7532045cc1e2b3f4ba5c64b0439403b191410640b8003b888c1db407ef01da2063a41d35101d720b407707d72a66800a7640056801820060c82d85bf69fb12c10118c1d3c4660eb220075fc18e6074c81d17b41e9c9d9945e01c2a12e07cf47e81ea116c6e1065a01dfd07bcd20e762c00c9427050c41e32195f41b42cc8a42bb69bb12c1ba6ec4b041a81a790a0e81e2807ae363ae9e8116c2a552d07c949ee0f698a81370010f41d361f4079ec1962172070904a1aec1eed6260e51fa075e418e0074b05981df772163f07cdd1a0a5770a64318041eb407bd01ea06a80bf2060e30f2e950a41077f5044007ac9a982f48c4182d16c5a1321964c21b05ce990681007e5cea486811682fd010d41d2e1ec079cc193a0bd1f2075c418b8074904f81def16a06ff0481acc1ee55fe87a643a041eac6a00b722b069c55b81e780da643805bdd8d41c665281f5060985955e93bcbe8dccbf00432074ad207cf87a41e70064dc59c1bf90fd6b00ba1ef075b818b5074858a10f5900a96410520a9421804c07ba01e74077e19f40150c481062a01be252dd7252c1077c14e94e90868153a641a05de82070fc1c371ee5b9439063d4042e42b))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x162ffec654904032594c10a96528046079b81943b3fb1902412ed4af527640a05485902c183a752a041f6e004bc9901de3064a81d76077d41ffd07edd89ddafb69d92410a60c2f5e06b94187333000c64210404a7075f02ec4b09841de00649c1d73076b01df207fe9da1a98282223b152bc1881db06243b00f26c18714c242f3e31213e1120741a25067e45c819a7079985cd7f01ae33ccb9580cc81872177178012952061076bc4ac9801dbf064981d720ba68c0f9077c41ff90f1061c1e62323a4ae0c727457509398197e07ccd9b004a44a512a23f076f81925060076b81d71077c01ff86227590b90f0061bd12c3e0369cc601149c95cceb41da96a307ffc8e036d50601079881abf32a1ee9fb1ac13be3243bc964c63b0459c19f3066857d80075b01da50fc065d32e9d0a4107ca03fd5bd994c5d0828176716f011e91f04888dc1db6063f41d69077a01ff0601da65fa1af071849ad5b02065dc19b966307ca80075c49a83e82c01e3b06ae085c1da5121236076d418fc075a100075323043b81de607fb8e917e02a48bd28c8a459f63ae968100421020505d882813e753133484da73a044f402a5898107bf57adb8c00a90fa22f077801fe8076b818f5075850075f83809060fcba72e9d864137d5f1075e5cd59cc8a11f01eaf0a2c1509d86c12670054315041972065a81966265235 (cond (Nat.blt j 31) 0x560689697718e81062d81de407efc1f7500cb6360403258841065d96dc032d88c16ad53a07cb81bef063ee9771ce814aa4e473c621a041b71567062b01ae35b700307f855c0008286e005d4200aa41e3a078a02862065bc1dbb123069501eae06cac2077e1d66c068376001fbd4c1ead1732a80789c196e076e81a01aac0fc2391227af6ed2a207ca419f0681f2f07ac438ca188064d1adc577906194371086010beda4e92b0403729181005bca901e23065a81db60640f82350fe581eaf6bd641ff373427e07c94f07aa4653a642a053b75c64b057c4cac1eab067aa59310ac1064b41f7c6e607ea9ccc1a7d069fc3a8032908414ac2a82a7005a89fc1dfe065941db17c3cc8c0a07a903e5107c99cc01eaa07dea94f10ac13f506c809e01f212c02994c8100cba6305e8db847d01fb95ec27ffeca64904c536410a04fdd4ea50a81322074cc4a1efffb10424107e85ca81a76ba2c41b040161276077d4193c077843c01da8583a889e14e98ac10a2c01f3026f07be32e9952416b94e207bd4032e94c106f0bb0f6feca54904031908c100c9423052dc41bc753a62b041e6c079e86fc1aefa73c42b05bd81d283eb3b37b42f707ddcbd000839c4e09b41dec064cc1d7f077f82826076f06e83f8187d001da7304dc9b01deb064c81d7e079941dfd0a095dcdac49992e81eef07efc2bca43a 0x6e9f192c13ee13000da7540419e70a50a4bc1eb8a64c42b0402a5918100a9756053f803fb1941fec610906e97186c1382a5d4e01201dc58029aeb1086817fe754962b042ec037251010a0a818cf071d40294408100dc744046d3f9944241067b804ee493c53bd3801f76975c64b04fccf9fb27d92c1421960b041c34bac942a041fac0028ab07607706e901f330b00fc0bf06c07f841b260075325051753b62b05d4e58ac1521760b06eb1d5281daec75a058f6eb25d6810a95218041927070f82e550e01daec95a0655318ac10603b3f64210906571d0a81ec7f64b04007ca81e3206807ea82c1d07ec81af70a2ec1efe07b881e7000a8736042933753c42b041fa600b8321041b607ceedbb01b28653b92b05cb41ef4063ec1926079c01e3a063fad9310ac1b73c42b04d730724064d5b9d9f06063fc19690659e936dce8107ecc18f9063f01a2a854c42b05ee945ffa5dc74a04031d08c1002941fed33a3418f1a3dc62a0418f7065b41a252eb063e819350658e8f71ca81a3db72a04031d0841b72c91b054dd082814ec2e7001e2007e2c1fa041af41af906b941bff073940371d5010a3c41f6f00c43200418ec0dc54380418ee00c54230419fb14310842012e0064a0192c85db64a0418fd0ed8538040392cdea019250a5421805bb804f82ca077d8c4fb00c6325041abe06992e9718ec1)) (cond (Nat.blt j 33) 0x419af00a853405d4ed0ac10fb0a0ac1ee1079d01be6062e8287b065fc2cadcb106c1016e01b2406ed819760a1fc18b8016dc3a01b7759f068c4183d06894e00b6430041fa100cb423041aa507884712d725073cc207df029397b40699cbd4fb819a0065bc197d06c841bb367d0a0c018bf5fa06da4007aa56d01f7b07fb429380076420046070cda8d7e4196c065edc9945d8828106bf81af4731940b04025880c16bd624078b19d01ba000380e5c1b6f0c19670064212041a7e062ac1cb8068a005aa5ad0be30183307ad81b7118507dd029aa0c18e4069f41cb707bc1dd428280778d94e50ac1016ac2f0a060c530689419f9072d6d8f10ac1069e819740a09c282506c89bc41cbe0028fa068a5c981e75016a01e7d072902a590a0166f22807d901af306bbc3c81cb106684282407ff01bb7069ddcee50a81fc964090725bd52c10a19c196e07ce4fedfb81fb11e2fc96549041fea0f50f8002cc28a0079d81e770b20a4e01ee1281eab0fb0ec2cc0a807ff4806c0a3cc1a22067f0cb01f35079b9bfcfd8032e9d4142806ee4286419bc41c7d065ec1c7914fe54901a02a5d0a01fc965090725fd92c15300604f3701fa97e80b7005ac2c43a0f002b55f02b01e70079c43d41ea50a200a75360419428ec067ec1e676f842266306bac282206ee41f685e107cb81bb30a0f8de5fcc1e610e5 (cond (Nat.blt j 34) 0x438429ec0a1a8d0a5dc1a65069c41ebf07ea029b4db9f54b0438c19ac081c2c070b828b707ead1acbe81fff017c049048848cf242979069cc1ebf23028283a0a89c2fc18332c2975069bc1aa52029b4077cc025904c10764108044d01bb500b9435042875078f01bb20a29c1a6407e8d09818f02c28b306998183783a942a041df7241abd543c92b060e994a8107ef84d000fd0fb0fc200329d4410a5c41a6b07adc8a0029d48c10a0c429fe0b60a784283f0a2840369d4410a5ac1a3d06994297d0a6c81aed06ae48d01aa7130074b41e35077a41fa00708d280182b529410a0539d94a502c107a84182e962c41b0405e25e506e941ba906eac190186b5df91ee030a4e0293607eb818e2063f0297507cc09cc1fac0779c1cfb06ad41aaf067a4283606e9d173006fc42070acc065c819b807bb01ef0126069dc1e311280639428a6066a82f4d003d428ab0a0fc18e47ac078c000f45e355f88188be00310c94106a18197a0c19ac0a2a4283f0a0f41b2ea5dc43a05899aa4297d063acc841b75065ec00f107ad028be07ad5f10197849efda06807ba41fa706f06981836a07dcc8e7fb25924172f567468132439975c42b0428251340a2844cd0d44c01feb12f12e003b96f5c0618c1941a2b50807ea09068dcf076fc1cf306ab44d69db712c1078a1cb1c9c1cfa0a5801fa30a6e46142839 0x5ca4007cd1fc4007cb9ef8007cb078806337a0018d402d8c941018cc19f1018c80218c941018b40250c9c1018b8d8c062c007631204013c13a07c844ec19c18429b106aac1ef72680620a1c82a3f0f7061ac28280a388282000a8521042a290620a6b01a7a069f81fbd58ced24028ed12b087210805b205d1ba08ac2841870069be0e950a810a0ddfc65950864100a72110490698846206ad9710ac1467652910b051a17a81a2c22746706ef001321340a3c81ef91337c29a906a8c1f7807bbc1fb63ccd090a399516e2256640a7a0b00c942105b841e8292f00dca760590a68c1a7536c0a3a81f7a4ba0dc7438043d021d08201548f160a1982a330eb060fc1ffc06995fa3fa588641068e9ca0ef01a74079901d20642950b051801ab983dc42a04012c12a07bc44ac732c0d74429a1069ec1ee72384828620a8bc39c29f20a1c130a5f41a6f6b4621950b041c81a70061841fb1079817d97d0183c0028f712a12912854f0a5fc1a7907b948d900a1802a2d0e50a7c0286e060e510a5ec1a7507eb0e8c29ad070c41c330a2f01fb02ff4f9069fc1c51b4282400965230595254ac1073f43dc1ed5f11bd1b95f8257a576079767067c400a3d04984941eeb48c0a5f01a7607b888ccd0a0f42a2a0e2060d8e8029aa07006f26f76647057e00498494490a44b0a5ec1a7507b848c8c0a0f02a29)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1073a03f9584dd02c4680307ab16bcdd46b0a855fc4cc01630aab41ba707fcc1bc4f8296e0fd6260739d580dcc2c03802b3b1f30abf8297c0e6065a428be42d62717fba7c42b0429310095425041ea95ac37200a9544046a09f55ec4bc0233621008cdd9c02327ad008c5ee802307e401bf5fb006fa6fd0619406fc062c0022c1e0008ac6ec022adaec65a0402271b900898193d0089b697b12c100891fb00223062d40222a5db74a0402200638401fe2f0007f4a8c01fd062d001fca5d873a0401fa060c001f976501b9a935d8e81007d9ee001f4060e801f31eb007c8c8801f10689806bf62c007c3697b0ac1007b5ca006bc77c01aee58f14ac1007a4bd806b8072a801e752501ad551d8c68100793b2e95241007889d406ae060d006ad079c806ac079cc06ab079d006aa079dc06ac5e801aac1e7701aa8183101aa5ebc06a85e101a9c1a79006d968401b54eb006d13c006a3674001f765fb001f76633001f7412f001f7452d001f725fe001f72368001f710f6001f700a96318040678064ec007db5af8007db02a590201001f6a0a962080406727b8001f3a2e9001f6c42400296e3fa00293e06f005f8032e9541005f4036a1581005ec3c8017a0a1005dc1f8017700ba7560400a6a9d88017500da65404007cdc02a59581001f36371001fb200b854104007cc499c063b00a7634040639 (cond (Nat.blt j 37) 0x42b51b429ed63f0a0981b3a0649829a7062c018771770a684288c9000a8fc3c03d02abf06eec28f67f844c06bddff828b80ac98207ae41b391280b842e4b646c3270738438d88d7dd0bc00a4b42a3e0ef0f30aaf81bb20a2dc1bba0a3d500ac95bd8029d08c16eb0a5e0a3028660b4064f018ad0d7d41cbf0a36771c2c8197f5f706563c0a6905d01fc18a1678654c21b058e02f1dfcdbde8000a8ec3b018ab064e83c02abb06ebd7f05ba6c52b06e9314ac143a621a042925002a370e80629c19360ec0aadc1bab06ed58a57d029f05eefec5209076a7b16c10030a8d03943a42ab406ea01aec061b03b8283d0a2b42ac1bb00a89c286f0a80acac1c7c07f901d242fe873dc2b057a42ac1ead07fcc2b9766e0c19ae62f10296e776777002a320e30e70aac81ba606ba8186a0ec0a0ec28ab0a906eb82a250a1b429829a70aca41c7a2fc077d0ae02a82ac2b02c02b6806cb028220a5e418a2585a41d001d50c41066b01875874a93b04296b66b77462c773004ec4210904019084c106efc2c83b8eb9fe03f90dc1ca10a6880073b05a02ab20e40e506eb02aae07fe01ba00744771630a5cc2b601f80ac8c29a112256500a621204296e266149c97a02af60a4e02af222b06fe440a48828e200a7421050d1785b89086542c107dc401640aab81ba807fd03802aaa06df0226f0a4d48a01bf6 0x16660a7858c6542c100a63120400740a4d82a7f1301340abfdc741bf50f00bc063c02b760a7d019bf0a9c02a81bf307200c421505087242c15a2070b40325048107ed8025040c10ae0629418eb76173a542a0419e3542c91b04015084c16ed6f7774002a7712812c0abdc292e13b51506fb43a02d018e80adb83aeeb258e810a6d402a4c4813c2aa21270a3b81cf71760aa8036dd0e0107f009653704287c06f9c1bef0a3a01b2b77507c8c299ed130ace0296272b5bb62b00954350486360c1e7607ba9d2e54a810b506f0c00a49c2a701211250abc0d381be60e10ad063842b670a79419b007b06380512f066c98d589ddb01efa73a521a06eb2552810b20b00a4ec1fe8062c96f42e10e9442810029230a9b03f44842aec24a06f882f42a418bd0ad8c29e106f81d99607ec931736320028e43c29220a9ac3f04802aeb20906f842f02a018bc0ad8829e00760a1d01bbf0bf62e0e81a20a6c81a5d9dd3254a81066b01fb0079b14431950b05100a943004293501c06f8c1c37070941ef9dc42109041fec373319420a058a40132075f81cac0a6e406028fa1270a98c3d03e02ae306efdff15082b2c07c841c3307084db04d81ef507cd41fe93700a2062d02b3a0a69189d1c800a9883cc3dc2ae206ef828f97fb503f0286b0b406ed81afa061e8f102b2d00a7543041c3d06ba4019509c10af)) (cond (Nat.blt j 39) 0x1339019c403b195410a9fc1e320b1169974c52b04096f652a0403e594c1068d05919859f5be000b63c5882ae10a3f192390a4b82b34068e428a77691366fb074c42a6816d077fd9b029ae00c64270403190801ba4c62b049d03c8994b8c1a6b77826f0a6b49f950e58ac10701d9998fa5d318ac10a88c4fdd0f18ac10789f6bb1d281f65210907b1fd96c103fb259641ec9f65b044d7d950ca41002ab30a4802b262c1a2b0a1e5cec4a03c42a2e3fe6270a3b88adaf01b7d42d42c0e7137081eb36390bd2710029c49dbb01d2016e074882a390b863bc975329044c01b7a065a89d4513d63c277753c62b04ad42dc28d8a003b1d14100c74220401226e7073e4186663406de18e11f91f400aab028f90abfc1a240a1c828e722413d1610acb01c28073cae9f18ec13fe1241200a8801ba50ae8818fbcba753905cc858400aaa44e84f82b2906ff429600a2c819819c1bff0b40fa0e6063e82ba00a7f8207aac1f217a30ed067ac781e9429f000a48293f0aaa04e44f42b2806506606ff83e439418f90adfc29fd067a029e90b30a2c41bfc0ff063e05167067a98fde901f320a7bc6fc3b03a82822063b03c8029d44c10a9917d99b19ad4c6482c10699aeb254e811829e400638297b0a4ec2aa41351390ac901841881bfa0f50e1063d42b7b0a7e4029cc84106fdc3e9df41b5807fa6e8f14ac1 (cond (Nat.blt j 40) 0x107c9c1f2f070941f231a400fc965046c01d7a0aac550af8111ac1aa301d2407480d007432505a8418331418e24f84ef065f9cfc1bf26e4fc631090436dd52010a9a2dd718ec101d0e58ac1078b83725d2010c29f21a2070c97f65b040073f41bea00db754057a000f452c2c1bb7568003ccb07be82ac6842afe0a4e41d89d86bc6cc2b7e071e81f2206fe090aed0517e177075a82a7b07de0296b0adc59c9c9dad847b62205677732b25ff12c10a8a069c49c1cf90064201041a664eb2ba005d01d672696730788d4a018b44ea17f073d5cb93ac18250a7a93b0187106f981a65003bc5cc1d6a0aa8403259541277fc96529049e9ff82ab107993f25482410a40a77af56077a0c2a20003ac2af60a4c41b89b869c6ac2b76071c8306fc05bc1d660a9f41efa07bc93f1bd81c7c0aef47fc9e01e620a30a67ae53f779c96fc4b0429fe001b01a42af41a51a90add01c700a2f819641c6ad3e9bd01c7a0aeec29ff0a78c3c07f44070a1d8cdf82a7b07981ab1789acdde76e7f16c1fc543190400691a86f20aaa2e9f196c10abc0293d0ad8c1a680a2d9dd8b07b902ed0f6e9f14ac10038c2aee0a4ec2b610660699828b44390a4a4999dd803fb18c116200fc96105c981d3c0a9cda0a8b45b4c67367200ec625059d83c59d0192f00c4213041ba24640064203049c0a8029d082010a6dc5545a02 0x172b0aca81e730acb02b30072ec29bc1fa77667d3019a877d4231ab17a0f906aac18a90abf82a36965431904507da028a006182d4b242c106a9c02d948c1f96521905a9c1c6b002b620a5f442ba0a9c580a8dc2b291bd0a7e419b306a887cc7dc2be2072e02b330ac941e6e6780668c6988e42c6123a23d0a8e41aa60abe47c403fb25c1264071f41cb577016c0ac99a901df9421464ba2c51b04e0a3c81aa223d0150ac881e6b0acfc7c07d02bbf072ec29ac0aec9b993070e41a3e066bc27686786e1071cdf9da887d98add818b82c60237004cc2b3e1ef1f30aef81cba481c38066b81a3d502b21079a9b942b251b90ac8c2b270b28c1cb20a6cc2a350a7d429b70a59c19af0abcd067776d962c51b05afe10e98ac16f5071c0591dc99fcff0a069f861b8c965219041a7f1bbc654319042a290fa0075427045941d0842014a6004b02b371e80669c1a36342a7e0dd6950a810709929058801ff2c2b350a4ea15298ac15f30afe42a2367c67b002b331e40668c1a321e80aecc1ca7cba65190769bb16c10abc3fb1442410050acbc7807902baf072ac2861079c41e6f077dc407ef428391b106ca198c1bff0a88325950a410030abc01e390abd06a02b2d0a5e82ba063d6660b0c5cd960a7906bc197e536210a042ae1002b2b1bc1e00aeac1ca70a5e02b7e0a59828dcd0a8d9fcaad1d98))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x10678028610a4dc2971074ac19e10a73108041c3e07d80790006ea81eef00642110428e2063801d7c0120611a059b06344e0b18c1aaa0a5e41d2500a76270462711ad06cd028be4f80a3885f8bbc1d3c0076426041c7300a6424053ddb842b23065cc1ba1064d469e9b72528100dc923040415073fc2cbd06fec1a6b067e428af06ebc1e6d0a2b41c701a4070d402d93d46870b0f09a4ca81cfe1a3142b691030a591f941baec964319045d4698025717749808ca068499c50b0e82e419741a506fe002484164574cc54c9c9981cfb1f3081f61070d41dbd069a02b2e1a0073bc4142c390b2f41b601a4067c01a67069c8196506eac6cc1c3a0a3ec7dc1b6107bec02072d84cf290594265073e87c81cee00a873204025951410096535042c35a73b92b041ee00a29828f806dd41a606a86eb17f070c01c3506fc81db80aca41a35069a81a6d07bd86b87c801c8e00242c650090b1d80242c7e0090b1fc02c8b40282c2b00a0a6ac02429ac0080a7f401c2a380060a9c40142aa80040abfc00c2bf10020afc80081ceb0030a4d80082962002b681f90a68c7f42be807391e0acbc78ca2e0072f829ff0a78419b90abf426a107aa81ea8078c01ff807fd8287217b67c062a82a37004f1d0acb87882b670a68892bf0a7f819b806a9c7e07f02be7072f42b380a7802a3e1720b2b029fa06af82c3c (cond (Nat.blt j 43) 0x41aab06ec47dc1dec2222240b4dc29f9063841c67cb743290499c1abf517430a041f6a072a4007f07e0a10a30b4ac2a322610b1f42a2c278728072e81ca2072dc1ca3078ec1de9078ac2b7c06aa01bae08296b36006ebccf81ca807e941f690a2849941dbf221068901ae0002902d2a0b1f02a2b0a8c41ee207b902b695b000843140402a1d10100874130401d0c401064f81eba0c19ff0a2a01dba0a4d802e509c1336001e81f079c1a3706ae419ac1e8072841f64001c81dc1d81ec1f42c7f0640ace950b48c6075841d351ea239141eaf07adc1c7a064ec1c7b0074312041e2274a873a042b7200a8746041eba5a6001ac1a81d81c81b41dc8d419819c2c7b0a3b4293f06a9dbbdcc81c77071f01dff0adc01a7c06ac41ab407cf47d48e4007006c0740b1e90759431a040259454106acc1ce4069d81abf26806ef40258c4410064310040190c48107a940250c401006421604029908410c1d36102c3c0a2b81f28069e02ba30acf419fe1f4d76ec2b0400607c1ac19c981b702c700a3882934069f1b912b81aa6063bc7e40065781982c6f06aa81cbb069b41ab62671e60688c02950881069bc1a740a99754329042b381efa4dc93a041a7422401a0624160b1ac2ceb975431904823a06ebc1ef4079e860c1be90096433041c270a29428bb0a5cc7801a6d06dbc060286e0768019084201 0x10aefc1e2c06c941d36069bc1a70070bc1b31073f41cfa07c982bad23106bb01a7106be01e7e2b027b10298842013250a863180419a4068841f200ae8c19f4222073a48cc1fac231002f43902d82fc38c3948901b22074cc1a6c069b41b2e0a7f4ae01a42cbd0a9c82a6c541862073ec1e2907884c768073e81c2c00a7620057d01cf60aa06ee01e7a07a98a98036594810fed6580460a6a01f2007bd82ba700a7424048a899c1ae5569fb252810c1a2207a8028bc076f002508081068dc00b60bd0bc073c01efc0ae8c89c1e7406bec1d2c069941a6606c9cad81a7b0618c1ce1069b01fa4067f08a800b90bb1fc37806bd81ff7376073801fa307ac41a6b13e07ef428b90094203041df6281d9082012b32019ff002e82e01f6607bb028b60a4b829a0077d01c7a76d0076424041d90c20106eb01fb007fc860cac01cea1419fc079e10e484281002d02c01fb4072bc1cf34f6537410a0400b2073981cae079d88d828b8002b42c54c5d02c1068fc1ce4079c800a90af0aa0a8f89b41aee073fc1ab106be8d0a2841f3d07b8c28ad0a4942977077ac1fa7068c0907a95ca48ec1e370728c1a3f00a8546041cae072f02a215bc265547610a041e6900963150418336f806ee03b259601062f4290c4201547310a04f9adcf246c1002a362650b2842a300ae80206b9000a20a80a40a60b4b81a67)) (cond (Nat.blt j 45) 0x429fe064eed93246c146f069b01d3b075cdcac00c297c0020b5e400f80f70fc0f30fe0c22ba0a3881d6207cc0ac5e841d33071941cfb074c01db6073f01eb407cf01e6207a90b842be30afd41c722a10a38189cab41ee02a00a1f000f20ef082b240aaa81de3077842a782ef071901d6507cbcae829730a7949f040709c1cf7003e83b43b83c585850ac8c2aa9077881de00e32ee0718c2e80258c4c1073c41f2d0b60a89c1c7c653921b05cfc606c981cf8082a200b7073d01ff627a00dd01e7f27206bf002370ea0ed0f40f651206d84baca3b306cc4907bb01aa617909ff41d2a07ab81c222ea076c073b1073ec1ff80a3d01e3207ae01aa5068069dc28000e84d1241b302b310306707080010c408173b2a0065dc00e60f3061c81cb5074ac1e39010064310804307dfc029d88c10a3b81c73078b000f10eb0e632206f94334b06ce8b901d26070e15076a400ec0ee07c881fb63a9073cc00e20e70ee0e80ed22e0f10e90ef2ab2c906cb01d3d069d81a7706ce02a272e206eac29b507c841d24070d99c56941cec074841ced07a941f2d078cc1e750aed02be623806c801af30a6cc1a7826706bfc1eb1275201874c963109041a7c441a21d95ec2b0403b5d941a7fed6a041de706bcc3e9c86015a300d97500419fe2360038039c3842fc3903983883a0a9029ae07be81ce5073981e6e (cond (Nat.blt j 46) 0x107ed01af5075d1ef8da81ea2079e829b207df01ba207dd81d7b0aabc1d78075f01d6d0054302057d4fe01e39078fc1e7700db750041d7006d91de81d7506d981dbe06d811fa8f724a8147f0a8ddd99d0e442c147f070b81f6e004c44adc132684dc4cc1b760769c1b39202d780b0801d6b3e90afe02bf407ebdee41a3c0728c1d710a6b429ef076ec1b7d471079cc2aaa073b02ae0075b59a002d9094136e0dbe41a654730b0941d6b075b81e7c07dc01c2d4a7069c8acadd324ac1004bd71340fc9648076ff25a81070a6936d8e812af4a20b0801f6b075981d690150a980dac1ee836a7b2068d5886482c10a6941f6f0afd89e8ad029f56f2077c763f25a810aaa4012d4828f30a28c29750a6d41d73079a41fe90a184b3672f2081d61074a41f6d0b180192f07684ac59d4d9401201284449c4b08073d81fec0aad42a7f1c2064b867a6079c81d64004984ac1d7f0768c1d750aaa11e81ded2e80ed9324ec17a4478075880126384a50d18e81ca785db62a04030192906da82c3c003e84984a03f44881fe60759594ee46c10aab82da3074ec1d202f5338072a01bfb071ec1fe30a3a41cc1ab1f964109041a71075e001260fe183fc48c80b5841ebf07aec1eb30aca02bf60afb01d37075882be00a83108041d37074e01cfd075894dd8428107de41fe5074e58f1db41e6707cec37258e01 0x10020d0181baa0030a0301b36003170657ec0102ca80030b2b400d3341b26003482aa60023ab005185a9317107917659150eb68f6e4a812f6a4db93a042ca10b0ec2c63435076a402e50941076ac1eaf2ee07eb5dbd3901c6a0031c1b29002181b7300316a07780010806de400c1bad00206ee00084076d8014b167204fcca829e32ec0b0c81bb1f965329042abd077880142ae60040b4d80181b1ec80184f41e2c005078b40102af30030acc00082bbf00608006416013c0a49829e8502874631b90b054c5d82c1075c81ef607dfbe58c42410b0901db12e1004d84dc1844f1f27d13813e06e9c1b7b076b01af3182c6f0b1ac2c697b6))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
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
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 10 11 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 5 7 8 <;> cases h 10 11 13 <;> decide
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
