import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f90edba880400a30dcba880400f50edb98804007f0dcb9880400f10edba7804007b0dcba780400ed0edb9780400eb0edb9580400750dcb9580400e70edb8580400630ecb85804006f0dcb85804006d0dcb7580400bf0edba480400690dcba480400bb0edb9480400650dcb9480400b70edb8480400610dcb8480400b30edb7480400b10edb5480400af0edb8380400ad0edb7380400ab0edb4380400a90edb8280400ac2803fb7141002a8800fedc30403c28c03b72c010029803b729410000003bc100fed950400a100edc9504007a00edb9604007800edb94040000008f040372e481001e003b72141001c403b6dd010018803721c8100180036a1c8101e00da87004007a00d987504007800b987504007600b987304007400b987104007200a987504007000a987304006200edc650402c0372188101400a9865040240369d9c101200d97650404002e5d94101f100361d94101d00000ff040361d8c101a00c87610406002a1d8c101600a876104051700987650404950098763040000009f0403b6d50100d008765504000000cf0403b7114100b0098747040240261d0c10070098737040000000f04021d8d4100000007c1009872704048030c8541010007321304038018c854100c006321304028014c84c1008004321504018010c84c1004004321104000000bf0400c840c1 0x1008c06bbfb728641008b86b3fb718641006abfb698641008cc8daa61d8641008a069bfb714641008bc8ca61d946410089068bfb71064100683fb690641005fbfb590641005cffb190641007f05ebfb70c641005e3fb58c641008dc7e3b70c8641008d7b68c8641008cff28c8641008c72e8c8641008bea60c8641008b7f1cc8641008afa9cc8641008a6a5cc86410089c7d261cc864100897f18c86410088f2d8c864100887e98c8641007ff298c8641007f6a58c8641007ef294c8641007e6a54c8641007dfd94c8641007d7194c8641007ce994c8641007c7f10c8641007bf2d0c8641007b7e90c8641007af290c8641007a6610c86410079fd90c864100797590c86410078f190c864100786990c8641006ffd50c8641006f5950c8641005f03ebfb728241005e83e3fb71824100684692a61d8241005d83d3fb714241005f468261d94241005c83c3fb710241005c03bbfb70c241003b3fb50c241005b03abfb704241003a3fb684241002f7fb18424100697f0c842410068f2cc8424100687e8c84241005ff28c84241005f6e8c84241005eea4c84241005e720c84241005dfd8c84241005d758c84241005cf18c84241005c698c84241005bfd4c84241005b594c84241005afd0c84241005a710c842410059e90c842410059590c842410058d50c84241003f43b6ea6010029c372ea601) (cond (Nat.blt j 3) 0x40363060876c50b040377321c50b040375321c40b040373321a60b04033e873950b04036f321760b04036d321750b04036b321650b040369321640b040367321540b0403262a4fedca6904024c90a8bfb71da4100a83fb69da41009d7fb29da4100bd89f3fb65da410032ec0032a80022bb0022a200c84b989dbfb61da4100bfff6e1da4100bf7f2a1da4100bef2ea1da4100be4bf3fa61da4100bdcbebb661da4100bd4be36e61da4100bccbdb2e61da4100bc4bd3ea61da4100bbcbcb6a61da4100bb4bc32a61da4100bacbbaea61da4100b808fbfb72964100af88f3fb725641008ebfb6a564100ae88e3fb719641008b7fb299641008d3fb659641008a7fb259641009fc8c3fb5d964100aa3f25d964100a9b2e5d964100a92ea5d964100acf6a1d964100ac72a1d964100abeea1d964100ab4ac3261d964100aacabae61d964100a807fbfb729241009f87f3fb719241007ebfb69924100a8ca9aa61d9241009e07dbfb71524100a8aa61d5241009d07cbfb728e41009c87c3fb718e41007bbfb698e41007b3fb658e41009d49e2a61d8e41009a87a3fb714e41009d2a61d4e4100998793fb710e410078bfb690e41009baa61d0e41006d7fb190e41008d2a6190e41009a261d50e41008e86e3fb728a41008e06dbfb718a41008fc98aa61d8a41008d06cbfb714a41008faa61d4a41 (cond (Nat.blt j 4) 0x55371ce81010fa1f718e81010f21f658e81010ea1f710e81010e21f650e81011c45ba1db28ec1011ca61f18ec1011b45aa1db14ec1005a21d314ec10059a1f190e81005921f150e81011a261ed0ec10119a61e98ec10119261e94ec10118a61e90ec1011821e590e81010821f718a8100ffa1f70ca81010dc4d21db14ac1004ca1f150a81004c21f18ca81010d261e98ac1010ca61e8cac1010c21d254ac1010ba1e594a81010b21e590a81010aa1e58ca81010eccb7186810108c4821db286c1010ddccb286c1010d58cb286c1010cd0cb286c100ffa61f186c1010beccb186c1010b68cb186c1010ae0cb186c1010a5ccb186c10109d8cb186c1010954cb186c10108d0cb186c100fac3a21db146c10039a1d3146c1003921cf146c10038a1cb146c100fe64cb146c100fddccb146c100fd58cb146c100fcd0cb146c100fc54cb106c100fbdccae86c100fb5ccad86c100fad0cad86c100fa68cad46c100f9e0ca9c6c100f964ca986c100f8e0ca986c100f85cca986c100efd4ca986c100ef50ca986c100eed0ca8c6c100ee4ca99068100dba18e546c100ed60ca546c100ecdcca546c100ec4ca1d468100ebcca1d068100eb4ca15068100ead4c9d86c100ea50c9d86c100e9cc9d9068100e94c9d5068100e8cc9d8868100e850c9946c100dfd4c9906c100df4c87282c100decc87182c1 0x405a9b87d96b0405255a756c87dcb6a0405a556a87dca6a0405a356887dc96a040570b97ca6b04057fb87ca6b04057d5a0987ca6b04057b57e987ba6b04057957c987a76b04056e4ecedcf65b0404e1ecaf65b0404e8ed9f65b0404e6ed7f65b0404e4edfca5a04056d532876dc5b04053087dca5a04023dbadc75a04023bb9dc75a04023998dc75a04052887dc65a04052687d965a04053f23c876cb5b04053d23a876ca5b04053b238876c95b04053c987b65b040537876a95b040538987a65b0404a8edafc4b0405284a6edcfa4b0405264a4edcf64b0404a2ed7f64b0405224a0edcf54b04047eed9f54b04022795ed84a0404ea875dc4b040222b9dc84a0401f5b9dc74a0401f3b8dc74a0401f198dc74a0401efb5dc74a0401ed95dc74a0401eb85dc74a0401e975dc74a0404b887dc64a0404b687da64a0404b487d964a0404ed1ea876ca4b0404ee987c64b0404e91e6876c54b0404ea987a64b0404e8875964b0404e34e6876954b040436edafc3b0404b6434edcfa3b040432ed9fa3b0404b2430edcf63b0404b042eedcf53b0404ae42cedcf43b0401b5b9ed83a040478874dc3b04047687dca3a0401a3badc73a0401a1b8dc73a04017fa8dc73a04017d98dc73a04017ba5dc73a04017995dc73a04017785dc73a040175a4dc73a04017394dc73a04017184dc73a04016f))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4ec0ef8f908b07e8ad1ba96b53b06e5b14ec1963c50b0658f146c10763108046964c53b041d90c601f543109050c7142c113f1f5007f02a590a01a8b964a069ee5928100643210429d0ca011f9078427631a0418e1254ca8111508c854a48a46a400762108046147009d001d88401217630a0658b146c10a421080692e58a8100cd03b10a1b3761e027a2723ac0fe37238ee0f992e8ea82a58ca012313aa5b152c10a872080491f921ca58c281972c50b05ca58c68100c6303043725d201612e1d258ca817c191c13d00ca8e80388ff9136c1b62702280a872180402a1c9013a00f23660dc9848061258ca812644ac00c950304bbcb9c37260a0137e52607a3b60dc9728043b65ca01360a58c6810a821080460a9742806a2e5d281421760b042a10860100bec2cceb5284031d94c133c974c53b04c217430a0590f142c1018c7142c100c63130401cc40013f30a9710804600743110590f146c10097414065f71928100bb8032a1c81074310804210c420113ca84c53b042a1d0a010a842080509cc4281014fbb6bf26c1016f94f3b73ea6c1014ebb7f2a6810179a63729e81014dbb6bf1ac1016d94d3b73e9ac1014cbb67e9ac1015fd4c3b5fe9ac1016e61ff69a81016dee1fb1ac10169d6d61fb6da81016ce1fb69a81016c61fb65a81015fae5f71ac1016b6e1f71ac1016ad6ba61f71ac1 0x65d6992c108742180421d50a01654210904024a30d3e5d68cac10b9754804043c5fc5fe000005f04019509c14b0532e98c241ba6c32b056a90858c2c1521630b066298868108542180421d48601621c30b0551d8ca81a7dc62a05d7718a8100eda74043b5d5201005b04d13829cb186c102e9b0c6c1ba6dc1b053b95fae9b70ec1632c10b066298ca8102eb718a81badc32a051c88caeb18ca815ab00598032990c1a7c643a0662990e811250ed98380400dc532805d3714e815ad0ed74280421084201742a61b0403b300dc754051b05a0031d4cc14fd08753280406aa3b70feba38043fae92010feba78043faea2010feba980418cfb0025d94c10b800c7655052990a90a10985e85d85a0372a62013f15b163b3ed5354a347746143312566f1310dc9838042a0031d40c100c951304032d44c12797898c79ccc4bf472692376cbc4fc4036a584100db963048ddf06006106600c9645041841d90c201061943c50b041848e068803a962f00a8734042a1cca010a832080401d8c8013292e533536f2e7a4b973a040290c98106a842951b043b610a012251c01d90c010dc6438042a1d0e01641c50b04ad4c9d0428100cc403190d4116a37192810130b96438042a10ca0132c00dc400001bc11283f41ac42222813600cb533044e403254cc143623c3e63ac0680f04624f43e8572075) (cond (Nat.blt j 8) 0x6993e8ec11f6014bcb7630a40a62eb2bffca6429059328ca8122b53301d802a81d5086010c2819528cac10a127830047f4a8009754405eec1d50ca010a55277bc13f0065437059c81d9086010a473b4bd67f4ad62746f0dc7328040321cdc16630ba83280402a60dc163f4b31bd22173563963b2e7654ca3b0498039c021d5101975a63b041d4866600fa635047ec5c47957ec2a4975d932a041fc28806332bf6352b75c1c81e41909a4031951410dc6538059943803f59b560dc6528047c12a86d07e1499cb01901941981f46746a403298d4163f00ed974047d05a81f82897d258f282c143107875dc32a041e801ef1eb7c3b66120162c43862a4a41ae4aa66a165065975ca3b04a06d1e56711f998b754a04032e9841fdba60906dd7e8ec100dca650403f6dd8175dca3a043f5d5201012819807c935ea4324f607063062e665f718e815c2e5cca016661ba00a843a58e421d0ca01386f0188d2324761a05e66f816674199c683725d601183b660a0139628f1735fe5fc411754ba3b046d59d5986dd328ec198b742a0404746f243a17c0d97428065d298ec197ca64a07f298c24101700a65450489914037190a01656e44e42ed8ad1bd8bc786e9f71ac11ae2726306ea0ed9858047985a64b045942150ca010b97428046998c86ea62e9d68145d5298ec1003b65d2010ed9758065d28cac1 (cond (Nat.blt j 9) 0x13653405365fe6b22ac17163e1200e35662702b45b46242aa3beb8dc63a041842e1cca010b83208043b614a010664e2327610a05b0fc964ca1b06587282c1068859643a0616590a81842961b0590b286c16a11abb8dc64a042e10ca0184dc63a0405372612a56a76bd521760b05bb1380da02e148601859632a04fb02b81b87a4052377e2756c02e5d08176253223c1f30b9743805ed54d48f54954b53ec18325ad5e35ef7bb0fd1e3161680210c9010054324041f8af6df71968150025d51410075437044892a09636984a62b0661298ec1984ca3b04862f0dc9858049d08f2a6150a415bf16b2cfe612e58e8185dc63a05cc481404f41ea00b9842049ddcbc29bf2988641b8d975a04372a1601854a62b042e14ca010ed85480617728e8100394807923f84b753a05c9804f92237643d3f4895fe899d6addec395f8995ed5490ac281c42949956c569c81ab12905421080658b286c1754962b0595328ac12a30b87548048e1c8212e58a811373089c6e97e404f61fe49799dd1fcce0074324042901a48f58f53c47ee5d328ec107c0097425048f54f5fc85d4c00a9745040290c88100a943705cdc0372e401399c59dea5c842416a0474754932b04bedb1ab3a10bc1fdb96ca3b042e1c860122f85b964a05b8804e51ef2335337e816b4e91f15b9964ca3b042a41d0842012ed2e5669 0x610a986c16eb00b8744042e1d0e0123f56d4630b701b892c04a18f19a8029d8c011a2fca631904029cc8c12a026f0a80f4fca3109051f09e54d828c1f8fd3f2990e4100675a9819d5903ac1999919145f42e148201527630a0403310c18da73517f54676d0b0985a32b042c001af63537f5729950e41a65ca4b041f84a51cdbf4062e63c67267e0eb87580540b87518043adc754e8385e3db986d039c1845e403299141ca6421905be001d9080106f074665ca64319072990c24163f0b864280545d0c2817ee3b65a810b8510805e985a31b041e00328c4c1964dc3b059f802fd66f3f112906e985a63b04214f0b352c005ed884dad4c72995064100bc5fbd9fc300b8754049015e85dd6acad4be57ce597292c16622f065a6cbb99817f0d98ce01d4842011600f8654ca1b0594b286c10ef5290b9652805bb018ee5b292c1439018f1bc0ba84f9690ab8bc97c9988ba10902c42e1d4a010b87538053f829661690ec170031d8c014724700763208045d5c0a80b8542806a6150e4128021d0c41008743604de418453c2e190f286c17949d0c6810852108040432ca0b07e90c82413f13350158cae83c6a610864112057327d2e15e100db981040372e00100cb98404ad0fc1abae1368ec1a984319041d90ca0100b842404150c42010a80b82108058c7282c12351f80a20b87428042e590a01)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4aa1d7718e81019dc18391ee98a754a06e9f196c172172d063c49e8aeddb55b5ddc3b65ce0172816597dc65a04210c820123612c3ae060e8f8a62e9ce81cba6109056c003b36b70fd3b56fb2b57711ddb42ed9b5966f060bcf848bc55677233af222223224225954a63b0489dd52d8ec10b95428048919060d0ea00631007432204ec02d88a84e5ac83e1bd8ac1db002990d416675018e7669060ad8e4182900c753504031d8dc100c743504fa02e950a010c7e47e87ee95318ec14b43e024062d005432004e88fa10c1bd82614ca01098432804032984c14a74ad942a61b0403b615012a7543b550a01066842c61b0529d2ad009543280508a56ea1281060ac06216360dca95804372a520137c6ee7a0062c01b802e1d4810ae00b9756056a82e54ca0134ce41a40372600137233a77a6e66bc6a267652200ca623052b50c42e1c42010e700b874205ba71c60b0578149802e5d1815a54730b94328043b655201477954a62b043b650a0112c942a71b0406bf36d7c2815f4187f66f771062957d47122191845e41c42f895a15b9854a63b04d0054326050a44a10455f439c150c82010f50be0b9842804b3405ec062817c03f4372a1201061e4d9d9a5ae5dadbbd40b98508042e61520185a320a061528cac1292942d0029cc8415765ae0b60dca72807f29906410fdfca61090403f29d413fc 0x10a107d065e89d4a941f01d018e8464468064e818642e20ac00d9751049c0f88ae25ca986c1074075325004320205509842c174dc63a04c84029840c11aa532ca0b04186f073326753da1b0404396f5062dcaec1d09b1eb41dc2802841d92ac8fc9e819362a900a985506a55086410dc954805a4661be0065435041d05e43b660601060e1e91d80032d84c1b63c61b0550ad86c1063e49062d50f499a62e9d281984b63b0402e984c100db75105d0e986c106e4623e506c2ee6ae9718ec198a531a040779542c61b04aa819c19647ac3f073406547a77c06622e269310e1b0658019251f4b9dc54a042e0900ca63305f8be98c424100da631050aae729968100ca6160592a20ac2ed975da3b0654f286c127761454067977374198371d52012a06d1c3d950864100a9845041934063e46a4994dcc575ca63a050865f2996810b975380407247687fc4286700760776a50e986c10ab0eb942804372952013ae94dc53a050994c7182c10875318047e69d718ec1271b9eca7a04027131185d8cd1f538019509412419262212312018723e626e60996a5d08641236087420805eab298c4241006532105094c42812b4a9753190406a30618c9a719508641badc65a069950864143606189ce1509d86c1542631b04fb87de62e95281cba6319045a550a986c15230639cc0873208049b94c9842c1270) (cond (Nat.blt j 13) 0x12b8060b5bb4bb07f4efcca42884bc4c178c03194d413e5236560065a854a0fa642190418733283295e313054ca63a044944ddcb849c1a2db9dca5a0558419391803242f71cc997804d403b65501068aa57719281b5dc64a0448a62d50a81b9dc65a04193302616d92c185b974a0419304a401c95cc1ffc2b83a419e5767064a5cddd944d92d5c8c4944c804a600dc654043cc8c8da8db1aec2c662dd4e814a0064b00067f1ca5cb419a44ab7cde50c1ffde8de853cd385dac192d064ad08f25508641062b9ff1fc1ee9dd8036ea44156966137c5f500eda95047b8ea4efcea8a3a66ae0f766a0064320059ac025d0d415ac28eb836a10e010ec4261f70648c1921961c50b04cbadc64a050aa586810ba4328043b690a015a20019f06fd4b57f142473f4ddb418a536d0a9732805118ee990b146c1421650b04252c2b90019ec4b17ab3eea714ec1368cba965904197276f3f14e17eb36c37a5af061f52fdccd1e56c4021d09812403258dc163b4829d8ca013e2cba765904ea8eaceda4c7142c10ba742805caa4c681a74c53b044bc06ee4b84a67e23633f57307382aa40b8ccc5d0a546c10000001fc1765063bc032ea4410649018f2063a9d80de8da002e97bb0a20a5097b42b5ed51a4038ba0b8cad8015084c1a985219042852d8021d4981087210805ed82809a0a8cb303d01991c87a8e (cond (Nat.blt j 14) 0x14ae729541a043b0197f7a3a65f43b041d94ca01001a7f7ac060c17a0187467a06281bd01ae10e23fc4b3062895d95d1fb9d99fa9fa10c8d52e52c0b23060669019284725a6a62c51b058ec3ae98a014286818200e7066a82d02e084680eba72805ca990681700069e95bdf8d49d5c5f954a4fdc2f4182b061ed9969b150e814240eba63805fec19a50afbac543a06e9b152c14610eba328056724001a747a15697bd521060956f4187773b0a7643804029d94c17e3061cc1ab44a67e14250a55697bd52100c96470419263ee0b46e60649003b2e801eba965907ae9d9641ba9c54b050e02e9cca01341d904201941c50b044635a7c543a065b150e81146d518c77650b2014f9ec93d82a9fb8197606e065b018f0c96f54b055b52bd88e9f710e810087324043b69ca010ad72a941a0407226f6964c51b04186b0eb9738042a590e013f9ba9ec6b07fae596413b3001a7d368060e818e6123124538087543804076a73e2f72283ea067f0187812d7a0065801962060e0d99be040ff1220ac07e0e712e5bc5ee13900c7537043ac4b9a4bb239066bc196700ba730053b9af84bc0060a4f8dfccfa09067e4187506000743270418346f43300dc54280401d508810d990186e060b13804b06e4187c1a332f0dca75804cbccc807624bc73e2ff98a542a0418757ed3e200b6435040190c9c133b 0x10eda8280663b6968182a531a06975d0e81001a3306eb9dca7a06629d0e81a75c64b06e9f712c10ba75280400608de06e5e3070060fd5a56b4032590c14bb0689838c1ae0007432104371d0a0106cf52b9b9018f656e287a42e05949068b019419119a63190e813e400fa645043b8ccc1dc19742fe5243e62e3729641a06a5d486416be99042410630c1d504201459891ac0421441c0fed7c4057e7f806ae0182a6bc008732204e8141e04a5063b419a13ffb65c64b05237d060b96a175ea069f4ecae9b192c143c009832404fd9fc8260842010dca828050d4cbc28a0a9cc68185a643a06e9f192c1731c60b060a9d0681085310805d07182c1112325410a052754c61b0404391ea753c61b056bc07ef7e656c00cb6430505a548182152b47e067a41aa57f70a6065c41aa336c36d066bc19e1066f419e336e473a8c643a04196e532396f0f98a435975a43b05d7190e813aa29b0d9732804e99f9c52e8067b55ce62d90e8137c4277be5a84232fd098521806169cca8101fdd5a42e60ca0142042201eec01d4c8417b60dc752805d53182c10043bf3527b34c07b653c425061895b0031d50c14800000fc13bc7f007500c654104031950c1b65c54b0403d951414f66a83b20975428042b4192b00dc954056996893f0032550c100ca65107e9950241066dfe9950641b97ca5b04dba5f190e81))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x41a286aa06ab998018e663e06b891a09fc18aa060c90068d819a2432c60b06d8b182c1badc43a05e257cd3819c4029cc8012aa95ba32a041d0180e8a14a986c1528731a043b6a1601a73c61b0418a50da7328040062e41b28291dc1ecb985b62b041f2e93186c1364479752a41b0405ff1a51870039d8f03a41b3a07a067f84f52911bd9d11f91f0e6e23c9950c9842c10a52e9067dc0190c8c10b5533069f01a7ec75f64b048066f47065bd7ec6857e43660ca0106ac0362a98ba43a049a9ff40061d018b606a8165f43233a20600085324056c0ce91cd6f4b80afc4fdd4a986c1017e42f98cc3804d11ec1c419f546666b47575ca64a041870062c818ae5b806cc11c90e80325d5c100ca952053854a41a7406cc018a2007432305ad4021d0d010783f70a906e0087424046c8aec19e966b067ac1a6f06ea8785eb429c9c5f96a3710e817f206b81d7290e81a42c61b051752c61b04cb8254842010b521080661690ac195a732a0402d4c901ba7c43b06d7710e811c29c02e6148198dc43a041a78436061bae3729e815a7cafdb5a040329d5c1001876061d01a7206b8e56e9ca814314720018666384ab75dc43a057b4021d48810b9752804365d4a010ed752804cc0183b06b8d8d617710e81b75d64b04036dd0412342a62dd4a8198b743a04fe5e0e98328055e4a0da7528041830 (cond (Nat.blt j 17) 0x13bb06bbcf9c3d88e17b998d7e8013d6b216e48197813f06ec019b06ee069a04c158dba9af299710ec165ca43a059e019740019795716a34e46714f70649da85edc1b7600dba63072e9952410f72b65344e34b66e598a653a054ca616d0ec14e5ba6dc4b072e990241cba64190419700085326041be9069e419a5532640b041a7cba6c43b054d948e9d750ec1062f98cb102c14f83a82ae527641a042b80063844b1a855e81ae512e06e8418f34e90699c1ae31a267506dfc3843881cc3f02fc1a63068f5c9d2d1afc1d1ae43acaa938d1a819d38461281290ab0ac0700639c18bf0b96732b40619c1865065069ac19b75c3e41d83e03dc25280ee62b0ef0bc0be0b40f30638c3d42d4098a543a0662e94e81ba5c64b040062f049d9f04a418f862206de82e81a3e17d4e44af6b44be4bc4a406e72206f2a50620e632a068e1ae83dc18fc0611243c1ae806b98485a882d8accbb0510306999207d95dc43a04c14063c1af2c400af4c8c19af6216374b73e55f4019912a0f9002260669569418f35fd063dc02988541985a62b04de818a54a986c10dc9528043b654a0195ca64a057e418af0c5ec0063b17d818f03e54a60706605f806ba018aeca7f64b041c40062b98d018ba4c3d82b01803e59b83ec1a306f40612775159c1ab206db818e00b84370e90ae0621f30064325049a0019080c1 0x1201af769750fe1b87f29042416ac00197f6a90668d5ad9a59aa5d7292c16aa0679bf29952416e901907282c1581ae76e700031900c1641c40b04032900c107613f3ee3f334097dc53a049062ac1a39025ca906c113b00ca413041a3614b2006bb381d419bb1a06f51a25ee06ce41b3706ad5e06aa419c1b3f6b30ff06fcd4f41abb4fa97a543a05f1f5065d019f206cb8186406a981a283daf10459f01aac0608932fd0f87328047adabc9e2597712c1154d25d7712c1a975419058dc59c7063d04d02e594e011003396b653672639bc2997712c13bcb96dc4b041a746a0163da5fc4b072990424197da53a044b58c006ae068066b85cdba05d57841b2c06ca81aa8441a7c681b326a60f24ed065a01be606fb81c631a4381b2200c4313041837069e41a2f067ec03f191416ae33100fca6504032991c166c069f1fca59690ec11610e87328046e95cc99dbea1ee59681ca653190402994d41a65dc3b06e5b70ec12d9dcae5bdd7e25f690e8162301a85b06684599aec5a16d01aff06bf41a7b101a6f341b256790e5285dc1bb94e019eccb90256c1390e33e30e70fe66d01a81ec86c8b8c595ae859c19366606a4965c43b059065fd6c81afd06bec1a7900cb647041a6c281b226764bd97dc43a041bb597a643a0419b26ee6e06e2187965b710e8167d069f419e9065e594f286c1141d4c4201)) (cond (Nat.blt j 19) 0x5cb01a78062d02061c8183c06be9e8007291ee7631f063c06e9c1ba50e3068a41b230ac06bdc2d41baf72b0689c543b301a2d066fdba58941bad721568071842b86069dc70e272d069c51f08edc8c1bbb0d5ac7841b7f6714684e985b962a040068941a75972ca1b0512e506df00725207a9cfc7b01a29066edb942fc1aff621068958e01ba306e842a01af30b106ea5bf55901c3d0aa007532605c981a72082f41cbb4a006889cb92cc447e5664633c1b7a01c9de47a004310104186c759643a0421cc4201562973ca1b0406fe1e37381e5070d82e01af8067f98c41b7c06de82841aec0aa06e89bd94f428c1ba42395a0071341a26770762182645fd09d0b5c801a6c01dbc1ae7067f5d8419b36bd721066dc1c3557f0dbfdce41d17ca65409041abe6be065c8186207522e6f22bb7c0072b81afd069a419f9654ca0b050a909c8065c018761782b901be46f82cc19f97331e062c06ddc1b7506bcc1f01ae70a506df5bc54e01b1f188d01b7f070c41f8876b06b8c19af6b96fd066cd5ed9e59e82e5c82016ba00732020516f9067d50925f290e810d96538050ddafc5c80581e018e0069b804204257c0007532305cac6e019f16e9530071d01a7f0085323044d019a66b06f4066a81c2857256c0087536043a1d4e010087524058a97540904cbc5f419622ab347064a81ec4405a802904141 (cond (Nat.blt j 20) 0x5db41935065ec197d22e4ed070cd7a41c7f067f4a881afb7270dc973805da93d44a65d3286c14bc06d852f8366d06ad5cb47959c04065dc371d4e0136c1e607d065f007fd065e418e70698c1fd9b8214c8201065d0da81ec197a0b75428051c13a8076022577a227673071e01a64067d81bbe06ef1c81d903e838c1a6006ce81b2e63c0ec06f91ce15fc39418dd3046e006906a0dd89c06d881aae068fa593282c1741a880f847f47e4b211d9c1bf301cf83e01a3e22377822567106ef01bba06ce03841b2c0ea06f89cd8a0670680b97218041801c7557c0e2067dc1a61066d42d0f881b2f737062941bef0b685b972a04406ec01b28411ed106db83d5bfa993706c100a641305aedcb82e41ab6004217640a051dc3c4031904c13fa06ac5be42edae000740c1b626f80ba6b701cd58487e9dbc7f03bc1a3566806ecc1bb106cbc2e01b230e106ee5cb55d01cb806b8c1c6d0ba067adbd419ef068e41cbd302b01b27061f47b499d5dd2a1cbc1be716f46b0e920606e9c1825116b5bdff2990241ca6f43b0419a75eb002da5f70ca8106cf41979011bcbbc3a65cb106c13f206aa5bc42cd69c072e1f37681f50e8142941b20061d8dc49801c6644b1e606ca01a2e66106eb01baa0b106bf02e81bb272656d0b3067a01ba206be90cb042c12ecca6fc4b041b3e6ee972dc1b0568c01ef7641f1 0x5800dba73049941a3585a742a06569d0a8195a743a043b694a0156c1ac1e80953208054a9d0681a84c61b0418ae2625b5328410a040068d54e1d0a810678437214e010ba853804c3a153186c1a85d64b06e9f186c1236068987e03b6a0e01065fc8dc260c8201238239001a212e27c1a12bd88c19ff4250668c3729ce011fb06980372a4e01065f41b3b074a95074da98b186c1064e19881cbe069801c22068c01af8066e0371d0e0142906ea419f17b106d857d12a85a53885a85b018a51c19b50600ba753806629d4e810da7538048888b00260c981067ec21504201066b88988b96848b0187a1ec001a23068e41bfb0075322040214c8814253f00ed832805ee9ef003660c8106ff47b4f94894077806cb81cfd201b327745e775dc64a05dbc1c7806fed8e179de8cf8e616d8ec112306ca0197206ba003b69d813e20ed7538053a819a64c02ae2d447b5ef975c64b058c019ea068b0fe01ae6066981b7806780fdc1caa06ca01cf70076322041b2f0728c1bfd00ba971053d8de06d002e5d5010ba743804406680fe0306d90206af9da84bc4e44c11d5390d005067941a273f395a643a041b622a7351d17a0025d5041060ac1b71066e4fc018ff3e9974c61b04186c065e04b88a44d4186801da419e3295fc032e998177276a77406da81ab6069981a2606fb8032e84c1063ac18217b1))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41aa97ef3695ac5ab36c84b973a056899a1185af11955b119d2e8fe90d019f20ba7548041c329fd96c10046757ef097f8dac1bf906985199898cc1681ae55e800c1b3a6f406fe01a6046506bd94f01aac6742ba6ff06be0197a06ea81b607f406ec05a1ed1acd894cbc1ba057f6b800843260400b108adc1d280c1ba4001d64069c429c1a670b03a76e177806d9c1aeb060ec182906acc1a2b071d41aaf06d941af56f706afdfcdb9818ad324002981a660af06d881af206aa81aa83294f6473068901c6c0d9a82a4b06bb81be80b87ea7e806da01cb825ab86852c5fe9ec01c727e6090dc1a201383f6001b61068842941a6506a9c0372a5010a7241aec06aa01c6a0ad06bc01a2206f99fa11c5f981cb61dab05fdfe01c707e45724af7ae06e881d7107c06ea81c7e85ba63a044f01c0025d4d410a9662327640a05bd2993042c1974dc1b041bf901a9c1b802e60c010739018b7001a3e7e4069a81cfe06a801c62069c02941b7a06ce019f80087430042ea10e010602fd07a4ea63e068e81a7c468781c3e06b9819f806fa01a307f0075bc1d796a0062881c01ac1cfe06f981b327aa06d80ec01976742c61b050fc19b1066f419b9072b5c00db971048d41a606826150a0162f00a85410418bc17c0602663d0e82e94ca010638418bd532101c29d3186c1067a94a1d068127a1ee1fa001a34 0x41c3c06a901d7006bc81cb406b881baa6fc0942108057d16f1784c4e8668064f539c19330ed940804193694a210a040254c981ba2c61b049907064ac430d2630698d2ec1871073be52ea0e8194b832a041a29011da9d7186c194ba72a041a38073b0bac1ae001c06ac40250c901201b7a4a8068981ae406a892c5ab01b2e57462906dc9cb1fc81be61a6061f1bc819be06b981ca606df81cec072f212e9ce81854ba2b06e9f716c15e194a752a06529d4e81064a48dc1a374a10619c006aa556a606ca15b988c1b6c72609fb01be01a0061d9bb01c2a069c91dc1aba7e44af7a03615b16ea5ab0140608c1ab97e3074ec1bb70be06dadc941c29069c51d81db06a57ff498b8decd06dc41b2d069ec3f98e4182f072a4182910d8116e900a63230612e5ca8152b0738c0060801aa6441ab67e0281a78060a9df16bd1cc1b6e066991dc1b68722066a01b2a6a27fc3d8acde01b2456a06ee8d9c1d3806ed02ecdfc1c26069b801d0c801069fd68d58dc94192957d0629c1cb137267154dc63a04606ee9fa850075420051f9d7550a8100ed7540407fa630060981ca0060801b6e67c43843767a42100a67b06bf558d7e01b6d36417533b4204370d97548040219e5fcc6622060941ab3071cd9981d2f06ead1a8dd81b3f068c5be41bfd069941ab106dadfe51f11f41bb57f1072e41ca9141cf87b9) (cond (Nat.blt j 24) 0x58b40548732a04f9d8c41d24072e0abb29fd8ec10018700a16f206dd16e99bc1b26060c0187e06ca01b2a06ee01be4071d81da8076a81dfd070901abe77206aa84ac1b81be0060e10fa5cb186c1070ac1a3f1eb074ecc101aff06bbc183106bac2c01af9281aa10a60dcd58b97d81bd7f01d317eb625061e58a01ae70ec5766260d98548058980061b41f8a075b81aed076941c216ef06dc56dd9b01b23060b44a01ac1bbd06ed5dbc1835070a47a41b27060bc187b06c9403b6a50106ba070a3b9d975a041d12f819ff4e2063c53f01da506bd50e41a3b074dc2b018bd7334bf071bcfa81bbf4a94bc0818750735fa6bd6bc001af007b06b88032980c14e74f04ef525943a60b052dd4b82150c20176d3bc065c41cf95e5063bc00eb0d97538043981c2b46c07206af538c3801a61001abe07506ba9b981b685ae66306eb1d98188182c0708078018b672c4b706ed019f84bb0dc7308041c6706dfc1d7d06bfc1ce106bbc1afd060061b41abb4e14ea38e813881961063b4ee53dd380031d51414b7065a8196c00875400401d4c081094320805d942ea15201428751a0548dd47182c14f8005310106a17186c1098310804ca144281a83c61b058e80067501ba60778d3061801aae4b4068c82c5ba01af00b2068b92f12f41b7e069c02cdae01b3a5a06357387fe06fc86c818a8067a81afa (cond (Nat.blt j 25) 0x54e81b72061f018ea070c0021d0801428631a057f910084213055fd981e8126ec00c7313055d10062d01c3aa82c61b04284abc1cbb00dc637040210c4c12ae2eb36206cc49f58850a0c4281322954c63b04255082010614f00754b5a85d63b04d94d80006ca81b330e106cd8506cc1cc81bb45fa6af22c06489de149019706f1067d14b81b28077a81b6c074b81b3c0616b16b206989acd8eddedcb01a6846a4a998dc53a0418ab98dc54a041cb252b84dc53a05ecc457333a569075077002f41b62061b01de406ec17d9480196c6ed6f50608c19f006d981b2453252a75cb9aac1bbe07081c8cd99bd01dad061ba5ce986c167706cf4f1ac2c3addc9fc10a1cc6810dca748040318c541562635626064c01d3a3fd6fa4f71509d4c68197a753a07d94c42410b200025d4c4112e5718ec10ab4f34e0002c81db906e957ad3d419616e26ea6f807688518706ccc1b3b0618d2109e81b3706185fe1c8da807f418f3067941af9528526209078c81a370fe3dbcc30758d8d58b5d9c1cf10739ddb11975c63b04f902a5bd400b0076bd05240678c1db706e8d7a53cc193f6e06e800da971049dc1b386f5061801d7f00db973054900365d10100db943042e50860194a632a047316801b2f060e5fc0eac1bed6fb2b506c849072fd0e02d0842012ad365ca8165fdb4a0428c029d4d01b8da75a041aa6 0x4a94197b7a557d0ba06f941da77794f676c77a98a631a06629cca817790a006757606977c5780659ddec1dab001ba0137074b01c2a67057a06799d9d0c5d82c16b20b672600c7431041c3c06ef96a81e3e06f801da206ec019320648018e8066b81d28070c1a164743c60b04ec2629d0a8198da74a052cc5ac1b7d0612c80ba852804bdd4a10c681332421c60b048610c281a8dc42a042ea08601004ac18f606fe81c26a85c63b06a17192c157476a064e9a004a018f706fed98418f30708ed9318ec156a066d9cdc18ba31ab4dfd23a00b9821804006db8494295bd52b93b419c006db41b78124078b41baf075c41b7f0ba84280437210a0106fd58ed59419b17327736f026d0658c289bc818ff0719436610a0156d0098424056a426108201063a818b200a84330610f186c1063e01cf006fe29d318ec106da53eee9318ec100ba6470610f182c1a84c63b043b2a160136f1cdcc27620f276318db8dc000f606de41d75063841bf106e841d63070e548c30a41c495cdd1dc4b90e453a136f215430a04db0006cf43d018bf06fbc1d01b7f075841ce93a5064944955e959a56e9d281ba7c63b04df8dacdf4da59880062f01bec62c5770d3f9d5318ec112106484006ce1385ce8dc93d8006d803b81b3739206cf41b81a213ef077dc1b79074ec1b696be6bf069bdb8002a18c4106dd81b34562))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x58984941ab812307ab01c786be5e8068d1ed5ef41a8b4a6070c01df2072981ce8075e9bfc01d509c106e95ffdfa01f2406ca52dc7c02d42a447e37b67a606d6ff0b3060e5591ec1bd01db9077dc1d77068fc19b306ed42e54860195dc32a04006fd81eaa070b01dee06ff04cdca84841d76065b01dc19b2075d18b00261510162d281c2384a732a041e2e0ae094b44e9ffc58c06ee076cc1baf429068e5e005f41be60fd76d071c1ad97801a2c7ad069072901883710860107a8ded025d086010bf06fa81aae070901be25f05e8070981de6077a1fcdca401508481095421804182617712c10658c192b423075ac1cad071cc1f41ba90608120984218045067d0cbcdf25698ca810a5a73c60b041daa0a3218730a041a2f077cc906fdc1bc006f94193e075981ba4071b80321d1c100ca74004e00c842504032909c107692087182c1a21c60b041a2898dc32a061370ca810660e982180419b906fb41be7077a43fa5460195ba21a04006ef01932074e81b78071881e7006fc81db406f881964984a61b0419bf540210840174c632a04031d094106eb98075e1c87182c1067f61770ca81a7dc32a06a370ca810ed851804c92169c8681004f02801bab7ad070bd9d5ca8a9c197d7f357f067addb01be506e8d6c41c7f07c06cf41bd96b861e9c3066d46743c61b0418e3004e9eac1c2d673728 (cond (Nat.blt j 28) 0x55d00070a58d96b01cbd066ac1e63079cc1d6f071ac1cb50738c1ee9060cdec41834a64c32b069970cac1069bc1a21060a818281c1838060ed9530cac10c1c6006699d88182e984a32b057dc187306090182b065bdfe00072c1eb019ba071a01e287fb066a01ead078c15e5fbdefc19b8984b32b0662e9ca81337061c01cb8060ac006695fe93f9fe419a107aa801b9060a9e98182467d067e801b806ffd8b16881cb3066841e39072adbc41c3f071841cb907afc182913c07aa01ea10709c1969072d4197f7ef2e1675068f49b019f97e86e60608ffa5d0e41527631a05ffc3a5d4a01006d01c3d06fed8a84d01ebd070fc1e21070bc18250729dbb5e881ae72ff4b5067d4186b079604c85990087541805953186c124197d065941da5072b4356016d060ca529cca810e01ac1735b00f2061ac1b38006c01bf95a213007ae41c3b077f41c2b060841ca36e977e066b41def06f84186a5af753c60b057946a8369d5201602f41bf9418e43b6a12010a4218530a04286a318ca8106d077801a66006a8606f0ee06fe5fec1c7d6e37782f5067ac1bf1070d41df707ac5599ef1eb01c818317265e00f2720060fc1de9077841dbf061926294ca8106991dfd6a15b9fe0fac1dfc7ad98ba52a06dd758ec1079f818265bb075e84b81bb8521a60b05e99ffc01a50e906fd01c2e06fb17e896fc5e3 0x41d694c18e1063a9477a2e50b74a1001d3e06b0b8541868581d72062f1ae0d06fa81cf607ae0e06fa18d4f07f942a99e42cc1abc075b0197f072c9afc1d66068d01eec06ec80298c5c107dc41ceb068c51cc18ac3dcb01bd32c18f773773300c6417051a403108541165d690ac13a0a9754390418bf066d85ca5ca8c6c15f3011dc18ab0af97dc42a05dc4bd819bd065f65d370ec1a63c30b041e3e002b5ab40298c541060f01bbe062c01cea07ab0032e8dc106eed8a00318c5c107edc1f19ac2941d38068901ca46b1068981ebe072f9199bfe616986c1061141d3d065c0187e07bec02e6088107d8a62990a810628d90b186c10628019bd001d2b6002990c41060d003290c41074f41aa70778c1cbd072fc1d3707cf418a7072946e819e7074cccfdbcc18700da64280436994a0185da64a04187c0628119dd841f8023257b008c569802305b9008bd6e40067f6d9328ec1008b1d650ca81001c7f76e001c724ba001c7d063f40071c1fdc02265790089419380089025d0ca0100888183200885ce802200618401ff7ec007f81950ca01001c710bf001c700ed84180401f9633007e01d0c8201007d99f8007ae003f728c1001eb800ecba2040070e803725c010019be7f4001c3f06598007cc4025d95c1001f2f062b0007cb002618cc1007a1cf801e777c007998a001e573c007918b801e3)) (cond (Nat.blt j 30) 0x1069fc18240769c1f2b7f7069f5da1fd40069d81e76072d02dc1aa007be81a7a0b1974d61b0418690074210041eae33606ce8d8800c88940b4069f41ef7069dc18b00768c1fa9063f6a5d50a410709818e8062b80075cc28096e3482c81a7b07bd41a75074941a2f069e5ff98e01ef3069c41d79079c42b019eb66e069cc032584c1076d818f00a1063b818736b85e606ac8187b5e006394187d061d01831063a818fe069d85ec1f32063a41864181bf6063067981ff9060f4187e84b961a042902063d01ea9063dc1b35061f80066d0193200c62150613718a81003718ca016ad07ad01933064b81e2c0b2200282a81a7307bb41a6d073f41a27069c5fd98c01eeb069a41d710a40678c1a6b076bc18e900ca642059729928106c9418b25bd06aa56dc7060a018e1063941a6d17266c6af07ca419bc061d0183b063d4186f066b4192b00421020658b186c10ad0609c21d0420184b953a041830749631a041e241b9064ada94006bfc1bc1cf5067fc2069a5fb818b01f00a2069ac1ee506994187e069841d6963e075c41f77062e418a1062dc1826061f418b206f9c6e019a4063ac18e8001cfa07ae81ebc075881bc1a6c075c018e06bc0bc64186c639452681bee075a9306fb01d76068e818ad07fa42b99f42dc507cfc1ee2062b818a1069a818b2985b32b04fab2e990e41063829d7712c1 (cond (Nat.blt j 31) 0x43c41aba07cd01ab4063b41db20bf06ac01db80b2075901a6e06ae0183d6ad077801a25064865f298e812b4067c9d0b286c15ef22506cf81bba0657ff079a01ab4069e01f622b25ff72d0be2af00523c06e0ee06adc1f3106ac418ea076bc2f01dbd0656ff741db36d50818fe0648819f0063a48900075801a6a06d06ab01db4076a01aae076b82ec187d0ed06ad81f3006ac1c076c819046fe694381df2067c81801bf6669288ec18e906ad01839076f01fe26be0c1922063a01a3f22300c64250449418237e8001d3e069a01ac1aaa076c81da606ab01dac0b9061ec3ac1ab407cb81aae681db006200dc61205bed744b077bc19ef741bf36661c1c2907efe5d74cac10720ac759642a054901924062d02dee5328ec107d7e37ae065a41b3807cd82d0187585b942a0599c1872429631a047ec00aa4e44e5754ca3b042a0ee42ca17719281067fc031905414fc001da5076842b9bc43801aa907c8c1aa3074cc1a3d06a841a7f0769c1870079fc1ea307ed41ee90688d087282c1a642109054063b818e97eb00c64310590f282c1061a01db10819441b60648c00bb06a901efe069f81a7a0768818ba063c0183f0670688ccf00074b41a37069ec1d7b0a8069e41da1061a81ec2e81aa307bf41aa1060981920060d84bc1ee30648435ea061a040619818ef759632a040069dc1e77074ac1a35 0x106abc2a84a81af307db41aed06bc418760f8078ec1970062985fc1938065c5cec0299094107a8be9884241070068bc19273a997c632a040075e41aa306b9c3077bc03258cc106aa89cc2944941aee07da01ae8064841aec061c41df4068e41935581e7e1b006194196e0ea065ac1b72009c82904901aed07d9c1ae7064801de50f206b8c1deb0e5075dc1aa106bac18700658c18e0077cc1e355c1d61181865061fc1f31068e02e5d06015001d9040107cac019505c107700c6515048d81b21066a018f15212e6139065a41a41966630012075c81a7c06b801de00ed07f06af81de6062bc193e062ee59728ec10fe06b9c1f3f07af5ae81ff339bbcd0718c8d1be8606a9c1aa5066d41b210d96428041b720d963280419350b20e9060a018e936375b964a04187f06b80193e4fe07dc018fa07db94dc18fd85b742a05fd80064e0907fb9ba8822f6f507906ae01de000ca630041eb7076e439818bd1980ae7430e8064c7e9950e4106c980075a41a7306af4186206adc1db70e406ad41dbd06298182d0f606afc1f3906ae41db1077943061e8fb13dc4bdfc81eef068fa5f28ca81376001db9070bc1d67069c41fe9068c418f352f341f59c0193b1ee001d66069c01fe8064c818bb063f81af45fa064b018fa064a818f2001db30e007f9c19bc06806d8c2fc18f8673079ac1974069ec023f071)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1078884bc18fd101e6e076d01abe069d4283673207000c6531042064fc1af92ae128076dc1bbd065a8197773206dbc5b019790ff73c06afdfa01aff07bfdb8c186b067a1cd5cd80078804b42834770065941bbc12c00ab01db106aec1e6f0a0cc2f84f81b2707e841b21064e933c1e2373916906798206f06488193d012079b8e738076c01aba06bf9a07899906b88aac2f44f41b2607e801b20064e41b24062a5be41e2c07ad8187d122101a71065b65cf186c1068f81b9bd41ba906ad8215082010170788c1abf07acc1c6b063fcb3c1dad06adc1afb582e84e81b2307df41afd06c8418a6077ec4a09129065a1987e990c241fa64319041d90820106181bc02d41895d001084041007410205ac42e5c42010699a5f18c681069c000c2c81af1077e41da506abc28270075433042e818b5064c000768c1aad0b006bdc1a691418310f7341ab513006be41f7306bcc187c6b6065bc1df10fe063b02825120065b5a06cfdbd018f3066d41969069903f47e9cb1bc5addc86a5d0c641064d5ba01b206b772106a9613654e81953c61b05c880075fc1aa906bb49077d4806ac42b04b01af507dbc1aef0a084196b083f01969581b3b6f0063bc1a600f9065901932069841ea500806ac01d7e06aa02ac1af2061ddac41dfa077c0637e084d4197473707a900077ac18e7075f41aa706bac7077cc6 0x72e590e41064c2a5908641a96430906a590c641079903a190a0106bc41b3b7be0609c1b2906bef6ff2a681241f66060f41b2e0fe87580403fae101e8fdb6a07aff2a681b64dc3b0403ae59010eb64280400a1a01de606bc019720fc078e01ab0146072a019af0fd066e9bbc9b40495079fc1de506bbc1aa60a19dd8c284197106abc1e33160077a44fd4f43a1d0a017630632c5f4d1c182900ca63704699fec1e350f906bbc187906c8c4060c81f3ba32c30b068c70c2c1066a83e019b56ea268001de006ba81aa13c286213a7c196c0f6061d9d8019e81c1de607ea01e2e13b0ef06cd81fae061e81e91969930c6c10e807aac3a929c00a1801dbe06ba01a7f73c2c7381e78061dc1b2207ee84e1d536077901fa6078b04e43b41b3407eb81e8196a06aa01b2c06ca81f2a078c818fb0c20f40ac13a061d1b9c18f9061d818f7069f40341e77066a44e819a3064b01b6b00283e076f01ae6065a01de207e901e2a137243ac1b3207ea8c079d81a7d73a061d41b2007ee0506ca819a8064941b018f9101e3606bc19c02139066881cc1b7800283d076ec1ae5069f04d6a5d0c241649065983c01d018705a47200e30e50019fd06da418f4065fc4d43bc0737132201e7206bf8acc4b41db806b881b2606690019508c1123542630b05fed9a81b2206bb01aea07c8819e5064c1d3658e810019a0) (cond (Nat.blt j 35) 0x41ae9064c01dc19b40a2a8032a5c41078b41fef07a8c1eb90a2c4690196ba965439043b659601181b717f45ab065f41f2dca6542904283006299e941be0068e41974067a419e706b981efa07eb018e8cb042c1975ba3b041ab4068c81f7a07df81ff8962dc1b053a4192f006ac1c01eba078801b2a06b845064a01979067e81964067b01e6e065a819ed06f0a28819ac00a9755041b6d078941fe71a607dac1eb707ab41e73064fc192bba6ca3b041bac06dd0196e064ac1fee07fb019e306d89ae8282a120073c01ae0064dc1978081da807e9019ef070c019f2065e40077f41b2706dac1eaf06abc1a2d0649c192b001b01eb6079a85dc19e8069601bfa083179065b01bb806ea8183b065ac1b68079c000ed0618c1f6706d9c01c287c077e81b24066984c01e6c581ea017e06a07ad01bf8078801fe2079a05d419c4a41b7007fa81abb7780b606b90206d98360186107dc81afc54007d941eb1079b418bf062801ce1062cc2fc1afb064c819ed062c41ab82a0722001e66173077f81fe006512706db81fe650506fe8036e59c13c2879077dc1b210668c4b41e69079f41ab806606b841b637e6060f0183e87b964a061ed90a810bb06bdd2f419e977506ad09f1bf80079981e6216f06407ab9006fc81e7c079e85e01dfa07ef018448c1b6a07f881fe4077d01afe06d881e7e077e0287e (cond (Nat.blt j 36) 0x41a71066e804c2ac1ef5548632a061765d281065f419614bc067ec0078e01b6207606eb01931287941bae0a0a0197118293d06e901fa4063c21658c6811b706e9c1de107a946c84a01eb92370668429c1ef11048c1c31065e4031d09c107ef1c87282c10719d18d1bc01e106ea8282406e901e3406cf81ba8064b420a407bb81a201b00689c19a3066edfa019fe005078e41ffb00cba3304a0a207bb01b7832d065c01a620648079c79819af0658e612e8ec1849732a0419f10a0803066e0196907ba01d2206bdc01c1fc1ee932a07aac19fb0a2fc19b80c196d064e018fd1e41e606580197e067c1f8e5f728e81066d819f807b981d200689003280a2f419b606e941e3307fcc1f41ee706799a840329cd411019f8079e869c1975078c028ae07f9830b96328041fbf07f841ca36be066cc3a41e818e806ee41ded067b01a606b906cdc197c32337e1a7067a80067d81e781a5065cc1fe40a2e81e2a06cd01b780659c2e8207a07b901ea60a2d02cc1f3406806dd81f76076d019a406afd0e038c1fb0070f11901ce2065901b6e4ee0a0981a3f0659419a8067f4df41a20001e2906ccc1b77078bc1ff1079dc69028ab06ba819b5078382079ec19ed13f1241381a5064c88ac1b7f07efc19fd07fe419f20fe07ec41962066841966065903fc0067d01e76341972067d41e01ee2078a01b32 0x106e80d917069a81f6800b984004db48c4282306a8c04c1ee606ef860e207cb0186106ed8287e079d8186236d068f81ee01ed066ec1aa70087534041f7f0a0ac1fa3006532305ff41aa007de0e7fe2240bf068c41ff017a0a2ef67b1968100db953040068e41ebf070a47a818ac001eba1e71828fa079c828320bc07c981bb2078d819f9281a6e069b01be20a0e81d82901bae062ec1a26341ee0060ec1bb00a1a01bb8066d81ee8209069883ae5d601068f819740689819a672807fcc18b3226a64dc3b046901fecb9eda6a041b3e071e51de5f68ca81002dc1f2106eb41e31067d05069a41ee3063a4807aec1bb3079b4282f1a507efc1f370a6b32c30b0488000b507bfc1e6b0a0ac1a65975dc3b041bba068b8283206e9800b307bf41ba9078b419e0067c0407adc1baf33e079a4282907dac193a1f7069cc1feb07fdeeb718e81067aa62e8ca81067a8282f06e8c033b06ee01e660a0982c01efa067e5ad01a2c07ab86ec19a90a3895381ffa101ff407fd81cb86f306addff82bc18fd06fb81ba4069d4283c066c48886f03078a8d066d01e220dca32804058ce5988ec43f019fd07881bb00068a41eab1b806698b07fdc29623d50ad07bdc1e3d06d9c1eb916012e07b00ca437047a41bb006ea01bb2064d41fa80a0b018f406eb01975187b86f05086e01a2f066ac1a3206fa81a26))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x4c06de85983e41a76069c4010840c10a6b82841ea906ecc1bf707bdc89019e60ed066e81a2122306fd41a3d0729c1cab07fd45e42bd4b81bbd0658458419fb003dc1a74281a6f0a00f807d8820ec068805d81a3c003dc1f6106fb41a34069841ef522207fdc906ddc58c5e01f290f60a6b01ead0a1bc1f2307bec282f06fcc18e40609c8236069a428e5f72928106e97290842411079c18ed0c6d01ffd06fed0870c2c10a1c86f01be60050f307cf41ba2c642109041ef01fd0f11e707aa0286806a881bf80a1c01be4606f018f1064f1906ddda4b007c9a5f690a81001a6c081a6707bd01bec26350282807bb87ec2922069a41a641b6069d018e8327001ea50a19c1ea30a4841801ef31bd06fad33943060a09c28232390a08403f28d4106ea81a3f069801a610699c1a630074214041a71067b401d504c1005421004007bd9b07bb81be61c1fa2063f03a81f34061a41bbe0a2981c81ea00a1881f2c0a3f02924069981b2c066e01aaa0668ea5950a41165d30cac1066825d298ac106ce41a3a07d9c1cf2e98864107406fb01ff20a1901d94f819a4004283941f2f581ee9061901bb90a2841e79068d8d9028e006e84d941f690c8cc00c90e407cb9507ba0186306ee028700a280dbc1bec079e8283a068b5ba01ee21ef079e01ef00a3d818320e3067948d81a353633e71f00699c28bf (cond (Nat.blt j 39) 0x4b138065b87ec1aa7673069b432ab06a88192b1c192a201c310a184283124197d06fb001282a707ce01c30004cc1f3f068a99c4580aa47f40318c44107eb803bc13107dec1c2706322e069b81a7b0a58c1aad073ac1a78069f088c8ec1c7d23d06a9c7dc1aa3081be01fb381fad0029623bb13007de81c2606222d06ab01a77071f01aa6069e81a7b23c1f606a884cdfcc1f3c07df85070d828ae070881a69069f52f01a6806dbd09d84281061e8031840c1061dc283a973dc1b041be4065d4183d0a0a41c290103b712c07dd81c22788a41a76069dc02150901065901aa7069c81c7706a848dc1a38070cc1ee10a2841a740a28c1f375b21c1a304af0c28a97f6069e69f719281069e4186507cc8a801ab366a004a41f7306ffc1a737ec3b46c8981ebf07cd41bfb7750fb9748041a75061cc03eea50106d981870fba631904007aec287b5ac3b012507dbc1bfb5c8881aa1069b01c71069ec1a6f069c04a08c41a621f77657e8070b41a6e642c31b07f190824107dfc1be306ace95370ec1069c4186b0eba758041a6f061b3aebf1ac1b9eda5a043fae620100f0fd07d9c1bf307acc287507bec8a01ffd06df42068fc1a6a079dc1bef068e8287b0708c6f01a371ef300381eb20a1c81efa22707ab81eb00fb14eac1bb807c9168c307c801bf8063901a610ba6428041a7b0030fa07d901ffa 0x1066c8027016706fec183a066b01c2a461464062fc0081ebd0eb075464401c3f07ced5d9a881ef306ff41c6107d849b81f67068c01fab0719c19ec16307eb4293e070d419c1fa5064e41aab066dc1ab0065e8197c06890197b001983a81f6026d48e2782c1c3ea64ca3b04706ef030a1a41fbd130972c31b041db27f900fa84fc1fa9070d41c48f0c07d841ef50a2dc1f3d26a3c7f81c650a2f41ef3201c3b0649c4881f79064d04844141bba062b4b064d819a5061bc18be070cc28eb06307dac49c3ee16d90a817f7065dc1bad2b45b60e875280419a7070b4193c001c28122120004070dc1f392662c18a91c193206684186ba64c43b041f6c064b81b0192f3e513a07e901c302371c1ef00a2c87e41c600a2e01c2c06a91e07d98297857e6782b0065cd9a419aea42c31b04193807ed403e313807e881c2e06a2352a0141f3a06bf41eee0a2c01f36263207dc1c3e0a2d81c2a06a89c0e007ba01bf2070d81fa007cf01a25069981aaa6760819f906f9c19ae065bc19ac065c01971004dc1fa13e207bb428af07cd498871f6070f428b5070a41a70070b41a48d09fc407ce41afc0bf07cec1a6506aa41a6f07dfd4cc28330c1f6323f06a9001d0c4c106dd4197c065f803e013507dfc1c2b067232081eeb0a2b41f33260147d01c3b0a2cc1c27069b81a7f641f6107ddc1fa30a59c1969)) (cond (Nat.blt j 41) 0x100c07fc002c1ffb00a0a2b002c1f6100b07d88030292500b0a4980341f6300e081fe000f2b1010341f6e00f072d40381ce200d0738c0301ce400b07dc40281f7200907fb4020287e0072b70062b90050a7ac0101828004000004f04009cd0007ed01f2607606ed11070b8c06884207788182b0029a31402a5c8c107c90f070b01f6e27b2819380a5ac1efc17007ee81ee2063bc1c640a3f1a901abb27c0a4e89857802d01eea0a20f83fb06bb01a6907df0182b237fca721904192d081ab106eb81934076b41b210e2062b028213ea062b41b34001f22341c2a07db09e48064d81d282780f607de85b41a2f064cc193506e88007c84c070a41f6b2781c19350749c9dc5b41fb70a5a01c3f07b9c1c43d41ae918306ae801d0808106ab45ac59c19312e000a0a5985ac1fb507bfc1c27156ec1ae757f07bdc1ebd063a81c3f0a4d48f262994a8106e070f028f65290668ff19486417b53f407b8c365c820156c07d989cc193067c06acc9d018e80ac6fc0a794296507a0f0069841f7407ed81ba7064b41afa062c41ffa062ccefc186606cb53891bc18a63ba064981b2900fc8607b85bec59c1fb10a5881c390790ef07bdc1c21071941f73071ac1c631b5468067c0286307ebc1f6b07cfd456357a00d9752044066f01cf42700689c1aa806e9658f286c1081ab07b47a90a3d41c290719c1d6f (cond (Nat.blt j 42) 0x197c532a043072841be0071fc1f600a5a0297c077a018aa3ec0ba721804007a06e07406d0720a90ac0dc63180418a507aec2aa6071d040a5e42ea1d201062841fea84a932a04de800600a5075742a01f81cc1c41c01b81a81a4191f6c1c2c070ac1c2a0aa8eebb2628107fad30eba7480429ac070c4007606606f07206b06e0a506d067781ec1c01c75101c360aa80907acc23c1c6e066b41c28070a41fe7070e920a6ad1001d41a1d06606d07f0a1071d01c35071dc1bb6071d41c3b0a5c81c28061f02a58c601013065781cc1c418df07d06e07a541a82881c01801901ac1c72060c419ea07ef01cac00a9742043b69d2010a97418043b69920107bc01c23325cb146c107aac606fb818712e92f307ec41be206f8e9f658e8123084d963a041bf607abcc8029690a59c2ea18e01061a02a372f2061da93718e817ef061a81a3b061a01866001981c41a5c06207806e063209f41f3606ea81c3184a972a0692e5ca81065f8297c07ee2eb7262810ba872804006106c0a9b001d08441081dec2777f007cc0187d013699481bf6071ac1ea50a9e01c3a06e8c01105a99314ec100251006fd400cba803819c1fa2010075d4041f06fac03dc06fa40381dee00e70032548c100c07884031906e9c02c1e6b00b5c1c2c00b072bc02d6070a00281caf00a6c182600a741f7900e07eb80341fbb 0x400c21cd460003078ec00d60740053829b90040bd066721950b040083941fae002301c2d002553181bc008a0a90033039a9f718e81002441dc0082e028230020f4076c0014c06a0050a961d254ca810030ad5818f20040ba0e507b0042418ec0034818630020a7800083ac30639c00a33c2c82e02aa5063941c3607bf81e64003a4390e0ab0b11029b7063b0282d07ff41c35079941c6e0620020ae079c0008d8000e62c2c01e438423710a6f018e906ff81c740a8c4186c001ec3803883941e02ac2bc29c2b41f82b82f92062f018bd063841c711cd8402a1d08106391d2a58e81067c403258d410719c1ef2071a1d2a4ca8187a932a0418bd06e9c18bf062d418eb001e42b41c829429c2a01c6b07a941dbf34e642c50b0418b20a8e03941afe0ba7208041f6f0a5dcfec1df700307907cc80102981c7e0030a55e10020a4072940202002801f41a81b42dc2d02c82941f81fc1cad974c51b065d314ac136d33132e076d41db900a7644041fe8062dcc8418ac062c01b202af06bd21ea592811d9314ca8107d90296c0a8b0fc01dec001d01a82881dc1d41e82c41feb072ec2a7e441ca14900a76318041c61302a5c8601))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1933]
      cases h 7 8 13 <;> decide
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
