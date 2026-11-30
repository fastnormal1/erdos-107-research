import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,true)],[(1963,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40160f93210904013ec93210904013c983210904013a97321090401389632109040136f532109040134c5321090401329532109040130943210904012e54321090400a40dcba980400a70edba880400a00dcba880400a30edb98804007c0dcb98804007f0edb8780400780dcb87804007b0edba680400790edba580400ae0ed87580400750edba480400730edb7480400a80fd87480400a60ed874804006d0edb5480400a20ed87380400a00ed872804007e0d8732804007c0ed871804007a0ed87080405ce00fedc504054c00fedc30407403fb6c010166c03b72c0100600feda50405c03b6e9810000003bc100fed950402003b7254101000edb94040240372e48100000033c100edc850402403b6e10100000023c100dcb820406003b6610100000027c100edb740405403b65d0101300ed97204044036e5cc101500ba9760403803b61d0100c00dc87604028036e1cc100d00ba8760402c02ea1c4101a1003661cc101800000ff0403661c4100a00a9861040000010f0402e9d94101500a87630404c02a1d841011300261d94100f280261d8c100800987550402c021d95410090087653040000001f040261d1410040087647040000000f04021d8dc101000c321304038024c854100c009321304028018c84c1008006321104018014c84c1004004321304000000bf0400c840c1 0x1008ec8da61d95241006f46d3fb724e41006ec6cbfb714e41006c3fb654e41008cc8ba61d94e41006d46b3fb710e41006abfb650e41006a3fb610e41008ac89a61d90e410089261d50e41006ac68bfb724a41006a4683fb714a410088c7fa61d94a41008847f261d90a410068c5ebfb724641006845e3fb714641005dbfb6546410059ffb254641005cbfb614641007d47c261d94641005dc5bbfb710641007c47b261d90641005cfb7150641007a261d50641005bc59bfb70c64100593fb64c6410079c78a61d8c6410078261d4c641006fa61d0c641005944f3fb708641004ebfb648641006f46e261d88641006da61d48641006d261d086410069e61908641007984e7b70c864100793fa4c86410078bb64c864100783f24c8641006fb724c8641006f32e4c8641006e869261cc8641006e3258c8641006d85d6618c8641006d068e1d8c8641006cbb14c8641006c32d4c8641006bbe54c8641006b3254c8641006aa614c8641006a3e50c86410069b250c864100692e50c86410068a610c864100682590c8641005fbd50c8641005f3150c8641005ea550c8641003ac38bfb724241003a4383fb714241002fbfb654241005844f261d942410038c2ebfb710241003842e3fb70c241002dbfb64c241004d261d4c241004ca61d0c241002e42c3fb7042410048e618842410058bf0c84241) (cond (Nat.blt j 3) 0x5da150e8100cde9d2d4ac100cd69ee58a8100cce9ee50a8100cc69ed50a8100cbe9ee4ca8100cb69ed4ca8100d84cf21da54ac100cea1d254ac100cb619254ac100ceccda1da50ac100ce4cd21da4cac100cca1d24cac100c961924cac100cba1e590a8100cb21e550a8100bfe1a550a8100ca21e58ca8100c9a1e54ca8100be61a54ca8100c8a1e50ca8100c95da14ca8100cd24cb706c100cca8cb246c100cc24cb246c100cb94cb246c100cb10cb246c100caa4cb146c100ca18cb146c100c990cb146c100c914cb106c100aee9ee1068100ae69ed8868100af6192546c100b9a1ca546c100ae618a546c100be20ca546c100bd9cca546c100bd18ca546c100bc90ca546c100abe18a506c100af4ae21da4c6c100ada1ca4c6c100aa618a4c6c100aca1e54c68100ac21e54868100b910c9946c100b88c995068100b80c87242c100af8c87142c100af0c86542c100aa4a921da4c2c100a9ca8a1da442c100a821e54c281009fa1e4c8281009f21e544281009ea1e4c4281009e21e48428100ab0c85942c100aa8c85502c1007ec7cbfb72a241007e47c3fb725641007dc7bbfb719641007b3fb659641007abfb619641008df2e9d9641008f7f25d9641009a6ea1d96410099c98be61d964100994983a61d96410098c8fb261d9641009848f2e61d96410078c6ebfb715241006e3fb655241 (cond (Nat.blt j 4) 0x400fa7328043e9d8201a7dc93a069fb64e811e516d16900c910304cd801f1cb95409043e02c8db01d90ca0100898dd0af04b8dc88d061ee5710ec11c8d49206b44dc2bcb28c00890dc8ae84b0032e4cc136f2310ed0e700c9431072e54c241cb95319048c0194c4201b95dc4b072e4c424112f0a71a50764218041d884201421530b0403bd3b4edcfe9b0403bb3b2edcf98b0403b0edaf98b0403aeedfe98a0403acedfc98a0403aaedfc97a0403a8edfc87a0403f03afdced87a0403ee3f3baed87a0403f1badc87a040420a98b97b0403a737eedcf95b04037ced8f95b04036fdcfb95a0403aba7edb5a0403a4a7dcb5a0403a276dcb5a0403f7876c95b0403bfa76b95b0403f3876b95b0403ec987a65b0403ef3ea876985b040371368edcf94b040366ed8f94b04036d364edcf54b040362ed8f54b0403afba7dc4b0403e3876c94b0403e1876b94b0403a9a7b964a0403a7a7b864a0403a5a7b954a0403a3a7b854a0403b73b2876954b040339330edcf93b04032eed8f93b04033532cedcf53b04033876dcb3a040377a76b93b0403ab876b93b040373a74b93b040371a74b53b04036fa7b963a04036da7b953a04036ba7b943a04037a874963b04037d378876953b040376874953b040369864953b040377372876943b040370879643a04036e879543a040361869543a04036f 0x41a02e0f84da47a5d0632690627c046827a3d188fa018d4cb042c11f101181191198ae90989f098960c9907c14c7102c13f73bb482f131a91635971a13af0b300ae1091098b982e02d018d92e832e442ed21e85535804e94714a90700fe762805dbb656810bd4a50ed762805db7256812af0e143f2b33ff2e12ff0097653045f05d82881d5a3780b12bc065320804b86e5b716c10fb9648041983ee4ca0156e4f706c11418c3e654b706c10a762180401948401010a46cc5b50bcaa4fd540ac2ff1b9202bc1d084201230642931b0550b0c6c10ed8628042a190a0186dc54a04042c2a23f03ee16634cbae570cac122d3a50a12af216530a054870c2c10a86218042001ea1b714a811a80ed864804000c953304a8c9e4f94f9c037145013a400c5103048dc40e3b95dc3b06e570c6c12eb009b81f91b8371d8a0100c7653049800371850137d00c6103049c0ef89f8dc029d882010a7610804019480011f1952c10b041c03ee54a0106d06c006a170108d0ec03fa5d010703fe0076326045bc4c4bf402e50d410fc0fa0feb878043b69da010fea768055a7fb93a069fee52810a7320804d17e00d943505dbb64e81b8ed93a06e3b652810fe7648043ee0ca010fb8438049e4dbcca4190842010a7432804afdd3b64e810fe74280403ee424700372450133f2a4cb042c11ec76dc93a043b5d8201))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1432510b0402bd1634f552b0a80a92b300c951504032504413a74673a50b03394a73ef3331635330e70e83273351674b94bf4a500dc8600618b706c1463862c10b043a068802e54d41cb95219044dc7e88d89906f82b4f3be0b207642080550b042c100cc51fcf9ccb44fd2d4fa52c403fa610113833637c5680ac0fe8628043ee18a01b86dc5b051f45ee1d2e4ec100743260432a92bb272e5506412c7e1190a0a3420142a001314e306c076320805286ed93a043d89950cc03264724743720a30a864380590a546c13f6cb9510906e57706c1074320804c994428142c0630ef2802fb12d1274b94ef06c06d069455954991fd2943fa612012fe46a46c36a3fa36233a32048032544c1265b92c51b04032548c148ac47f48ac4841d153ee4a81272842951b045c41d43b610a0186dc93a0613724e81649d03ee58e01b96dc4b04026190410a964380402a1910127f0a843280402e90f94e907d07e2bd46f47547b2ef43b43d0622ad1f9b9dc63a04d3ea3322f82f013000c9503058cb142c1b93c51b041cc032550c1b9c543a04c1fd173b96c53b049685270621950b0418c1801841906bc387d50c824123213e86dc43a04046a1fa0ea0674200bc2781741ac86dc32a041a404f44621ec551b0b890b90c11b9dc53a0520fb96280520096321042a18ca010a76328044a424440e30603fb1f5 0x54b14c14c82bc6d1598ee8fe03ec025951c10b90dc964804ae09d83b6552010b93370ba288ac3b69d20117226e26a13046e00d953505184ec43de9db716c10ea42013d2b00a742080429d08601426310a050994c681c9531090405b20ef00c965104db4dec6b53fd494288dfd3ad3b51fc3c0f8ceecea428c2942e0a84accd94ba43e213718e810a60a7013f548548d148f84ee4e9cdfc28428c4942d132f327f27d26326b109a4cacadc59c7fc2d8ac4d8cb9c60f60b094dc63a049e0292a3b652812e30a40ac0a602e5b152c14524bd17f0a7210804f26e014943faea601000006f04dc468d3e50b53d53ed4bd5941e03fa60e0117c00fec9504db45f55b43faea20136a0fea8780549c3b6a1e0100feca7043f2a1e0136e4ba4bc3ba5a6384983f02ec3f42f0cf0da86dc5b06a3b25a814683b03a837636e0a00700720a3a86c54b049b48e450be07e2b527f0a40ac0bd962c51b0659314ec116f0864328052b004eb4ed3fd2af2fd54fb93a0403258d410be1bd07106d07206e273231070642c51b04bcaa3719281074015d05a93f14c82bc2c0d8803ee610133d16f4e74ad4af0b00ab0730630b206d0b34445ab1670b70a86318051d06b003254d410692750e513722700cf92b0fd05993e14b82ac2b0ce85b13892a8ad8b80518eb040ed86380438cfe428561a925b16022522b1e7137) (cond (Nat.blt j 8) 0x156b1a50dc5328044f0b806d8313f16086dc53a047cc1d85dc88470be2f7015f8fe95a10812d8ea82f83c45e0ba03016bc1b8fd489d5f52c55e55fc3a8884fe5594ffc18cccca1c6844e403150d41954c53b04af4aeca843b47847c69f71528127c2be0eda728045ec3fa192012f00ec0ef52e16d016b57946b0fbc8855ccfcd5850850c500c01d0c90147a2fc2b84a85264b80be1bb105888f90c84d86e06a46d405a70663ed1ff57732b009643704fd9a5aa5e21a95701f842e18c0065320040258c8c14aa0064320052cc2c51dcacc02550d411b60e72720085715753eb5375393f13f916406542180419d3f94a0bc8c804d44d832742701efb95fc3b047a45d0bd53e45a93b45bc5a45b0dd45b85ac0954dc2b065530cac1466628004a003254dc15fa3ea38ff15e993e01f256a57e3e45323f234190c82011bd26d3b2550c641c954219048b4190c42010a75428045f448e9fb65681954dc3b0655364ec14e017300c5303064c70c2c12e236000a7624044bc1884e803be0654328055c56a45c0ecc794edd494fd4fb45f448c5cb9543907655086412210065420048014cd4e4ecd3fcf84b8c51300b0482dc22e92790b317d0f92394bf0b200ec9480ffa54f706c11b24bd23713b350994428100f9401d909813ae4fc3bc2764380a76428047e46b46b81e46d06bc6c46cc3d005be3a81ba (cond (Nat.blt j 9) 0x15f90fa0f60f74630fb6210fc0fd0fe46b5b92bd4674716a10feba68058909e09c85b58f18e97b888d4883d1300cb953046dcadcad46d83b5d8e010ed7648056dc8913acdbc01d8c84133047cb8dc95a069f725681202b82882990ca0147b1faa6b854a043f9d5201008543505d7b64e815270a7532804052d52957fb8dc94a0429884201a6b843a040298c901019a97990d09996f13c16f84ec3944a49817c83990e16916992914e069d9c17b82e90982f02b4c53447c47446243a16c13c13e1e016f3b23ae33836e2fc3262e2286d48f4c808c8e90ee15f14b037250e0123d0e02af942c51b04eb8029cc90132db9dc43a06a3710e811af125b94c50b04cb82a0c82011290b92ed632940b0405af3310096425044accc869c6d15a8f885a0af85b06c405e30a242923b5b14e5433559ed3fc4a52dc62790a147d2b700c9545053e0bd85c0029d8d013bb1ecc95410904c9904281001f53e84910908d96b03e50a15d90b9198c06511a4e43b84e80fe8638043fa1bb152812f44fc013dc4850848cd6a52f401d0c8415aa4245701670c69c6805ac6880324c4c14f94792f31ae226339471371005959c13d03f92b0ff88c16992e96a10895c024b85360ee2e61bc0e5228010855b40250c841009432304ba458c1e8b2fb2f71fab9dc54a04cd13d0db0bb91b088400f90723f922b5a14b53fd569 0x5cb802a10881a42b51b0692e54a811fb00cb51304036e54c15375356bc1a5262671277a4b962a04edbf25886411ea16601a901a099d9a4b732a04fbe93724e8107966a00eda420599c03f6e181b8fea4a0402e1d0010139d8d55f401d949c16fc4ec1304fe4e44f45325e66fe00a76550402a1d58100a75440429d482010a7521804029d88812aa0fea62804b007532305690029d4d013a33a127e0a87428058f08806f5a892b8bb15e1288036e18c14b1fc951090692e18e810dc974805d0a546c100a4324050013b429d5020100953220488c1900254c8010750a85328045ce4cb0c2c127ffc9520907254842415b652a875b93b056c56e4af40150c0415fcb85dc3b04fa4e854d93b04b069a4b852a042990c2010a42108052f44983ec01311326bc4ac0f04be4a40dc984805b4a55f15f34b34e3718ec8fd4a4eb4da5bad4ed4ccce4cec98c984d16756b5375b91f558f84ad41948420106a273b85e93b069ae14a815aeb92dc1b0614b706c10ed8548069bb61681a7ed85a04026150410fea648042f6992e4ac10ba26301aac8cd1e579ce854bccbd7a4cb48d8cf53f5abd1fc38d2c4bad29c025d954100c97550479544c96642a9b7dc95a054a29add5281b7dc93a043b699201a6b732a069b7256815c2994ca015b0002c43b5d5201212b9290c34f9854219054d48d905a175dc93a040)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x100ecb92057d9e914f94b02f1bd87bd4e07c55986a95b9de03dc3fae92016f15f14a713d00ec93104db96896d1b91b887c97d82e41e143641700ac2ae0ad93c532a04a808a4cb0eacea59a5ab4be4bec694a851ecacae1b64ec10e01e55b60b30bd728541a04f26928adc41bb853dc1b059214ca811ad56f3e317a17801ae00150c441628531a06a16e4ec10ab0a85428043cc2b02990c6010ad5bb1a50219364ec186d954a043b85bc3bc5c6e17b0ec11af728531a0406ad2aa2b33b11f7a4b862a042986ad6d06b06a06a8052533572576153117556328b4f96e11bc52b67762b5f13ef1603b53253f3153c53858fc3718ca0126e00c963704dd6a3725a81609ad8988c9bccab807396b55ed52d17113c3b13213ef11484cc5c85cf54fc61d3d549428c6ddaf46e06e46e949d9cd9d55cd89c9d9cfccb433376a72ad3ed1fd2272f12a03ad091bd5ac6ec9e0888ea4020d248c48dc06b35eb52b16f13a3af2ff3ed3e97710094322054919c8032e55c14fd32d6fd73953b0dc754804031d94414ef4ff07d1b16b71b21b31b466d56d6217394f75b3fc95219041a403250d41a8dc94a048bc8a51243b690a0148290c82010c5d4b98f881859f0199b9c18d5887f69db656c123f00e80df8a00eb9530426bf4eb7c027e221222220fe95109054fd4f47e05ec8e807284f40724f6662265 0x47fc5c4e995bdbbe614842414680fc75dc32a0407b21745fa32777d1e30c6fd3d8037215012407387b067c6f83f63a11e36603a20ed742805d3714e81011e58bd6d5c8c5b508dc9d085de0ffcfbdca5cbcfadcb57b42d02d568d78dcd5cec0371d80132219199ab97d96f0032e4c41854c93b05146a6306bc3d7a0898300c85330553ef675348b48b88bc8c1e01dcddb7216815bd5ed5fb72f4f318c998cc91f70c8e0a4614f246c112622d128016edab5085942c132d229853c90b04700c812c9398c0d4f1af1db70ca81435004945ba14b246c112601c99cb1d214ca810782213088c04680076432045847910b458852c74e7292fc1d87acbe48b11000369d801465007643104da84f90a109ae1724ec11e9b71528176dc53a0550f246c1543c90b052fc6f12dd4c7242c11e22f006d2088c05a33b700cb533058f3e550c641f954309051d1db14ca811b62ebf953109048590c2810661fc01be1299ba9bd9da8021d8c412b412a2b577a0cee4ef4700cb951040000003f047e8000017c13bd6b3cba65490405373a37236eb7a356b53f3b76b96b51b65633f51fc3650641ff667575963c50b04bc8888a8c0190c0c142f3eb0a743080400dc862804b885b0a895a0efa1b150e8163901588dd1cbd0a16c16a82ac036e54413af4212a732426401bd87b47b96802fc3e17c003fae501) (cond (Nat.blt j 13) 0x12a81a30f21761751be00b8096aa732776758b1b906bc182a5fc43677e1c9c8029d90811cc241e42f068c5cca2c07746d1a9db18a9b886b57a17e90d0182a0eba86806eb72628176e2bc06099de92929ae552810ea7648049b003aa1d01194841cdaa5cac0324c8c1eafc98a05a842d05ec5afaff26281a6eb85a04026e26f27027127201da505f173f5ff77123c2bd3f147b6a726500a7644053e90994c28126b0018204247666260ed343b96f0394f5ba7745225ee73a73c33d4267a67e643a0a42394783e81a800c6431057f424b14a13bd3753786a35f76634f533e2681eb26636546f01d90b5ec73a4382374763e67380fc772520342881eddb1de0b9439d8ca011569d4852c52cc014c80413b4370367cb952090423221ef46b6e562d2fd2ed1bb01fe9da12b8ec9db1a80af9db93f91c8f89d8075e87343375f272633936146a23601fe5dad9fce851c4f85cfc65e77334330f77353363ff77f767771fdb953904db8aa0ac8dc57c97c19f1ba99c98f0cdc9853c0be0d987903b69c60123e57146723332c1fb33e537e7fdb6a04d9adb714a8101fd81d6629d96810737ea01781cb85e10b0c9129024283003f77775bf72d17742b37c42d7317a24293f97337b77375f71727f376367732c3b01794e71675775ff5f567377c6b96216e517d1948d3ec1845f84d8e0ed8528069f721681 (cond (Nat.blt j 14) 0x15bb2ec3bf22f53952326673f6a7432c50b04be4df84ece9407b90a06ad457bc18af6617ad7af061e51e5fe5f95f9c182452f218d52b5ead192e57152c1b95c94b0402e551416367606ac66e66072acb9421904bb8032504c14385265622f057233537f434532c40b051843d56f407be5287b20796a6297a018a86784727f2061b9ff418323f737e0a764380548d4adc95c9ddec7b48b92dd2e46d91cdeadafdeb6e17252c110367a1f575dc94a049e40060b9eb81d59d1481de06cdaf03b5d4a016ff4a9061a5fe15edd7710e8176dc43a04e81adc2b037214e010766fa1f501ea41c18dc227b01ea01bd8c1df98b91a19a01c57f018c183e37459aa93d172f27a67a406047e7a0305b81852d99c1999026f271dbfc98a04abc76b35376e57636a952e4ec13f71f46ba26ea6b542a043a950a01b54dc3b051bfabf6d6813e8009a09ab2550c241460060d8e7a00676287767ae0ea7628049bcee4df46ac019080810b40cabd6b03e48910a83c99f03cc40152e743d060ccb77d63d0646257736337a57ab3ef6a372f28452f52d18a84750def2550824127826663a1a82650b22a42ad5aa0f72224280f067a0f1854dc3b040487fc9543905e84fad9fdde41811bddc58bdb9cdc57b57fd0e4182f1c87752e36397a773530fc1ab5cb54fc46616373ea1bf2626a92612a10ea742804029d0901261 0x177f6bd6a567f7ed70ac48e9473b62f6653ec2535b915ad5110dd802550dc13b54ec4ea7624e83ec7f02744300af4bc4b87782d0fd1a1fe14cb242c1305c83a07dc39dc940650006432205fcc2e92c5ffdccc8d90a50a99a5ded985ae4ab52cc18337fb062d446bf4b95e573f00c6435055800371910136f46328fc93d4e85f84e899c4bf0ca8ea8cdc0062a9fc02ddad952aa061c1ff1cc08ccf95381ce92b909909d998183b7340dc863805ddd8f4c6777e33e6062bd2bc182f7f73e84c853153d874b53b04bbdcf1fa0bc538037255201b86c95b049a90992b9db90d5fb98cb242c1862c90b05d3718e811660bb1eb6f900435fa02bd9c1ef9af10e8dc13d8dc4db8006285f9c2b99d432b931cacccd7fdab4a859bdeedef5aecef818a77ef6e12783e05b32dac61b7256817345342a343836e4f436f36c01f942b19cca5fd6e17f1725007632305ae129018245fa190a4989442d6bc4f6264764263f9541090429d50e012274a87640dc543805507242c101fadefc299acd7d54cc472332b66d5f76677b5061fd1fdffd8ed2cdec4cf98fd4d4be1cf4bbc3b95c51b05aa8be8f90d8807bd0a4765098adfa5bf5fad6ed78cbb94848c407bc0a36647b07b26b047c7fc7e86fc7ea517c89854c0473c73a7a87384ee2ec4bc3001d90d012b66374af33c4697ad1fb32863b62f3612f45e35b9))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4006907007406a0a40a20610630a006272723356f2519d7b467ed36d12356d53d061dc187d343721c2015e67e62b327f6e67a400db923043213a91e89ecaa18ac5f4abdecc68e9b7216812b027876217a01d06a0a007e06c7c1c0199e07a07872322f56b1518d7a403e551417e83680fe5680dc87280469dcd57852e8da8cfcdc4ae958c585ccdc94cf93eed5324ec116b1a95f61e93a51e81ef001f01e81a0191b06c6960626ff22b5677b97b76ab6e12f11159465357b3061d52f07263209d43f954219042c0d9cbc8db9da80701817501e81e01881999601ec1941a9b6a9fc95419055883721d2016bd6fb2275637b52ed0dc873805eb8029cc8817b152f061bc8f40290c98126e77c4b5326540a04193b77732553a762a043b694e017b90e007b4ae531c86f95b04036a14415232a813943d74d863a05fa2153242c10a85438069f6152817e34b500906390025a6bf0095c036a58c100806622c00760036a18c1007593bc0193b001818d3c4028185ac002c185ac403d4c0039adc035ae8031ba402dbe0029c94025ee002018e9426007063b001818ed009000004f04021100dba9104018cf00199e401ce00dba810402024e80070628401c300cba810401818a60050629c0141867004061e4010186c003061fc00c18610030619c008186b0018770618818250608dffdfddcdc2f818b7 0x11ef13aa4b853a04ef8c92147242c107657d2e307a642851b0480039829c2b82c82e03a02942cc2d0298a2e47ed0617d6c568418e106b76b2775b306d4ab5244b532400a752404fbdbb1ef872a74b32c193357a2f6b76d93b041d8029951010a654380692dd8a810dc86480418392bb7eb2ff3b57770028c3842fc2882801fc1f82c4381a616a95e818b406610197f7f87642705ac4a462a009854705f8cb9cc8c00bf0bd0a007e07d0a40af07c6165a8578062c81903618ca01065f1fd5d849b56a528588589c187f061f4bb832e52ed27e0eda62804007b074065ac2842f02e82b02a01e81f81e42f42edcfc9ad69c1851fd894187d3a5497fc187b2ec0a963280402618dc1061bc3720ca01066a12416895c818ac060ca0c7242c11c372152015e1524cac10eda618041866a6b831a05784036e0cc1001bc2c41c41c02cc2c82c02881f81dc1e02b8182b6e373977373526157d5d1d57ec187337b225508424106682550c4241255bd7cc186f0d8532804657856806289800db853053aa1530cac11a20622eb4ad3a91fa1a36367622e6060f9583217e4ec1002ac2a41ec1a01a82b01d41a5d88456a00fc95305cb48e55d5398dac36150a012e516c177730002a02981e01d01bc1b9cac8dd5ccd46b5eb5f100f95350497f03701b110183862e47c47d1b4f95210905cec02550941378371) (cond (Nat.blt j 18) 0x41840104dc036e50c10031387ea0031367e70042d394014a0a94328040143b402a191810030e800a96460403c3a43f8312c12e1b100a8642057e19d0af1ee0008d5a5003c838c3b019ba0fb12512912b0e230f12c0ea12a0e87384b90d86438045c4026191c15f43602b87747ee062983725ce017236fb064bc1d904201674841950b0418795ffc96f54b04ca7dc96a05bcc6fc00c3fc032e15c10030bf06b0046290030e100985430400bf0fd0fb0bc0ed0e90fe0fc0ba0bb79e80ab17a02893819981d81d17996d818f07d67be1c19ea061b018746e20619837210e01659b57bd7c610b246c116800db843069ae10a8174cf81e5ff3217e52c14e45ab003e03d82d839c3dc3d438c2f42d42e42d107b807006e5e007565ce9fe01d96c018ea5b606a3e006d1427fa1ef06107732a32453f2fd003d83d03dc3d42d43983882f82cc2ec2d038443bf06c3debc186f601bc1b56fd6bc18e9063bc1fd6d41a56cdde4a957841ed2e5fbd4c949cad94a5a076854c92b0614b242c10a93322eb3312ed7a97fb3e73ef3f27fd3f11fa4c7dc29138169c00f40f20b20b40a90f30f10e30e40ba0bf0b80b50be0b17762a25be0dca768041dd5066c018290dc7328040329cdc125ec5abc1869481a419d6e56a418e95af0635ad4b37e90a6510804b00a6534042994c6012fd32a0a63108047c818337a1 (cond (Nat.blt j 19) 0x46062ddcb4013c17e0741622cc1642802a1d00147c36836c6e7749532a05598193e0a0c96f53b0401a116017120598182cfc9530904c956815d40086064d800c1a2f0097637040084d038800858df800160281f85c84f84e44d05e05e8dd8dcc2060ec694880be819736f92ee3275ff329771060fc013f244dc5a44e05c44f44ccdc8dd43068d44882e1989f90be47fdbe019725fe2ed862c91b04006d07707513d1c5dc4d45d85e00108408156e372b52c91b05ba029d0420126d42236d6b96fd874c91b0418a262c065b0da839ae1764ec163126d062d401364c4bc4ac19c1c45844f11bc187a0b06745ba1c3060c9ef098d2358e9d3614e81120239623004d04fd112912c13116d07316713312616806513612e14036614412fd061dd9c519a9db616c15b646b1781f33351419666b06b2a4b953a054bccc0bc0cd53b0cc80130344944d41bc58c4bc488591216b12a3c5b04ec184187466e5b446962a060d0021d44c118182b1751f0332fc953190419626ac6ae32d32133206590182e32f2a5b76d95b04c9d44281a4b763a04ba8012a1230ff6c4f84887126061b99a16b829118c632946000a74220418616a92e72700a431080518293618e81863c91b0400fe1300f70619c3a58a5ead298ca0ca40120060504bc4fc4f436190a014316a56297e92ed002064f801018002e55001004139 0x400c2499cc00c380fe000c2f851330032c6e464d20bd4481a32b3004063065b40102ec1881f51206acb2ae0042832b500325d88011f065dc01019d2cc01419a9005340142e1ae401068d9f80105c19ac00c5bc4e800c6a8f9c0085fd9e0015fe40101834003061b40081924002b86d450c20058c1fc1f9bb9bc17c9ab001a81a616517808183320cdd7919cc024e5e072e6ea064e93a000aa0751631651b10d1f824e7)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v1963 : CC8.value h 1963 = h 7 10 11 := CC8.value_turn h 7 10 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1963]
      cases h 7 10 11 <;> decide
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
