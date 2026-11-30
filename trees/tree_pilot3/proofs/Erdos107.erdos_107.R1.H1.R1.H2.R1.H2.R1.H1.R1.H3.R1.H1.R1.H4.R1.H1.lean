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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,true)],[(2509,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41dc3fb6d601001d43fb69601001cc3fb65601003d837261601001bc3fb5d601003c83725d601003c0372596010020e201f0680fedb480400eb0dc98480400e90dc97480400e70dc954804008384059f0fedb380400e20dc98380400e00dc97380400be0dc95380400bc0dc98280400ba0dc97280400b80dc96280400b60dc95280400b40dc93280400b20dc9808040000009f04a00fedb404007300edca504007100edca30400a600dcba204000000df0403fb6501002900372e401002880372a541001f40372e081001f803726101001f003726081001dc0372dc81001e003725d81001e403261cc1001dc03261c41001d402e61c41001cc02a61d41001c402a61cc100d00a98650402c02a618c100b00c976304006e00c876104006c00b876504006a00b87610400680630098765040066061009876304000000cf0403b714c101600dcb520405c0372558101500dc9540404c0372548101900876550405c021d94c100a00dcb42040380261d14101100876470403c021d914100000023c100dcb3204000000ef0403724d8100000007c1009873504010021d8dc100000003c1008762504068028c854101800a32130405801cc84c1014007321104048018c8541010006321304038018c844100c005321504028010c8541008004321304018010c8441004003210704000000bf0400c840c1 0x40274ec63219040272dc63219040270ea6321904026eca6321904026cc96321904026aa9632190402681e69863219040266c953219040264e653219040262c653219040260a65321904023efe4321904023cea4321904023aca43219040238c943219040236a743219040234e643219040232a643219040230e54321904022ec54321904022c954321904022a65432190401abedca6090401eb1e6a9876090400a7cba95090401e2a9875090401e51e098765090401a1edca3090401bca98730904017dedc630904017bedc5309040179edca109040177edc6109040075cba610904016ea986109040171edc510904016fedc410904016dedc310904016bedc21090401a698721090401e4fe321090401e2ec321090401e0ea321090401beca321090401bcc9321090401baa9321090401b897321090401b6e6321090401b4c6321090401b2a6321090401b0e5321090401aec5321090401ac95321090401aa65321090401a8e4321090401a6a4321090401a494321090401a264321090401a05432109040082cc00ac0b50fedba8040082d400a90b20fedb980400b00feda98040082d000a40ad0fedb880400ab0feda8804007f0feba880400a70fed98804012a0fdc988040082bc00790a20fedb780400a00feda780401230fdc97804007c0fed87804007107a0fedb6804008394006e) (cond (Nat.blt j 3) 0x100daf6a1d964100da72a1d964100d9cd8b661d964100d94d83261d964100c87b729924100d84cf2a61d9241007f72ea5524100ce2a61d524100be7b719524100bcaa619524100bd7b7298e4100cd4cc2a61d8e4100bc7b7294e41007bf2ea54e4100bb7b71d4e4100ca2a61d4e4100cacc9a61d94e4100b9fb7290e41007972ea50e4100c83261d0e4100bfaa61d0e4100affb7190e4100ae2a6190e4100bf4be261d90e41007872e150e4100adfb7298a4100bdcbcaa61d8a41006cf2ea54a4100bbaa61d4a4100bc4bb261d94a4100baaa61d0a4100bb4ba261d90a4100aa7b729864100ba4b92a61d8641006972ea5464100b94b8261d9464100a87b729064100af2a61d0641009f7b719064100af4ae261d90641009e7b7150641009dfb728c641005d72ea4c641009cfb71cc64100abaa61cc641009bfb718c641009a2a618c64100ab4aa261d8c641009a7b714c6410099fb728864100a8aa61c86410098fb7188641008f2a6188641008ffb7148641009ea61d48641009e261d08641008d26190864100ad3fb0c864100acbf70c864100ac08cfb70c864100abbfa8c864100ab3b68c864100aabb28c864100aa3728c864100a9bb64c864100a93b24c864100a8aea4c864100a832a0c8641009faa60c8641009f329cc8641009eaa5cc8641009e08e261cc8641009dbf98c8641 0x1011ea1d254ac1011f51e21da4cac1011da1d24cac1011d21e590a81011ca1e550a81011c21e58ca81011ba1e54ca81011c5da150a8100dead0b286c1012a0e86ccb286c10129a8cb286c101291ccb286c1012898cb286c1012828cb186c1011f9ccb186c100bfee9f0c6c100c96e1b0c6c1010e261e986c1011da4ca986c1011d20ca986c1011c9cca986c1011c14ca986c1011b90ca986c1010b261e8c6c1010aa1d2546c1010a21ce546c10109a1ca546c1011920ca546c101189cca546c1011818ca546c100ffa1ca506c100ff21ca4c6c100fea1e58c681010e14ca186c1010d90ca186c1010d0ca1d4681010c8ca1d0681010c0ca190681010b8ca150681010b0ca108681010a94c9d86c1010a10c9d86c101098c9d9068101090c9d5068101088c9d88681010814c9946c100ff90c9946c100ff14c9906c100fe90c98c6c100fe14c9886c100fd8c995068100fd10c94c6c100fc8c86982c100fc0c86842c100fb8c85d82c100fb0c85942c100fa8c85902c100fa0c85842c100f98c85502c100d9fb72a1a4100d97b729da4100e94d8fb721da4100e8fb6a1da4100e87b2a1da4100dfcdebb661da4100df4de3b261da4100decdd88f32e61da4100de4dd3aa61da4100ddcdcb6a61da4100dd4dc32a61da41008c72ea5964100cb3b65d964100caaea5d964100db48cf2e1d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6d3728e81016b5386d3724e81012fed36a0e81012f6d3660e81012eed371ce81011d2e369ce81012a2d769ce81012d6d369ce8101292d765ce81012c6d365ce8101282d7718e81012b6d3718e81011f2d7698e81012a6d3698e81011b6df658e81011dad7658e810128ed3658e8101286d3654e81010eae3710e81015b261f28ec1010c2e5728ec1010aee9f18ec1010c6e1f18ec10159261f18ec101096e9718ec10109ae5718ec1010a6e1318ec1010f6d5318ec100ff6ea714ec1010e6d72a0e810119ad329ce8100ffee3290e81014ca61ea4ec1014c261e98ec1013b261a98ec1014b261e90ec1014bd4aa1da54ec1014a21d254ec1014ad49a1da50ec1014921e594e810148a1e590e81014821e550e810138771b8cac1013e50b6d3724a81010aed3720a81010a6d36a0a8100fe2d769ca8101096d369ca810108ed365ca8100fcad7698a8100ffed3698a8100ee2e3658a8100f86df658a8100faad7658a8100fded3618a8100fd6d35d8a8100fced3694a8100ededf654a8100fbed3654a8100fb6d3614a8100faed35d4a8100eead7690a8100eb6df650a8100edad7650a8100ed2d75d0a8100ecad7590a8100efed360ca8100eb6d5318ac100db6e9f0cac100ea6d729ca8100edad329ca8100ed2d318ca810128a61e98ac10128261e90ac1011fa61e8cac1012851f21da54ac1 0x16ed6e8987a76b0406a9dcae65b0406a7dc7e65b0405a6ba9dc5b0405b7b76dc5b0405b5b76d95b0406e1876d95b0405a1b9dca5a0405a4b8dca5a0406b35a2b8dc95a0406b15abb7dc95a0406af5b1b6dc95a0405afb6da85a040575b9da75a040578b8da75a040576b8dc65a04057fb7dc65a040572b8da65a040570b8d965a040579b7d965a040576b76c95b040564b9ca75a040567b8ca75a040565b8ca65a040563b8c765a04067b876a95b040674987a65b040635dcae64b04053cb8dca4a040565b7dca4a04056eb5dca4a040667561b7dc94a04066556ab5dc94a040568b5da84a040566b5d984a04052eb8dc74a04052cb8da74a040560b5da74a040528b8d974a04053cb5d974a04053ab5d874a04052db7dc64a040536b5dc64a0404feb8da64a040532b5da64a0404fab8d964a040523b7d964a04052cb5d964a0404f4b8da54a0404f1b87ca4b0404efb85ca4b0404e5ba7c64b0404ebb87c64b0404e4b95c64b0404e7b85c64b0404bdba9c54b0404e3b8ca74a0404e1b8ca64a0404eab7ca64a0404bdb8ca54a0404bbb8c754a0405ee987a64b0405aa986a64b0405ef5ea876954b0405abdc6ec3b0405a9dcae63b0405a7dc7e63b0405a5dc5e63b0405a3dc6e43b0404aab87dc3b0404bbb64dc3b0405ba987da3b0404a4b85d93b0404adb74d93b0404abb7dca3a0404e3) (cond (Nat.blt j 7) 0x15c3f7152010b98408042e610a0184c530a061298ca811ea576010d5a651010d19f51a81bc3890e81c10a02f91e1a91ccd0a8900ca75205c0fdc758042e614a0185c732a061698ca811e156f010b99dd1901a5cc42e10d01a91ca5d298ec12730bb4215bb4654af4bd67d72c4230fdc858046401e01a84549548732a061729d28106b06a00029d51c10620109c02a1504198ca54a042e61520124d07000a75430418004220ac5b046643874f9a086982c10b98218066298ca8198ca32a057f86b803fd433603ee612010fb9858066329d281984a62b066329d681985a64b05d0e982c10842108042150c201542a61b05d5298ec108754280404262c1e90d08d92801f8f926329ce8133308732080509a62990e81e64320904cd03c263290e81010c81e8029d4c4153b08753280406300713fd000003f04fb03f72a6014674750b97548042e5d0a01754a62b05d0a986c105421080407315f8badc98a0406aab9fed7a0405fcb8dca7a04072e98dca7a0406ecd97fe6b0406eab97fe6b0406a0b8fed6a0406e6d97ec6b0406e4d97ea6b0407275eeb87dc6b040725720987dc6b0405e2ba7da6b0407215e8b87da6b0406ff6fa987da6b0405e4b8dca6a0405edb7dca6a0406f987dca6a0406ef5e9b7dc96a0406b05b6b97ca6b0406f35b9b87ca6b0406f16ec987ca6b0406ef5b5b87c76b040 0x1060883ed5c91b949818c1908570145b92d039c029d0d4142324210c820107b0ba06a115241fff98c8241001a1ff83dd5b91a9489f0601372bf9ac11694af7727637380bd143957ec400b8544048f86d0e0058c8e5d842e10ca01984a63b0404b60af35fe03c5ee42a8bf02e1cca0113d5656632402e615010a40b10ba731852a60b0402a149410a84b00b10b95208043c83fb256010f095c742a043b71d398ec15807ef0e87b00a600a74330402950dc153b3f10e40646390b652d00a87500402a151c14ef30d07d733985a62b042c82d42dc21d506010b70e4541a60b04029508c10b300a842704672c0fec98806612986c100ec975042e1042012889807e10ba12d4734e500764300402990d4147b07c0fec948041a021484201094210806e7fb1e81752a61b071d798ec194c752a0404756e56be7744ab0ff46b0b00fdc828043f720e01601a0000017c17777754781200feca98042b7b299524146a5204f24b44a85fe46417200ca82204032a0c8100ca84204032a14813ae1f40b98328041f662994e813ae0a198ca53a04ebc28a5d698ec1079087432804029d0c41692e019594dd4e982c144979d070743a61b06e7f71e814af1168c7d6131cca814cb4a631d528106b07006e011815298ca81441bcf06e069085431804043d6a60e74730784630794a16ad73c4330fdc8480403295001))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x42150ca01261176fe654390449c5d8bb1a9950a982c11731f72f50874208045c09e14a1d328ca8101df5588183306e06f17d00a65350498c7bd4d4e9c2e6106011291657e86c2dd30654a20f6085dc3e12985e43f05014fc4bc4f02b802a15141854a62b044f01c45f80777753a61b04182c067068176060f83d10bc7a54bd30b4985a63b0402150401428531a04214c4201754a61b045cc6885e850872108042ed80be4253f172a631a075d798ec107301db54c818237802ea6181218530a044bc2ea08601014b8029d4d4136d13f0087530042d0c82010e10b98538052b2616986c1751a60b04ca14428101dc5d85499eb83bdfdd24c584182f00a8613046cd3e536b512e1224018650618de814848dc2d50ca01202e9cca0154ca73a04d893a837150a0100b43240550a186c10b421080404fd00a8730051810f83c82c82d5082010b542180660e986c1428310a050a1cc6814004f67617317e700cba910400001fc112f5a61a24e800cba71042e9d4e0147e1ea0b9532805de43e83b82e9fe938e5729ce814340e60b9542806572a1281842a61b0402a1094112d0eb013ad04e970032a5401060b04955f11e14c01b41b92678076415e85e12f83c543029c3d53084310805cc6982c1242d83c47803fb1d6010b98518054610c2810b95108065698c68195c731a07f98c4241273507d40 0x13802ea150123d27126f00a853307b654c64100dc53504194c4201426531a05ca14c68177f0a96428042dc84201962c31b07b6590e4143b017907c018f22a42c2dd8ca010ba863805be800638162dbe5d2a18e81207942dc18ee0097653058cd6c40194c80174a963a053f58edd2a54e812a66f60dca87806a1b256c1002060adc8ce5fb0ed28074a632a0419270f600a643705c80388b5b65f61bb12f3e600a654504a8460e90e9d318ac16b86740ea1f2003729d6011e41e22ae0b87548041e06a800e300843240402e1d1011a41beca742190407b10619c183e0a20a31b11256285bc2245ee5240f956a203e960be2786265f8724543805f82fcbd02e03ac4cc6846b42b0be890ec4bc35fcc21a2106d807b0575061982841945d08610c281066015cdeb81839061901fc2806b888559d8954844896e43d850f70bb6235f5721482f42f0bc7b69d0e410c0369d4817f012e5e9449cc5e42cc6a0bd418390a71039839d2dc8161142a5195d190fd0d5e1c2c405707ab061841f01f46ad8893f83fd6d83cc01950dc10f30b75ff5f16fd382e47f558c2e0bb44b179cf2711770b11a62f3060dc297b2bf9ac10e30e44b4144f94a10c6817ea173061c05843904b82f1ab45b05e42d4842011ac1aa4301b0d74e63b0407a5060ec1d81dc6942c9be17e87e14f83e402a614c1405cc2e14ca01) (cond (Nat.blt j 11) 0x122a06305431080489cedaa610c641067018f001d5088163f061e5bb44e0584184517306a1a5163224164018f818786ec468a73c61b07b69cc64115fe8dc1b427610a044f406360e1491f0688aa98f01a41adc81367051ba1791f99e7d1a86464ca73109042e9d520113e528731a05509cc6c11fb222645f0b703b0bb97018c42f18dc191a635061bc198018c40c17df81e47617c2a46fa064d58a0372a56016e15bd2bd12d92a731a06e9ff9ac116dda5e63b0441f51600f533c0098531043c84a11848a25529cec122013c018a598c76bb5b728b1720bd30cf4ddc7e536ef985a74b04b929531cec10e1018983729d201a75c63b058a9763e00a764005ad56c59edecc2e9d0a010087422050bc7aa6129cec198a754a05509d86c120dd8ae82550ca01a54c63b0550dd86c10ba5428044c90b94c5d82c192a531a0405f7062d17ec18356a95a57a7129167954c63b042c0880798021d48010a9527610a050c5d82c1eda6109054a0c42810f9017c01ec19801d0c9c11c8a97d50d4372a4a0113a262234a74c63b05cc5adc7be4a98c68100b9824042e4842010018fe12b00a76310401d90dc17401d909810762108041d08420113900a643004029d8d8106d0ef68029d94c16315f75f55ef5e900a65370488818270b87428061d298ec142c0ba872805941cb403254cc10065322042e94ca01 0x5ae3b69c8641eda751905f98372a16010feca880439c19a4854a72b0557b9537610a043fa612012b2985ec3b040214c08100015084412006b000854200478616550a811fb0019b26b1063ada95cfc150c82011a906f6cef0fca10e986c10ba01aa93c0b068b1df88e5b902a04b0eb1ab818e873c0ad34a1302a72fea98521904823f0084320040214c8010087320058a2a61086416317bf0600b9432806529d4e8120a475061945e4b01a89cd0294021d500127e1684e7087310804207d282882809a4067f7b722e6b907d1213a17310a21252f3e65421905a8818bc4e42b798a753a0769f996c13b21e51e6265428751a069d7186c1060f14c9842c10b8320804aad199ec806772266b10750f93790fd2eb2f132572962307408532080418c1e1d00ba76505023e151942a61b06529cca81060dcc9d84281019d418af7236c5e82805e406701ff0a16aa06e0f23726b61f3122674062b83ed9d8188372a52010a2065d904b54b76f372100ba983041a8c415d25298ca81349bc0194c8c12c6e07cc254842010a10fb982804a8c880af828403eea5016e307e73306606474c632a0531551d8ca8106900b9844048bc2e50820116e3c5b41d006646aa1e74aa6e80076320046bcaddaf52ac0218c8811f80ed668525698ca81065a002a58cc15660da6328041964663061f58ddbc57b4436f479)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x44e44e859c5a004b82ea279474734065b850b95218047925690ca815ecda4e63b040136952a61b040068f5ca9d901a7e2e00696ba00641070418ef062e5bc419ba3b300986350439c18707dcb83e92068b5cb019667207baeda6409044d92bd9ad9a599daac3729ce010dca838053b402e4c88100b43260489849871002610d41200210c88101c80ba5dca84219041c19fd0be55298ec11fb01bf41a712b371985423fca7410905a3d901bedeb5aa4aa818a76ff064e4ea5c85cd418ab0ba743804329d0e0198a743a043d8dc1bb0f2ae17a0dca938043a563f995a743a0421d50e0100b9530043dc3062e848c7541760b059ecbf49807a888d9c406f272c0f07a40a1182d4c820193a742a059f02e8794215082011e62f9018b89b42e4c8201328410a0406eb065f0dd5dbc1a7f1277e32a11c1833068fca00b9834042e4c420172f25ed5bbddec9e01a310a42b218a1c9b45ec5d19dc3e85ac1ec2ec198394fac0250c5c106089c0bf0095412058083a9616d060accec06e62af6ec065dcdc1da81a7a1227be27c008632004182d068e42e610e010087430045b82d4021cc8810f30be7fc728076310805eb402190c0126477266e502dd126f1623e266207b741c819bd6b6061069882e60c20106791b8c18fd6b7069bc7882d0c420153c53a4a64bc4a84a24b000a8321040320c8417f25fe 0x17b13e77af067a41b3f24032984c1194c93b88cc6e4ff8018840c117a00a6214040318c501da6e32b055065e00064d5db5ea419e31461cffc197d2f167d00874310492807bd0677ff2ec41085e9c19e1060d4a00a641507b6990e41a64ca3b072990c241007641004fe019760b87418059d5fd42e1c8601217430a04077a2e37b479df819b8064a8ca47f14891f088ccd0ea8fb8f81fd29d7192c1153c51845f42550860122765085d82c122498a742a04ddc077577b1672be4fd1fe3bb44fa4cbc7f524b97af65fc402e191013f207432a008643104ebdddc19b17b934192fdc6fe3b0485d8c281218630a0419623715e898a642a050858c2c108542180421d086013761ef427630a04a9928546108281da7e32b04a9a569c86810003298cc16c499801d95dfc92ae4ed1ee3b97bf2f41e74673752ff1ed0087426052a018f472c0642fa7680668818a8065905e11eb69f98ec195a732a06629cca813621ee543760b045912e1548073f2a8465a42c61b041a61778076432804b85394bdccc51dc798ec5edd28568c2e42d8021cc9812f227f2eb77e06985d80197a73400dca8604372196010699dd804b0dd85ac3ac187e20f2cb80c27e985a42b06569d0a813a2dc7fe6b05d0b186c10fd9858066371d28101ccddc40150c80136b7381657e4063892a8fb84d84dc4e262950a81138269565) (cond (Nat.blt j 15) 0x10623b04fb7ff22c435060cce7b37a93d0b50ca9d710ec100ca641043c771bf92c100dc64504c5d90281065b019bea72c41b045621da7e43b042e9d4a01671527641a04a9407ef0af1e222522601fb950a96347f2068b0df565d3c01b38061c88a986e27f41a042f17b1e0060a05bd23383262801d0c541741c5dc4e9d0cce8c3ccbd4e90e1c0190c5417a677c00c6430050917cd4dd90681066d0ad29cf106c12b00a83b917f528641a0407eb0689419963fb066a419691afda7e64b056d00302818adfac3bc1877068207d8dfc2e1d0e01090a807e706887b69d0641061d019418439a9d3186c13f52e90668c2e0c4201432610b056b4fc818f90050797e41703ff16b061887e886b218232862413f7e2067f0db474e03ee0e410280d0668007bd1783a60f31790087420045b007bb061dda0dca618041d5881ef819f836900dca6607b69952414ba3e8060f07d0029885416ab3f87bd1a9061a43d04cccd82f44c0ce0be8dc42941e4db53b42b019791a016d16607601ed9fc01e8bfd4f88fd0a818303fc3652384b83e637023e0730087436053e4b3f6060c41890cc2d4dacbe1eec69dee419f37fb0619c029d840100a641404788019040c11610874108043a6c631a047901f86853984c45e41bc5986e80061e403718d410ee427631a041979a74c31b05b986ac07e506f0609cbd18429 (cond (Nat.blt j 16) 0x1068b40067e83718ca0166336a36c060c41a6d3b56af001b6f3f7a965429041aea063aca8c019508c100642170418ab06da1706fd41bf32a2004210204facd9c0190c50100543240418ee0b23636f42f4626247f2a5d50a41066ac19a50668c0318c8c16644b64b4065981aa7754dc3b052bc1abe6350fd975804197ad9fec6a04ea4193f6a300eca350419a4d7eca6a040060e818be276061807b0183e069e018a00075412046e50d862bf4b34ad47feda621904197c064882adcb0ec47b45e0c90ef91c41a24469cb0c6c194a752a05ae3b69d4e4100f8c00000bc1062854d729950641066a12c82dd4ca0100b765404006384ef88c95098c6c1a6542190418f752f4a12b300182c062f82bc2ac1830069a8eec1d01d54b818321fe061c91b50f07063d819e80a0547631a0505d8c2810f30854108046fd0cd49d8c6813f80087522040060a81a643b506e06f52843646706d06cbcc88182c1f806cadff8385966c08dc04b03a019e80a01f70018253ee1263390dca84804012c060a47d43b07f86e400608918c1828235007421504392a741a042ac8dc8d807ff7a33b50a346506f481982e81823068f4eb819c1a14850bc18a323b0696f32eb23000ca7450421d0c6013b7141f018b906c4310a5066fc197fa72c61b0574e667c0b8542804ac10954a1d06813ea01ff41a373a8061 0x1541ac8ec56002e1d181064f42e108201326a974209041a97fc6535001baa5f0067c01b3f0699a1650ca8146506ca95565964ca3b058aa16590a81ea64219047fea32090403fb2941dcfea6a050e57f403b25941ec6421904006ebc1aff06cd7653a8ec1d96ea3b05de21658ca81942ca1b058ca842c1069cc0063c1d0b80b87528043ee1d601063a85d0192c062d01aee062d819343819286380b743280401d50cc112e00b7644056d54b55eca6439044bb2990c6410b86428050e89b549d0c6814f714b94cf9dbdcbf593b0ec1a62c31b07fb0c4241032908424112a77a1290018a706b8418bd063a419272e5283dfb698c64110aca631090419e95e723f3a73ed427310a041968014a54841afc5bd10df000639019380bb421064c0182c062909c018bc2c1b7f30900c64350462a00a33af0d6fcde8682a6150e4113706be54980064d4af418e10ef068ac494c90192d0b8060a4f9018b500764220418a026c061f81ab82838b299086411346bf2aa17c3e506e1ed2a826a001878064a82d4182632100b984604187d269229062d402e1d5010b8753804182132e00b8752041b7500b9756041b78061dc1ab1061ac1a230b9421804900dca64042e44b1adc894ce0ef41bf746e06fc418396819654b2374954a62b0402e1c9013336ed0b95408042e0842011b5547610a06a0b186c1))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x40665066853c92bc02e1cd01063d299504241130327410a057a8ba41bf1069e00065e4b5e3223071993baa59506412018f006ae92a9ea00065dc95e12214ec0065433057981bfd98a210a041a2d070c81ba206ee178d7a985419045065e02dd50601063ad295e8deb690f28ac106aca597292c1258ac0065c02dd90e015b91f907643080419b83705be070ac1b7b06ec56f0197a067981c3b0a40e006380fb661690ec1a9853190616590e8106aac0290c0c1d96ea4b04606bbc028c4041432a10b042d4c4201076320805cb41a770258b286c1964ca1b05ed84e4ef405b106ef96bc2e42ee60a906c1066f81ba34b5102e150e0112a6150a41017fd9d4e94ef41aa70158d6b01bb95aa0b40b6982a61b04fb5406fe01b6806df969c193b066cc1c2412752b06a956075432804ff49e0193e0b85208041bc532c06e80029840c106afa5cb286c1094ed8e42915bc180006ffea5d4824106df01a7f0097425065d328ec10074320041c1192990c4241066fd49cc4281015fc1b7206eb15f52901e83ec2816d57c4197da6543190401d50801335065ac1d0c4201a6531090655328ec17f44220a26fc0a4829531a04057806e955d819fc066c1f9a60a8c6c107f0a1011c01a7057606dd09a01be306ccc1b69574064981bef0752108051c4015084c137f00754240402150901985a32b0402d50901 0x10b842180401d50001849532a05952842c106de01d4c4201953ca1b040fea310904e943fc193000180cf87d4685ac558840c19f16b50b4ca65439040066c45fdabc0329d9c122774cec7c81a6233f0085322055940214c90153d4601fb066c81bec067c019b4139008753605798021d49816266202f71f522c068980214c10100a651405cc87e16d002194181647e002184001686802e60420114e93b29d4e41ca75319069d70c6c173253446e0ff014f419a706f8419e966d43208db0c90dd07f45e47d8dc01b6f062f400668819a8630065d8cd01b320076100041a3300a763704029cc90123f32d98a731a066298c68198a721a042e60820100982160402508481317610a041a62007210304021480811742e5005420204cfc0065d148d098197806ec802ea604106ee01a25073f41ae906b9c1931064b41929063fd9d59bd98d8fc4f01a69068bc021d4d010fd06888e856e0019440c12f9531610b0421d442015a2a73c62b0435242a4576063e0b9c1afa06bc09d09eae9f992c11f547c00197006ea81aa42f02f52b373a017cc18f9062cc1ae700a74320419fa16d5b0008b402990c8106b9030019a14c8ac19ad4ea067e4691bbc30f20f3063cd081506ddc1ae300ca64505798a0019ab4e81a2067fc197f2294f428196906e8c19a36670b75438046b57801bab198e027ae7b806af96) (cond (Nat.blt j 20) 0x1334328610a04183e0fea93804cbffa9d0641066a94e1d0a810ea7538053cd39d89819a401a06ab5b67f06eac1ec19ff070e4699285c16b1b0065950a0f0fd3429043ec0dedc1977061941c6209a959ed9071e01abd070ac2d46804d44f13e01bf17671660194a006980fac1d7e3b406ab028c2e1cc601067f41c3706ea41e5a0658fb68c42417b4070fc1862065d0193600a6314041da9067f41a31073f81aa700ca6150403298d410ad00ca31107b28c42412355a316216e0764218058cd3e765bb0ec106fa5cf65928cac100e17a06a844fcff03c51d4690306dfc1bd0064b4f0768cd069fcfac277722c273065f50805c86a18c04f80068d0cb81aa038d1794741a30b85408044f4fe83bc1da12c506df41b4e064ac1a7d635070d05e41979073c02a3b2990641d9eca7a04253706c9cde9efcbec0060d0183006d98a9468d8ac4e400688c0190c5c1065e02814d01832001925069dc19eb070941a2106ac4037298412a1169060b0021d050153176d065d7b6990641019b598c1c600a70e05ed33b6240f8001a740b76108041b71061067941bff0689c1ce857006dd41a2f067fdb8c8a918d8f58ec1c2807d0b87108051c81b64064a81b360e11b0a96543904e0ecea6543905a81ac99a18f81c660709c1aa0654ca3b05aac48c9075c4bf43b13d43a41aa7068d5fd46c42e1d0201 0x1062bdae5afc1a6b4376a1382d82901a690728d7d01aa706aacb1335b20b98508058d15d00219408123d0065101051bd5fd6c840779968019fe138629b190e81fe43209049ac0068fc1ded06bc419ed37d37c36506995bb58068cd0c41a63071f41a790779d0c01b353e00c9a656990e812a006f819c4db89e43c4182e001af926907641080419ec07098bec9d00068ec1aed07a6743a66af6b506985ba54068bd9dc1a3f071e57a81a7d069d42614c2014f30b06647b40b20772650b327106ec82d1491042b0be001a3906bac3bc18a30779c19e737737633f43c5e806f947b81a3d071ddacca89ab41a3f6e7481a2d6750c76108042a41dc021950410985428044c802150d01008754604021500810086406042ac2b0a328540a0579c9cd994cac45e800ca643054c9902c1073c08e99a0c06e9c6645009c16f5a881a6e6a8068d1af07068899a81b41a32071b263194e813b56661263190e810b0237da6e43b041ba3019f9a91ae03067f81a2e071a01a64076c8fec1af42a24f423d07863e067261001a6306aed8f0ed019b9066d41ae52b177d538001a2806706ee02a01a2a06ae81d2d074c56dc032a1d410ca71080402a1c5c12dab59ac1a6906ad41a3d061ad2c14866298428181a610a05eacd84cac1ce407d5bd36098a641a041db006eb98cc9c5988cb8ce4d916e09ca0e984281)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x14793202713f762f6b46b03be081be243713d433068d006ba43542f062d5b811d129006fa720501aac73407f069e9b881aaa073908fccd4bf81c7898a621a04c800732069e149d2e29d3086c100dc625048ec1c7001bd5becf07a06a941cbf06aec1ae768d94c8418290a063b2f02f10cc4b500a741504bc8006a8c1cbd6f906ae583632ff6f3341aa572d078069cd1c5aee629086811853326bf5a56a8069b0bd9ea002614581a4c632a065698868132a2f6071b40069e81b2c22f069f81cb806b819c10d01a01e20069a198898da99a88006cad2069f41cb76f306acccf4be418216330075437041a2422d6ec069f9c981c41a6c46a06bf01c28436068b01a6042706ef0985ae4254c8201228062b48a803c4069f1c901bc1a6a46806ca1f0e706be91e4743442506ef8fac010c80813780954208040076981a730098615043b002184081001a706e4241a74072b9ba81aaa3342f00779c1b2247310021cc90106806ba4bddfdc1a756fd0698d08580e006ad41b872be00421030498caecb80afcca50fd6e0fbd8dcac8accff10d40069b41aff7f5627437610a05be81941a60008430204b84ad80218c18123f0e398a741a0438c0069a01a6c072997ddb88ac5af018429c1afa077d819f60fe062c8e98e94db900c19f4008753205f3f63ef3a65fe5fd001a666f47c1a3a06be03f037290e01 0x4206db418691ea07194066f76a074f45e95c81db70749c1d6806dc95a4bf41a6e0097435058a18a7a98c82417307fa062d16ecef07a9784ac9385f815900098a4de0506ddc42fa568002071b18a01aa406bd81a6c17b06b801cfa06db81e6e46506fd01d6d3f27666e33774ed2f906dd8186417a0f9268062e01a683ec001dbe62706fdc1d6e077981af5069ac1abf073e5da41b6d06abc4b0dd8233f1790c18632670f80699c18b73eb019a48f4a89580aa5ef0006bcc1a6933d17a0618729904241001afd06da41c671370a00f60b01281898d4f43e02f81a633f70f10818af3723e7063f519988c006da01fc2bc49c50bd079a83d49881a6276406aa81aba073d01b3a26f0d8891d01bf046506fe0f9b69fb1ac106294006d981f42b449430bb079a1bd43cd4e9d881aa806bb818fe063e85b01bfc223006432304006ac81801ab87600ab06a99291bb81b6407b1230f106ad81cf006bb01af807785cb1c984063f018f806388186a16a23136134cc81b2c3f26e2060e82c41c7e2a8321067b8255042012a9321060a5aecc99a854a1842816203793246f132807288c32b001aaf0ee06acc1ced63e7292f8766299468113e16072206ad1cf029c1aa246006d801dc3fce6be007541404ee4021d508100875440401d50581542610b0401950d41070d1a9598959450cd8c4b15bc1e30) (cond (Nat.blt j 24) 0x5ae01b63068d44e0019509c10065321041a3500b432104fa96e194b286c12feea65219049d01b722f415fc89a8006d072cc1e2a6b20610718419690659c19353be077e81dab076801d6c075a86f56d575ac565394401c6f071a40298c8c177430ae5d8dcb98941ce42682e11ff0669803298581201ba906dbc18232370800c1d4c8201071d40262a65320904594bb7657a8ec17be066d254b286c100a956804b9d5258ec1547210a041d791fc015064a41dee074f8193d101c3d7690729c193b075fcb5a0539201c35007432105a941d731b05a844ec41cb0077e6a5d08641471060c48c97c8884ba457f757b001ca448193a064e01926075f0857d536141de90dc874805a881d701ad5a538eb81cad06ce559c19e587c632a05dc97d47b11b87f88bcb99509cc2c17f3577001cec37a073d01daf13600c9631061258ca8100b063fc1d6a1a7064cc1b2706d941875071c48fc985dc403258cc1141ea0073c07d88e019f23713720c9dc8f02e148601263019e41b287ec1eba6543090401818fa075946881870071b01b7467757a064b833a3525081b267ea1e92bc1f4005063e41d64064b4e88186f1a106dcd4907f10fc193100ca6310403290d4106cf41c692377ed27113a0075431046f8006d9c1c73077998bc6892841bff06aac81ddb403298d81075cc1d3f06fe85f002e0c881 0x1066f08a8380b857e09cc18741e1001c23079d019b76bb6bd072b41965081c2b5fa3ae6ba06bfc06bc070882e08b9280bf01afc001ba906ed41c2107a8178c02dd90810b764280402e19181081cb42f46b6063d1ad4ea41afa00ce4cf02dd50a0106e908d81a003298c811cae01ced001982c81bae6f700ca6370403298c017f000ca614041de22681ff074957dc03190c417e40dca6480403290dc15b607398186c075998fcbec9b8006e9e61290ac17684bc5c02e9084166200ba625041d60074d81b240ba6328056c45a41cfd7bd01a0a62027644b84c1eea07ae98f4523f073f01920074d0bd5df400a506cfc1d7906dd48257909dcbb402e1c98106f9818e22ae070b81a32068b81ebc07ae81eb80719058802dcc90100a62170419a223b073e1ee003728d81063e47bc18f1074bc02d908815732be01306ce41d7306dbc1b7b0698c1a690698505a93f97b91002e1088176000b8420056f0b9418bb068ac1a393b30698c1d297af274075e8187b27e01006999b841b6c068f8584b301a6034fd97901b785a67b6201a6467e06cd81d70241941c3c0698818ee273965ca3b041d78093ad6dc1b7f060cc418077100b5422041d25061ec9e80007532404bf498c18210748c9e0006dc8a00c7630041a3d677984a32b041a3a064d01d7306cb81d68070d018e6075c41a3e57e7ae7658f286c1))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x106b99c8019fa067f81e5d8c1c2606fe09f8183e068981eab078c41dfd569077ec9b902f538543906ae81ab610bfc1cbc076a9add89190b286c100b7426041934063c8bd4be0026b0ff06fdc18a50628c18fd3a16ae06ffccd98dcedd5ac0281bf60ae381ae4624060d02981ae26fc067d81bf4060e81e2d26a30bc43f81ea7077ddcfc19fa070889e81a2256507ac42e5cca0107407ac81ca3201da5a972109050fb65fa8ec1079984594974ca1b042fc18e8ed9630905ac8187f56537b63106fe402640a837c14b8cbb1ed29908424101aaca88de8ad0006fb42941f4506ae5bcc19ed0c1abb06fac1831078909843d57ec182b736067c41bf9271067e41b01a7f07e2e142c38de422a12b3001d3607ce90c17a01bfe064b90b0ac02f4cc4bd82f0bf8006fa41beb072cc1d3d2b8069f40298c0c142943400183170406ddc1d63071940329c50100a7103041aeb1e2001ba007e065060301a784251cdc81ba664032a4d0100a9323041c3041ff8406cb00290c8c13ba0679c1c376e923c0e500b9836052c0007936d35fec1bb543f19884ba9b95bfdb9019236240002d085011bf00742100402dd04c12b301c941bb4061e09dc7940381cda542fc1b79076cc1b7b06ebc1bf972407bc41c7f1a200c6317041d367ea076ec03728cc1075ac1c7f32c77f723fec610905f8847f2081cba5306be 0x427ed41ad0e994e0007c881bef139581863076c41f7500c6215041bf2078b018685fd060d01d3252b07cd8021d0c816216ae008741204f841ab640ea42d50420107bb81873401abf6b7972a61b05bb41a6e3ef069b01db006da9baddc569559dde4026191410086432059e9fb41bee060901d30431063a818741419f64a6074a018324b2060d03f66120198dc75a05d53186c1060896c9df95a9ff81d37004b8b060e01da6066a01afa060a8186c07da8906ae1ac0fa41a6606fa95d81820061c01be8078881c7677357206bf019b04aefe65429041d2356856106dbe5294ca81116dc1a76001be172e7be374548210a0401291818330768452f9678765061f694b186c1001bbd5781270768d3e81b3d53a7a610182306f8d5bc1865060c41d7f07d8e98b186c106ac01d20067b01be0077e9dac1836425062f97ac1d6c5625696e66be5634205a47b953a5e4985a73b05a90006ee84901da006f802e067a34f7079881b3a061903073f81dbc07488183000dca6504dc818eb5ab52a6b64bc001bb8101e60061884881d7e4f506ce018d8f82d81c9e841f2006ef01df606ff81c3c57657272400854220419fd06feccd5fe1af81daf063a41aaf060cd0f3b698c241466001bfb0b30ab07a4c1ae706ba5c858a419ff08183506f1e006b941afd06ab42b1b43a70006fe82c9206ba18a018380aa) (cond (Nat.blt j 28) 0x476a9070d819a67b8076a94a85a18b418ac06fc9cb14941fac060f81872075881a2e53c53b77d066a01dac07c9c1bf0072c1ed01eaf06e901b6006e881cba068f1d06982c153252d06ea4884329d4e016f36e7985c64b041ba3001cac061062881d620da941c3206689ed0ac01bfe078e05901874629074c8182e060ac1d7c07ac418fe2fa068f0eb802e0c901001bf87c18a0162061b01dba07df9d06bb01d3c068a01d6006ff01e367a7061c918418fa62706ff81c32072a97a8183e1dd88182011b9018240818284ba4ef07e90ab93f9ebc6d10e0fdc19a0065b91dc6f41bb2420060c55e50bc6f1b896b8b990a5fa0fc8006fec1e357a6781871460063e41ca90085423057e55e478d4897e01da257b7b073f064b18a8006fd5c061f44fc1869076dc1f7b6847fd074f5cfc183b074e41a25061bc1bf9078cc1da57a406ef41df506f854d13bdeac197d060a41e297af73e46b629654210904192a0084212052c5fd12cc007c941bf264183806fe16901866074d81a22061e84f01db407de1706fd81e307a1061b10ec18f407688a07ce96b5eed4bc65f22d899a90306ee81dfe077c91f0182b3a15ef5a03bd4b0521760b041929062ec49dbe1da9f9dfb8006fc17060d81864074d14b41f3811891ac4506fd9788187813a076c81f76541bf4078b8186a5ff07bd41be83e53a151bcc1a6e 0x59d81fc1b2e726070f81e787e9062d128c193c7047f15ef061cd9a41c60071d019e2066c019aa4ba071c92e41d90c6014fd2f1061d58ac187f1fe470464076c48bc19ef5f94615ef72346a327433060a406820c806780007da81c375307ed5f6001c36601c3a079d06801f418b0665071c12dbb6990a4100a6417054b93e098c02908541217640a041e6006ca04228060cc1834001c31070d41e6f7e0078062ad1e819337e8078f4186a4c5ec18a5077cc18b9070dc1c6b071dc1f7b48186d5e3623061dd04f54b1072ace4ec23d07cda6ec3b052fc1b664e0078901e2206ca0021c848106a9c183098a652a053814858c2c14e00875218053869d718ac16ae11795cc92fd2d019636240668d38dd99390021d4481767517630a040070a01c2c07999edc1bc18a2471064a9e898a97d55058c2c15e206bcc2e50420194a721a040070901ac186a070a96d86061e01c6a7b3069b018265b8060952d41de0621096f916263b35bf001c2306a061dc1a6b141825060912d01dbf070a56d56dd7d41c27079845b4187d632077a41f2806fed1e41a3b76d3ad3ff3b2001c22101a4187c070981e60170078c018361f84fc06090861902810608800819c18a807191aac1c387ba060d05b800660629c1d6721aa81c370669dee42060cc6078cc0079a41bfe070881e3c7ad065061e119c1920062981d66)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x41afa7f76ea401c24722064b865ee522062e8d84a962a0698b146c1629531a041e73005310304078191f7135c1b01a49066a41cf306bd41d3d072ed299cc81ff54e6281c617f22c1bff6fd064b612a5ce8106ff1fd01bf637e064f1baa58f146c1c963109040258c4c1079b50981d69329510a04f8612a4ca8101d615310065062482ea1d201066841ceb06bb41d35072cd1f9ca81fed4be0076432041c387e984a963a041bf53750fb87480403eea101ba9fe5b041cac07afc18a877f2e40619c1b24fe532090769b94ec100207dd0015b0728802c1f6800c1002ea1d8100b07aec02c18b500a07aec0241ef900807c8401c1f2600b381c7600d07aa1de403cc071e00381c7900d071f80301c7f00b072e00281cf1009073f00201dfb00707de5af00181fa500507e98011db8010000013c1002061e407ec073841ca3071841e7b1a70a40639418b7062c52981dff064fdf1c66790a206cc5ca447818a34620c18711ab072ddfdd7b93e0ef0fd8186d4e50819b16ec46d06af50d9bc80070f01c60079e828c18b615e0c60818701aa7f65ed3bb07289d063913dcfd4187d4b0071899bc6999ac18b04e743167243d67300289d1427018a10718418771069418af077f41c3f079e418b566a0638c1c757ea63922c4bb1d1ed1993fcfd90e81db3067c40070e830a10638869018ae077f01cbe 0x1068dcc9944281ed95109041ef1071e590b146c1942c51b0650f146c1776069981be6435dc6fe5b0765394ec1fe531090400bd00b763405dd42dcc8201091d0fb11c81cb8003801cbf076f41aab326410a0725504241002a42fc2d9d9819b409dc1dbddd41e6c002f01de906dac406a9c807a941e790b654380403255141066f400a50bb0a60b7762066c0b73546c1ac0b74208041df7426310a042ea192014ddc800b50654328041d71069fc2d90ca0100b65440419b53f2550c64106431080400a807b07907c0780b10a60ae0ad0a7061481dec06fb81bea0a1f167f14d8075f01b687ef067b8282a066a019a606bd1700c9521041ab34dda5807cfc1dff07ced9501ab5fec5219041e22d86ec5b041bb306dec0218c84173e076e0c182d8c420100b65340419ac066b81e38ca8531905d214ca81032a0c4241c953109040214c4c1d8ec95a0403614d01001a41dc1b01a81e41fc2881b41e1206efc1dbd7e206ce40324c8410652108041bb9ba952190419bc0fba8780428697bc06a841dedbafec9a041dbc0642108041d670ba764807b654864107fce9db716c107c936bb26281065bc1f277314720074324041de4069d02dd042010b6531805d214c681065df617b0ec1ca85219041b6901c06407106e069601841ffa39cddbc13ac1ce0066b8f4ab075881d34073e01962071981ba8) (cond (Nat.blt j 32) 0x154cd8012e0fe13712713412512a0a77b10e70b825fc01a7487a964a041e27076bc1a27073941cbf642951b041afe079b01e62226067d8032591411d8d650f14ac10c18bc42f07481be725904241430004c44b81a6e076a81be487a943a041ef506ba4012612a0f40fa12f1270ff0f90fb07f7a90bf0b0079a1e7c1d7e741eaa0710a0841bb806ee81ac19f0068881e3c608141d24964c53b052f5ee81ab5ed963190765b94ec16a90670e006507cc41aa9062003d84ac3ec4a43d41d7a641ea606d07ff41bb40bb06ed819c1a2058307662ced95439041af3003d04a43e43cc3d41ac1bb2490f02a58ca01075dd607a8c1ffa0b806ecc19019fb067f419e9007632605e802a9ea0b7b4181f2c962c51b041befd96e43b05132307ba3717f92c196c543a0400ec0ff1200b61d9fc1bb5963c41b07b258c6412b657b12c10a31ffb1042410039c3ec1cb2072a92432510b041baf00d9545045ed9410904195042010038c3e03d83a03c03881d67181e73681fea06e842a01ba35019ed066e5de41cf5079ffb655064106b801baa117e02a590e0107ae765b952c106cc87e937a2241ca22800eb0ef0b90f20bf0f40f10ec0e00be0758c2ea1ce01079b9507f941b7c0a306df8f067981cf0077c01aac067a1dd018ddb41d01e2c0dc752804031d9441073980190c9c10a94328051f81d0c8201 (cond (Nat.blt j 33) 0x41f800850a0a40082ac0081f0008188013a0800618c2cc285d0770ab081bb206184ae9ba8186206aa8f0670bc061c4297707fc81c41877072c81cb0061d96e81da0701d81951002a81ec2c81f01ae90a01380618828419c714f101875072ec02dd8901952c31b041d21074b41fef06807a8c70a006ba4182a2880a1f00060341c82bc1e41ae60a7078ec954390655324ec1133060f72550864107a075e4186d06200c9313041a41fea06ef01ed8901825854a93b0695370ec106b8828750c01b12a2006c859801b906ab401bb06ab801ba06abc01b906bd801a4dc5fe3b0401a00ab005fc1f801b1070b4017dd96e32b040177071c801a284a972a04017d4fd0068c183700695085942c10068c1db1005fc8594c2810069c1df60068c1dff006881e2c006841e35005b41832005b01e4017e07a88016c07b84017c07bc0017b07db40167ed95409040165ed95309040163ed9310904016c064c8013d5b0005804c8013f7f50058dffc0165063ec016106a005982d94ca01005b02e401630f9004fd8b8013b0a9621804013f7f2004fc3a4013200ba85604016300965400400a2d4025d8dc1004e401948401004d44d84e84c84f04fc4a44ac3801e7824292600753200418e70ea068fc194c82010065312041d3b06fbc1db500c9543042802a54ca0107bd41be70b76318041a2e068b365790ec1 0x10030940bc00307e00306d0798c00c1ac18e6003301d79002072f000690a1e438c1b3308006830d067682868075b08078063882dd88601072f43c0287fc95210904388025509c1c95430904025908c1216430a04bf01ee60060610a90760bd0a1d40082d80081c000c28800838805da701bee072e0287872600964310428520b9402a508601281ae418283a141a81a4d0af07580b0a5dc1b6c06ea81b880a19803fb154194c532a042ac1ab2538cac10a0bc045458606b8003258d410a0d41be7072c428716ff302cc19a1ea4ca8107906a0758828620114c19c283f00fe535041d600a0a82841a41cc2c40411181be30a38c18ab5ab0728c2dd0860107500c953504180282f0a4074d4024e06f803463072a8286a6f80ea964c32b04187e077007301bbe072a028686f60c2a81d36421530b041a4288b941ab56839c1fef00a0a08029a90a00076212041b1a06a07d0755dc86542c1621950b041feb0600610a3a130e306507e002))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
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
