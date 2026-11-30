import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,false)],[(2526,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10039c1d908601003a03cc1d950201003c41d94c201003841d90c201003b41d948201003ac1d944201002ec1d904201004b803fb7101004b003fb7081004a803b72d01004a003b72c810049803b729010048c03b2e8c1004840372e8c1003fc0372e84100428010d0041800c90023000b90f900edc940400b700edc910400b500edb910401c0372e441002c403b6a44100500dca910400b00ec00cba950400ae0ea00cba930400e800cba870400e600cba850400e400cba830400e200cba770400e100edc640401002a1d94100000003c10a4009876504007a00ed95504007800ed9530400c03e6154101507c00987550400a600f96550400a400e96550400a200d965504007b00c874104007900b8743040077070009874504007506e00987430403c02dd900100d00a7640040341bc021d510100c00a65420402802995001008008654404018021950810043c01d951010000002fc13001d9508101100ed9350405c0261cd410018402594cc10040076536040000002f0401d94d0101500874350404c021d0cc100000037c100ed925040000008f0402ea48c10040098727040000001f040261c94100b009652704024025948c100000033c1008742504010025944c10000002bc1009650304020014840c1006005210104010010840c10000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x4026cca5210904026af952109040268e952109040266d9521090402641b4985210904026223996521090402601bc984210904023e230874210904023c964210904023a0f1f5421090402380efe5421090402360ed9542109040234fd32109040232ed32109040230dc3210904022ef93210904022ce93210904022ac932109040228983210904022687321090402249632109040222f532109040220e5321090401fec5321090401fc95321090401fa0af54321090401fb0fedcb80401f90fedca80401f70fedc880401f50edcb880401f30edca880401f10fedc780401ef0edcb780401ed0edca780401eb0edc8780401e90edcb680401e70edca680401e50edc8680401e30fedc480401e10edcb480401bf0edc8480401bd0edc7480401bb0edc6480401b90edc5480401640eb75480401620cb75480401600ba754804013f0ed654804013d0ec654804013b0eb65480401390cb65480401370da65480401350ca65480401330ba65480401310d8654804012f0c8654804012d0b8654804012b0a865480401291340d765480401271320c765480401251300b7654804012312e0a765480401730edc6380401710edc5380400fd12807654380400fb126076542804012407653280400f407643280400f512007654180400fe07653180400ee0764318040000003f042a608601003dc1d948601 0x100d8bfaea4a4100d80df372ea4a4100deb72e94a4100ce7fb654a4100ce8ddb2ea54a4100da7fa594a4100d9cccfb6594a4100ad7e6194a4100a8f72e50a4100cc0db32ea50a4100caffb64ca41009f772e4ca4100ca8d9b2ea4ca4100c97b654ca4100cdfe594ca4100a966194ca4100cb8c9e61d0ca4100a866190ca41007b7e550ca41007afa550ca41007a4a926150ca4100be0cd372ea4641009de6194c641008e3fb6a424100bcbfaea424100bc0cb372ea424100baffb65424100bb0ca32ea5424100beffa59424100be4b97b659424100b8ffb650241007a3fb5502410079bfa55024100790af7b655024100aeffb64c241007fbfb24c241007fff724c24100ae0bd32ea4c24100acfb654c241009c8ae661d4c24100b8fe594c241008c66194c24100aaffb64824100ab0ba32ea4824100a9fb654824100ae7e59482410089e6194824100a87b64c824100a9e61cc824100886618c824100abe594c8241009e7b6544241007ee61944241005bfa5504241007de618c424100a96594c4241008a2610c4241004fe550c424100aa3fb48424100a9bfa48424100a9099fb648424100a886b77248424100a8069faa484241009fb2a084241009f099e61c84241009ebe5884241009e06fe61884241009dbf9484241009d3f5484241009cbb5484241009c371484241009bb69484241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x552a48681011f11d61d2486c100fbe192486c100d8cfda152486c1011be1ce486c100fa618e486c100fc214e486c1011d594e486c100fe210e486c100cbd50e486c10118e1e4c868100ccd524c868101199d218868101191d214868100cb5520c8681010a8c9d94681010caa6e1c281011aa086a42c1011a1886a42c101199486a42c101190c86a42c100cb152a4c281010c90ae1d2542c1010a61c6542c1010f2086542c1010e9886542c1010e1086542c1010d8c86542c100bad50a4c2c1010ca0864c2c1010c14864c2c100b8d50e482c100ea2106482c100fd61e548281010a086194281010988614c28100f80c5d9428100ef908885d942810108085d0c28100ff9085942c100ff0c85942c100fe8ac50854c2c100ab50c5482c100fd8ab5085482c100ac5054c828100ee3fb6ea64100ed8fcbfb2ea641009f4fc372e9da4100bdbfb6a564100c8ff72a564100ebbfaea564100eb0fa372ea564100f9b72e9964100ee4e97fb65964100edce98f8b2ea5964100e90f8372ea524100ce8e88efb2ea5d24100eb3b6e1d24100ea8e8cdefb661d24100b83fb6a4e4100bb7f72a4e4100de3faea4e4100dd8ecb72ea4e4100dc7fb654e4100dc8ebb2ea54e4100e84db7b6594e4100bbfe6194e4100da7fb650e4100da8e9b2ea50e4100dd0db7e61d0e4100aabfb6a4a4100adff72a4a41 0x4056fb7d654a0405aea87c94b0405a05bcba9c54b0405baba8c54b0405a8b87c54b0405a6a87c54b0405a487c954a040561b8c654a04053fb7c654a04053da7c654a04057c87ba54a04057a87b954a04053757887b654a0401e557687a964a04057487a954a04053157287a654a0404a6ec9fd3b04053fed9f53b04042f954e93b04053bd96e53b04053cba9dc3b040576cbad93b0403fdc76d93b0403fdb76d93b040479c95d93b040421a54d93b0401b3b7d983a04053a874c93b04052c568ba9c53b0403ef76cb83a040534874b93b0403ed76ba53a040530874a93b0403f1854a93b04052c525874983b04052a523874963b04047e521876953b0405264ff874953b040479864953b0403e54a0854953b040520748653a0403e3954e52b0403b5c76d92b0404fa874d92b0403bb543d92b0404eaba9d52b0403b954d852a040522ba6c92b0403b3543c92b0404e24feba9c52b0403b154ca32a0404ea874a92b0403ab543a92b0404e6874a52b04013387a962a04013183a962a0403a554a952a0403a354a932a0404bc4b5874962b0404ba4b3874952b04042d864952b0404af873952b040429863952b04043c843952b040425865932b0404ae4a7874932b040421864932b0403ff863932b0404a8748652a0404a6748632a0404a4748532a04036d54b821a040363543a91b040369) (cond (Nat.blt j 6) 0x51c1198fa101a4cb8d54b0470b842180612a54a810ba8438047d01d0c86012b74b30a96328044e802f13af4792b30e50a9642804056554ba41b5890cfcc942bc2b4ed55d15e959d19d0f44b4efc61c817b24a1eb2cc4b5015912d942e85a30fecb48043fb2de010e606a00d965704cecc842ac2a4ec55c15d958d18d0e44a4eec0354c94100d5425042ea1ce01174cb7d53b072df552c11e20b74328042dcc86014aa01a932ffb6a810199b6ebfa6c101991a832ebfa6c1019feebb7228100b8d9f32eb662c101487b5fe5ac1019e32eba5ac1014876dfa5ac1019d6ebb71a81019cee3b71a81019c53eedfb71a81013df1fb69a81013dedfb69a81013cf1fb61a81013cedfb61a810199b2eb65ac1013bf2df65ac1013bf29f65ac10169ae1f65ac101692a1f65ac1018f32eb61ac10138f1f6a1a810138edf6a1a81018daea325ac1013858d2e9f25ac1015e2e1f25ac1015daa1f25ac1018baeb2a1a81012dedf2a1a81017ffa5bf96c1017f765bf96c1017aaea7b56c1017e579765bb56c1017dd78f65ba56c101885492e7b71681017fb2eb656c1015fae1f656c1015f2a1f656c1017e2ea3256c1017dae9b256c1016d7b67d52c1017896ee61fd52c1017c32eb952c1016bf65b952c1017b32eb552c1016baea7552c1015df2f595281015d723595281015cee3595281015c71f595281 0x43f2e1e010a40715bf0f70ad06f0e1070741b0a1250a144a843fb552011c036a15c100ed8550403b695410fed8680418e19364ac14b134abcab4aec18d8a0f5f544fed1dc28cd8524c053c0a6507a81a08cadf6152814ef2ad5f84af701c81b4053a3b8a86d95b06192a4ac100da87206df6192810fed8780761ba56c1014ccd07d7c1801d039c2c43d41c49c4a00d9526052992e0024c84c12a32a12af0b852180565fb0ba64180579fb6a14a413ec4c1d299364ec174b853a0519b6a14ca4132f014a82a01a09a03b130740fcb73806df654e81cb8d95b041a02ec6d53799217912ed2b42ea14a01da8e95b06a1764ec1242e14ca01a64d52b053f82e990e010673bf01480184e57c0b457607e00865230699764ac1a85d92b043fb69a010ba854804efc1853ad39c2ea0ca01da8e93b0400620fcb72806df654a810fcb74806df655281572e365ac156f0a75690fcb718041c0ce8dc10e0ed05c12896f56bcc65a932a04f4bd2615edf4c8681464b74d93b040364c9c1012956b15a41accd4500d953504fd0e896be196a4ec1248a50940364c9412ee43e5b523a0159419cd9c6ac647b3fd00d9525056950f2196a4ac1142ea18e011ac23c57e076310804b9401a847c5a30622f6207d890ba8648047ee1aa54e81202e18ca012bd015b8be1e2f262d3b636832e0b80b657d5a3570))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10e967e65ba82a0439d8c16c09075321804310c8601191e313594e81018e16132136603fb6da015bb1391f5245f43e4667a2ed159e02f42b8384cb54bd4b6d9764ac1d65e92b058a72ffb5a81015ad59c2c82cc057656eda8e54b042ea10a0100862f344a44b4f5b33e54314a1eda8659041a43b2df6a128107b66e07d3630e19294ac106266f572018ac1e818002e1910107b3a80f1fe95219043c406385ac12a00ba8660588589c51211251c3d4ef4fcd0a56bdb9c884994384856d4a94a70cb7438058e99a721b656c1216941c832190e01243b8a018cc3fb6e2010fedb78056943bcedcfb508c2c486e11fd1fb23f00954350559928998dbc46886901b41883fb6a2010ac0b1da6e95b057f82e190e01b7da64a042d990ea4ac162f0e557b018b15f83a003f2dd010a90e80fb3a7682ea1ca01682f6df6592810a95f73c02150841008542304021d084107a0fc742804463400b8544042e32e3b56c10e54fb018d55d03c8e995f82e1082010b60054201054d0dc14bb1f6552814a547b4790b8642805c808da1aa552816210aa56d2a507632180406e056d37728b0ae07b5e91215e30eb3eb43b52562c251ac28402615041008650306196a42c107012c0a80a5eda850904a9c9ec1b91f42892f596a486812be2b80065106058c99006310204d997f88b1a3fc4a036a01594dbc02ea1c01 0x11fa0ba6518040005321204010c8481686c4696e1354ec101bb9f94039509411a91bd471009542504ad06bcdc819cdb81d401d0c8c163b43a952a0401d90d81b7da43a043b769394ac163a952a042e908601245ff69b952c11ea0bc0ba6428057c400670ae1aa0af0b063417e47c4b25220647b5552f07a07b8589aa99652a90b0458c029948c1eda6529052c4f12137f37d3a50670cb7318042802c56b7da63a0612a4868164a921a058ea486810cb841805bd85008643604210c86010863108042a90a1b800b84d93b0612e94e8153feda5329050a006234f14ab1b767900a652504ec9507c17c07d07e06816c576574b86d92b041a0e959c5706a23b06901ab9ab01ed3401e85d85e81f18805a91a11f93b9b9daf4d894d3fa5482413b1009521305576b12b1fa1fc00a5425055c55bc6c44ac1e96fc32e1ce01b7da54a059c5ae9ce194a8107964ba52a0432dcca0107964a932a044b91129da5e93b042e94ca015f113b077b7d643a0432d90e01d64e92b05b036e194a41b86d95b05ad948c006816806a0fedb48057b44dd8cc5ad0d51ad7dd9a41884f81c9de55a432dc86014432dd06010cb74280418402dd09813373252f94a52ad00b4324054f14e83fcae003a4c94100e9525049b2dd764ec10b10b2b4d863a0431a60fa863a92b059cc1d96fc01385e21605fa336a3a4ac1) (cond (Nat.blt j 10) 0x5cdde385e4aac8d407686ba5a846c0be70f23866e1b50602247205386e4507189e8566a66cdb7e95b076e3a56c11a545d2e14a81519e5dd951a04c07646b64e80793e61684c4a5501addec1b69ad48cc4803fc491dd07ccf9c06b67af6996b45a26be16b16a27416c01d85acd6851942dd5208c599c6b9ad5eb99607f5395af58d41d4a148b403fa550113617037e6621f31e03e272e13c162c7d964a044f87d47971f6a128116616801cf5abd5f51842cd11156b94c9bc31665a372bdb8e96b04073b4dab42c4f0fdb878076e394ac106ddb8e54b047d14a1ad12802ff6df94ac10fdb748048edb86590462a374ba52a0436685a2765105cc5bf1f61928101a912d9ab84d84d04d431d0860147d012d16804d06d84cc7951f006fd4711032e08601012a52c44f0bb4bd49ed5f401bf1ac019fdde0300edba5059f07e839c398673b14eb86e840eb57046c019ec7e43d47d47c42b802ea1881176a3a5ac10e856d4ff2694697365fb0ba8218076a394ac101c903c07b07c03c43c99d87807d12a018d90a95208042a5486013a437e2ea061982ac7943f6a1e010e30791a03a700fda55046d9ed56d01ed7d803fa55411e15f327f49c8ce103c992a54a8164a953a05cb95dd1b404a606190183921c93f94c4241da6e53b0425622ec4681b3007fedf658e810ba6328058ca546c1012d7b6994e41 0x49d44f86c71f590e8101cb54fdcdd9858d42fdefdcac78080f6540061ec2a9b914a832e10a01653a90b06e13a4ec13f30c8432804031d0d017250c732180407b972706081e27d0ab0aa72556d5f372972f6bb5ad0665ab005421104ae01a5de81a83c88d048c3d12d1b0629de81df9df029c1dc03b61941344a08677675c86d92b06e17a4ac11694a53393354832108601418520a06e13a4ac10db84180406fc57a7261b54707e51431cc42010053100071f698e816230ee062a48d401e8061edbe1dd01ec32e152015757214f77af0d94ea4ac13e023c2c5e0c0118c795bd54f5bfc214c8601b85e93b07fa4c4241fe93209053d5ef031d0420164a931a04501e99bb95b1be001d0c8810c74318045bb1f6992810018286ea53257227e7601fa062c1bb1f94989ee403f72d8106f06e23372f2675676f32231eb2a92241bc0c7bd6b50ed8ec48c7c44a080018266ea7e306e06d6e82665305666f231e955c09f1cf87e0974376422210aa088dad002618d411ef6b71ee001b1b981a4901b9df801ac1a9b948bdcac98d58dbbc7fc79ca946e07ad6a50dceb51b48ad8e6a0f64ac174ba83a05d6ea0e811ee6c4908f0afe953290405682747360af5605281f057253e5ae33232e37642c3e26342261f747436465ba32a0404fc445f15908e0076b0636bd5ab46f0e17c3fae1e014403b6e1c1242)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x112656856a1380692b4136c7da43a044c8006081db16801a01829060cc3c8ad8ba95f98e860095211045b92e40255054147a1a03e02bb47e0c3a1ca95a36df952c1673060063e4d4332018dd9c19007682e657a3be2b947c77207e1f80f90609d5999c9c063e007f5063060b81939767635651a90b055e818234f816a0e80ab768061841fcaf95e16b9dc1ae080a9321805d8d3bdfdc2e1cca0115f8039c47266fc56269bb8e954a05fcd0b428c31d0ca010f4078011f5d856a5dac18200bf16b07701d80af9c7fd6f423b0e62aa5a876a0ac0ad320536276175063c83100761060e81e0addac5acdcfd5ccaf5b7fc6f323a0e52a95715bd7692761793e53c2b14d45d36dfa4ac108abced10f9c80d0bc01fadcf5695d9d97fa0a92fd2737ed06080aedbc48e02a838d8ad3bc5842fc28828c18242a756f7617752ca3391b5102ec2e061b472f73ba52a057e05ff136dce8101bf14d07b032190a01011a001d0c9816e73fb2247331ea4a18e94ac1c7d863a0406684644680b2214b8480073357b73d3dfc01fcbcc9a5fd9fe81a421e36671d19c07e073c39fbc1f8bc82e1cc98813904d82d01dc1e1cd0182d06b2aa5b06f462e7f11ff1fb0ae01efdef5cecedc2ddcc57fcd7ee4e31350b30760777f85af7ad7a94730b43c4d84e06369067c74d93b07597a4ec17f27bf0c6fc6b1bc5cadfb8a 0x5ec818ab135638364060986817e0b819f85f98b9ee8fa03987e1c88a806902ac187b0b81a50819624360bb6ea5b4018b59f4988bad8caa42c15ae5b2061982e48c11e0bd00062a8183b061b1500feb9505eb818a71321317ac2f67f22f732a62a67a7b653e1b012e1c7d9cf06bcdb018f70f47206fe27532e00db87004182127722a06b2e21e5431084a438449c1f030a90a62f11ba07e22d01ea99e14f1d817c9ed13b01ccb80183a01e9c183b7ab062904bc4b9ea56edecf1f6952810be1b364a532a044e5e8c0060d019767a65e00a94218058c418647a706280d12b00fedb10531295b67ae1674b413500b9540044871f6d52813ba0b823200edb530403b6d541dafed6a0403fad541724ed6510905bfcbb44dceac1860060b459da95016546113211dec182f0d5e5dc59cc02590d410ec016ccb884ccfeccbc077a5ac7a40752e0384fc0061e418275b177b061d03fc3f9de4bdd68d6ade8c2c803f6e541074060fc183572c2731802a194410ba652804fb92e0ca8b9c2e9d0a01063899ad78cdacaf4d9c5f1aa4182574a653a05be9bd8b9073a23f413e2bb13c57006f2ba204e40060841bc183a065941830775061b82b0bac03f6e9410f80f72bd7722f05a466077c5a634712c1f1eda65090769bf96c1060cc182066c720fe9530905bc4f950cc4c40394c9412bf3781391234a213a) (cond (Nat.blt j 14) 0x5af9ce190a81397a4a980063acce418e50762818c5d01adfc018e91737ee33862066c6bc7f86cf25098e204bd9d04946f06f46fbfa994a41371061a4186566d123db8ea6b0418836e1ce012b77270e923373d5372a453f1bf064062d018b6217bffa94ca414a274ba53a043f159d7a49e43bcc95cac3c58ea546810018e4061d5f9ccc4800cb74205306294cc418bd06e00feba505a7e7063805ac5a8d8d7dd98dacdfbc18a25771e91677803b694c100fea5505d9469459c1ece8d92ac2af13f08ac1afddcd0e53dccd00061c1ac0187f5741e6164060f87a459479c033f060dd0e43375332119a47a0035f80cf84f84060d802ea190137300a86530599948007bd33b63b4bd32e6f94ed06516369aac21e052b531061e83b83d06ad7843a129c3c82dd6f438c0062e5ef0ce98e92f0cb5be019a4738007321304c947c13ac18d01616a97e57f372f72d4a92f4c73d92b041f401d8c8013b5103902061d95ac1f84d01fc8c07f19d4006013e55ee1a99ef03bc6986dc18324a25680b70ed738621a056dc2f40784f137b66a47ba0065320056e43b06d0398182f5655390b401c13a45ed17f18c9a89ee08061c58f03acda0182e060a8b906cd590513207e47e0bf00a6535043c86d93b053d855b60e35205367260b101bacba16d5c943893fc0062b581363439c18287b00f1158d8cd0627c0ae 0x1b7c641a06a364ca8100db712043b6a1e01668edaf96b047b4af00065068064f1e6bc0688018f77e26a44fc4fe72a2ed3a03af00b7434052064a8186b06194183fb63c52b06df2592813ff0edb638051b7c643a045063d1fcd7d50ec0250c94100dc94306df250e810019337dc065c9acc19f7063e3fb54824151ca96c64d52b05586d9354ac114ab83ad90e013f13b5172ebfdc6a04263c63a10183447001959ab54f42a190e013ee7284a01bb0eba87804ca4ebc0064a5655aa99c93b0db95813a8aed4f86065a5c8876f8067d5c98192163a3a61aa62e36336d20ae8db0500643250590e54ac1620b8d964a04da006604419254818fd62a00da9570419646fd00da543046903b6e1e013b56336f1067b97dc2a5c8601066fd6f1a88c80a806c468c18bf1a17be5e0426b8d942a04030192000dc957059fc19e3062e9e9599c19ab062b40314c9414ae6ec067a57c8193d6f600dc54305be51c61ea4ca8162c0b8721805ffd0ec00818600023bd003063e0037258c100262a01ff5fd5fcc18ee17917819ed5ecd7d4cece9c22a31637277af0ac1bf1be0055f07f26e033a3a6061a03a424bc0c2c43b1fc03b400845ef6fb06685fedfc4dbdfcc18ec17717623c3b13393a55f37b16236bf7f52a85eb0b81bd2691bc0e50018a40dec9fc1889fe8db9fc818eb17617523b3b02a24663610ed7a6)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x400eb4a8063f00372a1c14c5b84c52b04f0a84218048893f7aff72a810b400394ff83ae10e0133ae3e56c13fe390d40066e8398388197506181765de148803719441ed6f95b041878065c002e608410eb8218041a705b6b7ca54a0403729441edaf95b041dae3b592813f3a84d92b045063afaff72281843c52b043fae9e013f142800c8f21364ac1438652a06df210e81002d5fededd90e486c1531920b041d0c42010019a5064bc500dc95304bfd59adf254e81b7c954a04fd4fd0187e01aec192b0a9066842a82b428c19e076f7216e9069b01a65068b558d9d4193c06588192f0a0581827fed53090428c1a3d53063a065061f19801874064c0fc828403d50d414f956333a615661f64ca815418ac062a819776a207c587f4b062a0198d68037218c11c35d0ca01ed7f54b07b63e5ac1064dc3b61c601358c43b5c420101ac419770a07cd069899ac1d81a3463127f64c932a0418b40096425043631002801fdd881a3f066cddb0fc0e80ed0ec07c40065cc1fc1f09b7c864a06df29928186c932a04037298410a86218052430447d4f00196d0756a76a3076079068e19841b01a2a6274e73280ba72180403724cc1a7c932a0418760658d9b81a2e364ca811e800a8722061f24ca81061d54ac1a3963f3ae12d0a8642804bd6593d4ec1641950b04037219414251e4c64d53b047a4186c (cond (Nat.blt j 17) 0x106588197c4f64ba00ca87007597e4ec112827500ca76507aebf5ac1a65c93b0419a3001a2d136137066e01a2e13913a5ddf83e938819fd064c93d04b0c00da953041a675a35675a14e7ba6d95b041932063b17067a52066e895e446047047e066995d02f0036e194100c653304cc9ee018f2c65d93b06d9764ec14ae065d09ac03ae99010fa7f1dc5f93b0772be4ec16b7065958840066984b04bc4b419b00688c4c0b952e019284ea067cc3b6e9e0134036a4cc106099ed1d91d896881aaa6e86e46a263c00eda840418e70639419bc0b74208043b619201b65c32b061974cac1565065a41977c65d32b043bd2888fc000953230418f47ac43e5b200197b1240668c49419f90669448819f8075009543105da03912b018fc4be00cb765041dd32b9063cd1a82f54fc2fc298456d531063f729b656c10a637611db81b819aa7ae432d94ca41065bc196147b0e8238003fc19a0067cc19f41200fd0710ba0737b2062d02f14f104a8063e12e8d066a01b0036a48c14190f64ac1357c990f24ac15e9065e5d064bd97b71be56c1c65d92b0587419aa582c818a1061d402e1490134d90188196a410bd2c0036a11417038e90f64ac122fbaed64a06df290e8134acb29364ac1003c5e837194ca410658c19614a946d0bd22a46b761064ec7c00065c819e6005432104037248c1c53d92b056ec1923 0x12354abcbeda6a054d43b2dd20106653c17b067802e86006b81afe0eda748043b699201a75d93b05294f9019f8060f15814a019bc0b6b4c653a0401aa1ae06da018fc1376b0064d0192ea7d852a051e88ebaf98b054c1e001a7f1ab0fc57f00da85304032a14c11ea1724ac117247c068dc1928dc8f95b07b63e56c10bd52a6001a51a163b7e16e56ef25d2a14e812b2a3656c10668c01a25361393b27ec001a7517e1a153712b56a1364ec10ba84180420639418a16bf73d10017a17d491d1bd82e9d06010b74108069d324ec1418320a04197a2a9ca8d96b06df2a0e81005d819f70659419f94ff6a50dd9c1a281c3a96cc3e8cb050920101c01721750095303041874061c81866067914a8bbc4a44ac183012c23d066e00067cf7194c2412dd88c9c2dd086010e4001a641704ec4ea0feb748043fadca01066f2dd324ec1b7c952a059e03d819fb060f9c98016a168067ac59d3cc19635254a34b1064e42f969c3b819ed320063fc19fc2c6103f53945065b419b90b200ca87206a1b256c14b7479005a1406b90183a06481c8818419f7003e419794e10ac0e6066d4183d673721067d80163068a4193e520138068ac9f43ae192010a400fecb4076e194e41b8c932a056b819b2060d818f84f86fc12c067c5de9b4644ba066a8016113e066e5f8c18fd06484d865c93b043c81a6c066c019ae)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1b85d92b0494b30b63218040194c841cb6d93b041a6d46407111e942e0c8601326cb8d93b040063a20caa42c111ff5ab41ae424b001936008632306e0f64ac1333cbda86a056d41a65068cc02d948c143b74cb83a072d764ac1066cb8d92b05d32d4e8164b821a05cdc1aba0edb54805fcad4f64ac1001aee1fa1f66b0060d86919f019fc4646766ac062a02c831802e9d0810ad07f067dc19f956938ca400a863280549019bd5677c1a23b4c863a04006ba01ae91f5060f45fd9dc19f706be5969c66f0c46ab060c43a1a84498247a6fd41606b001ae81f41f0060f05f99d819f600dca8107b6be62c16a26a8066d019e0069d002194c41063c619764ec1a85c93b05efc1fc1ba96fd064f419ab178241a7e09114006b885e01d1d2a0ca81067b72a364ec1007ac1b3669ba7d832a052ffb63e4ec1068c6ebb61a810078c196d0c959a007981aba1e206ba99e0182e061d1be019ac1818f6061a0ddc1a341700760c192c1c4069d4196c74a852a04751801c901801a41a6c7ba061c001e31bf008632504193406b9b2e18ca41068bc186f6730669c96f30618c18f1863d92b0430eba74804d001ab21be06c9c182606b885a198019e000dcb8107b6fe62c10edb64804fd019fb067f43b03b6dd201061a02d0c86017c19b9dcaf98b04306190fb1eb8f99d067b9d29886815376a14ac067fc01b5 0x156b7a9562068e5eac2ec19a50f300b8731041a43b4ca83a04e8019b7065cdec4182f0f6009bc9b03e01a706ae0f47b07e8066e03a4026e06d8c9bc18b70c1f9df418f11f96f1069c41ab75f506cc82d9ba41ab5725062adc8418fd4b92eb2a400ca866041dc1d42a419b44f3530009b09a49b41ab55f306cc04fddec18efba6d93b05db02cdad81ab06fe6202232a100a863307fb698a412227267a000a86230418f3f9632090419b8060f9ef83b40267067ec19f1060dd2981965a8d954a047f87f4036232e2a5060d43d5de5ded0d8aa9f9c183b7bb0ea001b3806cdc1b362632644dbb04ddbc01b6c28183c2361661ee0f80698819245ea06ab0606ee41ab206ab9c80ee4d84cb4d36000da86706e1764ec11f936106099fa0ed47bae368ca81067f7b6be4ec1001b3206cc41b3323f6f5061ec7a43cc1a3d62d269063dc18ff39b9c4c9bac1b67141837231463184567863a91b041be206b995b14c6a42c1008ec1b3006cbc1b2e23c6f2061e0b6e412f6e806d9036ea1e01060cc8b50fdd2e18e811e40ee068e18a09917801aa26b0063e8da818a20ca86480470689defc1abb064e699764ec1060a01ae973c76864ba32a0419f307d00dcb670448c3bc1a78069d14065da8f93b04287b3f69a81573001b256a9063cc036e4cc16ba2240ba3218040294c9c100a832705ecdebc1abe523) (cond (Nat.blt j 21) 0x1069b019aa061e81b3b06af19320ca8123317622816a06ba41a6506ac49c3723e4ec100a98a901b2706cb4a9c1aef62d06a95bc41aeb0709c18e306ff01af763d57f0615ea2715ff185cdb8d7b42dd0c6012601361b6005431105ee4192f7f1067841a2d23d067ac2dcc420123b57a738521a04006c801b762a127f2a26ec06bc98e13e41c3506fd41aea62806a8018be1f317f065d01924060e80250c8c1137009f49fc1b7406c80a801c20062f07c41af063606fcc908426a0c1ae86265f8069f84d07cdaf08a90d419221397f2009fc192d062ec599cac1a7d062e4027b06dc89e89f81bfe062e87bc1aee63406bb01bf152d0644f50ba8718041875070c09bc3065bc18ff060d5fbc49c1a7b062dcfc95fcfc01b2cb8d952a041836001b6f101ae706ba41bf022516112f00ca867041a785c18ea3ef00d93240419bf37637553b37860027506db09e01ae862e06b881ae406b981bbb14ae021287a6063f818fa72422206179be96061c01a7a22f26a2b9064d018e27ae50dd4af51a8186e066f83f5ee002770688c18670eb742804cff6994c2415f5064c4027427027172a062c01ab86be08bc8490bcc186438197462a06b90027226f06d9c9c09cc1abb5f906cd85941a71069fdc94192106fe81bfc7a1063d47f486f5069d470f4141be806b8c1abf72f7a7629248944fc19fb0f5 0x100a8537042e418b70b80bb001b3e063b8b801c60063f06f50301c3306cb84066c81962009430305f062a4ac81c70061dc206af41baa063e50d018b70619d7850c81b6e061e50cc190ac402be06ec818fa22f1a5174001b3b06ec4ae8af4906cac1c3d063e48b8d6b33899c298706b841ab5b65c93b059d81afc1aa0d3c0ee41926064aae3b69a813f200ae81bad06eb8adc406ac99d01ab82802994cc126317f06aff29764ec11ab101b24070ac1c38063d01aa85fe17f6f41f81787b6001b3506eacadc726117d06af41ba4062bc280306c941c2c2019770649d0b1cb4e80ed0ecc18a74eb06da0183d0a10fd1a406be5becaa43b2e1e01075122061e90a49881d81a72077001bee06ccc1b352b5146070d4c0658419b5063dc7953a418a55fb069dc1b66081ab306e801975063bd89418ad060ed6f56b9795ee5f944069c41f9cac1fc3ec6882801af71a10b306bcc3902844842897d002b406cd01ba706ea019b4062901b65070d018f02252274690c69c8f96f05e99d01aba2380e964a832a0402b2066901934061b1ef81b61001ba506cbcac01b3106fd8ab4ac401d50c41070c018ec22106ffc1af86fa63606dcc1aae1a200dba6504932b064ec19af00a8546046f9388187e1e45f40074324041b3e009842505ba04e98907cc2065f8192e06191ef0588006f901b7f070ac02614dc1))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x432d086012e443ba52a049b83b6d0e01b4da52a04009c5ae0181c1ba6071b4c90ca0c9c1af806bd818bc06eb00250c8815767bd067ac19e97bf250b5dbc1ae92775b606c941bf20679d9dc18ff6372f96383832e0ca0162606dd18e16bc18f400206fe4abc00cc9019a6002066a40481ba00719cbfc1bf43221fd5717b8341cea06bc81aee00c543505cc494270a94328041b7006db89d09c002610dc16b500db953041afc009832305cfc1be8066f51c97d818f5831a90b0432e0c6012edb8d953a04006ddc906fb01bed100254c841072c01bb1072f07cd59c1a2e061d0726c2681e026906bd98a5cc019b806be968558818e60c863280402f524364c860157a00d9634040258c8c1001ae2061b81b762627aa06bc18899880141b7300406de000c1ba4002071c8006dac1c322ea06f84bb41c6d1ea064a4193323e381b819ed062f41b7e33b009842704706ba81ae4b86c95b0447f97fb17b0b86418041b05f8a99924c86811732730628419bb001bbc2e80c1ae6241a4196e065a97c09c9aa05f03bc1a2e067a8494024c80c100b94b88b9870670679818b606ddc19a00086533041971064b41c65064841bb0063fd8d58859adacc18bd7715ed5f506cb42e94c6015737e87f42b64c2b428c3068a83ac2844ac4c4bc59e018be0fec748043c998406320668818265a4060916e8ef81b7f 0x46fc182d0608dfe48ac19b306de46f98c57847d8688037237306fd81d41cc1c81bf437537665bf81b6e7305ff064f8dc01c3926872c4d4ac1d2e0095327041c2e0709003654c0100c953004b8c03550d4106fb8187877406bb02e1cc6016b400b87320402e1cd010eb873804183c064d1ed1ed9bf0186687a942a0403aea1010b8310804ce01a2f065a5cc4196d063f418fb0eda83804cb43fadce0106fea0e98868183a921a05b9ee9b54ac106ab299364ac1637001c38363364067c97b47066e819b82b55fe1fc06cf9bb842262fb06d9819ae5ae6703fd06fcc1bf5063a01ae45ff071fca98b9dad87d03b5d0e0174da52a04033e360070d4d841bbf070d01c8dd819b52b21f906cec98046e9070901b396fb333563066dc19ef7a77a95b006bd42063941bf066d26306994ab418fd06fe0006fc418365a31f05b22e4643a52b04071733e581bbe06e00a865505facdc81b3b070a019fd066b4196132872b064d57999a55b57dc192506fb159018e15334b100cb87004cb81b3e5605a60cb8638043b218e013f362606fad6dd7d59bd6b0c0095325041ab9216b4e3c5cbeda8a046a19df69be56c1ecfda8a040335feda659049db2f69928128700b06233200a5325059a48accecba05e09cedf694a81001bad20cbc19ef062cc1bfa0649cbe9bf4193357e7e563ecbd954a05dd99981aae) (cond (Nat.blt j 25) 0x46a719364ac1184a08a9bf1aa5a9003fb29416f4ea6f95b041a6b0ea6438043b190e010751a6002c5ce819b2cbed86a043d56ddd32d8e8106999bb80073b01a3106cd41c64001ca7072a01c340b30ac3b03b432527c569062d818018bc4326e1a7d954a05c8c1bb132632326373a952a041b6225eb078400a90aa3ad3b1401cbf073901a2532537c075a418b3062e418b706ebc1c6a6be00a86340402a1cc813720a83218043ae9ce016fbc83d52b0403218c010709460eda738046e403b6a1417a3fed8659041b3800dc861041c3823732a062ac03a23a53a6069a01d65065b8cbc19300ba74080419e1060ecbe52ac19f9a7d964a04dc4db418a8070d41b34064d9df29f650a8100dfce84e89ce0273063c6e5067d8bd818a800df4df81f81bff071d0e80e841c7506472906de5cecb3018ff068f41c6427373733827561f9c85f038bc5fa502690699419f77a3072d01d6036e0629c196100a940404d8c19684114930087306043b61ce01069a0186437806591383a920a061f658a8187d942a051065f41a7d064ac192d4cab14070b1bec18655d9b4037937737a73606dd1f804068a1d722070f41b7273436c3af066e019b67e257e27906cb81c2b0cbf825ee6355ec001c6c0aa27b069f4b941935070c0006cb03cc8a018e8061a81ae200dd81c01d41ccddc1bda6ff06e8c1c3a6af 0x4e0086525041b7706eb53d01b2f0a4075072071234074cdeb41ce82f7206803add0e012b4067d9e9023be1a107b1003ff422402801c69d364ac12400730659dce98868106d9ae9b64ac16f40719c03fb073c81aac06ad066f206e36f3713bab7c854a04432ec85d92b0619724ac10708c0071e0fe84ad9a41afc366066d81cb1001ced3f93f50f207806906606522836a072a01b7f101bad06e941ba35aa1b4060c51dc0210c94163706fe8199da1fb32365528106e06fd4d88673e001cea071d84983cc3bcfc8fd81d419818c1ca55eb06cf81b7c3d0072bd106be01b760623670729ce073f9d99fa87f41cb906fd192a14a8172d324071c41b6f142e9d0e0173b0edb738048bdcea14a812a2066060b9aa899c826d0aa6a8776003b83a8494fc4fb41cf91f8729320071b5d841bf5b64c92b041bee3aab7c853a06df194e8100dc851049a036a3864c92b041a7c06fd0ea8ec9af899902253b3333001cbf3e773b06fa4cf01cf112106a3b436e2a7643c52b058d01bfc7382ef33132f001c690f93e90e60e2068656071e16f81b3106dbc0214c9410085425041ca00095203041ae806d98fe9bd9af836ea1a01070b4036a154123bda8f95b041b3f23e4640de8c7a8985bec1be9069ce99324ac16b400ef42e42e99dc1cef670073ac1bbf06f85ebc8fd8ee94a815ba0eca868043f6d8e01)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x106ee001440ba85380401c5a1e9c0291ac182400c1a10086532040285fc02194d0100817d0649401c1cb2006072cc0141cb4004072d400c1db7002076e0043e46213f13b1741750e1075c1bc587f6491074a41afe074bd3068e8036ea0c1060850ccaa01c3f23f0728cf1fe77906bdc9853a90b04776e141cef638521a059c99e08c819bf3fc0cb8538058ee0868123f004e44d50f04d02ed2301d2335ff01c3a23a39fc01d29068d0a8ca1f977406bb18f01aa6064c0b065901ab0060a81af806ef019e037e07db6da54a04fe0043643a1371331320b940c281d212dfb81d27068c8a8481f777206ba81ce406bc036a152017f9070dc8dc1d676e842b20196106ab41af506de41a2b06ddc1b73b8d954a0614aa42c10cb84380432d8c60172163b852a04012b43316416612c0b22436a18e01064e81aa60eda868041cf800dca8305fc01c2e7fe7e4073f41a28277069e836a1920100da864041b7406cc14ea48681065d4196f06843773b0da641805d9019fe6a0072d8012412742b13c13e0aa07b15d8c18e1062f418ad070b59d48d0206dc41b2d065ccde5ce4042a13a12312711d8926fe0085321042a01e41d81d48e14e08c1d32a0e817e67e81e5071c09d5bf41a227a6166004e8f6fb06cc42981abd081c257777376ff73406addbf41cb106db419f9065bdcd40426072b10950881ab4 0x1429079b9ac41c60251bc54271037b8072d90a88d419fe4f407082e1b24ac1001d16c82841a24341bfc2a9012d41b71068dc1c256a646d073e40076a0f4b4074c819c1cc1b0c06ca9c8c18fc7f76ad06ca01e32151ac206dc12986ed094306a981cb222f427012cc1b6f67306eec1cf746b001b41c12c989d3916b86e19c87318520a041bb32a4001da4074b81b018c1a12c01c386ff42100da86506a3654e812690ba831805f9033fc228831920b04ffc1bae072a9e852f806c19f9438521a041bf07a0012941d291a81a60749c1a044a81a271b0644a947b37b63e079844d41d62136138062ac36a21397ec13b13c063bc1837063c4a804f91d81b6d06a9c186f079a05807bd1b01a6f0668e0ea50a8113e068e01a3a161074e458dde5de800749c6999062066c44cd8f0fecfdc1c01ca50725fc0128d8061801c7e06bd97e8197a001d7717e17d0c1e3d63b952a041d331a7061c01bfe46f43f072a004a34a006bdc6081871075981c7b475060f40074892885fc1af6140255084106c84c1818ff063843ae9520100edba7051c4051917647e1af1b128da0694d078a41ba006f80fb2d8f486c17ab005e8e503b694e010eda5480402a54c01077a802a55001065b002a590010ff00c211d9116e1a70b700b8630041d3c06afffb694a41075841968069b018b446633eb8da53a06d8f64ac1066) (cond (Nat.blt j 29) 0x41da512706fb819b006fc019e0075ec1c6c43606d812f81bac060a01872062e99841a701b12370b706b9870b5063d212e94a811d0b41c7f4285be201d7cc8ed54a0723b592811a54ac643d52b05ee800a20624e64e707f0a17c1b3b4b9071bc8436141ce51ac06dfc186d062d58f01a23074bce232481ae1b8da54a042bd2d03fb21e010720ecc8eda6a05ee404e3076dc1d81ec44326c1b3743406ce42070a41a33064ad0d8182647d068a49800741d68076d41db607d07407a0750c1c6a5b1681e784b43e43f36b4066d8219a8dedc1ce81d0882fd1f0dc8186223f066d0e060953f800741f5071071a41d29064ac18244ab060e4f9c3d08f88fd3f5edcd478001d661f10724e0078073071a16bc842ef953109041be306f841dfa066cc5072f41cb7081d270748c19294774a9476060dcf9418fb063e48e9fd01bfd4237f6001db20763efa65c92b059f9ec81ce3ca5d92b04ff08dc2e41aae060f0a0174ba0761ec079592ed1e0342906ef5bd01cfd0718d306cbd2b41b7b0618418a963027f0748c2e9486015b622567a7af2ad3262819c7801a00501d3706c4b807407706b0780714b9441b2d06cbd2adca078019210a27fc078dc2429072dc1b79060fd8b81d215b51bf0a4423071859e4442838906eecab00076b12e13074d81ac1dc1c12dc1cd006cb9c9c19207fb078d92a81b2c0a1 0x10020c1deb0034ff06bdc0081de1002d41e07d82f02bc2e97467481cfb141cb1181c3d0769c01d0c4810084312046ac020c84016f33f6013e41ded0ac0b10b81f2381cf74c1c41b6d46a06dbc196146c060f12cdbc81860001d02dd3e02a82c42cc1cc7c4d073d920769c1c01db113306fe909c1d74071c81bfc067b01c78068b12d41da93a8290e01c7643943a1491ba1b4a64c52b052f4ad48f41cfd4ae62e1aadcaf95b061cea4ac14bc060f04e52cc0077a13d029c2cc2982c41da5241cf206c381dad12f06fd90f8182b06da119418ea064fa12994a81060d92f5ce108681008421205ba8186926e3ed1354af001b13c13b428c2882b42bca06890e805073b91d01a01da912b06fc92b41da1b64d92b050e4182606d8c1d3700ba64605f80fb5aa81ce800a84270418a9070e418303e96e6002ad3ac29c19c2993b01f81906)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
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
