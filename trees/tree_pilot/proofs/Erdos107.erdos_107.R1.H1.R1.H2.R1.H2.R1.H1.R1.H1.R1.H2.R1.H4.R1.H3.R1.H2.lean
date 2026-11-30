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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,false)],[(2526,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41d950e01002a43b658a01003e04841d950a01002943b64ca01003f41d94ca01003bc1d90ca01003c03e41d950601003dc1d94c601003a41d90c601003cc1d948601003941d908601003983bc1d950201003b41d94c201003ac1d948201002f41d904201003fc03fb7101003f403b72d81003e803b2e841003e00372e94100b00dcb9504006300eda950402403b2a54100700dca9504018036ea4410040ec00cba95040000008f043a4032ea4c1003a003b7210100394032ea14101200ed984040000003f04032a6001001ac03261c4100b00ed964040140366194100400a8765040000000f041880261d94100000037c100ed9560400c0366154100185b00987550400a300d96550400a100d965304007f00d965104007d00c965504007b00c965304007900c965104007700a96510401c03661141001c002e1d0c1001b802a1d041001b050098745040085001a4000007c100987430403c025d910100f00a754404034188021d510100c00c65400402802995081008009654004018021950810043401d951010000002fc12801d9508101600965350405002594cc10040076536040000002f0401d94d0100d00965270402c02594941009009652304010021d09c100000033c1008742504000000af04025940c100600521010401000c841410000001fc10032103040000005f04000013c1 0x1fd5210904026ced5210904026adc52109040268f952109040266d952109040264c9521090402621b79852109040260239965210904023eda4210904023cd94210904023a1e598421090402389642109040236121f5421090402340ffd5421090402320fdc5421090402300fb954210904022efd3210904022ced3210904022afc32109040228dc32109040226f932109040224d932109040222c932109040220a9321090401fe98321090401fc97321090401fad6321090401f896321090401f6f5321090401f4d5321090401f2c5321090401f095321090401ee0b554321090401ef0fedcb80401ed0fedc980401eb0edcb880401e90edca880401350fed9880401e50edc9880401e30edcb780401e10edca780401bf0edc9780401bd0edcb680401bb0edca680401270fed9680401b70edc9680401b50edc8680401b30edca580400ff0fed9580401af0edc9580401ad0edcb480401ab0edc6480400f70ed96480401a70edc5480400f30ed95480401610eb754804013f0ba754804013e0ed654804013c0ec654804013a0eb65480401380ea65480401360ca65480401340ba65480401320c865480401300b8654804012e0a8654804012c1350e7654804012a1330b765480401281310a765480400b50fed9380401650edc9380400b10ed98380400af0ed96380400ad0ed95380400fc125) (cond (Nat.blt j 3) 0x402e9d9865390402e7c9865390402b237acba943904036ccb8743904036a323f987439040368321d9874390403662ffc9874390402bbf9864390402b9c9864390402a3fdca9290402a236adcba9290402a0368cba952904033dfd9652904033bdc965290402add986529040278360cba9429040332ca874290403302e9d98742904032e2e7c987429040338cba64290402a1d98642904027fc98642904026a332cba932904027bd9863290402e12bb9875329040323d965329040321c96532904027398653290402afd9843290402f82b1987432904026d98643290401e5fd543290401e3fc543290401e1dc543290401bfda543290401bdf9543290401bbd9543290401b9c9543290401b726598543290402e427dd9874190402262eecba9319040279d9873190402e1d96531904023398653190401fefeba9090401fc2e4dcba9090401fa2e2cba95090402b7fd965090402b5dc965090402b0269d9874090401b5fed54090401b3fdc54090401b1fe954090401afdc954090401ea2b2cba93090402a7d9653090401f998653090401e42accba92090402a1d96520904016dd5431090402a4fed21090402a2fdc21090402a0fd9210904027edc9210904027c1b6ba9210904027adc82109040278d982109040276da721090402742239872109040272d9621090402701bd986210904026e (cond (Nat.blt j 4) 0x100dcd50ea4ac1012821d28cac1011f90de1d254ac100fce19254ac1010ce1ce54ac100fbe18e54ac1010ae10e54ac100fae1964cac1011c90ae1d24cac100f9e1924cac100d8cfb61524cac1010961e54ca81011a9d218ca8100ce550f486c100cdd50f086c10119d94e4c6c101188fee1d2486c100ede192486c100cecef6152486c100fd61ce486c100ec618e486c100ede14e486c1010e594e486c100c9550e486c100fae1e54868100fa61e50868100f9e1e4c868100ca5524c8681010a9d218868100c95520c8681010c1c86a42c1010b9486a42c1010b0c86a42c1010a9886542c1010a1086542c101098c86542c100fe8ece1d24c2c100fed94e4c2c1010814864c2c100eb61e54828100ff08619428100fe88614c28100f8cfe085d9428100fd9085942c100fd0c85942c100fc8af50854c2c100add0c5482c100b85054c828100fbb72ea1a4100a94fb372e9da4100c8bfaea564100c80fa372ea564100ef7fb25964100eeff725964100ee4bdf72e5964100edcbe0f832ea5964100efb2ea1964100bd0ef372ea524100ebbf721d24100eb372e1d24100eab72a1d24100ea0ed32ea1d24100e98cfff661d24100e90cf77261d24100e88cecb8f2e61d24100b93faea4e4100b88eab72ea4e41008ff72dd8e4100af8e9b2ea54e4100e932e994e4100de7f6594e4100ddf72594e41 0x51e6dfb21a81017832eb65ac1011d72df65ac1011d6e9f65ac1016eaea325ac1011c56e2e9f25ac10148ae1f25ac101482a1f25ac1011a6df2a1a810169f65bf56c10169725bf56c10168f65bf16c10138aea7b56c1015ff25bb56c10169e9fb7168101696dbb71681013c72bb65681013beebb65681013b71bb65681012d2ea7716c1014b549e61f716c1015bee5b716c1015db2eb656c1015af25b656c1015caea3256c10148ea1f256c1015bae9b256c1012ef23b65281012e6e3b65281014f13d661f552c10159ae9f192c1014e13c661f192c1011e958aea7152c101582ea3152c1014fae9f152c1014c2e1f152c1014baa1f152c1014b139661f152c1014daeb259281013d2a3195281013cadf195281013c29f1952810148a1ee99281014821ee59281013fa1ee95281013a29ed95281013993ea1ed95281005953e21ea59281013da1ea55281013813d21e995281010d72a7f4ec1010d2ea7b4ec1011a72bb64e810119ceb5dbb64e81010baea770ec1013ae59770ec1013cb2eb64ec10139e59764ec10109aea754ec100e8eddb24ec1010893aaea714ec1012f21d2a4ec1012e91ce1d258ec1012e11c61d254ec1010b619254ec1012d1d2194e81011ae61f4cac100e965534cac100dfd50f24ac1012e2ea30cac10118e61f0cac1012d2e9b0cac100ded5320ca81012921d2a4ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x56a91c92b11f1356e3120eca6480503c684056462878b904e11a82a5086010098427050902ea086013e30f5361415d57fc03550cc100d943704194c9d784accbc568c5a41aa5934cac1301d0c8201067fed3209051a12891c959192a4ca81c65ed3b06df29928100eca650772994e414ff1735c3b2a1e013aa324ca81ec9fd3b04034ccc49d0e42dd086013b40e6755996d16f8de0db9eb7c954a045ad587b27f56c10ba873804f3e31f737f0b7310804f92df190e81c95ed2b07193b4ac164a952a06ebfb1a810ba643804069f5654fd4b347d4750feda780570fecb8804bb4adc9e49d480fba72804aa003ee1c013e70f872180442700fba878044ee1ea4ca813664362805d48d3fd1d43cd0954ccc94dfd1b49bd000fba74043edd020153b46d2a90fec9880403550d4100d542504b883fb2de0147d4e70a8643804bc8ad94a9480f990f82b01d0c8601b7c964a076590ca410159bb2bf66c101597aebf66c1015e958eebfb668100253600253b00327a0edb988040094a8057353c624cbaed9b04062353abaedc9a04056fcaed98a04056dbaed98a0405fccbad98b0405fba8edc6a0405f94afb7edc6a0404adb7eca6a040563caed96a040561baed96a04053fc8ed96a04053db8ed96a04053b4a3b7ed96a0405394a3a7ed96a04053753487ed96a04047db7ec96a04053087ec96a040 0x1d96f54b058853c4012433c36067c4322260600626300f8006432506e3259281142d43dcf81199890cbbf65482410b8421804a8a12a54a810a0010801a43c90c01d372a14a41a8c964a0772a196410ba8428041ec0210c841438652a0772a0ca414b94710ba8318050e148681318520a041d0c4201003c96e90c8ca83b2dca0100ba72204b8838003fb254132b0e15e1287bc7c402a1c9c1153810f14817a98fd6f83b54ca010cdbe59364ec10770e106f016cc3ad8dcd94c9c7b402550d414fc5ba865a93b055f50a4afc49520e872180460b187ba32a053947e400e10e60625a84ea60bf802ea1c010eda878043b2e1e015003fb29410b7096c8d90a2d6f95d8bc90e003254ef4ed4f3ea8f53b048883aa19201a86d53b044422d96f53b04bac2a58ca01015fc44e50b863280400ae3f92af33bcb8d96b043f15b15a36a194e410ba8648048f92d12ca99764ec11bfda8f93b059328ca81ecfda6a054b14eb19764ec100c5724b40ba8328056ec18b2a354ec1ca8d93b072a358ec14ba4aa4b457c2360ba85480772a14e410086531042a18ca01ca8d96b04fecadcabd68cf2b2a34cac1015b58c4294af4b84bb58ad7e4ee4cd4bdc584e0734733d68401d08401282e9c8601290b4b201cc1e03075187ac7a469402a1c88100bcc1d84f57d4ebce94dfc68da0ba8438053a8c954a0402f8) (cond (Nat.blt j 8) 0x4ddc3f43f82ac214c8601151f8ba801a52e53ff280254c9c13bc2e00e00e2290f9ac07a03b486381c600d9535054fd9f41b4021948c10eddcb8529048300194c841205d44cc2902a83d8dc0017a17f3b73f92bb0bb0bd0e874b863a058c8789d2e98e810a93218042e5d2ea0e816a739274b853a0439450617652a6476085bc4b41ac2903c0da8000d9325053ebf64c824132f3ab67b005c42cd0c12d9a898caa42c10086323041faa0f64ac11261684f532d32b0e9677853a92b04e98073117116c16142b4b167d0076436041fd691288b9970e60651b4620060597c07f95891f09a99b02b80372e1410b8cb8d95b0588b21b656c12a18ea4ac1864a92b06a1b656c10ec8638057ecfda8a0590ea4ac1da6f95b043b699201004fd7914d99811c11d82e82bc3b2a1a010eda868051904dc7936a3e56c16391223254e3a64d92b06a1764ac10ae0b85218043b190e0133164ca52a04013613b66756f0763218051b02c0a5b63723763f446823c0760770ed07812f0a300fd955057b50f454f500d95250586324ba865a92b04a0a22f54390763108058b8da00643952b04ad02e190e011aa1b552c1032a3656c1502a82ea18a010ba863804021948412ad6274e900dc10f8288da8da18e1a910e88b896240a964380451200be3c20ac0ad103910bc02ac5939804f74f1ca8d54b04f03f6590a41 (cond (Nat.blt j 9) 0x47ff72994a410feca680401f823e7705b46f27e65a81bc43067c4b272406342cdca7539042dd042010feca7804f8c7e772e18a412666a80be007cdb9daec6d551b743f06b23976b42f46d532df652c1061dcb742904b8c035505411791be5be53a17a007421205bac9ac2e1c86011e1179156a9ba15a0417a1e00053203045e97adaf596a4ca811b517b67c1b41ac006b54d499c6f9d8c6fd3e5b8c68cdec6a15a406b61ac1750095425042a54860187a952a046985fc035484411a01ae56436400ed32507257b4ec10a95328057c46d42dcc86011b617e1a31a01a201095ab489dce42ec8d51fd49446e36bb3ed0e157533b1b0178cb7d54b0404235c895cdcff430b947d5230a96428046c5b80fa85d42f8ce006a95488d0dd3f5ba46c8a19ab5abd4c4bc4fb5ae4377b13308ecc3e16eccd4b845ac5d05bc5b406a8150d9ba06b972f813316f01a9d9d46ed300cb7650476aadcb653904adc3dc1ac0150c8416aa134190c83c372194e417231f90f263907532180772dd4e41006bc6a44c3b3f662812c7e50bd0b5afd2ac92f32efdcb743904bdbfb254e415e30ee0eba8780458ea1b256c107600dca87046942877218ca410feb748047b806730c7c5c8cf9c2804dc5f59f7654c82410e50e12ac006a5da508dad43b2dd2011786001d90c812e72e334388c1036ff5636a146517c13a0b1 0x485bd321bb256810e86438040515f0781b77677813b17016e57813d0e930fa9db0f01cc537774bd683b260e0177a4a477466c67a6761ba17f1bb36a1fb01bec182576345dd52ed823447f4a35213bd2372590a41b8ec96a043ae15201084a95c84f8d986802d4d23b0098cbc43d8cf46840060883ccc7704b64c8bddd13f1db83f04fc798a984a1bcb29b656c101290a76e4b4448b5dc91f1289db1ff04d903603386e00ec954805efc037259415a44fe0af1f1dc643290518dcfdcdc598797725482411bdca8d52b044f57bc4f048fb1bf56c1231b8ec64a043fae1e0101c8dbfc87654ab46f77623fbaec98a051b1e81398bc83fae9e016eb2242236234f74bbdcb865905cc1cb9c914897a19888943ae19201225ebfc98a04898aa03b25920101bf1be07c88c11b062384667a477a4f84e04a22ec6e61ff1fe5fe57a4f24b672c1e72ac72a7204fe5ec5e463e22122222443a952a04888bf47fc2e9086012231e7a4c952a043b290e0101bdd19c69c28c9c41b591418ce94cb47887950ecea55fdbec0254c94108da800b7432804863c0670089dbec7ac9b5dfd385fd578d6dc015084417201bd5a037a1e025ae93738621a043dcb863904d8853b2181822002dd0c60100b7434050cc6f0047c0e726633e364d963209053dc801ae019772d94a414b772900b86530439802ea198126d6ab)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x43c88f46d401e60629868862f3060cc21e11ae5af43b2bf6772e97b50e2009f0b98bc86c9ed94a04ac9d1fb94b9dc0ff8b2ac30032994c10e0738652a047842c08e4b1b16225bc349e4e1bbb7ec64a04ccc1f8a900709e07846b9ec949049c02ea1c817e95293818a017c34a9c3add0e015e63a6b7c854a048a4037215411a31a21b65e000dc967049a4876700ca8650772990a410b67a91b8667230008431206a1314ac11a61ae5f75b1ba6ed5b045d09b4a8f7190c6411ae07432707327807201ef86c04a45f5eb10a81bc0441835413dc3e80372a141061cc5bd6a14d8fb04b82d0c8601dcaf98b046b03ec3add0601b4c653a047bc9ed0e80261904117d625173ca8d92b042ea14a0122966162977bb65c82b0719764ac10eb653807aff71a810056b60046bd0036e20026f101e993c873b83b4243f43d427f653875de802774f118ecc80687a922a0610e85317a32b525be5c9c456d653a92b04183f3ba13d17c1680086321045fc3ec3b83a82d49b004ee0cec050657a622779e802fc2e5d6ea0e811e917d4630050634ec7a019a98a764007432405d8428d3d4ac41846a821a723a1a666f01df887604f46939018496741e20ddb1e893a9df038488eebb25a811e36ff66d2211fd1f30187de812a9de9980598dc08840060b48fc3f84d1e77f4a952777b7691c422012b36d36f123 0x400608c18a76eb12a060a5aa47062dcb9802ea1d815f85f476e2e8104b02e9d0e014e9a74c92b05ac000608418f646b46f1c81f606d1fe7bb4e9a65c92b05ab800af060a418a16e50608da8c014c80417f8009532105ff418f218acd6e519d1aedd324ec1766d953109072a194a4100c9325047b87d9a9d38400a82e4061e9af9ff17819f16f98c1090ae81b802ea1d012bb17200c952504c88bdda90037255c15bf0e84bb6272f20ba731804bca9f258e817f552f1e84bb963d21b047bd9eaa1b152c12b81e90b700af01fc28018e51e17ea7f0060b95a01cc7c8198d16b7f630892a3194e8126c0087321042e0c86014e71a4fed5329040354c54100b863406e3218e812691e636d00dc8650478c7887e10d8b903a98807e8aa82a1086011f21ea5f51b92e80ba091127014d1590af42b02dc2ac2e07982d002ea0757e37b72b15331e77eb53d1600ba872804aa1a060895887e54062a018720ba65380402994d010eda54804d0f12fd00a863304037295c11ef0618c18610086530050b02ea14e012b91eb5f55ef21fa5f8501f00638d9fda8c2fc9a1a6cee49fc7807a03e0ad58c57ac03f59541ebafd6b042bae3b1528110ac42802affb14424107e0ab643c51b046e0006733d27a2b40f80019802ea1901dca8649054b04bcbc09e1fc818b06a057e638738521a041bc7802ec02190c81) (cond (Nat.blt j 13) 0x1061bd2fc5d98c5efc1d5cec187900df4de573b80a57e2601969265061d0dc0a583a8aec7bce80f7fc25ffa9f2552810828d9fc9c018754fd16207e5af72126853b00ded63e4502bdca8be87b4eb8df980e87f87e07e62e7149a55889a8cf5cd0eca99314ac1164061dc1b1d9f727d52c1fdc9509041995cc037a734fdc9529041871068074160060aceb40375060f903879cea0de0389ee8ec03a9d0e014697bf2ac6e56a1119dcb8079c18293ab13e066dc6f95b05fb990f24ac16f7254dc82a101d90186e061a8ccd4da99324ac16f50018380f63723a80bd00c5435059dd2e4037255416f200c953204c954c4186527b66f531920b04adff7248241a86dc5b05b7fe1333a0010ccff59c59e4fc51ac0367060d01bdeb1ec83b6ea201064c88b81837645fc4f929cce427a73694331b866f4693ef0018320eb3284e82e743617e2e8063c13988e41938061801868062f9ea82d81a1bf99b82e90b90c01b10b0c802ea1c6010781b64e36f30ba7328044f0b89412d30186052c26500b864404ff471bfb548241943d52b0725354ac1a7c943a04014ee99881bc00e306094192f060dccc03e659354ac100d521505bc5bbced6e3b5528107a328015f5c9c817c0b864280725b552c10f300d964505a6fc963d52b069f250a816eac9ed54a0400b86fc53e325678002dcca3aff72a8122a570323 (cond (Nat.blt j 14) 0x403f517a17b0626696f72f30640e4dc8652907fb219641123063d418ed1b87ab2e057544f983b210e014721354ac11e07a5467005a43060d00062fd4bc1a12841800065e85cc183e00dc987043bdbedbd41c52c4816bb86c54b05bb818e4183ae18e01ebfd98a0552e4074072062d159978818e60a8621805ed578c1c21b250a810159c1886b1dad7e5694ac8016b061f02a190a013b60b40f51501b3cb865290418e6062f86a5df159ae1314ac10eb843804016706b6212ae3b40059459818b6064e0193400dc9530418a5060fd1bcfdcf951c50ad0a43ae9d2011aa061d2e1b256c138ebc4a827615a1062d4badafc1c8c1ab073271200163060f1eb818b8064d2d9324ac11418b32a90eb6438055fa19324ac1ebfd96a04182873a10013d4a9060ddb8dae419461a5060c49ac193aff7228100ed44ec03fb2d014a6060d1b83b1be56c16e51217a5062bc99d1b7c864a044d9ad319364ac1275004dc18a006299d2a14e8174a653a040214c94156d46376d73100eba640418a6b65c92b041835004c04c81975271061e82c5ff1fd018c18743e20096321059ecc63b4e94e54ed7e91a0dc95329042ec7e47e9cd8ee89ec3adc8601060dc942b19cae18f24ac10a407d7f60a1062807ec02dd098176573f076b4c852a07723e56c1001878065b54e15803f89b5d2e94e81ca53109040 0x156b7ab0698998d9cc627c007b403aea1012b856706c4b50eb8738043ae1ca010c6065841837060d559d49de9e1ea50a8163e0158d59dd8ccc1bfd5961ea54e817b24f80eba64804bedf9dee58943d8dbc01e7560009642305c8e1ea50e81064da1e990e817290b20a4b64c52b04289f8188018bc53e13e6f87f4439521a040437063d82c5aa92062c018a8061e90f019bc7246ec52642c060a9d81d89da819365c037195414e57292c02e9d941a7b954a054ce9ee59281722db9fc5b052d4c07c064b50983a990e015e643e0fea87807abf71a81eafdb6a05ec6d9370ac1010b92e43b6e9e011fa00dba8506ea371ac106388ff6e1b716c1c964329047e018a60614a200fac6bc28019f42f067d06a0669441d0bc7d019736f16b94e53fb7f777306494f8003b595414a46f6ba8ed6b04fe8fe0fec066a472066907a5db1b9b7258ca412819275632682fb1ea3f76311e957f4e30a7421804007a064673067b803ae9d010651ee0eba7380402a1cc8148fc8216d00ffd98c690485c9d38c1b0197b6731599402ea18c14686be63e63c063e0c9c67b63432610ed12e71deb8fd6b044e01a1ec4d006dc39818f87ea00fec685ca4ecc3f5c8d2fc1a19bcb8818b1307063ccfb047b91e00fcfec95290418f462c77e00ec9840462e42b15b7005f95e15d95d08dc18f4b7c863a05f9721b552c1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x40236235472077067cc18f0522063b1d06699ec01a5c1d6d16c02d53f860d6c9db1ba94a81aa262c37d27900fed530419a937d0618d3945d00065d88d48d1680f95ef1ee81a2626e53443e0d9c81834060c9890d90da03d0737c0f5372dcaf95b0538c9d92908c4182f0fd01eb019a43ba3661610609000634622aa6255ff767060c56b59bc022f4a52300715def1081ea8f9d0f4036a15417b30dedc1a2152b4e1b7ca54a047d404a222d22c06e4f93e400da863040372a00100dc867050dc19b6436a190a414d00ba8708044f90f1e8819e5063881a6d064886069c0183e065f36a194a41064d419330c7b92e418317fb27f63d27d06096e1b24ac10118489418ff060ec197973f571437472dc65209045fc2950ec182255ff18e92c91c819766b03694391a340022343f77d063f486655f75ff6a16635fb4342bc4350ecb7c843a04546f369438c64d52b04182f00d5213050cdfe1143800ec86504043a1fe4f46b61373c4e54c2df250e8113700196a271165060c89b97d001fa06585ae51c07ed0dddd5c066e018b54e700cba81041a3f33b006542104196f2b6065d4196d061941861060fc183b078063cc32a10a01060b8a42c3af42500ca872057bc036a114133f2af268060d02fedf258e8100a432506df290e81ecaf54b072bb552810fec878044a51f84d801ee060e54c54ac183b (cond (Nat.blt j 17) 0x54a4da000819e8004064a400c1af200206bcc0066e93b418490ccf5fb1fb819a853c090bcd8d2700278276277066e41808007543104cedfa8193e7e852823d5e2653c92b054f5fac19a35252b8cb65329041978dc65329049c468c3ae1c20153c87a920a0419277a301906ac5da02218997b1ef1ad8026e26f5480678d877b064a5db54d5de4197f0df959b4cd02521065ad04479cc061b5bf59fc19ed2f46a11384342b73334ef1342b5009b49b8197e7e4cb8653905de4192776b53377776908398acc19690fe38ad4794a061adbed9fc19eb009b1da1dd94e13a8197c7e277806499da93b12f48a10c41976094901968347909061a9be99f819ea01da47193ce99724ec1012f89a49a1080f00532100419bc06ac9177406489d99db81aa742c52c00da86504197517d3326ab2ccb07763061c52e0aa89f421bc5f93a82e36f52ec6776af0619418804a22661be0c406191bd0183e67606790bac54b3009952841961334192cb724c8241c93ed2b05bc4183b06786593486c1009809852eddb418fb7674f34f1064f4a92dd724ec1127fdc932907fb24ca411a9067a90c91ac0da6532905eb819664e8012d04767063d5ce54842a1fc5fbd9dd9a4014c8501065a8183a7ea23fba8d96b057bc19633244e5008e12b419a8066881e549034a45f25f6539321a04aa1e8d7b4fb8da11061b419ab 0x5ee029d0ca011ff064f418b9fdc6439041aa906c80197c37e5ea074068f02a1c86010ea721804036a19c17f16b7067fc1963065844f95ce99770ec113b136067d19929ee4ca81b65dc3b076e7f0ec1135014fcba81cd28419b20647b606898196824edc03f72941156d53d832a0ca010a2da8f53b04196d068c5f8ff6994e41570067b8006a06b2e5fdca86904ae419f4fdc865905fadfc4cd86b0006b066a83068a8e00dc937041935001981ae9069065f819a4066a1a7ac067f0193e5a6064e01936dc9321905cd40250c8811e0009743704193d1f423ba7c953a0403658d410659cecc1a7d0689419b5066ef597e4ec10710649803f719410678c1a2f066b55959320ca813a3dc8f93b055ec19a10679e19724ec101d781973065f4f7a157b067f7f64c4241194d15e19e83ae9c6010eba7280419e200a8720069f24c6816ae18706890193672c6b620f018065dc9065b55d5abc2e9d0a01a7c964a05084623a378062d54e529419b7a7c932a04ceff724c241dc9f53b0419fe064c1c99ac29f254a81200521068f114fd06598196c065c003f72541773069895b43d0032a4cc1061c9fc98e98bb727f4ec16fd064bc18f9063cc2e9d0201067b97c81ae57a06fefdc653907f7254e4172c065d819f864c952a05a8e9930cac16fc0ed864804ed419f3865d32b069974cac1066b419a7561)) (cond (Nat.blt j 19) 0x418818d8890a56801b7f009543104186100cba61057a0da0192a6ea6e67e6066d019b053c73cb86c32b055b1a9d6a0025909c153f0659019a8066a802188481c65fd3b055854e803f299415710fca8780559559005ae06c942f81b763c19b365a5fb1a2062069941835008653304192406bbdef83b60ca0106aa403614c411c18782ee34b00a8646056c41a292bb1aa1ee37706dfc19392250c03714dc106690032e32f0b8063fdee41aa50e36f938fcedf218a81064e9d29886813236791f672f066953dcb32b068c40068f018fc7b606a88182c068d8372e4f100a8642056ac594006be8ca82cd5fc1a3a063e9ed01aa05f606dac4066a019a206c4f00e1460067b992a0ca814f701684c9c1af80b10ad301a3806da402614dc106695bcc8065ec1b39063ddec41a7d0bb0609cc5ed17450b8c036e99415a636c14fa803219081727065f719364ec1b65d93b04c841a270019ec1e7864c32b04da4000dc8350403724d41067a01a40068fc29819b71198c1a2d2297ff0669c1a6701ee8295fe818bc06999e9019a44bbc96d53b040068f01fc28dee07066d15d8183e6606343e52260659003190d4100ba8650419a23a40698887f26e0067f8196c00ea9640403718d41eafdc9a055e44f4056907a068d81e41f55b55ad2acb7ae068b819b4066b95c0196e06ad01838060818e98b818243bf (cond (Nat.blt j 20) 0x5e13571f687964c32b0659314ec1964c93b0419fd068cc1a2300dc53505cc05ba6dc5b056bdbdc068e95c12f604ad11ba06ca99b99c06f01a3c0c1a2e060241b680ed63280405fd3185925c4b5a3a51b83ec0edb87804036e19411b806bb19254ca81061ec187927043506a96d9724ec10b5067e819f45e3b65c32b04196b06bcdfec024e5049c48e1e98ca8100d653105cb329b54ec106b956f95e41a277f164a953a041936007383f8489dee192a4ec1067d000c48019f70050ff067e80101b7d0097637040101ae90040f7380157a8a94018688015ba4011bb000c183700206cc8006ab43c4dac3c03d0da81e01bc1c18c4806ad419f7067cc19f57257275b33be6a15b82341c19ef114f94c2e1b14ec1c86d53b057a4ec4ebc8b8036706aa96f43b8da03b43c4506ac819f006c06d067d1c88eed6d659354ec14fe7235af67d06c883a41e699354ec15705f057300964350419e962d0726295225394305262b05f53a8016e41a01a53ed06280fe42f081aba7ee064c835f0069b803625b83630ec0670686293d89cbc0196b53b4fa527069c50b83f41ba462b070181a6dda65309041d54a1fb019b6066e9d895cd6bc3a65c32b055b41ab5067fcab0e90ddd7c41b33566065dc19b10b93f8016d4d803a53dc3e8cad5a8b568a64d32b05afc19ad001aa05b333f33d33e0e74f5294881a6c 0x1003085b8183b003401e989c00c197f0030727720030773c7e800c5a41a68002168069ac00664133890742859859059cef8b06ca0742142600eb874043ae1c601062b8197462d6cac21ea4c6817715fe060ac4a02e50b81a31b7ca32a041abe726dcaf93b04edd68c006606a06bf81b8406d1610676018b073446a06c8825fb56a068c01ae60fe66800c5f313e0690650668c1923739060cd6f81b2b5bc7b566706b9400819be007066070951891840141a6a005742e1cca0100362a3c00c1999e8008eb99dc0082cc0098a40131)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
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
