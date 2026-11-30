import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,false)],[(1110,true)],[(2749,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400fb00da9800400f900ca98004048036e9d0101000dba7204006e00ba9730400b200cb8750400b000cb87304007200da87104007000ca87304010036e99810000003bc100dba6404006000eb9620407803ae580101c00db96404068032e590101800cb96204058032e580101400ba96304050032e194101600da8610406403a619410173002e6194100e00db76504030032dd94100e00ba76504006200c9765040060000006f0402e5d9410029819002e1d9410029018802e1d8c100288400a87650400a000000cf0402a1d8c1001f4800987650401403a6154100300e985104040000007c100987570400af00e96550400ad00c96550400ab00c96530400a900b96510400a700a965104006d0a5009765204006b0a3009765004006300a9842040000009f0402e1d14100f00b764004034029d900100d008754404006300a654204006100a65400407c0219510101d00865400406d6007654404065400765420403002a60c81001a002594d410019802594cc100c00765340403c01950d810000000fc100a9822040000000f04021d89410000000bc100765240405c025944c100000037c100654160405c024c84c101500732130404c01cc844101100632150403c018c84c100d00532110402c010c84c1009004321104000000bf04025940c10040032105040000008f0400c840c1 0x40275a53210904027395321090402710ad54321090401670fdba880401650edba880402280dca9880400c4d00085b8022413f0dba98804017e0feb96804013b0dba8480401390dba7480401770cb97480401350dba6480401740eb96480401720db96480401700cb964804012d0dba5480401e30db75480401e10da75480401bf0ca75480401bd0f875480401bb0d875480401b90c875480401ef0ed65480401ed0dc65480401eb0db65480401e90cb65480401e70ea65480401e50da65480401e30ca65480401e10ba65480401bf0d865480401bd0c865480401bb1b60d765480401b91b40c765480400e70dba8380400e50dba7380400e30dba6380400e10dba5380400bf0dba4380401ad1a807654380400bb0dba8280400b90dba7280400f70cb97280400f60cb96280400b30dba5280400b10dba42804017f17a07654280400ad0dba328040176076532804013f07643280400a70dba7180400a50dba41804017316e076541804016c0765318040135076431804007d0dba218040166076521804012f076421804016716207654080401600765308040129076430804013c07652080401250764208040138076510804012107641080404003fb714100e00edca704006500dcba304006300dcba10402003b724c100600edc870401003b7214100000017c100edc8304060036ea081) (cond (Nat.blt j 3) 0x479fd50c864100ea4797950c864100e9c78f150c864100e94786d50c864100e8c6fe950c864100e846f6550c8641008fbfb72c241008f3fb724241008ebb72e4241008e3b72a4241004c7faea4241004bff2ea4241004b7b2ea4241006848c3b71d824100cbfb61d8241008b3b72d4241008abb72542410048feea5424100487aea54241003ff2ea5424100cfbfa59424100cf3f259424100cebb2594241006fffa550241006f7ae550241006ec3ceea550241007dbb72cc241003bfeea4c241003b7aea4c241003af2ea4c241003a6ea54c24100ca3a594c24100c9b2594c241009b66194c241003872ea48241002feea548241005b7a9508241005afe5508241005a7a55082410059ee55082410059499661508241006e3b72c4241006dbb7244241002bfeea44241002b7aea44241002af2ea44241006bbb71442410029eea54424100b9ba594424100b9325944241008ae61944241001feea4c424100afa594c4241003f7d50c4241003ef950c4241001deea484241004965508424100ae7f8c8424100adff0c8424100ad7b0c8424100acfecc8424100ac7acc8424100abf2cc8424100ab6e8c8424100aafe4c8424100aa7a4c8424100a9f24c8424100a96e4c8424100a8e60c8424100a865cc84241009fe58c84241009f7d4c84241009ef94c84241009e714c84241009ded4c84241 (cond (Nat.blt j 4) 0x4027bfeba919040279fcba919040277ecba9190403fccba7619040378edcb519040376edca519040374edc951904026dfba951904026beba9519040269cba95190404a8fe965190404a6fc965190404a4ec965190403e2eb86519040364edcb31904023dfba931904023beba9319040239cba9319040237ba95319040476e965319040474c9653190403bb98653190403b99864319040332edca21904022bfba9219040229eba9219040227cba9219040225ba95219040464c9652190403b298742190403a998642190402adfe542190402abfc542190402a9fb542190402a7ba542190402a5f9542190402a3e9542190402a1c95421904027fb95421904027d37d9854219040431fec321904042f2eeedc321904042ddcb321904042beba3219040429cba3219040427fe93219040425ec93219040423fb93219040421eb932190403ffcb932190403fd1b7ba932190403fb36698732190403f9cb632190403f7ea632190403f5f9632190403f3e9632190403f1c9632190403ef33398632190403edfe532190403ebfc532190403e9ec532190403e7fb532190403e5eb532190403e3cb532190403e1fa532190403bfba532190403bdf9532190403bbe9532190403b9c9532190403b7b9532190403b53b096532190403b398432190403b1a7432190403af97432190403ad96432190403ab 0x1017c994e442c1017c194a442c1010f550a442c1014f21e54c281014ea1e4c4281014e21e484281011b552484281017a4c85d82c1016a885d9428101794c85942c1010b50854c2c100ff50c9442c1010a5085442c1016f4c85442c101095094c4281011e3fb72e641011dbfb72a64100dbffb2ea641013c11cbb72dda41013c91c3b729da41013c3b2e9da41015b51b3b721da41011abfb72d641011a3fb7296410119bfb72564101193b72e56410118bb72a564100ceffaea564100ce7f2ea564100cdfb2ea5641010ebb72d9641010e3b7299641015cbfb259641015c10d3b7259641010cbfb72ce41010c3fb728e41010bbfb724e41010b3b72e4e41010abb72a4e4100c8ffaea4e4100c87f2ea4e4100bffb2ea4e410108bb7298e4100dc5083b71d8e41012832e9d8e41013f7b61d8e4100febb72d4e4100fe3b7294e4100fdbb7254e4100bbfeea54e4100bb7aea54e4100baf2ea54e41014abfa594e41014a3f2594e410149bb2594e410149372594e410118b2e194e41011a7a6194e4100af7aea50e4100aef2ea50e41011f7ae1d0e4100ef3fb72ca4100eebb72e4a4100ee3b72a4a4100ac7faea4a4100c94ed3b71d8a41012cfb61d8a4100ec3b72d4a4100aa7eea54a4100a9f2ea54a41011a72e1d4a4101393fa594a4100e9bfb72c64100e93b72e464100e8bb72a4641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x59ea1da4cac1019e21d64cac1019be1964cac1019d21d24cac1019ae1924cac1019c21e54ca81019ba1e50ca8101c854cb2c6c101bfd4cb246c101bf64cb146c101bda5970c6c101ae59de1dae46c1018ca196e46c1015ae952e46c1014f550ae46c101bc5ccae46c101bbd8cae46c101bb54cae46c101296a56cc6c1014cd50acc6c101a9d8a61daa46c10189e1d6a46c10188a196a46c10188e1caa46c1014a550aa46c101af60caa46c101aedccaa46c101ae58caa46c101add4caa46c101ad50caa46c101acd8ca946c101ac50ca946c1017c61ea5468101ab4caa5468101aacca994681017ae1ea4c681013f552a4c6810179e1ea48681017961e94868101796192546c10178e18e546c10178618a546c1019ee0ca546c1019e5cca546c1019dd8ca546c1019d50ca546c1016de1964c6c1016d618a4c6c1019a994a4c6c1012dd50a4c6c1019999654c681016d21e5486810199d0c9d86c1019950c9d46c10189909d9468101891984c9d94681018fd0c9946c1018f4c872c2c1018ecc86e42c100fcea4ed42c1018dcc86d42c1012ad506cc2c100fb6a56c42c1012ce552c42c1017bd5c61daa42c1018b4c86a42c1015b61ea4c281015ae1ea44281015a61e884281015c21ca542c10188cc86542c1017f194e4c2c1017e994a4c2c10119d50a4c2c1017d99464c2c1011bd5064c2c1 (cond (Nat.blt j 7) 0x4006182597b0ec1019fe953b0ec1017eeea7acec101bfb72fa4ec1019e6553a4ec101beb72f94ec101be372794ec1017c6ea794ec101ecee1f94ec101cad976e8e81019b65532cec1017a6ea724ec1001828965c93b040667a54c93b0405e3ba9c53b0407a5b87c53b0407a3874ba3b04073e865b93b04077f874b93b04073a864b93b04077b874b53b040736864b53b04073174b973a04073074b963a04077387b953a04062f54b953a040733875a93b04072e865a93b04072f874a93b04072a864a93b04072b875a63b040729874a53b040724864a53b04057c72587a963a04057a84a963a04057874a963a0406ff87a953a0406fd87a653a0406fb87a943a040777722876953b040720874953b0406f7864953b040670dcbe32b040569ba9c32b04072bb87c32b0407a6965c32b0405f3954c32b040767725876b92b040723874b52b04053da95b32b0406bc865b32b0406fd874b32b0405e7954b32b0405e554b952a0406f787b642a0406f587b932a0406f387b532a0407336b5876a92b0406b3874a92b0406b1875a32b0406ac865a32b0406ad874a32b0406a8864a32b0405206a987a962a0404fe84a962a0406a587a952a0406a387a652a0406a187a942a04067f87a642a04067d87a932a0405a354a932a04067987a632a04067787a532a04067e874952b040675864952b0406ef 0x10018a4779d7eb96a04006288192987eb96a040720d8ea96a0406fe773d7ea96a0406fc0648e1faa5a8100192187dcb6a040063fe1f729a81001835c8dba6a040060cddaf1f6e9a81001831063e61f6e9a810018f787dc96a040061bb236e5a8100186c061d29f6e5a8100186a063c61f6e5a8101ba1cff1f6a5a8101b9818ed87da96a040063ac18a9b87ca6b040061aae9f25ac10018e706296e1f25ac10018e50619ea1f25ac10018e387cba6a040060e818e187cb96a0406b8062fe1f2a5a81007061e001c18ae007062dc01def401daac019ab0015ad4011ca000dccc009ed40060b018b3060d6a1ee5ac101aaeea7f96c10018eae96fe5b0406a7ba9fc5b0400639ba5bf16c101ea3b73ed6c101a86ea7e96c101e93b73e56c1019f6ea7b16c10018bcc96ec5b040679ba9eb5b04077cdcbe95b04077adcae95b040060dee1fa56c10018b2c96e95b040062c325b996c1019b6ea72d6c100182fb87c95b040669ba9f54b04076cdcbe54b04076adc9e54b040663ba9e54b04077f87dba4a04063fba9c54b04006086e1f152c1001869bac654a0407fd87ba64a0407fb87ba54a0407f987b954a040061869ed9528100183f7f587b654a04062e7b787a964a0407b587a954a040060e5ece1e995281018a6ea7f8ec10189eea7f0ec101cabb73ecec10188eea7d4ec101886ea7b0ec1)) (cond (Nat.blt j 9) 0x1005d85c1fe01a6700fdcb40538d3ec18fb00cba82043f72a2014b5060dd48d3b42b47d419b234c2832e9d201a7b953a07ae9d4e41ba7e93b07a54c42417b8062e29ee4ca817330ca72180485d4c281009f9d298ca8166901fa87a821d0ca01087421804329d0a0147574a653a05ca80063d3b73eeac101fb72ebfa6c1004ebb6ff26c101fa7aebf26c10018ecedcfb9b040133dbfec9a0407e3bafec9a0400639b72fb26c10018e4dcaeb9b040131edfba8a04012fecfba8a04012ddcfba8a040062f373b2e281004a018badceda8a040127062e373aea2810018b6dcec98a0400648c18b4dceb98a0400fbdbfec7a0400fadbec97a040064b03df6dff9ac1003dbb6fe5ac10019ab87fec6a0400f1dbfe96a0400669e1ffa5a810018feedfb96a0400649369fb1ac1001922ba7ec6b040061fb723adac100197dc87eb6b040061eb72fa5ac1001878dcae96b040061db723a5ac101f941874dc7e96b040063c02f36dfa5ac10018eecb7e96b040063c369fa5ac10018eeca7e96b040063b2e9fa5ac1001969d87e96b0400659f21fa5ac10019650648ee1fa5ac101ec75fb2da8101ebf5fb29a8100183edceba6a0407abd7eba6a040060eb73b25a810028b6fb25a8101e975fb25a8100193587ec96a040062b01832dceb96a040062ab6bae5a810018a8d8eb96a0400629b23ae5a81 (cond (Nat.blt j 10) 0x107fdb9fe5b0401f1062f4bf4f341aa400c8724043f61ca010c8210807b61d464182a631a0446ee5401d8c80107607531080435666643240018761e818bed7ec321cca0100c873404ffd1ec320c82017f0740061c8fe4e8d7ddb9c32a58e01001aa510321cc6013a02f46e4006f478c1bc19690700715255291b71b51b3416f54cd4c4d8c19d1481815cc3f4406a8421c84201008732404df4bc5b8401ba1e0064d06f01b0196606d06e5221b0526346d14c06c94b81916e8d80e3dd53a2620fa570566301a667a66386e00054301061298ca81087430805d1821d082010784f4eba743907a58c42414dca98c681006c86e0190193e0650664fa061f01bd09d4c681066a75b93b0401b21af1b51b1061064ec18818d3dc6953ec3f7212011a85241a6522616b8cd01d884201eba621904f0ec067c54b1788ef8fa01876063ca12994e816e90084326050181b0329d0e01790fd0edfeba751905ed8210c820148c9d442810018b9067a818eb6e3009543504b888b0da7b954a0418c32e9ca010cba73805ca9946813be7ae0873208052dc0061f213298a81eba65190492821084201063858ed0c5ae48869ae552817032990e0174a953a050c98005dc5f490648ca2c5c5bdd1845bd3ac5b52fc1a6e4a70ca7328047061d3ae994241eba653906e9ba56c14a70638c3298ca012e9ae54e81 0x590ca6518043d419a60fb002b41a6b0659444c0321c88157a0fdc728043cc894026626c263065a018bc063b82a83f721e010f7067c43e03e50ed263b3ff7036190a01c8d864a0461a70fdc748040321d0012e50818e7062fcdf4c8dfccffd4dc006698636a62606099cf0fd90b94864c2c1066d4023b063bc18b42cdd01aa33418ae3fc42c5ec320066d032a59201062efa5484241649532a0432a54a016200019ed4818e124242f158bd43f3400064a0321c860106d5697e11f7ed87539055983883c81ccdd01822008c818ab067a4f9c021cc981e96210904da41afd00e963504fd018a25e83f0064c0bd018b0065e02fc71ee064d8022e0629c3f60ca01062e01978067905c868363a58e81064cc19418a90096431043218ca016233e7108ed865390761b94ec1065c418a90018b2065c8ce1fc1c990864c2c13fb066840066f0616a178064b09294d0ab1ac8eb8ec01f0b119c0ab9e81ba12d01970d86e95b059fccd43f6192010190a546c14a02ca300062d019b7069a003aa5801596e1c901920098a1071f001a66066d43f61c2010fd8748054aca8daa4e94e9c1cc1d0842016bee96421904a8c32990a016644780fd86280461b70c8642804203b6190e41d86e54b04193f76703ae990e41ba6e54b04193c764007cc6ec6cd6bf61f94ec1eba6319041f81d8c4201065802a7f94c4241)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4d941b05abfa548241fe95309051cc5cc4f05c9caa5468116512117c0659002bb2e106d84196c16d0699c5b85bc3fc1dd106c80377b2c01d9088130d88d818e98c02fc3ec395c2760e100ae4afcaf8aecf06bf819c5ac1a6516c16d0fd0750a100fda84041ba60bb13e0074324040210c9013ee7bc0ff66c066d0307541d32e8e814637a301ae19b09f89c83b8392e9b94ec11600f00e40688c5b0394fbf6a7f96c10019622b3066842d41d4cd5b9c0321d1010c874280538e10aa46c15640c842080418bb427510a0402ab2b12ad644f41a3713e13f0ef067073068fc7bc7ac7b43f71c2010690fdc7380419a7066b40321c08100c8742040321cc815b232a3bc73042e0a94080630c864380418c28990a4c6c12dfc03210ca016eb6fb0689e12a54e813ae3ac4b807432080419e70629d4ca442c1005325060c5b9d9957d5484f84f941d8c820106799fb90ca542c12ed0ca94380407f35270678dbccea402fe0776e2009510304bfc187f739642a91b04498193400197b07fd8fe96a07f619464106f07c067e41cbfa544241009cc9e49c049419ff1261270b73db0689c1b6a063a4b10181f3a91b5063b41977067fd865390761bf96c10670678428c02702760b40658048819fc1231245b806c9c321c820164800875250401d884810075202055f86005210105fcc8a46bc187957b0f7 0x4187a0019ef3519c1b41a6133327f0690019ee00ba91304a9c1a3927b403729ca017837290e0157d1f91fc00b65350594ee46c15610c18294f5505f0689caa4c681674300ca6e93b04b4f672a531a045e003380679002ea4cc100ba903041b750dcba88049b41a2727b2a3070988341a2d2c9bd946e42c165b931a0437295201419a199bfa4c4241ca5e93b05d294ca811ea017d032e8ca0106cccbf4698e721a90b0400688c6265065d4929d2a4ca812879407b69ba56c1498d83698ca010699c6c419a70019a81e00da65180419fdda6e93b048f83729d2010dca428050d9086a42c1065d46f06e402060e41fadcfeb8a051efaebe4ec10659802ef0cb9548043721d20100eb953047e002f32f91a5069fc69869d91f30af2eb2e9061c5c9dbc59fd32372312330b20ad067ac19f100ba65704c2e996e4ec14f5069c41a75069b694ae42c1a51b90b0694ee42c118cb21f294a8187ca54a05d3294e8172ca51a046a84bc197200bbcba45ecf1e90a52e16fd069d4afc5f05f492290679e996e46c1069b1b9a996e4ac10699c1865a65b90b058b88a82800329c8810a400ca7420452be1b8198e18e818a01c1c45acda91e9d2a54a81203a06904a1085942c100b84b9c70feba88045c81a6c1731741e007c2ba1b400feb9504add8cd8d589c1b2472b6ef6a9061ec1a63577068fc1a3b) (cond (Nat.blt j 14) 0x400752108047f594ae46c156f002848902b02e403bb0a70da7428049a42e08908e89c19c8369c860126da7cb32a041a2246c00361d060100d87440505d4c2810d8410804034ab0fa8e3c03b00caa5bac2dce8c03af06cc880feda880403ae0b6070b81e8bf01c28070981b1cd0e802d0321d02012ab2a70af007640205cdbfae4c24164a930a04006adcea42c48d9b0753bf5418fb26322006fa0ba41a692f70699ce06ba432d4ca0100b75370453790ad00dca8404a802a0efbfae94e410ca53280403a30ab068bc1be206f2bb069d4198ba418f523d063edec5ca5bc4b0675a75a506d061228069ec029d0c412bc0710630a00c1a3293a4ec106a00186c0771e523b6b86260700029c9e428403ae9941feb653904037c0a4068e88a4e0682ea062c019fc5c18b200a95310420a127507d6000a206898ddcb80ac81a6c2b836c2e67a8dcbfe9b053655fe132d4e815ae74cb53a047a00329d1813c7d956260a900dc4dd41a2106ed0accb8c02a550810fe9548041a3100fec940403b254c13ada8c954a04cf03fb2a2010fecb88072ba55281cbae95b0582a4068f81c018e477a7646f26ba4b85951ba2f29ba56c1241ae106aac1e061ec1f3a62b91b041f47b0372992012635fd3a106f2230792b50dc7428043fb212015f71e51e7001b81b6c3361f506c0c87438048fc19c7a3aebe56c1 (cond (Nat.blt j 15) 0x106496d970cac184a652a041dde06bcdccba7539040ba7e95b043841af0074cb6521906d978cac107f069d8006b9c1b69062bc1ce3009543104182c00cba93041aef6c02a590014e4649310a0457fd4230eafeca9390418f8d8eca6a069930cac10003fb2581d8fc96a07fb0c4241964c31b04042942d42a071b4de01e8361d0a0122906bd403b6a101741bb2db6e95b040372d98106be0dcb65319072d94c241b65c93b054ad4a41b2323c071427530a046ae12a4c6810d8420807f24c42410f3061b65e93b041af8d8feb6a072e994e412e4d8eba6a0403c1ba4070f4032e99413af06c941af706b947e43b61d20100d87420402994c411c1ab815ce018307a8653a91b053f59953ec1af522e17ed8fec6a043a3197a4ec1001bf0366d8ecb6a04506bc444f97a1001beefcba539042a3b7f2e2813620fed7480403f00f8070bccf8192e0bc27d42632806906b8802d94dc106206ab423e10f50f178006ca8fb83d81a7a0ba78cc81ab032606b80192c24aa019667fc774076653b90b042c57c42dc2ac1ae506b8cc9c72384ef27c1021d4860141d2994a8123072320b01d6a4ca8175a632a0418b40e5001b23069ccf9c2cd75eb0b106af45005432104a8001d4c9011fa2d8c6e42c11003bf84a932a0489418ae0bf00f841a6d06adc2ac2b51a74b93b048e4509bc09ec9e02dc2f41a2a 0x10660a606698294291e0b146e4660ad00ba637041ba1065d4e18bc0d983e1d0a0151f89ee8edb2d8c42412e8083ec182d36b465061bc03ec0ed0ef06ee90004e84d91cd38c04a54600a706de81b7c4681c196a59188186c3680f83ea0c03b258c10659cdb4047f4a406d9803b6e4c1b65ec3b05000eba67046f06f42fde33906cccbb0bacc84cdc1aed0e9335011f11fc0324c8c10be17606cc51a4406194d843c4f8c1b610e70603352e92ff001b2906ca91e51f51f91e90e11801cbd5c5a01a60cba630904a2c3bcf841b3f186e1b064fdc7440b306cbdeba7c32b0418302e60e4217630a04bec0064f1962c2bf3350e17b27aacba7439041a8ae01bab10bd00473477072dd0e850ea3bc06ce866c1baa10af4ccc021d09017af76d7a72b61232f2068b65c31b04046f470474072d10dffb6e4e410e63b806cd9706c9b6e7b0ec1db9fe3b050b140a85f6441b38064d8193437a00dc9350403b2584142c001afb46a073bc2801bf506506606cf41cbf2d94e41216072b419ac3b826a0620d87408042e01cc2e46b838801d904817c1962101c6806da01b62060e18d01b43fc1ec1be606c89707c005320204ef4f8584f7fec3209040468073a41af4469465072a0ecc1b31064fd8bc02a58d811a974eb01b2a061ecb653904fcc7b003aa4cc100fe93504b06606cef69bb0ec1185fc03fb2d01))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106bb8183e060d9536536e001c790698c01508041cba5209040294c8010718087fe7f4cba530907fb244241fec930906e8f246c1181c3842a531a050a8c428106cb00060acce8783fb24c641ba4c93b045070cd0a94c281013d86e81be70738080739c1d7d085a4ff4ee419f5062f4ebd3841ba9001ba2076886e41be6072fd2075c01bb41c1cbd075f081e0068d10e81bb818406ea07a0eb87b6e9724ec1067dc19e3daec96a040075e52f4cf8196dc96310904c9c0074813b41bb31b406f841cba00ba633041d7600b96310402dd8cc1076c1b3313a636e06e812e0ce69ed8ca8106ad4e8c4d40070a139d3ac3f41d2b42c068a849ce981d7806106ef01cbc072d41cb3fedb63907b6d8c241edb631904fcc036d8d41db6e93b076dbb0ec1cba64390439b2eba5ac11360065303040194c4c170036dcd81066b419a3074ed0940369cc8106dfae970cac13431b606006dc6e9f24ec1001b7f00a7523041a7e064c081c1bee06db8029d08410f1ba4c32b05cf9eb81c2074a521a050694828108741080406c186a0fe7004b10f87390750eb33506d9d09d8c681061a000709c1cf23f72f836e743e9fadf8db1a30a42f206f95ce6e970c6c12ccb76ba55281069cdea40150404142a510a043690420106fa2e930c6c1001be84a74ab074d02f4186e070c81ceb067a839cd9828828c1b7a0af (cond (Nat.blt j 18) 0x51d41a270a90a7001ca0564563781aa217f3fe3a93ff2b01381c2ec3b94d94a94993f93d13b8806cd01c22341c34227101da7074e8192c064a819be06cb00372d8c142b425061ec187322f6c6d42ece885911cc1c390ea5f1da9ec3b051b82ec02696ce98ff02e03acab54cc4d548d3ec44eb4f1141b3106ffca0758c6070c41b35077a53f52fc18fd1c3064947a554f30fecb78043e80071ed93a406cccfe82d83a4aad4c44cd4853e43a1d0a014e84ee00ea957041b2d06fec6074fc36dd0a01077913e018f8b7c954a0474b900ec937054981c2a1fd069e05d4fd11985b49e0913e13b07700cba75047b01cf40e0014e01be453307783b6e54e4100ba953041b2a00e953507b6d94e410709802e994c1241c651418f7271fe95319051a81862061a87f8dc48881bceb49c47dcae47f038074fe4ac1e5fec95390448aeb25528107f071a8288023752f1b743b1fb06bd419a75bd060fc186736e3aa1f7ecba5390434fa4a81e100fec95040063d1c90fd03f4023352b06ff56945c8029d0881071903063b89986c89947d90f13d15f018f2fec653904fc4052852746046c1f417a4f23ea063b800718c1bb352606994588f841dad075984e1c1ea641bf71f1073dc1cf043106460285136c3e20b1093c568418ed16e3e946b179001db2073bc1881da006f901dac070e01c2c1a50928019a0 0x7b6994e41075b41c7626922a075d06e47e55e01c642ac2224a001690457106207f078b41d2d0659d5bc18e31a600dca86041c36075b54f8aa8af01c74071b06a46aa1d70cac11ae6c4d81cfd1b22e01b30774ff001e22070b5689f2e307794032a5801075d4196b709b44075b4196562f2bd2bc081e41a634b316e6e9070cc1c371b71a2001e205a00d8b81d74065a9b26c065a0406da1d2e123346a468065b01c3a562560071f0b071a0df07b01c62d8fba6a041bbd0669c6807898068a40075c8196600ecb9504223022c465065a54fc1c79379322001dfc57857c075e81d81e24075c019665c9a0193e00ea9500582bc06ae4b4a70fe96480403fa610100f87440725908241964c32b043fa1d2010f84208041a364fe84a532a0588cabc1c312aeba5ec3b04057156c57007594193b308f4e07b122077e4193306ce58dc19eb06b06c9c7f81c2f101db60718402e994410db95480429429829c2a87841a3147f0b10f00b3001dee56e075881938248e8b07800b6531041df5064bc19c1b231fa070ac02e94dc1068dba57f0ec106ccc1d612ac141d2e070cc6dc1c2d6ef0c1ce510aa05b192a54a8107080012d1281ac06e94056412817e16506fe858c4a4056706fc95983e01d3b064c40372e54123206cb81dec069a18b019e0064b035285200e14281670ff1b8070f03ab2e98c641122)) (cond (Nat.blt j 20) 0x54d54a48e01ce34690748c1cf7330060a51b419232be378062951b0ba836990e01001c7a06cdc1a35e96f54b0418a20a96438040073e97a08074b01db1076b4bc8cdcaa099d3993881d74067f0193c7f8060a0187800a543504636336406c8c1b2123c2a8065001c76079a9798bc86074a8032ea541072941c7d5bb2ef23d3342a54e323e06cb7fa5902413605364382eafeba659041939067e4a8818230cba5380405e52ed079b42fc72b1181cb72a80819a906ded4cc7e0ba96dcbad38cb9d901790bb01c6f18ac018d6c89b16d8ba88fd2fb73fa6281dcafe9b0419b000ca964041cbf072e55dd1a002e8076c93e09a019a401e0779c60fec978056a89c41ec1e660b80aa06bf01d665a8065b01c706e22b02b5072e82c41aac06aa81c7c6a647e078d803299541a6dca5a055c01da33b8072b363f2da811750021c1a7c016e585a50b3077cc1e6100e95330403a14dc10a300ec837041f43b21d201074fd4bd4c569d5c41ca5070646e86eca847807945a079005ac4c1e3c0ae0a010b00fec33041a663b0ca81079694c1e01006e06bbc1e29072ac1ca7071bc457b0f3075b01c632a30bdba5c63b044c80318c8c12a646713306b0f3016b81e360a807a078d09e871fe214c0babfae54e41065c41b63069e5394ac80258c8c11bf0cb63280405aa00a65330452750ecba88047e003fb2d41 (cond (Nat.blt j 21) 0x100cba770528cbf00077cd4f189019b6066e14e841cbcc06350738d2f0b073ad88c48419b7b74c53b0403725d814b70639c2a5d0a010fb2ef974c53b054df1d394ec1066c14d00072f81be3072a419611c8018c81cbe62e072f41a41b81d7c07be01d722fe065c819a00fd748079c41be2069e01b6afe9521905d2e54e8184a952a0432dd0a01062f92b81ca4064f3a5bd4ec10a96328040072dd8ac188bdc1a39060956062dc19790f606e8c9ed70605fb067075ad5bd58c1ced073f4206d8d2b92e834bb144001cb662a2f6562073f09e95b81cec568061068e018245418b6065e03d41a22776066075a8183006e88196459f5fa6602b418b8d0a75b91b0430da7328052e03072a00623062e4ce8bd11dd1f11ec0074d188d8981cb20627526d7d8bc89d81960068d019fe772065d03c5107598182c63c87cb53a0558cabcaf8b2e5060ecfb11929cae46c1a74b92b05ff418af56700dc742040369d1810da432806932d4e81537073c4183b5419a52e9060de9f2d4e81183b29d2015672bc18cc21369ca81062b11f000729caec1d3b074841cad060cd1f92e1d0aa46c10d87328041c792f25634674790fed84804abe13698a81017d81ca25f334b881a242b6060b019640e106db8998193600cba9104a5e500874340421d0c6014ad0cb743804ee41ebc071d01b6411d0ae46c1430472 0x41f710065215041f74077a9f893e89a82c8752a66ccb73109041cff0748ee9f14ec10da7318057acbe55a41c39c96f53b0419b407b01a841def4d5893d41d370843108059b8014c40c1072b4007c899f9a89a84c3e30be077881c41f2c35f5e2064c81f39241ea65e4cb7421904036dd08114e53d4f0074c99a97a01ab807b841ae8c964219041ca93ba064ac1bb9074e41d37feb9519053c95814b8bc17881d60077cba7519053c80074a01ac1f3306b802cc2a02e01de607d881e65074c98d81d6c1333ff10a87f2d9464106b6632aa1f52ab117b40074981efa06910192a07cc41abe3bb078882c42982d81de407d801e390603785373b20a1201a81ab006ab81d306341f4ca64219049f89fffb2a46412a72a85ea002cc1db706607c8401d90c014d6d82b52ed4c49a801d0c94113a0043202058d98b86c43744681df2530cba6519054c0066d63406df018662018c1bac3ed07acc1c6e62e019b1db5a51713252d00a7433054b6e9314ec1ba6c95b041da800c9533050a98c681776e7b16c1cb9510907b6e54241fec51090418e4631950b040298c88116b07692e8f146c1018fc1cef660073b81dec078c19b19a01a6e06aabfa590e4100edb97041b6a06da01ef6063d002a590810a97328041cf6d97e53b06e9b14ec1312b3fa5886417eb7e94bd47c063b482441227391bfa58c641))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x11270fc078c01c28075c01c2a070980254c8c156f07cc10d1aed4fc2881da56a92f52ff66b06ef4a66108e88e901b25077e4192b001dd3064a92001d7907db5ba41b01fb5077129078b42f01f770780aa62d076b41e731240f9078dc1f3f601b836dd02010db741804372d920162c33f481eb307681a901dba076c8bbccd83610ca01181fa006fb65c91b041b2c0095311051801bff070849841f287292f62f76631ee1e8a64c93b0592a4428163706e019f81dac075e81e6c065d83b052f45b40cbcdec1c981bec06ff9ba992a54e81001a36cb7f95b05fdc1bf7019e819720e8078f81ee6075c81d766361a99314ec17ab631372068feca9590418fa7f40dca538041bf3ecaf95b04006f9418af6eb74a951a05fc11850f01bf42341bb07bed8d806b46b95f9681fa30f507d8c1901df91f507ccc1d77543075adfb55d81b01bf353c181afd064d55c41f01be306f841bee9bb16c1219e8fccaf4a5a86602e801acdac819691f307cc41d755f7601e3d0dcb748043c81df66a007bdc1bf02f2e994241210b802ea544117fb6e5641075b59d659314ec12b706ee968ae9bf16c101ac1abd7e0facc88b817d18e02a7ae7f16c1201bb7001d396ad6785ee101f7607de03a81dee008743604a3f20b5154b59bc1d230749c19bb182887217c55bcbfc06a86ab074dd9d97b0193e0db7328041df5 0x107585ce994a81069a16c80065cd0e994a8143a520a041d35068c40731076f448545ec071f8590361d0e0140e8d9d4369d0e01ba7c54b041e35079841e736e9ba6c54b041ca0076c04f01ff813b00a6432045844f81e39cba4219047f49c95c4ad95ac719ba003725541072cc1b69641950b041fe127407aa0029d0441074b6e93146c101ca9906811382a21b0964c51b04ed1ce990a815a0068d81d2e0bd57fda6ec5b0406fd076b81dad6e4071a81c745e4fedb91904f84193f078b47c81a6d6bd06da725bd52c1066d04d000ee13b078fc1fa90aa0bc07e07fa537fb1c207dcc1db1076d5ba479c1ec1c210e807447c0709c2b81bcc917bc013a07ea02a41e3e5bb141de6323081c380c2c5d811ec1e2632d064e01b3201be17b43b96801ac1a71723076dccb01c2506c6e9001c36070c91ddcf81cfe32b064e32ebe56c10789406f56bc6b40680ad0eb070d006f835fd4307807f8428c4d41e390e807e8c2902d8dad8f4a0ea1c1b3d065d51d822ff2065b1001da46f813407e88c7f40e7078e028c2d41dc1fe000b74350480e8141b3b065cd1d1fc4197107eb81a6d0a1079fc4b848cc9c1a1a959fc1da900ea953056b803fa554106fec2360582e10f41bfd43006701ab828c2dc06f26ef36563757646c076940369d0815661ba063cb73209040075f1bb01bc1fb812c07de81ec2fc1e78) (cond (Nat.blt j 25) 0x1001893068b070f8732805a94973313c079fc1e2b3f8062b58c04ac863407acc4b800788c1dfa073801a2c5b71ac00c9643041cfb1bd52c10716a807aa00078841dff1601ad12516123a13c01dc4472e13700a87310418a31a03f20ec071d658f146c1124078901eac62a12762d01da9dc5db4a0688c1eef658c46b41eb1078e55b4d94ddcef45e4b0074321041a200a82c3610860137f6f74ab4aa1c600fcb820508403fae1812611f987ec93a061fb2568107295391dec1c75124060d419613aa01d9818367ac071d01ca477a4e3001b7f06afc19a5061fc1e7307284ff80761764406901ea807ffc1bac144078c1590db8ed003f6610107f00fed97052fcdd81c7e072801fa507e9dea13adb881e6223a065d8fe41b7c01d81d9425ff34685c9dbfcb8c3cd2858892801df772f67707ea01baf318b401a007ab8282a072d01e22343079c025a85106fe0f2001ca5067bc1df506dec073873e762281ff906e981cb40ea95480403faa541072802d0282817c07aa8282655ec88c43fa90a0106df403aa104100e874405b9d1e51e0307c80cc4d077fc029d08c1067a81dee0e001bf5bd5bdc3a41be506e941d65623069b7fb1946415b666c141e6001ce05d41ea307ffc4a1b16657d5f3241ca9072945adbcc1df7cba52190573aa67c24a078f87067b01c7e0e6101e64bac964a041be1 (cond (Nat.blt j 26) 0x41e737b14e552a47b6b31fd16a0748c1ff707ef54dc1cf7964e53b054dc1ce47e001ee1ef5ee41e670a51f907bf4286707607cec1a6f0076326041b1df9dd8ce954f84f75e10a0d81e7a00cba5504f6a3341ce52dfe4927c1d8a7b2588641065a18e81a6a5ff1a5119d068fb65d0e4127e0656bd072fc03f99541001e62074841a6bc96e54b047a80079801d69078b41ae3c96e53b046a401ef07bf428790637751d9ec307fd3b254864176c06b06bd81b280c1ee407990196262d66f5f166c078d0014185dac7b41efb0a1dc1a84a1df5ded1901ee30798fb2e9964162b66d065897bd9a81e320003b2d5417e046177a01ea1eb5d76707576f32b4e94e85b20a09c1e6b066068fc7a41eed2a138507fc01ce73418e35ed1003b195410f56be067d01ebe07ba989eebb14e815ea078940078d1e95ea81e35063068f07981eea07269db0ca1399395d916bc2824079a09faebb256810738c9062fd7a4a07fb003b6e54116907c981ef20a1b81cb200fec55045801cad00c95130654b146c13859c19eb63f07b8cc16dbaec93a05ad81dfafec650904706ac403258c4117701df1e85df41e2b45cec1a5d8cbfd2f52f09d6ebb25a815a5641a3207bf86f01ee007f9dec03b01caa13935780963a1dac83e6ebb25e8184a732a045a85a41a2e5fe077d01aaa06ab3b1bd4ec10a97218065f18ca81 0x1079e17d01fa80637ac43a07c99c06b06ee00074b5eddeec1f256c1dab06edc507e9c025484415f2079b01df4a93cb0b04372a4a016f2005066101e73001f6e062077a819a8b95210905ec41e7107e841effec9fb3b059724ca81001c0bf85801f6e062b818a6381bec078d102a2461b2546816eb45ec41f2900d86120619724ec1865ca3b0419f2ca3d61b04cac1f79952a31b058864c2c186c952a0436188601001981b3406aa81de8062900741959c58801aa557a06aa43b218a0106288187a0dc9548061b25528106ef8032a54c127300dca94056d5af1e883fb61e0101e7fc064881cf20679819e0064e8366a5f9069f81aa2061f0187406ef14ddbd89c037218a017a101c4dfe95064e01920073c04b01f3a063b01ba006fb818e80798066a1ba65309051ed4d01b2907dac19a329dffae7ecec146e26c078e032e54a01a65b32b056c81f6601707e841933063ec1ceb12707cd436ef3f7c8eba6a041ef0141dbe067801b2407d980541f2f4fb06f9c1931063e41b7d076cc18a506ecd3d41e35061cc025508c10095425057896b43721920107d8003b21941141ebd65cb32a071978cac1dcbfe3b041e26013cc4dcfeb6a0773ee9a813ae061b41e2300a061900241865008061a001c28340067e000a874104011ee00261d0410020a0d807bf4e77bb1fb0a1a41eff0a70d2ad19c1e7b))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x107f894a01c2606fb81df823e063e0197e7ea07ae01e3607c8001d0848157707efd98c196f067ec1f7d07dec1d6b07b9c2c51f9d4a90b607db40061f96995a8187075fa94981fbe26c002d8187d0bf0b807bfc1fbf56906fd43f2ea201156dc03fb2dc1060061b4186b87cb64a05906fa1c881fba64b953a041db10018780b207e982e8282807be81fba3029695644dbbc2920066e018f007ee02a41be607bb81fae061a9d51eec9f53b04a07b97ae7d4ec1068b83724ca0186c932a041ea2063f8032a4cc1076009631305cc01d9fd83618c60106d86c953a05886542c1077dc00a807df02c1b9418e6063b81ef007ec002590d4107b8432e4ca0186cb93a041b3b0d86328041df4fec950907fae542410dc9538041a5fac1a81adc940061982841ff653207b981fa618196a07d8850ec872804b067f41ead07acd5bc365cb93a041f327b80778159c1b2a538001eef06df41dbb06752e46506ca55981fa100186207d52e060d0183206fa15b0007bb41ff10a4c94ac02ea4d41079b81be607a99d060c81fb2146067a8707100183f0a107ef4ae14ac1965064c4197d064b41d3506f941a23068a45c4183107dfc0194c5410053102041e6b06207fb43fb21e0100dc87204ad4cad907a85807eb419e5081b0007e881f7607506f901be007dc01d303402550541069221b2e568107cd020614ae (cond (Nat.blt j 29) 0x428370a0ac0250c04107bc032e50201eb9f54b040062ec1b6d07d00743260428387675a607cf01ffc7803b2a1010a0f5c6f068307fe41f3707ce41f2f07cc419e7066dc19ef065dc2070adecc3a8183f07206406ea41b80062e17817cd6e81974079915069c01ba80018b70f20f907fcc3c56fda07ce41ff906b5a30a4fc1df51855f35f273e071dcc064dc39c1eef0a0a5967b67207ed43a4307c941f210746a007e9773fa5a810018b55bd5f0068c4c00eb935041e7407bd99c028240ea07e883a039c1eee0e90018397b107ec439019b7079f41da906f8c1a7f0a09400ed54d0819c19a25bc07be81fb00bf078b96d41b785a6003ac1f3d0ea0ec50c07ccc1ff326f7ff0a4e429a0141ef7281f7f102e54cc1be10a08c1a3b0e20e3060df197acec1324526feb3209042e59ac2e81fff003a41f3a0f000ba937041ef307becc9429350cba64804400a95370592a4ca81064a81ffc07b8800a5e81eb7070cc299e8c2d81ffb0ba068cc00e307bd81fbc060a0bf02c53f82c81ee8721930b0598d9ac1ff7068fc2c81c317fb0038018a65ae0e107ca01fe82647f40a4b802590cc10a5d81f335e05a7071d5cb01c650dc8728041a38068d19d42d42d8307bc803ae4cc1068ed0fc1e6307af58fc1ff30b90b707dc400bb5aa0cb931805e57107dbd2802e000ba0e20bb0b95a80a0b01f22 0x116616d07ee41dfd6666ac1c19ab073ac1f3100953220420a1b01e7406ea01974069900164631187160b64e53b041e2edc6fe5b04192900ca653044f9c95c018b41fb3077dc1e77076fc28670a591932e4e810dc6428044e81bad93a4ec1077b80064841bb35ed69ce1eb81a428a50a1fdc482005882074c81c7206cd019a007ef81db85bd0058418f6139077d41a2f7f907c70a065fc197700a9535041f24741b7606de81b746f500b9537043720ca0106ae04881ab2c8eb53a0723ae4e81127feb510904fa63b51b0428640a0e9c8c1f2a06dd9d0cb94380400a1a84c44bc4c81db67f00dc8548041deb0095405041e66076c81dae076b0025440410a0d723ae56815eb17fae44241067e41de30c48850fe187209017e01f7c12c13212b129077995e01cfe071d81c3e076f16c210ae46c10659c19a506c8c1e610769d7a01fad0a0c7adbe56c15ab067d9fa03fc37210a010fac8eb64a06992e4ec1642b91b0436990a01004a97c018bac87e54b04183356f075dc18eb0018e612806de1dcd6c9bf42071c01c38069f81aa0067f0196606307e907e01da05350049c1b776fc0a18defc1883721c201069801a7c071a831f60a0900194c5c16ee07bc41b6906d94193b0e9337061a400fc7bc0678019f806ac01ee806ce1ae43a01a78061a03bc03ae5541feb9319054d81dee06f92992d4ec1)) (cond (Nat.blt j 31) 0x11002a1904162910182f13a1750a1b418f5006ae9b2e56810698c2943b219201626137060b0286a172063c80065b46981ff91a91a83c28028af0a3f58e4d13362d00b9315041f81ba006920282a84cb93a058a0a8c4622ba6f95b0428037298a010609dda05b42808002f418bc6eb0660019671a007fcc19661a31a2241e98cc197d0a2a428f71c4b4dcc1ca1075d41ced07afc032a44c15b816a078068e81b7a63f0ec84280428236226710c2e959d90a946c16fb005f828a566d0790a28c1ec1b6907a5ecd8eb64a049e801a3064cc1d6f072bc1b61066e61f2d5281077e8197600193f66717a1a10e462b67a0e5124064c4192f5e7072b5f9c19b707bd40064f85e46819981bf00a2f18a81dddd41a6e781fec6796bf4500f33419be073f81f640a798287e2dda4f0818326600658019fc07990007fa19941971073f429e50a1f41e6b0dc8718042e41ba606bc81efc067e1d841e62064fb72ff96c1173a9cb53a0580dca96805932d4e8100fdca50428af0a28da800250c0c107da836a50e01065fc0064bcea41ba80e37220769bb6e4c64106bac18f10b000286e16206ee00254c841eb9310904287073b06e005c58dc5c01cb5071f41aab0669c2b01de9631065a40064b85a459c5c18d81ca66696af0cb64280435b5071ec1df9066941e7f6ad0a1bdcb8c13f164c64e93b04a00192b (cond (Nat.blt j 32) 0x1062069981a3e00ba955041feb074dc1d33079ec1c61070edef1d881ba11e406dedd00fe957041e74068a973423d2d1906ec941260a4981f2c0718950ee584a41d30065a07a00203b2952016b100feca504187f1e5065b41965fea953907faa542410ff0738439ffad4c2410e71207e90a4a8c07fc01af8ea9f54b040fba631906e9bd52c1fba643905f901feb0a494006ba01c34735064b03718ca010b55b91bb073fc600ca951058f2546816a47e0061cc1d7307cfd93254e810a4810c6542c107f941aed067dc04a21c1cfe06e83ed4c824107a0a3cc1ef9070bfb27d52c10dc94380401e87a51657650708a1b2d0e811ae7b847dec9fb5b041aec0798028f886cb54a050c6d42c107cc001eb0688403ee54c100fc95307ae7e56c11a61a7061b1cf46a8192a0019a50a89428f91e00a0c459c01d90d81070d87a43a9fc83ade8419c293467006416a1601690660a4882c41ef6079881e3e070a81e3c0b20a3992ad295e5980b400eba950470841a70649c287f16c581aab078841fb13000a0b803eea541077c41f7f06ce5a079c41f800a0ac3d4183eedfba6a0419da722643a91b05730707b2c80619001b8063f4286bc6eb95a04e4cd2ee9908641ba64319043b190a01074310807ee4c424107e95932a4e81069fbb2bee6c172c561179060ec18a364dc93a043b590a01006b4196e 0x41bb200bf01bbd00bf01be000bec1be500be81bf600be5d2194e8100bb99d002f60708802f50709c02f4070d002f3070e402f2071c002f0071d402f0071e002e7061b402e6649432a0402e5a65c91b0402e23a400b89ee802e1a65b31b0402bf65a931a04006a8018b500af19694c68100ae590e546c100adc1874001a73073d002b57f200ad190e542c100ac8dbc0069c8f9402af077b80069c188802af675001a6e373001a6dedb95190402a9feb65190402a9eda65190402a7eca65190402a5063a402a2eb653190402a063f00a86e994c64100a981ef0009f7e5908641009ec1fa7009eceb00068f9ac40068f9de40068f52d80068f1ca000a39848c00a39418750028e50b90028e40b60028e346f0028e25fe001a3462a001a340638400a2fc02ea55c10028bd06d0028bc4fb009a0032d954100998032d94410028b76f50098c02d94cc10098d2800266009743704023f1b9002aa400764340400a4c003950d4100292e00c54350400a4b002d50d4100292a061cc00a4a401d50c41002a62009762704023100964250400a9d401d90901002a7373400292e00b54250400a4b088000a1edabc022700b651304022700a65130400a4c86c800a4f43d80067a02a6822a0a1d0889ad02966071e86a81944bc8b44b818367e50ab0a5e02a82a1ffc6b46903b21c2011ad06bdd2ec03fb24c1)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x11295bf0aff053828028b70ac062fc2aa716a12d068ac1a731e60a8c599997724e81062fc2aa4002bfa0cc07e282a3f1390a0e41ee90b606cd4ca42065801de966a07ecca90bc41ae712936706884013807ba01b340afe7fb254641281f080a8f45985c8ca0ae8cac18f10a8bfae7f8ec10aae8297a65cb92a041ca100eb92505972c8681feb21090400749c1c630a0c40074d81f68323865cb1b041dfb0a4cc00afbc4a428f20a4f81f7a07de01d6033a4bb0e7338068c81a2a07e983f83fc1ab806be819f633c06af02a34076e08181de00aff81fe00c1cfa0d8643804007f0a8c83d81c761e9062c2197246c12e60a4c4bb18ca442c1008d81fa90a0a42a7d073fe1972cec11e500ccc28eb0aab48bc18e83320dc8638042834081c701bb07e98293e079a0012c0a9c418ac0798403675e60018357b5001834060b80060cc19ff0018323610018311ef001b22064d40362ba6fe5b04006c83b6ff16c1001afeedbf95b04033c1b8001afb4b600ce8ff4033706be5bd0006be36fb2568100cf21f72d68100cd2e9b2d6c100ce01b3900cc52a403301a700cdb61f952c100cd01b3e00cce1f6d928100cc61f69928100cbe1f71528100ca0ef4032c06ce8032b06cf4032a06cf8032906cfc032806d98006b83b6ff0ec1001abeedbf93b0402fb32400be5ae802f942e00be5fa002ff06ebc02fe 0x41fef0a5f43901d35076c48808989e49c02a3b0714fb0a1a43f6e97a4ec1002d82d41fbd4fe13e002b260abd82c31ed86519041df90a697b2194641064bc20aae81a828ea0a1f02cc1a41fb806e001cb7071fc286d0a6952a41eaf0aadc1ff3006bc2c2d0b0bc4e84ed7c167c2c45ec28e80aae09282af20aba0019085810a5b41e75079ac29670a5ac8d41dfb2a1676677ec8f95b04ce821a622f0a5c8a904e81af4068c89c8de07fc1af80a1a829a20a9c12981eac0aad01ff0006a04dd7b440ea184e08ccce4bc01da300a9315042a6e0b9081eac07e80dd83b1dd000aacc4d57ac894a841af51f53751f01f2001fa2feba519041da30a8003fc1a6806a881fa00a9b01d7e004c86984c579c2c243560a80a2fc2aaf4c5c8df940a9a4b0b4007432204acc2065a429ec0aab0cacba4cc81d240a6d029ba0af32a3290a8e81ae00a3a0186f078c82aaa006904c0207de45f439418ee0a3004bc68c4b97902c212930a50a2f02aac40dec4a0522a2a70a088282800642130470b00638c3982bc5b81d47f432aa2790093103041e320638c197d07de82aa812332506af02a36004b06804ad7842bfe1d00a20a2e42aa934de052272e4073fc497b23e5ac132c07ff828240e366d0ad06380d0a9885ac4bc1ae606ba87a82a3436a0a7f018e90828363230aa9818e16670a59079c017e0e266c12a) (cond (Nat.blt j 36) 0x419330a490292022c06ff0293c07bf90cad42c13b9229d8ec96a04dac0864cb3b041caa0a5b81f6a079c08a00142b230acb46f42c2d082af3073c5b3ae078cc19ff002a320a48819fe0eb0789829b60030acac2c2b17c0ad98206aac5d07881e2f0a6ec1fe9642af10a10a3f428b32250a0005ec5cc79c2c656418601633c337311406ab01b343bf0800a0ec1cc2c750abbc017106df81b7c07ee849801701e4585e0183d1603028fd0abb41c47082aa93bc07fdc28001e3185b45841b7a0a9806ec5bd5177060f04fcb0acb05b01c4ef01b601cc9cb9c28a2143082c660a0b83e419a732b2f4002a3f0a8dc3f0bd419a6005ac2a3612e064ac1ffa1ba0a6a03b81d60079c01fb60093101042879066f0d904fc2a7507e0028f81ab0ab983c02a262ed0648019a30648419290a698016a1be405c8183713a1828f70ab9c1ac2b271671ba136601abb0dc873804b84ed41b2a0638023b107e801fb65950f30aab819a107780c94bcc2ae4003f43f8acc32e42f007a9ffacc42410028f31a60e50e4063ec2ae1063f000ac885884cc6cc1fba1b50b0dc2afc0abc8197f2603650acb070aff02a7e0086422041b251428f10a5cc1e7f078942bbe06aecacc213040b80abceb08f400abc08f850a9f02afa0b0d41b241029720aef41aba2fb1ac0a3c001d0c801066d02abf0788c1e7d128271160 (cond (Nat.blt j 37) 0x41f2e3888c7dc1cb41060fe07be018aa288e81d72161067bcfc09c4b0ab1381390689c196c653cb1b04196c0acc401b507dc01ffc0a59130acc86f42ba70636c1abc06f88eb06d150a9f85ec2be60ade81bac06da01aae1b6308847d41cb200b9543049f83187f47ec2b6b2ed3ed57c2ec201da72bee4c824127b06bf09f001b207db429611ba0ae90181806ae41bbf3a91780af8c1b650aaec2a6d07a8c2b2d3aa0a8ec1da53b9066a42b3d4200a8b403ee4d41071d01afa65dc32a042ab7001aa81b01af07fd8293e346dc2ba175506ad81bbc2243a61ae3c2a781750af802b7406e981ef0a92cb1b041d6913806798f9c196c26fa93cb1b06a472c2c126912e075fc2ab3065864cb2c2c10a3065842b26006a81f6507eec1ff10a4e480ac9c6c82b7c61006ac41bb73a11700aeec1b3d1200ffa95cb3b06a572c2c126a572cac1076c04cc1db408aacaa4b801d7a16607ac819bf002a3d0a3b419be00fb955041bea16406bb993714e8126d0071ab0add512468c1aaa06ec03b21ce011680aecc2b6706de468403b2e5c10a4b8292a0a4905f03dc2981b603e007fa01f240c1cf6078e81ffca95cb1b041a790a98c006ffaa72d5281069dc2a61005f458c2bae2c2b6206dd03b258e011a40adb803b2610106a882c32282b32202b3418ed4dfc29ac0f10a6f01e32078a02b36106cc2af8 0x43e02b6a1730aa98dc41a270031ef1ee07c06bd47d82be006c941c90e86d02bff0aecc1be5450b41d82b253f26c59019e006c073074078c41bc28770a88c3e03dc1ee90ada45c819a3214cac42c13bf3001ec07a06bcc7d02bbe06c8c1c10e06c82bfd0aec41be33d0ac1d02b233f0645888066f81a81c81bf92610711c1ef30a29e19728ac10ae8029f41770688c6a802a544c10a8ac1e2d0a1842ba30a1cc3b43d03cc29ff0adec5ba94ec42c107b90197e86ca53a058ca542c13b9007b82bb807406bf41a90c82afd86cba5a041ac7941aec06fc8ef06ac2bf606a0ec9628042a733b686cba3a04ed21b2d4e810a98c2a790768c2b3d076ec2b6d0ec07edee94842410a6e21b294a8100b930304fd8fd00702b3b1e60aec01b01906f81ae506faced46902bef06dc41f792881bf07d8c1f7b0c4d01fb70a68c283907ff41c250779c5a8292b64ca53a04bd85f019f50a9b81ee8072881db0006f06882bed06a06dbc2ae52281fc072e440a9dc2b3765cba3a0440a8f029b465ca32a0419b10ad9401f95c2b361e10aeac19df1b906b801be622e3b017f0afa81b6c0ab886e190aa886f42b7e06ec01efa0a1d81d74163067c4fc828ac0a1903d04ed972a4e81272065b42b33065b800c6dc1f7207ff950acd06fc2ba9065741abe06f908b0eb85f42be806da82ae01b65c2aa01bb0adf01bae))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x48942bef0ab0a31fd06c901c2a2723f407c1fc07d0ab9878c2c2e0af881bf40cb28906ef10f029ac0a1906145cc1d6e077a01cfa101f7406c07cf81c01db81a7068d50d828f60a3c01c45905fc1df0063c019b20732e52bc081bcae8b9801fc1e20b0b42a82be106fcc7ec1f0a201bbb43b0a18c5105c88902bee0a206c8c1c2907b075b4fcc1de70c1ac9c41f3d06f1a6068d028ef0a3d43fb25a010790ade08073e01db60ab910d01bc5f429aa066c01dee0712ba06eb82b241ff1fe2b50a49819b13f30add801fa1e00b0ac2a02bbf06fc47e41e88181bb94390a1843085c071fb06bcc1fb77c00a1d01e81af20aaf001f81be0b0a42982bbd06fbc7dc1e06101bb74372362200afa81f81aff0709473ef26a0cb9518041e7606e2201f806bc003ee954107fbc293d077fc0088cc1cc7f42be70a306cb01e51841ec7d41afc070881d02b2c0679cfe510ff0adc029640a5b05e01d66066a87246d02a2a0a8d83e02bae008f87d06e82c250a20aee41beb0a7ac28f50a1f41faf17d078e50cc1a2c07c102b2b0adfc1da1007ec2be50a106ca81dd0fc1e47cc1afa070803b21c6011b80b08c2bb706fa41dcf550c41e82b2906790fd9f168141ea91b13e43e34440a7a428f3505ec1d7d068a81eb7427521b30b050a21b2d4a81007dc2be107d06c981cd0ec1d47bc1af606ff01b829220f9 (cond (Nat.blt j 40) 0x45ed1ed62f932501a27b0b3f86fc6c46c02bb62660a89028ba0a1f029a60b5882d2d1e70afd32e9442413090aedc9c41db51f72fe62f18361c860100d8724041aa30ed8728041f7e3f423e0d82108047d47c01a286f37ad6343a90a5ec5cc04d426c62a1f7070c81c2a17f070887e85c45a5eb08c8297a0a5d86889c41d3a1b22d8886c06981c2c1a006de82ba2074a818b506abc8690c28107cfc2bbdbac932a040442d2407bfc2beb0abbc29b90a6dc1eeb07abc1aac072ec68c2b790769c2b7f67506ba41c271a15600a9c55a15987987d8ca904281070a02baa072d2eb250e8100e26f1a50a2b87bc29f8076981a31075e81ee60679c20aeb029b6067a01cb807690034a26e1a40a2b4286f1ba241a661ed077fc1de30a7dc1f370072100041fbe0b3c02ba81a21b1076a07a8bc419ff7a407088361c4201141d31b64c53b041eb0061cb2e4c42414691ef2e764db93a04bc8006ff4296d0a5ac1c730619519cb944fcbc5936d4e8100526617c0a7bc2ce90ae841f310aaec1df9074ac0108a800c8a80082be4008888a87a02bf40b0cc2c02be706ce41b290a87c29c1bf9070bcfe510a646e0a00adfc600cb9540429e20a1d8283e07fd01fa413400b9513046a06801db943f0a5841eb71bd0a8073ccfc8b9019f23f1931b50b046f81ea4068dc1ef443407bd90da1b2cca81001ec2b7a 0x138207cec29710a4a42cf6076e42bb173712206b941e6d0a68c7d9f8418e10adcc28eb07ba400787c28761ef081fbc06ac4293a223001dde6429e30afcc9801c6d0a1d47b8b90b0aebdcd41ae318c062d430b08c2079ac2861074fc18bf0abc47fc00767428741ed6050a7882bf22c2afe0abf07cc9062f800750b689c5c29e10afc48f81c6b0a1cc7b0b8890aeb5ccc1ae10fd8718042c221240b4b83f61520100cb535047069ab254842410a9bf63b25681079901ef6ec93109042af51eccb5e93b0418b6001b41dad0a5fc2a6b1fc079c41aa60afe41a65001a41b01a88d41c622a12b92e00ed87180564ab3290adcc1d670a5c47dca06a902aeb1c1ef5cb921090440afd81a620a9a01e3e0abc9ec858c2bbe0a7f1486a42c100ca90304065db92a04422e1e0077f82aea001942a6d07794025480410aaf02bfa1bc65db32a0400627c222b0acd01f240688428f22b0078d88b029720c0781848a82b332760a7bc2bbf0afe42bef07df41f7307c8c2a7f0a8fc1eb13201e4078d42b3b3260a5c5ea5976e4e81061e81b3e01f0a0f46d829ed0aef4ac89c87801d730af942bbb130066fc19f55b50a6d42afb067d829b11a51a6069e02a7d0acc41c3500fba640419fd6a20fb6428041a30531064b037a077ab64c93b041e6c062911f0be81ca63260ba01b075bc1a2e1a2070c42cb80e4)) (cond (Nat.blt j 42) 0x6e9724ac17f307cdc2b3306a8c1e7f0aaa400aa082db00b0c82dae0a7d88ac1a2a36f06b8c2b660a62eb0752212200770a9d000a70a90a64472201ff2b50a9cc29290a29c283b0a0e41ceb0739c2d7c2690b5b41e210a5dc29750b18c1f770b0947f01d331fbfba51090429ec065dc2bf6076b989c5096dc2cad0afb01c7e381f246ec0734e8069841dfe079f09b81a620a6e02c2607f0a124dc800a7079e4029908810760710aff02c240736742640a431080400a4076a82d7707dc88a4ab07b5ba01df0077e81f3e0b0881e20262222069dcda44b418ec062b19e9ed01ed8881e3a3f806d0649400a327c2cb902a310a5e41f650a5dc297b0b08458c29331bf0b4807a48981de70add41a392819720880aeec1a760778c1a620affc2ae1068e800a22829761be071e02b7407d9029322250a8c02c200a5e81b53886f04081ef2361069842b7c3675e4183062f0db1fa81f41e7c0a7b800a10a8bc1f630a4c48901a372e20aafc28f1068e3b7f2da810aff02ba87c007f0a8b41f610a4bc8881a352212e0082abd174068d81af00afec9d4007e0a5c86e82b7007d80292e2210a8b02bfc0a5d81eee33d068f42b78363078d2ebf25681062062dc00adb86ec2a2a0afe818ba06ab049418e47bf0611f90db6428044c8007a0a3b0196b07ba87bc00790600a1dc7c1b0a79480afd4ab89881c6f (cond (Nat.blt j 43) 0x42bba0a9a88dc1dfc07cc01fa20abf829320a5c019282630afe01a76078801a770b0f000bf26a26e0a6842db7002f860660b7a430aec0a9c894aec7d02c3ac9532090428250a7fc2e4be029889800bc502de00b1a89b4bc82b6a101903072c9c80223f46f068f02b6407fa02b6247a0aa882941e2e0ade02c38079d81dfc23906f0afd01924002ec2e530b1a72e990a41072c023202fe0620aae028a4077801d7c4700adc02b320a30b0d89a81e3c0638c28b8066a5eb418e106e063882bf2002e42d910b19c18500b0d49a4bb0a8828b70680aeac1caf7ac06f0a44f9088f029eb0aadc28a1075ec9a099c1af20ace41ab10acc42c65078e47a01f63681c02be1073002e02d4f0b0d0a841cae4f80a30aea900b1989a028b67ab22f2eb0670b6f0180be81a38064c01af10ace0500fcb5504307aac2ab5075e41fed06abc2b2f0b1cc2c63078dd92a486811e506d5c1c02bbe002d42ccba82b3d0ace48c9ff48bd60b0a42bbd1ae0730a99c2c6106e06d002d02c8b0b0c0b9c18cc0b6e01a3406bb42b342f6064b09f41caa4f407f06a0ae982c622640a2c9e9c8acb9003194cc12e800fc535042b2a078c81e3807cf003f25501fc921090450b09034630ace02b3422dcb5f93b048a500aedc6a01b42a610b0ec1a019c00ae0aab02876076b81aa60a1b82c3a65dc92a046f02bb53800ac 0x10020d630d2c1f0008d07dac009c06ccc045518a4c3e472480f60aec42c750840c2b82b7907bb42af70a3841dbb06bc4282f07a0adc42ca50b2d42c21079e41902cc2c00403e07482bb00b1d02c72077d01ffa0b0802ab207900f0f7182b7b0aebc2c7300cba35072ebe4ec10add418401cb07aa001c2be5007394c8018d0bc0062670080afa40243acf0080ed2310070eb22e0060eb0759c0143a4a0040e81800c3a15a8008bd4008e0070e40e20e5101afe20bcd59c372d4e011050aef82b7c079e02c600780aff0192c0aa8028ae07f981eba0b0f82b6acbae93b0400e10bf0e268bc1590372d5201074f4032e5541))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 10 11 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 4 5 6 <;> cases h 10 11 13 <;> decide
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
