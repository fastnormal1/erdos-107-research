import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,true)],[(1692,false),(583,false)],[(1692,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x402803b72941004e403b6e941004dc03b6e541004d403b6e4c100000017c100edc850400a600ba8770400a400ba8720400b200eb96004012800ca96304012600ca9610400ac00ba9660400aa00ba9630400a800ba9610404c02ea188101a0a400b986504044032dd84101800e9765040583d80325d94101407c00b97650404802a5d941001bc0361d8c1001b40321d841001ac19002e1d941001a418802e1d8c10019c02a1d8c10019402a1d841002640062100261d94100180000007c100987630402c02ea54c100900b98500401c02e5d40100700cb6540400b90b600c96520400b77002e59501002d5a00b96520400b300a96520400b100a96500400af0098653040000009f0402e1d1c100f00b964604010021d91c100000003c100876450400a300965460401802e58d0100400b9632040000006f0402e58901001d802dd0841001d0029d08c1001c8025d0941001c0025d08c1001b8025d0841001b001d90881001a801d90801001a001d509c10019801d508810019001d508010018801d0c9810018001d0c90101e00742150407001d084c1018009321504058024c84c101400732130404801cc8441010006321504038018c84c100c006321104028014c8441008004321304018010c84410040032107040000008f0400c840c100000037c100000cf04000000bf0400002bc1 0x113eedcb90904026dedba9090401a026bedb760904017eecb76090401e4ed876090400b3265edb9409040263edba3090400af261edb93090400afecb930904023dedb6309040238e9742090400bbf653209040237edba10904007f124edc91090400a1233edb91090400a1ecb910904007bed961090401aa16c98761090400ade653109040226b742109040224a742109040220fe321090401feeb321090401fccb321090401fafa321090401f8ea321090401f6f9321090401f4e9321090401f2b9321090401f0a9321090401ee97321090401ecf6321090401eae6321090401e8a6321090401e696321090401e406b65321090400630fea9880400610ba985804012c0fdc65804012e0feb65804012c0fcb65804012a0dcb6580401bc0fe96580400c500edc910401b81b50dc96580400c1fc00828001b41390db96580401b21370cb96580401b00da96580401ae0ca96580401ac0ba9658040000002f04329d96010000000fc10ba98480400ae0b975480401a21270b965480401a01250b965380400a80b974380401210b9643804017a0ff0b965280400e20b9542804007e0c9732804007e0b973280400f70b963280400ba0b9532804016e0f30b965180400f10b963180400ef0b962180400ed0b963080400eb0b962080400e90b961080404003fb7141004fc03fb6d41004f403b72c41) (cond (Nat.blt j 3) 0x137bedb87690402f6eba87690402f42b6fe987690402f22b41e1ed987690401e3262edcb9490401bb260fedc9390401bd36ffedb9390401bd23cedcb93904036bedba939040369fedb639040236edcb639040234edca639040278363edb7639040276ecb763904022eedc75390401ab33dedb94390401bbea654390401a7339fedb9290401a7226edcb929040335edba9290401a1333edb9429040220edc64290402ac26e98764290401adfe654290401751fafedc919040177329fedb9190401771f6edcb919040325edba919040238323edb7619040236ecb76190402ffedba31904016b2fdedb931904016becb93190401e8edc63190402f7edb6319040161ed96319040270232987631904013b1e0edc921904013d2efedb9219040139ed9621904026822a98762190402e6ec742190402e4ca742190402e2e9742190402e0a9742190402be220987421904013ff65421904013de6542190402b6fec32190402b42b9edb32190402b2ecb32190402b0fea32190402aefe932190402ac0fbdc932190402aaea932190402a8cb732190402a6fe632190402a4eb632190402a2cb632190402a0ea6321904027ef96321904027ce96321904027aa9632190402780fff6532190402769843219040274a64321904027296432190402700f565432190400bd162fedc9090400bf271fedb9090400bf 0x404a832c761a040428421876ba1b0404a6742ba1b0404243fd876b91b0403fb873b91b0403b6863b91b0403f7872b91b0403b2862b91b04047a742b91b040476832b91b040474732b91b040472632b91b040470532b91b0403f943b961a0403f782b961a0403f552b961a0403f342b961a0403f146632b961a0403bf87b631a0403e4876a91b040462742a91b04043e732a91b04043c632a91b04043a532a91b04043a742a61b04043632a961a040436742961b040432532961b0403b2374876931b040430742931b0403ae370876921b04042c742921b040428532761b040426432761b040426427631a0402a7542631b0403a237b876b90b040379873b90b040334863b90b040375871b90b040330861b90b0403f6321b90b040376876a90b0403f2321a90b0403f0321960b0403ee321940b04036e330876930b04036c32e876910b0403e8321910b0403e8421760b0403e4321760b0403e4427630a0403e2427620a0403e0427610a0403be427310a04023f541630b040265521630b04023d532610b040239546320a040237546310a040235546210a0402232a2fedcb990403b1fedba9904027eedcba9904027cedcba6904027aedca8690402befecb7690402bc276edcb769040274edca7690403a3edba7690402bffea97690402fc26eedc87690402fa2f3feb87690402f82f1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1016ff6dba8ec1012b372fa4ec1016ef6eba4ec1012a371ba4ec1016df6dba4ec101293713a4ec1016cf6eb98ec10128373a58e81016b6df258e81016ae9f258e81016a6d7258e810169dd7258e8101696d3258e810168e93258e810168613258e81015fd53258e81013f13d61dae8ec1013e93ce1dae4ec10129a16e5ce810129212e5ce810128952e5ce81013ee9ee58e81013e53a61ee58e81013de96e58e81013d616e58e81013cdd6e58e81013c692e58e81013be12e58e81013b5d2e58e81013ad52e58e81012ba92e54e81012fa1daa4ec100ea50bb7278cac100ead4f76e78cac1014ef6db8cac1014da5d38cac1014d2dd328ac1014cadd324ac1014c6d7258a81014be97258a81014b5d7258a81014ae13258a81014a54a1d3258a8101499d32cca8101491d318ca81012891ee1dae4ac1014811e61d2e4ac1013f91de1d2d8ac1011f11d61daccac1013e91ce1d2ccac1013e1d2ea4a81011fea2e58a81011f51b61ee58a81011ee96e58a81011e616e58a81011de92e58a81011d612e58a81011cd3a9d2e58a81011c552e58a81011bd4ee58a81010c9391d2e54a8101389d2e8ca81010e61ee4ca81012f9d2e4ca81012f1d2d8ca81010ea1daa4ac1012e25d298ac100ce59528cac1012d1d2a58a81012c9d2a4ca81012c1d298ca81010b8fc21da4cac1012b0fba1d24cac1 0x1016fb73aea281016f372ba5ec101baf6fb29e81016e373ae9e81016db73aa5e8101b976faa5e8101b8fb6fe5ac1017dbadfe5ac1017d32dfe5ac1017c9af76dfa9ac1017c32dfa9ac1018db21fa9ac10169b72fa5ac101ad76eba5ac10168b71fa5ac101799ac76dfa5ac1017932dfa5ac1018ab61fa5ac1018a321fa5ac1018997fee1fa5ac101892a1f65ac10188a1f729a81018821f6e9a81019fee9f25ac1019f57f17d6e1f25ac1019ed7eaa1f25ac1017e21f2e9a81017fd7daa1ee5ac10159b72f996c101593723996c1019cf6fb29681019c76faa5681014fb73ae1681019b76fa9d681019af6fa5d681019a94e373a59681019a199f6fa596810199b2fa59681019936ba596810198b63a5968100b972b6e168100ba72b661681018f323659681018e98deeb259681018e18d6a3259681018d98cedf259681018d18c69f259681018c96dea2e59681018c16d69ee59681018b96cd68e1ee59681013eb723992c1013e3717992c1013db73ae1281013d373add2810188f6fa5d28100a9f2b6e1281017f6df259281017eed7259281017e617259281017ddd7259281015d15b61dae52c10148216e5d281015e6a2e59281015dd59e1ee59281015d696e59281015ce16e59281015c5d6e59281010cf727f8ec1010d76e7f8ec101797b6fe4ec10178f6dbb0ec1010bd7876e7a8ec1) (cond (Nat.blt j 7) 0x59790808685d8743e0ee0d7e8fd84a81c802e98cc106f2f1523010d88991b09f82a834baa5886412b30673794e57c1981a001745b80642345b625d6d8ca813e32c012062617249ad448933fa505c1542060032e10810703f765cd42950c500065321058b032d8ca017fad8c42413741d7c1d6ea4e81ea96309053aa12e4ca8175b932a05c087521804ee4043e27042800ba93304f943e4184b84afd0bee9ba4ec157a0762108057eba62190613298a81003c05882a1d52016a40f10fdca8804fa0329d520113d79194321d52013ec0fdc83804032e0c812ee0fdc8480421d50e014f27243e00cb75480578dcf41b5cc7ad8c8241006310305532d8e8184cb63a043f7152010084326043dd2fc7cc21d4c6010875328054cd5d6a5f996c108421080421873ad240637ea96109042ea5d201320002ea58e0174a963a072ebfa6c10cba7480403e61b63ac32a527631a04c0c8521804c002c43f72e2013f822a4ae007632004e9c32dd0e013e01b0008743104210c42010c8732807a58c42413aa3200fdc858042150860185cb74a04006e3be3ee2223fe2a82666fa4a40874318046f4037c3fc5640fcb738043f2dd2013ba06a2a82624a06bc1ba015bf72ffa6c1015adbf7b6fea6c1015af72fea6c1015a57a372faa6c1001e7b7f2e2810179372bae2c10178b72ba62c1001cf6bb2e281 0x401f71a50f64fd37d4ed3210bd4a50c8743804fe0824321d4e013f5256ccff441837684736fe4b500b963004ac8ab920f8241d9fa10e0a3a038c40ac113c78801f31a17607700f247149bf12cca8d3e4de56c4fed1e52e45a43f01f43d01ccfd50c5d82c10075437041c8fc54c5d82c10650b60c84328051f40321d5010c8532805f2c0150c90106e06f5782aa2a654a963a0432e152010ee0cba5480615258ec17bc42c2a43740a42108043294c601a4c872a046d43f729201005c5cc1d8038918432e9960106c6eb5a03ea70a27c84a963a04aa4394321cc601342950c6014230073103045c8d054210804face42a871a047a032e90a010ca4328049f006f81670cb84280402e18cc10b64772675630bc0a86328061298ca813b93790cba8480429508601167a5cb84a0432a1c6010fdca58050c8027353b0b484b632a04ec832108601004e82ad0c82d4c352c8cc82b4eb8489db9288ad80321d1016d0e42c42cc2150ca01754a63b0432e9d6011032d50a010085424049b82842ac01330a44ab32b42b0ae0a63a700cb7440432d0ca0100b843704cd002dd514100cb754043d91d8aa9c991808c14f8ea1509d86c1547632a054a89889988d81b02a10ca01a8cb54a041b802a1910170efdb8108c329cca01005e449d7941e0ffdcf418197188c1854c5af04b44a509dd8c3faea201))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x58ad1d45cc2853ee16e98e811700a34b0854962b042bc01f81694f017e560372060abaa590a412ab0ea00ea9650403aa58c15272f737156d3ed62546f3f746b0e916813116cea63109043811a01d44e952e98e81842961b042150c6010ac2753271690754f10b9007c03a9ab85854e0da8182236c7e85683e84e876b4e00707b54c032191010b70f177e4ef1251671263f324632512f0d90ae46c13f00e2185842e9188ca02dc01ed13e5353697e55fd467061842a1086011301680e400a8744052844d5e887b44dc3f8bd539439005323647fc4fc2ec5e87c5842fd18058c282172d928166f64b932a0401e76a313852f3617f953500cb64605ead3e14f9aa86c8c0fdc75804032dd00100cb75005d72d92813e43a0754b92b06d93a4ac107606093fa484241006f88c04bd4d802ea44c10b74ef2bf5253373393b50f500c8740052f03f71d201610bdf38bc4d7601f11b11a70fdc528043e43fae16010c76328054b1d868100c854005531d8a816690a52108041aa971d8a813ed07685ba74a044f059032a1d6016a71b7ba7e96b042ac02b15ad104982910941941d58d42dc01ae0e64ae0a8383fd1f93802e9f88ac16f9e843fae12011a3256ac03a58d411230b00a14220f906206c63206d36885a932a041b8321c86010cba8580401c840c1217630a046b509d0957a41a41932a36dac1 0x1511b0a0b0062a91a11996c8f90187c3e667a1bc0b31271e02364e6464e9642190401cc400152685a964a04321c42010a54208042f6a1ee46c1a5c874a05712653700989fec6cc7a15d0d91c45b736532316e82991f06b8ac97b10e94e91906d52d8032dd0810a700c865404a906e9fbc5e04a48b18f829d8ca01204d02a150a01085420804aaca953ec4e05c3ae9cc641ca7d96b061329ce81543761b046a402aa16a16c23a53216b008ddbcc6a15a4ce51196f418af6f5062ac3b45ec6b055e10c9ec5be1318ca8162c6341741fe008d4a9c69959ccdd5f4ebc6b40321d40153407016912963226a2201730a0008cca94691594cd4d076310804150c42011a625485eb0290c42015a842833c32c36432a0b80e208731080459c3fae92010bd0b80ed061d94b94d0cf10b02cc2b032a1ca010a53108051f86e03294ca010b126de98531904022927b17a5a14211af6fd6e3ea96319042ccc902c4580ce14a02b42982b91e8022717856f3a1060e54e4ca46b448587a07206fb45013aa58ca4100a9635044b03e97d45f82ecf84aa41fc5f41f1494022427677d6fd6f8345d55f0ff13f06a95b0df8183638ae032dd4e0147572739de9af4187963347d73b73773132f006320104fea962090402990d4118296172992814ff178137754962b04dc02ea5d6011614b36ad729a97e63b0401fb16c) (cond (Nat.blt j 11) 0x4aadefc18f93b77b9416b4e1fc5f3425062f588d28daed49568cafe9642904e67e7ae43c43200e64350491fc4fd1d6a4accbf449c0321c9011fe12c4fa00cb826054f4ef44b4bfcedc3f710a012b600cb42004790e8d5321ca81384e904b64407a376e2a31f45fb47b57b7b7063c481874351f64f77b100fe965059d803994d412a95e93fd061e46e47e468cdf4fcc7ec5dc5a85e4eec183816d0c7d8207e1757fc5710b500a807c56c83fd5e1df06e81a45f4bc1dd07a95c07b0076a27f2f11f05f74775777b3063b4400feb9507fa58864142f1f04f11f51f71661b53790c5b05b52a4194a1b75613af1bf009f0bb87b47e5790fe018745f447422257406647e1ef16b4f016c3c1a92a0d0d5f06d07d0de07d85c8210c8201164173063060c86d4190eb4bac6f54fc78481e3009e8bb0b1eb5725f206447c1694721ed4ee16a341a12996982e50ca01009643704e9018b84761f55e03f41fe6a81ad1601ee0600fc0543208042950ca01327610a0534f71bb6e5fe96109044ddda04986ff2b65928113212c27943a861a0419b2a365ac1009c031e15685e8691c900b646833e23c0fdc32805184026e1bf5e6466566611c0785388e0b40685a03705b63ea347995b84d83c8466c2a426423a1ad0e254c763a0610ee46c170026b2970c85428047895a86ec7c15f0db0191906373e53a5625e2 0x13ff4b90bf10901fa8bf0032e4cc162d3b165dd4eb4b00be81972271007631404186c38f775479064ac01d88401172e96210904188025909412763a85002f5061a0a2ddc51d4192716a77b31416c0a8721804be8827448372ea2013a5ecba769065938cac1964ea3b044fdda9dc92e8e9a5928cac100ca93305f8002ed0618003a58cc100eb63705d9d1ac18fd0fecb88049061e96fe3b04db4dedd8c3fb2160118ab89ba9938cac11018642772ffaac10cba6480402e43760dcb85805edc1f56cc4ec02e27ad2335f42683e40670655516e013730d06128b0b15381c5063e058803aea4817b500feba507faa58e4100af9f90cc07848808bd6d97c11f01f84917f8f802a86cd8c0ba07e07d879c7a2131d4a8157f22101e9caf08b56d17b8185f3be6ba104c4547a07c122194c82ac1f8182f0c315086011b00a41bc32b27101e94ae88ad6c97b1f74ef1ae01d8c820112efe93209051d869c1e11d3fa58c64152d0a6fe9630904032d500100c75400552e4ca810ea16922b12d5b312a00ac8c9055c88d790ed17e90b18a92a8ba0bb09e861f11d2f07d0327e0fb0fe7666ae1682704b442c761a04cacc01decac1db08857e10a818e25fe0eb5535e26280f60ec0ed75cb63a051b52dd9ed09cdd402ae3201ff6264a610df0b90ba01803f714e0147f00cb532049e12d83a07b8e8807767ab2fd)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1962a31b049ebfa8c4241060cc026f754b32b05adc1c403ea2aa068064b4df829c29803773e96392a10ae0b62f7060e4f9dd528cac175a932a04372e9e01087541804186fecba939058c9b0619821d042012b821faf2db8cac14b61373fa5e815d5792fdd2d8868107800db42902b0ba96e32b04e4e00fec748040420dc7fe3b04a3c0061b8da018fb3ba07f0a72e8060a818eb509acaa802dd8cc100b9631054988ac4a08ed52aa27806188ca803b2dd417eb36b36700ea637041c9d7e607351538180b00fea95049a98949b457bd00fe63504fe371ff9ac175c932a046029d78cac1c75e32b0773fa9e810dc75480403ac2fecbea97a065d68cac12627f05fa540060ac18292635d484a00cd9cd01d4280ab4ad819ae7f80dcb848049e431fa00cd0183a3a629cc88dc9d81ac1cd6b166e007e7f60f6229ecb6319049953ccce4cd4372dd2010602cbd81842e9d5201eca7539044060901822ecba91904f5690dca74804012625f97fa98c64100cadca41881a8196139ba41925064ec019084c10e26be3be27c301a0372dd6013bb6672ed0ec0ed0eb57f3773715e10732a05c3fb2a2015e65c2e9cca01eca73190440ff00a963305ef7fa98c24101fd5d6a59281dcafe9b043729d601018c49fd0841a55d402fe061c53505cdbf157419722771b477a7a44a047e063e019300764318042 0x5fa82f1680192a16f7e452612f329063b01e5fe85d902fa0c975a963a04cc418a5060d5accccc517c6216351c601180ec803faa5010b5fea6209056c1432e0628818326b0330e97f65b045e17f72fa5d2810dcb428040063a10e81963063905a018f600fea9104ca8cb8308ca4187d6ab32b32c012f0f0ac0ab00196028f62b329061ec1873521960b0418f4a95f63b042ea54a010018bd12053175a962a042986752961b06a5d48641ea752190429428bfaa58641010b4193637f7b50fa068ac2d4842012fb061a25d698ec1a75e63b042801f7faa58241ea9f63b059802ea4ca0100ed018ba4260649c3ac3cdec83a48a43a82a8019508410a0284a83fba5be8ec10ea77e46014182e674060c8182c2bc1018746418c180b91b6723b875a632a05d0610bf0600629420a05630641350018ac0ef06c0770720f201b85a9d2c4ae0a90ba403ae420061f088dde95f1eb0af0bc84c94f81e9b812c0a8cb80ed0400cba94049b0192884a962a04033167b0e6061fc3b403aa3fc0e10770750a01ff0bf7a80e932a061b01d818cc21dc94a91087540804aec361d52016703ae3aa0b600ba8420428042b52eb5372652bb2e98e4184ba62a040064dce902ec38cc91e881e818660b91f907174032d8d4176b28c52500b763704032dcc41ecb6309072dba8ec1060941821240eca621904ddc1f4186f) (cond (Nat.blt j 15) 0x44a10a5d1255e956f063ec19bc3aa0659d7b419d69423720e21818634a5060b418e91bf283e4df43fdfed4bc937b010e17b019819665ea1273fc060c90a1c7b6061b85d8196c06a99fb01a6a1634ea1245e8063ebb2d886415b5ecb64290402e190413a632906aa49a8ec4994cb5384c067b058c5900434064d12986d179848d091812056a3a506588db419300bd40183e4a01ba14437652a975e63b04371d4a010e4010c578c480fd43f578418e7061ddbd4dd437ed0f93760019225f8130123002e0192b066b019aa3763720639fa9fd96c1fea6109050ae9868166e064cbea74a040064f81a787be068f04d419382fe22d2f436e0fe9758072fa9d681062e018b66be974e63b0419331214f9ea7f63b0449018be066848acdb405b70f40ae065015e01a3c1e8574102d50ca0167706494371d0e01061982d00064a4192f4ff2c0371d501dcfe95a042fe55398ec17f200ff44ec1931069adec41a2f064ac4f05f05d0685fc52bd6bd6a43b0183377b3e17f72819253761e01e16b146b6b90852108044a86a58b1189988372d4a010ba54280418fc66e2e34f8954a63b0695398ec12a00dc5428072faa5681dcfea5a04ce9bcc03f4064a01a621785a60e3772060a838169019225a80dcb548054fc42e71f6337cbe975a0418a06a8e97f63b0418fb00fc118818fe064901a3e1745a20bf3b4 0x117674ba63a05b840ecbf96b043061f598400ed061fbfb2d8e4163f01dd11b83ac04ef3b606ac515c193f00ecb6305116b17406a898b94c0b06bb8c8ccc8193037c00eb635072dba4ec1063d8186600fe935057ed8dc18f3062e44ab2d38cac1621930b04372d060112900b62140402d90401124641930b0404e4067ec19341c02e5c881069fdef53e41aa170ea85a549458002e5d081069d846721daf018be25fd002d90c81571061ddb947e44f58ca442c162e012fc7069b81c529d0f41ec372dca0113b1645a6069c9690e941aa852006af802590d41ecb42190402d90c010dcb438040467064b41929067a8ee0c064ac2d0197b381ab57fb171069e4a5650c1a7f06775c542a040465064ad2dca064a42c8197906acdfe41a77305bc8061bc1aa157d1344297e313157b008432404ea07a8025885413b4337103b04a52bd4e4e95c9c33a900a96130418fa5800649c6064942b819333ab1611340118019264b21419240ad57812f7be3340e94ac064f0182206081090196e0648819e33b11200f200dca7404183335913f3a1064c5c8d100206ac0bd0b94043d0648d2bcdd8192100fec95045e8eb47d13b93893c0c943fb1d6011337f17b96af064f5a7f50ed010e818fc066f45e0eac196e06aa1fb81a6c1655ec5ae4ec1297b842a7823b35d5d0c8dab8193c65fd03b004394ab5eb)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1631b64c92b058e87a16905e11a4ec1b634a5db64a06176d92810db641804361486013018ba062e01976065c0ba1d2ea4e81cb6f93b041ab7254152f01856921f6cca811f64ef1f700ba85204685a632a040538643b61d201291b47473213ae1e98ca811f2ba6c93b0405a6063d19f1da804e1069a94cc19a3064dc1b3306bf57e419756a113f064fd98401d8848166207106bb0182c56806bc131ac67e063f9fc15f81b83fb6960158196146d4b11f10da8758040361d1010d87218041aa9066c13883610420187a932a047a04d2129886817edba6c92b0436e99601012d8197c068fc1978064b01b2806bc97b8196a676134064d18d829d8860163706606b84182153d06b9481ec07a1f31680db6218042a1d06010d8741805fa15e95c95b92e1290187e064d018761e0247913e12c019a600ba75004c804f41ab97e5ba4c32b06176e9281001a37520065c01a0189106317d1a606ad1f6603cd067b09062984b15061d8187a599b018ee060c9be86135427364064a1813f5dd6d8868185dcb4a04361d46010fed858051f004fb74c178063065ac4401875667060b449c187162b444a84ac5dca63b1211373bb1327717694af4f91391b700ba74205d2a4c681136065ecacc2ec4b44b1dc44e81921138013e019686891751ca062c01ae217e666754b63b0418a53b7065e52ac6cf2eba5ac1 0x54ad33202e1f72ce81094b82cc19ba07d5f6269074016b54ec1a210ae2721200649c19fd06dfc18e9063adad41b6d06c279067c41929069ac19e500a9535041b290a4289a16a02a14ca01669067b4eb949d4fd1ac19e163b42e2fc1d1cb6210904b0ed8528042ba16d8ca8106588186cb63c90b061f6d8a813ae26102176dd2810656f25fa0168c19fd531141aac0679d1cc032ea14106e06abc1ae752e1c36e9d6016fb1610678c052e067d019fa00dba94041aa80a02640f24ff0659761fa4ec12b07e20a8732805bcc1ae05310dba748048e14a0052906aa95ec1b6d062e5a8c1b3b7bb065d5c85a9419b162b066b418f7066fc1ba107c1f500b98420499819ea06400d8754046801ac361d0e010d8532805de58d43610ca01066e2610c42413f80d85428056d2152e4ec1964210904ed036108601a5d874a04f8d54a60604ac06152422c17870ef004fd0678c1aa6066fc197306dbc1b39635066c5af45ec197b67d67f0ae06ca418695a506dc48841c08d03891b9e30197700eb3220429003facd4100fec35056c32dbf8ec100eb93105782dd3a4ec100e9322041a36066d03fadd601b64ec3b05d52e4ec1065f4c8ce9cbbc918506b81206a75394e013c819b8069ec1a24066d0196806d901b2e62a06699ac85c019706724c0194844167306c942881afd060f55e41b210642280b622f) (cond (Nat.blt j 19) 0x15a513500dba8004aedc467426754963b0509f6ba5d6816aa0da53280405ec06ef8192a6f6068899f01a20068901aa833c3ef376570069b9d3d5b07cd1bcd7819aa63c7f47fe060b90e81f42f191c1ae95a05ea0ca87480436a1d201522da8e96b049e10d29f2cca817f40da721804fbc05e606ee019246f0067e81aa23e9255982e076019a47ee060a01d9fe01ab62b3636068a81aa4067f9b06d8c2f819fc676067e036ea1201431ba6f93b054dcfba8a04fac3721d6010b587cb32a0405e0061c95b819f4069f0f8c35ac067d99c158079d18c1b41bb2063f9ba82c819f836a06989ba01ba0068901a7e541b3d118c94e019a02ab3ff7f606f060f81c08ea12e8ca81001870067d81a7a36806980f067c8f854e81a22069f1306cec19f466e0e310036ea1415350aa065f41abc3fc69fc4183b7ff23a4e45b54600db75480405bb06ad419f3069dcd941a3d303fb6120100dc842042f819ef6693b0067b4ef14ccca419fd069dce06cd82c4b060e419776297e17eb84cb32a05fe9af0dee1771d281a8dc74a052f43fb6a201438da7e96b048a0369d520175cb32a056c11a92b0182272ca63b90b040060a8182c08053d0688d6bc19ff06e8418eb063b5adc1b6f06e067cc1a6d0679c406cb019e563f067842c09d04881929064ac9ec29d5349ad6ad58c546f66d661067c4ec819e9432 0x41bee2ef38187806e961524cac1005421205288015085017b106eec36dd06010fdb748042ba976dd2810076412043c88067ec18ed67b675167721930b045a84cc3f81a3e068d8015040815ad5692ed6fb0d85108043fc3f41ba706ab848578018ee0dba85804b9c48e16988681121016dcbd4c7a506fa419eb0619c18650688c19f577585b932a0440a5668854b91b043a82d8015084010189419e7201861067c5dc4a897f41a9ad5e8401d881010062101041a232018257a106eac01d90c8106998634406991294dc81c2837352900a8754057f418250689c18352bda963109056b01aa20a50678005ad2eb1636a163f1bb4766e7017f96b01a624ee06fc0183e064e819f87a44c1a606be28ba9af02a042a406781bd8036dd5010db7438041e477fe47367e6e41b8017ec18ad5a91c3f0b80b9ca7c1b2806d8018a5401a37068f418350678d8c41833068cc1a3f4eb060f4183f06ff41bfb06f8c1ab52a32ad6e100a9735059e84f89dd8e99e11c436dcca016e153b5610ecb5480403fb29416791ef1a00db5328046d96d80069c4182d06b954a4b8821f7069dcaf87b40068a03666066d01872060a832e8ca01017c81a6c062901a364e21c1a346b26ac060b019ba62806ac01a2a06706dbc1a260740ea06406bec18c1872066c018787fa4ba060d0183606fd01bf206ab01d8a9003a5cd41)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x17212ee669695e05c8cd87901c6d071ac4bc1b3506ccd3d14a42d97b49b8cdc1a7f069e43017f81aec6702ed668341a018b2655dd5bc1cdfb81bf67ec06ff4c901a3c6bc06ac9ad0706a801a78063814a0610ca05a824f32a9064e897c066f52f06be42d188cb98cad6dd7ecac8036e9d012ec06bc0aa01930017ed9b54945b8cc8b9deaddadebd0c01d93cda9dd9c1bb2329159857e41c42e948601064d9da13bd8981af62e02ea0762e35b223b33c001bf8068dc0258c0c1062e9ad81a7a06ab0b9d98818818ac4d5c45ac1b5f998c179836d48601602b93b0a8821a17ab763072019a1bd81b2c1622090a854180505d882810666627323225f20e6064a01a3006ba258a8c2c1017c81ab87018a6355ac19df881bec07198bd8594ca46ddf801c2400976400469cbf0da01aa55bf14b81263b0a84e66f3068bc5edd064c2c1547621a0421504201017b41ab306aed8fc580c906c8189eec1bff3645bb5c18a10628c1c2706be4025d0c41064b82e50860106fa0025509c12f51558d4edee9ea0bc01a286a86a0521930b045cc1a6b0698d3cc4d43b5ebcbedca49dd3ec2801abd541930b057b89e0bd98b97984e05849d1d2988681063ec4c04c405e606ab04e4bf46acc91b7b406fe1ed8021d50016772f033c083a5e8c5bc1a23017901aaa6361372fb1a965ec81bf632267633b5b266e 0x10dd804a98e82dc3c81b763735b406d801b6206b889902a41824070b8192c06599fc969c2947a89071a0f063a01ca606ebc19243714fd0b84bc0b94be0da5218045001b20064d880698818ac1c1c663418e60a706591fb9fc1cd01b74371063f8192a060881ae62a85272a65ab4f253e5aca5cb74a056803294860107b4a6a5b932a04036e15014a600dba50058cc5bc2d8ce929ccd018ab0b74ea00193067e06be8206db8dad6b018f806490193e0a106b895b94f95981be163273e5350af2a25360ea2a0063b94e0dddfd83ad5e03b19f0062b06be59f4281fe5fed5f01d418e107195a11f8def5d8dfa5aaccc41a696e93236e1506d418c1aad6bf06a945dd4d5f94ae54f4a91db5dac18eb6312bb33974b921a059c18a05e868cad81905cd8981a66064fa4868c2c17ad018a01aee072062f018d68418be06cd05eccfc7b41f4bdd9c8b72a3760a3288774101c3c4fd754932b05485d82c106ad1023663a019dd8941e9fd41bfd06f062e4bc4852d43a4fd06ef146b13336232f466f17833c06aed59c1b210bc2f56715b90a1081ab906acc1ab723726d06e816fc9c49c0062406ba865e6ea62109057c41b418b7795f0bc99b467250d217633a1e80787f306fec1b3100a632004db4806390007632b0096321057b93d42dc006b957fc1b316710747ef06fdc1a418b32eb0949d0d13dc1bb6) (cond (Nat.blt j 23) 0x11b613200dca52043d818d9e50bcff8192b77b7ad3be11263b169577061b45064c4006d8019a42e657e06fb419ea061b8186a065a818305e5063981aa2201c276784ea4e81daa18e84c538c9f188837214a015eb53a4357795ae0097323058c6e42c10da732804192ca73b91b040066d1f981c7e06eb8ead7b0f8cdb8ea5e994d4066b2419e30618c1963065f418295be062fcd06eb4ea97ac1973066cdf9c3cd2857dd584336d7777a57a11613f652c3f718fe14aa586810019b17e50f200eda85041baa3a75e8065c03c17d06065e818262819e0061801960069e18e9a903c836950a015245c60dca52805dc94aa186810d873280418e63f00019676633c1975765066adefc1ba53a2064bc19bb2684b00ae5564ec5c694c56f064cd3b444f90d2e4d9418b90096323052e8183e6684ff0eb0ec0019653598419732660ac4ea295b52b93064c53ad52a4ca814f606eec192c4d41a2065b1ba019387fe5b30b1066e01838062d02e4c820106e84df96fc19670669deec1a6f76b1f537c6656eb0e81355353eb775063853e854f77730da4328076ba61281dae964a051acfa4042a861a050aa586810e33e6001b26101b7a3775be2ac06cb01af22a437306eb41dbfaa4c641064d432a5d2014ec06288006c8c2a8b06ddd6ecdd0406d8c1ae308aa4a84dc0a800064e0a064801a64062b818ea 0x106b90efc0258c9c100e964005ef9fb15ec3150ca0143c43b3ee7270a16b700dca50044e46987c90f0193243d0760755680737e4001b7d07b40c8c1c2a06fc4fb98bd2069ec1cf1067dc1829073856f470689c18a7065ec19a7209b4a063cdcd4186100e9630044b8862177a0648845c7c0036e908100dba5204183a73c5384375a07e6578001b790776ab0668c1bed3ea62b381a7776d062fc182100cb746041a220628819f2060916e09a0183c5fd063f95e818b6072f0019085c1009641505cf129818fa72e00cb756041ce900963170472fa0708419ae0d5e818ec06e57253e7e07ba4b60693e306adae974a05cc52d049d5ed581eac006dc81c1a90be01bff53a5e854a962a04be14b5588182d7b16f14f012916b39ece14a586c10cb852804006c067a1fe96b81be23bf624626065c0eec1b742e5065fbea58864106eed28d7912894d40072c81be03bd624702065b8ee41b722e3065f0b81288006dac1a419a167d067d41875065d41cb1066bd6991ec18ef06efcef17f419a577f065a4bc56a4a5335e15295727969612a4ca81a4b932a05a52500db844054e5e99ea0036e90016e767f16f0ff0feda4804580025cc841dae985a05e9a1525cac14fe001b62065e01ca806698ba1680c814fddd925e2067b0186c065b018325e7063a15f559c1bb63b35f4065801aa45685600c1bb8))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1daec84a0402ea11810bb6fe1868076a4001a6f063bc19ef66a065ac1c39436677067fc1a3f061cf73fae281ebaf96b05acda976badd2816fa0b717ca4cb63a059fc37290a01001ca40688dfcc1967074bc1a6906c84dc028c18f74e10ae00743110418ea01adc1a217f10679c1a6706bfd529d8e8100a5433058a861acda4e93b041f818f20da4208041f819a907f001bb873c7260a47202f46b206988cf94b81924636072a41cb957b067f1fb019601c18e60638819e206be968901a91552a18e8162654cb73a045c81e818ee22b07b6ee07c5600669a15298ec14ab001bb4068f8ce94a81920632062f95f8c5376ae6b40749a9cae46c1066f418e7638064e41ca4072d15d819f77e7064ee98ee46c1066c01af45ad0d54328051b46cb57ae92812390fed5280763ae928100d8522046f046e557e53766f842a91b047e037210a01157ec0068d018b442a761a045e9a8c19ed7bd064c418b706ff4fe98ec19e30688c183706bac58c59199c5943729ca015770a1632b90b04193ba7cb63a051901ac006e9419e373f066bc1a2f062e58a84a018af064accac1c32067fc183306b9df8c9b5fc41f16811841e8fd1fadaf55bc5806b458518c1f81939001ba406fe0fd58d9906a881a2e062b819ae062e18a4192a00943220403a50d415a85a65a75a0195328070bc19fc060b81ce6060c019a0 0x4485606ab4192d069f418b1641da96b15b70669c1c774746b50b806c841da71057ff0b63a9217ac96200699c183762a064f59e4bc96f01cb006885dadbf5dc59c99cc6eca18c2c7b81c5dcc8c4708d0d6f41b3101e99ca81cb96be6e65a4070a9ce96956b1b913500070843fc1aab0699418355d7a58a0193b6fb064ac1a7b062bc1da76af5b50669419ff071d51c9acc2d81aff076943108420100c432405fed9d4bb99bc037210011e976e22c85cb63a042c0e8c02ea48c1754a92b057e1d8d6d19a837150201547210a0419c192931d9c6c6972d8e81062918e0192a0dca54805529d8a8154a862a0552a1ca81ba7f96b046bdcac3eea160100dca86061529cac10dc85480400ec069e01a320608845b65f5064a01d725ac00a4324041a67061e58b41c6143e67f067ac1c650718c2a01cc03729081062b0c4a26e6003a41a65061dd8ac1c3f43c67d068bdffc1a75063d419e9067d41b2d063fd7c41973670065c41a12841aaf7336eb6e5327088fc6ec581bd52a12e58e960af0648c19bb1f3063dc006fa83a1db81a74063d17c01c3e43b67c06990187662a0674a07323266e46ea6f2067d018fe5ee5ef5e866f065c01f4dc15801936668068b9ff81972072ec1ceb5ad07f06ba01a24061e019e87380b60664e90ae46c1357907a89c9bb48fc7e0b5ff63906bdc51ac7dbbe10ae46c1) (cond (Nat.blt j 27) 0x14b07a82e57306b40a8753805fbc372e960106fc98648428100961030419f006cb81bea06fa09996fa152e4ac1a54b92b051d02a1502010eda548041c2dcb246c1a4db72a06976dca811205e406e941aa7852b91b0614ee42c1061dc2a1482010053200059a02ec1b6f73372f6fb85db63a043b615201002070d8cd4011dbd2980101d2f004073b899801cafc019dad2a4015da90d8011da4372e0a01002070a407b8069a84c81ca806af81aae069e01a326ec4a506381b999d0f67f67867b3bf06dc01cfb76c069987a4890572e572738225070e87fc8999c81a365aa2207b676a6b2a62b91b04192f065fc1b316a932284da62a05a8b69ba4ec1065ac192f001a667b4068b8b6747681e522067b06db01a3a67c070f81d7807291285b88306c89190de018746a4081c36068c98857d13a01a264ef066a819a812a0be5fa125061f807b309b9ca070f41d770728d281b853801ab36a467a0c1aa5072f9a997c81c7d47c3a6004b1ec896796e600ea967041aa3072851f9afc1aa7062e59b538d9c5d841a37679070ec1d756a33b2061c5a841b6137515bc59cdebc4072f01cba5f047a3a4ea9f65b0419a60ba9538040070c01924068b1aa000708c0372a5010dca848041cae3ae004901aa0062c99981c7a4776b806ac01930068c02a9c5ee57862b112f139418ec547610a0432d50201001c23 0x12b50758c1d7b7e200dba70049981d292a10eda74804cb01b3606892e9b246c1001ec183207507a0760774ee060b9f98c8ddb9706df81dba5f6501df0231cb6421904b065061c4dd4606f9c1b616b506384afc1a3556a56914024c40c1642910b04dc16b42a1082016a157106d901b322ee2fe00182d070071072075076481b79076d53a5f84f22c060a47061061b41be3077ad90a4c6c106cf0ae959418bc068c17c1ac3e59086412fc767070941c23066ec382d8f246c14a71fb7782fa7607740ed842806136d8e81001c0182706d1a13138deedb9c18230c1fdaa485780678d5208428100182506806606e06a4e17b9281b715e92f67616e50608419fd066ac1b3506ffc1b29062d5d52442c1854910b044e81d740a85438055cd2a01bba6a56a606398d8ca0a43208041ba12000608018c1a41841912f1ed0506db02a1d0e012f073b6bf7fb06ffd06a1068841bf9570066be152e42c1854930b041bb906fa4bb4aac7b94d800650611764b87f86ee064e85401a7408da0901fede1750600647f710f077edbb4d9818bf6350ab63f7af2ec7376bb1c4ca936dce81072067d819f2066801b3806ca81bf4062a99f57a0ced28151cc828106de40172701c72077e18f18b6152ccac12a506dac036e4d4101fd597a96b57f106be41ae9065ec706d2407f45d9745b98077d1b98cfc18b862e638)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x10e1ba2c91b06176e8a8184dba2a050ccb9dd4ae46c1070e41b3b087520804da94a98c281067dcbdc1c277e7ed7f96b05d76d8e810ed75480400609c2e07cc18790be0e1147079e5dacf91af41cfb7f50682f8075e1fc41b3b06dc41af506e8460659419f1067a41a6506fcdcd5bf15bdbb018eb4a0063bcaedfe4caa442812bf071c2136d8a81b62c91b0400608c7bc2f82e83079d5d9cf81ae41cf77f10642f4076881dba060841d7437c2fa4f27ed06cdc1b7d061b612e98e8106580ae41a606f70018210b70bc073d5fbc188bc81da0076e1ffc1d72060e41bbf077ec937a0ba743804bdd9bd3bc9c5fa81b34070c81b7a061a8193e068e0adc36dd4e01069d41a716f3069cc9f036d50a015e26e727254ba73a041ab962b0096315041a3807f631a90b049d41c6506ae6dcf246c1002cdfe42ac186b7e768ba81d78076c1fdc1de6594073b41bb7077cc1e296c1def00ba943041cea060f81e2000a9740041a3106ebf2e908641069881a66cba9109041b6ffeca919043b29d6010dba438041b74cba9319041b7f50cec7063cd78002e99141cba63190402990c81066e8309c9d3b4e901bf63a1574001bf76755733a00028028c183e7ba3418320dba548041bef06484df95d5d52a4ec146246354a320a05eeee8f24ac12a184dba3a040072d81cba06ad3fb6a46412bc067fc006ba1f905 0x41b3a1adcf286c1001d66075804ac18ec13512c134189996676071e9a992b81def00eca94041df436d0619d3c53c8cc01b3f061ac18e3568068ac1a391fb4fe7fb06fe4cc81a330718c1937064e41a37932a10b041ce0feca109041a6db62ca1b05ee81c800c985e8c0081ea6003067b400c1c2000207084023c07ad02e484201068f41e7277d0096213040074e41d731231282391244bb06ef49077a0d841de2060ec18a506ff41bfb0679dab43c4032a498177a56406e066d0b8caf421c1c6c76106fe0196c06b901bec7b04f1067f00074dc707798cfc18a3071d41abf0db5438042150c201068f419fd437620a041cb0962a10b0400fd121065f0ae97b0b8c1ab806ca81cb8001865231060cc298cd81de4077f01863077c01d390656fb443809e1f33700a9752044138754921b072ea48641003e018b322d0f3061e4182f0a20629c8d41d352da941bb73a3ba9c31b041b018025084201cba942905807400a9540041e2a3a707abde84fe819736f34b54b606c9d52484281060bb2e98864106fa4bd03e01d41d01ccfb95298ca8106cda6ec3b041b21fec31090400ee060dc88c18a90f1060941e0ca01db6077b8183544ca4187d06d07890e8555c1ea977b3f484ba53a04196c0b10042102049a212e94a81069d1d52a46c17754ab4ac2ea54a210a0552a44281076f81823071f41c7b) (cond (Nat.blt j 31) 0x15b16674f306e9418230041800c5d819f5002174067b8009816e62700d301b3206cd01bf8066f8cc81c3e0bf06c989005b45c9616c48c064b41e320c4077cc19f1241c37061f56e0266852006ddc187567f071ddebc1dbd076dc1b2f5236617fd06dfc0545b05d512c5ac1e31201c361c4e9fca6a0403fb29c1077c0187a5b5078cc1afe06ba81dba7ff4f006cb01bb6066c1e8418e611380193407781eb01c78076d13b8016e16c485a05c88332066ac19ed06e00db544041ce033363c0db4328041b79066b59893b41ae700d38b16918f165069a01936678581b7006b9198401692431682cc0678cca4ca82d41b81cbd072e41b2706ab5ca64a041d243d0069a11004063ec0109f1fd00109ed2d00105a55f40185901a3d005162068e00101a3d004160064f000c1dad003504e58b000941385fe017063e0584187418269efccf41cb0063c01ee2575066f80075c49c5213b13a1605131419b506107880de41873062f41ebb73b0a81819bf0649c1da9064e419370ecb538055f1db59a019ee06cf8bec1af8073d81a78432610b041ceb085320805c068e00075b4f48e13713613c26d741dfc375061bc18b907285fccbec855cdc292a5908641064881934064c83b2d4a0157766376c4a406abc306684197f070841cbb06ba65868c2c106ce800758c4bc1df2141af306cd4bc258e842c1 0x4008306c06aa400d50710041a606e005109432760b040101a0197000406df401100641829c014f540141d36005643ac011e33f0035ccf400c1abe0020718407c5f0ac1d6c5fc81551750d9c41b2a06bd81af2077993f02a08420106cdc19bb069a5eb0f5f176b064fc19294ea7b70728c1dbf4f9001934183105f53719581b7e0a7610804499a94196d7b55ef7fa062fc1ceb)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1692, v583]
      cases h 6 9 12 <;> cases h 2 4 7 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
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
