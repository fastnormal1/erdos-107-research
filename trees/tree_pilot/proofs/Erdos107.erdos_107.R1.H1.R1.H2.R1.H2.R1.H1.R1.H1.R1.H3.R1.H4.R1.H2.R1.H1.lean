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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,true)],[(1692,true)],[(583,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10b965080400f20b964080401350c742080401330a7420804013108742080400ea0b9610804012d074210804013000edcb104012e00edb9504012c00edb9304006100ca9760400b600db8710400b400ba8720400b200ba8700400b300ec9600400b600eb9600400af00ca9630400ad00ca9610400b000ba9660400ae00ba9630400ac00ba9610404c02ea188101a00e98650406029802e6194100f00db76504034032dd84101407b00c9765040481f802e5d94101100d87630403c0321d8c100d07000b87650402c1b802e1d8c100900a87630401c02a1d841002060004140261d94100000003c1000001f040261d8c100d00ca9530403c02ea54c100d00b98500402c02e5d40100700ca6530400aa00d96520400a8600325950100299600c96520400a46402e5950100289700b96520400a000a965204007e00a965004007c0098653040000002f04029d940100400b8747040000009f0402e1d0c100000033c100c96440401002e591810000001bc100b964204006a00965460400620097420040060008742404078021d080101c00764260406801d508c101800754210405801d0c94101400743200404801d0848101300b321304044024c84c100f006321504034018c84c100b004321504024010c84c1007004321104000000df0401d0808100000023c1003210304000000bf0400002bc1 (cond (Nat.blt j 2) 0x49cbb6e50241006ec6f261d9024101aedca30904026cedba3090400ab5bb724c241002b49a3b6e4c241002cfd9508241002c79950824100eedca109040260edba10904007f2bb7244241002848f3b6e44241008ebb6d84241004edc4109040000005f07b70c4241008cfb6c84241001f995084241008b7f8c84241008afb0c84241008a7acc842410089f2cc8424100897a8c842410088fa4c8424100886a4c84241007fe9cc84241007f658c84241007ec1b994c84241007e7d0c84241007df90c84241007d710c84241007ce90c84241007c650c84241007bd90c842410000000fc10fea9880401680fdc65804016a0feb6580401680fdb6580401660dcb6580401e50fe96580400c500edc910401e11710dc96580400c2c40082c801bd1720db96580401bb1700cb96580401b90ca96580401b70ba96580401b516a0b965480400eb0b975380401b11660b9653804013f0c964380401620b964380400e10c975280400e10b975280401a713c0b9652804017f0ed742804017d0dc742804017b0db74280401790cb74280401770da74280401750ca74280401730ba74280401710af0b9742804016f0d8742804016d0c8742804016b0a874280401240b964280400fd0c963280401200b963280401690fe0b965180400fc0b964180400fa0b9631804007b0b9721804013b087421804013f0f4 0x401e337efedb9390401e3168edcb93904037aedba939040164edca639040376edba6390402b5374edb763904013eedcb439040370edba4390401af13aedc94390401b136cedb9439040136edc6439040368edb64390401a9ed964390402af2b098764390401a912eedcb9290401a5360edb942904017f12aedc932904017d128fedc91904017f33afedb91904017f124edcb919040336edba919040120edca619040273332edb76190400fcedcb41904032eedba41904016d0f8edc941904016f32aedb9419040328edb6419040169ed9641904026f27098764190400eeedca3190401610ecedc93190401632feedb93190400e8edc431904013b0e6edc921904013d2f8edb92190402612629876219040161a6542190402f0fec32190402ee0bcedc32190402ecfe932190402ea12ddc932190402e8131cb932190402e623498732190402e4fe632190402e2cb632190402e0ea632190402bef9632190402bce9632190402baa9632190402b898532190402b6a7532190402b4fe432190402b2ec432190402b0cb432190402aefa432190402acea432190402aaf9432190402a8e9432190402a6b9432190402a4a9432190402a2f6432190402a0e64321904027ea64321904027c964321904027a0e965432190400e1066edcb909040278edba909040276edba4090400b5060edc94090400b7)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012ae16dd0a81010f21ee4ca8100fde1da90ac101296169d0a8100fccfd21da50ac1012920cae86c100fbd0ca1dae46c1010c21d2e46c100efe192e46c1010b21cee46c1011ea0cae46c1011e1ccae46c1011d98cae46c1011d14cae46c1011c90cae46c1010a1cae58681010994ae5868100ee61daa46c100b9d94aa46c1011a20caa46c101199ccaa46c1011914caa46c1011890caa46c1011814ca986c1010f90ca586c100ea4eaa1da506c100ea21ce506c1010e20ca506c1010d9cca506c1010d18ca506c100e821d24c6c1010c14c9d86c1010b94c9d06c1010b0c9d90681010a89f54c9906c1009dd5098c6c1010990c98c6c1010910c9886c1009fd4990c68101080c86e42c100ff8c86a42c100ff0c86902c100fe8c86502c100fe0c85d02c100fcd4dd0828100fc545d08281009bd485902c100fc0c85902c1009ad4858c2c1008ed509842c1008f54c9842c100995499042810098d498c428100f90c85042c1008ac6c3fb72e641006bbb72ea641006b3b72e9e4100bfc6abb72dda41006a3b729da4100c9469bb721da4100c8cd98ee3b6e1da4100c84c8bfa61da41007d4683fb725241007dcecbfb6e5241007dc5f3b72e5241005ebb72a524100eb3b6ea5241005dbb729924100ea3b6e9924100b9ce9bb6dd924100b97b2dd9241005bbb72d5241007845b3fb724e41 0x76e7b12c10108cebb727a92c1010957836e7a92c1016fb6dba92c100ea372fa52c1016eb6eba52c100e93723a52c100e8b71fa52c100e8371ba52c1016cb6dba52c1010eea5f992c1013e61db292c1013de1db252c1014eedf259281014e69f259281014ded7259281014d5d7259281013b54c21dae92c1013ad4ba1dae52c1014b21eea5281014aa1ee99281014c29ee59281014b949a1ee59281014b216e59281014a9d6e59281012f61daa52c1012ee1da992c100ebf727f8ec100eb7727d0ec100ebd5ab6e7b0ec100ea4cd3727a8ec100ead59b6e7a8ec1015936dba8ec100cbb72fa4ec100cb372ba4ec1014fb6eba4ec100ca371ba4ec1014eb6dba4ec1014e36d3a4ec100c8b72b90ec100dd4c8372790ec100ddd4cb6e790ec1014c36db90ec1011e61db28ec1011de1db24ec1011d61db10ec1012e6df258e81012de9f258e81012d6d7258e81012ce97258e81012c5d3258e8100d96e7250e810119d2aa1dae4ec1012a21d2e4ec1010de192e4ec1010be16e5ce81012aa16e58e81012a1d6e58e8101299d2e58e81011f21ee50e81011ea1ed90e81010d61daa4ec100dce5d298ec1010c61da90ec1010bd0c21da50ec10138b6db8cac1011c617258a81010a51b21dae4ac100fee192e4ac1010951a21daccac100fc616e5ca81011b216e58a81011a9cee58a81011821ee50a81) (cond (Nat.blt j 6) 0x53b8bd6a5b90ec157a014ac032ea5010cba7580402ea50c175a943a040076432805143512d003c8cb84f9420e00a964504e076410804ac3aa504241076431804d009431505d6e50e81003acbe54e4d16313f08754280421d50e015752ab439ea963190421d0ca011e30039baa590641ea9643904a91d6d90e8108753280404f3dcbfe9b0404f1476dcbea9b040079edfcb8a040077dafcb8a040470dcae98b040073daecb8a04046cdceba8a04067edbeca7a04067cdbea97a04067aedbf96b0405e387fea6a0405b7676db7ec6b040460dcaeb6b0405b3672db7eb6b0405b1670db7ea6b04043adcbe96b040438dcae96b04066adbae96b040434dc8e96b040432dc7e96b0405a5664db7e96b0405add87e96b0405abc87e96b0405a95ecb87e96b0405a787eca6a0405a5a87d96b040579b7dca6a0405a187dca6a04057f87dba6a0405e3ba7c96b0405e157b5beb87c96b0405bf579a87c96b04057787cba6a0405e0575a87b96b0403f4dcae65b040626dbe975a0406253f0dce965a040623622dbe965a040621cbe965a0405ffbae965a0405fdcbd965a0405fbcad965a0405f95a9bac965a0405f75a7a8c965a0405f55a5b7c965a0405f35a3a7c965a0405f15a6a8b965a0405ef5a4a7b965a0405ed5a257a87b965a04042bdc9fe4b0405e8edbf94b040471e97f64b0404295e4 0x42b040700a107175a642a0449fa5908241004ec5fc1f0eb57b53c5d0ee42c10653a86b96ed34fb8ee87a82b2992e4ec129ce0cfc2d1d52e4ec1085432806172992813ee72a631a05d698ca8108721080421d48601215430a0401301740713a25e2428743b91b05a37d6ae6e20cba65804f8802ea4cc1a63b91b045084310804784ca63a0613294e814d094bdc2b004be3d8c6e42c10e90f174cb63a056d0016938150c420107f754a93b0401225ac1660634b83402ea40c136f6393735b33f91b95fb5f15e107f6731271232610feba88043f72a2013735b51b506d75a964a0402dd5101078323542a90b0432e9520112d46de963109040194c841425310a041edd4ee46c1003d973685a83761a63aa22a07c5700696470680775ea5b81ae5f05e65b4074006420104dac8d7aa5882416faa58c241070263421630b0549d8c6816c00f044fa09f0d895a818c62ee00cb752043f71d6010746e30d1e11d0af81886805a0d5725ac2cd90a56171d0e81003b1bc4d3e427833e5667c32dd4e012e9381c4dac8b42ea50e01ea942190496a856d1a14775285a716933f0ba975804f85c943a0617250a81085320804f432610b05d4a586c1ea961090400e10fdcb8804cc9300cb7540432dd4a0133e16e064ea9640905d2bf527641a04321cca013310fdc85804032e140185b942a0421484201))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x7a59042410a8643804c9d0428106f12007085a943a047a41c001e266c2261234623240ed4304b03340ea0076320045902a1cca0112c1e2a7b943a04384329cca01432006f488588c3f83a10adcf1dc02c11c42c50f49b44bc1f02942f01f41ec021d51012f27ad5c31d0ca010a74328042950ca014c029d910145f841d90820100542020421d48201190a4329c820110975a932a069ee4ca81120005ec5d43901a001b00f14640640b21b20a8720804cc445fb1714f1a7cb64a06d93a4ec10003a58d41e964219056d415084201006a07b03a50a08e0031d91010075433042c4fd1c95ce41e50e81b97a91b1b64b0fdca580429c69c2a1d4a0118d75c642a0697190a810b516c1fc71d28294842014110a8721804bf80064eb6420904582972d9281005f07802f429cfa83a91990c0ad0ff08b0fc10d0580329d4a014ed00e964505455f527431a041d9086010a86428072a365ac10ca8758045ec32ea160185a632a042f485d0c281e94210904329c8601a7b942a04016e0af0793bc1b01ac443f729e011400ca642805d72992813c1f44d001ad00a8752050804b12eba590c641e96430905387a632a041d0c42014c1ad44120058c290f8c7cc2d50b42e50ca010096437041b0ebdb81bd143f524ecdcb18ed8c58857fc2fdacc58dab4edc18c3f7212010a73b41765f6a74b93b0432e9ca01 0x61f2d0a810bf008a5bb5fdd7cd2f4bb429e10ae42c14f05342b4224a5c842a0432190a013ea37217f1ac0ba677009f5ddc39436a1d6011e4da8e96b043729d6010e0a7cb43a04db4fc469c0da7e96b069f6d9281a7dcb4a0479ed0b246c10feda5806976d0a81032d908241642b90b059d57840119d86b82859d1d6d90a81ecb643904022767a26b66b1684ff4bb4a72b71327a64757ba0fa345e41ac3bc03fae5412d3c0393fa590e4123906a33b1e77f606b0054320041f869c7b81d04dc499075cb64a05d72d8e81224643b91b04ee42a1d460107d0bd75b931a05d718ca81fe9310904bc401fc260084f449d1a9cd11b9ab8ad1f9dbd9bb1af1ae85e9db87f9da11c8cf03f82f458d1c1ac8ac82fc5a83fc4805dc3897a089001fb23f13c1264697335af17708acc3f9aec5a5db47f4ac43f5ac51bc01fa23e13b46c6ac5ae17600b75410529d1e4aa53c58f56ac31d90e01188907883f714e0112a00cb53204032dd4013af17816e75c643a055e89c001f32371344732a35a52d69c5bd3acdfc1e95e4cd5256510a06f0f53211f56b30a875380533a03f03f40a5320804c3801f02341314703324e80fb00ba913050f44ec32e9ce0113c1713b6754a91b04fc421cc8201325410a046007a88b84ad1a89e829d90e0143d67f0f41384374e137522b2e9d2e46c10ca753804a3e53e93774f1) (cond (Nat.blt j 10) 0x52b47ec32e94a01a5b943a076ba5d6810da53280400b25300619cbf1491a2be00dba800418c182953736723b23d56b5a55af66d27900ea96304290186773076a5241a9a64b92b04e3c2a5b00b642505b062f5eb9ea818bb7b200b652605886e42c15f40da7208044ac8a1486e42c14be37e12427a17f75cb32a069f2cca8100eba6504371d460123c06787ca64a0499e9b2cca8107575a621a0402ec36033e2261f663c1ab22400bac284a2792a92ad6390096435048921f2d928106000dca840773fae281233267feba63907aebe5ac10ca6328057c000792e32234f953373f12b1383373b522b101a898430cb6438043c58c039400772e11362214f712922906873d335fe96429043e4186f56a3f0530574632070642b91b0592e4ca810628ddc83c96f03b29f2192814a736726187cb32a05301ba4aed3dcc9c8e538d4ad5bca8ca95b8d03c48029d90a010640680feda8804c2c9adcd4290ead08d1d470b63b708ba4a00ae03c7fa50c641fe9430907fa5086410f9a5b942a04fb83c03c43fc04ef2ff4e1567625425471a5cb73a05906e42c107d0aa01af8ac1481cb0e883a49e00372940127900dba50053a8be83cc8b032d90a0100ed96305fbd2d03fb5960153f5fd6b33a92c3721d60187cb43a050846dd90ee42c10640ec1439296e4ca81a5d642a05693593a4ec101086e42c10ee 0x42f9fa0019508412ae1652f50eb6e93391e02439c02d904c1a64b91b058c479e1e990e810622f4113e058cdc85a4369d4e0116c537642a049a80371145883e43e1d6990e811602af16200494dbcac4f0767a55791b86234e7062f07f96aceec1d031d90a012f40b433657652e52c2ad0da732804c7666ad6afdcbf94b05d72d0e810dc7528049ac9c00214c90185a642a06172d0e81ba6e94b04037214012b10fed858042ecbb82f0361cca01009a858000f736177357d3ad2a156f1402e590010f8e96f94b04e3c9b59fd3fd3f5643d27e26813c274267060ccc848f84f46a0982169cca8126472f538411003cd5e4ea49f422ff7b93b10f5350f53ec4e800f233c76e5783a827c56a18ec01f45fc3d3a5be92c128b1a00a72696774fb4832e90e012792631a300ba941049dc182d85a942a048dc8e48f9ca54c8a2c00ed7693375733a32775655eb7b12713898032ea0e0117f2f6060a84912e002e990c1242a590e0185a643a07fa590241fe96419040214c9814f026f26e22f23123672152ae96f43b042a58ca010038c426d4f34f1fe9621907fa58c6411c00e026c534dcbfeab05cfffaa58641fea9649052cdd9c7e99bfaa7d92c1014e4c942edcdd6e51b54cc9942f59d48f4df47dd2fc8919b4cad4b4b06d72056122e16e7f985a962a0616a58e812291fb1fcfe96109054aa58681)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10027be005b57acdccedd89d7956fcbdd29c18254c1968412cd2a41863060cc18e53790bd0ff1178c8d488018274f91610cb8528045b82b3fa58c24142b060cd5dca808ecbb0aec8e8a84ad0016a7ec3b4624412981860061a978818224b04a434bd0bd8c1c03aa59c116b0a9ea64209055d0029951412e809f9c9c16ecaec01665be7fe312b0bc818a6fea9639048f829c03ae5fe292801864184f818285e0062d81826060e8193f2f05b6662720061a8cb0de82d4ce0cd1f901adfe16e05f08f80372148174cb53a0498cada172d92815212312ea265753a91b04b849bd5b0980013f5bd7ef3a95b15f9151ec182536b0af0f1064c16ddfdd8f48ddbec8b11e401d90c01064e4ba0ba92060980190c8012be13f2e4325063d1ef432d8ca015b02362352252b022a260226148fc8c48f08c88c08b8720598013b7eb3a55e13f12e52e75ad5f56396f70653230ac0aa063c9eecf0f91ea0eb5af2352bc348d06f0c00b64330402d90d414770fc13f2275fd1e91fc0da6428047d04a08e0c8849cd921e990a811ea68437f22122022c22d22b72a931a048a058369ba4ec100369d4a011241e12a30fb1e8a7cb42a04369c860100de84c1689a07f0e00feda78056d4f957a58b4a9c2061843f87b83fc6fd3954dcd0fd17739ae407be37862c5b43e42a64f02ba601fc18e57ae5a222707d 0x5b07806889d9dcece06189ea5eadacb6f94b05288a1f61d0ca442c107632080429cc8201b63c92b069f6d8e810028c2adfc9fc214ae46c1b62c91b049f0b010fd18ce8e1f6d0e810ed875804007807d0a553a00e943005ed5bf59d518d8ac2a5042015f0852941b0479ffb10424124f274b62c41b053ce976d8a81010d418670741eb07607e060fcfc402a590413f626d062c10c018fe76226600e9643049d803b191c106606326500a64240580a6210805c988b08b4d06676825dc93c8032e4cc152d5429d8ca017a843000a764304025900c1762527640a04a6a16d8ca81728cb6e43b04180184000a643405bcc0258c4c11c298c420100182e3e006506d27b1bc527430a05a0a8520805a85b642a046d807c6d92e1e882990c2010a64318040250c0c1fe43109061f250e813fd00191b0639803a58cc100eb637048a8fd019e07b97bf2642bb0dcb3280447794af009630305fa57c82a50ca01159d4be803f44d53b622d3f000cb931052ce16e4ca812be0a852180403c69819a5062a82990860122c7b62a1f24ca817ab46c00c1a37f73a959706594197e874c93b042990ca014691a300fec95043fb2e201ecb7439045f4372dd60117b17a964e32b0418a07a30060648802418e000b983204024f884e402818e100a37c0dcb85804020de8372e12010063780dcb838040117b80372e181) (cond (Nat.blt j 14) 0x10b026e429310a050864c2c1061d02bcbead8b0c6c10a8009c83f44957c94e9ea0183e0bc642931b041975621930b04187785b621a0578f2db8cac12634223404b7063a43d84803e028c18bf4792f023c064cd2cc2a43b1606096d9324ec1069a4ae4acc029d918110391ecc20ac062886065bc00fdcb6e93b05594ff48f88003882c4bd82c0b643910b0419418615ff003bc3c43e83e5ff8acc1d0c820143b062dc187c009632305ee98ca442c17ab060f4183b5fb14bc4eccba4a5612366c3b69d601dafec8a04fd7b2fe5ac1003b03cc3a9fde590c4241843b91b05b0a8432804296a372d28185b432a06d0f246c10128819b70e10eb0e356206e062a8025d8dc106e46326c063f51f42902dc1a64309f801d8c8816347a87624ec63e1216d90e8185b943a046002a14ca010a85308058dc4a99bd79590a442c1060a804790e22641fe17b2d9064173c3849cf8818267282264a976d8e81263011d818a80b50b70bf432079068e42b14d81a10e07ed5db2d90864106518291dcc47b57b73b2dba52c13ba0ac3be0fda75804a002c4187e0ae0b30bb57007861fb1cd1ab0037251416616189d9062060941a0ab5b06952d70eec7fc04707744322a946c0a006f33c527320a04456d7e9731631940b057f949cc4281002d5ec064b87fa36db64c91b040061f02a42ac2cc032d91417a376d529 0x418a8a7c932a05bfc0065805e05dd4b85a85bd0dc372e9a010dcba4804372ea20100cba66054993b02a150a0106694d88bd15fdc060ed7fd885d00ba641054144e049d0a4014c8081ca6410904025904c171f9daf42a1fcc2e8ea50cc052416d1652cca8da41aaf0bc5fc2a9390bc29d0a43432007643404400192e13e16b3a6a64c93b05e94ad818a57ef76f711ac191d0632af48cf418b70ec065014805845a52f0a942e0a4251cc980250814136406aa80250c8c1063dc183e0618037fe3c2dcd842ac18ae464064984d91a298ae46c11a90ab0b46bb2fa00594025040410b542c0b60a30608c0163064aa992ccac10a522106ac019b300db9250418b10019232ad13313800cb94105ee1dd82993e1ab17f830ed0b1060b045b0013d44d019212ab13613132e27a561535061bdedddd42953ddaa5aad7f4bc82c1a9470ec0e1650ca815ae060a8012f13413c7b50bb77f63772d061b402e50dc112106f6e2329410a041827076210804cb018a40e85ac0ba43a0bb27e003fc3b8eec28c28800730726ae7b6013b41a224af3262aa272065a53a41b57061bdee4025cc0c16a40a8730804391dcc40fb0ea3ec527410a059064c2c10018f4124129009643305d9dccdecc186900dc93504fae14a4c6c11039590a4c2c1065e1ae890a8510804012b76a7be766277b64c32b050ac29908201325)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x11ee1e606c955e41b02fc3c01829b64ca3b041824060882fc192606290187006a8818a000ca3230438cfa0ea4800854240529e16e8ca8185a932a0438b2e8c42417f1942a31b0616ea52810044ac066c9fb992a4c28164a931a051ed2802f419070690019a54a400ca9430419ae3418f60618a50a8c2c1964a30b065928c6c1b7c942a051d418d1e9e014bcca46bd2069ac1aa352d613068e5fbc1831063a59e5107e7f3575105fc281d650ca817b2467066a25e90ca8124c067ed0f4b477014b06c4f068d81a6806a814a907ec67638183272612b7fc060b91730063995917062998a8422823917f7b0932a40b0616ea4e81006dd4a41979625301a65069f549cd7b12c182f72361fb418e33c182b381a337e96734958531a706b80400dca940437299601068e419a17ab5e546c4716d55c00d1c11ad0d979258e906c17a7065f405fe736064e561174885d8c2815e1963a40b05e90197a00bed3b53848dfa9bd0ec1441961065e11ac01a41ad4ff2f900cba85041a3a069c93f036e9d6017ff00a641305c8018b600a640305eec02990cc157000cba4305e842e9d4a0153000ba750045d402ea14015a62224686f843b00ca9440402a50181061e98d8cc87d87c10f9c91cc8192b064a485d902810ba6328057b82e9c8601153af72bfa6c15ea226b7ca32a052ec36dc860101dce9b250e812b7 (cond (Nat.blt j 17) 0x106888183e0688002a5900106da4b00ca93704196c063a818b664a932a042d9082010b64218041b00068c844310b5642d019ad672008bd684dec2901aab6e706af41af557f0aa068e56e42ac7fd3990a52c41b018b1a74c93b06dd324ec136a068bc2c15acae4006bb888c02dd90c106e881ba0064b419270648c19ba0688458db853c509019f7569064d41877068b5cfd90aa46c177a1e04b84e617a4e1065b9906a42c1b74c91b04010c40c13b60873108052b73c91b0402245762231fb0ad07906ac81aea57407f07a0d6b82807d01b2d06ce85c81a189160b84e806dec5989a54293a819f0061c1d8954b2085bc19b34e00088c7e88895d41e01ab106ba55cc1f85c419d88c2e9d4e0106de459099c1e01b3806cad6b01f87c884e8067b8186e7604d2c027fc1030088019a412b4bd065952e05b401370a12829c1b001ff57136b07406ab41ae556f0757f907a5a907b1ef069ec1b28064b418755b71aa00a9402058ca502c10af00a94120418e807d4b366a0694b806807c0a207e00d9d7ec1b3100ba9450418f6067981aa00638002a58cc10651300c1927061bd6c46902ac18e54b06674b506681dfc1e41aedf24ca8107d007d86b7c943a0440db732804186f4ac4b1065f8197c067007cd6e16d036d8ca01b6c943a0401e823f1a16e90e8106391cb96c8183c1292818ec0019b1 0x1a9eca7a040069ad8ccd0db7528041be906a981a2d6f46f21802dd9041066d5a95a8c1833066cc1abb060a42802b118c029d49411274e8721a40b04036ea501066b0063527627f068a1bb4183b068b8706a859dc1a2457400a7640045066b819ac1b70a91b90aa630067fdfc8182612a00a753506a5904241074cba7409043c41a67066940069f19c889418200fa0a30ff018bc1a3b069ac1a395eb067f95b81b2d06bcc18755b75ab5a564f0e45e506bf460065431054f00150c981067f9124990193b0609c995d6a58e81eca64090460fe01798032990c1062b5afec643904bd0980032e988100ecba5040068c4eec1a2f26f5e157f5ad142e81af32f822d22e067988bd0dc19ec06fb53a01ae95bb5a13c186b6a5244948c88f14cc032ea0010fa23c5019f7ecba6490729b90ec10ed009ad5f4b5a90619c0372e98106190652e067c4509fe81aa20eb1c0253fffa990241067ec02ef2ec069fdfdc03b2068c03a4bb8bacbbdfd803b15771568cecc30e8068bc0067b419eb0b6003fea6439054d419f5001a7566bea64219041aa2001b2123f5b1067fceac2d01abb5e90bb22f06bb41b255af782d42e940b6432804187250032ea1c106d988241a290689c18a90619590ea46c1393e0457a3aa2290bf0feca880429fb2990e410040689419637bb643a90b0420ee24290006be402a591c1)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41c3a1a016c06dcdc9d6ec1ba506ef599c5c802590c010b826101aac1b7906b841be46a35206a96a500a975004188609c916d96e0a032ea50641063a1d4a506c100dba74041b406a506bad0ec1b732179036dd4e01568061918b18817c8dd019aeeca6419045c037298e01001b6f101ab706ee81bf0063fc19e3ba6c94b0538c4628064d819c5019fc1b6d00a9642041ab406edc1bed216919d86e0ed418fe5a9159f166836e99601064cdd4aa46c10d87528041881b795f10a1072631001ab200a654104029d5081070945ac2fc290066f06906b8de6b907099d070a83b5ced75a51b1063d43120085a82f828c0676068701c290ec59690266e74f4113429cc62c00ad01ae16b71af063cc18f573966d701aa9b7ca93a046a964309041a3c0c19f5109f81bf806bf42e50820112c0fa730001abd0af0e44bc160001abcb7ca94a041aa36b1067c5bcdc864c2c1068cc4f65928cac10fa4b2a94210904066b66375206fe99a4344b5791051876230e706addab469418e906e9018a906ee81f4066a069d1989c441bf966800cba7404f255de9d4842410d85218040361d501cba6439057f43843a14860100e8754041aaf6a517d0638403b2a5015f20eb06e8c1d002a05fd069ad31c1bf40b7725639201bf006ab496ad67f062a42a018e127963b75a432a043bffb290e4100a97520403b2a581 0x13ac1bb67ddbafe9b04fa806f933a06c8d2bc1a6706f8402ea1d4100ba85204f94e91ad41b6b0699d8bc1cb81f3066dc02a590c106ca81b2c67e0714ed3e6539529066b0cb478c1a3812615bc29f250e81eca7419044f42e9cca01062bd3b17ac06f24790dca73804e89385ce990a8162f4e24e1001aff06be41afb06c841e41ba95f57c1bb100cba910468c2b41b2200cba71042e04890064cd9a43cc03a990c100ea645043d57e41a29068c43627fea6419041ae701ba5a951fcca4192f062a57a98a01b2d1ae975a43b058e0f8803fb29412ff00ecb75045067f003f991416e775c943a0771ff9ac137a011e29d790ec1c75e43b0773fa9e8137600bfcca03cdad81b2a0a500db75405bfc1c6ca964219047061f16f436d4ca010a3727725065f41979068c41869752a41b04485ec9df9e896c84c0372d4a01327610a041834961a40b0402f706c89be1ab9307d065f86c8294588d941978065d819a0b74ca3b053e6a590c6415e2067e88dc4a56b04a854ad964a10b06dd3286c1068f0006bb5ac59b4bc9b5b706dfc1ae75130a45e9070f871a41700bf06ea41b7706f859ac3e85d85c41a250659c18f1060bdcac186b5bf5b2060e46b45c83cc1971065bc4b16a45126101afd127327640a052a592a442810f2068f4006ae11901b7c458d8df8b945ec2f9988c001ae96ad6690a05e5) (cond (Nat.blt j 21) 0x5ef5a857b4306622c4ee633081c3b07a4c8d10f4006df0e06fa06069c18ec186a00ebce99eed7adee41be1071cdc9c8edbfc381b85bb419bd3c1b7b101cf40075424058c1d5298ec12c1a6d06f8c03a33ac7623a24f86ea7b606ef81c707242386fc0bd301b787b85e867c06ed9af81bee06fe01ba61c1be4060b9d5258ec1069ac1bab678061941fc1ae7064fdac41a6763ca74e63b0550a586c10a10ba954807aa7d96c101cf13c81ba06b87b006fa04063f99cfa9d50e417a3975a64b04fc5aa81f0eb001ab672fea6319041b3500e841b7d7377ab06fb4010c808167006ec81c646f822c6f006ea81be2070a819ec5f574a963a059b3a58c8241063d97e17dd9cd7e4eac037473372b072d8c81e00964150402a5514106d9d43674683dcbc2a03a4a0543208056d92183ddae02ad69d49d1066980150c101005410005d698c68108751080400b01b2ea44241067d89fae9b24ec15b201c9850a30ef0db754805d4a4c6c15e0cba931904072406da819ba065d82a56f83ad4958edab01bb03ae53700db52e4ce50e8e06cdc1b3923706fec1be91f9070cdaf41b770ba75480479c7881974060917b80258c441067b4253813e13f4a806db47b9aa52e403613364375a685ba64a05a855d57896e006fe067981a6e069b18d93c81cab09bf1ae07c40069ac2e990e011c1b32101e43f6dd601 0x495680c9c1cc818200ba6428041c3b0c006ee81d3d62e6379642109041c39085421805d69086817fb0688428e176e92812e5ba4c32b041aa5001bb27643bf0af3e012c268ecba639058c0053c3bc06fe81d3506372e722121102c6593a4ec153d57c06eec1bb906db0010840c1067d89c41d393b65ae2703bf52b06d849d8182200f901c217f77f97e7070bdaf58a59b8752a116d4600ea932041b7f00a9631046001c2854a963a05a071cc05346683ea06ec89ac03be7f36237f16b70676d8f18fea6309041c2406de5998007e06dd81bb9014c1de8eec1a01bba7bc06f981a347226f6501d2b06ba81ae406b8a16dd0e816b17e1441baf269d7992c10c1c3067167006ab01bb20dc753805e0b96e747001dd81ae66ae6f20c1b736e625d752a61b041bb7014a81c6200ea975059b84063fd9b432a50e0142946d0b400eec1b7b72d241ba7070fc1c6306ec41ab906aec1ae17e506fb41c7f73326772b06f946e88d8192b66966a20ea0ea4306db9eb59b032a5d60166a00ee7fa984241ea7f64b054ae98681cbea75a042cc03b477046966406399cc02c837b001da41b7b4ff3b306ae5a841ba906ac5ef41be5071ddcac8fdc8c1bbd7ad070f41f18a06c88b93c0192323666176f66246866306395cbc2c436d50e017ae00ea0ec41b794fd7bb06f8c1c7572923d72106eedeadb8dbbc19bf))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x5cddce819e2067f9d2e94e8174ba63a04029840c10668d8c6a42c106ea1cedb85d4ee86c1001c604647fa070916c1ed84941c2e070c136a4072d120dcb728050cd8b128c1adcc0f07384032e9c010dcba780402e9d48100ba722059d525fd17b5ec4e542c2e2cbafe9b050b363f2de81ecba91907b2ea4e4106b0fd852805781aa99e021504201083c01b3d47c0fe01f88906552a410a07b2e9064101fa4032e9d412bd01fa50cd5fc021d49817e00fa581c6e066a084c3cdc9c9510068b9dc07199cd8854a9906817a92bd7bb7a10dba52804aadf811dc38d5f98f59c8acd9c03729ca0172a641a0400719df8d0b512c1a290668429d9060176a2cc075bc3d01c680ed34e0ca641804032a590106681bfdb84fc1b99ef1ed8ad9de84ec3b81a32099806d57a97c400ea093d818a53f556606ec0790006fa15d01c325f006e9453f52ab1ee565ca7e43b07b29d0e4106ebcfc98cd89caa0abb29f8cac1060e41b78015c92b0fc01bab001c3d7b97751c019504410875418041d640e9070f43882e99060100ba96405eb4617c0bb75a641a04a9c9cc1cac071e81ce4060c1db9ad419722746ba22a7360bb061e15b1298fa81ba5001beb7b307394ff439508deada63e3e316d6b90758802a195017ae07388aa1e99db02e950a015cf9cc075901bfd0db7518042d8899fc818740bb06df41be6 0x404e3061e4d21ee07068e4c268001b66065a01cae065c9d6ea4e8175ba43a041b3406fb0cba4c6902c10763108040061cd2f0021d4d017b1068c90a2d93286c106ffc1bfb00961030658a842c1069bc19a7660012e0372dce014a773b642a0436d90a0163c069ad8f41bfd754b61b040072bd3cc1b61542a91b041906b47b01c7e06bf804b10619c1c4cf41f41829077d9a8004b0071f8186606d171071f12d81fdbc1db01d2007e4a007694183a32c0651ea64a06277d245847adb981b3413d6eb3ed0093103041e2a073edbf8361c820187dba4a072e90c641cba4219048894e90828106eb821d4c2014f0012a01c76060f81cf84ae0760776e8065060c9d1e20dba548059774078401941d01a51dcc8c5a1d8d99478df9c3b614a016633402a58581067954aa4428177906fa13ac1ba81ca52a431a040290c8813b10dba328054a8c4281ba3c91b040060a01bc1c44fc1c6a4b537acba930904936b2c19ee93246c1001aff06bf5ad8b6b70a8001c68060c01c3c076ccff4480182406b00a95220436e94e0147e1b2ba6c31b06e9b246c106ee8ecc0299088153a642a0436e90a017684ba37952a430a06e9324ec136206bcc1bbd529310a040060941db2542a61b058972e984241072e41a21011b0182212d070e0a43c071c1e901b7606ae0187212775ba64a05cae98681072d81b6e) (cond (Nat.blt j 25) 0x1942a10b05b900527073b41ce9062f43941dc3d03a418b14f76e526318aa03e01875cba6419049e08f41a7c06af81aa446c070d1feced81bac071c019b6ba6c43b06ea7106c13287620a100a6322051b01c670a30a40a5001874522073c018b80722600707ef06c0ef00ba73204dd81d7d4f1062acdf42fcc068dc92f86a7068ec1af7070ac1b29064c5dc437702e67e5068fc20667f66a8069ddaa4be405204f0070062a8df1f881841bf8063a00061c53fd9ac2f41bc3b0384706c9d4d81ba1374075ec1af5064bc1c29068bc02a58541073a01af84ee062a0de827e0159d0e846ecda81cb83b47e10018b3087531805fc4c5504281069c4bcc0061b13e93e42e01a839c2f1caea468106c854c01b7b36e075d41aef064a41c234e90628cdd5eedd6e98e8100e9435042c818bf518064fc1a350637bb3f8001db04f60739018ac074e9ad0019480410f87528048c01908c8189f842c81a2400b97220538c1b3f072fcb075e47b8183f4419a329291cae4c68106ab0192e1c1a70729431a04abc1b2772b941a0427fa2c033172ba31a041aa6070925068c2c1018e0193c009431305298196f0628c04ea4e906cd81cb64ba065e81bb075ba94a041b6d06dac02a4c4417231c1afa063a023e97ac06ef01be42f50139d2dc19770a57b84deec1c7a1ea736fea310906a58c42410648dcad8c681 0x5d814073a8183a067d41ce80b5063bcf85e90ad4196f07ac0361c8601078d41e690dba518049f42df2e990a411f016b433071e87b41bf443517051a420a040560063d81e3107994f12e530073941835067c01ce30b0063a8ef01cb1060b4196e16a20613127a09e85dfc5701ceb00e12d0af06bc54a98c681cba630904053c52c0ac06398ee01e317723a127306dc00062b54ec18f153a284a54ac1cac060a019691650738018300ab3b0076dc18e53b706cc41c6506d8c196b7fd7ab073a9ffc277d77c6a56fb43c06dfc0065a1d9cc8c18720f0014e54e018ef127529201caa06098196716c072f8182e067a41cbc07adc0258c5411ee4a1cb6310905ec01c67754b63b05d6d8ca81363064dc182077627107391fe0187500643170518c2bc21eb070f8cb005330a3062f548c4902e42c40532063a048148828818bc3ae0f0074d84841da2772069885064f01960075f9ffc182006b981aaa070e01e41822071e019e40ea0da0a1069b8182753f7ad082b005310639d484193f7ff070dc28418bb3ad1b1070ec1869683b00074b018e66b400ba911041cfb06b06fd5ea9ea43ac1824014b81cfc063903f5db9fa81d7e0fc4fe07e062e0ea81e2307f26c07c7fb21d4ae86c123d268752b91b041ba406e881c72064b9d6e50a81262752910b043614820127a061dc1c6b06dd41cf5061224)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x419e100c57b48e24193a146b81de6064c83d0192e42117016507a9c1d70115a4eec1cbe066f01bac4a1477073e4188afae9b0cac166d22e0d87518041883d86c0024f578341d6d07a901d265ef068bc1d24064bc5b4589f803c41c37073f88bcaec1cab067941b23600064d95dce57f064b81d25061d54d8307a8c1d6c095941c3606c992841cb006688186b061901d2f015d8d2c3bc19293fc070dc19ef3b6074a01ba70642b900357530a079cc1d235ec068b002a58d410618c1cfc562067b41d263e206ecc197f0737782e8002573066a000c93b0006087b40141ebe00656f069880155b81a6300456d069a000c192b0087522040573064a458558c1e68062073e01868241d3f0b3073c87060e4221ed060678c1cfc3b806ea4197506976e2be015c81dac064a06061160562073dc1867202c81cf1074f8025909412bba962109041ceb00652110419ab7b075b932a04056d0648dc13b53d065dc197b076bc183a072f80074c95b01d6806489b06be81c7e13a53c073c4186108bb41d38067f01afe3bd071e02b41cf9060c14b41ca65ac0768018392b07a77ae015ac1921684e54ec2ec18f53e713a07aa8c076b451061deb03071d41b7306bb5cadd6e8ca810739c19ae015a41d2b063fca137539078f81ee0076ac021d518113707a9c02108501008541304015084017a63aa06dec1967 0x1013074fc1a2f0033819b600307ad40201f2a001de80bb74200a1c1de5301f65078b81b4206c073e01dbf2f037c075b01aa606f901900189077982e5b077901942d41dba06ca419819b12c1e2d07d902f418a71e5071a41a7907837237b076d89a0a0060b20050ac00407ae800c1eeb0030ab0030a900206790007a1819ed0019a80b64ae722002cc1e41dbc0af441ebb0a70bb3b33ad3bf076d8195a071ac2a02002fcdf400e30bd465002f12f400b80bb7fa002f6dfb29281002d88f400b675dba4a0406240b34670188c2c8b90062a43e002d4ff8062852a017fd1c405fe06ad405fd53f002ae152a4ec1002c57ea16e90a81002bd7e018bc002b97dd6d800ad5f6435002b17d578c00ab5f45aa002aa169d8a81002a19e400a766800290182e002950b800a47f60028e1690ca81002857952d805ed06bb805ec06bdc007a962a41b040078962a31b0405bf06cd000704e7001d139c006e526001cbaa588641001afe5908641001a4afc05e2072840067073980064cd6bc05e01a0016fd6bc0065d14e00065cc18b2001972134016ecdc80075f10940075fc036ea581001d7d338001d7c00dba9104006df99c00064950a005a942f016272001d78538016a802ea0c81016b0032d8d410107bd0186310175f7016008532104007688182000a57c4c1d2a5f3068cc60892ef074901d2056a) (cond (Nat.blt j 29) 0x4010b00c43230400c1f043eb004181d630040770ba0053cfac01c3c001c1ac39401c1ae600707ec80241d0eba9c43b0401c1c8c2700062c1c4cec014a063b80141b83a9dba5a0400c3b40083b80141adf066061072ac1e6f087e41cf706de42d15a8011e060083f41caa079b82fc28c1f260e906a881b81fe3065995a41e02d41d22003741ca9079b42f81d41ff40759c2c82e81ec1cf5078d03e01aa107ffea4219042bc183c069881de20a017900191d6c2a41fee074a41b63566083a41e6b0730780bc0b00f6073cc2d02b81a7f073dc1de1060ec1fc5e000656418c199a0600a8074d01f6f0e907e8d72273b84f432c0a91c2f402990c010dba438047c8477a0db8c2943843807cc1bb80b4eda91090400623b1175073c01bf006f983c81d00061781ce10719c2a4ec03c1bf407418140a2074b81f6907df513b23260a30b60be4e40740a62ff0a46a80ee2280660b35a2076069cbae96b04b076ec2de90b246c1ecaf96b0419080688c507a8c196507cc763b2de816e7ed7f96b04197b079c5d36d8e8101665407b0749c1f488418e1d2a4ec11e4182cf5fb29281065a470132962fc07967e0a9cbaf96b041e47f5f0af0feb7580418dcf835d0ca01064ef5fae92811be0fed758042b0196300d2c9101cfe070f81cb406f069e01ba0072a83842fc18c1882064b01801a50fd67419a0 0x10020c3980101ceb)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 2 4 7 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v583]
      cases h 6 9 12 <;> cases h 2 4 7 <;> decide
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
