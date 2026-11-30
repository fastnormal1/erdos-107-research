import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,true)],[(1692,false),(1128,false)],[(1692,false)],[(1690,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x17802e5d9410070b800a97650400ef00d87650400ed0e600987650400eb0e400987630400bf00b87560400bd00b87540400bb00b87520400bc00987570400ba009875504012000c96570400fe00c96550400fc00c96530401002e595010000001bc100b965204007b00a965604007900a96540400f600b76540400f400a76540400f200a76520400f000976500400ee00876500401002a611010000000fc100a984204007700b874404007500b8742040076009874504007400987430400ba00c96470400b800c96450400b600c96430406802a5918101800a964404006f008764704006d00876430400b100765460400af00765440400ad0076542040780261cd410029003258dc10028803258d410028003258cc100400a963604000000ef0402a58d01018008763704058021d8d410140087633040078007653604007600765340400740076532040000009f0402e1c88100000007c1009872504006700c962504010021d89c100000003c10087623040065007652604006300765240400610076522040680325854101800c961304078030c84c101c009321304068018c84c1018006321104058014c8541014005321304048014c8441010004321504038010c84c100400c960704000000df04032580c10040076506040000002f0401d9408100000023c1003210304000000bf0400002bc1 (cond (Nat.blt j 2) 0x113a0a975480401fe0b875480401710b965480401eb0a965480402680b765480402660a765480401e50da96380401e30ba96380401f00b875380401bf0a9653804023c0a765380401ea0b8743804013d0b964380401b70a9643804023407654380402380edb7280401e00eb87280401af0da96280401ad0ba96280401ba0b875280401a90a965280402260d765280402240b765280402220a765280401b00b874280401230b9642804017d0a964280401fa07654280400e00b973280401a60b873280400f90b963280401730a963280401f0076532804016f0a9651804017c0b8741804016b0a964180401e807654180401760b873180401650a963180401e207653180401700b8721804013f0a962180401bc076521804013b0a965080401b80b765080401b607654080401b407653080401b207652080401b00765108040186cc03fb71410041b100fedc30401b0000005f0403b72d41006b403b6e981006ac03b6e90101d00fca950406c0372a541002dc036a6081002d4032a60010019402ea5d01004a403ae1d010049c02ea1cc10049402ea1c410049803661cc10049003261d41005a803f25941005a003725841001c0598032e5881001b8590032e5801003a0588032a588100398580032a58010039002ea590100300ca862040344e80326184100b06200b98650402c4d80325d841009 0x1339c98740904037ffc9640904033c335987640904023aca95409040379c9654090401f43a1fedc309040375fc96309040266c986309040330329987630904036fc96530904022cca943090403239874309040369c96430904023a9864309040365c9652090402369865209040361c9642090401bc369fedc109040367fed910904033bfc9610904022cc9861090402f62ef98761090401f4ca95109040333c96510904022498651090401eacb941090401ecca9410904032bc9641090401fc98641090401e2cb931090401e4ca93109040323c9631090402b998721090402ffc9621090401f09862109040323fc32109040321ca321090402ffc9321090402fdc8321090402fb98321090402f9c7321090402f7f6321090402f5c6321090402f3f5321090402f1c5321090402ef95321090402ed65321090402ebf4321090402e9c4321090402e764321090402e554321090402e60edba780401350dcba7804026c0feb87804026a2e00edb87804026812f0dcb8780401bb2bc0edb9680402350eda9680402b80edba580402b60edb75804023e0eb87580402b20edb65804022b0da96580402290ba96580402a60ed76580402a40eb76580402a20db76580402a00ea76580402a40edba480402a20edb7480400f10dcb7480402280eb874804027c0edb6480401f50da96480401f30ba9648040)) (cond (Nat.blt j 4) 0x4047246b9876419040370ca9541904046798754190404adc9654190403284b5fedc319040461c9873190404a7fc96319040378c98631904046243b9876319040439987531904047fc965319040370986531904033aca94319040479c96431904036a98643190402f247ffedc21904042bc987219040471fc96219040362c98621904042c42598762190401b9cb852190404219875219040467c965219040320cb94219040322ca942190403f9987421904043fc96421904033098642190404632b8edc3219040461ed9321904043ffc9321904043d2f0cb9321904043b2f2ca93219040439c9732190404373e79873219040435fc6321904043342bc9632190404312fc986321904042ffc5321904042dc95321904042b9853219040429a7532190404279753219040425f653219040423c65321904042196532190403ffed432190403fdfc432190403fbcb432190403f9ca432190403f7c9432190403f598432190403f3c7432190403f197432190403eff6432190403edc6432190403eb96432190403e986432190403e7f5432190403e5c5432190403e395432190403e185432190403bf75432190403bd65432190402303bdfedc6090402a6fc9760904036eca8760904036c365c9876090402283b5fedc5090403b3fed950904033fc9875090403a5fc965090402203adfedc409040 (cond (Nat.blt j 5) 0x57b7fb65da41016817affb61da41015f95dff261da410179ffb6a5641010e1797fb7196410178ffb65964101787fb6a5241010c96fffb719241016f7fb659241016c50a7fb25924101293f25d9241015b32a1d9241015a958f261d9241010996cffb715241016c7fb655241014f7261d52410168ff2595241011d326195241016a7fb6a4e4100fe969ffb718e4101697fb658e41015e4fc7fb258e41011b3f25d8e41014d32a1d8e41014c94af261d8e4100fb95effb714e41015e7fb694e41015dffb654e410148f261d4e41015cffb594e410159ff2594e41010e326194e4100f815b7fb710e41015affb650e41013df261d0e410159ffb590e4100ee3b7190e41014e7f2590e4100a972e190e41010a3e6190e410109b26190e41013c13a661d90e4100fbb2a550e410139661d50e4100fb329950e41014a725950e4100fea61950e41013912f7261d8a4100e814b7fb714a41012e7261d4a4100df14a7fb710a410149ffb690a41012cf261d0a41012c661d50a41013df25950a4100dc93fffb70ca4100dc13f7fb718641013effb65864100f93f25d8641012b32a1d8641012a928f261d864100d993cffb714641013c7fb654641011f7261d4641013b7fb59464101387f259464100ecb2619464100ce939ffb71064101397fb650641011c7261d0641012dff259064100ea326190641 0x1965c41b0406f6963c41b0406f4962c41b0405b9862c41b0406f8532c41b0406f6432c41b0406ec965c31b0406ea964c31b0405af864c31b0406e6962c31b0405ab862c31b0406e2962c21b040675a4b871a04066484a961a04066242a961a0406606e232a961a0406e0832961b0406be532961b0406bc432961b04066a872951b0405a3862951b0406b6832951b04066b664876941b040662872941b04057b862941b0406ae832941b0406ac532941b04066163a876931b040638872931b040571862931b0406a4832931b0406a2328651a0406a0328541a04067e532761b04067c432761b040677427651a040675678327651a040676327641a040674327541a040672432651b040670532641b04066e326421a040664961c60b04066a321c60b040660965c50b040666321c50b0405f4987c40b04063a963c40b040660321c40b040636965c30b040634964c30b040632963c30b040630962c30b04062e961c30b04062c965c10b0404f1865c10b040628964c10b0404ed864c10b040624963c10b040622962c10b040628321960b0404f1869320a040624321760b040622321750b0405fd327650a0405fb217650a0405fc321650b0405fa321640b0405f8321540b0405f6321410b040091c405eb4685f5fedc9690404b04665f3fedc8690405f1feda8690404b04625effedc7690404b8))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101f9a61f18ec100182c964c63b0407e2987c53b040060a259714ec1001826964c53b0406eb864c53b0407ba987c43b0407bf876c43b0407fe965c43b0407fc964c43b0406e1864c43b0407f896c543a0406bfa4b983a0407a9a4b873a0406fca7b963a0406faa5b963a0406f8a4b963a0407ab876a93b0407a9876a43b0406b784a973a04076c87a963a04076a85a963a04076884a963a04076674a963a04076454a963a040774875963b040772874963b040770874953b0406a9864953b04077376c876943b04076a875943b0406a3865943b040766879543a04067f869543a0404f6b86dc2b0401be54dc92a04073e987c52b0407a4965c42b04073a987c32b0404eeb86c32b04073d876c32b04077c965c32b040661865c32b040778964c32b04063d864c32b04077496c532a04077296c432a040725a4b872a040678a7b962a040676a5b962a040674a4b962a0406ee87a962a0406ec85a962a0406ea84a962a0406fa875962b0406f8874962b0406f6874952b0406fb6f4876942b0406f2875942b0406f76f0876932b0406ee875932b040627865932b0406ea874932b040623864932b0406e6879432a0405ff869432a04072f437652a0406e7876dc1b04072e932dc1b04072c932c61b04072a732c61b040728432c61b0406fe965c51b0406fc962c51b040722432c51b0406f8 (cond (Nat.blt j 8) 0x1001966ed9fc4b04006593b63f12c1001962ed6fc4b040064db25bf12c101ec4193eedcf64b0407af064f3b73d52c100193aed9f54b040064bb25bd52c1019e2e1b712c10018e9876dc4b040678b95dc4b040672b85dc4b0400638e1db652c1019bae1b612c100cd61f72928100cd19aae372528100ccaa372528100cc21f72528100cd2eb71d28100cca1771d28101982e3719281018fae3659281018f2e37152810018a6987c94b0400629261f192c10018a2987c54b040063a2597152c100187ba7b874a040061e696e1d28101fb2a2e5928101faa9ee5928101fa296e5928101f99d6e59281001879876a94b0407a785a974a040060f21ea5928100183a85a964a040061aa1d6592c10018baedafc3b040062e3b67f0ec10018b6ed8fc3b040062d3b5bf0ec10018a8c96fc3b040723062c3b73d8ec101c8418aeedcf53b0400628b25bd4ec101bf418aaedcf43b040061fb25bd0ec1017a2e1b70ec1001839876dc3b0405e8b95dc3b0405e2b85dc3b0405e4b94dc3b0405beb84dc3b0405bcb84d93b0402a4badc93a0402a2a8dc93a0402a086dc93a04027ea5dc93a04027c54dc93a0402a0a8dc73a04027ea5dc73a04027ca4dc73a04027a54dc73a0405a8b8dc53a0405a6b8dc43a0407f0987c93b040060da59724ec1001834964c93b0406f9864c93b040060c259320ec1 0x10098653040250c8c1c54320904a929ee50e810609018687245a6325410a04000c954305db71528113fa7b954a069ee10e811b56602770764328040435621c30b042a1c860108087dc62a04dd43b61d2010a7210804bcd0854c2c10a7421804000763240419e3066c0a94452c00ce8c9218b706c15745366e0865dc3b061b714e81066b018320763208054cb042c100ef1cc59be5b714e8101a855b45d0cc821884201521c30b05cae5b714a812a14a4009a89d15fc19be0019fcedafc9b040067ebb6be62c10019f8edfc98a040422badc98a0400649eeb6a628100ffaeb725e8100ff2a3725e810019eeed9fc6b040067b3b63f1ac10019eaed7fc6b040062cf65ff1ac100197b065d261ff1ac10019e4ed8f96b0400678ea3b6da810019e1a7edb6a040065cea1f71ac1001971065aa61f71ac100196fa87d96b040064d1beae36a5a81001932b7da96a040064c0196987da96a040066cbb67f16c10019b0ed8fc5b040066bbb5bf16c10019a2c96fc5b0407fd066abb73d96c10019a8edfc95a0400669bb7f216810019a4edf985a040064c261f716c101b8ae1b716c100ea9b82e372568101afae36a568100eb2eb71d68100ea9aeae371d68101ae2e371968101adae365968100196dbad765a040063fa61f256c10018fc987c65b040061b2a2e5968100186aa7b965a040063921ea59681)) (cond (Nat.blt j 10) 0x5ae42a18ca01081c95f058418f86bc016f55bddbdd858f41d8c4201417630a0509d8c281061b3260c42410ea4108043a908201feb86390692e0c68136aa4b862a07ae3f0ec13366697bd06d0019a95a6060f1a0659d700876400535ca9168cc815f46066e096b107a0fea7480418ea6743a30647be6a0063054210806996e4ec10ea6548056ec04e63c026194411700ea865804181e0138c19a02b456b2d5d55ec380c76727c064f8e3d057d21cdd9cd88d1e00324c8c13370a86508041d908601542c31b0418b5008654306197712c16cd012f01979008643504bc1a8418bb0086531041a2c6760098643055ad5c42d83726160173c0086433049c0193200ba87406ea190e41009864504182400ba7650619370ec122b2252270ed8628043b61960106ea7b854a04d7a3665a74b93b06992e4ec10074326041d084201639c954219043a990a01061fc03aa190156aeafc98a041d50c2010fea758069d6e12c100cd8ce85854932b0418b60762108041877215430a055880064f0cd81869061b55065b019a13340098625040260c8410086326041a22009872104025cc8410098623040258c8413bb37f0645b8064cc3b6182010ed8648069fb61a816d188cc03a9cca010ea752804cb03a9d0a013473311e9a76b94b069d6e52c1076420804f075432804a8d4c078418643325508241001929 (cond (Nat.blt j 11) 0x45060d46008a4dc53a0419a10a43208055e4c9d44281564875dc1b041830000148404106290183a87dc53a053f0197b001a6d069bc03254cc176500c653704197e7fa6ea2259770ec1875dc3b05b427531a057e52c9521090485d4c28187d952a044ec07eb6b752c00c63130509d8c681315a85ac4e0d0018aa0698d69019ef0bfba8dc6b0418e5705ac036ea041a86dc5b041a3e72a1b70ec1008653605c95f8dbfdabc02614c414275233bd46d134066b019a2066b939e54b0c2c1951c30b04700eda420440a42108054fc5804b61f714a8100fa693654a8113b5e51800fea418043fa90a0146f3e587d951a044dd786a3b65a81001a30571066f02b003ae9cc1062c003a9d1010ea7408043a9d06010ec0ea7438041cc19a5ba7dc6b0403fae9010eda7480418ab061ddb5802ea18c1102c853693f16f86ee748632a06a1ae4ec1001a24068d419b463577f4ac0ea87480418ac23b73faa18e41ea8f96b07aa3f1ac100eb8650402950c8132c32600f96330403f19541c97543905bb0bb403f18dc10a8754805d618ca816ed5a9064a5e97fad94e41427530a0573a2a4b652a04dbdaa9fd81d4842010019f30ea864804700c6543042a19520117607b62147824bda92e18e812806295a316847a063fc2b1b8e9f714e810019ec00c65470403190cc172100c5437043a90ca012f62ee 0x419829d482010ed875807250842414ab00192f06ba18a41a741640a7064dc196b0e21f122c06b982a001d908810a506db8e00da847043b6902010eda428043b690e010ed8428051b8fc0fa81b3c7b3342f692d8ca8106bf4be46e2db714e810659530a9503a03a46061dddd51800194c981a4b520a043addfc18bf07300b75200418e20adb7d932a04ca8046d1ff0688039ca1e14f172c1c19ec7b27b01bd78187822f242ac0064841aba5fb069984d81e41929064f42d078c7f81e81ec1ab84002a1088146ba4dc52a04a067f560e4612a80290c9013e50627a808632080451bc4ec727b65dc3b0419e67ac7aa1b7a4d953a041871228962dc1b0428c006a063946e692e54a81849532a041835334001b3676442f06e85dc019ee0641cdd41fde802a8b9c02950881547632a042d42d82e818ae062c8bee9364ca81001b32068dc49c2946d01b6406aad7b01a818fa21d810ac0259494106df1dac19e97c02594d4136f07977a0a42e11a000a54260429484201062a018a4062b0bd401d8848187d932a045e40063ac1a3012007e1ad06cf41aa45e50630649c1901941b64067cc19e9748652a042a1d4a010a87438045e11cd300965330419b13c1a14a9cf4186900965130494c676c87d953a05acc3b659201965dc1b04183917e17d0a7320805db0e94006694e8801d8c801158cb042c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10fa00fc635044d09f8ec88ec3800066a81aef0e3641b636a41bf12206798a9c48c036a18c177973d6f316f7f75343c2a1082012803b6194127a1651c1f44a17a83dc19297797bd00531030693594e81a7d653a043a429cc42010e97af0a873280401660a400db65305185bb10ac1a6a060b8006b902e14a86d04c89848f8e6e106ce19e43dc19bb27c2a206cd88bc31204ea4e41640a256e4ae4664607a9060a50a82908e41f81a690ed984804182e060b0aac2e806bf06cd99dc1ae21b20f5066e401d084c10f27be7ac4e10720ab0001084101427510a056f018fb00d85bb81868680065ec197766106cc19c41abc1ac0ef065fc9d03c03c41ab600dba91048e402a1d1816f90dc983804372612011b723a0650a8742804894029d09010a7420805406fa41a6e0a844884a96542090419f515100a74340418665b91818f00ed8738050c9442c17f20ab00196b0e40e546639e85094c4281063f03261f7152815c5d5dcc0215f43f418f60001950801068980190c9c10688dbc41a2d062c5e84ff86a8150c4201063d9ada1d7712c10ed872805ca18c6815760f6063bc0064d829d0ca01062a5d2194e811a906291ba87c019fe001af4062b5eac025948c1475005420305ed402550901067ead9370ec1009654704032551416e30628c18ab17c0a743080696d90a81a75b64b061d370ec1 (cond (Nat.blt j 14) 0x1067e49994072b019e70b30a8432806610c4241142a194a011b80fe77a066902950c6011a96e192812ae009802a19060117c06cbcca40219514106aa41a3d289f05071b82a1886010b86318061b714a8143127f0669019b256706ac01ae427e2a606490032406df9afc1b7c06ca8197d065ec02194941a7b862a04025949c153706ba89c84ac4a81aac0095320041927279063fd9805809b0006eb01c7b06ddc4149c8182e06498a06ae12f7254c4241005c0e06fac1a7e069901a321a817f2fd30015084c1006421104182a18183006c06d26d081f81bc18b4627074065801c01c418620fb001b746b506dc92d92e01bee061ac1aa57f1273072063e64c70c2c1642c30b057ba1f71928107700bd81983c099d7e8193b5a0865dc1b05f80192c56126ea76dc3b041a7f082ac3e09c09bc3e8183f47c013fc6c42dd1ec5fc183e26a001c621344fe1b00b647a17e060f499c9a47f4006dadab01af77626c18441fc7f8081a2617c1622f17a8067b86bd7d44cc076f0096545046c8182601de41af40e85f06f1062dc1b686a9668390d90e81977065ec29d8ca01069e04f9bf819b617837f73a0c0066b419b106bb1827013f06d99a9c1b7706bc997311e21261251419b55c1af677759c0e60a037e5ee0a54328045ac5b418ba6f60d99cb433429437065a81978069d818f20fe2394bf060981966 0x6ebb66281fc64219043fae960133bebfd98a04006e9c1a320a853280429d4ca010c19687a20e97aa6f90ef2210bf421760b05399ddc1a270b216c1ef0600699d0c0072872a06ef41ba30ea068d01bc9cc3ac9c4c9c1a20069983720ca0100c843105eb9b323201b245350096435041a23068841aeb43246a0b0854963b04c85dc63a04193b00c760305aad485d82c185dc32a049001a2b0f77b9071a019f35b210d0d0b109819a15b82e8062acf125758642a05ef1b27f002a0a001c65067c16bc1c6776a062f19508424127a2e40a85418043b6152015b22bf1550a8521805585dc62a056b07b84e951d886814672b8065a80062d4196f6ae138065a47b05e80070f419e85a7070fdd881ce5066f029d50a0129ec43e432719084241065b01c45f82dc00076420041ae40b50f406591a9d0870c2c1217640a061f710a812b00019f877e06b80fe41dc4065887421630b042950860101ba41ae74f806794781d5258ec11c1922c97f63b05ad81abf01b981c2f06298193c061e94858c2c10a75218055e46edd524cac11260dc975805cd806e106cf08b01bae15bb5fadd94192732a0a42e006c859881afd06b8418a5068cff25442410b8fc95309051b97f13ca92e0ca810a36371756b5066f81abc4270019f76bd06ce05f403aa1d0107e06cc41f489cad419890a86428041801fcae8ae01a2d)) (cond (Nat.blt j 16) 0x101eb45c4190197d065ec196d5aa2281e6532610b0498c63a937287dc65a0419e3732532c60b0610a586c184dc53a046d807a7c97f65b041a360dc974805d0a586c10018a31621681f26fa089e90a81823065cc1e8012d06288d065895fc7f46ec8e5509d86c10a85428042a550a01c9854390457ecfc6320904ed8eb03b6616013ed3a31553658e8101e994de55318ec106dccf983b550a0152554dc63a05980186f01fb8183c06dd07b46e44acab89062e088909cc4281068f40060b8025d900106f0609419f5064cc5d02950c201241a4236f06fc5fa84c5fc84dc9a5f1b52aa0002e951012fb1899c5d84684d401d90081178726067e419e30a54208052fc6c4076f1730dc8758045c11063f0bb16e4000653210418418280a754080429d50601076546210a04019500c1006541304019508417276fb0689018f0067c019b80a74108047e8cc07a09d85c8ca52cad8f706c1748631a0407fa06eecaac029d500120cf81a7d46646c0aa6dfc419e1062c54b8cdc18ff33c1607e73340086320043754832b049d418e90639c28c48c3324001b221620c580694187c5bb661004bdfe44c04b84a81a230018bc527641a044fd8e84f4187901fc81bb32a306edc3dc2a1d02010fc06abd0f85801a7542a74c210a0418acba4dc2b047b325d08641742c61b06eb65d281060a9ce8daeeb719281 (cond (Nat.blt j 17) 0x1002f061b60c9d0d6aa0a854080419a40e40018293819a36aa2e00c5a058a5d508641102ec00648c187b0a72b30a8065ac4900060981a2877d0a2064880060941d6e065a54527631a055061e1d0a4c6c107f001824060882dc1bb206fa0dac037260010b2074c018d33fe00ed984042101ca3061b818fa6491f813f068908001dbe26800a53240515a137d066c807fd071f81d2c006521304197667d6a72b31e30eeb7dc64a0471f3a5b743a0419fec97f64b044e1d4a586c1067901aa80a53208050c9842c101fd41d24626874c93b07f25d0e41064dc4c9098c4281752931b07f24c424101fc42901b7f1f540c9c029509012371018ba0c5b419f4642c31b04794192d1f1001ca106390183a101d7f15d8461e40e21dadc9001ca000c6423045a418e2060e0031d84c1075f21d318ec173d852961b046fc2f43b614a01067a80310c94185dc43a051ec07e900dc72404193800c72130400087541040361d14100d85410401d508c133b5ff874dc2b041d7200c9213041930005ecac01b390710e70a75438041c819ee1b00ff197a41d21065e01bd518c82810ae0648443b4362088065841a7f17e1a400cb09b59859bca81aee4cb042c1063d41a615243a22e800192e063e18d4526b01ed45e03721d201182a57861d718ec17ff0cddceb8192b063d58c95098c6c1267005234654c32b0418a4 0x147e370065852d0d84029d89014610b8754dc2b045fc65439041a36badc65a0697718e8120006f9d2805bad975a06ebb5d6814a00feba480459800eba548042e94ca01160a5d963a051d40073a0ee11b018e50ee0ef0f00f4062ed298cceeb66168154a763a042e950a01001ba30ba4328041cbd2290738cecc1bba467061d118418e0005432404150c820137e2f20c1a7e064f818b4077e588ddd41c60272732c60b057c0006df81cb9225072fcebc1bb6463061c10f418bc065911f4ca87b50a9d868143a761a041a220eba428049b48d293658e81131a4dc63a07f18c424146500183d060fc5f41c2506fbc1be34e8072e0ea13984c81d3006e841d350fe0ee0ea070c42ece990f01ca80eda548042915ad5d41cfd06df01c2206fb03c5b2212ab490e508910611479c2e150e0100a5434041a3a7b152f06bb83b614e010640688418c0073b419b6069b886b92ef1215258ac10a80b7384fc197f06f06badbe951d8c281279064b81ae21626332b10ab2ae12c134002d83a04c81d7e067d4ab07a84065f56981901aa9742c30b046c54a614a4c6c106e00f33f06be9fe42f81abe100066bdcd819715a23840b20e412e00642030419f006be1fe4a9c2f01abc1e5873dc1b040271067b98ac99caa4b94018c80c10ad7f66f006ae40077ac9d4f6ab7d89c19ec26f57d066f0196c6797313ac))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1006543206597712c11e7068f4af81bb306bcc2941d50c60106690d077fc197a3b0070a01d3f2ab065f138df00db863041b6b341dfc07590b9d8e29ed90a812ea2eb078f83b69ca016084682ee217430a041cfa2234a90ea721805cb1dda9fb65a81fc4210904196d965fc4b061f650a814f22e7001d3b42b4a7329069902f4cb819262b04bd001bf506fe4197970029d91015e9077cc196e3a406ff124b607999ab41966074cc9fc19704b71ba069f94cd36a30096433057881d38295a01daa065fd340036d9541073e01cbc2ed00c5303041bbd06a841a7f32806cbc02550dc14302b8964dc3b051dc1a650eb642804036e5441eb6fc5b053e41beab8ed96a04000a7544043b69d601007543304196fa74dc3b04193c069812b5c8cad8590219086011bf001be4a7b864a04036e19415b70728a9ed952812e606bfc1a3b06189bf80219008108642080550b0c2c15a3a7dc54a069ee102810eda708040073fcfbc7901d7c071b01c36070a94bd4b45e41a01bf64a30669098c9a4bcc1bfc7fb71808ded4ac1924069d05ec006ef41cf8264073f8fb81bf54a2062bd1f018fb0668c01d50dc17f71222e50042102041a610ba410805ab4029504810640c5a5d763a054850001975063add53186c16394f7071d8e765625001bb5073c08f01cf63e606fb51e818a7474063ccaf81a3b6a8060 (cond (Nat.blt j 20) 0x1069ecbe8206e851f1a812e53ad2f0000c310504290183286dc54a051e80073fc8dc19eb5b4001c3e0779419e200764240529c29d90a01076851c45066f94941c646f7066b91b819b85233b5066f14841a7a6bf7437150e012f843a53a00eda72052c09a75dc4b051c8436c06ddc1a634ea2a006098186e1eb2f83712f7001c3c070e019bc075dcb8c1d7d46d07f06500ba743058b18981d41e361fd066cc1a736f006ca590764f9066c53e819a907aa4f9c1c3f063602ecbd01be93d6b01c0c267073253d8600a752604da539cbbc1e7e072f8036dd1410c1ce5527431a0441b20019631e34fa01decbf818212fa068f004f82ab065cc19a90f800db64104d8cbf0006dec19ab078b11e8c808d9ea832ff4f652a06696593f0ec14c1be84bb761001e2a2fe6e6065fc1b796c19b1227492e88ad7229066841b6b11f001b786ad6b506e81da41aa20054202041aa542d2fa741981be906f95ea83b6596013ca818c52dd3f4cfcbe80070a57f81a652880674eb079edb88197b0682c1b756aa6b2075b890c9e5d980259094106f991cc1aa206f881bbe2f027e33c2f54fb4b522f7a7070d0be1e33d62f001c275fc6e0065e41941986b65dc4b041af80aa06988706dc819a2075ad0ec8d8188406d901aa006295cfc1ebe074929ed94a810a87508051bc19344b54eb2be001c230709d7e1af01975 0x1579526310a04e84e80183000182d4763e3060be96dd8a81078faddb712c1072e00072b41d31066c41df24e2426537066dd30064322041d7407afc1be4086432804d07aa0df01c69060909636141e710758d32fe521640b048590c2817aa2b0fc9430904182356f37800197107ac802195041635066c12e4f1c2a81827a7b852a041da3985210904007ad81bb5067d418fe00c94310418297a352f217630a0406292570b9001c7f241d230668c1de44b43f807cb8190842014a90ba063b40190848107aa019a7075941d79546432a076bb2628107ab9ef801508481070e019ec075e1fdd88dfec29d88601429db712c10b1001cfb0064324041aec07c940077f01df0076e92a9e4a76f8067dddd01b69067c54f0806bb5fe9ed01c3306bd41aef4774b54ae0f90074324052bd2c53d003219541068841e2a0739c1b234e9648532a051c51cea16e4ec100c8543052d03aa15201001df55dca419e04a0067a819f05356ff067b019f246e076cd24794ea4c8070e801084041074dc1bf9141d2d0dc5428047c91ad3892951e81a760b86518069ee19681060cc7b5c0c0153ec706ebc04733028819f0262338001dee067acb076b11f10067a54c01c6f4790678d4b919d2c4a0890a1067bc7940077b419ea2d3891c4ce4f4780678819e852d765006542304021951010096544041dfa4a406bcc1d2d)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1066fcaf696e18e817f41e81ef076acfad0b8c99042815e106883f2504241322752941b04007c881c2f27c0688428c1d7b07bd0f06ef5fe01e3c070a41a69141fb2073a419ba066f0197472c076fc1de1065c9cb9eb94c5902c10765bd66b0a7531805689fe21f70ca813e40019bd07f075075dc1ef006bae50b106c1061ac032504c10708c032500c1078d549419fa5b9073e148c1af2201bb67f107bbc19f053a062c41837060e568508c18fb852941b046075ad991988193c2af0a8520804abc014c80817f0075f46d1d4a502c1062acbd41db4067c98cb102c15b22b31f0001a3c06b8819f407bd419fc0629de856c4192f076d0ea4da418af434001ce9066d41ac1d6d067b41ee6078b93f9189e7d5cc1db107bd019f30065433056c41b80150c881073bc1db16c956106cdc18600094320054c0510186d7eb7e70dc8728041981abd068dc18a477c1ac63a3fd2a6875c43b04053d3dc901a3506bb41b018b20e7060a80066b019ec4f50852108052859432a041a32300501da707bc95a419e90a6432804190c8201075841eba07a941ea3075d41cf73302ec06bbdef89068bd9a0806cec7cd6914841c333ad0fea65804186ba6ed84a0610b706c111280fb5d610ca81a5b842a05bf40074ec1eb4101b2318e987001d3a07acc03250cc10689d98019bf194990c681fc9431907250c4241 0x1758643a045901c2406fb81d704340076322045e4f89af0c001eb3075883b81de607d84032d91c10790708c1f3e0709c1fee07a99ada9d6d0ec13989ca078a801d4c90107532080401d4c88100654360418617f306dc8eec4f03cff10c8241074bc1d4c42011796e35200043103044d01ba70738c4d57a8b0778cfe05be1f650e816b1001d370e3076ec1bdab055fe07bb81f36068dd73939c1e6c079f01be706fccd105d99d83076f44ca9ed94e816450fe001ebc0e10b86438059cd42c1db8441b01bfc079e41c32070b036f95bd001a656ba076e41c29001ebb07ba41be24c1bfe46b1cec51c4029cc9015a8101db7060e01c6d06ce44c419f60754108044dd7841cba068f9ca19068146b3ee001c2607498f8cf996fc1cb03ed728651a04006ec819753e006cd0f901db20709006a00b7076bc1f2a068acb0a76438052e81e3f062079bdacc38463444f65a10fea738041baf56d0ea8738040081dad06ffc1bfd0e86ae57d5ee001a385345ed57c001eac0b1076a4026191c1701beca7b863a056b29ee54e816e76af06fe8182b001d2107aa819eb0ad076941efe641be7060881e660097647041bec439068914d51e41f2b07ca4021d9041068a41e94c97a02941d2725aa1ab840e70b60eda738041823a7b853a041de706ebc006799a9c1a2606bf81c341350a5075e8dbc196906ea01ba6) (cond (Nat.blt j 24) 0x52eadf610e81a5b732a040069b84c01e2807e8c1aa40a407b534076b01fa10bc071a90c418d507880466b06e881cba72307641080419f00718c2acd91ff819b20629a96e0ca81078c8cd12d41d7406995ee41e68001f2a069ac1ee606000a8756044b04a91078c8c9cbadcbcde01dfc5b3078901f7f06a802801dd4c01da80a10b8071b12e41f7d071987081c32201c3a067b429192e0074a81ba6434624070992fc006c1291630788c1f7c0719418a036039c078bc1dab46f101e6306798a074a41a2c327410a041cf4874dc1b04007de41c62065141c3c075c096f55e6073c86ca593706c14a232d063912b8007c857e96d41e2c321372077d84f8187b28187d537642a041e294692033f806287dc43a041c38075b0511bc57881cee063845bd1fc0066f8c9d90281101a25073b00075a50cb042c14a7073a8c9a193706c1018b09981bfc060dc028cc8b06ddd0bc19be425073f41bf75f54b000f0fc077d01f6f069c01c019d4801d780fa13407db42a01c36798dc86f90c1f3c06a061cc3a9d4e01016a42e194e010b86528042e194201060881bb9067d01d3f47e073856d696e18a81621001f330f50a1077b41eae141ff206ffd506edc2a1d4e0100a7534041ded27a07f801ca306dbd094029d4901068ad094fe97dc1bec612941cf05ea012077a41f62070ac1866078bcc98a7fc476 0x464f70ef6295a5066801926670067a82a1c820147d007320204bf549d94b106c1532c40b041e6d07a94187200193536c4aa098913b4197b0648c0076aced81a367ee6660e6005903c0600dc544041caf078f41e3b07ed81baf00c6413041ce800c6403041ab50b50ac565076f44fc5e41fb2071ec1ae7078c5ca81a22376062e01e65367081da7069e1fb01e7b017f939c1bf8063f4007cf04fc2cc2a81ef8078dc2d03ac1c7f4ec13d41df81cab078e41ae7009654105cfc3681ac1ae27237212e5071b01c627271690d86538042c01bb973a0a0067e9ab10c06e81864071c4007ce4d13c0e807bd41e340b1071f13a5dec1ca8078d81ae407ebc1ab00b00a7560076e04e85d01fad071d8408749ce57063001daf07ce039c1ef4078cc2c01c7b4e877a0729c1e3506b8d7a8036e19c11a9079e01fab071d01abe06be01b622e107272316542d1ae061941c6e076895d01bfc1aa63f06fc01e3846d1e4077727001f36076b44e41e3107ea83941c73062b81fac06ab42b42914f41db5701e7707bc82b81c794e6778072941e3306b841ee20c1abd2e0722164061906bc1c6d6a000fc64504007cc81f3407ea81aab6ae2760ac071dd3901ba707ea01c710a8071cc283800a87520478c4074d0025904c1071301ba3428a7d943a041bb4426001f36076c41e37067b8ce5098183a0719c1d7b722))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x4edc372a1e017bba84c53b044001bec0698c3981e7a01a842e10ca0100c643505ed800c1dee002077bc006b881abc07cdd130f06ef81b3606bf94f8d07fec5079b819a9119f018a109f9c34b4068d418ef4a100419006cd41f3606ef41e6d066a01a36470061f1ae01cfb069981ebb076ec1ab2060901eb7001ae00c1e6e079b01fa906ba96801e2c3ca06e8870a1941bbc63a571066a4193b00210e06ccc1f3406eec1e6b066981a3446e061e9ad81a3a0bd079c4006af8d201b3200c753305c88187a07295d88eb8006af01ab62c906ee0032544c110506df4031d48c10a0fd8d019a3064c59ec19ed4a906bd81b2e07cbc1e68079981fa306685edc1ae4068bc1e7057a46907898193556b068b51e50cd90b146c107a9c1878121066901cbf07276c001ab806ac8700dc754041af300c7543041fef073c0031d40c10a1ec0372550166a06ca14c1be41f295f9069f41a3b463061bc18eb472076f19b818737b97b74a6063851cd9d0e982a1086014ed071ec1dad078fdfd01a380f006a899c0007c9c5b81e6607f841fbf06b885b03e81ca80e20b91a663e572077a90301cf406ee81b3400c540304d0cc068a1180187429aa084f906390206a981eab3a2061e1cd8007c945b03e03805a86901e6407efc1ae00b7570077a0e073c81bb8301fbd63c942c40b04a06cc41a2643e061c886a6 (cond (Nat.blt j 27) 0x50a8bec1d5082010a1d41c7033d33b001b2b06e501f2b06ebc1eb106cddca99d028ee326075841ee140bc4307cc41ee50618818604a60064311047281ca4071b819b3064e589848cd90cd41dba001b2907f981b01b2848e0b85328041b3472707ca01bac6be0ba8658059c0283a070edef0e0748c1cfd066d8193e6a70728467b4066e01960064623120a86c43b06a1710ec10ba8528054a18c68116b0719c5841f21160001941b2106cb9c841ee80ba87580440dca858041927066941d765549d8c281001b3ca87c43b041a7a07bdc0141efc06e801ff407a881d32182a54ca0107b8c1f7c07ef9dc93ec6fc94219041cfe066ae57190e815f506cbcd778001af86c1b246f7661073809481ff007aa81e7e069ec1c2c07ac8182f101d2e073f0af82a550e0176ec95f64b04006bd583c1ea70738dd801fed06c85bd12e40150c801101bec0a29d50b186c136b068a1fb8f5212a54e81001af1501af006bf5bc18e81cb90ba85380428af281ef20065211041c69065d01ea1069c81c2707dc01eb73a6072b428ac0065311041c32fc65219052c5db0d0b852080418f520372a1201363075ecd801d0c8201063ec2ea1d20106f9ddd949d8428107ab8006b9ca06b981af36e64ab07da01fb607ed01b2f73006fc41af70a0a01cab07c9c1a6042807ade10a546c10ba84280446a5062a81eb97fa 0x7aff2a281ca8643904007ab02831070b01eb400eba84041c41f370a0d02836414cbaebf26c17690feb7580491a60a2901cfb073850f01bff2690b76428041f3e7a56eeb7eda6a04900eda8404426f1419f185a642a041a70a64dc3b041caa015bc1f2f0a0b15b50c01ca90b85218041a6d067b400ac07ba428aa0a0a8187c0a1c8287000ba7460429cbfc30a2c41d2606ed1df43b6a1601061f165a83b6072b40065a4196d07cf83b6a120177a070ec28f6068b01a72063b95bc006d882941b6e5266ab76106b07d881be607aa9820282507ca01ee406215c881bf4061dc286b07cc828c2070f81bb63e25ee4c1ca60659d0fc196b07cf0bf41f843ba077c8006d842901b60061d81f3106a07d841be507aa41b6d6aa3bd4a033f3be33adba9319041df044193f061dd7b01841ca4070f8196543d07ce8becc9d84281002881b3e061bc1b7acba9439051f1d650ca81001f9106407cec1bbf07c8c1b6773a7e80ba87280419f708286d06fb01846f819eb1bd636001f01b6573806207ce41bbd7e60710738cf0a0c5f07afc1fba07cb4187242b6ec0075426040319514163324186e1c193e41eb803f25541fc9531907f2550e415b6428531a04ed41bad06ffc5421904193b060b41cc0681f3106ed41eb70a1f01c7506dfce89ec02e150a01001b2f07206cedcb99e02ea152012e61508641)) (cond (Nat.blt j 29) 0x4017cba9c43b04017b74ba73a040178ba9c32b040175dba95490401740f4005cf2ea54641005c72ea50641005bf2ea4c641005b72ea4c241005b03fae9e01001c24162001c23125001c2376c0059c3ee9d601005943ae9d601001bfd134001bfd5e1005843ae9d201001bfa0dc954804013d0ba754804006fd96e4006fd43725ce01001bf30dc95380401360ba753804006fbc37250e01001bef0dc843804006fac37260a01004b82e9d0a01001be70dc932804012a0ba73280401280ba721804007bed688006f9803721c01001ef4167001ef3332001ef200db8530400a1b402e61581003f402e9d58100286d00b97560400a1b402a5d48100283d00ca6570400a184032195c100286b00986570400a1a5d88006eac03725101003b819000a18402a5d1010028651bd001fe900fdc3304006e8c03724d0100282a00ca93704006e940371cd0100282800ca6370400a0c11e8006df01b7942f07d80283d641e8273a22506ee81bb8062ac1f7877707b074896801a29060edbe81de2072a01c2206cac1a71065941f019ff0af001eb307aec90a1ec1cc1e41f3f0a0f0283e601c33094e8a21dc8b77e4d5381d25073ac9ccc5a26f9341f69449f12067f8f069f90072e40070c81f3e0a49c283d07ae01eba07f94282507bd81ee00749019e72c2e990a010749ded8e7702ee3b69a81202e190a01 (cond (Nat.blt j 30) 0x10a1885fc59c293971d26d077801da6074e01d20062e42fc3850bd5801860062802e550a01476078ec1d7735b94c063e1d5b06250739c30a2bc287576b07895747a2028b90fb87dc63a041e20100079a419bc87d964a056b818e3001d330759c01d0c4c10a2a9ab5d981fa247da7d963a0418e0001db80a4ddcea18a810074322041e701780a107da04b9046f6e2a4d973a04007bb01dac074881cea0a99c1a7153b066cc1be30a2b91bc29bf6e047012c068fd1b403c1cf3061cc1d6b072f42930bafd98a0568c30a2997e3f6590e41400072e8292d301e3c066e57dc338f07ba01cfe076a81a6d984c63b054d81bbe0a2a41951a9aed1ad1a01a3a001cb8073b8186e075981d26076b85062de9f6192810690e5466739077cc5a7d863a0693618e814660e76b716d141f3d001d22076a95f019a90a1e8189cd918c1df054a863a05ec91901e670699828a3a4d873a045a9ad01f3a42a861a0401e942a007a018a40079c18a500799cc401e5ba8d96b0401e3ba8d86b0401e1ba9dc5b0401bfba8dc5b0401bdba6dc5b0401bbba8d95b0401b9420006e2eb659681006daeb619681006d2ea7712c1006caea3712c1006c2e9b712c1006baeb661281006b2eb61d281006aaeb659281006a2eb6192810069eea7152c100692ea770ec10068ae9b70ec100682e9370ec1005f819b8005f6eb718e81 0x41f2e075801e360a2e21b654e81062d41d6507ee418f8070f8186b0070a78c6e41ee20a3e80150c8411ea068c02a2c07bd41b3406cc932f17f50818f20a0fc1936079f4b9000a7841ee00a3e028344c03b65141066981eeb07bb6a1750ec106b8c3b6a1e010668801b30a6e429b70a2e828a40a1d828360a9c02a37541f2a4ba4c7d0c063c5be81935063b460a2a81a29066fc19e51c1ea007bb81ef0074b01af5721064bc6c040789019a3070cc1eea071a41ae11ed0a0f0e06bec2902f42a3d07ad01f3c063901ca5932c40b047d616a4ca8122700036a5041066dca2ae1e9001c6607bc41ded068883b001ad3cd1ee0a1f82a6a0a6c41a23079e821e72ac071c41e26006b029b20a6c0287d0a0bc286f0a8c0e307b45063a9bcc192e063981a220a8881d23064906a419b807b9c1aee066f81ee9ebfc98a045f828b2181af3079d01eac06dec2dd8ca01061ac9081f33077e41c7c06f881b702201ed001e908028320028290a4f01de9074a41c3e07180788287f067a019e6073fc1eef07b9419200b764380419270638469216a50e811e300da943041d6e07af01d81975da9fc4b04282debfda8a04fe85dadfb65a8100293b79f26f077881d22062ec38d0c41c390a1e019e1066fc1cf807ba01ebe063ec1816cc2a190e01077dc1c3e0a2ec3f41aaa27007adc19700029a512912b))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x107dd41f7d07dcc5b828ed068802a3607bac1d77070a019a00a3f5c803b660e01441f6407242a37152810799cac41c360728aa3710e810640121aa071e81f3f0abd82a76078ec28e1069e8197c314a5bf01f7307de41f610a3a4d07b9c1a32070901bc28f9380441bc8841a48ec021d4cc10b85318042aff0aae16081f3c0a9cc28bc069dc193952607dd828e607b901c210a3d82a6d069d41f3e06c281a2f0036a50e01064dc20040a3bc28e3067a81f2d07dcc4e41a548ea17192c1a8dc65a041d71006842ea50e0100ba953042af71c2a2507af01efe06fe428ee0a9941f360ba843804507d9c1f6507d8e1ea55281068dc19f1062161a8d943a06a3655281501e38071c4000ba853045e428ee253e01e70075d840a4b02ea1ce01072c21d6a52c1002a7487a953a05aa85d94b06a3654e81078f0c071c40602aea07ab42ab6062ac5c829f41ea0a9902a6007adcc0649019819e6078ec1f372b9373071c828e70b95438041cad00b8524044dc03195041075b028ba0b82108041d6900da9530490b607db81e3406fe41c210a5981ca1951c40b0428ff82a951a042a690eda828041c68a8dc53a042ea0ca01005e41f220a2d858028e20a2b02866064f41bef07b8029ed079b06b02e18ca010788418ef07b94ba42ea54e01093901f2c6e9067fcfd41fb4063ec1c39061b800a88402615041 (cond (Nat.blt j 33) 0x419aa0669803b61d011ec0a3d9d6ea528176da94a0428ea23d067a4006dd81e3107bd42d89a02ae007cc45e81ef900a9435044f01c37070e4296c064a018a4072b41f2c07ba02e994a01a94dc3b041afd342e508201078ac19730668818f5073c8286b7727780a5ec1e65001bbb0a94328042e50ca01070fc2abb00b9544042aff26807cb53955250ca810a4f81a2d006432004193f2ac0b54280a5fc1e2706db000ab7460a5f89dc298297426f06ad42ab107de81bb70b806ee4dd8187a101f2206dacda402194881078943ae14a010b34e80028e3068a04ac5dc1e232770028e0066dc1efe3650180a600a8751048dc2b370acd41f6207be82af00ac8c18f818197100eda970429e80a4e429230a3cc28bd066d15e01c6e071981f370aaa81f230a9901ee322336107a941e790659c1f7307cf43aa50e010da95380420a4c41eb3062e4192f063942833072e0007e89cfd1ac282a063901caf002b320a2bd11a51c2aac0aaa01da9066b0e101fa507e86a6e15281a9dc54a042935079cc1c60002aa90aa9428ac7c6dc292c067536069076c8807c067f42a3d07cd8366a57712c10a4cc1e7d0719800710610fe0a5a01e7c073a41c61002b2c2c5fdc1b45561c1914cc032550410087547041dad066f8656c0c1dc19f8721ea50e813750a5900a85dc4b041e763ae0718c1cad067068001f77 0x10085431041bff642c10b06a1370ec107ec028b80a1f0cb1acd0a0c42810efa83dc1b0402b66f006c981f79001f7c07cb0192b852c31b041ca00639c00f70aaccaa42e41b470a5f029700a4c01a770678c798c883d82af714b8cb9aa1718ec14c1e71078dc283d0a20af654c30b042e150201002d4bcc1fb62ba0ac141ebe078d0c9c2b79a84c63b058f4c8400670f10aab4a8c2ab30aac4a0ae8c1fac2f107ea81f660eb853804adcb0adb802e151010ac8c1962323066881bf7082a6f0a69829600739c1f6e07c889b89b09e419ff26d066ec00b00aab81fa70aac0bb890ac8819a106fd82ea19201077c089c8802a419b92ef2fc27e067dcbe02aed06fccbecbdccb01ee2061c10a1946810a1dc2e144201a85dc1b042869075f019ae328650a042ec2f000aaa02aaa0aa2220e827a0a6ecad02e54ca0107c981b7d06dbc1e343b19508641733064c02afa07cec2b64064e491f90a2066c8207be45072e02ae6074c829a9005e2a1770ec10e3875a93b04284183c0a698072f07ce429f30aa908982aa20a0a41ef5852c30b040324c4c1063d41cb20ab842931b0429f20ac2ee0619c1b82bc2c0072b0a5d4292f0ba9548041cb507cf002a54d4107bbc1961a95dc3b05ded50a1d01e34065f01cfb066ac18fe002e87d01f1028506de81e3526c0a68c9f81e6f733066065801f81df37a10b9)) (cond (Nat.blt j 35) 0x428202429fa0adcc283c20cf402a148810e41bb0eda528041ae5985c43b04dc428330c7a55a97bc1aeca5d943a0400698b65bf12c172b72e234001ff900643230429f20adac2834c985219059c51fc6cc2be822b00c941104cc01f6486a943a04ccc0218c8810a3f04d10c43c40214c4c13f60660a2fc032b0692f10a5e01a2b2ee2a713f288bc9e42afb581ab91ae00fc98405a32432e36932b0ae32507eed7a0806a81ae864e607ae5c0adb92f419401d90981064b019b05feca86219041f41f6f06380cb4306788c91e070f01801fef0a3dcdadbc81850a18c28112e077d418428ba001eeb06d99ca41f7f0a3d41820002b7506ec402590dc1066f81b64004dc1ab11a64c2af30612fd2fe5e100a875504d841fb32700a627e3233260ba850804b9c1a250a5b81a212e485c210a040321514185c432a041f7b07ab4f41906485b852c61b041f6407bf018b567a3220790ed75280430acd0b00c943504075dc64a06a3719281066c8bd0cec1c2c842c10b041fbe0a39828aa6e1403f9100990190bd829a30a7942a3312a0ab989b82ae865c210a059710ca810632e500c9535041f7007a88bac2176079819f419ad00498ba82bc1fa340ae0293f067c8ad49b802ea15812f52f25afa86dc2b06a1b712c14a22c18a72818f22f41029ea0086422041f67331528431a045001f7f06cb019a62e8 (cond (Nat.blt j 36) 0x5d6e90a810feb6580650b042c13320a4b13f46b6ed84a04cc82d90ca0107ce000a0842abb0a9a448614a442c1069a8292ab7ed86a0690f646c132c0a775ba84a042a80182b6707aa02b650af1a50ad84cdc7d07d47d81eb807d881a71065d01ffc0627e10fd07bf81ee207e902a780a8d02ab8077cc1df10a0fb261442410a9c42a6742a851a041c3706ddc18a20a0e828a4068d81cab7bc0a0882063a48c01ab962f062c800ad901ea506ab81ea7d96fc5b05d95da09b800aa1a00acf02a2508283b0a18ce901afa1ef002a4cc429b8069accb829ba0a7e0b9cae45fc2b3b36b201842c350a2a05a520a1c0507ae01bab1ee0ae9c2ba536f36c13c07aa0286e072ad1a91ac196e69ab12e82a700b08dd07e801f4a0a4c91c11bc1803172a8dc63a0429018e90a3f4030ca1042812890a3ec00acdcad429f40a290594e0a1b18d0d9c021d4dc10a0a401d0c841009853504c9cb80cd001d50d010659918c91d46a44b21e60aff42bfb54d904d01f6207de01b01d42870528641a042a230a4a51c0021504c1a84dc1b0428f300c9103050a60ca442c11221650029ea0a1e98a82b2d2ab13b102862278141ea606adccf42a2c361183a4780706bac8985c64b04ddc28390a1a429fd247bd7d97d4043b0a7a028786280acacaa44e4026151c10a0fc9d40321504107a881ab33392fc0a6a02a282b5 0x1063c8036a1141063bc02990881481b0b00d8645041bac0a89ce1f8063375b6eda4a041a0194dd41f7c00c844e04dcdd02a2106c8001ed0aea43dc1a4fc428a80ab801b8c9c4f44e0ecced02ab607e881a7307c981cad07da0ef42baf3310aeb580e70f5065919062fc286c06380026149410eba85804aecdf5506adcde8abaed96a04d9c33c3b9053b1bd066e428610ea0abed58a14b042c14029680ef001ab83f720906300a86400402a191c100984210429fc06ddcec81aa60c7b4da87d82af00aa901e790a58029640b752080524c00acb450a8897fc6062d01a76003b0dd07882b7e78f98287d0aad418cbf04c84b4c06ab8dc4ea0ea42aab07ddc1a6807bec1ca207cf4ec82ba43260ae88d0bc0ea3818b40a18463f100ba8440596ea12810bf66c0a7dc1b72247a02b2a00eb8640429fe5fb76ba84a0418af069c401bd2f7644b439ceb5e0adfcc842b7d0ade4f8480b70e53a32418b02adca84219043800210c80152c1ae066a828320bb0abb14cd3528310a04293ba83d91b0400e236a1b80add143bc0a1cc2aab64bc84a048c036a510106a8cd98df4df82aa007db01a3d07bc01aa7665071dc1f323a70ade4bec2b770098533042c02f8026150c10629c2834062a09b0c0aaf019a4526074e5eac1d3d0b90b30a0e8f90e8a19764ec10dbce90b706c10a4c800ba42080596e90a81)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x11f233a06dfc2b280a3b82ca228706fb4021d50c1102afd0ab8c1a7e0a4d41c28332088cc78c30a0a489d1cc1e64007b86f47c42b202f807a841977007847882827077d801ec2028620065437058e56d01ea2079d94982afd2231ba708bced07e02a3707d9d9bc00a0c01bbb077ec1df5077f4292e0ba8628041e7c0aaf6196a52c10abe81c23079c46dc1f6222022c1ff002a3b08282d06ee15941df6077c81dfa0a4ac2ae3079e82abb2bd0abe4307d842c642ee079906c87fc8ac7f802ae0ab882aac221077b428be1b00a0801aee0096543046b41ab50aae40581b732293bb0a3b828680658c1cbf073a48900150c8c100543160428ba073b41f7407e8828f0077dc2af0659543a04388032551c106ef58b828f45a90a8543805d6150e81085410804021509010799c36190e014f6278007531204031040c15671f133406cb82afb0a5f4287562206ba868c3ad94a011c2c272a022b22c2a40ba9528041b7e169952dc1b06e3b65681a65dc4b042a20ebfda6a0401a165a943a043aea1e011f41621b4301b77007d02bb00fe0750aed01c0ee8f90fe018028af0639c2ae70828e3074801d224bf16b0678c286b001d07cc2baf0fd06f3f70a2b82ae6072cc1f6e3e30aed4cdc2bb3783b43ecee4ee82abc07ea1f06394287232d3a5069e458c1f2c062e84f81ae313b0a8c07181abf3a2 (cond (Nat.blt j 39) 0x10053101041d0c420100843130430a7b46945d0ca144281260001efe06cc06908f88fc00ab902aa406fac69bd950864106cd89a41be406ef01ba83612b90a0d42cf046b7b51f94790028be06ecc2b324690acf001d4c8010acd4507081ef02150ca01069f41ffa07ff07842c300ac882aa206f9c1bbb06f8c1b337bc2660737e23eb07ea02a6e220652c31b051b4287906d8255370ec106c00eb41fbf5b9074901d20077d01be42b33fe00407006ecc98c1a32062c1d6150a8175c432a041bf907ef0006d06ea8980fc890b0ac2ab90a5a50f41aaa064cc292f075b020b3c81a2f52b001ba90b0a82ab80a5a10f019320a4b81d6b0afec3c829300a9e01b2b06efc8f81bb30a9e82ae40abe822ae06eec1bb97b34ad06fdc2860007ec8841a82c763e20a99420a0a41f670b3901dfc0b1981e640abac8c429351ee06fa000a2c10b47d84c829204ab0a4d94a40214c8010a0f42ae922f00d9643047ac29244f106f8429bab8ed65a0594b706c1001948e0fa82bfa07ced00b2942b390b3b028ad0a2bc2cb6077b01aab0ab842c380a4a4306c9021f51029270b0f81bfa071808dc0077ac2ae02a62a8070ac18730a4e01f740ab9800abac2ab50aa941b6606e886c01df80788028e90a2d4ed4282b0a0dc1af906fb81a6c0ab9429371b6070a81b26002b360b3a428ac077a42abe0b0d42926 0x13ec06ff81d41c829290a49c2d3206c9c1b1d851ec287906bf82ce606d9c1a82c760a4ac286907edd406e80a2429310074320042ba008c883075bc282e01288e002cb10b1cc1fb43203363220a0c01ca50a0f326108641063a818ec063a41fe5472c984319041bf70a0a0292e06f9c1843ae192010aebc19af12d063e613654e81067cc1be3002b6f4b707be0becbf428ab063a000b1b41fae06fd41bb5433090f02afc072cc2ca70adb81b644bf07bdc19ef079f4dc028be4ad0688c2964068902b7e0a3a80282929061e41d62062b81ff70adb49a21e9952812ff3230ad810981ea10828bc001bf2073c054273bf065e5b907b802594c410ade90c4293e425da9fc5b042aad0af0062a4001dac008654604293c0086533042b75001beb0acd82b200abc01bb1079e429340a48028b4276420073a41abb076a42b740a4e800ac4ab36f0b1881fa306fa81aea383949805d43989cc20a1d41fed4e1074e02b6501cb02834a8d654a042c6022d27046006acc1a6506ed01bb80a2c46892c8210c82010086431041ab90ba86380402e1910100da8650508c20aa81ae04067c029f80adb01b3d00ff3aebf1ac10aba0fd028f601ad6e3b592816b0642dc1b042b39002c7306ef52888c12846d4032545414b100c93110428660a2901cb94320a2c02ba00ad90292a075dc1d7947b1a5067d069829fc)) (cond (Nat.blt j 41) 0x42be70a69c286b06f812941e6e84a632a0430a5d82926b76c32b041eea06d940067fce9802e195810ba6548051b699770ec1002d340aee96d000b288e071b02ca00b2e550b3a82b3306ff8206ee01fed0a3a4ac81f3a0aee40082ca1341c6b068b82bec0b5fc29600b5a41b3e0aef82cad07fb81bf50b1fc2cb8502ce90acc81bfd602da318747c473079941de74ed06e901ead0a5f8ae428e0068d41c210aee029a2068f800c2ca0301c6a068b42beb0b5f8293f0b5a01b3d0b2b01fed06fd02c7e0b2dd30b3a02b3106ff02b355c2da214667600eda95051e81e634eb07b941eab0a4d829320a2f8bc4cfc90ace8be8a002c7e281c68068ac2bbb0b2a81feb06fc82c7c0b2d510b3982b2f06fe9573b0b3902e1042010acc82d7f0842108040210c9016710b0ac1fe406ec51daa1314ac14f5a84c21b05394287e0a5e8292c2b1339eb8fc5b041bf80accc3fadd2012f2964dc2b040202c7500a8742053a4ed8cb4cb81fbd070e0287b06ea81fe106ab41a7906fa8cbc2931062885081a210a6842ca21f8002bb00a865380428bb07ca82ba93eb075c29f654e810a5c81bf1002c70329070d01fbd32b0709029730a0ac2bad3360a0cd7d818a3063d994b0c2c1074842a20001c22142d7006c859b81e38079901dbe00c9525040324c8410a5bc2939748532a041cfd01198ad02c700e1 (cond (Nat.blt j 42) 0x4286e07a7a006806ce02b680c1ea7482d2b0b4a550add819c1cad070dc1f2d0ae892d41a63068981dff075c4fd82a745c1f6907ef42dd84201011cc2bfc0b5a4286c070dc1e01b7406cd92f01c350d4d8e37a42306b982876063bc1a610a1b909e9f659681002bfa0b5941eb50a3b01ae606cecde029ac4f606ab404c1d42de006dc5af81b337b56b40b3a82ce80a2f51b02c350ae8cc4b9281ea807ad028eb078b81ae507207337706fe36bf262810a78029aa0afe93cc9901d694ed00ba86604f854c10b0552084281581be50aa8d717da82dc1b0592ea0a8174ba82a042b6e061068bc4a83ad95201002bf00b4f428604b0070a41c2b52a00a874004db4dbcfd81ab90a1a41afa06bc418e20a4dc287706bf02bff062065a4006a0b6d41b287aa0a2c82b780b2f42b2c0afb82d3b0a0f91210dd86a9079dcb082cfb0ada05101c270b5a82bf04a506eec29b606ed81b702e3069881ef907afcae429660a3c82b6e069c1e0a6d01e01c3332d32e7400695c1e760b5cc2db4601b656b207aa029a7067874a93b04297e2fa1ff0019d5079d02b750b4a02cf80ad9402a1d1010ad881c234a106ddc33ae06ee8b0b8654804b47600297a0a4a8607bbc1b6a0018c2dae06c85e8d10b2b02caa071802ce37c2cf40ad842b3f0acf4036dd9415c1c27071d42cb70a2a81ff806ffca0a6b802594dc1 0x12b92a2c94f63b07257d8ec1074981cb057a532079881e6043c57552c98421090418220754218041d700da8758042a72078ec28250b0c00082e26002b82df906db01baa07c7ee6f707d06c2c2070b42860310c8ec029f4064c41e65078f549d5b10dc1e3b0a4c81e3952d0b0b81fa907ebc2be40a4f81ce1002b42df807b07c06ea5bd81b6b7ed7b34c29f30b6881e60079901e3e078f0295042017f743706be93c050a9a8292a0c1ef90a932080434673ad06ed55a4cc41e36076e02c2b7ed0029280b78c1f613f6076bc4090eceb01f63330002a674b50a0fc1cb60aefc2bb110ea800a7b81c6707195598ea8eb018ff0a9b040a1802928070d42bb407cfc29ec7b77b93f5072d4ee42e8c82010aef5efd4c9d82c100292b7be37346707e98293707d069c8edcf7bd43b07e8000a40b7bc1ba06ed06d89f911a860adf82d35241ee30a78800a3071081eb00b09c2d720a6f429a307af01ba9002881abf2028f60b0982d710690b7b41b607e242b00da8400440b4c82b7b0c1c200a0d428330a6ece8d4fc287d2fa069a80254c8c10aea02c26072cc28aa002b6b0719028e70aeb40102c220b5b41f82de906de9b9c1ebd0a3d018670a6f029b8070849e41bfd0adb9191db6a4e8174ba93a04ce02b760718400affc2d6a07b0b7981b397bb06ddc20b3b828e34874029b507ae800aff82d6b))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x10019123f3475742c750b7802b6b071c01c740b0e42bf30aef41cb8072d02b630b5981c3d59398b0b2ad989cab29484241573062c460b4944062e01bb90b6d42c6c0b0c82ba4070d81e3b0ade02c7686a532a042af10a3c41c3d86da52a041bb506ffc1f2f001802bb90b5801afa0da9528047ac30a4b82ae206fcc286d0abc02c7207ab40781cae0aedc2c330acf50158f02ca5072c81c370b4f970b1bc2dba0ad9471a176a5281ca85439072a15024106fbc28690abb02c6e07aa406930b1ac2db84f10acfc2db60ad841ebc07c902b3d06ef81da8340062b850b6ac06110b1a42db64ef0acf402a1910106fd6a1b0cac1242b39076900541f236f906ea42c3e0b0901c300addb2a14c2410709c3c404cc0b19028b87223e246446a0b6c53a82b380b6bc2b3a4695a20ba840804e215f41efe0b7421806df6a12810aec42ba31b31eb06e90d07bf81be27ba536101c3c071802c250aefc1ca006fb82b2f07ad82e1886010acca1b68ca81075f003460b0f82aac076a41da30aad82bbc0ad802b300a50b182a170cac10a2bc28e3073802c274f8065ec02d18440b0f02da70acc802a1d1410a2cc2d683730aec41c7c070d828a90aace1ea4ca816f20b1b00202df40a7f429fb0a0c828340acdc2b270af9c1c340a1bc28670aa9c2aa143f4393b70afd42d2c0afb43b82b670ad84283f (cond (Nat.blt j 45) 0x4295a07a9c29607fc0b7ac2972182c204a94b04780acb02a680a1bc1f2b067ac1bf90b3a01abf067a82e3987a942a060864c2c13e20ba821806a3710a81001fc2814542b790b8801e780aed42cb307a882b357f70b7982bbf0a5b54982b2f182cbb0b2a61524c6c1071e9b06fcc361086012f00086423041f2300d8644042a3f0adfd3c91c4c06ba83b0e0af8c03c1ec90a4d81f610a5c1f901c2f071842ce207bf41af40a8f82b7e0ade8ca51b803f10d41077a890ba942804c88fa81ab30eb7528054f5407d83ae3f12c10afb0007628b4e35290adec3b68ca010798c2b7e079dc293043a3a800da831041e6c0aea42ca7079982ba57eb0aecc29610b6b41f3a0700f007cb8388d06fa02b7300da933041f6107be42dd886010a8d42b75320465467077f8ad9fb76a7f0ec10778c1de10afb002e190013af070b8f842bfd071c41abe0dfbc2be50aedc23740a5941c36003842c03886e001210b73be0a5d54cc1ac40020aef0006c0650e00c28f70a2fc28ab079a01e603b5071e02ba90ae841cbe0af941cbc070fc2c7f0aefc29370a495d6e192810b4070c42960001a818c2c7b0b7982b710a3bdce581c1dea077982af30ae942b7d0b1f429214f20af8c36a196010e10a2c028e80a3b0bea12a4ca8186a932a05cbc2922082dad0a4b1ca5c99ca01d396400660b1b41d72066bc2e108601 0x42c2e702ca0210b96dc1e370b8ac2d260b3c81ce866307cac1f250afa80325cc41182b750aac4031cc0c14ed421730b042a01fa60ba8c28ba5905d8828184a921a0459004bc079b42881ba80a5003a01e240b8842e343790098437042bf23fa7af0a6882c780b3b81de9a8d964a041ea00afcc2cf328caaa1f70ec16392315f85a9078c42c2c072ac02150cc13361018d50a28028a40af9c2b2f0acdca9cfd82bf50afe6a358ca810b3d81e3706de87a82c7c654dc3b0400e00e1779008431405900842100650f182c1068802b29077a000bd076fc1df90b1b82ce40b3d82b640aa801e37078d52f42bf00afb02cf00b3b85dc2e3b0a2a403254c410a4f41a250a5a4bc41d260dc421804ea99070c2c15ed00c942704031509c1078924870c2c1073802d1bc552a486810b3f402a1518107cdceb82c6e064ec00b40a6854842dfc07ad828fd0a5bd1e5f402ea4ca01141cfd1ff5ad5770b99c2bfa0c2b3a0a9d80324c0c107ce10070991067dd2002c41eb30a5b11d9c34307a8c2be20ad98182c2f5205d8a3e6401830a8dc32a041e200aecc00640af07ac4296a0ad914f4297c07dd4fb83b6a1a015760a6864a93b042cf006ad4706ca9fec2bac06b90025909c10b2bc025d08c1002a8bbaa364ca81218430a0470029dc0acb82a6a0a1c41f2d067b48619028106fe82ce91419eb07e18f940)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x42de100da873042ba10a68c19640a4c82d3d0baa01f2c07c801f240b0ec1c710b1b42c610b1941d230b58c29fb0a7a4a0b0b41fac5a10b0cc1ea207a801aef0bda7d832a041d6b0ba83180418b04ef4e20d86528043618ca015ac75a864a042bb60b8941cf1069e819e10ba52180402a15001a5d932a0419200049c2b780a4a42d3407bdc2c380a6a029b20b5a9885fc12e02bb20718c01260bb6110d7b81d3600da843042b760a5e01de90a49c1cf80acb82d3207c8400b80b9124302cf10b9a83b61c2010ed8718041b2a0bad860adf5df028e80a392086502c1a9dc32a052bc1fc1c50fc1fb687a921a042eb6921c40b0400fd0fc0b10b2141afa0b9d42c2806c942cea0b98d3890c030b0e81cf07bc07fb42e717e17b53ab079850f0cecfa4d858a98b59610ca8133c0b58c00af0b0a9dc43a04fa83c90e400f90b3982e61079f430b0d829290afb020add1bac1ded0b49828a9003e01e7c0a2f9ab5db829240b4ec2d297e10a2f000f756b7b5073a82d28077ac2b720a6c828bb19f802d3a003d82ce30b8f8293f0b8f16ac2b7d0aae41e74079c003718d010b0880318c0c10b0bc2c270b4841ce77b30b49c29670065431052881d230d59c1de70a6ba1f10ca8107bc02d357bb003c42981b2a06be47b81fe1943c30b041ca40b4dc1f7207dd01db05fd42f32e002903b83bc1fb553c 0x42ca0005a02eba074ec1cff47b5f7282bb332b0b1e42d795b50ed93280403658c4107ae870b1ec03254d8107cf51dc1beb0aee01d6a00c9503042d6086542c10e2002a672fd060c82dd48601002d730bac81d2613d072d01cf20a0b9998ed0ef41c2466c4752c013f0bcec28fb821960b042bc2f400f213d113b1862e5a6073d11c01ef70b1a82d6a0796700a0955d1ab04e40210c84114c0b7982ca30b2ec395880afcbdc2dfc0b3b42cb7074bc1cb0074881f340a8c4282a0b1c46b81cfa0b5bc6bc036a19c1003bc4e8a558ac2bab0a6b4293c0b59c2eb207cd81f2a07cb82c650b1dc29bb0b1ac2c6f074b41da40b5b42a25501cf80bbb81fb65b0c982109042afc0b0f01ba706be050eba848051ad9aceb02df6a3f0ec10b8cc29b006fec2bc1d41cfd46c07a9c1eab067b58f4ed198c20b1f97ec8843a42cb20a8b00062d48f41bed0750b3b401353c1fb10b0e02af80ae9829370b5881f290b1a82d680a7b829a807cc42c72074a02a2007c9429b60768429e20b1993993b41c7106ac41a3e0af801eb707af41aa41e8621081b6e6f506ecd5a41ea5068e401340ae9429360b5841f280b1a42d670a7b41f240a6d53941c670b1942d65076801f300b1c42e300a6b41cfa067a82a29069be1764ca8107a8c1a37061cd58365bf0ec1068e401301310e6318895f97902c360bd0a5b81d61) (cond (Nat.blt j 49) 0x420b7800106b02cbf0041ab0b39801160b0cc00d507c94009407ca0008407efc03c69920b78c2db300973130429a75e40afc800c4e538c0084e19c800c2001deb0c02051a00afac2a210620bbf81ef80b6c42caf0022c5fca38511ac8d882cb00b6c01eff07bec2c280b2e82cb2061982db20a8d989c2d386ac3bd060f82a640b6981eeb06ba01d6517c064ec1d314786a50020d2c401840a3fc0194ac0156b00116e000d7880106177066f000c29b60020b8a801070030a0e800978001720b1e420d4842be307ce029740b5fc01261710b1e02eed0b688297d0afc82db00bcfc2c700a5bc2f6d0aef18882eeb4b06626390a09c1fad06de5b901e42cb0005c0296e0bdb02bbb0b1dc1f22076e928d1cc2c7b0bba0012416f5bc06a660596e16996813f9af85ac50b1c830afd81ee907b9c1e82f82ca20b1f82a3c0ed06f882da00738c3b82d02eed07fd429fc0a7c2a3714a81076e01d776a10b6d41eba07fc05ac2d270748019f4674467004885b58f81d244a007c9c2c7a0b5e82a4f0be6a00bd9c2bb80ec0a0d4b30032540411690aefc1cfe47e6720b284fa51942d7f1019f20afec2d23004805ac1998f125b4074893e91f81f250b1e02d785a26ba167415f17e829d9f828333cd0aed8cb82c7c0b5f0a168073f59c443e80a7b81ebba8d965a043883a48218530a042bbe0afe11c42d7c 0x400c4342e1506010036c1f27003069201afa0030670aa8000c6e82cb90033c1dac00358287000450d2018dab401056a20050b5a80102dad0030baa40106c8906c84010e079c400c2d2b0020b6a8009a0a9940))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1128 : CC8.value h 1128 = h 4 6 8 := CC8.value_turn h 4 6 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v3038, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692, v1128]
      cases h 6 9 12 <;> cases h 4 6 8 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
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
