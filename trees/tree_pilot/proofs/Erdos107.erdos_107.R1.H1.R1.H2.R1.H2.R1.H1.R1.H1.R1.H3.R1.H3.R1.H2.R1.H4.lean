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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,true)],[(1692,false),(1128,false)],[(1692,false)],[(1690,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e803fb65c1004e003fb6541004dc03b6e18100400ca982040000003f04032a6001001ac03661cc1003bc03b719c1003b403b7194101414032e99010048003f25941003b03f8032e5801003b403ea5941003ac03aa58c1003a4036a58c10039c036a584100394032a59410038c38002ea58c10021800e00bd00ba9610401c036a184100500ba865040243a4032618410070b800a98610401c3940325d8410050b100b9765040079100261d941001dc000007c1009876304007e00b875404007c00b87520400b800c96570400b600c96550400b400c96530400a000b965604007e00b965404007f00a965504007d00a965304006c00b874404006a00b87420400a600c96450400a400c964304007000b964604006e00b964404006f00a964504006d00a96430406401d951010018403b70dc1001d803258dc1001d003258d41001c803258cc101e00b96340407c02a58d4101d00a9633040000000f04021d8dc100600765360401001d94d010000000bc10076532040000009f0402e1c88101d00c96230402402e5890100000017c100edc1304058032584c10000001bc100b961204000000ef0402a584c1013009321504044018c844100f005321304034014c844100b004321504024010c84c100000037c100c96030401000c841c100000023c1003210304000000bf0400002bc1 0x42ea15201008ac2e1d5201008d42e595201004f05d02ea60e01005c82ea5ce01009a43b6d8e01005b82ea54e01005b82ea14e01005e42e5d4e01007ec2e1d4e01008942e594e01005902ea50e01005c42e5d0e01007cc2e1d0e01005842e990e01007ec2e590e01007a81d950e01004804e02ea60a01008bc3b6dca01004d02ea5ca01004d02ea1ca01008a43b6d4a01004b82ea54a01004b82ea14a01006f42e1d4a010079c2e594a01004982ea50a01004982ea10a01004c42e5d0a01006cc2e1d0a01006f42e590a01006b01d950a01002d4372cca01003e02ea4ca01003e02ea0ca010048c2e5cca01006942e1cca01003cc2e98ca01006b42e58ca01005f01d94ca01002c83a82ea60601003a02ea5c601006fc3b6d8601003cc2e5d4601005d42e1d4601005fc2e594601005f42e590601002f02ea4c601005b42e1cc601002ec2e98c601005d42e58c601005901d94c601002c82ea486010058c2e1c8601005b42e588601004f01d948601002a82ea5c201004ec2e1d4201005942e594201004dc2e1d0201005842e5902010028c2e98c201004f42e58c201004b01d94c201001e82ea48201004ac2e1c8201004d42e588201004901d948201001c82ea44201001fc2e5c4201004842e1c4201004ac2e584201003e81d9442010048858003fb7141004fc48003b72d41004f003fb6941) (cond (Nat.blt j 3) 0x1ca432190403a2a9432190403a0123984321904037e974321904037cf64321904037ac643219040378a643219040376c543219040374a5432190403726543219040334372fedca09040332370fedc609040338fea9609040336fca96090402a5fa976090402a3ca97609040330fa9650904032eca96509040324362fedc40904032afa96409040328ea96409040326ca964090402fc33afedc309040338fed63090401f7fec63090402fefa963090402fcca963090402f2330fedc2090402f032efedc10904032cfed61090401ebfec61090402eaedc61090402f0fa961090402eeca96109040322fed31090401e1fec310904007398521090402fafc321090402f8dc321090402f6fa321090402f4ca321090402f2c9321090402f0c7321090402eef6321090402ecc6321090402eaa6321090402e8c5321090402e6a5321090402e465321090402e2c4321090402e0a4321090402be64321090401ae0fea9880401ac0eda9880401aa0fca9880401a80eca9880401a60dca98804026f0feb87804026d2b30edb87804026b1730dcb8780402752af0edb96804017c1b40ba98580402ab0edb75804016b0dcb7580401ae0ba975804023f0eb87580401ac0ba87580401701a80ba984804027f0edb7480401a40ba97480402350eb87480401a20ba87480402770edb54804017c0ba954804017c 0x1fea96490404a0fca96490403effa976490403edca97649040461ca8764904043f3eac98764904046e4acfedc5490403e6c987549040472fa96549040470ca965490404664a4fedca390404644a2fedc6390404a0feda63904047efed9639040466fca96390403b5ca97639040429ca87639040438476fedc5390403b0c98753904043cfa9653904043aca9653904043046efedc43904046cfeda439040434ca964390403a49875439040428466fedca29040426464fedc629040462fed962904042aca96529040428ca96429040426a9654290403fc43afedca190403fa438fedc619040436feda619040434fed96190403fcfea96190403fafca9619040369ca976190403bdca876190403ec42afedc5190403f2ca965190403e8426fedc4190403eefa964190403ecca964190403e2420fedc3190403e8ca9631904017198543190403fafed92190403f8fed62190403e0fa962190403beea962190403bcca962190403a132c98762190403ec2affec32190403eafc932190403e8ca932190403e6fc732190403e4fa732190403e2fe632190403e0fc632190403befa632190403bcca632190403ba3a6a9632190403b8fc532190403b6fa532190403b4ca532190403b2c9532190403b012798532190403aef6532190403acc6532190403aaa6532190403a8fc432190403a6fa432190403a4)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x196c431a0405ad62b961a0405ab52b961a0405a95e032b961a0404fc875961b0404fa874961b040331854961b04032f853961b04032d852961b040337842961b0405b2369832961b0405b0732961b0405ae532961b0405ac432961b0404e8873951b04032b843951b040329842951b0405a433b832951b0405354e0876941b0404be873941b0402f5853941b0402f3852941b04057a331832941b04052b4b6876931b0404b4875931b0404b2874931b0402e9854931b0402e7852931b0402f1842931b04056c532761b04056a432761b040568432751b040520427651a0404fe564327651a040562327641a040560432651b04053e532641b0404ef876ca0b040535965ca0b040533964ca0b040531963ca0b04052f962ca0b04052d961ca0b040530321ca0b04052e321c60b0404f8a96c30b0402ad843960b040528321960b0402a9843910b040524321760b0404bc327650a040520321650b0404fe321640b0404e04fefedca690404f54be4fcfedc9690404e44fafeda9690404294ba4f8fedc86904042b4b84f6fedc76904042f4f4fed976904042dfea976904042bfca976904047f4eefed87690404ae4ecfedca590404ac4eafedc6590404e8feda6590404b0fea96590404aefca96590404a44e2fedca490404a24e0fedc6490404befeda64904047eedca6490404bafed96490404a2 0x406b1876ca3b04046fb85ca3b0406f5965ca3b04046bb84ca3b0406f1964ca3b040632987c63b040469985c63b04062e987c53b0406baa96c53b04062a987c43b0406b6a96c43b04043f985c43b0406e196ca53a0406bf96c653a040435b8ca43a0406bb96ca43a0406a785b963a0406a574b963a0406a354b963a0406a4964a53b0405f4875963b0405f2874963b040429854963b0405ee874953b0406615ec876943b0405ea875943b0405e8879543a040674a96d32b0401ad85dc92a04067f965ca2b0405b5865ca2b04066ca96c32b040679964c32b04067796ca42a04067596ca32a04066175b962a04063f74b962a04066096a432a0405b0875962b0405ab865962b0405ac874962b0403e3854962b0405a8875942b0405fb5a6876932b0405a4875932b0405a2874932b0403b9854932b04057e879432a0403b5859432a040628a96dc1b0405ed876dc1b040638932dc1b040636632dc1b04063432dc61a0405e5876ca1b04062b965ca1b040629964ca1b040627963ca1b04053d863ca1b040623962ca1b040539862ca1b040624932ca1b040622632ca1b040620532ca1b0405fe432ca1b04053a987c61b0405fa932c61b0405f8732c61b0405f6532c61b0405f4432c61b0405bea96c51b0405f0632c51b0405baa96c41b0405ec632c41b0405b6a96c31b0405e396c651a0405e1) (cond (Nat.blt j 7) 0x101696e1b656c101dc261f596c101686e372968100cd55fee372568100ccea372568100cc6df72568100cbe1f725681015dee36a568100cc6a771d681015cee3719681015c6e3699681015bee3659681015b6e361968101f9aa5b296c101cda61f196c1015a6e329968101fdbb6bf12c101efaa5bf12c101ed1fcbb73e92c101ec9fc3b73d92c101fbbb63d92c101edaa5b712c101dee1db712c1014dee17712c1014d6e1b692c100ba54cee372528100b9ea372528100b961f72528100b8e17725281014aee36a5281014a6e37192810149ee369928101496e37152810148ee369528101df2a5b292c101486e1b292c101cfe1db292c101e96597292c101dd2a5b152c1013e6e329928101dfe5b29528101dae16e5928101da5d6e5928101af21d6592c101dfbb6bf0ec101df3b67f0ec101d92a5bf0ec101ce9de3b73e8ec101ddbb67e8ec101cd9dd3b73d8ec101dcbb67d8ec101dc3b63d8ec101ce2a5bb0ec101cdaa5b70ec101bee1db70ec1012dee1770ec1012ee61758ec1009a52cee3724e810099ea3724e81009961f724e810098e17724e810098613724e81008fd53724e810098ea771ce81009861771ce81008fe1371ce81008f5d371ce81011fee3718e81011f6e3698e81011eee3618e81011e6e3714e81011eee7710e81011d6e3710e8101bbaa5b28ec1011cee1b28ec1 0x10fe874805d0a586c1054210805d5258ac1954d62b05abe1fb6568100ea95c31b06a5718ec10b95108042e54c60100c510107d94c424192dc50a042d800b93208042e0c82012f71af01ec9791ed98d803fb2941639062d17b4c84bf4c952e53ad39d3c4030c40c10a207e1240b81a400ed98405a959cd9a5aedac5a8511d5bc8e4150c820177271d5258ec167d0075402061f719681654c10b0406b10743208055d15b159803195141a9dc64a044b21f7192810b8430804381aa13943c10b042e150e0122a1240753208043b614e0152e00f8dbe5aac037245015b000c9103058cb042c1732910b050c9842c1532610b0403190d4100c653505bb43f42ce1f718e810b84328042e14ca010ed8748043b61d6013aa85dc63a047ec4c41d50c2010ed8548041d0c42014b20018acedfca8a040062abb7f2628101de018a8edfa98a040776ebfa98a04006293b6bf1ac10018a2ed9fc6b040061abaa7f1ac1001868da9fc6b040061f3b63f1ac101ed6a5ff1ac100183a061e3b73e9ac1001827a87ec6b040060faa7b69a8101eb6a5f71ac1001821a87dc6b0407ff7aa987dc6b040061b3b6bf16c100186aed9fc5b040061a3b63f16c1001830a96fc5b040060981864edcfa5b0400618bb67e96c100182206183b73d96c100183eedaf65b040060f3b67d96c100183aed8f65b0400608aa5b716c1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x101efc18696e96e76b56b74a5231a9dc63a059998d1dc0890197b4746e4521960b065770ca815ee3b656812ed0b85218043ca1770ca81012883724ca0123f4730ed8528041c0f900060ed2951fc186370183f6bf0ab6e35c2f8193b66d602fc1835060cc18310aa060dcf9c1b9437d6d2061b83c5cc53e52ed2c59bc3b60ca013e80648418ef062fdec018f37660638dcf10009310306a4f586c17a837c23823464fc93a0597f24e810e40e50b83108046944d4afc7d60f71068183dc51a04398031040c100c5103042e504201077a94c61b06a57186c17326fa3e0543961b041d50ca01011d4182b46f060bdabc2b98f42bc1821060cc1e818277aa77186814a0062bdcb018b34aa062fdcd818e34e8063c5e9018f352606498192807a6b2a9c621a04192900ec61404183b63c00d62150403fb254100dc71404031c40c17fe36600ec9820403fa61017faa97c61b05aedb9403fb25c10b6060982e4c420100c3101041bc03b0c501a9dc31a0418bd1e863a66c63fd92a042e484201a92d31b05f9dd7336e500d95210552e807421080550a4c6c1202945da50b186c1737a94c63b042e50c2010b94318040310c041324b71028116001bedfac031840c12ba1ae07521080654b186c13740fc0b85208042e150a0136e2760754108041d50c60100c410107d90c424152dc40a044d4072c 0x1601934060f5e9c590ac41884a42d85983fa1d60120ef21fb64e81b8ed93a058060a8489c4623a67aa6ac1a24ee6a45340f4932c60b06a5f192c143c009874105edc3b610a01064fd290ad04f007315fb0753b7062cdcccec418ab062dc3f1ffdda93dc1b05b897d82c0b185f01addc9da1ae18cb102c10ee0ea6ab0ed87ed94a061fb192811ff7819647b77ed66f7c2e50ca010018a9062b5cb4ac41bceac18b10f97316795b1529732c60b06a7190e817fba97d63b05da9d8039c38c3988982c9fa1a79d650c68100ab1bd1bd9bc89c0185fe19d2a5f70ec1066e92cdeddc86582c187dc32a04183900192b7a20667fa3a829c881832066b57b018a47243a277a4307ba062a06b0db03c8312d06000d953504e3a50b37ef6c072006289c88190e8018a6064a5e81fe0e9881aa241f4532642485ed93a041d4c42013a215fb3aa4c424100182c0669d798d99fd0b0fe854805084c942b52e59ede948e5be41b8072c4e006280192377a79fc8e8003594d411a300ed982041d43a1d880261d441009754705bd8182606685780d8018786f837676e4247ae061c01820a9ed63a05a9d6ecf0b00a73633fb952dc1b041f037214a010fe852805007b0fd0a785ed94a0650b586c17b0a94d63b054a50c68111de217190e811bf4eb669218c7102c103190c42410a30e31b8638a9dc43a050c7182c1) (cond (Nat.blt j 11) 0x130500a97540402e5d5010629c7c45a9bcdd47182c100192106495e945c5ea47066a818231680d45fd5bfa95c62b0459845c877a0018a7066a14651c20b042e54820172da95dc2b040063ec18ff77f16b7a36f75fb223063bd794336b539061d4016c56c064ac0063e5dec18f52d99529418fd77d1697a129ba58856dd5e55bc19e013fa95c64b04197da97c65b0419e006681fe5fa5fb458c2e550e0135b89293d94c8241532c60b04186a1f400c5435061f714e81a9dc53a049ec5fc186117d3e17cbd43ec1891ec0063c1dc818ec0062102058ec18f377313f7771bda9dc65a05f911f018640d8987d98916e1688cf8a9018687fa43c4ec17917717c2743be17a0f884dc63a051dde001975060b1fb994b0c2c167d6f10b9532806a5770ec10018e8063b1db02b8fa818e4063c04e1dc1da8197306089ed018284419af6f633c2ba2bc009631705694018c40015b86387266ec1b81b423a3a44f80711387fa7aa7a0060c0394a3b22a60c3e91b81d42ac2984a4490ed83c03c4e0fd85dc64a040061f90858c2c1521630b04707542180403194941a9dc62a04ec47ec18751710a0921c30b04dd80061ddeb45b03f840fd718870c2c1061d21f718a81003e590b0c6c1060844d40062e01932778062f1cf01f8ee9ec91a1e91190025d84c1062fc49dcfdce419a0062841869060c419e43bf623 0x10a7063c818aa3b42b463200193f0658df8d1a4fd418f900c62150575418384d24ec062d01878306b9f9821ed0a41e9063d840bd063c15c0cc9d900594060dd3b419e806394031945412781e906581f81198fc93a018ae7be4281c18ee00c6315047aea3718e8100ed8520403b6a0810bf00fea84040064d8d067841876064e9ee8699ef9d90ea8ca81d58a1cf02dd486012a92f3061fc1c802c186e24025d49c1064ddeddc8d7c41a6a067e818ad0c2c958d5a5e8c18eb0628cbfc2cc036a4cc11e13200ee016c419e6060f57bc19f862d068b5c841a68288060ad385ff4186b064d5ed443fd3b92f11650b75328052e05949903d4981fc86f4fe12d83cc4e82d51d150a586c1061fc598eecac45a04ec39c18710019635ec067d418f87365ae0678c183a067dd8a81a2a1c192a7621418280c025d4dc14bb0628dfe42e819317b1062cdff46f05b8cb45b51c45b0187d061d43d8ab44bc4e4186f0e10e50a900192c06699f81fb050c18264bc4b8076064c1ec05f1ed02e1f9819a97241fa1b96fc6346285ea5ac068a019f3a97c63b041e819f4061fc1ec18311770a4565066e93fccd46dc6f4cdcff41f05ad2d40066803064b9eb82288105c40064a4206494192d7ad1797b10fc144f1cec0064b1eb0196942a634177009844062ac7d466f700197c064a9ea8192e0ec4287c982a57706c1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x17fa0698cda9bb9ba91c10d818c0065dc1ab307006e061c41b01ad49418ed0618c49018b1065065edfec79dffdfe4898889fa418f13eb36936b6696e97b777d2eb4355a90bb063840065d81bc1972506a5ea1eb1eb81b4187006b06a524063b018621237f8066d41c4c065e9fe819b71e67fe0a86e22c1936063f01866060d08946dc9808846d81806d438418be0ec098e08d018f06f4003a838650b706c147a062d818e4a94dc1b04399d6504281759310a0430648cf94d9598dddcb959070c2c1063e80126fe6310905db2a5398ec12e10e9061e449407ee065065a01f9ae0a17f77e7a4063061993f019f7062b018380629819ab06700fe96504196f7ef066b10dc5fd3cc3e818a71301c18fd06394fcdb9c41f84f11fba85e63b043bff18c42414c89c6b069c4810e5d9c5ccaf5b061d4ca46804004a0a9089bf194864100288fc9ca84ec006595e7e7065841ddac50c45e53b44a818a170187f0c5e1ddc3d1df41831065a5fa419a61b57ed7733b93376270a06377a51251a8a8ed95a04ae0e062b86890d05b960ac17b0a000196371a060f53cc19ee063ac182f0659df9c6cdfac8411b49fcfe47c050d0bc6e45dc7c53ad0cc4a05b47cd5245e818f507f3b700c6415058d018ec2b60019610c19657e546b3f7698060ed6553bc18b7060b43b86c5fa418311f01a21ec1a11c0318c5c1 0x1064dc53a11b646d062bc37215201a85c63b0617298e8127262018186801894187b0dc875806a1f18ec187ca63a049b97f32a7d8ec10618c0064c9ea835ee060a01928ea9f63b040630062e0193027673426063e063888fdb915881928624061c0187a066c9ea09b8196806b8dc8047ee7ec07d3e633c2f2a9ec65a06a7b19281548897e8c2062603721f55e8061a87d041f31418fc43e00192d2737316e1621062a558419293fd269061b4187762d068f18ec1a6c53f7a526b065941ae06fd069f07fcf5f92c3a8e490cc712afea943904cd88f979843701f3061a07cadf6a52811f00b743080418f843a00187b061fc6910dd0ec28079adf6a56810a0061c06e11d80635062e5dfd0ca582c1f6432090418afea9f64b040623062addedce54ca582c1ea9f65b0418a1018801a2f0bd23314af806b3531063dd7fc18a7068b97dc600eda8604e8876f8061891f06e14b018e02b6ea8f65b046e1ccc18bd0bafea9539040066847c419a50608c1829060949b419e2067b41e8197d52d063cc70a800eda84057c89919f9989898036a0cc100da8730418f8062a8db818b406199bf1fb91bb63b18e811a77b352706384036a10c12fa2ee1a873e062f91e86a40074527063b419777fd072068981875061f54ad97b37b11851018f57ed225a8ec63a04ad819089c48617b18e81001978087a01820) (cond (Nat.blt j 15) 0x45f80261cc41068c02981bc645ed1299a668062c050fc23326c00b85220418bf077064f49e6d76a52810b543280402ba066c81b2f76c129068b02881aef06b00eda91056065e56a48d53b539c18f1062dd484277f0f722e0639418bb0712621c9852ac98019690019302b8066c01b2d76a4e6062d93b018f000986210419770064320040219094106ba922e32e10638418b7b7d864a048f42dd0ca0123b4a523a0658c0063b81a6c06b9c02a18cc100865300402594d41009853104196e2ae5a8063e802550d810ddcc1a2ea9fc64a04aa9ee119819207aa3600169418f72ab0668c1b2073d06b808067f41cdc0837b50018f41caa819a406bfdcf01a2f065b1dc83e418fe063f1cb99e17c8cc89fc6676061f19f0a9985018b0064b92f95e889802a9a95f64b0418ead8ea95a055fce0d8c41879ca9f64b04a8944018ac064a92e95d88880635510485f52e55d488406342a4065f81af9736066f81a2906599db001884041629060f4183b62b06095f95fac18ed063dc186524186b2f12881d1dc780eac18a94040c1961461f2a4e8127e7be015dd88c18bf7bf001b242a0fa9310904b065d4193d00973110588019667bc018b418b3187209e589dee4186f001a3e62c27c064f9889ef818e6060f8183400f653504ba43614ca016227e2063b81862060d019ff7620097603057dd7ec1931 0x613294e816b91c1979065a429818277cdec942f0d9543804c881862001aef6bd1bf667065cc1975067ac3721ce0166e62220196a065d8bf8182817e87ca65a0418fd6b501ad81b39067b096220dc953804196b0688c1b7e55156127b284065cc1963671060f402590541524065f018362f995ca64a045e1ac418f9017e81af3009651505b8d366b47d065e4aec2063ddc9d08c197b17b01ba9b81081098197aa5432090406a806390196c080061959b418f3060dc05f21b909dc1af8406bb4da0196a7f8001b2e067840190c8812ef3ec17a2f2000150c8015ac542c61b0613714e813ec2ee01aa43721d2012ee2eb7686b65a887c653a045b9fbccfc0067b81b6b0096215057a41b2a06c9819b506385300b95300419363c706ba41ae1060e1dd1bd9ae1ad003194dc1679635065a51b45a419b12a93f187da63a04196600a6435050c9942c13e02e42613698e812eb2e51a85275e1261001ab01a0628064d0032a55417bf06af819370649c18af2bf7e563513f337ca9f65b05dc8192a06581788af419aa13d87da53a044f9ffe95318ec13be2be84da53a0422e52bf1a25215bb23b001daa1318ec1063dc19734ff5b9239000194c80116465b532a041ab3016ec9c4ae0d8c066e069d018fe00ba63204192113006bd9e2e1066e41b3677306c9c8c1dbc0372498106680bb64dc2b041abe)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4dc0214842013f23fe7ea3aa2f70618819fc95ca63a04c9dc8c196b01c801960067b0201b9418e3062b41969005068d0906e941a7006fac28847e673e62806dcc19ea062810ba1f710e8185dc43a04daca856a1990bc00181ba2069b41be807f36636b36a2a05a76632ef001b347222246ae0678019e266600873230599c19819af0dad41a819e53622280658c187f6fb87ca64a04076546906585cd4006cc1be81b7d069a01be307a2201bd06b81ca0db83adc884d83fc2d8036a5d81450521068acdad98c19ab0dc973805d8003ea5d4100fc97505ab8182c060a818c19be1836a6061d019b8a97f64b04000743220534bd00d87460401403729cc1064d9bf0d82a171cec1a84c73b041978067b95f18d0ba806f184ca73a061729ce81403a18c55e4b9c0081b6d06880cf81ae3060982b41f4006bbc8623067cc032d8c4100b6326041b6a067f41dc02d9494100ba656042e94ca0133806af4182000a6537046981aa90ff0e807f06c986d8cb01d4f9c19296e101b981b65068c01bab062067e18a8462e065e1528d1a506aa0cd83f81abb1439dff8182607e061064a1bc867d5b8aa18a0720306c8d16f40d8432805701b81b901b63067d882ccd01ab97fc6280085323046881aa50fb0e407b7819256ef62b065d403ea5541060891068b01ba77a1f294e81695a4a8d88c37210a01 0x15a95ef84ca63a04bc42952f1a98584cf058dcd81a7201d8c206695cf418e907e06f881a7560e959e41a690780790ef07a06e888c9706ab41c280bf0fe2543a80660b53ab26c3ad6a55a75ed33b2f0065bd2ec580589bf41a71735001f41be1069d173a4678069a01dc1e03b81e41ba1231581aac0709c2f83f484ce9c19420b43aa26b3ac6a45a65ec33a2ef4ba3a93a5069c1aa1cd019f0063c8007c6770699c1d81dc1be0069cc3b41e01ba023033f067941a33543f0606ec09c0c981a3b58e8c1aab070982f4748e9819018e9060841c302855a53300b8540804ea87a94893e98f98f01a6c069a07baa4f182c1066c5d524c2c1067990b0e91798c8019667262b44e22b82b701ff418e5459cc1a6307207306ef01a6f0f800b6425041bab26b321068d81aa6070842e002590941781d8ba00150c9814b23a108cc99f0bf898d1c91b81a3a37e3314fe066d98e07a01a66001b65070a0306ee01a6b06585c85cad2f49c41a6506aa479c9c01a25001b6406380031d80c17eb7f706ed81a6900c952504900c95450655318ac12e12f84ac32c37b064f1bf2487182c17254b726b06a841a3f06aeea4b182c11e00097201041aa7001baf06988fe1091290ec02150ca010619e55318ec11819b272832c065c00068663068cc18818c1bac068fc2e41901b6c1fc006532204db99c051c0214c981) (cond (Nat.blt j 19) 0x16e30709819af06acc19b506af419317ff7e17b776b5e15bb0678419bb06afd69c1aa32a2141afb661109a8fec18256128c19ab32462785ca32a041afc1a3634201bfd5aafa943090460019019b206ae9ef96f819be4db80192e7687fc7b45b8066e01abc5a406a809fc01d4840106bdd8f5ff4606be5f2a047b32085dc62a04fc18c0406fc569a50f282c1216430a04006a953ec9e49ec006ae0026184410ed861805c066a81ab206499d81fd1eb16c019b006ad15f01a782777b65b6066d9d98b06fec19a40fc7625fc066814825b70ca8186dc32a043b6586014750b86218053f8bd55c93921764ca81086432804f915e95218ca8106bdd3c41d508201006420104006fc4197a624069f819a006a981aa87ec1c1ae80076212041ae50c19b7063edfa5ced7c4197500fa935053d0f90ab0eec000ca937057a01974065c0196e4fe4f0066b8f893b0ee61f68ca810019e61ddab29884241066c5fac19350ced8efceed3b5fbc196b22a1f0cac106af80064cc306af49ae1f698a812697e4064a819a84f80047e94f9068dc19292a273501da859c1b67066b018f07be72a621ca0b0558485d8c28106ae099a1f298a813aefa6210904ed81b3b001b7176567b069ac1be407a06abc1a7707b070a83842803c5a07c3a706e908d191200b82d63aa1019a773f0c18ed3e53c187d0e51604b513e3a9 0x407f50709c1ba978afc5c59cc1a636791f2069f4018840010b0061a8b064c1173a0063202041b21241a35065e418b10619c18295eb62953d68fad306bce1f2a5281874ca3b0442c6bd7c6df71928106bc990b286c1010cb282c1064f403ea51414f243c0e8433001bfd009763705cc01af806df932b416666e0698018665f6061d05061e14c13d81a260d0c53e04064e0193c4ec87da43a0404384344ec060c0193607643280403c1b7a2b016266a069b81922009632704b3bd061841be20096315059881a32068e81ae6006432107299086411d09d8c68106b841abf110a0a810b4183bca8743906df65928117d001c6307a060d0af61f699281062d41835569067e40068c81e01832060e8183c068e10a108d5a8aec18b40151d8ca81754932b041837068ac006bb81d0182e070cd80678819bc06ba81ae80636f03819fa067065f978179019ba0679819ec06bb0186006ac0abd206ca19b8513462e066d819b456453600fc4350419f34274b9531621b68ca8196da32a05a652b539d4c4cb9c6c18633ff4d9a40065e96f019e206ba0183c06ab0aac183006ec41b260660d20709c1862ca94309050001aaa00a6525041b23068ed8ec1a3714fec332a4a54a7654c32b041828066b819ec53c00a85da62a04aac1826065b019ea53a009b0ff4fe4182752b4a5066a4c9aa170cac101eac19d6)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1535341b6b2e0062fc1ae152fb7d965a041ab06b63f8542631b050932a150e413e1072066881b36538001c3d4a33dd9c1b2306f9c1f0bf46bc3bc1cf006db5ddc7cc1cb806d8c1969070912bd2c5284036e1841b5d863a057f41abf06a8d0dddddd4a586c106cf81b26636670061f94b861bc1bd2b9009652505ad402e19581b7d865a041ab747206a9c7b1ab47a0ee8fbd9c719508641100fc532090419744bc06b90000654200596150a813f652101dc0306b887ac0070dc1bb906e2ef1a10e1061edda4c9cfc5aa5106cddbe4193b72f0638c18f70699c1c22064fc77b176f06b941ae1181a614795ef42b0f190c82414381e946b474002fc1b0fbcf06cd41939061e5cb418f515db41abf101a3f4776f7063841a6507080193d06fd003f2a54106ed8bb05f9a981a78073a43e4b06b985ac24696d1c18c0052f1a07b506cbc043352c065f01ae4001a0facb06cc42edbcc18bd069841bfc064e41bb306e840318c14100c61010419e76bd2e71796a1069c48d41933475061cc1a734a567b0f41706b51b617d464158fc1846ed1c41a39369477b7ea94a07aff6a2810feb7580400623e50b5141b2b064bdbb418b7068ec1bf6064cc6c81bad2e317567d06a841ce00f0008532404186e070fc1af843c0d1f81a3446c17a85da63a04c81185ce5a84fbc006ea9f2e0172069c81a683ed3ef3ee 0x1004e419b34fb06cadf8c1bab7a3065acf070c4398d9c7e5f841b7522952f063b419bb06d8cd919acd8d38d28d7ad6fdc941b6143f0787bf4e13a61f4001c3006f9956a4081b7452e064881901be8001be50a706dc5a9c1a3f070bd406f8c1c70341dc390d95eb47dc4dc18f11b206d581cba06c94c06fe41b7d5f300643010538c406643c72206fd938129d2a21f699681654c30b0418f0068d81ab4624001cc2e550a01132a550e4146406d9d4f559654b0c6c1620065b0006f7b314fc04bc18e95a33674614190b0c2c1068c215370ec10018fe574487001adebc1b630708c2e0ce47ac4ac18e54bf07191d0669c1ba10ac07b201b65612f41c6048b563247063ad9ed2eea1f196c106bb9bd90c1a43da85c64b07f190864100fc645041b6dfc431090418f8300061a52e41c3e065125062fd7066841b7b06ff4298018c4081452d81c392c37194a01fa6521905e994e90d03719520107106ceceb42b8cbc7841aa7062e4187b060fd9ec6ac6f9bb509d1434005420206172a528185ca64a041dfe9908241fa43109041b62526431a058fc0070ccac003f194c100fc655041b3400fa6570418e106e9fe94c4241fc53109059a59841865069ec04a8070b46065c01b6a06406cb8bdc18b207506fb0284c8819600076320041b650640654dddc1b2b1b306ff41bfb66163d062ec18a5) (cond (Nat.blt j 23) 0x5ac81af8064a8006fa45c419eb06f9c3841bab071a43c81b82c5fd419d0c83f8dfc8c4192b4fa1b2081af7064f41bad06cfcc9d38d3edcf51dc285290ea41a81ac1bb706c0658c1dc0062d02c1fd12883801baa071a03c41b4198ff03f4df88c05c0192a068e81928061d066b006eb01b3e652ca0b041d5385acc64f962b4fc73b1d1d52881fc0062c82b9fc81910bcfe81c660fb37c22e16e064a01ca71c1af406bc01a38065c0192600fca6705e941be30ee0bd069d41a81ba70746e306d5a506b4bf0065323053d53d86b5ce10c7282c147107107b6af0064303051f58993de15328ec1001cae072842a01c600f53767be22816806489106698ca80318c4c106ef51d819a37b1067841a75065e54a5dac1afd07c06e85bacf1e207d066073a878c1b6506cd484e333437a281bab46d1d68d5fd6856ec2813fc021d50410ba5428041ae55b52948c1b6d06dec290fc10d8be9b9695370ec106bb03ad50a01ebfda5a0400ee16128197f06edc19bb7ab065cc1c39323470069bdd9428548c1af707606dec1c7a24181b94dbc8841dc1b3f08cb9edc6f01ce43741119c19bd7e55d08818fb4ea7e30af1a23e24f9581ae106da57f462f806ca51d0cbc07ec067b81b36a9fc65a040501c360eb36c1fe72a72206c881b204e8a87dc5b04ae494f94f506af6a5758ec14fab7ea95a042943fadd201 0x5a060ac1f51a069c1961071fc1c6d06ff4cf9c9c3b81a250ef06ad5eac3073994fc1b2706c06ef41b6f4323754ba06533cebfa95a041b2e003cd6fd4b80101b7206e881be00e4060a01e91941c7c1313b22641a4064f8e060c01a32062800258c941068841b795bb2303b206ead8fc1b2333a53b4fe00b8544049a01a6a52a001dc1c7912e3af26107481006fe4706c9c6064dc1a27074f01bab094addb529c47236330ff0699403c1bf8073fc606c985068981ce1230061d81bf2071e04b43c46809a8206fd83c9bb019660bb5a457006c800074a1fa419fd066c498968c18f306bfc022e06e98187806f90406c901cbf14d070b8607417e0609018721213eb06f89ca13cc206fd1fa019fc066c16881afe53662226452600c06fd41cfc00ca957041a2207595ba019620b75a006bf0193856c62026852400025945c1241c2a0095315048a4186f06fac1bf106f071c4498e9c8e43a85e4197b063cc18e97b17b362906fbc3ac1ba36ed3a3115c453a45ff16152357376547f7ff3e6194843ec8a81bbf001b81c701253a6238067903a45e01932067c82981bee0ea06fa86006532104182306ecc1d428019f96e306bf418f10639d89dbac1ba1fa5320904e815b97f25b714e813a013d4ff56f76147b7fb3e284d953a053f03d88941bba002cc5cc192d06fac35ab32906ebc200193e))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x106884032504c10628819b8060f803250cc163306acc18f10658c19eb0629d94b106c14746204fa571527610a0614f286c185ca43a041bff0ea773466004067a001c2067b4018edc0141de00040779000c1d350097617040072d46f43f43067cc19ab627060ac03190c41070c84f5cb02e41b62064d8189cd81bf80e10e2003ec183f0b147c1bb065d4191b06fdc1bb900c653104306d8019bc7f2652ca1b05fcc1c2f5f106a5621fa00185806ed81bf4074f41ac2b83e06e01972073e520c1d6506ff01b7a56233456e57407f094a82908069995c019f43eb06ce093ec3a507e001d2d5c1bf30f744183b0ad4781b7065c4ff41bf106ecc1ba3127062944981c2d5a1068d41b374d5bc0073ddf0f6060e81cae1633e42761b6065c018347a24bc218a05074bc1bf04e80eb527641a0549d0428106dab2990424157d13b06ccd5ac01b2065b04fc1caa3e027277e4b8114a82a018383ff6d206fb83c81cf330f52407e652c31b055a419ed06cc61d770ec162052c06ee080f10029418353fc60f06fac3bc1cf02418334701af065a54e8c10183d06ebc032a51410f3069901b2e5665e85371ef85da43a041a3f5f3002883b61ca0153650b06f9c3ade94307588197dca94319042c00481cea07f060bcfd86241b77074b81bef06ec59951e8212a0770b9011201d2d3bb06f903a329948641 0x10729e1cf286c1001dc1c0193b065103718c201077c40065d41c77067a41a3306bedee5ccc183f931ca0b04b426310a05dac7f0dc1bac0075e81ac1972112e8182a00c8657044ac19e5068bc1dbc771943ca1b044c80068065bd6066941a2d06bd41e3a0619dd85cfd5072bc1c6706fe40194844107206bc8183c6625a548c077841db9060d81ae27b62474b6063a14a19068125ad4010c40c1326410a041d8c42010b8632804183500184e06fc81aec068981c6006c63c57f306076ecf061816b4994197e060852ca1b041ab74e417c5b7001966065f01aec56b56c57e1a206389e9a507282c1362076410805ab80063701963078c01a2106ae437210e01842ca1b048060e43710c20106b981924064e81cbe071881c240e717206af95fc192067e5780b8420805dfccf01823260427610a041c3e00193d0c1bf7064dc19fb06a8c37214e01063d01824070803ec1aba001967065c419f906085a9c18f1070841bff06af5ab404c1966065c00371910106bbc1a2b0678c031900c100c64130403190cc1072d1aa021c18ee06fc1a881dad06ff05c01ab80019315419bf061947258ec1dfe081aa50f67ed078a48b00501930064d06068987062a018b0066f8806ae818f8065a9da9da01cb653a006310104c9d8428146f07181df21f290e8132e010064b01930241c6407b070a003725101) (cond (Nat.blt j 27) 0x41b6c0784019df0a0060072d880654328040150c8812ab2b637a730005421205bced7719281072e96c003190dc11f3062d41ce3073cdf8418ab1a3526310a044c800bf0b806006d9419a3068cc1a7d133793201a4193d1c18ed17b6b31790065103041c46a89fd485842c1062ad5fd51d84281060f01c64070d8193cb7dc65a042dd44201002e42dc1b3f0633ac073fc1e7c0619c19e5065f429c1d3b7e90063103041fc1a83710ca01069d41df00bb00ca950041cae061f04841d22073a94c7282c117c06f9403150dc12f366807621080588d1e9bd43ec18a10628c3b618a015f85f60ed9628061b714e81060e0c9d9982e18c6015714b8671428651a0400a67c1a6b06ccc5077982c41ca5061cc3e01d63064fc1e39951ca0b041cba063063e018760b73108041cbd061fcbf6df718e812e60709018f87e45f5002a41bf10a2066a41a6728032e15c1b52ca1b041c77061641b2d065ac19a10dc6538045899e899d5d1518c4281061bc1cb7061e6d7718e810b53108041e97a178c1aef5b47e52fc0619cba41e41c79001ec1ca6571654ca3b059d40076a019a00a0079481a3e06c9904e8379062b8192606de93061b8182a5783c1ca21b26be5e42837e430186a0d5420804d001f8197e066801b24065881a3c5a952b054310805bd610f286c137900c874704183f0dc7418041a401d0c441 0x1063e000688c1c65781a7706b84607bdd7bc207a8018ed063d42e818b37fb420003edd07ba43a5cc95ec20e006b801d340619818f60a537433e001a21701eea53e0e8068dc1a7506afc1ba7079b01821063a4190c42010b1062e0186a063e01e373fd071b9daadf710e81066cc2f01d41d2d0bb065d400fe0f7071801ab0641d72061c81ba4067881a34069c83b02a02a41ee10758818b20d7d93d8fb0aa419e4076a1dd81876061e82190860106ff5d94aa9df5566d2a05c00fc077ac1c3e06e8829819a0065e9707b941d68069c0032e8cc1066fc19a32402150cc1006543105fddfe42ec1d770bc0064101041cf85e8065e9d52e8ec10075433042dd0420107196dd328ec1003cc19f3070d41b790ba15d165066ddc067b41a290699c43f07eb73d2330764318041cf27f22f3221073d0600a64230400f0095f41b7607a07accb066d01a2606281da16f01e633be101d7a061a800ef0ed06dd41e4f881d350689419b30bd075c4182507ac81ee1281eb60ad0094321041c24079856e8884187a003b419ed0e606dcc1dc1eb0066c56069841aab57a09fb41cef7657631ff3ea070edf947f88b4eac1ced1fd003b019ec069f870758018600b306dc819b0068888989cdcd9cd0fa4187c5b83bafa4210905087282c10b86208047fa1b710a816380ed8658040070b82fc2b419fc068e81aa4)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x5cc8036e14c12a207bb81b79141d79063e41ca73c1873074c41cf506cec6d81e21077bc1db7075fc61f294c4241232071e002950d416f56f90b77ad3ef19abc1b6f0b9063edbdd8ac7066e55c883f124a0722c1de77b7017079e8585e062136077a89fc1eeb06dd8025cc8c1075d418f57f30728cb061bc1f3967e1a2281cf122307aa81b371b2763077f41deb076cc1d7b06ea72a544241ca95309048b41c7323b6f10b36b53eb96da53a041b6a6aa0b4063b1bc989803654d01066cd5b21364c6813ea0b84108042e10c601069c543109041dbd7ad00d441cb65d4404dd812c077801ee1ca93109041b6b07cbc018c814162b2a20739019bc17700b9841042e1506012fb671073801c32076e9f981c76da6ec3b04182d0a206bd401950941ca65419041bbb2230065405055940194404107cb7da65a041cae079f418e65f60782a82a1070d96b59f818aa85da32a041c2f7ad00506ca80141aff00506c880244bc1af700812e064e801c4b4193100612c064d00144ac1bff004068980372a5410020789401270689c4801c6906eb41ab9069ec19eb062075ec1879072c45420082c5907ba81d6b06694be429dbed680ba09f81b01caf062dd7cc19ed0709cad1e9d9dd6859c400ff101c6806ae01841d7a061e01cb007bbc1a7a06b90290214c42017ff2e600b8542042801ca6063b82841d36 0x41aeb076c41a37001ec1cc407c06de1fc01b3c07bd41b300a31b5063a84e41b7c076d10f41c22075a01af4074f01a3a07bddeb81cbe06af01bbc00a653505dddb99ae56f84dc19f9ca9410904017806e073ac1d41e45b41e2112a07c881efc062ac1873060ac1bad072ed2064cc1da306bc4026194410d1b0ca41cb22fc072801e2806cb01920063d0ae0c941b2a071e81ae87b000fc93505fdc2d5bacba02dc007607216a077f81eff06ea8f064c01da0060068819d03241b2c0065433059ac1b290a4077e4006d07ab01c01ac1a41d01b05a01dfc07bf5e067e02dd842012b006e9d30769c1c71077e41825072d418418a50e207ac01cef0739eddb712c1b76dc3b04adc1d77067e4206c95ef4ac029896be22e2af779001b01bc1df4075e01fcad428adf6992810018c19c1a81b41b85881df607bdc1ba21c1928075e01ae6077b81801d6c071b01df4060801cb07180649019f46600bb067e86a81841d3e07c943064a98840250c4c17eb23506c84006106306806c15e885801df407bd41ba0064981d7606b901dec0065301042e14c2017fc072b0187c07d881f3b6af06ef81d347747727b66e0ca43109057b05fc0741901841a019c1c6613c077b81df07fa072a9607bc41b7c061e8707a8dd9018fe0c1ae0ca65439041d6533f1a3072858e40079f81cb20636c1881984e81dee7f873c) (cond (Nat.blt j 31) 0x16fa27f7327380030e5541a790718f2a5d46410759800620e3081a7f341bb9075cc0401841a838910ba345fc1be273329be59d4192c075b831b2a14c64119ccc03c1886fc2d83817d47e59cdeb9eeb2550c641c654319041d68075b81bb47a4079e8182007f728068c800b90bd1fe727068c5ca1c8c1d7d07c981bb307e079e40281d6e78b6c2f02e06edf0641c5e41bbc66f06499cb17c4025d0c016f2009863105cac0150c4414a0853dc1b05be007c2dc2cc5186d960af0076431045cc1bb6007543605be81c37070fdbcdbb41c217af075bdbcb2a15064152d7266f300245aa400d5060c00081d235fb0180b03c6bc2a01d2c145b41bb03466e1070c83075daa1f192c16e97216fc0160ae0c5ac1bae2c46bf07de41bba06981d0e58ac106df41d2f002842901d2806cc818606fe6f90029ca342ad31aa1b16f05e007ba01cff0778c81351079049c01d0c4c100b7434044992ddbb01969071e400a00a41a72d0105f41dba076f01d6607cf01d24ca8731905be5b9dbd21cf706c1002941f42846908341d6307ce41d2106ddc1b756f7074e5b95bc81967002802901d3207afc18ee6b636b073f03bc1b7400407f0b2005075b00101da9003078900081ef600607e07d07507607be41ef706de81b327b00a5073806dc1abe063b04ec1b7e076d81bbe2a40c18ee073e9bacaf5bc2a1f10ec1 0x400840b11a5004511b7da63a0400c4069e00108a01bed004244903940101e37004075900101ebd004501afa0050f57e50040fe06fd000d1cc0081f65002076ec00f610928e0fa14322026b76076207d857bd6a5cf72a54c641073a54a819b9005075e0015200507e6390050f4070d40152064d00111064ec00c18c1938002078a400f00707c3941e01f7906fc01c241a40863108046b0df81f7c07e841f7f066a4021d4c4123f062901d7e3b517000970389e0ed004320204dec3070e018a207899ca88f41932075f01f75070b81c20546320a0419a53b201b072207a83a8021d4cc10853208041f781a506fa01f6f064c1bcc1d6c06ff2e3aa4e816f3068fc207c981c37070c41da7075fc1bbd0a807a8c01e55c2f81d6c)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
