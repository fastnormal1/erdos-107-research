import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,true)],[(1692,false),(1110,false)],[(1692,false)],[(1931,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002b003f2e141002a803b2e141002a02940372e0c10028c036ea1c100284036ea141001fc036ea00100280032ea10101000ed98404018032a610100400ca982040000003f0402ea610100500dba700401803b61d0100906e00db87404008900606b00db8720401002ea1cc10000003bc100ba8710400ed00d987304006400ecb6504006200cba640400bf00fc9630400bd00ec9650400bb00ec9630400b900ec9610400a000db96404007e00db96204007c0b300cb9620400b100ca9670400af00ca9620400ad00ca96004007400ba96604007200ba96304007000ba96104010036e19010000002fc100db8620401000002bc100cb867040141f40326184100400d8761040000000f042800261d94101400edc5304007c009875504007200c965504007000c96530405c02e59481001c4035d9501001bc035d9481001b4029d9501001ac029d948100000017c100edc4304006900987450400670098743040740325914101b00c9643040000006f0402e5908101b00765460406401d951010170076542040600261cd4100e00c96350403003258cc100f00765360403401d94d0100e0098725040100325894100000037c100c96230401001d949810000000bc10076524040000001f040261c54100c005321004028010c8501008004321204018010c84010040032102040000008f0400001fc1 0x100223d005ec78036e1ca01008a036e58a01006f036e18a01006e836e14a01008882e594a01006d836e10a01007f82e590a01008e01d950a01002238005a86bc36e1c601006b436e18601004f836dd4601007cc2e594601008b435d94601008ac29d946010068c36e10601004d036dd0601007a42e5906010088c1d950601005ec36e0c601004b036dcc601007842e58c601007ec1d94c601005cc36e08601006ec2e588601007d41d9486010088c368c8601008842e8c8601007fc2a0c8601007f42dcc8601007ec29cc8601007e4358c8601007dc298c8601007d4258c8601007cc218c8601007c41d8c8601007bc2d4c8601007b4294c8601007ac214c8601007a41d4c86010079c194c8601007942d0c86010078c290c860100784210c8601006fc1d0c8601006f4190c8601006ec150c8601002f848c36e1c201005ac2e5942010069429d942010059c2e590201006841d950201002b036dcc201005f41d94c201002a036dc8201004f42e588201005dc1d9482010028836dc4201005cc1d9442010068428c84201005fc1cc84201005f418c84201005ec14c84201005e410c842010048003fb714101b00fdcb40400fc00edca304017000edba704016e00edba30404c0372e981003d003b724c1005a003b6e5410059803b6e4c1001f803f2e541001f003b2e541001e8032ea441) (cond (Nat.blt j 3) 0x100cdfb728824100eafb6e4824100dd7f258824100dcfb258824100bcf2e18824100af72e548241002c4dd661d4824100daf2594824100bc66194824100ad72e50824100b9f2e10824100b932d90824100d872590824100bf7b70c824100aaf2e4c824100af72e0c824100ce7258c824100afe618c824100296610c824100bc7b728424100d97b6e4424100cbfb258424100cb72594424100ace6194424100ca72590424100c9f258c424100ab6618c4241001ce610c424100affb7084241009b72e484241009ff2e08424100bef25884241001a6610842410088c3faa6201008843f6a6201007fc3b6a6201007f43f2a6201007ec3b2a6201007e4372a6201007dc36ea620100790372e9e01007f03fb61e01007fc3fae1e010021a4007f09843f6e1e0100aa43fae5a0100226b007dc8f036e1d60100a9036e59601008e036e1960100af03b5d960100ae879c36dd960100ae0369d9601003271002272007a48b836e1d201009d836e59201008a836e19201008a036e15201006e436dd5201009b82e59520100aa035d9520100a9829d95201005e8372e8e0100226e006d87ec36e1ce010098c36e58e01007dc36e18e01005c4372d4e01007cc36e14e010069036dd4e01008e42e594e01009cc35d94e01009c429d94e01007a436e10e01005e836dd0e01008bc2e590e01009a41d950e01 (cond (Nat.blt j 4) 0x50bf2e194a41010cf26194a410119fb7290a41012efb6e50a410109ff2e10a4101097b2e10a4101287f2590a41011ffb2590a4100fff2e190a410109128e61d90a4100fef2e150a41006eb26150a41006e51f661d50a41011cf25950a4100fe661950a41010b7b728ca4101287b6e4ca4100fb7b2e0ca41007b91c7261cca410119ff258ca4101197b258ca4100f9ff218ca4100f97b218ca4100f872e18ca4100f972618ca4100f9118e61d8ca4100e9f2e54ca4100ee72e14ca41005e32614ca41005dd0ee61d4ca4100ecb2d94ca41010bf2594ca4100ed66194ca4100de72e50ca4100eaf2e10ca41005df2610ca41005dd0b661d0ca410108f2590ca4100ea66190ca410058a6150ca4100585097261d4641010bfb6e5064100fe7b259064100fdf25950641004e4ff661d4c64100fcf2594c64100cff2e50c64100fbf2590c64100eafb728864100fffb6e4864100fa7f258864100f9fb258864100d9f2e18864100cc72e54864100d8f2e1486410048cf9e61d4864100ef72594864100ca72e508641004acf8661d0864100edf25908641008c8ef7f261c24100dc7b729824100ec7fb25824100ebcdb7b725824100cbfb2e1824100da7b729424100ea7f259424100e9fb259424100e97f259024100e8fb259024100c8f2e19024100c872e15024100df725950241002fce8e61d4c241 0x132d843921b0403ac5e3879531a0403aa5e1879431a0403a85bf879521a0403a65bd879421a0405e83a45bb879321a0402f5758431a040321748621a040332738621a0402ef758421a0405be648321a0405bc548321a0405ba546321a0405b8536321a0403265a9873960b04033f5a7872960b04036e5a5871960b04033a821960b040338821950b040336821940b0402e5843920b0402e3841920b0402f5831920b0402bf843910b0403ea575879520a0403e8573879210a04057dfedba99040525edca969040523fedca59040521edca659040561fec965904053f4fdedc9659040571fedb9490404f9edca649040539fec96490405374f5edc96490404b7ecb86490404bc53bc9876490404efedca549040563edb9549040271535c9875490404acecb6549040529fc96549040527ec965490404a7cb865490404abc986549040535fedba390404fffec963904047ffcb863904047decb86390404a2521c98763904023b4ffc9875390404f5fc965390404f3ec96539040473cb865390402614f7c9874390404edfc964390404ebec9643904046bcb864390404704ef98764390402294ed98754390404e3c965439040469986543904047dfedca2904047bedca6290404bbfec96290404b9477edc9629040439ecb8629040473edca5290404e7edb95290404b1fc965290404afec96529040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1768643a040433758643a0406abdc3ec2b040139b93ec2b040137a93ec2b0406a5dcae62b040667cb8e42b040131a93e42b040663b86ca2b0406bf965ca2b04063fb84ca2b0406bb964ca2b0406b9963ca2b04063b863ca2b0406b5963c92b040637863c92b040633b85c62b040631b84c62b04062fb84c52b0406ab964c52b0406a9963c52b0404676af987c42b040627b85c42b0406a3965c42b0406a1963c42b040623863c42b0405ffb8ca62a0405fdb8ca52a0405fbb8ca42a04067796ca42a0405f7b8c942a04063c85b962a04063a84b962a04063854b962a04063683b962a04063453b962a04042987a952a04042787a942a04042587a642a0403e866b873962b0405e9863962b0403a2853962b0403ad843962b0403ad663874952b0403be661873952b0405bf863952b0403a5843952b040376854942b0403b6639873942b0405b7863942b040370853942b0403eb633879542a0403ae738652a04036b758642a0403aa738642a040623962ca1b0403f2629987c21b0405ff964c21b0405fd963c21b0405e485b961a0403ea87a421a04062c3e887a321a04062a54a321a0403785fb873961b0403765f9873941b040332854931b0403315f5875921b040573865921b04033b5f1874921b04056f864921b040328854921b0403685eb873921b040569863921b040322853921b040 0x407e1dc9e64b0407a3cb8e64b0407bddcae54b0407fdc96e54b04077aa7db84a040778a6db84a04077676db84a040774a5db84a04077275db84a04077065db84a0407ef965cb4b04076fb86ca4b04076db85ca4b0407e9965ca4b040769b86c94b0405377ed987c54b040765b86c54b040763b8ca94a0407bf96ca94a0407bd96ca84a04073db8ca64a04073bb8ca54a0407b796ca54a040737b8c954a040735b8c654a0407b196c654a0404fb76ba94a040776a8b964a040774a7b964a040772a5b964a04077085b964a04072e876a94b0404e7875a94b0404f387a964a0404f187a954a0404e17a5875964b0404ed7a3879654a0406f8a7db83a0406f676db83a0406f7b86ca3b0404bfb76ca3b040771965ca3b0406f3865ca3b0406efb84ca3b04076b964ca3b0404ee771987c63b0404ec76f987c53b0404ea76d987c43b0406e5b8ca63a0406e3b8ca53a04073f96ca53a0406bfb8ca43a0404a776ba93a040722a8b963a040720a7b963a0406fea5b963a040477875a93b0404a3874a93b0404b487a963a0404b287a653a0404b087a943a04046d731875963b04047972f874963b040468854963b04047572b874953b0406a9864953b0406a8727876943b040461725875943b0406a3865943b04043c854943b04047c6ff879653a04047a6fd879543a040465748653a04067a) (cond (Nat.blt j 8) 0x40324c941ec921090406700720638deadc956917f83fb262010a75108054b00064efb6ff2ac1019936ffb2a810198b6ebfa6c1001935edbfc9b04063edbafc9b040064c7b6fea6c1018eb6ffb268100192ddbaec9b0400608c1879cbea98a040060bf6bae1e81018c772bf9ac1018c36ebf9ac10018efec9fe6b040063b58af727f9ac10018ebec9fc6b040063a7b27e9ac10189b6ffa9a810018aedafb96a040063df6ebb1ac10018e1061ff727a9ac10018a8daeb96a0400629b63ae5a810018a4a8db96a0400628a9f6e5a81001836a7db86a0405f3dcafe5b0400639fb6ff16c1017c36e7f16c10018afc96fc5b0405ecdbfec5a0405eadbfea5a0405e8dbfca5a0405e6dbfe65a0400618f72bb16c10018b7dbaec5b040062d76e7b16c10018b3db6ec5b040062c76e7a96c100187bc96ea5b040060df72b996c10018abdbae65b0407f7cb8e65b0400629f6fb296810018a5dbec95a0400628f6faa568101fb29f6e168101fb6e1b296c1016b41871987c65b0407e9b8ca95a0407e986ca95a0407e5b8ca65a040060aaa2e59681001828a7b965a0405a187a965a040579dcafe4b040061b7b6ff12c1015db6e7f12c1001835c96f54b0400619f6ebb12c1001865db9ec4b0400618f6dbb12c100182dc96ec4b040060af25ba92c1001829c96e94b0407e5dcae64b040060e76eb992c1 (cond (Nat.blt j 9) 0x4a81fbce0a9621804decde4dac02588581ec6210905db1d89ee8c9cc94eec0214c40114025909c163160e8537a10a85218052b1485902c177901df1dac8908a82a108601061421650b040150c941627654210905ca002a506088a8d1858e4815d987fc0259098106f0a8431804dd4025484c17b94fa73916874027f7f47b0065ac02590dc15281aa2cfb9ee54310904571d88de51fdb736072018c9fed0e81d4c4201074310804f90f99cbdce4b5241761d8932ea15241060991ec18207320065201054d9086810a8520807b10842412f901bb86813f8021d504106599fe54210905da02a150a01473139016c989818bc7fb7331ec1f2006420107b190ca410a8420804ba47543621b04031950010a96548043fb152014e3ec5210905e8400065430042a150e0157b12d00991ee5dd590a85318054d5b8c99c4064bd3b7b2508241316420a0407231ec341d50c60100182b0feda78043fae96010feba7805a0692b2e9d8a41cba7639072e9d92417a54fc23a22a77b3302fe064f57b95e81d88420154df4025084c1241d9086014bf6f81b3431620b0429d0c60100ea018f37356ef20de0db9310898e4f6ec9320905458c82810067a07720a7310805490bd029d4c6015e3531620b0406e8063b0500a753605deddb4bc15b148029d4c201536210a046064b4037dcba532906e9724ec17e8 0x425b923b0fb0be013e1fc7a990ca4127b1419ab0ba9648042e994e01eca9659053c1d980066a4192612f32300dca950403fa59410dca87807f990ca41ca8e64b0401231313803b2a5c1dafec9a057854ed4cd4c53f53dce8c9941975065cddf5dbc494036a5981062fc187f061d4186d6265fa73e0da6438057acc7b03477f57e4c5421090524c3a836a55201cba642906ea7b16c100eba640405af28b0a501cfc03f6e94172b443dc4943fb256015b65305285264f24ec37823a065a1dc9d9018b5061d4186b0618d7f17c17881d90c2010db653805e9403ae1941282a194e011600fda8780447b65a7b65ec4b041d50860107b032550ca41ec54329049db6a7b16c1013e818375b677b22e4f0b86ec5b05ebbb150c24101c94196740b857606066cd5c4406298190842013beec9421904066a066c0b9018390e207100c94250419e806b2e73bf7a87784e53797b369b01db8b2e2060dcb9018610098631048f46065e002594d4153a008653005fc81876774ec9520904ec8eb9df5e061f42001b9637500183b7601a4082e819e13a83a677b77107a37454026777e067d4187a0623a15fd436210a041bc1d50c201010b819b357c0a807632080419b82e14ed73b43b142a590601262416320a041d50420100197f4f1ec94329041833011bc18fd6ef064c4accac4aac18300609836ea1e01)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x46903f80190c8c196a643a0402a591c13bbea943290407fa6b3061c019b4067f41bc6cc1fd6c4026194410da8658041866069a019b43ad06488186406e06f06c061c0ce43cde5210bf2c81b30a74870ba843806df2a1281477075eca862905d802ea15201438620a04eb03c000ba9638046b0280288e801f9c817d94c886a58281062f0288193eb7ca21a05307f3e601a9c18640689402e9958115efadf2a52815ed1b7a94e62b042e988601380067fbb2a58a414371bf994ca41e654329072a7f9ac1448eca5429047e4043e062e50c818afca9e65b042ea55201543962b06df150e810db5438047d47bff9884241c54e62b040674066f900603c2d8186437006395085842c1421620b07990842410ea76772300e6545043a11a92890d87faa57992c1061e818200ba5438048b3297992c1ca9e64b06df294e8153a962a054ea50a81eca960905086582c100d89fe419b000ea9670515637fa062dba994ca41b7ca65a041964068b41a2b23f00ca64704a081e83436063f405e7068a4cf4186e4b10e70fc0e30fd014b8cf018b1e94210907f9084241436432653e42b04dfc36a14e01061e72a3996c1b7ca93a04f1513300003fa514122213a7700ba965807b2a59241001936065fc1a260609ded419e85ab567063a01a32063881d0187eec95309050817d0cd818ef062bd091fbc36a10e01 0x418f30084321053fdbc5fa5dd41960438621a04c61882811b801086182c10e306484cdc0068a41a2f7b46b833a32e32c17c438065edbc9bd818bf62253208642180419ec065c06f3a9084241218640a04ff4192106580186b62d46f4bb00ecba5045903c43d80061b418720fecb48043fb2d6010fecba8043fb2de011e812e06e00eba9104183606a88186200feca40403b2a4c1069f01a33060f88881a1c9818e30a2066422065dc18b9b7ca95a05cb7ca64a0438830638ca385999d018e5062910fea543904ab4072e32a1418b76202ac06bcc192900fea55041d904201fe541090402f83fa065bd94e90ac10bdfea42190406fb062e019a2063ac18ba3a3fea6409069908424100a64330590e94ac123b125fea43290599adf29528100ea545049f81874a6543290508c4dc6c7257a92c1643a20b0590e886c100dc95405deffa8842410dc543806d5328ac1c54ea2b041d498c05b400eca6305ced8c56ac7ec02a590410b400a96030419654e98ac10b806712856c56a272071065d41971b7ca52a06df254e81521a60b0725798ac1530014cc1a2b06ae1a865baa4e811ac12610dc99d805317f7064e819343bdb4ca93a041ab567e00a9323046a448d9ccdbc052e0b6068983c81e06f02a05064ec19375fcea6543904ee418390790096327043fc02a588c165885fc4052a181aaf6780fd) (cond (Nat.blt j 13) 0x1246c9bb9aa928019f556a064d528819ff56c064fd9a019392ba1250658c5f01aec068d7fb1882410648dfdce8ccc57b8eca4a06e3b29681a43c62b042e90c2010ba43180695318ac113034e3cfb407f06e653e068dd89819ad668065b07136254b006e553d068d999d08c196b6a17ef4710eca8780494aa12dfec9549055a8c952a04699486582c1f642109044c02e948601ec9f64b0697250a81018d818f27e6f6543190550e582c1ec9f65b06a3255281016fdadd9cd1ac19e8535064a01a7000ba842040258c80152f0ba86380519819bb530063edef94b01a255f4065ec197d2a6fa62109053c58b418fe27f0ea635064a0584fc41ab3feca60907fb2a1a4113fb2a5a410bd43c13a13d3682f24f63b212054a962a045cc0061f0c88d88bc13c0ec1086982c1543a62b045c11ca55298ac100300fecb40530018b206a801a3526c06aa83e8d10192e063f4f9818b87b66ac66806695bf90f10e819b9066bc4b876e03623a8136270276061d83065c54914813e018ef067e4197d063b4bb8b1ae42c16c1b4b54c62b041879405cc4a44c49c58dc2fc2d02e03c039c380384ae400648018b02c18fb068cc02619041062d599419a26fb439066d9aa4433f133269069f41aa70f712b3a526d061cc9cdaf4021d084106785fb07a029d082011e93b3061d4c16f0b912d0b00019b3068bc1926 (cond (Nat.blt j 14) 0x12f074a98bbc19b96342cdb0182a0018a952700531000650f086c12fa0706774c0065c8021d904114bad48dfd403250cc1305fec4329059b419f8b86ec4b04bd418f20659007a166727d5419b0062d69dae52c10033bb7737ef062cc4066813f53ec1a01a665fd7eb064068913019911b09985063f8889fd8af17062e0f129d6e52c17717edb94ec2b04197d4fa0650698d7e9fa01841a214004692b9062d550542108043c94310904d4f72bf0029d90e0140ad58f51948fc18f7704065e0ce57d4369d46017d99aa13b0ac10047720086423041976a84b92b058b01822013f4310ad98a58fc1821180064b44d419303ac064c9db93f02a190e012b500a753404c55082812b262563b7fda86b92b040064dd0e5f8c02a1d04177006ebc029d51012a70076434047981d90c60114197e76f3a13a300a85440418f80085423072ea10a41010c54cdeec18f9063f801950cc1064e2a2d9528106da879ea2e5528119ca0186c7f8b95ec2b041960431520b050d48428107631080455ba000190c9816685fe57e57c2c031484c1064f01a6a3351b9fec21090436d90e01b64ec2b0405fb06c9c1ae837342f0639c9b41b3e7adcba9429050b10a92906e06ca50f14ac173b065a86e50bf2ea54a411aa439520a07fb14824101bbdaad9c528c1a2056d065814e4a087ec18bf3fd06c847c91ec067042c 0x101b8c6e173c2066a41827256f41aba06ae01c6e521527066f406e2066dd53c6dd6069c57ca93209072a4842412b46a6071af2a594e411bc069a019ed066e4ce9bb402e191410d75108040219048147c2b22b301aec6c0f1dffc18a1063d4028c80c10cab8218c8201071913dd3f419b301ae01a671ad3002a480c16f706880d6ad963a21b046b1eb002a4c8417f900a963504182c963a52b042c035d8c6017b0931a20b051b549428d4c6882c14f8069b53993c8a9c19be674654a21b0419b93ff01ab868c02a5894106be1bd569f2a58ca4100a9213041971061c4006bdc182a067b4cb435d4c201071b41af8060dcae819b72e8067c91a402190c0127a279001831065bc19750f60b1b8ec94a042a8a8522220a8430804abcaa418f35a9b84ec2b056a8506fbc20a506bb418dfb920cbd0bc8fe0e81f9019f30a024187a26662e001bee6a126b0f2065c42b428ce635541a66673476bb262812f22f03f637c063a9eb9ea7b943a048f4bf9f841f019f0019f89a030a10a048a0a75218054d418e52fd07a06b0def4006bac1ae775ff9ef0d0a754380418310790669c1871fec5219041c300a7520804bbffb188641b8ec65a071950c641066a819a6374063808e9888000c921304866652c2f306100196300eba81059c8182207e0659c18932306fabaec98a04b8ce7ab3462a40c369d4e01))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x152286ba94a043b158ddb6e52814503ee068881bb506eccf98cbc03fae541ed943290419fea86b94b042a19460122e3ab0af37ea75d94b04ee9bd5cdffa484241d84e92b04072c0063202041b22072d9cec1ce706bb818315bf009432705f90ed05b81cb906bec1b75071c41c6206ad435d502010ed865804361882013a27f553d06b06cd01c7d6ed062df2a50ca41fc943290725084241066e01942bd7994d0c72c86ba92a04490198ef7613b0ac1062b0bf69b610e810e80feda68049f01fc00688419f46ff06f981a6800b9841041aef06bd41ca900a653105edc1ca606bb01a25067dc7e9eed300a9325055d15f0ed8bdc2a8e29fb12f81b2900a54340418a9062b52e5300d6434052d819f606ef3b7f262810fed658043fb69601d6eb84a041d7aff2628100da87604d9019f40ad0019e86f306ba81c7e067b47c1ec419fb29eb41b3e071c81aa8068941a2334fbc689bf5afc19a700b932506a0ee4ac131db6a0e813a206f33e0019e46ef06b981c7a067a47b1eb41ae4008653105ea01964065b2a16e4ec106be9ef41aa2067fc19fd3e952920196537f6f933b0da8548041ac006781bac19e51e8067cc1b360699c19a5069e81ae2071d80194c8c12dad1ad9ac81a7b069d5298d8001d90d81178006432105ca01af57b8069f5054c8281064f4776db93a05d2ea4e810648402ea48c1 0x1001a777a206a9019300ba064b18d8192a06aa87d81cf83c1e41fc1d2d069f09fc1860060f03f02b851214602fe0da8518041aa113a069ac5d8706f981b2c518320a042c72ea0ca41001a6a069e02a0fb2976e5281a5d843a051e01bfd06ca41a9d919610868106e06f01de81b7107495ea81d3606cf46f81d295d8b818340748c180db41cff06dbc1c7e00b863504187f1c19ef067b7f24c82410b8067c17c17e01b614323736c82767a60f7a8db93a050a4f969d770ec10a754180418635ab06e881cebc94320904077306da0182906da81cfe7a3074bc1b36061e59366060b4ff42a86dc1d22401cfc06ef81c774c1cf4073c81b2806a84361952010a8654805c0ab060bc88003f2a541301a382dc905c4f6363ae1bb0ec1a86dc3b041a3a068f3aebf26c1101c220eba878072ea4ca415ed001c33cba8639043b6a1e01edfcbaa040766069b15e018ac3612407652cce01b3c7ff3ef1a9073d00324c84106ce41baf3fe3f02e3068c1be361bb0ec116400ec3250407611ccd01b3606ce01c6576f546320a05514462223806db4182e060c0cdc1a38336062982a190601a86b93b052d0ce4ad8fe000a00609c18e706da0073c069cc1b330739ddb01cf806bfc18620096322041ce05ef00c94310517f43e40738c1b2f06e94021d0c4106d81db610e8100864360401d50d8106e0ec4418be) (cond (Nat.blt j 18) 0x41961071e8eec193d3e4069b419670086321041af8073f81d20065a01cf4075bc1ba506cfc1b220db6548053ac40614a965ba92a044bdee9f809f47ac91281e93231e0ca95329059fc006bb81b3b075ac9805065f00150c8c1065fc01950c411bc06bd079419661e77bc069faa16e4ac150cf10dc5a007e806df41d67074a41bf306fc59e89072e81ab2150d859d04a996e4ac1069edec5eccb2761b25504241120064b036e55201064fc006ab81b790758c1d254760ec07e483b69d2011a9d2e4ec139b069d819667b406dfc6ff254c4241005b81b75074ff2ea14a41061151c439cd0ed654804a069c9ea1ea9eb0369d060126c06b9dd2a14e810f6064e0006bad0a4a13ad7eba6a04036a1981cba65290436995201011a02f9976e4a810ed65380403b61901010803fb5d20113074da83a0407af069dc1c6430ea81946da1aa5528163036c06edc07ad072c41cc1bf806e901ba206df8e801d38074d83802c540af1c1afc00854310420ec0be62462c4663a7001ba206fd81b7c074d82bc2b4506aed79c1b60074a81aa506acdeec1d6706db83882e43948e9ed5ddc3b2196a4ac183ba92a04646301ea02dc19fe068f0389dd08dc0069f01d3206a84a90186563b0618418790086543041bb30ac064d0284192e0be865a94b056a50fc36ea1a01a85b94b0424350ab070071941a7f (cond (Nat.blt j 19) 0x47ec3b699601067e1bc01ae6006431204196f0a531080419f80a64218069b6e52815ee4e6066f82dc6b8006ca01b351e106ceca9c1b2d064941c600678c1da9130065d4fbc2b8cc01b6e0758c47f97fb060947d81bbe2300600c2c47bc4801afd4a34e50b513f4a1d7eb86a046c523a5301826070c41bef066d800648c1c3e065cc19b9069f5ba47f41bee001b3206cc2ebf262811bd2a3066fc1da512c4b906b8c6e802e5094113e06622f00ec42504a1e647d1390d2ffb7ee9e810f906ca0006c8019630d6421804c9d1e06a4df46d76ec4b05db6a1281207bdd76a0e81538421a041c2506f8c19aa001d6e06ec04b82ac4c07b019af3a1006c835d90e014791e91ea151c46881add76a12813ae0fed75806992e4ac1067012c449d936e4a8106c0ed643804006cc81af106bf81d2a06c909c01af62818ee070a419ac1fe2f9074f41c01b377782c1bbf7a0075c83e4f98fbc1d20104f402a509410720784b55ff64ba92a051c0006cbc1afb06d06cd1df41b2126d075bc3d81af31c193b3b5063ac1c263e33ec065c41cfd7bf7eb06e807d830f407575ba94a041d52c80072064e5abc1bb47eb1e306cdb2a50824185ba94a059f52bcfc0006bd81d221f606bf09a01d6a06bb91a87981a641b41e06ac06ec4006ca41ae806bb4bc01d3406706cb9dbf2548424106ed41a3c06da002194841 0x41ba806dd01b670e6075d81d78076881da006fdc1bad06de81b6c43c067a1fd9fb9e98b98dbd19419be076cd7073841cbf072ec1a22067d81bb906edd0a55b9042810306f8419b4231069b01a6a48d65db94a043b4d4e50be52b382fc3b85e47fd2fc7c02e4928b0b85524c0072fc9b10b81a600ac001b6406e941b7106ddcb8d4072f819ff075cc1b690e306ea819e57f37a3439462066ecdb01cbc067cc1bb656b3509419fd0da7438041bb3072dc1daf7ea06fcc1d7e065b94812f07b42d8fe8506ef49a90b01a62ca95219069ee55281a6b954a041dff3a006cd52fd49480bd3c7e4d0b230006e801b3f06d90d9cf072dc19ee075e82f81ba5067810d10f41bb1566066d93f12e07a42c836994e017ed065d41d6d77d1c1d7742006eb81cb206fb81d6f066ae996e52c122700cba62041a611c01d909810e265ba94a052e53fc021884410e1207c860ab14006ce01cb00678c7c8d8019e706ea01c7e06e901cac4ed077881de0065ec2f90a01a3bfec4219072a5086411fd12e642f41a81b2b4f30fed738053e92b82f46fc2f8ecdcf6a0a81538210a072ea08641001b7206cf81b3106cd8ce41d7d06d90ac01db20b006ddd09819a842f73c7707b87e0066c81bb206d066d01ac4e41bff06c06a064b8197e071a429508601067ac1801d24073b0900da874054d86e41da706e8429d8c601))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1060a41e68381a230748158d5cd2d09151f818670065213041dc6a01aa63ced9b237740078b41d20060e419e9fc94219051ec00620a52108041cfd067f94f81bf7063f1e069f01836067801d33060901e63241d21068d01ba0111e418600731a42cec88cd4886fa9f619681a5d862a054d01aa0535001bf4074801a610e8073e819fb06ab7b6590a410842108049b89d819ed42b23322ea7d965a053f00073d81837060bdff41e3c00c94210419f6073e419380096545041935068bc19eb06a854d54f5726a601b7706a06a9f61bb12c1060d80073c81823613066a419f3073e01a37078a01bf806edc1a3d077a919e1ae55281381bf54276ba2401d0c0810a74308041cbf6ae00ba732041d6506dbc3060bc19a9069ec19a753f0852108054d91fc3993c86e488c0073b1ff419a9078e41ce44f7470069c54f5cea18a8147dcba8659040073a5fe8a06681fc01e2f1c19ea0739d1c49f01a6c069a81a6e069d94a94e94c8182a22547b06db09a86b95b068f618a810da8628043fb68e011fb001ce4060a5fd5fac1e2a00c95210419e4073a419ae068a819ac5244300d86438054ac9d41b651fe069bf61bb16c106088007381fc41ce606df41b6f0689c1db8081df606f990b48001ce306db819fa06df01cbf7f80649019b60608036194e01234069ac1a6d069c41d48420186db94a05ffc0 0x4706eb41865061ac1869060ec1ce2070f91c41c3453d72f060dd58d3e09d00071c81e35067d8196606bf97e01d35072dd6b93e43113bc18726fa070f53e1fe8072547206fe41c712459d694193d068fd3b9dfdbe41cfc101c21078d019f506bf57dc1d34072d93e3f2548241fc52109053d4186f7f7070e8016406fd96881a3c77a073bddf01cf972246f064e93adbd86066662081ba8061981864070e41c2f060c9bf13d14a93dc0070f001950dc1162068e9de01ced77a073dc44ea079f41b2cfc9210904252c06a853f81bf756c069a54d405375324fc6f8063801c2b001e81eaf074e81d34069e4183b4fc075063441c38721095f41ab54bc52a4bd001db1079074062065e1e660462074e41a78412e96913958f1bc01d33068d09e15d1c801c37075a4183a079ec4f81a3e2c1a74261301ab8271209a47dc7fc036a150107c543862b0436950e016ef4b90d7543805bc01bb0438210a075fae96810a80a50a6001baf6f9074c81a71074a94c41a29f65928155d266064985069d8af81b64181bec852b91b046001bac074a41a2a56a060c01e710749c1d2f23c43c4b123fed96219049994b41912263c654329041a722bad8ec65a041be7a3d852a041aae001a81953065a4f631433074a84bc1a2f069ac8d0556d0cca803fb24c10018c356b06e941d220618c192106a84183b067941d38) (cond (Nat.blt j 23) 0x4eb0184291dbd2f17c54e1b07599fa41bb71c1d4c820143106fd01a207627723b03caec9a4a0da841804369d52016ae070909454c435d50601418320a044c86e80070e41937077f9da52d9b5eb5326a9073801b4194e981f9507581f8d0b01bef0065211054dc19fa2e4074ec1d3d071e4ea81ab6008532104e76100854370472b32610da864804b89a9c1bfd5a3cba8629046d08f94e1886811a00d75318075fae168100192e06470df520757604ad5e2529301d377ba42306f986881c34076b7b658ca41074c81bf97630bc06a855ec70a0a4d863a046e15218c681548621a0418e0d86ec2b04ca8037706fd01c3223d06a90a9d5c03fb6920100653130693614e81062ef617b0ac1325001bf8675070c5081ca5ce41ab11ee07488406ab41aaf061e41bbb0c02150c812375612a157a5706ba001aad7370709c1ab572d4f32a556d667064fcde95bc1b3d2ee2a03ff001c2e736072cc1c6947c52a0c1bb80064211054f92eca8d5959cc1a3b076fc9f95b40061c81860070f5489ca94954e002cdb1cbd1f01c6a4c5c41df100fec97041a6800fe96705e9de941d24073e92848070f90a87076b93d83fb6a2015b433c6a863606bf019f200edca104193143e43a962a04186e0ba82180437294e0132632747232a00b4747270cd905a41a617a1073f820708ddfc1cf406bcdbeddbd99c1cbe (cond (Nat.blt j 24) 0x1101c39001eaa00eca95058fd8cd8c4c071c4a007e04cc1af8341b342fd073b41c6c0c1c702fe67afeb95290400789443a9a95dc2b048ec3b6a5a0101ecd4b48e3b6bf26c1001a7d62f635376071a763aa5a810d8c002ea54c15767af002c11fd2bc1930a95ec2b04de80071e819780ae3ec071f93ddea81abe07c62c57377e541eb90ee008654004c0718470654f32ac0f72ab1b9075d01afb060dc1da000843230418f4438652a047dc6901bbd0da8318050e148681318520a0568c007f181e315bf3839c1cf107ac9e8d3c01d58955b1ddcf802e01c770a71e52f0068d41a2d7bd7bb73f075e81d70fec532907fb18ca414fc06beda876a3b1ac1572072dc7fa12e54a81069d45f01d3000288781dd03070900258c941062edf9c1d380070e0072e41cff07aac1cfd0a00f91be06c0a742180418e1178074b01a6f06ec43065bc196d3027f5060a41be306bb4a8c011781794d8c0102f43d81a6d1f706ebc1cb6073f1de53981ad7ed5881f46ec1ba93340063203041bfa064d8193024a801aea06098029d0d015bd5e23600019647764e30685f853f0723b30ab070c01c6a0778c1e86e03cc1ab86b6062075b41a287f043906ef81862601bfc381d3f202a15060100a8542049dc9f36bf262812e00fda548056ba97618e8107e0a7410804192806588ba5633f001c3f064f41e241b107306b 0x1061bc1937063f76a7b12c11a9001ceb0098541041a6c2665fa76a072cbfb104241a7b953a0654f106c1010cc1cb0a7d963a069f614e81063d3617b12c11a0001ca806906dc0edc8d05bc1b34339074a43d819be5e0071e0a0798cc6b6141f2306c801ae406d915f0e075f56b15e41a6666a2e8fec654904ce7fae50a4100ba94305fb56e08ecab54c10edad41c01c2f62b3a9079f4e94ddc0066e81b3c23016b06cc01941b6c335074941cb473206ba19b96dd0accd9cb81a365bd6220a80d8e98917b1cc01b3a079f01ca662a23e33b0694ba5382ac3b143a318420a041c2d010a41cfd0f0063066e16e81c7207cc85a57b81af0070b3fb190a413a30819ad0a944072a073dd4ac1af206b3a1626079e0006ba41ab9fc95329041cf9066b97a8006cd41e770ed7538041ca0066c83a88a058c1b2806cb19981ced072b01af406ce15c021508601075c15fd5b1d76e52810ed853805aa41b3906ff4df4eb819670718c3509ae176a52813b5001c6f268a94dc2b0418360019a922113c06c856076d81b3d326073d838c1b2507ac41f2c075881cfc072edebc8f08f4dfc0150844156a06ab80259494106abc1bf323c0718ce98ea0615a8c1aab63d663325fec652905d5f8079a84fc18c197a066c02071d8067f27727cd86e92b04007aac8e021fb13606bed006cdcc802f548cb0738078c193d))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x17e70679c1e20ee50a810086212043fa58e01a8b942a041e2e6a7061efa57f12c10da821805ab76a3a56c1001d73064c589c1d7806d8d8a01dfa063a41f610748e59694ac1965a42b041b3906d941c21071d41825965a21b06596882c1076a0466a543a21b050e194681060c41da000e9cc61942810629c1dec0018e0077bc02990d414f2631a20b0598c0076c41e72077d11ca965090435bd635a96c54b041dad001f38073d96bdaf01aa0fca965905ae41cf907db8032a55c1ca52109041f2d062dc1e3423a066a41d74075901a296a1964a52b041d77ca64329045a94c52b04192e0ba943805142dd8ec94a04007d988d0742e135a96ec5b05cd81ce00b8ea6fc5b04dd8ea64a040062b41e2a07d881de4230065fc1d6a079881da100a96550402a594c1074e01f62073941ce1069bdfdc19353019377f9ea5210907e948424100a5213069508424173373100fa95507f288424166f6b10ad6af063c7b1be96c10d84218041ce30759363b19281643ca2b040074a81d63078ac18a0077f56f81d2f06bc81a627226f206ff12b118cff7fb150241fe5432905886942c1074f9f85e941db2063e4192d46f421a50b040072dd7a81ef9061cc0065c01dbb06eb81bac07ddc1de5072d81ef817d06d896e8490010840c100dba96050ec1e6b07cb41f2f062981d3bed9654904d218e41f94f835e6 0x4d80cfde9841d8f41d7eb8ec54a04007bfd3f400a0b1c8c1dfc076ec1fee66b136070f4c8419b706fe478d2b8c07ea436e54a017a42be4ae4aa64ba52a041d797bbeb9fc5b041d727a0075d9ea84b1936d4a8100a965606ea7f16c12abedfba6a07b5bf16c1a64b52b04036994c162f0028216f82f623106fd84ac1c323fb077ac1df1076c01fe3660066b01bee6751b8734075b849cc64b952a044d528e9ed90e816a40aa07d811e763b152816ed181fa70ba9538042e990e01ea9fc5b06993b0ac1767001da807eec1de900dba9105ccd8d99d00076981fb9078ec3b0006dddde41a731a7001fb7078e46b0a9419f00798c3fc1fee07adc1daf57b063e818f207cd81d601c1ff5077d80255094109bac1ba906e9c197d72d72f72747e0bd6706e37a712846e5f1001fec6216adf5421090418297f172b72d725ec6f54b059b5b82ea3152c11245ed001fb11a627f067a81e3d063b01f300f967d063d15d41da90a0b01fb3201c2c072981afc06be8025509c106bcc015084017267287200a10b06696bc218540a06a2e54a810ff380076858d81e28063d41e6a063dc1e74635076981da407eb01b710e1065ec1b6f071841b6d6241f70748dc8dbf4fca96529043cd5bc18ee0be07f801bfa6776fe009654105180182d6640aa0638f2d084241227fc4210904d901e30a86b42b06597b12c1) (cond (Nat.blt j 28) 0x41ba477e07ae43076e3f2a58a413a2365070f40077a01e29070d01be4064c819ea0a1ec1ee7001fb1077ac1dbb077d42865078a01de927924036ea5c177a1c30a2b8fac0250c941066841ee4070e419e737e06f841db301f06ba81aa676256a76da94a0418b1fca942907fb290a41076b40067801bfa06ef0de41dae001ffa077f81ae7681de12713e0076cc1fb2076c402a1ccc1076f82829542827077fc1f61076b81dac07fc0df02ecce81968065981c32067c01eef07b941f690c4c81bd02f5587d93982f00254c94164007fdc1ae4076f01faf076b8de8196407b8c1c68065a81dfd07fb8ce019f6077a8283c00cb6470428240a0e41f0f801f41a2f060f49ba9fc4b059bc1e62639542a072e995241cba954905a068a4cb0bb9976d0a8107a84007fc1007f84cc41c2936e769076941e2c077ac1ffe67b13f07d8019e7166071b492654a707f8c18bf2cc078f428331f326c06f8c1efe07a82ea548241307b12f02c81a3607aa506693b90c1fa7068a01da6ba9c54b0406b537323a3740036990a0106899e999c80289993810f01ef806006ef4013f07afc1c66088f81de407fdc7b08fdf0cb940078d428341eb26406fac18a572b662001fe71c1a2e07a841fba13d062d8032995c11e906abc2a4c9c19bd4b31e300cb657072d484241078c40150c841070a88fc1c24071810a41df9 (cond (Nat.blt j 29) 0x126d1e006cd5cdc1def0d86218048b430a3d01f630064310041c23076fdcb00077f0283e3a80c9a86f41b32734077b09f56c81c66073901ce8067e01f33072e05e400a6077ec283d3a70065327046ec1bac0a2a09a0036e8c810a3cc28f1074b50b81cf506afc19f507bf81f30581cb5538642a0418a2079bda8c485b942a05cc319484241730061e01d3c4ad7e077c002801ba3062bcac938d2b0197b001fc6d428a22bb3a0072809882a594e016f70a1b81c6b075841bb516d7bd2b01be67e73d0854208042f85e03b109eea310ac10e9fec42090418aa001e8ad92078ec1a07d86c0287d37b071ec8f41e7b079801dff7ff076fc28ae068e41db30719c1cab3e006cb46e5e91bccafeea3b1ac100ba735059e1fe5dd5cdc5cd0882fcbeb9fc4b0400a0d81d836e8c601077a8282c376078d8ac5bf4dcba6329040298c48100ba837046a02875071cc8d41f7a077942821079fc1e2d06484021950813ad0a0fc1b41b01e2800b8537041ef60728419bd07c982981cad073cccb01b43cd1d81aa7642a01eea0689c1ab3a7dba3a041988b01c01cf83f96a90a90db942806e9b152c1b9fc54a05fc41840078c4707780282236c068a88b8a9c1dfe0a1c028ba541db20b2072f1bcc03f1914100ba8670446af7ee3af0da842807b6bf1ac10a42ac6a1541e7400a881ba12737d2f40078ac1e66 0x43e81e2837f86b952a042a188601004078d4a07a84309da132ed001e7a0a2b41ebb0a1d8a88f8019f0067b81a7607dd43d9ca87c819a0002f82078cc28751f40a384a84be8efc8079fc1bf9123442b418e1067bc19ed067ac1ab50a2b01bf5069f41f7407da8de9ff41cef07cb81e372f7067c4ed06b03111a0ca851800bd078c828741f30a380a80be4ef87079f81ea3079881a7c0a2ac9181bf8122070e900ac07ddc19ea07c06ad01f69379073b81f2d2f6067c0ecc6af63ae9a810dba63805194c9eea7b12c163a942a040078b4286f101e3d0a298ee41e7e069bc02ea4d41079e01eb308a067981d81f6d0ae0af7223a0002d81e2b0a1b42060ec1e3b0a290edc1e7c069b49e4bc81c692e307e901f260dcf95b0dc819e507f0b807db029c2b81e2f001e3a0a28c7ac9e0bc4ed830ae3f252c071a01cf207c940194c80107da8dc019f107d001b60079e4bbced01cb40a86318041deb0da86380402a18c81072a41db7078d479828b327306fac1c2d6f607da84073841ced22252706fe419f3071cc7f50d01cff0fda638050e4ca4ca00681e230a194ebc1e6f2ea7360666dc1e41190c1e74078cd5076d41de7070ac880150c4201067f81cfe002b01e6d228cba86490570788028623ac2e70636191e10a2c083465b6076a81c6a1a07ea07890af47ac23d1b41c78062a80077fc2861)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1062c81de207ba255328ac1d8ec95a04016c16d005ad8ac016a639005a418be005a07f801676340059bb1be92c1005918e80163071a80162feca439040160fec643904013e0738c006fa81d30004f15fc013b3a7004ebfb290241004e17c4006f9149001365e4004d403fb2941001eb17740028f212e001eb36bb001ebf631001ebf009764104007af95b8007bbde8c007bbd280006eddaa4006ed9aac006ed40254c9c1001bb34aa001bb2009432204006ec00250c801001f30009821104006c8214ea4ac1853a21b041b7e079893ac9e81e70069f01d70003f019bf7f507bd9fd01e39a6431090658a982c1ca96209041eef065f97b41e6a001d3500a9645048072f01a7c072eb2a590a41575079a41d69076f41cad964a21b06592882c1538641a05ec0c6190281431a20b041f35067d0006ded7edec419637ad0729c1e634f23a807ce1f9c006de81ce8072b8607cddec1f99eb000ee0798c1ac28a53ef32a2b1224073bc28f106fd523dd78a070a402a195010a8652805cc8777a181fa456306d072bc01950841113dcbf4182a073901a2207ddc3475fc9420905eadf85e9c006806bf01eb5001c3106fec1f74731073cd1c81eb40670039c1bee074901c3a07df41826070e0be53cc02bc775078ac1da5103007ecaa0c841ea00be4220a2cc2a190a01071dc1a790096425041f33 0x1001fb2341da507cf41d790768c1f3b07e98287057c0768418af38a07907bec186a3ac241fbb07e880215084110187207bc81fab075c037380ba00a6421042f4007ebca076881f3a075d81da007e8c286d579075f8b1b12e97b80a6d81df00e5063e8ab0fa0a94007bdc28be0a7b81c3332fed92109057a4dc81b3000dc921041ec18ef00dca25041f2807c88cd15f4f916c01dec2e5001faa0065425041ef23a3075e81f3207df428671ab070075d018a0066b020a590307c88801ec419af063cc1834001d726c1fa7060fc1d7807cc01f7b0a194019508c1570075d418a30075434041b02ba59290ac10a6ac2e81b2d0b30639c1efb5c1f21074fc1e6f070b5c0b895ca43a040063b41db77ab07d841db907cb41db3070bc1d3300ba956059b01de00618c18620a707dc41d6c3c407ba85881871062f81af0541efe2591b5d8ea95a04aa96ec2b041b80063a5e9c1f3d070ac286e06dbc3614860110dc5d91d8ff2a54a41a95c62b0418b806807be0dc0006dbc1fec06ba5db1d8f2a550a41065b8196c1ad953c62b0654f086c1fc6210904197aa7f1ac1a54ec2b04192d001eea07b98197007488607f941b6806de81f6d067f8306b88567222c00a62130406be66f065cb29884241001abe73818196200196b07b941d3907addbd4183e073d41abd0d8543804196efa954290594e886c1) (cond (Nat.blt j 33) 0x429ac07da838c28631428611c1e6800dca23041b6d07fdafa62a05ee403fa99c1003a41b2a0a29c1bf407f9c1be032707ff01cb6008421205d95ccc1e7d069d400e706c98287b06fc01fbb06ca028a506fc81fe53250a6981f640a3c42981ce806ac81ffa1440c18387327ba069d1eec03298941079edb98006ef81ec00e406c8c287806fb41fb806c9428a206fbc1fe20a0e9ea41e019b3069cc03210bd07e981b6c268002ec1f7f3200a6841f7d0ae10283e07cf41dbb06ad4286c07cfc1f3b0a10a3d028f6683701b7106c8c28a0097ad1f41bed069a41fe0001fe307cf0bfc29a007cf81f3a0a00a3cc1f7c0a3d5900dc92605a0b907df42b002ea4d810a0ec1db806ac8286906db81b200a1f4a801afe0a1cc1aaafa9210906486982c1921a50b041927079c41e7907cf419b910283206f941be707ec01fba06ecc1a63069aea5084241060b09e81bb427b07106ffa54329041a6f07b001fbb06be8287727a06a9028210a7fc29fd07c997e4dc02b0182a00ec62504b278078849dc1f7706d8c19bd07ed9ca4be41f7b2230028b5072d0e881bee009621705d856fc02a5854100a9421056fc507ed81a7f060ec183a06fe72a58864107cb81d3e07ba002a440c1643a10b041caa068f81faf00ded6e02b41fa00a2b8207cac1d6f078ac1a2b06cf41bf300de838428ad06f990903881829 (cond (Nat.blt j 34) 0x10d8542804ba018e500287006bccd99907e8d506d9c28bc079841feb0a7a41e3f7e60a2c06b1606da428e6070cc282606ffc28fc0062101072a5842410ff07f8c798296e070bc182e0a1f03ac29e507e8c2a3500ba646041fe00a09f63b2968100ed85504c062fc1cb62e2d8eca4a04600c6213042c018b40f40e13fa2e1d54ec2b046a0fe03550c6010a2c6431090406e1a94c62b05b8db85b88aadfcbd950c241543961b0650f18ac106ab0aa42ec00a1801ae3336241f731460a3b01b370a2b029b70a0ac1c35061a42db190842410b300c654506a57192c13ee22d0e60a2017d97f839828a0061fc2a34062817ac1cb706b840101f6e3315fc5e90fb0a19c1abe0a0ec1f603aa0619019829b207dc06e0193407dd048c2f829b40ec07ec06cc1fae0a1ec1b3406cc81b360a2c428a707ec9ea81e240c5dcfc41d81927072803614c6014bb0ae7bc06194032f07fcc3ac1fe93b923c27600cb829af07eac2f120a1b03a41fad06aec2838073c41de906b8c287a101f3d062b9ded7e4e9cf075ec18610f80630a190206dfce06cc41b330a2b81faf761067d4032d0a6b81faa0bb44286b077a01ff107af97b8207fb57881c7a0a0fc1b30062d49cc1ce606bd0283b001ebd079a41ae9069ec3b028aa4f873b7622701f407f881da1062d01af7067cd7d1cfc286007ec41e270028f70e132b 0x418ec0a0fc28bd0a9841cfe5c4c41dae076a81ebc079812b16c4accdb828e32b6361066e819ac52c07fb14ace95bb2a53b0ac10863108044f01cb4001e7d501cfb063f41fb55714ac079c41ead12e0a9cc58028a60a180282b07fd418750e53e85341a2078a419b7069bc2ec29a0066bc18fe3691a93624a5078cd7b419311e0065ed9f11ac196b01317917a5f706ec81bb00a3ec28f36711640a0d42837199c02073e819720b40a9ec680b06ee00145daa5b10ac10a8901fe2445066981fe62ec1c29fc0a9c018a75f72b41330a1e81a763491a507ed8292b0a0f4c064b72994ca412836148201002a2107efcefca96490419a207f8b2a5902411732e700a96430429f61250a2d41c680064212043cc2832062801c330a1cf2a5952410a1b002994941063cc1ced0e4d8ea65a043dc42aa129ea6fc4b06a5bb12c107ea80953c42b06a5710ac126e00287d0a1a01b2037306607ec01881b760630a3cc1c600a0cc1c2c08282d0652bb0a2a418ef06e00287c06bfcdc81941faf06106dcc28e806dd428f20620f90a7cc1fb10a7d42867079ac1e6d7f207fdca341fb5065d7f2a582411818291018a4721060c32a7d92c10ba9428040070a5ff7f2950a410689007f9f65432905fdf2a7d96c100287306bd8da5c07e998641b6a0a2fc1c3407ffc1aec06db028e9070d828290708803615101))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x10050aa881a81f2f1640aaa58c01cb50a4801ee334b1e31a106fa42932072e428725a74e207a9dab00310c941071901c60a7dc43a04286a060d81bb506eb419eb07fec6dcd8caf840a2c428f6daec43a04197e067881f3e076e828aa06a881932064c4006607cac5802aa562c072c428fc07afc91c6fc29e617d06f94292e072d4286e5a34be07a8daa059c5a01b7d071841c3d0a1a0183406ecc1bab067a429ef07fe46d4d84af2e8f10ac1ba8c43b0428ad0a3c8036a0d016ab065e819befed9649041f39076d6a36596810a290192b064b0057d4b8079f7fb61924147f16016106dd81c3a060b41ba40678829e807fc8ce819761f16a71eb01e0a9f58905d41bbd0a4981cad0a1992d92bc1f39273076d52cc36194a0100d8654041ea90649c3e01ffd070cc6c04f81aa70095784b3079e1b07ad01eb21350a9e81d22064901fbc0829230a3fc1de006ee81bae06fa17bc1eac5ff6205f006cd019be063fd7d079879c78c6dc1cba6a3066d85898b81ff03fc3e601a07acc85774b2079dd9f01eb10a89470a9982a64271102aa226f065e52adbb41c2b26d0a9803078a6a1b716c14ab0a394ab41fee53126616e001eaf602aa0065dc1c2926b07ac49b5bad2a42a641630a9881cff064841fb95754b0079d59e8aa91a89c5c850c4bdd4c01cab2ac16d0a3b84a40155d12bc1e74101ea4 0x162f0a5cd8c32ea14e41002ac2aea00ca947046901f230785e752207b9dbb01c19c3290842411e0070a02971073e028b120283e1821ab072901ca00a2ac1a2407e801af03200a3c81dfc0a3b01ae4065d01973002a06897954801ee56ea0ab9d9b86fc1c270a5c050c8c1cec8801af307e8c02195041077f87ed7b87e01971065c800a8e02982ae566c1bd07094296e081ebb0a7c81a210a19c1a6707bcd8a09e18a400a8ac2a370a50ab919ac6f01c240a5b41cf00a4ec28a706fa81af0068802a2e0a0e07e41f7c2fb0a3b81df80a3a01ae0065c0196f013f17842a2200ba862044d01ef0275067f81eb8079b8bdc00a207bec1942ae16681b907084296a073b4293807d9d3e96fc5f02ae30a8881a613f00631fb008642405c00ec6450765bb12c158c88031084c12711a5ed8fc6b0521b1071c258fb0ac107ff403b149413222cd12c07ba080a6f419fe068d01ae407f063918ee90a81a9ec54a07aa7f12c1063b803fae9410a3803fad8e01a65ec4b0418f9068a818f50078c1938073e4aba3ec2b048e43faea201001cbc0a49c6a01a32da8e96b041abb0669dae429f9001bc2aae6351a606fb82937072f81f34062acbe81aaa2f8a8b642a041ebb234b9ec54a041aba063b428240638c18ee0a2d818f1001cb70a488286e060e8dcc1ab7067bc19a31bb3673e8a3b942a041bae2428f9) (cond (Nat.blt j 38) 0x10a6b81e6f067e42e8b0a8e93d029ac0799c1e696ab314c81eb95f71f40668c283b070cc2afb1b70a6c01e711f2066c029a80a6a86d0307bf54941c6327207c9d3b0287b06bd46e819a447c105065e98bc282d4f66e8067c51a50d803c29ab079982e429ad079a0a6aa2d7d94c41ef61f306688283a1f1066bc29a71b3264265235074e1c847811f11e91dc0382b610a6b81e6f064f480a5f86e1ad4607b8429a8a84b93b0429ab079b019f60b7202a374f10a6a41e6407999aa0952f07ad87c419a00a0e02af81b40c2065dd8b0282a4f36e5067b91990cc0075b51d8283376c00b0a69c1e620b50a6a41e6419a987b419ab1d7c81ff81ef065f828360abd86c90f1acc019504c16b7430074c419eb0a0bc2a3d0d6f01da1460006cc90a6941e600b30a69c1e6211a907ac19a9157c01ff652b0acf01e68067c81eb21ed065f028340abd06c0293142622b6b66b1060ad0bc1d30067a8282e0a8f2a1b70ac15ba075fd0f800b11c29a50d4a4297b078f02977087a419a75ee07fd02b3a0799819f007ac029a70a1c88e41a72079a8292f4246296b46af069c018296ae074b81c621b8002c060a6932a590e415270ace01e64067b81eae0a6841c281e4078f98a429fb0a6942864068a81a240a9d02870237069c02ab9079a003b6a0015a64215a90ea8548042939079f01c362a807be01971 (cond (Nat.blt j 39) 0x41fa6072e000f66c2a7806ed4500a84270428b82c29211c1ba80a4f9707cf82b670a6d41f32071f829e707db9cdc29270a2902874821a50b0402e1094107f905801bb83e20028b52028fe101ba50a4ed407cec2b640a6c81f2f0f2071ec29e407dadcd029245c2abf3bc0a2841cf500a542304297906ed01df407f8802a540c1003bd406eb0287c0a1f82abc06db01ee21f218df802a500c1076d4297a077cc19f0521a40b0429750a4d81cee965a54b041e3700d40287a0eb0aae03841e2c06ea0306de81ebe00a9423041865074e41b230a3c802ce0a1e03a42ab60bf078a8207af05f818642a306c8828f1003a0d0a1dc2a38281f350a2a47a04f8297807bd41bf95e80a6f01f310ace829a80aad42f81e29141f7700ca62404032909011ad00a421304296f22a16c0a3b4ff01b7600607cc428a507cb42b360a6909f090a1cc3902ab10ba078942b250729594f28ac1060a89f48d428eb06dd01afc0ef060fbe994ca41fa421090403ea59411b7068fd3b42875002fc406df0286c0a1b82afe0a6a429a7070fa532a4e8100a9433047c06e01eea06fb81bea071a828a006db000bc1b6487d029b20a6c029ae066c81e73079c4e070d428b15f95341f107ffcd0c5b42ae6079d56d0293a0a5a01eab071958d01f2942a0a691afc1834074e478c1c6f07095d6ea4e81065fc1a3e002402b63 0x400831d83b60030a4b000c2bb300340d068ec0098069bc00904c6cc00828bf0112c50c424c48d079901eee07bd81b6806d829950c6410768429253bb0050a48001429300062c02a548410070c1ca00062390063469401487630041c18e40052419fe00525cfc0141d3b004075900101f770054fe0040a8c000c2a350020aea400fb0600a2a9d07d902b6d0a6ec3227341bae0ad8c29790a4cc206f801b2c0768828ff07ca01ce0070b01faa7b63ad002226301bad0ad89f06cc5c07d8c2b6c0a6e828a90ab9c1ee107fadcc4ea0b3b3077f429a201b07d882b6b0a6e5e0a2a02ae60f90a2f01f363c29250728829eb07dc9cec292b2c1ba806eb08a440a684206ef01ee07303a73b20028bb382924281bab0a4c029610f80728429ea07dc41ba7086431805c0a298f98ea4183e))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692, v1110]
      cases h 6 9 12 <;> cases h 4 5 6 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
