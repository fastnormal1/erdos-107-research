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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,true)],[(1692,false),(1110,false)],[(1692,false)],[(1931,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40372e0c1001ec3e00372e041003d8036ea141003d0036ea001001d4032ea10100300dc9830400750ee00db9800400b000da9840400ae00ca9820400ac00ca98004014032e9d01001bc02ea5cc1003b8194032e1d41003b018c032e1cc1003a802ea1c81003a002ea1c0100000017c100edc6304064032e99010039803f259410039003b259410038803b258c10038003725941002d0036e5901002c8036e5881002c02e8032e5881002e0032a5881002b002ea5981002a802ea58c1002a002ea584101000000af04032e194100d00ba8620404c28402e6194100b00ba767040441f402e5d94100f00a97650403402a5d84100c07c00b8765040281e802e1d8c100800a87630401802a1d841004140261d94100000003c1000001f040261d8c100188036e150100180036e14810000000fc100a985604006c00c965504006a00c96530407802e5950101c00b9652040000002f04029d940101000db84404038036e108101800b87450406c0325914101900c96430403402e5910100400db83404000000bf04036e0c8101000c96330401002e58d010000001bc100b96320401002e1c9c10000003bc100b8725040100325894100000037c100c962304048020c8481010008321004038014c848100c005321004028010c8501008004321204018010c84010040032102040000008f0400001fc1 0x402320db85380401bb0b975380402350b965380401fb0a765380401310dcb4380402280db84380401b10b9743804022b0b964380401f107654380402200fdb8280401e20ba98280402230db96280401fa0db85280401a30b975280401fd0b965280401e30d765280401e10a7652804017b0b974280401f50b964280401bb07654280401ea0db85180401ef0b965180401710b974180401eb0b964180401b107654180401e00db83180401690b973180401e30b963180401a907653180401b80db82180401610b972180401bb0b962180401a107652180401f40db32180401f20b932180401f00b832180401ee0a832180401ec0a732180401ea08732180401e807632180401e60b532180401e40a532180401e209532180401e008532180401be07532180401bc0b432180401ba0a432180401b808432180401b607432180401b406432180401b2054321804016c0db84080401710b964080401680db830804016d0b9630804013307653080401690b9620804012f07652080401650b961080401a00b3210804017e0a3210804017c083210804017a07321080401780532108040176043210804007800fedc504017100fedb50404c03f72d01005b403b6e941001c003b725c1001b803b724c10059c03b6e5410059403b6e4c1001e0032ea44100700fdc840400fc00fdb8404007d0fa) (cond (Nat.blt j 3) 0x100de72590c64100ea7b6e4864100dc0b9f2e1c864100aabb718864100dc7f258864100dbfb258864100bb4aff2e18864100daf2594864100a83b710864100d9f25908641009f3b729824100d8ffb25824100d849e3b725824100ba8ce8ac72e1d824100dbfb6e5424100ceff259424100ce7b259424100adcaa72e19424100d9fb6e5024100ccff259024100cc7b259024100abca872e19024100cb725950241009cb2e54c24100cefb6e48241008fbb718824100c97f258824100c8fb258824100a849cf2e18824100bff25948241008d3b7108241008a72dd0824100be72590824100bdf258c8241008b3b718424100bcff258424100bc7b2584241008db2e54424100bb72594424100baf258c424100883b7084241008bb2e484241008df2e084241007c72dc8424100b8725884241007843fb66201009c03faa6201009b83f6a6201009b03f2a6201009a83b2a6201009a0372a62010099836ea620100a9c3f6e5a0100694372e9601009f03f6e1601008f82ea61601009fc3ee59601009f436e59601005ec372e9201009c83f6e1201008d02ea61201007e43ee5d201009cc3ee59201009c43ae59201009bc36e59201005b4372d5201005b4372152010098836e15201007ac2e5d5201009942e595201008f03f6e0e01009843ee58e01008fc3ae58e01008f436e58e01004ec372d4e01 (cond (Nat.blt j 4) 0x1012a7fb2592410129cefbb7259241010c1280fdf2e1d924100eebb7255241012cfb6e55241011e8fc72e1d5241010a7261d5241012b7b6d95241011e7f2595241011dfb259524100fd4f9f2e19524100fef261952410020b70022bc00fe91a8f872e1d8e41011a0eff2e1d4e4100fdf261d4e41011a7b2594e4101188ee72e1d0e4100fc7261d0e410118fb2590e4100ecf2e150e41010ff25950e41011bffb6e4a41011b7b6ea4a4100dc3b7298a41010dffb258a41010d4db3b7258a4100ef90b8e972e1d8a410118fb6e54a41010a8e872e1d4a4100d93b7194a41010f7b6d94a41010a7f2594a410109fb2594a4100e94ddf2e194a4100eaf26194a41010cfb6e50a4100fe8dc72e1d0a41010bfb6d90a4100feff2590a4100fe7b2590a4100ddcda72e190a4100df726190a4100d972e150a4100bff2dd50a4100fbf25950a4100c93b728ca4100c8bb724ca4100fefb6e4ca4100f88ce72e1cca4100dc7261cca4100bebb718ca4100f87f258ca4100effb258ca4100ef77258ca4100ceccb72e18ca4100bc3b714ca4100ca72e14ca4100b8f2dd4ca4100ecf2594ca4100ba3b710ca4100c872e10ca4100aef2dd0ca4100eaf2590ca4100b83b729864100e9ffb25864100e94af3b725864100cb8df8bd72e1d864100e87b259064100dff2595064100df7b258c64100bb72e14c641 0x1016ce12e58a81016c5d2e58a81016bd52e58a81016b68ee58a81016ae0ee58a81016a5cee58a810169d4ee58a81016950ee58a81016a21ee54a810169a1ee50a81005dd4e9d8a81004e18ea50a81004d98e550a81005c550dd8ac1014fd0dd94a81003ed51d90a81003e54dd90a81003dd0dd90a81015e658b106c1015c93a6e1f086c1015d6597086c1015ce593086c10138ee0f086c1015be58f086c10158e0ee58681007a5509d86c10149d0dd94681004d551d88681004cd4dd88681004c50dd88681014dccae5828100885485d82c1007fd085d82c1013e4c5d94281013dc85d94281002ccc9d90281002c4c5d90281002bc85d90281003fd51d88281003f54dd88281003ed0dd88281003e545d88281003dd05d88281003d4c5d88281003cc85d88281006854dd84281014cffb6ea641010dbfb729a41013f50d3fb725a41010cbb72a5a41011ed4affb6dda41010bbb729da410149fb6e9da41011f7fb25da41011ed0a3b725da41011e7b6a5da41011dff2a5da41011d7b2a5da41011d0fe7fb21da41011c93890e7f2e1da41011c13810dfb2e1da41011bbf2a1da41011b3b2a1da41011ab2ea1da41011a11a7f261da410119919fb261da41013affb6e5641013a7b6ea564100fb3b7299641012cffb259641012c4fa3b725964101387fb6e5241012ffb6ea524100f8bb7299241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x6e32552810198ee31d528101baa1ee9928101b8ea2e5928101b869ee5928101afdb921ee5928101af696e5928101aee16e5928101ae5d6e5928101af21ee9528101aea1ee5528101ae21ed9528101aaa976e0e8101aa2936e0e810099e97618e810189ee1718ec101ab9896e1f14ec101ab188ee1f10ec1018ee61f10ec1017fee1710ec101aae59710ec1017eee329ce81017e6e325ce81017dee31d4e81017d6e31d0e81019f21ee98e81019d6a2e58e81019cd9e21ee58e81019c696e58e81019be16e58e81019b5d6e58e81019ae92e58e81019a612e58e810199dd2e58e810199552e58e81019a21ee54e810199a1ed94e81007e552a18e810189551d94e81019df6e7b0ac1015eb72798ac10198725b94ac1018ff25b90ac1018f659724ac1015a6dd324ac1018e659718ac1018c96a6e1f14ac10178661f14ac101586dd314ac1018c659314ac101686e0f14ac1014eedcf14ac1006f298f14ac1006e98a658f14ac1018895e6e1f10ac1014cedd710ac10188e59710ac1015cee0f10ac1014b6dcf10ac1006b97f658f10ac1015b6e325ca81015aee3294a81015a6e3254a810159ee3290a8101596e3250a810158ee31d0a8101586e3190a81005fa98ed4ac10159612e5ca81017921ee98a81016f578a1ee58a81016ee96e58a81016e616e58a81016ddd6e58a81016d692e58a81 (cond (Nat.blt j 7) 0x1001835dbeca7a040060cf6fb25e8101fe9dc6e32a5e8101ff7b27f9ac101fef727f9ac101def6dff9ac101e8a1ffb1a8101faea3ee5a8101dd41825db7ec6b04077cd87ec6b04077a7eab87ec6b040778779987ec6b0407e1daeb96a0407bfd8eb96a0407bdd7eb96a0407bb77087eb96a04076ea87dc6b04076ca87d96b04076a87dba6a0407b3a8db96a0407b1a7db96a0407af76487db96a04076287da96a0407607b0727b87ca6b0407a973ea87b96b04073c7ac87ba96a0407e1edbfc5b0407bfdbaec5b0407bddb9ec5b0407bbdb7ec5b0407a7c96ec5b0406bcdcae65b0407b5dbae65b0406b8dc9e65b0407b1db7e65b0407afdbeca5a0407766edb87c95b0407746ebb87c65b0406e9b8ca95a0406e7b8ca75a0406e5b8c975a040767a9b965a040765a8b965a040763a7b965a04076176687b965a04077bedbfc4b040767c96f54b040777db9ec4b04073eb87ec4b040773db6ec4b04073fc96ec4b04073dc96e94b040672dcae64b04076bdbae64b04066edc9e64b04066cdc7e64b040733c96e64b040763db9e54b04072fc96e54b0406fca5db84a04072667db87cb4b04072467bb87c94b040727965c94b040720677b87c64b040675b85c64b04062fb75c64b0406fa671b87c54b0406a9987c54b04066db8ca94a04066bb8ca74a040669b8c974a040667b8ca54a040665 0x10765b51d17690a83208041f6a2e50e8100943250403c7951a5cad48c6c52e56d41c41841d41dc7fd0c53f41d508201112f81859e87b85003f658e012ae31199ca06b9db98f9588a00dc545048781d87add95d8f2550ca414f64e2676070436701b8043842376b63b67b6590a4100d96450489c1d908201069ed9421905ba60ee50a812a2b9fdc4a0569404317645fe68e1c37226fc46222e0fd9658051010c065fc6324f04f40a843080402a10d0114dc1b8bb65882412e7010b140076430058ac44ef2f90fd964807b6594a4101fb0fc909c01d950010a87548050a9ba802a1d10171cdd7c402e61081061f9cc1bb82a1086011ff984c53b04a9bb658ca414b7c97210906a3f65a81b9fdc5a042a1c860124afd1a4b6a900fe9cb96e9cf03f618e015ff5eb5e1261401d42a18c60157e2fa2c2a1d0e01c9743190725d0ca41054310805c890995f02a195201865dc2b05a8325484241ec52109043ee54a010b500ee97d09896d9788fe8589af12d090a8643804d46962b076421804fa82a194e014a96f7209283dc03b65f023e5b25be0fa8738043ea1d2010fa8758051ccfcc4eceedbc5ad52b41d90c201198911a01d508601c94210907b10842410fb9428043b80c95430907b150c2410fb9548042900060ffb6ff2ac100d97b7f2ea8100183bedbfc9b040060e76ebb26c101def6bae6281)) (cond (Nat.blt j 9) 0x1062f9191ff9491dd018795b47ea664a62c61b055ecaede8529c7b5cc52c49bdce519d7dcface8cac4193b7ef009732504199db9c86582c1fe62109044d82e9c860100e64250403994941da7e62b04bb87e86c0cf8ce9086582c106d0874218041b4bd0db91dbfecaa0729f98ac12a473a962a0418784310ba97580403729d810dca748047743a62b05ea5d5258ec10db754804371d52011b1d798ac100a8036dd0e01c74e62b076ffb1e81012bd1b86d10b91e15893a99f19c8ab08b08e86b1de950e58ac108542180421d50e01754962b0407f11654aa63b7bd6ad6697c186d7f50fdba8804187e0feda880508c800dba91058f0186100fdca4040372a1414bcdca6329040372a4c17fa0f4710889b09ca5ce98ac173b01285ed1a910883c890fdc9780594350e913f0ba973807b6a58a41ca96329076a7b1ac172733726f7a3735ec62109065cf18ac1011e5eb18f19999f1ae018295a84b452c4624383f877633427627022017e1f21765e27a076473c743962b05d4e58ac10874318042e9d4e011cbb9486582c10875218069d718ac175a962a043f729e013e5010b99c0187743c13e0b95438079950c64100400edc9104500fdc9404046977c66c4fa3fe23a0fdc98805bf528cc8c03f24674320fecba804fdc3fb25e010fec988043fb252010fec958041a1246d1e972f2c85bb2b514e (cond (Nat.blt j 10) 0x46d1fa8fa1ec0b99ea0e6fc063eca07b21a960a041f01f4dac36e8860127622cbac972a06eb250a8107607c16007d0ad1f83700dba8480436ea0e0184a963a060ea5868106089db9ed8ac029438004e115bcc18f24f57674ff771571062943c4186306184183d060e4743a962a0473f00dba4380488c182b737bac984a04a1dda804bd4f17634fb76d56d5fd50187b062cc1a8196d060a5cd5f841d5386cf2a0a8148183e060f0fcbf990ca41fe65329047f86064f9d9836d0c201843962b050e0842816fb82a961a0418e7012d41835060dd3a48bd3ccac52a55957d58e4c3bd2a32a70842108041f1d0a586c107db3c742a054e1d0a812b3261733008530204889d4e582c10db753804371d4e01073c75e64b0401bb4ab0fecb3804186e5c193a7aeb3c982a051f6cf25ca8162c42c7200600619818e0063c91e018325387a8062b57a1ff99e164bc2227664e62a476e3a6821960b05761e8d969b70ca41808d47acde4dd5d0a9782a8cc493bd189d49ce5d298ac10a474a962a045ad1bc03729d010680dc7438041a41a0006499cb836d0c601438721a04047f1af4f452f3a35a7064d9e955e5dfc18a45bf7f566f34b9deb51cc3fb2d6010fecb4805f8dee4010c8081b54c93b06d325ce81b4ca73a042d50820106c484f918b2a798ac14c3729d601754a92b05559b5c04e91a4060c818ac 0x419751220a900dca95043729ce010dca438043fb29398ac10f64f66f8060a83dcbc329f992c10ba4218042e9d0a014e9016d5fe01a418419f70619818600f1c93e62b041962771065c1400c95350725798ac1061ccf061c95e64b04182233814025948c1066e02e5482013938001d4c9417f514076a065a418aa39fc0185cb02a594a0147b6e31b5421650b049a03b41cd1801d43e4182a01d9c19660629cb7ed79ca5bec3a419b27ab2afc97e65b042e550a010a87538043725d2016542109049884b839c1b50e81bc3cc1824015bc1d438891b86e32e5e54210905fd95f019ab7ec0b9521804801685cf8193d060b02f4187e006210105f8d46ff4293019a400dc95404372552012737e70f10f30dc543804406e0bb0a9643805aed485902c14b81291a042a2380632c194d7fa060f9c46e01495cdc19367bd38192813524c844060b60ea58a8106152a2fc0a87428045dd2ac057752200fecb4040258c941368060b90c83fadce01b75e64b05ed870648403a590c172f063b4192e42d0609cd8c36ea160185a964a0616a58e81060c8233a06d06f0e0013e5fe5ec76ffb2681063e43cc1ec3ddd4f18ac10dc9758043fb1d601c97e64b0725f98ac10a97428042a5c8601479ec72109042e6d531cac1c54e62b0436d50e01dbfec5a04032b782b42c404ea53f0fa66e62a57a5f25284fe4be)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x418617610fe32f32b063ec2a1d4a01854963b054e418250a85218052d006261d2bdaddccd68c3a43a842e33a922b2251614b90eb068d5fc436d08601420b4c972a0418ed060e539406235e032806091681ad03a82cc3b02d42d018ee060e81830177320179178f654329045d7b27d96c137e01880e9c1871063f4285dfdac54cc7076f64210904186e0a87360b72bc06080c905dc39c2bc36ea0a0107a0e80b00f428187d06384182b06294eacbec6a0fa43f03f85bdcafb27d92c113e47a00e8d6b4dfc2947ed4bc05fb061b1ab019e60ad0ac062f86942c45bf990842410b252d0b400bf9fe89c0ae019a700fe965076ebfa6c1196b0372612010ea060b52a421d50a0116a071e654329045dbfe65a0405f247b061f5a8dcc5b859a4ccd4bc0190840106f1f606190ab97a8284183a2f60a3077062d05fd3912803bc0377066ec4c87bd294dcc4fc2805e42841ac5901a129c2a5d52010ae4bc00aa418310a24a1061e44a9a13148400a964307b2a592415b17a7017aca98182e07f061d849d1f9712e3c19a7ca62109041d8ef418a30688c183b371128242e50860112bc94e62b051f437250e01943a62b04ced5ac2ea5ca010ba9748041f45b403725d011320ec13413300197e4f5060c41e83725ce01160232eca9609072a7992c11200ba94280405bd0649819a0066c94e01a4ec01876 0x4ba418bf37b1b21b53634038575a93c196747754a963a04186e0ba54180450098720046b85e1521c8681063e4186f46936f064d47f07f8888883d94842411fe0714ea006a9396d725ca81b5c973a0418f5064ac861d428161d6a582810ba5308042e9d4a011f616757b3670db5218041a66013c54a4187d1f13e1069dc5c819068c194011dd0fb818b816e74a960a046a0861d02810671a6063b01a538806646f5217065e419ad0689c1a395bf1e43eb437063f46a419f2323067f04982a42a87064bc187b18182743b00ba852041926340150c9c152f0818ab0618cd9c2f881a40c5a405019aa068901a365bc3e8062c9de1aa82dd4c068c2e9d0e01167001a41c81a00067d836a58e01065c819a6068801a325b81bd0ff0a2066f90e8498182a0dca848045fd7ac063b0669019fe068c16d819e706398785bb0183a0ba7548047a47a399484241ca7e65b042c05ec2cc18251e14350648c0637067bc1f1ba03a418fa53a962a0437294e01428063b85e81ec8065f819f8068a96c019e1063806ec18a600c642504186f0065430058e8ce06a29d7192c100ba754046f42e950e015a95318ac1018b8ed5afcf1704e324193d1a50f0106983d42f83de12a58a810be063e01e4684a913905f13f19d953ba4fa00db754043ac062b5b65e0064e86883b437261601547952cdaecb9cf22f4bd561) (cond (Nat.blt j 14) 0x59904065d9cc8019480c13eb0a7520804d01b99fdc1a818333d3d5f9dddc01948441006521307f94842410a96518054b9946816ba3aa00fe6550419332f04f900c542504943037c1a62371a8336066a96b88b93f021d082012200064203044ec025909013fd01aed9c1f6f60b2060a1db1bf03066b019a60b44b81a4066b8688021500813775f92b601ae5fa9991bd9a9087226fa75bc85901826007620005ee5da52ac63753b90a87208042a1cc6011302b24ff5ff5f75a32e20a85308057892b0af83fae160143b3e172b2f12e801acdbc001d948016fb062cc18e36f359bad38decdbb5ffdd8c19e9069f45e48a85885ec59018e9065d53064b418ed16300642110489493282221a31c2a5d4e013765f996c13403725d81346b4eec754290429d50e0100196e5b6ec75329043429115dc50018e4065b057645b41f40853108055d50c5882c108543180400a75318046894c5882c14300843108047dd50d886c1019adbdcef4ec4ad15ccaf7f90842414ea00fe645045f0bd4066867d72e470064d81ae133c064a149878887bc76c6f46aa6666643be0a76408056e56d42b0400b643004a806943e4ce018ee67406390e804848a48ac25f60aa1f32f20ae019e80190c80172a0689c36e9ce01224695ac183b0853208051b806764ff06485c9d1a4192f069066fc1a39069ad7c537a36335f3 (cond (Nat.blt j 15) 0x58530067d81a786a8068e819aa068f0ff193a638a00fec5507fb148241079fe54309055cd5e765b94ac14780a336d00ba94304fd4f9d037406a97b1bd52c146073a942a04df42fcabee9f14ac13ce00186573500964370402550cc10096435041a20005432504c9d48c19e9064e41a6b67b07906cd019bd33f065f41b363ef30de403b19541d96ec5b04fcceac02ea54c15f04be27c73a952a041d9d2e54a810b43ba26da7b952a07d50842410da7218050c769fb1ac136e2a000f94236f1ba2e327e3e30705615e93363eb01c94f91ed82a41b71061c8182673e55c185061062009521305f0636bd0e76fd3ed067bc197706587b150ca415f24740e474a952a0419499019868019d18c0066b8abdda9098072073d5c2901b6c41ce54c41821061b5ec53cc1bdd85da4193106484e75a963a0419e40875318041f021cc42011c036e9d010dba748043f6e9e011f874a963a041e929801d0c48126d07801bddcd1b88199d8018f87387a83b66ba0ba75a942a041d4025084c107532926a76c75a964a0406f3281a7606aac1ddcb84e1e9019ec06180018c804106cfbb248424172a5227f23b00b85c3849f58c1c982e9502015fb07c1440659418b385a921a048c8372a160167d0019284e447806606806701bb1adddf5d8cffcc816fc1b81d803fa51414e20f5062b8072706e060dc29d88201 0x461d4b81aaa06906288fc41a8183601ef1e9c19b3061ac1aed47d6c70da951807b6bf26c10eda74804f00a874205d2a54e8146a52806a90fb0c061f1ec8b064068a818300633eb01ed51dc1b3747500a9656041bb61d0f3b63f16c10d8620804036a14c1a86b52b0436a18e0101eb9de81b3206dd919819a60ed863804e86db52a05ed93f82a188201069e50fc18710eda87804fc369bb16c11c36990e016743153bd01dcd1961ea54a8106bd2ea7b16c1ba9fc5b072ea552410feba88059bbae7f16c142b4084634c3b61d2017aa4f2069b8d06198ed61e990e8164db52a072e990a410ed643807b7ee9a8101d983fb61e010feda78043fb5d2013ff480361d08174da93a0539c1a63c54210904183a3a90d8643805fb400ed8738040361cc81edfba8a043fb5ce0100ed50cd5c41898c41a270630b80f73fb0652e706706800187e6b80b606dc419fa37c066e81b7342c0693b6065d95801a260683419aa441a624f40064201042bc24290b65a562f1d0c4012f065d019f842a3b406cd81ab6232234068d98e82a5d0e0118b8c700dba7604369d0e012b70675a5da9ec5b07fb14864101af1bf0ad1b0019b10698dedaec97a055974c52b048001a7c06d9dce3fb195241ed9654904025950c13a572d4988530a80e73ed54add7600061b9ca0d068b0ddc1b7206dd019ea06d84db02981966))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x42a1d4601060941c3a1264f96f783b952a050e1da885d50281065ac1967065d419d1e41aa5da8ec6b04025509410feda4805781798361d0e0106bddbf40060b418fa2b9674066f10f434f215bc00060b018f9065ec4a13ac1be006ef81a6f068d41a234e34e1691066ed9cd20076210042a18860143a6990d87218052f02881fc36a1ce0106006ead79c183157906fbc1af5063b4300da966052b0384299d01ec5fc41d90c601065d0361886010da6218041ef2e98824134ef519d0dbfb10c6410a80ad4a86ec74006f80193106081ffdfad2070901aad42f4c1c2600cb657072d48424106bf4b069a41a6b0065327052f03e51985981afa768009632106a4ed4ac10af070ec18aa66e662062a10acb0ed47c0ae067c92c92c090d8720804197b07306df41b7b06f859f5f0a10a2181981bfb071da8ec5b043698c60106940197d068060855a41d0c4201065063b91f81be992d4ac142a0a24336e14807f506bd0014840410db9528041974069812a019ea06e941aa063a00c521307f14842414210065206040194c80100953250543d1d761bb16c106c0c2a194a0147f01ed98f83f6a1e010da8748076bfb26817f1539fec2109041ab400ec4250418abb95ec4b0436d90e016af0703f864a952a06d93b0ac16b6bfada8101efdeac1b6138361942013dee90068c90a9edafeb8a043f69d201 (cond (Nat.blt j 18) 0x107188cc84171138fec6209041ae906acd50f18ac15e63b716d1006b75331704bd12c16d2c5807f4ee5ce98868106888016c1306c4f0ba25f190a81001870070c01afd112805b01abd06aec1c76072073071d11fc1c41954bd2e4e52d3e83240a2fec5329058b01b286b26b6125007432704bbdf952d418251419a30619419eb17706b841aab197fcec0b90598757700186d064e81c2d52c1694b606be81aba06ae01c7306f070071c51f01b8188b52a33406ee01bba2ee06db01e819f0641fc2804fd4c93a99c05841b2684a953a04585cee54a8106cd87d036dcc6017391613b91731601058c590f8d2c4197f0618419e706af41aa7543961b057e8eacafc5842a590a01571001c6b77e065f12b8f80584369d46010ffcba7549069ee552814d0b019a706a840061881863064c01b6207006798f0750719c1af04720760670086530041a6f06f8cf00b8751048191c41c54994a361fb16c100fc95505c8aa2e54e814a546306bcc4067ae0f6dca81001bbd07189a8d9d58b51841af177367d065c41c79068fd28c3fb60e012ef4ba1000649c1b39067066f461c182b06eec1c3e06b9d1a41c60398b58ac3f61ce01481aee06df0bb440ff67267a43e770201972065bbfb194241fec5409041b11f96a072897265ee06c8000648c1bb706b8c1c3a4652989c1aeb6293c1b35063066e401d94401 0x1065c81a08d32e9d0a4127979ce994681da6ec2b05fa44a000da6538052c149c1b3f2307d8d76a7b12c106052787a942a04029909010e15d68165f40019255a71e453106d064cc1ceec652109051d418ea06eb019a44fcfec6529042d8196f0bf5a33ae3ad00752120402594941069cc29d886011bd1bc062d01a346f6730064a81ce7006520704025880c1069cba92090590bfcba6529042f60e98868184a653a055881ba82f2e9cca41ba7ec6b04369cc601138317520a07fae542410d83108048d80361cd017e356d16fba7c94b041c91f41af2064d91e53c084f15e0a7b942a0400b1064f01bae23c1b906174a653a046d8014c4041068d07064c8019505c14744eb006421507fb10824173a642a0769bb12c1001ae887a654a050c5482c14340018f30d865380559868d3c002e9d94153700dba64048b84d01b4361cc6010db653805cea48681d8eba6a04032484c1ebafc9b042e763fada81b65ec2b040070f0187c537072881f81ca053b1784e506ca41ae906b9c2b81fd2ac1f41c5a53906fa41be73f4330412b0e6e363913206cd4d3f50db8450dba638041e80061e81c3a0659c5d81b2706b9c1ae5072801f01f41c7e4a907b06f5394e3614dcfc8cb82b0e318dc1b334aa6e113010d06f941be706de429c19fd0660707b1068a4025940c10623be066b088930001d0c801173)) (cond (Nat.blt j 20) 0x1075801dd6e44b080768c1ae7247073901ca95a15f913517478036a1c816c19646a0060d078a996d0ac1a65b92b041c261735e0cb4210905d8db5730db95480419b84ff06dd00065cd7c42ec19a1074f01c1390193906fec19f356b0711260725b30db7218041d7c06b8036a086010ae06ee41aa5005320304192407006b881c4e91e80197a074dd7c88bd5f32ea54a416c21cc8201736441cc2b02dc36e992015e1072cc02a5908100ca645061ea54e810758a54f086c11661670b01559c19ad06da431ac0fd8748042ac2b82b40064ce1ea5528106fd93c40065cc288eca421090558dfc2ea7b12c1ba9fc4b042946b06abb6bf12c10ed65380597690a8101c98196c5360749dc0f137276e074961e994e81541ca11371380da8718056901d32064a1999fe01bec13906782e57b0ac10a20da843806a2e5528113c4e406ce4197d537fc42109054dfae7f12c1a8b942a040064d41cfe07d494541aa75931f21f10658d29818fb06ef419b552d0e8063a41a697655b71f4561066843c51087f01d5f5b15a975a1fe3019c197906e001934067916c819a007c065881c5406a99572a064f96d87cd58001d8c40111807c5a706fa63c21b046904bc1d6ea7b0ac1001930060f16c87bd4f01e0193e528073e4e0e3065f03b16c0ee9006a8911ed1ec06991d8085c036a59012717ff1ab18015080c1 (cond (Nat.blt j 21) 0x41a3f5b7065cc2fc1b3106bcdfbd6e572eda8fed6a043a58062806ec6f3597b0ac16ab84d653a0418642fe062b16a1b9a1f5952815ba067fd6e400768c2dc2e56881de606ca019e852b066801c62068e96c8196e0ba06cb01aee7ea53a53b43106da835b448ba2a3fb1a81483909b819e14d45418a95a56ed72f060067f56e56dc03ec066e819e65b007081fa01d7f7a077e06783254c4241416c83ea086015af06689ca868f2550c64106ed419f95b35b55b4b9fec4a041fc0064843ec19e1075f02c14901979070ec1a335ab0659c29d486017e26342715be69291062c4294ed6326c036a1c0100eda850458f69fb16c119ddc19b70fdb64804700cb641056a003b19141065e1b816b01c3c26d5aa06eb3b1950a41001b3a066e01d730a74fb065c01c32068a9688193e0aa06bf01abe7ba5a400a873404adea3f6da810b3066c02a0c420184b653a040210c481061d55c5bef61fb12c1067a16916880063c43acedd8954855073f898803b2a5410feca4806ebfb2681521066b95e1ec061430a506407812b07200fda84045ec00e6066b02edeb81d6562023d5aa0e7d8fba6a0565c1b7d067855ed5f590018ea4fa073885d81d261780a106e074001d645f112e3f22300728540659dabc1c2b23c00ec545041b7a57a066f95e000e10669c1d620764ea064fc1c21067e55c42d8192d0783ad 0x14c1c3106fa41bb16ed0748cf80021d4881575076e9a901c2c078f81e3c32446d521620b04dd8eb81d33074c52b54f81abb43906dd4ce11e8021d4d81471338071f92b93914a81cb0ec7f65b04db52c1b9d2c4369d4a01061d0953c2bd2a116efec640906e9f192c1975c64b04fb10f0a0da4218065d318ac1daec74a049d1d0f18ac1001c22064c988836dd4a0106bdf25fd96c176673e0ec974804f915850d149c29d08601061b002b2675076f01dba13b0f0067f41823427067e559019b90669c1c7b069cc1cb10614066736630748d4bc03b6a1010a45fc2642350a90b66fa0ac06bea9b6e568106fc403b69901068d02c57b81f02e5976d0a816b9001b22007520204a1b7067ec1db60ea53e066cc1c75069b57944a81f819a10ed06cfd085ff419f7076d01d312266635f7067bd42381a223700ed8650460a8730804be69361ce810f50a431080418b95b5007430205bc9cf17ac1be8068b15bd7983f979dad81870001c2f068cdeb429cc820107ea7d653a0478890019f2076b43854d419aa071b01a645bc070b019780e3067a8fe1fd019ee076ad8f81ce25ee067996814801cf26345ac2c587d653a05ea41ecd1e01e11dac43fb5920114186a00d9642056f01db9066b5cd57806b8d5bf06f841a250019ea63a5ea076a42f98885a41de00fed848042f02f969c19ed530066941c67))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106ebc7ac8dc8c00069f01a3f5ea6fe070a1e26406b9802ea4cc10659c5f1e7c192b754a93b041d280dba758069d2e4ec12dbe1cf036a1d6010a87418042a1506010699c1e37078d43fb616010db5418041837079d81a9ad450a5410804183ca5d874a048903fb69601001a3206bfc1bab7c806edc1abb13d37d001a31075f81d7c4f84e14d6a93ea15298ec1079c01ba90d85418042150420106200d875404c9dab0369d06010ab417320a061369ce8116f001bf2070a81881a6a6e8325672395f9895b996852f5f3a9096d00068a01c29061069a55f4c901bf16e76716246e55a04bc78ea01d735a1209075d4a2cc341c7f18b9b63b25e816763c2995c9032d32f0d374a631a0570649c1bab2603a5139440068941b7e49306ea81ae0006531104c9c00688cbfc1bec6e266c701a645ff6e057b4b7642a588601079c01c235773a2075b55ec02a594810dba658041d6dcba6329053981df20d875480421d506010087544041bfb6fb070b41de700ca970040325d54134bd19e4369d5201078cba752904bf8c8329d0ca4126106dc01ce284da63a046087410804010c4081415320a041eb25d4ca412f501d2988681a74c21b044888a40067bbfb18ca41178078b65d718ec14b52ef36b36a001bea10b9c1b7a0062105041879535667639175975c62b040067a1a9cb918c41d21076cc1c2f 0x5aadcfc1ded5fb1e007bec1ca34220087432041c6a7606ea5f95352745312090cdecce9bf81dee0a10a206d98c065c801d508c106bfcc8c6c55f81957001a6a0085434041d6107d07bb01abf079a48a436ed081eb51c4c19a819711f157c063a40071f81cae3aa3f5001a7c0b007af0207acc2f4ec0fb419a7001a66104b599c196e1ee3ec140069e81e790729c1914b1be41eba0ae001a7906991ce0dd5b882c81aba0715419a66a273652952a07ac01c625f152d079901af6102b7fb190a4112a060cd9901d3b1eb065ac18e33e9576975c42b05b98006accdc82bc1ab706e481eef06cec1c3f7356bf0668d9fdccd7b94a81de15ef0778c021d0d01074b89a06cc1d41d896f26f436f5e47ccb8837910ffa1769ce817773ed0da753804197e001a3d07a9c882e9b10ac10d8f4bd0ba5ce9906811a3065b4aa8006f907896c4695aacce8006cec990d9c1ea372d36a6b706e06f0da9658041c360a606ab872241b4062f86c92081be21e05af1a36a9338001a37638315420a04bb8db9d6990e81006f01be01be75a642a040079f019b006688998025900c11f406e84fbc6cc5dda896a00065b81c2e7246ae0d3e41c32070a16f5c89d99988e0a84318041a7306c941d35001a2e07b816948fc1881eb1141d340a54318059b8ef401d0c84106c981aea4f27ea4f100dba5205bf4e1ceac19a9) (cond (Nat.blt j 25) 0x1472662202001ab3081fcdadad1bf08edc907f8fcc006ac81b2800875340401d4c981087ecec1c85be41c3c36807a33d3e92730761f806788bfc006abffb1086412362fe6f70782fd3663e7067801d00064d4192d3e45e0001aac73e072a81eeb0fa06c88ef55d5ce83f6d96010fdb758043e1d4e01064a5d6d90e8106cc1fb1bc5be8006be41ba977b3b87250a1681ae5076a4186306e84182306cb42ecac82f02f41ca50f542b06c9c19ed06bf5456c4b67795366e10679c2a14c6010a2241eba07ae00361940134706ccc02590841070c1bb01b282a90a700dba5004400a753104294c4201075b5306cfd084006a801abe07688183c06de8ac5ff0c1cb28bbc0069fc18fd6a06e82276f07bf065e4006acc1a7e06af01da0060e81b782af7fa071f01dee00ba8500418a9061d41b6b070adaccac8294c820100d965205eee96e50e810fed6580616e50a81943c21b05ba0b99b83593b0ac106c9297590e816bd07827a001b7606b981a74078b9fc079c9fc1c7200a875405ea5cd41df56213a23a15ae9f10ac1066c826736bb1fa6e37b21f4001aaf075cc182d06dac1af732906ff4c9e16990e81074f8ff87a8c5d082811eb001ae01e107b071b01ca40bc06b91d88dfdbb1f07bf019b04230dab09d9d801dee5fb5335fc53728b14df4cf023b0060a01a0006afcdf82ec1ae307a7819af (cond (Nat.blt j 26) 0x147767a5bb068e54a36bb1d68106693b1fd92c1001b233ff073b1f89db16072c955b75af063d83ec4f01a347e00609018f44fd076e019b0066f81f20074c01d202de983077d01dec413f018ba48bd419aedae985a053001b217a2066a9ef9c981a3e071896b418f2076d819bc0da8728044e41a317bf3fc7695ec067b57b56fc19b1066dc40ee44bc019ab733073841be552500874200419b2068cb6bae12811600019a6722068e81c3e062c82076f07101a300709969818a40019418b1062941dbb0096425054e190a81001af9072a169418ea076b819b406689ed9bf81a3606a804c81a2a7b83f576267f12d13807cc01864061f16881a2c6f8066b01d301610f18ac15e4067957956dc19a9066bc4e829508601daec84a0418390e4001af55a1063a01de6076f952a1ce81854c63b0418aa0dba54804b90197ddaec85a0436948601001aef57b073c999c19aa063801da4001bbb06ae41cb707be049c1b2f7ad3ea7372e40ed07cf01b01af7061d41839060d41dbb06ecc41a00d6881cb16663deadfbd5a1bcc19f9064dd472b85b643a05c841b60001aec06ff41ab717e1257ab3e873507adc4809dc1d41f2c4356b8648fd0d819377a957c57e076bc19bf0725ea73b001a41af4076e0187206ec04901b3c00754210418317a93e67330ea0eb07e06cac1e6f76728f00a875205fb1dd81e62 0x15f1078a09e10dc3ac59918cab03068a801950d412662b2460001b7806cf1fe90dde905d01b7c0076530056d1fdc1ea74a90c1ba10d8753805fc1e801f3f06df1f99ac89d81ce82776b15ed2744330e71624e27ea7f20669949c1d765be062881bba072001b3817106de5fdd0d1e841d69074e41d213c1aaf77f06dac1af906f9c1aeb30913707e901ca3fc92109047077e81d6485b921a0445fd5ff0788426a16340688c1a61068a51a81bab001b2006dd81bf075b942a050dd1812c9da12cc1ba94b406385aa407f0060d0c802a144201069dc006cc41bfe06bf04c01c7c32706f801924064a178c1d2e5e152a7ee73647c067d81a7a43d73d765068f81ba673a062e0006cc10b01cf91dddc1ae3103b26120106ef9fb9de01cbe066e02077c81dee064997841924074b16fc1cf05287ec07881cd188c1a6c075981c6c067894d0006cb8506a9459c1cbd066f58b148c1e3d16442a073dddd41ae10ec9858041bbc068f9fb1dd81e66853962b05ad819ff074e57892066e418b7526060b57cd7d41df7067e57ac19e36a0068fd4b81d7bc97f64b04006ca81cf307cc858c1a3b7e942677307bd4489d072e56d9ae9c5be201eed079d57c57c96e81eff6a35f35b25bc077d41f7b077b41d37067dc1db14f56bd0dba5380419b4680369d501daec95a04f950842b5ab419a8061d05a255318ac1))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x13e57b506feded83bc025084412a70db941804a9c006ef01b6a641e70068076f0c071901886e13b819ec060f91edfa18bcff43ed089ecd2aca94bb0a98006eec1b691b74ed067067ac1be506efdf94f94183507bc4ab541653f6060ed0850bdecae9ff12c12a3001bb9071a41b67581e6d065076e49071846d53acae41d2b3419e906ef4183b4787e50b4060e47322060b4361d4601440361d48136675a921a041a742ba3b32a62f9d7eba6a05095106fc50a5d91eb0025080c127d069809cc006ecc1b7606dd41b611af06edc2b8183365200a753504f07999e076c802595141070e44ac5f4ccc1939fec432905388ac0de01832cba93290418bb070bc0150c9810748035d88601066f42a4fcee9bb12c16e9060a1d76a4e817a20feba780436e486010ed8758051dc9c402e50901ba6fc4b049c0fe9fc83fb5d601001ba406d981b3206d9d028c981c240096535045fc1ba7008753204018c80c14b32a1073cca88da41f6a06e9c1bab0608d181eb41b75007543105cf81de006db1cfc5985c418207f07fa7f416f07ac1aedea81beacba6539045917d9aec36995201fec6539050e85a29d6e4ec146513a170069809c8de40070ac1b7b06cfc5dd2b4727b073b49f0cd01f6406e841caf06e941b7f7fd43a7a7078845e801d4c84106fe84156ddfd1fb9fe9fa9e901eaa6246b56b627f2a1 (cond (Nat.blt j 29) 0x10a037c066881dc1eae077e81a81ca23b900c431505ecc1925071ec4fc7d41bfd0780075434041c78079e94a8be01d6a2f93b107f841bfe07088187a4b706090b0eda75804186f06085ccc6a01867a85dc4b045e819723a67be7f27e2a5b643a04e901afd06acc29c50a364b921a041fb6075e81d9042011a066afec41090489c48818e0121001bf106dfc1d3b1ed52307d068852c01cfb066fcfb99a027a07e879fc41ac18bf001c2cb64dc2b05f949a000e9a75dc4b04183d4381fc7f70660619c0073801b3a06907a801e01dec701c741e806fc01c81ad3e0186e4ab7f8298e89b440e71b81664b60636630619953b60fd87580562ef081c2743143b26f001bea06de07993f01d819fa061b1de5f8577ea2e42a8001be906eb41b3706ddd8dc1981e7d075077a59071c5e8c1bc7953ec19f9061ad2a1fd41fb81711ad14186963c42a85a743a0449fae990a41ba7ec4b05ef5f98006f941b73062079e41c41de5541c6d06b1e14f72e5074dcb9819f506fa52905bdf841efb3e114183dda7e96b058ec3075a9f902edeec1bfa070808f5ee80071cc1be306e941ba706dc41801e7706f0778d3071addf418ef069365065ac6fd3d4b8c1d355cb90df019f307eb01be706195289fbc19d40609d282597b12c147e43e281fb116a0fda758040369d4811a42e919c060b0506181ea05ab6a3a5ac1 0x41c2e53c0b6070d01ff3070c02c02a429d33ac066c81ebe072b03746062a818ac32a3f22c1d76a93b92b041e29064d41d7b07d068e418292f2060a13dd2d4b9cba0c891a818a507f2f30a2061d51f42940070a01bec06ed82941ebc0b4078a01e01cb00ae062a939c18341018a867b1677e206107ce09075d0193422453a328075e81f01a38070b01ff71b01ec46e7ff060a0bc4182706306f7ad46985a943a052cc18f52f106285d76e4a81061c81fc2891e8006f9c1be9070941cb506ecc8854dc2c419fb18da41d6f075c42881eb9078941d41cad7bf064c42ace9c1ca507a9cc941d773be070bc1c290629d39018313b57ed1201af06085fc4ed057fc659421a041c6000b942505fe41879060b499821b41a71323d9e94001be406f981c22072c81bb007f07ad82b81e22072072a8192e1fe534322075d0eedfa81c260fd1ac7bc7ee09fe41c3e7f80a83a407fada3b50a6001c211fd5330ad321075ccc881a3106084ba81820063c41aa9063bc18792c184182f4272eb001c2006f881b6e06eb81f41eb40ac078801c01ca80a63a2072801ea200a54340419a71fb5312ff075c4c801a2f07fa01c2319407cbc1da377d061fc28c1c0ebc3e86a418634bc3b2da5ec4b041b26060b1e7f40da51080508c1c39a5b921a05eadfcffae482410682e40752e5001bfa06ef81bbc072a81ba80a6)) (cond (Nat.blt j 31) 0x4fb59dc1836060981864074e07ac3909f46f81cba16907af00070e41ce906f9c8d55ac394ce41dab381d6b3f3070f53e03062e4fa59d9fe05d478c18353e806c9dfdc18af06bdc5881c2d0a90768c1eed0738426b0076fc1a84c00070e01ce806ff01be60e4234070f02062e1fddfd81c2c07bb02a01ce06750e2072e01eba3e83e706bd95a8ce01daa341d6a3f207cb0183427b1e20a0842f10d4fac5c47a45c80070dc1bfa07cacc0064207048c95a0388cd81da8337075a99a81a3007ff418b84f5061881f7a07d981f647716a94772e87722018b0062c818aa6ad33bcba640904fdce8c187533e5a14fe3a62290db7418043081ee807b901c282ee366067d81e74223072d01d7022501cfc1cbb065f428c688db13e80070c8722e5640be068b0e8018723f43320769018b44f1060f86e9d69886810db7518055f0cd41d64069819e05bd1d0282812c07ad81eac071c81cb0361001c2f072fc1bbd062c53b8183b6a207cfc8ad5842eccbc1da1101d613ef070cc1e07d4194798ef9fb4dd41d7506bb41c2307f0d85108041ee2072da169886813ef36c2b142d2ae42f42a001c2c06ee88a14f82e01a22070d81c30062b93ac18380b20a907b801e2c07c072d0d075e0dc08062b19fc5ac30608c1c68a64b92b051ec187f36a0a406142b36e2af3702ac37142842d001bed06fb01c2a226 (cond (Nat.blt j 32) 0x107cc72a54824107af9ed41e3a069a81af40618418f6001c6d073f41c3006fec18ef26957f071c43e4db41a67071dc1a7d076fd0981881d7f42742d240190c9c157400c64240418625b6006421604019509814280a1841869332061a150d906c12bd7ed0f1073a01eee0908c3841af0062c81936332062f87c818e83624a93260018e1062a41871064d47d216e50e810a0a0006fcc3c49841c69183070e41823088ac18bf001bb206fc81c640709d90639948c1870260071a15d83c0d901db6075d90901c6e30ea49142070e018220608c18e407dd1098282d071a818b46b236206291dc8d9cd959e01c66061b81d6e4fb2ef7a0521101ce206880307680007bdc1e63073ac2cc006fc018e207dc82829070d8bf0182007a888b48cc8b88c54ac8d800718418e107dc48f55cc3b4282a33f361076ccd893f81d75069c418e3520061b41ee91601b2073848b43a81a2d372001c6006fb81c24063893fc186c23c071915c83b0d801db2541d72420071a883a514b3623ab361075d028277fa07bc8ffc61ea063801f706b3310885fd2901ee6073803a83a43a1d4e010ea7ea37a062b418b952636b00feb950418683affe9652905de56a41e8ef52e40062c0dfc2d4006ea41c3b06ffc8dd5b439c28240daa4ce4ced033e1660094207041dac075b0fd01c60071901c3e062f13e41866062a818b0 0x1078f0807d901f62069e01a761e10a1f81ee409f8818e2269063f91c81a26067993281bbc1ec477001e3706f0a1ac283c3f90a0841c2bfca960907f2a592410eca85805ef01eec85a942a059f32a7d92c100193334197d079e5bd1a90a0609862c1e31063d41e610691402a59141ca96429072a50824106da1dcc1ae0162062c819a000192f241979079d5bc1a8001084141181e2c063c0190282f07da01ee4068814a319084241770ca9620906a5f192c17fa7b600192a00eca65041e27063ac307addf06dfdbd0ad72a590241067e800649c1c6c742828078a4287265a00ca657041c2607899fbc72da248079d01a3e06e881f6a07be01ebe062b81fa607c91bca521090402950941551844061e4192c53c53b064b9cee94a81067dc18e50639cffcb9c1b7d84d963a057981b6e7b653d7a96bd4f307ae0c001c660648574c1c21078872a59424106df1143d07bb9fa41a3807bf828a707bd828210788bf2a596410629f2a59524107adbb2a59641472a59464107ddbb6a596410a0b41ffe3bba96c52b06a5f14ac106a85682a4f14ac107ba1efc19aea96c54b065cf14ac107ab1ac5df41af015f84306ca81f2684ba93a0450789cae5df48d01bf7017e9ea29d318ac1062940062d018b63ee7a62b606db01b3e84da93a056d40070d418f01802a594c106fbc1def00a9655072a594a41)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x114cf8ae42720077b01822001cc1f276a666e0af0a1e81e7b07bfdf8c186b07d941b3731afb2a7996c106080007107c959b02b4287806024186928007007c919ac2b02877079e01ff0feda9690418fd7870619c36a54a01001973072e01b419bd07a841f210a90a1d01e7506b064d41e71060f151c18ff063ec286261c070ec1f636f47fe6f5fc6210905fc818603a307ea2dfb18a81060803add520106d9018636650618b2a7d96c10ba9528040065b41cb20a3065079ac183606a941f6b3d1941be5072ec286e079dc1ea114a0a2c41eaf27c6ab064c41fa342f00d87440436108601081b637a407b9c07ce06fe01bbc062ec0065a41cae07f0610799c18322c1aad063066cc1eaf07afc28b60a1a802e5d40100b7545041aa506084abd6bc192b32b0a2f41aa907ddf1950ca41a97c65b05b9c183368962806edd8a40072a81964072a41e9c07988182d069f01f62190f01bbc062832a590e41068cdff019257419ad7f367d68406dd41aa907dcc36d5020106a901be60a2e1732606cd019260d85218049e8062076406ec81b3c078d00064fc1ca4071bc1d57078f41828064859066a41ea50a1801e617f31818b83c1a2b477087430805f94192206ce13ca9621907f2a58a41543620b0418e37f526a068b4287f77e5b406eac0064e81c7f07ae01c12078e01823063f14079a0283b (cond (Nat.blt j 35) 0x43b428b80c1fed06295ce428e907e9dccc186507badfc01f33069cc1c7507adc1ca10a2e82c4292600ba65605bb1e9c1aee07ed12b81c2e06406284186f0776ed067b80073e819b57a606bb41fb34ad070b41fa57310af067fc1f630a4883ac28b607afc1f3b0a39c1afb6f30b54218041ef6201eb4067c8196a078901de0071ca55298ac100a96030419f20b9541805fedd52986c107df01ef4975a62b0418a26bc521a60b0419be06da80073c81c7d77e0e30a2b81eb76eb07bbc1ae907ed41b7f6c1f7d061e029c19f70a3e903818a077106da95c62b04b942ea54e010ba95480654f18ac1061841fb907ed41aeb0a3fc1fe107aed8d4818db4913fb2a5a41071c9ff01833060dc1877060e2d31d4e810658c183d060a018390028a707ac1b901ee807aa028b80a2a5198182ed8eca7a041c67061e419e76b1060d0007a981c60064b01834071b1d52582c1060b800a28c1ea406b728064a8182a366077d363b25681001ce50ddc41ab807df91e01e81f2e381f70061ac40b60a2841ea20a2c828a346006fd9ab4a07cb19f0cb1c722061b8ca01fb0064d01ae207acb6ff29e811dab41df10609c0065f81ce376f06ad81f7c47607807cb0c07db8186900c6525042cc28a06f973ba62a041ae00679828e90a1f41e7e55606dc182e4061bdbf9aa4186a324066c81fac0fdb74806136dce81 0x41ef40019f70749c507dd428290a512d0a3e828390ba6208041d7207bdaa5b10ac10ebec6432904fac1f74065d8390196d001d39067cc1d380a10ed07ce44a4192f075844a9630e075bc019084c107bc81879062ec39caec65439041b37132a5d0a410ac07eb81f34071f01c3e0b54108040067b81d33124447075a81eee062dc28ef07be0672c07cc01b2a07fd880e3241c600e8068e01f6407bc029200a3c52b81879061f5be840feca78041875ca75329041efe63406cb9abdac00067ac1d300e5068d431213840759c1eeb062d028ec061d8187a33376d07bb42c019730e0181c3d07907d841d69364974c63b04197e329061e8eb81b280a5818c81b2c6ad6ae001d2f074b819e90ff0a3a81eeb3002a588c1075901ee80ad065c018b106c801fb0eca9629042f019230a50e107bd43f89d01d7ba962109041c380b9431804283f062b41cc1ffb0075430041ec0150c481064d1a8f2a50ca414a407ea18efb18c424185da94a06a5f18ec107b9cbb8186a0619cce41d3d2fe001d240748c19be063e83d41b03d028bf07b801ef20a3c1ebc1fae22906bd9ce818a90a4f01fbc4b6070d9ceca07fd018ac7f7061b1d801f3a06ed81a7a069f01d01c7c072881ebea94c62b041ca7072942ea50e010659250f18ac11616ea528185dc94a041ee12e80618763b25281071e80073f019b7)) (cond (Nat.blt j 37) 0x1a96ec4b0419aa066cc0068c04a81a7a063a8598293107cc920679827ac0a0801a818b807ce019028aa063e0f1257828620be07ec1aa5d07281d90c8c0741b670087430041faa1644019e4073a0292f062e429600a4c53b9cd028600bc128069e01f740672818f9241afa0c18b5070a04f018e213b0649029c1835081f3606bf818e7063a418e87a0063982dc29406c283f067a5e9401c1fe206d90282a3819e2162778090b4295ec028a0063a01833006125069d41f717ec77c06bf4584292c07cb428a50a4f4292e4eb65cc41fe1777da7e64b05dc41af65620b81818f573c3018f106d882828063d818c18b5081b660a0c818f92fd061b5cf819bc004fc293b0a4b13a5772f0a4a81f2b0a5b41fb307cc43c418b1066c4ce0294da00329d141079e9dc418ae00ca94105ebc013c0a49c8063b41b3e0a0902d029290ba62180418f0063c419bb0a6b01ffba93c62b041bf07418af0fe069b81fb207c98287e77e0eeeda9649043f019ab00da974041ca47ed53f063d41bf60c18f10a0a81b3e85da93a041f29330062a4d801d2d00bcc1863063d019b20019ff341f7d0a0c42b44d491c1fef77b063a8186a101effa97c62b043d01fec643c62b041c7f07df43d80067f04c828fd07e8828ff079b01d2606b06b882e990a010619418a207f9dd9d086982c1069d01bba0019f9483bbf2988241 (cond (Nat.blt j 38) 0x400ba064b800b907be000b907bf400b8064a800b706bcf2990ca41002d41efb002d3f150ca41002c9cc400b1067e800b0060c000af060f400ae1a500293fa58c6410028bb658c641002801efd00287fb188641001fc1f24001ae107eeca621904007ccba621904007afe96219040078ed9621904007607bf4007507bf8007417b001da6066d800769418fc001b9784006d6a7001b01a2e001ac3aa1ce01001a57b40077c83aa18e01001dbc0d76438040076e829d90e01001db80689c0076dc19b8001db6236001ac21c84201001a4214842010019c1d4842010019418bc001901d0842010018815084201001a7a00dca65040076a0025d900101066b00f00a8732040069cc03298dc1001db727d001db6066b00069bd7001df00076420040076c4183d001db01a20070096213040141eb0009078d402c1dac0763108040281de607621080402028aa0070a2ac01828ac0050a2b401028ae0030a2bc0082a20001da01717419f1081924001a3a075a85c0293b7018e5067c01a03a04d01aa407e801f3c30032988c17b500ec62504282812d0640fd067805076d96dea5b086c100c42130419af12632406c895b819266fb063c01b283bc067a8dd41879365753961b0429796ae001a345819ea16a19ec0282406e06012906212e07de803fb290107cac206bfc40f60f9001d625019e8168122 0x10e006d981b7c0e61c3fb68e014ec069de97659281a8d965a042950c201142ca176dd28107fd5391006de400a4d81ef40f00ace45882dc28b40bb06ee01b6206de850abb81ec02a195013f00a85438041ca0072884daeb85a0400ec0acd44f82cc28b00b706ed01b3e0a4c0bc01bfa069a818224ba0b60a3b01b3c0a3a98edfbcfb836950e01071f428b53ec0feba58041ccbcdb8c3984801bb00668c19a40d85438042150c201d8e965a0429dadb2e9c86410c07a706bddfa01b7b0699c016983da72a040166a3d872a04016583da62a04016473da62a040160a3d962a04013f83da52a04013ca3d652a04013c06998013c1f1004ee14f18ac1004e999c0136073ec0135074a00137543c42b040130b3ca72a04012f075b4012f075b80130075c4012d83b652a04012e743a92b04012c543a92b040128068a80128753a62b040127543a62b04012283a972a040120064b00121061b80121065b800f50ff53a862a0400fd0759800fa83a652a0400f973a652a0400f683a642a0400f636d003d41a21003d4196a003d019e8003cc3a150e18ac1003c50e1d4a81003b8196b003b81d3c003b41d3d003ac1d60003ac1d610038c1d62003ad0dc84281003a50d484281001b21076dc006c801e20001aff078a400be07b980079891d80079841eee001e6007bbc0078fc19e3002f01ef7002ec1ef8))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x41bf112016372d1a506dbdad3b7f2628107ea90841bec6b907cb001d509811655a417306fd41b7d0a0f41a20cba6549042e80404845a05a86884b42b7617f0f40a3c43e01bf506dfc3d41bb70f6075f43dc38c90ef0a4c429677f10ace8494606df41bed06fac4fdca41ca712200fc85504206fc98b5f99ec4016117bedafc8b043b69ce010040a5882b3512016116317d28313e17806ce81ca2073883f41bf67b006f99dd03f69ce01004fc8006543104293f0acc83f458839c283317a06fac1bbb0a9ec19f606a9c2c5e95e9867e00deb2e9bb16c17a806ef9891c8006ae3b5ba6c54b069ae552810f67a9005bc18c1bba126002a6506ec41bbf7ba16e003f82b671700e50a3883a41be606dc03981ba41771790e70e80a3f81b6e0a0805202e41a720eb102e81e4182d0c3b4282c0a4e85881f68a75b92b041b224b406ecc1820069fc006e881a700e9070a81c2806c852cc2af806ec9ffc1a7e003ec2b6416d0e20a2fc3981be306db45d05d828fb07ff402ea48c10e2101dd0c97d57d03901b6a072a838c1d6a06cb1bd8a842af606f801bb006e882f160a9c01a7c6e97becba5219041ca70ff6818018ab779daec65a042983cc28260a48800e10a3dc1b670729c293b0f70ad805a42f828bb0e206efc1b690e02fb070941a75060b53941ca5081b294c2af300293a2fa0a3d82a3a0f4 (cond (Nat.blt j 41) 0x41fbe001cf307085d964a041b7407153512206fa828660a10029270ac981ebd06ec41efd16d07efc19610e70f3073c41a320a5dc1c27073d41b730fd6a7071bc1c6b06d981d03f000a9f829260ac9470a5c82aa41ba17e0a6e83f83f4031908016bb162160d96ec4b041be800d963204206eb41efd1690e3068b81c2306dbc19e0073dc1c6b0f207cf429a3002a7a0a4881a01abe0fed638042801bf116706db419be072d41fa5071a58a05fd40a1a429a10a40c00ae8c4e84901db61ac1221210a3f84941c2206eb1d12e1af3829a007cf8a0c5c05b41b6c07ed0684286c4a10f7066f41fa4071a05f84a4286806de1ccd78c19b597b12c10a2004882ba11aa0ff0a3f048c1c2013806ea9b12c1ad30297e205cc4804841db406ff81bee0aab81a2906ae8183b7fa141bf206f804f9c9c1e44071981ab60c286a17f1a1672754a62b0549401740e66b26b4001bfb0aaac4d42b7e1a70fc0a3e44801bfd06e9c206fbc4ec3fd81291aa24297b143f41bbd7240760689880e11700fe06fac1ab7060e01db112407efc28631a917e1794ec0a19d3d85cc00fe0adf46983ec28f80ff06ff04d01ba65c4a06a480a5e840fd06fa81ab606fe81a250aaa81f38076c0598595cc01fae17b0a1991ec3c4391095ac81c6200dba6604489ad9ae99c6d97b12c115af9aedaf4007cd42a6b06e85af02923 0x40074b43d429b106bec1977062cd52a58a8106cc47944bc1ca20ae8829b2069904dad725d281069f404a90a6f85b01d2a0aa80eacd0f10af81da42aec0ad982b7807bf82b3f0a5c8296812e12c0a6e829b0078d81e30074b87806f090aeac1ca8201b3606be02c81ea85770854208041c21ec64209045e47b832bc57b0e45e22b20a6c2a57192c10f70a4ec1c7b07be4007bf02868071f1d4a586c1975a64b04193406fb8196c2b12b400296b1270a6cc60ea0aee5d884a04073e400acdcda01f38a965219044d84b429350a6cddb41bf95741725b90bc32b06bf0012b0a5e0297a071f85ac5a55f0197906fe15cc5c47982ec3c81afb073d0bc3b2bd96c10a4c405429a007bb81eea13206ef829320ac841f2a17a0668848829ae078a86d0307b981bba070d8cd01efa2fc0a5e01c7c06af429e8121fc64219041a74073941aeb1221662a82e30130a5f81bbc17807ca030a4c8c0acc429e60f207cf01a3ddaec98a041c311a10110a5f02aa80a4c02b2f0c78449cb081bba1760f0068ec1c30067f019ed073901c780bc07da829b0002282e82baf076ec2aa7075738102a02fc1bf10af805a800aa98f0a5e82aac21fe41d14fc1aea00dba7204036e8c810aae82f01c2c0aef45c05a459c3073d81b78122084841ac1b6b0a1d01fb01aa0029a9070acda43071bc1e001380a1d86e46ac1b76)) (cond (Nat.blt j 43) 0x41be4174070e81c787a10aca01aa30afe06e02e84883cc3e418760bb060c86b44f829bc0a3800082c281b2070ec6d06f4e0a5dc1908987b82a85cc6a01875074ac485eb42bf7070e5e8000b09c6c429f62480c1c380869028e22251f77ac0a0a800a7d480b0986c02070dd6b039c1c393029750add01981d829bf0758c1a690e3064941a680e53b8071d41d611b71e54b0437138002c251af0a7d07181b2c0750a7802af21b82c29740adcc873d06106500eda8705681df07907842bab071cc18b00ac8c3a86cc457b0e8081d3b06c061bc3985b401f90628c28be0097433047c8186d6e50018e00740a2f07cc0181c0296f0adb83738701805981a2c47a071bc1c310abfc1a7a7781af0afbc3a83e81d0007eb02bff1a9167141bc296e0adb402a58c817367829b907fc41fa1072d47ac5d828b50a2841be5075410805dfcfec6f01cba071b2996e52c1069d84c40082bfb1b11a706fd87bc1c6c0a5a06c80583e82be97721429fd16116007dcc29bb06fd42b66071ac9b45a429673711029e936a0065423041cb0066dd1cf2a5d5241070a56901b2c1a20ec0130f70af99dbc19c29b21350ef1771a1071b81c28074e9df000abc42b6b0adf41f234ae0a78c60719c49c1bf107d941f250a1c41bfb0a6e429a9072b45c05b41cbf071d42e90c201084e44cc5805dc29a60669ca074904d829be (cond (Nat.blt j 44) 0x106ab070b0b478d3f828e70eb1ac22e06db42a27069cbb2504241ec97549041cb3068d820a6cc1abe0aec85cc05d51e022707dc01b3806e847c3b29d524116a13f07195caa50681068a01fb6072c803d4485802ae90a6ec29f506a981fa7067f45f40210c081301e7e22a0a9c01e7a228073d829f2075f0b0af901cae1c2a20141b6617d1e2543610b041a73069a0296fec95219041a2f201f6a06cc81b7b1ea066e05944e81c6072a961a04cc82baa33c0093ca0a7f02a28075e81aebed97549041c6306cf4193f1b406bac1aec008341ca80aef86b84e42ae206b9c29ee0a9a81e7422217507ce01aa10a5abb25c86410c1b2d1e507de45841ce507d8c29a50dca838041f6e1640029a506ac02ba406ac8006f8d5805e43c402030a7cc29a9069e81f7b1ea066f45bc0182976006081aa6005101b3a0041e80031e80020abbc007d981b530a5f02b7b104f44f12dc1aa7071f03081a395381730e94e5075a81d680a7b03b03a93bc1c601231b70020a7ec1fb948297b0ade8313b06a981c7b1eb06c0738c1cb51a4061fc1bf37ae0110a5e82b79084e81aa5071e85bc1bb907389be85c1506f981d2e0100a5e42b7806606a07a0a7942c2a22e1b61b40a2d4416e085bc18e4063882e068828e10a7bc7dc18b60b75e40021a607588f0a5e02b770790c19674ea0b0a46ccc7610650693397ae 0x10030829f90031f900420190fec0101842e994e01003073e00082bf2010074082bf30add86d01a7c06f002141fe50020771c1b780023429f106bf02bf01b1002073c00085070ec0081da2004207f80102a320041e10040a9a80145e801530a1d001120a08c00d1073c80088b00069082a6a17506aec2a2a00e06828194c2428672610a4ac6e41be30adec03fb24810b1cc8a87fc1ce4071b9b8c406ae429fc072f01cba1f022d7f80a1d81d762630c1ce206bb46a020a0803bddfdb9800650a9dc2a61143d8006523026a0add83d0183c0091b50a89429e106de85c81cbf22c070ac2873075cc98040a9d725508641ec54219041db1073940141ffa07fd01c346b500306006eec2b73069e13981cbb072d41ab20a8841b7616c0719c88c1cbd0030a8c000899c00c7840082bfe01b0a7881cfe5021fd06ed81aad0adb87f81cb8071881b71072d81a734c6b41da40ad01a541cfd0a7842a2907a845988bc29fb))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
