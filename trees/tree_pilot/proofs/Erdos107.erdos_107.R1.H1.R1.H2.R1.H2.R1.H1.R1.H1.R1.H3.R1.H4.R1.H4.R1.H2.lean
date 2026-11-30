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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,false)],[(1110,false),(2749,false)],[(1110,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002f003b718c1004e0036e98c10039c032e58010039402ea59810038c02ea58c10038402ea58410110bf00b9865040340329d941001a02ec02e5d94100c00d8765040281a402e1d94100806700b8763040181a002a1d94100406600a8763040000000f041980261d941001f403b714c1003e4036e94c1003c003e59541003b803a59541003b003a594c1003a8036594c1003a00325954100398032594c100390032594410038802a595410038002a594c1002f802a59441001fc2f0025d9481001f42e8025d940100000027c100b874304000000cf0402a1d0c100000007c1009874704006700b96420403c029d900100d009764004034021d5101002bc02d95081002b402d95001002ac02995081002a4029950010029c18801d951010029418001d9508100400edc35040000005f0403b70cc1001f4036e8cc1001d002594dc1001c802594d41001c002594cc101100765360403c01d94d010000001bc100b96220402801d94981008007652404006300965150400610096513040000002f0401d94501001900195058101f00c321504074028c854101b00a321304064024c84c1017007321104054018c8541013006321304044014c854100f005321304034014c844100b004321304024010c84410000002fc100965030401000c841c100000023c1003210304000000ef04000037c1 0x401280eda9880401260fca9880401240eca9880401220dca9880401200fba9880400fe0cba9880401f60fdb9680401f40edb9680401f20ecb9680401f00dcb9680401ee0db96480401b80dc75480401b60db75480401b40ba75480401b20f875480401b00e875480401ae0d875480402300fd654804022e0ed654804022c0dc654804022a0db65480402280cb65480402260da65480402240ba65480402220e865480402200d865480401fe0c865480401fc1b70d765480401fa1b50c765480400ae0ba98380400ec0b974380401a40b964380401f21ad07654380401a00db96280400e40b9742804017c0b964280401ea1a507654280400be0b973280401760b9632804017f076532804013c07643280401e017b076541804016e0b963180401770765318040175076521804013207642180401b6171076540804016f076530804016d076520804012a07642080401690765108040126076410804012b00fedc504012900fedc104012700edcb704012500edcb504012300edcb304012100edca304017d00edba504017b00edba304017900dcba20400f900edc950400f700edc9304017300dba9304006400db98004018032a610100400ca982040000003f04032a6001002ac036e1cc1002a4036e1c410029c032e1d4100294032e1c4100298032a1d4100290032a1c41002f803b71941) (cond (Nat.blt j 3) 0x100ab4bb36e1d824100aacbab2e1d824100c9ffb71424100c97b729424100e87b6e9424100c87b725424100bffb719424100dd3fa59424100dcbf259424100dc3b259424100dbbea59424100db3aa59424100dab2a594241006ecbc7b7150241006e7fa950241006dffa550241006d7b2550241006cfaa55024100b9ffb70c24100b97b728c24100d87b6e8c24100b87b714c24100cdbe594c24100cd3a594c24100ccb2594c24100cc2a594c24100cd76ea4824100ad7b714824100cab2594824100ca2a594824100597f95082410058fa55082410058725508241004fea5508241004d7950c824100a97fb70424100a8fb728424100bffb6e84241009ffb724424100bef6ea44241009efb714424100bdf6e94424100bbbe594424100bb3a594424100bab6594424100ba32594424100b9aa5944241009b7b70c424100b8a594c4241003dfd50c4241003d7950c4241003eed5084241003e65508424100af7f8c8424100aeff0c8424100ae770c8424100adf2cc8424100ad7e8c8424100acfa8c8424100ac728c8424100abfe4c8424100ab7a4c8424100aaf24c8424100aa6a4c8424100a9e5cc8424100a9798c8424100a8f18c8424100a8658c84241009ffd4c84241009f794c84241009ef14c84241009e694c84241009de54c84241009d429d50c84241004b03faa6201004a83f6a6201 (cond (Nat.blt j 4) 0x1010ffb7254641012ef6ea54641010efb7194641012c3fa594641012bbb6594641012b3f2594641012abb2594641012a3ea5946410129baa594641012932a594641012a7b6e90641010a7fb70c6410109fb728c6410128fb6e8c641012876ea4c64101087b714c641011dbe594c641011d3a594c641011cb2594c641011c2a594c64100fdffb708641011cfb6e8864100fcfb7188641011a3a59486410119b6594864101193259486410118aa5948641009ffa5508641009f725508641009eea5508641010fffb4c8641010f7fb0c8641010eceffb70c8641010e7fa8c8641010df728c8641010d50df6e8c8641010cffa4c8641010c7aa4c8641010bf2e0c8641010b729cc8641010acdda61cc8641010a7a98c86410109fe58c864101097a58c86410108f658c864101087258c864100ffea58c864100ff7f94c864100fefb54c864100fe7f14c864100fdfb14c864100fd7714c864100fcfad4c864100fc7e94c864100fbfa94c864100fb7294c864100fafe54c864100fa7a54c864100f9f654c864100f97254c864100f8ea54c864100f84ef2594c864100efe610c864100ef47bfd50c864100eec7b7950c864100ee47af550c864100edc7a7150c864100ed479e950c864100ecc796550c864100cd7fb72824100ccfb72e824100cc7fb72424100cbfb72e424100eafb6ea4241 0x1013b3fb6dda41013a95bfb72dda41013b15b7b729da41013a97a7b6e9da41013ad5a7b721da41013a54a3b6e1da410139d49bb2e1da410139549372e1da410138d497b2a1da410138548f72a1da41012fd4856ef6ea1da41012f548bb261da41014e7fb729641016d7fb6e9641014d7b72e9641014cffb725641014c7b72e5641016b7b6ea5641014b7b729d641014affb719641014a7b72d96410149fb72996410168fb6e99641015ebfb259641015e1487b7259641015dbfaa59641015d3b6a59641015cbf2a59641015c3b2a59641015d7b6ea5241015cfb6e99241013cffb728e41015bffb6e8e41013bfb72e8e41013b7fb724e41013afb72e4e41013a7b72a4e4101597f6ea4e410158fb6ea4e410138fb72d8e41014ffb6e98e41012ffb7218e41012f7fb714e41012efb7294e41014dfb6e94e41012dfb7254e41012d7b7194e41014abfa594e41014a3b6594e410149bf2594e4101493b2594e410148bea594e4101483aa594e41013fb2a594e410148fb6e90e41011936e1d0e410118b2e1d0e41011ffb7190e41011f7fb724a41013e7b6ea4a4100fed0eb2e1d8a41013d7b6e94a41011d7b7194a41013abfa594a41013a3aa594a41011bffb728641011b7fb724641013a7b6ea4641011a7fb71864100fa50a32e1d864101197fb7146410118fb7294641012ffb6e94641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101bfa597086c101c84cb19468101bfdccae86c101bf54cae86c101bee0cae46c101be60cad46c1018f21ee8c681017ed8f61daa46c1017d2196a46c1018e61d2a46c1017c2192a46c1018d61caa46c10149550aa46c101ba60caa46c101b9dccaa46c101b958caa46c101b8d4caa46c101b850ca986c101afd0ca946c101ae25968c6c1016f21968c6c1013f65528c6c1013c550a8c6c101ad4ca994681017ee1ea4868101ac60ca546c101abd8ca546c101ab54ca546c101aad0ca546c10138d50a4c6c101a9d0c9d86c101a950c9d46c1019850dd94681018fd09d94681018f59fcc9d94681019f50c9946c1019ed2b50c9486c1019d2597282c1019dcc87282c1015ee1db242c1019ccc87242c1019c4c87142c1019aa5970c2c1012ee5530c2c10129550b0c2c1012b55070c2c10198a597042c101994c86e82c1015a56a21dae42c10159d6a61daa42c1011e550aa42c1018f4c86a42c1018da596942c1018e4c86942c1014f55fe1da8c2c1018c25968c2c1011b550a8c2c1018b2596842c1018bcc86542c10119d50a4c2c1011bd5064c2c1018a4c85d82c101794c9d942810178c85d942810188cc85942c1010ed0854c2c1010c50c9442c1010dd085442c1017ecc85442c1010cd094c4281015effb72ea41015e7fb72a641017d7fb6ea641015d7b72ea64100fe55cffb71da41 (cond (Nat.blt j 7) 0x101cda192e8ec101df21d2e4ec101dea1d2d4ec101f99de21ee58e8101f9212e58e8101f89d2e58e8101dca1ee94e8101dc21ee54e8101dba1ed94e8101db21ee90e8101daa1ee50e8101ca5dae1daa4ec101ff2596a4ec101c82196a4ec101d961d2a4ec101fda59694ec101d861d294ec101cfe1ea54e8101cf61e994e8101cee1ea50e8101bddcf21da54ec101cea1d254ec101dc772b8cac101fb6ea770ac1017c5db70ca8101bb61db24ac101cc261f18ac101ca2e1f14ac101ef25970cac1017e65530cac1017dd5324ca8101b85c821dae8ac101bfa1d2e4ac101af5bf21daccac101bea1d2ccac101d99be21ee58a8101d9212e58a8101d89d2e58a8101bca1ee94a8101bc21ee54a8101bba1ee50a8101bb21ee8ca8101baa1ee4ca8101ba21ed8ca8101b9a1ed4ca8101a95b9e1daa4ac101b961d6a4ac101b8e1d2a4ac1019ea192a4ac101dca5968cac101af61d28cac1016b65528cac101ae61ea54a8101ade1e994a8101ad61ea4ca810169552a4ca8101ac61e94ca8101aca1e54ca8101c8d0dd94a8101d96ea7706c101d8ee97706c101cea597706c101cfee8f706c101cf6eb70c68101cd2597286c101cdd4cb286c1018ee1db246c1015b550b246c101cc58cb246c101cbd4cb246c101ca2597146c101cae8cb146c101ca64cb146c101c9d0cb146c101c825970c6c1 0x100193ca96dc5b04006586e9b656c100193fbadc95a04006282e1f256c1001934a96c95b040061fea1f196c100187a87ba95a040062dfb73d52c10018b5dc8e94b040062cf72b952c100192fdbae54b040062bf727952c10018addc6e54b040061b2e1f552c1001927badc54a04006496eb655281001866b87c64b04006192e1f152c1001865a87c54b0400619a61f152c10018fcb8c654a040063ea1f19528100183a87ba94a040060e21ee992810018a4060da1ee5928100183487ba54a040060ca1ee5528100186a060c21edd52810018ec060ba1ed9528100182f87a954a040063a0182d87a654a0400619fb73e8ec1001865edcf93b040062ea597e4ec1001861edcf53b040062f76ebb0ec100183ddcbea3b040060ef727a8ec1001839dcae93b040062d76eba4ec1001835dc8e93b040062aa597a4ec1001831dcae63b040062b76eb98ec100182ddcae53b040062a76eb94ec1001829dc7e53b0400609f71b94ec1001825dce953a04006286ea770ec100187fba6dc3b040061da59770ec101efae1f54ec1001879badc93a040061deeb714e81001875badc43a0407b6b87ca3b040775876ca3b040061a259728ec1001866965c93b0407aeb87c53b0407afa87c53b0407b0987c53b040060fa59714ec101d9de9a1dae8ec101e921d6e8ec101cea196e8ec101e821d2e8ec1)) (cond (Nat.blt j 9) 0x100196787fea6a040065961ff29a8100196387fba6a040065861ffa5a8100193f87fc96a040068e76ebb1ac1001934db7ec6b040064e761fb1ac100183b066d771fa9ac100192edb7ea6b040064b32dfa9ac1001931d87ea6b040068af6eba5ac10019abdc8e96b040060bc19a9dc7e96b0400648b6dfa5ac1001920cb7e96b0400649761fa5ac100192387edb6a040064861fb69a810018ff87ed96a0407ffd7ec96a040066a363ae5a810018f6067d6e9f71ac10018f7064dae1f71ac10018f5064dea1f71ac10018f3064e261f71ac10018f1064c2e1f69ac10018ec067aee9f65ac10018ed064b2e1f65ac10018eb87dcb6a040063a61f729a810019e3badc96a040062fadf725a810018e387dc96a040065b818e187db96a040062fe1f6a5a810018bd063f2e1f29ac10018b8ba7c96b040062e418f8b87c96b040062dc18f9a87c96b040062d61f2e9a81001960062ce1f2e5a810018b187ca96a040062bc18ee87ba96a0400668b25bf96c1001929edcfa5b040065faa5be96c1001925edcf95b040066876ebb16c1001978c96ec5b040065daa5bb16c10018fddc6eb5b040063ef72fa96c10018f9dc6ea5b040065baa5ba96c10018f5dcae95b040065c76eba56c10018f1dc6e95b0400659aa5ba56c1001964a96e65b040065a6ea7716c10018aab87dc5b04006596e9b716c1 (cond (Nat.blt j 10) 0x1632065d1fc819727e65c19ba0615a61707485380cb73280484a106b06e0fc7328053f818a40bcdb6e53b076df94ec174b632a043f6dd201008d48b55c55ac18b7014c032dd0a0147b008742604321d0a010f87428045a82d15a9d2e54e812eb08743280421cc8201061fdfc51dc21c84201db6e54b076df952c10cb6438043f6dca0156a72b651a04046e064a019af066804f07c2a31cca8148a969cf146c1315b943480a9742805838d014c019680fedb88043f72e2011200f6134067e019fc56a00dc65705dad8bd7d56d43f724e010fdc978043f726201776064e11901934064c81922065e819781e87ec063f9ec9e9a5cf146c100c9731049f2a5f14ec1087310804d0874318065d314ec1063c860ba974806a1314ac1bafdc9a043eea1201010dc3103f71d201060e88c804350842108052c8183874c632a048c407f0431650b046a65f190e81001ab1edbfcab04006abf6ffb2a81001aaddbafe9b04006aaf6ebf26c1001a2bedcfa9b04006a9f6ebb26c1001a27dcbea9b040064ebb7ea6281001938dcfa98a0400688773b2e281001934067ff73aa62810019fddcea97a040066f2e3729e810019bab8dc97a040061f771ff9ac1001879ed7fc6b040061dfb5fe9ac10019f1edcf96b040061cfb5fe5ac100196f87fed6a040065b61ff71a8100186fc7fdb6a040065a61ff6da81 0x11c032e99011f50cba64804197e7402a59001edb6519045e9c964e93b05d063ccf9dc019885da1298ca81779004883e971f00178c1a70066d419395b907706006106207506b2a30b6069881d819f179b00543210419ba84a532a0419bb006531504c6640053102041b6306dd0c639065ccd00fdb64043f6d9201065a402e59001d65e93b07597a8ec114192e1ea628ea964390612e8ca81063fbfa8c8241016d96b01a00194c5c106ce612d8ca8162e065a3b6d94e41129064e4199a958ad5ee10aa46c136c84a932a061f2e96810c865180418bb0fdc8780723f6da8162b0742108043f21d201748632a04077977f4b51f3069ec025440c11b8061a15c11f832e94e01016981a33065c10f83f70ca01066cc18fb57b6402e60881009842107b6e50a41509881d41a7254b4c3254c6010c9532804ae002e5500106cac3f6d5201006521504884c652a050f03f7212011c2e4800ea957056a1d9018ee21688057956f34e2cc0fdb838055a8e7b667a6606201e41bc1b87e4066992c819a206680197076273e060e8f06081fd1da03f6d4e01edb5109050d818c19e606d5b217c069140210c98184a953a0612e94e815a157b0639c0572064f17e8196a1b673c00a5435046f5d8402550d415660fdb8480402ea10810fdb8280402ea08817aa66e00dc65505edc1979060b54f52942e9cca01)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4706b802e80321cc810fdcb780468c0372194106600c86420427357250b24a30699c0066d89c99a9bd8aa0fb81a3a060b001b30fdc638043f718a01069f49aca26f67f0669c03f7290163c00dca65041aad23f00ca632044cc4bc02a58dc16770786ad061a5f8c032588815b046eea96209043e1c8201007620004016a63812d67223e23c0fdca88044a0037299c15fc06adc8f80068e58a43958942ecbcc4981c0191523f2f563f0f44498d7ec32e9c60106023c6ae67a66a1e206d94189cb9be0a063e801504041087410804029d044174a521a05d81de832e90a0174a652a050a94428108742080405fb5c32e9ca0152c72a651a0432e8ca010ed338334064e8196274a632a0419fd08742180418a45bc017c41af57316ef6b753d068b41a2b067ec2efaa548241ea95309043814e5d2e54a811250bd064f02ec0701c825e762722f72d6b3265539067ddfa443ab017c019720cba73805bbdafd9d598d3bc321cca013e2241a280c8420804021908c100c8644040321d1012a01aa2ec2e043600e943507a590864162e06b34192264a932a040065a018246225e60cba748055b5d0aa42c10cba548042cc8ecb8c18a1001a7d5f05e60a20782b00e3341e402ea0c810a306c0a2065941b41b8d06d9dbf47fc02ea50c16e06665b64b4752f92e1e066b01e802190c8106db4dd7b6e48641 0x56ac1aa106c9daddfa49d49f41a7d0dcb72804372dce010dcb74804029944c1651a90b0596a4c68100ba7320402e9d081ecba519042b16b82b4e5aa742a91b0401d0844100ba542042c0361d0a010dcb54804aafb2d946411994ea46c172b531a059d32d7a4ec1fe9310904046174b653a045d85d59a80070fc2b06add2a4ca8174ba63a058060cd68568c5a41aa5cb6e93b040372d90127f068ec3f61d201c65e93b0763fb1a8101de403f72d4166e1b408356c7aa069908d88e0ac050018b56b36fd7677773774e3063d4bbc2d55cd3cc3e8182b6213ab0a0001ab266c088d0676e01dd59d59ac29d5d5ac5bec1b2c2ad0ba0dc8748042bc29c02a5908106ab518ffa590a410f8232069e01a3e43a01bedadc8bd3a41dc016f08050e6770ba319c4aa448daa4032e1081099906a8a99be1ad08b0dc1e81d981d139806692ab6802ea558106db1ea1d99cb818e22e0063b81aa85b406a901a7206190d9baa54424113107873b951a0612e54a81172105f16bc4ddd2e94e8117217e065b01a3ea96e54b040728069b018bc62a066c01a6aa96e53b0402430af08a8917a00775ac019c4800fdcb4041c838c1af96e6762062818e05f832ea0e010cba848054f82f82f43e9fd212a58e8100e963504dd0dc888019c5bd7a1d320ca810e0019a81a2c6600fc0fd600371d9410fdc648043f71ce01) (cond (Nat.blt j 14) 0x1230008742407a5908241642951b06590842413212e72300a6348d72dba56c10039d90aa42c10c1aaa6fe06d8194ea42c1341b3d06a9c033806e9803b2e9410762108048a7b2d8864100b642004372d0a01cbe954a0452f62bc07bfe951090402e9c88172a951a040141b32064a992a54e8106ccc1937064d729b952c1e96f54b04cb5303b2994e417bf32b44006bf81b76070fd0910997f15c8fe879419a63b23431a9101a7632806cb3b2d94e410188018a63fc37c001b350074210046944f0361c86016ab068ed5845002a01b70064f8989e99fc01820060e0cd0715088ff95b01b81e41ccc88fe1aa17f15f001d080811a20d8720805aa01a3853ecbae93b04072a06cc02908f818343300dcb848046f03fb2e2013300feca88041b6900cba9305fe17a8193677e6f86fc062234dcafe9b0403f6e10107b3202faeca6519041abbecba639072eba5ac1067a43c43c8d06ca612994e814e40053101047e85eca741905d2994e810dca738047857b9ad87880069fc2e9d0e01218b3b29d4641eca731904210c8201327510a046b4006bec394399b9c1a79070dc18353ff065d44c0e0ba7428043729d201eca753907b29d4241427531a0401d440011f40ba71080485d4c281067e4029c8501ca7e32b069f24ca810679b727f8ec1001c2a061f0182874a631a0438fa58c42410bd6a6001aeb (cond (Nat.blt j 15) 0x41c7a3fe36c47e0f10690fd27b3a82a006d008a01be97a50e013712d06fd5c0a606f842b818755ed0678df841c3c06fcdd0649d2946a89d81a03f09e8e9c67eb06d0ba6428042e990e010656ed2767419a106ea41fc1f10ad94681cbe964a041c4006f904c84a01bf05c2842a41bee602e9946011a70ad0c9cbb29d0e410b01018360a8001be112f12506fb5407e0a606fad5066a419a76e7ca7e54b041b720dca728041cc29407a806ef84b04881bea441ec1bb6061e9e80372e0e011b967707f23a37b7b56bf0c560ab1722b84a652a04006eec18675e31290ff06f9ce0786bd0a07fd061dc1c3806f94f777071acfbccd4cf41b3d0e4ca6e95b043a0de83d82800074e81bb97751270fd06f94c0766bd23a007432604029d0c41060e41f0dd5ebc1be12c406e841b7924c06af41abbecb650904c35cd802e9d0010ad06dd42f81eccdcd001bb41220f806f801e5fd8df003b6e4c100ecb9705db81b2006ef0607380182c00e953504ddc1aa70ee0bf0ba333067ec18250770a90aa0af0ba7218042c42c02c81a76001d3006ebddac3f43cc1bbbfecba99041adac88bc1cde981c2106ee003b2e9c106ddc1b6f0e8e953109041ab206ac02d5d2a54e81ca7e53b04cb02881c019b4e96f53b05ca42a58ca0101dc489001484081275652a91b047ee12d94a811fb70706d98193e001b7b16416a 0x41d3806fb50cc1cf5067e4ad001d90c81007642205fe41b7d07becb943904a885abb2d442416bf1418099192e54e81964a52b04994bfea5219041b6201fcc3cc1b77072881bb342b204e8e9c03a9954106790306fc1688a98bfc69dec01b60fea6509040070b81c380a2060f01b6800a96330419b11832642fc1a406cc41b3dea6f53b040070ac5e451872000739819ea070a81c3407e060e01b6417857e2b8066bb2e7a96c1076320804ab819bcb6ca53a072db94ec1dcafe5b07f94c8241001bfb4cff41cbf071d01ba50708c5c41d31074bc8b818a1061fc19a722f06ccccac1da2145b0de4fe461c4b07b8aa443e1cb6ea3b048d8f62e952a31b041bed010071c41ba23fa061f81b30fea653904dd41bff16d061ecc9c5a0fd772fea6c1127074b3b2e54e41ecbfa9b041bf4227228074ec1cb813d0d874180401d9040174b651a05d2e546810b0951a30b044dc372d9201068e81b7064ba31a054effa8c42410d8651807197a8ec113501eec1bf113f7ad7b17b3062b418337e913506ff42cc1909b82b9bd476f3501c3000d874404361cca011300db7328043610860153d5790b42271f22e5064f5dcb7e93b050803d55883e9ab04a01bae06dc95c0006fac4e44bc1bf7782a019e57e37a70e2086c81af976d27a06106bdc1bad071068d49365001bea13812e06fd9d0a7062988a5a882))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1068a40071981c34069a87e0051e941c3f071e570718d9070e42c41cf20708d1ec18a91cfdf2faa5e81071072068d08974a53b065ce946c1008743404d8cd88dbc1b3b0b7ea6f54b040381c73441c3d071ec7a42ac1bb94750614c6b90e43e89888f0c94688d0e6cb6ea5b041a2efea51090403fa9541067f81af0073cb6e54b04632872b641a05cad8c681964a51b0658e946c10709579dde4c88006e81085942c1070d41c2b964a53b0403251aa3202fe06df40070f8407e468188bc0150804106b8c1c6d1bb06ead31a042b072f81bef065941b251a206df4b3e32f71751a773b652a040071ac6e41ec1ba946544317e4290ea23222c072f01bed063a41ab9065e448c1b7b7ed7f5075881b4bf05fcf845c8c84689cc72d7a8ec1077001c691b707906e9d18cf06ebc1cba06fac4070ac1d750639c18e5067067b41b7906e72f06becba31904ef96a96b85c41841bee74ba32a04bb49ec19869d0941be11a80761aa001d65401c661b407606e91180c072dc1be8076e819a215da2a5908641074d01c05e9d2d94a81064f05b41b743bafea651904007243c073f81a22076d01824071886c01ba0204901ba8076f06070e8014c40c1075f8210c4201ecb95190612e54e81001db7323067fc1d6f076c41c3d1ab06d06ded0dc306bd457610097431041bfa0372ffaac106188d88ce868d0c00 (cond (Nat.blt j 18) 0x65928cac10739c00675ae541cb25a2072d134ea322070803c91881cf023efa9643904fcd6a50077f41de453d070b5558c061ec1ae30649cfbd8d53941c7500dc870043721ca0175ba51ecc86e57a8ec1b65ea3b056d432e552010cb9528041a2b32806f8ea5484241060981bb60cb9328041cb3eb9fa3b05972cca81641c3f001c7800754310480729470753108048641ce25a000a653304192f5755730729444bb2f306fc41af957b65ba93a045e01db552e070991f82e15d81b3e06889ea85f8bfc3b45fc1bbacb9ea3b05af40072f9557c063808b0197a065a81920062d8ef01ab8222073a85d44c40515ec1cbd067ac7cd2dc1979001c70072813072f15e818be56c56e078b910074324041d0c820108cd01ad5b92d13b818b2069d05b00078ad056b573577076b81cb9227779069b41be33c0294c8c1069a94ca842c1065cc2a1e2f6066e41b3d06fd52c549403aa5941067e01c9881cf01be656c0d864280432d90a012e80acdb9ea5b06d93a8ec106fe11e8183e4be0fed87805932d4e8143e0dc642807ae7e96c1dcfeb6a0400c1cac5f4636066b80294c4c1001caa072d03f87e018660ba073ed2901c2c062e01be4062a8188684cdc1801c6c74a06ee8fb13912e81a3e25ec0ce450dc742805d3298e8174ca53a041a210a30719c1a2d1ff00edb73fa9e8100fe655069d394ec1 0x106b06fedfac0278070881c24073c14a14c08fc1962a7c954a040074a0dd41b2e1fc1037194e0100ca65105280cb81bfa0019650dc6438043073a8cb01bfe651c90b054a41b3d001b3206cd8506fc96986808a6dc54a07f25442414ecedafc9b04006706cc81eba642c51b04032544c1a6c954a06e9b256c1177001881b295375d49c18e106c8c1dfdba9c65b072ea54241ba9c95b055d89910ca542c106f94183d7b5064b41b39193fc37250e015d1581d3200fceebfb66814f2d96e54b0405a4064c0f4e444ed5001a601c613e4062dc1af906bf41aff06c841b23077f17956bd7bd7a579ee9f152c1cb9510904032e54c1cba510904032e94c1079ac18323af38fa803b6e10157d063ec19210ed8728041c6687dc94a053c61f7152812c1b2a067b14913d10cb142c1964c51b06ea7152c1feda959069f710e81073fc3b69ca01941c50b05caa5068100a06bbd6d41af15bd5b30779c1ae906bb55dced018f906c959f44d13ed6bc4cea5b152c10ad4e8070e81cfadb9e54b055cccb7ca43a04c0ecb7280401418e60ecba880400c1c3e002073f40073e01bc1dbe5aa6d3c96987079c01c2606ba01ae606b802d0e816b32df952c1073b41c3d1fe06bec19bdcb9e54b0650a942c10a26ef073bce9a506942c172b941a040553b01a56916c01cf25c1cb44819605a60d8e81b36069801862)) (cond (Nat.blt j 20) 0x106eb44f83801cef073e41cf7164633533607c842e6b7ca54a043841be0432a50b04013b073b01d6e751c83a8f30590d39c001d770e30e43e406df41ba106e8c1ba706ea41ce900a4321042e8c820100a432305ed03ee8ca01064ed1a0294321d0e010d87438043a1d0e010f87438055ed5c55065bc2d4a90029d08c14c18b6062e01d64201e235ac1ec1310b3073881cec073a84dd899498b1e50b50b61640e017b2944241139b6ca54a076dba96c13c000a964505cae9468113906ec01da60b9002d02ccc062c41d3d062bd5a41b7106dcc1b7b0668d2a725b952c157a5704f426d62200fec97048f54a436dd0a011bb10abedf250e81b7c954a04187e069b80075846062ac1961072cd0d8eb81b6706dd48d04dc8d7b2544241232b6c954a076dba56c10db6438040070e01c3257a4fa06de81d222ab00192306d941b6706da41b6b06db46077d01c37062941d311b9a96d54b041fea5bd52c1072c41cb7da6e54b054d10e11e0196a56296ca54a040063f95c840a9643804187f070b41c2f070a54d43725920143406db92b92073c80561571063ec1b3f06d941b671418440649402ea55415360dca54804a1b7101c2b141879001e6590c824153d063dc1b630650665c1961533206d460818770c0077560538263065986001b375e106cf41e29c96f54b04196c394801b4984fc69f715281 (cond (Nat.blt j 21) 0x1077f8192c076e03008743605a85aedae53843d43e018fd067cded41d3f0ff1265ff004a419ee064a81db606a063c81dfc281bf2074c8fcc1908d83e1cca014b30e8732804021cc8814b20a300fcba1041d3c00fba84055943ee95201562079c43ee0ca0163d067f42a81ca94b9061d6e3728e81001be306fa59c420676b96af06b8418bf325777063fc8b4007be419b62eb060064881bea07dc81daa007643605785807de07c95505f52a418fd07cd971cca6a5d0864106ad17c8706cd01af006bc81dec522dbea97a041d310dc74380436dd0e01742ca1b04efc1c781800778c3f018f7241d752c1be106f8ced069c65ed0ba9548041aea06bb01d22074b06c01ab656606b543b2dce01061d5cee54a81071da54a842c1003d818f207caccf01aaa4ec2ab062a88fec95190402e9cc0106ae8bd15b019c19403390798002ea59015644e82a706ae04001a8cdc2e9442012f2339075a9398a9558803fb254106ad4006ed01bb667c67a101aac07c8c18aa063a8398006ed41cf307cf41f314760074213052a498dcd19e818b8edb95190400e906ea96a83901bb2073c01f3a0659818c18e60639018e8062c019e41fc0d1cc021cc90126073f677062e42c4007ce01964061063881bb0096e81a7c066e0187667c3960039c1963060063941d7107cdc18e10638c1ba75a70e157d06e941bab 0x172d4b006cac1bb16b7005e05e45d4ccc0372e0811c1e334fe72106ef41e311b8220669078e40314c54177c964c53b06ea714ec107bd803fb154106fc5d9d49c4fd9b41c23bac953a041a3e776630063904fc18a0001f68078945b81df907cd41c51c81c35070c41c2f070b41c2b281bb7bac653a042c402e90d016bd6e5143078fc196d073ceeb190e8106389b81dd97e1ad9488007e88031944c1741cf04f4067a0006ec4029cc8c10659802e9cd0106cb57c40066501bb80c1e7d0ed8738044cc007cf52065881f7b066181966070a81c2e141b2e06dd81bbe062881e6c078c87381ef6062a018b406ca97d17b83fb6620132e072fc1af506bfce075de5b7152810ee06cd836a59201358d4906c94007ce4e064f818801d8c8817d7d53d4363306ccc1b2f06ef41d735350dc9638041af006288013e13c5f1328064ec1f74064fc1c27079a4032ea44106c8019e46f20a35e0fed9519069f6552811818f073a952a06ea7246c1061c81aec072d0372552015f7952c10b041b6a0789002fe0eda738042f43b01b20001f2c1324c1dbd07be41bf106ff41d3b54807da863fc06d23f2d2f4c4be066c42bc1ce10065103055c96db2e984241ed951090418ec6aa0fba43804012d12f06fe1de046e46becba9519043dd88419ab06eac880012d12b301db607bc81bea06fc01bf206fd01bf6))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x401e15c1af0077d81db4076c1fa0b77e072c818b200ca9030419eb521a90b05307a9801e1078cc032d94c13f8001e6b1bc1bf247d41eaf0604e21f6501bd599dd47dd27711fd06ca403194cc16685721aa241b20406b41cac06bc06aee8f242c100ca93106d9724ec1ba5c93b0418a8063a00372d8817654c197d078a53c14868c2c1067801da4079f1dc89001e631b41ed07a9d84ba1ee3019d4f9db4d73f1ef06ff5d847d5dfc1afd763065ec1e7d4ee1bf07695aa52941af1001e6a00c5425041fb506553c76b07a95600a65350403698c411f1567141ca106d941ae5063ec18714ea075fc19bb521c90b05db3b5be4ec1079d41e2165dc32a040078ec6b1f536079fd007ed4032e8cc106ae81de006c99a832ea54e417611e34b01e4cba310905d8b2e994e417331e97af081cff06f8c1867079e53881d6d075ede9d1e40078f869c02550941654c1cec79edb7256816e600edb6405ccc1df7065ad2f81d77062df2ea4c2417a2067d94864c2c1072f41be5079dc1e69ba9c32b0592a4868165dc92a064870c2c1001e2c06f99052772a07db46f81e3c078e87848a446720c03150d41072b41c23075fc18eb6b56b367b4b673353306edc1b316bd005fce078e9495ca01be4078e06fc89d9c002e94d011bb0b7432805be0cdc507483fb1442417a1b7dc54a05ab99d81d7a063983fb6de01 0x5b85ee41ab11f80ee063fddc41df1071955880227342e96c5ed09a41ee6a964319072590c641643a91b076990c6416f80edba9ca1b04193dcba9109041f2e06f981bb606ed01d7efeda91904eb5b8403b69901532910b047b81e7107aec18f565dca3a068cb042c1001eaa1fb0ae5a57b079ed08f48d01802cc1be24206a8405356c81bb8060904064f01cc1d78235532c10b072d94c64107ad8007a9c7e02ad689eb5b7428357b155e8cdb65c31b041bbe6a42303fc256b81bf07a407ad81b41b26078b156ec7f664a931a04282e06eedeb6d97246c106ea9ff01e32236201bc0194c50122e075ac1c2fb65dc3b076e4c424107b8d4b03b6d920164b932a041de3010e01bec7b2066c00294c4416e32283a6fec31090401ef1f007f5767a13d16a50c1be906bf419af237079b763b2da81007b47a9a8d507d57477f34f06ec59dde8cfbc288181ddc8ac1ea95a11b906706be41ba71ba078f41dff21afdc85e8465240709419bf06fa418fb101b7f00ca91306e97246c1065edddc01e707a57177c28c07f06eb99d15f81ba477407a99d06bd81dfc15af1bf9df9e8047722297ee932c10b041801d630649c01e507856f77e77a20acba651905dbc1ea307c06ead9c55ec1ba1771681af3077e72a590e416b86fa37077a0a0fc1dea07689b063e01eac0d2d0032a4cc17e106bdc1cfd7019f3) (cond (Nat.blt j 25) 0x1776061334060009f89f04bd89818310bf06dcc1f6f0a207cec182900964330402590d412bb07e9d8160a94ba3b05200a9312041b2100a954004182e1fe0ee16c7ae26d23900953120590e546c1069901c76077f01d7006d901a43718ca01123ba9c51b04032940c1a31c50b05cba4c7142c10dca3280593728e8100ca63005fe29b724e8106ac41b9698f38000db653043b5946010e6001ef707ccc1f3b00954050402544041077ad6f0307c8c1cf91fb5be56c1001ef326612a06bb41a802ea4d410f65ed7fc2a427c27e569067449f68c7242c17f1074cc1975067d597724e8157b078d0007bbc3cd7a9fe4a88a841eff0799c1cf3073dc1cf9067ed5e9cf5dfd6d5fadfbd90aa46c17a00ed6428041d2f64dc53a054cb242c1008ec1e780ee5e57f007e7f40a0ac01d0c8810a1c81c2107743f6e77e55f122950e00a310304cb65dc1b06e57706c10edb62804199adc2cdf9c286513007aa43065cc18a907bec1ef30629c1cf1531910b0419f077e076e802366839d6f9fb49d49bc02e94d417e20c3e4196e06af019e65c1efc56d64ba32a041dff003916ec282127272677a06eb0193c071b81e6656b073faa5884241077e41a37006521605fa828c022e2312300a1983856e1f9c1adee4807431080537e207ff49b81daa00c310304032840c100dc314054b95c31b04037285017e3 (cond (Nat.blt j 26) 0x1240194c84107b9c1d6f064075f41957f3adbe96c10ed65280436e54e013760eb6428072e7e96c1b64c53b04800af43845b9994186807de8806d99ec0ba1ae3b6fea6c177d2aa066c4185aa7f2a58e4107bb81be80769802a58d410a2a01821061b4be41f75067bed9728ec15c1868066a81cf45f107a801eac2eb06af81872066c01f7ecb9fa3b044abb7f2da8107ca00442e859d8f81861061a41f7366b2a34996e8c681068e81a4a09ea03c4b81507ba1aa81f7006f89dd018e400ad0ac8f2a10b8669401a392428f3066a45958f01865061ac28a22f307dc45e01b3b76d87dca5a0475eb63d069e1cae8c681060fc3b6dca0107d2ea07db0426db7dc95a04183906f8e99324ec1004fd8d8183907dac1b7b0739ddac186313b7e3074d4007d884f98d418600ee219881ba227a0b1241a320ed8718061f7192810a3a996e8ca8107dbc1835061841f67ca521090402950941060d41d0b841f6307ab41ea964c953a044d01b7476600a9c4dd8b81f63131731060841c2700a944d98b41838069642a439818300a1ccb901f6206de9cc09c887787ec0e107e2b007ae01dd9e81d7006eca59328ec1763272065e4407cfc19b9062b95ca3b064c7282c1060c41973069d56e81e692b406a9c183b07d9c3d00132629060b01f3e0bd07ad01d6c32b2e12e007a901d2c532ca0b056e3b5be96c1 0x106ce41dff7effc964390403258d41c96210904b901efe0076212055881a3b4760e8721804c7aea7d932a07b67f0ec10143265428f40097435041efc11ee9a85f8127e6077d81c3a06fd0b9c307f881f2c476a7c953a053dc03234659370ec17b707dac2a41effa65c93b041f7e07df2e9b24ec15e14f32464f946c4fca7dc32a041eee0eda74806593e4ec1edaf96b040078f994f242c172b07dbc02f9070a01d3c078d018ba062d8607be01ee87e27ba07ed81f62070b85854c53b13d69d724ec14644f1078ed94f0c2c172807db00141c750628c1977874dc3b04c804f41d387ea964c32b041c317b56ab070a400828ed3b7006942019eccc818a60f778707eb989066c307ee98ac407afa1f6d92810bf006899e418a4141fac1190f5062a0ca82f4187e061f01fae1c1ab67e4073a84b41f24006859e018a3101fab0d80f432f6280074212041eba4a40679002ef2f00f2081fa9064b41f6d21e94488cdc017e67506291806fa01876061e0cb01faa098941ef007bc8ddd1e1f801bbe00bb4bb8617d07ea43c0192f674061dc27bf3a10ccc5e8c480cd40585f19cc1ca006ef11f418a001517b672061d4187d07e9c498dd0dfc1efd075dccb01d2f235b64ca3b0436d90a0100b9d217807e919bc187206c061e828b532732606dc003fb6d416b37b9060b4ca96320904dbcbc01ef8281db0))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x15670a0ec85d8c2811f24bfa7c952a0400a007e98507de01f7207dc13895901b83060c81e7ac96e53b041beb4e4001e70dc9f53b0429e506ef41be756a4ba001e7c073a01be80a0a8282807dc04001bf773b071ec186107e841c73016071e8307e801860079e81ce606f9828280a0981f6ea96c53b040369078501c78060901bf8377603060c8bb41e3a071f81c3806dc8cac1bbe6e508282607dc01992e94f0036806dcc1fb10a5bc1b81a01f6507f941fe306962953b0715614b456407cdc1927064941b41a81ac00a1d028fa070f9fc81fb00c2824066881eae072e8197a072b0c8074b333f56006f829d770ec106dd41ea10028f8070f1fc01be807bd81b646e109a301f38001cc28f7070ec28710a2c92e1d2a58e8106ef81f3e079aa9f718e812fb06500d84286e072d0be8296a1b807cd06076901e7c067f80324c0c10a09c6fd4870c2c174a952a069f714a8106000193f064ec3b65920157379d501efe54033a0a3b41c317e50a19c1f3d07ce47a818fbc96f53b055c4bc9ca7dc53a041e3300c6503041b6406ec194a300ce55f9bb478c1e2d7e3060841bab0a3a41c3707fbc1ca3078e771bf96c173e07fc81bb0076d80325cd4107fbc192f00c96310403350600dba46fdefdff41cb500c964304033078025909410b60a0f0032e8dc107bd419f5070f5634192d7e3241ef1 (cond (Nat.blt j 29) 0x5ee4c535062ed6dc1e65536003c81c7a075f81bba062a9ce9d96e1314ec100843240425b306ef927ab003bd4c69d314ec1072cb6fb29e81062cc800f855ec18a8076b01bbc0a1d81d320a1e81cbe0a5c028b4625061a9f982a725f94ec1078f40062981cbc062881c7c1418a084a962a040372a5c10dca8480400a5c01ce0072c81fec00ee41cf37af6eb072d402ea1001062815c803ef068dc2831062a418297ad0748cba40383b2952010a6a0186d00ca6550403b30a1e4187307df42ed9c819828b35f964b071cc1eed065e403728d410669019a0dcafe3b0428e307dfc1df107ebc1fa707dbc286b068fc29b7edb95390470a5801cae964ca2b041d21069a40372a5410ca964805e8c3fb262010a1c01bf2068b17d7fb194e411f40708487f124f5ac4003ab3aa0a6c028aa4003b72841071840372e18100dc872041c3b061bc18655620a2bc1cef2b9073cdffdfe428210ba632804ef80298c0c1feca539041cea0d6956a9d2e94a815b81ec072e42867061cc1aa7005061d02ea4ca0106a941be700a930304286406fd87f04b7c952a040072e01e70067d872428620db7218046f2df294a8100df17841c2f07eb4183330186d072d41c6b771079b419f306ed41bed6f42028350a9532804297e073b01862060e14d41ce22ac07399fb01ff407707dabfb24c2415ae65a932a040258c0c1 0x15f70cb801dfd07ee41df50779418fd063b4f84193f57912b0f17a4071fd7e01c3fa75dc1b041fa4004d04d4ad428bb0a6e5729ef41cfd062c41d350a0ec1c214e225ba17e15dc1a158c7063ec1d2d0bdedfca7a0428e80ed742805d3714e8174dc63a041efd631c50b04012e12f4202af0a2d4296e2b00be3e1064dc3d42a7707bed2ac6c5eb1caa4c681001bfb0b47e8010804b01ce22aa072e018b4062a818e80a6b029630a58429b0073f9ed803b19541fec65190403fb1941ec6fe5b07fb194a4107100ed655041cee0608028ea06fd828e60a39028b4079e83883fb6d20127f0a2bc1f63fec5309041e76067e9ec83881ab07b7067a819f07b57a10a2a0282a0e320906fc828b87b87bf0b4210807f98c424126d365ca817b8d97e63b04edc03f40ff072d428e75ae638075e418bb0a68ca0680fec978042922181caa061f02e81d3c76a0bb076d95cc28bc0a2b01f30079c028e206fb81dfe7b1067a81f760a2a01aa80a28aa5f18ec177a06fadec65cb146c17b7bafec9a0612a5ca817b100fb83e440620a3fc1cab00feca4041ff40a3f018acdbfec9a0569830a2fddfdf8418bd0758c1dbd063ac18fb0a2941e7d079bc51803eb0f65a5062c81ce80a5e018ae0fecb780428bd074ec18e700ec953041db40a2881e7a06f901e6cb74c53b04877b071edd8027b53818b9062a41cb7)) (cond (Nat.blt j 31) 0x107ca02ab80aae81f0286e00c653205206ee41ef107ab41eab065a41bc2f003b28d41062c818b00a1f819240b70a3981efaca6521905ae1eec1ba13bc0a8637060c81c650aa801e3d009531104193c06183fb24c641fec91090403254c01267005c81d0297f077f8192e064a81c3a0a7d829f407589307bf01ef43c183c064e02b428760f7078e030a3060b41c60081eea065881a1acc18ac3b7005c41cf963407f0a33b6005c01c8194192c07580d060e828ea0a7c81efa0ba9538041927064d42a82873078d42933ca95109041c2c0db8328041c3d0a3dc3cc29f1381eef00b843104407c7fc00db84205ffc77fed8ec97a04000c5323041ee0079e819387b6d3b0ec17ab0628c036e10010fed848040073e818fc0648029e8141ee60a7981eee06665fb0d7ad2c1d7a07ae827a87a70a6f0196c18192a0a19019720058858c19587eb063fc29e70a7941eed281eb900fc65504186000fc955041d770a0d41d610a19c18f900ca657041ee2077b01c280716207fb23807eb84064989bc1e26065b828e65028603bb6bf16c174da53a04013d0a8a029e10749418b90a1dc293b06594f9d5fd8804c53cc1c2b23259086410a9941fbe06db17f43cdea4bd29f654e81004e818f60a6f9c3df881d22062d82874074e828600edb838041e790edb848041de4070801daa068f81a0021cc981068 (cond (Nat.blt j 32) 0x1002aa9574301d3e0a6981cae072b04060ac51ac1640b3120075f82c829d8cc197006df258b146c1012c06ec6f0a0ef67f065987c82ab60a5a81d3c141cac0dc7328040329cdc116034aeedb714e81006e21f714e810ea0aac429751428f1075f428bd0aaf81e7d10197d065b59bc19bf061a06078f403258441065a01e60079d019364600eda848046a5fe05bd58818220abec1cfd079072f428230028301818b643601290196d064bc2a37075ec00a3b29cf246c1a75c91b05ff59c400a0c50d4196107dc404a3075902a791ad5640b00a3101836076b828b47557f70a5c81ca00a20bf7b17f106bb01841c6e001eff00ec53204cb804a0075846a9a00cba8004032a0d01401f370aa9c2ae90ab0a5ccf00ca5310403294d812c6071dc1c790076326043071d02069b15b81ef8006941d2d6685e7075a4196b0a2ac193112d541ae57fb001d3a7ed0e6060fd7e42d41b627e77e8075a01e36065aa58a946c1011d868819360aaac2aa93a43ac0a3c1ff14c4e990959dffb294641078c41e028a5064b418bb0799cb18196706eac1e29061ad9841bfb3a13adf254e810096103055f8c9d84281005f41f2907c9c287507c8c2a250a7fc29f9065f4197b0658c192f063a418e36be7e1064a41e250a3acf881bf70708c1c657bf63d060e09c41c6b07fc6997246c1011c05ec296f283b2e1201 0x4021d0c410029aa00e54350400a6a002950c41002af100764260400abbd6e800a6ac021508410088401d0c9410029a77f4013c4032e44c10029b87a20029b77a1007510205e85b8dbaa9f18c6816bd007e01982932076f82a3d075e0292e0abc829ae0ace860abec5078b81ea612b58031d44c16ba07385a6b70643a0a65c51b0421d44201068b5ab04bc01f3076a8188292e0abb829aa0acdb29d486410abd8e0a6841f7506dc41db90a3e41d730a6ec60738c1ce56418606a9f194e811e01780e7076c82ec19a4060ec44028e607da0ba999c2c42c82860063c02066e019fa0b6060d418ad123007c07c45dc29b90e60ba56e067ff2a5886410a5d828f006eb82c83902cc2f805b4061ac1f3d06cac01ee0aba029a40acc1c0a4a01db40a3d01d6e4ed0abd41eb4066d01d6a067d81b6614186a07cc0300c9615041c27066ac1cb51276ad060c001ec681e725c197e079d81ef2065a81bf60b56ac84ba73a0401ea1e9602924076c028f007ac019b00759819f266862c00ba7440402e990012e90ab8829a655a801b60061e4297e0aca8014840c100ca75504297407da029ae11500ca530041f3b2bd00c9532041e6a0b90a40a0c819760ad27e0a807ba98b4187f0078d10a3f42abd0a684014c8041ca75209042ae4075853803d1a906079bc40aba8e36a00c9511059e21f194e81381870)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x112e0a2a01cf22ea00dc95404032541810aac01abe067a8be50e403194c410b607da42a6784b532a041ae606b901a22079f01e7a07fd01aac00dca54058aa9714c68100ca6330403294cc1f963109040294c4010dca318043fc297509f7bc0f61ed01ef1c99d294ca8172a531a0418a9065cc1e64017a819e7017a4fec05e7069f402f2a74dc3b0402f074dca3a0402ee1bd00bb6dd328ec100bae9d328ec100ba65d328ec100b98bc802e5336016d8adc02e4b74c93b0402e2a74c93b0402bfb64c93b0402bd323016b90f802bc1ea00aec7b802ba065b402b9874c53b0402b75fc00ad9d3258e8100ad17e802b374c953a0402b106f9402b006fa002af06fa402ae74ba93a0402ac06fb002ab7ec00aa8192400aa5ec002a806fe802a75f500a9588c02a523400a91b9802a373d00a881c22015c8fc80571ba4c32b04027e072a00570b95ca1b04056eb92ca1b04056aba6c91b040568ba9c31b040275074f4027407580027207594027207b9005623e00158f2e4c42410158dbf40562179015843cc053f6f9014fc3b2dd201014f1cf4053b63e014e9d98053a0ecb838040538533014d4fe405351ae014d0ef8053000cba7704053100dcb6604052f00dcb5404052a4f8014ad3d40077b418a0014a80372cd81014a00372cd010148cde4052400cb9330400aafc025d4dc1008b598c022c (cond (Nat.blt j 35) 0x403e9954106cc403ea554106bc829b6069981e41a2e23406be01e34962ca1b041a200748c03cb0ae842ab2182c3e0abe82ca606ca8286c0e7382af207b9052750c1efe0a4882c5aa01e32067fc9068b01af696ca53a041e390abbc1eaf001e3213756e0ef6ef0b0f02af80b2901b280a1a83949ccc0a9a01aee2e72ea0abd85ca63109040066901c7e1282e807be82a66003d48a01af7068dc1f2b002b7b0aab01b241480bd241ebe067e41e2c0ab89a882942b02a02a41efe07ca81a380a99089c1f3684ba63a048a88a48ac1b800a4e01ea80a8b02ae8a96f53b040101aee0b0d02ae807ad81ebc067e8dcbfb6e564106bfc2c01ffb07cc41b250f2078a42a3f0a2ddce01ef3b7ca53a0400b0c42ae50b60ad8065f7068941eb307bcc1afd07fe41b230789c28b5735071e400f807af01ec2a3c084fc2b61381eb2067d81afc07cb802c2ae30abcc68c1edfe03dc1e82b6807d0a9bc2c2b442a2d0a2e4bec1b23ca7f95b041af206bc019f4edfca8a043bc3a0b0ed874806df714e8106b845ec1fb7134075ac1da50bd1fb066ba9cb246c184ba72a043b610a01067a613714e81077edfb45e9f945f02dcc4201005e42a65166403b41c02af30b09428b92690dc5328043b6dd201082b34002bfe07aa189c2a3e1760ee07cf81fb606bd828f400c753304032d4cc106e00c95310403254cc1 0x10acbcdc82aef1291ef0aaedd0a986c10619c186437a00b841a3a00407e9090a0901dbe0acb0806ce84fc2aa4141b6407be98f85b83bc1b41b2a36f0abb02e82b02fc2c630edb548048ac2c7313206cecadc1f8196f0a3941dbb069fed7718e81001b3713c142aa100ca963041b6007bd98e8507ec01ba20ade01b2c06ca01a58ecf883a83cc1bf6070881d780a2d01c6a0a1a84abfb6a4e4107aec1d730b1a028ad0a6941e3f0acec28a90f9066929934cac1078d13a11ad3b02b300aaf13ac0081ef107fec1f77136076bc5981b3d0ac9439c1fbf071e41a3f069941b290660050b1b01c81cc598cf039c1b320a2062ac207bc01b3a0aff829220ac901b41fbe074068f80101c45943982c6b33b06cc428418aa12a1360720600a9ec183906eac1b3b07bc58d41901b81b2706c841b02a01ffb07fac29230a9b428f9073f43cdfa82bef06e847ea98b246c1069e212e98a81261068b81e6101d07bc82aa806c0b1b82c6c0f17080aec44c42d81eec00a953004183577f0dca538043b43b83b0032a54415f206ddc2825078bc1f2f07cdc1ffd3ed06c8403258dc1963c51b041db30763108041d6e061d48f818ff01506cc420a0c4282d0a9c41a3307fbc1afd0768405510ae9c2ab8302c640ac802cac06cc028720b1bc7f140abe02b280acb870a9801bc0294c1410a39def8aa802944041)) (cond (Nat.blt j 37) 0x418210a7d029e4076b12dc1ca806ca81d280fe8748042b27e8fdb6a0407c2abb3830600b0e4f109d82c3707fac2b6b0ad8c2cf70aaa4292b0a4fc29370a2ec9d01fc2cba06acc6f8182a061e44c81bbd06dec287b1e501e0aae8d00ca96705e0b0dcd00ca637049cc2c3407fa08806b41875082b600aa9829280a4f029340609c9c41f04bc1ab006ee81b780a1e07880282c336c2ab7701fe707ff41b7706ee4212a070e41ca10758428e500907fd1a0aad81ffc06dd82bae63a6c1fe606ee028a80a7a02ca81fe061cc2c320658c3a1d0a017fa064f01efd06c8c1f25068b3258c4241185677060a830a6e82878951c30b041df70adc40a65dc3b041c7d0abe40541fe06280b907ab829b601407efc7061e59c819306270b807abc29b50120aab9307ef87d81b643c5a41b6e07c919a0e0a5a8282e07eb81de81780acd83e4dfc1dc1b340eb3790b1c42af60abd188039082c19ff281ef6077901a25141aaa37e0abb803194dc1653c91b045064cc186907bf18918c7242c166e0c0281faa1740f51c19fb0a598f0a0a81de40acc8dec1b60165382aaa2c1b6a07c819901cc1b300e70b1b57f04181ef206884dd42af20e02320b1e87c828780c19310619c1efa0e30aa7b272a631a04006cf858cc0aaa0906da01efe662201fa81720f3071341b2e0e50b1ad7e803294dc11030a09c1de1 (cond (Nat.blt j 38) 0x428e40100c2bf55a50a0dc1a7d06ec41bad0a0ec0372584106af8196e06ee82afa0a18001b406dc41baf0a0c42c7700d00a8423045c82ce9067882b3f53220690698406edc1abb17b07ffccb57dc1e7b075840324c8c10a4b019f30ad8b6dba4ec10acdd4a43f43f1cac0241dac0b3982838962a31b04293d0aba428bb00ca3130419ef073f819eb0acf82922db6ea3b042b334260f90f8727001ba606e8a58b0c6c107ed4c842aef0a0d40060c028f00a1c01bae00206480007108007fec1bc2aeb782c694c1fad7c1b6350dada94ab86bd21e244283106eac1bed1060b1e82d030a2bc1e2f2b92e12a54a8101c3c282706d0aba4282f06ea42be166d0840b28063b70b2ec29310a2ed00b19c1fab06d85106e7523692ac1ad2310abf4dbd8062a819b5069f803c6fdb0b1981faa06d801b02ae8401b5c44da1a882bfd00cb637042a79368075ec2c0006b07fd81a82ae630282c06e981be834dd190b2e0292e065c828240aef99a81aa61bd0b1901fa806cf8e68f3662a90b18803254dc1141e2b078a428bb0a2a41d63072bd4076cc1d2b074bc18e80eda648041b327a30acb93ab299086410abec70a8ac1a78076bc847707521080418250a388050707ffc1942ae10a09c1ba106a8480b0fc1fa306ce4906654a3612a40b0f42b7f07aa401484001069d429fa00952030654b0c2c1 0x106b882d322380087421041af4341ab607c9d8ec2ba757a072482ae106480553e073b41d67427631a06a58c4241631a90b041bfc0a7f0007006306af41f236370ae8c1847a01e6972dc31a041e7ea65c31b05d0ae86c10fed728042c761ea06ea58dc287106df42b6938198dd1d0a8c6c1063d0006a6c789d06adc7bc8b07f07e82d200a58c032cc8c1077981de80628c1963308b01ae90852108041efb62f0adec19860aad7b6cc4241531063cd90acc6c1742b31b041e741e41e35250adcb6fb25a8162f0a1a41b750ad84611e2b507aec192106fbc28370018d606ac01ef662a0add941bb3662210a1d8406fb81af20a2c0283662e064a819240a93108042867732060fcacc1b731e00acfedd724ec100181306ab41ef36270adcc88828710a1bc28ff07addeb42b2b0ac85cc02ce00a3c5fcc6fc1b654600acf5ebadd728ec11bb01e0a4dc2cf43c6e07b46d9106aac29b12250b3eccd01de14819f40aaa439c90a3c41a223403b28d0100feca50429370828fb0a5c5cb01a241970ad842b6912f43c01b0a6b8888cc4c1b50b3e0e06aa07a819f10e40adb82bf606f981be400eba930428a700ca9370403aa4dc1063fc1ea7728068821d728ec1382b3c0ad904a94d8000a631304e0af06f801d660a0a005051ae1c1aa11ac3370a0ce12e94a81073e81da600ca323042bb7067d94a8c4281))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x41b240a0901f6c06ba41c380b3f82a260b480980297c06ba10e6e1318ac11429f50a7b4cc41da106baccdc18792ee3b200ca7350763b29e810080b5d830b0982ca123906fd8c9c1c340a5e02cfc0a1a8032588c10a4bc1b7107d9c1f650b0841b324353ae07a0adec00b6c818eb00763240400af0b3f0bc82a200abb9fa0182306ae08f5eb829f274db92a07b27e96c13c1bea002b02d690a7fc1fc1af907d22623b601a620aefc40c01d4c9010b5cc2d418e50a9062e460b6801fc00aa581841ec8908e48881f41af73490a6841f81df50639000a90b5981f01af607a223238541a3f0aef030600dc310805de070029c1e81af40a598196e070c828f4002981dc8807f81e41af3570073fc1d7d069a82bbd0b5f421791787a7002941e01af24a55a4fca31090403b24d410ada81b320a2d01c2e002882d3f07506bbc1cc7f08c4e068e029f526937812b0789591fa14297956c077b5d370ca8184dc32a041b418ba0fed74804c801a81bbc0a4c99a81d740a2902ba406ed0007e0b4ec1c41aeb06f1f822d068d02bb10a7c4994dd049c1e211f6073de997b0ec1069841d720b5d82ba20adf8296017006e981b68077d8bfb597b0ec1062da13594a8100962130420709428ab0a6bc2b6506988e88547a0ae9c006ca028e6fec9219041ee7b65c92b041a3f0ae936dbb0ec1001d4c0661ed068 (cond (Nat.blt j 41) 0x1642931b0429a700a93130406b90b09419ad7240a18c306b88adc2df50a99418635bb0a69489c19b6008742204790cb031f0102c3c4e21f106a941c720ae22e2696bc6fb0a5c01c22003c0ac81942db30b1cc2c6b0b18c2df7060781b3d3436e10a0106dbc1fa27216b6065b02c220ed2370800ed1c1c7906df4293b30aa0197306d902064f006b40b08019a80a5901f3e22826b6ff0b6edae1ac8296c06ff82bea0c18b1b73c91b04cc8cf9694007fe0197165a910a06dd7246c133b01abc2bfb0668dbe82db60b4d429730a5c418350a8e42bb30aea42be10a4f418376b706fb41df1060f08902be506cf8196d2660c18acb73ca1b045d42afc7e2001ff3065b01fe9b75ca1b042afa003901b311c8f08f81e67142c6d2373ba081c6f2ba0c2baf009c829300a1b01f3406bac1aec0a8b81ca8002c790a706932500a5103042af616222c4c00b6b9a9c2bf30be065ec8a029373b60778c1ae90a89c1f313e60a4b41c6b0b4b4032a59410a7d02a300aea81869060cdee88a02af4002f81b2b070fc1c3b0b49c20a4ec2963067f41b6d0aea41c690a5a400a4b88b8ecc1c3a070f81f721c19fc0aea040a0d0ef403b2a5413bbec9621904ee000ba06c9c282706bb01c3b0b48c1c373600a8848b822f5066b0187d064c81da5077841b6137c071bc00b9075f0584dca3a04187b3391400b60b7 0x4287e06206c844072f01be00a490bfec9539049b819f40658088c1b7208acc197006ddcfa18bce84023173b281fba003fca990c5a181aea0a1a42ded0b2ddf2ee065a01afe0b5ec293f0afe42bf70a4ac42b10c49c2c7507abd0e01b7072b951a054d018e80ac88011d0a6fc29bd261067c0193c1ff06db94b01b7301bfc8901fa8eca310904055a6f00b0f180b1f028c286425ccc64c2072d02938142bea01bbc2c3b21cc82de562e443e4a81ce8bc81bb70a3ec03fb24c16f226506793f24c4241067a81a72067c07e510fd6250b0cc06ec0b0e0572f0b7898ace7372ef0a4d81f7c0afc029b80638c29b623a067a41a711f8408904813d806eb0b0ddcd8bb82bfd0759c1a701c19e174b931a0428f6db9ea3b041cad0a4c41f790af8c18e0003c89e41c32070981c200b59018b44303be00feca705da39bf2968100024c40c172f2e7075801a690b5f49f02dba6e40b0c188c60ee27520206eb1ba0db819e75fc0f40b0a8072e2e6074fc1a680b6e5b8c2c2f6221470b5f09ec1ca774ba91a04292c0a4a81f7200a9103042be50aeec2b2f062e2d97286c10f40b09800a80a70aa8c1ca301af82c2a182c6a0710c28320e826f5fd7292e1201ae7061904069f41ca226d070a01ba60aa888b5c85b88da029c19bb0698c19e174b631a047a43b57d42c2300606b942c7c0699c1d3822a233)) (cond (Nat.blt j 43) 0x419322ed476b7ca32a043071fc19324ab3b40a1f7fb2542410b9e802c2b27065d4287d0b2f40202282e2a0b2f82c200b6f02c7e3e2071d81bfa7360ac9819740a1f02cbc0081c92e32e20abe41ceb0739c4ec28750b6c429210b3b42cbd0aae419e70b08ddf0efc1e3507ff4192d4714a90feca38051d51a4032a59010032ec0030a2cc00828b60031644e50020b9d401620730b2ac206ebcba01caf072944d41ce30b69c1bb10b2d428f90aa841c2126e001c828ae067a4e0b2d0a9022b9073881cbe2b50b6a82da83e70a3c81a250aac02aa83a237c362001c428ad067a0d2a30b2ccc082ab10aaac2dad074941ceb27b0a6b41fb1005070302cb20a2b019e72a22c9e42e225c2ce82a327b2a10688c1b7d065bc28e8072e0de81c3806e841cea277060fb6e7a56c123700fe9550403aa58c10aa84afc2a730aff49dc5061d42af118187b1c6d8006c202cae0a2a019e327e1c9d42dfe4c2ce40b5f02aa627f27727d067fc196b0a3901cb437606df41ce6273060eb6e7b16c123396eca3a042a7e0a9d8af03f89d0dc818720abbb6e794ec1061ddcae4c6811b1931a50b0400a28819bd0b1f82dac73f067e41c66070e8dc02d76062dc8c02aa00a9e90b89dc9d03e828be6f00738028ee00194494ab0473e071941c330a4e518c03fb18c173c0b5f003f2590101d241aed0a1b0488aa42df0 (cond (Nat.blt j 44) 0x10b0f42cf33620a2bc18e1152f44334093063acbf0071e142c3c0b3c830a2b8227257f0b2b01e66073d8d8418e0112f02e3a0b0c828760b0802b2a17a077f01d2a06ed81eb22fd0b0a8e005f9d6c2c3b0b3c4cc81e750b2d42e390b0c4187f067ac9c01f2b07cbd5f82bff0b2ac5e4061c51a33f062f828ac0ccd02c2a06ebccd829b00b0e82cf04a00a5f02c204a407cf0193f067a8196207ca81f240adc81dfe67f0b0902cfa47e07ce81d280196d30b5b01cad071ed28c29a106a0798de941ac0658682e3a0b3f82cee067e02c307ad0a0b91341d264e506a8c2c660b0f0292c0c1ca00648418fe0ca63280428ab017616402e380b3b02c340b3f019f67ab0a0b0b07490ae42c724e30b1882cf40ba80fc018630a0b8193d0c2ea60a1c8afeca509041af42262f40155160b8d82cea0b0c82cfa067d1ea4282a241d222b70c3b2592010b0b42c6f7d3802c610788428a70a2942ce74b35211f90affc2b291028712f42404d23140b8d02cf8067c9e9c282a064e42ce80b0b02c300a0a0707480ad42c6e782c2aec9f53b0440ba8428790a28dd2e4ca814b02f1b7c932a0403d020e0b8c02ce40b0b02cf4067b9e8c28240c1cfc2b10b1a82cec0b9e0fa0183b17b6e542413b606bb0bb0034c3860b8b82ce20b098cac1d760b3c819ec7a10a0902c2406ff828f80abe9ce8ac41eac0a198196c 0x100309606a9c00cbe4010c07e3fc004141fb2d4c42410040b4c400c2d3800333c0031c00c1e42c2d0020780a3b002c20750b4dc1b30077ecbd818790a6ac1d630020760b0e80241d4da8bac1b2e0a3a430800720aed02bb0075801ce00ad802ce8067b001c50710730def8da0ba41b2c0b49cbdc2c6f0b1c4bbcbd82b690a4f4029940c1074f818f3004141bc1a41c4d98b9c1b2a0a394abc1ce3dbec97a042bac77c0b4901982c6600306b068e00082cf8001ac6b81b419540b1ac2d212530b2ac40a2942c310b0b42b39079d41d3907b842bad0b0e4332c185c04c01a3d073ad3afb27e8ec170006b069482c690b3fc20a28c2b37074dc1ebf0b0dc2ea50a9bc1f250b0b42c2f07cc5a6330ab53907494f00533f0818f6001906a81a418419c1f6906a904079bd00b19c2cfd079c453c2ca70b994ca094e700db742044ac5ac1ce64ed068e1dd3fa58c2410ae9c1cb3074cc2cbb0accc19bf001981f6608d0b1902cfa17832110306dac00650630a2f428397b8001912b0196a0659c07c18db06114a33b0b0c41bb633d0a6dc2b790789428a10a28c2c2b421760b041d2e4aa4a406594196801d06165f07d84320ce42c2f06ed0cec29b5cb7210905476f4a80658c19ee065981f2e0add81e220a2802c28074b128807c6))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
        exists_eq_left, v1110, v2749]
      cases h 4 5 6 <;> cases h 10 11 13 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
