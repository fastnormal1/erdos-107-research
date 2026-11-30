import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,false),(1675,false)],[(1674,false)],[(1110,true)],[(3021,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4012413407654180400ff076431804013007652180400fb07642180400a50670cb87080401340cb96080400f8128076540804012607653080400f1076430804012207652080400ed07642080400fe07651080400e907641080403803fb704100f00fedb50400c03fb2d410192c03b72c4100600edca70401003b7294100000017c100edca304000000bf0403b6e9c100d00dcba304060b00dcb8304058036ea0010000000fc100ba9840400c800248030000043c100dcb7304024036e9c01001b4032e5c01001ac02ea5cc100500dc8760402c400db87404024000033c100db87204018032e1c0100400ba873040000009f0402ea1c41002c003ae5801002b8032e5901002b0032e5801002a802ea58c1002a002ea584101d00da8630406c036a184101900ca8630405c032a184101500ba8650404c02ea18c101100ba8610401c1e002e6194100707600b976504018b00a87610401018c0261d94100000003c1060009876304006d00b965604000000ef0402a194c1019009874504024029d900100a008654404020021950810060086540040114007654404000000ff0510076542040280261cd4101700b96360402c01d94d810090076534040000001f040261c9410040076526040000002f0401d94901006005321304010010c84c100000023c10043211040000006f0402e58181 (cond (Nat.blt j 2) 0x400a39842109040122954210904026afe32109040268fb32109040266eb32109040264fa32109040262ba32109040260f93210904023ee93210904023cb93210904023aa9321090402380b098321090402369632109040234f532109040232e532109040230b53210904022ea53210904022c953210904022a0af54321090401610fea98804013f0fda98804013d0eca98804013b0dca9880401390eba9880401370dba9880401350cba9880401350fdc9780401620fed8780401320fec8780401300fdc8780401640feb87804016213b0fdb8780401f10feb968040086a0013d0ff0cb87480401ec0cb96480400fb0cb86480400f90cb85480401ab1350b875480401aa0fe65480401a80ed65480401a60dc65480401a40cb65480401a20ca65480400c5a4026195c1005f86e02e595201005f036195201005e832195201005e02e195201005d869835d95201005d069031d95201002174003e82f032e1ce01006a432e58e01002e032e18e01002d832e14e01002d032e10e01006842e590e01005945d41d950e0100216d003ac2b432e1ca01005e832e58a010038036e18a010029c32e18a01002f036e10a010028c32e10a01002a832dd0a01004d05901d950a01001f432e0ca01005a82e58ca01004f81d94ca01004a41d90ca01002cc1d432e1c6010058832e58601002a036e14601 0x100cba6194c64100aabb6e4864100caa61948641006b0daa61d0864100c9a61908641008a3f95086410089bad50864100893a95086410088be550864100883a5508641007fae5508641007f2a5508641007e86ba6150864100d8bfacc864100d809fb72cc864100cfbfa8c864100cf3fa4c864100cebee4c864100ce3ae4c864100cdbaa4c864100cd2ea4c864100ccbb20c864100cc06a3a60c864100cb869cc8a61cc864100cb3e58c864100caba58c864100ca2a58c864100c98ae2618c864100c93f94c864100c8bed4c864100c83ad4c864100bfbe94c864100bf3a94c864100bebe54c864100be3a54c864100bdae54c864100bd2a54c864100bc84f2614c864100bc04f2594c864100bbbb10c864100bb3a50c864100ba83fe610c864100ba2590c864100b985afd50c864100b905a7950c864100b8859ed50c864100b80596950c864100af858e550c8641007e87a7fb72c241007e079fb72e8241007d8797b72e424100690aabfa61c241007c8787b72d8241007c06ffb72d424100783b6e54241003ebfa594241003e3aa59424100992ea194241005ebfa550241005e3ae550241007886c7b72cc241003bba594c241008ca6194c241004d3f9508241006e86a7b72c42410039ba5944241006a3b6cc4241003efd50c4241003e7950c4241003ded50c4241003d6550c4241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x550a442c100c820ca442c100dd11ea1e4c828100dc91e21e54428100dc11da1e4c428100db91d21e484281011f8c85942c100cc90854c2c100bfd0c9442c100cb9094c428100ed0e8ffb72ea4100ec8e87fb72e64100dfffb72a64100eb8df7b72ea64100eb0deffb72da4100de7fb729a4101093fb6a1a4101088dd7b72a1a4101083faea1a4100ae8dc7fb71da4100fc8dbfb729da4100df8db7fb72d64100daffb72964100de8da7b72e964100de0d9fb72e564100d97b72a564100dd0d8fb72d964100d87b7299641009f8cffb7259641009f3faa5964100cefb721964100f9bb6a1964100f93eea1964100f8baea1964100d90ccffb72ce4100cc7fb728e4100d80cbfb72e8e4100cf8cb7b72e4e4100cafb72a4e4100ce8ca7b72d8e4100c9fb7218e4100ecbb6a18e4100cd0c8fb72d4e4100c93b6e54e4100bffb7214e4100bf7b7194e4100bfbb6d94e41008e3fa594e41008dbaa594e4100e8bea194e4100e83aa194e4100dfaea194e4100df2ea190e4100bf8bb7b72e4a4100bafb7218a4100ddbaea18a4100b9fb7194a4100893fa594a4100bd0b8ffb72c64100bc8b87b72e864100bc0affb72e464100bb8af7b72d464100aefb725464100af3b6e5464100adfb7194641007d3fa594641007cbaa59464100cfaea19464100b80abfb72cc64100ac3b6e4c641007aba594c641 0x40570864953b0403f2748653a040470954e32b040523a7db82a04046c54b932a040569876a92b0403e8874a92b0403e6874a32b04043687a962a04043487a952a04056486a952a04043087a942a04042e87a642a04042c87a932a04042a87a632a04042887a532a0403b4572874962b0403b2570874952b04052f56e876932b04052a865932b0403ac56a874932b040526864932b0403fa566879532a0403f8564879432a0403a4748652a0403aa758632a0403a0748632a04037e748532a040566932cb1b040564932ba1b040562632ba1b040560532ba1b0403f4542b91b04053c632b91b04053a532b91b040538432b51b04053632b951a0404ee862a91b0403e8542a91b040530532a91b04052e432a91b0403ec87a951a0403ea87a931a0404ba863951b0403ae4fa872951b0404b6862951b040337842951b040520378832951b0404fe632951b0404fc432951b0404ac865931b0404aa864931b04037e4ea872931b0404a6862931b040327842931b0403a6542931b0403ae4e2879531a0403ac4e0879421a040320748651a040370728651a0404e6328651a04036c728631a04036a728531a0404e0432651b0404be321cb0b0404bc321b90b0404ba321b50b0403aa954b30b04037c541b30b0404b4321a90b0403a087a910a0404b0321950b0402f8851930b040372541930b040360) (cond (Nat.blt j 6) 0x101a95b9261fadac1018b17ef72fa5ac1017e772ba5ac1017df723a5ac101a8b6a3a5ac101a832a3a5ac1019faea3a5ac1014e17bf71fa5ac1019c369fa5ac1017af73ae9a8101aff63ae5a8101af723ae5a8101aed9caa3ae5a810178f73aa5a81014a35faa5a8101ad7236e5a8101acd9aaa36e5a8101ac58fa9f6e5a81017ab2f6a5a8101ab5992a32e5a810179b72ff96c1012df6e7f96c1013c3a5bf96c1013bb65bf96c1016b7b73ed6c1013aba5be56c1016e96a772fa56c1016ab6dba56c1018caa1ba56c1018c2a1ae56c1016cb72fd52c1016c15ff72f952c1016836e7952c1015ef723952c10128998261f952c1015df73ad9281018c69f595281018be9f1952810199e9ee59281018ae9ed95281011da1ea59281011d21ea55281017da1aa552810188d1c21e995281015db72ff8ec10119f6e7f8ec101587b73ecec1015c14ff72fa4ec1015836d7a4ec1015b14ef72f94ec1014e772394ec1014df73ad8e81014d773a58e81014cf73a54e81011e9db2e4e81011e1db2d4e81016eaa1ae4ec10128e152e4ec1016daa1ad4ec1017f6a2e58e81017ee9ee58e81017e692e58e81016ba196a4ec1010a21d2a4ec1016aa192a4ec10119e1ea58e81011961ea54e81016921aa54e81011861e994e81010fe1ea50e8100fe96e21d258ec1015dd6da1da54ec100fd96d21d254ec1 0x405ff5e462c008763105a5b572c00ea9600403a594c100ea6570418d04499923d19918836e9520110d17122d00ba95106e9b94ec12005f77d189b87b6a14e41386a8b953a06a2e552814b10ca84280598d0a14c68142900ec8480a2c05f032542b61bd46b69d2e4ac10fda878051e41d0842010086320041d8c82014360ca8328041876a394ec13aa0f80c9532807f94c8241016ad6c11b403f6e9416ab00a87410432e9d2010fda748043f6a12010b637e36a4db64a17e22c46c0178119d5ecd8d685a8d9f83fb69a010feba78043f729a010fdca88043f729e016ef6f30e600dc86704d84dd4294cd403a59541344a0b11344029d0901a7c963a04889188043d1252a32a74f1106be9f194e813829cc82012ef016cc02594d413e943de963109047f0bb829d08201014e881a01a843a4e21fa2e80a742180405e64343b837227a5fd1a646a0095435069ee54e81a7b954a04029cc9010a743280429c84201532019e372ffaac101997b73eeac1019d372ffa6c1015976ebfa6c1018ffb73ee6c1019bb72fea6c1018ef72bae6c1019a98e772faa6c1018df73aea28101ad18d773ae6281018fd8cf73aa6281019d98c773ae1e81018bfb73e5ac1018fb72fe5ac101ae3aa3e5ac101adaea3e5ac101bf7b7ee5a810189772badac101ac36a3adac1015a988771fadac101a9ea1fadac1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x10bb1a232a7af4244a40e20ef019918ec40c2dc2d42e90dd08cdac3943a0329d0e01272018e421e7442f8f94063c0b362e7a562663a16216467b0aa77c23e0ba218897d8af01b3b6a50e412a311992e1b94ec1eb86539057ddb9005fe6e5238eba9309053cd0864c2c12b26f1018d42b189d7fce94b2712730680a411ac98f8bc4c852c7aea44241eda951905bf0de479c077b1e2671b86e95b052dc78ca642951b048080eb8643904a6bb53a018b59a19d120a45ff7765f762b0b04002618c41422424501e9db09b86f02a8937ceda92190499c9a5e07a4b1e964219046f032190a01eba951907aea54e412f32ef2392356a4076310805af6e1b952c15a1018fd98c29d7a96dba58842416b027b0c862180659394ec16ba5bfe952109041d099bb6a54e41017f98e53806a0329cca0100c9651041cca7ad63b351484e96d01b894e20dcf06c89a81ebae994e417da996e405fa0715b206c1c03a58d415ab6fa4419df06c5b76a4567218530a0432a08601da8e32b06a2e4ca8157b1af01799cf5bd47d87a8c017cc1a9795cf0032194c13b60c8632805f4b71f3017c18e12c98ad9917b98f0e0076326041d884201eb86219041916fdcd9bb9df98b032a15201c8dba6a044a57069212c402594dc16341f61ec07a4283a00cba87806a16e46c13d06832a10e012f14ed53d074320804ca144281 (cond (Nat.blt j 9) 0x13ab5c4b4072e16a6b81a21a4061891f11d872e026e483a8b00c864205495284032991817a33e80feba48043290ca012302b0eb9510904e9c05762e444cc803aa55415a724297ae194241eb86519042a432190e0100c864405de8efd01824656f96b63a10a00bf0fe07666d015c0af8b0f186b953a042f4ffe12e94e810fb72d37a015b4ae42f5ca1bddad15d4af43f1ce19c50842fbaa544241376002ea54e012ac4280e003aa590e4129ccd6c805676f93af6e41e31ab2b50074326045b803950d412672252230c8320804b0f151c8ee1394ec10c84328050c9942c16f100e964506a5b952c15a1c8da96a06a2e50e81da9e54b042ea50e012a33f90b100bd953ea67f72142ea96e53b042f82ea592012263f60ae01ac1ba59cd9ad0cd9c5a0f85d52df890e43dd2ed2ad1d4dfcbddc80aa5bf15b449460618c3901d0c420163247ae0c42410e6a7c964a0432a0c6010f23f9006c10d1dd50a1946810d0946e46d53b42e36a3952c101de42d43fc2d8032e9c013f40ed019acd667403898f5ed19a40372a1810b87aa22026c1fa0e84265300ca632804732d00ba95304188da8b985501f90f869bae98c6410ab1b1086310807f94c4241018a9889bc4190067e6630ba6357ac26506b1f32a50e662d63963f4a54499d4edbb918c0372194139f019859982e1d89fb82e42e82ec2dc3f699201 0x43f9cdccb8b89eed98007687291f72427b835895db06c08cc07677281f6576163592d12e87062f5dac5854f94888c89a81a82c46bd7c84d15f94c1a894a05f0ec85f8329d0a01712ac79c585a099e54014a120c85108055e4036e4d41a85b31b051d59fc03fc07657a32215cbd7811f8e89fbc07211ef7f02c50065315043b0c819d0014c40817a072c5bdea9310904de0df8ff9ef44d51d807e47acea95309057e00254c8c12770ef5b90fea87805c9cac0bf98c1eac0277529eb9530905efc07361321528d2a5bdc79418ac73a4254211304f122123916d0ca7418045f57804893d97c8e81e959a15b14813f81fc3f0b47a1b6130243a85b93b053a4acc457f32f16867f0003f7290147f0c32e552010aa4e61601656a80ff122120015eccac5919eda9c3fb6a3f8ec12ae1200da821804000eba84044a4a9c3dc00ba9548055d4c944f99d5a876a7f8ec10ba93280407605ae6ec47a0f04746ea1b617c36a2fc06900a743405272a1f122900fdb9504e17c1682818828c83f413c118b8190199cf1aa16d8fe84e48e01f32365928176a06a84b953a04072614d941b02ea58201da9fe5b07b6a542415b02418006fe1ad0096513054b02c019c073572800985310432a14e012ef16f1261271310f9eba851904fa17918d03e43e806fc1fb33b4735fd22752177c76e0096501056a002594441)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x147aebe56c1fea9109051a11921ae94e81060880062a5e889b81b14595a0032e19817ba7f100c8634046d048c720db11d98ca442c1feb910906196e46c1435061b0d9d5eb6f95b04da99d8077b26706534f56126911cf493631af00c832205ce03f70ca0136500990188c2660609cfe96a0de09898dbfaea4e4100feba504fc81a41b418330ba9528054864c2c101cedccdaeb9f53b043a94b3fae542410cb9328052d007ae7e70d4d418e423d1f65775bb6b55ab2e52bf7fe060f8193a060e99a58fc7fe95209043c0cd9188f98bd1fe479050fb01fa1f95ec168c9dc021d88415745b86b25a82bc7fb47a3f263c7f70ee3342f20dcb138ba5bd4ec17f801ea47c56d81839fe95109055c5fe0afd98dabc6806f3fa58864143a7e57ed5220a583b951a043210c6010c83108050c5942c16e27bae96f54b04076222e308c0a7f16647b4eb8f95b07ae3f96c163a6303261ffae196417a22695ab6a546d46b7eaeb8f53b0403ae0d416fd5ef1f6a7cb32a043fb29e011e0060d939c2ec6c40062d42d02d8000feb850489003fae54122553f26177a563337008653305500fea8604cfeb853904182347a7eb01ccc885cd46cc38c1841b0b00fea9304511fe4b06085c0053100043f4cc7ea4c424173d1d0b0ba0182147801db87f7faa54e4100fea95040254c0c1fe9530907faa4c2411b123476d 0x48f55a9ee85fc9c514818af4342b64f2313338503a01a828432e54e017392e50c2d418ec23d669329588e85e46e81a803aea4810a700183a2a200ea95304a320326176528060cd3651b90b048d88e40061c01872060ddaf81b819e17b422f7f66ba0636fa008543505bec181fcc8c9bcdbddbd5bc49f8dbcbf418307037215201c8ea95a0723ae56816b2603721920100c86350721ba56c100863220418314284fe1712634763ae9a8138b2a70084320048b7b2108641539a7dc84a041bc3fb69e014a12cbde9f2d52810ca65380436a152010ae2f0ca8e95b04372a1e0101bedbbf23a552810dc843804037c378a65b91b05bdc19088018c006b7027500620f61ff6f60128d96ea46811958803e1375061b9bcc07fb6b600f965505aeca9f723e5ac14dff4182a0e224a914f8a5832e94e0147d00183267e7b82a62a40a60a20772a80fdc748041ad5f49009832105dc92a99d3fae546413b5333065e4186427f1eb0601ecfea9519044c1ab8d40182474c863a061aea5681133536feba9190489032e9520147201ebc9ec1e418d5d4192623227d544060f90c56fcebc9e59b5695a42d0a2fea93190488432a552014b1019c927ac27827a00753210419741e22840723b51230fdeb9fb5b05a8885627a2feba959059ec9cce84066e00753230419696751fc2730716c9d5a842bd4ca442c1270) (cond (Nat.blt j 13) 0x4990b88182f5b3ea9f53b04698006395ccd2847b8c84ae0ae4b8c2a10ca0137a1a97b2063c54f8afc182c5e2122063e400638c197b1352ff061a42dc1bcc84ccc8904c431e73e92b60ff2e10dc832804de146b6122064e402260b606e0f401cb84c9e991f8187547c1e9062ac1d8990cd83e803aa58c10830b306706b064d9aa43ac0061c47d4fe98817a8f90a8800096435048e54e8adc9e03c8037d32f0710018a172806180182c77277076c2793ea3e4062d8b5bc706954c14c94e95d8bec18b82f90cdf0cb837218a010018b82f412aeb9f54b043f4032e50010cb9438069f250e815f632412284b951a04da432a106012a61b61f77c798397aa7d52c101da0ee8f81d886ecab723a54e8100c8434040218c8c100ec845042d5ce8db8032d0d810fd0cb320807fa54864108b4ef5275eb061fc00fa063fd6819f01f0cd98ee54a81061a323ad8e81feb651904006291bc9cb960a6067b81d4182a6f06ee52054d7361818fb5a62b82a16fa061f022f8381e038100b066e0018a32bfa7dc83a0437218e017cd8c3cc1d59d4d3352f10da8438049d06907941d4d0b301cc5ce470630650bf00e95150723ad52810ef00eb91207fad4424100b95110402ef2ed0c5f01b42d45f4dfc04344f46e40697fe062c48fd0d95b0182d0cbb8bb373fa628106b0a20b337d0a317b063b85e806e4432 0x1feb931906a5908641185c723aa5a8106a77d12f3c0069dc18e747869cf001d909813818f67f96ff6b13a53a137b653b90b06996e4ec16332f20818fe201996f58166544b8b012ea196e4ec100fa9350402ea4c41064e003ee8c815b600feba7044a00feb65390418f616779513efeba5390531a5491a0197f5b65fc12512f65ba93a055cd8d44880067e4ed8db9ae00531064f802d94cc100b95330432d4ca0106394032e55013b13696b3001922063a5dc03cc18a81207ae7ac069cc2d018fc07f35e986c018727aa7a87a43314222e116a3b00ef0638c2d43984bc2d82dc193b7684ae0b80ba4e222b3622e92fd12512d5605640e11703b82403aea00110b28964ba93a058b002ea44c12e356b4f53d3123480062bc8f0400a8745050fe10aa46c10e41213c4bc02bf1aa63b1200e50019fb06790e0bd37e062f4b0e2642b91b048df23ad92810dc84280407640f8069803d01a67069b0187c4b274192f3364b47175020a230d9807634b36d2c47f81a2763700eb95507ae7e96c163906298f95dbddc482ee27037fad90e4164ba53a058c43067c819bb142d032990a0137400186f1f32b30ef4e5c8eba6a06992d4ec1004918b818345b81231250018eb7390668d29ccac1871064912a51244f47d0c9cca592e54e8122b138187b88bc1dc3f58dbfaa54241220fe9643904dd832d90a01)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x13a3067b46f407f55b1066f8192736b4e95a3194bd7e55fc02a54dc1172530065c43b0abc1b8e841d018e20b9ebaf93b07faea42410cba328059ac03664e40648819e900ba93305f9c6cdbf569d6a4fccdf039c4ddfeb9fb3b07fae4c2410b20cb95280418b21b3a65b32b0419e20019e30c18fc00eba910438549d68df8c03ea064b418ee0678402d94d417616a55b30710da063964a32b05ed8500f9cfb44b40372190157e064d56b9972e4e81001aaf064fc2eb21ba8ec15a536e062d418ab1aceb9fa3b040066a01a8193206757b7a91c606ab0193e1ad0b700eb8650448ce0700c23e01242277a600ccd9ec7f831ea5fb22d0019a5115e15a8a00cc47f19e45a0194006ab42772601868722259b1ba0ef0ee0cadb001aac7715de8c190192c0613f7068e86f43d403fa590142c0b00fd0b206494193577265eb93a05da418651bc066f99a7217acec166c327feb3109057bc02e4c4c10018f641e06499b3ef4a706977d14206a8019301a10ab0f80c7f1ded7c43e4d4c5f81e1a7ab170758bc4f4006a95da9015d913b018601b76643230cee8ee08feb9539057bc7e8077a0f50f80aa11da97a85066dd99807796819225eb0661fb2194e417604e81b310ed83cc3db217a4ec1767fe931090419b366201e8c4e07a373faa2816600f2066c559005e5063b81a760649828402190881 (cond (Nat.blt j 16) 0x41a3b00943030418fd00a9434045980771066a17b4a068b88065d6ea794ec13dbb9a81053237a6a2eb5310904ced39eea7f96c164cb53a0773ee9a810dc642804076a066841b3676e72e4301e967a294b04a09a7aa7e96c10fd5f7061ac00629018a20094323056844eeea7952c142c065a800608419a02002ea590100cba6504eaca896fc19feeba9319041862642931b056ec3e6e9b952c1067f4187c00196d7fb065e803ae154106ca9d8819a300eb65105cf52cc197406b881aab1a4dcfebaa051e1e80d8c1a35008642004ed2ea3952c1062f0187600fe6550419f6dcafe6b07ae990e410ec0019eb1ab065802e51067c579019f30b47600b3065ec2c01aa9401abb06a901a6d77277406ac41af70669448003b2194146b0a307716c1427350a127066501ef81aa206ae41802994d0197b46817b4aa46e061f1e888982957d994ee46c16b71763ef3e76bb3f8631b90b059b805bf073227067b02ac1aa4064ec913fae4ca417f40a2c65e93b041d419765e74633ed1764e9469221002a01aa15b83ad3ec0c19f7082815e0197517146222017546801cb5350798065b932a0596a4ca8172a065c52810f85c4035fcdca4f00eb935056c91f8f7e63a716f1e1430067c4196f400066f019e20a4065b00150c8410678d6d1a3c47246b63ec0a222522900ea93505fbc6f5f9d6bd96e8ca81 0x106afdc91bf818ea2a81a4001b335a95a5471061e460019f0692a019e60e65f2067ec3dc186c067e54e018fa2cfa4f8d480371d0a0174cb93a050ac806cc11b823e90169529419e35a15f3061d6e9ba56c10cba6480590aa46c1ea6421904ee373fa9a81261067f41a750ea010848813d41f800688c9d5932e4e8152d06cb05d41b6d93a4ec1b64e53b041879dcfe96a0519c186a2ef2d98818b0117a032a54e011fadcafe9b040067f371bf96c100a965104188032994c1063163a64b93b04006c95df019b04720018670679819a347f181b20068d019e20619419f02e600b9535057b019e30bf5070f706a8c5a0a001b6e060cc3e418650679019b7066edea41871068c9c8c1ac3faea2015003aea4c1065fee3aa5681066a81860063b0b84d0698c2401a33066fd7a018322bb101a7f72a72e3e915ac8006da81b717a9067a9e9419bc068b8182f0f5066cc19b7964a53b043c41a7d162102e41a31066f5798ae7ae54c64172772b3e6931ba0b05ab8006d98182b0f1b64ea3b04186200a5323041a3aeb6530907ad94c6417217253e0fea31090658a8c6c1001972066a019ac065c018ba062c1c80ef419fa2f6676b8ea54a041a26fea510906e3aa5a81962a51b040775066b01b61779060c419b060bfd114ef5dcdce5c950ec02ea4c011f32776f26a450ad84c89ccc622061d84a01a69)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x55edfad3bd39d3992e52f53a9eadbfcba40064f81960095803acbb91f53b95e800689c193f0be3ab46b42c63d72700900feca4043001a2e4f406aa41a7a2300a74a1063e818f8069f02a80064e47ccbfcba54ed4e4e9c9e1c8d8e432a50e012657e6001d41a2b0730723842fd081bb37e30747e7068d0ae8bc06e818e11325390683a51bb2763fe001a2a0722fc0c21b93b75bc7ac611900068a41c4bec03fae90152c536068fc90feb648046dc3067f51843f4f896e59d589d8b57064c418bd46476d97a4ec1741ab32a127f0018a3068c018a106aa9eede9c02e994013b1064b82d8fdc9d49bc5c9d2ea4e8137e33727006ac118018a927cea6f95b049f498d93b6b8ea64a041aa2001a0bc86b4bc427a21773342717220019f54390f566d621062d41a2a704980067f81a01981952d819f40f4620068a4494f7b64ba0c2a590a011ac521068d06b5a1aa062ccc859ac1aaa16d4370bc7f9001a394b4067c8d7b43b7060f05d12e019fc0660f25fe0689c48c18aa068a42c4187e067e1348c4365782ae291f02cc8d424a1572236520528068ccb802ec8c58c92c8006ac818bf5775ed00542110418a21e84aea7b952a0464fd068c04eb651090402d944c1060e42d98b52b4cbddbd284006b8cea8ab01a793e9b8e964a040060f928dbf92ac0068c15bc03b2e8015204777f8060f15981a7f 0x110d914e45cc1a7c00cb860046c85e45c6d97a8ec106494006ab46f81b2d00a965504be4216f1af004f0192a36306489ba84f52fc1b292f9001b6406aa86f01aa41003b2e9c1081a6c069882e11a0cf8187257a5780a625ac8006aa01c3b06c901a6b069bd48c1a61381a745b31419b70c02594cc14662bc5fe0a42a31f90ab00192d069a4c0d6c41a72521068fc1a6d06cb81af637067b3e84ba068a50a03b15dc28dadcf8deafaea5424100192b06eb81a7e5af068c42b93fc9a4580206bd0da41a2d67d4b83e6001c3606bfc306ef41ba607446e27f069fc29c032a5901001a3a76a47e3751419fe42f06bb41a6f32616b067c1f067e1ac90c0bbc1affb65e32b0419ebba9fe3b057f03a5972cca81069d807b24b1eba9219059fc04f6068d01a280a5070b81af7068f81870060c1fd93e802ea48c11333f806b3b74777d7bdaad9f571ec063cd2b95841a23069d01aea600181c2c06bd41c2a068f03fae9a010a64bb0f206ed81b7b061ac9d05881bf05a3069a0186d060b5fcd3dd6dc4097a53bd7ad2a87a819a54ac5675b106884bfc1ae8270599dc18f1001c284ea4f06b6670063c0193cb85e93b05b8c006ab93a99a93b13b8006ab41bee063ec1a37062cc5e4d00654310401d90d0106b901aa906b8819fd065a4193d06a9fae108641b8e954a04192d1844eb081f92cc3a81b7326c) (cond (Nat.blt j 20) 0x4182701906e9c1aac62e067e8d8018265e80d863280406dcb1cd1b88196c066b1ac18b03aea1e0101506dfc3d41ba33373a04c18ec061f8183043b481c7a1c1b6bfe96429056c41ae4652ba1b04200223c0659c1a697274fc00196e071e81b633e06ac06ad426bc4254292384fb7ec0019a7069bcbd93e9cb403c1b7906df4cc4d061e0182a303bc2ea58e01434060f4de41aa10648c1b2c1cef4294193d4b15ab06af8506694197f3bb2e932a066ec1ab206cd9390bd07f8c8363ad92813210d8432804b9a12ea4e8143806c94006de980773fe00a9530041b312ed228475232001b781818bf7330608d0b8183732a06e856a9eb53a045b8193c2f100feb550419333a3131065b43cc1cf6a794ec106cb57908908b8006ca9bf47b0db81ab43b13271eb2ee41dfc0060a01a724b63242ea16f6ea09bb87a4badcf1d7ba068b85c05b800609c1a712f13f52e973d065ccb84bd40064f81a762e1137069e81901c6a06ccdf408070f01b274ae11ff0398db03069801a3a0fd092d0fd1ba137bc0169c29c8a0183106a8807fa4e9652b5bb12c8cbd698006c90197706b9c1b3c0719c1b300719433f20e436a068f4db13a19e401d0c90106a85ab0b8c0064e41c6506cb819736a76a93f406a813981a33068e422262233ab7b7014e83c01a7d0e3001ab0241b30069cca1e206aa87062c418637f5 0x106bbea572c6c1069d85068c01a2a061e036190e0157286cb54a0419ea0ec8638040067e1cb818b406da01bab5397300cca0072113b3345bf0002e440c1532b10b04de21b2d4e81067001f41beb06bc01abe06af01a7c069e81ba572a06de44062b8a841aff62c96421090436190a01012b90b91b4a994f4006506b901e41be313906f9c1aec07381356306ab01ab806ac0206cc58a0ee89f52b42ed1b01c2353b326757f01a363a6061981800073841baa064072fd256206addc95306eb81ae307806f884e01be606bacaa8ab00259094106ab0b081c3f06fdd8999b09ec007600feca5041abc06fac1be323806ad01aa86529cbe82070b94dcfcc9e58a0006ab5ac41aaf06acc1d01be206b9c3eea1e0146673a4a7a9cb53a049d81a2b62100b9503041822621950b061b2cca810d8621804006aa01aac06ae01b41bbb06b801828069f0600eba82050fc03faa10147f0fe8648049ba1bae4e815f84806b7400067881cac06b45bd8193a00ec419e106606ec04981a7d0c32d94e015e206888dc81832300069ec9b81a7f06a8c1a7719006406ec81ab715cacf6b3096e486b5526069e49a0d5f300187827adbd4ec1060bc32d8ca01001a7f069cc03fb69017c1ba90ff06eb41ab2069a9fe89990c9b80706bdd7b898d4843aa0ca010da8328056a96c803e58d41feb6509042a58ca01))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x12e17fd23f0609ddad6ec800cba620457b80ba6e477e5fe097e84c56c41d81c790b306facdf13f19c819b2001ba40ee070f01a61068fd7b1af59ad9b4df01b7e3a000dca7204fa6a32d4e813796610b0029b2d4e8119ae41a3d001bf106cf01b7b4fc081bcba4dc8bb0006894ed41d2806ccc1b15d8ae5ffc3a01c32070d81b3b2bf1780eba6480402e994c1a6b953a0698ee46c1068dc1a353a06b33e02fb0670b8428631a042e0af2132d4e810019fe06ddc1be940eb81d210ad06cb01a41955bc1a3a068f03841c2b070bc1b3407285a88cf0ab81b7143e068c8df4ecc19f6eb9320904df4ef037214e013b973a2b07f042cb91a06172e468136206086cb95a04294d94afc82b30b06bd0b10dc420806132e4e812b34e72ae428510a04dc3ed9442410eca84804d9bb2bedac100ad5debb2be5ac10eca878040067bcdfc1cf207e06bf5a59580e8c1ceb0b2070801b250638c1a2706e981b7706cd19cc43f33b92ae3753e2067f53f9ffd5f8206ee9cfd833b2b52b2777631364001a36432950b04ba4bac0067b018e067006cc41b7406890df01cef07b06be974d4f4e801ce80af06fe41b2266263e5f23844fb7fc7f6555ec1e0b99cf1fc81be106edd4941aa806a90b6a6069a21b2d0e81432b50b040067a418bd06cb8df41ce500b95150402e544c136eba9510904196457b3faa281 0x147e06afc4f453b500b9305041c3915b99ba07981be9188c81d88294a41a285fb001be6069b4ff41d7006aa44c01c7a071f81ba33c1ae306ba4ead2d81aa74ad06dbc1aa106af44ed6f81c383ec072ec8f95b04dd8ea95a0763aa5a816e26e406f941bbb0fed748041c71baa568174d853a043b218a010ec8648054816f8183f7a35f23fa00a9103041a3e067f83aea56010ec642807fae84241223060bc00698048c1c6d071c41ab637e3f00758c1b625b13bf4a906ac01c2b075bc1aba06ecc1a743ff4a000b9506041abb069f41c6000b9504040254c04106dcc3b02a01a3577b3a506506ee1ebdabcea56d91849c46fcf0cc80506ec818312f73b70f452d0f52f97c0068f018303ec074fc1b6a0a35ad069e82141ab2001bf26bfa6cb95a050b5e819f0ebc03f6066d4fd41be1001c6b068e01bea06ec41b7b0708d8cae42c100b64350402d50d413e5074e01b6307c5a6067b41a71203e01c62071981b6b2e9156a81a6b069a4ed01a37068e5b9c1ca86631a306ea1d32d4e816e83f3626a7db64a043a8e8c3ad9e5510bbcba8ba432ea120121ba96a4187a5ac374001be35285ff1364e75b607b071f9ba41bf03a1521066dd9c59dc1ba40da8538042dcdc969d6a80071881a2f06f841bfa0f2071810cc184efc1d320be06cf41e81d96801a6d00ecba305106a9019aa064f14cae42c1) (cond (Nat.blt j 24) 0x106bd01af606be8381ad81c36171072fc1be4062e018e0062f8ea0eb0ea9c803b04e83b43901a2c062900073801aeb072b85c01cba0617c4f03e02801bbb0f45a47403b2e541068a1a90d81206bf01af406bc018ac77c070e832e90e01139842b91b0690ae46c176162f00a84260436a10a010a821080484b60c1caf063b018f4478679070da0ae5468147d7fb6eb3f5001bfd06a9059c1cb506bb01ae8070cbae3d52c16ad520068a7fb2546414746e8064d8fc99a003729c01a7c953a04006fe01a7f06b8c1aef06ed598363a552816be6e406fc4fba9f610e81a7d842a059899bc193006388ef80344a81ba95722c19a92ad3f9067dc186f32f0e606ec4573367f5310eba848041ab033172cd86e95b04cd40361910107a130001a77072a81c621c19f3061ac4e81ca466f0669403b2e4c1426075e4812506e903842f579ca06ac81ab406eb01bf17e84643e25ef1f8a62b91b0419419c0298c94106aa81aa8643b298e0172506fa03886b8fb763a9928156212a32e074001a71421075d0312006dfc2f02e17881a29141aaf071c84d01c7e072881ba7073d0ebd2e81be44b106a95280fc01ae1069a50c04073901c3c7af1bf3b91e00795ea06fb1099b8cef402e441414740620618956c1be51273ea12856007a32c001be8069bc306ab41c7006aac1ba56776710743ad4b806aa41b71 0x1073e15072d0dd81c661421b60f336d067e40072b41dbd0708141ad073dc1cfb072cc1c65068d0bc8c00dc866041b77069ec18232f2072d02902942141ce22ad10197b26163a6eb6e736a0018a206b801ae232406fe81a620111aa073d01cf8072c01c62068c4bbc1b75069e418210628c9b08142882062841ae1062c41bf9069840076e401d90901073b01cbe065ec1977636063feea4c424127106fd81b38001ca61a6073c0d36f067ec1cac36e2ec072b86ba1932cec112106db01a6e064ea192cc6c1073b00066d01c25071dca061f09941bf61a3073b41cf1072a41c3b068a8ba003b7204136b067dc1c26427128865ba3b061972cec1067a41b6706aac1a6906fbd8cc1933865b32b0402e8c8c13287ab072c818392a9a95b30b0599c4b9486cc2c112f86cb52a0402c1aef0e91dafc60728818273ff101c321200c3c03c45068d41ce00f8865cb1b041b68001ab506bb41823570066a41bfa070f41c6c063945857919881bb106ecded43ec1b31128064a44a44a84ac00c1c7f2019a806fe43985dc1ce506fa9c981acdd08fc1ae4003b8506f941b27001ab218391ae81aea0ea95380419a506fd91941dad174073881be706bf41af906bd41af7429ec8f54b0434360ea722068b83b83bc3c01ab863f065903ae546e82c106f841b23001aae06be1da90f81db106ec97fc2066881bf3)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41af6001ce606d073b07981d303ae071d8cf52069fc18f561c946c81c39651bce8dfdc6c418310639c1d343ab0769172ff32c073b94077d0ebc1a3b6b0063cd1091cdda51d81f55a5aac01e5074cc1c3861dd1498306bd11069f81b01ceb074bceb41c7533c063d177241b146e3a27f61b0060c018e66af063c8bf8ea9cf0eb81a3a075bc28a9ee4ca814726f46eb064e419b7376001ce306a329073a478c1d31074b4eac1c733a8076855070d963dc886bd1b0e8143ac068e01a7c33a063c9fd06b8182e06391ab418f038fbc18e207521080594ae46c1068f8036e180100b86570614ae46c12f706dc403b619417f8d65e93b07613a4ec1154f836a14a0172f467a7d652a069f6d52816e86bf064fc19ab2f201e072f46dc1d2507484dfc1c6737c075d49070a8a0dbd868d180dd083a0068b01a7032e06399fa06881822062e1a8418e4a8cb54a04bbc193f67b6e606d07872b463001cb51c6d41d23070a087644f6701cbbed86539052fcbe81cbced86439041de1435062b0d801cfd37b0718cde01d7177453985cb93a052e818b50d8532804236e43a17d2760a437806f899ec1ab6001c627e172f462006bc1cfd5818a807088273e33c072d41cf9377070fcdd01d6d067e8bacd98bcccb41c31770535062901ab8064a99e41ce52ee06ed81ce33270a317b43832207185f81cb918401ae 0x1001d81ba6001d7eea54241001cfeea4c241001c7eea44241001bc388006c0dca97804006d4f7001a88bc006917d001c17a000670eba62804006f2ea001bd0a8006b0cb951804006c0cb53080400603c006400ca9660407402ea55c1001cea4f1001e630076436040074804e80073fc01d50c41001e3e3e9001b6a62501369500fba9506e9be56c106ca56c3ee54424167542942cba6f54b041d3006eb4055229d4503d4bc186e077e41df70778018720694b90eda87804187306895ce5ad81cb80699ddd6ea3ed6c1feda65904f87ee994a411e806d883698ca01074a018ff070b7ee98c64106da9bad9dc4ffe59086416e4420ba8f54b050881bf4074c40076c9418036a1cc1067f85ac1d6f003076a802101f9007071a401dee80181c7a005072f00141ca6004076dc02819e9009067a802019ef007067e001819fb005068d00101aa300306df00081d38001c3e1eb074e41d35072073c4ecc1c7b3b0069a0d89e3dde94b1d5c1b7e06a91ca8e9c18fa1b74743a87fc1b6060d818ec1819ba07485bd037604787ee0f64192e4ca8106be40073a421157281b5070073bdb070f1c4723a67fa1b41e9074ccec41c7906df0e94cbc1cf15c1df747957256c66d01406dec3065ddc9c6d01bc1cee681c3b6d1c4e95fe46cc7a01d36074c8ec01c783ad076999777529a8cb32a059b81820) (cond (Nat.blt j 28) 0x57e800f70ea073074301ef77839530e472f77d0c19419ac081dc19a6064d01cb4078bdef495f90a6001f01a75078b80076cc1d6e0ad608143a41f83c03718ca01fba5109058f294681002bc025440c1064b42dc1cad643a91b041e27001d67441e6406b95972a46810ab0b4065f0192a5ef072a9ecc01030759473c1e62fba6519040082f43a828180c2d8197f4fd078881ca7069a4192706a001dab064a82802d4007e0b407ac437299201066f1206f071b019dba80074fc2fc90eb002ec014c40412c2c83074f4708188fd41b8e9050ab001d3c182ec1e25077ec1cee073a02c8f0eb36106988007b882bc2c82c090e241d065dd8aa4c6810093103041bce80fc5e078881ceb431950b0418fc06a0049018210048c182600488183500484183c003c01877003fc18b4003beea7ed6c1003d07a800ecba9f54b0400f4a9cb54a0400f7063e000e7ba9f53b0400f0a95cb3b0400eea65cb3b0400e765cba3a0400e643300394db000e72650039818fe003946f800e43b200390bac00e422b0038ea4f2c6c10038594f2c6c1002fc19b1002d190e546c1002c9bd400b2067d400b03b2002eaa572c2c1002e2a4f2c2c1002daa472c2c1002d24c72c2c1002c94c72c2c1002c01a29002c41a74002c01a79002bc1aa6002bbfb6a5641002b01abd001f3eea54e41001ebeea54641001e3eea4c641 0x40083382f00119076c401440da9328040101a70004541b310042c3f800c71200023c007a1461d142b0ca9528041db0079dd60a8077fc2e1972a4e81075e4d65ca32a059cc1ea30050a10040f30030f700207afc00722481261419e9068a41da9079c02bc03729901077dc2c81d78068c0666d079f42e01d6c0a900fb935059770ca8107d077cc0144881daf082a41b21068fc1a2d076842c400f80e00780ff003e43841dc3f80083a00083004d41a360f3066e83f83f44ec1d01c72129004cc488182a7ee0806420019840fb0fa07cb81c6e9bed6c1fba6539041ca5079880243fc1a7a0b300b9537047068842002076881b01c83941ca2068c801c1b210b507b06ad42efed4c424106f00fb955041b0864dc53a041e750799d0b81d2e066e81cc00a9071943f01a81a019c6075f47079981e3c3c1cbd066e41c806c9065801c3606ab81c3206e0c4066b020038828c1943b0065b0ef064128006064f41c2f0fd065072f41e3806aac70b10e9061067dc40af3e043107a071841981903b590a0164dc93a040070b03e81881cba078d41d7664ca93a05f42d0e33bc002e41ede0e5003e1e81cc83ec1d4c4201078c5efee990c64129f076d81ec1e2e101e029c19a7)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1675 : CC8.value h 1675 = h 6 8 11 := CC8.value_turn h 6 8 11
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1674, v1675]
      cases h 6 8 10 <;> cases h 6 8 11 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1674]
      cases h 6 8 10 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
