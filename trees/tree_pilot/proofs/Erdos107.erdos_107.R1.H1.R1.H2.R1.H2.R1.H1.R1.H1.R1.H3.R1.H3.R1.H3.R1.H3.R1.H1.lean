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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,false),(1675,false)],[(1674,false)],[(1110,true)],[(3021,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013212f076540804012d07653080400eb0db820804006b0db720804012707652080400f7076420804012307651080400fa00fedc50403803fb6d4101100fdcb40402803b6e9c100800edba50400f000edc930401003b6e5c10000002fc100edb950400b000edb800400ae000010f040372e181002ac036ea00100d00ed9840400aa00ca9820400a800ca9800400a600ba9840400c036e9c0100c07f00db8740400cc002340201ec036e1c8100600ba8760401002ea1cc100000027c100ba8710400b800d98730400b600d987104007800db96404007600cb96004007400ba96604007200ba96304006600db86604006400db86404006200db8620407403aa194101b00da86104064032a194101700ca8630405402ea194101300ba861040240326184100500da7650400c0329d9410042c02a1d84100000003c107100987650401802a195c100400a865504000000ef0402a194c100000033c100db844040000003f0402a61181001880261d141001800261d0c10000001bc100b96440406002595001016008654204050021950010123c01d951010103401d9508100400edc37040000005f0403b70cc100c00987350401001d94d810000000bc1007653404000000ff0401950d8100000007c1009872504028024c8541008005321504018014c84c10040043213040000008f04010c8441 (cond (Nat.blt j 2) 0x40271953210904026f0bd54321090401ff0fea9880401fd0fda9880401fb0fca9880401f90eca9880401f70dca9880401f50fba9880401f30dba9880401620dcba780401710fed9780401700fed8780401750feb878040084a801721e50fdb8780401701370dcb8780401350dcba680401e91330dcb9680400c78800878c01681bb0db874804012d0dcb6480401e10eb96480401bf0db96480401b30db86480401b10db85480401e31310db75480401e10ba75480401bf1380b875480401ec0ed65480401ea0dc65480401e80db65480401e60da65480401e40ca65480401e20ba65480400c5c8026195c1006f86942e595201006f036195201006e832195201006e02e195201006d86cc35d95201006d06c42dd952010021aa003ec5b836e1ce01005d836e58e01005a836e18e01005a036e14e010059836e10e01005b82e590e01006946881d950e010021a5003b04fc36e1ca010059c36e58a01004ec36e18a01004e436e10a01002e436dd0a01004fc2e590a01005d85cc1d950a01002903720ca01004bc36e0ca01002bc36dcca01004d42e58ca01005a41d94ca01004e41d90ca01002c849436e1c6010048c36e10601005905841d950601004fc1d94c601004bc1d90c601003ec36e08601001ec36dc8601004dc1d9486010049c1d908601002803cc36e1c201001cc36dd0201 0x100e94ca6618c864100e8ff94c864100e87f14c864100dffb14c864100df72d4c864100defe94c864100de7a94c864100ddf294c864100dd7e54c864100dcfa54c864100dc7254c864100dbee54c864100db6a54c864100dac5fa614c864100da45fa594c864100d9f290c864100d97250c864100d8c4da610c864100d87190c864100cfe990c864100cf46afd50c864100cec6a7950c864100ce469f150c864100cdc696950c864100cd468e550c864100beffb728241008bffb6e424100bdfb72a4241008afb6ea4241007a3b2a1c24100bc7b7294241004f3b6594241004ebf2594241004e3b2594241004db2a59424100783fa55024100b97b728c24100b8fb724c241004bbe594c241004b3a594c241004ab2594c241004a2a594c241009d66194c241005b3b1508241005aaa5508241004e7950c8241004df150c8241004d6550c824100ab7b728424100aafb7244241002cb2e544241003d325944241003caa594424100a8fb70c4241002ab2e4c4241003b2594c4241002a261084241004c25508424100ac7f8c8424100abff0c8424100ab7b0c8424100aaf2cc8424100aa7e8c8424100a9f28c8424100a97e4c8424100a8fa4c8424100a8724c84241009fea4c84241009f42fa60c84241009ee58c84241009e7d4c84241009df94c84241009d714c84241009ce94c84241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x10119b2ea18e4101283b7294e4100ed3b6e54e4100a87b2e14e4100b9ffa594e4100b97b6594e4100b8ff2594e4100b87b2594e4100affea594e4100af7aa594e4100aef2a594e41009c72e194e41010bb2a194e41009b7b2e10e41009af2e190e41010a3aa190e4100ffb26190e4100ab7b2594a41009ad1afe61d0a41009a51a7261d0a41010ebfb728641010e3fb724641010dbb72a464100dabb6ea4641010cbb7294641010c3b725464100d93b6e54641009e7fa594641009dfb6594641009d7f2594641009cfb2594641009c7aa594641009bf2a594641008972e19464100ffbb728c641008872e14c6410099fe594c64100997a594c6410098f2594c64100986a594c64100eba6194c64100fc3b7288641007cf2e148641008e725948641007bf2e108641007d4fd661d0864100e8a61908641009e7f9508641009df2d508641009d7e5508641009cfa5508641009c725508641009bea5508641009b488e6150864100fbbfb0c864100fb0ed3b70c864100fabfa8c864100fa3f28c864100f9bb28c864100f93728c864100f8bfa4c864100f83f24c864100efbb24c864100ef06b72e4c864100eebea4c864100ee3aa4c864100edb2a4c864100223700ecc7d4ea261cc864100ec7f98c864100ebfa98c864100eb7e58c864100eafa58c864100ea7258c864100e9ea58c8641 0x1011ad50a8c6c1017b0caa54681010ed6fe1ca546c1015b218a546c100ee610a546c1017910960ca546c1017898ca546c1017810ca546c1010bd6ce1ca4c6c10158218a4c6c100eb610a4c6c1010d550a4c6c1011856ae1e50c68101095ca194681016c8ca19468101085ca18c68100e8dd214c68100ff5ca14c681016a90c9946c100de6e4f282c10119e152a42c10108550aa42c101688c86a42c101680c86942c100fed50a8c2c1010f6152842c100fdd50a842c1010d61ea54281010ce1ea44281010c61e88428100f8d59e1ca542c100f82086542c1015b8c86542c100d855861d24c2c1010acdf61524c2c100f9550a4c2c100eda0864c2c101094dde152442c100ecd4de1ca442c100cce10a442c100dfe0ca442c100fe54c61e4c828100fdd4be1e54428100cb5d214c28100fdd52084281014d0c85942c100ebd0854c2c100df90c9442c100ead094c4281013d3fb72a641010a3fb6ea641012d3b2ea1a41013bbfb7256410108bfb6e5641013abb72a564100ffbb6ea564100ff3fb6d964101393b729964100fe3b6e9964100cb7fb25964100cad2fbb725964100ca7faa5964100c9ff2a5964100c97b2a5964100aeff2e1964100ae7b2e19641011dbb2a19641011d3aea19641011cb2ea19641012b3fb728e41012abfb724e41012a3b72a4e4100ef3b6ea4e4100aa7b2e18e41) (cond (Nat.blt j 6) 0x6e3254e8100dbedf254e81015b953254e81013aee3194e8100da6df194e810139ee3290e8100d96df290e810138ee3250e8101a82a1ad4ec1013de1d6a4ec101496596a4ec1019ea196a4ec1013861d2a4ec1019da192a4ec1013f659694ec1014a21ea58e810149a1ea54e81014921e994e810148a1ea50e81012cdace1d254ec10198219254ec1012bdd2194e810199dd36e0a810149daae61f0cac101982a1b0cac1011fee170cac1013965970cac1014ae5530cac1014a61530cac1011dee3294a81011d6e3254a81011cee328ca81011c6e324ca81013ce1f24ca81018e69ee58a81011ce1d294ac1012c65968cac1011be1d28cac1018921928cac10139e1ea54a81013961e994a810138e1e990a81013861ea4ca81013ad52a4ca81012f61e98ca81012ee1e94ca81012e61e90ca81010ed8ee1d254ac1017a58e61da4cac10119d8de1d64cac1010d58d61d24cac10178a1924cac1012e51be1524cac1012ad8be1e54ca81012a58b61e50ca81010add2194a81010a5d218ca81012bd5218ca8101095d214ca810118e597286c100fe6e0b286c1018a94cb286c100fd6e17246c100fcee0f246c100fc6e0b246c1011fd50b246c1018814cb246c1011be1caa46c1011e550aa46c1017ea0caa46c1017e14caa46c1017d98ca946c1017d10ca946c1012865528c6c1015f218a8c6c1 0x4066fc96ec5b04066da96ec5b040734db9ea5b040621cb8ea5b0407fadc6ea5b040665c96ea5b0407f6dcae95b0405f9cb8e95b040728dbec95a0407b4a86d95b04062b7fb987ca5b040639a96ca5b0405efb86ca5b040625a87c95b0405ebb86c95b0407a8a86c95b0405e7b8ca95a0405f9b7ca95a0405f7b7ca85a0407a0a86b95b0407badcae54b0406eedbae54b0405bbcb8e54b0407bea7d654a0405bea97c54b0405bd7bd987c54b0405b3b86c54b0405b1b8ca94a0405afb8ca64a0405adb8c964a0405abb8ca54a0405a9b8c954a0407acbac654a0407aa5a5b8c654a0407a8b7c654a040760a86b54b04076ba8b964a040769a7b964a0407a0a8b654a04077ea7b654a04057f87a964a04057d87a954a04077857b87a654a0406a2edbfc3b0405b7965f93b04056dcb8f53b040766dcaec3b04067adbaec3b040762dc9ec3b040676db9ec3b040674db6ec3b040672db5ec3b0405a7965ec3b040738dcae93b040736dcae53b040539cb8e53b04053bb95ca3b040535b85ca3b04057b965ca3b040531b86c93b04052fb85c93b040561b75c93b040573965c93b040529b84c93b04056f965c63b04057aa87c53b04057872b987c53b040521b86c53b040571b76c53b0404fdb84c53b0404fbb8ca93a040379b7ca93a040377b7ca63a0404f5b8ca53a040373b7ca53a0404f1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x42a590e0101e95694a2cc34e3dba407a45a40feba480461c5f018700e04700fda878042e41edb00ec655053d92a0e81ee89e96d461c824a2db9407a05a00609c3fb69e010feba78043faea2010b60ba46a583d93c9290df1ed89d96c403150d41ba7c53b06e9f152c100a73240429d0ca010a7210805aec00609bb6ff2ac101bc76ffb2a8101bbb72bfa6c101bb76ebfa6c101ffbb6ff26c101ba76ebf26c101febb6fea6c101b976ffb268101fdb6ebb26c101b8fb2fe62c10018a6edfa98a04006293b3ea62810018a26bdcbfa98a04006281aef2faa628101adf6ebf9ac101fa3b6fe5ac101ad72e3e5ac1001872ca8f96b0406afdbfec6a0406addbfea6a0406abdbfca6a0406a9dbfe96a0400629372bb1ac1001866da8ec6b04006192ea3b1ac101ed36eba5ac101a872e3a5ac100183eda8e96b040060f32a3a5ac101baf5fb2da8101eab6fb29a8101ea36fb25a81001834a8ec96a040060ff6bae5a8100183dd8eb96a0406bfd7ec86a040060b2a3725a81001820a7dc96a040060d41828a8db96a040060cdff29f6e5a81001824ba8c96b0407f8ba7c96b0407f9a87c96b04063fb8ca96a0406afb7ca96a040638dcafe5b040637db6fe5b040768edbfc5b040060c3b73e56c1018cf2e3e56c1018bf6dbe56c101d836ebb16c101cfb6e7b16c1018af2e3b16c101ceb6dbb16c1 0x1da9ec5b04c900061b4eb6d97b0ec11dce48f82a57c807ae7af0617a4064b0f7a077a0a20dba878048f88e98552061b3b2590e4116f0feca8804b061a0ea3b6994e41eda953904036e99812373697e9b65c93b0588003b24d4137d36dcba9309072ea4c64142307e521930b05cb41872b65c32b0407a17a251ddc03f7294163800ec9550403b2954114ad437294e0158ef01900060bc0150c8416e96330fec5480405fc4745fa5f22e400c953704c16df25528167901ddc976c063d0b9dd889ed52e1141d8c8201074320804fa59dbb6a5464122201fd9dcc576807bba9c54b04ba036e13e8478220ea951090405f27705f300fdba505d90d2b940cd492c1801a18f0186700b7434047f8182c24d005310104186f5c1d0c4201eda651904af43f699201532910b0590ea46c13800618c183343b37f3405e9334060907d9ceedf14ca81b74c53b06ea714ec1b64c53b06e9314ec1007432604c9836e90a0141824ff50aa54681009510107b2544241cba910906e9b256c12836e992011d90aa46c101cb018b42a71e3272ea54641632950b0590a546c12fe0db642806e9b14ec100dba640406f53f82a2cba95090407b147c0ec5264ec4b866112a3b232e7ea5e55aea314ec1ba8c54b042a0c82011c2a10ca012307b6428651a041d08420142a6e70a963280725b94ec1013f59c0ec725b952c1) (cond (Nat.blt j 10) 0x43e03e407fb1f01f256400ea96505af0cd456b00638c07f100ea95505b90cdc1a37ea9521904fd8ad85e856a40e45200dfdc7b07b9581ae4ccaa5b94ec16ac062fc0065fd5a851b2a794ec12af29ad9f8818e1243f05e43c071806a50075323041a2232b3e7567eca950907b2a546412ab36f4e74730f80aa3e90ec0ee0ba6428043b94d05062f3b2990e41a64e53b045c9abf2a7f96c101d950ca542c1ca9e54b042ea50e01019e19e4a98b30da0a908d1eec0254c8c16ba6b86f667566d22b062cccfed9324ec10690a70b50a0ca6e95b06df2992810eb0aaeca9109050a42e818bd0bfb7c642a045890c64e93b0407b70fecba8043fb2de010fecb680418a73e75795751b11ad060eca9539049e0ea8c0c182a06365ba93a0598418c414efd19c388199dc818b7067009e3b2994e4113d13b2c7eca93090599bb2a4c64153bca9fe3b052c8ee9188372992010638c2f29938cac176701990182b32b3a70a27746350ba13962100e965504026fcba65390437fe0ae1320f2536a65e93b04e8d8c40558d163b23a25d843a0b565d9418aa6801c3dc800eca97055f0ce8ae88a019310ea6b77fa7af061e15d9fb080c18763b62f2ea54e417622670b25fb019bd9f6ea7b16c132901ecde842d880fec988043c43fb256015763342b4222064ac5b9ac5fd02d818725707e600eb86504366a678 0x40241c418680b3283af6bfb26810fec968043918fcdf4bac036a59010da9648046ac183c7780ee174064e41a28c964219072e990e410da6428040067d16f4186c1a70018f906381be02ac1a0e061cdd8418f33d07333a6008543505d88ebc2a4c068d402a594410ba65380436994e013ee00ba964076bfb1a8112300ec653045c9c985066a43882ea1520117e1ee1b81a24598003f995417a44f17200f60da832804c696008a44f998c5c53b45a8007f703faa1e0106199cd018e600eb8530403aa15c172437773407b3031770ba067d08956dc4eb2e9946412623e216c4e86fd165001a21404e02e087283790ba9538045e003fa55416f60cd067b16bd1eca651904e4e6000372a54132862e4ac4aa064b2df28ca81032a3a56c12651c06bf701a3d069a81a6c3818250703d7ea95319055bcf42b3b315bc819e40d5c45ad5dcb0ba963805b7034ae60395fe41844cc18f812779d00182e0ac12412c4a513f138015b0372a1e010678003b2e9815d81294a80ba8328042a0032a0d41ca8e53b055a55bda8dfc802ea4d010ba9648044a82e8c82010fd5d3063b9401ac9fe018c190194182c065fcafc4d41d41881a3f3c1a306803aa54c120900ec95705ba8ff5b90cf4cac2886115cce3cae4df434a13f30b84f51260fa0fb0ec063adde1552ea7952c13a201aa43a5494949fa818e91240ea)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x11267bb07c781e9d1e30a310032a154100ca95504ff83e54b02e1ad80065c019377b80790a00689c03fb29011221216803b2a4c100fea9505707406be803b294c100fea5505dec6065d8900c96550589dafc03b258c11e10a7067a003fa59411bf4351aa76a0af537ca8e63b041e40eca5219052c91ebfa5486410a401d8c2f8589ddcd06a7ad0f40f50f617d5c6846065fbfa590e4117e1030ea4a50e00e15a75a31b8066ec6b03c06b719394ec123000a0790a6001a90c08f04bc073e064944f5dc85e05f087a8066cc1aeb7bc7b4164e96f54b07b254c241ec9521904025948c1081951e48dc4a800c2428072001938142f82cc03b2a5410b607d52a42a01cd818fd735064d82cc1ab4067c418a42f12790ff06077c5ed42b3e73bf16613476a2003294cc17bf67e27a4f2765065b003950d411ac963a51b04bd07076310804fb659294ec1431a50b04197501cb9cbc19ea0f82ea7753e012d76342416d13f2727793e63bc31da4186f00a532305ea8ac4abc691bdc1969b7c964a06a59086411680dc6428045db193a8ec11f90018f00ba0bb0bc061bc3c433b02e426c7240a04d8d16801962ea53209041f0ed40076701a29061b42e02e4e181960158b89883dc6d02063a942241b86280002994cc10e60bc068ac1b18806d17e1bd91a91e2df295281064bc00c39c51b0063883cc38c1a2d 0x15600019f70659c18321ea2ad6f306dac3f5bfc1b39065dc197900cb86504b98ca1b9bb2d94e4106289b9dda57ac9d44b41aec10032ea0811b500ecba5049d45ec1abc0669c066e3e8064dc8dcfa9bd829d04201068850614c2810019a70096533045cc5d4fa8017117016f23f0b600feba40403fae98106e00feca6041a419f45342cd3e80618d4906b85c81a781a4288145bfb2a4ca411721736adca9ec3b045ccf913d94b16d08bc6cc18bf068906d003729901065d419732a70c00649546b200dc4f853cc5b85bd6c48b06c018b8068871978cac101ecc02a54dc147a1683be1e3065c0ec0a885c018007b11773bd4ef174065bca8469da9d1e45bc789f3af001a702ecbafec9a05adc0065d81845fc80640651c03a594c16af00fe6510418403faa5c165fa93a05e00a95310418f86a500ab0a983c0196c6a40a5001a71064f45e1a00ca75504032a1c010fec8780426196a62a83620ec380065accc45b5aac02594d4133e2e672a7af2c19ae3a00a0077185e8400eca31048b65ca3b049c0193e01da65928cac1067f019ec62456418037b3f117400c9535041d4c4201064e46889ad4f7197a8ec1fea31090404ec4f876e16f3e8064d81a77002d9ff089d9ad6959e50f419292750658c193b00ec8650594ea42c10819e75bd5f1060b8f9c0372072c65e93b052e5d940065cc5124125) (cond (Nat.blt j 14) 0x1942c51b040067c802a594c10eca978041977feca65904fa4fe538590a946c15e6068d01a620f7001a262aba96c54b06a5314ec1068882e50ca0162c001872067f8ff58ac1874fec651906e3b1928100300fecb4041840065f12068d81865067dce90183d081a384f4066b176e42fc30b1c49082ac0c5901b23001874061b0f8419f801fec1863067d4e88183b4f0239370060bc1a362a40e99314ec1065b9a947a8aac1af216717a0c7064d89c004203fc360964e53b04182800bd9af8183f067c4df84c9d9818275f843e068a80065e5fd8183e067c0df418364eb23436b060a8c066cfb2d94641069d17d81a2843c4a406094193123713026b5e2067f9ca0ee8186d068c09a48c4983a59086411613f52a51e401fcc1972201a2c083e8bc9ba8d060ec19ed37a060cd3a08c4da018272b806b813891b81967107945c45c834e03fc1667fb536198e05dc9a41a2e23d22f23e01ae4183a067b0dc4182c2b706580ccdda57cc1a2543947d06088cdc0065d1fc46068a81839067acd98182546c1e306af81965378060c5383b2ea56413fdecba659053908b450f616d16e4bc3f85be5e006888218c82014351681727fe064a94c41a291712647e32e1238a64c93b045b40065bc196b2b100ecb9505bc9bd8214ba8cb066ec066a01fc432a306f402af0678819b70086531052b9ba1f90197a 0x14aa33c329067ec9df6bb262812f71b80019bb06ae019e7534066fffb254241ec9f53b05b99ba16c81aea0018ea069f019f0067b90ec1a80069a01aa15760095435043b2552016c1be200c9651050067b0506a9c1a7a842a51b0418ed00a843505f941ab72a5573068ac19d884196a832a10b041881aae526001a61071072073067a018e406bbc1b51ac7085bda62306bdc9e4196846f6b3001a60069e41c41a0bf9000fec5504182f964c53b041ab2063cd1b3fb294e41feca51905a06b66406aa0006a841a7206e063a1ef57bc9f653294e81062adaec6fa5b07fb284241072642ca1b040069c41a6f3fe00ca96505f9f2a508641062a402610841069d422f106706806ed80068c818818b506b80b061f4f9ae3b152810fea9780418e3ea6fc5b041aa3b8ea64a044df29908641069cc0061941a2c067a9406cfca8c18af06ae802a591410ba942804026190410698019f106126b11eed006b87fb14c241065fd23bc2b7b8ea94a058b41a69003b2a5201066b10b41a6718ad18ac995ca91a0402a544c15e17a5064a802a440c1532a10b05abd3941a6d00196f065d41979069b11f9393fb29424100a9503059a99e95901a7e001ab56232ab00c951306e1bb16c1200067e802a59541a96c53b0418e37aa069a01ab06b0ca9510904a997fd7f41a63068e6e3b14e81b8ec94a07fb144241)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4ea9e95c8f258c4241001ae5065a05f1a859f55bc1928063cc1d8006fe41ae606ae81c38060b8182c0086533057843b2a1e0113200eca35045e9594ab4ffc1aab062f5cc59c42a81a2e063ccdc1ddcee5a843fb5d2015f4001a70081b65779066d819ba07006b84006af81a6f538284e59a99b99b01aa6060981ae000ed865050941b9bd65ec3b06e57b0ec11ab066c9d7750a74218052e8dd4fb0b1419f75f85f60db9548042ea5520106cf14b0eb1e2e1a8b952a04630b019994c003b259813e718f0ba93280592a4ca813a72bc3e70c4c0b26a16e4ec11c6001ab16610da854804da059c1a211fe0fea64806a17b0ec1448614c28106a9436a08601a8b932a06a2d8ca81eb9fc3b053ff6bfada81069f8abc000a963604ada6ec3b047cc1a7d06f808001aa4174632069b1fb01aa6d8ea96a041ba94e94e55ff068c09f25930cac1d8eba6a04187f066faea7b0ec1a95ec3b06997b0ec1ea9fc3b041a280ba952804e993b325484241069c596e8ca8106bf80069e44c019e6067915dc03258d41069e89001a26067d01aeb0679819ee067b019ea067c94b569c1a3f52f3cc00edc910440679dcb837258e010096435041939064fc193b1fa4b61d2c0d88cbc1a2127d20bf86fc0529068881a24067c01ae7067881ae30d863280765b94ec107ad8ec96a053c96f53b047d52c69f659281 0x4192676e5c1b81d8fc41ab33fa6018743e90ac4600b0681ddb422337001ae506cb41cbf06a701cb506bdc26b77c18f30606b93bc063fc6a11d41cdd5a71e4063941841896dd6c5694cf41b42f81ab21fd061ac1873064942ac1d42bd684fe41d9084cd81f019119cfa019419819cfc1fadda41a0006cb01cbe0696c1cb406bd869d1d01c9c0683bb116d9a064e3b63e5ac13f700f9655041c818fe001ae106dc419ac072ec1998072c41af364195a6c18ef0085320041b7200ec835041b733b6381ce9071805e9684d0b822633733628cc10f41b23a65c93b041c710719763b29a811b92a51b618214c420134024c40c106d954cd4c418fd6f34f51b8fec910904032a44c10018e0653a91b051e4187d001b6606684ce51c94f01aab3ab53e5ae0da742805706cfd1ac67a9068981a326e3428310a04006d8c1afb60b072b4a0728c1ae55cc34ea8197e0095320045d5188181e7d5d07a8183a062e018385a000ec9610418e1063c5ce50a14c681601bac0603bb069f4f929f594a81ca9520904ec5f4283ea0da842804bfaa2e55281001af306aac1b3b072950865dc3b041c7a06af361bb0ec13401d5084107521080418b500cb85504df418e0063f95a069418a600b853307617b0ec1576570564063e8c07d069c4192285ba93a04efcbd1a0da852805090e969f6d5281a7d852a0429d08201) (cond (Nat.blt j 18) 0x4006dcc7b81cb63fe36c069c01b6b42c2ba4b9442e4006dc81b2e073f801d90981076210804ffc18ae00fcb950418af1be064b47a8ce45062941bad06cd52fe58b0c6c12ab0eda878041c23edfcbaa04182a06bf4a60006dac1b27062ac6e8cd41af85f9062a4192923b3fa0658c2cc74370a5201afc060a50b9725de4a001b6a06180032a58812e02e9062cc1cf15f70629c19270698018a923900c9653047fc78c1cee2ee06cb90f0187e43a4343710659bfb194e4107400c932305a89bc81bea24606bce9ee5528107f00a7424041822427fec310905dc40324c4c100fc018730d1ccff01c3b0f4ba7c32b041e908dff9df01ec00b006b0c1a007f80e40a50a80f157a3f906bad1c02bc2cf2ea14e410b100808187c061e830e407e06c890a0006cec1ac7c8706ab1bcc60a25b50ec36b36a595ec1b3706ba11c52bcd90018506f80187a5ec0b90e207c069dfb63f1ac100fc635040068c07ed2c47001b361b1069bdfc01a6d068b41b780e756610006cd41aed06dc01ce7072064072f41aff071b86a16bc6c0a009832105b801ba006df8f8ce205061d0d93257b0ec167d67b3621e806f8d633c46906cbce071c8f2b31e451c06dd402108081562560068c5de9493fb2a4241001b30066cc40d853280446b90616bb3be1aa06c4770750730745a907b0e0d8ec95a0418ec061b16d018f6 0x14bc06ec0006ee4e2345e9075061fc29c1b6652552d06d3e2311f41bb13400ed8638041bb922806485ad43d819e90f776763b06e84006dc81ce300dcb91041bab3bc143d0cd43d4cb14bc1cee06f9803ae18010f122500ed866041b6463706e941a6c06df5976e4e817f6060d0006da54841941cbe06e9c6073c81cf0063ec032e19c106ec8efff2d94e410743bf06d836bb25a8106306e9948bf2994e413b6471001b68072ec18ea6327840ec06cc43ac18f200ca967058063d41bad07006cf11dd1bd3eced1f073b8183b6bf26c13a32e506e880398bc1aa00669db941c2d101863070bc4a01b6f071c418e5060063bdab5a941b30062f41a7800a9303054868c2c1060b5ba41c27001ba62d8d019a40617322766e4073b5f00c865705b95f0638c1963063948f10d143c3ae552010ec00b9544041c6946f062fc5072d91dda3ac00c96450448418b40af070e019018604b40bd06043d7be942c31b041c7b464a7b942a040101a2200ba9560440ba5328040070d86dc0621629064e4197959c9dc8c3a10a8c0c18e106c8818af064c5de402a4c4c15a87ac06ef00065dcbfc2ea58a010f72c1c2e581836001b775fd062d41935062dd01f2062b402e54d4106ed01b3c4e6066990b8a7226fe4251cacc9070b0183406aa41aa77a800dca35042841afc27800fca9504237d43a438481b25060)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1001bf907e4019f735e941b89d01bef074994ed3ed3a7fb254e410ef064e95c818b8378074dc80648bfb24c6415650dc95480437254a010f9060a58d52901ba2f952109055a01c783fda65c32b06eb725a8106fb8007606f9d3cc1ae42019ef15e841bbb77d072f01da100ed8360403ae0c8106473767900ca933041c6e13b162062c11f4fdc3c4006e941bed069c09a02a0aa82260064d533fc075d41be306edd3bd9dc3918ddea41b3447c0f6067841c2f5fd0019fc074941bf200ed86405ba41bbd067f5a4bb001bea06e8899441f2064c0192c06dc53998e19b0306ded2e81cf713206f8019e42a3071c08f7b7f2da8106ec41bbb7776019f9001be827f081a2d06b85b91d0b41250f806cd45e5e88fe01bb267273013c071a0006f9c1b7f06c709f8206de02cc4903dc1b38074805e1e848e9584fdc1bb10ac67106f8438c2c449c2dc4ec18310719dcb40452d821233c006df50639075dda073f83d08e14fc1d6d062941baf365119bcfd54a43aa15201fca8539044c929cfb0006f881d21069f52b98d88f418f85c5098b01ab506ca44d81c6272a3f263452652e101d84e153eb06ee929960164e34e706edd29594ee42c13ef3e91343f0067b14904d83aa08601001beb06ef847fe0087531049ec1a6077946c4a00e607a06ffc5066c5fc42d3f24c42414be3eb06ec80065d72d94c641 0x143f2a306fc81c3664b932a05cb41b7c002cc24bd06df41c7a1750650c4065a0606efc28c1c2466e075941d6306eec19765a2076d90dc1bf85646b8070a84a41d6d12a3ae0f81a2072b9dd81a3806dedaa9bb1dd03f81878001c2d06f942c819003b24d0100fec950419652a62e80c1bbc068a42801aae0689c19f706fd5d95ad44905a41c77070c41c2d27e43a12e4345610709c4981d6a1273ab2bc12c134128071b43a58e58ec0324c5817fa068904a97f0006f842b81c290600689c1f81aac2e02a4281cfb52100fed9504196a06588827b065c1688c076c01c2a063a01bf21b90fe3a8762443fd9c81a670759c484ba41c7410312307090253e06dbd0c52dc4ac00709c1bbf0ac213fc19691d6841f1e068949e8b065bc1c291b82a2403f43f818e73a707598af81a662e809a076bc1bf17610c1aaa120071cc1afa76f0729c5d05ec18e94b643012a002ac1930415d11484a8183a6664b506ecd357a072a90bd4541c22002abfb614e416ae0d8521804192dfec930904c34e060d90d52c400a6093e58067fc1c61070c81c277392726ff3a1068cc19297b16a506fac00a506ee17067f947b006fa82109cc1c41c31075849c4e81a901928002916067f537af06fa402e19581180072e41cbfad94e4106e2b542b06490192637c568074ec2c02c55c03aea1e0142400eba65052f81bf606e) (cond (Nat.blt j 22) 0x41a6d06eb00328c8810fa00fca35041bf4066cc77e3181cf1081bfe1fe1ea01ad14c1976cca8106fd81c3dba9fc3b07b7ee9a81001c681ee47b338187e41bf9001c672c1d6d06fd0b891947a41bf21e552b06fe00071981bfe075fc9281bb17e22b9075b01bf32e1187dc3b2592015a706fd8c801c3b5bf479073a434787bb463fca9539041bef528011d3f2a4c24106fb54980071f41ae415f8c02a1c9416e61bf77c6a20739019a606f9c197406cbc2ea0868c2c17a1072fc0070f81bf60e3081ba97ba2b16a42b946e067741a3c063901cbe7a247107389eb91c81b16e01c3457e140070f41bf50e22b80b2074068ed506fb8b0f87e91c50718c1c3f2b01ee4c19bb27e8ec16c7065d81b7f0638868c1cbc7a046f07381eb11c16d99f01be95b0465572070e01a996a4ca81137feca9390400be0c1c01a371c3d1fa41c23063a419a3066845dc1b343b907085af418f3dca320905eb01cbe001c370bc06e068d450f27bf7e33c1be80ac2b24e60e81021e8579070e41c2d065fcbc01c770c00bb7c180186a061a19981c7801db418313b5067ac00b906fb01ac1a32083bdf901bfe2a70a5071d01c65075d418302a53b4067a9ae000b82c1a81ab6077bc80c19a97bf7ef5296bd06ff41dbd062ec02190d41734131069e41b7f2f3063a15c1fe85cdd98006fb41be9141cb700cb933052fc3 0x173006ac00071ac4c01b2e06f060b49bc02a1d1410c8061ea10aa46c16b7073ac0072a01c6412d1019f0078c01c72481b2b06c060a9bb8c8c032ea441070b98846a0ed4272d12d1e701ac81881ce80711af730001ca512a067b41e2d071bc1ca70798419f306ca01a41827320074adffc02190881073985109a1ac818740628bfb2a4641feca319059d1ca01a7c5e46b20ab001ca10656e72fc078f41c265e117c0c1b045e36e5371069e40070e01ca00647fa074981d36067a01ca22f306c8c18222fb078f01c765240e74af339064f81ac4070947fca64390426e3069dc18b336f0e406ec88c01c3056b1c3b81c71001c7e123067908062076901c2b06c8418202f947c1d8124070bc8bc0122261feca30906db295281063a40781bff1760f0070ac36be062b82fc1bad566edfc96a043a01c6b001c78701d7e07094bcd1d950708d4f00071ddb2f20c1cfd064c41bb006dc81b706bb071f57c72a54c241002071dc19bd773070f41be20608c0070b03e41be30738186ba076b4b9c19bc077f01c3e0c1bb9062f81bb76faa65ca3b05bdccb01c695b55b3604f458c79dcc41cf306f81eec0070a83dc1dab066e81dfa070f0b9566b80c5b5285bf01c685b213c1e6073c9ee9ee01bb9ecaf93b040071c01c280f5076a41bbf072f0032e0d4106ec13075d41bfc6b54682ea06ee9fad2281a6f))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x12ad065c4673723a2a807af41929070f803250d41a7ec94a043a9cca01070fc1d3c0718dcf09e81c7d1a5a7b953a0468c19b763f005cd007298557d070f41d3a07185ce88d49e06fca9509056c41c7800ba953055d019b400cba84046818ec1def17f01030207ad01d6807ac9d061d9fe1ff01b2006d95ae1fb01cb2005b862c1eb12a16bb57806da1c7f70030748402d50d41002201b35002071f47e000c1cf7002073f10940101b6300606be801d8c981005074c40101d3a003075ac0081e75001cab16007f00a8755041901932181ceb073801ca232b7b80c1d60569060b81868301aec071841c3f5b4069f81ae2864ca2b05cf588c1ca3064a4196f2a2061e5fb47e96c43b80079904072f9ed81a7a073a4ca41ca0073e01881ab406a901aa6072885a01d6e73c169065d818e8062d32a4c4241fca3109041c39001cb5071b5f079076ec1c62330328067f41cb7449070e819fb6f71d590fc990a4c6c1141caa4e30c1fc18302654e6fca9319041c64070f95dc0073e81c6a3250c1ca84e10f9706070dc41e31e45613819fa072d01d81db8070fdbe12ac1b351b906ba32a5486417ab6f547f4ac36f61694a954bc0072c01d04070d419f66f231a094fcfb5bd8cad7c97c01ec6ac0073dc1cc1b324ea007432404183a7ae06b900132067d41e35071dd707106cc003fb28c1094ec18687fe 0x100cba86048d07b41e7900da87405a841e6c0cb80b917c81931fec9519041ab46fe06180c5f006f940541d2d06f06d987a8ff41ba8060ed7bc4072a855f0067a4192f070ebb654424106591bc0006d91306d074ac63fb06e981839148bd7b47a0029d0d0167c0729d7b429cc82015f5064ac19e5fc95109040072fc1d274023f706bfc1ce1079b0de9d078ac1cb47637671e3464067d419ef5ab6772c6ec6f00072f81a01b0f073801e6b379701e2a072cc51bb1ba676672067b819ec06a89bf818f2063c01838101bbd06be97a1aa9d9aa3715281b65c91b056c56c9f801d66006fdccd7941d3806eb00072e9f2c1a01cbc0799cdd41caf6a806881898606bd81834099d19c019ea067a06f9cc97901d3706eac006ce8906728369cca01224a7b653a05cec19edf964219056880fcb6439072dbd52c1075bc1baa002074f80081ae5005f5a072c103d69c8fc1c67071bc1c6b2ad2a207591d901dbc0f2a7d4ec15bb072881e2a56b0cd1ac663077ec6ac0605ec335694aac1dba071941d62071a5d888f4a801872263078a57a93fc266266a1aa1ab01717a316908f09fc1c68071b01ebf075ccae01cbb5e12a706ef169419ad005e56074b41cf42d68c1c6f2ae23b27e2a9071ac1ebe075c81c3f065c872fc7384675e84fd099a0adc9f41cba5a45e0066b01bbb005e01b2c541d2c296881c6e) (cond (Nat.blt j 26) 0x41f47e42d82bd1901bef062901d3c22d07a841d3a6e44b1337964ca3b0515f706f801bbe3003f1954106dc81b701fe341cf957600ca957041d2406f98b64ba53a05ae1be81d21073edbc9936d4e810ed6428044061d818e8ba9fc5b06992d4ec11240035741ff07abbb6bf1ac14a84a9001d210a2075a41c82ac7b81d2307f073d81eae7a17c1cfa65e95ea4b4394a606d8472256b1141dbd32c06ed81bb400c532305be3ae7f16c106d957ac1cfab64ec3b055a80075941b82a95073c8743506cf4884206bac1c70075d01a2106ea169800a60a406d073f01f41b7d1e9073c547a01878c1beb06fdda073d41e9df128436190a016ab2ed1f4067d41965626624062be9ee50e81962c51b06e7b1528136d001cf70781e4541cf00757771c4076cc36190e0106fb4bbfb27d52c1401965065a41da9060cc0073d01dc194c073a4406cd07e1de12073b41c81834073d81ea12e908bb41d3e2eb06bc01966077d01c67001cf31e007d064073a0b77744b941cf507a80eb95c8e06ea0193d5be5b05fea7b642a040073c41d01d41d721be07b06207398977900cb651069d2d4ec1341ce8073c41e7c3aa20032e5441726501d382f006fb41b2a2e7121076a95e3b1be56c16bd4f85a35b9234642c91b0419204763b192815e10d84328041d747ee001ce9641cc6d81dc7073801ce2067078d41cbe 0x15eb501d385263bd003d08dc1db20bb26b4a214edcefd9ac1c2d063819d037ee07ab01d780ab67e66d6e406ce0196606ea81b7c1c0210c8012bd0a0077f4af8f008d41db00b90f20f40d2801c2b0789018e0062f81ba806a913b4dcdec964319044b01a17e81df106ebd7e48ec1cba074d843b963c7f35222bc5b86a3001dae0b72330f40f047e070a41e22062f8196206e981a60066d819b4077e81df05cbd992e54e8184b953a058e41ecae403619101253a0dbbf2590e41618b81bf706fd418d9d9ce81baa06ea01d3b236964ec3b0763a55281074bd28dad93f32a590e4100ba653041bef32453f64a953a05583aa7f16c16ae001da32280e50ac069dd1cc8f01de9101eb4529141d7f06fc01bee21cdc03f255411f8074859b8dd8dd01d33d8ea64a04007acd9d1f896a40075fc1db82240e10a863d077951bc1bfa069cc8e01eb0074a81d28525075ec47a13b5069e4ce198c1d32074c003fae9c1d8ea94a041a75002f82948841d23074841a6c7a6fa6421904eb803ea594106bf0029440c1669060f4d881d2a06fa8d8cd8419c00ba0b80a1075e07f4197e076e819a0077901a2a46806fcc18a663a064b01dec069b0506981cb9c901d2932206fac1be53a5229060f0cec183400ca513057076f5890198ea9ec763b252817a03a4081ea93a636d3a83ac073ec01fe7b766957e001d74)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x118f2c9b01c74071f09075a89f81c7e072812f41c68075e15816b5fa45075d09e8fdd088032a51c16b0067c15a49d41c71075f41e2c070bc2b21ae90e8137a3f8369a9ec54a040071f81c72077f9fdc1c7a7e306dac19e13e7062ec19f1078d400f1077a04a81c2112d0a026d281c7718032590c1ec6f54b0725bd52c1071e81c6e077e9fcc1c784b50718018f306ef41ab9079f41a7706a842f58982f01c286a5077d01ebf6b106dada81bdc62f2094e1588f8c1b773aa075a8007bddae018ea5ed001de326806ff01ec5071b01df8071d81ab727c078a41dfa076a40190c841068901c6f07aa81c25073bc1b6c06db8fedfb01a7e6ae6f20ba075a69f658e8106dcd9f14f9bcc18836a10e0166b001dbf2641210e84af070e818ed06edc1ab32786a1490076941da37fb06d941eb9341e7706dacfe1aac1d7067a6f1141ba950bac2b8bb01ab63a592817c1b6656400feb95041b6f075c01d6407588e8cec003b299c1003fc3f41dbb2600f9073274241e733f44ab070d818e967d31fdc1eb5076841b676a76766ed32c065e5895898e5fd06abc1f34078cc36d0ca0100843110456b2ea0c641cba851905488ca144281003dd4a14ed0eea46813b206d981d3b072ec1b363b33b40698818780788000f5076cc8e02f01ac44a318ee01c2e0789c18e3075ec1aa707380f802077d5985df41ab9 0x41a6d701b81cc1ee707af5b4c193f064ace305a8ddc5a52eda067d401a3265002ac6fd5d000a95f1006804bdbdc00a97b8002a109802f9ec9fc5b0402f7ec9fa5b0402f5ecaf95b0402f313a006a8183f00bc44c0007e061dc01a50fc006bc19370068c3f4016e74ba93a0401ab065dc01a60689801a00689c016b12f0068c1a2d005a46e001686be0059c1a2e005fc1a31005941a6200591af801636e8005eda9c02bdfeca9590402bb3fb00ae84a000ec6b500ae08f400ea664004e94fc0172071ec017107280017007294016f07298016e072a4016d072a802af2fa00ab8ca00698c406878c016c0d865380401696650058cad002a71f8001db9474001e202f7001dff5f6001dbe175001e2a00a8735040078d0ed4013c5bc004f00254c541004e83004e41dae202b84e03fc9131141e6a00953110589c18f7076f51a19d97f8183b063f418f5065c41c706377e3672663077dd9cd9ed9c419e96740dba538059e16dc6fc1c207b63a5bafc95a042941da41ab0a6009dc2a84072a41c7b0789c1822083959cdb9818365fb002a43276072918d81ca0067e419fd078f418fd0639d7e82d5b940084b94e400829dd8c00f72730f60a606b890075ac1ca1071f41c770788c1bb8309b48281c75247073ec26e2633063e97dc1af467906898be9ac5cf9c80aadae9ab9aa41ee8001ded12f12d272) (cond (Nat.blt j 30) 0x42079b019c5f818e107bec1eec06afc1d224e50b806ddc0594498b4707cb83c81e61075a5dfbfb6a5641ca9f54b04d0da9438041ae30120bc0c1f2a074fc1eeb063998a43b81e3d075941ac288032a50c106b859d404019e2067901e7c082b81a98e81ef607ba41e41d3d0a06f606288197c07b07c801de306d883fc2b01c803c19e3079ed898507990400ca953041ec20784bc07e07da9e071982b40305bd9a9d3ad793c428803188c19e0079e02079842d81e33060a845b922d16e0a207bc9c06381f009282bddcc57240d9a1ccd3bc1fbc7ef77f078fa96439041828001f41cc1827fca951904015dbc1f01a32a7f16c1070901e3100307dac00c1ea4003078c80081fb7002d01ef9102b41a819b507b9c1e6d6c2941ac58c241de5172907e078d9be819ad067fc1d84e5e0609c8f5c138002cc1ef80c2b019b4079b02901a41ee6681aac07bc0196c066c9b9828d157c0756f9081f419ac380081a01ee5641a42ac2c81ef706dbdee43fd8f000b107bd82b01bc1c419a4079a82b5dd9db01c22075841b6406e070066065078cc187007a91e6e4202065a81eee06cc01abc07a070a8328075b8c1ea307bd41d41d01a428c1e497b7061081a01ee3062bc193128637d0604e163a01ea65c91b04029944c1651a90b04de43a01a01ee906584007ac45ac18b016a3c07c1eef07f07e0668c1af1 0x10030860bf00321bc0019177f0070737329be56c1005358fca91090401147f8003541bb500206e7b800207a9001d506c6120cc06b06d10e51307e0790ea0b23f20b60b50780720e93ee5320746ab0b90b107cd01de12e94e8100207bc800c1ad286ba95a040141eb5005482d0014806764ba93a0400c6067ac010372a00307cec00c1882800101d7c004201cfa0050e4005790ac0101d4015c3630050b20040b40030e40020b101762e201f2f078e01d6e0f30b9079886)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
