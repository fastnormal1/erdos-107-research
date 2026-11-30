import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,false),(1675,false)],[(1674,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41e4036e1d01002240181d8036e1c8100400cb872040000009f04032e1c01003b403661c41002f8036e5901002f0032e58010152c02ea5901004ac03ae1941004a4032e19410049c032e18c10049849402ea18810049048c02ea180101500f98650404c03a6194101100c98650403c2a002e6194100d0fa00a98610403403e5d94100b00e9765040240325d94100707e00b9765040183bc02e1d8410040a70098765040000000f042900261d8c100400db85604000000cf04036e1501001f40261d541001ec0261d4c1001b002e59581002f402e19541002ec02e194c1002e802a19581002e002a19501002d802a19481001e0031d9501001d8029d9501001a40261d1410019c0261d0c101800b96460400a900b86450400a700b86430400a600a86440400a400a8642040066007654604006400765440400620076542040540261cd4101300987330401002e58d810000001bc100b963404007200b863504007000b863304006f00a86340404401d94d8100f0076534040000001f040261c9410019802a189010019002a1888100600765260401001d949010000000bc1007651204060024c8541016009321304050018c8541012006321304040018c844100e005321304030014c844100a004321504020010c84c100600432110401000c841c100000023c1003210304000000ef04000037c1 0x1009e036a18e01009d832a18e01006bc36e14e01005e42a594e01009c02a194e01008c829d94e01003e036e90e010069436e10e01009a02a190e01008a81d950e010021fc004b85f836e1ca01007b432e58a01008fc36a18a01008f432a18a010039c36e94a01005d036e14a01003e836dd4a01004f02a594a01008cc2a194a01007d435d94a01007cc29d94a01005a036e10a01003b836dd0a01008a42a190a01007ac1d950a010058036e0ca01004a82a58ca01008842a18ca010078c1d94ca01003a04e036e1c601007ec2a194601007e42a190601006ec1d950601003f02a58c601007cc2a18c601006d41d94c601007bc2a188601006c41d948601002d849836e1c201005d432e58201006ac29d94201007942a1902010069c1d950201003a02a58c201006fc2a18c201006841d94c201006ec2a188201005f41d948201005ec1d94420101900fedc50405c03fb70c101200fedb50404c03b729c101100edca50405c03b6e80101500dcba30402c03b724c100600edb970401003b6e5410000002fc100edb93040000005f0403b721c1002d80372e0c1002d00372e041001c803eea141001c02c0036ea141001b8032ea141001b0032ea041001d003ae6001001c8032e6101001c0032e60010000000fc100ca984040240372dcc100700dba7004007100cb9700401803721d81009) (cond (Nat.blt j 3) 0x6610c4241005b0d9e61c8424100afe61884241002c6614842410039e6108424100e8ff8c8424100e87f0c8424100dffb0c8424100df7ecc8424100defacc8424100de72cc8424100ddfe4c8424100dd7a4c8424100dcf24c8424100dc6e4c8424100dbc3be60c8424100db798c8424100daf18c8424100da658c8424100d9fd4c8424100d9794c8424100d8f14c8424100d86d4c8424100cfe54c8424100cf594c8424100cefd0c8424100ce790c8424100cdf10c8424100cd6d0c8424100cce50c8424100cc590c8424100cbd50c84241007d43fb65e01007d03fb61e01007dc3fae1e01007d49943f6e1e01007cc3f2e1e01007c43b2e1e01007bc372e1e0100ab83fae5a0100c803b6a1a0100bf8372a1a01006a036e9d6010032370022380078c8cc36e1d60100a883ae5960100a8036e59601009f832e5960100bc036a1960100bb832a1960100ac03b5d960100ab8371d960100ab0369d960100aa8329d9601005c036e9d201003233002234006ac7ec36e1d201009a83ee59201009a036e592010099832e5920100ae036a1920100ad832a192010058036e95201007b436e15201005cc36dd5201006d42a59520100ab02a195201009b835d95201009b031d95201009a829d9520100322900222a005b46f436e1ce01008b03ee58e01008a83ae58e01008a036e58e010089832e58e01 (cond (Nat.blt j 4) 0x40221c98421904022147998742190403f198642190401e398542190404b7fec32190404b533cedc32190404b3feb32190404b1dcb32190404affe932190404aded932190404abfc932190404a9ec932190404a7dc932190404a5fb932190404a3eb932190404a1cb9321904047f375ba9321904047dcb8321904047b1fbe9832190404791fb4359873219040477eb63219040475cb63219040473373ba63219040471f96321904046fe96321904046dc96321904046b46db86321904046937f9863219040467ba53219040465f953219040463e953219040461c95321904043fb95321904043d167985321904043b9653219040439ec43219040437f943219040435e943219040433c943219040431b94321904042f171984321904042dc64321904042b96432190404298643219040427f543219040425e543219040423c543219040421b5432190403ff95432190403fd65432190402a2fedcb090402a0edcb9090402303b3fe987090403f7eb865090403f5cb865090403f3eb864090403f1cb864090403239865409040272edcb3090403ebeb863090403e9cb863090402fe3a198763090402f998653090402b7ba9430904012337b98743090401213799874209040262edcb109040260edc91090402adba951090402eb98651090402a9ba941090402a7ba931090402e598631090400ef 0x1011e3fb72ce41011cffb6e4e41011d3b72e4e41011cbb72a0e41011c3b72d8e41011bbb7218e410179ffae18e41013f15ffa61d8e41011a3b7214e4101787ae194e41016ff2e194e410118bfb710e4101183b72d0e41010efb6e50e41010f3b7210e4100bdd5bf261d0e41016cfee190e41016c7ae190e41016bf2e190e4101387e6190e410138959661d90e4100ac7a6150e4100abf26150e4100abd4fe61d50e41012de61950e410109bfb72ca4101093b72e4a410108bb7218a41015effae18a4100a8d4cf261d4a41015dfae194a41015d72e194a4100ad54b7e61d0a4100acd4afa61d0a4100ac54a7261d0a41015b7ae190a41015af2e190a410128148e61d90a41009c548661d50a4100fabfb72c64100fa3b72e464100f9bb72d4641014ffae194641014f72e19464100f83b72d064100efbb725064100ee7b6e50641014d7ae190641014cf2e190641011a13ae61d906410118e6195064100ecbb72cc64100eb7b6e4c641014a7ae18c6410149f2e18c641010f12fe61d8c64100ffeea14c641008ad2ee61d4c641010ce6194c64100fc6ea50c641008f52d661d0c641008866150c64100df3b72c864100debb724864100dd7b6e4864100ddbb7208641013bfae188641013b72e188641007cfa6148641007c726148641007c528661d4864100fe6619486410088fa6108641))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101c990aa1868101c84caa1468101381aee1ca586c10109e14a586c1010f610a586c1018be18e546c1010e610e546c1012d9ac61ca546c1018a618a546c1010ce10a546c101bbd1be0ca546c101bb58ca546c101bad0ca546c100fce14e506c1012a1a8e1ca506c1017ee18a506c100fb614a506c101b851860ca506c101afd8ca506c101af54ca506c1017c61964c6c1011e99d61ca4c6c1017b618a4c6c100efe14a4c6c101accca54c681012e19b61e50c68101abcca50c681012d19a61e50868101aad0c9946c101aa54c9906c101a9cc950c68101a94c872c2c101a96196e42c101a8e192e42c101a8618ee42c1019fe186e42c1019ecc86e42c1019ee192cc2c1019e6196c42c1019de18ac42c1019ccc86542c1019c4c86502c1012a18ae1e50c281012998a61e4c82810129189e1e4c4281012898961e4842810199cc85942c101994c85902c10198cc85502c1013a3fb72e6410139bfb72a64101393fb72d6410138bb72e564101383b72a1641012fbb72d9641012f3b7219641018d7fae19641012e3fb72d241012dbfb725241012c7fb6e5241012cbb72e5241012c3b72a1241012bbb72d92410189ff2e1924101897b2e19241014e96f7a61d9241014e16ef261d924100ca56e7e61d524100c9d6dfa61d524100c956d7261d5241017e7ee195241017dfae195241017d72e195241 0x40060d6e1b10ec1001833865b93b040060c6192e4ec100182f865b43b0407ba729a8b963a0407b8a7b963a0407b6a5b963a0407b485b963a0407b284b963a0407b054b963a040060861ae54e8101ffe1ae50e8101c9552a58e8101ff1d6a18e8101fe9d2a18e8101fe152a18e81013fdebe1d658ec1014d5eb61d258ec1013e615258ec101c8e19654ec1014bde9e1d254ec101bfe19254ec101c81e8e1da50ec1013c5e861d650ec101be619650ec10158ddf61e550e810199b723a4ac1015f9de661f8cac101ef6e1b8cac101bde936e0a8101ee6e1b0cac101ede196e4ac101ed6196ccac101ece192ccac101ec61ae50a8101ebe1ae4ca8101eb9d2a18a8101eb152a18a8101ea90ea18a81013a5d861d258ac10139dcfe1d254ac1012b5cf61d650ac101ae1cee1da4cac1012a5ce61d64cac101ac61964cac1012f5cd61d24cac101ab61924cac1011fe1524cac1014d1cbe1e550a81014c9cb61e54ca81014c1cae1e50ca8101a99da10ca81011ddd610ca8101da64cb2c6c101d9d8cb2c6c101d964cb146c101d96196e46c101d8e192e46c101d8618ee46c1018f698ae46c101cf618ae46c101ce68cae46c101cde4cae46c101cd60cae46c101ccd8cae46c101cc54cae46c101cbd0cae46c101cbe18ad46c101cb618ad06c101cae196cc6c101c9e4cac86c101ca14aa18681) (cond (Nat.blt j 8) 0x1edfb96a040063c323ee5a8101f9b72fa5ac101f93723a5ac100193dcb8e96b0407e0dc7e96b0407bedcec96a0407b9dbec96a04006389eeb73ae5a810018e0d8eb96a040062fb5fae5a810018bca7db96a040062ea9f2e5a8101eb76e7b16c1001929b86ec5b0407acdcbe95b0407aadc8e95b0407a8dc6e95b04006486e1ba56c1018a418b9987e65b04077fdbec95a0407a0dceb85a04077edce965a040779dbe965a040060c69f6e16810018f3b86c95b040061fa9ee596810179f6e7f92c10018edb86f94b0407ff986f54b04076bdb9ec4b04076cdcbe94b04076adc8e94b040768dc6e94b04006386e1ba52c1018841879987e54b040062f6e1b952c101fde9f6e128101fd6976e128101fcdd76e12810018b5b86c94b0407e5b76c94b0405b9985c64b040062bee1b152c10018ad865b94b040060e29ee5928100183685b964a0407a3a8b954a040062961ae552810018a475a864a0405ab060ee1d6592c1015df6e7f8ec101bffb6ff0ec101c83b73ecec1015c76e7d4ec101be76e7b0ec101beb72fa4ec101be3723a4ec101bdb71ba4ec101bc76dba4ec100186db86e93b0406f0dc5e93b0406eedcbe63b0405e70608661f98ec1001865b86e53b0405e37fd987e43b04006186e1b90ec101b9373a58e8101b8b73a54e8101dde936e0e81001839b86c93b040060dee1b14ec1 (cond (Nat.blt j 9) 0x4197f00e9645045b83c1fa297219281621712a5b0a75408059546210a05753da4c862a0405af7b17717390fd30da7cb93a0419787bc7a468029cc88100a73240429cc82015e90a7210804d28cf1023e4ee44f4928135157be16401bec18f900fdcb40418be063b43f721e01077063843f725e0100dcb9105e95d95cb43c4196f7b377b4978c32e4ca01a4cb93a06972e4e810a7532804294c820100a5322048cc0290c98100b943506972e5281202908420196542190429d50a0146f0a5432806590c8241e94320905ea84c006a56797f01a301f84193e065e15a95d89c029d8ca010a752080429d486014e7526310a0594a4c6c1eb93109040061b3b73eeac1001867edbfc9b040061a3b73ee6c101ae76ffb2681001864dcbed9b0400618b72fae6c1001860dcaeb9b040060fbb73e62c10018bdedfb98a040062efb3ee62810018b9dcfb98a040060db72bae2c1001834dcae98b040060cb73b262810018b1060c373ae62810018afdaeb98a040062b72bae62810018abcadb98a040060a3b73e5ec10018b1edfb97a040061afb7ee1e81001869dcfb87a040062ac1820dceb97a040062a76bae5e810018637fcdceb87a040061876bae1e8100183f062bf2b6e1e8101fdbb73e5ac101fc7b6fe5ac100196deb8f96b040065af2e3e5ac10018a00648e61fe5ac1018ff6ff25a810018f2 0x5b95cb214681062bc3f71ca010a3c7d964a048d031d0ca0129950c8241018dcafc01d0c9812bc00965300402594dc1060886f829d4c6010b3531640b05db9ae81d084201062901e48ac88429d50e010a7432805aac07a00a70659019730a8141aa56fc73e0ba062a4caa9ee4ca816bd2634bf2a70fa721805d80f062a42f13994858c2c1061d0077c0a306580196f0a406000ca761069dae4ac1a76b94b041d8842015b24d20764328053bc1878318bc18a05774b727f076073342ac2b97841b53ecf129dae4ec10763108040142a82700009654005fc12e818ab0fe9548045029f219681a7fe95a052dba54c424106298076c073064c0193f074136284ea9f2192810fdc748043e9d0a0174c862a040198e405f4270a7b943a04186e0fa7328041a06a7fe96a0405f063a060886a86981863060929f210e810064321058f0193a58c8241b8e964a040066d418387e1183fa596015f4078061955809f11f0210307262e1e45c0181bd3f5a615d59015098c6c106f4bd1e1070506a55152c4a57b201d8907801ef1fd01833066c1262406627a458a8f06f00543260469c15084201eb8421904a0086423052b00190c80106f537115d54990c68106fe943109041c00075210804294842012eaa5c842a051fc0060b480f6e9642190407ae066892bba5950e417c60f37877558c801eb002595141)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4ec403a58d4167a001821128066c019e5067d04a41b200764218056f01aa40a84328055c4032e1181061e88b87a03f7152010e30f900cb54004d13332201fec48819bf067b848cf0a10a20a3242918d4196a0c1e44bcdf43ebfa5882411e401fe448019bd067b048471855616e5fe965390418761e21e612d0aa0fdc758044b4495d721928133856e0b00a0001920062bc7f5ae5133101a88ca9d06d062b81c87f1001eac18f81018fab8e963a052cbfa59424101eb84a818f937e72e2b85307be07a568063c42990858c2c10a742180400699418e8062a42da59484241544984a8dd807eb0f2066bc19be0f31695250608c79c49807ea6780f10ea4e66f85744b600ba951041a8bfcbf47062007532604506bb41982e82062063061908803d91996f018e90be2702660670686f2009283062f818a106197a59486414641fe5ba0639c2f09b8990194199bc005af4f7063a132694018a706546100186a0fe96380418ea6c02614c410a95308042a54c6010a95328043fa54e01061d0014c4041851b90b04247c7a66ee061d806694c1924006310104ae02f82f4bc13602fcf8bb6584241147c402594d41e9651090418714e9062e8523ba7b954a041878590c8014186f6e74e70698418b800a754407a55086414c8dd0c9942c1061d007b10b8065d419a40b92eb009653304d060bb23659681 0x40061f068c1a60069906954e9ac01a7a0640b21019fd0624018c1841af4a75c92b049dc5b469598450b2440061e9ca01a781a1068f81a6d1a2067edea8706bc851f47c180184188e00cba70042bc9d4ac69d6e4ec157463e6225640b112007e0a6385aa94ae46c1001963064a818b26b03e233262800fe935041b3f7f90fe01e9061403729c81062dc329d4e011eceda764904ecc18e50620018700fda758045d819f0341a6d068cc1a621772250a551558032e908100cba52045cc5b55a57dd4e56281cc03f694810fda528043f694e01e96fa5b0696e4ca81368a5b943a0769fa5ac11a06be13f00e9435040061907e8a245ac19e50cba758041938063eda54d63751384e945c40061881860069805a4183c0678419bf0feda58043fb69e010feba48043fae96010feba78043f7292010fdca58043f729a010fdca78044fc1bc4e41c14d578d49402ea504178192d063c09c0f28262c252d8de85980062cc18f909d85ccc2d8afc0060d84f419fa068a44f819e5085b028c30b636c016e4af45b04a80062c1a883f032e15201fe9631906e3a59681016a09e02e9c880061e4021d90416265ac2764acfe94219044ececcdbc5abfa50c241526430a040061cc1a2806006cac2a50c60118025d90416205e800964370401908401064210804196013f37f001b2323c144fe9642904a8428d6339) (cond (Nat.blt j 13) 0x40062815f8f83fae54241067d0fc418b10018a047076c832a04187937d016905bffae4864106ebd0dc000feb95041b89d41923065dde841937066c12bd4cd497fae442416a8feb931907fae5064176cb93a04edc32e50e0176cb94a041d8c8201432910b045940062e87841a691418b4062e01e4400fdca405108011fa018c8c80062dc6f81a6600fdcb605d50e0800819a2063c5bbd99c4f81b7f0018fc208b97c16888e01abe00e984505cfd9ad7dd6fd6e4de4bf5dac8131066f1acc4fc546b3c2918cc19b40a85428046a05ebf9508641064844ff2e7f96c13b801e87f90c82413b82e800193373b18f8cf84ea419611260e62275ab57b12b17f7392f72b76eb6f30a8320804197d066a4eb8ec02a14ca010ade65320905eb01964065b96f00064bc300986310419af064f0186222236a0018651e1066c1f94dbcdac1875061a419b25ef06be4197e0638c4ac8848ac2a1486015b23f0075432804182962532f07385b932a0400628c6a81a67069d86ac1a2406906b5cb101ba8081afb27f57f7b156f12b0bb0e00b40018a2062cc306e9c1aa006a0b81a906998a0688c1a1606906700a97510531a71a10b87af56d5c2f9a1bb0018a0069f81a02d869c1a64201a210665019c1941a731a8068bd4f85486986802ddad95f199965c3f69520124dfd9a54b92b06972e128113716816e169 (cond (Nat.blt j 14) 0x10fe44f06bf88fd7d1da82f80324c801749806ddbec8e959d4f4a068f80258c8c100963210519cff7fa584241100194c80123f009652504da005e9354c9842c13fa067a3fa5442414f106a800064b0723306bc01aff2342aa06a060f1d2a60f40b4146b88c55e88dd7e1bc92992d99b19b8af8680032188814f343351cb18c68120f881a35fe9310904ffc1a201bb268266017981901a19895da9f2e4a8122c00192622d06ba81af922e2a4064060d972a00ee0ae4c9141a2f6660d8660621930b0419ee012b88bc18325f05ac42c0095323041a2e3f9067e86d469c9840064888a418e0062f17901bb6066c90e0f8802e4c881060bc032cc8815a6201a3106788fabfa590641063d4df45fc0063f8b061f018b60688c8941ae206bc48989f1c060b8f2780e60a606fbc18ae062c3fa484241eb8f93b04ec9190ab80320c88100c862004193a1240fdc328043f718a0175c832a04ebc031d8cc10819ff062d16d90a8f8049819ae32e0638089002737b3635308c419ec1a72f12330608c5e55f40063d018ac1fb06ae01ae71fc272481824149b82f01f01beb068bc1a2b6a06a22a6064d06acd0a7621804bbd7bd8b4ff45ed1b418e717d06294facea41a241a974c832a04019084411240019bd06690192c34b1d1a91f3fae4c241629eb9f53b041a2b062b94864c2c14a30cb952807fae54e41 0x5b8000669418332ac06da41b3406de0ab4c8c3b038c18b50b62ff16d0a06630e10707fd43b10aa8aa29f20ca8107ea7cb83a05da55d400668819b42a906d981b752aa3200e006d7fa438071c418b20b32fc16a07d07b6600be06c8c3f728e0100cba320459c5985943a01b6106da0aa57816c9dc0387fae5464100ca94305a00a875104f06aa0aac3cd1cde952fd2c5b8c19fb13917c00c8650043f7196014333e100ca6310440b9760009310304a98294c420100197727e06cec1b6a27f36156500a63260429884201561a5c862a049cc99c4a8aa1ed8ac44066b04c4e9018a2326605f94b18c28175c863a057e80065c49e01b350f91772a63232a717b1e517c72c641a054d80065bdff55dc9d81af012300753210401d4c8c1060dc182d0fa752804029d4d0100c8530044849b83f714e010c183506894d969ff71a8172e0c0067fcddda580065995e09b41b2a0ee060c85b01a202f852a1ba06ae4e68db00069c8196526c06ca41b3826d008721105df15d81b2c26d6227780ec06b943e01af306ef29f2e168137ba75b92b069f2e5681a76c92b048c9c987a54b03aa14ae46c10660f500c85200419c5903f714a013f52ef3fb1b100ca53105cb14c6814a14ee46c15220698c30609819f44fe06ab5cb19468134cfc0219694ca810ad06e9c0064d88f41afa06ca48f8ad01d018660672b0))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1071dc8dcaa41fc6816dc1ec1a7d068ec68ae170cac14b6066b005ef06bb8e8c1b240c58dcf590a4c6c1069c806f53b55ed06bb0e857941ae367d0086547042150ca0106c817a41bba06bb0de437298a01141a6e32a642951b05907f42a651a069b2e5681013c01b2506ccc1cb91386ee06ed41ae737406b941b69071a1ba81b7b06ea56f81b6d0719819286e66e023f1bb3c706447e47c06af19d87f212e54e810cb8428076bae128162d583ae92e54e813c32e90a0140006bf57a1ba01baf06b84db81abf5b80718818b8062d8d397e8fdaeb63a04f0da320806932d8e811402190d41474006432206550c8241001aee06abcb66934c01789dc01c74062a96d13d0018c8081277e95320907e54c42415cfaf6a3a56c1eb6f95b049c50aa146814be0dca428041ae6a4cb53a0590ae46c10da4328076bad9281001b2506a8bfa59024143f0cb85280432e14e015e70629c2b01d4c8201432610b0402a813606099180006cb018e93330cb95380402550d41063950ed0e47f01a796331b95e70abcae953a072a3a56c10dca328056e80072c018ab00864360418ba062c90dbae7d52c10e94bb431950b0402ba4a567b06ae92dc1977001c36208e07812981aaf002ffae7d0ec16e6065e01a75067915902a19524cac1feb9439041ae552275cb94a050864c2c1075421804006a841a7d3a247c (cond (Nat.blt j 17) 0x12b708dc1d801a6e06e9d5c80061cc1b376fb4f1065c56fc3881d7a073bc7cc1ab706dd06101b6e062f41d803b25141ec94109041969415bc1ba4016f01c37cb8531904d0ca2c05ba21af1ad81aae06da41d4c42013cbec43109052d8006e9001948441062c01d3a07398186a06cb9bc87a9fb81b6b363062d93a01c310eda62804c0659d6d56cc2e0a181aa90db94380594a506c1cb9410904010c40c110bec1b78061c403b276857885b943a041b7606cf8c99042816b0fc94109040061801b246e84be064f96b0de01cbc1e0069988ac1911f88b85c43b041937001b3f4bc7e206099880cd9437afc943190403250cc1c943109041b6e4ffb10c64106198ea0e8c1a602253a1d86ec4b05d001bff074f41d3b065210804ccccd01b7a7f5007532405fc17a979801950c41072cc1a795a1ec9421907f2508641cb942190403250941dafc98a04192e4c3fb2620100c9321043f6996010543208042990ca015f1fec3209069b6e5281377068bc7cf613b0ec1a5d842a0407aa065a01bed074d5bcb2e4c424106ce13fd48d484196f0678fb24c4241fc93109040324c4c1067f019f05b60db932805694dccdbffb0c42412b406cd41af50689b61bb0ec1731773daec98a041aff1e92aca7d865a04d94006cf41966073d56c16d01aa4071e01b274ac08a90be052ee67817506bdd298006a8c1afc 0x1001d724f42bb071bc207699680182e0a6001b23a8db93a041b66072d41da01418e406188182c52e071ac1c2306ef019be0db9538072e54424172e0fa26b06fdc18705703a0c543209040071a41b2a06d881beb06eb81b720a0c96521905976e4e8142706ed3b7f25a81067b403b5950126c0ed542805536e4e81001caa073b41d616c1b6b07798efcf802b8187d67700a5324058801972065a0196a00c9323042cc193d064ecb3b6369062b455f9274a75dc3b0419a806cc0aadd298ca8142da6db93a04000a754204f8c3b6952013e3a5db93a041920428a5d862a041abfd8ec96a042e8197c06fac006bac18710a806f88192bcb6421904015084c100754260402950901565563c964219049b81cf24aea7db64a06976d928133a27aedfc97a04ff43b5d0a0174db93a04006fcc186a66e074d81874060c123600a20cac81d72e10864101ef01bf1061a01d280eda658041c7000cb947041b4032d0dc1381a65068fd8ecfbc1d290c1fcce41c772723f57e9fc94309058a9206fac0071b32e50c2417fe412a01be926f5fe068d003f24d41539edfc98a061b6cca810ed865804000fecb4043fb2ea0126bcba75490407ff06cfc19c1abf06df13e4863d07032f00c943505eb01f7253b0ec1ec9430907b250c641ec9320904dbd8a8dc81a28216430a057bc1bba00192c4f2066d819725e0)) (cond (Nat.blt j 19) 0x10ed752807b7f2de810b129800192a075c01d6a161edaf98b07b2550a41067903fb5d201b85c93b041bbc854c93b0450da7548051c36bb2de81b75c93b04066dba7c95b0435d4ca010b7d7ec85a07b23e5ac1016441b70070c4dbc1c690e7065d81d3a141da406807598c375526074c8606dd01bb806ea11bc7102d84cc1bfc0bb068d8ad99b0a0da5428076bb2d681001d37381c2ecb65219041da006ed01b6c46b46c301d2e00db6540436d50a01f965219053c41cf03c19b906e85a2f4fc93209041ca70be06fd01a2e2ae065b54c93b0418fb7f2d681001b6906eb41cec066d41b655ff86db93a0419aa066b029449c28c3fb692012eea4d862a069f6e568143f4614600019b80739c6066c01bb8065b01df2068f818f6061d15801c6d077d81c7d077a41c63070d549019f00da75180599533a251d8c1c3226e5f9064ad7ec1abd06694ed7b14c4241fc5320904ec0e9549c1963381b2506fc929fae7f16c1001b3b06dcc1bb307389efdacc7c83ec1c2e0649d7dc6076b42061bc1839077901c3006fa4ec41ae90f73a312407098187f57f3af440076b01ce106fec1ba246417a0f6075420804ebd098c42810076434041c22061ec006eb87b41c29064883d81b36065881cbd076b018a4060d01c2f06fdc0194c44143f0f10a943e05431080598035d48201cb9431905d76e5281 (cond (Nat.blt j 20) 0x1063bc1c7506a9db078bd2981d78069841c69076ec9074e84a45078e402e611814ec00cb943043e849402590c416fa072e45dd39818bc164130002f69f6e52811a407a0eda75805d6990e8163a6ac001bfd062f418e1064dc1bed070841c61076ac1db3076d44bc6b01b4e981e37072d01c75639ec96439041a3000a76440529c3c81aad06efda86e9f25ac157c75db64a045e8ec41cb81290fed758058ca442c1b84c93b041cbfb244241072a35fb21281842c91b040068d819f20f10729c1be2075941a2e06fd92c8369d0a01a7dc96a05b4aa0cd984885fc1981c68068901aa21035d0ca010019ee0728dc0ec073168b74c93b057e508c29d90e01069f80077cc1bb7070ec1a6d2f7074f81a27070bc8241bef06ffd006eec1bfb2d1ad2d80150c84114418ff81db6076b15b110ea0cd0d75408051f419bb6fd6fb071341be50678584720bb0b40bc001a2c06ed01bfce965429055a725950a41076a01db2f965429052c01d38068841c29070d402594c4100b9535041e363b20076326046421066d0046200754240435d50a0146775db93a05b1b9001a21077941ba9070b41a3f2e953106f841bf10096541041bac074bc19f8075a81c65075c81e7143d3f04a60054324041933007432405bb00290c9010610b906ed6936e4e81071dc1a201c3b69d201061063a7db93a051e91c1d76d8e81 0x41c770699c182b6ff7212e82f2ec9610907f25842411f65613be003074941bba062f8ba818bc06cd01b30073f41cbe079b81cb60096425041bf106f95a8cdc4dddbf5ccc1c7301e91bb9bb01b3a06fa81bbe7b2074941964073c51f94e09073eda807d80076d81ca73027a32e61ef0f5537074893ac19fb6ed07bf81be91eb7b11f420007298206eb01bb66e8074840076d01a7d281cee079ac1c2d077066e53885079dc197166b063e45cc58c5946d84c039402990c01683b690e01240369d041006073066d52f81c61073d01cb51035b15c7019984f41ae6004071066cd2f01dae069dc1c3f6e906bb41cf2677f964219041bfe529d2e4ec106b0019a20e5074ac0076a81a73070ec1c7b31b95606ba41c3f4ff06906585ca41d42069a471b40e3200071cc1c3a076a41a722c1ae8068728065801c7a553f80250c9c100c973505ae803254d41964c93b041cf15fe06a801a16d019aa065b12cd3fc1845001c390698c1a651ae1e00fda748057801d2906be81983e8196a068a13f4029d4881a5db94a043b694a01001bf8072901e62066e019a06363be068b04b8035d09016c68035c842015ba068882dc1820078e01cbb4fd13c0ee526410a045ac1df51650fec97804006fcc1ce0063c41c7706aa5d075e81a63070ac49c300a7545050f13a81ab86fe071f81ab0630001de906fc41cbe))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5cc81a6406e8960769c1d730758c71868d407ad01ce052a3b1140325d54100c985504206791057613e67423b13f2342335a4239421001d601871626e76e51a423e341ec8cc8c8962107d1a60180759c1a607ec0634bc401cbc5267f2078f92074fc5fc1d6f0064311041b7d076880190c0417e600c95450460754318042950c2016e16bf0096423045f460741fb079b98ab6bb25e8117e075010074fc1a387e46d2d08072d13f9fabb2550e41100074d5af1ae85e4369d4a010ae00c074ec407a901a347e05d2c01cb04fa3a17e67ba4bb069b81cfd6819b6cb854390419b3fc95439055999908a55d0fc40721068c57065e59941eee075a12ef254c424112773662c0018e70669da9c2065841eb7073c52dc4e406a006699ed914fe501d231a84fb0df900250c4c11ab068a55cc6dc01a6101d330086536059f419ff7b3393ec18e3440250c8c11bf1bb01ec4c4f90789c1ab907ae4206795a853d41b2b073ac193b1a31b31be075f00073b00260c841074a8bcae3258e8173a2f27ac252b41a60073bdeb93d9ec928818be301ea8074941ce628406ce019f063a473075dd291099a89ca01dea074841a6c060ebf2544241ec95109055987ecf8c06a9079cc1cbb071fc347826706bec2a150e0147f6786a0073c58d0182a0c41f95643e101a9dcd51fd084ded9f5c8dcadcdc1de5073f01c75 0x10096543041b703fa16113d6b8138001cfd162145dc58c592df2596815b006db807ef76fb82c91b041b2a06fb8fd43d0006cb44f98f41e7f76f076a01b31639a7db63a0568845ac06da2594c8241074cee3259681001cf513113c3c4cc0072a99181af876a0768dac01cf806e9134f812b7b006cc99981b30638076c41f7106ad9fd81ce07fcec96219056b44ac19fd2f3079e41b2b073cc1cb3074cc1eeb683725520174dc93a0693724e81501b623ec12f12a16a0d8c16904b04dca12e001ca56ab073cc1b7f067e41caf59407d077f045bd26e6a11e9f7256814e15aa5714f47aa142075f5d901c2806bc06a95c96a16e01ae406ac01c7016826c169001cf107b077e803b72441067d96a01b7c4bf4f27a80c1cec074b11079c81b242c1b2806cb16998c1066412406cfa936d8e8157f1651275b5141aed129132016954e0e069c81b2a075e4006bf41ced06de41e2c381af5074a48c5d9c1ef3471075c019f307b841dc48c03b69d0142f0ed7548056c41ae973d0e275dc93a041da3075d5df01d694e507432080444e918018c40c133d1f4074310804efc1a791f1073840074881eba070c81c2607090ef9e82e1718ec1072fc0141b96a81ae254dc93a0418710690dc96480437259601074578621130175133134001c73071c81a81e627f07ec7ea0674e04eb069f81d2d701d6b) (cond (Nat.blt j 24) 0x17330caf05f44d82074944f44d1fcc8f44fc6a44e44e84ec07301a2562160001de012d4a172f67b56174db63a044f88a45e00073bdbd41cf90a007e0e706cec1b3d6236a12b847f226001bb606ee81d7eb8c964a04007ec41af8079e41ec1b62069e81a367300086427048dd6a49e89c899c1e30001ebe6f007cb0a0bb075d01de10c02ea15c17bb7397b93a2281937075ec1aaf001d2021bb81d7252111fb01dbf07707e9c3801d6e06e89798bf4bfdbb01bb0075e089030098641041aad068c5cacaa08cd2c49d91e09a8006d91fa93bc1dbd073c01f3a076dc1d781fb072b02d96a00077a81fac06bc5fa41dbc0799037258e010b1641db9075a818fa06df81aa45e27282fb6ec075d818340dcba78041baf075c6eb25928101b9c1ceb074bc1d6b079b81c01b370b9068d41bbb2737a907cd5d06cbde841dba06a201afb1f45a30df9d3e9fa402590d41066074a02c15001eaf06e06cb5dfc1db806d85f841dfa068cc1d2d07c87b258c24106d901b6666c67a10ff57901f81ef16e217b17e085d91bc5dc066717e54db63a046f805e006be500748c0072e9b801a5606ca1de81db3063077841fa106b981f6e0a82108041f64068b41d230749c1bb30738c1d6307bec1a81e3a079880372a1413225265bc139060a8182413a7be401cee0dca748041b3d06cfd9cce1c500da740069f259681 (cond (Nat.blt j 25) 0x1076b81e254c1d7a08357a5e71ad06ad818781ac060c8bd46c02a81bb617707dd00070941bef06184384007be82e4a072b81e237c1dfb23b06d901bac076d002d94d4106ddc1b75076ac3071841b27069b4182f060a4bc81bb317322d07cbdaec1b3ba7db65a042e82980075842d87072ac1e20713a81b7706dd41da90ad577167091cc1a250e42f006ce48ac00b5181caa077fdb076e01f7a06d801f680fe06dc98e81cf206dd18f88b01b6606dd81da8341a7a2395e8101bbc46cd85ec3b041f36081baf07c845c0bb829c0060b1fd81d6c001d71076b41da5077f0517a1a20fc9638043c8006dfc1da3077e880b00f912926e0659418a7060b402550c01009543705d8c1fea00543270559c1f72076c0456c081aba076a01d6c17506fe05f41902903b80075cc4125060a403260d410f4078fc196856c4ee161077a5ce819220ea0eb6302e54ad0029019ab06ffc00a968207fac1fe9065882c45e9dc96d53901c7e072a1ee81df3001cf965bfc1d230aa0a80f11c1df27b906badef41b6506d9c7fd8b58c4b880310c9c106ce01ce44a8fec421904afdc9dfc44077e2976192810aa0a5431804007a8428c1b6a2700f3001cf3281b2d0778936f9073f42901ee307b941ba106dd41ca106de41b7b06df41eeb6a16af201f67077901da522418ab90fd7e8ca93944dc1cf1144e01de0735 0x41e72653cb0b0594f2c6c1421530b057b419b4076420805094c4281931cb0b04007b8c3b24ca0164dc93a041be00ed642805c840381c3a061e8183406c814f418ec06ef818fa073c9c805d16e83b595201a8dc95a047ad97724e8174a853a041e6307088006af401950cc110500706ae41fbd076e46d029d9020106ae819e20dc8658041c6f864cb3b0401c1d33006074d00141d3500407b9400c1eec00207bf401330ea19fedffc3f41ba926167306dec576b060d422a70680018450fc076a04c9ff83a5fe81ba867226006de8476a060d1006e999b81d26322075901e39072f81b2c0c25f25a863e06b90c8c7f88f87fcadc1b66001aad1310e811fe41ba566d0fb0758c1f7b06e9d1e03e41aab63f32273d4ea01f0c3e81da61307fc0e77f806e999c08f81b7800ec43505d9c1831341ba366b0748cbfc1d614a363e068d4188c8139c00e512e14197e062f818680a09c407de01da4070c049c3077a05bc02590cc10687a5070076ecda81bef003062f020e3065f02825078b41ff32f5069001aef068dc197f0779c1de50709ddf4006ec01db4078ad90e112a481cb606df81ba0063919999a81cfe1c1aee06ad81e753f2fec5109041be76ffd86ec5b04183c495e5e915f81de200d864404197b0d84328055f8c9a9f619281077e92f81b652f6002ecc06df01b7a072c01e3307fcc1b38))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x400bd0cba5280400be42b002f4fc00071d0369cca01002d003fb2dc1001de200fdb930400b000fcb930400af00ecb9304007f8802e995c1001dea009865104007ef802e991c1001dfe120001dff5a8001dfc0098541040078e003e60d41001e3600e9835040079d002618841001e721a8001c39234001c385e3001c37622001c36007432304007806ca8282e07c8d434187e3b706b801c641559d4d1e881ffe078a829d90a010716a2546320a041934722eb9320904007440906bf818e0061e81b260a0a81ef76f206ae01cae06d981abafec9539041b41ac1c1dec1ea40dc862804037219012335847636e5128064542931b041beafec9319041841800062e8187406ff81924064b11e95f5a07a9d76196d897ee4c4241067ac0070a01b01ef506bf8282262427a1f9071c81ca0075c81ca2071f01c7a2236237fe7e67b806999cb1dd803729c010feca78054e5ba01a620dc8438048ec8f54b04f2419aa070d3fb2546414ba0fe29aefee5442410019019c1941c2106bdc1ffb00ecb95041ef56ee280372e40175dac8954c81aa7071f41a3b6c75fb271071dc1d69071e47ea1b2d52815f90ec95480480dc86380419a2951cb0b041c2b432510b052c407dd07fb41a6b07d95cec37195201079b41b2e071d81aa000ec984041eec0618418a7603b218a01341bb206ed001d90981201925465 0x4183465da93a044d40281ea806fd01f713cb066b01f3906fc828f6063c81d3607de41db20c0254c5c106a84293c067d419fd6f666e12a00807bf8d2419aa063c01d3407ddc02194c410b80da8548041ea411ee01e76a85cb3b041ec1da546cc2c1069981fbb00307a8481019a5063ac1d2f07dc81c71060ec1bed0fe07da81beb0a3bc765ca93a041db6073b81fb9067d81ab2124076f0494018381f94006fa028ec3640ba6ee078f1bb41d6c075a81d3c07cbc1ef60da8438041a77068f41d2106e5a8a8cb54a043dc1e6e076c9ec032a55201001be40a3a026ea075a01d620758018e4062b1f078f92c138968c1a7c001be30a39c2a81937065f44ec1bb70640738c1e3d079dc19e9067bd5d52d95fd5c59803f432e552010cb9428052d950a4c2c172e07cfddf01be207ccc012d439004b1184012f47a004a928001294a9004a12a801274b0004995800125dcbfe9b04012377b00489df00124daec87a0400ff7f5003f8182e004853a400fc061b000fbdcbfe3b0400f9062ec00fc54cb83a0400f606ba800f506bb400f406bb800f306bc400f206bd800f106bec00f006bf800ef06ccc00ee06cd800ed06ce400ec06da000eb06e8400ea06ef000e906ef400e806ef800e706f8c00e606fc000e50709400e4071a000e3073f400e2073f800e1074ac00e0074e800e26f5003896e800e142f) (cond (Nat.blt j 29) 0x10a5e04bd307df41df307f901b7d762064d40150c881076b8286107dd018b2076881cb2060d80219504106be41ab30e3865cb4b06a172d2c1168601d73060d57e99d870e5fb94109065072c2c17f90dc9438040060bc183f07dd5ffc8a81f7e07d941eed075bc1deb072ac4067c432a50e01067d04997d41fbb06dd0c95042817380788c1af1001f72064a81eee07690400a943504a76ca94a05cd8007dbc19270768589c1d33068d41a33068dc371d4a0107f9dd72a5281077bc1cb5215430a04eadcc41dfe06be00070ac292f0680ea0a0c0187b06307b8419028f5070b41bfd0ec07ea8283a68f21aa059437190a01073d04a5d2c1eb27e87f4cadb95a041ea164ca93a0593294e81d8eb95a041df8075883614ca011600729c0061701eaa236bae568107ae41c2507bfc1877701bf50a0c828ed0e4065dc3881ceb068bc19f50749c1d21078d42b9bf43dc507ea81d69074fc36a14e0174da53a06a32e568133807aa1ef8007bec1873061bc4c81fe207ad428e707a941f2d4567e907a9d3489854b10b042b4928cd8b060f8c16000c69507acc1bff07be41871061b44c01f7c07eb01fe05819b7065c41ea307cac1bfd0a4841d61fb9541906552cc6c1954b10b06e5508241b954219041f7f0a10a7132281a24073f01e2a3dbc9f881ea030b548210a06a0b2c6c174da82a04cb7b6bee6c1 (cond (Nat.blt j 30) 0x1077e418ab1fb0a0901f350a2d81f296ed6ee0648c19275271a9060ec1cab069bc183f0788d4fd3e01869074c4346b081d6f06adc182007b8c0061a818697fb061ad500313e301bbd06acc29d882010218b2c6c17d8d81ab006b88807af81d7c5b47a9b610a81002801d72063e82841d81f32062a018a407cb828af16907fa81c02972066881b419fc068801a6a12d077f01c41c93c5a88183d1a77990629818b60da8528041f67064846b8417a06ac4a0a1d8286207ffa14acc2c1852b10b0418fb1351363762502c630a00197e077e01da400b9323041b2107ade4cac42c1061d04bc4b84ccaa84cb2b06a132cec10084320041ab94836a0ca017ee0a1b6a0f2c6c1528431a054a0c4281b9431090400da842805976a128175da84a04b0fed65804d9b5bb21281d7ec86a043590ca010d76428041c6d001eea06791ab9abe9772128167b0639c2e42830658432a041a78069801d3006df01ea207581efc3ff613acec14bb842cb1b04007eb419650f91429b806ce41a71069d5dc82826062b94210907ee50c241943cb0b045060b0007ea41961076ec60c182b16bfb9431904f9c0064fc37250a01fb942190418a51a51000e90f043d943cb1b045fcf88006fb8186807bf039ddb72528165dc94a05d983b594a0117e0699c1a790018380a18d407df81f76062d0207e944ec183a159ec2ec0 0x41b3f06fdd94ae46c11a907ec829fa17b0a7e01b6c06199d72d8e810799c18a55bceb6f94b055c14adcdc6236bad968124a0dca52806972d8e81001fac0a0b029e40a7c81ab41e921ad41a7c17c1a316f0a1ec1b3806fe17b81c3406fc058018646e8062816dd49949c6ac19a6841b90b041bb5732fe941090419b8da8e94b076bae168152a841a043694ca010a0edc98006ab47881aab06c8c1c230a094286228394282f16deb94219041ffa07e8994e50ac10c75328056b4507d981d3c10183a4f8eb94109053f0010c40410a1bdfc81d66001f2307ccc286e068b4016607df1a97fae502414f3060d41bf9061b84b80076b82f06941fee07dd818e07429b60a0e41ffc07df08c01e2e0638a1b2e528100c8645052b9416416922f864cb1b04906a846d969050d3bc1ba7060c4286807bd61b2e4e81005985b422028664f20aa0ab0628c2b00069f01bb20a1cdfa044ee0aa001a7d1b2069ec1af313c16416b6280a1921b2d0e8186c943a04407cac1c317e5060ac3724ca01061e07e0016013b0a0b81869078b55a548df842860863cb1b04806b80b0a6b80369d8411003ee4d4107106e0608c18264b607af8286f86cb32a04013b1620a0a418a4061e12a41d93b41d01b41c7e060841824421cb0b052ce1b710a810a1ac00a7f81db1070061d69b7252810029a107d9c18ad47b07d841fe7)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x12a9b94fe3b04193001cd53f01fad062ac02230677b207fd028720a2bc2a2c077078904c82a3a077e9407fc01ea4063e1299fcc29e00a788193214a07818a981928118d018a66a500fdc85041ea707aa41e3bd86f94b0419f2067f8196207ed04b4184f063917ed6c10a9dddbd5f06df018861c18c18e90028ac07884191107fb528c29bd12f074063d470752a3064942a2907fc5fc029bf064bc37299601a6cb94a04287c1c80a1b41e7f0a8d460a9c018e106c5f80c76328059c9d818a9bd9cb9e8c1ea26f807ec1dcdbc5d6c1b78794a9906810da543805d0638c0063849063c12c8007fa828a5077e9d281fe67e90a6e0192847c0a7801b42877009652107ae548641063b01dee12610312300dca740419311989c0007543405d72e4e81620063a7ae50c6414aa001de80668999888818e20638c1d24076a818e5061d41ec75fe067883f41932001de707efc1fe10a0fc287c0a2d02a250a89c6bc6a86d8688e06dac1a7d07e858841c23061d05ce10ee46c107ad0b063f85ecc067b01fa2064d83eca0a2b42a3b06db1298375cb43a041b7b0de9418e25418e076457d001fbe062c14b15f10c6e42c1f943109060c6e42c1760a8cb43a04952a831a049292a5cb43a040076f428721a0069cc186a1785f7169fe943190419e2064b03c41f7807ddb61ba52c107ed41ea9063cc28331a3 0x10a19828640b90730ac8c1c81d36066901dc1ac1988d08bc8ec89d206c89a987e0d2088403b650c1142837064dc19670a706ecdd72d0a8175c842a041bff079fd006f8c18fac84e93b054004a75d94b05f9407f87f706ea41b7b063d4293e5a5007e42d15063d01ff62d7b81824a6cb42a0769ba52c15c369886015a101a1fb67a1ec0a0e85e01e680ad067066074a819780aa8099c8a290ae46c163907fe48881af50a9f4522e782837681ba706e8c1e757f11f40a50699419af0a0f4d2ebc86e94b043a7dc75a04e7bc0ad0210ae46c10abc82827604063b01fed421b90b041bb406289db2d0a8138187f725579014ac406fb82f69f2d0e81a5d863a048bded0798007fbc1baf061f7613a4ec1061e978828347b21e4001a390668c28311e816b0a9c41aa7068d4032a104176c842a05d6a10a8107ff0d2032d0ca017ef0c6432804187600b8437041a210ee42c1068c018724ed0a0b1be01b0197e56c62c831a05ea418bca5dc62a04007afc1fbb0629c18ba222062ec197b00dca5205e980182a390a0844fc1e2f07438d073c4193f481cef078c46a42958f532b30c7521804193475a642a058fc3729d601dcfe98a0419bd7b523d068a5c9419730a0840241bc1fd8dc1dc03ae5141eb943090402e50cc10a4d81fbb72406d8c7901d35062bd4ffad0842410a3dc1b2886cb42a041f3f) (cond (Nat.blt j 34) 0x428780086326042b320a0a7adbe4ec12e7067c0282a0086426041ff90086526041ff60a1b028f40ec864804372192010a88019e406cab61ba4ec100ca83304706be19b1fb9bb01833654b93b0552a0ca810fc0dca5480436948601a5c832a0401cd0679019fe07fa028240ab066a9ba5dd8369c86010dc75480419fe078b0182a0a5421804e9000c2a290080a2e401c28ba0060a49c01429650040ab9c00c2ae80022ad00aac6e950ad842b3f072d909d3c0183a075b0192b482ab40a1f019ba0ad241b38065c82990c6010064314041d90c6010ab060e09b88e88b42978073a5ae41bb722b07adc1eb5065dc03650d412367f8067ba9b2cca810a1edd76cb32a05b7687fba76d94b0401b2342b393ff07590a0a1d019b20acdd3a019232cc072b81cb223d181fee23f06f881be8065d81d481dac0297306080500eb9330403ae4d41b94e32b041fe107ee5f848b41d448cc8c01ae242b353fb0758060a1c019ae072a802e50c4123a1870acc938c18fe07fa41bbd065c69d72d2c17e006f88019084810a5b0286b066bc19b12ff7f22352610ff072cc1fbb0fe06afc19a386dc32a0569c0106a42b30005431404015084010a5a82b2c4bd063e01cad0a4e01b2306ee41fe3006981b720a3c03ac3074f81aa80a0a88bbfae5524176c6a2674071d41b6f0a4d800e90a6bc1e741a40aaa82a7e (cond (Nat.blt j 35) 0x17330f2164064dd4c43dc18774f3069ac1c61069cc1f2f06dcedd3a4ec174c863a0773fade810dc742804006e06d0730720a5b02b240a0b8287c0a2a0182858c25f0c1e36076f81dbc06ce019e9068b01a220f1066b818e3a7c862a043b019c187106994006c07106b06d1dc0a8f1d0a2982b220a5a8287a06098a0a1b829b90ada540a1a0292e0a69c182c060182862067a8286006da81b667828ae069881a282ff6419c1a207ba141ff2074e09f4b84ce0292054cb93a04187096421090431508601139070ac589f066e800680670690689028a20a19018be064c1bfc1841c2a3b578186d0601387c00670a2842afd0a59428750608450a1a429b40a68819b62bc074cc192f6fe060981c3d060a029230019819c1ac28a00abf029640a1d018201028680a6cc2b632b03829e50a6841dea16d14aec283c074c87070d018bc064b819e8060941b3085cb62a05c8c37215201070e80070fc18a13b406cbc18230018418c19cbdc1a202a02829e10a088297d0acfc1de6169c86e93b04aac2a6f2b62a2074c41d2d621b90b0428a0062d819284840e30678a9f2cca8175cb62a058649d01e6406189a3bd01c06227b0abcdff2172cca812f1067e81b2667a6fa061841bfedaec85a0514a972cca81002835141bf70a0bc9dc216016b2ae074a40617742834008632104bb80258c90106fd019b4 0x10a7d82b292f306bb41a7948ca4c84cc0bf06a1dec032d9501a7cb65a04bad34773a5062f853760a09c1ff9007543604025951c106def6ba5968133016b07f91973f1a7760073f01da4002d82cc18682ed77373785cb64a057d80150c801061cc186d42407c9cf330075a4306b85141532d8e812f1073a829ff072f97d5fb85e01bb2146a45e96f829e51000b232e0759c2141fab0a7f81ef506ec57d1fb400b10ae32d075981b221a7356f0bbc6a54b93b041cbb32a5f27eb175da8e93b045d800ae06ab427e95f04a907bc41c21001bac3153218e81288002a42a82ac2af8069a0b881a240ad99da0297e0a4f819f965cb93a041ae953607fa53f8032d9581062d019fe061a032d50a0185cb94a06152e4ec16c37150a0100dc854041af512706a8c1f3fdcfeb5a06d53a4ec1002941fc280285307a981e68077c01b6c06da819af068f8f801fe012307cb819ba067d819fb2b8382aae3b24851c30ff06290b84ba7cb94a041963001fe972d9281067d1bfcbac007d07ca8292253a06af29f2d92812e96fd001e81f41ec1f28202aa830bc81b66066d0ac93bdaf41fba07988ac01a72061e56902abc00a764607ad908641064f1d72d928107ba5d32e4e810fec758056f0a9f1d3a4ec17b0001cc1c81d01e01f210a6d81b3f066b53a01de3068c41b3d0f607ecc1de106a841a270628c196d))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x43a42a640029b4b75e93b041bf50a9881fef074b41af51e30a60f0003cd64520ad881ab20a6d81d418b40e80ae88cb029c2baa36d4c1a362c19b6069b01ce65ea0b09c9062b83362335181d240a4d1ed02a6f546310a041cb3325060bd2c460e56d8b17d98ac1aeb003d03c41ce407bb01ab0283a0dac1a630698a172e4e8174a532a044063e42b52b81aa41747f462807eb17cc306ba0007384cf4cc01cff073edebc1caf0a8f0c852b41d2707ead7763b85e93b057c40372908106b95894038907f0c1a645e2066b8ea0d94a06d0a7a82ba207fe81ffc3f90a5a01b6206480297633a32d06da01d265efa4db53a041ae3623003b03a4c1c80ace01aa800a8540042fcd88c8429ab0a79c1f770698819f50a59418fd33733e32a06afc1cf50a4a41ec2a36d8e965a041d2074cb63a046e419ab4e1a7d854a0418eb44036951011be7687fc739076cdd941d2d0029a60ade82c270a0c81f765290039450a6956ac293f3247a32f50640760a7842b79064a418a3102a15020106893fa5886410729c19a3067b418f4070ec1c294324bb33f061ec1d317f87f4001cb6070f01f7c0648c00e00600720add418726215ae067d44e96420904297206e88bfccecce1df81d742f0081f01921063c5fe988400e237a2e91800bb0bc06f756ac19f20c75428042b75068d5de42b71061b81cb30a5f429b9 (cond (Nat.blt j 38) 0x146608ff99dd4c098c1ca8004cc4d1537c0a79cc5a80adfc1ae746506cbce9ddd870a7d429af06ab066752533aa00b931304e8c2be8063942872063ca1532cec106cec1abbedfc85a05a9953718e8152f074cd0cc2a7c67223e004b84b44cc4c44b04bd03770a7887069a02b7c06bb1dc402e4c54107eec286d07bd41bf706aa06c01b6d0b5067c429d0820107df990a442c16722c1ab03f53a206d8c1aef642cb1b0697719281064b4df41af506acd0b5ad93dc012d28dc429a40a7a82a63082922066841cf67e206aa9f981bf20049c49493700a6ec28670a7a42bbf067a41a7f068d81cf907cb57ec1fef07fb49ac1b3f06bacde9ae59532cec1129f7196815fd064a8c37206abc1d27a6dc93a040121141feb06b950d41ae7074dc1fe90a884db0297f0a0cc29e5069901a7506995952442c100b910304de08f81d2308296163906ced8e8006bb01aaa4f84f9004843f829e10aedc2c828029bd061701965062fdd0f30addc2b6d3370aeb41abd1b0301cf507ec402150dc1071e81e819e0069d8282c5f418297aa6cb93a041a6df9654390419250d2e81820069b86e43df73fa5e8107edc706bc42b01afb00ed81c6e67607fe800f73b536733a7b932b07ed4333306dc52dc18fe071b41b02bf474a832a041d2e01edc29375fa068e01a69068e41d27081aed06bbc3c98bc7958c01d2f 0x106dc4fe0017a063076802a1082010a09478c1b01c294a4065f15cc8001842cbf0a9a81cf03e4432075f81da6068e12005d85e818356b8285981b37082ae24c40c0076801fb81029b6005d1e0b2f09282a673e1075ec1da33c0173505c5d1721770a1d058c1b340b2ec8242920060c8286e077c02be006e901b301f612412256e1429b4081d7a078c83068d81977069b01964005c8efc18f40a89419c01700c29b20ac9c1e300095103043063c80641bba07df018a60ac94016f605c819b3075d48b82b24062941bb90a6bdeecdddfc0016d16c16e4505dabc2cb5426210a04010841010a3e01ea02a7865cb1b049e02b770ac801e290aad83ec19af1c50779d0ea1b2e568137d3b637a0768018a00a284cb63a041bb3068ae9f7212810a6a0dc401651673c4164349401e25066ac1d610a8e42a35072fc1a240668c1cad3b33a8377068a55869f25928106fd8dc4dbd0c4f9400b0ec2829061d001c2ba000716400a6540040142a250040a89800c2a650053a00061600086545040102be90030afa8008f8801341370a7e180b0b8dfc29ea0a6c8f06abdde41f78259e01ab00afc81b7408193b06be81ffe06aec18ba0619d9e429780aa8c1f7a004d44d04d9737e0a7a4e069bc2ba306bcc29f70a6c41aae201aaf0afc41b754f3778259dcb54eb02875063d65950c6415a90ae801ae8)) (cond (Nat.blt j 40) 0x42cb846f06a881b710a7dc2cfc0ad98014c80410ac8c2b310a5c82ce70a1c018a0127064dc1dea077b81de4101a763bf3be0a9a03690c601060adfec1821060c402e545417fe060b80075e42ebfa54824156e3e960007a3bd064a800711af0791b31ac0a7b8fdc28744780a9881bee076801d7e7f10ca7428042b2e069bc30abf01da707ce7b6194e410a7b93d019b106dc0192206498192406494006e1a90a6bc29b1071fc1cb306fa429ed066c0192206dbc006d1a807507aa850abdc207fb01be8066bc1b6e064b829ec07cd81fee0b2b41a7a001d01ac6b82af60cfdc1ce3064bcac02af8069e4193217a077ec1fed06dac29eb061bc192c073d54ca442c1001c81ea707b076cc1ce1069dc2caa006946986a01c41ac1a520b3bc18660b2fc28a8076a819080abd510a2881e240afd01b64191f4032194c12e2742b3c079951d819eb78fccedc1dbf076f58062f5f0a79cef81bef1158c1a69341ff74240a431080419a3a4dc63a05aec006606d3f03b707589d06990eb4006c1a01a40641a10a1f42bef06cfc37299201077f828a20086535042aee00865370428760b2dc183e06d8088910a78018640cfb019210a8c81bbe7e86360a2f94f1d2994e8157701c0673c1b3e1720b39429bc076901db6076b02b33062d0ed761ba56c106f8c032a14410c1a3c06bc8285acd4e1aca9f2d4e81 (cond (Nat.blt j 41) 0x1110e8ff81df40ae8c02d440c10648c032d4501423007a02b07a428e50b0dc1ba70a3ad1802a7d070a4032e45010a4a16983a01d3c6a05e2007982a82c07942c87b018a7242d200b3f828e90a2fc2957881a42b780acd81a6f0a5f470a8a41ba30c2b6c0aaec1c2720025840410a7a169019b80a3b03b419eb061901aa806ea81969060f8fc001e51e40b00aa06e841bbb0a89c28e70670add81a6d0a5ec1ea50ad882cfe0a8950cd0e81dfd077d41ead07ba4406af41ac306a9c1b3d07695bf968dbf69f2d8e8106ef118c00a70ae1e80a84313f80a1c4fb85d54ac3f41aa7007902982b50950c0fdc1a2807588182e47e06a981c7406a90fb401e11e30ac0a38c18c2b72069a4297707a841a270acf81c2d0a4dc1ab907b941d6147d06a8c24243f3060b41d10fc1e3b002ab4061b41e3e4b1002a87802b2c481cf90adc02b3c0acb81a67081c2b0739c1ab70a7941d3f074ad1ed0892c01aa10a9cc1827006fc2b2b44306b8c2a201003fae5c10078518c1b7e2e31ad007806e81f81fc2981b7706ec429fd073d42cbe4750a5dc0194c5810aca42b37061b42cb50a7e8c06a9c5066b01bb206fe9bc90a0ff41df4077a81d2600b5435041ab13f27e9f2d52816f1069f01b3074cb53a042865169001e828429f8066ec2076a01b25075d01a784243e1006d06cc1e42806e86d81f90d01cef 0x400830afb800c84549c00c481e0ed0020ff7c3b40088e08900081881be60020b1f400d60a4a8009507ab40082b7b003080448b5c388c5b3d707133313007e1fd13306bb81be06a1070c00688b102305940f61828f1077f420b5d01f2b06bb419af061cc1bed1fc0e40e34fc0af88022b3c8bd50f55921428f0077f13d0186d06bb0406fb07ec38c82c03ee55410ae9bed4c42410020f24960a3b41df70aea0197d065f8197f0a8ac19a00788419a1014588ad3483c4f40c2272ce06f801bbc06ec07dc3b619201865cb2b061972cec10bb86dc95a042ba30adc42bb9952cb1b053e41de9079fc186906b8c2b6e0a8ae1b2d4e81003196f40148841fc0203801c3d0070aac00182aef00a1f707c980250ec02119401d1ac0190dc0150f401118000c2bae0020aebc00b41f61ef0bc1f2062c454764740aafc2aa106eac1c2f1e2067d82a81bb500feb93042a3207df01ffe07f982b3f0ae9c2ba5eb9510907ae548241079b01836076d82b3b06ac0bd419000b01ee1eb0b8062b470b4d81eed064464082b3a0650674360a2cc282f0ed0aa841dbf070ac1aaf067c8183506ec41fc19710ae902a2f07fec00b74630b4942a81dc1e6a))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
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
