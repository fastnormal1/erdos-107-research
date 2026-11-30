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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,true)],[(1675,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003e40372e0c1003dc0372e041003d4036ea1c1003cc036ea141003c4036ea0010029403ae61010028c032e61010000000fc100ba984040000005f0403b71d4100d00dcb760402c0372dcc10018003725d81001e002ea5d0101e00ed8740407003721d8100000027c10b800db87404007d00da874040440372d8c100f00dba650404003725981001bc032e5901001b4032e58010019002ea590100a00ed864040200372198101b0a400db86404009e0034c0081940581fc036e188101400cb86404048032e188101000cb8600407c036a190101d00ca8640406c032a180101900ba864040640366184101700c98610405400003bc100b986304008b0113c02a6184101100d97650403c0325d94100d000006f0402e5d94100a00a976504006f00d876504006d00000df0402a1d941001a840098765040068000001f040261d8c101200db85404006a00d765204006800d765004006600c765404006400c765004006200a765404006000a765004078021d940100000033c100db84404048021d91c101700765460405401d95101013007654204028021d8dc100f00765360403401d94d0100b0076532040000000f04021d89c100600765260401001d949010000000bc1007652204038024c854100c009321304028014c8441008004321504018010c84c10040043211040000008f0400c840c1 (cond (Nat.blt j 2) 0x4372a1a01007d83aea1a01007d036ea1a01007c832ea1a010061f20098655040107c0026194c1002221006e888c36e19601008ec3f9d9601008e43f5d9601008dc3b5d9601008d4371d9601008cc58436dd9601008c43a9d9601008bc369d9601008b4329d96010070c0261d0410061b90098645040106dc026190c10021ed006847a836e19201007a036e152010058c36d95201007f835d95201007f031d95201007e829d952010061a800986350401069802618cc10021e4005c06e436e18e01006dc36e14e01007bc35d94e01007b431d94e01007ac29d94e01006bc36e10e010079c1d950e010041750098625040086ec013f1a80db86280401a60db85280400ec0db75280400ff0db65280401ba0f765280401b80d765280401b60c765280401b40a765280401780db84280400be0db74280400f10db64280401ac07654280401700db83280400eb0db63280401a607653280400c4d0026184c1003fc5a036e186010038c36d94601005f81d950601005f01d94c601002f436d88601005e01d948601003cc4f036e18201005d035d94201005c829d94201002cc36d90201005b81d950201005b01d94c201005a81d948201005a01d9442010019803fb71410019003fb704100c00fedb50402803b72c4101e00edca50407003b728c101a00edc9304000000bf0403b6e4c1003ec0372e181 0x403ab17498432190403a917786432190403a7e5432190403a5c5432190403a3a5432190403a19543219040270fedcb0904026efedca0904026cedcba0904026aedcb909040268edca909040230edba9090401ef2f4fe98609040262edca509040260edca40904013a2f1e9874090401382efc9874090400fe2ea9865409040238edc9309040220edb93090400f82e4986530904012f2e298643090400efe9852090400f12e198752090400f02bc98652090400e998532090401209843209040226edcb109040224edca1090401ecedba109040220edc91090401e8edb91090401fcedc51090401faedc41090400b798541090401f6edc31090400b398531090401312a298621090400af98521090400e698421090402fbcb321090402f9ea321090402f7f9321090402f5e9321090402f3c9321090402f1b9321090402efa9321090402ed0e798321090402eba5321090402e995321090402e7f4321090402e5a4321090402e394321090402e154321090401ad0cba9880401bd0dcb8780402390dca8780402370fba8780402350dba8780402330cba8780401ea0fed9680402290feb9680402270dcb9680401fe0dca9680401fc0dba9680401fa0cba9680401e00fed8680401f30feb8680401f123a0fdb8680401ef0ecb8680401ed0dcb8680401fc0fea8680401fa0fda8680401f8)) (cond (Nat.blt j 4) 0x10129918261d90a41009b90fa61d50a41009b50e661950a4100e9ffb72c64100e97fb72864100e8fb72e864100e87fb72464100dffb72e464100df7b72a464100d97b6ea464100de7b72d464100ddfb729464100dd7b725464100dcfb72d064100dc7b729064100dbfb7250641008c4ff66195064100dafb72cc64100da7b728c64100d9fb724c64100cbfb6e4c6410089cfce6194c641008f4fd261d0c641008f0fbe6190c641007f26150c64100c97b6e48641009e0fa7e6188641009d8f9fa6188641009d0f9726188641007dcf8e61948641008b4f9261d08641008b0efe61908641007b261508641010ebfb0c8641010e372cc8641010dbf28c8641010d3fa4c8641010cbb64c8641010c3f24c8641010bbb24c8641010b3ee4c8641010abae4c8641010a36e4c86410109b2e4c864101093ea4c86410108baa4c8641010832a4c864100ffaea4c864100ff3ae0c864100feb2e0c864100fe3aa0c864100fd87d0dea61cc864100223e00fcc7c8dd2618c864100fc7ad4c864100fbf2d4c864100fb7a94c864100faee94c864100fa7e54c864100f9fa54c864100f97254c864100f8ee54c864100f86a54c864100efc5be614c864100ef45ca194c864100eefad0c864100ee72d0c864100edf290c864100ed7e50c864100ecfa50c864100ec7250c864100ebee50c864100eb6a50c8641 (cond (Nat.blt j 5) 0x55ae18a546c1017a10ca546c100fd959e18a506c100dd214a506c100ddd58e1964c6c100fbd5921ca4c6c100fb94fe18a4c6c100db214a4c6c1010a94ee1a50c681016e14ca106c100dad9610c68100f918a10c681010ba1b0c8281016c0c86e42c1016b8c86a42c100d814c21d6502c100cea14a4c2c100cf54a6196442c100dd149e192442c100cd2152442c100cca14a442c100ff14861a50c28100fe93fe1a4c828100fe13f61a4c428100cbd960c828100cb596084281015d8c85502c101197fb72ea410118ffb72e64101187fb72a641010a7fb6ea641010f7b72ea641010efb72ea241010e7b72e9a41010dffb729641010d7b72e9641010cffb729241010c7b72e9241014a138be61d924101499383a61d9241014912fb261d9241010a7b72952410109fb721524100ba52d7e619524100b9d2cfa619524101087fb728e4100ffffb724e4100f9ffb6e4e4100fefb72e4e4100fe7b72a4e4100f87b6ea4e4100fd7b72d4e4100fcfb7294e4100fc7b7214e4100ac3f2594e4100ac51f7e6194e4100abd1efa6194e4100ab51e726194e4100f9fb72d0e4100f97b7290e4100f8fb7250e4100f87b7210e4100af11bfa6190e4100ae91b726190e41012d11ba61d90e41009f51a661950e4100edfb72a0a4100ed7b7294a41009dd18fe6194a41009d5187a6194a41009cd0ff26194a41 0x1a5db84a0406b375db84a0406b165db84a0404b7b76c94b0404ab865c94b0404b376ba94a0404b176ba84a0404af76ba54a0405a9edbf93b0404a0875ec3b0405bbdcbe93b0405b9dcae93b0405a1dbae93b0405b5dc8e93b0405b3dc6e93b0402edcb6e93b04047db76e93b040577db5e93b04046f865e93b04066f76db83a04066d75db83a04066b65db83a04066974db83a04066764db83a04046db76c93b040461865c93b040478864c93b0402b5b6ca53a0402b3b6c953a0402b1b6ca43a04046176ba93a04043f76ba43a04046b622874953b04046a5fd864953b0406645fe876943b04042d5f9865943b04062da5db82a04062b74db82a0405a674db62a04027e75d632a04027c75c632a04027a75a632a04027874a632a0406325ec876942b0403fb5e7865942b04062e5e8876932b0403f65e6875932b0403f55e1865932b04042b5e2874932b04042a5bd864932b0403ea854932b0404685b9869432a040421649432a040422648532a0405fc768432a0403e4758432a0403e3658432a04062c932cb1b04062a932ca1b040438862c91b040626a32c91b040624932c51b040622932c41b040620932ba1b0405fe432ba1b0405fc932b91b0405fa832b91b0405f8532b91b0405f6432b91b0405f4932b51b0405f2932b41b0405f0832a91b0405ee532a91b0405ec432a91b0403fa))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4077bbafb98a0406faecfa98a0406f8ebfa98a0406f9dcae98b0407736f7dceb98a040771daeb98a04076fcaeb98a0406ee6f1dcea98a0406eccbea98a040773edfb97a040771dcfb97a04076feafb97a040766edfa97a0406e5dcecb7a0406e3dceba7a0407606e1dcea97a0406ee6bfdceb87a0406ecdaeb87a0407686bbdcea87a0406e877fcadb87a04073eedfb96a04073cdcfb96a040733edfa96a040731d7fa96a04072cdcfb86a0406addceba6a0406abdcec96a0407306a9dceb96a04072ed7eb96a0407256a5dcea96a040723d7ea96a04072156fb7ea96a0406fc67fdceb86a0406fadaeb86a0406f8d7eb86a0406f6a7eb86a040725677dcea86a040723d7ea86a040721c7ea86a0406ff53fb7ea86a0406ec735cadb86a0406ea733c7db86a0406e8731a7db86a0407626fc987ca6b0406eea7cb96a0406e2a7cb86a0406f1531b7ca86a04062bedbf95b0404ecdbfc95a04063ddcaec5b04063bdcbea5b040639dc8ea5b040637dcbe95b040635dcae95b0405fddbae95b040631dc8e95b0405f9edbf94b0404badbaf94b0404f9b76ec4b040629dcbe94b040627dcae94b0405efdbae94b040623dc8e94b040621dc7e94b0404edb76e94b0404e1865e94b0405fbdc9e54b0404f66a9986e54b0406bdc7db84a0406bbc6db84a0406b9a6db84a0406b776db84a0406b5 (cond (Nat.blt j 8) 0x10ed0ca8538059394d7b6a10e4173e528431a049e88fba50c42414f5528310a0432a0ca01eda83190406eb0ca54280432950e0176ca54a046008653104fbfb6a14e410e01832a14a014ab5e807421080404f2062a5cc0f5ac008543504453940fd89a02f13f432a15201da8e95b0406bf008643105ba01d90c2012c010c80412fae1082411b52c32a10a010b4013a04f43298ca013b83a217600a653104029950c1061f1c8c18746e2076320807a54c824123a076432807950c824157d1acda8e54b042ac32a10e01015d8029948c10ca5208040329950101ba9acd9549b48d7697a52c14785c06284b800fdcb405eb5fa03f721a0176773c0feda78043f7292010fdca58044b1b8dab19f40194c84146326522d3ed46972e12812c032a10410d25ae5e0202a10ca01000294c901a5c842a0697210e81eb8421906e13a4ec105421080569806a02226b73aa16826c4e700567f2216b623943753e0fa5208047a5fe94a0568803a50d41019b0eb4ef59ec7f5ac90cc029509010a5432804294842015af01cafb6ff2ac101cffb73eeac1017ab6ffb2a8101cef72fb2ac10179b6ebfa6c101c87b6ff26c10178b6ebf26c101ccfb73ee6c101befb6fea6c101cbf72bb26c101bdf6ebb26c101caf72fae6c101ca772bae6c101c9f72faa6c101c97b73e62c101dffb3ee628101df72bee6281 0x12217b276c1210fc0f13354bd0f20f501bc5dc9bbc1d9be43ac1877062c83b05b83bc7d855470ac0ca5408042a03f6952010ab629542c1d9c329952017f83371f556735c012a85a002a148014af6307f6015ec699cc87d003f69d0172521ba01bdbc8e2f51c1d0183c1f1063e1ea1d8831d8ca0163132c4b4d76e93b0486760f152d52b0c764280431d08201269d76e94b042b16d4833a07601b91d95bb1b881a4807f0a038d2ef17f72b1ed0fda758047a02f41869062902f8580b7c3f71d60162a3251e923523f0c7520804031d91015b00ee4a733566e0642108041c0399d6a10a81015b419247e57ab0aa00532010589bb694824106b00da85504056973a0a36e16b707407500a85220402a150814d3e0be94c050ca6508043f699601da6e93b0598893bf2ca01accbd93d003f6e9416e06baa65b93b043fae9a01296a0185d72a12810754328051a5ed06548210a041d484201eda821905d72a0a81018fd8ddeba8e93b0402b22fc65a843a055d8a00ac1ab5ebde84d0085203058a3b6994e41eda82090403f6990174ca82a043f594a01749b9399499d9c015080814c89c195406648fda8e94b0503c067c6ec6a40767bd0fda528041c86a83f729e0117f06d7a47767380ca652804680036994410fdc74804181d3294a8137b69502411fa06d77b005420004021950413e46bb6a15241)) (cond (Nat.blt j 10) 0x7ae504241143214ca0176c853a04c950428113102ea14c24164186aeb9310904db0150c4201eb943190406e2ea52109043e8801cf0182e7e906091ce84d818e2063f44dc6e46fc1d88420100862110420fa3a3297f96cd1c418280aa39da82acb01f9802950d410608019777aa0f9eb852090403aa1541ea5420907a95086415ea0764208043c4e89d3214a814b501ef9fe43c4de97d56c9ffc60002ea15411c1e42c15d83b4072e5be7af75cb04a018b4063bc4a46ac6c5b56f3710e95af5a71c18347bb7a67a2a54b93b048d196ea4e810feba58041a9189ceea16e4ec10a207407f07e0a1eba82190407285b8122062b818e91231a536b5a11ab5a92078ddbc18694f34e31c32e10e0165cb84a057f83f7196010782a475cb84a043190ca010624bc22a6dd3241d5a10e86d04b1ccc1ec07220fc062a018e30fd0c03f729011bc768343016c0d32b4b32713755f001bfd6bc3e418a5063803e85f0d895e0689680c32a56015ab41d04a049836a10a011dd22558bfe9dae4ec14341ae72deba84390473715ec01bed6ac03ae11410f40628018bb0f517d33d57b1cc954ec4a0488dbc3b019776ba5e2ea84219041b9d7210a815c7fd0a76b43b04be06a10baea3a52c16e4016940194c9812ff3374b7dafe98a055884843ec1dc39406f25a26f00ec061e018b30ed060cc1dc24b1079 (cond (Nat.blt j 11) 0x4699bbd6e86c06a00372a04100a6513041a2b062a418e76773e20095435041d90c6011a87ddec6ac1fd1ca546942c1eb9510907fa5442410ba954806a2e552811ef7a001bb45fc3906a407b2060883842c8adc6b01938065cc6b48bc8d53f531a500a5425046983294860106880186e061a04e018782b713e5b756b5210ef22b29a4791220df8139c185dea94309051d07075011dc1bc50c1d11cd1f41baa12e4ec1008550428172f065168064011a519c59c1c018c8550c281eb943090407a77f76375ae6e11357a51a1064b419681a222422a063a0d0984be7b70c3e130693b23b0061d45d12d01901b4185190063670ec4ebc18741734b306306c6118c0177eba854907aea106410ae133160528410a051b51854061c0465a943a044134144d44d8601e802bc280a95df85e81926065845ec7f488c18e10b4073067c018aa061f0183e060e04a0a9c4a82fc18c1981951950f54ecf0e9130664061b8014c80813aa3104b67af283c08145c42aba50c82411310084322044c44cbaea0c641016c19cfae10c64116976cb84a0400754318044a43a41f003a1531a65b94b0439575560002a50d412485007e277216c063e0193316d1204bf52d5791ef1f5ea8520904182525e852a196ea5281ea94109046ea853090616ea4e81061d7aa4c424137737aa50c641017e85187137017e6a16e52c1 0x41cc7946f1446dba5e93b059c8006281ac41822247f019a80678c7f4a950b7faa50e4100b6531055fc02594c41fea9539044b43f8c8ceb41a8306c0af06d00cb65004be83e4006391a069c550a4c6c14623407fa1290fa2ff7f81f40668019bb1f527727d060801a43fa95201067068e018ff0638418a6061c44b1d2027391018295305c1a6e4604382c2fc501aa01a3f0639801d8c9010bd7b17b93fe1e601cd95fc9c4343d435202f10854c2c10018751af66d1640eb1651b516c0ba16876ca82a043ac07f20639018732f7060061a8be45f0494187f068c5fc07b01978066cc7b49bc2e5dd18bd2dd2ac9b4d0608832e95201106b188826364381af66a1721610e91620018b8068bc1d9086010bd636386c02bc39807ee67e67b2f51787ec1e8065d019af1e926b064bc1a35062f06edce1a985f9d3294e810074326046a98c432990a010931ba0716ed346f556007e8734061b403ae154167b3f0a64b53b046d84e6ea3a56c101f999d91fd2adda0183e2ed170060e8780196c0669c7849a54953f42d8183818fb44068b418ee062d06cc4ad9f06d02c192e94e813280b40cb6428046898a40060dc18ab068897d02e19901e10a9094c42810b0019c4186e068806c001d90d016e21ad310c9442c1ea951090407bd66d2e20f0060d4186a067f069c6dc1963065f86e08e818fe57c53e2fc)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5af6a0ee46c164c831a050ac0064cc1aaa6e4feb93190578d2c432e5520107b06f0018686f8262067b81a292632e500feb9505ddcba819a8066f81aae064d418f0063b81c48d1ec4dd8db83fb29e011ed1f02e100cb742047d48061d45081aa4063c88d040018b41f277e0fd571feb9419044a548006f206aa48bc1ac29044fb0ac0018616f106aa08b8192f7ab063908ec19e7068888f11a08bdbece93ae3e56c148cd5601eadd848c42b00064b819e400ecba1055d003fae9411c1a7b063a4194025884417bd5204f4fea921907faa4c64107974ba92a0592ea4e811f507467c01b95b981a7d060064b8377063d0e7142c40060d5b91b948bc19bb067d88c0ae0183322e16413533a70f7652b0381a7c00b653404193c064b01922062ec32994e01748805e01aac77d1e328186318288cc090d8e82b40150c401001a70064dc18befea540905cc0dac7fd93214e8101af8182e22856556d063f01a751fb778062c4199b8019b4067bc8a4ac41f02e950e013e0593981a01b43e0d99932d4e813290fdc6480406ba060a8187a13912a224066c019eb2252ad44473a2a50c1a711f7063e1dd06e85060a06ba8ea5b042981e06dc1a68062d81b526006b8060a018a9137128222066b819e92232ab3c03faa5417372a200feba404cac7c018241e11f15a7154f4183600eba8107aea14e41 (cond (Nat.blt j 14) 0x59dcaf98b05c8cb9c1874061a819a827337aa3e4ec1dcfebaa0772ffaac1233062a4076a06bb8b89ec818f91f242d4bb47f0c74328057c373fade816eb0cba758046ec18fe3720dca658069b2e12810a64318059b429d90a016f82bc061a4183f065f7ae3e4ec100375c843a0407a72b72221ac003fb1d6010c75308047b31dba52c175a843a05d6a0ca817a1060fdcc09e0ac9932e0e816ed0dc642804006299cd418a22a0068b019e70699ca84c8c1c8181ed9f0a776c62d4b1625feb943905167035514c80694a8c8b0ed019a706594ad0abd6813a0a9576f446410de8685972e0e8165c832a054b0027b2a52270018a173127b0689c1a6227c06998826b066dc217d3681c4b48a47b53907b9bc00063c18eda9c8b92acbf5972a128165cb94a057dc3c997210e813ee17efe94319041aec065e03bc0061ec9d41a21068f09d80372a101066c01a3f37736f361173126222001879273067fc1a3a2742fc066e8032ea0010678418a80629003b6a101061fd6b9c07712807b0cb6528045c8dccdac5bc0063d818f3061d49bc19fb068d89c0bc81dffae54e415fb22f39e90bdc19b506acc197a065a8193c063b801950d813a21fa3782ee1a62478c20628c187f5aa601e01d82fc0061c89b019f8068cc9b4bbccebaf98b045a0ce08c819d5c1fb52e9932a0e81feb9109041d904201 0x697610a810018ec063881a200a501f941937064e41af200ecba3059b59ad98c3e54d43f83fb5d6010d76328045bd0c5ddccec18e8062f82ea0ca01075001ba2067c03439015c95c019ef0da7528050dc0065e89060941a78081dc731e9819ed570001b60064c01ae966b66766307200cba8705b0ba6548042e9946010ba652805d6f35e956b42b3fb47d0f02f70f216576d331062f818b42bd06c001974065c1edc03a5d14100e96450403b2e001064a01b8306417213a4ec1201b68010c6e9fa5ac10630660089019e056376fdcbfe9b0773fa5e8176cb93a04193c01eb01b65063d802ea4cc1065063fd3907066ec19756d4f9b99ad81881ada06f01ea818fe2275253284654e353d06995dcdcecbe419a556f2217e8062e9fc1f8bae3e52c126eb8ea94a0401d4c90177875cb43a041a87101802592ed57c193501092e9fa1ac1599018d98c9900ba8400402e9d4011463f40080670feba78047e818ff62655d6ea4e81ea8f94b043fadd6013ef01dec1afb14181f52e63cdcfe98a05ce4d9dd8cdb5dac1a2d158e5ad48a75b93b042064a0884de93a92b98812063e41e407e006be03fb196016d2981a2a00dcb84054a4182e3e772a13a4ec12b460600ca83305dbde06b066b9ca4bb41870213289063d08f007737bb6326ae2b1dba4ec13e36029d8ca012b03f0c64e93b043729d601)) (cond (Nat.blt j 16) 0x41878068d42982c82a40060e41bbd2bc774066ac1e8ad96d01ed7f8de2992e4ec11be7ed3b1064d81cced803fb2d4107b0018360d76428041d8ac96c11e91f83fc1cdad8ee9ad1932e4e810ee373ba7f94b0418710018320737650740669854b10e43fd4ab0da754805da80369d4812ad5ab064d81960064b01934064c81accd4dbc1b019b00eaba8f93b04a8ced01b81b51e00060b819f80be0ec7697e33a706480192c064c01a43537433066f42884062a19c40060b419a1432066f01bc54a60bd1018ff064ac192f0a76218054d4281db2cca81062959b8042f066e4206ee5cd5d94888197c065f81b3906b7bb3a33ac280060a41bb8764065f41a8a996916d81ac19be0da75080529d9bc2e86feb94090402e50d413e15f9064a1db2a528176637eba9421904193800182306ec9cb8190a815f81941be82a9dae52c13bf0bc1ff6a9521001821426066c01896b818d1e90a01a73066d02c59b19e8512b7ea1237e0fe94219041d210ae46c14ba6a076cb43a04196a597ed85e35c07fd06e843b699601725749e55dd6a5e06f8403b2e4c13e876cb94a041bbee508641060f402e4c8c1932b10b04fc96f02990ca01feb32090418b30fea658069b721281942cb1b07213acec1842cb1b0610f2c6c1a6ec94a069b7252810fec868047f403fb254137cfe931090419360feda5807613a4ec1 (cond (Nat.blt j 17) 0x57bc1b31061841bd8841bf8060e7b2508641b84c93b055b558c3f2dd60132d00ba752076bf2de8106e068900061b82bcbad7a5e842c019e206780b0d806bc019bc066c06a81837069098cc2c8fb0182d0e00f507506cf419fd00186d0ae2ea5e80af0819af060d81a01aef1a9066ec19bf5ca0678418b5062b43914c8182c1260bf067f01d00061b09775067802b4ba579d7e5dfc2b81bf0141b27435ebfe98a07fae50a41060e418292685696f1124069068851d44942062c818a806994388062e0743e1125001868141bf777377f066e819bc06ddc2a4b9578dfe51b5c067dc196e0603ea2fa4e146f06ae819fb0f86b376cb83a0598372e4424116806d06a062a8150c82010019b80a61974d2f538d5503d9df4ef5fe5fdd00da74280434ac38284182a3e86e200fba950419760018610a3066d43513800329d4813d2e507793b97f52ea4b72ef30285dcc3c90ad12bd5bb06bed0a41829060bc607c6bf0f637f07e062a0187e4af3a20e400183f066c419b30a02bc5ba7720a1241ae1066b419a117b0c18284be0f115bb83d42fc3912cbabfa62817fd3bc0b50a200183d068b819af066c41f8ae96e01fc1a270fb0a7643804f7777f1370181abe1780a03b53ba064e80060ec19f8066ec69c1bbf0cba658043d01ecadd6d5db41ae04af4654252bd067c52ccab8ba0ddca8c2063d8187a 0x1062a45d58ac372dd6010760e4069e81836bfb1e81ecbf98b04006388491fad20630093205043b0489a9987f833e63c07406df818ae0bc66e7f6061c81ca607197b2e10e41b84ca3b041bb2e10c64100fecb407fb24c241061fc0324c4c1066ec190c4201066a10f0db003728d41cb842190419feca94219056d91b81a3527b0ea842804ca7abf26281daec98a043842e69bae5281a6db94a046f10fc1871067f83a83ac3b00062c4807181fb03c8cb98b03cc1901b6e061f82b01862063e418ef0678418f306ab10cd6b04a72e3e52c100cb845050bdf063a41802b81b21069904fdbe9ca92d830e7a5dc94a058ac19722c0562edfcb7a05db6d0e81068e00062a83acc9d8943b1d06d9c18770a5060ec1b2c067e08063c818ea066e818ec06a955bd0b16972e3a52c1b8ec94a044b43fb2de01602981af9068f1bc9c8b6bb2de81fec9109042f6e0b246c16210018a3067c5eb0390c817f8395606d80187007e0709d9a02b834213fb56857412833f536bfade810a1068dc006285ea8190c82010ab0e1665067b9edcbf57ec389306cf4186d07b3ef0a75328058b1ec9ed01c23060f8197d00fe98404cc0a0fec988064fb24a8100c93210403250841fec320907fb108641b84ec3b055f94c15a03f0ccc8dafe87a041d41a2b0018757ac0b7065ccc9c80b67a8060d32ffa628177d07f6392f1))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10fecba8041a30b4ca32a06e9f24ec163f0dba758047952eb29fa1ac10019310610e417306bec1ae61e11ef061b19d818e60ac4aa068dc1a2f06daf2e3a4ec1011ec59d6a18912b80064b9e0e1170143b69d6015a606bdc6f47ac1868063892981a33067fc1a29068b41b6712263267200cb83505a0a1068901ab976db32a04016c0bd06f9c18f716b060ec183f072b9c070f50061944063b41a2a752dd28c1c2c64db93a0418be0ed64280400649c1924072ac5a01838641c3a34186206fec369cca010da6328042e01bb606ee0e89a8059d928372e96011a400ba65006e9b24ec178372d96010dba65805686d9324ec14a200dca85041b341b0062cf29fe4ec1476067e4006a881ca013d060b4e070bc36995201060d819b300a875104036a15010da5208051e04e82ac1bb50639402e99501ba5c94b042ffb7f2ea810da64280418a946d067e819f006cbb2e3e4ec1004d02941baf062fc1ba33666370a3380063c42901ba406f801aa013236e66c060881826133071d41ca07fa0610fc417a97917881a7e1300f606ef880fed65807b6be62c1edfc98a053ac1be2062c418bd06a8c03250d4176ca93a069db252c176e17d0018ea071b9fcda0f5256ece983bd6f44a43590ca0106007c06df01bb8069e04a8d999904ac1ba6062d83901b7a7fa7fed6eb94a075bae12811f1ebfc98a0418a5 (cond (Nat.blt j 20) 0x1073e40065d81b67065cc6dcfcdbc44a41c290a648032e10c11daf04912a5ce89cc4e835d90e01066d019b25ed63b0ec06f1650c6c98ec8f94b043b5e5f40600760612254fa062001972065bc1b630a21253841214a61375eb06606d1b33ef6ed737066e2e32a5281066bc3881d3e0ba062881f5fd028de06bacf91fca8f94b053cc02c6c018a40689c6c41934301a6f0f3064a00148400106fa83074f539deac18a90629c3e01b380ea7548056e00065b03fc1c291ae064bc03f2e54173407b1ac3e86e6062801920063f88a44dd7904f1f129106a5e062a81dd2a81ae5066b72bf26281ba7c94b053b1700196806c946a4187d1aa064b43b050648443e56e3d7ec96a056c0032591410f0066a1cac00751a6061e869c1ce906d8019ad4a461710192a064a00324c8c1069903a02c418fd071dc1c3806a135061fc6892f418f91300715b3a64ec3b042bc5c00065881c81b3d066a92855503d41bf5071986901bff064bc1bf31a3061cc18750739925bb0713f01331321a11a0061ec54bb063dc1b7822c064062d7ecb6a0402e9948107e12906d071cf6bfb1a813bd1f0063f80064ec193e06e06ce419a647d450381b45f56dc4bc5f16b45fceeda975fb21a815a6601b6f073943c01bf017f0698c1a3b068e41a3306ddc3720ca016750db42180403ae0cc12fb23e4ec100ea837043fb2d201 0x468c1da4070b41bf2072009542104db4e99af437254a017fc0690019f20729c1b38601b6c5a945d8c1a3036c52f1ddb41c3006ab05189069f01969061bcffd0a087ff001bbf067c41ce2067c1507299706cf403258d416a74d69dd848bcda94b42a88b8036dd48144cb01c2d06aa436a14e0100ca85504c204842ea50e010c1a760658c18693f9422ca9410905fe000043203041d78070841be6ca5420904d84de802a551817f01400ec943804032a50c17ef3e506f84dd99ca9510904dfc077d0d84328043d763b2528101090e06f9de90006ebc19be6754f200ca847041cb50ba6328041c7300ca9330403b2a44151585b35396a1724ec1b85c93b042ea14a01074bc3067cc672a00db750047d47d0e01de82e90ca01070b81c20060952d84c290f246c10019af72d06b8819ee75ba43a0596e90e810075326041bb7474065800066b81b6e075941bec4eb069a01ba1b85c94b052ac1d3c06ea93b0c98cfe550c82417b5ec9510906a32552810019a91bf2ca5cc1c1b75dbb0ec16ef6a54344e506f981ba530c84006de12ef2a3a52c1ca8e54b04753008b81c80fa819e506eb5da80074cc1ba14e3067c0006cf803e61141406e3b2be62c1ec9f94b04193906400fe943075fb29a817bf6e567b42a06ef01b7b08bdc07a6fec9519069b254e817660f7532910b0400819760740025f1002)) (cond (Nat.blt j 22) 0x4006ea42a81cf206edc1981cfa0a906ef40210c9011f1a84c93b05d89681ee01801c79070f81c27070958072ec80095327044067fffa5482412179850610ba8538058069c81c7c001a3d070841cf25e82737ae4a247d5e457a071ec36a15201ca8e95b055e40070ac0254c8c17f2071dc1bfb5640a2001c295777af06eb0b6e9101c6e3ba4763723e4067bc010c808106ad41bf9532a90b041fc1c74561001a3577e7ac0739019ea1c1ca90dcb6480418a1346c01deb071c8eb55c41aee06cf81a3eb62c91b0437214e015607b3ec8f95b043fb5d2010f401e9803a54d416bf73b07394da192ea0e812d92e94a81065d487f952a910a0469c0068a81bfb06fb81c62072801ce106dc01c01ba44a77bd0065421054d11bad9724ec165ba83a041bd6c83f2d920100ca835042ea152010678c18737311992e8ca815aa7f017f001a220ad072e5c8d585dac1cb1064f4192d65ba84a053901c291216f875ba84a05ecc4888f81c2613c070d9d9419b523f5790e406c981afe06bf0ba03972a3a4ec10e75a6001bef06ef81cb506d901b7806da81c300dc8428042ea10a011ab53030b19f85edcfc14ec1c76071a01c28130070d81dab76dc94a053e6a17252c1064061ad3f01abef94310906e0f246c14fc0019f7068d5dc9dc01c3506a3715340c1aa1065b8187442442dec94109041823001de2 (cond (Nat.blt j 23) 0x1197fc1841c2754182e1e71c19ac20ec5cba8c93b041c2c5f11ea2bd6247ad289847b88b06cde95eac4c81d22072f835d886011e2063f0a65a832a041e6e288b0c06ed8e56234006abc4e01c7b6dc070b403260d415fa701c224018291e2ba8c94b0419a6cbae98b04ea801950c41501c2506df401908481257a4788ad55b57f1e96e9b252c12381e52231aa77c7a27a0129073e41cb51ba063d01b6165a432a075bb292812230d7520806e9324ec1a42c91b05d6e90a81004b5006fd81aea7d5b54d4cf559c032e99c1068cad97252c1072a00069fc1e36072f56f0706b9c1c7a141e2e071f10c41aed0f43f8ba8c54b06e32552810629836a10e010f21e9001a7b070ec1e325b8072e41b35071b8fd55e41b25067c83bf2ea15241063dd29c2b52c079c18a70a5001a790064326056dc0150c80107898019508c1001a20065b01934064a8fb81c72001c65070941bba0ba00dcba5041be7074881bed074a81d280764122224ddd01c96c81cab070e41c377ea29a0ba45700fcba5041a3177f1d5f41ac1b3f2a14e4100cb765072a3e4ec106b06c0dcb748041b6a068ac1a2557c74ba32a040069b01e23072a96a41b26069d81ff2a3e56c1001c38069a9f8403254d4107a073cd88193724e813a21224ad0fed648041c7d601ca54e4d6ec95a0419fb06dc1d3594a81573001e3106ab06b41c3f 0x5ae01caa2e7322001cf9076c43dc1ab1074c81dab6ef1fa0fa0caa41d2c3d0ea94219041a624fa001daf0bb06cb01d36061cc5881cf32c9c018bd4ec075c81d64074c97ebb2e0c6415fa5fb01100dcba1041dac0f206ab01d2d068802e01b29074cc187022913f076a80372a0c1775071801c666f326e0ecb658041ca20f3347073b86062e139c4c81d6d074fc1d2d329065914a10c2815f4fe94309049b5ec03e84f97d6a50c4241431a90b045fc1b6b00186906cb81b347ad17e13f068d418f5001cec06cd49f18b08941cff7e07e600984210610aa46c1074ec7f01a32064d972e7267fa942190610b246c16b0d6ec84a040072e01c395fb06de512763cc95ef8016f072dd8c81d01c3a073071915457e819ef067ac183d2756c1f85341cfe101cfc4681e8069f76bb2da810729c7c84b992a14e81005ac1cb4070071852381c41c375f7272067a18281ca7072a4183a07bba8c95b041b2c1af0dba748041a76182e8032e99411a00dba648042c192a0ca8106f901ab75ec7ff007432404006af01ab9079cc1cfa5f906dd81be674a853a057a5180016506db019f5067941d50c2017b02f70c01950801069b41b706314c1bbe3a00019e0073b4a8c6e45dc0072884fc18c1c34064070a988896018313b41ea2831ee628135bb252812641e67ae00182f06f913001ab313c071fdf141801c31))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1075421805addf071901c62070e86a436a0ca01379062b8ded1e4df1eb0fccfc404b177b6f90dc654805972e4e81001b39063c01f2006bb83881cad12623964ba92a051c94e402a4854106ca01c3b076b41cfd72c778665066997ecac44a002a440c1062d7fb284241b82ca1b04006ccc18ea06ba02f1f077a819ba00cba93041bb0069edaf41ca60ff00dca95041af0125060f8193412f075ac19762226aa63f069b01da7073dc19a05f51f106fd4488ab818b0001adc0779c3cc1b64075b818ab17a0d2c97881c24075f018e3070b81c34060f54b8182f066dc1bae230065d596e8ca81001cff069681de50f106d881d6c062a45e04ac1ae5075981a39655072881ba6069bc19b5199882ea10e010d4b8182c074d59b06e96dc1abe06db41c3d06dac19227a45f27e83a73a800dc752056ecda8f89decec00073f18fc1b712818f066a6e8075dc1d3933262d943ba1b040071f44981ae0075841a340ec06cf41d670629002ea148107a805c81b705eb2a10ae86c1843ba1b0612ea4e815361446f86e212984cb93a0418f7931ba0b0418b6064e81d6f00a4ff062bc1939075b8052275ba94a05ffc1d6416b2ec064c4cf9d854940072e81cfe068a97881c73074d402e610410cb842805fd1233b0c1d25062c02141aee7fc43763c01cf5bfdae4ba01cab323001cfa403ed3f15cc372476a (cond (Nat.blt j 26) 0x16bc853a90b0419fb5ab075c56d07c819abfc9410904007cac1d7947a6bb4f506f901bee066941d7706bac4800075b01db16af06a9018f232a4fd16e076b4182c0b152700a854504197f074f01db81e36a5001b790b40a5122064c018f0081a2006b89c9019c1ced16606ce01d3b16c1e2060a81938525065f8006de01b77074e048470064321041934064b81b2c542c828c1e2c0a47f8077fd0119d41ab206a8801950dc16ef00b5430041c73071e418ac57358006dc4192b06aac1b29075c41d38093e5a881c66071e13b56e4006dc81b73079e41d3b7ea074e4192a06ad019660fc00b6431041a6f07cdc18e9214801b6307ca41db04ac74ba93a05abbe54c824100db64404032dd00100db7400599c4f908def3aa3e56c1001d337e2074c5ca1eb1d32e4e8113b00dc74204006da018ff07cbc3c418bf06bf460a3074077f41d5fa5ef41e7f072f04d514a2dca9219041b3806cd81c6b73c6e06752e106a89cb81dbd074b48ac4e018e60c1d291b0b8ca95a04192506de00854a10b058a01c24440073f81f81bc1df80707e4077e81deb126160701b77141ebb0768418be501af8069e818fa07ca80250840140356000a9415041b3207195ae99bc1a7c076dc1d27066c1895e88c132070841c23063801934386071dc0073ec1b60063dc1a7706bd43a4026150411c1df006a801932101a7a 0x5c8c1e24076b01e750dc8548041d2900cb93305cc0d0dcba6804372e9e01181939064aceac1bec720cb8e95b04ab06c76bb21a812a41b100da74204bb29d2e4ec106dcd58dbb0006ef4999be801d90c011640da7438041c2d56da7b954a072e544241001bb8076a41d7806edc1d2c6b6201f67076d41d7a2216e3531067841f6f6f5077d83cca18192f0649402d90d0113f00c9513041c26568071fadb29528100dca550400748c1d276fd06ef41be5dcaf95b041b418fd06be419b7001de90dc9328045dd50649c0075bc1da00dcb628041d220e93856ac075c01f3d076ac7ddae41dec527066dd8aea468106bd002a5444106706be41bbe0648c4d01bf406ff01da7b8ca54a04006ea8a079bc1d392aa073f920680e544707d841de85246e7071901d7d85ba94a072e150241cb8541906e17292c10688d6cc1c2a5bc941a40b0419b2001d750bf0b0078e42c418256af063fd7a47b4ae01b75072a01da87796362fe06cec1dbc06abd6942f81bea0b8325065a55e24ca842c1077f41def076f41c636a5b83ca1b042cda980075841d72079981d302a1073d497c2f02b41e360ae060881e3807073006ffc1aea72c07106d8018ae1c667f070ac1af81a10dab018fc17b1ea2b56ff066901da5061801dbb852a90b047c49c41dfa0669cbe819650720b4067958c8006dfc1f36077dc1dbd4f9)) (cond (Nat.blt j 28) 0x1076a8e17b078d08941985b470dba62804196a65dc93a058aa0c68123206db001b4401e66075b0194565db93a0436ec06ee01e2f0ed6528047fc183706006fd4866b076901aab00ac06c41d690620db932804c07988197fb94c93b05db6e528100dcb9104cd41ea3075d51ec19a875db93a04bfc773f1b910606a941d7ecbaf98b053fd1d7eba6a041bb30dddc1b37001bee06fb0183e060b83b5d52012f506cd41bb1775014d59801e31076fc1bb006cd9dd002a5071881c60070e01df54e12aa16e069f41d78075d1df4aac006fe45074f41d6d7680065323041c2c07ee01faf077adcd49b01c41c8cb01a7562562e068972e50424107b0db943805e8c0076d41de606fd41d39075a5bcc1db707e901df223e72007eb01e3356e7320739c19fe408141e85f41c675a70dc954805cfc95109046ac36e54e0177f001de22792be148e9bf01e2f06fd41c3b065a06a41bfb0708c1874182b07069d01d6b0c1ba66ff135086d04dc1ea8131006984bddcc1d2c001e252e82f1240076fc1dae27725bb01f7d077ac1d62076c08ddbe559c19f707380032e1541078ac1bf107e901d3128b31106590ed81bf7061c32e3e56c164db53a04bdc3b6992010eda748069b6d4e81065c5bd81b7d077f8b84babb7f2da81001be6076dc1da626f06f8db901f750778c1d3a076a08bdbc54fc19ef072e01f7d (cond (Nat.blt j 29) 0x107cfc1dff06bcc1b337f500ca83007eea50e414600ca9428051a41d690689032a4ca015eefba9309048001e3b076d01db206ba5fb41dbe301d7007a90906894406bb41b2d06bdee32a4e81b8ca53a041d6c075c019fb07a981eb4773074f13079b0007c981f20075b44ac1de1076b47e7f2a50e410758819650ba94280419fc2979d0864c2c1fca930904007c841efb101d68126079f01dac06b841db6076a9f941d70075bae3290e81ca8f43b041af1075e00341da906af81db30769df881efe0819ce601e7d0a0a81ca77f2066e8f078e84cc1c7d2ef2f006b881d77001e3d07a801e2f076a01abd076c81da67e12c1ffe07ae19d01bed069cca0098321042ea4ca01079dbf2a4c64100a9313041da006ed41b79072c02e64c7282c1008631105cf01d8c4201078ec1feeb85ca3b05d84006fe019fe2ec06dd01d6d001b690679c1bf7067f4bac1b73075b00070cc1e3f077811c819e6060c019a40708800788c1d7c06ac41da67819ed3662a6078d8b7e50cf85d9819f7771079f81931734fa94319040078bc1d7a06abc97e3076901e620c19231650679c19e30a05b2078e059d8c40070bc1dbc46e3a4065d00581e6c1c19217e176d06ff54006e4ae01e6b066a0d841eaf076ac5f0f52d1a1081bbe6f24a7066d13d544f432c07098ef10065a8192049db01b66065c1e99f06f8801b8 0x1132001eb5009643104007ad9fe4007b8c2a000738d8f40072fccd0007385cf80072f59940072fc9a00072f80190c8c1001efe008651104007aac0218c4c1001efa0a1001ef96ee00988d810069c419c1e30076f01b41b3b078d0187507e941e65076d81db83ea4b109fd428634bd4b5101b37060a03d48a8007a981a70076dd2c01db53e93c1981e2f076edfa41a2c275076fc1ef307594377806f801eed2d8c42a108601008fccf81a81b38078c4187207e8a9d7252c1a75b94b07b7f29e81141b31a8cb93a05d72e52815760dc7528040337078803ad0ec7ec19a35743402370769c19b0076b41dab076c41ee5061a81faf079bc5c4a905c81b2c077fc2dce80ee4021509c1076883901d7e0ed6548041ef565db32a040332331233330069898078841866076b4db01d7907eac1f253cd0768c03e50d4136e23833716a56e76a832a05fdcedc39d88601c84f93b0403b69d012a676ec84a043b5d4a01075d9d77212816217621e206ea97e03729920116400fca6507197e4ec10089c1e3b068d8c0778403f2a541077d0183d00fca85041838068b01ee5075b41e7d0dc85280480a09ddd81bef06e8f217e52c10054210058fbe5084241fb9430907f250c2410cb942804b981af3076a00068901ebd068a01d637b05f30748d8e41b7c5ea07aa41d215ed007f0182f075d8cd4706bd41dee))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x17e806efc1f500a2d81b2d0dc6538041fef074a1ef850dc94380403250d0106583ee5042416a11b6070bc00c1b260eb7e306ee88c65072c2c1064e41e201b707bc06d800c2001eba07af01b2507e9c1fe8078d01c27001b640f406cf04e41ff507ed42938072c81e7d072d0cc41fad77107f9c2f44071b8ebc4de50f2c2c1064d41dfc1a707bb32e50c2410040a1d41f351f73ef064dc1efa1330709d6b40430626010bd99c032f06588032e4e000cb52cc032c63300cad9fc032a1a00109ee9f25ac10109419f80109019f901092e9fa56c1010855d804210e6010817f403fca7b953a0403faa7b943a0403fb0608c03fa75a642a0403f70e900fdd8d003f6cba75290403f2062d403f10fda7480403ef17e00fb86ac03ed0fda7280403eb0eda7280403e94fe001d3f43b001d3e57d001d3d7e500f94369c860100f8c369d0201001d380d63208040074d81873001ea500fdb930403bc7ba00eec03729d8100283b00da86604007afc02e9d9c100ed802e9d94100283000db65204007ab003a59541001eaa00c96550403ad166001ee03be001eb300b76470403aa00a76470403a800a76450403a700a75470403a500a7545040079f8021d50c1001eb5008754104007ad1fc8007afc03260c41001cf062e001ebe662001e76008653304007af9fe0007ae002610c4100dc8029d0d81001ce7 (cond (Nat.blt j 32) 0x419a107dd83729d2011c29b20a1cc28390e6953cb0b054cb2c2c1078a40372550164dc53a06a32e56814ef33b076ac0075d87b01bbc06eb01ba4060cc182b7a4070a86001d31079a01c75341baf06a0720a3e0287607fc40150c881062d828312029b50a6cc1fff3818296e62ba070a01c20721068c05d050688019a41ee75dc94a047a650f2c6c1931cb0b04182103ee50c641fb9310905ff80062143065941d29071b41a828bb07dec1b7f06de41bb35fb08192b5f35f4065f419e33f207de400690a3bc18440054324041963075fdad16996dfee4c8241067d8197a4e23a201e17f071b41f660660a3b029b5078c037210e01401e2b078947071a01d245f8141fe46ba0dc6528041d77062ac1dea32e5281ba8f94b041f3e065a401260610a2c81f72301e270c1c645ea7740ae06fb90e097756eb3ae54c82410040a5d820ac07ef850160c3fc18a5075c41fe8078a01fbb07cd14c81dfa241dfe531069d41e220ed43407ecc1df407ff9976d0e811ba3601f90070c1f22076ac1f32078801a87947f4007c841f31181be80094323041e2407edc29a70758d0c40150c8c176d1e733f223fc9320907254c82411e8065980078801fb3381b310f60a37ee06f84707ed50b5da802550c41081f2b07beccec7fc7947981964001c37078a9afa5472c2c1fb951090437254e01065900201b2b0f0 0x1073801fb906de88d41e34067a1d2a0ca81077f4ea40601fad0720af1f0072f81fb70a7c02877124079b4f84984282c06ec09b50841e67078f42804d01abe26fedfc96a054c41ded065985e4237d2cddc9dc0079ac282a581fab0703bf06eb81e6126c079944c87b81cbc0f23775630bb01507de81bc7b41cbb00fcb930490a1ccef41bac0798c4c020f03755610b9002a81b480a1c8ef048028ac4c1f7806eaf2e54c24100db954041fa6079982825266078d89a01a3f0ed6538075bee56810fd6428041de4064f45c01e3d1e6072d01fad374a74b53b04db49b40068e83e4c07dc428c1dae081de206f9019a6077e81d682271a5001a2307ee41a390f82c1f7006506f9c28818be525100250c9c1077e32e508641522229065a400a2ac03fae4c11c1f6c06106f8c1f81bbb06edc3ae4ca010a0c4183d070f32e4c4241101d2f76fb94a055b32e50c641001962061841da87b2060d0283b074b800819b31c007f0a494e074b0b9c28390a6c01ca2077081da22e8077a01bb806ec0183f060ddec01c3654064d074ac29af064fc1b770a2c429c1ca10761b7072941f7e07e0a49029b70a1e0283e0ebfb95309041e333e7078a575ec6e9076d0192d1600c1f79063fc19a4ba8f95b040520203363015241d270a6ac193b06dcc28340a2b428c1d39079c01c7d0721b3072841f7a068a419e1174)) (cond (Nat.blt j 34) 0x5f6b21224740a4b94ec297f0fa36153dc65e93b040205d91a86c05f802950c810768c283e06ae41e690a0f018bd1790cba64804ee402e99081073f41a2d463078ed1bc0104b400c1fb400207efc0229080073d82a9c64217817213212c064d0ecc1c260f1075f01e380a6901931577018141d651c58c40708c6074de9ee4ca81064bc4b836994a010ee13f015081d6211806c0a6070a038c1e34078c19a0ac09e43e06b81930065ec1d780789028a50140759d70a50709c3895fc19f90a5b8293907fe42078cd99c9989ac79019ab0769d59019e55650788404c1dec06a07ebc2903841c2206fe89a018a1281ca0075d01981a40221073bc1fe80692a90ed07ef828c1c250e00a6c4c1ac066a57ac18fc0a7dcb247067dc606cf7fb5d92415b20084320043074b41e2b46e06fdff250c641061f56b81c7c2c00652a5381e7c07ee81fc2f07f41ceb07f908e86ec187c0709c00a1c48dc1bf8078a0026326107fc48d82afb7f25e8100307b5e3066841841fa6074a72e4c824126006fd0286d002d868818f220ed8b7c1fa407906fed763b07206fac1c75061d801c1de0079d5e07e8c1fb30780b51f6073901d68101df4758ac01d90901061d01c7323267f24c4241067a86535536007cc1ce107ee82fc40b27be066d4196a06fcc1d770a08021b4149d81dff435006078883681faf1f2 (cond (Nat.blt j 35) 0x5d36a0a811ea0ae46c107e94006a06d060dc1fb00a3f01ef20a2c42a751a91fe0a2cde0a7dc7070d5956507ba019fc079cc19ec4231ff74a652a041867da6e95b05cf9fb41b254ad74da62a05d36e4e81a62b91b041f7f0029b80a7c41831073841e650a9bc68c28f61fa46007c814b4c061a8d0ca954804206a881a727e60018828b10a59c4f42a6d1a10a3d02830066b43a6b954a0445e2067cc1afc1c006000b951304186d077f81aa2350e007832e54e01a6b953a05c885c8186b06bdee3a5528101a6c2a3d0a2ac1827072dc1fa00a9945e428ec3829791a12f11ef066f01e63250d8bc8d07bd948ed50c8241060fc2939069f1ed6ea544241ed9510904036e558142f0e90ca9538040372d4c10698ea32d528107efc04828bc0a4dc4b428e407ae828790a8f45c41bfd66f07ac019e45b3060b05fc1b3306bb41afb060b9edc197d07aa1faddc373fada81dcfe96a06d93a4ec10798800a8c4287f7fb072ac2a3916d0a3810a8b993dc18347aa060f00406986905f85884f46e0a4720076422041bf5076ac286606ba440a8dc28be16b07ad01eae07aa819be0a1cc19b0b8ec95a05ec01e647bb2ab0a5d429303271260cba74804290499ccc0306d06886076a028610a18c5901f2307c945e91b84d82a62077f850a5d4193d3bd0648168c4a41af20a6c01d4c42010a2063eb6bf26281 0x106bb419f929dd01f7c1a106e42c11819f506da18ea106811e2002ab61ea0a4f41e76064b08f41fa9075f01935074b0a064a41b3e06af05bdfc800aa0aad47a4293c079d4192b23c07ea01d7b064d01d2b2419280a6bc6941dbf22b07cc828f10a1f81927067f81ae9067d4677007de3fa50424162e17a52c1581b630cba6280436994e01063d800a4dc1e344a322607cb428ec7ec0cb9438045a01f3606cb6e17e52c10028c2882aad1e10a4d01e6d0648c8d01fa0075cc192c0748fb650424122207ca429a106cc01aae06b90036e51811647e752700dcb4306506e82c1a85cb4b041f690a1ac283b06ab2ea50424165ca94a0400a4b01f220aa946e41b82a7d0a3ac1867067f88e01fe0073dcbe818512c89d1d87b41f36563062062805062a440a0e018d80818a86c1aa90a098007c00eb95205fd1fd9cf81828001d7207d8c187b0c1aa87f30028e5073cc292807bf828bd7028380c286a069cdff41f6206a9e546e82c17f1001d01b75073c4297f2be101a2a46d5419fa7f062a851a041f61851b90b0400a691a3c18a27c187f0a0fc1aa0001cc292207be028b70a9ec6bc1c3b56b07bb81a2206dc440ba64280508027ad06cc01b2806be8de1fd0186d7ff0a18dde400609dabc1cbd67d001b41c028ff0a9e06b019ff5680a2d81e76369067bd0982861222061ac19f32e44b2)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x10a59836a14a0132c066a1aa428bf0a29c1af850d9c00ec0ef0ee0abdc9c029a80a5f8293527e22b0aca41f740a4cd726e0a183724c824100cb932041f2107c8c1d2d074bc03214d01065cc0372e54100ecb95041eea075a01d640a2bdafdaa32e1486410a9b55b420aba429370ca5275fa069e4c52b072c41af1101f680a2e05388667069a01eef009981eb03c19663630039839c2a6b0a2b01f6c0a4ac2ae70a4d48069dc1caf00b9535041f653a5232d8ec95a0428b05f000ca8570549b294c824174d852a041a6107ba02969660062fc7bafc95a04286c001f795a60638c1fa10a4b12d8de7fb1442413a6063b41bb70a2b8287606b9d5b818ec001f630a4881ca6061a41f61ca9320904fa400a4a82abc07d855802069b01ca46f607cecdad1b0007dd16852c418e9001f3f0a3f8e90e94e9819340a68419380a2a41ff506b884064b02871561002dc2e4296807cf828fd0ab847d49a040a8dc2a260a880cd8e8ce915f8e941da7064dd8f81960074dd633400dc941046e003729141367463002d8296507cec28fa0aaf87c8995a23407ec41e7e076901934064f41d3410287b0a1acde7b2e1524157a3300ecba78058e46d000b00aaec988296207eb81da1064e81d311ef079ec193107ce028f723100b8545041de40a6d06a8e064b45060f81daa0a28c6064b0297f5360688c0194c581 (cond (Nat.blt j 38) 0x14e0004c04cc1941cff6b80a8b8dedad53c01e7f0a3e046f10aadc1afd241f394bf3f60a6e92f91d1af2db2a528107fa4012f12e1315c1ebd063079f428f6cbec98a05bb82ab407d882a2b0600a2841f64075a81afa781f3600ca93005ba05102afa26376c6b1073c41ea906cdc28fe6c36b80829ac001f30069908d418216ba0759076b9067c9ba00073e41fe04eb4f2001eb806bd81f3218306cd028b9001e0ee88a01a3c2bb12f069841f2d0049c1e766e80aab81eb606bd01f306a8073d86068ef2e990e414f212d07ef01d3f06ae72ea10e41340127073cc197637e066f41c7726f0a6801ab76a907ca41fba4e4068f49d9d7590a816317b5004884941eb106bbc1f2b07a841e716e30a8801cf12aa066f5158de5ed003fb5d010a3f87066acafd175da82a041a3907c9429ee081fb64e14e8001a36071a9d76a12811a16bb064d84ac1db1436c943109072ea0c641069d0013276ec94a05db6a128107ebc1931074b800f80a380d0799dae42a7f0accc29e20a69029320a4c0186a672068b0ea850a1b01d3518a24aa9db6a0a81066c1db6e4e8106c841ef30a3a2a16e4ac1154b81a2d003dd584ee800f30f6201e626b427b0a19c1d30065f4ac44066b01afe0a39419aebaec98a072ea0864152a36807bf14d81a730a60173e20a2a82824003bc3c01f240a7b403724d810c1e3d6af276 0x10a8b81da77710a7d028b80c1efd4a526d4214fd434073b4283eb6ca32a041e26005b028be0a39829fa0a10a38028e40a2f020a4d1ac429a45b90794fc3fe6e606a800074e819bd06cf428e50a7e428b17ba07ae0286f2f3073a080adb829f70a68c193b06892d97a4ec1065801e650a4f81a250d291294283807884465cb32a0428b10a8a4016b07084187b063e04e0016707ad0bbc29bf06ba192a14a81b85e93b041ba433c07080b280073848bc28aa0a2f81ee3069ec98c227b528074a49b01e3f0a4e01aa106ee42967060b1eb82832077ec0082a79070b81a6027b005948b41ee1069e4984b8c2aac0a2f029f02829bc32a4b7329078f428300a4d819fd091e8931fd001610ae9828bb0a7be0c6e42c1077dc8ac1a770a9941a21072f428a6da8e93b041aa70ca8318041b2406df41874843b90b041bf8065e4369886010a7f29b2cca81520061a8022506e7428a2065c829fa075cc013c22407ae01a702382ba072d82aa30a2cc29e72620dfad288c81d72cca810a0981def004e81bf406fe8186aa85e94b04182c468069cc28e8004e01a81d240a8cc2aa30a9c82938142a7f00dcb97041b42aa63a206b46f7fc94cb93a05ae11b47889ab5bb24e8107ac41f376607e41b5074a41a69069ac7f4013406607481e8028f9681ee007ac040828ab1fc0a2a429bf069a0cf48c01b3a3e4)) (cond (Nat.blt j 40) 0x1742fccc82bbe0a9e02a262391b1068d01afb063ad3941a6906af8287807d8c1bb706eee10ae42c1832b90b04192607fb41fbb069841ea30a5f04881a630c1a2d843b91b041b6d06bbc2ed2fc1aff063fc01a6431b90b041981e383f1066f419c1a6c00d4570b9075cc2838072cc533706af41fa90a882d97a52c1081c3c2324be0c1f3c077d001a50a0f829f1075c42834069b4186e0a0b8193265cb43a045c48c001a30b5075bc2834072bc283c0a7bc28320a0e82061b4186c07f941930270001bf80829a2006841c69081f37077bdfd4186d2b54e7070ec1830006801c6875cb93a0418644e52b3060b81c39005f84202a730b00a9e419c03b2e5c13e52b7d6eb93a05bf8017917b07bdc2b41d6707eb403724cc107ec018cad1e9ccb8282d00d643405977252815356fa005d0293c07bcc70a90758df8dbf0242642706aa09d09ccc9c1aab06ab428300a0a01f790a78dd8029f017b569524005d81ef2181f220640a4ec1b6007df029fd07de82a01d6207b802814890e429ef141bb207de01c68b6ca84a041aab722325007542604207e91fec1b7073f061a01bba07ed8017372007de429fa6e600dcba605bdc2aa80a5c8293706d841cf607281cf41d324f7076a02829077a93901f2c005c428c1d3d7bd2f60a3a028b42390a38828e00a39828be0a7f02a2c10293662b37a0a79828b6 (cond (Nat.blt j 41) 0x10a7c0ac01fe5071941b3c06bb85c801bc0aab418f8001f25061f818b34f30acc13c801ba06a0ec07c901f6606e901fe00600640aaf1d5040818611818f6062c82b2f0abe818f50a6e9fe01a2306da801b91b606907d941ba307efdf0630eb07694182507cd5306bb4307484186852f07fec2abb069dc2a2520ad42aae22007c8c28ba07fa4182b082a380a6e4bb81ab40abe41c332f9070ac1ab307ccc18b606fd429b5069e01d2b2f8073e4ab01a73062c1fd000a8902aad0aae81ba207ef82a3f0a2e41ca006884df41ab87f506da028bf2bb071e10bc69dfc818b507ac10b029a92ab06bc9fcc694a980183a41da30608c1f33441aeb2b369d06106707d8c1ba107dfc28b21fe33c069fc4364077b41de906de81b670aa882a36068f8182f0799c1be5067cc1d2707abc29a80c1fe7060a41c01ce306a8c2a2c2c18aa537feb43090401b5060f01878063c401b40c1901f6006df81b7c69e0e607bf81b7dfeb8439041fe30658018ab061d98a1484007cb8c06b998702ab406207cf81b7c07ee01c280a6c8308d89307da01be007fd01de61000709c297007cb4b06b9576c1841f3d06dec38c1d7d7fd1f837606b9cdd41fb306eec4064b01823006c01c260a6c019f9073e1fb4183f071a804fc060881ea72b10a68019e4006ac8518072e832d0ca01071941c630a5b01f297ba0aabc28a8 0x13b60f20a29ea132cec17fe0789c1a36061b02abc0aab9498292006d92a0f2c6c1b943109041b64007ac7b9320282c0a68c1e3207e8029a90a0d02828070b82826070e01e360a5841bb806db41f7a3a00aad42a25071f18c13dc68051829b9118901eae06c8c02e440c1a82cb1b0428fb007ad01428230a0a429a0078bc1f7d0a69828310a4f81b6a37d070d4282506ed41f770a8881c7962d4f474ca93a0772bee6c10a6d01aec37c076c4186307fd6a172cec1264077e02869007947901ff91b80f936c07ccc1dce0aab829fe0a7f019361429ac101b6637947b4770f107ff403724c417a40af322075c82830548320a0429f85fb421069f5df829b40a5f0282943c06fb40083d8286b2c2a6d0c2be407fa81fec069cd1857fc1ffa0ad0081e0282be50a7f01cab1c3d4286a0a9b00150c8410a7dc2be207207ed0d9c6cc2bf80ab90807fc81d850a2b41f7806fc019e107ae829b3069e844f9064801e2c0c1b610076426041fe707fa41a682300a7d17dc1fc1e82801c7942a73813806bc801bd1e0365069e029f70aa9c1dba1f806bb81fc1afa7375f606bc41af5434173622172004364071d41d611ac078076d4ac829f206bd41c6707f9c1fe106bc01b3e1740030a7cc1c82be00a7dc1ca60dc7548042a660aef4cfc3e0d893d419367d3d13ccdb41c731aa07ad41af30760a6b81fbf))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x10b0c42a7f068e47ac7d81a340a3c86e46e01a22068f429ec0a2ab72bfa6c11f600a9536050d4008b3f3004073d40282aa50090aaa00202aa90070ab980182af30060aab00202ab10080789401c1e260060789c0141e28004078a400c1ee60023ad0180800621fa0a5c0283b0a0d41e61079b428370a6c81c7d07ebc1fb9070f429ee0a6e02863402823064e0537b0aff42a6b23106a901e77102c250aab0ce420a7a151d7d828b66e31e2068817cc6a801f958283a0a6c430b090ce018770a4ac2aab0a5bcf0a088437a0aff08c01aa3079d82a6a0a0d81c3c632278a85cb1b04287c3b10778c2ae85f40a2d07806e401f77d40a0d01c3a098c028380a6bc18740a098283237f0d34829a3007d9e3130a0cc1c390a0dc29ae079ac1fbb0a0c428210aa8859c24429e417a184a80747e120a0d829ad078f01faa0a6cc283e077901a670a0c01c782c1ffe064cc1ffc0718829f80a0c828340a5ad932a4e8177d65ca93a04186332a2a206e981ca407fe028ab062941b2c75db94a0428801f43828320a6a45881de007dc0707fe8186e0a080bac282e0a0b01c36065c01c2608182106ca0186f0c29230af8418a3776072882a71060c428fd078a81f6e5e011df4bd95f81876007c0d0a0b41c330a0c428ac0a2a17a4a8001ef5cc0a0a81c3c5380a0c029a7160076f81f6e0a0b01c32061b01ffe (cond (Nat.blt j 44) 0x1fa9310907f28c4241073c83f5d4a010d2a55e4fc82b260abf2a54c4241665078d0006e060063079dc2ae00a9f81e750abd01fe706af41b7f5ed076cc1bbe7fe001b42bc1a8199a0c1fe4078c91ada8c1af10abe41ef00a0f0ae4207d882933065c53856e419f3281c78001941b02b81a5c081fe3641e316a20abe0283b2b83ee46a06bc01eef3f633b0a8e82a240d1bc2841c752ee068ec1a7e07f941b7c06df400ad7d8079d02b6a33a66106fe02af70b1a01ab1418bc2963281aea24306adc6102a234aea4c42410acd01ee9002adb74189e581bf6202c660a0b8f918fc2af562d338381ab8062cc1f3e071c82a37069e807418430a8d82a20ba84309047981a7d07b881aeb002a1b7c198292c065aa10ee82c10688c1a7b071c01ae90cb9328041ee75b001006fc021c1eee0acb406d60b0fc28270a4e8f079ac3062b01a7bba94319041c6c0a7e418b607fc169800a206050d079a41f79075391ccb8419a307cd418b5075addb2e928107fc87a43b91b0403d107f592281bea0b0e828224360a4d4ee18cc2ae96210a4eccb1db2a128107994014c4001005410004306aa418a407cbc1c630a49080a8a01a6f1ac069ac1d655ba0ca432804044d5b707b941abc069baa5084241ba94309041a660a7b81c610a3f10ce50ee82c100d48b07650f9428ea2f92e706ae01dfd07aac2ae017f66a 0x40250c841366079f01e7a4eb46a142cb00ace42afe0095423049d01ab2082a7426926d23706aec8d000b10a92ab0af3640c2afc079e91881f280a2b82bbc5ee0f146c172a06288186b1ee0029caa42842b41e780acec293107ca828ac0a1d07e81b2a0a9c42a6156e0f106c1727061a4791cbc00c2a610020a9d000a40ab0a90a37c2a6d282cea06cbc1f261c286e497a4414286c4b90ccf90ca842c1079c429b84e257743f002881fc80b3a01b2d07c9050a1b179d000ca9120402a504410a1a1b0a9a41eb0142ca407ff9088183c570943ca1b042af80a6d01f655bf002941e01dca881ec1f4407da99182a672cce030b289be50819d028707675b10abde14a842c106fd829b25710028028c1c302ef079a028726b90acbc007807b0a25830a990507aacd5bf5e007fc420a5f0286d07ce41f250abd01b267644a03fb0b1f4007327e0a1101eaa540372e9012d6f56f81fef12c07eec2a6253e4fa66f7625ac0abca16a4ca81003801f41f81dc1d81c01f120adec0372a1c10a8bc2a3f36c06fc01d60075982cb63623300043103041b2007996e3250e8107bd81ef20acc42b276f400c941504032504c100c95110429b6061a802a14d011b51ad0ab88006b06f0764a9282a38079fc02a50c4107f88207be01efa06be42ae747353e0b1c0fb000b607406706e4a707eb480a8d803f728c14a8)) (cond (Nat.blt j 46) 0x11424ed071f01b730a190286207dc818aa06eecce0c3fa2ef67857c00ba0c0ee0642eb102bed0afe42ceb07fd41ff34690a19c18a906ee8fe423372cbb99dd5ec00e60e207dc01f7206dc42b3f06c8debfb250c241003ac3a0390381f0afd8df82c6c0619840b3a119828640c1f6e07dc01b6f1f906c84ecf2a50c24106d841e370aad81ce300390399d0e97cb98737c0619020a181afc2b7507fc0ba82be80afd0cc8310193206fdd3f053e15750738819b96720aad47c8600385c0e878b9460af9c2bf34e6071d41b6c0a0f41f6b331ca93109043ee4ca01063f53e403fae5c1428571072f819b566e0aac47bbb24c42410172bd2e0642d82d2207ea1007bb01842ce00a0e9ae418780adbf2a50c64176da94a07b6a4c6410c2beb0aefccacee14b55b428ad6691b20a2afb250c641733002d04802f82c8ae132dc0a0d5ad02b6a460061cc2cbb43907b9c1fa30aa8070a83108041c2f00843130402a10d010c19fe065ec1e0193000b9313041b3a0a2841cf70f01e800acce077881bfb2371e7002acd0fa0b72b2067fc2a7a1560a0bc186d077e41ee108286b065e01a2a067ed7a81bfa12c071e000af0b70ab2b10b6302b4454282e6ad0ad8d0e402e0c4c10a1f43b0186b07afc1f7b073064ac02e4c54106cd41cf25e71e30e307dd029e10e6002b42d02c890ab0b3cc1b3807cad194296a (cond (Nat.blt j 47) 0x10f63201212c2ae80e30a7b8ee430a1fc1c3706f8612e4ca812700a0d019b9069b01cf1078b86fc1c6717606ea41ce517a068d49e41dba070ccc9800fd0791241660620fc2fe12107a1090ab98edc2d210aea94881cb107cac1ba807ba42b3407e9dce81842bb04a67ba737075841ba20e11670a7b019a91bf1ba1e0076e55a8187f0dca6280699324ec100bec3e8485f076182ae13b4443062f08d48c820b3f82ba74ff072b81f2806e941ee673407e91cdc1a02bad1528c4dc02fa0fb0f32fd1200f50757850ab882ae02340ec9328048c002e50c410a1a42c7b0b2a41826066a81da53a73b13818b94790a1dc1a3f27c070bc4b48b07ec1fa3071b81944afb2cc4241003d43f03c4bd81c0ebcc0b09c2bfb1c1f7f07df41fa106e810bc2b6e4fa0b3e51dc28e10a1d5ef93d5006ccb25084241062d80250c0c13e24436e50a01a7b942a041e650a7d16972ea4c2410c006a0f1503d880b084ea4cfd0065ec193f5290738840b1dcbdc34c1cfb0ab8820b3cc2b7c0728c1efd07aedca5cb01bab0ae891d800f00f506b0e80ea528073e82ae10b1d8bd82bf44700a1f81b3f06db1bb568488c2ba11e70a8dc00f406a2f10afcd6c99f41b3e5a0003acbb418320c6bc1c35062b81cb300ec93304300286607fe01c7e003c038cbb56b818ed078c5a941c7d003a0ba4d0ef0652ec0afb82bfa3a2 0x10020d1075e000c2b3e0034dd7ea00350da818019447600031670650f5003157ec0082b2f006b857cd06169406016349c2b70a8d01a2c0b5a42bf20aedd50ee42c106dd0c882e8bc0008f4650023ca5ff00216812500294a30ec002e54d010abe020028d754b0ba6463202b0b543109042baf003202ea54e01007082d5fb40201fb700707ee80181fe10050a4e80144f1dc80141e4014c404100413206ef40202be40070aff401cfec0201cc010c404100913300943260401c1efa00607ce40141fb600407fbc00d2c00092d0012b0fb3250691201243be402aed2028a4070f030a1893b02075a01ba906d881fae06d841baf003e84a83fc1a01fc3f4c9c74a53c2aec08d0a1d4aa0ef428a3070ec28614eb139288e01faf071e819c1ba8738076d489c19b6001f83e44a45ac3f83fc19ce3bc1828a2070e81be40abac9d12ac1a700e606ef850a7c428bc067a4306fa88dc1b3ba84b91b041fa5071e01b6527a17e078c45e400f71271690651200fc321302ae90e40679c29ef3ba1028a0070e01be20819ac07ea81bab06cf5a947941c690739c007b1260ff0fe064))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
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
        exists_eq_left, v1674]
      cases h 6 8 10 <;> cases h 6 8 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1675]
      cases h 6 8 10 <;> cases h 6 8 11 <;> decide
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
