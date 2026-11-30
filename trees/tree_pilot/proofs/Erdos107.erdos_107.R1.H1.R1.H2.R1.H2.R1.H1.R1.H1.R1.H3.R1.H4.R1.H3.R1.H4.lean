import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,true)],[(598,false),(854,false)],[(598,false)],[(1400,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4036a1c81003b0036a1c01003a8032a1c01003a038c02ea1c8100334008e0036c0081a400e20bd00ba8700400b400eb9620400b200cb9640400b000cb9620400ae00ba9660400ac00ba96104054032e18c101300cb8610405403e6194101300e9865040440326194100f0a000b98650405002e9d9c101f00e9765040741e802e5d94100800d8761040181f402e1d94100400a8761040000000f042800261d94100600ba7570400a307400b875504008a002801c402e1d4c1001f81dc0261d54101c00d765404068031d950101800b765404058029d950101407b0097652040081a80081b00401dc025d940101f00b874504006200a874404006000a8742040068008754504006d009654504006b0096543040000002f0401d9518100400edc37040000005f0403b70cc100400b9636040000006f0402e58d0101c00965350406802594cc100000027c100b87250401002a1c90100000033c100a8722040000001f040261c9c100c009752704010021d49c10000003fc100875250404402d9494100f100259494100d00000bf04025948c100a00865230402001950981006006532404010019485410000003bc1006521304058030c84c1014009321504048024c84c101000932110403801cc844100c005321304028014c8441008004321504018010c84410040032105040000008f0400c840c1 (cond (Nat.blt j 2) 0x1009ebecc84241009e3acc84241009db2cc84241009d2e8c84241009cbe4c84241009c3a4c84241009bb64c84241009b324c84241009aae4c84241009a260c842410099a5cc842410099258c842410098bd0c842410098390c84241008fb10c84241008f2d0c84241008ea50c84241004e8372e62010078c3faa1e01007843f6a1e01006fc3b6a1e01006f43f2a1e01006ec3b2a1e01006e4372a1e01006ac3fae5a01006a43f6e5a010069c3b6e5a01006943f2e5a010068c3b2e5a0100684372e5a01005d43b5d9601005cc371d9601005c4369d9601006943ea1d2010068c3aa1d2010068436a1d201005fc32a1d201005c432e592010059435d952010058c29d95201003b032e60e01005d436a1ce010059c32e58e01004ec29d94e01005bc2a1d0e01004dc1d950e01005ac3ea1ca01005a436a1ca010059c32a1ca01005942a1d0a010058c2a1cca010058436a1c601004fc2a1d0601004f42a1cc601004941d94c601004e42a1c8601004841d950201004d42a1c8201004cc2a1c42010048003fb7141003f803fb7041003f003b72d41003e803b72941003e003b72541003d803b724c10018003eea541003c803b7214101a00fba850406003aea14101600dba8504050032ea141001b803ae6001001b0036e6001001a8032e60010000000fc100ca9840400f000da8740400ee 0x1009caea19064100c9bfb70c64100c93b724c641009b2ea18c64100ad4cd261d8c641009aaea50c64100cfa5950c64100bebb72486410098aea18864100cdffa54864100cd7ae54864100ccf2e54864100cacc9261d4864100cefb594864100ce7b194864100cdfad94864100cd72d94864100ccc8d2e994864100cc4c9be594864100cbcc93a594864100cb4c8b6594864100cacc832594864100ca49c26194864100bba61d08641009b26190864100be25950864100ce0ad3b70c864100cdbfacc864100cd3f2cc864100ccbb2cc864100cc3fa4c864100cbbb64c864100cb3724c864100cabee4c864100ca3ae4c864100c9b6e4c864100c932e4c864100c887aaea4c864100c80ac261cc864100bf87a2e98c864100bf0aea594c864100beae50c864100be2590c864100bda550c864100bd1950c8641009bbfb72c241009b3fb724241009abb72e424100a8c9d32e1d42410099bfb71024100993b72502410098bfb70c24100983b72cc241008fbb724c241006a32ea4c2410069aea50c241009ea5950c24100a8c9e325948241008d3fb704241008cbb72c4241008c3b7244241005eaea504241009ba59504241005daea4c4241009aa594c42410089bb7084241005cae988424100987a5884241009b498a5948424100a8bf8c8424100a83b4c84241009fbf0c84241009f3b0c84241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012f0c87242c1012e8c87102c1011821cae42c1012d8c86e42c100fa6152c42c1011b5886502c1012c0c86502c1011950fa1d64c2c1011d51a994a4c2c1010ea1c64c2c1011999464c2c1011858864c2c101189952442c1011ad18194a442c101280c86442c1010f1964c8281010e9964842810118d498c428100fd3fb72e64100fcbfb729a4100fc3b72a1a4100fbbb729d6410109cfe3fae1d64101094fdbb6e1d6410108cfd3b2e1d64101084fcb72e1d64100ffcfe3fa61d64100f8bfb72d24100f83fb72524100efbb72e524100cb3ee9d524100cabae9d524100ca32e9d524100fc4f8b2e1d524100ed3fb72ce4100ecbfb724e4100ec3b72e4e4100ebbfb720e4100eb3b72d8e4100da3fa614e4100ea3fb710e4100bc2ea190e4100ce4ec2e1d90e4100cef2e150e4100cfbe6150e4100ee4eca61d50e4100efbe5950e4100ef3a5950e4100eeb65950e4100ee325950e4100ca261950e4100dcbfb724a4100dc3b72e4a4100ebcdbbb7254a4100eb7fae54a4100eafb6e54a4100ea7b2e54a4100e9f72e54a4100dfcdc32e1d4a4100ebcd8bb7194a4100eb7b6d94a4100eafb2d94a4100ea4aabee994a4100e9cdf3fa594a4100e94debb2594a4100e8cde372594a4100e849faea194a4100ccbfb72c64100cc3fb72464100cbbb72e464100cb3fb71064100cabb7250641 0x1015ab71b8cac1016d71978cac1016cd6a25978cac1016c6d9770ac1015bae1f4cac1016b6d9724ac1015aae1f0cac1013d6e170cac10169ed970cac1016969970cac10168d5e25970cac101685972cca81015fd9724ca81013954f21dae4ac1011e2a16e4ac10159d4e21d6e4ac1015dd2ea196e4ac1011e29d2e4ac1014ca1d2e4ac1011baa1accac1014f54ba1d6ccac1015b51ba996ccac1015ad2ba196ccac1014a21ee50a81011a29ae50a81012c616e50a810148a1ed90a81014821ed50a810118a9ee4ca81013f21ee4ca810129e16e4ca81014e596e4ca81013da1ed8ca810128616d8ca81013ca1ed4ca81013c21ed0ca81013f53da1d650ac1013ed3d21d64cac1014ad1ca1964cac1013f99524cac10149d3f19650ca81013cdd614ca81013c5d610ca81014e24cb2c6c1014d98cb2c6c1013f594b246c1014c90cb246c1014c0cb2e4681014b8cb24c6810138d2d21d6e46c1012ca1cee46c1010f614ee46c1012ba1cae46c100fbe94ae46c1010de14ae46c1013a594ae46c1013fa4cae46c1013f20cae46c1013e90cae46c1012821ed88681012fd2d194a506c1013d18ca506c1012ed2c194a4c6c10129d2821d6486c1013b8ca50c681012a996508681013a90c9d46c1013a0c9d5068101398c9d4c68101390c9d08681012ad4990c68101380c950c681012f8c872c2c1) (cond (Nat.blt j 6) 0x61f2d968101ae61f299681019f3b73e52c1019eb72fa52c101a92e1fa52c1019db71ba52c101abe1d7252c1016f2a1ae52c1018959f21dae52c1016e2a16e52c101a9d9e21d6e52c1017ea196e52c1019b56e29ee59281019ad9ca1ee59281019c21ee55281016b2a2d95281016c29ed95281019aa1ed95281019fa597f8ec1019f2597f0ec1018e3b73ecec1019e2597ecec1018d3b73e4ec1018fae1fe4ec1019ca597e4ec1018bbb73d0ec1015f2e9fd0ec1017a2617d0ec1018a3723b0ec1019a2597b0ec10189372bacec10188b717acec10198a597acec1017fb72fa4ec1017f3723a4ec1015aae9fa4ec101892e1fa4ec1018e2597a4ec1016b6e1790ec1018d259790ec1018ca59770ec1017eae1f64ec1017e2e1f24ec1015eae1b24ec1014caea310ec1017cae1f10ec1015f6e1710ec10189259710ec1014aaa1ae4ec1015cd7aa1dae4ec10149aa16e4ec1017d579a1d6e4ec10149a996e4ec10159a196e4ec1014929d2e4ec1016fa1d2e4ec1013fa992e4ec1013f6952e4ec101596152e4ec1013d2a1ad0ec1016b56d21ee58e81016ca1ee54e81016c21ed94e81013ca9ee50e81016b21ee50e81013b29ae50e81014b21ae50e81014ce16e50e81016921ed90e81016e195258ec1014a56a21da50ec1016b569a1d650ec10149219650ec1016c195250ec1015e2e1f8cac1 0x100b9832043ccbec3f721e011c2885f832194e0100c8322054b20ca442c1075320804036f3a5537edb910904bd0053743b0fb0e54315694e12690fdc9380401d480010752108056916d19e36e7b0ec12ab019f83fb6e2010fdcb88042a83d90d80776edcfebb040774edcfbab040772edcfb9b040770dcbec9b04076edcaeb9b04076cedcf98b0406f0edfb98a0406eeecfb98a0406ecdcfb98a040764dcae98b0406e8762dceb98a0406e6daeb98a0406e4caeb98a0406e2cadb98a0406e6edfb97a040738dcae97b0406a6dbae87b0406e0734dceb97a0406bedaeb97a040730edcf96b0406e9cb7f96b04067cba7f96b04072fedfb96a040728dcbe96b040726dcae96b040724dc8e96b040722dc7e96b0406bbcb7e96b04066eba7e96b0406b1c87e96b0406af726b87e96b0406fdd8eb96a0406fbc8eb96a0406f9d7eb96a0406f7c7eb96a0406f56a587eb96a0406a36fab87dc6b04063cba7d96b04067f6f6b87d96b04067d87dcb6a04067b87dc96a0406e9c8db96a0406e7a8db96a0406e5a7db96a0406e367387db96a04062cba7c96b04066f6e6b87c96b0406bda8cb96a0406bba7cb96a0406b966987cb96a0406b2dc8e95b040620ba7e95b0406aedcae65b0405fcba7d95b0406e587dc65a0406e387db65a0405f6ba7c95b0406bf6b0b87c95b0406bd6aeb87c65b0406bb))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x40075a7c865a0578c4a4fec2a21f2cca8100372992011ac0e60a50ca8548045dcbec3214860101a850f5ceda8c1d828018d9dc2a42c01cc182306a06206284187f6fd060b525546ff06f72d402b199ccf51ec526f3370fda658058e88c369ba4ec10ff0ca632804067f63dedb9309051c803ae4d41db9e43b04d898b1990c80d9bb6e50e411b3323421930b041d5086013610a8654804329952010cb6548045892e99bb2bf6da810001d4c90133723d5730001d485013a92e906a00186e6ea7fa6704aa007521005bac97b8a75c32b0590774625a85f66323e03be10c880364c8c13274b2db64ec1012bcc8e9ff6da816220fa7208047be9f2cca810018650a752180429d4c6010a7510804ca08b801484081621019881a01bcff1be803f6e90163547b5234f53770bdedb9319048a863042829d4ca013e556b0640cb653804d9804ff0b9229f2d96814b2364013f5d8148db941ec82400606fa0fdc988041991cd7954a403724d41332060c112b22b00614fa73d0b41dd4ae3be0a75208069f2e56810fdca7805afc1d76a3a5ac10ca865804033a33e1363113406315dbc43fb26201743fb2e2013e93003f6e10100ec9350403b2cdc17ae0fec32804c943facca0100c9322041821edb921904a88a80c453a8290447e33033412c0fd832804600dc83704072e6253c7bcefc3f6e0e01 0x43a02e04bd5c1de1e88ca8ee9bd1af99076432804aac1e0bf4be41f01fc3c468c01579868034f857a00ecb9304bb50acc0e50e80ef010e07c8484593fae4c64153928bac3b438c3b00063f18b17a17884805f068038c3fd0a07c15d806fd07d79d5e15b34355af17b203ac38c3e9d4a010e80d8a9d883869ffada815b70018be0be005320204b951eb93209053b92a0f1e857e0a763280405ba7fd060950a96d97805902f85d84e1f8dd91cb036a196010ca6538042803d48d18885d8032195010c853280485f42be2b82bc0f70c75328041a01bcbac456f225326410a07ae5042410032190e01217fc1d50ca010018af4235a1009632104e80ed0187ae4c424156d0763108051e0be831d4820115d7219281381d508201426310a0404e31f742beb9431904000fdcb405b8018e0062f9cf01bc186c0eb07d0c7521805a94182a399fd2d4194e9dbe46c46bd9c43802b432ff663667db9fe3b046804a040ae36000e95f904fc4f43fc321952014c2b0e98ae0cf9aa8321886013a763d18029909410c86428052e47b48590c281eb9430904075ca64a0432990a017a5908424101fd5ac818b0061007521205cbc18b172d060f42f19dc1b91c5dcc1ed3a43254c60100985370402e54d4127e36466800e9835048d403a54d4123c1a200feba4059fc47780790ac0ed12d07b0c8632806a1ba4ec1) (cond (Nat.blt j 10) 0x15611fd2211ff2271e10dc8748043721ca01304a418cff441a84129d2959b432a14a016102b45cdd02150ca014114d4010c1d81cc9da90d850af37418754006390d9c19250cb93280461a30e873e4f206075cc1fd90d07e0880491efeb940907adbe4ec12b021d982acdc1952e4ec10dc854804f00186c6f96374a713b1f51f31fb7a900ca654043f98366feb94190401d0c9812aa0cb9438041d08420163e0ca542804d9428a590c8241f943209050ca442c10cb643807adbe52c1feb9109051c51bf23ad96810dc852804053a77e2360fec87804d1f3080098991e87b8191fe880039d98c5b03f9bcc18ac3e7187847a43b4742beb9f43b07fae4c2417274e342b0ca621807fae50e413e92770e60e700182e5a82f04c9726dcfebaa04032a59015260e606f566006ef723e5ac13782a26e00018e30858836fd018803f81ec87a406217a06c6380058066f55a12bb6b93fddcafe9b05b981e9fe0ed849000e33f90e263b1a516b76175ca93a047983fb1d601004ec1c9bc0fe0372196011730b50736e1004ec201100fecb40403fb2d814e515fa4e063e018b72847651fd12c16f00feb95055902e55d84d439c1b06b1bc03dc2843e05b026ea0b006e6bc00be4bbc3e40063b8192800fdcb204a00953240418f34e07e44fc57e53c4ee56600fcb9304bc4bd4bcd08cdfc8fc8ec03fae5c1468 0x42dde1393fe3fc21bd1ab8c07534e6b400da65407b24c4241dcfe96a076bfa5a81654c93b06a37196817f4006a0369952013646ba6b8a8dcb6a076bfada817f000fc4fcdba5a8dd9c1a836950a01074310805dd454ad061d418650618dcad4c681308cb5e93b07fa4c42410074a500b5422041874060f8372d0a0172b430a06a3fa5681cb4e93b05ba00ecb543906a372d6817e1dafeb5a076bfa5681b54e93b05b8804fb20fb41f0e07e3f5ecb9109072dba52c14ef1ac0018387e2062c514c28b2a3a5ac13213b500a8654045b41cc1d5ac933bc203d002e50d41ecb94190402590c4186cb93a0460a8632807b21906410ed00bd4f843c01c3a50c82410a864380721ba52c1008e41fd9ec7880060a9ed03ec2a2a321968112f1f90feca78043729ca010dca748041967466064a4e90192506309023e36067676c1bd00192c20bacedc43ab3a9742a150a010dca548059fc506277576746b6800e100b864104389df418c1906e019819d2cd2dc37294a01caeb65a04051a5244be1b500197600dcba6041d8194dd0de05b15801875066087b08e01e80065d0ddc73730b716b1ac00753200419321c2d01e02d4dc0507e1761240fd3a0e963209058ca502c10b72302b8dcfeb8a04d0018661e406f57e0018fc2e112c7b9537014e0186d063acdb9fd0192c217e16d95a372ffa6c12b93a55eb)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x54981872063c819636e863a064e0a061e85f1a91ea88ac877600fe9350558d4c469ffb2e4e41069ecb930904032e4d410b60e55b05f87702a30da7108053f4881ffd7ee9f1886812204b25602c1ed2d0d00187f1757a3224062dd1cd9f4193c0da75480418e2632064c00372e901061c4446317f0b10d9f43fc1951cb6e93b042fd4b8f060e09f40062cddec18a7061ec5c403ae4cc1464121062f9df94c01f0372d520152543d061941a3a0743b700b654005ad80372d9010dc654807197a4ec1dafec6a07fb2e4241fecb9190590ae46c10fa7ff5bbecbf93b04372cca01001a2a3d5f019af3344d0f10f9be08a9ca0ba9f50180185cb86f8b99c99fa956ee0f07725bb2fe5ac1210dd38c1b43d9f841881c1ccc2d01b0600dcb54041e037150a01060df153a4ec1dafec5a040b54c93b041a53bc1a018bb00b88372dd201066c818ad061c42f9d2e4ca8174b532a04b8dccc1976bfb2281a7dcb5a04f0019a13261366ea1fc6f66fa72012d0c785aa8fe96a04186700197f6f8a7fe96a05becbfcc8db9c7e4989313312a56becb931904ff803b2e5416e77b70065435042f1cf8372d96010aa23400ecb65072ffa5a81062843e9cca016e618029d0d01a7dc65a04ff83f69d201060ff6bf2e2810019ed53b0683616eb2ad0dcb72804025484c1ecb9219054f0fc8fd0197b3623f64a2 0x52dc18a70018f038ff07981ae42752f1161064e93b018b61e4420236065901ae6065881a72062b16882d9cd1a90372e12012f4402dc1d3b2d8c241ecb643904187d573579421630b041a8032e4cc126b63f5ab42900b6542050909ac1938063d81caa3725a81417520a07727f8ec10a8410804186484b521a072d78cac1006e41ab7268229064dcb93b2e50241758c96915b818a2cb9e43b0406fe06a674065c819018b4286a0032a19c1062fc6d41ab3264225064ccb801abb130064a4fbd2ed4fc18a51ea19c772e7b0ec1cb93209048f0186123d52157d23e0b80680b9062a76bf2da81069cb9fe3b053bc183901be018ba1b006ab88fc880192e2bb06ac0192c56613c061a88ec1802d8019ef418b91af23e12a0648dde579d78c1f83c11ecfa52d4ad026f75b90b50ea23a16613b1e401ef018b85e607d47a2b327266c00dcb8405ddc5fd785dbddc418331ad23c128064841a39065a5b07f06b0ea0c18f50720075430041dc05bf0ec3e53eb3f30e50681e0001a70062d01a7706aa0299dd1db96f829c2a194e0132f0ea0af0dcb738041b8f89bc1d2d94e814a900b65320418ee063e8372d4e015253ed5e7ecb5419057a9ced50a817730018ac6e00639018b84a23e47b6141a6f4a406a81db16b1d2194e810bc0743208054ca442c10018ec062a1af018e047e009543107b2e50e41) (cond (Nat.blt j 14) 0x43694c6011a8a5cb43a0407fb2bc06ab80325514116f0a8060f82a14ca0123b7f73fb7f33b186cb94a04032190c143d27fb24424162262400cb913044898cd8d58ec79e172d0e81436ecbf94b043ef6bb2e2812c9290c83b614a0185dc43a0407ed3f1068b9fbc19b5daec98a04cea1b725281a7dc95a043b6196010feda7807b7f2e281cb6f94b07f2e442410ef6270018fa3ea3ee064d9ec8f38182a177065c01aa87e00688df9819a21ef1ba0d0d882b73fa62813201ed16101f90fb06e027ac066807b418f83e87b034c060a05d41aa67be3a662e062806a831784e61ec2be2ff1372e700cf4ea47ac006af1ef0e918b18c1f89fe86a08c08bc5d8150c420113b1e9236ec86319054a08bc03e71b3065ec7a018f33e32a0069c8192f170065a402e5514142e4fa00754340429d50e010c7543804898bd8af80250c8c113613d7ea13b3380a101eccdb5ebdee419c7f0ad0dbd7e418ed7673bd001ab4063e080ea061d1ec9eb98881803ac4bc193c064c01924063915b95e068460da6538053bc3b9cd57dc1b3fa5086410a00a5064d837194e010a2c65e94b04006abc36c19b0063fc18f30e50e65690da742804192a4e67f25fc1294220754ee6200b74b46a671ec86e9eb0186e1e80b8066901d8bddfd9b2ed5f20a112312517f0e21fd1bf0670018f11e706b9c1ae50658c9d8bc825af 0x5aa617724e810cfc818b685cb93a056bc98800b40ed8548061b724e815ac74a863a04197126226401e881b7d006543105dbc1a7100dc98405f80a801a82a190a0173f06aa003725901654cb3b04037195011e906791ff818e206cd81ac1a307b21fb3342e616a5a4642931b04010c8081fec54390403b194011c3724ca0154dc93a07ee4c82410ed542804ff803b595810003258c41931cb0b058cb2c2c12ba1e1863cb1b04033f0a7542805d7724e8166366b01ac0182e2ad4b21c43ac3e475dc94a043b5d4a01006d7ee4c4241fb94319041f40060f0a9d2b0032e50c1065e41835069e0d84ecc1d803fb2d412343b426227c3b66a4065e819faedb9419050dda9c02e5054100b931107fb2cc6410a543280418210fed878041ac3fb696013f7a5dc94a069f619681a5d864a04cca1932cec16ed6ad00643220418bab9431090469dbce18f246c101fdc182b0b9061bc6f019b52ec06af01aed060941a683313a3060a50b59d418e7005432306e50c8241141c11e440fec948041b41b819e423133206300ecb91045dc18631a817a01fc818260b4061a86dc19b017b38b9c1ab7060801a6332c37e7fe06984fa0182442847656206a06b2713611f1c943209046887c47c95a468cb0ec8658048b0ad003b2e10100fec8507b3fae2817cdc403729c813ba1be52c11ef5b6ba1968166463a636)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x400659418f356f2019b17a50a86218061b2cca8186dc42a05fc10870c2c10689dceee530cac101dfcd900324c0c1864dc3b04193d001bbc32f23c6be5320bd62232d423067a007bd060ac186d069f4c10032e458100cb923042959c59bd4bc2e88d0ca81bf34200e706795884006fb1ee90a01a7a1c19fe081bf2064884980068dc18f35bf069e41be03a33f85e310ff818b57270b806be08cfee50424142c2342e423a235864cb1b048d4c880068c01a34066d819a823400f9835048c90a4b840b92cb1b041f59a599d49c2c88b0c881beb3f80bf066f57e40420063b16e0183c4b8064986f5ff9fd97f07b89e179818fa22b2f806bc51888f4ec001d4c8810bd1909418bb1e227828b5d6f41ba077d27c1bd27e065c419b10668dce42a1486016a653c85dc32a04b5c3ac006435fd86e5fe9fe1fc97e07a803725981063d4898bcd2cc1aec0b9edaf98b051256c89c97816f8ea835d4ca012364c3b69520106cbc6ec18b40e6a5dc93a04b0eda748043b69ca0174a532a046c81b7527306698197867ccb6f93b0401af063b1f9818be063910a819e80ed754804506306ca0060d9c18a606ef01a3865dc93a056ac3b595201062e90d8006e99dac182d4a908d9018a36a15a96ab065e4184f90da40778069e8b76a4aa0dc87380418e13e7771069d4182b7e93a71f63f90a922621a8418a7 0x15b106585089d843f81be206bf44f0ad8ba19c4ecc35d50a013ad2ba064e01b7b4b03681ee06691eb81aa0169063a82f83a83ed2a8ecc48c0064fd0801bf07adcb9310906e4f0c6c1063cc1ec39d90a4c2c13afb93c10b0618f706c10678807372ae3fa7392e006fa9cd41af50a647a727101a3f2d6a56941e1bf4fe4db41875061ccef7250842413f74a80e23604858419b6fcb9309045ac5bc5b40070c01c327342ab0a3724732477741c393a32b0008653105cdc1a39068dc1a3362d5e75e34a533d86c943a061b2d0e81060b41a73cb9f43b045a85a21b710e810669c032500c17b67be062067001c2972b47072d281af3479060e7fb650e4100fb94504b00db9410403f6d08100fedb704c91290cca1b24ca8106054ea3ee484241864c93b0560b15c0070881bab722467068b0fe41ba772427b0736f42c8342e09060d0cb8713c47800fb93506e53f0ec1fb943090419e906795a8c4eff2e50e4106988182a0a068db43618860128e803cc006ff01bfa06e95bf80260c9810b100c983104182c32600c94310418316f943e0688cfc01b7e0d75218042a1946013682750095321050b94dc3b041a33290101a390659c1dcd91d6a192810b85250f2c2c1001bf00096213072e50c241cb9210904f00b9425041f002590841021b70ca81771066c4193dedbfc3b061b72ce8186db32a0419b6) (cond (Nat.blt j 18) 0x11377ff4e8004310304fec332650fcee47042c1641a33004bc1c64cb042c1068c40072881b641a306681bed8f96b0419a76dfc5fd419a53f4061a4c84957d583b61ca0100c941305dc4193507510192f06b941a07972e50c6417a66ec432c10b04fc81a2b06a001c7c06cf85f4fbcbf047ec16b06688197a06ef53c8ea81ca700cb915044f01ae100653110419ee0c0065fc197706ee93bce9dfb53a4187b16106c00197e4818607ec130344dc6f81d4c4201943cb1b05b9800649419e90659c1973381be4ed7f96b044ec197a43b070ac8a019be070f1f91e882f43fc4e0bd12d58ca442c17a3200325904100c9415065072c2c100c643504032440c13bb2f2067f2193706c10037250e011301670018fa065c10c42066983a52e80071a41877065bc196706ea92fcddd0c0d1610f907f1fd066cddbcc103d854b9001c68065b8196606ea52f8dd8ec02fc196c5700a86508050b87edeec1b291a34bf1a51c1aad0619c18751419a33ba76d060bca2e7005421207ee5086417d907bfb43209043d1db04f04b03c8006aa418f31f7066b50a8ca0032e4c810ac0a80b7001c630659c7d419ab4282bc7b17b50688c9e46fcb941907f2e4864166716043f6751352ec0ba065adbe4cb80070f8196442506c804fc01950cc15b306585594ae1ec4ec1d8caf4ba8ed59cc3fcb931904417a178001c3b 0x1073c01d2a06e981cb6074a1094d31bd93b858001d4c5014b906df52f54d01ba706bbc1ae706b8418a37e500c95350403258d4167b67d62706ef54e41b255f5062e4406bfccb49a41a61063b6e53242c1b6c943a058fc1af543a03b6be5ac1103698ca0149ca98f01af24370045353fd263edfcbaa041af80020689419ff5ed06ec41afd531012073f02c0f60c06af81a24067f915290542108041b2706ebd4c55e55a41c766374ad7e1067a4197152f06ca43b5d0a01730942cb1b05fb5d3724e81068a9db7252810a7432804fd8029d910164dc93a057983b590a010dca7580419e20e7007073cc1b6f1001950d01071f82901cf06be6e21284a206d993f41ab806ac0186c1233366ae0fc1611f21f4fcb9409058adbdd0981ae1004073c01b6c071f02881cee063e036bc6ea6e04a032f47b4fb1270a853180418ff37b06ad41aad06a9c481eb56ec3e44e818a113d2e11f11310020a0073b01aae067d019ee4f906be14894e91f819621321767e0001cb1066dd1e01a86063d41d5c9424247b707406933142932d06bdc1e40066d91dc50688819ae06940cac19b4069c846e633d066f0dfc01d0c9016bf0ed8748056a819e80f4002067bc1901abb001cac065066c898019f6071d1ff01b6e0054326046b01985e8a5c1af1b94c91b072e504241cb942190419ea064e82f80250c9c16af6ab)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x55e13f4183373906f001d2b06fa92f00074c41d6b06f9c1b9a641b6918a073dc1b31639063f41d694662ef065cc1ca20609cc065ed8d41ac80ccf4dc4fdd952ccac106d893d01ac3f84cd3cdfd0006c072818075a41be55c1b67108281979633073918dc6ec19710c1b292a9060cc193d4f32ab4b706d85fe41abf2d90e41001a81c7e581d6706f8d506d94032a1941147065d98c125bc073c81b2c06089ff1d81cb01b2406bf83618ca013676b71a70a90661b306cf4a9cda01a7f17c062cc5f4006bd01af812a00cb63504fbccd407e8a65cb3b041af500c063066c8361952010a35b52f438d06cf58b418f1074fc1bbb073acd903a995201701b36364101afc06bd98b65c93b05abc9fda941a77074062ae1f70ca8101e5ff7f17af00db93304192e27c7aa074b81a2c06b981aba6f0db9fc3b07b67f0ec1a8ed96a041b6b06cad9ffabf6da8177801810306ccd88c18e7268074d41bb16ab6a56a1064fc1aed06b941ae17eb7bb7a527533a064a49dc1b6b06cb59f76bb2da817a0016071a818e7565065f56b52fc193d001ca2072841d3206eb95071a490097321040260c8417f653b4a04ed06eb9f9835fe62006cb8329cca01561063e5aa51901af701126e06488406c9836a0ca01091881af906bd5bac398e0018fa666343d4395fe01af4017bc9b5dedbbc19fd06bddfdd1803f59940 0x1069f5a841d74070dc01d48081064c8193c063a018ec069e01d674c1d71075f41c602b527f0feda48041bab77f42e5770709c1cfea7db95a054b15e29f725a812635b86335e02e42ed0dcb82804de803f724c106c941af76e97b5062e418af4335a3b52c91b0403fb25c10628e9f6d96813a300edb65041a6326a35952816f206ff021850f83b7001d762d10a84208041b26427310a04036d4f246c12109d4c681140381d623fe06fdddbd6a01d70601a6963f5b1062ec1d360a82108041cfd2d2dc1a2c36618186c069c81a7c0842108042908420184b532a06936d4a811400075422041bee7703a60db5428041af93a8db5e93b060ad4c681010b4efe1f190e816a7001e4a068f81a385ec0862b8102e819ec0bb061b19c8021d841e01cac241a375ef5a706dcd98c1927068f58fc18a9068d41afb070f01bb706eac1b6d069fdad5da41d81cc369cca014250f93722a83797784276ae06a881a6457937d76c4a942942a42b7a2277278366061f80074e4673f1c1a3b63f076072a81a355ed5a506dc598419250dcb838057a018a606be0db8036a18c12b30b50679c2b099ee4b246c106199aa8187e061e0a999b0c94dcc021cc981269069f4298985dd55d1fbd0881a3f3e07694a44250619d9e49a80071072942068c17a16801b6c63c068d98e018a62ae0f7067c01bcac01b66001d6b083) (cond (Nat.blt j 22) 0x10a5076981b285be5ff5aa075941bd8941ae206b81b981aa9fb25a816b55ed06dbd89c03fb254116a06bc818b4db6e93b0407e20d2881b24070d1698462106ad000a06018ab077ac1ded2f67e17e938bac1a6d10206c8d6e56941d606200c1ab3001de1070e81df2a7dcb6a041ab1001d3007d732071f81bf02f300b865104f8dce41cf41c1def06bfc1ab906adc1ab5064941c373697f30db653804f84181ab19c81c6a23a064e81a6c06d997f81dec722077d2a1b252c1728641a041abeedb6419054a4187d642910b040076071dcbb0ad818ab5af5f022157b074d8ed51f17d91f81ab3063fc1abb6c187d0699c1a6d06d84ebe9d7252c1b5c943a052813f80076b81cdca0025485c1071ccba0ac802e5454100b92150418e9060fc183b061941de10a72108057bd1dc029d0901070f4029d490100a7624041aa906a9c18f5063adc9d69cead6459edab49d1f8c1ab15f02f44c1a630fedba805be8186a06bb818725b450bd5794e936dba52c14f47ed474001a4afc1bb6075f41d7b071801c2a0730769cb06a981aa406a8818f2069c819666aa67a5ec281aec07090cd9780bc1a90ea8fed6a04f8d8fcbe41b09bd7901b33069d41a7b4616f7062ec18eba8d653a05efa12d94e810a83208041c2e063f04722874c91b041b33327410a040074b01bff0a843280418f6001801a81a7b6715e3 0x16b9065941b3f636076f51c51cc46bf6690ed0d864380432a50e0106ab41ba75600019625394be4f4002e1fe476fd06ced4f41d745bd098e01af16b10ccb81d344b6070d5ff59bdbed4e56e19cd2e4cc8af8bc92900075bc2dd2d5fe066fc06ce94f01d73262072816f18c57c01dba57e7fc076e01bf206f99681ef1ee9ac003729c0132c099b5be57e54dd6d91bd9c52dd1b8bc91d8bd5289d952f55801bfb002d5bf1fd81b3853a075c52cc1be47ba6ae00dc87004b808fc36f90fb7b5076d41bef0718d6e5fdc1c275216a95a00e55b56ab6b74b562a1634ef5744a07ff2fc4bb0864328041bf8001d72071b57ac1b35001dec0b1072c8c9cbc5fc86078b81bac078981e240bb07289790196a521062f01db27f6075c56801c7a077f81be406f881be0066801bec6ec0ff7be7b606388c958d1aa1006ac81b68edb9409041e8186b70182b4c1bf506d85eb54e818e7065e50c6e42c14b0061d95fe9f1952814a60a7431805fd800779c2b01cad3222ec06f00feda405fb018c18b6077e1a301d77075d41c72071a03fa9d20109a6c1923061e41875077edc62a071e5e7c1ae706b94192906085794fa5bac76bb06cb4cc97cd8b418bf18807206be41e807ea373062d0bd01a76331245077ac1c64378077f0f901ae606b801ab46766ea06e0fcb848041b73063066942a10c201437520a040))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x5cd53b81cef078f545f229ccc857133725390cc12cd2d0d981dfa060ddaad3d872f64bcfeb921905df93d8506fa81c2a06ff01c34064813bd5e76bad9681060ec369486014b4a5cb92a04066b4f332506cc0183a4b1003a8182f11cb55ac182b65cbc1b6d077b56caa32e5681330071a01ce8092f4ca4cfda901c665ee56e274663622077a92a52852881c24065d12e91ec0073954c400e7060a01b6a27259cb04b9395cb97b0182c077a01c3a62c534073a030999c1c2206fd96cc3e1fb1fa066be0749d8f4bcd489ba92cc00e66232c1d242f200394182606da09c01c72060b93ac182a62a070d81c38074cc95e7071d17a98fc1de85ad77476e0d9953b5888606ca81d23caeb95a053b4bc018316e756e293b800e34ea772070d81ce4530072a07060901b6626e49ca04a9385ca81de406ff81bf206fc01c28063d16bdfa1f9369fa4ec156c6b90748818316382ee5b54fd060853883614ca010c00e04e776f060841b6326b071b418294e6070cc1d2e117881c6f072a58e818233c1bbb06be57f55813a1af5ad41cfe4fb06c95390bb13a4182d56a4ea4ec4eb0618d3bd3b8193dd8eb65a052e436150a0176b002f5c901c6c7fe06d815881d795e263706080182230763d06bd8193c6b66ba28ba46070c18894a9ac96f92f8276c4e47665675654e74e96b40d8cdb813e13b007fd2c1af5 0x1462465067faa32cca81014d12a81d5453300fec6307b1be4ec15c03f2d90100cb63304012e6818697c1f8186f06ec58cdaa01873078bdab81b6b06d9c19b7672075b01cb933a0c54e31bf3334e5fec941905813e0735b306c8001637e9066ac1b3f43ad8ecb6a04012a061ac1bad62f6aa49edcad41cf306295ed5ee5b07a581b6366e072d418735305327bf073b41935075a0cd819b706d841b676a4061bc1b6f064c40215088106c0da842804036195014bfb24c6410a406dd465b0579061cd49d953a4ec143e52e067d8ecb5a05dc6d93a4ec1436071daa32d9281014ad4b54b018a436b36c065b019a0d8ec65a0418803fb1941ec6f94b054b003ad90c100cb6410403fb2dc1e6fcb4a0400f915e88183a06df0a901ce2061d1ea0a06906cc98f41ca47ae074dcc941b366730da85480436a14a010619819745a136252152374d8763b25a81001cf218194183606de17e98b81df85bd060e98e95d92a57d47a0cf13a42675067e01b3273636337d0d19d8c0b4b9063a00076b01cf1060e58e41b774a833b4e85f457514190183527f072f41df75bb077d41bef070bc1c2b0fe2a00649418ff0709c1c23070841823362fecb9490508108cbe5e88186e066f13cc1c3885cb32a055f01861060fd3cd3d12e457f1a5c832a045003c0183106dcd7d49ec1df35b8060d41df17c1d3e071bc1c6d) (cond (Nat.blt j 26) 0x162706dc86a989435a30bf06db21b2a52815fe071940009432204801532a4e8106dcc1c654f362274d863a041b6c00b063ed6d9d7298e8106fb81c6206fc8fdc19b01a206da8306bb8ce18881ae66230d864280405f93ee75ca94a041b6b00e16d1c1bac075b019fa6a57aa3797701a47265b400b9315041b7707ac97b5c9cf88de44bde9cdec2edab418f5069a57a4e8402e440c1070d218b2c6c1a4d862a044fc1bae36506b98d9cdd08b4de41a2637a00207aa8007a88807ae8ab41bea3ee06f881cae007076b002ea4dc1005077a802e5cd01003078f80081e3f00207a881eb306df41b753e77a13e9072fcfa02c0eb86881cf706dcc18b7004fc18a00ae079881e6006f8818a46276786b92ea5e46640701d69c36bf06df01b7a06de019e87a00fec96805db5a9cddd4acf993f99e53c0013d156941b82b4187e06f80ba01d266625e26b7676062881e3e079801c38071e059c1e62065a01c70071b81c6c061b003654d4106185a95eacf914a41bed060e41caf4fc821b90b041a24218ac756e67fc86e93b053cc013906a0a9061e81bbc2e407488187c078e81941874301c34071d058c196a16a065901ea6071b01c68071981a282a61a8060f99f41d7707390d94193fb248641fec940904cf1f9818b2071f178418a6060061d8192407700852120436a086010d8d9fc9ca818f0072a0b 0x5a8c1b676a40a300182c42067073206fb01af6002a82c47c01d6f075b41d6b077bcfd81b21078943fb6620106a76f0a5210804314842016f2068a019e6068c1bc40314c901071a41c61071941a6d070f41c37070d5ecde95dfc182906394fe1fbcd06da401d509810dc7548058b9ddc1d3d060b6a172cec119e910fcfd81824a75d93b0697618a81075e829d5020106db55188428106b818b01ec1f01cae007919943b41b6b076e41d7506abd520842817ea072b2a0b2c6c106474da82a04007907a0a11e0067ec1c397fd3ec0609db91de56e1e9c1d3b066e41c2b070f5b94196900a5324041d3e26326e46200a5434048dc186d06ffc1c630dc742804150c8201068864cac42c1d84eb3b041ca339d9c1d2d7fda84cb3b04b842cb1b06977212813e47720da8648041bf965dc84a05d77212810fed65804dd6ec84a05ee43590ca010d76428041b27006bc2a297610a817693bb006b57c5d32a4e8184ca93a040371d4010d74328075fb212810fed7580400677c6981801d233ac074941da5074d41eec06f941bb1068cc1a2f00b931305af57f0ebdf89db1cf8ec4371d4a015eb7a707e1bb00dc8560577e606e98036a1841073d4037298c172e4001d94c41331078e9e9c3fb5d20174d862a056981be34b32826f8005071b832a4ca010c762600a943504e001ef15a422e0e00719c3001eb2)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1d86ec4b04617d062fb2590c241181bb35a8063ad6a87003b8398b075e01db8694a56060c14ac1d36068a13887074c01d2e778eb9fc3b044dc1965075b41a6d009430306e53b0ec1062e41d50c20106eb968c18e65a5b65ec3b0400e8141db25235100fd4bc074f019ec067a04c818e4ec9f43b041a650758c1a67fec9439050aadb250a81062cdc89c8c00e30e42231d0073f88b53fcc00ed86504182552800e96310403b58dc1073fc19b97a30f606dac1d35068edcc818396fa6fc7a106bcc1af9074fc60748c1a61073f419bd06785bf52c51b818af067fd1d9bf87a9bff6db8cac1068fa12d88681062ec18b74b8077ad2d800bd0be293e464b2074e16db61bb0ec100fec35041cfe073e019e0d86e32b04494dc3fb24c24106bc800b50b91f8073cc1d2d068cdca81a35074c41de10f222f427068dd1b84ec267946606cf4192d06dc41d396a2002dc2e01d2c068d08b81a3607b9c1d3222807dd0be41968074e8207badbd99a8f901b6c0a8002dc2d81d312270659c1d39068dd3d01cff067b4cd41cf1074ac1a3133a06295d761928136106da9acc01f40b507cb45071bd3c12a5a801a31068bddd01f38070c41c2f06a84183506094bd81beb0ef777060a5cb10803fc446a091899d4007cb02d01c6e068c08a81a3267f22406fb0acda84ad8197a091d91c818a22af002ac1b6f3b9 0x4711adf21b8cac13e6075b372ff8ec1004b85081aae076b01daa065d1a8d98001018210759c9d9a96e53f8ec163e075a019fa0018f92dda5da00089a5ac40121129079941d41d7d06a94c077951b8206085a959fc7722201aa70049c99c4a0b062b89077911b41d01d62075f01aa277907c9c18ac077d9bf81aa407689ab841b24bd099f81eb3061a818220c9e09f9ba01d3e066e01aa6062a81daa076e81aa87f4060f1c9dc8c3e01bbc0f0725074a000ff127281cc1d7b06a841aa30798c1b3f099e85076e46062a41aa5766004804989941c81d60075e81aa077707c949062a818ac00dc874046bd2e81aa16ab181d6f0619dffce8db961b28ca81062981a3a076d81d6a064e80123181dbf46806f67867b075fc1aa300506e063c032e50a0173f73e008fc1e6846b00dc87204023d0fe06a06ea0c079991a4187a061c027e07be0758019fe737062c0510000dcb80041868062d01bf4003ec19deedc060074dc00f82390fa06cc81b2a06cb119418760fed848041d6d069cc1d3326207dbc3ed8860106afadbfb4e81078bc1d3500751000419ee06cb1ee0036e108184b651a05cbc1d72069d1cc018e2068c9cc5cc81a72063c018ec078813b53ac07d0077f4206cac606ae400f20ea3c1dbc063981d7c794b5a060d14bc1d3a068b1399966813c067d8196a074d01d7200ec435041a71) (cond (Nat.blt j 30) 0x1081b99dc0116061c40101b1b980145b03d00181e24006063dc01d0073e001d10e100640182d00606506416667900835c8002058c1a3500706a980181ce700708186c0072a600fedb404015d6ee00544010183b003062b00081df5004e41fb8097160138601cf67a36b372b06af1ffc1df2072f01cb806cb018e006281cb1bd9fa19c978d3e5b9818e6063881bfc4666b263877f313fc1abe468730731004ec4dd65c9f84fc1db7076cc1e6706aec1ab930d155edf9c3fb2ea0107bcc1be2062f819b2074f18f01c60076f836a4ca01061726dafec9a05ff81c2007799dd5dec18b4004cc4ec4d12076bc1ab72096b106ad5ab81ded075d5eb01f3a062fc18bd63e62e77a07d993841ab90db84e66d064a5b063f5de7a5084241011138404c44e41dad06ad41ab319ab01deb062edde01ab7076cd8c418bf6ab1c02e4c0c1077d81d3207899dc81d7e07fd1c901d727a93eec86e43b04fb01db506adc206494ef9cd529dcd0007da5dd1ba118bb2190e4143d00c077a13c1af5a99ba018ba004bca2c4ac9c84cc1da706ab41aaf076ac1e3b075b49f1db41d79069b4306ef53e9eec1ee806edc18b30669c1a2f631070d41db3075d5700fec9405bec19667f406fd9fc9dc57ac18aa5e7076f00131129244a88076941aab6a40778ddac1d7706da41aad077bc18b7062cda8d891dc0f992dc1aaf 0x100311053213acec10037c512a0034c1b240042be4eb004501d620042c3fc011d062900118065ac00d70718000c1e3d002079a8008c063ec0)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v598 : CC8.value h 598 = h 2 5 6 := CC8.value_turn h 2 5 6
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v598, v854]
      cases h 2 5 6 <;> cases h 3 5 6 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v598]
      cases h 2 5 6 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
