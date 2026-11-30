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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,true)],[(598,false),(854,false)],[(598,false)],[(1400,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401200eb0a875280400e90a874280400e30a854280400e50a873280400bf0a85328040084980084a000f40bf0a875180400bd0a872180400b70a85218040084a800ed0b80a875080400b20a854080400b00a852080400ae0a851080404003fb714100e00fedc10403003b72d4100a00edcb30402003b7294100600edc950401003b724c100000017c100edc8504050036ea14101200cba850406c03ee600101900db9800405c032e600100400da984040000003f04032a610101e00cb87304070032e1c41001b1a00ba87204008c001a5700ba8700403003ae5881001bc03e61941001b403a61941001ac600b98650403002e9d9c1001b400001bc100b976504007a00d876104007800c87610400761002e1d941001d0000027c100b876304007100a8761040380369d501001880361d481001800321d50101e00c8752040700321d40101a1402a1d5010024405c000033c100a875204006500d965304006300c96530403c0361940100d00c86500402dd009865204025b009865004006500a76500400635c025d948100185500976500407c00003fc10087650040400259514101a00765420403002594d410160076532040000000f04021d89410000003bc110025949410000002fc100965150402c01d94481006006321304010010c84c100000023c10043211040000002f0401d94081 0x7b10c8641009ab2d0c8641009a3e50c86410099ba50c864100993250c8641009883f25d0c8641009803e6590c8641005bffb724241005b7b72e4241004cffb194241004c45a7b7194241004bc8b7fa594241004b48afb6594241004ac8a7f2594241004a489fb25942410049c89772594241004f7fb710241004effb70c241004e7b724c241002ff2590c241004d7b7248241007d87e7e5948241007d07dfa5948241007c87d725948241004b7b70c8241002ce590c8241004a7fb7042410049fb724424100497b7104241002ae590c42410078fa588424100787258842410029659084241007abf8c84241007a3f0c842410079bb0c84241007932cc842410078be4c8424100783a4c84241006fb24c84241006f01ee58c84241006ea50c84241004b83fae5a01004b03f6e5a01004a83b2e5a01004a0372e5a01005803fa9d601004f83f69d601004f03b69d601004e83f29d601004e03729d601005b03fa1d601005a83f61d601005a03b61d601005983721d601005904bc3ea1d601005884b43aa1d6010020b7004fc4a836a1d6010020b6004f049c32a1d6010048c3b6996010048437299601004d43f619601004cc3b619601004c437219601005b4371d960100413000412a0097545040084bc012a0f50a87548040104b8010490025d4d4100212d004903bc2a1d4e01003b42a1d0e01) (cond (Nat.blt j 3) 0x402a7edcb6390402a5edc86390402a3edc7639040361ed8763904033f2edeb8763904033d2ebdb8763904033b2e9cb876390403390a6f9876390403370a4e9876390403350a2c987639040273edcb5390400ee271edc85390400ec2fbfe9853904026dfedc43904026bedc94390402b7cb87439040267edc64390402b0cb864390402edf9864390402ebe9864390402ff06c98764390401e8323f9654390401e6321e9654390401e42ffc965439040237edcb9290402f52a3cb876290402f3060e9876290402f17a61d90a41006e8bd7a5950a41006e0bcf25950a41008affb724641008a7b72e46410089fb72d864100b949cee1d9064100b8d098764190402abe9863190402a9c9863190402bd2a61d8c64100af8b87a594864100af0aff25948641007dfb710864100000007c19874219040229ba64219040178f964219040176e964219040174d964219040172c96421904027298642190401712ac96542190402b3fec32190402b11e2edc32190402afecb32190402adfe932190402abeb932190402a9db932190402a7cb932190402a5cb732190402a3163c9732190402a1cb6321904027f13ef96321904027d13ce96321904027b13ad963219040279138c963219040277232986321904027526687632190400858802721342699653219040270fe4321904026efc4321904026c (cond (Nat.blt j 4) 0x100ffa18ae46c100d9dd4ae46c1011f9ccae46c1011f18cae46c1011e90cae46c1011b11bd94a506c1011d8cd9cca506c1011d0ccd8ca506c1006c21ca4c6c10119119d94a4c6c100c9d90a4c6c1011b0cad8ca4c6c100cf11859650c68100cbd49d9068101198c9d9068100cad49d8c68100ca549d0c681010d14990c681010f8c87242c100cd50ce597102c100ccd0c65970c2c100cc50be597042c100eca18ee42c100ec2186e42c1010c8c86e42c100ca9d6e4c28100ca1d6cc828100c99d6e4428100c8d96e4428100be8ffd946502c101098c86502c100fe0fed94a4c2c100bd0fe59464c2c100fcd8864c2c100ae8fd5952442c100fc0fcd94a442c100acd90a442c100add8ca442c100fd8c86442c100bb4fad9650428100bb0ed5d64c428100ba4f9d964c428100ad549d8c28100acd49cc428100a9d51c8428100be7fb72e641009c4bdffb72a241009bcbd7b72a1a4100bcffb71da4100cfbfb2dda4100cf0bbfb72dda4100bb7b729da4100eacbafb721da4100ea4cdffae1da4100e9ccd7b6e1da4100e94ccfb2e1da4100e8ccc772e1da4100b87fb72524100affb72e524100af7b71d924100defb61d924100de7b21d924100ddcc976e1d924100dd4c8f2e1d924100dcc383e61d924100dc42fba61d924100dbc2f3261d924100ab7fb724e4100aafb72e4e4100aa7fb718e41 0x6a37192810168e1db252c1010eea32d9281015fd4b61dae52c1012f7b73e4ec1014a6e1fb0ec1011a95fe597b0ec1012df72fa4ec1012d771ba4ec1011915e659790ec1015c61db70ec100cb21771ce8100caa176dce8100ca217718e8100c9a176d0e810159e1db24ec100c8ae1724ec100c82e1718ec1013bee1f10ec1014fe1db10ec100beae1710ec1010b158659710ec100bda172d8e81010a5d72d0e8101099972d0e81012a2a1ae4ec1014c52fe1dae4ec1012f61d2e4ec1012e2192e4ec100fddd52e4ec1012de1d2d8ec10149d2d61dad0ec1012ce1ee50e81012ba1ae50e8100afa16e50e81012b61ed90e8100aea16d90e81013ec9a21da50ec1013f13fe5978cac1013e93f659710ac1013d61db0cac1013d93e65970cac100ee65930cac100f95d7190a8100f8dd718ca81013ad1e61dae4ac100ed1952e4ac10139d1d61dad0ac1011c2192ccac1011c61ee50a8100eddd6e50a8100ed5d6d90a81011ae1ee4ca8100ec5d6e4ca810119e1ed8ca8100eb5d6d8ca8100eadd6d0ca81012cc8821da50ac1012c47fa1da4cac1007f21d24cac100de12cd9524cac1012b92c59650ca8100dd551d8ca8100ea12b6597706c1012d2ccb246c1012c98cb246c1012c10cb246c1011fd0b61dae46c1010ae1d2e46c10109a192e46c10109e1cee46c10108a18ee46c10108e1cae46c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x42a190a010179c3fb6e2010fdcb88042f83c12a19d00568dcafe9b040563edafc9b040561dafec9a0405e9edcf98b04053eedaf98b04053cdafec8a04053adafeb8a040535eafdb8a040539cafdb8a040531eafcb8a040532dafcb8a040530dafe98a04052beafc98a04052f5b5dcaeb8b04052d5b3dcae98b040528daecb8a040526daec98a0405ed5addceb98a0405eb522daeb98a0405bebadcb8a0405e7521cadb98a0405e95a5dceb97a0405a3edcf96b0405eeeb7f96b0405eccb7f96b0404efa8fed6a0404eda8fdc6a0404eba8fdb6a0404e9a8fe96a0405e2db7ec6b0406335e1b87ec6b040571dcbe96b04056fdc8e96b0404e4da8e96b04056bdc7e96b0405b6db7e96b0405b4cb7e96b040625d87e96b040623c87e96b0406215afb87e96b0404b3a8edb6a0405fd87ec96a0405a0d7eb96a04057ea7eb96a04057c5f787eb96a04056dba7dc6b0405f35a1b87dc6b0405f157fb87d96b0404a6a8dcb6a0405ed87dcb6a0405eb87dc96a04056ec7db96a04056ca7db96a04056a5e587db96a04053bba7c96b0405e156fb87c96b040564479a8cb96a040562a7cb96a0405605bb87cb96a0404f9dceb85a0404a25bd965fc4b0404f5edcf94b040561b87ec4b04047c5b7965ec4b0404efdcbe94b0404eddc6e94b040539b87dc4b0405a9876dc4b0404725ad965dc4b04043c (cond (Nat.blt j 7) 0x43f7296012c4ac40cb63280616d8ca8113166e571008c0febb6d8c641db6e93b04ca9990d5ae07621080429484201edb621906972d8a81008a4ac58ce152e4ec10a864380429549c1c402e18c413303f03780a543280598a972d9281a5c864a0616e4ca81642b91b0403218cc107d1bc5a001388b8c4ac3fc7dd9b83fb6160100dc8520401721705bc2d9ad2fc4a001ff140190c9014a373601cad2c0efc0258c84116e16c5b81d99cfa005ef1f71fb106a470c764380403a591411790fb2373403a6edb94190459cafc29d8ca010088468d3ac1d90ca0101a980371d9c100dcb67043f7192010fdc65804384037218010fdc7580403721c010fdb638043f6d960100cb750044ed3a50b4ffceacddcbecaa48b4bd48ec7947d45dd4bcf4fd863c91b04f1418a19324ec17d0c6e42c1e943109046f458c0642c91b05c2ed53f64cb32a045e005b53670fdb85805598ec8de04b06c06a86a00372584100dc96304a4a13fe1f80b00fdc988041d8c82014fc0a86328050a41d8c420134bdb9ec4b0440b11e5b9fdc3a043f6dd601148a4f5353bf41143a016a84887c0fd80325914136d0fb943807250c42412ceecd436314c54a43ee4ca01db9ec3b0400fc1ea3f036800ec4350465251c83b74322405a20fa1e83ee00c964304d9403b1914100ec63507b10c4241520076431804150842013b042b 0x588006bb7bd009621107ae484241eb943090402e50941216430a04025908414b70a764280405664f9105b47ac1c482a3538323a5c762a0431d886010765f1019e12d82b0a111e8ad8a804fbb6e50e4157946506d07ba5cb94a04067523b5600a95c398d0c7632805aa10c040c2b7a50c824156b2a72404bc0f74fd4a4381a04e12a8fd83e002b15ef284019c003f72d011e36173428d2e4abc8d463f31350e14b54714374e70e20c3cd29c3d53e83d17b48db9fe3b0400b5fe4310904a8b6e7f92c1019a92d01f93486f98a81801e89c8c0076324041f99f488c9f55ac2889d420ee153d11ec3bc59c066e00e9635057bd6fcb8c01d884816a2012bd38c3a81893c297190a81019b0c2c02d94c414681b63f86e40b26f817a1761280feb85805ae1885763d6290717221bf16f56d4b13fb0a10a52ad2bf37d5b3084fc58c8953f007232481b40702680772f000763220402e18dc10b03200b108391e0a707b007dc1ac9a69ff71a810740e00fa73280479428a9f2d0e81014b1490c95bbd2a43fc1997e400cf2385230fdc858045adab806f96fb00b863304efd29c4f402dd84c14ff4b20a62b62b43b800cb754059bc9007621004032e94015a9a5b632a04d014902d8f857843a403f6e1010fdb838041e97ad8957c402e14c410786ae0b507c432066708d1a654e11f11b89e960633b8)) (cond (Nat.blt j 9) 0x100e98cb0e884ed6fe9f72da81cb6e93b0401a84b37a16540fed9880403fb2d014af0b14b31e34a97a16bf0f516f28900edb910403fae54162f22b13d00fdc7205fb9fb0032dd48100fc87504032e148127700fdc86058915a13992c9af04890d0dd8d919a96cc2e4af07d801099c9d44ddf9c05ec4a61ba0ec4403f729016eb6f3447a4700dcb9104195712b649d1a800294c9016c3f714a010ef46252cb91a07fae44241011fc6cdb94b0e529abc03fb6c410a02c9b83f7152010c489531d8e812a60ff317d03c006e91bf3292f3feb9439056a484b82a43763723e20750660710e7067666005c19e403b6e5c15fc0ba07a0796ac00fdc84053bdf9dee449449c1b5df47fc7d46b45f429daf5a9c3f7292010bc00ca7610480800cc88bb01b968fb6e4c6414b127d36f36b3bb06e7c1a83801818fc05b80f91870f766e24a27c2d0c83d6971d92812fb6e442415e85733ac0e46f2854b63b0407f85b43c3d6931d8e81a5c763a043b59a03694ca0100a532204294c820157600a4326042908420156a6e90b8089c520ea0bb5bf01fc1af039d5ccea802e50d41eb941090402590c41326410a0429d90e0152501fa94b0bb8ae15b4cf0ce17603f694a01244d02b0e9fae4c424117ae50c641eb9421904190c42013d39500099051829508201426310a04014986976e52810c764280429508601 (cond (Nat.blt j 10) 0x5ddcb9407fb06181b819e439c2c888003fb65410e5327dcbfe9b0407b12d0e43dcd94790c7fa63e06184b8cacc9c468993636741af0a8432804183e1af84cb63a045fc03729481183fb696011803fb2d41dcfeb8a043fb2120176c2ba008cd48ddacc8407a82aa17966b27a00b9631050bc3b4cec6e802d90d41060d8999d829f2d92810693a97af2b763234150c82014eea7cb63a049acaa42b90dc1a76badd2810da432806932d8e810dca428050a9d868142a861a04bcf69fa5ac16a20da7328052a4c9d8428101e942d5532d8e812f20dc5428040062a9998662342663f2e846463b6fc1a17261f90dcb85804372dd6012093e643643a16b07c28b329772ce8130d4216283929f2d3a4ec13cfc0ea1ae80062959857f90858e8b8d0fd8d9bdc5f003b72c416fe0ecb858043b2dd6011f100cb91306e53246c13be42e43216307400a542406976d8e81a5dc63a069772d281dcfe96a0545fcfe9421906976d0a81db6e94b05537a3e26660003190d416646257f062b2b47a52321eeecbf96b061f718e816f6720a7dc64a07b7f2e2810a74328048c4d843b2dd201766742b91b04062127c5ff1bc0feda480498e936dca81018e5d8c6da1772d28185dc74a06d0b246c1742c91b05cf4cf4576b85b432a06176d0a81db4e93b040852b91b050b9db59f92900679fec9109049d363b25a816eb 0x172e6e71201342a60717bc37a3787e42330785f60018e0797b5a5a56ae062c4b85eed855c9d9ad7a56d539d39508ced4182f2344bb42744c95f8cf26d2f73272fd07507414182b5039d8c6e42c1a5cb74a0509cc42811700018645a9061c4036e9481657a0b420643b90b0590ee46c11fc4fa0dabe96e4ca8146f1f0060bc500ed3593a4ec1a5d642a047b549885d0c28187cb32a04182a00fd4fcd2bc9cc61f57fd87cb64a0403f30c86328069f2192814ab0b3427631a04fc9fe00284475061f4ab5e9c183667a365363062d5ebd82b30fe3a116c4e1feb931904fb87f52c83dd4d94d01a44f9529d8e8100187a2aa7a4060cdbb02362360062c9eb04d152b037e0fb210892e07ec0062a1f8dbac18792a97a300b7637058c98916c15f12b92c12b10c0fa8df05bc8cdfd8bc0fd9dc05c1b886f8db003e591414a73e387cb43a0469c881ea0887723e5ac110006284182d1aa4418742e650a906d4ef9b99b91df8192076a6a74b27ea062061c9c3c87a6060d4aa8bcbfae5064137712d33962d4a308b9c012c061c8a89df032190e01479a7c862a052f12e829c842010651b647d064a5d872a05200187a6ad1a328afc6b9a80186b5432d90e014aa0608c182533487cb63a07b2e506416e06247e836e4704b6472edb641905906e42c11b4327410a04af43e4b06e00ba0b0e8303fb21601)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10e953c84dc63a04372dce010ed842804da44e000676264246bc776252a818a2b64c91b055bc0061b01c01b818342a322e2bd22406281506480d88bf8ec818283be16a2872e457c46ac94320905eedd951fd3f76e7f12c100db94304c87b67f12c1060829fb65a8101db9280ef9f6b45fe4fe75d98fab2dbe52c187dc43a044b4182a009e819cad07ec89418773018f72f57ff1613393a9065060adfe5bd818752ceecee5c0f50dcba5805ac18b97e8032e4cc13f726227a26514aac4a69771928112a0eda528051a48c0186fb63c91b041dc07c18251c37190a011c186c643c91b041879874c93b0558003ab75e8ddbd59d595ba0187e5dddddd44607689c8a66d3732bf00183871a060801e1df8ee9b84187d007642004186728ba5fccea49097ecebd0bc9c1db559598d9ad57753e52bd58dc582001343a80e85c032d914112a00cb433059829db712c126c3ad9324ec12ee5fe7ea2dda15810770a7edb6a06d9370ec1005729190b579c800187741fd9f9018ac5f42818b00e000fcb820403f2608135d886265f943209050fe1f250e81fecb94905784bc69f725a817e403f2d90e4163c3702ac017ac18a337d3fd73b6ff6312b123e3b37e163900fdb8204dd8aabb6ff26c133d0edb85807f6d90e4185b642a04000dcb84056b018a700257f57d07b7bd379062c57f5b988d000818ae 0x10082663a442e061e00582fc2f418a3061c4e7316f567f4754716794c19a75610fed75804029d89010a762180452ef4f64e0cb94319072e50c241ecb9439048ad6f48e0df4f2b20fd12f5ab0fe01ea8f0b8061a9e9de8d6a04872e5042410fecb8804de8887fb25064112b1f9d7ec96a06975d8e810019e8242c81864761063807f88cc029d91017b573c7381774253e113f10b90af9db92dcab818bd2b1130a5d874a057f0498dd0efbb2e44241545dc00679057373f23327394220ae061808bb2e5086415a373c7254b1ecb9319072e4c42411e536f2201211ff222002a8183c21b6a66a46a24e44ae338061886061b003b6e10116efedb93907f2e50e41fcb931904fd10f15f089c00d64bf0a5060dd2a5d880250c8c16a0332060f0288186847266c47a6ac67c3ee43072f0682250028c2841867060d5db95ccfdca0de9c7bd0e50d7f2e506416361673ec061900066dc80a1060ccab9cf9cc018af76c3f512f27e76676e06398480b5ed7241459d29c18ad105dc3b618e01165376fcb91090451670019b407e060c0aadcec521c84029d91811634a3062a4196100a8646043bdd9cfc0476136e52e13220516428372dd2011603710019b073f064a8ca0183207a7653ee1280dcb84804dac182b2a6736077060f45cc1b9b8d4ac4be10ae46c11c0190c801006432204af04d909818a6) (cond (Nat.blt j 14) 0x1225015a018340076422044b0193b007432004196f065a0193e67666e26bedb9309057a54cc8840061c1ecc196d129001b44ace0638c8946e4a08186f7b2065b04a00067a4d063881b04a818bc00ecb9504183d0fe2234770a017f3f5350e50dc18e91b82ca5a7ecb6319055f97f818a00064213041e8987b2d886416261ff00b862304bfb63fa5a81a5d862a040cb6e94b052335004806b59b0186e01fc498d8d46bded000750fe3ea0fedba8046ac197b59f0fb0638418af3e33e13d4c4d062ccc066bd0bd0950acee4eb46b04158c58d55dffb24c2411f37b3087dc6f95e9f8400fb062b7fb2e4e414fefecb91907fb2e42410f6063c0372d8e010dcb648056f8be8d90de0cdcce0d94dd8ce7e50c42410dcb43807b2fe52c10018ee0f2322060d81820779326064cceb83bdc9833744380018ed0f11781eb321060d5de0c941932ecb6439043b40065b4ed418233b337406284032e50c13c3884dd5e14a16f96f0cec18fe1018a41750e34b0dc9fe4b07f90c8241003a418af061f4e94def2e7f92c1c87e43b05ef4029f0e80e6062b0187a73a6a86a66a447e47a6a2066c018a82cadd10ceb3b69d92410bb061f4ddc00e6061e1a991f1d6a436a1d5c1a568174061f84f10d07802c0be3b6e502412776355b17b9060d418ffdb9e43b04ae0b9f6db90ec16212bb2bcb62c41b06976d8a81 (cond (Nat.blt j 15) 0x4182a4fd4fbd87ec4b07617b12c1068fc1a710ba0fed658052c035a61283ab7a6062d0184fe11f87b068cdbf250842411a35e7066b403e4b94ec3b053857f41929061a5097ae7f12c1002cc3a05c419233f643d1ff075074064a479c84bf26b0649470e50a40b23a30ad3e15f35fb5ab6e166163d6ad061a419ab066d15acd94598900dc9450429018e006192d8f106c10accb6e43b042b0ef4dc616e4c6810b8009310305aa898cd90d9520ac003881b803fb6901063f82b05a819222640a30600b5583066ac19a4062c1ac999a9fb25a812600f9002842a85a01ac1920262782cd4cb6421904c1f557b4b50be1bd43306b063e481818242a13bf6c391aed8ed0864c2c137bfec310904cf4cfbb6d90e41b62c31b0428c0060d01d90820185b942a04025080c144196b5734ad5635653620d8ec8d19846a49f32d90c64137318a88eac7dc1821001939060bd58401d9090157014dc4dc018e6060f07eccd0cd4ec09981f04c47d6d8b246c1061eed8f24ac1062a0e9d0ca442c10158048cee80324c8c1062f50bdfa0cc3593b0ec1163001dd8063b528c192500da761042ac6a84d108181e206d7e3065895b018382519019fc07715efd8a818ac0a126e00fec9504cc0ccc6c82907ba976d92817b25381419620888ccd5fa4ca4894c999f89bc8a489c884cac7c00065c8196b67926e5ed 0x419bf3b827e065cc18ab5bf0d3ee1772528106aa0187b5f25ee5aa062c018bc062e8f8cdb81861613c92c819e04345e07401264ced86bc183e066f49f018a957b2019f6065c53dd3fc1961067f818e5062fd48d3cc8f50cfb6d086415fc10384ff8f803a8389bf99f99e818a2fec41090419e70ea3a13b00eb6eb85db62a04e903ac0065d86acf065b53cc18af063853fc8e578c19448819fa062ed3bd0bc19fc060e819b93b227806294400eda8504880196256000b943604bd41a019ea0678dbc5a94a804e4030196a1c24f21801a72c19694ef193ec3c803b2d9410fd4720aa2342a2060d419b43ad2734f6064e18c03b94f02941ec1dd2d19f3b19086412342bf85dc64a058917f89808d4183b003e868c24f746f0a70ee23127f1c19654eb4f3064d418a75bb0a20b63b50b767366f061dc19bd58ddc0065f86065913c83e46881934069e8fd818e8062d8186d57c060b418ae0678c1e83fb25e010fec9880454e20eb06185e81d98fa509019b03ed17d0ced418a0ec43209056bcfbc07ae6d0811e800f40bf0b6353c41a750638c18b1577060a018a9066f81bd2fc19a94210d09c19334ebdbfec9a04dacf94193c1791418743b17ac64ff91e00065dcb0b44ef060981b419a77a70f2069cc18a74bd3ff77506198ce419ab3e80d76328055d16e16f1fd8fb82f01829066a3fb108641))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1673455ecff89dc19ab539068a82e5cc57bcc9819f52b1004fc1b0fbc7a079819e006a9418580669945200b6063d93c96b81877067d94f12d03b13d2176dd2815819ab6713d5e4ff09d419a953738187800c73230419f6081a270b672e7263230ba2ae5ec067c801e51e3066a5e301876625519bc4f01a550668d14fd355dcfe94e52c43a49ccfb0fb419a752d53585c942a04ee0025085410979c4d8bf42dc2d1cdc1f82801fceed80a10019819a45321391e2394d92b839802508441edb9219058a86f819a43d9a9940197e4f8215c89b94a8f9c186f067b86064b8025040c107641080420af21ad0ed01cd0b40066a06f4196f3199d613406134197b253d450f01bb066855bd4c52a43849ac197f52552d508cc197507707cb64c31b04bd81e1cb8006698a1bb1b9065fd99541327cb065e474f30d5b4fc0196d0ee52f4a70bf269065f548d4ad2231065ccf890845e82b10a81e81e01dc2bd00760793b30091ba1b8065f9991313178a065e064f2fec9439055acfb94b52942f499c197b5235215293e0061a019e700ec9350468c2a6176d92813fddb6ec3b0419243aa6fe067dc006680463f386d59065dd3f54944b0c22b065b4ef01aad063ec18a05f75f30618018e1067d818680619818334f7579b94dc3b055810e0036e14813e60a442b07200b1295803fb6101065bd3bc6c41860 (cond (Nat.blt j 18) 0x1a4d863a06dcb246c12fb001b3a5d5063ac4536066b0645df92952431063858b8d36a5321762b342a6ec6e4528620a4d872a076bb216812ec001b37512067bc18f3066a5288f42e0c18be62b063a01ab34e33671418e606ac418ee06bac1aa806794ad92b549c9b8032a18c1193d0a1cb2ea3083620124018f16f720024c41c1063941ab04e006698d900290c90147e2c18e206ab418ea066bc19ad57757327706b9c19e11c9a939548c84f1feb93090693218e811d8940372908133c2e4daeb75a0402c9063a818bf06aa92e819a04791818e573e76433c155c95b819bc54a863a053f437295201a5c863a04006ca87141a33065f11d40150c901062e949c18be567420062c0fc0a855bd3dc183f0dc5408049f5ae800dbac00c1b3000206cc40066e41b24061f419fc1ee1ec0679819b206aac5941c8195e066c0fd499019ac53e536067759e1a5625265384ba27c0bc583c818fc5a04fa4f84235b608fec1976062c418a532c26d0ef73a062b4cacb9419fe6aa2ba007b47ac19b1719dc1985901c5d066ad9525555fc219080db858001ec1ea066c1b6760651630707019aa61491457e5604b80f00ba27a061ec19fa3f32b93f4066b94f0032d90410680bc6e113e3253a9067ec385c632a04fb56a818a1001878067dc5801b4fc018990669d55210b7063dc7a54f52d43b53d436079c19ad 0x41a2653852c3f606bf0007c7019226f14ea6ed47c1ae060fdeb4b841b8007b6c2067e1788afc1a2c7f4530528068917811ed9b0192106d6f06ec4e91ad7ac01a07a064e5200543260539c01508481069fc3694860117b2ffa6c116c7e716a065c41869775667525476067fc356b2ea4b17714c1a7b51aed506797b2fe4ec1014067e4addef4bc0ce8006cc93069881ab800da650041b3506aa948cbccb067dcad50cc66632694720679419e133900c9635072dbe4ec15f52323220658c19ffb63c90b05d88c87dc32a041a73001ab81f6063dc18226be105fc8bd6a0196c67c00db933053dc19b5067b7b67f0ec11ee007cdffc19ad77b5a11419f92fc001a41aae061c854fa0ecba580419ed2ab2a952e4ec11f0063c5ff1af1ae15f88a52d419f61792f9778fcb930904006514186c06b913d019ee061a81ae256013b13963663c6be4652e14b32ac7642a853a2b94a0760217630a041a690da721805aa29f2cca81066cd7b400617c19b6063ec18f54af7062022a4614d80063fc51cdbc18f4354fcf581abf4ef063e168418f2603b6952010fda548053bd2ec5f4bb5bce972d8e81001b3f71a066c52a974362c18e66334818f457d063b81a6e7a54fb2b72b84264ff2ee067fc3b6152012fe5f26ba001b3d698066bc951e852a15434063918c5036d2c18f257b063d041724eb2bc2f12f0)) (cond (Nat.blt j 20) 0x4e3dab5cd41941ae343d52a43e281af62fe4223f163f4be6b14ab5af069b56ecbdc380d069958857f49f8eb47d11f52b01a2d7f73a4669067dce8c99819b14ee00d0bb241af5069918817d8187206595cc14a425fc0d4b4006dfdba419b3068957a53fd4ac02c2d82e4c1c1af3069897f8196372e3ff527061c0a901a6a3a02625fa27b00dcb8204ccc18af00dc935053067814a18d81937067f9f99fa0806b9e16d88681b64c32b076db8cac1170002cc556afeda76904c9bb69d8a411b8066b018e46ba63a076421804df53f819f73b1067ed0c926e1239272300081b62001b81a7d0ae2018bb061d57bc01d8c8017264ad00c963305c6bb06aa53e819ff067d419f7067bd3dd8cd0c01ab16f11158f69fb1ac1eb9fc3b041a2d529001b68069e01a42a43061c1c893dd7a99067f018b6067b10b41aae6ee6b8067c92a5806db16e81a2e2ec5e47b6e7f0ec1794a48ac1a290029029429c1af2341ab93700f51bf2ea066a14f891bc62a4a918183e230064c7b2e4c2412716fb6f7068dd3d1edc6e046af067b7727f8ec1cb9fe3b049994ac1a2700bdd6881a26520002881899cd9ddbed28908d3c0fa10901b215772f65314bd068941a2b4ffca7e96b056803fb29601068c51bc183d001fdf099c1be11fd0813b57910841a285a052c001f97941a2f067f403f72d410648dbc9bb93ac25e2 (cond (Nat.blt j 21) 0x10020bc4fc001b83ec1b41a41b3506ae81aa442066038186a115a51854141bfb06c811fdc068f8031d09412bc721c90b0419ec002e1db5dc419a26e9002dc1a83dc3d4a06506cc41aa063c06180b881aa82c18b06242eb095943c9db02c419a1003d03d82d81a41a0906406cc01a7f63b060fcb841aa72818af2a01418eb2ad0676256713bd73f00cb635058c01a62732a5d864a042062a41a672b67397230a9068f42a81b49dd5d41a75003c43cc1941ae2181841b2d069f18e0183c2be06a921f10ca810639caa418c2899324ca812b30698019e400f9635059d5f8fb63e5ac10a2069f800eb0ec0ee0ae061060701b28069dd8cccc05c81a6f51afd08dd9d1bd9c54f10d13c1f4706e34bd5e1069fd1418bcac0553f5e718d069841a3f060a41a29101af373787c632a052c59e86a49dca969fb2da813b31e24fe003a03a43ac2ade75134ab5af1d914e50c51b11b5906c94cb50819b93b5b812e96f98b00372e00153b5e3a5db74a048060901a24068e81a3c06aa0fb97829771d281069c58b401d0840122dd3246c174b632a05d32dca814a8721b90b045fc19b827b3aa00389c9dd2e4ca8106b9801d08481001fc2fc1aae6b073852d46006f068881a3246372406b9000be07e06ab446af43f73752c4605bf06706b94c162068fd79c306e066fc1a31ebfec9a052b519800b90ba0bc07c 0x4044213247801221643a063c020082d01030a306926e74c932a059981a3800239e8400c4b429d08601002449a000c193b00518183a0041280064212040083069a400cb237003124572003774002777004066ac19a76685b606ac80081ccd8800d6b800dbbc00818e8)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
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
