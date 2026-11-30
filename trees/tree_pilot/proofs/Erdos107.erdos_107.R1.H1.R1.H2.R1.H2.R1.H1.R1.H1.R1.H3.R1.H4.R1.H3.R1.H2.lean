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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,true)],[(598,false),(854,false)],[(598,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004c4036e5901004bc032e5901004b4032e5801004ac02ea5981004a402ea584100b00db8610403449402e6194100900cb7650401c02e9d9c101a0ff00b9765040182dc02e1d9410040b500b8763040000000f041b80261d94100700f98550400ae00b87550400ac00b87530403c1980261d5c1001fc03e59541001f403a59541001ec03259541001e4032594c1003a41dc025d9481002640081a400e5073009765004007a00b874504007d00a874404007b00a87420400ba00b96460400b800b96440400b600b964204006500965450400b5007654404006a00b873504006800b8733040000001f040261cdc101700f96350405403a58d4101300c96350404403258cc100f00c96310403402e58c4100d00b95350402c025d4dc10028c03194c410028402d94cc1001fc02d94c41001f44009653504007b00000bf0402594cc1001e002194c41001d801950d01001d001950c4100000027c100b87250401002a1c90100000033c100a872204006000b96220402c021d88010019c0319488100194031948010018c02d94881001840219488101f5c01d94901002280714007652204068019509c10180065425040140218c8010040075320040084011400194c94100f0065320040000006f0402e584810000000bc100765160401002cc854100000023c1009321504000000ef04000037c1 (cond (Nat.blt j 2) 0x402270da87280402250ca87280402640db96280402320ed75280402300da75280400c5ac0085b0022c1fb0a875280402650fd65280402630ed65280402610dc652804023f0fb652804023d0db652804023b0cb65280402390ea65280402370da65280402350ca65280402330d865280402310c8652804022f0a8652804022d2250d7652804022b2230c765280402292210a765280401bb0a874280401fd07654280401e70dc7328040102f402e9cdc1003165002166007846c42a1cca01007a83718ca01007a032d8ca01007983618ca01007902a18ca010078c36d4ca01007843214ca01006fc29d4ca010068436a1c6010078032e58601007841d950601005ec2a1c8601007946f41d948601005dc3ea1c201005d436a1c201005cc2a1d0201005c42a1c82010031ab00532020401b91b107652080401af0765108040177076210804007400fedc504007200fedc304007000fedc104006e00edcb704006c00edcb504006a00edcb304006800edca504078032ea4410019003b7214101800dba8104058032ea141001b8036e6001001b0032e600100400da980040000003f04032a61010048c032e1c4100498036a1d0100490036a1c8100488036a1c0100480032a1c81003f83e402ea1c810034c00940026c00f90f400ba8700400ae00d9873040000005f0403b71941004cc03ae5801 0x7b594c24100e9bad94c24100e932d94c24100e88ca7e594c24100e80c9fa594c24100df8c972594c24100df09ea6194c241008d2ea50c24100bfe5950c241008e3b7188241006f7b6548241006efae548241006e72e548241006d7fb0c8241006cc8bbb70c8241006c7facc8241006bfb6cc8241006b7fa4c8241006afee4c8241006a7ae4c82410069f2e4c8241006947e2ea4c82410068ff90c824100687b50c8241005fff10c8241005f7b10c8241005efad0c8241005e7a50c8241005df250c8241005d6e50c8241007bbb7244241003949da61d4424100abfe594424100ab7a594424100aaf2594424100793b70c4241006eaea4c424100a8ba58c424100bf0a8e594c4241004dfed484241004d72d484241004cfe5484241004c7a5484241004bf25484241004b47de6148424100bb3f0c8424100bab70c8424100ba3ecc8424100b9be4c8424100b93a4c8424100b8b24c8424100b82e4c8424100afbd0c8424100af310c8424100aead0c8424100ae250c84241006a8372e6201009ac3faa1e01009a43f6a1e010099c3b6a1e01009943f2a1e010098c3b2a1e0100984372a1e0100a803fae5a01009f83f6e5a01009f03b6e5a01009e83b2e5a01009e0372e5a01008d43ea1d201008cc3aa1d201008c436a1d201008bc32a1d201009b836e59201008ac3ea1ca01008a43aa1ca01)) (cond (Nat.blt j 4) 0x1db8753904026f464cb875390404b2fec65390404b0372edc65390404aefeb65390404acedb65390404aafcb65390404a8ecb65390404a6362fba65390404a4360eba65390404a233ecba65390404a0427fe9653904047e425ed9653904047c423fc9653904047a421ec965390404783ffdc96539040476ed86539040474ec8653904047236cfb8653904047036aeb8653904046e368db8653904046c366cb8653904046a322ba86539040468366f986539040466364e986539040464362c986539040324fedc439040322edcb43904033d3aa98764390401f73a898754390402f6ba654390403bff9654390403bde9654390403bbd9654390403b9c96543904032e98654390402f0edcb929040378c9874290402ecfedcb190402eafedc9190402e8edcb9190402e6edc94190402e4fedc3190402e2edcb3190402e0edc93190403fceb653190403facb653190403f837fe9653190403f637dc9653190403f42f298653190402acba9431904037796543190402b0edc92190402a4ba862190402a2ba842190402e698642190402ed98542190403e2f9432190403e0e9432190403bed9432190403bcc94321904027efedcb0904027cfedc90904027aedcb909040278edc9409040276fedc309040274edc93090401b5360db873090401b32faf987309040332fb95309040330cb953090403a8 (cond (Nat.blt j 5) 0x13eb576873b90b0405e4653b90b0404293e5832b90b040427432b90b0403fb521b90b0405ba321b90b040423373852b10b0403ff932b10b04056687b950a0405b453b653940b040536631940b0403ed521940b0405ac321940b0403674f8875930b0404a8865930b04052f654930b0403ed432930b04052b651930b0403bf521930b0405a0527653910b0403e7529430a0404e8879420a0404e6879310a0403e1529310a0404e2879210a0403bd528310a04056b217650a0403ad215430a040430fedcb9904042efedca9904042cfedca8904042afedca69040428edca86904033b426fedc76904033b3ffedba7690403393fdecba769040420fedcb490403fefedc9490403fcedcb9490403fafedc6490403f8edc85490403f1eba75490402ed4e2db875490402eb4e0cb875490402e947ac9875490403eefedcb3904032bfecba390403eafedc9390403e8edcb9390403e6fedc839040326fecb7390403243e2edcb7390403234aeedb87390403214acecb87390402ff4aadcb87390403bafedc6390403b8edcb6390403b6fedc5390403b4edcb539040476fec95390404743b0edc9539040472feb9539040470edb953904046efcb953904046cecb953904046adcb9539040468eca953904046637afba9539040464378cba953904037eedc8539040274ecb7539040375fba7539040271466 0x406f65f0865b93b0406a4874b93b0404ad6a2875b63b0405a8a85b43b0406ee5aaa65b43b0406ec5e6865b43b0404ef67a87b943a0406e865b943a0404eb67687b643a0404e967487b543a04047d62e875943b0406e05be865943b040479758543a0406bda7d652a0406bba4d652a0406b9a7c652a0406b787c652a0406b5a4c652a0406a3a7c532a04056da74b92b04063e874b92b0405a6864b52b04063a874b32b04067e560a8b962a04067c63687b962a04067aa4b962a04067884b962a04063087b952a04067f536a8b652a04067d62c87b652a04067ba4b652a04067984b652a04067774b652a04062487b942a04052aa8b932a04062087b932a04063e5fe87b632a04063c84b632a04063b5fa87b532a0405b4874932b040564864932b04056b854932b0405ae879432a040661748652a040463873c91b0405e3965c31b040477952c31b0403f35e8875b91b040636653b91b0405e4872b91b040630432b91b04052a862b31b0404eba7b651a0405bc87b931a0405ba87b531a0406285af653941b0403e1572875931b040522865931b040520864931b0405a7654931b04056a872931b0404fa862931b040437521852931b0405f6432931b040433529431a040431528431a0405eb427651a0405f0653cb0b040435932cb0b0405ec653c90b040431432c90b040425521c30b040))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1017fe9f725a8101c8e1f725a8101fe3236e5a8101fdaa36e5a8101fd17de9f6e5a8101fc9bee1f6e5a81017cdadee9f25ac101bddea2e1f25ac101fb2a32e5a8101fa97b69f2e5a8101fa1bc61f2e5a8101ab6e9fe56c101ac3723a56c10169ddf2e1f596c101695deae1f256c10168dde2e1f196c101aa3b73e52c101a9b72fa52c101da6597a52c101d9e597712c101dbae1f652c101db2e1f152c101ae5daa1dae52c1019c2a16e52c1015c5d9a1d6e52c1019c2996e52c101ab2196e52c101e99d821ee592810199aa2e5528101cf21ee552810198aa2d9528101ce21ed9528101cb2e57f0ec10199b727b0ec101ca2e57b0ec101e83597b0ec101dfad97b0ec1018fb72facec1018f372fa4ec1018eb71ba4ec1018e3717a4ec101dd3597a4ec101dcb197a4ec101dc2d97a4ec1018c372790ec101db319790ec101da9bc659790ec101bbae5770ec1014861d770ec101d92d9770ec101d8a19770ec101595bc2e1f50ec101cf997724e81015861f710e8101cea1972cec101ce2d9724ec101cda19724ec101cd1aee59714ec1014ddb8ae1f10ec101cc2d9710ec101cb9ad659710ec101cb1972e4e8101ca9972a4e81014b61f2d0e8101c99972d0e81014a61f250e8101c8997250e81016e2a1ae4ec1017f5aba1dae4ec1016d2a16e4ec1012d5aaa1d6e4ec101be16d2996e4ec1 (cond (Nat.blt j 8) 0x4dd09b150a4c6c168073c66c50184ec803f6e90163f42973167d67333d273009520107b6e4824126315b8c3ea18a011faedb930907b6e4c64136c2f273a000372d9416f4061b4fe9ac9ab0036a18c100dc867040372a0010fdc878043ca1f2d528187cb52a04f813814b8eb07b0ac0ca07f84c0a2d50ae46c16e1654b93b04b431b90b07a50c42411bc0fe00fdd1d50b4ec46bc3e43dc3a5acd0c4fcd3aea3f71a810fdc948043f72620107531080599d8f48f52c44c57ac1d084201c95421905add2a41d50c601ec4310907250c4241db9ec4b047b4072c0fedb88043f72e2010a60ec42401dd3b73faec101dcbb73eeac101dc3b73ee6c101dbb72bae6c101db3b73e62c101debb7ee628101da372ba62c101dd9d9b73ae628101dd36bae628101dcb2bae628101d83b73e5ac1019d69ff6da81001870edfb96a040777060a2e1fb1ac101ce372badac101cdb723adac1019a5cd371fadac1019a769fadac101cc372fa5ac101cbb72ba5ac101cb3723a5ac1018fdcab71fa5ac101d8b6dfa5ac101d832dfa5ac1018edbfee9fa5ac101cff21fa5ac101cf5fbae1fa5ac10018326fedceb96a040060c36bae5a8100182ed8eb96a040060b323ae5a8100182aa8eb96a040060a189f5fae5a81018a5bb6e9f71ac101cb5efae1f71ac101cadde261f71ac101ca5eeae1f65ac1018869f72da81 0x59a01d50ca01014b9da1f90191347e7fe0bb2f20096213056a514e700dc8650403f718810b60ae00fec6605bd01829ca8fe6b061d324ac100fdca604295af4076257c52a27a62e46a17c0680ea0ca86280432a19201372328eb93109044062c5da41d908201425310a0402aa53a1b8054310807ae50c64100ac4281300fdcb4053f019267361640fc0f247c061c0977619bb032a14a011b51b932500e9643042a403ad91c16850c85428040ca8d96b045a9853a2a832c1c026f1a762b0662fd01be0aa01dd3d1cb83d07d159818680ea13c2e24a2428728531a04214c420100875430429c842012a248fd1b806a86b8be803a5914107e41cd7ad950e4107f077fe43109049b76e7f92c100fcd0ddab51ac03f6e1010fdb828041859fc1cc28177f34a3063b43f714a014418f272472200da86504c4a500fdb64042d2a3f6da81c8fdb6a05ba9ae1ab83f214a015a52ad2771a12ed06647113f728530a058e03e9c8201070273e954219043f729e017257a33e3eda6549059e1bd32bf6da8101bb0aa8aa10c02e1d808d16994b885d4c2810690a821080589a0ad8c681010e00321944122b00dc8540523fa21377e24ea12a8dfbb6cc42410fd862805da8bb806f3675741a90cc0371d9410fdc74804871bb48ec897b6e50e4130fd0036e4d413059c49c32e54a010cb9548056bdbcc0321d081)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x52c80372e5412f32f13b50b9210804c808d1ed84b97f05f98c6e42c173dca8e96b043fb29e0114ddcecda842b803a50d4132e2222742e000ec8650443b30fec87805d901b01cc3f84844a4481f8005797b3563179065d1db418c382a3fb1a811a20fec8280418e0b18c68106306526826e7a00019a112a4e10618c2ac1e92fcb0fed9880558065743deb819c196f06089fe1db9da9da02ec01d880811e71a90fe6674b75b700feb950419782e253c0ab17416e1724de89d48e9a0b14c68172b931a043f8991f01dc5eac02e194412e252a4b21661e63c3c40321c8811334ebfeb93090419ccd81822434002841c1cacd19e9d8e55bcafd9cd2bc7842b44bc1a0dbc4063e5ec41d908601421530b0402f25a2220462eb9430904007c06b5667a01026ea3604aa1be0e91ae4e60e233042e00356577f063f88d45943a06f61f2cca815f63f2012b5f9dcf46dd29d7d4acdc86e42c10a800cb722058ac3f71ca0116201bfc03b6e5c152a0740637f4654f9de11064e5fb1ce1cc82941a46c83a6a3fada810fdca48052811b13893d8bc8ab0af07c029084201104ec18af5ad0e925dfc01d080811f41f8e954209041addfc3895b43a807321ac4681ec2b847c2a872c0e34f24a80dc8728043f720a0100cb822041ea0ae4c6815a222e0e2427531a07fa4c4241776a8fe96a047ae1f195281062063 0x4032a5901dcafe9b040620060e81dd5b818f010300ecb91048cc9dc298007556c063b83fb262015ed5270ac5e70730687bb0a006948dbc18310cfacfdd6ed6fdc840372d98106a06099ec8bd01b4036b061dd79488514d5a545fb060d47ec19f8067d818a9061fdfcc3943fa9ca011610aba8dc96a076a3a5ac106600eda72056e69f72d6813ea060e8ae0db081a4074310807b2d4c64143666e061b1cad4c2816393790054302076d7a52c1337fe9430904073d0be82b531a072d7a4ec100192d06307b5b61f20620dcb7280402e5c8810dcb748054dc372e0a017b056600fecb605143f2e4c2413819e1061d0186a7be12d729310a0535a7067b60ad946813b80dcb528052a4182700ecb5305cad442812a300feb550403ad44c14a1429e5f541a05cad5028100fe54707b2d50e410ef729431a045ad826e01e87b2e4c641cb9e43b056853840372e9017746403fb290176900ea8650585b43a237e4205764a60e5a8dcb6a04d95e85da4ef49c45884a5fe45a65e94b07197a52c17e5dafec6a04000fe94507fa5086410e13a3421ecb94390405ab7e5695d46ad4a403fb2d014f806180699ee95989060a88887f83f8025884410dc8748041c9d9bfae486413b117b1367bd3232f9feb93190402e4c9c10fb00b432305fa8eb08ebfae50e41015b05f9fd0196d4fa7b25a27bc4e65e66345be) (cond (Nat.blt j 12) 0x420610bd067e41867060f4182506247932d0641fe0019a900b982204db5afd8bd0fd0ed0e418651b40750aa7b110ef401d4c5011fa21ee1a80bd06d020e17a432013e0050c5fc4018b0da9af01a2b0b34ae199f853f2b6c943a047df727f92c1829431a045ec04b80bb1382fa00c9cc9418a90a842080509d442810019a30630608803b2e5c163126d2692670feb8280403fae901077075076118841a6742d42b43307d063b418e3060cc69818a312f3210650a90a807b4a982b541a042932d7a52c10b01710a41ee0b22f10178018f263c0dcb618042a41a79060cc18297f10b34652f90cc1ea0ac061bcedceb42902dc6c42e018a14632f10b0002e480098d6f58e76bfb2281063881830060994b0fb1188bd893301e708c061b0ed0ea82842d06b82d4187e4602ee0ad016ed6942d81fdced0c405d37f42aa5ba5a4636061c02f42f036200b523612042407e5f83a84300a4061a9ce9fb36bfada8132f016e16898d01a3edcbfe9b040372e1010ab0dc8708043ecbad0ecbbd494ffc783b2e486415ee5f254372d920107d060e5f9436a14a0132c0f6bfa5a8106184ea4dfc1d82a468c2a818734352e30a200fe97b819a0064e44f85b403ad9141061c58fc3dafcb6a04183e3a62e076007f432004431085432807f2e50e412b901cf9cd0e9b2e7f92c1001928dcfebaa057a48ac18395ed 0x10f03b426112d568061c9db84a801677c181d06171b250b418ef42b6270669da39aec1ae5112ed2d52060fc5904b03bc3ea14a01061c08fea372d68156576b001968064d000c8404106094193b062bc18ab1fd17b7a177b2bd0e00639c3fb69e012b20e10ececb530905cad4c681001aa25f7380254c0c157a47c00b95240419351f7721930b0598002e5c8010e500f39ab818e81351341c35f2240372e18157517747700ff03064c05d87cb723e5ac1773011e1290182e3a43a2dcfeb6a0418b301aa018e212f12e00ecb93044d99c4a9c4a84805c44ad1d51c55bd587b2e4c241feb9409051fcfed094ce41829060d4df45dc29d0ca01a7c654a048a80061f018604700ed07f5e663e3f4276062e006a1062ecbe4bd47d04a0183f7f75692b507e067d44d89fcfcc18b701a8018ba6242f82f4127060f8ad01f57f806355ed2ff2f119fdddad9bd8ac36a54a011e4201922060d11a0ba17f80064ec8cc32b92ff6370019a05e8343fb2e2010fecba8056d0ec8be8bb19899a818ae0fec948041f4036a5901dafec9a04182d2e15f7dbfec9a043f6e1201098cc6c4183f6b3333224225062edab459dc85ea4fd48a402e66e82f63ac5ae62a46646208421080418671610fc062dc03b1954132033400ec54505aa5e9458c007106d060b8b901830670069e96f906605f46d73c2a4372e120136f)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x11a90a1669060064e5dcdbfdbdd1c55066ccc3753731a41a16f3141aab0658c40c19f178b9da94b67b7f574a952a05b2ab68f77e56a1fb1fa1fc001937771547dc7e03e15a59e4ca4ae4192543b0609c18654ff1fb1fa0019b0064d9bc0237026e100064d51b528dbccec422e31771fa607dcc5670019343b07324a2487d03d55985d8c98ad819224384c18627701fa0019336ed066b51adbc5be5db4193d1111f30f45651723252bdc8eb95a04ad019200dc8548050d53ec182100193a06a8952be0dca74805fec1a774f52a22691f116e1f3487c917750018f42819a8064b8695bc01e1ad019be6f80f646647c67607116763613b3aa0660dcb62804ccd4dd4fc193706bc58ae546810669036a18a010dc86280478bb25442416e30be00eca85042d45c03f69d201a7c954a052909809e4006495b9c1bd0f4266d5c006491b981b8843c061c11c8d80cf85bc5b1af852f62ae2b2063c860dca868053aca94306aed785972a52817b601ecc1abb6ff6f1064ac5f05f40438061b1af9ec85f41a72064a85f05ed3a037219201dcfeb8a059805dd2b16a804356e306af81965062ed6e772be62c15a00dca72805a33500196e06262a16a06320182c060066a8191f798751310b8193a105b5aa0b90ba05a06a830658818b62240e7242770223564003cc3a0a24042e063c12f12a91c12d99f81860 (cond (Nat.blt j 15) 0x10c19471ea86cb95a04df0cd019819780ac0a832c4ae061e818b857226e26d0019a94e141dac1a39064cc1903b0187706c00196e0688933419b2066a07fdda0c89ca9381d91da8183a0705b25ba068809a01f8014c4001ecafb8b0486aefecb939041803fb692010b33b43aadb9ec3b07fb0c4241b62c31b06936d8a8122a5bc2ba066a108805b33b92b7203b29d2012b874a852a04bc0006798197c73c2f64ea73e064067f01b7377a3f806924ac4eb02ac25ae0723285c6f96013a4187b2314b300b93130500ecb95806a32e56814bfb2cc6411b9373323064e4512e7bb257ad6c465cb1cc6310019e0065d9cd8bc12e139019f07819f66ba3a60a53c1b6d774008654304fc418801508481061d08a8c370320064d81a9d76a12815a55717b700843200436a0ca011c18fd063edcfddfea172d2c1a84cb3b044998a10c6815e2b94310904d627a83cb1b0404a34b9cb943190512300019694a172b22e6ab22b0d5ec47c0065a1ca0b89ab0de01dd281ca819e24019e806ae81972484060d1aa803fb2d41daecb8a05c578564240065951f4197f06bec19bf3418e93612f10fed74805a576008621305584600b93230418305b80609818ee063b3fb2c42413f3a82cb1b04674da82a0442b27a70036a19201064f51d5ddc197706bcd49d49436a152011ffa85cb3b047fdda72e4c4241062c00 0x45cc5e59dcbccc9f6db90ec1001a237f57f37f142f1e53fd2ad0ecb8280418283722ab1efb54c93b076d7a4ec10db542804006fc40190c8c106184183f53b463db6e94b04db00067066a580698ca069dc196d2233ff12006e525068c41b780b90609539c032d94c14ee362060800324c4c176d3f7a7dc95a0418fa06d3ee00dc4350403b10d4147a366a75dc4b04d8d4fd4bc9d49f419f327646946dc9542090403259141067cc18e77e527f001a6278182a06f85eb019e4067982c01a6a0a2710807d7fb2e4641fecb94907fb2e4241ecbfc9b07b2ffa6c100ecb95053d94990e9dd1dc3fb24c6413a5346b803fb6901743bc3068c819781aa26e1ce8019f6066d01b6f5b838cc89cc8a51e90a94d13989a96f09c89d819e826b32b328542b90b0419e901db0e9003729c014f1067f537a1066e42956855bd5ed6dcb5b506294ac86b0cbc8994bd4cd4e51c509d1dd1d69f2cca814e400ed86506a3fb5a8106f896d8f065a002cc40c126f87dc54a056981e195324ec132a542cb1b0419e0013e41ba3065c4196716c0655795675a3a85c93b050abfb2d4e415ab326428531a0436a10a01a8cb54a04be819ba2fb16d7fa5feecbf94b06a32d0e8100196b064bd4fc1a3572d36b365069b819a70fed87805388e887ac0068941cc1a2b066adf95dad38cc956401afd066d442ec3bb0ba)) (cond (Nat.blt j 17) 0x4a87259086413b37b700feba60419b8081bfa060f01830069a8c8cc9005af325a85ec4b07fb10c641001d42c81820068e01c2a12406f8d5c81a34336bb2da8142f241afa067dc19ed066d47c82c17b52e58a52f55b54c54e4eb82061bc0068881b15c01a3256e3ac0d8531807b24c4241d8ec96a0763b256810b506e3aa06b4e606983617b12c11e53a03292eb064ac18a5eb9fc4b055e000eeda8ec6b051e1eb80565069c429d4fc1bb806a06addfd41a2d0f9066b45810fc98c65f15e35bf0619549c1894bce8c18610637afcb63109050e018c193c0af432430728631a0418c190a80ea4c9019418e93a75a15734bd0750760a4066f61f72528187d954a057ec192b3a02e33a1060a41a37001ab40a900dca420419a753f0640a106fa8cd9b067f419fb1c1c224b14af068cc32bd2b55bf5a500dba4205ea10a0006abd7848941ae4064ec186143f1f50ecb848056f86a509d4c281427310a05ad17d81928001bf806606f987c019bd06ab44d003729c81066814e01a647e8068884068b81a2c53e0c1936060f0183a62a1f41f03e806188182e2b2a75c94b054b4ae50001bf506ffc01d50801068a41aa7069844c07c0197d42f0e93732442b73763ce569565b6fed4a0418f44ee37adb6ec4b0441418f767b2f74fb18832b001afd0e66fc6fa476a75ec4b046377332edb94090403fb1141 (cond (Nat.blt j 18) 0x106a88fe44ae936dca8106adccdcf33f06ad401224ba061c01aaa1740c1b2e16612800edb9304bf938c18393f146f001c3d06ea41c2f1204b80666b258186e06c905c81b2a06cc01a340782bc0680eb1270688929154e0276a8ec96a040372e0810a10b17e8064915a14c803fb254142100b9842047f8032e54c17272483ba4fd33b181beb06bd41aad007540005d72a12312411b8210a4c6c1b65c31b05cb088801f332b6371220608c04fe081aaa6ae18066d5213f23b9019a81c3d3a95ea1f83f001c94196fb9e943a04acc0070d4186d381d504201069b18a99064c2c1edb643904e8e0ad90681001c2913e0ec0640f30b706bf0aa129120095313041aef06ec41baf060ad5d5fcd1d51ccfbc1b03cc193500c43230493e60f366600c4313043ccb6670c1ab36735fd5f9069943fa9c6012fc37d075324328069e8186e4f801ed5fcea36d8a810f137b2fa322069e13c802550941069e72d950e4132476e4e60dc982804e887ac0064b1ec01ba606b99f996e0194e840250c4c14e33e00619c1a75954c32b053b13a81a720c3a58f258b0c6c16a55f51bb001ba9009731305bf418a12e54a811e7002ec1f819ef283061d424732313a606e84efdf8d194012c07d067b8900cb9330428c4a82e41827068fc1c3106c881b20067fc19f51fa0b80689d7d53858c50e763b2da813018765603b5 0x16f7081af1062e47d46e5af4006ecc5a4f1bc4ea086b85c0183636d42b7a0001ba146d06abda9418751836d8860106ec459d3a01afc071901aa4570346e81a7c0b10b0065f0db8db430bc070b25930cac1068b419b167f57d00b1b8060b88b6c952a05dec006eb458d39003ae4cc106aa59d481b5c962109058864c2c10b536400ec93707fb24c2411a300ecb3404032e4c41006b81b6013c062a81ae20a2073c1206e941ba306cd01b2806a881a78069881a6013b06aa9de9ba19b92f0506bc01a0182800eb955055c45fc03b2d48116300cb951041ec18210ad019d018a606af81b620c1d418b6062e02841abcdcaf96b044f41a634f9003624538009432304dd40062881aba4b466667014dd1aa9ee0c82e53b0ec117726313c0699c1a3507500cb943054fec9439040061f81ab64b01019b45fa06ad01ab20d6e96e36bb25a810784c4d418674f147b068ec000eb9450419b15f706abc19af066b6d97b12c10a3266001c41cbf299c4f80d98206ce50bcac92d53ec1833001c67070241cbe6703bf3656725e8070ec4a9388180187817c7e4182882f44c5ec96c13e93aa936e0a81060bccf51a4d9403ae088106ae803a1c8014c1abb062b4d9db9f10f9cac15f4428001c6206b101cb966b3ba36066d06bdcc9032e4c6015e2070d5a124061c85d9f803a43b0aad7c8183c46e22d27b476))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x4eee9f2d52813760a7421805af000d9bc1b3306cdc7fc3b2e4e010a956e1f01aa00c1fd201b3506ccc2070a81abf56d06ca47bd1ec18b54ef00b1c1b3456206f1fc1b0060f0d9826e6165062c94d12b818784746e27e000a181b3356106e06dec1aeb17a092b418770c0062a95d10f019b8001ce44712647bd43b062ad9f44a91983b16a485d502817b606ce8eb03882a1086015af002069063b818e64a81a3560061c91b9ec9ee9fa9af01b760040681f5070a81b290fedb680418ee086a079c8ed4f0187046c7b07b87e86ba06dd00070a01afd06c9c20661f306eac1ab55651e522f062ad39c5bc8e92dc8b0186d1a2001b74065069a07c81bb82e14a4351074841cff1b7201b2667866c22a1b65a67e8b9421090419bd2fee50c241edb43090432a50a0106acbb2bee6c100dcb43041aa41b500606f885e01abf787ad3e4206ab46f4186537c6b17af001b6c149073e46bc1abe6b406f845ddd1ea17e0e1620b65c94b042d01a71c94210905ef9bb1aeb2e50c241001b7206ae9ac01cba648b01a3006d81c881bbd1731e66366346bc06bf81afa06be01a68069997d01c7b0bd4e016c06a814d84e9dba086e42c1a8cb52a0436a08601001b6e06ec0dad52281bb64c42410689c1a372b00699463bb1e000db9310432a4ca0106cbd1e41aa300dcb33041cac069e06f00072b41b37401cff (cond (Nat.blt j 21) 0x59d4fec18a506ba4fe969dd941cb90af0074212041aba06b801be666472c018073941ce306e941b3106cbc186126f5b7060f4b0c1bc93d68c25b35a52f30628dccd9cc006fc97073901b2e20e5ac073881ba429085cc2c106d0052101041a7e075fc1cfb072d0192c674062c01ab6edbfc9b0418b3579343b6e120139c904cc2b58f801d88401067c41bbf7bd87dc52a04043fb6a1a41101b74064e8028e072ec1b27060dc9956b41b2500c73030419f2067c1ee819ecedaf98b04032e40c10eda7480419e357f577fedb9090419fe00edb840401d4c0810ed8748058cc0081b76004060cc00c1be400206f94006ee82849d01a78499f99e99d81b661c606ce1be01bae06bf91c085d8c2811ac067d5457b4bf13eedb630905c9825ea5e806db163f6001d3622b3d9ec1b6368413106fac9c85819dc1ba307e0dbd41bab46d067cccbdef419bb16106d8419f15273f166d06adcfe41d3a067e458c85d0c28106da99f0060d67906d84206f9cdcd9d41f18dc19eb06aad1adbfc1ba900a319d01ec8a05f027aa151a81aa806ea1bf80227245f418ed061ac1e81b336f14fffecb609041ba6338721b60b040219d01b3c22406ef06061809fc18244c5e818ea32926b13906ce94801dc5dda801ab05b43f21787ae7ac00fecb3059bc1ce8062fde952986a55851941b655ef06e8cedc02d50941 0x11a30763bf7a3468070b4007f2818ea56406506ea01bee074d81a01b700cb9328041c6700fb93507fb6e4e4106c9436630db952804806be10ec1cee5fe7a856453e2e206d89ae17e01be0001e81b6b53b1418e553f06fa41d31954b32b041a600648003ee554143956706bc50e1cfcafdad41bbd5f506cfc187f53b0ca954804192a001d9306f95f301ba9103724ca01150da550842417f763b068ac1a3d06cbc007306c901afe6f06ee074cc1bb806ec0e93b6be5ac106ccc0071074a10c57071dc1ca200dc98604d5eb641cf906bfddeddf582b706ff5dcc5068bc33a106ed402a191016a06a80a64018b62c1b60063e8ecc5bc1860001b8b5e7501b7706cbc9dd3081aeb060fd7c4ec94c57ac1b35001ac1b5799219d8018f0063e03e97a81baa06cd0193a530001a81b00372590106f901d3b063a837258a015e35e500c930305fd0183a0e40dc952805cec18eb08de41b29343d418f306e95794193506cbd4ac006706eb0a6a086dc52a0418ad1c1b37edfcb8a0418f000190d62f074d81bb3073ed89c1d28073941ce3072801a3906bcc032d95c106b90192c42406af84e908d8a9dc0025909410b70bc06ba41ae766d62f06cbd4b7fb6d4e410ed8648061b6d4a810a86218056c41affedafb9b07b7f2ea812e8063c4061b118981baa073c97f96c003729dc117c5b9060fd6941a29)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x400bf40385f81ee19e98f18b837259201281c25068fdcf41a2306bcca841c2f242c42dc1d6d7eb5780cb2ecb93c31b041ed3a01a304e76f0069a8280034c0be0708dcec1af17e9576060d590a4c6c153c0a8642805a8c19670780ed862805bb21b725281068ae50b0c6c1002dc606de4bcc9d4182f002dc2d4663006780fa01bae06de1fa81f15bc19a0065899f83278fcb9319047845f41bf3070959d400b573056506fc81c24064f954219041d2f002071c800b248b063f42067d419f3067ac19ed06fdcf8c1bef06106dcc0081b6a1418b40f84ac66e002c09063edd8dd841bf5081c3d06ec53fcf841aa5002bdd881bf40c806cf818fa7a67b27e006d981b6406d89cd1bd1bcb2e7d0ec106facefceb81b6d001c3c074c82b46075d4192806f8003260c41063ec18f7301de827e06df58b470698c18f3063851fc3a59532cec16f80dc94280418ad06d8650f2c2c17ba002a05081b3906ccdbbc1d6806eed5f400a71074ca56c062f835be06ee88d9be1972e5281062a439000a506dd9598192c463521061d800a41a76fd0907a7068f41c314f3069d4182b57906edc00a30759c306cb81868441d63068f15e2e53242c106ed5cad8fc8c41b3b47d002841a99b0c063b1af0206cc81b2c6fe6fc075841be606ef95d9006ed01b626e83f80629800a006966b2c18eb6bb073981a390818a5 0x56f3b67f12c1fc431090401220649deadafc4077fd3f41db76e36e106adc1ab10719c1c63070fc9fc03e591416aeed8f96b042bc1be1431477065ac1ab973b062a5fddcdcc003fc3f41b81cee064981be6064907067e8196a06ae01a6a67a2220f500cb91304ee5181dedde418af060e41c63070ec309ce51d41bbf2af229001b1fc9fe0f895b43463003f01a372ab5f1070bc00fb651c90b041b65070b57bc0068078b83e418fe281e24077fc1dfd072c01bfa06fe15a52c03a83b69ca0166d665663076f81a75067bc1a39065cc3941c6763d63b0f10e60edba48043b6e0a010ed872805b0c1c3a3427247227f043b3b306d90ee800f4063733065cc1ab3069943060adf8d38c1875101c612a2001bfe0f3062732065c92bdc901ab20699258b0c2c11b67e14e1061cd50b0c6c1070f89fc0783c1aa5f9def50074b019e7068c47b419b9070fc1a616ff1418670819ff7213d6001e24783bc19e6070d032c1c3c1b606bc9be99881bb00b4edafc9b0419a337a003b5c070c819e4074a440ba06fa19807c81be45a50608000ec6c1c3b0678c1a69074a01d6b281c310086544046082e01be663e1f006f8968dff80641c2fa8edb6a043b6d920106ef72d9086417fa57f001dfb007642004219086014ec070c55f53b5aacbc01db00038c19f27606f4edfc98a041af52ee0a34eb7ef4ea) (cond (Nat.blt j 25) 0x1072f5100b9435051c01ba0281cb206bb01a7412920491af05a03b61c201061dd8932e50864100964210419610af5733760638418bb0b0076410805dea1b715281541c30b041b26001e3e1660b4065281e63251a43072ac1a6d122077f41da2081d7e071ac98c1ab777707b0ac062f40078f45942cc9079888072d01901df61ef6819a0072f81e35067901df40c406db01ab6141d46001e3c1640b2063201e611d19c1cb3077d47b99065fc1cbd078d019e3077cc6076801a3b401c256b7b9dc54a06e5370ec106da41ab3b64c32b041c401908481001e3713f783078f002550c414611e8065d5add1bc48c1bff004ec4f517079c19742bd00cb9450456b50c1ca146d070f41bfd1210f0068950fc99c1931071e7f2d0c2417e0002a04e836b565fb41a7d335b94c43b050f018b0069a83d4407f004e0298c5c1d74068bddf41a79068841a69b65dc4b04306fe040699a197712c1331075062b41f00135075883e81a01a263e7071c80134071e41e6706995a9d5dffb6e5241a65dc4b041a81c6d06fbc3aa14a01eafdb6a06a17712c1db9fc4b050c01b69001c3807c12d301dbe1b700c96410419676710658c1dbb4e80718c18230608402d95101071c01d63fedb649041c2b070a55e8036e50c1122510e91bd506a99db81860068e81a7a6bca86dc4b05cd6d9370ec1a8ed96a042190c601 0x400c448875dc93a0400c6d99ec00c198193a002641be30025018e000311a7c0099668001855386c0311aa59d41ce17e501831e06050d546bc977012506fd16a855ba931cb0b07ee4c424100c9435059c4501a2146d1146addb01bf01215a6943cb1b07ee50c64175dc94a059b40081cae0026e7003293529003072dc0143c418fa00614037219010040cf9c00c23bb00517e66700631ed8015fe4010182e00306a940081af8002072f4008a6f4002070f40175066818e01cb4069880078ac1ce357c57d005173634004172066e400c5c41aba00217006c9c0081c60001e660bd0bc16e06d077fc7e019a5063066a41ce7078f819ed481e6b078941cf9)))))

theorem ok : empty (outer blk 26 700 27 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 700 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v598 : CC8.value h 598 = h 2 5 6 := CC8.value_turn h 2 5 6
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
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
        exists_eq_left, v598, v854]
      cases h 2 5 6 <;> cases h 3 5 6 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v598]
      cases h 2 5 6 <;> decide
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
