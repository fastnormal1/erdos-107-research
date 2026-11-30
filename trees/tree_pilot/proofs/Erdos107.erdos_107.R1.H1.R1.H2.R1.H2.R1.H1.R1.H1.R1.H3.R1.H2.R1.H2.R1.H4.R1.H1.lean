import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,true)],[(2765,false),(1930,false)],[(2765,false)],[(2750,false)],[(2253,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013c05432180401200dc87080400610db87080401330cb8708040126076540804012407653080400ff0b96208040120076520804012c083210804012a07321080401280632108040126053210804012404321080400c03fb2d41003f03fc03b72c41002ac3f403b6e9c1002a403aea5410029c03aea4c1003d42f80372e00100300eda80040085002e4000033c100dca850400b600dca8004007b00eba830400e900cba850400c2c00372600101e0e500cb980040000003f0402ea6101002a403721d010029c03721c81002f0032e1d01002e8032e1c81002a803ae5881002a0032e59010029802ea59810029002ea58c1001e403721981001dc03721901001d403721881002a8032e188101107a00b9865040441e002e5d94100f00a976504006600c876304006400c876104006200b876104006000a87630407802a1d84101c5c0261d94101a540261d8c100400eba5504000000df0403ae94c101800dc85604006d00cb852040280261d54101b00b965604070035d950100194032e108100000007c100987450404802e5918100000003c100876450404001d951010000003bc100dc83204058032e0c8100900765360401c01d94d010000001bc100b9624040000002f0401d9498100d00532120402c010c848100900432100401c00c840810000002bc1000009f040000008f0400001fc1 (cond (Nat.blt j 2) 0x49cc32e196010068832a1960100990371d96010098832dd9601008d03f721201006a032a61201006982ea61201008b83721d2010098c32e1d201005c832a1d201008c432e592010089837219201008ec32e19201005a832a192010088037215201008d432e152010059032a152010088c2e5952010089035d95201007d83f720e01007d03721ce01008a432e1ce01004e032a1ce01007dc32e58e01007b037218e010088432e18e01004c032a18e010079837214e01007ec32e14e01004a832a14e01005c82e5d4e010079c2e594e01007a035d94e01006e837210e01003ec36e10e01007b432e10e01003f032a10e01006ec2e590e01006f01d950e01006b83721ca01006d432e58a01006a837218a01003c032a18a010069837214a01003b032a14a01006ac2e594a01006b039d94a01006a835d94a01005f037210a010038832a10a01004a82e5d0a01005fc2e590a01006801d950a01005c83721c601002cc36e1c6010069432e1c601002d032a1c601002c832a14601005c42e594601005c81d950601005c01d94c601005ac2e588601005b01d948601005e032cc8601005d8328c8601005d02e8c8601005c82e4c8601005c02dcc8601005b821cc8601005b0218c8601005a81d8c8601005a0214c8601005981d4c860100590194c860100588210c8601005801d0c8601004f8190c8601 0x100d9661d50e4100cb661950e4100e842f3b72e8a4100dfc2ebb72e4a4100ac02e3b72a4a4100cb3faea4a4100ab02d3b7298a4100ca3fae98a4100c9baea18a4100dcc2bbb72d4a4100a902b3b7294a4100c83aea54a4100bfbaea14a4100bf3ae9d4a4100bebae994a4100d9c28bb72d0a41009e0283b7290a4100bd3aea50a4100bcbaea10a4100bc3ae9d0a4100bbbae990a4100c80bee61d90a4100b8e61950a41009a81cbb728ca4100b9baea4ca4100b93ae9cca4100bc7e61cca4100b83ae98ca4100afbae94ca4100bae61d4ca4100ace6194ca4100ae3ae90ca4100b9661d0ca4100ab66190ca4100c85cedcba190402ff6bb72e464100abbfae9464100a966195064100ae661d0c64100aa3aea4864100a9baea0864100a93ae9c864100a8bae98864100abe61d48641009de6194864100bac6edcba090402e913b72e4241007e8000017c1edca909040275feba9090402e5edba909040271eba950904026feba650904026deba940904026beba9209040269eba52090402609863209040265eba71090401b9eda5109040261eba21090401e90fed9880401ec0fea9880401ea0cba9880402720fdc8780402700fdc86804026e0fdc8580401fc0cb98580401e00ca98580401be0ba98580402660dc875804027b0cb87580401aa0ca87580402690cb965804023e0dc8658040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100f9d8f2a0a81011e21dae4ac1012929ee58a810128a96e58a8101281d6e58a81011f9d2e58a81011f152e58a81011ea0ee58a81011e1cee58a81011d90ee58a810119a1daa4ac1010fe1ce58ac10109e19254ac1010ee1ce54ac10108e18e54ac10108619650ac1010d61ce50ac100ff618e50ac10119d0dd94a81010d21dae46c101181d2e58681010ae1d6486c100fce196486c10109e1d2486c100fbe192486c10108e1ce486c100fae18e486c100ffe1e54868100ff61e508681010fcfee1e4c8681010f54a4c868100ff21dae42c1010a0cae5828100ef6196482c100fc61d2482c100fbe1ce442c100fb61e50c28100fae1e54828100fa61e48428100ff485d9428101094583fb72ea410108c4fbfb72e641010844f3b72ea64100ffc4ebb72e9a4100ebbfaea1a4100fec4dbb72dda4100cb04d3b729da4100ea3fae9da4100e87faa5da4100ee0e93aea1da4100fc44b3b72e964100fbc4abb72e564100c804a3b72a564100df3faea564100bf0493b729964100de3aea1964100f94483b72e924100f8c3fbb72e524100dcbfaea524100bc83ebb729924100dbbaea1924100db3aea5524100dabaea1524100da3ae99524100cffe619524100ecc3bbb72e8e4100ec43b3b72e4e4100b883abb72a4e4100cfbaea18e4100cf3ae9d4e4100cebae9d0e4100db0d9e61d90e41 0x1017b36faa5a81013b32faa5a81016aa1f2e9a81016d96a21f2e5a810169a1f2a5a81016921eea5a81016f772ff96c1013bb72bf96c1015abaebe56c1015a3aebd96c10159aea7ad6c1016ccbbb72fa56c101390bb372ba56c101582ea3a56c1014fae9fa56c1014f2e9ba56c1016a4b9372f996c1012e8b8b72b996c100b8371f996c1014d2e9f996c1014caeba59681012cb2b659681015c2a2e59681015ba9ee59681015b21ee59681015df72ff92c1015d772fe92c101493aebe52c10148aea7ad2c1015bcaab72fa52c101280aa372ba52c1013f2ea3a52c1013eae9fa52c1013e2e9ba52c1013dae97a52c1013d2ea7952c1013caea3952c1009eb73aa5281011bddb2a1281011b5972a1281013fa1dae52c1014aaa2e59281014a29ee592810149a1ee592810149296e592810148a16e5928101481d6e59281013c21daa52c1013a61d6592c1013b139e1da552c10149498372f98ec1010d88fb72b94ec1010b9d76e0e81013921dae4ec1013c21ee58e81013ba16e58e81013b1d6e58e81013aa12e58e81012ea1daa4ec1012ce1d658ec1012c61d258ec1012d12be1da54ec1012b61d254ec1012c12ae1da50ec1012a61d650ec1011c619650ec1011daea3a4ac1011d2e9ba4ac1011cae97a4ac1011c2ea794ac1011bae8f94ac1011b2ea790ac100fadd72a0a8100fa5972a0a81) (cond (Nat.blt j 6) 0x4ca1e138126571e96532907a548424153b368e9652090612994e8187a653a05590dec329cc601317520a04210c4201437621a05c1617fa5084241e954319041d5086014e1e9654290405b63fd2a40e05f45ec0e22f41a653f3ff5fc6282aa798b0ab0ad8b88ef0191084032a148143a00ca8420418c18612a58e8185a963a054d558d4f5cea58a811fd53a962a0432e9ce010cba538047b07b8329c82010ca72180401c84041273721b90b04f94eed100ba75304cb4029d4541a75b94b043ec3cc3a402dd49c1217510a0485d5028155d0ed4ac1e96510907a59502410ca743805d29946814f287a654a069ee55281087410807a5504241015e8f856c0298e808c8f8c032a18815ef26f00ca75404329d4a010ca521805485d82c1015d16a8280ac85913f4032a1c810096325046f21ea58e814f600032dd1010cb74380432d0c6011eb437521a0799484241001d8e5a04af087542807aa5952410be018d772ffaac1018cf72ffa6c10159372bfa6c101783aebfa6c1018b4da372fb66c1018acd9b72faa6c1016ebaebe62c10189cd8b72fa5ec100d8373aa5e81014a32faa5e81014c98872f6a1e81016c3aebe5ac10178a1ffa5a81017eccdb72fa5ac1014b0cd372ba5ac1016a2ea3a5ac100cc371fa5ac101692e9fa5ac1016db61fa5ac1016d321fa5ac10178363ae5a8100c9b73aa5a81 0x153a621a043b13415320a04900ccdb2d2b19ec5c4e8c8d57b85bd095a8d2c17f15b840065437041f01e1d6a592811b91006624a933016c56b37a602d0867816e3a02325eb42236e2cec896a00f04ad0a9643804c0d7b860875438046d81f82a82882a579429ce01d4ea4ac175a643a057a0db41d0063c32a4832e9d6014a21673ab00ba92305d52a4ac10e736500ba943061d6a52c100e9645042a0284d16066c1ec4a1087531804021d4d015b973a942a041e81d908601085421806992e4ac15217299281315420a04e9021cc420173a621a04062b076e962109051c59804d8da07e96ccbe04d0fa99a0cd8780de8998fe8aa91cc2c9a80c812bc190eb8329d4e010ca7548054dd88681547621a0500087531056c0214c42015a9537642a04efc19a1329ce810076310056cba58c4241543762b046009643507a5908241007643004c5d0828107c3ab017e91858c0498da88d918c2899c0bc119419a16a592811b30854318041e5e017dd0f98b448ccd479d6811801fd9b4bb51899e818e1729ce811ea34ecba58c8241325387007543106152e4ec1339085410804329d0601417320a0405a600854340461ae017b592c02595141e965439055d968a17298e81e96432904be616990e810179d0c01bd8f4af50b97f43ccedc99c01d884016cbca9ee50a812e5a7b952a04cd08801c91a5106e))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x11f14232b566e3e543552e7353b30ac1ef4a5506fc6ec6e43f71ce010fdc7580403298c8187ca63a04032d8d8100cb73005d7298e8166373b952a05cf298a812e8106142a03fa59601229244b94ea48681010fc7f58c83e001ae87ca65a0432994e010f875380428469d94e486c1fe921090406b24f93a01bc1be3b249bc1ba0ef89a0fc0a885803f42a42a04901b8b0b70764308041d90c6010065431042a594e0157a550c24187a954a069ae552815032990e0162f4203b073a652a041f83a41f5301aa0dd81f81b93bc6d0f998a51881916383cc1fdaf89e18c46c91a1b984d94b43d40190c9c100642130450a90be0b20743208058da1d2a4ec16cfe8ea9d0e512909344f006bcf85ae47e460e163001a89e3700780f4203b41e53a46b06b8e8802ea54c16bf3bf6b712f1821d0860174a952a0431f5875b93b0450b362b0bd0bc5f74240be18380a3f4441cc8072019f53904adaee1ea5928136a0720621a83ba5fd43660a0ee0cba748043981c8695ac49ad890a2003a595410af0b95f34200ba0ca654804fbd206e0fe10021d0d012c1b10c5482c100b74a653a042842cd0012ec680ec97d50b9d52a4ec1087541805aa09897ecd805f10c8f8996b04f75e353100652110550d886c108752180421d0c60100a752305d2a58e81743a92b04fa41dd7f213298e8184ca53a04efdd2988681 0x14b73a30762108048a818203ae07927643427056483ca62a051ae0e994a8123ae965219051ce0e990a8173146e2f817ae964219042c415084201435210a046a59a005a577426a47c32e6e75a77a47b043222243e5e37e907a26e60cd9bbcc5faa594241ea96529047d402a595417203b96fa6a0ea95209047b7aa55024174b952a061ee552810b8421650b0795084241678a96e54b04057e7b657a23f1f77694713236bc06f26334c9daf96e1ef8cadb910fcba528cdbd5f1de5e9509cca44c4032dd5010cb7548041984cd8e0bc432d50e011390c1a418d0c5882c112912c01d908e90e8b904b14d0f987c9d4e58ac13730ba9758043f1085d82c1e642109059aea5f992c1015bdcf89f979d88d8fd6b5ecc8d07b1198be1ac41908e3aa58ca412ff6b82f900ea96505d895bddb1de0fe90997fc32dd4e010f16c032dcc8106130025948410b95218059e46e10ea6210906a5f996c126a3c2ea5d2012e1743962b046d4031d51011b065421090431d0860174ba62a04072f26f6306aa2292251bd25100a96250402a5494175ba92a042ea552010a7543962b05485902c10b4ea9640904ad007272675b05ec1fd3fd2a71b5009521304288cc9d6e50a8123aa58864100942130480bc132ea96429041f4ab82b406701af43b73ba92a04cd3aa484241ea9620905cee48681531620b042e8052c6fb) (cond (Nat.blt j 10) 0x12bc32a1a20fec848041b45e45c85f1db01b00060c96639060c12c18cd3e1ced8d4182a2764e652a5e06f149a6d54a857400ba90304680689b352d5c37d3b30cba858058add855e072b42b22ae2b832617e0fec8580432e94a012291ed521a90b05d8059c5e0684371d4e010fb75ca62a04484efc01c5f7fa5902411c8802fc1d90820173b162fe94209046b5d6a50a811a6001825258b1890a4ef4bf2a52ff734fe9632907fa590a416a23a7538642a05cdc026d7e7fea964904032ea50126101ff9dbc026194c1624191cc466e0cba87804fd13f89f02188420124000a9652042ea5960146e0cba658057e13bc599d991ee1ea596813ec0cba838057c1883a962a07fa58864157927127b5c3fb20e0101de58f17917897813060cc79488489debca95fbd5a53a52dc8f51bced4da5c76876050f860f29ca810abed9621904a94a9d3a5194a855d534a726d58b6722ed2e783ca52a0431ae585ec3a170742108047d84d94944f44ec017c0f9104d42150c20113113956f32d437210a047cc0760173543a92b045a432e952012e3a52b91b043d1012418076d6301d07345b47a32794bd3a9208c418273b50a027d43b27756b251cca26327b4bf73a73c4ab33d5b61f57e34631fb1ab2c01d94c0107521080458d3bc3c448446720f000654300421d0c2012c076862b00ca83204a72e5ae77d273 0x53fcbadae9b52bfea961905b12b132125fea643904a7fe7fc7f80b921080610e58ac113012147dfea921905cbcafc4a1bcdbc612ea4a814ad75ba64a04e80f98210842012ae2e01b8f6541090550a586c1604cc0061f9c85b959fcba9591e9ffaa4ca413c02a58d41343fcf7e7400258c80177a4fd0f812541176607f6a0061d53ddcebf9884241500398c94100e652504fa8d99ded2e883763bc1a11272b3123054320805d5258ec10ee75ba62a046bd486582c1f652109042ea54a012c00c3d047bc15a999b85d8efdeb098880ea12624494a002ea592010f2fea962905ee7fa988241ea9fe6b07faa582416647366bc6a266a4633f13ef7bc7a67a050e3396e83b31478d52e98a810e30fff654329043f7aa7d96c103d9084241421960b07aa7d92c10ba9428040061881999a418604e062f060a01947661067061bcec15914b0b88e88cf078ddc5f6ef6e16a775a963a0615258ec177507543180614e58ac1438621a046f00060f18a418227d8f54d06ad489d955f818198c183a4ba6bf4e00674323be1690cba84804c76c1eb2003fa58c100fe96505623027122f76c766772fe6532904ca041b91a61e237a1e90ca543804980df48948cbe588424122f01889fed9f0cc45ec58c8bc5f85c88b45c06d05b80060d1885fe9c798d53e9cf55d8ed9d955f1f62f52c1a3618ec18322b82b2)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x419a20a8300190c9410630a80643e9063b5cf0182456d0b5065061884b8eb418ef063a5ce8199cb96180194c88106196196a4ec14bd758643a05cc41b321ba52c1004142ede0a37cf9018e87377ff5680b0060060f44a4ea031ec1e51e8060b4865b942a05700025950c1fea9549042dc1fa59084241641f9a3bf0638dcc9fe958c2adb060e0490e8e18ea4ac177d1839194e50ac1fea9409050521940b0596ea4a810608c060b06386ba94a07a9be52c12c3f994ea4ac1779c8ea65a04072d9842109042ea10a010ba8638042ea196014fc6b93c6d3e5084241646dfaa3e52c10cb6538058eea4a810676620fec758041d4c820175cb63a040063c003faa5410660ba963804e9818aa6f97e152a07276ba93a05ff83a8da418ab06295bd83fb21e016e972173b009865704186206180183c06663d6374ed4e706832616f0e0fea942907faa54a4176ba92a0469c5edd2ea4a810ba9438042ea54e0117912816a0cb7308044883e3fa50ca41fe95329043fb1ce01529fea910904b65ba94a06595086410cb652805ce150a81666f96521907217a52c16e1ea8f96b05dd31faa1681852a91b0407a30ba65480661508641f9542190594aa46c10ba854807aa3e56c1738652a071faa1a81c86e95b0618aa46c176301b91d2f7fea9659040062a42b5bc1aa9ab9684bd4bb418a3525078738068521 0x1466065a9ee438818bf1ab42a7ab7fd00db8740402ea4881624064ec1921063f42f5be16b96a09ac19252300e30e40e900db732048f819839d7cc3fb5ce011e80e90eb46e1c18770ef0d75428043ae16ea52810ec00cb85005cc43b75fb216817a9ec8f96b0405fa23877d5fc0e70f10f27ed0f07e7eb8f95b043cb5fae1a810f486ba95a040066817d97c9da46c0f898887f57e0691f9c6a5e946843e44cc197a1235fc063d418f11fc5782247ed4ea3bff654219044844e08cc05f07671ae3e05f45f60fb085fc3d44c448419e60f9017bdd986b4efd7cc3e88e44ec03aa5141fea42190419eb00943250549818ab0667c2b18b068d0c82b418bf7771775e85283f6065062bd8e550a810750720a50ba95080596e90a8100952010418e30179dcf8694edc19246e9f964329042ea192010bb002903a42950a8192e77d061956b83d829818a316f3ee65ba93a0432d9460176d230555f1946482c10b751080480628c1a82948a87001e5d2194e8106b0e0061b5f8661484241f952109041942ea14a010bc0ba0028c2fd080183b5a40ec75ba93a05d6ea528133712854ba92a04894a23a431920b041d4c4201008e832d90e01543920b0592ea4a81100643a92b047f7faa48241643921b054c6482c107431080401c1825954210907d50842411eaea9f54b07faa542410f2421950b040) (cond (Nat.blt j 14) 0x12ae061e035d48601853a92b075faa168100197a6697e022743912966d285b5416e4af066cc182258db87d51cc4e4032d95011227f3060ac1a9da25950ca4143026e0a40ae0b712f0cb751804036dd4810b30d7421805d6108681581f45bf5faa1281061ee10ea4ac101981edc7f90c19919987dc5c47bc063f7b61fd42f6636650e60c5c00259518100863d7b41fb42d0e453b362fea95390448803aa55410fb63f66f13f16000965230479928019354647fdfea5209055c592e94a810648429990e54ac1018d9eb47d10998e96082b82bc9e02c02c46882c8063b6357ac1f3425639064139542f4e7f40e9062a03d44e83d9a9c18ea066591ec197f7ee0f7063d07810fc3c01972062c01ac2f05c890fa443b4a76ba94a044902afb23e52c100cb86005f9402e18d810d76428043ab5fb21a8172b0fed7580418f153200d62d7a41eb3fd0ed631704c83b99fc18e278e473065ddf983bc18ec1b84377b8068ac1885e55a42e018f00b90b7062f039c2e80064f5b30010840c19654109058a9e847a0fe83a98b84bc3ad9f018bf6cb470065d1f8c3b018e91b543412e0b20cb6428058bc2e990a0106898298036e1c810fed87805ec419630eb94ba92a042f43d42d01f0298192c063a3adbe52c11b1d8eb65a04182e0d854180490019326217781bf3f10e1625404983899cc18b64802a4c9c1 0x13d2d93f81a22061cc18657607f60b6421804f8002e191c176cb94a0610ae82c1197c97d01977124209280292c53e4186073b7f10086421040219098186cb94a0650ee8ac1942ba0b057b17b819710fe863ba2b04c59082810d863180406ae060949b11f9ac81e4206f1c6cc5cd3d19d8192d01ac5ab4182426b47d6bd0ba973804b905b019b1066affa5cca414a90d0474749210a05ea8b8c6d4186d2e94f0001d09adaa418202674796ad6231711ea1b44ef6a5065e80066e41cdaa1ffc9991e05a1ab1ab81a85c8ba81a46b06b53b819f20a2064a418610a36720751ba3ad2344b240197d0639c187f1a20cb654807fa550241443cc3913e0032d5101064c08065b83dbe550ca417a6ea6f95b04186ed8ea64a042c036108601086b03d03d43d83dc012d1ac438652a0418b60019af6a267e7f523c46e7c68d39018ff6681b00bc067a01837160064f419ea067901835061842801806ec1825066ecb0e100cb74004c0cb7408042a8e67006b0ef06e1290be064ac3fb1d2010bf0e006393b23e56c10019aa6797f023746913967d685f41905f92fc19e3060c8198df889528c18fa6631ab06090183c07b1690065427051965210904f06590196054ba93a05bdbe5950e416f774ba93a0432d50201279060a0036dd0810cb741805952482c10b81660fed74805d21486810e1064c616ea4a81)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x5952486c1002ad4c95e81a7e0638418f9060e01a257b80dc75480419b472106399cdc02e4c94175cb92a05d32e4e8100dc742043941d41af2066903a02f4077206600a9427042914ad5cc19ae6f956b731069e44b01b41a77063a018e0063e0186b067e8371d0e0153ea484241921ba0b0402e5094174cb92a041d03a50c41b1932e4a8106d0dc643804037190810fc0f3060ac0361918175dc64a0402e54941063bc2992961b2e5681c8ea96a06132e4a8154cb92a0501e565ec84a042efb3ea5a8100ec656043b150e010019e60706fd4f753f069943e190629818be063e018ac6bf6bb24f0ed741804035d0d010d7431805c0d7310806a50c424106adc192b9653109058cc35d4c6010019be0684ef062f01ae008fe819a433c0bf67d580066f419d3b81a64778060b81abf064cc1b83619520100764360594ae82c1865ba2b0418f5062edad1fc8a3773b0001893a54c41a35061e1aa4371d460172e0ba421805eb4196a6b56ed068d43a09061f1dc418270a721952e8ac146b75cb94a0596989589c19ae653ba2b0419750d8653804fca197292c107631080418ea6ab0196e64e0528068b838763aa5a81064a0025884c10d862180419606ab4ff061c818aa068cdd9c4885f59fcd981876061d0d21eb6192e8ac100d76440436190e01d7ea96a0590ee8ac11320b175db64a048b40 (cond (Nat.blt j 17) 0x40068d41b770ff5a65ee068a5dd819737ac0648cda95f018300652d047d441acc001abc0fe5a5066b1d069a2a58c82415ec06694021d8c417a906bc46917841b74552bbb6190a4100db86204196e964a52b041af6120067941a2f0688ddc01967063f4d915d8182a00a95410432e5520116a590ca41069b1aedc953ba2b0464731c186592886c1003cd5e978819617b487ba54a0419fc066801aef77f063d8cf55bc18b91ed0864318043945068b5d902bae57a8ac143dfea2109042da58e886c100afa5210906e3a95281eb9fa5b043fae1e010019f0067f81b601ddd43a15bd6dc1abd170064d8193c065d9ea41b751fd20015084412c18a00cb9428042881a32725963a52b041977ea52109046b9ea54a0445a801dbc3895a56c41ab716a063e018fe064d9e8debc2ac706db47dea50842410d8642804689a9daa41a2c068c1bfc7dc19720a586ba54a06196e92c1a5421090419e5002f1da558d6ac1ab11640a506799ccc18f2064a81aaf063e01ab97ed0628d8061a5a841875068d81a34009532705fa1f991b516c02e548417253ae7f90dc74180419f54dd32d4e81932ba0b04a0a60f674d863a045067b02f41c41d0192e723076410804010c4081432531ba0b041dc19eb002c94e568418e87bf063b9f8c77e107541080418f107d0ae0d8641805058c8281001afa064c835d50601 0x418e5061ec1931181be206a80494472f0b007600b9535043c41abb0b30e9865ca3b0539819be0b47b5001bbf06da0196f1675ee066ec02a5914107f4f806da4192d06af03fc1c43983a83a4006ebc1b66065b45957b18d0197b0668419b9060c81876064b00259504114400b9545041abd13e72a72c06abc1ab3127069ec4a029819f577c7a20eb13f0e34f97b412a001b63065a85897a419b6065faa5950e4106aec1b03958c019af063baa5950a4106cf41a30a9621090432d88601064943e91c93c2a590824100b6421042fc18a70bc7a57ad0dc6518044893c50c6e82c1069c9972d0e81001b39065804e16fc19743e10cb952806a5484241069c81801b39063f41bae069b03c437195201a954109042f5972e4a8107f066a42cde800069a04c96e4196e0713bb621068f1ea5efc1b271ba064d8df56bc18f906ce57dc4ed86329061b2e4e81069f01e886f30624876807bc12f5b65fe06c906dc1ba70684e15402195001066a97cc19fa068d81a64065a81b4edc1a387a5065f019bc064c8de56ac1a78491fea54290761ba96c11d6a95432906552886c106a81c1fab93ea2b06a594ca4185cb93a041a7501ecc4996b57d41afb1ae5eb301b2d067c81974065e81b23064a8dc568c86eb069f11fa543290488157150e886c106ae16274b64ea2b0403b21941dcfeb6a07193a8ac10a4)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41ba0233670068e419b1062f019721a677206bdd2141b3306b9c01508081521ba0b04500b9526052001ba8066bc69d8b819e3676066f418b8067ec189a07606706c84689dc01af70a006afc1a3576e06bcce068064060d01b7c22f66c069dc19ad4681032e54e01402dffa9082410b753b0b816c001ba5066b06918ac1ba1067819cc19ba062d419f87d707306406bf85fddb41af407d2eb06af01a3276b06bc0b060c41b7922c66942d066a0fbc19aa953a21b042d6e53a8ac1b65ea2b054e5086810a0452001b3d06e8019a717f626066ec19f369206e06070186c0a60e2060b19b81b7422766406e981a6f06106aa5fd81b720678c19b542846b068b41b7c0668cfa819a5065983fc02a484c10f686cb92a042bddb2e4e81758621a041ae713b963a42b05d72e4e8100ea425041ae8b95ea4b041c0184af802194c81061b65ea4b041a2b06ac6172e4a810620d852180437194e01d85ea4b041c54902c7e90842410abeb9fa4b04006dbc197616e5f563d06d8419b2066a8fdc19e224183b064d41b711585d93ce06aa81ae8082c5ea43068802b83b8d0ef163001b6e065d45b57d019e107813b63c0668c19a9061f819ab13216706616806af5cd8016c5f3060e4187d064cc2bde9ded419fe49ef5972e528116616773273613206a8d484006dac197216a5f1639069d1f8419b8061a41aac 0x402e885c10659832ea5a01068b018791ec1b82741ba1b50066ba06f809cc6d1ac81a2706df48c81bbe06dec1a21065c8fec1b771ae0a10d75438041e41c36065cc6e41a2a27c862ba1b05cf618a8100206fd8006f9c19ee061cc79819ea067b19b50c41a3a06889ad42841bbb069b89b9106de01b7606dc82fc18233432e50e0100a943307fa90ca41201aaf0a4079965ea4b051981c773fa5a81a96421907fa50864106f89ce190a81d86e94b04006ef419e41bc663068c0706db839daac1baf0688031b14ef071ac1a2a065a4afc1a6406da1fcc19f8465065b6a550c6414600e514006eec19e21ba66106edc19f6141b6a0b33216a9069881b667f17f706db01b36063ac196b1b5942ba1b04183e43d17b06a9402550cc143d0e2952ba1b04006edc19be0618c6d98f5a941bab23e067b01ae0068a81c419f20699019ba4210639c197d06967b0a507707606cc18206c4b77d77f06c881b26742bc1947060ad086e82c1066ea4210905bc419b197a92c163cb42a041b660fec63804006ec419b81b0637067b19fc19e6063841a2406b06307f07006ca81c52086adde41b200a906ba1ddc183d06e948e19d41a3e066d819773c6b038959838c5dc067e06e8819e57f616f0cb9418045c4025084415b9001bad066d06b18cce0cb92180419e7067fc199e07a06b06c941b01a0183867a) (cond (Nat.blt j 21) 0x41ab906aec1abf06f9dca81ae3061c81bb7063901c301c5944c7a550ca4173d1419eb0639c8ea14ae86c12e1228d8ea95a05cf614a812e9001a3e476067c5a001ffae548641067941bee068f0000cb95404197100b9523040069b01c2d06f889dc33139002d950c1275001a41a6a06f809d5bf41c2106ef81a64066d50f81a720708d29c6066fc193f062ec8b9b68ad888c7c52b07dc1d50c20100754240401d90901436210a0419a31f8069a87d806f806ff01bb9068fc19b04394a2060882148420106e9018b106ac01a6447f06ad81bb406ed81a300678cc75ca92a0519daa0196c067910fc1ae16e2538210a041a6806ea819af001be706ec5bd01aad061881ba1062b81a3b069841bb5067a01cab4a32019b6068b41bbf06780946506fb41be50cfed8654905afcec52940068fc1c261019ba066b0015084010b1eb94219042dc00698836194a016ba4a0001bb66ed06fc41bb0069b019ab17c06de818a706a981a3a06ea81bae2da0b4281a2606ee819b9461cea4ac100eda970402e4854143bed94329045f11a550ae46c1379063c81ab3081bfc0a8066897e81a3b6b4001bba00da86206197652c16b10a15f701b902062887d4b00f0728c1ba60698819a12f706dc0187d06e801a7c060c4025085c106fa01c661746c02e50541643ba1b0402e484c147406421080402ea45c1 0x418ae4e583a952a05da53e877a3a62b91b05391ce9cd18913e96a1d4aa46c1073d0361d4a010fed83805ce40070e8569bf1389bd81c23070941c27070a4193606c8c1ab1062d018ae067e01cbf068ebfa5486416ff073f1de41c2a4f406ea01af624021484416db801ab7068c81b61071e81a2c067f818720741240e50b7c65e94b0400ae070d966f84be6f26fa2730708d74ec06c0d7d82064c819b86e406ab52a81b2d0719819fa5528dcb8186c06ad41a30067f01b81bf7002b55066950a1be49c81a7a068b5bdd2f5bc41bfe070891f9d4b22b50c1afa0628c1b2873f4f0068cd2ec472b002b0c141a940669109dbe09c41a79068b1bd92f1bc01c210708c1a2037006bad2068068c8447d2b485a962a041b264b985ca62a05ca0045bcd2e5bb41bfa064b5ca41afa4b70628404019a04236f426d069d41a286f24b86ec064f01bfd06ffc1852f80150c0810b9430804f91ec03290c201067d5d72e928185cba4a0431d4c20106bf419ee2aa06a851cc192600014840810a521080419a50ca51080471819763f96ea263069ac19fe6e84ae6e206fd40150c9414b64e70065421052d819b8067d95d01bf53603f40cba64807fa594a412a6066a1be16a8007906fc1cb41c333c1cb606ca830652108053895570065b818ea23d067b0b941ab52261fb1f8001dc1a6c06fb8d06ca26150ca41))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x100a6522041be006d801af40095211040369954106aec1abe06b80196942900ba92506a4ee8ac15ff00dba6604032ea58106b898b036d94a01301c6136e53a4ac153e06ed8682d97a52c10dc6528047a0006906806bbcbf81801d70074a01d26069b01ae1eb5210904b00ea95105f99f918bc02a5498177d77b0ca652805fa9ec029032e98e0106fb01bb006cc18ea54a813d05f93b33fa5f2070ddee81ab73e0061a21ea50a813bb00e942504182c0ca542804f8d9c1932d4a81489846f400f779d075941a6106b901c76073cd50052103057fe951090403fa5541009651307f948424100e53250418a9061941bf6062acc06f801b3e06c921ea5468187a651a061ea486817265fb874a53b0402ea544106a8c19a8065e01976065e978bae484241070981973373060ec032e998132600e542504ea5ff432a50a013b663f230b64e92b048c06b000e634196477a77c87cba3a04196d065bc1bf21dafdda5aa886e2064d400e42c19620052105041ae006af8021d4d8177a77677806fbc1938069c0196a069c8196c774064892d9bd92d5bd070a96528045fe9520905cea54a816b97636a4fe9650905aec192e01ea5e9d6f5adc00c22b846a43477c070d400949800ba070ac1c29062068c819b206588192e72672443527f4ea06a9dbf97881a3a00ba91304c201a432ea1a014bd4e406c941cb6 0x5ee15d41a6206be01dbc072ac1ca76e3068f8a9c3b1d52012b01b82a327a2ff36f27b27f07198badab8bb89f01ba8065f40169073b42c45a8cbc19bc0678018223b63b72f806d9def95cc1b6326e069801af606ada14ee8ac1985320907b614ca415eb06ea81d70422100150c9c10f10eb07284a84aae152486c127d07180be49e4da49d400739c58c5902ac9a019ba3297b87fc06d841ab05e83ff066d8ec0ec4bc9fc1ec13d819f600ba940041aef06fd149437150e011bd1b606ac01b674632682f543c4287332a72b3002a01daf100214c9413f6a852109041b38530066d40073942944f81dac10036a1c8106eb81b745627b36e106ba419e3066cc19af32226106da01da117a5664ef3aa7a97ed7e9061d4df01c6e3392eb4a10065325041bff2e647e2f0070a4d8041c54eb064e818e6181bb3071dc98cde0bbc00a2072f84ec1da9074dc1e15981aa7337075fc1bfe06ff01c6c201ae70678419b1066b4c808fc5e13b5fcde9dfadf9cbbddbaa5281061c8e981b6f47e33e3a747c00dc74004b9c1c262b9100254c9414e7064d818e200a9547041bae071c88f8dccba8007d0769002d4c9411e50e85e93b52633ff06dc81c706ac06aa5e27e004d01ec1e81da206a801d78071954fccc1f06c841cb34c32e9460152656d87cba5a0402ea554100a52110402a5448106bd148c02a54881) (cond (Nat.blt j 25) 0x10f5076a81a2a00cba76056c01b78072b01afd2c1de5060fc186106a8c1aa5743b92b05ba0e85ae001d90081068a4182d5a1074884c15a001a8068243c41da65ad56e57906dd41ca90739c1ce307385df88075f81d66060f0183e060e81a6e067f01aa2069c01920854a93b041cb85a406bbc182b060a4182574ca63a05b941be77656f4072e5bc41ab467800dc74404037210010d87538043fb61201060a00071c01bb4066f5a981ae3005fc1d230e71a0072841b2c069d819f6067c8d94a916a418387ec7f43ec06ed41b7d3ed341aec5d8910ec41c1cbb064a8aec9c4b949bcae002a5514133312d3a374d853a040074805f4390a8419f3071f8a501bfa3f6362067bc18353e93ea14cac1bae4a327c65d842a04fb403619581001cfd1790e117a067c0183206ebc1aec27e33f7ee06ddc1c7b1c1ae65fe435067b0f98f9f63aa52813275a206c94dac22be066a4bdcbf4ac4bc0cb401780bf071e453c1bf333d27c062c1f910f2e4a811e92e70dc4318050e14868106ff001731740bb278067a8ce5fa01b7f3b3060b01ba97e67e0067981b3d00eda91054941a25441aff072a070054321040150c8c106b8c6a001d50d012b32b575da94a04ad8ed0c8f5faa52813b137d468005b01cf00b416d07288cc819bf0678c18253b93ba2fb7bf06ddb1faa5a812707e006ddceac1c3f066a01b69 0x106c8d8e508681004cca07489972a4e814e86e106c812a8873e4a95ae3f83b827deb6532904ac0013110187e06f942a81ad7bc1bb7072e41a2606cb07073fc5073ac1beb171061a01c7f67017d071f41c23076b018c1d695bb0fd3f26e01200719419a027d624623071ed98c26bd393983c4012f13006ed93b084f523db65e92b04ab41b7b069f83b9ce9ee53c89063b0b0079c4b84b418029c1a17b16e01bb4073a01b7506afc1aad069ed6ddcd9b7386818650618d1072d81c7a070d01bfa06f8a1e9486810f90ec87a943a05bc97c1cde1d6a4ec106ba9ae94881cf900cba56041979063acfad7f41c3e5fc071d18f074e6654a92b053b9ecc2fd3b1086e42c1421a90b05972d0a810cba428048c818e22a30049048d79dac01971063b7e594ca410ca642805cd418334b573354ca62a06d53a4ac1078dcfeb5a040077604801db528183b725060d41cb806e901aaf726865a92b041bb9076b818385bb069f0a064e01ce7069a9c9c1a2a2cf061a01ae406bf9aa1bc0872175a943a05a801ce84f300dc75405dcc18e400dc850061f2992810fed85804361d0e01060d800f60f5060b5691694196306abda801d28527003d06b83d41b8f5b306dec1a7400ba93304192f072f81a616fe063e43d81dab068ad5f81cae5aa1347e55255b8072e81d265a4068b5ae9bed5e401ac141b0d)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1388d8032a590100c2340ca9628040288c832a58e010082300ca9648040188b832a596010040708c00c1c3a003170061b80085bc186f01406ab01c3f0709c1e3d078d4a072e41c6f101d631b3071b418f0135fe5432904193d072d210e54ac11059c18a6075cc6b401c1c6c441aa9073e81a61070f019af3300c1ab5062952ebfa594e41001dab16a14f06a9c1c22078c01833072f01ded2b40dbe419b500e95250419e2063a81d23072fd2e000c1cfc341aa5070801e2e6ba0bd074881c660086521041b2a00207098406bcc1d3e00590a069e0187e075dffa595241575001da4163201aa006fec1e29060b01c3b0708c1de606dc00219504106af4d901ab9061a41cb8071e81d744b1073f019fb0c1b310649d4e57d54e1082810758c19aa001da1160141a7d060bc1db1070881c30078b81ce0072981933064d53fdbc83fb1960176f843921b07193a4ac16ec004ec2d41cf607606f897e81b81a8f076dc1caa06fd818a967b073901c62070a01bf006bf41a3111bc81b37065dcc06ec81aef06dd41af1075b94a89073c94852f0e852f41a2b543921b041c6907294ae020f11662b9268004e82cc1d17e01be03418a7073881a2f06cd41975281bb0073d01ca867906bec1c6087a953a041ac1db406fcc1bed06bb01b7206bb86073bd2e4df819ae071954c003fa51410ca943807f9084241 0x1073f818732fd5a736d06da41daa4f19790ac1001e01c81fc7b8032ea4c15a00ec061d6ea508641761066d45ba9210905ab8be169c01e90681ea07c06206d06c07606606407b20aa01abd180195094147e123071bda9c18ea06f901bb612265ca94a041dbc2f500dc654052b04fd532a4a81070f01bff0b30018df06ae001508481061b83f81c6a6a206ec5fbc027c06d6dd06306b7c1bc18078c1841d11078f1eadfbd18403ae51c1071a1a801bbd067f42e01dac076c19c258f90ac10618018641d5c81b3a061b01b3687a952a041860075e8306acc186a06eb5d72a5281006f81bc6f418660a9eb42109046bc19760b8ba9fe4b04ba480019d3063789d0195f59a646ec6e89439071843d01daf060d1dcc1bb6067d81da5963e52b05e8803aa55c107abc1d3f0748c7fba950ca4176e6ab06de41abd06aa41c301a0ba9fe5b04192c11f9c1baa64ca52a0773ee9a813b701e26d1b406500ea962050c41c397bf6e0060ec19a01a500a60c3526818dc7961b20788002ea194106cd01b2406db018ea06eb01d797e906ec8ad5d21886810ca631804fb4dd5fc5d72a4e8174ca93a054b94918aba590c641e965319041cf1763737065e81b7e06c9021908601074c1adc01c1a7e008071a80281c3b009071c80201cab007073c00181d2b005075f00101df2003077cc03c1dfa00f237063b40) (cond (Nat.blt j 29) 0x43403719420100a0ec1980e90c1d1b078ec1cb1854920b040081d37002581bfb002403c40081df00038c62354d69018b5076ac19b60030ad0e576ca94a04008f06ffc00c906bb8008806b9c00c1df900807ac40202f8299db2a4e81007073ac0181d22005074ec0101d7a003079a018f000307e0708400c1d00081e72002d028488cf076a4c0841f506bd819f0730001e82d08842802cc1f81f4180b80e36c2c1bfd0f0076e166e07e0075b01dbc06bcd972a4a8106f881c77070e83a5edd68439d68800a41ff07807b0b00b22200b12546be06fedef81df478af8c36a7e9076981ef619dc9ea6e5484241061fd523e3a7c6fe95a055ed6843f190e01060b5932a4a81002b41f81cc1d82b02947e87ec43dae41bf67b9077bc1a360779418fc078b57a4707bc592b906ac832a54a014ef074a01c6a065d4ff0ddd6846cc182a1bcc64e52b04196c1e1002a87dc1e81e47e0ac42a01cc288447d073e81d7e07bb962b62ab070f41b3706c8d1d8ed44c8bb93f919419e907bfed9484241653b52b050f52cc1ef5276177077805e85e18f81aad068e45e41d26077a8ed93ad18800a72ae0a11f54c03fa590110a9d1c8ec44b997aa52814a80fe65280401f006906b06e0740a207d0a306d1f121688f2af1418f206fb01b666af0788c1a2c0e7496fc1dbb076fc41e306ab96983fa50a010719019af 0x10020c1a01a2f003077a400d8268063c000899c3d98980093061d80083d8506a0025d198009a071c000c1e3a003781cb7003581bed003541b3c00444ea00)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2253 : CC8.value h 2253 = h 8 12 13 := CC8.value_turn h 8 12 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2750 : CC8.value h 2750 = h 10 11 14 := CC8.value_turn h 10 11 14
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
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
        exists_eq_left, v2765, v1930]
      cases h 10 12 13 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2750]
      cases h 10 11 14 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2253]
      cases h 8 12 13 <;> decide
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
