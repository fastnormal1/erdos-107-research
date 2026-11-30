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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,true)],[(2765,false),(1930,false)],[(2765,false)],[(2750,false)],[(2253,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013900fdcb50400b400feba50400b213800edba704000000cf040372e8410172403b72541002ac03aea5c10141403b721410021c044000017c100edc8304012700fcb8404012500ecb8404007f00eba8504012100cba870400ff00cba850400fd00cba800401800003bc100dc9840407c03ae600101d0f600cb9800400ba00da9840400b800ca9840400b600ba9840406c02ea5cc1003b0032e1d810028403a61d41001fc02a61c41002bc02ea5981002b402ea58c100388032e198100380032e190101500e98650404c03a618410110a300b98650403c02a6184100f00e9765040341f402e5d94100b00a976504007c00b876504007a00a876504007800a876304007606100987650400747c0261d8c100000037c100eba550400a300cb85604006700a985604006500a9852040500261d5410019002e595810018802e59501001a8031d9501001a0031d948100198025d940100190021d940101500a98460404c02a6110100000007c100987450404402e5918101900765460405c01d9510101500765420404c01d94d010110076532040000003f0402a609810000001bc100b9624040000000f04021d88c100600765240401001d948810000000bc100765120403c018c848100d00432140402c010c848100900432100401c00c840810000002bc1000009f040000008f0400001fc1 (cond (Nat.blt j 2) 0x4023d0fcb9680402720fcb8680402700fcb8580401b50cb98580402320ca98580402300ba98580402680cb875804022f0cb96580402640cb86580402350dc76580402330cb76580402310ca765804023c0fcb8480402200ba98480402380cb87480401ff0cb96480402340cb86480402320cb85480401f60a985480401f70b965480401ff0d765480401fd0c765480401fb0a765480401ec0ca98380402240cb87380401eb0cb96380402200cb86380401fe0cb85380401e50b965380401ed0c765380401f80cb84380401bf0b964380401e707654380401f20cb87280401b90cb96280401ee0cb86280401ec0cb85280401b30b965280401b10b964280401b907654280401e40cb87180401b50c765180401e00cb84180401a70b964180401af07654180401ba0cb83180401a10b963180401a9076531804017d0b962180401a507652180401b30ba32180401b10c832180401af08732180401ad0b632180401ab08632180401a907632180401a708532180401a507532180401a30b432180401a10a4321804017f094321804017d084321804017b0743218040179064321804017705432180401720cb87080401390b96408040161076540804013f076530804013d076520804013b0765108040169083210804016707321080401650632108040163053210804016104321080404803fb2d41 0x7b6d94a4100c8bae994a4100befa6194a4100e849ebb72d0a41009b89e3b7290a4100a909dbb7250a410099fb6a50a4100bdbaea50a4100debb6e10a4100bcbaea10a4100cafa61d0a4100dd3b6d90a41008efb6990a4100babae990a41008f3b6590a41009c772190a4100affa6190a4100cc8bf661d90a41008bfb6950a4100be661d50a4100ade61950a41008b08dbb728ca410089fb6a4ca4100adbaea4ca4100cebb6e0ca4100acbaea0ca41008b3b71cca4100ba7e61cca4100b9fa61cca41007fbb658ca4100a8fa618ca4100bd8b8661d8ca4100afe61d4ca41009f66194ca4100aee61d0ca41009e66190ca4100bfc7e3b72e864100bf47dbb72e4641009e3faea464100bf3b6ea4641007f87c3b7254641009cbaea54641009c3aea50641009a7a618c64100bcbb6e48641006e7b6a48641009a3aea486410099baea0864100993ae988641006dbb6588641008efa618864100ab89e661d88641008f3ae948641008d661948641008e3ae908641009c661d0864100adc6c3b72e824100ad46bbb72e4241006886b3b72a4241008bbfaea4241009f3ae1d8241006d069bb7254241008a3aea5424100887a619424100893aea502410088baea48241007efa6188241005b7b6948241007de61948241007d661884241009883f6a62010098036ea6201008f832ea6201009d83f2e1e01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x13acedcba490404b13aaedcb94904037e3a8edca94904042afeba9490404aeedba9490403783a2edca8490404a73a0edcb64904037437eedca64904036feda96490403a937aedc86490403fceba8649040376edc76490403f8eba7649040466eb8764904046442fe98764904047536eedcb54904037a36cedc95490403eeeba9549040377368edc8549040470edb85490403e8eba8549040362edc75490403fff9875490403fde987549040466edb654904032deda654904032edca65490403baeba65490403b3e986549040439332edcba39040437330edcb93904032432eedca93904043332cedcb6390402fdeda9639040337328edc86390403aaeba86390403f8ea876390403a6eba953904032f320edc85390403a2eba85390404232fcedcb4390402f02faedca43904037ceba94390403252f6edc8439040378eba84390403b1e9874390403e43af98764390402fddc854390403ab987543904036998654390403ef2e8edcba290403ed2e6edcb9290402ba2e4edca929040366feba9290403eaedba9290402b42beedca8290402b22bcedca62904033efeba6290402abeda96290402e52b6edc8629040338eba8629040336eba76290403a4eb876290403a236de9876290402ba2acedc95290403b4edb952904027beda952904032aeba95290402b32a4edc8529040326eba85290403aa 0x405ae876ba2b0405ac876b92b0405a7a9b962a0405a587b962a0405a3a5b962a0405a185b962a04057fa4b962a04057d84b962a04057b54b962a04057943b962a04057a876a92b040578876a42b040561873962b04053f874952b04053d873952b0404fb863952b04056e539876942b0404f7865942b040535873942b0404f3863942b0404f1869542a04056b437652a040562876ba1b0404eb862951b0404e9862941b040527875921b0404e5865921b040523874921b0404e1864921b0404ff873921b0404bd863921b0404bb862921b0404f9879421a0405634f7879321a040561659321a04053f549321a04053d548321a04052b427651a040539546321a040537426321a0404fe876ba0b0404fc876b90b0404e5879540a0404e3879210a0404fd217650a040527420fedcba90405253feedcba990405233fcedcba690403f03faedca9690403ee3f8edca8690403ec3f6edca769040475fea976904008aec0090b804e43ff3f0edc87690404e24f8edb87690404e03bfeda87690404be46eeba87690404bc4a73e0ed987690404ed3e6edcba590404eb3e4edcb9590403b83e2edca959040464feba9590404e8edba9590403b23bcedca8590404e4edba8590404bf3b8edcb6590403ac3b6edca6590403e23b4edc96590403a5eda96590403bf3b0edc8659040432eba86590404b3) (cond (Nat.blt j 6) 0x1019caea3a56c1017b371fa56c1019bae9fa56c1019b2e9ba56c101bb579b72f996c1016e979372b996c1017c578b723996c101bab6e3996c1019f661f996c1016f373a5968101b872f6a56810179f236a5681016b32b6e1681007b56ab2b6616810178723699681016ff23659681019fea2e59681019f61ee59681018bbaebe52c101abd6a372fa52c1016d569b723a52c1018a2ea3a52c10168b71fa52c10168371ba52c101aa36dba52c101882e9ba52c1006a6ddba52c1015af6a7992c1015a76a7952c1017e2ea7952c1016855cb723952c1019eb6e3952c1017caea3952c1015a361f952c1018a661f952c1017b2e9b952c10179661b952c1014eb2b6e1281015c723699281019a1db2e1281018ca1dae92c1018c21dae52c1005a5daea5281018a6a2e592810189e9ee59281018961ee592810188e96e592810188616e59281017fdd6e59281018821daa52c1017a61d6612c10179e1d6592c1017e97961da552c10178e1d6552c1017da1dae8ec1017d21dae4ec1004b5daea4e81017b61ee58e81017ae16e58e81017a612e58e810179d52e58e81017a21daa4ec1016c61d658ec1016be1d258ec1017896b61da54ec1016ae1d254ec1016f96a61da50ec10169e1d650ec10159619650ec10168e1e550e81012d76a798ac1017ab6e794ac10158aea394ac101582ea790ac1 0x48e97b84939950ca4187a543a0432d50e014a5cbfda5a04007d5003aa55c156a32c0660ca9648057c7a590ca41ea54329041881d90c20187a643a043f6952010ca9548051bd0bcbe72ff69a81439520a0432ea4e010cb6438054e4bb592e94a8100adcbbcca61ea50a8187a954a061ea596814d5075421805785500af1ab55e15915895814f83f21ca010fc8738043f21d2010fc875804f88de0bf8b906a21cee4ac187b954a061d2e4ec10f9875b93b061ee50a81625667633629863b92b0610ee4ac1853b92b043f218e010fc8438043f214e010690f73350abe9421090421508601e95432907a5950a415ad01dfb72ffaac101df372ffa6c1019a772bfa6c101a819c7b73e62c101bcfaebe62c1019f373fae281019eb73eea281019e373fa6281018f599f72ba62c101dbf6eba62c100263d01cc19c598b73aa628101abd8db2b6e6281018d18fb72ba5ec101b83aebe5ac1019a58eb723a9ac101cfd8e372fa5ac1018b18db72ba5ac10198d8d3723a5ac101cf36e3a5ac101ad2ea3a5ac1018bb71fa5ac1008edcdb6dfa5ac101abae9fa5ac101aa6a5fa5ac101beae1fa5ac1018cf236e9a8101bcd7e32b6e5a8101bc58bf236e5a8101bbf1f6e5a8101c8f2f6a5a81018a7236a5a8101bb21eea5a81019ebaebe56c101bed7d372fa56c1018857cb723a56c10178f6a3a56c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x61d6992c15372690087543049b0fa3aa50ca413f1427671009843104a98a919f9bd1bc018c185a2dab19e82a58c3aa58ca41ea9640907aa590a413e16bb521640b04321486010c18216e50a81672004943b1f536421a04c590828106000484489aa1b98ef01a1845ad920ca96380403fae54142c963e42b043fae1e012803f6e9411802a509414ea5baa484241163315420a04d07631080462fd66300b98c8198bf9084241136a7f92c1244f805e51334e520b8fae19524163e003cceb46a5927fa5952410ca6538044ef6ebfa6c13fc4e03e812e0ca95280432194e01e95210904adda9400ec06806a3aa1a2136ea965490400ea6b23e64bc66863600853210614e50ac14fa0afea94209059dd4e108681318420a041d4c420100cd4321d0e0133800fda8404ce5d5af7e55801d50d81007643605a9da8cb0714d2b4df46ac6a4ab58a447178ce94ddd9842e508601e6421090400737605aa36ce9653290432a58a011240ba6538040259084159000db86504a63b3bd3bf0cb65380418c032728321c860162c0fd872804021d0941217540a0459c69c01d08481e965409079508424163200021d51017b0324215e9f780250c8410720ca9438052e01d9086017c35ef13f87ba94a041c8cb17f9c07101e2fd0fda85805dc4bf83f6ea2015732578432a5960113a42e0fdb8780614e58ac1 0x10740ca643806992d4ac11f9011d18c0aa032a4860112c009421004042942b0c87548050b9cb001d50d0112717f965e64b04025950c177b1231690f712017a87a642a045951d839c3800423429062e42840321d48100c875404321d46010c8752804321d4e016ae1670639c18e5062e0190b897061f5ac19814a12f8f98cd8bb9485d82c1543762b05db82902e550e0100a95450402a594010c5b82ea50a015cfa950032150e010fc1c182a3e84c32e9960185a964a0616a58a8157d128791537621a043214c601005f8fc1ab83dc7a01902f41d0321086012e30c87318043843962b04cc5bb4017a5c1950dd88681317620a04150c4201005d8ab0fb818320bc0ac0a50096545065948424173a1be0fb06e3b80c764380432ea160185a643a0616a50a8143413700cba660439c3fd5ad59c40a04f1c8fdb6a06192a4ac1100c7dba6a046a4e0c864380458d5b0016942375ab599de6bb341ffa5944241965e42b04025949411b00c8510807a588424100ba943054cd0861650868132a0be06c0c7621806ea7f92c1db9fe4b044d868c3f71d60100ebc4f4fdc2e99857c52e4fd4ddcb9c98c90621240770630b584b921a05426a00c874404321d06010c841080432108201417620a04bb7aa58824100e9c4d48ec1e03d5085d82c10a10c874280485d90281260240131060e4ea5ffa1d6a52c1) (cond (Nat.blt j 10) 0x43f71d20146774c863a0402610054321049e92e25950ca410065423059a19880190c84176300c8654045bd9f02e402594d412802a1d54166267c2d00075432056dc4fcd653921b043bc2e8d17500875370403aa50c187a943a061aea5281431920b05bdc04a423200ea96304289ccc9b49ed1d4382152a4ac11366f45b02250f32640c76318042f58c6482c1643921b042dc016d0754318045a2590c4241e94310904380682192e8ac15f85a20cba9780400c5187bc1d9df06f07c000096547053b08c82190860100e96550403a59141e964209047a41c01d5082017751e9007f8490025084c100a9424055f8e8aa6e50a811771250bc0bd1f223f23d0be12e75c863a0594e50ac17e1007e11a87dd1c10f0f068063061f86b418fc00ea9470418b330d3d463d2c4e44e1dbdcf5eedefc6a61ea58e81204f170f8fe9632905cfe1e994e810a60f513f0f7146f53b1da84986f94813e84844a06a84f849deb3a90842410fd17123165ba42a076ebf92c1005062b18d84c9ed218ea4ac1739639542a0468956ac1a124598a38043f758061cc68802ea48c1875a92b0518d0bc32ea1201843a92b046063b418a34c0150c9411b13c5f11a1a9832a50a01421950b044fa192e4ac11404360aa1230c8431804ed50dd4868106f00186700ca96404032ea44116516b0cb95480459518802e549c1 0x43b818ae46075cb93a05f9c6a0c84ae8053600c87320418292ff0fdc73804adc00e00ea014c94e04ec2b14900321cd010cba83804187a83a942a0402bc96421090419772a2ea94219042fbe50842410b93753ef865a94b046f8b98b90599ef87ac32190a010ca642804ba828ee1ba52c137b4f9133653a92b04187c75c843a045d8aa0daddac32e90a01421a90b0402b00ad0ac0ab0a02ea6c3a4998015084810619d062d1b51af2480a92f96297b11a007a1a31e9fea94290509802590c41427062fc1871164061d46c05067eb864290618ee8ac11be1a70c863180407f37af4ad6ed1b1060f46c002a80786261a876c628159e0ef831362bc011c4b28017775ca94a05e9c5a0b849e80643942b040190c8c16ea0766726e275c864a044ac5c81d1e8c1ccaf4ad49d859002a04f2064f8ae01c0193c865a92b0432194601659421a04688ecc5b87d43b9dfc4c4ae4b9c4d13850f9643290432e9d2013dd0ea4ac12a01b926f874a92b044f031d086012ac00c76440404e827600ca873041c4032a198106f071064c0025508c15002550941ea95429051065ddf9dec4329952010c865480479c8e0a8cba5acd3065e418231028448dee4498a643a92b052c832e99201009b002550d4117100952130550e486c1060841d90c6016b077eeb86529061aea568172a5e6531920b048e85b41d0c4201)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x16b546f2b11750fd7ed5b1067dc8c5cdcbb8ad82ea596013ea1a91ac1ad1a3060e9ad95f15c93886d86b86bc8c86d03fa5960136f3653730cba758042f07b5d6a50e810bc0bafe94329049cccea1d2e4ac13280bc1f63f300cc818365ea062801a2f0fd5ec226060c0abd2a8a0095433042e50c601063d018a22261f40638818324aa1c9cc8d5bf88d8222c22801680cbc32dd4e0106289188b902f8ee06ad18215258ac1061e47e214e486c1431620b049a0032a1fe0f50689c02610cc1061ec7b4182b4a3063c4182d5e11e7066b42e50c2015e22a50609802ea50413c1863a942109044d08fc187285ba42a044a9643090594362681a100e654504e8c0322061c003aa5941ea653290418a0061d02e990e015e51f67ed1f81f937f3af653e42b0769bf92c12270019bc56e2fc067ccd5aa0f9009754704d06c974210904a341807a0187e38f230066c9f411c818be4e806191b0e500ea945056cc03a5504112600ca966047dc0290c941143c0d816b1fe2196e92c1875a43b0418bc0fc2275bc32233c0087641047d47c87f48e07f802f2066c8bc43bc18e55084241061d4026195c1009854706610842410084325053006432505100943250518c18af221316948c80258c8410b54b84b25625e27ac5a612c1fc521940b05886502c1062806a12c83ac4c3ae48424100b93250462f42fa1f9 0x4aec1ab0666670063d818b21b60a8653804af4be17dcefcfb5acc3f2a1e012aecafdb6a04ad49b405fc06a8c02a1d4810ba87580432a1d601062a418ad067b97c4ea57ec18616772740a87428052d2e1fa52c10eb36c0a76428042a190a015efeb86409043f29d601270cafdb8a04bb4d82e1f90ac12612a9017c17d828c18ba06288183206d4b4382b86dc53332fb0670641f3060d17883914dd90a810ed1b422c0b20658e10e90ac10e185a943a042c4037a5ec00421050419ff07900a96450418781f3065c81924063e8cfc019080410064211056b003a55141260ea6210904f900298c9411f04a5062fcbc8193b875a63b0418742eb5ac26023f00dc578c1d81807a87ad29c18756ed062b418bf2e9135617067dc99c187100ba92604d0054323066150ca41337543962b0418a53bda96210907faa58a41236853ba2b047b003215101543621b04197a531620b046944912c5eb43fae1201061e2e1fa56c16f71b01bc00d90bed8e81a531bd1be2ca5ac151e8af04a08e84d019ea061a1b8018a0189061988d52d0be84e9da8454ba92a04b94efcfacb9bf9950a411803612f86375a900ca9560432950e0176506794183f26545ba52fc18f54f7fe6210904b836a7f9ac12e0006fd39805ad060fdadd6ccbc041ad1a6060f55fd3947a86c86e86e00067e8ce96b0026194c1060fc183d) (cond (Nat.blt j 14) 0x40006542504182a06b9d1f0795ef81b90b81b4fa92d03a419599003ff3b6278242881ab106a94cd42a19a402ea5501065b05078061914e0ed0cfc43e7954e62b042e950e011018221c5066c9290dfc2fc38003fb141f81aad6650755353b11bc0ca874804186033b069f01aa01f4774063e91a91a03320082b42b86c819322e51b70b10b427c00ebc7bc2e40069f830b60ac37a00fdc1e849c8c0197b06e06b904069f4cb4399b0a03be1fb5310a32fd26346700a96250419be27337585ba94a04196100fd01dc1ac1ae1126124065e0606bbdab8ba038c3bdad0bd08d55b15b819b8066f17887f0193e0ca863804c8dbfdbec02ea194100da8650560fda87805a983f0c8cff90e0bc8becbe803ef1224cd94ed87cc4dc03a611412f400f984504fa002a4c9413bd0ca8428052a5062f65ba94a050eea4a8152d066b430ba964804062b63ba92a053b92804b0798fd0fc04c032d90a014a91b2064bc18eb3300c764280435d90a011f50609cfdc19ab75cb43a05d76d8e812a40fed75804eaf5faa1a81ea8f94b040501aaa0f32385355376210668419a50cba878058ea50a815a92f40688832e98e010649019262e76e636a2e50a8186b942a04acc70ca86280402a195010a8652804ec02a148601438e6521090405fc3e40ca85380432a086016ae464218540a04c84057c063e019f5 0x403f7238843921b07fa484241b64e92b07193a4ac1dcfeb6a0437190e0101df0186c5363b3501a2c068817d11165471010fddd50b5ded1c839c32a146015b07701e83703fd33319d801824274758643a0402190c81538621a049d01a3b3b00713ab0619c18a73af0ca83180406e34705ab3f827177546c00ca87604197c46d06cf42e81b4032a1901009865104accdf519c706d8c19f632e2fc0fdc6580496697fd061c418611a70fdba780431908601069dbfe98a050b31b6e128101db119518c9060f1d6108681008642104e85961086813bd067e41a67731062a5784371d4601068b3a50c824175ca83a05460c8281061d4075ca84a05db2a12813213b62f4060e806af06a901aa806cd82d42dc193f0658c4a1bf5a9d0e1ac5cb51e5fbc2a1086013b41b10a8643804f8959d5a429d08601379007432104a2be1419252f643a862a057b832e90e015355eb0ca421804020af418fb2bf2be01a982dc7d5420183c00754250401d508c10ab0ac064d001d4c841069e19ed0b11b5f8fae1cca41eb8742904a98ad0db8ec579cbb02a1886012b6063d0ae0adc00b034506be840e03f61ef00e9855043d509d9c032a1520107047f002a1d520106bd818331ff3ab5e10e766d06e0ca982a150e011ed4bc4363f203a6150a41008542305081fe432a196010ca8438050d5ec4b810e188681)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x106bc01924068c1cf9ef01b76770069b8150842010a8542805fd84f3a594c64157d0a87538045aba59086415f75f55710ca54280401660ed102a5086016ea06ef432a1c6017a1001ba04e00ea16314406f980259508106aec1a63068d419ff4371f0ea95409049fc5c529ca882ccaf418fe4b94ec4e84f20b42705320648848c1a727222732794819f446e0649804bd00954270418a813f06cf8506edca9cec06acfd8f8418ac062a88bddf18d03250c6012b83f13e12b552552306bb44d41a7f2af272060d4dc8ef98d41a7306a8c3233865ba2b04acc8c0fb48c4ed8027c0638c8b819bf012e1ca43884ec2e8306f9818363be060f10d50f84c89e9ac8a083f52063892882d53a80060c5bed6fc642f46d2ad06385284aac19bd4e52b036e01c9c2e03804e428d1b02d5086017a93c1b220ba8748043e44b418fa6f86f65ee0cb7438056edd6ea528174ba92a050a4032dd4010cb75180468835d0860123764ba92a0419c8de12ea4a81067f8b905063d10cc8c484e24e000db75204db83b11db5faa1281ea8f96b040438501b30062a006f946f43d2e006bb9e941ad785eadea56fc025909c14a14a34795d10f606ad019b2412c92c12f92e1b0f00ca86480428818ed2ea4353828d972a1281eb84329045ec3fb19601096063330062998564685bd9005e51e85b835a3569066a773fade81 (cond (Nat.blt j 17) 0x51dd2c8187317e7ab1ac56453a06194ff41b751b70dc7538054e08428106795cf2a0a8163ca82a05d72a0a812a10fec638041d484201539067b3fa508641b65e94b07197a52c10e40dc6528040069844e018e91a006695dfda66306f0076426040539077071fc19c580197f2f606cfde065c54a9be46ccba41961070f4f069c44bce5225ad17e0668ddf4d0639420658c7c81a3f60053877c066894856a3e550ca41075071f41b3f065dd0fc1b3d079069dc1a752e93362f256b06a841a6d065fd3810d484281543910b0614ae86c173c852a049c80371cc814fd0fed73807faa44241ea8f95b0618ea46c1170014b41aa94cba141f62ef32c2bf53b001aa23a9064d8bc418b853a493d819b05be006941933070bc1bf8132065c46fa615082411269854219041a7f0c75438041d50c2010042100041d084201064bc1d904201068a84845062c818b0169065ba192e86c1862ba1b04ee50d884281001bf306c9856e01819a410371d0e01533c7d965a053a004fd06c8c32a1ce016bc086210807aa5886410ca870805cddd3218a8174ca82a054e549419714e174cb92a046fc196273a13ba82b91b0418e9438210a043c8045de5cf53b818a71c19791952a18a811150e18ac14ba00985420439400e81b10ea57d001c3473806be13a418a2076210804197353a862a04294c420106cd032e94e01 0x10ed0b13a633d0aa4f457e42c33c0ca754804ce98b000f10b969fdc1ae3495f8f1c3ac21084201090e1da01b24016c4d8580ef06edc1cf70096213042dd7e89e41af606b881ab24819f6066e01a2c36d2f1f6a568106bbc2a25950c641016b43ac1cf306ecd40b37f1315e090678c31cc420106ab01862064981bb60ccf3a55086410a35fb42823f07f016a9ff01aaa06cb8306bc17d1ab8de93802c59814a4ff0ffc1af60c85428048b5aec39405a829dd1da21cee8ac17a90688cbb82b81aa9c7da96a051dc1c797007f75a50ab06eac3f71c2012e300c870204b84f7e115d8c19ff0aa5eb016881ba806eb1fc3faa552410ba975804406de01ae67be873a92b07faa48641015f5fbd79e1eea56810a33f1753962b0407ec7eb57a0b806e801ba4073802a04ac1fc7d1d99ce819b2066f15ac9b4329d4e014b606106bf42c492e04c1af507f1e30a0206f9ef46943a0d986c81ae537b3c35d50a012fe5908641378642910b041c695a45aa73c862a04ad01915801941983b614ea46c1d7ea85a040572732079738542a04186b00ca856042b419aa56d5a2060ebfa588641738642a0559c2a81aa267875a964a059f41a210ca840804db831d50a010084201071f6e9681a82b90b04a9c50159c1b6d06c7332ae16e067dc1b711e1066a4197f066841b6f063ccbd01bef3419ab06d941ab7)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x106ff01cccd41d0cd01834078069d00072c41bfd0c4a7ae1886417fa06cf81a724260019a57af06fac1a71060c40072b81a60065ca18aa46c17ad125001dc186812e06fd01bf60f6781ae247f333071d81cbb6c1841a6e07268c06c1419be55086410e71e40e45e8543a92b0428032e9520132a639001bfc074c81bf6061911ec1abe06fc01c7232f5dd069aa14ea4ac10853108041bf006c06cc01ca6072a01b6e15081a802ac43330d7e0c9d3f4cdfe594c6414675ef001bec071b9306fc81e94b8e4f94fb3d89818f40179c1c6d06fbc1bf106284cb818a3062950a0fbd6f13cd3dc18f300183806ae01c6c43843b7854652b15fe062d04889a80060dcf12306fac1b1306adc3ac1be9071ac183d3284160698c19d5f81b2b062f60ea54a81473072801ca206fb8c06da07063900321d5816d1883438753a92b04ab57e818b00fe266017819de1d6e52c14b14b2eb9421904187d0628cf9d3bc1b2f063ad1d40060c01b6206ac01be206fa10a41d001d50901673072c18cc1f97c7fa548641522e965219060e994a810639018e646c470525061e13ac18e032346d4ed00182b0c3dc1bbf0601c1aab0bf06ef41c3f060c4bf04281a376c1aff468072901ced3c2c42b90c10919be595086413b706be17b00060a4506aa43d42f41bbb070f5e060bcbea0ea58a811c1a34465073a8032a1c41 0x14b7ea95219052a8182306e95aa56e1bd6a594864157d060c00062bc18b50054213050778441ae4071801c6206cb93acdfc1c01ce200a8543042981ae5130873a52b052c4de01ba04a56f00a306de846760a0060b15e57b97dee1f952c1062f4b5b5ba9fe5b04962f67c3770018a906ddc1cbd0a20a806ad418af073ccb072a4600ca86104fa0021949410609d5d1d8d7a57c818b9062dc02a549415b0629643952b04dc91e19dd3a4472d140062901aba4a947d6e8072e01f418aa199d19803901e18ac18243715717605e65ef16e062da0e990a815ad4e7db9fe5b05cabf950ca4101ff9b12d071d41a782734c062d16b070dc1c350b4073a5e066e53201bb11651c656014dd1d8c212c06abc1a7706bfd2ad537a00580019084c1007642404043127206cb418e1001c30073902334371062f81ab606be9f981a7e13c06080062706dc41b2d7f537036e018997066c82b41ce21643b62c1868101b2c068c002a19541074ac1b7ba854329043b41b3c0188c5842a9420186706c8c197d069b4ecc19af1223be137008652404ed0f9dea801950841546210a041b223f90c85408041a274b62b20ff0f9021aea4a8142f06d9c0072e002a188c10669c1aed2875f01837b712f2c1a7d069ad1e52c5952a4ac106ce80071fc1d3f070841a39521065dc1a774f97fd639210a043218c201001868) (cond (Nat.blt j 21) 0x41b3007b06706ef85cc1af063101a9c76a2068cc1cad07b7e31ac061ac18250c1b2f07a06ef41aef6301720660692ec86a954a0470056a0079545ec9ec6b418e11aa0608c1a317e11b90a6076f10dc0219484106cc01a640052102045b8ba01ca562c06bb41aeb865ba1b041bb8001a3506c9c6d400c3bc1a740642108045ec1de50729c1abf5a70733deecab49f10b0a987ec9f41af706aa41ae506b9d9f01bbf4e4628069ec6b14d41aff1a11a9001d3e67e67d072901ca607239ee81de207306306c987068a81b24061d0021884c107067806bbc1d3706f9c1bb306e8d0a832550e0106eb8186a061881ae40098655066150c6413e17104bf528270658b989a9ae552812be064841af96ed52f1360be3b86680018ea678071f81b08281d7300a954404ef8193700ea955041862ea54219041bbb17a641abf063c418b9061a61ee952816be542761b055852f818a5729ea9651904006fd42e550a014be0758400633deac1901af7071d54381b614cad0c102a550e0106ea9c885f9397995086412632656f1668019ac1cb3441802d41be206eb818b814183006a9bae548641666a8b954a04ad09a018fe67c438652a042bc0701bae16d00a87320418bb6a36690fca738042b0b9c18380a8743805888d597001d2dba952190418e90609c5a00662062d1600a95400418bd062949982ea55201 0x16784f1fe52109054d76a7f96c15f366d62d7e13206622ff66706ba406ee065801c6a0788860e25ab621950b04e884f81d796fb06ea57cdba01c8480cdd591bfd4e04065a4193186ba54a042b4c9568ea54842410b9002f81ba606f06ef0cbd606ea19f80064edba42f41cef06c0a42108042d084201641ab106abc1ab3601dfb1ed31c0954308043290c2010cb4308056e07d14ecab4187e52f064b84d47acae823828c1b6206ed80073b4194842011a308521080480ad06a84266d0a2068fc19254f732601b83aa54ca4100a9654041a78009653305c957c00078882c0010c41010c254842011a5069c1f00a077b5c1b5072fc2b4907907806eac3b41b631802a54981081ac0064a42ac7077072f48077ac1d83ac1b61684986cc79d4b94883874a52b041aac2fb6b106aa8c80ab0ad0196a6e876a06e0fc0019275f406f9c18a743c76b0fb43b4776ed06fdc0064981d30064d01a7006ca032a5d201061d5d0e546c15f101ac421b7503120072dc294196b5a56c1aa106fd56981cc1c23061d4186706fdc6e1bec0075c1ac019224c25084201069ec6ac28df0098623045076ad68980098541043250c2011a117706e009652104186d061f57a80068d81f9a7e606a102bc1a2406498abc2e950201086f42a81de043b06cd47c05d01bbf63206bc4007c0686020ad06490ab41cae7e4))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1066e56cc9ad6c81c755a60c1db30769019fb73606ae4cc029d9bc1e3a060ce10e54ac16ad072b0bfc18f001ce44b4f072cc19b75b1269072d450711128c032191010096425049065ec1c67316f41ca9063b475bb14601cd84a8c072c019b45ae266072ca1ae5528106d76373d211a9af01807065e41c650f6296ec1ca7063ac500a965107aa5942410678d085942c1070816d81822060c8491c001a44943841cb1071b4dfd950842417b05b43e80019a10798c48c5072a419ad5a75a657a0708418bb07b078b8f5b532d001ca8066b01e3f06612207288aed4b9a96e954a04cac2ea58a010e3065c14d4dc400729c1e3f0ff0bb005421704189d547621a04321886012fb00862120549d886812419b8768734065c0ddca0be563324201bf819ab54983065f9ae919819aa00ba9530418a76a1583d80703e02d0186036937900ba867042eaa2d94a8106299fd819ac4d9d5ac83cd9e81afa06bf8de159c006fcc1da7060ae1ea5928136501bfd70065213040259490172b4fc6a2ea52109043c02b0bf41c726a4066b82d01c6e063b9c901d32065e01962065802a612e94a810ba6218042e994a01069fc706a8ea5b94ac15e306f989da6fe5b043073c41c6b3a1ea64329056fdfd806f5343a429418315eda96e54b059b199c00e70b4068b41cb57212c28c182f73b0ba963804cae58f94ac1 0x153e0b5067e419e1381cad13e3c3c419fd0bf6a3072d4a072c5c8c1af9067efaa594a4185b921a057cc2e54c6010b95218041ce7072d7aa548241fea952905bdc1da97f742f0c85208058c819281e766142f4305b453373806ef10c41ca806ca0182c517620a057a0006bb8b074b04072a8aec5a019b81351245350096546041fc025948c10b301dc42a459419b51322019ed0ba52180402a549c1675071fc38c1ae90ff5300749c0194c84106eb85b818aa06ed8021951810086541055954941c36073881cb6431520b04196f673004f83e94ac28818a6401c3606d381e74074b866e212950842410819e5066b41f84a81cb307f064bc0066e84f03e028018a411b81aece0086424041863762070cc1a819396a6079991e91ecd94183b070e48060d61aa50a810e15a10709000789419b707d2c1c31068064dda901e640b80694761390f5366072ecfe0876033b081cb7301ed9e4499be5ee419a93aa01d90a2ff07c1380819e0066a01a84941a43bc0066d41e2319cf890b66ac2fe07b070bc19819356a206bbc4dc1c3506ccc48c5dc1e2706fb7ad484241843b52b04cfc1841b350cba86804e9619294ac16f35f607512d001dfe1320ee4ff076101c2a0610065325041e67074842c01851b81ae9077a41b7b06cfccc81ca75f46716e486b952a041c70066e80066b41cc4bc3ac1e6f441cb5) (cond (Nat.blt j 25) 0x13f6064d41a29065f41a75068e5fa81dad0a87218050ec1e6e068b9993a5c84241072b42a1d4a01009732505e062859525cec100544ed0015066c0053dcfc0141b2c00506cb40181b3000706cd402c1dac00a076b40241dae008076bc01c1db0006076c40141db20040779c00c1efa00207bec01ac06f075c1c6c5ac02a550811eb0d9c81967073cc32948601736060d00079d46a5816830510cc4206d8c32e5001a261a85dd801b32167601ca6078e83b17acfe57b02d11e819705f162b5ea5ff001e7308a0c18bd1c0079c81a24069075a89073981b2e0098643041ce7865b92b0469130a954180458839c19f97aa0a86548041e3a06d89cb99ac29818325f9006844f41905c8dc80210c84106f801a2407590e88ea8cecca0ecc1b6c06181ef81bf214b569318520a040079a819fc7a9061348385f84e95ac1d62741bea1aa0e20639870fe2c65636e973e3ef1539002e549411600cdfce9c1b69438521a040067c5e88db41ba9001e66067e0a245e84d959dd074f9906f987007643005b91ce4fa81dec063854f8026191c10f8482a5486011361a31f43260fa594824161aa819a6073b13dcda18e419ec7e43a006ce84e40078b5ebddf01e8ddc3f81b61005d00259504109cac1afd0d6074ddc994c9ead4cd4c01b63002071c01e24541d36067f81b3a6e50f401df419ef501d3517112d 0x106e901dec063b01e2884ba93a040254c841071b8007806a4600f2069cc1e25781ba1002841e0183e0643ab4a36c19b006a881a6815a075e949dcd002a58d41735069c57077a421504201416320a040073060e81f4280181706990e9c19b006147f069f81b6a0ba8548041901d7106bac1c6300b8651041ee0077981d78075d8f07d881e36077b01dfcea95309040254c4c15f1076c81da025cf08e51c596ea4a8174cb63a041dec768f9521090418a50f1f6a1a81001a735ef00dc74205fec3fb5d201321471001a7f071060b81a2c068c832dd060173574ba93a07aa4c424100182a070068071ba196e8ec165ba93a041d3e43dea9320905cb5054c828106898c8c0781a0182506b2c2ea1c601068b91a41a68074f11f402e1d44137038c1818315e85b50c8541805952486c17270c865280616ea4a816ac6f901ffbaa594e417e77635af07794186575ba93a041c2a00185e069cc53f133b42206cfc1bbb061bc18af068941971077840254c9c172e076c9bd0021948c15be748653a04182673e01045a069a5d074bc1a6f201e3e0085422041d30069f01a607f87f10a85418041ea106ea41bf73ea06d95ac829d88601074a81d2600a874204f983ac1a3f0699ee1b94ac163d0fca7480418a74727bb06406edc1da97251220b61e2013595076981d6a066881f2e072900258c941065841d21)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x5fb18e1ede12994e810638c1c69001de03819c1f6007bd81879061f41c24fe965290589418b1635003a01ae67b607053e6a1062d99801877074e818ee521a90b0432e94a01003881af10e10e306207cec907c942941ae36b684a963a041e2c1c1e620096323041cad864a93b041db22c0321d081076ed8d41c3f5fd06ff41bfb731061c18e400b40e0062a3fa590a416787ad078c41c3b070f5cb018b77aa0026c19ec067981bb8072a01bac060901aa601a075a41ba7241e25081e3b078e41e3707e8419b706ec41bad077f58a4806a841b800b90bc061d81ae8076c8476c0fb16400a9655041dbd0679c1e7506ad41af30769c3f9f8a1ee54a810018730b90b6072cc1db3078841d6506e8c1e2d168062f56a81da5874a93b0419e8201ca0fea932905ddc18b7062e4bb0183c0cb6548058898b819d8bc1e240636c00a8061bc2d41d6106dfc1e29071ec1be907a0769d952e8ac107cf5028585ba93a0419b500ca9350402a4c9c17617e877106b002bc28c2b42c8186a06af02c01d4c1401950d4146a074ec1be3073ecc07685d3214e816ea5f1081d7a067c018b206a818e03b418fe6bc6bd6be6e9762725067e800aa0619c2b419b95ef73d76d530630001ab8061982a41c706b862b061d0183052f063f1cf01d78066e0007e061942a829c1c04f02e5506010630085412043afaa550e41 0x1470077ac2881a41f6506c8dbd8189000c6543042801881cee06d0643480fdc548059ec6063ac18f5063c4196300c86560569c1faf2be754a93b0431d48601654920b05c91bbc1d7d003c43e83ec3f81b2a07b06207cf82f81afc6ef6c907a701ce8067077a81cf42c38c18a2775076f0196e065a81c347230b7069886c000f00f9201e41841f3d0bd06bedbb9a0e20818a16e3076ec18a4003bc1b280f90f80fb0fc06006be8707cf02f1bb59078681ce6654a93b05ccc1e01901de777c201f224660778418ed063c58ec18aa070f418bb74a621a07e5884241003ac3d03d418b20f806c901d5c07ce02e01af66e9543074581ce20610779050bd4b322807bfd18c1dbe1b573f66976f065a1ee018ea6fd754a92b055f000f20f30e906c883d9a07cb02d81af46e784a972a041f3584a962a051071078f01dee5c1e72481cbe75407780622484a952a041e6506cc41b2f1a9075ac1829721950b05fe4366a0628c18a1275b87e52b046f000f0062f818ee1ba27b1bb003a83b01afb0eb06c07ec5bd1307cbc2bc1aed6e0301e37481e6d341cb9101e71601863076ecf077941de906fcc8079843667062f5fbc506cd41c6d2dced8f58eda00a964004f003a81af90eb0e906a07d8d107cb42b41aeb6be281e35401e6b2c1cb7301dbd07ebdbca1d6a4ec1079b95076e01de207ad83063899804) (cond (Nat.blt j 29) 0x1064a835f7078cd7e14b01c6106dcc02ea4cc106581ef4f00192d17517206e07ee41928064edbf4307ac418e3072941ca352a6b0078bc193f06ce41977068074f402ea148134017007fac1a4192b064a81b05bc5b85c58f1e07b8dd07edc1926064d4a0a0cc1eb9079ac2f01b3b54193f060c5994371d52010f66fb06db9ee418fd074f81f3864ca83a05d32a0e814e70fec64805b941eef0648194ee4ac14aab65e92b07197a4ac14ab0dc653804007f8819211681670636334c1fae063f41d2cf965439041e274fe064cc763b2c3077cdec01d31854a93b040701804e459018ff1622c192f064b5bbc1c7906d8e152e8ac16f7065a0c181e30078802b83e01afc074981f3024b0feb8580438d5eb8632904b6bb004d41b6c161718160063ec4f8192d064acc064a6152e4ac17360c86418054078ac1dfb0748432dd5201481b3c21ffa152486c106bd41d5042010cb54180431d5060154ba93a04b0ed0dc7418042e1ac418b3004dcf13612a484d04b01b35854932b07e6150e41063826148424146375ba92a05489af8036e11014c35d486010e000db740071f6e168100cb740042e9a98dd818b3460008076e5dd9bf1ae00063981b3812b07de818ea077c818fe6b600b875504192f73006ca41cf52d6c00101fab0040fc0085427040084981c35003f448848c4941b3200c8540043941f2c 0x10020c1c41dac003382b800c1ea4003346167003181ae200307cac00c1f620041b7065f4187500360197c061c800c1cad0036598c0081e7d00206506a065880081f250030b74c28000cf065d45bc00c6e81974061e800c2d06e01d00082cdf7630060b2063406acd065c4b78db402195081064e98e41866fea9639044cc18670729c1f3306e8c3faa160116807be81fe4072b04d036a1d601078075d4029d6490ad14b065b06c802ea18810ba8648041ff400eb862052c41ef70fa073135061bc00c1f200040a8501e000c6b02901e40086a8298a003079900081fbd001ba63820069d31a606ecdfc01bb90c282e078f419ef7b55390798d6ec1df5072f41c7306dec1aeb06a8c1bab064f1edc1f25075fc6b113750ca5418041af02387fd001f46941fff3110a01a253a072064e8193c07bdc253c4f1627075a42f41eed079fdbc0193806dbc1d23075cdfd586fd0068c690680b07f1a5401bb6539064e56e01d66072b032a106016317fa854963b041cea071e15218868107bf419ba58c8241004310205060c8281e963109041d6b008631205394017a081d82820581981d65005b05f06064d05e41d41eb84a000a54220418e9072afa5950e41069f81ca8078e01e36078d01cae071901a7407bd818f3060a152a18e815fa06dec1b75116ad206ea5f800081fbe00192f07fbc5d01c01fbb6ff)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2]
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
